# SPDX-License-Identifier: Apache-2.0
CC ?= cc
CLANG_FORMAT ?= clang-format
CLANG_TIDY ?= clang-tidy
LEAN_TOOLCHAIN := $(subst :,---,$(subst /,--,$(strip $(file <lean/lean-toolchain))))
LEAN_BIN := $(HOME)/.elan/toolchains/$(LEAN_TOOLCHAIN)/bin
LAKE ?= $(firstword $(wildcard $(LEAN_BIN)/lake $(HOME)/.elan/bin/lake) lake)
ARM_CC ?= clang
ARM_LD ?= ld.lld
AARCH64_SYSROOT ?= $(shell sh tests/arm-loader.sh root)
CFLAGS ?= -O2
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
CPPFLAGS += -Iinclude
BUILD := build
DIRS := $(wildcard src include runtime stdlib tests)
FILES := $(if $(DIRS),$(sort $(shell find $(DIRS) -type f \( -name '*.c' -o -name '*.h' \))))
FILES := $(filter-out tests/pp/% tests/syntax/% tests/constraints/% tests/types/% tests/eval/% tests/fixtures/% tests/execute/% tests/abi/% tests/fp/% tests/link/%,$(FILES))
SOURCES := $(filter src/%.c,$(FILES))
OBJECTS := $(patsubst src/%.c,$(BUILD)/%.o,$(SOURCES))
PROGRAM := $(BUILD)/dualcc

.PHONY: all clean fmt fmt-check lint test unicode-tables libc-symbols check-libc-symbols lean-verify selfhost
LIBRARY := $(patsubst stdlib/src/%.c,$(BUILD)/stdlib/%.dco,$(wildcard stdlib/src/*.c))
all: $(PROGRAM) $(LIBRARY)
$(BUILD)/stdlib/%.dco: stdlib/src/%.c $(wildcard stdlib/include/*.h stdlib/src/*.h runtime/*.h) $(PROGRAM)
	@mkdir -p $(@D)
	$(PROGRAM) -c $< -o $@

$(PROGRAM): $(OBJECTS)
	@mkdir -p $(@D)
	$(CC) $(LDFLAGS) $^ $(LDLIBS) -o $@

$(BUILD)/%.o: src/%.c
	@mkdir -p $(@D)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(STRICT) -MMD -MP -c $< -o $@

-include $(OBJECTS:.o=.d)

clean:
	rm -rf $(BUILD) lean/.lake

fmt:
	$(if $(FILES),$(CLANG_FORMAT) -i $(FILES),@echo "No C files to format.")

fmt-check:
	$(if $(FILES),$(CLANG_FORMAT) --dry-run --Werror $(FILES),@echo "No C files to check.")

lint:
	$(CLANG_TIDY) --verify-config
	@set -e; for file in $(filter %.c,$(FILES)); do \
	    case "$$file" in stdlib/*|tests/libc/*) extra="-nostdinc -Istdlib/include -ffreestanding -D__DC_ANALYSIS -include tests/analysis.h" ;; *) extra= ;; esac; \
	    $(CLANG_TIDY) "$$file" -- $(CPPFLAGS) $$extra $(STRICT); \
	done

$(BUILD)/check_%: tests/check_%.c $(filter-out $(BUILD)/main.o,$(OBJECTS))
	$(CC) $(CPPFLAGS) $(CFLAGS) $(STRICT) $(LDFLAGS) $^ $(LDLIBS) -o $@

$(BUILD)/check_shift: tests/check_shift.c runtime/big.h runtime/float.c
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(STRICT) $< -o $@

$(BUILD)/loader: tests/link/loader.c
	@mkdir -p $(@D)
	$(CC) $(STRICT) $< -ldl -o $@

.PHONY: $(BUILD)/loader-arm
$(BUILD)/loader-arm: tests/link/loader.c tests/arm-loader.sh
	@mkdir -p $(@D)
	ARM_CC="$(ARM_CC)" ARM_LD="$(ARM_LD)" AARCH64_SYSROOT="$(AARCH64_SYSROOT)" sh tests/arm-loader.sh build $< $@

unicode-tables:
	python3 tests/unicode_tables.py
	$(CLANG_FORMAT) -i stdlib/src/unicode.h

libc-symbols: $(LIBRARY)
	python3 tests/libc_symbols.py --write $(LIBRARY)

check-libc-symbols: $(LIBRARY)
	python3 tests/libc_symbols.py --check $(LIBRARY)

test: all check-libc-symbols fmt-check lint $(BUILD)/check_shift $(BUILD)/check_frontend $(BUILD)/check_ir $(BUILD)/check_image \
      $(BUILD)/loader $(if $(AARCH64_SYSROOT),$(BUILD)/loader-arm)
	AARCH64_SYSROOT="$(AARCH64_SYSROOT)" sh tests/run.sh

lean-verify: all
	cd lean && $(LAKE) build
	(cd lean && $(LAKE) env lean -DwarningAsError=true AxiomAudit.lean) >$(BUILD)/axioms.log || { cat $(BUILD)/axioms.log; exit 1; }
	tail -n 1 $(BUILD)/axioms.log
	LAKE="$(LAKE)" sh tests/proof/run.sh

selfhost: export LC_ALL := C
selfhost: export SOURCE_DATE_EPOCH := 1700000000
selfhost: all $(BUILD)/check_image $(BUILD)/loader $(BUILD)/loader-arm
	LAKE="$(LAKE)" AARCH64_SYSROOT="$(AARCH64_SYSROOT)" bash tests/selfhost.sh
