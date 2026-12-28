/* SPDX-License-Identifier: Apache-2.0 */
#ifndef DUALCC_IMAGE_H
#define DUALCC_IMAGE_H
#include "abi.h"
enum {
    ELF_ET_EXEC = 2,
    ELF_ET_DYN = 3,
    ELF_PT_LOAD = 1,
    ELF_PT_DYNAMIC = 2,
    ELF_PT_GNU_STACK = 0x6474e551,
    ELF_PF_R = 4,
    ELF_PF_W = 2,
    ELF_PF_X = 1,
    ELF_SHT_PROGBITS = 1,
    ELF_SHT_STRTAB = 3,
    ELF_SHT_HASH = 5,
    ELF_SHT_DYNAMIC = 6,
    ELF_SHT_NOBITS = 8,
    ELF_SHT_DYNSYM = 11,
    ELF_SHF_WRITE = 1,
    ELF_SHF_ALLOC = 2,
    ELF_SHF_EXECINSTR = 4,
    ELF_STB_GLOBAL = 1,
    ELF_STT_OBJECT = 1,
    ELF_STT_FUNC = 2,
    ELF_DT_NULL = 0,
    ELF_DT_HASH = 4,
    ELF_DT_STRTAB = 5,
    ELF_DT_SYMTAB = 6,
    ELF_DT_STRSZ = 10,
    ELF_DT_SYMENT = 11,
    ELF_DT_INIT = 12,
    ELF_DT_SONAME = 14,
    ELF_EHDR_SIZE = 64,
    ELF_PHDR_SIZE = 56,
    ELF_SHDR_SIZE = 64
};
enum {
    PE_FILE_EXEC = 2,
    PE_FILE_LARGE_ADDR = 0x20,
    PE_FILE_DLL = 0x2000,
    PE_SUBSYSTEM_CUI = 3,
    PE_DLL_HIGH_ENTROPY = 0x20,
    PE_DLL_DYNAMIC_BASE = 0x40,
    PE_DLL_NX_COMPAT = 0x100,
    PE_DOS_STUB_SIZE = 128,
    PE_OPT_SIZE = 240,
    PE_DIR_COUNT = 16,
    PE_STACK_RESERVE = 16 * 1024 * 1024,
    PE_HEAP_RESERVE = 1024 * 1024,
    PE_RELOC_PAGE = 4096,
    PE_MIN_VERSION = 6
};
#define PE_IMAGE_BASE UINT64_C(0x140000000)
#define ELF_EXEC_BASE UINT64_C(0x400000)
enum {
    ELF_DYNAMIC_ENTRIES = 8,
    ELF_DYNAMIC_ENTRY_SIZE = 16,
    ELF_DYNAMIC_SIZE = ELF_DYNAMIC_ENTRIES * ELF_DYNAMIC_ENTRY_SIZE,
    ELF_SYMBOL_SIZE = 24,
    ELF_EM_X86_64 = 62,
    ELF_EM_AARCH64 = 183,
    PE_MACHINE_AMD64 = 0x8664,
    PE_MACHINE_ARM64 = 0xaa64,
    PE_OPT_MAGIC_64 = 0x20b,
    PE_DIR_EXPORT = 0,
    PE_DIR_IMPORT = 1,
    PE_DIR_EXCEPTION = 3,
    PE_DIR_BASERELOC = 5,
    PE_DIR_IAT = 12,
    PE_REL_DIR64 = 10,
    PE_SCN_CODE = 0x20,
    PE_SCN_INITIALIZED_DATA = 0x40,
    PE_SCN_DISCARDABLE = 0x02000000,
    PE_SCN_EXECUTE = 0x20000000,
    PE_SCN_READ = 0x40000000
};
#define PE_SCN_WRITE 0x80000000u
#define PE_SCN_TEXT (PE_SCN_CODE | PE_SCN_EXECUTE | PE_SCN_READ)
#define PE_SCN_RDATA (PE_SCN_INITIALIZED_DATA | PE_SCN_READ)
#define PE_SCN_DATA (PE_SCN_RDATA | PE_SCN_WRITE)
#define PE_SCN_RELOC (PE_SCN_RDATA | PE_SCN_DISCARDABLE)
typedef struct {
    size_t slot;
    uint64_t target;
} Reloc;
struct Image {
    Context *c;
    Driver *d;
    Module *m;
    bool shared, win, biased, leaf;
    const char *base_name;
    Name *start, *main, *crt, *exit;
    Vec exports, imports, relocs;
    size_t text, length, ro, rsize, data, dsize, bss, fixups, machine, entry;
    uint64_t base;
    Bytes file;
    size_t ro_align, data_align, bss_align;
    size_t dynstr, strsize, dynsym, hash, dynamic;
    size_t idata, isize, iat, esize, edata, reloc, relsize;
};
static inline void le(unsigned char *p, uint64_t v, size_t n) {
    for (size_t j = 0; j < n; j++) {
        p[j] = (unsigned char)v;
        v >>= 8;
    }
}
static inline uint64_t get_le(const unsigned char *p, size_t n) {
    uint64_t v = 0;
    for (size_t j = n; j; j--) {
        v = (v << 8) | p[j - 1];
    }
    return v;
}
void build_image(Image *im);
void layout_data(Image *im);
void init_data(Image *im);
void startup(Code *c);
void elf(Image *im);
const char *default_pe_dll(const char *symbol);
void pe(Image *im);
void publish(Image *im);
void compare(Image *im, Bytes x, Bytes a);
void report(Image *im, const char *dir);
const char *stem(Context *c, const char *s);
void directories(Context *c, const char *dir);
void executable(Context *c, const char *path);
FILE *open_stage(Context *c, const char *path);
void commit_files(Context *c);
const char *stage_file(Context *c, const char *path, Bytes data);
void no_alias(Context *c, Driver *d, const char *path);
#endif
