/* SPDX-License-Identifier: Apache-2.0 */
#define BAD_TOKEN unknown_value
#define CALCULATE(x) (x + BAD_TOKEN)
int test(void) {return CALCULATE(42);}
