/* SPDX-License-Identifier: Apache-2.0 */
int MessageBoxA(void *, const char *, const char *, unsigned);
int CustomFunction(int);
int Extra(void);
extern int custom_data;
int main(void) {
    return MessageBoxA(0, "text", "title", 0) + CustomFunction(custom_data) + Extra();
}
