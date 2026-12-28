/* SPDX-License-Identifier: Apache-2.0 */
#ifndef _DUALCC_STDIO_H
#define _DUALCC_STDIO_H
typedef unsigned long size_t;
#define NULL ((void *)0)
#ifndef __DC_VA
#define __DC_VA
typedef struct {
    unsigned char *__stack, *__gp_end, *__fp_end;
    int __gp, __fp;
} __dc_va[1];
#endif
typedef struct __dc_file FILE;
typedef struct {
    long __offset;
    unsigned __state[4];
} fpos_t;
#define _IOFBF 0
#define _IOLBF 1
#define _IONBF 2
#define BUFSIZ 4096
#define EOF (-1)
#define FOPEN_MAX 1024
#define FILENAME_MAX 4096
#define L_tmpnam FILENAME_MAX
#define TMP_MAX 2147483647
#define SEEK_SET 0
#define SEEK_CUR 1
#define SEEK_END 2
extern FILE *__dc_in, *__dc_out, *__dc_err;
#define stdin __dc_in
#define stdout __dc_out
#define stderr __dc_err
int remove(const char *);
int rename(const char *, const char *);
FILE *tmpfile(void);
char *tmpnam(char *);
int fclose(FILE *);
int fflush(FILE *);
FILE *fopen(const char *restrict, const char *restrict);
FILE *freopen(const char *restrict, const char *restrict, FILE *restrict);
void setbuf(FILE *restrict, char *restrict);
int setvbuf(FILE *restrict, char *restrict, int, size_t);
int fgetc(FILE *);
char *fgets(char *restrict, int, FILE *restrict);
int fputc(int, FILE *);
int fputs(const char *restrict, FILE *restrict);
int getc(FILE *);
int getchar(void);
int putc(int, FILE *);
int putchar(int);
int puts(const char *);
int ungetc(int, FILE *);
size_t fread(void *restrict, size_t, size_t, FILE *restrict);
size_t fwrite(const void *restrict, size_t, size_t, FILE *restrict);
int fgetpos(FILE *restrict, fpos_t *restrict);
int fseek(FILE *, long, int);
int fsetpos(FILE *, const fpos_t *);
long ftell(FILE *);
void rewind(FILE *);
void clearerr(FILE *);
int feof(FILE *);
int ferror(FILE *);
void perror(const char *);
int printf(const char *restrict, ...);
int vprintf(const char *restrict, __dc_va);
int fprintf(FILE *restrict, const char *restrict, ...);
int vfprintf(FILE *restrict, const char *restrict, __dc_va);
int sprintf(char *restrict, const char *restrict, ...);
int vsprintf(char *restrict, const char *restrict, __dc_va);
int snprintf(char *restrict, size_t, const char *restrict, ...);
int vsnprintf(char *restrict, size_t, const char *restrict, __dc_va);
int scanf(const char *restrict, ...);
int vscanf(const char *restrict, __dc_va);
int fscanf(FILE *restrict, const char *restrict, ...);
int vfscanf(FILE *restrict, const char *restrict, __dc_va);
int sscanf(const char *restrict, const char *restrict, ...);
int vsscanf(const char *restrict, const char *restrict, __dc_va);
#endif
