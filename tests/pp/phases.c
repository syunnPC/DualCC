/* SPDX-License-Identifier: Apache-2.0 */
??=define ADD(a,b) ((a) + ??/
(b))
%:define GLUE(a,b) a %:%: b
int arr??(2??) = ??< ADD(1,2), 4 ??>;
int GLUE(caf,\u00e9)(void) <%
    return arr<:0:> ??' arr[1] ??! ??-0;
%>
int call(void) {return café();}
_Static_assert(sizeof("a" /* inter-token whitespace */ "b") == 3, "adjacent");
_Static_assert(sizeof(u"\U0001f600" "x") == 8, "surrogate pair");
_Static_assert(sizeof(U"\U0001f600" "x") == 12, "scalar");
_Static_assert(sizeof(u8"λ") == 3, "utf8");
_Static_assert(sizeof(L"abcd") == 20, "wide");
_Static_assert('\a' == 7 && '\v' == 11 && '\123' == 83 && '\x41' == 65, "escapes");
_Static_assert(u'\u03bb' == 955 && U'\U0001F642' == 128578, "unicode");
