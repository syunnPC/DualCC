/* SPDX-License-Identifier: Apache-2.0 */
struct Node { int x; struct Node *next; };
struct Node obj;
int read(struct Node *n){return n->x;}
int data[9];
