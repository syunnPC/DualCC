/* SPDX-License-Identifier: Apache-2.0 */
struct Leaf {
    long value;
    int *ptr;
    char text[8];
};
struct Root {
    long prefix;
    struct Leaf leaf;
    unsigned lo : 3, hi : 5;
};
static int numbers[] = {7, 8, 9};
static struct Root root = (struct Root){12, (struct Leaf){45, numbers + 1, "abc"}, 6, 23};
static struct Leaf array[] = (struct Leaf[]){{1, numbers, "a"}, {2, numbers + 2, "b"}};
static struct Leaf *ref = &(struct Leaf){31, numbers, "xy"};
static struct Root override = {.leaf = (struct Leaf){9, numbers, "ok"}, .leaf.ptr = numbers + 2};
int main(void) {
    static struct Leaf local = (struct Leaf){15, numbers, "def"};
    return override.leaf.value != 9 || *override.leaf.ptr != 9 || override.leaf.text[1] != 'k' ||
           root.prefix != 12 || root.leaf.value != 45 || *root.leaf.ptr != 8 ||
           root.leaf.text[2] != 'c' || root.lo != 6 || root.hi != 23 ||
           sizeof array != 2 * sizeof(struct Leaf) || *array[1].ptr != 9 ||
           array[0].text[0] != 'a' || ref->text[1] != 'y' || local.value != 15 || *local.ptr != 7;
}
