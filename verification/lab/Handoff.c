uint32_t handoff(const uint32_t *source, uint32_t *pool) {
    if (fill(pool + 1, source[0]) != 0) return 1;
    if (take(pool + 2) != 0) return 1;
    return 0;
}
