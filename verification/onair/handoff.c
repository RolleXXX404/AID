uint32_t handoff(const uint32_t *request, const uint32_t *locks,
                 const uint32_t *samples, uint32_t *plan,
                 uint32_t *scratch, uint32_t *output) {
    if (arm(plan, request, locks[0]) != 0) return 1;
    if (bus(samples, plan, plan + 16, scratch) != 0) return 1;
    if (quantize(output, scratch) != 0) return 1;
    return 0;
}
