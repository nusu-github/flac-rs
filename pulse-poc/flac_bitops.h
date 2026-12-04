#ifndef FLAC_BITOPS_H
#define FLAC_BITOPS_H

#include <stdint.h>
#include <stddef.h>
#include <string.h>

inline uint32_t Flac_BitOps_clz64(uint64_t w) {
#if defined(__GNUC__) || defined(__clang__)
    return (uint32_t)__builtin_clzll(w);
#else
    uint32_t n = 0;
    while ((w & (1ULL << 63)) == 0) { n++; w <<= 1; }
    return n;
#endif
}

inline uint64_t Flac_BitOps_load_be64(uint8_t *buf, size_t byte_off) {
    uint64_t w;
    memcpy(&w, buf + byte_off, 8);
#if (defined(__GNUC__) || defined(__clang__)) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
    return __builtin_bswap64(w);
#else
    return ((uint64_t)buf[byte_off + 0] << 56) |
           ((uint64_t)buf[byte_off + 1] << 48) |
           ((uint64_t)buf[byte_off + 2] << 40) |
           ((uint64_t)buf[byte_off + 3] << 32) |
           ((uint64_t)buf[byte_off + 4] << 24) |
           ((uint64_t)buf[byte_off + 5] << 16) |
           ((uint64_t)buf[byte_off + 6] <<  8) |
           ((uint64_t)buf[byte_off + 7]);
#endif
}

#endif /* FLAC_BITOPS_H */
