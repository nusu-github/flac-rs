#ifndef FLAC_SIMD_H
#define FLAC_SIMD_H

#include <stdint.h>
#include <stddef.h>

#if defined(__AVX2__)
#include <immintrin.h>

typedef __m256i flac_vec8_i32;

inline flac_vec8_i32 Flac_Simd_v8_zero(void) {
    return _mm256_setzero_si256();
}

inline flac_vec8_i32 Flac_Simd_v8_splat(int32_t x) {
    return _mm256_set1_epi32(x);
}

inline flac_vec8_i32 Flac_Simd_v8_add(flac_vec8_i32 a, flac_vec8_i32 b) {
    return _mm256_add_epi32(a, b);
}

inline flac_vec8_i32 Flac_Simd_v8_sub(flac_vec8_i32 a, flac_vec8_i32 b) {
    return _mm256_sub_epi32(a, b);
}

inline flac_vec8_i32 Flac_Simd_v8_mul(flac_vec8_i32 a, flac_vec8_i32 b) {
    return _mm256_mullo_epi32(a, b);
}

inline flac_vec8_i32 Flac_Simd_v8_sra(flac_vec8_i32 a, uint32_t shift) {
    return _mm256_sra_epi32(a, _mm_cvtsi32_si128((int)shift));
}

inline flac_vec8_i32 Flac_Simd_v8_load(int32_t *a, size_t off) {
    return _mm256_loadu_si256((const __m256i *)(const void *)(a + off));
}

inline void Flac_Simd_v8_store(int32_t *a, size_t off, flac_vec8_i32 v) {
    _mm256_storeu_si256((__m256i *)(void *)(a + off), v);
}

#else

typedef struct { int32_t v[8]; } flac_vec8_i32;

inline flac_vec8_i32 Flac_Simd_v8_zero(void) {
    flac_vec8_i32 r = {{0,0,0,0,0,0,0,0}};
    return r;
}

inline flac_vec8_i32 Flac_Simd_v8_splat(int32_t x) {
    flac_vec8_i32 r = {{x,x,x,x,x,x,x,x}};
    return r;
}

inline flac_vec8_i32 Flac_Simd_v8_add(flac_vec8_i32 a, flac_vec8_i32 b) {
    flac_vec8_i32 r;
    for (int i = 0; i < 8; i++) r.v[i] = a.v[i] + b.v[i];
    return r;
}

inline flac_vec8_i32 Flac_Simd_v8_sub(flac_vec8_i32 a, flac_vec8_i32 b) {
    flac_vec8_i32 r;
    for (int i = 0; i < 8; i++) r.v[i] = a.v[i] - b.v[i];
    return r;
}

inline flac_vec8_i32 Flac_Simd_v8_mul(flac_vec8_i32 a, flac_vec8_i32 b) {
    flac_vec8_i32 r;
    for (int i = 0; i < 8; i++) r.v[i] = a.v[i] * b.v[i];
    return r;
}

inline flac_vec8_i32 Flac_Simd_v8_sra(flac_vec8_i32 a, uint32_t shift) {
    flac_vec8_i32 r;
    for (int i = 0; i < 8; i++) r.v[i] = a.v[i] >> shift;
    return r;
}

inline flac_vec8_i32 Flac_Simd_v8_load(int32_t *a, size_t off) {
    flac_vec8_i32 r;
    for (int i = 0; i < 8; i++) r.v[i] = a[off + i];
    return r;
}

inline void Flac_Simd_v8_store(int32_t *a, size_t off, flac_vec8_i32 v) {
    for (int i = 0; i < 8; i++) a[off + i] = v.v[i];
}

#endif /* __AVX2__ */

#endif /* FLAC_SIMD_H */
