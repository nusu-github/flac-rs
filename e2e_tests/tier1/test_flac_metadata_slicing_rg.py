"""Tier 1: `flac` Metadata Generation, Slicing, ReplayGain, Foreign Metadata & Misc Flags
(F09, F10, F11, F22, F28, F29, F31, F33, F34).
"""

from __future__ import annotations

import os
import struct

from lib import (
    TestContext,
    assert_cmd_fail,
    assert_cmd_ok,
    assert_files_equal,
    assert_pcm_equal,
    decode_to_pcm_via_oracle,
    gen_cuesheet,
    gen_gif,
    gen_jpeg,
    gen_multitone,
    gen_png,
    gen_prng_noise,
    gen_sine,
    parse_streaminfo,
    read_aiff,
    read_wav,
    test_case,
    write_aiff,
    write_wav,
)


@test_case(tier=1, feature="F10", name="tags_tag_from_file_and_no_utf8_convert")
def test_tags_tag_from_file_and_no_utf8_convert(ctx: TestContext) -> None:
    audio = gen_sine(sample_rate=44100, bps=16, channels=2, num_samples=4096)
    wav_in = write_wav(ctx.tmp_dir / "tag_src.wav", audio)

    lyrics_file = ctx.tmp_dir / "lyrics.txt"
    lyrics_file.write_text("Line 1: Café\nLine 2: 日本語\n", encoding="utf-8")

    # Under LC_ALL=C, --no-utf8-convert before -T preserves exact UTF-8 bytes
    env_c = {**os.environ, "LC_ALL": "C", "LANG": "C"}
    flac_utf8 = ctx.tmp_dir / "utf8_preserved.flac"
    assert_cmd_ok(
        ctx.run_target_flac(
            [
                "-s",
                "--no-utf8-convert",
                "-T",
                "TITLE=Café 日本語",
                "--tag=ARTIST=Björk",
                f"--tag-from-file=LYRICS={lyrics_file}",
                "-o",
                flac_utf8,
                wav_in,
            ],
            env=env_c,
        ),
        "encode with --no-utf8-convert -T and --tag-from-file",
    )

    exp = ctx.run_oracle_metaflac(["--no-utf8-convert", "--show-all-tags", flac_utf8], env=env_c)
    assert_cmd_ok(exp, "read UTF-8 tags")
    out_bytes = exp.stdout
    assert "TITLE=Café 日本語\n".encode("utf-8") in out_bytes, f"UTF-8 title mangled: {out_bytes!r}"
    assert "ARTIST=Björk\n".encode("utf-8") in out_bytes
    assert "LYRICS=Line 1: Café\nLine 2: 日本語\n".encode("utf-8") in out_bytes


@test_case(tier=1, feature="F11", name="pictures_png_jpeg_gif_url_and_type1_icon")
def test_pictures_png_jpeg_gif_url_and_type1_icon(ctx: TestContext) -> None:
    audio = gen_sine(sample_rate=44100, bps=16, channels=2, num_samples=4096)
    wav_in = write_wav(ctx.tmp_dir / "pic_src.wav", audio)

    icon_png = ctx.tmp_dir / "icon32.png"
    icon_png.write_bytes(gen_png(32, 32, indexed=False))
    cover_jpg = ctx.tmp_dir / "cover.jpg"
    cover_jpg.write_bytes(gen_jpeg(16, 16))
    anim_gif = ctx.tmp_dir / "badge.gif"
    anim_gif.write_bytes(gen_gif(16, 16))

    flac_out = ctx.tmp_dir / "with_pics.flac"
    assert_cmd_ok(
        ctx.run_target_flac(
            [
                "-s",
                f"--picture=1|image/png|Standard Icon|32x32x24|{icon_png}",
                f"--picture={cover_jpg}",
                f"--picture=4|image/gif|Back Badge||{anim_gif}",
                "--picture=3|-->|Remote Cover|640x480x24|https://example.com/cover.jpg",
                "-o",
                flac_out,
                wav_in,
            ]
        ),
        "encode with 4 pictures",
    )

    lst = ctx.run_oracle_metaflac(["--list", "--block-type=PICTURE", flac_out])
    assert_cmd_ok(lst, "list PICTURE blocks")
    txt = lst.stdout_text
    assert txt.count("type: 6 (PICTURE)") == 4, f"Expected 4 PICTURE blocks:\n{txt}"
    assert "MIME type: image/png" in txt and "width: 32" in txt and "height: 32" in txt
    assert "MIME type: image/jpeg" in txt
    assert "MIME type: image/gif" in txt
    assert "MIME type: -->" in txt and "data length: 29" in txt


@test_case(tier=1, feature="F09", name="cuesheet_cued_seekpoints_seekpoint_specs_and_padding")
def test_cuesheet_cued_seekpoints_seekpoint_specs_and_padding(ctx: TestContext) -> None:
    # 3 tracks x 44100 samples = 132300 samples (3.0s @ 44.1 kHz, CD-DA multiple of 588)
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=132300)
    wav_in = write_wav(ctx.tmp_dir / "cd.wav", audio)
    cue_path = ctx.tmp_dir / "album.cue"
    cue_path.write_text(gen_cuesheet(num_tracks=3, cdda=True, track_len_samples=44100), encoding="utf-8")

    # With default cued seekpoints
    f_cued = ctx.tmp_dir / "cued.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", f"--cuesheet={cue_path}", "-o", f_cued, wav_in]), "encode --cuesheet")
    lst_cued = ctx.run_oracle_metaflac(["--list", "--block-type=CUESHEET,SEEKTABLE", f_cued])
    assert_cmd_ok(lst_cued, "list cuesheet+seektable")
    assert "type: 5 (CUESHEET)" in lst_cued.stdout_text
    assert "type: 3 (SEEKTABLE)" in lst_cued.stdout_text
    # With 4096-sample frames, track 2 (44100) snaps to 40960 and track 3 (88200) snaps to 86016
    assert "sample_number=40960" in lst_cued.stdout_text and "sample_number=86016" in lst_cued.stdout_text

    # With --no-cued-seekpoints and explicit -P 1234
    f_nocued = ctx.tmp_dir / "nocued.flac"
    assert_cmd_ok(
        ctx.run_target_flac(
            ["-s", f"--cuesheet={cue_path}", "--no-cued-seekpoints", "-P", "1234", "-o", f_nocued, wav_in]
        ),
        "encode --no-cued-seekpoints -P 1234",
    )
    lst_nc = ctx.run_oracle_metaflac(["--list", "--block-type=SEEKTABLE,PADDING", f_nocued])
    assert_cmd_ok(lst_nc, "list seektable+padding")
    assert "seek points: 1\n" in lst_nc.stdout_text, f"Expected only default 1 seekpoint:\n{lst_nc.stdout_text}"
    assert "length: 1234\n" in lst_nc.stdout_text, f"Expected PADDING length 1234:\n{lst_nc.stdout_text}"

    # Seekpoint specs: #, X, #x, #s, and - (disable)
    f_sp = ctx.tmp_dir / "sp.flac"
    assert_cmd_ok(
        ctx.run_target_flac(["-s", "-S", "1000", "-S", "X", "-S", "4x", "-S", "1s", "-o", f_sp, wav_in]),
        "encode seekpoint specs",
    )
    lst_sp = ctx.run_oracle_metaflac(["--list", "--block-type=SEEKTABLE", f_sp])
    assert_cmd_ok(lst_sp, "list custom seekpoints")
    assert "PLACEHOLDER" in lst_sp.stdout_text
    assert "sample_number=0" in lst_sp.stdout_text

    # -S - disables SEEKTABLE
    f_nosp = ctx.tmp_dir / "nosp.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "-S", "-", "-o", f_nosp, wav_in]), "encode -S -")
    lst_nosp = ctx.run_oracle_metaflac(["--list", "--block-type=SEEKTABLE", f_nosp])
    assert_cmd_ok(lst_nosp, "list -S -")
    assert "SEEKTABLE" not in lst_nosp.stdout_text


@test_case(tier=1, feature="F31", name="skip_until_and_cue_slicing_exact_pcm")
def test_skip_until_and_cue_slicing_exact_pcm(ctx: TestContext) -> None:
    # 3s @ 44.1 kHz = 132300 samples
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=132300)
    wav_in = write_wav(ctx.tmp_dir / "full.wav", audio)
    cue_path = ctx.tmp_dir / "tracks.cue"
    cue_path.write_text(gen_cuesheet(num_tracks=3, cdda=True, track_len_samples=44100), encoding="utf-8")

    # Full FLAC with cuesheet
    flac_full = ctx.tmp_dir / "full.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", f"--cuesheet={cue_path}", "-o", flac_full, wav_in]), "encode full")

    # Encode-side slicing: --skip=# --until=-# (relative to end)
    flac_enc_slice = ctx.tmp_dir / "enc_slice.flac"
    assert_cmd_ok(
        ctx.run_target_flac(["-s", "--skip=1000", "--until=-2300", "-o", flac_enc_slice, wav_in]),
        "encode --skip=1000 --until=-2300",
    )
    assert parse_streaminfo(flac_enc_slice).total_samples == 129000
    assert_pcm_equal(
        audio.slice(1000, 130000),
        decode_to_pcm_via_oracle(ctx.oracle_flac, flac_enc_slice, ctx.tmp_dir),
        "encode --skip --until=-#",
    )

    # Decode-side slicing: sample numbers, mm:ss.sss, +#, and -# (without -w)
    cases = [
        ("abs_samples", ["--skip=1000", "--until=5000"], audio.slice(1000, 5000)),
        ("timecode", ["--skip=0:01.000", "--until=0:02.500"], audio.slice(44100, 110250)),
        ("rel_plus", ["--skip=2000", "--until=+3000"], audio.slice(2000, 5000)),
        ("rel_minus_tc", ["--skip=0:00.500", "--until=-0:00.500"], audio.slice(22050, 110250)),
        ("rel_minus_smp", ["--skip=1000", "--until=-1000"], audio.slice(1000, 131300)),
        ("cue_t1", ["--cue=1.1-2.1"], audio.slice(0, 44100)),
        ("cue_t2", ["--cue=2.1-3.1"], audio.slice(44100, 88200)),
        ("cue_from_t2", ["--cue=2.1-"], audio.slice(44100, 132300)),
    ]
    for label, slice_args, expected_pcm in cases:
        out_wav = ctx.tmp_dir / f"slice_{label}.wav"
        assert_cmd_ok(
            ctx.run_target_flac(["-d", "-s", *slice_args, "-o", out_wav, flac_full]),
            f"decode slice {label}",
        )
        assert_pcm_equal(expected_pcm, read_wav(out_wav), f"decode slice {label}")


@test_case(tier=1, feature="F28", name="replaygain_encode_and_apply_synthesis")
def test_replaygain_encode_and_apply_synthesis(ctx: TestContext) -> None:
    audio = gen_sine(sample_rate=44100, bps=16, channels=2, num_samples=44100, freq_hz=1000.0, amplitude=0.8)
    wav_in = write_wav(ctx.tmp_dir / "rg.wav", audio)
    flac_rg = ctx.tmp_dir / "rg.flac"

    assert_cmd_ok(ctx.run_target_flac(["-s", "--replay-gain", "-o", flac_rg, wav_in]), "encode --replay-gain")

    tags_res = ctx.run_oracle_metaflac(["--show-all-tags", flac_rg])
    assert_cmd_ok(tags_res, "read RG tags")
    tags_txt = tags_res.stdout_text
    for key in (
        "REPLAYGAIN_REFERENCE_LOUDNESS=89.0 dB",
        "REPLAYGAIN_TRACK_GAIN=",
        "REPLAYGAIN_TRACK_PEAK=",
        "REPLAYGAIN_ALBUM_GAIN=",
        "REPLAYGAIN_ALBUM_PEAK=",
    ):
        assert key in tags_txt, f"Missing ReplayGain tag {key} in:\n{tags_txt}"

    # Apply ReplayGain with bare flag and valid explicit specs
    for label, flag in [
        ("bare", "--apply-replaygain-which-is-not-lossless"),
        ("0aLn1", "--apply-replaygain-which-is-not-lossless=0aLn1"),
        ("m6tln2", "--apply-replaygain-which-is-not-lossless=-6tln2"),
        ("p3al", "--apply-replaygain-which-is-not-lossless=+3al"),
        ("0tLn3", "--apply-replaygain-which-is-not-lossless=0tLn3"),
    ]:
        out_wav = ctx.tmp_dir / f"rg_applied_{label}.wav"
        assert_cmd_ok(
            ctx.run_target_flac(["-d", "-s", flag, "-o", out_wav, flac_rg]),
            f"decode {flag}",
        )
        applied = read_wav(out_wav)
        assert applied.num_samples == audio.num_samples
        assert applied.channels == audio.channels
        # Gain was negative (~ -10 dB), so peak amplitude must have been attenuated
        orig_peak = max(abs(s) for ch in audio.samples for s in ch)
        new_peak = max(abs(s) for ch in applied.samples for s in ch)
        assert new_peak < orig_peak, f"Expected ReplayGain attenuation for {label}: {new_peak} vs {orig_peak}"


@test_case(tier=1, feature="F33", name="foreign_metadata_ignore_chunk_sizes_channel_map_and_compression_fail")
def test_foreign_metadata_ignore_chunk_sizes_channel_map_and_compression_fail(ctx: TestContext) -> None:
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=8192)

    # 1. --keep-foreign-metadata & --keep-foreign-metadata-if-present
    wav_foreign = write_wav(
        ctx.tmp_dir / "with_junk.wav",
        audio,
        foreign_before_fmt=[(b"JUNK", b"FOREIGN_PAYLOAD_1234")],
        foreign_after_data=[(b"LIST", b"INFOtest")],
    )
    flac_fm = ctx.tmp_dir / "with_junk.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "--keep-foreign-metadata", "-o", flac_fm, wav_foreign]), "encode --keep-foreign-metadata")

    wav_restored = ctx.tmp_dir / "restored_junk.wav"
    assert_cmd_ok(
        ctx.run_target_flac(["-d", "-s", "--keep-foreign-metadata", "-o", wav_restored, flac_fm]),
        "decode --keep-foreign-metadata",
    )
    assert_files_equal(wav_foreign, wav_restored, "foreign metadata roundtrip must be byte-identical")

    # Plain FLAC without foreign metadata: --keep-foreign-metadata fails, --keep-foreign-metadata-if-present succeeds
    flac_plain = ctx.tmp_dir / "plain.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "-o", flac_plain, wav_foreign]), "encode plain without foreign")
    assert_cmd_fail(
        ctx.run_target_flac(["-d", "-s", "--keep-foreign-metadata", "-o", ctx.tmp_dir / "fail_fm.wav", flac_plain]),
        "decode --keep-foreign-metadata on plain FLAC must fail",
    )
    wav_ifp = ctx.tmp_dir / "ok_ifp.wav"
    assert_cmd_ok(
        ctx.run_target_flac(["-d", "-s", "--keep-foreign-metadata-if-present", "-o", wav_ifp, flac_plain]),
        "decode --keep-foreign-metadata-if-present",
    )
    assert_pcm_equal(audio, read_wav(wav_ifp), "if-present decode")

    # 2. --ignore-chunk-sizes (data chunk size = 0 and truncated size = 400)
    wav_base = write_wav(ctx.tmp_dir / "chunk_base.wav", audio, extensible=False)
    base_bytes = bytearray(wav_base.read_bytes())
    data_idx = base_bytes.index(b"data")

    zero_bytes = bytearray(base_bytes)
    struct.pack_into("<I", zero_bytes, data_idx + 4, 0)
    wav_zero_sz = ctx.tmp_dir / "zero_data_size.wav"
    wav_zero_sz.write_bytes(zero_bytes)
    assert_cmd_fail(
        ctx.run_target_flac(["-s", "-o", ctx.tmp_dir / "z_fail.flac", wav_zero_sz]),
        "data_size=0 without --ignore-chunk-sizes must fail",
    )
    f_zero_ok = ctx.tmp_dir / "z_ok.flac"
    assert_cmd_ok(
        ctx.run_target_flac(["-s", "--ignore-chunk-sizes", "-o", f_zero_ok, wav_zero_sz]),
        "data_size=0 with --ignore-chunk-sizes",
    )
    assert parse_streaminfo(f_zero_ok).total_samples == 8192

    trunc_bytes = bytearray(base_bytes)
    struct.pack_into("<I", trunc_bytes, data_idx + 4, 400)  # 100 stereo 16-bit samples
    wav_trunc_sz = ctx.tmp_dir / "trunc_data_size.wav"
    wav_trunc_sz.write_bytes(trunc_bytes)
    f_trunc_default = ctx.tmp_dir / "t_def.flac"
    f_trunc_ign = ctx.tmp_dir / "t_ign.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "-o", f_trunc_default, wav_trunc_sz]), "truncated data_size default")
    assert parse_streaminfo(f_trunc_default).total_samples == 100
    assert_cmd_ok(
        ctx.run_target_flac(["-s", "--ignore-chunk-sizes", "-o", f_trunc_ign, wav_trunc_sz]),
        "truncated data_size --ignore-chunk-sizes",
    )
    assert parse_streaminfo(f_trunc_ign).total_samples == 8192

    # 3. --channel-map=none (6ch legacy WAV and 3ch AIFF)
    audio_6ch = gen_sine(sample_rate=44100, bps=16, channels=6, num_samples=2048)
    wav_6ch_legacy = write_wav(ctx.tmp_dir / "legacy6.wav", audio_6ch, extensible=False)
    assert_cmd_fail(
        ctx.run_target_flac(["-s", "-o", ctx.tmp_dir / "l6_fail.flac", wav_6ch_legacy]),
        "6ch legacy WAV without --channel-map=none must fail",
    )
    f_l6 = ctx.tmp_dir / "l6_ok.flac"
    assert_cmd_ok(
        ctx.run_target_flac(["-s", "--channel-map=none", "-o", f_l6, wav_6ch_legacy]),
        "6ch legacy WAV with --channel-map=none",
    )
    assert_pcm_equal(audio_6ch, decode_to_pcm_via_oracle(ctx.oracle_flac, f_l6, ctx.tmp_dir))

    audio_3ch = gen_sine(sample_rate=44100, bps=16, channels=3, num_samples=2048)
    aiff_3ch = write_aiff(ctx.tmp_dir / "ch3.aiff", audio_3ch)
    assert_cmd_fail(
        ctx.run_target_flac(["-s", "-o", ctx.tmp_dir / "a3_fail.flac", aiff_3ch]),
        "3ch AIFF without --channel-map=none must fail",
    )
    f_a3 = ctx.tmp_dir / "a3_ok.flac"
    assert_cmd_ok(
        ctx.run_target_flac(["-s", "--channel-map=none", "-o", f_a3, aiff_3ch]),
        "3ch AIFF with --channel-map=none",
    )
    aiff_3ch_dec = ctx.tmp_dir / "ch3_dec.aiff"
    assert_cmd_ok(
        ctx.run_target_flac(["-d", "-s", "--force-aiff-format", "--channel-map=none", "-o", aiff_3ch_dec, f_a3]),
        "decode 3ch AIFF with --channel-map=none",
    )
    assert_pcm_equal(audio_3ch, read_aiff(aiff_3ch_dec))

    # 4. --error-on-compression-fail
    noise = gen_prng_noise(sample_rate=44100, bps=16, channels=2, num_samples=1024, seed=42)
    wav_noise = write_wav(ctx.tmp_dir / "noise.wav", noise)
    res_fail = ctx.run_target_flac(
        ["-s", "-0", "--no-padding", "--no-seektable", "--error-on-compression-fail", "-o", ctx.tmp_dir / "n.flac", wav_noise]
    )
    assert_cmd_fail(res_fail, "--error-on-compression-fail on incompressible PRNG noise must fail")
    assert res_fail.returncode == 1

    f_comp_ok = ctx.tmp_dir / "comp_ok.flac"
    assert_cmd_ok(
        ctx.run_target_flac(
            ["-s", "-5", "--no-padding", "--no-seektable", "--error-on-compression-fail", "-o", f_comp_ok, wav_base]
        ),
        "--error-on-compression-fail on compressible multitone must succeed",
    )
