# What shows that the SIMD code is right

[Correctness](correctness.md) · [Contributing](../CONTRIBUTING.md)

<!-- node native/test/vectors.mjs --write creates this file. -->

897 functions of Kotsubu use SIMD instructions: they work on up to 16 samples at once.
For each one, this page says what shows that it's right.

| Kind | Functions | What a mistake would do |
| --- | --- | --- |
| [Proven for all samples](#proven-for-all-samples) | 523 | Wrong pixels, or a file that nobody can read |
| [Compared with exact models](#compared-with-exact-models) | 297 | The same |
| [Only copies](#only-copies) | 19 | The same |
| [Only a choice](#only-a-choice) | 58 | A larger file, more time, or losses that aren't needed |

The checks fail when a new function is in none of these groups.

This is about the module of the npm package. The one of the Go package has [other
instructions](../native/simd.h) in place of relaxed SIMD, which nothing on this page covers. The code for
AVIF and HEIC isn't on it either: tests compare the pixels of [the encoder](../native/test/av1-encoder.c) and [the
decoder](../native/test/av1-decoder.c) for AVIF with those of libaom, and the pixels of [HEIC files](../native/test/hevc.c)
with the sums that x265 wrote into them. Nothing about them is proven.

## Proven for all samples

The proofs execute the compiled code with unknown samples. They show that each
result equals a formula, or is as close to it as the formula says. This is true for
all samples that the formula allows, in the few sizes and settings that each proof
looks at. They ran on December 29, 2026, and [don't run for each
release](correctness.md#which-code-the-proofs-are-about).
Whether a formula is the right one for the format has to be checked by reading.

Each proof has the name of its formula in
[formulas.mjs](../native/test/formulas.mjs), which also says what it takes for
granted about the inputs, and which code makes sure of that.

| Functions | Formulas |
| --- | --- |
| [alpha-reader.c](../native/alpha-reader.c): `add_left`, `add_above`, `transpose`, `add_gradients` | `alpha_filter` |
| [bmp.c](../native/bmp.c): `paint_four`, `read_row` | `bmp_row` |
| [checksums.c](../native/checksums.c): `sum`, `from_before`, `fold`, `add_row`, `total`, `adler_of` | `crc_folded`, `adler_bytes` |
| [deflate.c](../native/deflate.c): `same_bytes`, `same_here`, `extend_match`, `better_match`, `same_before`, `copy_literals` | `deflate_same`, `deflate_better`, `deflate_before`, `deflate_literals` |
| [finish.h](../native/finish.h): `opaque_pixel`, `narrow_pixels`, `rounded`, `clear_pixels` | `resize_finish`, `resize_areas`, `resize_prefix`, `resize_patch`, `resize_half`, `resize_sum`, `resize_copy` |
| [gif-planes.c](../native/gif-planes.c): `four_words`, `load_four`, `round_up`, `add_pair`, `add_even`, `add_rows`, `one_index`, `add_same`, `put_sums`, `sum_lines`, `shape_of`, `unit_sums`, `add_pairs`, `block_sums`, `half_sums`, `scaled`, `distances`, `pairs_away`, `looks_same`, `put_values`, `reduce_columns`, `light_of`, `one_color`, `copy_block`, `find_marks`, `last_columns`, `put_words`, `with_neighbors`, `spread_colors` | `planes_words`, `planes_rows`, `planes_copied`, `planes_columns`, `planes_put`, `planes_marks_of`, `planes_spread` |
| [gif-reader.c](../native/gif-reader.c): `look_up`, `blend`, `put_group`, `draw_colors_group`, `draw_colors`, `draw_group`, `restore_group`, `draw_index_group`, `all_equal`, `draw_four_groups`, `draw_indices`, `draw_index_ends`, `restore_index_group`, `clear_some`, `clear_span`, `same_colors`, `write_colors` | `gif_groups`, `gif_ends`, `gif_picture`, `gif_blend`, `gif_restore`, `gif_indices`, `gif_index_ends`, `gif_restore_indices`, `gif_same` |
| [jpeg-bits.h](../native/jpeg-bits.h): `code_length`, `copy_group` | `jpeg_code_length`, `jpeg_changes`, `jpeg_bytes` |
| [jpeg-coefficients.h](../native/jpeg-coefficients.h): `fill_few`, `add_few`, `read_slot`, `read_slots` | `jpeg_few`, `jpeg_slots` |
| [jpeg-lanes.h](../native/jpeg-lanes.h): `fetch_group`, `not_plain`, `odd_value`, `strange_changes`, `sum_changes` | `jpeg_fetched`, `jpeg_odd`, `jpeg_value`, `jpeg_changes` |
| [jpeg-pixels.h](../native/jpeg-pixels.h): `too_strong`, `samples`, `store_rows`, `inverse_1`, `inverse_2`, `pass_4`, `inverse_4`, `pass_6`, `transpose_6`, `inverse_6`, `finish_half`, `half_8`, `half_low`, `pass_8`, `transpose_8`, `passes_low`, `inverse_8`, `enlarge`, `green`, `to_bgra`, `gray_to_bgra`, `interleave_row`, `ink_row` | `jpeg_reduce`, `jpeg_row`, `jpeg_six_row`, `jpeg_six`, `jpeg_block`, `jpeg_enlarge`, `jpeg_color`, `jpeg_join`, `jpeg_ink` |
| [jpeg-reader.c](../native/jpeg-reader.c): `running_sums`, `color_sums`, `store_fours`, `strength_of`, `inverse_row` | `jpeg_averages`, `jpeg_row`, `jpeg_six_row`, `jpeg_strength`, `jpeg_strong` |
| [jpeg-steps.h](../native/jpeg-steps.h): `entry_of`, `fill_steps`, `copy_steps` | `jpeg_filled`, `jpeg_steps` |
| [jpeg-writer.c](../native/jpeg-writer.c): `load_now`, `all_ones`, `whole_row`, `is_filled`, `halved_rows`, `on_white`, `put_on_white`, `transform_down`, `divided`, `transform_across`, `transpose`, `columns_of`, `levels_of`, `strengths_of`, `quarter_of`, `to_bytes`, `store_levels`, `is_flat`, `find_levels`, `mark_large`, `strengths_behind`, `values_of`, `losses`, `reach`, `find_fourth`, `are_ends`, `first_kinds`, `last_kinds`, `mean_kinds`, `store_pairs`, `mean_tokens` | `jpeg_samples`, `jpeg_halves`, `jpeg_strengths`, `jpeg_behind`, `jpeg_values`, `jpeg_losses`, `jpeg_levels`, `jpeg_large`, `jpeg_white`, `jpeg_fourth`, `jpeg_first`, `jpeg_last`, `jpeg_means` |
| [lanczos.c](../native/lanczos.c): `repeat_weights` | `resize_repeated` |
| [marks.c](../native/marks.c): `join_eight` | `marks_join` |
| [planes.c](../native/planes.c): `sum_rows`, `sum_columns`, `add_columns`, `convert_row`, `turn_rows` | `planes_down`, `planes_across`, `planes_range`, `planes_turn` |
| [png-reader.c](../native/png-reader.c): `put_4`, `put_16`, `load_pixel`, `paeth`, `guess_from`, `wide_order`, `any_raw`, `predicts_above`, `copy_pixels`, `pair_up`, `copy_pair`, `undo_two_rows`, `guess_rows`, `step_down`, `next_pixels`, `copy_below`, `climb`, `four_steps`, `undo_four_rows`, `four_mixed_rows`, `chain_up`, `chained_row`, `unfiltered_row`, `row_below`, `put_sums`, `sum_up`, `row_behind`, `predict_pixels`, `samples_below`, `next_indices`, `few_colors`, `put_few_colors`, `four_colors`, `put_colors`, `look_up_16`, `sample_pixels`, `nearest_levels`, `deep_pixels`, `hide_four`, `hide_colors`, `differ`, `describe_rows`, `canvas_opaque` | `png_rows`, `png_alpha` |
| [png-writer.c](../native/png-writer.c): `all_opaque`, `all_gray`, `measure_rows`, `pack_indexes`, `half_sum`, `paeth`, `filtered`, `filter_pixels`, `write_filtered`, `fill_filtered`, `copy_pixels`, `filter_sub`, `filter_up`, `filter_average`, `filter_paeth` | `png_plain`, `png_filtered`, `png_packed` |
| [repeats.h](../native/repeats.h): `chunk_differs` | `resize_chunk`, `resize_areas`, `resize_prefix`, `resize_patch` |
| [resize.c](../native/resize.c): `column`, `column_in_order`, `half4`, `half_opaque`, `half_clear`, `add_rows`, `dot_rows`, `add_clear`, `row_kind`, `added_pixel`, `finish_columns`, `note_changes`, `dot_rows_2`, `dot_rows_4`, `dot_rows_6`, `dot_rows_8` | `resize_finish`, `resize_areas`, `resize_prefix`, `resize_patch`, `resize_half`, `resize_add`, `resize_group`, `resize_dots`, `resize_add_clear`, `resize_add_clear_again`, `resize_kind`, `resize_place` |
| [sharp-colors.h](../native/sharp-colors.h): `tones_of`, `add_neighbours`, `sum_squares`, `weigh_shades`, `tints_from`, `in_levels`, `stronger_of`, `rough_strength`, `neighbours_of`, `mix_tints`, `luminance_of`, `shown_with`, `brightness_of`, `other_tint` | `lossy_import`, `jpeg_halves`, `lossy_squares`, `lossy_single`, `lossy_tints`, `lossy_other_tint`, `jpeg_tints`, `jpeg_other_tint`, `lossy_stronger`, `lossy_mixed`, `lossy_rest`, `jpeg_rest`, `jpeg_brightness`, `lossy_brightness` |
| [shrink.c](../native/shrink.c): `no_changes`, `seen_color`, `put`, `end_row`, `bounds`, `copy_canvas_row`, `put_marked`, `put_last`, `sum_lanes`, `common_bits`, `change_of`, `change_of_rows`, `add_neighbors`, `change_of_pairs`, `sum_changes`, `video_change`, `video_of`, `most_video`, `limits_of`, `sums_too_far`, `distance`, `light_change`, `add_pairs`, `has_line`, `any_too_far`, `means_of`, `means_too_far`, `is_seen`, `tints_of`, `other_tints`, `clear_pairs`, `uneven_columns`, `update_group`, `last_unmarked`, `add_marks`, `mixed_from`, `spread_tints`, `pixels_at`, `half4`, `halve_canvas_row`, `add_canvas_row`, `add_few_rows`, `column_sums`, `canvas_column`, `clean`, `average_four`, `average_canvas_row`, `add_index_rows` | `shrink_copy`, `shrink_half`, `shrink_half_indices`, `shrink_finish`, `shrink_areas`, `shrink_seen`, `shrink_marks`, `shrink_line`, `shrink_unmarked`, `shrink_colors`, `shrink_add` |
| [simd.h](../native/simd.h): `kept`, `fine_operand` | most of them |
| [strips.c](../native/strips.c): `widen`, `add_colors`, `add_products`, `add_four_products`, `add_block_products`, `rounded_products`, `join_blocks`, `all_opaque`, `add_blocks`, `pack_four`, `pack_rows`, `pack_if_opaque`, `packed_colors`, `times_opaque`, `packed_columns`, `wide_sums`, `wide_columns`, `wide_strip`, `wide_clear_strip`, `join_lines`, `opaque_pixels`, `opaque_strip`, `clear_strip`, `same_sixteen`, `compare_rows`, `start_sums` | `resize_widen`, `resize_blocks`, `resize_pack`, `resize_packed`, `resize_wide`, `resize_sum`, `resize_copy`, `resize_same`, `resize_differ`, `resize_start` |
| [svg/effects.c](../native/svg/effects.c): `two_pixels`, `three_times`, `sum_across`, `keep_row`, `halve_rows`, `double_rows`, `weigh_rows`, `spread_row`, `join_four`, `alphas_of`, `join_pixel`, `join_row` | `svg_across`, `svg_down`, `svg_spread`, `svg_joined` |
| [svg/paint.c](../native/svg/paint.c): `fade_four`, `over_four`, `add_over`, `levels`, `paint_four`, `paint_rest`, `paint_same`, `paint_row`, `next_change`, `last_change`, `clip_run`, `divide`, `translucent`, `make_straight`, `make_multiplied` | `svg_row`, `svg_over`, `svg_clipped`, `svg_multiplied`, `svg_change`, `svg_straight` |
| [tiff-lzw.c](../native/tiff-lzw.c): `next_codes`, `entries_of` | `tiff_codes` |
| [tiff-pixels.c](../native/tiff-pixels.c): `rgb_row`, `gray_row`, `few_colors_row`, `cmyk_row` | `tiff_row` |
| [tiff-reader.c](../native/tiff-reader.c): `join_vectors` | `tiff_planes` |
| [tiff-samples.c](../native/tiff-samples.c): `unpack`, `sum_pixels`, `sum_vectors`, `sum_words`, `narrowed`, `narrow_words`, `join_reals` | `tiff_unpacked`, `tiff_summed`, `tiff_joined`, `tiff_summed_words`, `tiff_narrowed` |
| [vp8/block.h](../native/vp8/block.h): `forward_pass`, `forward`, `large_classes`, `complete_large`, `places`, `put_symbols`, `levels_of`, `put_large`, `put_block` | `lossy_forward`, `lossy_symbols`, `lossy_categories`, `lossy_quantize` |
| [vp8/draw.h](../native/vp8/draw.h): `keep_changes`, `transform_block`, `spread_first`, `transform_blocks`, `change_block`, `predict_large`, `predicted`, `sum_sides`, `draw_large`, `draw_colors`, `draw_block`, `draw_small`, `last_column`, `keep_sides` | `lossy_decoded`, `lossy_changes`, `lossy_drawn`, `lossy_small`, `lossy_small_block`, `lossy_sides` |
| [vp8/encoder.c](../native/vp8/encoder.c): `dc_then_ac`, `set_matrix`, `set_least`, `least_error`, `set_steps`, `columns_of`, `widen_light`, `widen_colors`, `store_light`, `store_colors`, `uneven_groups`, `import_single`, `import_opaque`, `import_colors`, `import_planes`, `add_lanes4`, `squares`, `score_submodes`, `least_score`, `right_pixels`, `sum16`, `large_edges`, `clamp_pixels`, `square`, `large_errors`, `large_prediction`, `best_of_four`, `residual`, `edge_of`, `surround`, `put_sides`, `put_levels`, `put_strong_levels`, `pixels_of`, `edge_mean` | `lossy_steps`, `lossy_import`, `lossy_single`, `lossy_submode`, `lossy_errors`, `lossy_edges`, `lossy_large`, `lossy_mean`, `lossy_choice`, `lossy_forward`, `lossy_quantize`, `lossy_rebuilt` |
| [vp8/inverse.h](../native/vp8/inverse.h): `inverse_pass`, `differences`, `reconstruct` | `lossy_block`, `lossy_decoded`, `lossy_changes`, `lossy_rebuilt` |
| [vp8/pixels.c](../native/vp8/pixels.c): `sums`, `spread`, `levels`, `put_colored`, `put_pixels`, `end_sums`, `put_row` | `lossy_pixels` |
| [vp8/predict.h](../native/vp8/predict.h): `smooth_edge`, `predict_dc`, `predict_tm`, `predict_mode`, `predict_small`, `bottom_row` | `lossy_small`, `lossy_small_block`, `lossy_prediction`, `lossy_submode`, `lossy_sides`, `lossy_edges` |
| [vp8/smooth.h](../native/vp8/smooth.h): `smoothing_of`, `difference`, `largest_step`, `look_at_seam`, `eighth`, `smooth_inner`, `smooth_outer`, `smooth_lines`, `turn`, `turn_block`, `turn_half`, `turn_brightness`, `turn_colors`, `load_columns`, `store_columns`, `put_plain`, `put_smoothed` | `lossy_limits`, `lossy_seam`, `lossy_placed`, `lossy_columns`, `lossy_turned` |
| [vp8/tokens.h](../native/vp8/tokens.h): `stretched`, `split`, `put_answers`, `place_of`, `make_small`, `make_large` | `lossy_answers`, `lossy_answers2`, `lossy_put` |
| [vp8l-any.c](../native/vp8l-any.c): `spread`, `average`, `halved`, `gradient`, `half_gradient`, `difference`, `nearer`, `less_green`, `rest`, `beside`, `is_opaque`, `predict_left`, `predict_above`, `predict_average`, `predict_nearer`, `predict_gradient`, `predict_half`, `less_related`, `relate_tile`, `limited`, `sum16`, `survey_tile`, `equal_pixels`, `less_green_row`, `less_green_all`, `rest_of` | `lossless_items`, `lossless_tile`, `lossless_surveyed`, `lossless_green`, `lossless_rest`, `lossless_related`, `lossless_equal` |
| [vp8l-colors.c](../native/vp8l-colors.c): `crossed`, `reordered`, `with_green`, `changed`, `first_step`, `take_green`, `subtract_colors`, `add_green`, `sixteen_numbers`, `few_colors`, `many_colors`, `few_levels`, `keep_green` | `lossless_crossed`, `lossless_green_added`, `lossless_green_only`, `lossless_subtracted`, `lossless_palette`, `lossless_levels`, `lossless_kept` |
| [vp8l-predict.c](../native/vp8l-predict.c): `difference`, `half`, `predicted`, `pixels`, `add_left_pixels`, `add_row_above`, `transpose`, `slanted`, `copy_steps`, `four_steps`, `wave`, `copy_pixel`, `undo_tiles` | `lossless_predicted` |
| [vp8l-symbols.c](../native/vp8l-symbols.c): `load_vector`, `store_vector`, `repeat_part`, `changes`, `color_changes` | `lossless_repeated`, `lossless_changes` |
| [vp8l-writer.c](../native/vp8l-writer.c): `compare_bytes`, `compare_pixels` | `lossless_mask` |
| [vp8l.c](../native/vp8l.c): `equal_bytes`, `less_gradient`, `filter_row`, `join_indices`, `spread_indices` | `lossless_length`, `lossless_filtered`, `lossless_join`, `lossless_spread` |
| [webp.c](../native/webp.c): `is_opaque`, `copy_alpha`, `keep_same`, `visible_alpha`, `load_word`, `store_marked`, `copy_changed`, `change_words` | `webp_opaque`, `webp_alpha`, `webp_same`, `webp_visible`, `webp_changed`, `webp_painted` |

## Compared with exact models

These tests run with random inputs. Where the code is in assembly, there is also
a [proof](../native/test/twins.mjs) that it does the same as the C code next to it,
which sanitizers can check.

| Functions | Test | What it compares with |
| --- | --- | --- |
| [drawn.h](../native/drawn.h): `draw_marked`, `clear_marked` | [drawn.c](../native/test/drawn.c) | A model that draws and marks one pixel after another |
| [svg/effects.c](../native/svg/effects.c): `parts_of`, `pixel_of`, `between`, `solid`, `straight_parts`, `mix_row`, `map_row`, `sum_matrix`, `sum_row`, `join_sums`, `corner`, `mixed`, `noise_at`, `noise_pixel`, `light_at`<br>[svg/paint.c](../native/svg/paint.c): `to_pixel`, `color_at`, `linear_row`, `sample_picture` | [effects.c](../native/test/effects.c) | The definitions of filters, gradients and reduced pictures in floating point, for noise the program in the specification |
| [gif-lzw.h](../native/gif-lzw.h): `lzw_codes`, `lzw_places`, `lzw_one`, `lzw_special`, `lzw_repeat`<br>[gif-reader.c](../native/gif-reader.c): `video_colors`, `set_words`, `write_words`, `use_word_palette` | [gif.c](../native/test/gif.c) | Animations of random frames, whose canvases are known |
| [gif-planes.c](../native/gif-planes.c): `pair_rows` | [gif-planes.c](../native/test/gif-planes.c) | Averages of the exact colors in floating point, and the blocks that differ |
| [jpeg-bits.h](../native/jpeg-bits.h): `copy_input`<br>[jpeg-lanes.h](../native/jpeg-lanes.h): `lanes_changes`<br>[jpeg-reader.c](../native/jpeg-reader.c): `skip_scan`, `list_zeros`<br>[jpeg-steps.h](../native/jpeg-steps.h): `fill_table`, `no_first` | [jpeg.c](../native/test/jpeg.c) | The coefficients that libjpeg-turbo reads, and the exact samples |
| [jpeg-levels.h](../native/jpeg-levels.h): `row_to_layer`<br>[jpeg-repack.c](../native/jpeg-repack.c): `add_bytes` | [jpeg-repack.c](../native/test/jpeg-repack.c) | Files of all kinds of JPEG: libjpeg-turbo has to read the same pixels from the repacked ones |
| [jpeg-writer.c](../native/jpeg-writer.c): `find_tints`, `sharpen`, `halves_of`, `farther_halves`, `has_mixed_groups`, `has_strong_colors`, `beyond_bytes`, `pushed_levels`, `keep_large`, `gray_means`, `find_edges`, `waves_back`, `sum_of`, `values_behind`, `add_squares`, `file_waves`, `waves_behind`, `square_stays`, `push_behind`, `find_groups`, `list_groups`, `list_low_levels`, `list_own`, `find_kinds`, `add_reversed` | [jpeg-writer.c](../native/test/jpeg-writer.c) | The exact transform of the pixels, with the coefficients that libjpeg-turbo reads. For uneven colors, a plain model of `sharp-colors.h` |
| [changes.h](../native/changes.h): `changes`<br>[vp8l.c](../native/vp8l.c): `match_near`, `index_sixteen`, `nearest_color`<br>[vp8l-writer.c](../native/vp8l-writer.c): `find_symbols`<br>[vp8l-any.c](../native/vp8l-any.c): `survey_row`, `none`, `write_joined`, `find_copy`, `look_up`, `note_range`, `weigh_group`, `predict_and_count`, `predicted_color`, `survey_all` | [lossless.c](../native/test/lossless.c) | The pixels that the decoder of libwebp reads, and the changes of colors, one pixel after the other |
| [vp8l-any.c](../native/vp8l-any.c): `prediction`, `predict_part`, `bits_left`, `sum8`, `bits_of_modes`, `survey_quarters`, `split_colors`, `related_part`, `bits_of_red`, `bits_of_blue` | [predict.c](../native/test/predict.c) | Predictions, one pixel after the other as in RFC 9649, and about how many bits is left of each |
| [webp-near.c](../native/webp-near.c): `edges_of`, `run_end`, `count_row`, `sums_of`, `reach_of`, `keep_shade`, `nearest`, `merge_shades`, `square_of`, `above`, `change_row`, `edges_at`, `count_alphas`, `is_sloping`, `move_alphas` | [webp-near.c](../native/test/webp-near.c) | Plain code for each pixel, its neighbours, all colors, and each square: which ones change, how far, and to what |
| [look.c](../native/look.c): `all_of`, `sum_of`, `turn`, `squares_of_waves`, `add_losses`, `logarithm`, `bytes_at`, `load_pixels`, `load_plane`, `load_planes`, `halve`, `turn_rows`, `roughness`, `add_square`, `add_means` | [look.c](../native/test/look.c) | Plain code with the definition of the cosine transform, for each number that the guess of a quality is made of |
| [unseen.c](../native/unseen.c): `values_from`, `seen_bits`, `unseen_row`<br>[marks.c](../native/marks.c): `add_squares`, `four_from`, `all_of`, `add_colors`<br>[alpha-mask.c](../native/alpha-mask.c): `find_changes` | [unseen.c](../native/test/unseen.c) | Plain code for each square, and the alpha that the decoder of libwebp reads |
| [sharp-colors.h](../native/sharp-colors.h): `tones_of_pixels`, `farther`, `seen_tones`, `farther_seen`, `farther_beside`, `exact_roots`, `rounded`, `roots_of`, `strength_of`, `tints_of`, `four_times`, `tints_of_two`, `seen_tints_of`, `tints_around`, `without_hidden`, `shown_with_colors`, `right_light`, `right_light_of_row`, `right_row`, `seen_row`<br>[vp8/coder.h](../native/vp8/coder.h): `code_single`, `prepare_entries`, `code_step`, `merge_pairs`, `code_unit`, `advance_slowly`, `write_units`, `expand`<br>[vp8/encoder.c](../native/vp8/encoder.c): `sum_quarters`, `sum_lanes`, `quarter_means`, `add_shares`, `colors_of`, `clear_rows`, `most_beside`, `load_around`, `surrounded`, `most_alpha`, `weights_of_seen`, `weighted`, `store_clear_light`, `store_clear_colors`, `fill_means`, `fill_touching`, `import_clear`, `forward_block`, `guess_modes`, `compare_modes`, `choose_mode`, `code_block`, `code_split`, `code_cheapest_split`, `keep_split`, `code_averages`, `code_large`, `try_colors`, `code_chroma`, `put_submodes`, `put_blocks`, `code_macroblock`, `find_groups`, `add_squares_of`, `load_channels`, `move_for`, `differs_beside`, `find_light`, `at_most`, `squares_of_moves`, `move_colors`, `move_light`, `sharpen`, `uneven_seen`, `opaque_around`, `opacity_of`, `find_seen_row`, `some_hidden`, `colors_of_groups`, `groups_of_colors`, `sharp_rows`, `sharpen_seen`, `load_pixels`, `tones_at`, `tones_beside`, `far_across`, `import_pixels`, `single_color`, `far_in_groups`, `differs_along`, `far_along`, `uneven_edges`, `leave_prediction`, `is_plain`, `samples_of`, `all_plain`, `is_flat`, `sum_of_color`, `needs_flat`, `worth_of` | [lossy.c](../native/test/lossy.c) | The pixels that the decoder of libwebp reads. They have to be those that the encoder predicts from. For pixels that aren't opaque, the exact mean of their colors, and next to transparent ones, the colors that they touch. For uneven colors, a plain model of `sharp-colors.h`, and there all sums of squares and all flat colors |
| [deflate-blocks.c](../native/deflate-blocks.c): `write_pairs`<br>[deflate-parts.c](../native/deflate-parts.c): `log_products`, `sum_of_lanes`, `bits_for`<br>[deflate.c](../native/deflate.c): `same_in_front`, `bytes_to_take`<br>[deflate-paths.c](../native/deflate-paths.c): `same_16`, `same_length`, `options_at`, `longer_option`, `cheapest`, `price_inside`, `choose_steps`<br>[png-writer.c](../native/png-writer.c): `find_colors`, `find_indices`, `same_row` | [png-models.c](../native/test/png-models.c) | Plain models of these functions |
| [checksums.c](../native/checksums.c): `crc_of`<br>[deflate-blocks.c](../native/deflate-blocks.c): `make_header`<br>[deflate.c](../native/deflate.c): `load_here`, `look_at`, `search`, `try_match`<br>[png-writer.c](../native/png-writer.c): `fill_rows`, `store_changed` | [png-writer.c](../native/test/png-writer.c) | The pixels that libpng reads, and the checksums of zlib-ng |
| [tiff-samples.c](../native/tiff-samples.c): `real_levels`, `narrow_reals`, `shorten_reals` | [samples.c](../native/test/samples.c) | The exact samples and colors, calculated one after the other |
| [shrink.c](../native/shrink.c): `mark_four` | [shrink.c](../native/test/shrink.c) | The pixels that differ, one after the other |
| [svg/document.c](../native/svg/document.c): `go_to`, `decode`, `suspicious`, `count_of`, `check_text`<br>[svg/outline.c](../native/svg/outline.c): `place_of`, `outline_bounds`<br>[svg/path.c](../native/svg/path.c): `read_point`<br>[svg/values.c](../native/svg/values.c): `usual_digits`, `values_of`, `read_items`, `read_number`<br>[svg/draw.c](../native/svg/draw.c): `is_mentioned` | [svg.c](../native/test/svg.c) | The exact areas of random shapes, the numbers that strtod() reads, places all along curves, and texts that are read one character after the other |
| [tiff-lzw.c](../native/tiff-lzw.c): `put_string`, `read_batches`<br>[tiff-rows.c](../native/tiff-rows.c): `packbits_rows` | [tiff.c](../native/test/tiff.c) | The pixels that were written with libtiff |
| [vp8/tokens.h](../native/vp8/tokens.h): `level_tables`, `read_quickly` | [vp8.c](../native/test/vp8.c) | The planes that libwebp reads, for random files with everything that VP8 has |
| [vp8l-codes.c](../native/vp8l-codes.c): `list_first`<br>[vp8l-symbols.c](../native/vp8l-symbols.c): `look_up_places`, `four_places`, `missing_colors`, `copy_and_remember` | [vp8l-reader.c](../native/test/vp8l-reader.c) | The pixels that the decoder of libwebp reads, from random files with everything that the format has |
| [over.h](../native/over.h): `over`, `over_four`<br>[vp8/pixels.c](../native/vp8/pixels.c): `own_colors`, `vp8_colored_pixels` | [webp.c](../native/test/webp.c) | The canvases of animations that libwebpdemux draws, and the exact colors of random samples in floating point |
| [lanczos.c](../native/lanczos.c): `lanczos`, `short_kernel`, `kernel_values`, `correct_ends`, `weigh_samples`, `lanczos_table` | [weights.c](../native/test/weights.c) | The kernels in floating point |
| [jpeg-wide.c](../native/jpeg-wide.c): `store`, `usual_samples` | [wide.c](../native/test/wide.c) | The sums of cosines in ITU-T T.81 |
| [zlib-reader.c](../native/zlib-reader.c): `sort_32`, `put_same`, `load_16`, `store_16`, `copy_short`, `store_twice`, `near_pattern`, `copy_near`, `put_token` | [zlib.c](../native/test/zlib.c) | The bytes that zlib-ng decompresses |

## Only copies

These copy bytes in the same order, or write a constant. The memory proofs show that
they write only where they may, but not what. Only tests compare the bytes.

| Functions | Test |
| --- | --- |
| [gif-lzw.h](../native/gif-lzw.h): `lzw_keep`, `lzw_add`, `lzw_load`, `lzw_store`, `lzw_copy_first`<br>[gif-reader.c](../native/gif-reader.c): `copy_some`, `clear_marks`, `mark_all` | [gif.c](../native/test/gif.c) |
| [jpeg-lanes.h](../native/jpeg-lanes.h): `clear_slots` | [jpeg.c](../native/test/jpeg.c) |
| [vp8/coder.h](../native/vp8/coder.h): `begin_lane`, `end_lane`, `end_partition` | [lossy.c](../native/test/lossy.c) |
| [svg/outline.c](../native/svg/outline.c): `pair_at`<br>[svg/path.c](../native/svg/path.c): `put_point` | [svg.c](../native/test/svg.c) |
| [tiff-lzw.c](../native/tiff-lzw.c): `copy_rest` | [tiff.c](../native/test/tiff.c) |
| [vp8l-codes.c](../native/vp8l-codes.c): `double_entries`, `fill_entries` | [vp8l-reader.c](../native/test/vp8l-reader.c) |
| [jpeg-wide.c](../native/jpeg-wide.c): `load` | [wide.c](../native/test/wide.c) |
| [zlib-reader.c](../native/zlib-reader.c): `copy_behind` | [zlib.c](../native/test/zlib.c) |

## Only a choice

These choose one of several ways to write a picture. A bad choice costs bytes or time,
or stores a drawing with losses that could have been stored without them. The code for
each way has a proof or a test of its own.

| Functions | What checks each way |
| --- | --- |
| [deflate.c](../native/deflate.c): `costs_around`, `most_common`, `costs_for`, `gains_of`, `limited`, `slots_of`, `remember_place`, `note_rows`, `best_known`, `match_beyond`, `add_found`, `scan` | They suggest places where the same bytes may have been before. `better_match` and `extend_match` compare them, and the memory proofs know that they are inside of the history. |
| [deflate-blocks.c](../native/deflate-blocks.c): `logs_of`, `entropy_of` | The fewest bits for some symbols in any code. If this were too high, a frame of an animation could get larger. |
| [png-writer.c](../native/png-writer.c): `pixel_bits`, `sum_of`, `plain_cost`, `best_filter` | Filters of rows. There is a proof for each of them, `png_filtered`. |
| [vp8l-any.c](../native/vp8l-any.c): `number_of`, `long_number`, `find_near`, `find_candidates` | Where the same pixels may have been before. `look_up`, `equal_pixels` and `equal_places` compare them. |
| [vp8l-any.c](../native/vp8l-any.c): `cheapest_way`, `sum4`, `fill_code`, `fill_costs`, `guessed_code`, `guessed_size`, `relate_colors` | What it may cost to write something, or factors between the colors of a tile. There is a proof for all factors, `lossless_related`. |
| [vp8/encoder.c](../native/vp8/encoder.c): `next_score`, `cost_of_levels`, `cost_of_large`, `guessed_cost`, `modes_to_try`, `guessed_large`, `is_drawn` | Estimated costs of modes. There are proofs for the predictions of each mode, `lossy_submode` and `lossy_prediction`. |
| [webp-choice.c](../native/webp-choice.c): `weights`, `sum_of_four`, `code_bits`, `is_like_left`, `survey_row`, `level_bits`, `square_bits`, `fill_square`, `square_seen`, `part`, `light`, `red_or_blue`, `green`, `light_bits`, `place_bits`, `places_bits`, `guess_seen`, `guess_lossy` | An estimate of which encoding to try. Tests cover both encoders. |
| [webp.c](../native/webp.c): `unlike`, `edges_of`, `row_work` | An estimate of whether to try a frame without losses, too, or only the pixels that change. Tests cover all of these ways. |
| [complete/codec.c](../native/complete/codec.c): `has_strong_colors` | Whether a photo is worth a second reading as pixels, for `colors: "fine"`. A test covers both ways. |
