# Прогон AID Language

**Результат — успех, код 0.**

- Начало 2026-12-29 12:05:10 UTC. Длительность 164.2 с.
- Исходники `83dab7d88fec2348ce2db9cfdc3296d2a7792cb5`.
- Хост Linux aarch64.

## Как повторить

```bash
python3 -B verify.py --portable --rust
```

## Окружение

| Инструмент | Версия |
|---|---|
| Python | 3.13.5 |
| rustc | rustc 1.100.1 (20ddd0171 2026-11-25) |
| cargo | cargo 1.100.1 (3acc79c0c 2026-11-05) |

## Проверки

- Запущено модульных тестов Python — 219.
- Пройдено тестов Cargo — 59.

## Сверка Rust с Python

| Набор | Rust | Программ | Совпало IR | Совпали отказы и координаты |
|---|---|---:|---:|---:|
| Ядро языка и протоколы | debug | 89514 | 7350 | 82164 |
| Ядро языка и протоколы | release | 89514 | 7350 | 82164 |
| Факты на рёбрах повторов | debug | 81 | 40 | 41 |
| Факты на рёбрах повторов | release | 81 | 40 | 41 |
| Битовые маски | debug | 192 | 8 | 184 |
| Битовые маски | release | 192 | 8 | 184 |

## Вывод

Пути проекта, клона ядра и временных каталогов сокращены.

```text
Linux aarch64 Python 3.13.5
Portable checks: frontend, IR, source model, diagnostics and slot protocols

$ python3 -B aidc.py raw examples/ipc.aid -o <temp>/ipc.ll
Fresh IR == verification/ipc.ll, sha256: ade7c4cbb6707486960f4abbda80af23f684c684bff134ca395fddc491718f74

Running tests/ (no skips allowed)
test_acquire_requires_effect (test_core.Negative.test_acquire_requires_effect) ... ok
test_ambiguous_status (test_core.Negative.test_ambiguous_status) ... ok
test_bad_index (test_core.Negative.test_bad_index) ... ok
test_bad_status (test_core.Negative.test_bad_status) ... ok
test_bool_guard (test_core.Negative.test_bool_guard) ... ok
test_bool_return (test_core.Negative.test_bool_return) ... ok
test_branch_leak (test_core.Negative.test_branch_leak) ... ok
test_call (test_core.Negative.test_call) ... ok
test_double_terminal (test_core.Negative.test_double_terminal) ... ok
test_duplicate_fn (test_core.Negative.test_duplicate_fn) ... ok
test_effect_on_scalar (test_core.Negative.test_effect_on_scalar) ... ok
test_empty (test_core.Negative.test_empty) ... ok
test_fake_success (test_core.Negative.test_fake_success) ... ok
test_false_refinement (test_core.Negative.test_false_refinement) ... ok
test_hidden_failure (test_core.Negative.test_hidden_failure) ... ok
test_implicit_destruction (test_core.Negative.test_implicit_destruction) ... ok
test_integer_as_bool (test_core.Negative.test_integer_as_bool) ... ok
test_junk_character (test_core.Negative.test_junk_character) ... ok
test_lost_branch (test_core.Negative.test_lost_branch) ... ok
test_missing_contract (test_core.Negative.test_missing_contract) ... ok
test_missing_end (test_core.Negative.test_missing_end) ... ok
test_missing_field (test_core.Negative.test_missing_field) ... ok
test_mix_widths (test_core.Negative.test_mix_widths) ... ok
test_no_read_effect (test_core.Negative.test_no_read_effect) ... ok
test_off_by_one (test_core.Negative.test_off_by_one) ... ok
test_out_of_range (test_core.Negative.test_out_of_range) ... ok
test_overflow (test_core.Negative.test_overflow) ... ok
test_overflow_constant (test_core.Negative.test_overflow_constant) ... ok
test_same_effects (test_core.Negative.test_same_effects) ... ok
test_shadowing (test_core.Negative.test_shadowing) ... ok
test_shift_const (test_core.Negative.test_shift_const) ... ok
test_shift_input (test_core.Negative.test_shift_input) ... ok
test_slot_as_view (test_core.Negative.test_slot_as_view) ... ok
test_slot_copy (test_core.Negative.test_slot_copy) ... ok
test_too_wide (test_core.Negative.test_too_wide) ... ok
test_twice (test_core.Negative.test_twice) ... ok
test_two_slots (test_core.Negative.test_two_slots) ... ok
test_underflow (test_core.Negative.test_underflow) ... ok
test_unknown_effect (test_core.Negative.test_unknown_effect) ... ok
test_unknown_identifier (test_core.Negative.test_unknown_identifier) ... ok
test_zero_width (test_core.Negative.test_zero_width) ... ok
test_acquire (test_core.Positive.test_acquire) ... ok
test_checked_ops (test_core.Positive.test_checked_ops) ... ok
test_ipc_edges (test_core.Positive.test_ipc_edges) ... ok
test_ipc_frozen_ir (test_core.Positive.test_ipc_frozen_ir) ... ok
test_other_edge (test_core.Positive.test_other_edge) ... ok
test_precedence_and_wrap (test_core.Positive.test_precedence_and_wrap) ... ok
test_read (test_core.Positive.test_read) ... ok
test_reject_bad_model_inputs (test_core.Positive.test_reject_bad_model_inputs) ... ok
test_ring_bytes (test_core.Positive.test_ring_bytes) ... ok
test_shift_range (test_core.Positive.test_shift_range) ... ok
test_stage_and_cancel (test_core.Positive.test_stage_and_cancel) ... ok
test_status_not_zero (test_core.Positive.test_status_not_zero) ... ok
test_cancel_after_acquire (test_core.Profiles.test_cancel_after_acquire) ... ok
test_context (test_core.Profiles.test_context) ... ok
test_reserved_symbol (test_core.Profiles.test_reserved_symbol) ... ok
test_wasm_check (test_core.Profiles.test_wasm_check) ... ok
test_checked_field_bounds (test_wire.WireTests.test_checked_field_bounds) ... ok
test_contextual_wire (test_wire.WireTests.test_contextual_wire) ... ok
test_exact_concept_example (test_wire.WireTests.test_exact_concept_example) ... ok
test_full_width_and_repeated_reserved (test_wire.WireTests.test_full_width_and_repeated_reserved) ... ok
test_invalid_access_and_pack (test_wire.WireTests.test_invalid_access_and_pack) ... ok
test_invalid_layouts (test_wire.WireTests.test_invalid_layouts) ... ok
test_out_of_range_parameters (test_wire.WireTests.test_out_of_range_parameters) ... ok
test_reference_roundtrip (test_wire.WireTests.test_reference_roundtrip) ... ok
test_reserved_zeroes_refine_bound (test_wire.WireTests.test_reserved_zeroes_refine_bound) ... ok
test_source_order_and_reserved_bits (test_wire.WireTests.test_source_order_and_reserved_bits) ... ok
test_all_capacities_and_wrap (test_queue.QueueTests.test_all_capacities_and_wrap) ... ok
test_completion_publication_order (test_queue.QueueTests.test_completion_publication_order) ... ok
test_distance_is_not_an_unbounded_reservation (test_queue.QueueTests.test_distance_is_not_an_unbounded_reservation) ... ok
test_invalid_capacity_never_reads_head (test_queue.QueueTests.test_invalid_capacity_never_reads_head) ... ok
test_removed_completion_field (test_queue.QueueTests.test_removed_completion_field) ... ok
test_wakeup_only_observes_low_bit (test_queue.QueueTests.test_wakeup_only_observes_low_bit) ... ok
test_negative_controls (test_queue.WakeupOrderTests.test_negative_controls) ... ok
test_ordered (test_queue.WakeupOrderTests.test_ordered) ... ok
test_cancel_code (test_flow.FlowTests.test_cancel_code) ... ok
test_check_does_not_render_ir (test_flow.FlowTests.test_check_does_not_render_ir) ... ok
test_checked_value_not_on_failure_edge (test_flow.FlowTests.test_checked_value_not_on_failure_edge) ... ok
test_cycle_or_join (test_flow.FlowTests.test_cycle_or_join) ... ok
test_domain_validation_is_local_and_preserves_full_reference_identity (test_flow.FlowTests.test_domain_validation_is_local_and_preserves_full_reference_identity) ... ok
test_index_guard_recomputed (test_flow.FlowTests.test_index_guard_recomputed) ... ok
test_invalid_graph_structure_fails_with_a_verifier_error (test_flow.FlowTests.test_invalid_graph_structure_fails_with_a_verifier_error) ... ok
test_invalid_layout_cannot_reach_the_emitter (test_flow.FlowTests.test_invalid_layout_cannot_reach_the_emitter) ... ok
test_live_slot_return (test_flow.FlowTests.test_live_slot_return) ... ok
test_lost_field (test_flow.FlowTests.test_lost_field) ... ok
test_missing_effect_and_wasm (test_flow.FlowTests.test_missing_effect_and_wasm) ... ok
test_no_definition_twice (test_flow.FlowTests.test_no_definition_twice) ... ok
test_numeric_equality_cannot_forge_a_typed_identity (test_flow.FlowTests.test_numeric_equality_cannot_forge_a_typed_identity) ... ok
test_orphan_or_duplicate_block (test_flow.FlowTests.test_orphan_or_duplicate_block) ... ok
test_pack_width_and_overlap (test_flow.FlowTests.test_pack_width_and_overlap) ... ok
test_publish_code (test_flow.FlowTests.test_publish_code) ... ok
test_repeated_field (test_flow.FlowTests.test_repeated_field) ... ok
test_reverify_before_lowering (test_flow.FlowTests.test_reverify_before_lowering) ... ok
test_shift_range_recomputed (test_flow.FlowTests.test_shift_range_recomputed) ... ok
test_unproven_arithmetic_after_swapped_edges (test_flow.FlowTests.test_unproven_arithmetic_after_swapped_edges) ... ok
test_valid_refs_do_not_format_diagnostics_on_the_fast_path (test_flow.FlowTests.test_valid_refs_do_not_format_diagnostics_on_the_fast_path) ... ok
test_whole_module_checked_before_first_emission (test_flow.FlowTests.test_whole_module_checked_before_first_emission) ... ok
test_branch_local_scalar_cannot_escape_through_rewritten_graph (test_joins.GraphJoinTests.test_branch_local_scalar_cannot_escape_through_rewritten_graph) ... ok
test_field_masks_and_jumps_recomputed (test_joins.GraphJoinTests.test_field_masks_and_jumps_recomputed) ... ok
test_malformed_phi (test_joins.GraphJoinTests.test_malformed_phi) ... ok
test_missing_repeated_or_misplaced_phi (test_joins.GraphJoinTests.test_missing_repeated_or_misplaced_phi) ... ok
test_shift_range_not_taken_from_one_arm (test_joins.GraphJoinTests.test_shift_range_not_taken_from_one_arm) ... ok
test_both_terminal_reject_following_code (test_joins.JoinTests.test_both_terminal_reject_following_code) ... ok
test_branch_local_names_expire (test_joins.JoinTests.test_branch_local_names_expire) ... ok
test_checked_success_has_its_own_predecessor (test_joins.JoinTests.test_checked_success_has_its_own_predecessor) ... ok
test_diamond_and_release (test_joins.JoinTests.test_diamond_and_release) ... ok
test_duplicate_after_join_and_incomplete_publish (test_joins.JoinTests.test_duplicate_after_join_and_incomplete_publish) ... ok
test_early_publish_and_cancel_do_not_rejoin (test_joins.JoinTests.test_early_publish_and_cancel_do_not_rejoin) ... ok
test_nested_diamonds_keep_lexical_state (test_joins.JoinTests.test_nested_diamonds_keep_lexical_state) ... ok
test_no_guard_or_checked_failure_fallthrough (test_joins.JoinTests.test_no_guard_or_checked_failure_fallthrough) ... ok
test_notify_example (test_joins.JoinTests.test_notify_example) ... ok
test_ranges_join_by_hull_and_keep_the_only_live_edge (test_joins.JoinTests.test_ranges_join_by_hull_and_keep_the_only_live_edge) ... ok
test_sequential_joins_do_not_duplicate_reads_or_lose_fields (test_joins.JoinTests.test_sequential_joins_do_not_duplicate_reads_or_lose_fields) ... ok
test_slot_identity_and_mask_must_agree_even_before_cancel (test_joins.JoinTests.test_slot_identity_and_mask_must_agree_even_before_cancel) ... ok
test_abi (test_receipt.ReceiptTests.test_abi) ... ok
test_contextual_identifiers (test_receipt.ReceiptTests.test_contextual_identifiers) ... ok
test_exact_cqe_or_retain_without_advancing (test_receipt.ReceiptTests.test_exact_cqe_or_retain_without_advancing) ... ok
test_graph_rechecks_receipt_independently (test_receipt.ReceiptTests.test_graph_rechecks_receipt_independently) ... ok
test_index_must_name_one_word_to_count (test_receipt.ReceiptTests.test_index_must_name_one_word_to_count) ... ok
test_intersection_on_live_edges (test_receipt.ReceiptTests.test_intersection_on_live_edges) ... ok
test_linear_exits_and_permissions (test_receipt.ReceiptTests.test_linear_exits_and_permissions) ... ok
test_model_rejects_bad_snapshots (test_receipt.ReceiptTests.test_model_rejects_bad_snapshots) ... ok
test_retained_arm_excluded_from_required_reads (test_receipt.ReceiptTests.test_retained_arm_excluded_from_required_reads) ... ok
test_bad_graph_resolution_or_swapped_phi (test_multiple.MultipleTests.test_bad_graph_resolution_or_swapped_phi) ... ok
test_checked_failure_and_multiple_early_exits (test_multiple.MultipleTests.test_checked_failure_and_multiple_early_exits) ... ok
test_declaration_and_disposition_failures (test_multiple.MultipleTests.test_declaration_and_disposition_failures) ... ok
test_explicit_partial_outcome (test_multiple.MultipleTests.test_explicit_partial_outcome) ... ok
test_receipt_reads_are_per_endpoint (test_multiple.MultipleTests.test_receipt_reads_are_per_endpoint) ... ok
test_release_order_and_unmodified_error (test_multiple.MultipleTests.test_release_order_and_unmodified_error) ... ok
test_shared_rows_rejected (test_multiple.MultipleTests.test_shared_rows_rejected) ... ok
test_two_slots_same_index_different_widths (test_multiple.MultipleTests.test_two_slots_same_index_different_widths) ... ok
test_closed_arithmetic_errors (test_records.TypeTests.test_closed_arithmetic_errors) ... ok
test_constants_in_types_and_expressions (test_records.TypeTests.test_constants_in_types_and_expressions) ... ok
test_empty_or_malformed_domains_do_not_enter_graph_proofs (test_records.TypeTests.test_empty_or_malformed_domains_do_not_enter_graph_proofs) ... ok
test_graph_cannot_change_types_or_layout (test_records.TypeTests.test_graph_cannot_change_types_or_layout) ... ok
test_invalid_module_declarations (test_records.TypeTests.test_invalid_module_declarations) ... ok
test_layout_and_padding (test_records.TypeTests.test_layout_and_padding) ... ok
test_model_and_retry (test_records.TypeTests.test_model_and_retry) ... ok
test_named_view_and_bad_field (test_records.TypeTests.test_named_view_and_bad_field) ... ok
test_nominal_domain_cannot_be_forged (test_records.TypeTests.test_nominal_domain_cannot_be_forged) ... ok
test_nominal_tags_and_explicit_extraction (test_records.TypeTests.test_nominal_tags_and_explicit_extraction) ... ok
test_specialization_checks_declarations_and_nominal_values (test_records.TypeTests.test_specialization_checks_declarations_and_nominal_values) ... ok
test_address_spaces_and_overflow (test_system_layout.SystemLayoutTests.test_address_spaces_and_overflow) ... ok
test_declared_layout_rules (test_system_layout.SystemLayoutTests.test_declared_layout_rules) ... ok
test_fixed_record_abi (test_system_layout.SystemLayoutTests.test_fixed_record_abi) ... ok
test_independent_layout_recheck (test_system_layout.SystemLayoutTests.test_independent_layout_recheck) ... ok
test_invalid_space_in_graph (test_system_layout.SystemLayoutTests.test_invalid_space_in_graph) ... ok
test_maximum_padding_and_name_collision (test_system_layout.SystemLayoutTests.test_maximum_padding_and_name_collision) ... ok
test_provenance_cannot_be_forged (test_system_layout.SystemLayoutTests.test_provenance_cannot_be_forged) ... ok
test_all_supported_limits (test_fusion.GuardTests.test_all_supported_limits) ... ok
test_cannot_optimize_an_invalid_source (test_fusion.GuardTests.test_cannot_optimize_an_invalid_source) ... ok
test_graph_contraction_and_reference (test_fusion.GuardTests.test_graph_contraction_and_reference) ... ok
test_linear_exits_cannot_be_folded (test_fusion.GuardTests.test_linear_exits_cannot_be_folded) ... ok
test_trailing_acquire_is_still_conditional (test_fusion.GuardTests.test_trailing_acquire_is_still_conditional) ... ok
test_unmatched_and_effectful_guards_are_preserved (test_fusion.GuardTests.test_unmatched_and_effectful_guards_are_preserved) ... ok
test_invalid_fused_type_or_bound (test_fusion.GuardValidationTests.test_invalid_fused_type_or_bound) ... ok
test_typed_but_changed_failure_or_continuation_is_rejected (test_fusion.GuardValidationTests.test_typed_but_changed_failure_or_continuation_is_rejected) ... ok
test_typed_but_changed_limit_is_rejected (test_fusion.GuardValidationTests.test_typed_but_changed_limit_is_rejected) ... ok
test_bindings_and_limits (test_specialize.SpecializationTests.test_bindings_and_limits) ... ok
test_cannot_mask_an_invalid_source_or_collide (test_specialize.SpecializationTests.test_cannot_mask_an_invalid_source_or_collide) ... ok
test_cli_writes_new_source_only (test_specialize.SpecializationTests.test_cli_writes_new_source_only) ... ok
test_every_capacity_and_arithmetic_edge (test_specialize.SpecializationTests.test_every_capacity_and_arithmetic_edge) ... ok
test_linear_arguments_stay_live (test_specialize.SpecializationTests.test_linear_arguments_stay_live) ... ok
test_name_and_effects_are_preserved (test_specialize.SpecializationTests.test_name_and_effects_are_preserved) ... ok
test_reject_edited_body_or_binding (test_specialize.SpecializationTests.test_reject_edited_body_or_binding) ... ok
test_difference_and_borrow_are_separate_sorts (test_proof.ProofTranslation.test_difference_and_borrow_are_separate_sorts) ... ok
test_no_access_to_sibling_definitions (test_proof.ProofTranslation.test_no_access_to_sibling_definitions) ... ok
test_no_silent_assumption_about_other_widths (test_proof.ProofTranslation.test_no_silent_assumption_about_other_widths) ... ok
test_packing_requires_constant_in_range_shifts (test_proof.ProofTranslation.test_packing_requires_constant_in_range_shifts) ... ok
test_pointer_is_only_a_load_source (test_proof.ProofTranslation.test_pointer_is_only_a_load_source) ... ok
test_strict_decoder (test_proof.ProofTranslation.test_strict_decoder) ... ok
test_cli_json_does_not_load_llvm (test_abi.AbiTests.test_cli_json_does_not_load_llvm) ... ok
test_contract_retains_full_u64 (test_abi.AbiTests.test_contract_retains_full_u64) ... ok
test_expanded_slot_in_middle (test_abi.AbiTests.test_expanded_slot_in_middle) ... ok
test_other_native_profiles (test_abi.AbiTests.test_other_native_profiles) ... ok
test_pointer_qualifiers (test_abi.AbiTests.test_pointer_qualifiers) ... ok
test_reject_c_conflict (test_abi.AbiTests.test_reject_c_conflict) ... ok
test_rust_alias_keeps_link_name (test_abi.AbiTests.test_rust_alias_keeps_link_name) ... ok
test_wire_ranges_and_wasm_pointer (test_abi.AbiTests.test_wire_ranges_and_wasm_pointer) ... ok
test_zero_arguments (test_abi.AbiTests.test_zero_arguments) ... ok
test_flow_filter (test_cli.CliTests.test_flow_filter) ... ok
test_json_is_for_errors (test_cli.CliTests.test_json_is_for_errors) ... ok
test_no_output_clobber_on_error (test_cli.CliTests.test_no_output_clobber_on_error) ... ok
test_reject_source_alias (test_cli.CliTests.test_reject_source_alias) ... ok
test_collection_does_not_create_partial_module (test_cli.CollectDiagnosticTests.test_collection_does_not_create_partial_module) ... ok
test_deep_input_has_a_structured_diagnostic (test_cli.CollectDiagnosticTests.test_deep_input_has_a_structured_diagnostic) ... ok
test_json_is_always_a_list_and_the_previous_output_survives (test_cli.CollectDiagnosticTests.test_json_is_always_a_list_and_the_previous_output_survives) ... ok
test_already_staged (test_cli.DiagnosticTests.test_already_staged) ... ok
test_false_branch_and_reversed_comparison (test_cli.DiagnosticTests.test_false_branch_and_reversed_comparison) ... ok
test_incomplete_block_after_let_points_to_opening_statement (test_cli.DiagnosticTests.test_incomplete_block_after_let_points_to_opening_statement) ... ok
test_missing_token_at_eof (test_cli.DiagnosticTests.test_missing_token_at_eof) ... ok
test_overflow_path (test_cli.DiagnosticTests.test_overflow_path) ... ok
test_path_does_not_include_sibling (test_cli.DiagnosticTests.test_path_does_not_include_sibling) ... ok
test_text_source_and_caret (test_cli.DiagnosticTests.test_text_source_and_caret) ... ok
test_wrapping_loses_bound (test_cli.DiagnosticTests.test_wrapping_loses_bound) ... ok
test_exact_spelling_span_and_unique_edit (test_cli.ProtocolDiagnosticTests.test_exact_spelling_span_and_unique_edit) ... ok
test_help_catalog_and_public_command (test_cli.ProtocolDiagnosticTests.test_help_catalog_and_public_command) ... ok
test_named_fields_and_order_positions (test_cli.ProtocolDiagnosticTests.test_named_fields_and_order_positions) ... ok
test_variants_and_nominal_type_notes (test_cli.ProtocolDiagnosticTests.test_variants_and_nominal_type_notes) ... ok
test_capture_handles_failure_and_preserves_old_file (test_report.ReportTests.test_capture_handles_failure_and_preserves_old_file) ... ok
test_failure_after_ir (test_report.ReportTests.test_failure_after_ir) ... ok
test_history_evidence_keeps_corpus_names_and_source_pairs (test_report.ReportTests.test_history_evidence_keeps_corpus_names_and_source_pairs) ... ok
test_includes_both_fusion_limit_series (test_report.ReportTests.test_includes_both_fusion_limit_series) ... ok
test_known_paths_are_shortened (test_report.ReportTests.test_known_paths_are_shortened) ... ok
test_live_totals_come_from_clean_guest_checks (test_report.ReportTests.test_live_totals_come_from_clean_guest_checks) ... ok
test_missing_git_does_not_assume_an_unversioned_directory (test_report.ReportTests.test_missing_git_does_not_assume_an_unversioned_directory) ... ok
test_postconditions_are_counted_separately (test_report.ReportTests.test_postconditions_are_counted_separately) ... ok
test_summary_is_based_on_recorded_events (test_report.ReportTests.test_summary_is_based_on_recorded_events) ... ok
test_untrusted_output_stays_in_code_block (test_report.ReportTests.test_untrusted_output_stays_in_code_block) ... ok
test_examples (test_retry_facts.RetryEdges.test_examples) ... ok
test_graph_rechecks_each_test (test_retry_facts.RetryEdges.test_graph_rechecks_each_test) ... ok
test_graph_rechecks_version_and_store (test_retry_facts.RetryEdges.test_graph_rechecks_version_and_store) ... ok
test_independent_observations (test_retry_facts.RetryEdges.test_independent_observations) ... ok
test_normal_and_exhausted (test_retry_facts.RetryEdges.test_normal_and_exhausted) ... ok
test_sample_checked_addition (test_retry_facts.RetryEdges.test_sample_checked_addition) ... ok
test_cell_facts_are_not_last_uses_of_a_temporary (test_liveness.LivenessTests.test_cell_facts_are_not_last_uses_of_a_temporary) ... ok
test_predicate_dependencies_cross_block_boundaries (test_liveness.LivenessTests.test_predicate_dependencies_cross_block_boundaries) ... ok
test_retired_name_is_still_defined (test_liveness.LivenessTests.test_retired_name_is_still_defined) ... ok
test_scaling_and_identical_ir (test_liveness.LivenessTests.test_scaling_and_identical_ir) ... ok

----------------------------------------------------------------------
Ran 219 tests in 9.491s

OK

$ python3 -B verification/protocol.py
PASS bounded slot language: 8190 traces, 22 accepted (6 publish, 16 cancel), 8168 rejected
PASS branching slots: 25725 programs, 225 accepted, 25500 rejected, 450 paths executed
PASS CFG joins: 27783 programs, 329 accepted, 27454 rejected, 658 paths executed, 26 phi values
PASS receipt joins: 11664 programs, 2951 accepted, 8713 rejected, 5902 paths executed
PASS ordered resources: 6144 programs, 912 accepted, 5232 rejected, 160 releases

$ python3 -B verification/rust_frontend.py
   Compiling aidc v0.1.0 (<project>)
    Finished `test` profile [unoptimized + debuginfo] target(s) in 40.96s
     Running unittests rust/lib.rs (target/debug/build/aidc/e2f885d531fa03b6/out/aidc-e2f885d531fa03b6)

running 11 tests
test post::tests::chronological_sites_keep_global_positions_and_stop_at_siblings ... ok
test post::tests::constant_reads_observe_the_latest_store_through_aliases ... ok
test post::tests::dynamic_index_keeps_every_choice_and_one_observation ... ok
test post::tests::known_indices_name_exactly_the_selected_word ... ok
test solver::tests::adapter_keeps_the_unknown_claim_and_rejects_an_unrelated_index ... ok
test solver::tests::contextual_cost_counts_repeated_references_without_expanding_the_term ... ok
test solver::tests::dependency_depth_does_not_count_parallel_products_or_repeated_operands ... ok
test solver::tests::embedded_adapter_cannot_relabel_or_truncate_a_failure ... ok
test solver::tests::indexed_history_uses_the_bitvector_tactic_without_overriding_products ... ok
test solver::tests::native_model_has_exact_word_sizes_and_structure ... ok
test solver::tests::select_product_strategy_before_solving_and_keep_join_priority ... ok

test result: ok. 11 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 1.00s

     Running unittests rust/main.rs (target/debug/build/aidc/b71ba3c77a3de4e6/out/aidc_rs-b71ba3c77a3de4e6)

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

     Running tests/frontend.rs (target/debug/build/aidc/41408acfa8960ac6/out/frontend-41408acfa8960ac6)

running 41 tests
test all_64_fields_are_required ... ok
test bounded_range_and_mutable_joins ... ok
test call_limits_precede_proofs_and_survive_discarded_scopes ... ok
test cli_preserves_existing_files_on_failure ... ok
test constants_are_checked_and_enums_remain_nominal ... ok
test contracts_reject_invalid_types_before_solving ... ok
test deeply_nested_contracts_and_constants_are_diagnostics ... ok
test diagnostic_span_notes_and_spelling_are_public ... ok
test distinct_module_names_and_private_implementation ... ok
test evaluation_order_survives_wire_packing ... ok
test every_limit_in_both_word_sizes ... ok
test exhaustive_and_lazy_when ... ok
test explicit_offsets_and_address_domains ... ok
test fuse_only_three_matching_guards ... ok
test history_operators_require_a_postcondition_and_a_signal ... ok
test ipc_and_wire_use_the_frozen_decoder ... ok
test join_intersects_read_sets_and_excludes_retained_arm ... ok
test joins_keep_only_dominating_names_and_live_ranges ... ok
test joins_merge_values_without_merging_slot_identity ... ok
test keep_going_collects_independent_errors_only ... ok
test lexical_positions_and_literal_limits ... ok
test library_line_endings_match_the_cli_for_comments_and_diagnostics ... ok
test loan_names_are_not_scalar_requirements ... ok
test move_and_borrows_preserve_identity ... ok
test nested_and_checked_joins_have_real_predecessors ... ok
test nested_block_and_expression_budgets_are_independent ... ok
test nested_input_limits_are_diagnostics ... ok
test no_write_before_cancel_and_release_last ... ok
test only_fully_observed_receipts_can_be_consumed ... ok
test ordinary_bounds_handle_min_and_max ... ok
test private_functions_and_non_recursive_calls ... ok
test retry_edges_are_original_predicates ... ok
test retry_requires_a_limit_and_an_explicit_failure_path ... ok
test rv64_uses_signed_extension_for_calls_only ... ok
test slots_and_signals_are_not_wasm_values ... ok
test terminal_when_fallback_uses_the_same_ir_as_a_guard ... ok
test two_independent_field_masks_and_phis ... ok
test typed_record_dispatch_and_release_order ... ok
test value_class_evidence_is_path_local ... ok
test wire_rejects_bad_layout_and_truncation ... ok
test wrong_resource_paths ... ok

test result: ok. 41 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.25s

     Running tests/one_shot.rs (target/debug/build/aidc/927135283744434f/out/one_shot-927135283744434f)

running 7 tests
test burst_of_old_signals_stays_on_retired_objects ... ok
test delivery_wins_or_cancel_is_too_early ... ok
test expired_senders_cannot_be_rebound_as_waiters ... ok
test foreign_ring_and_corrupt_cancelled_cqe_cannot_retire_the_wait ... ok
test matching_two_requests_requires_teardown ... ok
test quota_dup_and_full_queue_fail_before_publication ... ok
test same_row_and_mask_out_of_order_late_reply ... ok

test result: ok. 7 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.02s

   Doc-tests aidc

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

    Finished `dev` profile [unoptimized + debuginfo] target(s) in 0.07s
   Compiling aidc v0.1.0 (<project>)
    Finished `release` profile [optimized] target(s) in 35.13s
PASS bounded slot language: 8190 traces, 22 accepted (6 publish, 16 cancel), 8168 rejected
PASS branching slots: 25725 programs, 225 accepted, 25500 rejected, 450 paths executed
PASS CFG joins: 27783 programs, 329 accepted, 27454 rejected, 658 paths executed, 26 phi values
PASS receipt joins: 11664 programs, 2951 accepted, 8713 rejected, 5902 paths executed
PASS ordered resources: 6144 programs, 912 accepted, 5232 rejected, 160 releases
PASS debug: 89514 cases, 7350 identical IR, 82164 identical codes and positions (43 error codes)
PASS release: 89514 cases, 7350 identical IR, 82164 identical codes and positions (43 error codes)
PASS Rust CLI: frozen IPC IR

$ python3 -B verification/retry_contracts.py --rust
PASS retry edges: 81 cases, {'OK': 40, 'E16': 7, 'E24': 15, 'E34': 1, 'E91': 16, 'E94': 1, 'E13': 1}
PASS debug: 81 cases, 40 identical IR, 41 identical codes and positions (6 error codes)
PASS release: 81 cases, 40 identical IR, 41 identical codes and positions (6 error codes)
PASS retry bit masks: 192 cases, {'OK': 8, 'E24': 184}
PASS debug: 192 cases, 8 identical IR, 184 identical codes and positions (1 error codes)
PASS release: 192 cases, 8 identical IR, 184 identical codes and positions (1 error codes)

PASS: portable checks
```
