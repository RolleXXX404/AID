# Прогон AID Language

**Результат — ошибка, код 1.**

- Начало 2027-01-01 13:31:08 UTC. Длительность 2483.2 с.
- Исходники `8ab922e8c3ff5e8fd66a228e39317266d6a58828`.
- Хост Linux aarch64.
- AID Core `029271e23f08f4e0363bcae946bce5f2f9e3bf10`.

## Как повторить

```bash
python3 -B verify.py --rust --cross --qemu --uefi --live --specialized --modular --aid-core ../aid-core
```

## Окружение

| Инструмент | Версия |
|---|---|
| Python | 3.13.5 |
| LLVM | 19.1.7 |
| libz3 | 4.13.3.0 |
| cc | cc (Debian 14.2.0-19) 14.2.0 |
| nm | GNU nm (GNU Binutils for Debian) 2.44 |
| node | v22.24.0 |
| z3 | Z3 version 4.13.3 - 64 bit |
| rustc | rustc 1.100.1 (20ddd0171 2026-11-25) |
| cargo | cargo 1.100.1 (3acc79c0c 2026-11-05) |
| clang-19 | Debian clang version 19.1.7 (3+b1) |
| ld.lld | Debian LLD 19.1.7 (compatible with GNU linkers) |
| wasm-ld | Debian LLD 19.1.7 |
| qemu-riscv64 | qemu-riscv64 version 10.0.13 (Debian 1:10.0.13+ds-0+deb13u1) |
| qemu-x86_64 | qemu-x86_64 version 10.0.13 (Debian 1:10.0.13+ds-0+deb13u1) |
| qemu-aarch64 | qemu-aarch64 version 10.0.13 (Debian 1:10.0.13+ds-0+deb13u1) |
| qemu-system-aarch64 | QEMU emulator version 10.0.13 (Debian 1:10.0.13+ds-0+deb13u1) |

## Проверки

- Запущено модульных тестов Python — 1085.
- Пройдено тестов Cargo — 120.
- В корпусе постусловий принято 49 из 163 программ. Доказано условий — 160. Найдено ложных условий — 34, неопределённых выражений — 14, статических ошибок — 66.
- Проверка истории acquire. Повторено условий — 92, независимых представлений SMT-LIB — 2.
- В 144 парах с условиями и без них совпали ABI вызовов, IR, ассемблер и объекты ELF. Цели — aarch64, riscv64, x86_64.
- Запросов о расхождении с результатом UNSAT — 340. Обнаружено контрольных ошибок SAT — 30.

## Сверка Rust с Python

| Набор | Rust | Программ | Совпало IR | Совпали отказы и координаты |
|---|---|---:|---:|---:|
| Ядро языка и протоколы | debug | 92820 | 7576 | 85244 |
| Ядро языка и протоколы | release | 92820 | 7576 | 85244 |
| Факты на рёбрах повторов | debug | 86 | 43 | 43 |
| Факты на рёбрах повторов | release | 86 | 43 | 43 |
| Битовые маски | debug | 192 | 8 | 184 |
| Битовые маски | release | 192 | 8 | 184 |
| Контракты | debug | 163 | 49 | 114 |
| Контракты | release | 163 | 49 | 114 |
| Замены токенов в контрактах | debug | 5922 | 47 | 5875 |
| Замены токенов в контрактах | release | 5922 | 47 | 5875 |
| Системные программы | debug | 3811 | 1609 | 2202 |
| Системные программы | release | 3811 | 1609 | 2202 |
| Исходный пример повтора | debug | 6 | 1 | 5 |
| Исходный пример повтора | release | 6 | 1 | 5 |
| История acquire | debug | 165 | 62 | 103 |
| История acquire | release | 165 | 62 | 103 |
| event_order | debug | 63 | 31 | 32 |
| event_order | release | 63 | 31 | 32 |
| fusion | release | 96 | 96 | 0 |
| Короткое замыкание | debug | 480 | 480 | 0 |
| Короткое замыкание | release | 480 | 480 | 0 |
| Сохранённые условия · u32 | debug | 3072 | 417 | 2655 |
| Сохранённые условия · u32 | release | 3072 | 417 | 2655 |
| Сохранённые условия · u64 | debug | 3072 | 417 | 2655 |
| Сохранённые условия · u64 | release | 3072 | 417 | 2655 |
| Сохранённые условия · i32 | debug | 3888 | 463 | 3425 |
| Сохранённые условия · i32 | release | 3888 | 463 | 3425 |
| Сохранённые условия · i64 | debug | 3888 | 463 | 3425 |
| Сохранённые условия · i64 | release | 3888 | 463 | 3425 |
| Сохранённые условия · смешанные типы | debug | 6000 | 267 | 5733 |
| Сохранённые условия · смешанные типы | release | 6000 | 267 | 5733 |
| Сохранённые условия · логические операнды | debug | 12000 | 1425 | 10575 |
| Сохранённые условия · логические операнды | release | 12000 | 1425 | 10575 |
| Сохранённые условия · логические операнды | debug | 10000 | 5000 | 5000 |
| Сохранённые условия · логические операнды | release | 10000 | 5000 | 5000 |
| Слияния CFG | release | 39447 | 3280 | 36167 |

## Подтверждённые загрузки EL0

| Загрузка | Уровень | Гранула | vCPU | Сравнений IPC | Проверок init |
|---|---|---|---:|---:|---:|
| direct | A0 | 4K | 1 | 262144 | 604 |
| direct | A0 | 4K | 2 | 262144 | 615 |

## Живые кольца AID Core

| Загрузка | Уровень | vCPU | Заявки SQ | Ответы CQ | Пробуждения |
|---|---|---:|---:|---:|---:|
| direct | A0 | 1 | 5179 | 5179 | 3 |
| direct | A0 | 2 | 5179 | 5179 | 1 |

После каждого запуска ядро подтвердило `rings=0`, `polls=0` и `user_leaked=0`.

Для N = 8 зафиксировано 8258 вызовов выбора строки SQ и 8260 вызовов выбора строки CQ в специализированном режиме.

При N = 8 выполнено 14 вызовов `observe_cq`. Готовых ответов — 6, исчерпаний четырёх попыток — 8.

Последний этап — `cargo aidctl run --release --cpu cortex-a53 --level a0 --smp 4 --timeout 300`.

## Вывод

Пути проекта, клона ядра и временных каталогов сокращены.

```text
Linux aarch64 Python 3.13.5
Checking LLVM library
LLVM 19.1.7

$ python3 -B aidc.py raw examples/ipc.aid -o <temp>/ipc.ll
Fresh IR == verification/ipc.ll, sha256: ade7c4cbb6707486960f4abbda80af23f684c684bff134ca395fddc491718f74

Running tests/ (no skips allowed)
test_cli_json_does_not_load_llvm (test_abi.AbiTests.test_cli_json_does_not_load_llvm) ... ok
test_contract_retains_full_u64 (test_abi.AbiTests.test_contract_retains_full_u64) ... ok
test_expanded_slot_in_middle (test_abi.AbiTests.test_expanded_slot_in_middle) ... ok
test_other_native_profiles (test_abi.AbiTests.test_other_native_profiles) ... ok
test_pointer_qualifiers (test_abi.AbiTests.test_pointer_qualifiers) ... ok
test_reject_c_conflict (test_abi.AbiTests.test_reject_c_conflict) ... ok
test_rust_alias_keeps_link_name (test_abi.AbiTests.test_rust_alias_keeps_link_name) ... ok
test_wire_ranges_and_wasm_pointer (test_abi.AbiTests.test_wire_ranges_and_wasm_pointer) ... ok
test_zero_arguments (test_abi.AbiTests.test_zero_arguments) ... ok
test_control_and_client_are_not_interchangeable (test_aid_core.GuestReports.test_control_and_client_are_not_interchangeable) ... ok
test_every_event_is_required (test_aid_core.GuestReports.test_every_event_is_required) ... ok
test_inconsistent_granule_or_cpu (test_aid_core.GuestReports.test_inconsistent_granule_or_cpu) ... ok
test_poll_details_survive_truncated_standard_output (test_aid_core.GuestReports.test_poll_details_survive_truncated_standard_output) ... $ cargo aidctl run
ok
test_success (test_aid_core.GuestReports.test_success) ... ok
test_uefi_requires_firmware_handoff_and_acpi (test_aid_core.GuestReports.test_uefi_requires_firmware_handoff_and_acpi) ... ok
test_wrong_machine_or_timeout (test_aid_core.GuestReports.test_wrong_machine_or_timeout) ... ok
test_wrong_order_or_duplicate (test_aid_core.GuestReports.test_wrong_order_or_duplicate) ... ok
test_wrong_origin (test_aid_core.GuestReports.test_wrong_origin) ... ok
test_boot_package (test_aid_core.IntegrationInputs.test_boot_package) ... ok
test_incompatible_ffi_rejected (test_aid_core.IntegrationInputs.test_incompatible_ffi_rejected) ... ok
test_known_instructions_and_negative_control (test_aid_core.IntegrationInputs.test_known_instructions_and_negative_control) ... ok
test_overlay_requires_expected_source (test_aid_core.IntegrationInputs.test_overlay_requires_expected_source) ... ok
test_wrong_target (test_aid_core.IntegrationInputs.test_wrong_target) ... ok
test_both_rails_signed_zero_and_subnormals (test_angles.AngleTests.test_both_rails_signed_zero_and_subnormals) ... ok
test_contract_rejections (test_angles.AngleTests.test_contract_rejections) ... ok
test_exact_polynomial_and_rounding_enclosure (test_angles.AngleTests.test_exact_polynomial_and_rounding_enclosure) ... ok
test_unrelated_value_contracts_cannot_certify_a_changed_function (test_angles.AngleTests.test_unrelated_value_contracts_cannot_certify_a_changed_function) ... ok
test_empty_external_report_cannot_hide_a_reference (test_audit.AuditTests.test_empty_external_report_cannot_hide_a_reference) ... ok
test_exact_native_profiles_retain_the_import_check (test_audit.AuditTests.test_exact_native_profiles_retain_the_import_check) ... ok
test_strong_and_weak_imports_are_never_closed (test_audit.AuditTests.test_strong_and_weak_imports_are_never_closed) ... ok
test_tool_error_and_truncated_headers_fail (test_audit.AuditTests.test_tool_error_and_truncated_headers_fail) ... ok
test_unknown_definitions_use_both_nm_checks (test_audit.AuditTests.test_unknown_definitions_use_both_nm_checks) ... ok
test_nested_phi_is_valid_for_all_native_profiles (test_backend.JoinBackendTests.test_nested_phi_is_valid_for_all_native_profiles) ... ok
test_no_spurious_phi_for_identical_values (test_backend.JoinBackendTests.test_no_spurious_phi_for_identical_values) ... ok
test_scalar_join_for_wasm (test_backend.JoinBackendTests.test_scalar_join_for_wasm) ... ok
test_atomic_lowering (test_backend.TestLLVMBackend.test_atomic_lowering) ... ok
test_bad_arguments (test_backend.TestLLVMBackend.test_bad_arguments) ... ok
test_invalid_ir (test_backend.TestLLVMBackend.test_invalid_ir) ... ok
test_ir_and_objects (test_backend.TestLLVMBackend.test_ir_and_objects) ... ok
test_native_pic (test_backend.TestLLVMBackend.test_native_pic) ... ok
test_o2_constant_folding (test_backend.TestLLVMBackend.test_o2_constant_folding) ... ok
test_pic_is_elf_only (test_backend.TestLLVMBackend.test_pic_is_elf_only) ... ok
test_relocation_free_wasm_fixture (test_backend.TestLLVMBackend.test_relocation_free_wasm_fixture) ... ok
test_wasm_atomic_rejected (test_backend.TestLLVMBackend.test_wasm_atomic_rejected) ... ok
test_counterexamples_preserve_exact_order (test_before.OrderTests.test_counterexamples_preserve_exact_order) ... ok
test_decisions (test_before.OrderTests.test_decisions) ... ok
test_order_is_verified_again_after_cfg_mutation (test_before.OrderTests.test_order_is_verified_again_after_cfg_mutation) ... ok
test_sc_control (test_before.OrderTests.test_sc_control) ... ok
test_abi_and_physical_loop (test_blocks.BlockTests.test_abi_and_physical_loop) ... ok
test_active_prefix (test_blocks.BlockTests.test_active_prefix) ... ok
test_decisions (test_blocks.BlockTests.test_decisions) ... ok
test_edit_cannot_alias_any_borrowed_row (test_blocks.BlockTests.test_edit_cannot_alias_any_borrowed_row) ... ok
test_graph_requires_row_column_and_read_right (test_blocks.BlockTests.test_graph_requires_row_column_and_read_right) ... ok
test_input_shape_and_loan (test_blocks.BlockTests.test_input_shape_and_loan) ... ok
test_large_loan_keeps_one_exact_argument (test_blocks.BlockTests.test_large_loan_keeps_one_exact_argument) ... ok
test_loan_cannot_alias_endpoint_storage (test_blocks.BlockTests.test_loan_cannot_alias_endpoint_storage) ... ok
test_nested_counterexample_and_event_width (test_blocks.BlockTests.test_nested_counterexample_and_event_width) ... ok
test_snapshot_normalization_preserves_other_inputs (test_blocks.BlockTests.test_snapshot_normalization_preserves_other_inputs) ... ok
test_abi_includes_only_typed_scalars (test_boolean.Boolean.test_abi_includes_only_typed_scalars) ... ok
test_decisions (test_boolean.Boolean.test_decisions) ... ok
test_independent_graph_rejects_noncanonical_data (test_boolean.Boolean.test_independent_graph_rejects_noncanonical_data) ... ok
test_loop_retry_and_terminal_disposition (test_boolean.Boolean.test_loop_retry_and_terminal_disposition) ... ok
test_model_parser_is_strict_per_symbol (test_boolean.Boolean.test_model_parser_is_strict_per_symbol) ... ok
test_outcome_codes_and_typed_assumptions (test_boolean.Boolean.test_outcome_codes_and_typed_assumptions) ... ok
test_solver_and_replay (test_boolean.Boolean.test_solver_and_replay) ... ok
test_truth_tables_calls_and_interpreter_types (test_boolean.Boolean.test_truth_tables_calls_and_interpreter_types) ... ok
test_typed_generation_admission_and_mutation (test_boolean.Boolean.test_typed_generation_admission_and_mutation) ... ok
test_buffer_abi_and_physical_extent (test_buffers.BufferTests.test_buffer_abi_and_physical_extent) ... ok
test_decisions (test_buffers.BufferTests.test_decisions) ... ok
test_definitions_and_missing_guarantees (test_buffers.BufferTests.test_definitions_and_missing_guarantees) ... ok
test_no_dense_fallback_in_independent_mode (test_buffers.BufferTests.test_no_dense_fallback_in_independent_mode) ... ok
test_no_dense_memory_or_quantifiers (test_buffers.BufferTests.test_no_dense_memory_or_quantifiers) ... ok
test_probe_aliases_written_index (test_buffers.BufferTests.test_probe_aliases_written_index) ... ok
test_replay_wrong_page_in_both_precisions (test_buffers.BufferTests.test_replay_wrong_page_in_both_precisions) ... ok
test_structural_budget_never_accepts_an_incomplete_formula (test_buffers.BufferTests.test_structural_budget_never_accepts_an_incomplete_formula) ... ok
test_summary_without_contents_forgets_only_its_destination (test_buffers.BufferTests.test_summary_without_contents_forgets_only_its_destination) ... ok
test_abi_flow_and_proofs_keep_the_same_input_during_emission (test_build.BuildTests.test_abi_flow_and_proofs_keep_the_same_input_during_emission) ... ok
test_bad_sections_and_bad_instructions (test_build.BuildTests.test_bad_sections_and_bad_instructions) ... ok
test_build_inputs_only_share_immutable_definitions (test_build.BuildTests.test_build_inputs_only_share_immutable_definitions) ... ok
test_build_rejects_metadata_drift_and_detached_copies (test_build.BuildTests.test_build_rejects_metadata_drift_and_detached_copies) ... ok
test_build_rejects_mixed_inputs_before_llvm (test_build.BuildTests.test_build_rejects_mixed_inputs_before_llvm) ... ok
test_c_name_conflict_does_not_discard_elf (test_build.BuildTests.test_c_name_conflict_does_not_discard_elf) ... ok
test_cli_preserves_input_bytes (test_build.BuildTests.test_cli_preserves_input_bytes) ... ok
test_failed_checks_leave_no_partial_output (test_build.BuildTests.test_failed_checks_leave_no_partial_output) ... ok
test_native_reports_match_checked_ir_and_actual_object (test_build.BuildTests.test_native_reports_match_checked_ir_and_actual_object) ... ok
test_normalized_line_endings_preserve_original_utf8 (test_build.BuildTests.test_normalized_line_endings_preserve_original_utf8) ... ok
test_output_is_reproducible_in_other_directories (test_build.BuildTests.test_output_is_reproducible_in_other_directories) ... ok
test_unknown_is_not_zero_stack (test_build.BuildTests.test_unknown_is_not_zero_stack) ... ok
test_wasm_is_relocatable_and_not_a_native_audit (test_build.BuildTests.test_wasm_is_relocatable_and_not_a_native_audit) ... ok
test_only_external_c_identifiers (test_c_names.HostedNames.test_only_external_c_identifiers) ... ok
test_public_signature_and_object_are_not_renamed (test_c_names.HostedNames.test_public_signature_and_object_are_not_renamed) ... ok
test_real_c11_client_and_cli (test_c_names.HostedNames.test_real_c11_client_and_cli) ... ok
test_cli_replays_only_same_filter_and_diagnostic (test_case_domain.Predicates.test_cli_replays_only_same_filter_and_diagnostic) ... ok
test_cutoffs_and_bad_inputs_do_not_pass (test_case_domain.Predicates.test_cutoffs_and_bad_inputs_do_not_pass) ... ok
test_each_reduction_respects_laws_before_comparison (test_case_domain.Predicates.test_each_reduction_respects_laws_before_comparison) ... ok
test_filters_on_generation_replay_and_reference (test_case_domain.Predicates.test_filters_on_generation_replay_and_reference) ... ok
test_types_and_ownership (test_case_domain.Predicates.test_types_and_ownership) ... ok
test_visibility_and_argument_order (test_case_domain.Predicates.test_visibility_and_argument_order) ... ok
test_workspaces_and_projected_buffers (test_case_domain.Predicates.test_workspaces_and_projected_buffers) ... ok
test_bfs_returns_executable_history_with_same_prefix (test_case_reachable.Reachability.test_bfs_returns_executable_history_with_same_prefix) ... ok
test_budget_and_invalid_model_never_claim_success (test_case_reachable.Reachability.test_budget_and_invalid_model_never_claim_success) ... ok
test_cli_rejects_replaced_prefix_or_option_drift (test_case_reachable.Reachability.test_cli_rejects_replaced_prefix_or_option_drift) ... ok
test_explicit_and_unreachable_admissible_inputs (test_case_reachable.Reachability.test_explicit_and_unreachable_admissible_inputs) ... ok
test_from_trace_rechecks_law_location_and_full_search (test_case_reachable.Reachability.test_from_trace_rechecks_law_location_and_full_search) ... ok
test_generated_cases_use_a_compact_parent_table_and_respect_ranges (test_case_reachable.Reachability.test_generated_cases_use_a_compact_parent_table_and_respect_ranges) ... ok
test_prefix_divergence_is_not_hidden_by_reduction (test_case_reachable.Reachability.test_prefix_divergence_is_not_hidden_by_reduction) ... ok
test_both_sources_are_bound_even_with_the_same_public_name (test_case_session.SessionInputs.test_both_sources_are_bound_even_with_the_same_public_name) ... ok
test_cli_replays_the_same_session_and_rejects_stale_output (test_case_session.SessionInputs.test_cli_replays_the_same_session_and_rejects_stale_output) ... ok
test_cuts_do_not_authorize_samples_or_skips (test_case_session.SessionInputs.test_cuts_do_not_authorize_samples_or_skips) ... ok
test_event_order_including_zero_and_repeated_states (test_case_session.SessionInputs.test_event_order_including_zero_and_repeated_states) ... ok
test_explicit_root_is_required (test_case_session.SessionInputs.test_explicit_root_is_required) ... ok
test_keep_a_shared_path_when_the_shortest_path_diverges (test_case_session.SessionInputs.test_keep_a_shared_path_when_the_shortest_path_diverges) ... ok
test_lost_reachability_after_reference_divergence (test_case_session.SessionInputs.test_lost_reachability_after_reference_divergence) ... ok
test_missing_evidence_and_conflicting_inputs (test_case_session.SessionInputs.test_missing_evidence_and_conflicting_inputs) ... ok
test_no_trust_in_a_suffix_even_after_an_earlier_difference (test_case_session.SessionInputs.test_no_trust_in_a_suffix_even_after_an_earlier_difference) ... ok
test_violation_is_valid_input_when_the_other_program_owns_the_journal (test_case_session.SessionInputs.test_violation_is_valid_input_when_the_other_program_owns_the_journal) ... ok
test_candidate_word_order_is_strict (test_cases.GeneratedCases.test_candidate_word_order_is_strict) ... ok
test_cli_witness_is_recomputed_and_typed (test_cases.GeneratedCases.test_cli_witness_is_recomputed_and_typed) ... ok
test_fixed_size_blocks_are_neutralized_not_shortened (test_cases.GeneratedCases.test_fixed_size_blocks_are_neutralized_not_shortened) ... ok
test_no_proof_from_a_sample_or_a_budget_cut (test_cases.GeneratedCases.test_no_proof_from_a_sample_or_a_budget_cut) ... ok
test_resource_dispositions_and_wrap (test_cases.GeneratedCases.test_resource_dispositions_and_wrap) ... ok
test_rewind_case_reduces_the_same_object_field (test_cases.GeneratedCases.test_rewind_case_reduces_the_same_object_field) ... ok
test_seed_domains_ranges_and_exact_replay (test_cases.GeneratedCases.test_seed_domains_ranges_and_exact_replay) ... ok
test_signals_preserve_reachability_and_order (test_cases.GeneratedCases.test_signals_preserve_reachability_and_order) ... ok
test_signed_float_zero_infinities_and_nan_class (test_cases.GeneratedCases.test_signed_float_zero_infinities_and_nan_class) ... ok
test_worker_group_and_signal_examples (test_cases.GeneratedCases.test_worker_group_and_signal_examples) ... ok
test_decisions (test_cell_evidence.CellEvidence.test_decisions) ... ok
test_proof_and_reached_variant (test_cell_evidence.CellEvidence.test_proof_and_reached_variant) ... ok
test_widened_or_reversed_guard_still_needs_an_arithmetic_proof (test_cell_evidence.CellEvidence.test_widened_or_reversed_guard_still_needs_an_arithmetic_proof) ... ok
test_failure_after_prefix_and_wrapping_accumulator (test_chunks.ChunkTests.test_failure_after_prefix_and_wrapping_accumulator) ... ok
test_independent_latch_checks (test_chunks.ChunkTests.test_independent_latch_checks) ... ok
test_intermediate_call_is_not_masked_by_the_last_step (test_chunks.ChunkTests.test_intermediate_call_is_not_masked_by_the_last_step) ... ok
test_nested_counters_and_partial_unroll (test_chunks.ChunkTests.test_nested_counters_and_partial_unroll) ... ok
test_one_representative_and_one_backedge (test_chunks.ChunkTests.test_one_representative_and_one_backedge) ... ok
test_programs (test_chunks.ChunkTests.test_programs) ... ok
test_flow_filter (test_cli.CliTests.test_flow_filter) ... ok
test_json_is_for_errors (test_cli.CliTests.test_json_is_for_errors) ... ok
test_no_output_clobber_on_error (test_cli.CliTests.test_no_output_clobber_on_error) ... ok
test_package_version_without_toolchain_or_input (test_cli.CliTests.test_package_version_without_toolchain_or_input) ... ok
test_pipe_source_to_inspection_and_execution (test_cli.CliTests.test_pipe_source_to_inspection_and_execution) ... ok
test_redirected_source_has_the_same_protection_as_a_named_input (test_cli.CliTests.test_redirected_source_has_the_same_protection_as_a_named_input) ... ok
test_reject_source_alias (test_cli.CliTests.test_reject_source_alias) ... ok
test_collection_does_not_create_partial_module (test_cli.CollectDiagnosticTests.test_collection_does_not_create_partial_module) ... ok
test_deep_input_has_a_structured_diagnostic (test_cli.CollectDiagnosticTests.test_deep_input_has_a_structured_diagnostic) ... ok
test_json_is_always_a_list_and_the_previous_output_survives (test_cli.CollectDiagnosticTests.test_json_is_always_a_list_and_the_previous_output_survives) ... ok
test_already_staged (test_cli.DiagnosticTests.test_already_staged) ... ok
test_boolean_expectations_name_the_source_type (test_cli.DiagnosticTests.test_boolean_expectations_name_the_source_type) ... ok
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
test_bypass_is_outside_the_contract (test_components.ComponentTest.test_bypass_is_outside_the_contract) ... ok
test_good_arguments_do_not_certify_the_fold (test_components.ComponentTest.test_good_arguments_do_not_certify_the_fold) ... ok
test_measurement_and_frame_conditions (test_components.ComponentTest.test_measurement_and_frame_conditions) ... ok
test_requirements_identify_the_bad_component_at_call_time (test_components.ComponentTest.test_requirements_identify_the_bad_component_at_call_time) ... ok
test_compact_bound_does_not_change_proof_or_code (test_computed_guards.ComputedTests.test_compact_bound_does_not_change_proof_or_code) ... ok
test_comparison_type_can_be_resolved_by_tools (test_computed_guards.ComputedTests.test_comparison_type_can_be_resolved_by_tools) ... ok
test_examples (test_computed_guards.ComputedTests.test_examples) ... ok
test_independent_graph_rejects_reversed_order (test_computed_guards.ComputedTests.test_independent_graph_rejects_reversed_order) ... ok
test_self_comparison_depends_on_definition (test_computed_guards.ComputedTests.test_self_comparison_depends_on_definition) ... ok
test_value_bounds_and_single_acquisition (test_computed_guards.ComputedTests.test_value_bounds_and_single_acquisition) ... ok
test_decisions (test_condition_flags.CapturedConditions.test_decisions) ... ok
test_explicit_and_implicit_captures_emit_the_same_code (test_condition_flags.CapturedConditions.test_explicit_and_implicit_captures_emit_the_same_code) ... ok
test_graph_uses_actual_branch_and_capture (test_condition_flags.CapturedConditions.test_graph_uses_actual_branch_and_capture) ... ok
test_last_proof_use_can_follow_the_last_runtime_use (test_condition_flags.CapturedConditions.test_last_proof_use_can_follow_the_last_runtime_use) ... ok
test_no_second_acquire (test_condition_flags.CapturedConditions.test_no_second_acquire) ... ok
test_requested_uses_cannot_create_a_predicate (test_condition_flags.CapturedConditions.test_requested_uses_cannot_create_a_predicate) ... ok
test_table_selection (test_condition_flags.CapturedConditions.test_table_selection) ... ok
test_examples (test_conversions.ConversionTests.test_examples) ... ok
test_fp_bounds_and_unchanged_rejection (test_conversions.ConversionTests.test_fp_bounds_and_unchanged_rejection) ... ok
test_guard_dominates_conversion_and_no_duplicate_observation (test_conversions.ConversionTests.test_guard_dominates_conversion_and_no_duplicate_observation) ... ok
test_integer_precision_and_undefined_contract (test_conversions.ConversionTests.test_integer_precision_and_undefined_contract) ... ok
test_partial_cast_in_a_loop_is_lazy (test_conversions.ConversionTests.test_partial_cast_in_a_loop_is_lazy) ... ok
test_witness_is_bound_to_both_operand_and_destination (test_conversions.ConversionTests.test_witness_is_bound_to_both_operand_and_destination) ... ok
test_consecutive_operators_and_partial_numbers_keep_their_boundaries (test_core.LexerTests.test_consecutive_operators_and_partial_numbers_keep_their_boundaries) ... ok
test_division_after_a_comment_has_its_own_column (test_core.LexerTests.test_division_after_a_comment_has_its_own_column) ... ok
test_illegal_character_stops_lazy_scan_at_its_own_column (test_core.LexerTests.test_illegal_character_stops_lazy_scan_at_its_own_column) ... ok
test_positions_include_comments_blank_lines_and_final_whitespace (test_core.LexerTests.test_positions_include_comments_blank_lines_and_final_whitespace) ... ok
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
test_batch_boundaries_preserve_bytes_and_global_order (test_corpus_batches.CorpusBatches.test_batch_boundaries_preserve_bytes_and_global_order) ... ok
test_invalid_budget_or_empty_input (test_corpus_batches.CorpusBatches.test_invalid_budget_or_empty_input) ... ok
test_malformed_or_late_answers_stop_the_whole_suite (test_corpus_batches.CorpusBatches.test_malformed_or_late_answers_stop_the_whole_suite) ... ok
test_paired_profiles_must_differ (test_corpus_batches.CorpusBatches.test_paired_profiles_must_differ) ... ok
test_paired_runs_have_one_barrier_per_complete_batch (test_corpus_batches.CorpusBatches.test_paired_runs_have_one_barrier_per_complete_batch) ... ok
test_associativity_comments_and_no_implicit_checks (test_division.DivisionTests.test_associativity_comments_and_no_implicit_checks) ... ok
test_checked_ir_and_actual_results (test_division.DivisionTests.test_checked_ir_and_actual_results) ... ok
test_contract_undefined_is_not_false (test_division.DivisionTests.test_contract_undefined_is_not_false) ... ok
test_existing_functions_with_the_same_spelling (test_division.DivisionTests.test_existing_functions_with_the_same_spelling) ... ok
test_graph_cannot_divide_on_the_wrong_edge (test_division.DivisionTests.test_graph_cannot_divide_on_the_wrong_edge) ... ok
test_intervals_cover_every_small_pair (test_division.DivisionTests.test_intervals_cover_every_small_pair) ... ok
test_linearity_and_repeat (test_division.DivisionTests.test_linearity_and_repeat) ... ok
test_positive_and_negative_controls (test_division.DivisionTests.test_positive_and_negative_controls) ... ok
test_examples_are_not_positional (test_doc_examples.GuideTests.test_examples_are_not_positional) ... ok
test_summary_cannot_drop_a_word_and_prefix_cannot_be_weakened (test_doc_examples.GuideTests.test_summary_cannot_drop_a_word_and_prefix_cannot_be_weakened) ... ok
test_decisions (test_edit_blocks.EditBlocks.test_decisions) ... ok
test_dynamic_prefix_and_unchanged_input (test_edit_blocks.EditBlocks.test_dynamic_prefix_and_unchanged_input) ... ok
test_independent_graph_rejects_bad_offsets_and_types (test_edit_blocks.EditBlocks.test_independent_graph_rejects_bad_offsets_and_types) ... ok
test_observer_preserves_field_even_when_values_are_local (test_edit_blocks.EditBlocks.test_observer_preserves_field_even_when_values_are_local) ... ok
test_offsets_alignment_and_abi (test_edit_blocks.EditBlocks.test_offsets_alignment_and_abi) ... ok
test_row_aliases_and_negation (test_edit_blocks.EditBlocks.test_row_aliases_and_negation) ... ok
test_wrong_word_detected_in_the_last_row (test_edit_blocks.EditBlocks.test_wrong_word_detected_in_the_last_row) ... ok
test_artifacts_match_every_standalone_emitter (test_emit_bundle.SharedBackendTests.test_artifacts_match_every_standalone_emitter) ... ok
test_clone_failure_does_not_publish_partial_artifacts (test_emit_bundle.SharedBackendTests.test_clone_failure_does_not_publish_partial_artifacts) ... ok
test_llvm_rejects_bad_inputs_before_clone (test_emit_bundle.SharedBackendTests.test_llvm_rejects_bad_inputs_before_clone) ... ok
test_optimize_once_and_verify_before_emission (test_emit_bundle.SharedBackendTests.test_optimize_once_and_verify_before_emission) ... ok
test_parallel_consumers_and_pic (test_emit_bundle.SharedBackendTests.test_parallel_consumers_and_pic) ... ok
test_rv64_clone_never_changes_an_operand (test_emit_bundle.SharedBackendTests.test_rv64_clone_never_changes_an_operand) ... ok
test_rv64_loop_uses_the_same_schedule_for_one_or_both_consumers (test_emit_bundle.SharedBackendTests.test_rv64_loop_uses_the_same_schedule_for_one_or_both_consumers) ... ok
test_wasm_does_not_change_native_dispatch_or_add_relocations (test_emit_bundle.SharedBackendTests.test_wasm_does_not_change_native_dispatch_or_add_relocations) ... ok
test_callee_empty_range_cannot_authorize_false_postcondition (test_families.FamilyTests.test_callee_empty_range_cannot_authorize_false_postcondition) ... ok
test_confirmation_is_separate (test_families.FamilyTests.test_confirmation_is_separate) ... ok
test_exact_failing_index_and_lazy_definedness (test_families.FamilyTests.test_exact_failing_index_and_lazy_definedness) ... ok
test_examples (test_families.FamilyTests.test_examples) ... ok
test_many_ordered_selections_bound_only_preprocessing (test_families.FamilyTests.test_many_ordered_selections_bound_only_preprocessing) ... ok
test_matches_claims_and_code (test_families.FamilyTests.test_matches_claims_and_code) ... ok
test_no_variable_capture_or_edits_in_spec (test_families.FamilyTests.test_no_variable_capture_or_edits_in_spec) ... ok
test_specialization_proves_original_and_both_expanded_clauses (test_families.FamilyTests.test_specialization_proves_original_and_both_expanded_clauses) ... ok
test_incorrect_permutation_and_missing_effect (test_filter512.SpectrumTests.test_incorrect_permutation_and_missing_effect) ... ok
test_scatter_reference_matches_page_gather (test_filter512.SpectrumTests.test_scatter_reference_matches_page_gather) ... ok
test_cli_rechecks_claims_and_rejects_modified_file (test_finite.AidModels.test_cli_rechecks_claims_and_rejects_modified_file) ... ok
test_disabled_writes_and_stale_status (test_finite.AidModels.test_disabled_writes_and_stale_status) ... ok
test_spec_does_not_hide_state_or_unknown_fields (test_finite.AidModels.test_spec_does_not_hide_state_or_unknown_fields) ... ok
test_verified_local_steps_can_violate_a_global_law (test_finite.AidModels.test_verified_local_steps_can_violate_a_global_law) ... ok
test_all_4096_three_state_transition_tables (test_finite.FiniteModels.test_all_4096_three_state_transition_tables) ... ok
test_budget_is_unknown_and_never_implicit_success (test_finite.FiniteModels.test_budget_is_unknown_and_never_implicit_success) ... ok
test_hidden_edge_into_seen_state_and_damaged_traces (test_finite.FiniteModels.test_hidden_edge_into_seen_state_and_damaged_traces) ... ok
test_initial_states_and_shallower_deadlocks_take_priority (test_finite.FiniteModels.test_initial_states_and_shallower_deadlocks_take_priority) ... ok
test_shape_and_callbacks_must_be_explicit (test_finite.FiniteModels.test_shape_and_callbacks_must_be_explicit) ... ok
test_fresh_cli_reproduction_detects_changed_graph_or_policy (test_finite_graph.ActionModels.test_fresh_cli_reproduction_detects_changed_graph_or_policy) ... ok
test_graph_policy_and_unsigned_extremes (test_finite_graph.ActionModels.test_graph_policy_and_unsigned_extremes) ... ok
test_hidden_and_wrong_domains_and_modes (test_finite_graph.ActionModels.test_hidden_and_wrong_domains_and_modes) ... ok
test_policy_failure_does_not_change_the_search (test_finite_graph.ActionModels.test_policy_failure_does_not_change_the_search) ... ok
test_public_tickets_example (test_finite_graph.ActionModels.test_public_tickets_example) ... ok
test_qualified_visible_enum_and_raw_command (test_finite_graph.ActionModels.test_qualified_visible_enum_and_raw_command) ... ok
test_exactly_once_even_when_a_successor_was_seen (test_finite_graph.ObserverTests.test_exactly_once_even_when_a_successor_was_seen) ... ok
test_failed_checks_are_observable_but_no_partial_graph_is_exposed (test_finite_graph.ObserverTests.test_failed_checks_are_observable_but_no_partial_graph_is_exposed) ... ok
test_graph_against_all_three_vertex_tables (test_finite_graph.ObserverTests.test_graph_against_all_three_vertex_tables) ... ok
test_no_recursion_on_long_policy_and_unrestricted_graph (test_finite_graph.ObserverTests.test_no_recursion_on_long_policy_and_unrestricted_graph) ... ok
test_parent_links_and_directed_cycles (test_finite_graph.ObserverTests.test_parent_links_and_directed_cycles) ... ok
test_policy_against_exhaustive_simulation (test_finite_graph.ObserverTests.test_policy_against_exhaustive_simulation) ... ok
test_recovery_visits_each_state_once_without_replaying_steps (test_finite_graph.ObserverTests.test_recovery_visits_each_state_once_without_replaying_steps) ... ok
test_cli_fresh_session_and_exact_replay (test_finite_session.Journal.test_cli_fresh_session_and_exact_replay) ... ok
test_earliest_failure_must_be_last_and_shrinking_is_checked (test_finite_session.Journal.test_earliest_failure_must_be_last_and_shrinking_is_checked) ... ok
test_multiple_roots_require_explicit_selection (test_finite_session.Journal.test_multiple_roots_require_explicit_selection) ... ok
test_reject_frame_errors_even_after_the_viewing_position (test_finite_session.Journal.test_reject_frame_errors_even_after_the_viewing_position) ... ok
test_selected_model_and_readers_are_never_loaded_from_input (test_finite_session.Journal.test_selected_model_and_readers_are_never_loaded_from_input) ... ok
test_successful_prefix_is_distinct_from_closure (test_finite_session.Journal.test_successful_prefix_is_distinct_from_closure) ... ok
test_all_failure_classes_and_multiple_starts (test_finite_session.Sequences.test_all_failure_classes_and_multiple_starts) ... ok
test_explicit_run_checks_every_occurrence_of_each_edge (test_finite_session.Sequences.test_explicit_run_checks_every_occurrence_of_each_edge) ... ok
test_local_reduction_against_all_single_deletions (test_finite_session.Sequences.test_local_reduction_against_all_single_deletions) ... ok
test_no_success_from_budget_cut_in_a_trial (test_finite_session.Sequences.test_no_success_from_budget_cut_in_a_trial) ... ok
test_preserve_last_action_even_when_another_one_can_also_fail (test_finite_session.Sequences.test_preserve_last_action_even_when_another_one_can_also_fail) ... ok
test_decisions (test_flag_identity.FlagIdentities.test_decisions) ... ok
test_different_names_are_not_repeated_flags (test_flag_identity.FlagIdentities.test_different_names_are_not_repeated_flags) ... ok
test_identical_ir_for_plain_condition_and_result (test_flag_identity.FlagIdentities.test_identical_ir_for_plain_condition_and_result) ... ok
test_independent_acquire_is_never_an_identity (test_flag_identity.FlagIdentities.test_independent_acquire_is_never_an_identity) ... ok
test_repeat_limit_and_order_survive (test_flag_identity.FlagIdentities.test_repeat_limit_and_order_survive) ... ok
test_choice_precision_help_is_specific_to_decimal_branches (test_floating.FloatTests.test_choice_precision_help_is_specific_to_decimal_branches) ... ok
test_examples (test_floating.FloatTests.test_examples) ... ok
test_exceptions_and_nonfusion (test_floating.FloatTests.test_exceptions_and_nonfusion) ... ok
test_floating_model_is_not_an_unsigned_interval (test_floating.FloatTests.test_floating_model_is_not_an_unsigned_interval) ... ok
test_fp_precondition_and_profile_boundary (test_floating.FloatTests.test_fp_precondition_and_profile_boundary) ... ok
test_ir_types_and_isolation (test_floating.FloatTests.test_ir_types_and_isolation) ... ok
test_json_rounds_directly_at_the_boundary (test_floating.FloatTests.test_json_rounds_directly_at_the_boundary) ... ok
test_literal_boundaries_and_negative_zero (test_floating.FloatTests.test_literal_boundaries_and_negative_zero) ... ok
test_logic_and_unknown (test_floating.FloatTests.test_logic_and_unknown) ... ok
test_replay_nan_and_signed_zero (test_floating.FloatTests.test_replay_nan_and_signed_zero) ... ok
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
test_alternating_assignment_is_only_a_search_hint (test_fp_addresses.AddressProofs.test_alternating_assignment_is_only_a_search_hint) ... ok
test_equal_subscripts_do_not_need_new_smt_inputs (test_fp_addresses.AddressProofs.test_equal_subscripts_do_not_need_new_smt_inputs) ... ok
test_later_step_preserves_the_complement_and_separates_coefficients (test_fp_addresses.AddressProofs.test_later_step_preserves_the_complement_and_separates_coefficients) ... ok
test_record_field_in_hint_does_not_authorize_an_early_stop (test_fp_addresses.AddressProofs.test_record_field_in_hint_does_not_authorize_an_early_stop) ... ok
test_stale_value_rejected_after_call (test_fp_addresses.AddressProofs.test_stale_value_rejected_after_call) ... ok
test_decisions (test_fp_exits.ExitTests.test_decisions) ... ok
test_different_quotients_and_single_failing_denominator (test_fp_exits.ExitTests.test_different_quotients_and_single_failing_denominator) ... ok
test_failure_written_then_replayed (test_fp_exits.ExitTests.test_failure_written_then_replayed) ... ok
test_numerical_contract_is_erased_and_unknown_blocks (test_fp_exits.ExitTests.test_numerical_contract_is_erased_and_unknown_blocks) ... ok
test_permutation_and_register_use_cannot_confirm_fp (test_fp_packed.FloatingEvidence.test_permutation_and_register_use_cannot_confirm_fp) ... ok
test_require_named_float_lanes_in_ir_and_bytes (test_fp_packed.FloatingEvidence.test_require_named_float_lanes_in_ir_and_bytes) ... ok
test_scalar_fp_exemption_does_not_apply_to_protocol_procedures (test_fp_packed.FloatingEvidence.test_scalar_fp_exemption_does_not_apply_to_protocol_procedures) ... ok
test_target_features_and_wrong_metadata (test_fp_packed.FloatingEvidence.test_target_features_and_wrong_metadata) ... ok
test_target_profile_and_explicit_scalar_control (test_fp_packed.FloatingEvidence.test_target_profile_and_explicit_scalar_control) ... ok
test_direct_and_grouped (test_fp_pointwise.PointwiseTests.test_direct_and_grouped) ... ok
test_entry_checks_and_false_root_claim (test_fp_pointwise.PointwiseTests.test_entry_checks_and_false_root_claim) ... ok
test_exact_equations_and_limiting_congruences (test_fp_pointwise.PointwiseTests.test_exact_equations_and_limiting_congruences) ... ok
test_exact_ieee_predicates_and_exhaustive_split (test_fp_pointwise.PointwiseTests.test_exact_ieee_predicates_and_exhaustive_split) ... ok
test_incomplete_premises_never_reach_the_solver (test_fp_pointwise.PointwiseTests.test_incomplete_premises_never_reach_the_solver) ... ok
test_no_retry_after_unknown (test_fp_pointwise.PointwiseTests.test_no_retry_after_unknown) ... ok
test_numeric_guards_with_counter_invariants (test_fp_pointwise.PointwiseTests.test_numeric_guards_with_counter_invariants) ... ok
test_premises_preserve_every_counterexample_in_each_group (test_fp_pointwise.PointwiseTests.test_premises_preserve_every_counterexample_in_each_group) ... ok
test_scalar_quotient_search_covers_inputs_outside_every_hint (test_fp_pointwise.PointwiseTests.test_scalar_quotient_search_covers_inputs_outside_every_hint) ... ok
test_scoped_unknown_keeps_entry_and_query_index (test_fp_pointwise.PointwiseTests.test_scoped_unknown_keeps_entry_and_query_index) ... ok
test_signed_zeros_infinities_and_nan_in_ordered_conditions (test_fp_pointwise.PointwiseTests.test_signed_zeros_infinities_and_nan_in_ordered_conditions) ... ok
test_strict_finiteness_of_all_bit_patterns (test_fp_pointwise.PointwiseTests.test_strict_finiteness_of_all_bit_patterns) ... ok
test_strict_order_for_arbitrary_ieee_words (test_fp_pointwise.PointwiseTests.test_strict_order_for_arbitrary_ieee_words) ... ok
test_unsampled_weight_has_concrete_witness (test_fp_pointwise.PointwiseTests.test_unsampled_weight_has_concrete_witness) ... ok
test_both_failures_reproduce_in_the_model (test_fp_preprocess.PreprocessTests.test_both_failures_reproduce_in_the_model) ... ok
test_ordinary_profiles_keep_their_commands (test_fp_preprocess.PreprocessTests.test_ordinary_profiles_keep_their_commands) ... ok
test_unknown_stays_a_single_failure_and_old_transcripts_are_readable (test_fp_preprocess.PreprocessTests.test_unknown_stays_a_single_failure_and_old_transcripts_are_readable) ... ok
test_archived_group_and_current_group_keep_their_own_selector (test_fp_summary.SummaryTests.test_archived_group_and_current_group_keep_their_own_selector) ... ok
test_budget_is_not_retried (test_fp_summary.SummaryTests.test_budget_is_not_retried) ... ok
test_classifier_same_word_before_loop_and_in_contract (test_fp_summary.SummaryTests.test_classifier_same_word_before_loop_and_in_contract) ... ok
test_examples (test_fp_summary.SummaryTests.test_examples) ... ok
test_group_only_exposes_existing_premises (test_fp_summary.SummaryTests.test_group_only_exposes_existing_premises) ... ok
test_no_conclusion_from_an_unconstrained_return (test_fp_summary.SummaryTests.test_no_conclusion_from_an_unconstrained_return) ... ok
test_sign_plane_and_write_witnesses (test_fp_summary.SummaryTests.test_sign_plane_and_write_witnesses) ... ok
test_split_cannot_exclude_a_model_or_pin_intermediate_state (test_fp_summary.SummaryTests.test_split_cannot_exclude_a_model_or_pin_intermediate_state) ... ok
test_cli_writes_only_after_checks_and_never_replaces (test_frames.Projection.test_cli_writes_only_after_checks_and_never_replaces) ... ok
test_edited_bodies_are_reproved (test_frames.Projection.test_edited_bodies_are_reproved) ... ok
test_load_uses_present_credit_and_past_position (test_frames.Projection.test_load_uses_present_credit_and_past_position) ... ok
test_nominal_fields_float_nan_and_signed_zero (test_frames.Projection.test_nominal_fields_float_nan_and_signed_zero) ... ok
test_policy_must_be_exhaustive_and_disjoint (test_frames.Projection.test_policy_must_be_exhaustive_and_disjoint) ... ok
test_round_trip_visits_only_the_selected_page (test_frames.Projection.test_round_trip_visits_only_the_selected_page) ... ok
test_same_width_does_not_make_two_domains_interchangeable (test_frames.Projection.test_same_width_does_not_make_two_domains_interchangeable) ... ok
test_unrelated_code_invalid_names_and_invalid_sizes (test_frames.Projection.test_unrelated_code_invalid_names_and_invalid_sizes) ... ok
test_decisions_and_specific_hints (test_front.FrontTests.test_decisions_and_specific_hints) ... ok
test_signed_coordinate_is_checked_before_truncation (test_front.FrontTests.test_signed_coordinate_is_checked_before_truncation) ... ok
test_when_preserves_nan_comparisons_and_ties (test_front.FrontTests.test_when_preserves_nan_comparisons_and_ties) ... ok
test_bad_loan_requirement_does_not_abort_independent_diagnostics (test_functions.CallTests.test_bad_loan_requirement_does_not_abort_independent_diagnostics) ... ok
test_budget_includes_both_subtrees_but_not_discarded_calls (test_functions.CallTests.test_budget_includes_both_subtrees_but_not_discarded_calls) ... ok
test_budget_is_checked_before_proof_and_recomputed_on_the_graph (test_functions.CallTests.test_budget_is_checked_before_proof_and_recomputed_on_the_graph) ... ok
test_checked_specialization_and_incremental (test_functions.CallTests.test_checked_specialization_and_incremental) ... ok
test_completed_calls_release_the_module_without_cyclic_gc (test_functions.CallTests.test_completed_calls_release_the_module_without_cyclic_gc) ... ok
test_composed_block_depth_and_early_returns (test_functions.CallTests.test_composed_block_depth_and_early_returns) ... ok
test_composed_depth_preserves_arguments_and_loan_reads (test_functions.CallTests.test_composed_depth_preserves_arguments_and_loan_reads) ... ok
test_concrete_execution_and_internal_linkage (test_functions.CallTests.test_concrete_execution_and_internal_linkage) ... ok
test_failing_helper_does_not_authorize_an_assumption (test_functions.CallTests.test_failing_helper_does_not_authorize_an_assumption) ... ok
test_interpreter_rejects_an_unchecked_call_cycle (test_functions.CallTests.test_interpreter_rejects_an_unchecked_call_cycle) ... ok
test_invalid_call_has_no_result (test_functions.CallTests.test_invalid_call_has_no_result) ... ok
test_proof_program_and_bundle (test_functions.CallTests.test_proof_program_and_bundle) ... ok
test_recheck_graph_before_lowering (test_functions.CallTests.test_recheck_graph_before_lowering) ... ok
test_requirements_and_call_shapes (test_functions.CallTests.test_requirements_and_call_shapes) ... ok
test_summaries_do_not_leak_between_verification_passes (test_functions.CallTests.test_summaries_do_not_leak_between_verification_passes) ... ok
test_word_arguments_keep_validation_and_rows_keep_isolation (test_functions.CallTests.test_word_arguments_keep_validation_and_rows_keep_isolation) ... ok
test_all_supported_limits (test_fusion.GuardTests.test_all_supported_limits) ... ok
test_cannot_optimize_an_invalid_source (test_fusion.GuardTests.test_cannot_optimize_an_invalid_source) ... ok
test_graph_contraction_and_reference (test_fusion.GuardTests.test_graph_contraction_and_reference) ... ok
test_linear_exits_cannot_be_folded (test_fusion.GuardTests.test_linear_exits_cannot_be_folded) ... ok
test_trailing_acquire_is_still_conditional (test_fusion.GuardTests.test_trailing_acquire_is_still_conditional) ... ok
test_unmatched_and_effectful_guards_are_preserved (test_fusion.GuardTests.test_unmatched_and_effectful_guards_are_preserved) ... ok
test_invalid_fused_type_or_bound (test_fusion.GuardValidationTests.test_invalid_fused_type_or_bound) ... ok
test_typed_but_changed_failure_or_continuation_is_rejected (test_fusion.GuardValidationTests.test_typed_but_changed_failure_or_continuation_is_rejected) ... ok
test_typed_but_changed_limit_is_rejected (test_fusion.GuardValidationTests.test_typed_but_changed_limit_is_rejected) ... ok
test_fixed_offset_and_single_acquire_are_both_checked (test_guard_machine.MachineTests.test_fixed_offset_and_single_acquire_are_both_checked) ... ok
test_malformed_machine_access (test_guard_machine.MachineTests.test_malformed_machine_access) ... ok
test_semantic_mask_and_carry_mutations (test_guard_machine.MachineTests.test_semantic_mask_and_carry_mutations) ... ok
test_session_and_report_use_selected_guard_mode (test_guard_machine.MachineTests.test_session_and_report_use_selected_guard_mode) ... ok
test_signature_and_load_predicate (test_guard_machine.MachineTests.test_signature_and_load_predicate) ... ok
test_cli_comparison_precedes_any_output (test_guest_abi.GuestTests.test_cli_comparison_precedes_any_output) ... ok
test_effects_and_ownership_are_interface_changes (test_guest_abi.GuestTests.test_effects_and_ownership_are_interface_changes) ... ok
test_guest_target_header_and_logical_comparison (test_guest_abi.GuestTests.test_guest_target_header_and_logical_comparison) ... ok
test_interface_comparison_ignores_local_layout_of_code (test_guest_abi.GuestTests.test_interface_comparison_ignores_local_layout_of_code) ... ok
test_aliases_diagnostic_and_search (test_guide.GuideTests.test_aliases_diagnostic_and_search) ... ok
test_cli_examples_and_stdin_work_outside_checkout (test_guide.GuideTests.test_cli_examples_and_stdin_work_outside_checkout) ... ok
test_examples_are_real_programs (test_guide.GuideTests.test_examples_are_real_programs) ... ok
test_journal_commands_are_a_reproducible_pair (test_guide.GuideTests.test_journal_commands_are_a_reproducible_pair) ... ok
test_loans_include_effectful_read_and_a_complete_caller (test_guide.GuideTests.test_loans_include_effectful_read_and_a_complete_caller) ... ok
test_model_and_interval_navigation (test_guide.GuideTests.test_model_and_interval_navigation) ... ok
test_borrow_end_does_not_restore_stale_proof (test_handoff.HandoffTests.test_borrow_end_does_not_restore_stale_proof) ... ok
test_budgets_and_model_identity (test_handoff.HandoffTests.test_budgets_and_model_identity) ... ok
test_consumption_during_a_live_lease (test_handoff.HandoffTests.test_consumption_during_a_live_lease) ... ok
test_partial_transfer_and_replay (test_handoff.HandoffTests.test_partial_transfer_and_replay) ... ok
test_reject_lease_conflicts_and_unresolved_lifetimes (test_handoff.HandoffTests.test_reject_lease_conflicts_and_unresolved_lifetimes) ... ok
test_success_only_and_intersection_of_all_reachable_paths (test_handoff.HandoffTests.test_success_only_and_intersection_of_all_reachable_paths) ... ok
test_terminal_words_must_remain_unchanged (test_handoff.HandoffTests.test_terminal_words_must_remain_unchanged) ... ok
test_wrong_branch_width_range_procedure_and_fixed_argument (test_handoff.HandoffTests.test_wrong_branch_width_range_procedure_and_fixed_argument) ... ok
test_wrong_version_even_when_values_match (test_handoff.HandoffTests.test_wrong_version_even_when_values_match) ... ok
test_abi_and_target (test_handoff_adapter.AdapterTests.test_abi_and_target) ... ok
test_both_polarities_and_return_phi_by_predecessor (test_handoff_adapter.AdapterTests.test_both_polarities_and_return_phi_by_predecessor) ... ok
test_byte_offsets_reads_and_unplanned_calls (test_handoff_adapter.AdapterTests.test_byte_offsets_reads_and_unplanned_calls) ... ok
test_codes_and_source_profile (test_handoff_adapter.AdapterTests.test_codes_and_source_profile) ... ok
test_full_cfg_including_unexercised_failure (test_handoff_adapter.AdapterTests.test_full_cfg_including_unexercised_failure) ... ok
test_scope_and_budget_do_not_fall_back_to_the_plan (test_handoff_adapter.AdapterTests.test_scope_and_budget_do_not_fall_back_to_the_plan) ... ok
test_explicit_bounds_and_concrete_failure (test_handoff_plan.PlanTests.test_explicit_bounds_and_concrete_failure) ... ok
test_rejected_bound_must_match_a_supplied_path (test_handoff_plan.PlanTests.test_rejected_bound_must_match_a_supplied_path) ... ok
test_reports_are_new_files_and_replay_is_exact (test_handoff_plan.PlanTests.test_reports_are_new_files_and_replay_is_exact) ... ok
test_strict_shape_and_limits (test_handoff_plan.PlanTests.test_strict_shape_and_limits) ... ok
test_unconditional_paths_and_scope_invalidations (test_handoff_plan.PlanTests.test_unconditional_paths_and_scope_invalidations) ... ok
test_constant_projection_keeps_the_other_arm_and_the_variable_suffix (test_history.HistoryTests.test_constant_projection_keeps_the_other_arm_and_the_variable_suffix) ... ok
test_dynamic_ranks_on_paths (test_history.HistoryTests.test_dynamic_ranks_on_paths) ... ok
test_equal_ir_cache_cannot_bypass_a_claim (test_history.HistoryTests.test_equal_ir_cache_cannot_bypass_a_claim) ... ok
test_examples (test_history.HistoryTests.test_examples) ... ok
test_explicit_and_implicit_last_index_agree (test_history.HistoryTests.test_explicit_and_implicit_last_index_agree) ... ok
test_interleaved_signal_histories (test_history.HistoryTests.test_interleaved_signal_histories) ... ok
test_long_literal_prefix_retains_general_dynamic_selection (test_history.HistoryTests.test_long_literal_prefix_retains_general_dynamic_selection) ... ok
test_malformed_acquire_flags_fail_closed (test_history.HistoryTests.test_malformed_acquire_flags_fail_closed) ... ok
test_metadata_specialization_and_no_runtime_checks (test_history.HistoryTests.test_metadata_specialization_and_no_runtime_checks) ... ok
test_original_gap_and_replay (test_history.HistoryTests.test_original_gap_and_replay) ... ok
test_precondition_witness_stops_at_the_call (test_history.HistoryTests.test_precondition_witness_stops_at_the_call) ... ok
test_replay_exact_path_and_signal_order (test_history.HistoryTests.test_replay_exact_path_and_signal_order) ... ok
test_undefined_index_respects_laziness (test_history.HistoryTests.test_undefined_index_respects_laziness) ... ok
test_validation_cannot_rely_on_an_old_proof (test_history.HistoryTests.test_validation_cannot_rely_on_an_old_proof) ... ok
test_batch_jsonl (test_incremental.ReuseTests.test_batch_jsonl) ... ok
test_cli_batch_matches_individual_object (test_incremental.ReuseTests.test_cli_batch_matches_individual_object) ... ok
test_edit_regenerate_and_revert (test_incremental.ReuseTests.test_edit_regenerate_and_revert) ... ok
test_invalid_flags_do_not_alias_hits (test_incremental.ReuseTests.test_invalid_flags_do_not_alias_hits) ... ok
test_lru_pressure_and_clear (test_incremental.ReuseTests.test_lru_pressure_and_clear) ... ok
test_no_cache_commit_on_error_and_closed_audit_every_time (test_incremental.ReuseTests.test_no_cache_commit_on_error_and_closed_audit_every_time) ... ok
test_no_reuse_across_target_opt_or_relocation (test_incremental.ReuseTests.test_no_reuse_across_target_opt_or_relocation) ... ok
test_no_skipped_source_checks_or_stale_objects (test_incremental.ReuseTests.test_no_skipped_source_checks_or_stale_objects) ... ok
test_parallel_requests (test_incremental.ReuseTests.test_parallel_requests) ... ok
test_cli_status_and_fresh_files (test_independence.IndependenceTests.test_cli_status_and_fresh_files) ... ok
test_command_source_does_not_change_colors (test_independence.IndependenceTests.test_command_source_does_not_change_colors) ... ok
test_finite_oracle (test_independence.IndependenceTests.test_finite_oracle) ... ok
test_nonempty_domain_and_inconclusive_results (test_independence.IndependenceTests.test_nonempty_domain_and_inconclusive_results) ... ok
test_policy_requires_declared_inputs (test_independence.IndependenceTests.test_policy_requires_declared_inputs) ... ok
test_public_signals_are_shared_but_read_order_is_visible (test_independence.IndependenceTests.test_public_signals_are_shared_but_read_order_is_visible) ... ok
test_scalar_helpers_use_verified_bodies (test_independence.IndependenceTests.test_scalar_helpers_use_verified_bodies) ... ok
test_slot_outcome_and_record_fields (test_independence.IndependenceTests.test_slot_outcome_and_record_fields) ... ok
test_transient_store_and_local_policy (test_independence.IndependenceTests.test_transient_store_and_local_policy) ... ok
test_no_forged_row_column_or_extent (test_indexed_write.IndexedWriteTests.test_no_forged_row_column_or_extent) ... ok
test_only_the_dominating_address_is_shared (test_indexed_write.IndexedWriteTests.test_only_the_dominating_address_is_shared) ... ok
test_ownership_and_evaluation_order (test_indexed_write.IndexedWriteTests.test_ownership_and_evaluation_order) ... ok
test_programs (test_indexed_write.IndexedWriteTests.test_programs) ... ok
test_wide_record_address_and_traces (test_indexed_write.IndexedWriteTests.test_wide_record_address_and_traces) ... ok
test_cfg_verifies_exclusivity_and_effects_independently (test_internal_procs.InternalTests.test_cfg_verifies_exclusivity_and_effects_independently) ... ok
test_conditional_effect_and_writeback (test_internal_procs.InternalTests.test_conditional_effect_and_writeback) ... ok
test_exact_arguments_and_read_order (test_internal_procs.InternalTests.test_exact_arguments_and_read_order) ... ok
test_examples_and_failures (test_internal_procs.InternalTests.test_examples_and_failures) ... ok
test_loop_and_precision (test_internal_procs.InternalTests.test_loop_and_precision) ... ok
test_nested_state_and_old (test_internal_procs.InternalTests.test_nested_state_and_old) ... ok
test_no_hidden_implementation_facts_or_synthetic_input (test_internal_procs.InternalTests.test_no_hidden_implementation_facts_or_synthetic_input) ... ok
test_scoped_borrows_inside_helpers_preserve_the_external_trace (test_internal_procs.InternalTests.test_scoped_borrows_inside_helpers_preserve_the_external_trace) ... ok
test_second_requirement_sees_the_first_write (test_internal_procs.InternalTests.test_second_requirement_sees_the_first_write) ... ok
test_verified_callee_and_memory_summary (test_internal_procs.InternalTests.test_verified_callee_and_memory_summary) ... ok
test_contract_guards_and_retained_loops (test_interval_fusion.IntervalFusion.test_contract_guards_and_retained_loops) ... ok
test_exact_operands_and_edge_structure (test_interval_fusion.IntervalFusion.test_exact_operands_and_edge_structure) ... ok
test_exact_power_and_alias (test_interval_fusion.IntervalFusion.test_exact_power_and_alias) ... ok
test_unmatched_and_effectful (test_interval_fusion.IntervalFusion.test_unmatched_and_effectful) ... ok
test_cfg_verifies_actual_word_and_both_limits (test_intervals.Intervals.test_cfg_verifies_actual_word_and_both_limits) ... ok
test_decisions (test_intervals.Intervals.test_decisions) ... ok
test_harbor_index_and_signed_endpoints (test_intervals.Intervals.test_harbor_index_and_signed_endpoints) ... ok
test_mutations_change_only_executable_tests (test_intervals.Intervals.test_mutations_change_only_executable_tests) ... ok
test_nonzero_and_overflow_exclusions_are_attached_to_the_return_version (test_intervals.Intervals.test_nonzero_and_overflow_exclusions_are_attached_to_the_return_version) ... ok
test_retry_history_and_definedness (test_intervals.Intervals.test_retry_history_and_definedness) ... ok
test_signal_and_volatile_receipt_are_read_once (test_intervals.Intervals.test_signal_and_volatile_receipt_are_read_once) ... ok
test_counterexamples_locate_the_failed_phase (test_invariants.InductiveTests.test_counterexamples_locate_the_failed_phase) ... ok
test_interpreter_zero_bound_early_exit_and_frozen_length (test_invariants.InductiveTests.test_interpreter_zero_bound_early_exit_and_frozen_length) ... ok
test_mutation_never_edits_the_loop_contract (test_invariants.InductiveTests.test_mutation_never_edits_the_loop_contract) ... ok
test_no_forged_test_bound_latch_or_capture (test_invariants.InductiveTests.test_no_forged_test_bound_latch_or_capture) ... ok
test_obligations_are_separated_and_profiled (test_invariants.InductiveTests.test_obligations_are_separated_and_profiled) ... ok
test_programs (test_invariants.InductiveTests.test_programs) ... ok
test_unknown_does_not_authorize_output (test_invariants.InductiveTests.test_unknown_does_not_authorize_output) ... ok
test_bad_phi_and_limit_in_graph (test_iterations.IterationTests.test_bad_phi_and_limit_in_graph) ... ok
test_bound_is_evaluated_once (test_iterations.IterationTests.test_bound_is_evaluated_once) ... ok
test_bounded_context_keeps_the_claim_and_counterexample (test_iterations.IterationTests.test_bounded_context_keeps_the_claim_and_counterexample) ... ok
test_context_weight_counts_repeated_use_only_for_contextual_queries (test_iterations.IterationTests.test_context_weight_counts_repeated_use_only_for_contextual_queries) ... ok
test_controls (test_iterations.IterationTests.test_controls) ... ok
test_fixed_and_nested (test_iterations.IterationTests.test_fixed_and_nested) ... ok
test_join_budget_counts_logical_or_and_keeps_bitvector_or_distinct (test_iterations.IterationTests.test_join_budget_counts_logical_or_and_keeps_bitvector_or_distinct) ... ok
test_prefix_and_model_trace (test_iterations.IterationTests.test_prefix_and_model_trace) ... ok
test_product_joins_keep_definedness_and_replay_both_kinds_of_rejection (test_iterations.IterationTests.test_product_joins_keep_definedness_and_replay_both_kinds_of_rejection) ... ok
test_product_strategy_distinguishes_independent_joins_and_other_proof_classes (test_iterations.IterationTests.test_product_strategy_distinguishes_independent_joins_and_other_proof_classes) ... ok
test_reconverging_paths_preserve_values_and_definedness (test_iterations.IterationTests.test_reconverging_paths_preserve_values_and_definedness) ... ok
test_cfg_verifies_each_operand_and_mask_edge (test_join_evidence.JoinEvidence.test_cfg_verifies_each_operand_and_mask_edge) ... ok
test_decisions (test_join_evidence.JoinEvidence.test_decisions) ... ok
test_quotient_and_remainder_keep_sign_and_no_dynamic_check (test_join_evidence.JoinEvidence.test_quotient_and_remainder_keep_sign_and_no_dynamic_check) ... ok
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
test_all_intervals_for_small_words (test_left_shift.ShiftTests.test_all_intervals_for_small_words) ... ok
test_graph_recomputes_bounds_and_known_bits (test_left_shift.ShiftTests.test_graph_recomputes_bounds_and_known_bits) ... ok
test_shifted_facts_expire (test_left_shift.ShiftTests.test_shifted_facts_expire) ... ok
test_source_controls (test_left_shift.ShiftTests.test_source_controls) ... ok
test_word_boundaries_and_variable_counts (test_left_shift.ShiftTests.test_word_boundaries_and_variable_counts) ... ok
test_depths_and_diagnostics (test_limits.LimitsTests.test_depths_and_diagnostics) ... ok
test_long_pattern_points_to_the_subject (test_limits.LimitsTests.test_long_pattern_points_to_the_subject) ... ok
test_no_global_nesting_counter (test_limits.LimitsTests.test_no_global_nesting_counter) ... ok
test_reject_long_conjunction_before_solver_and_recover_next_procedure (test_limits.LimitsTests.test_reject_long_conjunction_before_solver_and_recover_next_procedure) ... ok
test_exact_trace_shapes (test_linear_ir.LinearIRTests.test_exact_trace_shapes) ... ok
test_original_pair (test_linear_ir.LinearIRTests.test_original_pair) ... ok
test_phi_uses_predecessor_labels_not_textual_order (test_linear_ir.LinearIRTests.test_phi_uses_predecessor_labels_not_textual_order) ... ok
test_reject_wrong_edges_or_instructions (test_linear_ir.LinearIRTests.test_reject_wrong_edges_or_instructions) ... ok
test_reject_wrong_receipt_access (test_linear_ir.LinearIRTests.test_reject_wrong_receipt_access) ... ok
test_well_typed_semantic_errors_have_witnesses (test_linear_ir.LinearIRTests.test_well_typed_semantic_errors_have_witnesses) ... ok
test_cli_target_and_dependencies_before_linking (test_linkage.LinkageTests.test_cli_target_and_dependencies_before_linking) ... ok
test_closed_rechecks_a_cached_object_and_batch_can_continue (test_linkage.LinkageTests.test_closed_rechecks_a_cached_object_and_batch_can_continue) ... ok
test_elf_and_wasm_optimized_imports (test_linkage.LinkageTests.test_elf_and_wasm_optimized_imports) ... ok
test_function_table_memory_and_global (test_linkage.LinkageTests.test_function_table_memory_and_global) ... ok
test_import_never_reads_past_its_section (test_linkage.LinkageTests.test_import_never_reads_past_its_section) ... ok
test_adapter_refuses_to_edit_a_git_checkout (test_live.LiveBuildTests.test_adapter_refuses_to_edit_a_git_checkout) ... ok
test_fixed_functions_are_separate_and_checked (test_live.LiveBuildTests.test_fixed_functions_are_separate_and_checked) ... PASS typed live SQ/CQ: 14 postconditions, 64/32-byte records, reviewed AArch64 code
ok
test_guest_has_only_client_functions (test_live.LiveBuildTests.test_guest_has_only_client_functions) ... PASS typed live SQ/CQ: 14 postconditions, 64/32-byte records, reviewed AArch64 code
ok
test_modular_client_uses_only_reviewed_specializations (test_live.LiveBuildTests.test_modular_client_uses_only_reviewed_specializations) ... PASS typed live SQ/CQ: 14 postconditions, 64/32-byte records, reviewed AArch64 code
PASS modular live SQ/CQ: 14 ring and 9 observation postconditions, fixed 64/32-byte records, reviewed AArch64 code and exact CQ distance and acquire count
PASS modular live SQ/CQ: 14 ring and 9 observation postconditions, fixed 64/32-byte records, reviewed AArch64 code and exact CQ distance and acquire count
ok
test_require_the_typed_layout_and_all_clauses (test_live.LiveBuildTests.test_require_the_typed_layout_and_all_clauses) ... ok
test_weaker_observer_contract_cannot_enter_the_guest (test_live.LiveBuildTests.test_weaker_observer_contract_cannot_enter_the_guest) ... ok
test_cleanup_required (test_live.LiveReportTests.test_cleanup_required) ... ok
test_each_event_is_required (test_live.LiveReportTests.test_each_event_is_required) ... ok
test_modular_poll_counts_both_paths_and_preserves_order (test_live.LiveReportTests.test_modular_poll_counts_both_paths_and_preserves_order) ... ok
test_require_exact_fixed_abi_marker_before_the_eight_entry_result (test_live.LiveReportTests.test_require_exact_fixed_abi_marker_before_the_eight_entry_result) ... ok
test_seeded_and_zero_origin_runs_are_distinct (test_live.LiveReportTests.test_seeded_and_zero_origin_runs_are_distinct) ... ok
test_short_stream_or_bad_accounting (test_live.LiveReportTests.test_short_stream_or_bad_accounting) ... ok
test_summary (test_live.LiveReportTests.test_summary) ... ok
test_wrong_origin_reordered_duplicate_or_guest_failure (test_live.LiveReportTests.test_wrong_origin_reordered_duplicate_or_guest_failure) ... ok
test_bad_head_requires_three_completed_rings_and_exact_failure (test_live.NegativeLiveTests.test_bad_head_requires_three_completed_rings_and_exact_failure) ... ok
test_only_exact_guest_failure_counts_as_control (test_live.NegativeLiveTests.test_only_exact_guest_failure_counts_as_control) ... ok
test_cell_facts_are_not_last_uses_of_a_temporary (test_liveness.LivenessTests.test_cell_facts_are_not_last_uses_of_a_temporary) ... ok
test_inductive_header_retains_only_the_outer_bindings_at_exit (test_liveness.LivenessTests.test_inductive_header_retains_only_the_outer_bindings_at_exit) ... ok
test_predicate_dependencies_cross_block_boundaries (test_liveness.LivenessTests.test_predicate_dependencies_cross_block_boundaries) ... ok
test_retired_name_is_still_defined (test_liveness.LivenessTests.test_retired_name_is_still_defined) ... ok
test_scaling_and_identical_ir (test_liveness.LivenessTests.test_scaling_and_identical_ir) ... ok
test_cfg_verifies_the_dominating_edge (test_logic.ShortCircuit.test_cfg_verifies_the_dominating_edge) ... ok
test_decisions (test_logic.ShortCircuit.test_decisions) ... ok
test_mutation_and_witness_replay (test_logic.ShortCircuit.test_mutation_and_witness_replay) ... ok
test_predicate_does_not_duplicate_a_call_or_read (test_logic.ShortCircuit.test_predicate_does_not_duplicate_a_call_or_read) ... ok
test_priority_and_conditional_execution (test_logic.ShortCircuit.test_priority_and_conditional_execution) ... ok
test_repeated_observations_in_retry (test_logic.ShortCircuit.test_repeated_observations_in_retry) ... ok
test_auto_budgets_body_copies_and_never_uses_an_extra_iteration (test_loop_ir.LoopLowering.test_auto_budgets_body_copies_and_never_uses_an_extra_iteration) ... ok
test_auto_leaves_room_for_wide_vectorizers_and_checks_actual_edges (test_loop_ir.LoopLowering.test_auto_leaves_room_for_wide_vectorizers_and_checks_actual_edges) ... ok
test_cache_and_batch_recheck_each_program (test_loop_ir.LoopLowering.test_cache_and_batch_recheck_each_program) ... ok
test_cli_profiles_and_overrides (test_loop_ir.LoopLowering.test_cli_profiles_and_overrides) ... ok
test_decisions_per_keyword_and_selector_errors (test_loop_ir.LoopLowering.test_decisions_per_keyword_and_selector_errors) ... ok
test_default_and_short_loop_compatibility (test_loop_ir.LoopLowering.test_default_and_short_loop_compatibility) ... ok
test_dynamic_bound_and_nonzero_start (test_loop_ir.LoopLowering.test_dynamic_bound_and_nonzero_start) ... ok
test_dynamic_groups_and_scalar_cleanup (test_loop_ir.LoopLowering.test_dynamic_groups_and_scalar_cleanup) ... ok
test_fixed_index_contexts_and_unrolled_stage (test_loop_ir.LoopLowering.test_fixed_index_contexts_and_unrolled_stage) ... ok
test_layout_is_bound_to_the_rechecked_graph (test_loop_ir.LoopLowering.test_layout_is_bound_to_the_rechecked_graph) ... ok
test_partial_unroll_and_exact_tail (test_loop_ir.LoopLowering.test_partial_unroll_and_exact_tail) ... ok
test_prefix_fusion_and_namespace_positions (test_loop_ir.LoopLowering.test_prefix_fusion_and_namespace_positions) ... ok
test_proof_memory_and_call_budget_unchanged (test_loop_ir.LoopLowering.test_proof_memory_and_call_budget_unchanged) ... ok
test_protected_capture_and_retry_facts (test_loop_ir.LoopLowering.test_protected_capture_and_retry_facts) ... ok
test_real_cfg_and_rejected_loop_gate (test_loop_ir.LoopLowering.test_real_cfg_and_rejected_loop_gate) ... ok
test_reject_bad_templates_and_late_errors_before_llvm (test_loop_ir.LoopLowering.test_reject_bad_templates_and_late_errors_before_llvm) ... ok
test_retry_group_keeps_normal_and_exhausted_versions (test_loop_ir.LoopLowering.test_retry_group_keeps_normal_and_exhausted_versions) ... ok
test_retry_normal_exhausted_and_early_publication (test_loop_ir.LoopLowering.test_retry_normal_exhausted_and_early_publication) ... ok
test_staged_field_keeps_its_old_value_on_nested_retry_and_early_finish (test_loop_ir.LoopLowering.test_staged_field_keeps_its_old_value_on_nested_retry_and_early_finish) ... ok
test_x86_uses_no_runtime_disambiguation_in_update31 (test_loop_ir.LoopLowering.test_x86_uses_no_runtime_disambiguation_in_update31) ... ok
test_zero_one_and_terminal_body (test_loop_ir.LoopLowering.test_zero_one_and_terminal_body) ... ok
test_disallow_ambiguous_names_and_unmerged_paths (test_manifest.Manifest.test_disallow_ambiguous_names_and_unmerged_paths) ... ok
test_missing_extra_duplicate_and_outdated_rows (test_manifest.Manifest.test_missing_extra_duplicate_and_outdated_rows) ... ok
test_no_following_or_replacing_symlinks (test_manifest.Manifest.test_no_following_or_replacing_symlinks) ... ok
test_partial_stage_utf8_binary_and_exact_format (test_manifest.Manifest.test_partial_stage_utf8_binary_and_exact_format) ... ok
test_distance_and_count_with_wrap (test_modular_client.ClientTests.test_distance_and_count_with_wrap) ... ok
test_observer_contract_does_not_permit_an_inverted_test_or_an_inconsistent_ring (test_modular_client.ClientTests.test_observer_contract_does_not_permit_an_inverted_test_or_an_inconsistent_ring) ... ok
test_terminal_when_fallback_preserves_control_and_effects (test_modular_client.ClientTests.test_terminal_when_fallback_preserves_control_and_effects) ... ok
test_bad_graph_resolution_or_swapped_phi (test_multiple.MultipleTests.test_bad_graph_resolution_or_swapped_phi) ... ok
test_checked_failure_and_multiple_early_exits (test_multiple.MultipleTests.test_checked_failure_and_multiple_early_exits) ... ok
test_declaration_and_disposition_failures (test_multiple.MultipleTests.test_declaration_and_disposition_failures) ... ok
test_explicit_partial_outcome (test_multiple.MultipleTests.test_explicit_partial_outcome) ... ok
test_receipt_reads_are_per_endpoint (test_multiple.MultipleTests.test_receipt_reads_are_per_endpoint) ... ok
test_release_order_and_unmodified_error (test_multiple.MultipleTests.test_release_order_and_unmodified_error) ... ok
test_shared_rows_rejected (test_multiple.MultipleTests.test_shared_rows_rejected) ... ok
test_two_slots_same_index_different_widths (test_multiple.MultipleTests.test_two_slots_same_index_different_widths) ... ok
test_acquire_swap_and_proof_order (test_mutation.MutationTests.test_acquire_swap_and_proof_order) ... ok
test_budgets_and_missing_plan_do_not_succeed (test_mutation.MutationTests.test_budgets_and_missing_plan_do_not_succeed) ... ok
test_cli_writes_new_files_and_replays (test_mutation.MutationTests.test_cli_writes_new_files_and_replays) ... ok
test_comments_are_not_mutation_sites (test_mutation.MutationTests.test_comments_are_not_mutation_sites) ... ok
test_comparison_agrees_with_a_finite_oracle (test_mutation.MutationTests.test_comparison_agrees_with_a_finite_oracle) ... ok
test_data_writes_and_discarded_inputs (test_mutation.MutationTests.test_data_writes_and_discarded_inputs) ... ok
test_different_signals_use_the_same_inputs (test_mutation.MutationTests.test_different_signals_use_the_same_inputs) ... ok
test_equivalent_requires_unsat_and_a_nonempty_domain (test_mutation.MutationTests.test_equivalent_requires_unsat_and_a_nonempty_domain) ... ok
test_helpers_and_preconditions_are_independent (test_mutation.MutationTests.test_helpers_and_preconditions_are_independent) ... ok
test_incomplete_frame_scan_is_not_a_changed_plan_result (test_mutation.MutationTests.test_incomplete_frame_scan_is_not_a_changed_plan_result) ... ok
test_incomplete_solver_cannot_authorize_a_replay (test_mutation.MutationTests.test_incomplete_solver_cannot_authorize_a_replay) ... ok
test_limitations_must_not_look_like_equivalence (test_mutation.MutationTests.test_limitations_must_not_look_like_equivalence) ... ok
test_only_body_and_correlated_selections (test_mutation.MutationTests.test_only_body_and_correlated_selections) ... ok
test_static_rejection_and_contract_failure_are_distinct (test_mutation.MutationTests.test_static_rejection_and_contract_failure_are_distinct) ... ok
test_witness_tampering_is_rejected (test_mutation.MutationTests.test_witness_tampering_is_rejected) ... ok
test_exact_previous_command_after_bounded_recheck (test_mutation_archive.ArchiveTests.test_exact_previous_command_after_bounded_recheck) ... ok
test_neither_a_changed_stamp_nor_inconclusive_replay_is_accepted (test_mutation_archive.ArchiveTests.test_neither_a_changed_stamp_nor_inconclusive_replay_is_accepted) ... ok
test_pre_indexing_lookup_is_reproduced_only_for_the_recorded_words (test_mutation_archive.ArchiveTests.test_pre_indexing_lookup_is_reproduced_only_for_the_recorded_words) ... ok
test_call_after_an_abstract_return_is_still_inconclusive (test_mutation_calls.CallTests.test_call_after_an_abstract_return_is_still_inconclusive) ... ok
test_completed_helpers_before_a_violation (test_mutation_calls.CallTests.test_completed_helpers_before_a_violation) ... ok
test_expansion_budget_remains_unknown (test_mutation_calls.CallTests.test_expansion_budget_remains_unknown) ... ok
test_interpreter_disagreement_never_confirms_a_failure (test_mutation_calls.CallTests.test_interpreter_disagreement_never_confirms_a_failure) ... ok
test_leaf_name_is_insufficient_and_coordinates_matter (test_mutation_calls.CallTests.test_leaf_name_is_insufficient_and_coordinates_matter) ... ok
test_requirements_by_definition (test_mutation_calls.CallTests.test_requirements_by_definition) ... ok
test_skip_inactive_previous_call (test_mutation_calls.CallTests.test_skip_inactive_previous_call) ... ok
test_unrolled_call_uses_the_actual_failed_obligation (test_mutation_calls.CallTests.test_unrolled_call_uses_the_actual_failed_obligation) ... ok
test_wrong_earlier_or_later_copy_is_not_a_witness (test_mutation_calls.CallTests.test_wrong_earlier_or_later_copy_is_not_a_witness) ... ok
test_conflict_timeout_and_tampering (test_mutation_coverage.PriorityTests.test_conflict_timeout_and_tampering) ... ok
test_no_lifetime_dataflow_or_effect_barriers_crossed (test_mutation_coverage.PriorityTests.test_no_lifetime_dataflow_or_effect_barriers_crossed) ... ok
test_priority_and_all_conflict_subsets (test_mutation_coverage.PriorityTests.test_priority_and_all_conflict_subsets) ... ok
test_public_example_and_stricter_requirements (test_mutation_coverage.PriorityTests.test_public_example_and_stricter_requirements) ... ok
test_refusal_precedence_is_an_explicit_author_requirement (test_mutation_coverage.PriorityTests.test_refusal_precedence_is_an_explicit_author_requirement) ... ok
test_unreachable_and_read_only_difference (test_mutation_coverage.PriorityTests.test_unreachable_and_read_only_difference) ... ok
test_default_framegate_ids_text_and_order_match_ad2e521 (test_mutation_coverage.StoreBitTests.test_default_framegate_ids_text_and_order_match_ad2e521) ... ok
test_dynamic_read_after_edit_survives_overwrite (test_mutation_coverage.StoreBitTests.test_dynamic_read_after_edit_survives_overwrite) ... ok
test_empty_dynamic_compound_and_constant_store_are_excluded (test_mutation_coverage.StoreBitTests.test_empty_dynamic_compound_and_constant_store_are_excluded) ... ok
test_legacy_defaults_and_budget (test_mutation_coverage.StoreBitTests.test_legacy_defaults_and_budget) ... ok
test_nested_coordinates_change_one_write (test_mutation_coverage.StoreBitTests.test_nested_coordinates_change_one_write) ... ok
test_shifted_alias_u64_preserves_acquires (test_mutation_coverage.StoreBitTests.test_shifted_alias_u64_preserves_acquires) ... ok
test_comparison_and_finish_share_name_resolution (test_mutation_limits.LimitTests.test_comparison_and_finish_share_name_resolution) ... ok
test_complete_generator_for_five_spellings (test_mutation_limits.LimitTests.test_complete_generator_for_five_spellings) ... ok
test_finish_requires_a_whole_numeric_result (test_mutation_limits.LimitTests.test_finish_requires_a_whole_numeric_result) ... ok
test_full_scan_and_replay_qualified (test_mutation_limits.LimitTests.test_full_scan_and_replay_qualified) ... ok
test_namespace_beats_root_spelling (test_mutation_limits.LimitTests.test_namespace_beats_root_spelling) ... ok
test_nested_path_and_multiline_reference (test_mutation_limits.LimitTests.test_nested_path_and_multiline_reference) ... ok
test_nominal_constants_are_not_integer_mutations (test_mutation_limits.LimitTests.test_nominal_constants_are_not_integer_mutations) ... ok
test_out_of_range_mutants_are_checked_not_clamped (test_mutation_limits.LimitTests.test_out_of_range_mutants_are_checked_not_clamped) ... ok
test_prefix_retry_and_dynamic_for (test_mutation_limits.LimitTests.test_prefix_retry_and_dynamic_for) ... ok
test_examples (test_named.NamedTests.test_examples) ... ok
test_no_silent_fallback (test_named.NamedTests.test_no_silent_fallback) ... ok
test_relocation_nested_and_report (test_named.NamedTests.test_relocation_nested_and_report) ... ok
test_same_checks_and_same_executable (test_named.NamedTests.test_same_checks_and_same_executable) ... ok
test_cli_files_and_protected_paths (test_namespaces.NamespaceTests.test_cli_files_and_protected_paths) ... ok
test_closed_multifile_build_and_specialization (test_namespaces.NamespaceTests.test_closed_multifile_build_and_specialization) ... ok
test_distinct_linkage_and_visibility (test_namespaces.NamespaceTests.test_distinct_linkage_and_visibility) ... ok
test_namespace_matrix (test_namespaces.NamespaceTests.test_namespace_matrix) ... ok
test_decisions (test_nan_contract.NanClass.test_decisions) ... ok
test_equality_does_not_change_bits_or_runtime_comparison (test_nan_contract.NanClass.test_equality_does_not_change_bits_or_runtime_comparison) ... ok
test_exact_ieee_equivalence_for_arbitrary_encodings (test_nan_contract.NanClass.test_exact_ieee_equivalence_for_arbitrary_encodings) ... ok
test_failure_disjunction_is_exact_for_all_group_sizes (test_nan_contract.NanClass.test_failure_disjunction_is_exact_for_all_group_sizes) ... ok
test_grouped_positions_keep_each_failure_and_replay_the_same_question (test_nan_contract.NanClass.test_grouped_positions_keep_each_failure_and_replay_the_same_question) ... ok
test_numeric_zero_contract_does_not_determine_reciprocal_sign (test_nan_contract.NanClass.test_numeric_zero_contract_does_not_determine_reciprocal_sign) ... ok
test_undefined_read_is_still_checked (test_nan_contract.NanClass.test_undefined_read_is_still_checked) ... ok
test_batch_and_protected_protocol (test_no_builtins.NoBuiltinsTests.test_batch_and_protected_protocol) ... ok
test_cli_build_many_and_simd_remark_replay (test_no_builtins.NoBuiltinsTests.test_cli_build_many_and_simd_remark_replay) ... ok
test_exact_input_proofs_and_logical_interface (test_no_builtins.NoBuiltinsTests.test_exact_input_proofs_and_logical_interface) ... ok
test_fill_without_library_calls_on_all_targets (test_no_builtins.NoBuiltinsTests.test_fill_without_library_calls_on_all_targets) ... ok
test_no_cache_reuse_across_flags_or_allowing_a_missing_dependency (test_no_builtins.NoBuiltinsTests.test_no_cache_reuse_across_flags_or_allowing_a_missing_dependency) ... ok
test_assumptions_are_explicit_and_nonvacuous (test_observer_policy.ObserverPolicyTests.test_assumptions_are_explicit_and_nonvacuous) ... ok
test_compare_does_not_promote_unknown (test_observer_policy.ObserverPolicyTests.test_compare_does_not_promote_unknown) ... ok
test_explicit_word_sets_keep_addresses (test_observer_policy.ObserverPolicyTests.test_explicit_word_sets_keep_addresses) ... ok
test_refuse_ambiguous_and_nonstatic_sets (test_observer_policy.ObserverPolicyTests.test_refuse_ambiguous_and_nonstatic_sets) ... ok
test_transient_writes_demo_and_cli (test_observer_policy.ObserverPolicyTests.test_transient_writes_demo_and_cli) ... ok
test_check_values_status_actions_and_early_writes (test_ordered_a64.MachineTraceTests.test_check_values_status_actions_and_early_writes) ... ok
test_require_exact_instruction_semantics_and_abi_inputs (test_ordered_a64.MachineTraceTests.test_require_exact_instruction_semantics_and_abi_inputs) ... ok
test_constant_difference_survives_exact_ssa_aliases (test_ordered_math.OrderedMathTests.test_constant_difference_survives_exact_ssa_aliases) ... ok
test_control_flow (test_ordered_math.OrderedMathTests.test_control_flow) ... ok
test_scaled_division_uses_one_bounded_tactic (test_ordered_math.OrderedMathTests.test_scaled_division_uses_one_bounded_tactic) ... ok
test_stale_numerator_and_reversed_branch_fail_cfg_reconstruction (test_ordered_math.OrderedMathTests.test_stale_numerator_and_reversed_branch_fail_cfg_reconstruction) ... ok
test_success_only (test_ordered_math.OrderedMathTests.test_success_only) ... ok
test_cli_writes_new_files_and_reports_timeout (test_outcomes.OutcomeTests.test_cli_writes_new_files_and_reports_timeout) ... ok
test_gaps_and_absent_variants (test_outcomes.OutcomeTests.test_gaps_and_absent_variants) ... ok
test_shortest_and_longest_for_both_exits (test_outcomes.OutcomeTests.test_shortest_and_longest_for_both_exits) ... ok
test_subset_and_full_width (test_outcomes.OutcomeTests.test_subset_and_full_width) ... ok
test_tampered_history_and_wrong_query (test_outcomes.OutcomeTests.test_tampered_history_and_wrong_query) ... ok
test_unknown_unsupported_and_invalid_contract (test_outcomes.OutcomeTests.test_unknown_unsupported_and_invalid_contract) ... ok
test_value_class_address_and_zero_reads (test_outcomes.OutcomeTests.test_value_class_address_and_zero_reads) ... ok
test_alias_guard_and_abi (test_ownership.OwnershipTests.test_alias_guard_and_abi) ... ok
test_controls (test_ownership.OwnershipTests.test_controls) ... ok
test_erased_borrowing_matches_direct_access (test_ownership.OwnershipTests.test_erased_borrowing_matches_direct_access) ... ok
test_graph_joins_require_the_same_borrow_stack (test_ownership.OwnershipTests.test_graph_joins_require_the_same_borrow_stack) ... ok
test_graph_replays_moves_drops_and_exclusivity (test_ownership.OwnershipTests.test_graph_replays_moves_drops_and_exclusivity) ... ok
test_loans_observe_the_state_at_the_call (test_ownership.OwnershipTests.test_loans_observe_the_state_at_the_call) ... ok
test_update_snapshots_and_no_writes_on_failure (test_ownership.OwnershipTests.test_update_snapshots_and_no_writes_on_failure) ... ok
test_changes_in_other_parts_of_the_row_are_visible (test_page_capture.PageCaptureTests.test_changes_in_other_parts_of_the_row_are_visible) ... ok
test_decisions (test_page_capture.PageCaptureTests.test_decisions) ... ok
test_footprint_depends_on_actual_captured_ssa_word (test_page_capture.PageCaptureTests.test_footprint_depends_on_actual_captured_ssa_word) ... ok
test_origin_does_not_follow_later_memory_or_scalar_writes (test_page_capture.PageCaptureTests.test_origin_does_not_follow_later_memory_or_scalar_writes) ... ok
test_page_boundary_zero_count_and_wraparound (test_page_capture.PageCaptureTests.test_page_boundary_zero_count_and_wraparound) ... ok
test_acquire_once_and_no_spurious_pattern_mutation (test_pattern_facts.PatternFacts.test_acquire_once_and_no_spurious_pattern_mutation) ... ok
test_cfg_verifies_word_and_members_of_disjunction (test_pattern_facts.PatternFacts.test_cfg_verifies_word_and_members_of_disjunction) ... ok
test_complement_order_and_extremes (test_pattern_facts.PatternFacts.test_complement_order_and_extremes) ... ok
test_decisions (test_pattern_facts.PatternFacts.test_decisions) ... ok
test_numeric_selector_keeps_and_checks_the_actual_capture (test_pattern_facts.PatternFacts.test_numeric_selector_keeps_and_checks_the_actual_capture) ... ok
test_all_commands_block_before_output (test_postconditions.ContractTests.test_all_commands_block_before_output) ... ok
test_arithmetic_range_is_an_obligation (test_postconditions.ContractTests.test_arithmetic_range_is_an_obligation) ... ok
test_bad_witnesses_are_solver_failures_not_counterexamples (test_postconditions.ContractTests.test_bad_witnesses_are_solver_failures_not_counterexamples) ... ok
test_batch_and_cache_never_skip_proofs (test_postconditions.ContractTests.test_batch_and_cache_never_skip_proofs) ... ok
test_cancelled_output_is_undefined_and_short_circuited (test_postconditions.ContractTests.test_cancelled_output_is_undefined_and_short_circuited) ... ok
test_command_proofs_and_bundle (test_postconditions.ContractTests.test_command_proofs_and_bundle) ... ok
test_no_runtime_or_abi_cost (test_postconditions.ContractTests.test_no_runtime_or_abi_cost) ... ok
test_phi_and_multiple_dispositions (test_postconditions.ContractTests.test_phi_and_multiple_dispositions) ... ok
test_report_for_fused_guards_is_for_the_final_graph (test_postconditions.ContractTests.test_report_for_fused_guards_is_for_the_final_graph) ... ok
test_reports_use_the_verified_query_without_repeating_the_solver (test_postconditions.ContractTests.test_reports_use_the_verified_query_without_repeating_the_solver) ... ok
test_revalidate_graph_before_lowering (test_postconditions.ContractTests.test_revalidate_graph_before_lowering) ... ok
test_row_snapshot_and_domain (test_postconditions.ContractTests.test_row_snapshot_and_domain) ... ok
test_snapshots_and_exits (test_postconditions.ContractTests.test_snapshots_and_exits) ... ok
test_solver_failures_are_fatal_even_after_success (test_postconditions.ContractTests.test_solver_failures_are_fatal_even_after_success) ... ok
test_solver_selects_the_tactic_once_per_program (test_postconditions.ContractTests.test_solver_selects_the_tactic_once_per_program) ... ok
test_solver_word_sizes_are_per_symbol (test_postconditions.ContractTests.test_solver_word_sizes_are_per_symbol) ... ok
test_specialization_preserves_typed_clauses (test_postconditions.ContractTests.test_specialization_preserves_typed_clauses) ... ok
test_structural_errors_and_ghost_reads (test_postconditions.ContractTests.test_structural_errors_and_ghost_reads) ... ok
test_symbolic_acquires_are_fresh (test_postconditions.ContractTests.test_symbolic_acquires_are_fresh) ... ok
test_three_resources_follow_each_declared_order (test_postconditions.ContractTests.test_three_resources_follow_each_declared_order) ... ok
test_wrong_value_has_replayable_counterexample (test_postconditions.ContractTests.test_wrong_value_has_replayable_counterexample) ... ok
test_abi_mixed_precision_and_fixed_time (test_precision.PrecisionTests.test_abi_mixed_precision_and_fixed_time) ... ok
test_decisions (test_precision.PrecisionTests.test_decisions) ... ok
test_no_rewrite_of_comments_or_members (test_precision.PrecisionTests.test_no_rewrite_of_comments_or_members) ... ok
test_selecting_a_type_cannot_hoist_a_helper (test_precision.PrecisionTests.test_selecting_a_type_cannot_hoist_a_helper) ... ok
test_bad_bound_has_no_element_and_failed_predicate_has_one (test_prefix_all.PrefixAllTests.test_bad_bound_has_no_element_and_failed_predicate_has_one) ... ok
test_decisions (test_prefix_all.PrefixAllTests.test_decisions) ... ok
test_first_and_last_positions_share_a_single_proof_input (test_prefix_all.PrefixAllTests.test_first_and_last_positions_share_a_single_proof_input) ... ok
test_large_history_still_keeps_the_symbolic_candidates (test_prefix_all.PrefixAllTests.test_large_history_still_keeps_the_symbolic_candidates) ... ok
test_observations_do_not_reexecute_and_empty_range_is_lazy (test_prefix_all.PrefixAllTests.test_observations_do_not_reexecute_and_empty_range_is_lazy) ... ok
test_replay_checks_exact_member (test_prefix_all.PrefixAllTests.test_replay_checks_exact_member) ... ok
test_scoped_annotation_and_unknown (test_prefix_all.PrefixAllTests.test_scoped_annotation_and_unknown) ... ok
test_entry_sat_and_infeasible_are_distinct (test_products.ProductTests.test_entry_sat_and_infeasible_are_distinct) ... ok
test_fixed_point_has_the_same_executable_and_a_real_negative_control (test_products.ProductTests.test_fixed_point_has_the_same_executable_and_a_real_negative_control) ... ok
test_no_tactic_change_for_literal_or_wrapping_multiply (test_products.ProductTests.test_no_tactic_change_for_literal_or_wrapping_multiply) ... ok
test_overflow_is_undefined_at_full_width (test_products.ProductTests.test_overflow_is_undefined_at_full_width) ... ok
test_serial_and_parallel_depth (test_products.ProductTests.test_serial_and_parallel_depth) ... ok
test_serial_product_preserves_concrete_witnesses (test_products.ProductTests.test_serial_product_preserves_concrete_witnesses) ... ok
test_unknown_still_blocks_emission_without_a_second_attempt (test_products.ProductTests.test_unknown_still_blocks_emission_without_a_second_attempt) ... ok
test_difference_and_borrow_are_separate_sorts (test_proof.ProofTranslation.test_difference_and_borrow_are_separate_sorts) ... ok
test_no_access_to_sibling_definitions (test_proof.ProofTranslation.test_no_access_to_sibling_definitions) ... ok
test_no_silent_assumption_about_other_widths (test_proof.ProofTranslation.test_no_silent_assumption_about_other_widths) ... ok
test_packing_requires_constant_in_range_shifts (test_proof.ProofTranslation.test_packing_requires_constant_in_range_shifts) ... ok
test_pointer_is_only_a_load_source (test_proof.ProofTranslation.test_pointer_is_only_a_load_source) ... ok
test_strict_decoder (test_proof.ProofTranslation.test_strict_decoder) ... ok
test_complete_ordered_partition_and_last_partial_group (test_proof_groups.GroupTests.test_complete_ordered_partition_and_last_partial_group) ... ok
test_entry_and_call_requirements_are_not_grouped (test_proof_groups.GroupTests.test_entry_and_call_requirements_are_not_grouped) ... ok
test_first_false_or_undefined_member_and_real_input (test_proof_groups.GroupTests.test_first_false_or_undefined_member_and_real_input) ... ok
test_inconclusive_refinement_has_its_own_exact_context (test_proof_groups.GroupTests.test_inconclusive_refinement_has_its_own_exact_context) ... ok
test_profile_and_cache_are_scoped_by_schedule (test_proof_groups.GroupTests.test_profile_and_cache_are_scoped_by_schedule) ... ok
test_profile_does_not_cache_partial_group_results (test_proof_groups.GroupTests.test_profile_does_not_cache_partial_group_results) ... ok
test_queries_and_code (test_proof_groups.GroupTests.test_queries_and_code) ... ok
test_unknown_stops_at_group_without_refinement (test_proof_groups.GroupTests.test_unknown_stops_at_group_without_refinement) ... ok
test_cli_build_group_and_atomic_refusal (test_proof_profile.ProfileTests.test_cli_build_group_and_atomic_refusal) ... ok
test_exact_program_only_and_no_cross_session_hits (test_proof_profile.ProfileTests.test_exact_program_only_and_no_cross_session_hits) ... ok
test_identical_rendering_is_required_on_all_targets (test_proof_profile.ProfileTests.test_identical_rendering_is_required_on_all_targets) ... ok
test_proof_timings_cover_entry_and_call_and_families (test_proof_profile.ProfileTests.test_proof_timings_cover_entry_and_call_and_families) ... ok
test_requirements_and_unknown_are_never_reused_as_proofs (test_proof_profile.ProfileTests.test_requirements_and_unknown_are_never_reused_as_proofs) ... ok
test_bad_mode_must_cancel (test_publication.NotifyPublicationTests.test_bad_mode_must_cancel) ... ok
test_joined_notify_machine_paths (test_publication.NotifyPublicationTests.test_joined_notify_machine_paths) ... ok
test_wait_must_clear_mask (test_publication.NotifyPublicationTests.test_wait_must_clear_mask) ... ok
test_cq_source_must_be_disjoint_and_complete (test_publication.PublicationTests.test_cq_source_must_be_disjoint_and_complete) ... ok
test_early_release_or_non_atomic_store (test_publication.PublicationTests.test_early_release_or_non_atomic_store) ... ok
test_reject_unknown_branch_and_extra_code (test_publication.PublicationTests.test_reject_unknown_branch_and_extra_code) ... ok
test_stack_and_all_paths (test_publication.PublicationTests.test_stack_and_all_paths) ... ok
test_stack_spill_and_return (test_publication.PublicationTests.test_stack_spill_and_return) ... ok
test_store_before_guard_would_touch_cancelled_row (test_publication.PublicationTests.test_store_before_guard_would_touch_cancelled_row) ... ok
test_transient_store_on_cancel (test_publication.PublicationTests.test_transient_store_on_cancel) ... ok
test_wrong_ticket_and_wrong_value (test_publication.PublicationTests.test_wrong_ticket_and_wrong_value) ... ok
test_no_head_release_on_mismatch (test_publication.ReceiptPublicationTests.test_no_head_release_on_mismatch) ... ok
test_sixteen_equality_patterns (test_publication.ReceiptPublicationTests.test_sixteen_equality_patterns) ... ok
test_wrong_expected_word_and_wrong_head (test_publication.ReceiptPublicationTests.test_wrong_expected_word_and_wrong_head) ... ok
test_all_capacities_and_wrap (test_queue.QueueTests.test_all_capacities_and_wrap) ... ok
test_completion_publication_order (test_queue.QueueTests.test_completion_publication_order) ... ok
test_distance_is_not_an_unbounded_reservation (test_queue.QueueTests.test_distance_is_not_an_unbounded_reservation) ... ok
test_invalid_capacity_never_reads_head (test_queue.QueueTests.test_invalid_capacity_never_reads_head) ... ok
test_removed_completion_field (test_queue.QueueTests.test_removed_completion_field) ... ok
test_wakeup_only_observes_low_bit (test_queue.QueueTests.test_wakeup_only_observes_low_bit) ... ok
test_negative_controls (test_queue.WakeupOrderTests.test_negative_controls) ... ok
test_ordered (test_queue.WakeupOrderTests.test_ordered) ... ok
test_changed_arithmetic_requires_a_new_certificate (test_ratio.RatioTests.test_changed_arithmetic_requires_a_new_certificate) ... ok
test_domain_and_exact_wide_products (test_ratio.RatioTests.test_domain_and_exact_wide_products) ... ok
test_preconditions_are_checked_even_without_the_extra_certificate (test_ratio.RatioTests.test_preconditions_are_checked_even_without_the_extra_certificate) ... ok
test_abi (test_receipt.ReceiptTests.test_abi) ... ok
test_contextual_identifiers (test_receipt.ReceiptTests.test_contextual_identifiers) ... ok
test_exact_cqe_or_retain_without_advancing (test_receipt.ReceiptTests.test_exact_cqe_or_retain_without_advancing) ... ok
test_graph_rechecks_receipt_independently (test_receipt.ReceiptTests.test_graph_rechecks_receipt_independently) ... ok
test_index_must_name_one_word_to_count (test_receipt.ReceiptTests.test_index_must_name_one_word_to_count) ... ok
test_intersection_on_live_edges (test_receipt.ReceiptTests.test_intersection_on_live_edges) ... ok
test_linear_exits_and_permissions (test_receipt.ReceiptTests.test_linear_exits_and_permissions) ... ok
test_model_rejects_bad_snapshots (test_receipt.ReceiptTests.test_model_rejects_bad_snapshots) ... ok
test_retained_arm_excluded_from_required_reads (test_receipt.ReceiptTests.test_retained_arm_excluded_from_required_reads) ... ok
test_cfg_verifier_rechecks_store_identity (test_record_facts.RecordFacts.test_cfg_verifier_rechecks_store_identity) ... ok
test_decisions (test_record_facts.RecordFacts.test_decisions) ... ok
test_model_and_checked_contract (test_record_facts.RecordFacts.test_model_and_checked_contract) ... ok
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
test_both_predicate_orders_and_tie_policies (test_reductions.IntegerReductions.test_both_predicate_orders_and_tie_policies) ... ok
test_keep_scalar_blocks_neon_fold_rewriting (test_reductions.IntegerReductions.test_keep_scalar_blocks_neon_fold_rewriting) ... ok
test_load_alignment_and_odd_remainders (test_reductions.IntegerReductions.test_load_alignment_and_odd_remainders) ... ok
test_malformed_input_and_invalid_contract_stop_before_the_pass (test_reductions.IntegerReductions.test_malformed_input_and_invalid_contract_stop_before_the_pass) ... ok
test_masks_and_guarded_shift_have_total_operands (test_reductions.IntegerReductions.test_masks_and_guarded_shift_have_total_operands) ... ok
test_only_opt_in_at_o2_o3_and_llvm_verifies_the_replacement (test_reductions.IntegerReductions.test_only_opt_in_at_o2_o3_and_llvm_verifies_the_replacement) ... ok
test_paired_halfwords_need_a_suitable_word_product_and_an_eligible_target (test_reductions.IntegerReductions.test_paired_halfwords_need_a_suitable_word_product_and_an_eligible_target) ... ok
test_raw_ir_counterexamples_do_not_create_a_plan (test_reductions.IntegerReductions.test_raw_ir_counterexamples_do_not_create_a_plan) ... ok
test_rewrite_requires_the_full_function_and_all_lanes (test_reductions.IntegerReductions.test_rewrite_requires_the_full_function_and_all_lanes) ... ok
test_sse2_never_assumes_positive_values_or_seed (test_reductions.IntegerReductions.test_sse2_never_assumes_positive_values_or_seed) ... ok
test_cli_writes_new_reduction_only (test_replay_shrink.ReducedReports.test_cli_writes_new_reduction_only) ... ok
test_exact_exit_condition_and_history (test_replay_shrink.ReducedReports.test_exact_exit_condition_and_history) ... ok
test_precondition_at_the_same_call_and_unrolled_instance (test_replay_shrink.ReducedReports.test_precondition_at_the_same_call_and_unrolled_instance) ... ok
test_publication_and_reordered_signals (test_replay_shrink.ReducedReports.test_publication_and_reordered_signals) ... ok
test_reject_stale_archive_equivalence_and_unknown (test_replay_shrink.ReducedReports.test_reject_stale_archive_equivalence_and_unknown) ... ok
test_two_verified_bodies_and_explicit_budget (test_replay_shrink.ReducedReports.test_two_verified_bodies_and_explicit_budget) ... ok
test_capture_handles_failure_and_preserves_old_file (test_report.ReportTests.test_capture_handles_failure_and_preserves_old_file) ... ok
test_failure_after_ir (test_report.ReportTests.test_failure_after_ir) ... ok
test_history_evidence_keeps_corpus_names_and_source_pairs (test_report.ReportTests.test_history_evidence_keeps_corpus_names_and_source_pairs) ... ok
test_includes_both_fusion_limit_series (test_report.ReportTests.test_includes_both_fusion_limit_series) ... ok
test_known_paths_are_shortened (test_report.ReportTests.test_known_paths_are_shortened) ... ok
test_live_totals_come_from_clean_guest_checks (test_report.ReportTests.test_live_totals_come_from_clean_guest_checks) ... ok
test_missing_git_does_not_assume_an_unversioned_directory (test_report.ReportTests.test_missing_git_does_not_assume_an_unversioned_directory) ... ok
test_module_corpora_do_not_inherit_the_last_file_name (test_report.ReportTests.test_module_corpora_do_not_inherit_the_last_file_name) ... ok
test_postconditions_are_counted_separately (test_report.ReportTests.test_postconditions_are_counted_separately) ... ok
test_summary_is_based_on_recorded_events (test_report.ReportTests.test_summary_is_based_on_recorded_events) ... ok
test_untrusted_output_stays_in_code_block (test_report.ReportTests.test_untrusted_output_stays_in_code_block) ... ok
test_examples (test_result_product.ResultProductTests.test_examples) ... ok
test_multiple_outputs_or_literal_factors_keep_the_ordinary_product (test_result_product.ResultProductTests.test_multiple_outputs_or_literal_factors_keep_the_ordinary_product) ... ok
test_projection_is_proved_even_without_other_claims (test_result_product.ResultProductTests.test_projection_is_proved_even_without_other_claims) ... ok
test_solver_budget_is_terminal (test_result_product.ResultProductTests.test_solver_budget_is_terminal) ... ok
test_zero_product_still_needs_two_defined_operands (test_result_product.ResultProductTests.test_zero_product_still_needs_two_defined_operands) ... ok
test_all_ready_paths (test_retry.RetryTests.test_all_ready_paths) ... ok
test_attempt_semantics_and_report (test_retry.RetryTests.test_attempt_semantics_and_report) ... ok
test_controls (test_retry.RetryTests.test_controls) ... ok
test_early_return_stops_observations (test_retry.RetryTests.test_early_return_stops_observations) ... ok
test_examples (test_retry_facts.RetryEdges.test_examples) ... ok
test_graph_rechecks_each_test (test_retry_facts.RetryEdges.test_graph_rechecks_each_test) ... ok
test_graph_rechecks_version_and_store (test_retry_facts.RetryEdges.test_graph_rechecks_version_and_store) ... ok
test_independent_observations (test_retry_facts.RetryEdges.test_independent_observations) ... ok
test_normal_and_exhausted (test_retry_facts.RetryEdges.test_normal_and_exhausted) ... ok
test_sample_checked_addition (test_retry_facts.RetryEdges.test_sample_checked_addition) ... ok
test_sibling_store_after_retry_and_changed_destination (test_retry_facts.RetryEdges.test_sibling_store_after_retry_and_changed_destination) ... ok
test_all_reviews_are_accounted_for (test_reviewed.ReviewTests.test_all_reviews_are_accounted_for) ... ok
test_contract_weakening_is_not_a_reviewed_build (test_reviewed.ReviewTests.test_contract_weakening_is_not_a_reviewed_build) ... ok
test_drift_in_each_artifact_and_in_audit_is_rejected (test_reviewed.ReviewTests.test_drift_in_each_artifact_and_in_audit_is_rejected) ... ok
test_even_a_comment_changes_the_review_without_changing_machine_code (test_reviewed.ReviewTests.test_even_a_comment_changes_the_review_without_changing_machine_code) ... ok
test_flags_and_mutation_do_not_leave_a_bundle (test_reviewed.ReviewTests.test_flags_and_mutation_do_not_leave_a_bundle) ... ok
test_record_stack_measurements_distinguish_incoming_arguments (test_reviewed.ReviewTests.test_record_stack_measurements_distinguish_incoming_arguments) ... ok
test_rejected_object_cannot_replace_previous_file (test_reviewed.ReviewTests.test_rejected_object_cannot_replace_previous_file) ... ok
test_retry_family_and_enumerated_claims_require_distinct_approvals (test_reviewed.ReviewTests.test_retry_family_and_enumerated_claims_require_distinct_approvals) ... ok
test_boundaries_and_errors_in_a_single_stream (test_revisions.IncrementalProofTests.test_boundaries_and_errors_in_a_single_stream) ... ok
test_bounded_lru_and_rollback (test_revisions.IncrementalProofTests.test_bounded_lru_and_rollback) ... ok
test_change_helper_then_contract_and_revert (test_revisions.IncrementalProofTests.test_change_helper_then_contract_and_revert) ... ok
test_digest_alone_never_preserves_a_proof_or_an_event_order (test_revisions.IncrementalProofTests.test_digest_alone_never_preserves_a_proof_or_an_event_order) ... ok
test_module_locations_and_no_outputs (test_revisions.IncrementalProofTests.test_module_locations_and_no_outputs) ... ok
test_original_and_fused_guards_are_both_checked (test_revisions.IncrementalProofTests.test_original_and_fused_guards_are_both_checked) ... ok
test_structural_checks_and_ordered_fold_cannot_be_bypassed (test_revisions.IncrementalProofTests.test_structural_checks_and_ordered_fold_cannot_be_bypassed) ... ok
test_unknown_does_not_authorize_a_later_revision (test_revisions.IncrementalProofTests.test_unknown_does_not_authorize_a_later_revision) ... ok
test_checkout_is_refused_before_any_source_change (test_rollover.RolloverTests.test_checkout_is_refused_before_any_source_change) ... ok
test_drift_during_run_is_detected_and_restored (test_rollover.RolloverTests.test_drift_during_run_is_detected_and_restored) ... ok
test_failed_boot_restores_both_files (test_rollover.RolloverTests.test_failed_boot_restores_both_files) ... ok
test_only_initialization_and_client_opt_in_are_inserted (test_rollover.RolloverTests.test_only_initialization_and_client_opt_in_are_inserted) ... ok
test_wrong_version_and_duplicate_markers_fail_closed (test_rollover.RolloverTests.test_wrong_version_and_duplicate_markers_fail_closed) ... ok
test_alias_chain_does_not_duplicate_a_predicate (test_saved_flags.SavedFlags.test_alias_chain_does_not_duplicate_a_predicate) ... ok
test_cfg_tracks_real_predicate_and_each_incoming_edge (test_saved_flags.SavedFlags.test_cfg_tracks_real_predicate_and_each_incoming_edge) ... ok
test_decisions (test_saved_flags.SavedFlags.test_decisions) ... ok
test_each_subject_and_version_is_separate (test_saved_flags.SavedFlags.test_each_subject_and_version_is_separate) ... ok
test_graph_cache_retains_polarity_and_checks_each_path_again (test_saved_flags.SavedFlags.test_graph_cache_retains_polarity_and_checks_each_path_again) ... ok
test_no_extra_loads_or_guards (test_saved_flags.SavedFlags.test_no_extra_loads_or_guards) ... ok
test_checked_copies_and_repeated_updates (test_shifted.DisplacedTests.test_checked_copies_and_repeated_updates) ... ok
test_dynamic_paths_and_high_induction (test_shifted.DisplacedTests.test_dynamic_paths_and_high_induction) ... ok
test_examples (test_shifted.DisplacedTests.test_examples) ... ok
test_boundary_and_unchanged_neighbours (test_shifted_prefix.ShiftedPrefixTests.test_boundary_and_unchanged_neighbours) ... ok
test_decisions (test_shifted_prefix.ShiftedPrefixTests.test_decisions) ... ok
test_graph_rechecks_the_store_not_the_local_spelling (test_shifted_prefix.ShiftedPrefixTests.test_graph_rechecks_the_store_not_the_local_spelling) ... ok
test_last_written_word_cannot_be_framed_out (test_shifted_prefix.ShiftedPrefixTests.test_last_written_word_cannot_be_framed_out) ... ok
test_no_region_for_a_conflicting_exclusive_call (test_shifted_prefix.ShiftedPrefixTests.test_no_region_for_a_conflicting_exclusive_call) ... ok
test_checked_minimum_and_sign (test_signed.SignedTests.test_checked_minimum_and_sign) ... ok
test_checked_pair_witness_cannot_change_numerator (test_signed.SignedTests.test_checked_pair_witness_cannot_change_numerator) ... ok
test_division_interval_hulls (test_signed.SignedTests.test_division_interval_hulls) ... ok
test_examples (test_signed.SignedTests.test_examples) ... ok
test_signed_call_and_status (test_signed.SignedTests.test_signed_call_and_status) ... ok
test_signed_replay_and_relations (test_signed.SignedTests.test_signed_replay_and_relations) ... ok
test_undefined_signed_contract (test_signed.SignedTests.test_undefined_signed_contract) ... ok
test_views_constants_and_abi (test_signed.SignedTests.test_views_constants_and_abi) ... ok
test_archive_requires_the_exact_prior_script (test_signed_queries.SignedQueries.test_archive_requires_the_exact_prior_script) ... ok
test_select_only_for_equal_whole_terms (test_signed_queries.SignedQueries.test_select_only_for_equal_whole_terms) ... ok
test_signed_quotients_and_inequality (test_signed_queries.SignedQueries.test_signed_quotients_and_inequality) ... ok
test_unknown_stops_at_the_same_question (test_signed_queries.SignedQueries.test_unknown_stops_at_the_same_question) ... ok
test_cache_key_includes_profile_even_with_identical_input_ir (test_simd.Evidence.test_cache_key_includes_profile_even_with_identical_input_ir) ... ok
test_cli_profiles_and_required_computation (test_simd.Evidence.test_cli_profiles_and_required_computation) ... ok
test_neither_ir_alone_nor_register_use_is_sufficient (test_simd.Evidence.test_neither_ir_alone_nor_register_use_is_sufficient) ... ok
test_proof_or_gate_failure_never_publishes_files (test_simd.Evidence.test_proof_or_gate_failure_never_publishes_files) ... ok
test_require_named_export_on_every_target (test_simd.Evidence.test_require_named_export_on_every_target) ... ok
test_scalar_policy_reaches_helpers_and_rejects_bad_names (test_simd.Evidence.test_scalar_policy_reaches_helpers_and_rejects_bad_names) ... ok
test_selective_fallback_preserves_raw_proof_and_parallel_data_code (test_simd.Evidence.test_selective_fallback_preserves_raw_proof_and_parallel_data_code) ... ok
test_wasm_evidence_uses_code_and_linking_not_data_or_imports (test_simd.Evidence.test_wasm_evidence_uses_code_and_linking_not_data_or_imports) ... ok
test_abi_may_change_features_only (test_simd.Profiles.test_abi_may_change_features_only) ... ok
test_alias_contract_does_not_exclude_shared_input_or_assume_extra_alignment (test_simd.Profiles.test_alias_contract_does_not_exclude_shared_input_or_assume_extra_alignment) ... ok
test_concurrent_profile_switches_do_not_change_outputs (test_simd.Profiles.test_concurrent_profile_switches_do_not_change_outputs) ... ok
test_explicit_and_target_local (test_simd.Profiles.test_explicit_and_target_local) ... ok
test_mixed_module_protects_transitive_helpers (test_simd.Profiles.test_mixed_module_protects_transitive_helpers) ... ok
test_simd_does_not_bypass_the_graph_verifier (test_simd.Profiles.test_simd_does_not_bypass_the_graph_verifier) ... ok
test_unprotected_memory_ops_and_explicit_vectors_rejected (test_simd.Profiles.test_unprotected_memory_ops_and_explicit_vectors_rejected) ... ok
test_attribution_never_guesses_an_unknown_symbol_or_unreported_cost (test_simd_notes.SimdNotes.test_attribution_never_guesses_an_unknown_symbol_or_unreported_cost) ... ok
test_cli_and_explicit_scalar_policy (test_simd_notes.SimdNotes.test_cli_and_explicit_scalar_policy) ... ok
test_diagnostic_failures_leave_no_directory (test_simd_notes.SimdNotes.test_diagnostic_failures_leave_no_directory) ... ok
test_even_a_positive_remark_never_passes_the_machine_gate (test_simd_notes.SimdNotes.test_even_a_positive_remark_never_passes_the_machine_gate) ... ok
test_excess_messages_are_counted (test_simd_notes.SimdNotes.test_excess_messages_are_counted) ... ok
test_remarks_do_not_change_any_output_across_concurrent_profiles (test_simd_notes.SimdNotes.test_remarks_do_not_change_any_output_across_concurrent_profiles) ... ok
test_boundaries_and_new_state (test_slices.SliceTests.test_boundaries_and_new_state) ... ok
test_decisions (test_slices.SliceTests.test_decisions) ... ok
test_observer_uses_the_absolute_address (test_slices.SliceTests.test_observer_uses_the_absolute_address) ... ok
test_record_slices_and_lexical_lifetime (test_slices.SliceTests.test_record_slices_and_lexical_lifetime) ... ok
test_slice_guards_require_actual_dominating_bound (test_slices.SliceTests.test_slice_guards_require_actual_dominating_bound) ... ok
test_snapshot_is_a_position_not_a_recomputed_expression (test_slices.SliceTests.test_snapshot_is_a_position_not_a_recomputed_expression) ... ok
test_wrong_requirement_reports_the_selected_row (test_slices.SliceTests.test_wrong_requirement_reports_the_selected_row) ... ok
test_bindings_and_limits (test_specialize.SpecializationTests.test_bindings_and_limits) ... ok
test_cannot_mask_an_invalid_source_or_collide (test_specialize.SpecializationTests.test_cannot_mask_an_invalid_source_or_collide) ... ok
test_cli_writes_new_source_only (test_specialize.SpecializationTests.test_cli_writes_new_source_only) ... ok
test_every_capacity_and_arithmetic_edge (test_specialize.SpecializationTests.test_every_capacity_and_arithmetic_edge) ... ok
test_header_templates_are_not_executable_source (test_specialize.SpecializationTests.test_header_templates_are_not_executable_source) ... ok
test_linear_arguments_stay_live (test_specialize.SpecializationTests.test_linear_arguments_stay_live) ... ok
test_name_and_effects_are_preserved (test_specialize.SpecializationTests.test_name_and_effects_are_preserved) ... ok
test_reject_edited_body_or_binding (test_specialize.SpecializationTests.test_reject_edited_body_or_binding) ... ok
test_constant_gate_removes_only_the_disabled_acquire (test_specialize_flags.FlagSpecialization.test_constant_gate_removes_only_the_disabled_acquire) ... ok
test_helper_boundary_and_newline_separated_labels (test_specialize_flags.FlagSpecialization.test_helper_boundary_and_newline_separated_labels) ... ok
test_ownership_effects_and_workspace_offsets (test_specialize_flags.FlagSpecialization.test_ownership_effects_and_workspace_offsets) ... ok
test_pipe_recompiles_and_never_introduces_a_read (test_specialize_flags.FlagSpecialization.test_pipe_recompiles_and_never_introduces_a_read) ... ok
test_selected_signature_and_truth_table (test_specialize_flags.FlagSpecialization.test_selected_signature_and_truth_table) ... ok
test_strict_input_and_output_types (test_specialize_flags.FlagSpecialization.test_strict_input_and_output_types) ... ok
test_budget_is_still_a_failure (test_static_prefix.StaticPoint.test_budget_is_still_a_failure) ... ok
test_decisions (test_static_prefix.StaticPoint.test_decisions) ... ok
test_full_induction_and_erasure (test_static_prefix.StaticPoint.test_full_induction_and_erasure) ... ok
test_independent_members_and_exact_positions (test_static_prefix.StaticPoint.test_independent_members_and_exact_positions) ... ok
test_different_positions_on_both_sides_of_each_word_boundary (test_strata_prefix.PrefixTests.test_different_positions_on_both_sides_of_each_word_boundary) ... ok
test_exact_completion_after_crossing_a_page (test_strata_prefix.PrefixTests.test_exact_completion_after_crossing_a_page) ... ok
test_invalid_state_rejected_without_writing (test_strata_prefix.PrefixTests.test_invalid_state_rejected_without_writing) ... ok
test_stale_claim_and_status_bypasses (test_strata_prefix.PrefixTests.test_stale_claim_and_status_bypasses) ... ok
test_distance_reference_and_borders (test_strata_ticks.StrataTicksTests.test_distance_reference_and_borders) ... ok
test_free_closer_neighbor_is_sufficient (test_strata_ticks.StrataTicksTests.test_free_closer_neighbor_is_sufficient) ... ok
test_medians_include_unfinished_work_separately (test_strata_ticks.StrataTicksTests.test_medians_include_unfinished_work_separately) ... ok
test_replay_first_round_trip_and_all_decisions (test_strata_ticks.StrataTicksTests.test_replay_first_round_trip_and_all_decisions) ... ok
test_all_offsets_lengths_and_untouched_neighbours (test_sum_limits.Extents.test_all_offsets_lengths_and_untouched_neighbours) ... ok
test_cfg_mutations_do_not_reuse_the_source_bound (test_sum_limits.Extents.test_cfg_mutations_do_not_reuse_the_source_bound) ... ok
test_decisions (test_sum_limits.Extents.test_decisions) ... ok
test_exact_width_of_the_derived_sum (test_sum_limits.Extents.test_exact_width_of_the_derived_sum) ... ok
test_cfg_obligation_is_bound_to_consumed_values (test_sumsq.OrderedSquares.test_cfg_obligation_is_bound_to_consumed_values) ... ok
test_decisions (test_sumsq.OrderedSquares.test_decisions) ... ok
test_request_blocks_publication_and_keeps_proof_counts (test_sumsq.OrderedSquares.test_request_blocks_publication_and_keeps_proof_counts) ... ok
test_scale_and_index_counterexamples_really_differ (test_sumsq.OrderedSquares.test_scale_and_index_counterexamples_really_differ) ... ok
test_address_spaces_and_overflow (test_system_layout.SystemLayoutTests.test_address_spaces_and_overflow) ... ok
test_declared_layout_rules (test_system_layout.SystemLayoutTests.test_declared_layout_rules) ... ok
test_fixed_record_abi (test_system_layout.SystemLayoutTests.test_fixed_record_abi) ... ok
test_independent_layout_recheck (test_system_layout.SystemLayoutTests.test_independent_layout_recheck) ... ok
test_invalid_space_in_graph (test_system_layout.SystemLayoutTests.test_invalid_space_in_graph) ... ok
test_maximum_padding_and_name_collision (test_system_layout.SystemLayoutTests.test_maximum_padding_and_name_collision) ... ok
test_provenance_cannot_be_forged (test_system_layout.SystemLayoutTests.test_provenance_cannot_be_forged) ... ok
test_batch_continues_after_unknown_without_producing_an_object (test_unknown.UnknownTests.test_batch_continues_after_unknown_without_producing_an_object) ... ok
test_exact_unproved_item_and_no_object (test_unknown.UnknownTests.test_exact_unproved_item_and_no_object) ... ok
test_missing_reason_never_moves_the_location_or_creates_a_witness (test_unknown.UnknownTests.test_missing_reason_never_moves_the_location_or_creates_a_witness) ... ok
test_exact_prefix_no_solver_retry (test_unknown_export.UnknownExportTests.test_exact_prefix_no_solver_retry) ... ok
test_existing_file_and_symlink_not_overwritten (test_unknown_export.UnknownExportTests.test_existing_file_and_symlink_not_overwritten) ... ok
test_multiple_diagnostics_choose_first_unknown_in_source_order (test_unknown_export.UnknownExportTests.test_multiple_diagnostics_choose_first_unknown_in_source_order) ... ok
test_success_and_false_have_no_diagnostic_dump (test_unknown_export.UnknownExportTests.test_success_and_false_have_no_diagnostic_dump) ... ok
test_cli_retains_failure_and_refuses_to_replace_a_report (test_unknown_profile.ProfileTests.test_cli_retains_failure_and_refuses_to_replace_a_report) ... ok
test_isolated_timeout_cannot_be_a_proof (test_unknown_profile.ProfileTests.test_isolated_timeout_cannot_be_a_proof) ... ok
test_known_shapes (test_unknown_profile.ProfileTests.test_known_shapes) ... ok
test_rejects_noncanonical_transcripts_before_any_replay (test_unknown_profile.ProfileTests.test_rejects_noncanonical_transcripts_before_any_replay) ... ok
test_replay_does_not_change_unknown (test_unknown_profile.ProfileTests.test_replay_does_not_change_unknown) ... ok
test_decisions (test_unwritten.NoStoreTests.test_decisions) ... ok
test_graph_store_is_counted_even_if_source_did_not_contain_it (test_unwritten.NoStoreTests.test_graph_store_is_counted_even_if_source_did_not_contain_it) ... ok
test_restore_and_replay (test_unwritten.NoStoreTests.test_restore_and_replay) ... ok
test_retry_exhausted_and_early_return (test_unwritten.NoStoreTests.test_retry_exhausted_and_early_return) ... ok
test_boundary_and_abi (test_values.ValueClassTests.test_boundary_and_abi) ... ok
test_controls (test_values.ValueClassTests.test_controls) ... ok
test_input_validation (test_values.ValueClassTests.test_input_validation) ... ok
test_smart_cast_and_refusal (test_values.ValueClassTests.test_smart_cast_and_refusal) ... ok
test_wrong_test_edge_cannot_license_a_cast (test_values.ValueClassTests.test_wrong_test_edge_cannot_license_a_cast) ... ok
test_archived_measurements_and_negative_controls (test_vector_evidence.IndependentEvidence.test_archived_measurements_and_negative_controls) ... ok
test_bounds_reject_dropped_carry_and_incorrect_product_limits (test_vector_evidence.IndependentEvidence.test_bounds_reject_dropped_carry_and_incorrect_product_limits) ... ok
test_incorrect_flags_and_lane_changes_are_satisfiable (test_vector_evidence.IndependentEvidence.test_incorrect_flags_and_lane_changes_are_satisfiable) ... ok
test_linked_arm_page_and_vector_offset (test_vector_evidence.IndependentEvidence.test_linked_arm_page_and_vector_offset) ... ok
test_linked_x86_negative_displacement_and_constant (test_vector_evidence.IndependentEvidence.test_linked_x86_negative_displacement_and_constant) ... ok
test_reject_out_of_bounds_reads_poison_and_unchecked_forms (test_vector_evidence.IndependentEvidence.test_reject_out_of_bounds_reads_poison_and_unchecked_forms) ... ok
test_require_both_layouts_and_balanced_pairs (test_vector_evidence.IndependentEvidence.test_require_both_layouts_and_balanced_pairs) ... ok
test_signed_max_requires_independent_proof_of_every_sign_bit (test_vector_evidence.IndependentEvidence.test_signed_max_requires_independent_proof_of_every_sign_bit) ... ok
test_unknown_is_not_a_pass (test_vector_evidence.IndependentEvidence.test_unknown_is_not_a_pass) ... ok
test_binary_identity_types_and_memory_are_checked_on_actual_bytes (test_wasm_host.HostTests.test_binary_identity_types_and_memory_are_checked_on_actual_bytes) ... ok
test_exposure_requires_a_public_procedure (test_wasm_host.HostTests.test_exposure_requires_a_public_procedure) ... ok
test_flag_is_an_i32_on_the_wire_and_a_union_in_typescript (test_wasm_host.HostTests.test_flag_is_an_i32_on_the_wire_and_a_union_in_typescript) ... ok
test_only_direct_call_relocations_are_accepted_before_linking (test_wasm_host.HostTests.test_only_direct_call_relocations_are_accepted_before_linking) ... ok
test_relocations_cannot_be_published_as_executable_code (test_wasm_host.HostTests.test_relocations_cannot_be_published_as_executable_code) ... ok
test_reordered_selection_is_stable (test_wasm_host.HostTests.test_reordered_selection_is_stable) ... ok
test_selected_symbols_and_signature (test_wasm_host.HostTests.test_selected_symbols_and_signature) ... ok
test_simd_diagnostic_replay_keeps_exports (test_wasm_host.HostTests.test_simd_diagnostic_replay_keeps_exports) ... ok
test_auto_defers_unrolling_only_for_the_vector_body (test_wasm_masks.MaskTests.test_auto_defers_unrolling_only_for_the_vector_body) ... ok
test_budget_and_shapes (test_wasm_masks.MaskTests.test_budget_and_shapes) ... ok
test_explicit_decisions_and_non_wasm_targets (test_wasm_masks.MaskTests.test_explicit_decisions_and_non_wasm_targets) ... ok
test_instruction_replay_rejects_bad_addresses_lanes_and_unsupported_effects (test_wasm_masks.MaskTests.test_instruction_replay_rejects_bad_addresses_lanes_and_unsupported_effects) ... ok
test_mixed_loop_metadata_and_false_or_unsafe_programs (test_wasm_masks.MaskTests.test_mixed_loop_metadata_and_false_or_unsafe_programs) ... ok
test_export_without_table_is_unchanged (test_wasm_tables.LookupTables.test_export_without_table_is_unchanged) ... ok
test_nested_function_and_separate_simd_replay (test_wasm_tables.LookupTables.test_nested_function_and_separate_simd_replay) ... ok
test_second_candidate_is_fully_checked_and_never_accepted_with_data (test_wasm_tables.LookupTables.test_second_candidate_is_fully_checked_and_never_accepted_with_data) ... ok
test_selective_export_preserves_the_plain_object_and_raw_ir (test_wasm_tables.LookupTables.test_selective_export_preserves_the_plain_object_and_raw_ir) ... ok
test_controls (test_when.WhenTests.test_controls) ... ok
test_lazy_evaluation_and_single_subject (test_when.WhenTests.test_lazy_evaluation_and_single_subject) ... ok
test_numerical_and_resource_outcomes (test_when.WhenTests.test_numerical_and_resource_outcomes) ... ok
test_subjectless_and_exhaustive (test_when.WhenTests.test_subjectless_and_exhaustive) ... ok
test_escaped_pointer_and_incomplete_second_frontend (test_windows.WindowTests.test_escaped_pointer_and_incomplete_second_frontend) ... ok
test_explicit_and_unambiguous_loans (test_windows.WindowTests.test_explicit_and_unambiguous_loans) ... ok
test_ir_coordinates_and_order (test_windows.WindowTests.test_ir_coordinates_and_order) ... ok
test_maximum_pitch_and_address_refutations (test_windows.WindowTests.test_maximum_pitch_and_address_refutations) ... ok
test_no_publication_on_refusal_or_unknown (test_windows.WindowTests.test_no_publication_on_refusal_or_unknown) ... ok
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
test_abi_is_nominal_and_preserves_old_versions (test_workspaces.WorkspaceTests.test_abi_is_nominal_and_preserves_old_versions) ... ok
test_decisions (test_workspaces.WorkspaceTests.test_decisions) ... ok
test_distinct_ownership_and_whole_borrow (test_workspaces.WorkspaceTests.test_distinct_ownership_and_whole_borrow) ... ok
test_graph_rechecks_layout_and_borrow_origins (test_workspaces.WorkspaceTests.test_graph_rechecks_layout_and_borrow_origins) ... ok
test_local_aliases_and_chunk_segments (test_workspaces.WorkspaceTests.test_local_aliases_and_chunk_segments) ... ok
test_mutation_counterexample_keeps_aggregate_shape (test_workspaces.WorkspaceTests.test_mutation_counterexample_keeps_aggregate_shape) ... ok
test_padding_and_build_provenance (test_workspaces.WorkspaceTests.test_padding_and_build_provenance) ... ok
test_precondition_at_the_group_call (test_workspaces.WorkspaceTests.test_precondition_at_the_group_call) ... ok
test_projection_and_replay (test_workspaces.WorkspaceTests.test_projection_and_replay) ... ok

----------------------------------------------------------------------
Ran 1085 tests in 648.279s

OK

$ python3 -B verification/protocol.py
PASS bounded slot language: 8190 traces, 22 accepted (6 publish, 16 cancel), 8168 rejected
PASS branching slots: 25725 programs, 225 accepted, 25500 rejected, 450 paths executed
PASS CFG joins: 27783 programs, 329 accepted, 27454 rejected, 658 paths executed, 26 phi values
PASS receipt joins: 11664 programs, 2951 accepted, 8713 rejected, 5902 paths executed
PASS ordered resources: 6144 programs, 912 accepted, 5232 rejected, 160 releases

$ python3 -B verification/rust_frontend.py
   Compiling aidc v0.1.0 (<project>)
    Finished `test` profile [unoptimized + debuginfo] target(s) in 45.33s
     Running unittests rust/lib.rs (target/debug/build/aidc/e2f885d531fa03b6/out/aidc-e2f885d531fa03b6)

running 39 tests
test check::shift_ranges::fixed_bits_move_with_the_value ... ok
test check::shift_ranges::exact_intervals_including_wraps ... ok
test parser::workspaces::tests::address_one_group_and_reject_a_different_nominal_layout ... ok
test guide::tests::unknown_and_ambiguous_examples_do_not_print_source ... ok
test parser::workspaces::tests::alignment_and_aggregate_size_are_checked_before_codegen ... ok
test parser::workspaces::tests::declared_alignment_does_not_change_word_width ... ok
test post::float::tests::compact_predicate_matches_ieee_equality_or_two_nans_for_every_pair ... ok
test post::float::tests::deferred_obligations_have_the_same_failure_condition ... ok
test post::float::tests::exponent_classification_includes_subnormals_but_excludes_both_infinities ... ok
test post::float::tests::bit_predicates_and_partition_hold_for_arbitrary_ieee_inputs ... ok
test post::tests::chronological_sites_keep_global_positions_and_stop_at_siblings ... ok
test post::tests::constant_reads_observe_the_latest_store_through_aliases ... ok
test post::float::tests::unsigned_keys_match_the_four_ordered_ieee_relations ... ok
test post::tests::dynamic_index_keeps_every_choice_and_one_observation ... ok
test guide::tests::embedded_examples_and_diagnostic_coverage ... ok
test revisions::tests::cache_bounds_and_all_comparison_components ... ok
test revisions::tests::never_reuse_after_reordering_acquires_or_changing_a_claim ... ok
test post::tests::displaced_frame_includes_both_endpoints_and_excludes_neighbours ... ok
test revisions::tests::requested_recurrence_checked_on_every_revision ... ok
test solver::tests::a_comment_never_makes_an_independent_claim_vacuous ... ok
test solver::tests::adapter_keeps_the_unknown_claim_and_rejects_an_unrelated_index ... ok
test solver::tests::bool_witness_keeps_its_sort_and_bridge_width ... ok
test solver::tests::contextual_cost_counts_or_without_requiring_any_nested_ite ... ok
test solver::tests::contextual_cost_counts_repeated_references_without_expanding_the_term ... ok
test solver::tests::dense_order_bounds_preprocessing_only ... ok
test solver::tests::dependency_depth_does_not_count_parallel_products_or_repeated_operands ... ok
test solver::tests::embedded_adapter_cannot_relabel_or_truncate_a_failure ... ok
test post::tests::known_indices_name_exactly_the_selected_word ... ok
test solver::tests::indexed_history_uses_the_bitvector_tactic_without_overriding_products ... ok
test solver::tests::native_model_has_exact_word_sizes_and_structure ... ok
test solver::tests::groups_cover_the_exact_sequence_once_and_preserve_calls ... ok
test solver::tests::product_strategy_follows_only_exact_aliases ... ok
test solver::tests::select_product_strategy_before_solving_and_keep_join_priority ... ok
test solver::tests::signed_checks_preserve_opcode_width_and_operand_order ... ok
test solver::tests::product_predicates_with_shared_or_independent_joins ... ok
test sumsq::tests::preserve_linked_fold_and_multiplication_width ... ok
test sumsq::tests::no_repetition_skipped_elements_or_missing_induction ... ok
test sumsq::tests::require_exact_initial_word_even_for_a_signed_zero ... ok
test revisions::tests::recheck_changes_and_never_admit_incomplete_or_failed_revisions ... ok

test result: ok. 39 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 3.39s

     Running unittests rust/main.rs (target/debug/build/aidc/b71ba3c77a3de4e6/out/aidc_rs-b71ba3c77a3de4e6)

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

     Running tests/frontend.rs (target/debug/build/aidc/41408acfa8960ac6/out/frontend-41408acfa8960ac6)

running 74 tests
test all_64_fields_are_required ... ok
test bounded_range_and_mutable_joins ... ok
test a_drop_before_an_out_of_band_store_widens_the_frame ... ok
test call_limits_precede_proofs_and_survive_discarded_scopes ... ok
test buffer_coordinates_are_global_and_counterexamples_are_sparse ... ok
test cli_preserves_existing_files_on_failure ... ok
test buffer_size_does_not_unroll_the_solver_model ... ok
test compiler_constants_and_staged_fields_keep_their_own_copies ... ok
test checked_range_calls_cannot_lend_facts_to_a_new_version ... ok
test constants_are_checked_and_enums_remain_nominal ... ok
test contracts_reject_invalid_types_before_solving ... ok
test compact_loops_keep_every_proof_and_peel_the_exact_tail ... ok
test decimal_choices_get_an_actionable_type_hint ... ok
test deeply_nested_contracts_and_constants_are_diagnostics ... ok
test diagnostic_span_notes_and_spelling_are_public ... ok
test distinct_module_names_and_private_implementation ... ok
test dynamic_groups_capture_once_and_retry_each_observation ... ok
test conjugation_requires_every_row_and_column ... ok
test effectful_calls_prove_memory_versions_before_llvm ... ok
test evaluation_order_survives_wire_packing ... ok
test every_limit_in_both_word_sizes ... ok
test exclusive_call_requires_disjoint_operands_and_preserves_no_stores ... ok
test executable_logical_connectives_require_a_boolean_right_operand ... ok
test exhaustive_and_lazy_when ... ok
test explicit_offsets_and_address_domains ... ok
test edit_block_tracks_each_field_and_previous_version ... ok
test floating_profile_and_deep_arithmetic ... ok
test fuse_compatible_capacity_checks_only ... ok
test history_operators_require_a_postcondition_and_a_signal ... ok
test interval_tests_preserve_one_observation_and_project_both_edges ... ok
test coordinate_requirements_are_checked_before_using_the_reduction ... ok
test ipc_and_wire_use_the_frozen_decoder ... ok
test join_intersects_read_sets_and_excludes_retained_arm ... ok
test joins_keep_only_dominating_names_and_live_ranges ... ok
test joins_merge_values_without_merging_slot_identity ... ok
test keep_going_collects_independent_errors_only ... ok
test lexical_positions_and_literal_limits ... ok
test library_line_endings_match_the_cli_for_comments_and_diagnostics ... ok
test loan_names_are_not_scalar_requirements ... ok
test local_loop_selection_and_retry_labels ... ok
test logical_chains_keep_the_existing_expression_depth_limit ... ok
test move_and_borrows_preserve_identity ... ok
test named_store_offsets_do_not_truncate_or_repeat_observations ... ok
test nested_and_checked_joins_have_real_predecessors ... ok
test nested_block_and_expression_budgets_are_independent ... ok
test invariant_initialization_preservation_exit_and_no_vacuous_zero_trip ... ok
test nested_input_limits_are_diagnostics ... ok
test nested_signed_blocks_and_arithmetic_keep_both_depth_budgets ... ok
test nested_slice_failures_and_expressions_keep_both_depth_budgets ... ok
test nested_traversals_share_both_depth_budgets_with_slice_failures ... ok
test no_write_before_cancel_and_release_last ... ok
test only_fully_observed_receipts_can_be_consumed ... ok
test ordinary_bounds_handle_min_and_max ... ok
test nested_boolean_conditions_share_both_depth_budgets ... ok
test prefix_is_lazy_and_cannot_be_negated_or_used_as_a_premise ... ok
test private_functions_and_non_recursive_calls ... ok
test proof_walk_keeps_the_full_block_and_expression_budgets_on_either_edge ... ok
test retry_edges_are_original_predicates ... ok
test retry_requires_a_limit_and_an_explicit_failure_path ... ok
test rv64_uses_signed_extension_for_calls_only ... ok
test pre_loop_addresses_survive_induction_only_with_a_stable_origin ... ok
test simd_raw_profiles_match_the_target ... ok
test float_cast_preprocessing_keeps_theory_obligations_and_models ... ok
test slots_and_signals_are_not_wasm_values ... ok
test simd_aliases_and_protected_protocol_calls_are_opt_in ... ok
test terminal_when_fallback_uses_the_same_ir_as_a_guard ... ok
test single_arbitrary_position_is_shared_and_never_escapes_into_the_abi ... ok
test two_independent_field_masks_and_phis ... ok
test typed_record_dispatch_and_release_order ... ok
test value_class_evidence_is_path_local ... ok
test wire_rejects_bad_layout_and_truncation ... ok
test wrong_resource_paths ... ok
test traversal_keeps_the_latch_and_checks_nonfinal_calls ... ok
test subranges_are_bounded_on_success_and_cannot_escape ... ok

test result: ok. 74 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 10.40s

     Running tests/one_shot.rs (target/debug/build/aidc/927135283744434f/out/one_shot-927135283744434f)

running 7 tests
test burst_of_old_signals_stays_on_retired_objects ... ok
test delivery_wins_or_cancel_is_too_early ... ok
test expired_senders_cannot_be_rebound_as_waiters ... ok
test foreign_ring_and_corrupt_cancelled_cqe_cannot_retire_the_wait ... ok
test matching_two_requests_requires_teardown ... ok
test quota_dup_and_full_queue_fail_before_publication ... ok
test same_row_and_mask_out_of_order_late_reply ... ok

test result: ok. 7 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s

   Doc-tests aidc

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

    Finished `dev` profile [unoptimized + debuginfo] target(s) in 0.08s
   Compiling aidc v0.1.0 (<project>)
    Finished `release` profile [optimized] target(s) in 50.44s
PASS bounded slot language: 8190 traces, 22 accepted (6 publish, 16 cancel), 8168 rejected
PASS branching slots: 25725 programs, 225 accepted, 25500 rejected, 450 paths executed
PASS CFG joins: 27783 programs, 329 accepted, 27454 rejected, 658 paths executed, 26 phi values
PASS receipt joins: 11664 programs, 2951 accepted, 8713 rejected, 5902 paths executed
PASS ordered resources: 6144 programs, 912 accepted, 5232 rejected, 160 releases
PASS debug: 92820 cases, 7576 identical IR, 85244 identical codes and positions (47 error codes)
PASS release: 92820 cases, 7576 identical IR, 85244 identical codes and positions (47 error codes)
PASS Rust CLI: frozen IPC IR

$ python3 -B verification/retry_contracts.py --rust
PASS retry edges: 86 cases, {'OK': 43, 'E16': 7, 'E24': 15, 'E34': 1, 'E91': 18, 'E94': 1, 'E13': 1}
PASS debug: 86 cases, 43 identical IR, 43 identical codes and positions (6 error codes)
PASS release: 86 cases, 43 identical IR, 43 identical codes and positions (6 error codes)
PASS retry bit masks: 192 cases, {'OK': 8, 'E24': 184}
PASS debug: 192 cases, 8 identical IR, 184 identical codes and positions (1 error codes)
PASS release: 192 cases, 8 identical IR, 184 identical codes and positions (1 error codes)

$ python3 -B verification/postconditions.py --rust
PASS --keep-going: five protocol errors and two counterexamples in 2 CLI(s)
PASS large batch: 12288 claims and final E72 in 2 front ends
PASS contract corpus: 163 programs, 49 accepted, 160 clauses proved, 34 false, 14 undefined, 66 static errors
PASS debug: 163 cases, 49 identical IR, 114 identical codes and positions (13 error codes)
PASS release: 163 cases, 49 identical IR, 114 identical codes and positions (13 error codes)
PASS Rust proof CLI: diagnostics, 6 solver failures and 8 model controls
PASS Rust E74: 24 precise diagnostics, exact query prefixes, no IR
PASS Rust product checks: full u32/u64 overflow witnesses and fixed 5000 ms limit
Contract token mutations: 5922, including 79 E72
PASS debug: 5922 cases, 47 identical IR, 5875 identical codes and positions (22 error codes)
PASS release: 5922 cases, 47 identical IR, 5875 identical codes and positions (22 error codes)
PASS proof replay clamp: 3 clauses, 2 encodings
PASS proof replay accept_cqe: 7 clauses, 2 encodings
PASS proof replay fanout: 9 clauses, 2 encodings
PASS proof replay relay: 5 clauses, 2 encodings
PASS proof replay post_notify: 7 clauses, 2 encodings

$ python3 -B verification/system_contracts.py --rust
PASS system programs: 3811 cases, {'OK': 1609, 'E72': 431, 'E16': 270, 'E24': 273, 'E02': 31, 'E21': 16, 'E11': 27, 'E87': 42, 'E86': 11, 'E80': 28, 'E70': 41, 'E71': 33, 'E81': 6, 'E55': 51, 'E32': 6, 'E61': 8, 'E31': 3, 'E38': 7, 'E33': 3, 'E94': 35, 'E20': 1, 'E79': 10, 'E76': 58, 'E75': 11, 'E77': 43, 'E78': 9, 'E13': 10, 'E12': 51, 'E83': 8, 'E82': 11, 'E35': 2, 'E37': 2, 'E98': 12, 'E91': 21, 'E93': 2, 'E92': 43, 'E10': 41, 'E30': 3, 'E85': 8, 'E84': 3, 'E89': 1, 'E95': 141, 'E96': 8, 'E97': 3, 'E99': 5, 'E36': 3, 'E90': 56, 'E17': 132, 'E15': 8, 'E18': 26, 'E23': 5, 'E19': 10, 'E04': 33, 'E51': 10, 'E88': 81, 'E03': 1, 'E14': 2, 'E53': 1, 'E58': 2, 'E57': 2, 'E56': 1}
Checked debug and release cases 1..256 of 3811
Checked debug and release cases 257..512 of 3811
Checked debug and release cases 513..768 of 3811
Checked debug and release cases 769..1024 of 3811
Checked debug and release cases 1025..1280 of 3811
Checked debug and release cases 1281..1536 of 3811
Checked debug and release cases 1537..1792 of 3811
Checked debug and release cases 1793..2048 of 3811
Checked debug and release cases 2049..2304 of 3811
Checked debug and release cases 2305..2560 of 3811
Checked debug and release cases 2561..2816 of 3811
Checked debug and release cases 2817..3072 of 3811
Checked debug and release cases 3073..3328 of 3811
Checked debug and release cases 3329..3584 of 3811
Checked debug and release cases 3585..3811 of 3811
PASS debug: 3811 cases, 1609 identical IR, 2202 identical codes and positions (60 error codes)
PASS release: 3811 cases, 1609 identical IR, 2202 identical codes and positions (60 error codes)
PASS Rust multi-file source locations and protected dependencies
PASS indexed reads: 256 UNSAT checks covering 8320 index, extent and width combinations
PASS system proof replay accept_cqe: 7 claims, 0 call checks, 2 encodings
PASS system proof replay make_span: 2 claims, 0 call checks, 2 encodings
PASS system proof replay span_bytes: 2 claims, 0 call checks, 2 encodings
PASS system proof replay first_id: 1 claims, 0 call checks, 2 encodings
PASS system proof replay first: 1 claims, 0 call checks, 2 encodings
PASS system proof replay pick: 7 claims, 0 call checks, 2 encodings
PASS system proof replay extract: 15 claims, 0 call checks, 2 encodings
PASS system proof replay replace_cell: 3 claims, 0 call checks, 2 encodings
PASS system proof replay replace_then_read: 3 claims, 0 call checks, 2 encodings
PASS system proof replay successor: 1 claims, 0 call checks, 2 encodings
PASS system proof replay next_pair: 3 claims, 2 call checks, 2 encodings
PASS system proof replay bump_checked: 3 claims, 1 call checks, 2 encodings
PASS system proof replay stamp: 5 claims, 0 call checks, 2 encodings
PASS system proof replay advance: 4 claims, 0 call checks, 2 encodings
PASS system proof replay twice: 6 claims, 2 call checks, 2 encodings
PASS system proof replay step_pair: 5 claims, 1 call checks, 2 encodings
PASS system proof replay copy_prefix: 9 claims, 0 call checks, 2 encodings
PASS system proof replay update: 9 claims, 0 call checks, 2 encodings
PASS system proof replay increment: 10 claims, 1 call checks, 2 encodings
PASS system proof replay invert: 1 claims, 0 call checks, 2 encodings
PASS system proof replay toggle: 1 claims, 0 call checks, 2 encodings
PASS system proof replay same: 1 claims, 0 call checks, 2 encodings
PASS system proof replay classify: 1 claims, 0 call checks, 2 encodings
PASS system proof replay choose: 2 claims, 0 call checks, 2 encodings
PASS system proof replay increment: 5 claims, 0 call checks, 2 encodings
PASS system proof replay replace_pixel: 2 claims, 0 call checks, 2 encodings
PASS system proof replay offset: 2 claims, 0 call checks, 2 encodings
PASS system proof replay lookup: 3 claims, 1 call checks, 2 encodings
PASS system proof replay translate: 2 claims, 0 call checks, 2 encodings
PASS system proof replay fill_prefix: 16 claims, 0 call checks, 2 encodings
PASS system proof replay length: 2 claims, 0 call checks, 2 encodings
PASS system proof replay append_one: 5 claims, 2 call checks, 2 encodings
PASS system proof replay update31: 33 claims, 0 call checks, 2 encodings
PASS system proof replay sum_prefix: 5 claims, 0 call checks, 2 encodings
PASS system proof replay copy_words: 3 claims, 0 call checks, 2 encodings
PASS system proof replay aidm_3_net_2_rx_5_scale: 2 claims, 0 call checks, 2 encodings
PASS system proof replay aidm_3_net_2_rx_6_offset: 1 claims, 0 call checks, 2 encodings
PASS system proof replay aidm_3_net_2_tx_6_offset: 1 claims, 0 call checks, 2 encodings
PASS system proof replay ring_position: 3 claims, 0 call checks, 2 encodings
PASS system proof replay aidm_4_ring_6_cursor_8_distance: 1 claims, 0 call checks, 2 encodings
PASS system proof replay observe_cq: 9 claims, 0 call checks, 2 encodings
PASS system proof replay wait_ready: 4 claims, 0 call checks, 2 encodings
PASS system proof replay advance: 6 claims, 0 call checks, 2 encodings
PASS system proof replay relay_counter: 3 claims, 0 call checks, 2 encodings
PASS system proof replay update_row: 3 claims, 0 call checks, 2 encodings
PASS system proof replay place: 8 claims, 0 call checks, 2 encodings
PASS system proof replay capture: 7 claims, 2 call checks, 2 encodings
PASS system proof replay try_offer: 6 claims, 0 call checks, 2 encodings
PASS system proof replay attempts: 3 claims, 0 call checks, 2 encodings
PASS system proof replay bias_span: 9 claims, 0 call checks, 2 encodings
PASS system proof replay wait_both: 5 claims, 0 call checks, 2 encodings
PASS system proof replay wait_either: 5 claims, 0 call checks, 2 encodings
PASS system proof replay mix8: 9 claims, 0 call checks, 2 encodings
PASS system proof replay bias7: 8 claims, 0 call checks, 2 encodings
PASS system proof replay copy_pair: 4 claims, 0 call checks, 2 encodings
PASS system proof replay copy_at: 13 claims, 0 call checks, 2 encodings
PASS system proof replay duplicate_pair: 5 claims, 0 call checks, 2 encodings
PASS system proof replay post_notify: 7 claims, 0 call checks, 2 encodings
PASS system proof replay accept: 2 claims, 0 call checks, 2 encodings
PASS system proof replay slot_number: 1 claims, 0 call checks, 2 encodings
PASS system proof replay lane_or_first: 2 claims, 0 call checks, 2 encodings
PASS system proof replay pick: 2 claims, 0 call checks, 2 encodings
PASS system proof replay lane_index: 2 claims, 0 call checks, 2 encodings
PASS system proof replay known_channel: 2 claims, 0 call checks, 2 encodings
PASS system proof replay classify_word: 4 claims, 0 call checks, 2 encodings
PASS system proof replay command: 3 claims, 0 call checks, 2 encodings
PASS system proof replay transfer: 6 claims, 0 call checks, 2 encodings
PASS system proof replay advance: 8 claims, 1 call checks, 2 encodings
PASS system proof replay split32: 2 claims, 0 call checks, 2 encodings
PASS system proof replay split64: 2 claims, 0 call checks, 2 encodings
PASS system proof replay lane: 7 claims, 0 call checks, 2 encodings
PASS system proof replay delta: 2 claims, 0 call checks, 2 encodings
PASS system proof replay quotient32: 2 claims, 0 call checks, 2 encodings
PASS system proof replay divide_pair: 2 claims, 0 call checks, 2 encodings
PASS system proof replay residue64: 2 claims, 0 call checks, 2 encodings
PASS system proof replay positive: 3 claims, 0 call checks, 2 encodings
PASS system proof replay root: 2 claims, 0 call checks, 2 encodings
PASS system proof replay magnitude: 2 claims, 0 call checks, 2 encodings
PASS system proof replay classify: 6 claims, 0 call checks, 2 encodings
PASS system proof replay finite_sample: 2 claims, 0 call checks, 2 encodings
PASS system proof replay measure: 2 claims, 0 call checks, 2 encodings
PASS system proof replay rounded_once: 1 claims, 0 call checks, 2 encodings
PASS system proof replay to_count: 2 claims, 0 call checks, 2 encodings
PASS system proof replay widen_level: 1 claims, 0 call checks, 2 encodings
PASS system proof replay smaller: 2 claims, 0 call checks, 2 encodings
PASS system proof replay inverse: 5 claims, 0 call checks, 2 encodings
PASS system proof replay norm2: 2 claims, 0 call checks, 2 encodings
PASS system proof replay displacement: 1 claims, 0 call checks, 2 encodings
PASS system proof replay distance_squared: 3 claims, 2 call checks, 2 encodings

$ python3 -B verification/observations.py --rust
PASS retry legacy fixture: 6 cases, {'OK': 1, 'E30': 1, 'E33': 1, 'E35': 1, 'E72': 2}
PASS debug: 6 cases, 1 identical IR, 5 identical codes and positions (4 error codes)
PASS release: 6 cases, 1 identical IR, 5 identical codes and positions (4 error codes)
PASS retry observations: 165 cases, {'OK': 62, 'E72': 71, 'E71': 10, 'E76': 1, 'E70': 11, 'E75': 2, 'E02': 4, 'E03': 4}
PASS debug: 165 cases, 62 identical IR, 103 identical codes and positions (7 error codes)
PASS release: 165 cases, 62 identical IR, 103 identical codes and positions (7 error codes)
PASS Python prefix: alternate site at index 7, full-width out-of-bounds indices
PASS Python observations: replayed E72 ready=[0] and a,b,a, checked absent index, full u64 and E76 call prefix
PASS Rust prefix: alternate site at index 7, full-width out-of-bounds indices
PASS Rust observations: replayed E72 ready=[0] and a,b,a, checked absent index, full u64 and E76 call prefix
PASS observations: 92 claims replayed in 2 encodings, including a 256-attempt history
PASS observations aarch64: 12 interfaces unchanged, 48 identical IR, assembly and ELF pairs with and without ensures
PASS observations riscv64: 12 interfaces unchanged, 48 identical IR, assembly and ELF pairs with and without ensures
PASS observations x86_64: 12 interfaces unchanged, 48 identical IR, assembly and ELF pairs with and without ensures

$ python3 -B verification/event_order.py --rust
PASS retry before: 63 cases, {'OK': 31, 'E72': 22, 'E70': 3, 'E71': 4, 'E02': 2, 'E75': 1}
PASS debug: 63 cases, 31 identical IR, 32 identical codes and positions (5 error codes)
PASS release: 63 cases, 31 identical IR, 32 identical codes and positions (5 error codes)
PASS SC only OrderAB: 0/6 stale responses
PASS SC only OrderBA: 1/6 stale responses
PASS Python before: reversed and self false, early and disjoint undefined
PASS Rust before: reversed and self false, early and disjoint undefined
PASS A64 snapshot: exact LDAR operands, compare and result at O1-O3 for both bodies
PASS before snapshot: 4 claims, 2 encodings, 12 identical LLVM and ELF pairs
PASS before frame_gate: 20 claims, 2 encodings, 12 identical LLVM and ELF pairs
PASS before aba: 10 claims, 2 encodings, 12 identical LLVM and ELF pairs
PASS before split: 3 claims, 2 encodings, 12 identical LLVM and ELF pairs
PASS before nested: 6 claims, 2 encodings, 12 identical LLVM and ELF pairs
PASS before choose: 2 claims, 2 encodings, 12 identical LLVM and ELF pairs
PASS before early: 3 claims, 2 encodings, 12 identical LLVM and ELF pairs
PASS before bounded_4: 4 claims, 2 encodings, 12 identical LLVM and ELF pairs
PASS before: 96 matching object pairs

$ python3 -B verification/systems.py --rust --cross
PASS systems host aarch64 O0: 14 modules, records, addresses, calls, loops, values, when, ownership, bounded SQ/CQ
PASS systems host aarch64 O1: 14 modules, records, addresses, calls, loops, values, when, ownership, bounded SQ/CQ
PASS systems host aarch64 O2: 14 modules, records, addresses, calls, loops, values, when, ownership, bounded SQ/CQ
PASS systems host aarch64 O3: 14 modules, records, addresses, calls, loops, values, when, ownership, bounded SQ/CQ
PASS systems QEMU aarch64 O0: 14 modules, records, addresses, calls, loops, values, when, ownership, bounded SQ/CQ
PASS systems QEMU aarch64 O1: 14 modules, records, addresses, calls, loops, values, when, ownership, bounded SQ/CQ
PASS systems QEMU aarch64 O2: 14 modules, records, addresses, calls, loops, values, when, ownership, bounded SQ/CQ
PASS systems QEMU aarch64 O3: 14 modules, records, addresses, calls, loops, values, when, ownership, bounded SQ/CQ
PASS systems QEMU riscv64 O0: 14 modules, records, addresses, calls, loops, values, when, ownership, bounded SQ/CQ
PASS systems QEMU riscv64 O1: 14 modules, records, addresses, calls, loops, values, when, ownership, bounded SQ/CQ
PASS systems QEMU riscv64 O2: 14 modules, records, addresses, calls, loops, values, when, ownership, bounded SQ/CQ
PASS systems QEMU riscv64 O3: 14 modules, records, addresses, calls, loops, values, when, ownership, bounded SQ/CQ
PASS systems QEMU x86_64 O0: 14 modules, records, addresses, calls, loops, values, when, ownership, bounded SQ/CQ
PASS systems QEMU x86_64 O1: 14 modules, records, addresses, calls, loops, values, when, ownership, bounded SQ/CQ
PASS systems QEMU x86_64 O2: 14 modules, records, addresses, calls, loops, values, when, ownership, bounded SQ/CQ
PASS systems QEMU x86_64 O3: 14 modules, records, addresses, calls, loops, values, when, ownership, bounded SQ/CQ

$ python3 -B verification/typed_rings.py --rust
PASS typed notify: 400 snapshots, 5 rejected changes, 12 identical ELF objects, O2 function bytes {'aarch64': 80, 'riscv64': 96, 'x86_64': 81}
PASS typed completion: 192 snapshots, 5 rejected changes, 12 identical ELF objects, O2 function bytes {'aarch64': 92, 'riscv64': 68, 'x86_64': 62}
PASS modular notify: 400 snapshots, 5 rejected changes, 12 identical ELF objects, O2 function bytes {'aarch64': 80, 'riscv64': 96, 'x86_64': 81}
O0 modular notify function bytes (word, modular): {'aarch64': (216, 216), 'riscv64': (224, 224), 'x86_64': (204, 204)}
PASS modular completion: 192 snapshots, 5 rejected changes, 12 identical ELF objects, O2 function bytes {'aarch64': 92, 'riscv64': 68, 'x86_64': 62}

$ python3 -B verification/proof.py <temp>/ipc.ll
Z3 4.13.3.0
ipc_extra mismatch: UNSAT (all 2^64 defined inputs)
mutant caps < 4: SAT x8=0x00000000ffc00000 actual=0xffffffffffffffff expected=0x0000000000000100

$ python3 -B verification/contracts.py --rust
Z3 4.13.3.0
PASS wire decoder mismatch: UNSAT (1 x u64)
PASS wire encoder mismatch: UNSAT (5 x u64)
PASS decode(encode(fields)) mismatch: UNSAT (5 x u64)
PASS encode(valid header fields) mismatch: UNSAT (1 x u64)
PASS mutant ipc_encode (extra < 256): SAT nr=0x000000000000006d label=0x00000000624452d3 data_words=0x0000000000000001 cap_count=0x0000000000000004 extra_words=0x0000000000000100 actual=0xffffffffffffffff expected=0x624452d3ffc1006d
PASS ipc_encode: counterexample replayed on both source programs
PASS sq_offset mismatch: UNSAT (2 x u32)
PASS sq_space mismatch: UNSAT (3 x u32)
PASS cq_offset mismatch: UNSAT (2 x u32)
PASS cq_space mismatch: UNSAT (3 x u32)
PASS mutant cq_space (sub_checked(n, used)): SAT head=0xfc75e6c5 tail=0xfc75e808 entries=0x00000100 actual=0x00000000 expected=0x000000bd
PASS cq_space: counterexample replayed on both source programs
PASS need_wakeup mismatch: UNSAT (1 x u32)
PASS distance mismatch: UNSAT (2 x u32)
PASS mutant distance (let t = acquire(tail); if t < head { return 0; } else { return t -% head; }): SAT tail=0x00000001 head=0xfffffff7 actual=0x00000000 expected=0x0000000a
PASS distance: counterexample replayed on both source programs

$ python3 -B verification/fusion.py --rust
PASS all 32 limits in u32: 64 UNSAT results, both IR variants
PASS all 64 limits in u64: 128 UNSAT results, both IR variants
PASS release: 96 cases, 96 identical IR, 0 identical codes and positions (0 error codes)
PASS ring_bytes result before/after mismatch: UNSAT (aarch64)
PASS ring_bytes result contract mismatch: UNSAT (aarch64)
PASS cq_offset result before/after mismatch: UNSAT (aarch64)
PASS cq_space result before/after mismatch: UNSAT (aarch64)
PASS cq_space acquire presence before/after mismatch: UNSAT (aarch64)
PASS cq_space acquire presence contract mismatch: UNSAT (aarch64)
PASS sq_offset result before/after mismatch: UNSAT (aarch64)
PASS sq_space result before/after mismatch: UNSAT (aarch64)
PASS sq_space acquire presence before/after mismatch: UNSAT (aarch64)
PASS sq_space acquire presence contract mismatch: UNSAT (aarch64)
PASS mutant capacity mask: SAT head=0x13cee900 tail=0x13cee900 entries=0x00000200 actual=0x00000200 expected=0x00000000
PASS speculative acquire result mismatch: UNSAT (negative control, result only)
PASS mutant speculative acquire: SAT head=0x00000000 tail=0x00000000 entries=0x4554c000 actual=0x00000001 expected=0x00000000

$ python3 -B verification/linear_ir.py --rust
PASS post_notify event mismatch: UNSAT (status, ordered accesses, words and cursor)
PASS accept_cqe event mismatch: UNSAT (status, ordered accesses, words and cursor)
PASS mutant post_notify trace: SAT tag=0x0000000000000000 handle=0x0000000000000000 mask=0x0000000000000000 mode=0x0000000000000001 next_ticket=0x0000000000000000 actual=0x0000000000000001 expected=0x0000000000000000
PASS post_notify witness: original and mutant reproduced on aarch64 O0 and O2
PASS mutant accept_cqe trace: SAT expected_tag=0x0000000000000000 status_flags=0x0000000000000000 v0=0x0000000000000000 v1=0x0000000000000000 row0=0xffffffffffffffff row1=0xffffffffffffffff row2=0xffffffffffffffff row3=0xffffffffffffffff next_ticket=0x0000000000000000 actual=0x0000000000000001 expected=0x0000000000000000
PASS accept_cqe witness: original and mutant reproduced on aarch64 O0 and O2

$ python3 -B verification/publication.py --rust
PASS AArch64 O0 post_signal: 33 instructions, frame=48, all paths checked
PASS AArch64 O1 post_signal: 13 instructions, frame=0, all paths checked
PASS AArch64 O2 post_signal: 13 instructions, frame=0, all paths checked
PASS AArch64 O3 post_signal: 13 instructions, frame=0, all paths checked
PASS AArch64 O0 post_completion: 11 instructions, frame=0, all paths checked
PASS AArch64 O1 post_completion: 7 instructions, frame=0, all paths checked
PASS AArch64 O2 post_completion: 7 instructions, frame=0, all paths checked
PASS AArch64 O3 post_completion: 7 instructions, frame=0, all paths checked
PASS AArch64 O0 post_notify: 54 instructions, frame=80, all paths checked
PASS AArch64 O1 post_notify: 20 instructions, frame=0, all paths checked
PASS AArch64 O2 post_notify: 20 instructions, frame=0, all paths checked
PASS AArch64 O3 post_notify: 20 instructions, frame=0, all paths checked
PASS AArch64 O0 accept_cqe: 47 instructions, frame=48, all paths checked
PASS AArch64 O1 accept_cqe: 23 instructions, frame=0, all paths checked
PASS AArch64 O2 accept_cqe: 23 instructions, frame=0, all paths checked
PASS AArch64 O3 accept_cqe: 23 instructions, frame=0, all paths checked

$ python3 -B verification/ordered_a64.py --rust
PASS ordered A64 O1 forward mismatch: UNSAT (2 paths, 12 instructions)
PASS ordered A64 O2 forward mismatch: UNSAT (2 paths, 12 instructions)
PASS mutant ordered A64 forward: SAT wrong ticket
PASS mutant ordered A64 forward: SAT out of order
PASS mutant ordered A64 forward: SAT wrong payload
PASS ordered A64 O3 forward mismatch: UNSAT (2 paths, 12 instructions)
PASS ordered A64 O1 dispatch mismatch: UNSAT (3 paths, 22 instructions)
PASS ordered A64 O2 dispatch mismatch: UNSAT (3 paths, 22 instructions)
PASS mutant ordered A64 dispatch: SAT wrong ticket
PASS mutant ordered A64 dispatch: SAT out of order
PASS mutant ordered A64 dispatch: SAT nonzero padding
PASS ordered A64 O3 dispatch mismatch: UNSAT (3 paths, 22 instructions)
PASS ordered A64 O1 relay mismatch: UNSAT (3 paths, 15 instructions)
PASS ordered A64 O2 relay mismatch: UNSAT (3 paths, 15 instructions)
PASS mutant ordered A64 relay: SAT wrong ticket
PASS mutant ordered A64 relay: SAT out of order
PASS mutant ordered A64 relay: SAT wrong increment
PASS ordered A64 O3 relay mismatch: UNSAT (3 paths, 15 instructions)
PASS ordered A64 O1 fanout mismatch: UNSAT (3 paths, 26 instructions)
PASS ordered A64 O2 fanout mismatch: UNSAT (3 paths, 26 instructions)
PASS mutant ordered A64 fanout: SAT wrong ticket
PASS mutant ordered A64 fanout: SAT out of order
PASS mutant ordered A64 fanout: SAT wrong flags
PASS mutant ordered A64 fanout: SAT wrong audit lane
PASS ordered A64 O3 fanout mismatch: UNSAT (3 paths, 26 instructions)

$ python3 -B verification/retry_a64.py --rust
PASS A64 O1 try_offer: 16 traces, 14 instructions, exact acquire count and releases
PASS A64 O1 attempts mismatch: UNSAT (14 instructions)
PASS A64 O1 sample result mismatch: UNSAT (16 instructions)
PASS A64 O1 sample acquire count mismatch: UNSAT (16 instructions)
PASS A64 O2 try_offer: 16 traces, 14 instructions, exact acquire count and releases
PASS A64 O2 attempts mismatch: UNSAT (14 instructions)
PASS A64 O2 sample result mismatch: UNSAT (16 instructions)
PASS A64 O2 sample acquire count mismatch: UNSAT (16 instructions)
PASS mutant A64 sample result: SAT s0=0x00000007 s1=0x00000005 s2=0x80000000 s3=0x00000001 actual=0x00000008 expected=0x00000006
PASS mutant A64 sample acquire count: SAT s0=0x00000007 s1=0x00000000 s2=0x00000000 s3=0x00000000 actual=0x00000001 expected=0x00000002
PASS mutant A64 attempts exhausted: SAT need=0x22f048d6 actual=0x00000004 expected=0x00000005
PASS A64 try_offer: four altered control or memory operations rejected
PASS A64 O3 try_offer: 16 traces, 14 instructions, exact acquire count and releases
PASS A64 O3 attempts mismatch: UNSAT (14 instructions)
PASS A64 O3 sample result mismatch: UNSAT (16 instructions)
PASS A64 O3 sample acquire count mismatch: UNSAT (16 instructions)

$ python3 -B verification/observe_a64.py --rust
PASS observe_cq: replayed four rejected observer histories
PASS A64 O1 observe_cq distance mismatch: UNSAT (18 instructions)
PASS A64 O1 observe_cq acquire count mismatch: UNSAT (18 instructions)
PASS A64 O2 observe_cq distance mismatch: UNSAT (18 instructions)
PASS A64 O2 observe_cq acquire count mismatch: UNSAT (18 instructions)
PASS mutant A64 observe_cq mov w9, #16: SAT head=0x00000000 tail0=0xfffffffd tail1=0x00000000 tail2=0xfffffffd tail3=0xfffffffd actual=0x00000010 expected=0x00000011
PASS mutant A64 observe_cq b.eq #40: SAT head=0x00000000 tail0=0xffffffff tail1=0xffffffff tail2=0xffffffff tail3=0x00000000 actual=0x00000002 expected=0x00000001
PASS A64 observe_cq: four altered loads or branches rejected
PASS A64 O3 observe_cq distance mismatch: UNSAT (18 instructions)
PASS A64 O3 observe_cq acquire count mismatch: UNSAT (18 instructions)

$ python3 -B verification/guards_a64.py --rust
PASS A64 O1 ring_bytes result mismatch: UNSAT (7 instructions)
PASS A64 O2 ring_bytes result mismatch: UNSAT (7 instructions)
PASS A64 O3 ring_bytes result mismatch: UNSAT (7 instructions)
PASS A64 O1 distance result mismatch: UNSAT (3 instructions)
PASS A64 O1 distance acquire mismatch: UNSAT (3 instructions)
PASS A64 O2 distance result mismatch: UNSAT (3 instructions)
PASS A64 O2 distance acquire mismatch: UNSAT (3 instructions)
PASS A64 O3 distance result mismatch: UNSAT (3 instructions)
PASS A64 O3 distance acquire mismatch: UNSAT (3 instructions)
PASS A64 O1 sq_space result mismatch: UNSAT (11 instructions)
PASS A64 O1 sq_space acquire mismatch: UNSAT (11 instructions)
PASS A64 O1 cq_space result mismatch: UNSAT (12 instructions)
PASS A64 O1 cq_space acquire mismatch: UNSAT (12 instructions)
PASS A64 O1 sq_offset result mismatch: UNSAT (8 instructions)
PASS A64 O1 cq_offset result mismatch: UNSAT (13 instructions)
PASS A64 O1 need_wakeup result mismatch: UNSAT (3 instructions)
PASS A64 O1 need_wakeup acquire mismatch: UNSAT (3 instructions)
PASS A64 O2 sq_space result mismatch: UNSAT (11 instructions)
PASS A64 O2 sq_space acquire mismatch: UNSAT (11 instructions)
PASS mutant A64 upper mask: SAT head=0x518fffa2 tail=0x51900000 entries=0x00000200 actual=0x000001a2 expected=0x00000000
PASS mutant A64 acquire predicate: SAT head=0x00000000 tail=0x00000000 entries=0x00000200 actual=0x00000001 expected=0x00000000
PASS A64 O2 cq_space result mismatch: UNSAT (12 instructions)
PASS A64 O2 cq_space acquire mismatch: UNSAT (12 instructions)
PASS A64 O2 sq_offset result mismatch: UNSAT (8 instructions)
PASS A64 O2 cq_offset result mismatch: UNSAT (13 instructions)
PASS A64 O2 need_wakeup result mismatch: UNSAT (3 instructions)
PASS A64 O2 need_wakeup acquire mismatch: UNSAT (3 instructions)
PASS A64 O3 sq_space result mismatch: UNSAT (11 instructions)
PASS A64 O3 sq_space acquire mismatch: UNSAT (11 instructions)
PASS A64 O3 cq_space result mismatch: UNSAT (12 instructions)
PASS A64 O3 cq_space acquire mismatch: UNSAT (12 instructions)
PASS A64 O3 sq_offset result mismatch: UNSAT (8 instructions)
PASS A64 O3 cq_offset result mismatch: UNSAT (13 instructions)
PASS A64 O3 need_wakeup result mismatch: UNSAT (3 instructions)
PASS A64 O3 need_wakeup acquire mismatch: UNSAT (3 instructions)

$ python3 -B verification/access.py --rust
PASS access sq_write_offset result mismatch: UNSAT (all cursor pairs)
PASS access sq_write_offset acquire mismatch: UNSAT (all cursor pairs)
PASS access cq_read_offset result mismatch: UNSAT (all cursor pairs)
PASS access cq_read_offset acquire mismatch: UNSAT (all cursor pairs)
PASS A64 O1 sq_write_offset result mismatch: UNSAT (14 instructions)
PASS A64 O1 sq_write_offset acquire mismatch: UNSAT (14 instructions)
PASS A64 O1 cq_read_offset result mismatch: UNSAT (20 instructions)
PASS A64 O1 cq_read_offset acquire mismatch: UNSAT (20 instructions)
PASS A64 O2 sq_write_offset result mismatch: UNSAT (14 instructions)
PASS A64 O2 sq_write_offset acquire mismatch: UNSAT (14 instructions)
PASS A64 O2 cq_read_offset result mismatch: UNSAT (20 instructions)
PASS A64 O2 cq_read_offset acquire mismatch: UNSAT (20 instructions)
PASS A64 O3 sq_write_offset result mismatch: UNSAT (14 instructions)
PASS A64 O3 sq_write_offset acquire mismatch: UNSAT (14 instructions)
PASS A64 O3 cq_read_offset result mismatch: UNSAT (20 instructions)
PASS A64 O3 cq_read_offset acquire mismatch: UNSAT (20 instructions)
PASS access sq_write_offset__n_1 result mismatch: UNSAT (all cursor pairs)
PASS access sq_write_offset__n_1 acquire mismatch: UNSAT (all cursor pairs)
PASS access cq_read_offset__n_1 result mismatch: UNSAT (all cursor pairs)
PASS access cq_read_offset__n_1 acquire mismatch: UNSAT (all cursor pairs)
PASS access sq_write_offset__n_2 result mismatch: UNSAT (all cursor pairs)
PASS access sq_write_offset__n_2 acquire mismatch: UNSAT (all cursor pairs)
PASS access cq_read_offset__n_2 result mismatch: UNSAT (all cursor pairs)
PASS access cq_read_offset__n_2 acquire mismatch: UNSAT (all cursor pairs)
PASS access sq_write_offset__n_4 result mismatch: UNSAT (all cursor pairs)
PASS access sq_write_offset__n_4 acquire mismatch: UNSAT (all cursor pairs)
PASS access cq_read_offset__n_4 result mismatch: UNSAT (all cursor pairs)
PASS access cq_read_offset__n_4 acquire mismatch: UNSAT (all cursor pairs)
PASS access sq_write_offset__n_8 result mismatch: UNSAT (all cursor pairs)
PASS access sq_write_offset__n_8 acquire mismatch: UNSAT (all cursor pairs)
PASS access cq_read_offset__n_8 result mismatch: UNSAT (all cursor pairs)
PASS access cq_read_offset__n_8 acquire mismatch: UNSAT (all cursor pairs)
PASS A64 O1 sq_write_offset__n_8 result mismatch: UNSAT (7 instructions)
PASS A64 O1 sq_write_offset__n_8 acquire mismatch: UNSAT (7 instructions)
PASS A64 O1 cq_read_offset__n_8 result mismatch: UNSAT (11 instructions)
PASS A64 O1 cq_read_offset__n_8 acquire mismatch: UNSAT (11 instructions)
PASS A64 O2 sq_write_offset__n_8 result mismatch: UNSAT (7 instructions)
PASS A64 O2 sq_write_offset__n_8 acquire mismatch: UNSAT (7 instructions)
PASS A64 O2 cq_read_offset__n_8 result mismatch: UNSAT (11 instructions)
PASS A64 O2 cq_read_offset__n_8 acquire mismatch: UNSAT (11 instructions)
PASS A64 O3 sq_write_offset__n_8 result mismatch: UNSAT (7 instructions)
PASS A64 O3 sq_write_offset__n_8 acquire mismatch: UNSAT (7 instructions)
PASS A64 O3 cq_read_offset__n_8 result mismatch: UNSAT (11 instructions)
PASS A64 O3 cq_read_offset__n_8 acquire mismatch: UNSAT (11 instructions)
PASS mutant sq_write_offset__n_8 wrong capacity: SAT observed=0xf7fffff8 ticket=0xf8000004 actual=0x00000000 expected=0x00000140
PASS mutant cq_read_offset__n_8 wrong capacity: SAT observed=0x59400020 ticket=0x59400000 actual=0x00000001 expected=0x00000440
PASS access sq_write_offset__n_16 result mismatch: UNSAT (all cursor pairs)
PASS access sq_write_offset__n_16 acquire mismatch: UNSAT (all cursor pairs)
PASS access cq_read_offset__n_16 result mismatch: UNSAT (all cursor pairs)
PASS access cq_read_offset__n_16 acquire mismatch: UNSAT (all cursor pairs)
PASS access sq_write_offset__n_32 result mismatch: UNSAT (all cursor pairs)
PASS access sq_write_offset__n_32 acquire mismatch: UNSAT (all cursor pairs)
PASS access cq_read_offset__n_32 result mismatch: UNSAT (all cursor pairs)
PASS access cq_read_offset__n_32 acquire mismatch: UNSAT (all cursor pairs)
PASS access sq_write_offset__n_64 result mismatch: UNSAT (all cursor pairs)
PASS access sq_write_offset__n_64 acquire mismatch: UNSAT (all cursor pairs)
PASS access cq_read_offset__n_64 result mismatch: UNSAT (all cursor pairs)
PASS access cq_read_offset__n_64 acquire mismatch: UNSAT (all cursor pairs)
PASS access sq_write_offset__n_128 result mismatch: UNSAT (all cursor pairs)
PASS access sq_write_offset__n_128 acquire mismatch: UNSAT (all cursor pairs)
PASS access cq_read_offset__n_128 result mismatch: UNSAT (all cursor pairs)
PASS access cq_read_offset__n_128 acquire mismatch: UNSAT (all cursor pairs)
PASS access sq_write_offset__n_256 result mismatch: UNSAT (all cursor pairs)
PASS access sq_write_offset__n_256 acquire mismatch: UNSAT (all cursor pairs)
PASS access cq_read_offset__n_256 result mismatch: UNSAT (all cursor pairs)
PASS access cq_read_offset__n_256 acquire mismatch: UNSAT (all cursor pairs)

$ python3 -B verification/native.py --rust
aarch64 Linux O0 (6 modules)
  PASS ipc_extra: 65536 x 4 = 262144 calls (per set 30 short, 7680 extended, 57826 invalid)
  PASS ring_bytes=531 peek=26 distance=324 byte_count=324
  PASS post_signal: published=216 cancelled=108, neighboring rows unchanged
  PASS post_notify: 216 SIGNAL, 216 WAIT, 864 local cancellations
  PASS accept_cqe: 18 consumed, 4608 retained, head wrap
  PASS queue: 9 capacities, 1040 ticket positions, 18 completions
  PASS two threads: 50000 handoffs, one u32 wrap
aarch64 Linux O2 (6 modules)
  PASS ipc_extra: 65536 x 4 = 262144 calls (per set 30 short, 7680 extended, 57826 invalid)
  PASS ring_bytes=531 peek=26 distance=324 byte_count=324
  PASS post_signal: published=216 cancelled=108, neighboring rows unchanged
  PASS post_notify: 216 SIGNAL, 216 WAIT, 864 local cancellations
  PASS accept_cqe: 18 consumed, 4608 retained, head wrap
  PASS queue: 9 capacities, 1040 ticket positions, 18 completions
  PASS two threads: 50000 handoffs, one u32 wrap

$ python3 -B verification/records.py --rust
PASS C11 aarch64 O0: 196 dispatch, 2 forward, 98 relay, 6 clamp, 48 fanout
PASS Rust FFI: 16 dispatch, 8 relay, 6 clamp, 16 fanout
PASS C11 aarch64 O2: 196 dispatch, 2 forward, 98 relay, 6 clamp, 48 fanout
PASS Rust FFI: 16 dispatch, 8 relay, 6 clamp, 16 fanout

$ python3 -B verification/wasm.py --rust
PASS wasm32 O2 ipc_extra, bits 16..31: 65536 cases; invalid=57826, short=30, extended=7680
PASS wasm32 O2 ipc_extra, bits 16..31: 65536 cases; invalid=57826, short=30, extended=7680
PASS wasm32 O2 wire: 15420 roundtrips, 6 rejections
PASS wasm32 O2 record: 1152 calls, four typed outcomes, unchanged bytes

$ python3 -B -m verification.records_host
PASS 56 transitions on each ABI, all tags and offsets changed, two stale controls detected
PASS Wasm host layout, scalar limits, memory growth, 27 rejected writes preserved bytes, 22 bad layouts rejected
PASS O0 276 Wasm bytes b4efb228edad87d13c20f9037f40a5c6b42c35428c46b3304b612126812042fe
PASS Wasm host layout, scalar limits, memory growth, 27 rejected writes preserved bytes, 22 bad layouts rejected
PASS O1 248 Wasm bytes 448228c105cf08b94c9c88c00c93f007bc0d699b8dccc983dcfd538631ca3088
PASS Wasm host layout, scalar limits, memory growth, 27 rejected writes preserved bytes, 22 bad layouts rejected
PASS O2 248 Wasm bytes 448228c105cf08b94c9c88c00c93f007bc0d699b8dccc983dcfd538631ca3088
PASS Wasm host layout, scalar limits, memory growth, 27 rejected writes preserved bytes, 22 bad layouts rejected
PASS O3 248 Wasm bytes 448228c105cf08b94c9c88c00c93f007bc0d699b8dccc983dcfd538631ca3088

$ python3 -B -m verification.vector.checks --rust --cross
SIMD rust=True cross=True dispatch=False 4096 inputs per execution
PASS unsigned u32 bounds 8646 inequalities, 265 UNSAT, 568677 bytes, median 3.213 ms, p95 21.902 ms
PASS neon O0 identical IR/asm/object with and without ensures packed=[] host+guard-pages QEMU-cortex-a53
PASS neon O1 identical IR/asm/object with and without ensures packed=[] host+guard-pages QEMU-cortex-a53
PASS neon O2 identical IR/asm/object with and without ensures packed=[peak31,floor13,scaled24,priority16,mix8,bias7] QF_BV=7-UNSAT host+guard-pages QEMU-cortex-a53
PASS neon O3 identical IR/asm/object with and without ensures packed=[peak31,floor13,scaled24,priority16,mix8,bias7] QF_BV=7-UNSAT host+guard-pages QEMU-cortex-a53
PASS rvv O0 identical IR/asm/object with and without ensures packed=[] QEMU-vlen128/256/512
PASS rvv O1 identical IR/asm/object with and without ensures packed=[] QEMU-vlen128/256/512
PASS rvv O2 identical IR/asm/object with and without ensures packed=[peak31,floor13,scaled24,priority16,mix8,bias7] QF_BV=7-UNSAT QEMU-vlen128/256/512
PASS rvv O3 identical IR/asm/object with and without ensures packed=[peak31,floor13,scaled24,priority16,mix8,bias7] QF_BV=7-UNSAT QEMU-vlen128/256/512
PASS sse2 O0 identical IR/asm/object with and without ensures packed=[] QEMU-qemu64
PASS sse2 O1 identical IR/asm/object with and without ensures packed=[] QEMU-qemu64
PASS sse2 O2 identical IR/asm/object with and without ensures packed=[peak31,floor13,scaled24,priority16,mix8,bias7] QF_BV=7-UNSAT QEMU-qemu64
PASS sse2 O3 identical IR/asm/object with and without ensures packed=[peak31,floor13,scaled24,priority16,mix8,bias7] QF_BV=7-UNSAT QEMU-qemu64
PASS avx2 O0 identical IR/asm/object with and without ensures packed=[] QEMU-max
PASS avx2 O1 identical IR/asm/object with and without ensures packed=[] QEMU-max
PASS avx2 O2 identical IR/asm/object with and without ensures packed=[peak31,floor13,scaled24,priority16,mix8,bias7] QF_BV=7-UNSAT QEMU-max
PASS avx2 O3 identical IR/asm/object with and without ensures packed=[peak31,floor13,scaled24,priority16,mix8,bias7] QF_BV=7-UNSAT QEMU-max
PASS simd128 O0 identical IR/asm/object with and without ensures packed=[] Node+memory-end
PASS simd128 O1 identical IR/asm/object with and without ensures packed=[] Node+memory-end
PASS simd128 O2 identical IR/asm/object with and without ensures packed=[peak31,floor13,scaled24,priority16,mix8] QF_BV=7-UNSAT Node+memory-end
PASS simd128 O3 identical IR/asm/object with and without ensures packed=[peak31,floor13,scaled24,priority16,mix8] QF_BV=7-UNSAT Node+memory-end
PASS SIMD QF_BV 76 UNSAT including 6 algebra queries, 875916 bytes, median 36.894 ms, p95 652.242 ms
exit 0

$ python3 -B -m verification.loops.schedule --rust
PASS groups (1, 2, 4, 8, 16): 17 UNSAT, 5 mutated boundaries SAT, 10299 bytes, median 155.854 ms, p95 845.977 ms
PASS 56 loop IR variants, 7336 executions of static and dynamic u64 ranges, 8 bad increments rejected
exit 0

$ python3 -B -m verification.loops.history --rust
model {'try_offer': 16}
PASS AArch64 keep O1-O3 ['try_offer']
PASS AArch64 2 O1-O3 ['try_offer']
PASS AArch64 4 O1-O3 ['try_offer']
PASS AArch64 8 O1-O3 ['try_offer']
PASS AArch64 16 O1-O3 ['try_offer']
PASS AArch64 auto O1-O3 ['try_offer']
model {'sample256': 1793, 'poll_count': 38, 'route': 55, 'nested_poll': 118}
PASS AArch64 keep O1-O3 ['sample256', 'poll_count', 'route', 'nested_poll']
PASS AArch64 2 O1-O3 ['sample256', 'poll_count', 'route', 'nested_poll']
PASS AArch64 4 O1-O3 ['sample256', 'poll_count', 'route', 'nested_poll']
PASS AArch64 8 O1-O3 ['sample256', 'poll_count', 'route', 'nested_poll']
PASS AArch64 16 O1-O3 ['sample256', 'poll_count', 'route', 'nested_poll']
PASS AArch64 auto O1-O3 ['sample256', 'poll_count', 'route', 'nested_poll']
PASS 90 symbols, 22 distinct listings, 9848 trace comparisons, 5 negative controls
exit 0

$ python3 -B -m verification.arithmetic.logic
PASS debug: 480 cases, 480 identical IR, 0 identical codes and positions (0 error codes)
PASS release: 480 cases, 480 identical IR, 0 identical codes and positions (0 error codes)
PASS 3840 truth table rows and exact event sequences
PASS wait_both: 241 distinct observed histories
PASS wait_either: 17 distinct observed histories
PASS AArch64 expand O1-O3
PASS AArch64 auto O1-O3
PASS AArch64 keep O1-O3
PASS AArch64 2 O1-O3
PASS AArch64 4 O1-O3
PASS AArch64 8 O1-O3
PASS AArch64 16 O1-O3
PASS 42 symbols, 8 distinct, 5418 trace comparisons, 16 negative controls
PASS 126 retry identities against a single flag, all loop policies

$ python3 -B -m verification.arithmetic.saved_flags
u32: 40866 executions, {'E17': 885, 'E16': 1770, 'OK': 417}
Checked debug cases 1..1024 of 3072
Checked debug cases 1025..2048 of 3072
Checked debug cases 2049..3072 of 3072
PASS debug: 3072 cases, 417 identical IR, 2655 identical codes and positions (2 error codes)
Checked release cases 1..1024 of 3072
Checked release cases 1025..2048 of 3072
Checked release cases 2049..3072 of 3072
PASS release: 3072 cases, 417 identical IR, 2655 identical codes and positions (2 error codes)
u64: 40866 executions, {'E17': 885, 'E16': 1770, 'OK': 417}
Checked debug cases 1..1024 of 3072
Checked debug cases 1025..2048 of 3072
Checked debug cases 2049..3072 of 3072
PASS debug: 3072 cases, 417 identical IR, 2655 identical codes and positions (2 error codes)
Checked release cases 1..1024 of 3072
Checked release cases 1025..2048 of 3072
Checked release cases 2049..3072 of 3072
PASS release: 3072 cases, 417 identical IR, 2655 identical codes and positions (2 error codes)
i32: 75006 executions, {'E17': 1105, 'E16': 2320, 'OK': 463}
Checked debug cases 1..1024 of 3888
Checked debug cases 1025..2048 of 3888
Checked debug cases 2049..3072 of 3888
Checked debug cases 3073..3888 of 3888
PASS debug: 3888 cases, 463 identical IR, 3425 identical codes and positions (2 error codes)
Checked release cases 1..1024 of 3888
Checked release cases 1025..2048 of 3888
Checked release cases 2049..3072 of 3888
Checked release cases 3073..3888 of 3888
PASS release: 3888 cases, 463 identical IR, 3425 identical codes and positions (2 error codes)
i64: 75006 executions, {'E17': 1105, 'E16': 2320, 'OK': 463}
Checked debug cases 1..1024 of 3888
Checked debug cases 1025..2048 of 3888
Checked debug cases 2049..3072 of 3888
Checked debug cases 3073..3888 of 3888
PASS debug: 3888 cases, 463 identical IR, 3425 identical codes and positions (2 error codes)
Checked release cases 1..1024 of 3888
Checked release cases 1025..2048 of 3888
Checked release cases 2049..3072 of 3888
Checked release cases 3073..3888 of 3888
PASS release: 3888 cases, 463 identical IR, 3425 identical codes and positions (2 error codes)
mixed: 26166 executions, {'E24': 1786, 'E16': 877, 'E12': 2391, 'E17': 505, 'OK': 267, 'E10': 174}
Checked debug cases 1..1024 of 6000
Checked debug cases 1025..2048 of 6000
Checked debug cases 2049..3072 of 6000
Checked debug cases 3073..4096 of 6000
Checked debug cases 4097..5120 of 6000
Checked debug cases 5121..6000 of 6000
PASS debug: 6000 cases, 267 identical IR, 5733 identical codes and positions (5 error codes)
Checked release cases 1..1024 of 6000
Checked release cases 1025..2048 of 6000
Checked release cases 2049..3072 of 6000
Checked release cases 3073..4096 of 6000
Checked release cases 4097..5120 of 6000
Checked release cases 5121..6000 of 6000
PASS release: 6000 cases, 267 identical IR, 5733 identical codes and positions (5 error codes)
typed: 139650 executions, {'E16': 4128, 'E24': 5024, 'OK': 1425, 'E17': 1423}
Checked debug cases 1..1024 of 12000
Checked debug cases 1025..2048 of 12000
Checked debug cases 2049..3072 of 12000
Checked debug cases 3073..4096 of 12000
Checked debug cases 4097..5120 of 12000
Checked debug cases 5121..6144 of 12000
Checked debug cases 6145..7168 of 12000
Checked debug cases 7169..8192 of 12000
Checked debug cases 8193..9216 of 12000
Checked debug cases 9217..10240 of 12000
Checked debug cases 10241..11264 of 12000
Checked debug cases 11265..12000 of 12000
PASS debug: 12000 cases, 1425 identical IR, 10575 identical codes and positions (3 error codes)
Checked release cases 1..1024 of 12000
Checked release cases 1025..2048 of 12000
Checked release cases 2049..3072 of 12000
Checked release cases 3073..4096 of 12000
Checked release cases 4097..5120 of 12000
Checked release cases 5121..6144 of 12000
Checked release cases 6145..7168 of 12000
Checked release cases 7169..8192 of 12000
Checked release cases 8193..9216 of 12000
Checked release cases 9217..10240 of 12000
Checked release cases 10241..11264 of 12000
Checked release cases 11265..12000 of 12000
PASS release: 12000 cases, 1425 identical IR, 10575 identical codes and positions (3 error codes)
captures: 40000 executions, {'OK': 5000, 'E24': 5000}
Checked debug cases 1..1024 of 10000
Checked debug cases 1025..2048 of 10000
Checked debug cases 2049..3072 of 10000
Checked debug cases 3073..4096 of 10000
Checked debug cases 4097..5120 of 10000
Checked debug cases 5121..6144 of 10000
Checked debug cases 6145..7168 of 10000
Checked debug cases 7169..8192 of 10000
Checked debug cases 8193..9216 of 10000
Checked debug cases 9217..10000 of 10000
PASS debug: 10000 cases, 5000 identical IR, 5000 identical codes and positions (1 error codes)
Checked release cases 1..1024 of 10000
Checked release cases 1025..2048 of 10000
Checked release cases 2049..3072 of 10000
Checked release cases 3073..4096 of 10000
Checked release cases 4097..5120 of 10000
Checked release cases 5121..6144 of 10000
Checked release cases 6145..7168 of 10000
Checked release cases 7169..8192 of 10000
Checked release cases 8193..9216 of 10000
Checked release cases 9217..10000 of 10000
PASS release: 10000 cases, 5000 identical IR, 5000 identical codes and positions (1 error codes)

$ python3 -B -m verification.loops.checks --rust --cross
PASS aarch64 default 4 levels=[0, 2] raw=44760 target_edges=[19, 18] executions=[2, 2, 0]
PASS aarch64 neon 4 levels=[0, 2] raw=44777 target_edges=[19, 20] executions=[2, 2, 0]
PASS riscv64 default 4 levels=[0, 2] raw=44992 target_edges=[19, 18] executions=[0, 2, 0]
PASS riscv64 rvv 4 levels=[0, 2] raw=45009 target_edges=[19, 20] executions=[0, 6, 0]
PASS x86_64 default 4 levels=[0, 2] raw=44760 target_edges=[19, 18] executions=[0, 2, 0]
PASS x86_64 sse2 4 levels=[0, 2] raw=44777 target_edges=[19, 20] executions=[0, 2, 0]
PASS wasm32 default 4 levels=[0, 2] raw=31694 target_edges=[13, 13] executions=[0, 0, 2]
PASS wasm32 simd128 4 levels=[0, 2] raw=31623 target_edges=[13, 15] executions=[0, 0, 2]
PASS loops 16 proof-erasure comparisons, 2048 inputs per execution, host=4, QEMU=16, Node=4
exit 0

$ python3 -B verification/objects.py
PASS aarch64: 12 example objects, no undefined symbols; 16-zero control O2 without attribute: U memset; with: none
PASS riscv64: 12 example objects, no undefined symbols; 16-zero control O2 without attribute: U memset; with: none
PASS x86_64: 12 example objects, no undefined symbols; 16-zero control O2 without attribute: none; with: none

$ python3 -B verification/doccheck.py
PASS wasm32 O2 ipc_extra, bits 16..31: 65536 cases; invalid=57826, short=30, extended=7680
PASS matrix guide: same formula and fixture, isolated from the default grammar
PASS README examples: consume, retain, retry, exhaustion, E38, E91 and SVG assets
PASS internal procedure guide: mutable call, 64 input and output words
PASS checked subranges, success and full u64 refusal before a load
PASS all families: 64 buffer words, count, exhaustion, success and changed tag
PASS protocol guides: clamp proof, forward, dispatch declarations, relay and fanout releases
PASS systems guides: layout, function, loop, casts and lazy when
PASS module and ownership guides: two files, borrow, drop, snapshots and overflow
PASS do-when-exhausted guide: first, last and exhausted traces
PASS history guide: unchanged sample IR and inverted ready=[0] witness
PASS contextual examples: guards, loops, Mosaic, Ark, Scope, Vesper and matrix fusion
PASS 3167 local documentation links, wire, CFG, flow and JSON examples
PASS 6 procedures, E32, assembly excerpt, 15 chapters, HTML anchors, JS syntax
Embedded Wasm SHA-256: d1200e7f5423425f7dc22c366408aa4d702afb20790f6e946d72448abe8cfc2c

$ python3 -B -m verification.loops.wasm_masks --rust
82 masks, 21 vector follow-ups, 10496 interpreter results
PASS Wasm SIMD128 auto O0 packed=0, comparisons=10496
PASS Wasm SIMD128 auto O1 packed=0, comparisons=10496
PASS Wasm SIMD128 auto O2 packed=22, comparisons=10496
PASS Wasm SIMD128 auto O3 packed=22, comparisons=10496
PASS Wasm SIMD128 keep O3 packed=50, comparisons=10496
PASS Wasm SIMD128 expand O2 packed=2, comparisons=10496
PASS Wasm SIMD128 expand O3 packed=2, comparisons=10496
PASS interpreter comparisons 73472
exit 0

$ python3 -B -m verification.wasm_exports --rust
PASS Wasm O0 393 bytes 1 calls linked, ABI, memory guards, bool, FP and i64 1398b5de15daf9d941173a6b8620b49346b00d6bc0c9195f4cd677d8cf9efd6d
PASS Wasm O1 306 bytes 0 calls linked, ABI, memory guards, bool, FP and i64 354f361bbbfc5916112b13eb10fa188730d59e24f6dc0fda88f5af94bdbc266d
PASS Wasm O2 306 bytes 0 calls linked, ABI, memory guards, bool, FP and i64 354f361bbbfc5916112b13eb10fa188730d59e24f6dc0fda88f5af94bdbc266d
PASS Wasm O3 306 bytes 0 calls linked, ABI, memory guards, bool, FP and i64 354f361bbbfc5916112b13eb10fa188730d59e24f6dc0fda88f5af94bdbc266d
PASS multi-target selection, five CLI refusals without partial publication

$ python3 -B -m verification.arithmetic.boolean --cross
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
PASS native Rust aarch64 O0
PASS flags aarch64 O0: 327680 calls per client, 1272 object bytes
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
PASS native Rust aarch64 O1
PASS flags aarch64 O1: 327680 calls per client, 688 object bytes
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
PASS native Rust aarch64 O2
PASS flags aarch64 O2: 327680 calls per client, 688 object bytes
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
PASS native Rust aarch64 O3
PASS flags aarch64 O3: 327680 calls per client, 688 object bytes
PASS QEMU user riscv64 3 CPU profiles
PASS flags riscv64 O0: 327680 calls per client, 1680 object bytes
PASS QEMU user riscv64 3 CPU profiles
PASS flags riscv64 O1: 327680 calls per client, 840 object bytes
PASS QEMU user riscv64 3 CPU profiles
PASS flags riscv64 O2: 327680 calls per client, 840 object bytes
PASS QEMU user riscv64 3 CPU profiles
PASS flags riscv64 O3: 327680 calls per client, 840 object bytes
PASS QEMU user x86_64 1 CPU profiles
PASS flags x86_64 O0: 327680 calls per client, 1216 object bytes
PASS QEMU user x86_64 1 CPU profiles
PASS flags x86_64 O1: 327680 calls per client, 664 object bytes
PASS QEMU user x86_64 1 CPU profiles
PASS flags x86_64 O2: 327680 calls per client, 664 object bytes
PASS QEMU user x86_64 1 CPU profiles
PASS flags x86_64 O3: 327680 calls per client, 664 object bytes
PASS Node Wasm32 C11 guest, zero imports
PASS flags wasm32 O0: 327680 calls per client, 517 object bytes
PASS Node Wasm32 C11 guest, zero imports
PASS flags wasm32 O1: 327680 calls per client, 259 object bytes
PASS Node Wasm32 C11 guest, zero imports
PASS flags wasm32 O2: 327680 calls per client, 259 object bytes
PASS Node Wasm32 C11 guest, zero imports
PASS flags wasm32 O3: 327680 calls per client, 259 object bytes

$ python3 -B -m verification.loops.flags --cross
Executing aarch64 O0
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
Executing aarch64 O1
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
Executing aarch64 O2
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
Executing aarch64 O3
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
PASS aarch64: 7 identical Python/Rust IR pairs, 2580480 calls per profile
Executing riscv64 O0
PASS QEMU user riscv64 3 CPU profiles
Executing riscv64 O1
PASS QEMU user riscv64 3 CPU profiles
Executing riscv64 O2
PASS QEMU user riscv64 3 CPU profiles
Executing riscv64 O3
PASS QEMU user riscv64 3 CPU profiles
PASS riscv64: 7 identical Python/Rust IR pairs, 2580480 calls per profile
Executing x86_64 O0
PASS QEMU user x86_64 1 CPU profiles
Executing x86_64 O1
PASS QEMU user x86_64 1 CPU profiles
Executing x86_64 O2
PASS QEMU user x86_64 1 CPU profiles
Executing x86_64 O3
PASS QEMU user x86_64 1 CPU profiles
PASS x86_64: 7 identical Python/Rust IR pairs, 2580480 calls per profile
PASS Node 28 direct Wasm bundles, loan and memory guards
PASS wasm32: 7 identical Python/Rust IR pairs, 2580480 calls per profile

$ python3 -B -m verification.arithmetic.angles
PASS model f32 2626 accepted, 84 rejected, sample upper bounds 6.824252064e-09 3.002945736e-08 table a25f8cf63dea39fd55edadf61adf83de32b9bff549986a9476c87a85b7c160a5
PASS aarch64 f32 identical front ends, 9 SMT requests 12521 Python bytes
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
PASS angles f32 aarch64 O0 1344 bytes 1a7998f697754d03a7be83f012e19915999d545a32b4af564b00d4f2aca39d0f
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
PASS angles f32 aarch64 O1 792 bytes 8b87aef11229fdaf7d1099ad98551c70e7dad4d92b14a9aab6c18b528748a0ed
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
PASS angles f32 aarch64 O2 792 bytes 8b87aef11229fdaf7d1099ad98551c70e7dad4d92b14a9aab6c18b528748a0ed
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
PASS angles f32 aarch64 O3 792 bytes 8b87aef11229fdaf7d1099ad98551c70e7dad4d92b14a9aab6c18b528748a0ed
PASS riscv64 f32 identical front ends, 9 SMT requests 12521 Python bytes
PASS QEMU user riscv64 3 CPU profiles
PASS angles f32 riscv64 O0 2584 bytes 29f082c2d10b1bf45781a7fa0c8face9a025c017914c0c47bef8802014b879fc
PASS QEMU user riscv64 3 CPU profiles
PASS angles f32 riscv64 O1 1856 bytes 1ed6dc9dab9f57755cc57418bc4e21d098110e923000451bea36f2c504f5bb5d
PASS QEMU user riscv64 3 CPU profiles
PASS angles f32 riscv64 O2 1856 bytes 1ed6dc9dab9f57755cc57418bc4e21d098110e923000451bea36f2c504f5bb5d
PASS QEMU user riscv64 3 CPU profiles
PASS angles f32 riscv64 O3 1856 bytes 1ed6dc9dab9f57755cc57418bc4e21d098110e923000451bea36f2c504f5bb5d
PASS x86_64 f32 identical front ends, 9 SMT requests 12521 Python bytes
PASS QEMU user x86_64 1 CPU profiles
PASS angles f32 x86_64 O0 2536 bytes 2364c8718d015e2626196e7ecd6ed20a1036837fe4686999ca9a5d6c74f4ae5e
PASS QEMU user x86_64 1 CPU profiles
PASS angles f32 x86_64 O1 1776 bytes 4637ae6f241b1991400e7755c27e18277991a6ac8468f43dedeb103c8f55143a
PASS QEMU user x86_64 1 CPU profiles
PASS angles f32 x86_64 O2 1776 bytes 4637ae6f241b1991400e7755c27e18277991a6ac8468f43dedeb103c8f55143a
PASS QEMU user x86_64 1 CPU profiles
PASS angles f32 x86_64 O3 1776 bytes 4637ae6f241b1991400e7755c27e18277991a6ac8468f43dedeb103c8f55143a
PASS wasm32 f32 identical front ends, 9 SMT requests 12521 Python bytes
PASS Node Wasm32 C11 guest, zero imports
PASS angles f32 wasm32 O0 764 bytes d2bb1d194e0d3ad961aea324116c9fa387d3d8c2587b1f8f64c76f9e9ee49deb
PASS Node Wasm32 C11 guest, zero imports
PASS angles f32 wasm32 O1 337 bytes 7b38111f23109919e341ec274468481e83ddfd659f0fdf295701e4177ec04e87
PASS Node Wasm32 C11 guest, zero imports
PASS angles f32 wasm32 O2 337 bytes 7b38111f23109919e341ec274468481e83ddfd659f0fdf295701e4177ec04e87
PASS Node Wasm32 C11 guest, zero imports
PASS angles f32 wasm32 O3 337 bytes 7b38111f23109919e341ec274468481e83ddfd659f0fdf295701e4177ec04e87
PASS model f64 2637 accepted, 73 rejected, sample upper bounds 1.157328360e-17 5.637347575e-17 table c88b8565466271c8e6c9b896612b4d515a304774cb43e9495d4cdad9d855ea92
PASS aarch64 f64 identical front ends, 9 SMT requests 13255 Python bytes
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
PASS angles f64 aarch64 O0 1744 bytes 8f1310cfe81e656c6953db7ee19d54a57e4e4a1d8bb0247f81133ed84cf02082
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
PASS angles f64 aarch64 O1 1200 bytes 7757a9862c05cef88a2080c9953530a94c2cfe129085480ae1c1c4f9ffaa6227
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
PASS angles f64 aarch64 O2 1200 bytes 7757a9862c05cef88a2080c9953530a94c2cfe129085480ae1c1c4f9ffaa6227
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
PASS angles f64 aarch64 O3 1200 bytes 7757a9862c05cef88a2080c9953530a94c2cfe129085480ae1c1c4f9ffaa6227
PASS riscv64 f64 identical front ends, 9 SMT requests 13255 Python bytes
PASS QEMU user riscv64 3 CPU profiles
PASS angles f64 riscv64 O0 3056 bytes 2fda2d8c4c00b7f384069d89fde48d8ac476291a4f68724f9fbe634588f0b689
PASS QEMU user riscv64 3 CPU profiles
PASS angles f64 riscv64 O1 2168 bytes 08956fa96c9527153528e83537a867c339c7d36b3b77972bc50678b9601cbc6d
PASS QEMU user riscv64 3 CPU profiles
PASS angles f64 riscv64 O2 2168 bytes 08956fa96c9527153528e83537a867c339c7d36b3b77972bc50678b9601cbc6d
PASS QEMU user riscv64 3 CPU profiles
PASS angles f64 riscv64 O3 2168 bytes 08956fa96c9527153528e83537a867c339c7d36b3b77972bc50678b9601cbc6d
PASS x86_64 f64 identical front ends, 9 SMT requests 13255 Python bytes
PASS QEMU user x86_64 1 CPU profiles
PASS angles f64 x86_64 O0 2592 bytes d2c06ca30e29ac0eb907d8982f4c6620489edc25d7bc45c3fafe0871e4b36d99
PASS QEMU user x86_64 1 CPU profiles
PASS angles f64 x86_64 O1 1824 bytes 54d14e8bdfbe1a9c858bc7c8be6b55697f0d9c9d7e33931cfc3a127762c16c4a
PASS QEMU user x86_64 1 CPU profiles
PASS angles f64 x86_64 O2 1824 bytes 54d14e8bdfbe1a9c858bc7c8be6b55697f0d9c9d7e33931cfc3a127762c16c4a
PASS QEMU user x86_64 1 CPU profiles
PASS angles f64 x86_64 O3 1824 bytes 54d14e8bdfbe1a9c858bc7c8be6b55697f0d9c9d7e33931cfc3a127762c16c4a
PASS wasm32 f64 identical front ends, 9 SMT requests 13255 Python bytes
PASS Node Wasm32 C11 guest, zero imports
PASS angles f64 wasm32 O0 848 bytes d301cfb268c4a1890afdb9c0a39ebccb27f8fcb23989f7f2cec2a0a96c627e73
PASS Node Wasm32 C11 guest, zero imports
PASS angles f64 wasm32 O1 389 bytes 2ddc6cec893c8dde03e5795664a703d27fcbd538382347a0d794be75be5b7821
PASS Node Wasm32 C11 guest, zero imports
PASS angles f64 wasm32 O2 389 bytes 2ddc6cec893c8dde03e5795664a703d27fcbd538382347a0d794be75be5b7821
PASS Node Wasm32 C11 guest, zero imports
PASS angles f64 wasm32 O3 389 bytes 2ddc6cec893c8dde03e5795664a703d27fcbd538382347a0d794be75be5b7821

$ python3 -B -m verification.blocks
PASS aarch64 loops=keep 24 claims 15320 bytes
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
PASS block aarch64 O0 1272 bytes 6c30b3322f4c9c824ec9da0dccf9e932ffb3f62465dc0769bcff178e1a7c605a
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
PASS block aarch64 O1 696 bytes 8c32e69331fe8ae0abe3662dd9ab2c5bb2f6b424d7abf63b02d2763eca413414
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
PASS block aarch64 O2 696 bytes 8c32e69331fe8ae0abe3662dd9ab2c5bb2f6b424d7abf63b02d2763eca413414
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
PASS block aarch64 O3 696 bytes 8c32e69331fe8ae0abe3662dd9ab2c5bb2f6b424d7abf63b02d2763eca413414
PASS aarch64 loops=expand 24 claims 15320 bytes
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
PASS block aarch64 O3 768 bytes 06762563fdb4ca0336a2dd944c42e8ff357e39ff79b87d78cf37ed98564181c6
PASS aarch64 loops=auto 24 claims 15320 bytes
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
PASS block aarch64 O3 696 bytes 8c32e69331fe8ae0abe3662dd9ab2c5bb2f6b424d7abf63b02d2763eca413414
PASS aarch64 loops=2 24 claims 15320 bytes
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
PASS block aarch64 O3 776 bytes f4ed035014bfea0681aa65a0d883f1e3ad061867a10df8f5e4592ffe8d80e8aa
PASS aarch64 loops=4 24 claims 15320 bytes
PASS host aarch64 C11 caller
PASS QEMU user aarch64 1 CPU profiles
PASS block aarch64 O3 768 bytes 06762563fdb4ca0336a2dd944c42e8ff357e39ff79b87d78cf37ed98564181c6
PASS riscv64 loops=keep 24 claims 15320 bytes
PASS QEMU user riscv64 3 CPU profiles
PASS block riscv64 O0 1680 bytes 7c41a2c3c38b02d1e339bf715fb5e4cf9d9f9b32be0501991c6238cfc10b91fc
PASS QEMU user riscv64 3 CPU profiles
PASS block riscv64 O1 864 bytes b7556257b64580253485cd69a90897bda68d76492f5ce20d7966d228f66bb703
PASS QEMU user riscv64 3 CPU profiles
PASS block riscv64 O2 864 bytes b7556257b64580253485cd69a90897bda68d76492f5ce20d7966d228f66bb703
PASS QEMU user riscv64 3 CPU profiles
PASS block riscv64 O3 864 bytes b7556257b64580253485cd69a90897bda68d76492f5ce20d7966d228f66bb703
PASS riscv64 loops=expand 24 claims 15320 bytes
PASS QEMU user riscv64 3 CPU profiles
PASS block riscv64 O3 920 bytes 8ab2d9e747049b5cad6d07ab2fa980d67f800fd63423bfe3133d8395a68eea49
PASS riscv64 loops=auto 24 claims 15320 bytes
PASS QEMU user riscv64 3 CPU profiles
PASS block riscv64 O3 864 bytes b7556257b64580253485cd69a90897bda68d76492f5ce20d7966d228f66bb703
PASS riscv64 loops=2 24 claims 15320 bytes
PASS QEMU user riscv64 3 CPU profiles
PASS block riscv64 O3 968 bytes 5be6b524b9f86286c9ba49496a83722f7df56332b86ad3e5d0bcdb23c2300d75
PASS riscv64 loops=4 24 claims 15320 bytes
PASS QEMU user riscv64 3 CPU profiles
PASS block riscv64 O3 920 bytes 8ab2d9e747049b5cad6d07ab2fa980d67f800fd63423bfe3133d8395a68eea49
PASS x86_64 loops=keep 24 claims 15320 bytes
PASS QEMU user x86_64 1 CPU profiles
PASS block x86_64 O0 1184 bytes c3b4bcdddab8f0b0655676821a0181e703b8d8fb74428fb68c00a01665362a77
PASS QEMU user x86_64 1 CPU profiles
PASS block x86_64 O1 680 bytes e15f06df938b43d802e7396c032c6e3b6c928a85f0c15d0cdc4a075b1b5aabe2
PASS QEMU user x86_64 1 CPU profiles
PASS block x86_64 O2 680 bytes e15f06df938b43d802e7396c032c6e3b6c928a85f0c15d0cdc4a075b1b5aabe2
PASS QEMU user x86_64 1 CPU profiles
PASS block x86_64 O3 680 bytes e15f06df938b43d802e7396c032c6e3b6c928a85f0c15d0cdc4a075b1b5aabe2
PASS x86_64 loops=expand 24 claims 15320 bytes
PASS QEMU user x86_64 1 CPU profiles
PASS block x86_64 O3 720 bytes 033408310879378a259905977bf363ead3f358209d263d35afdfb45b6fa155cd
PASS x86_64 loops=auto 24 claims 15320 bytes
PASS QEMU user x86_64 1 CPU profiles
PASS block x86_64 O3 680 bytes e15f06df938b43d802e7396c032c6e3b6c928a85f0c15d0cdc4a075b1b5aabe2
PASS x86_64 loops=2 24 claims 15320 bytes
PASS QEMU user x86_64 1 CPU profiles
PASS block x86_64 O3 768 bytes c67cba4a0ea98263bfe4ab3ba63894de9d5ab858ae6d1f9292179e1c2c8fadfb
PASS x86_64 loops=4 24 claims 15320 bytes
PASS QEMU user x86_64 1 CPU profiles
PASS block x86_64 O3 720 bytes 033408310879378a259905977bf363ead3f358209d263d35afdfb45b6fa155cd
PASS wasm32 loops=keep 24 claims 15320 bytes
PASS Node Wasm32 C11 guest, zero imports
PASS block wasm32 O0 580 bytes b1eec3f8a5a3056a8eac7029ca3b3ca27cbc7470d4a8cba24b7f286563c04caa
PASS Node Wasm32 C11 guest, zero imports
PASS block wasm32 O1 354 bytes 9060f26b038a0d3f8f8bee9ce8411e0d1c436d47f600e20f18cfad4eb9941f25
PASS Node Wasm32 C11 guest, zero imports
PASS block wasm32 O2 339 bytes fbd7089df096e107e02d37d7ddbe65d537575a7b7de484366478e4695d388028
PASS Node Wasm32 C11 guest, zero imports
PASS block wasm32 O3 339 bytes fbd7089df096e107e02d37d7ddbe65d537575a7b7de484366478e4695d388028
PASS wasm32 loops=expand 24 claims 15320 bytes
PASS Node Wasm32 C11 guest, zero imports
PASS block wasm32 O3 420 bytes 78f0823c57aa3b604d22f93e12a51a706d2a18319231eae9b404b7d0f8d8741b
PASS wasm32 loops=auto 24 claims 15320 bytes
PASS Node Wasm32 C11 guest, zero imports
PASS block wasm32 O3 339 bytes fbd7089df096e107e02d37d7ddbe65d537575a7b7de484366478e4695d388028
PASS wasm32 loops=2 24 claims 15320 bytes
PASS Node Wasm32 C11 guest, zero imports
PASS block wasm32 O3 452 bytes 33bf0ccf65c0aeb4acde29f3e010cb64d60cb7353dc1f76b5d7ebeb559b0eacf
PASS wasm32 loops=4 24 claims 15320 bytes
PASS Node Wasm32 C11 guest, zero imports
PASS block wasm32 O3 420 bytes 78f0823c57aa3b604d22f93e12a51a706d2a18319231eae9b404b7d0f8d8741b

$ python3 -B -m verification.block_scale --samples 1
Python 1489 bytes, 1 input word, 1 argument word, 2 requests, median 142.239 p95 142.239 ms [142.239]
Rust 1373 bytes, 1 input word, 1 argument word, 2 requests, median 77.466 p95 77.466 ms [77.466]
PASS different rows still produce E76 with both root coordinates and the failed formal

$ python3 -B verification/listings.py
PASS aarch64: 26 reviewed functions, listings == fresh O2
PASS riscv64: 26 reviewed functions, listings == fresh O2
PASS x86_64: 26 reviewed functions, listings == fresh O2

$ python3 -B verification/joins_native.py --rust
PASS CFG joins: 27783 programs, 329 accepted, 27454 rejected, 658 paths executed, 26 phi values
PASS receipt joins: 11664 programs, 2951 accepted, 8713 rejected, 5902 paths executed
PASS release: 39447 cases, 3280 identical IR, 36167 identical codes and positions (8 error codes)
aarch64 O0:
PASS 3280 programs, 6560 native paths
aarch64 O2:
PASS 3280 programs, 6560 native paths

$ python3 -B verification/cross.py --rust
PASS Wasm32 C11 declarations, three native peers, wrong-target controls, O0/O2 guest
PASS qemu-aarch64 O0: C11 IPC, scalars and SQE
PASS qemu-aarch64 O2: C11 IPC, scalars and SQE
PASS qemu-aarch64 O2: rejected IPC negative control
PASS qemu-aarch64 O0: wire roundtrips and rejections
PASS qemu-aarch64 O2: wire roundtrips and rejections
PASS qemu-aarch64 O0: 9 specialized sizes, 18432 cursor cases
PASS qemu-aarch64 O2: 9 specialized sizes, 18432 cursor cases
PASS qemu-aarch64 O0: 196 dispatch, 2 forward, 98 relay, 6 clamp, 48 fanout
PASS qemu-aarch64 O2: 196 dispatch, 2 forward, 98 relay, 6 clamp, 48 fanout
PASS qemu-riscv64 O0: C11 IPC, scalars and SQE
PASS qemu-riscv64 O2: C11 IPC, scalars and SQE
PASS qemu-riscv64 O2: rejected IPC negative control
PASS qemu-riscv64 O0: wire roundtrips and rejections
PASS qemu-riscv64 O2: wire roundtrips and rejections
PASS qemu-riscv64 O0: 9 specialized sizes, 18432 cursor cases
PASS qemu-riscv64 O2: 9 specialized sizes, 18432 cursor cases
PASS qemu-riscv64 O0: 196 dispatch, 2 forward, 98 relay, 6 clamp, 48 fanout
PASS qemu-riscv64 O2: 196 dispatch, 2 forward, 98 relay, 6 clamp, 48 fanout
PASS qemu-x86_64 O0: C11 IPC, scalars and SQE
PASS qemu-x86_64 O2: C11 IPC, scalars and SQE
PASS qemu-x86_64 O2: rejected IPC negative control
PASS qemu-x86_64 O0: wire roundtrips and rejections
PASS qemu-x86_64 O2: wire roundtrips and rejections
PASS qemu-x86_64 O0: 9 specialized sizes, 18432 cursor cases
PASS qemu-x86_64 O2: 9 specialized sizes, 18432 cursor cases
PASS qemu-x86_64 O0: 196 dispatch, 2 forward, 98 relay, 6 clamp, 48 fanout
PASS qemu-x86_64 O2: 196 dispatch, 2 forward, 98 relay, 6 clamp, 48 fanout
PASS wasm32 O0 ipc_extra, bits 16..31: 65536 cases; invalid=57826, short=30, extended=7680
PASS wasm32 O0 wire: 15420 roundtrips, 6 rejections
PASS wasm32 O2 ipc_extra, bits 16..31: 65536 cases; invalid=57826, short=30, extended=7680
PASS wasm32 O2 wire: 15420 roundtrips, 6 rejections
PASS wasm32 O0 record: 1152 calls, four typed outcomes, unchanged bytes
PASS wasm32 O2 record: 1152 calls, four typed outcomes, unchanged bytes

$ python3 -B verification/aid_core.py ../aid-core --qemu --live --specialized --modular --uefi --rust
aid-core 029271e23f08f4e0363bcae946bce5f2f9e3bf10 (Git archive)
   Compiling aid-abi v0.1.0 (<temp>/aid-core/abi)
    Finished `release` profile [optimized + debuginfo] target(s) in 3.53s
aarch64 Linux O0
PASS MsgInfo::decode_extended: 262144 calls [120, 30720, 231304]
PASS ring::bytes=531 Sqe::to_words=216 cancelled=108
PASS Rust caller from docs/abi.md
PASS SQ/CQ: 9 capacities, cancellation, wrap, backpressure, wakeup recheck
PASS SQ/CQ: 30000 ordered round trips, capacities 1/8/256, two threads
PASS wire MsgInfo: 262144 decode, 132106 encode (30840 valid)
aarch64 Linux O2
PASS MsgInfo::decode_extended: 262144 calls [120, 30720, 231304]
PASS ring::bytes=531 Sqe::to_words=216 cancelled=108
PASS Rust caller from docs/abi.md
PASS SQ/CQ: 9 capacities, cancellation, wrap, backpressure, wakeup recheck
PASS SQ/CQ: 30000 ordered round trips, capacities 1/8/256, two threads
PASS wire MsgInfo: 262144 decode, 132106 encode (30840 valid)
aarch64 Linux O2 (negative control)
PASS negative control: IPC mismatch x8=0x0000000000400000 Rust=0x0000000000000000 AID=0xffffffffffffffff
PASS modular live SQ/CQ: 14 ring and 9 observation postconditions, fixed 64/32-byte records, reviewed AArch64 code and exact CQ distance and acquire count
$ cargo aidctl build --release --level a0
PASS ipc_extra: 64 reviewed bytes in ipc.o and packaged init
PASS live client: 10 functions, 468 bytes match the packaged init
$ cargo aidctl run --release --cpu cortex-a53 --level a0 --smp 1 --timeout 300
@aid:user name=init text="AID live SQ/CQ n=1 sq=8 cq=8 cancel=2 retain=4 full=2 wake=0 reverse=0 stream=0 start=0 end=8"
@aid:user name=init text="AID live SQ/CQ n=2 sq=10 cq=10 cancel=2 retain=4 full=2 wake=0 reverse=0 stream=0 start=0 end=10"
@aid:user name=init text="AID live SQ/CQ n=4 sq=14 cq=14 cancel=2 retain=4 full=2 wake=0 reverse=0 stream=0 start=0 end=14"
@aid:user name=init text="AID modular n=8 calls=7 ready=3 exhausted=4"
@aid:user name=init text="AID fixed n=8 sq_checks=4129 cq_checks=4130"
@aid:user name=init text="AID live SQ/CQ n=8 sq=4125 cq=4125 cancel=2 retain=5 full=2 wake=3 reverse=2 stream=4096 start=0 end=4125"
@aid:user name=init text="AID live SQ/CQ n=16 sq=38 cq=38 cancel=2 retain=4 full=2 wake=0 reverse=0 stream=0 start=0 end=38"
@aid:user name=init text="AID live SQ/CQ n=32 sq=70 cq=70 cancel=2 retain=4 full=2 wake=0 reverse=0 stream=0 start=0 end=70"
@aid:user name=init text="AID live SQ/CQ n=64 sq=134 cq=134 cancel=2 retain=4 full=2 wake=0 reverse=0 stream=0 start=0 end=134"
@aid:user name=init text="AID live SQ/CQ n=128 sq=262 cq=262 cancel=2 retain=4 full=2 wake=0 reverse=0 stream=0 start=0 end=262"
@aid:user name=init text="AID live SQ/CQ n=256 sq=518 cq=518 cancel=2 retain=4 full=2 wake=0 reverse=0 stream=0 start=0 end=518"
@aid:objs channels=0 timers=0 rings=0 sleeps=0 polls=0 dma_domains=0 dma_held=0 ports=0 its_held=0
@aid:pools live=1 root_used=0 objs=0 user_leaked=0 user_frames=112445 kernel_free=15788 kernel_frames=16063
PASS LIVE direct A0 1 vCPU: sq=5179 cq=5179 wake=3 rings=0 polls=0 user_leaked=0
PASS EL0 direct A0 4K 1 vCPU: AID Language IPC OK 262144, init passed=604, exit=0, done=ok
$ cargo aidctl run --release --cpu cortex-a53 --level a0 --smp 2 --timeout 300
@aid:user name=init text="AID live SQ/CQ n=1 sq=8 cq=8 cancel=2 retain=4 full=2 wake=0 reverse=0 stream=0 start=0 end=8"
@aid:user name=init text="AID live SQ/CQ n=2 sq=10 cq=10 cancel=2 retain=4 full=2 wake=0 reverse=0 stream=0 start=0 end=10"
@aid:user name=init text="AID live SQ/CQ n=4 sq=14 cq=14 cancel=2 retain=4 full=2 wake=0 reverse=0 stream=0 start=0 end=14"
@aid:user name=init text="AID modular n=8 calls=7 ready=3 exhausted=4"
@aid:user name=init text="AID fixed n=8 sq_checks=4129 cq_checks=4130"
@aid:user name=init text="AID live SQ/CQ n=8 sq=4125 cq=4125 cancel=2 retain=5 full=2 wake=1 reverse=2 stream=4096 start=0 end=4125"
@aid:user name=init text="AID live SQ/CQ n=16 sq=38 cq=38 cancel=2 retain=4 full=2 wake=0 reverse=0 stream=0 start=0 end=38"
@aid:user name=init text="AID live SQ/CQ n=32 sq=70 cq=70 cancel=2 retain=4 full=2 wake=0 reverse=0 stream=0 start=0 end=70"
@aid:user name=init text="AID live SQ/CQ n=64 sq=134 cq=134 cancel=2 retain=4 full=2 wake=0 reverse=0 stream=0 start=0 end=134"
@aid:user name=init text="AID live SQ/CQ n=128 sq=262 cq=262 cancel=2 retain=4 full=2 wake=0 reverse=0 stream=0 start=0 end=262"
@aid:user name=init text="AID live SQ/CQ n=256 sq=518 cq=518 cancel=2 retain=4 full=2 wake=0 reverse=0 stream=0 start=0 end=518"
@aid:objs channels=0 timers=0 rings=0 sleeps=0 polls=0 dma_domains=0 dma_held=0 ports=0 its_held=0
@aid:pools live=1 root_used=0 objs=0 user_leaked=0 user_frames=112445 kernel_free=15731 kernel_frames=16063
PASS LIVE direct A0 2 vCPU: sq=5179 cq=5179 wake=1 rings=0 polls=0 user_leaked=0
PASS EL0 direct A0 4K 2 vCPU: AID Language IPC OK 262144, init passed=615, exit=0, done=ok
$ cargo aidctl run --release --cpu cortex-a53 --level a0 --smp 4 --timeout 300
Traceback (most recent call last):
  File "<project>/verification/aid_core.py", line 217, in <module>
    main()
    ~~~~^^
  File "<project>/verification/aid_core.py", line 213, in main
    run_matrix(core, obj, cargo_env(), cpus, uefi=args.uefi, live=live)
    ~~~~~~~~~~^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "<project>/verification/el0.py", line 181, in run_matrix
    boot_installed(core, obj, env, runs, live)
    ~~~~~~~~~~~~~~^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "<project>/verification/el0.py", line 204, in boot_installed
    report = aidctl(core, env, 'run', '--release', '--cpu', profile.cpu,
                    '--level', profile.level.lower(), '--smp', str(smp),
                    '--timeout', '420' if profile.acpi else '300', *options)
  File "<project>/verification/el0.py", line 168, in aidctl
    raise RuntimeError(f'aidctl exited with {process.returncode}, expected {expected_exit}\n' +
                       '\n'.join(evidence[-10:] + poll_details(report, lines) + lines[-36:]))
RuntimeError: aidctl exited with 1, expected 0
│ [init] ПРОВАЛ: опрос: цепочка с UNDO на границе прохода дорабатывается, а не откатывается
│ @aid:user name=init text="ПРОВАЛ: опрос: цепочка с UNDO на границе прохода дорабатывается, а не откатывается"
@poll ok_bits=111 sq_advanced=4489 missing=no_bad_link
│ @aid:diag section=dev n=23 kind=1 base=0xa002e00 size=0x200 intid=71 ids=0x0 flags=coherent owner=- owner_gen=0
│ @aid:diag section=dev n=24 kind=1 base=0xa003000 size=0x200 intid=72 ids=0x0 flags=coherent owner=- owner_gen=0
│ @aid:diag section=dev n=25 kind=1 base=0xa003200 size=0x200 intid=73 ids=0x0 flags=coherent owner=- owner_gen=0
│ @aid:diag section=dev n=26 kind=1 base=0xa003400 size=0x200 intid=74 ids=0x0 flags=coherent owner=- owner_gen=0
│ @aid:diag section=dev n=27 kind=1 base=0xa003600 size=0x200 intid=75 ids=0x0 flags=coherent owner=- owner_gen=0
│ @aid:diag section=dev n=28 kind=1 base=0xa003800 size=0x200 intid=76 ids=0x0 flags=coherent owner=- owner_gen=0
│ @aid:diag section=dev n=29 kind=1 base=0xa003a00 size=0x200 intid=77 ids=0x0 flags=coherent owner=- owner_gen=0
│ @aid:diag section=dev n=30 kind=1 base=0xa003c00 size=0x200 intid=78 ids=0x0 flags=coherent owner=- owner_gen=0
│ @aid:diag section=dev n=31 kind=1 base=0xa003e00 size=0x200 intid=79 ids=0x0 flags=coherent owner=- owner_gen=0
│ @aid:diag section=dev n=32 kind=4 base=0x9000000 size=0x1000 intid=33 ids=0x0 flags=- owner=- owner_gen=0
│ @aid:diag section=dev n=33 kind=3 base=0x4010000000 size=0x10000000 intid=0 ids=0x0 flags=bridge owner=- owner_gen=0
│ @aid:diag event=end reason=exit sections=9 records=61 busy=0
│ Проверки init завершились с ошибкой, код 1
│ @aid:done status=init-failed code=1
aidctl run
  ✓ состав ядра — A0 · сверено с Cargo, файлов Rust и ассемблера 144
  ✓ сборка A0 — target/aid/aid-a0-release.img — 2592 КиБ, image_size 0x460000, релокаций 1537; пакет target/aid/boot-release.pkg — программ 26, 2626 КиБ; 1.4 с
  ✓ virtio-console — драйвер перезапущен, оболочка выполнила сценарий — target/aidctl/vcon.out (688 байт)
  ✓ block — запись через раздел в секторе 1297, соседние секторы целы
  ✓ virtio-blk — запись init через драйвер дошла до образа — target/aidctl/vblk.img (секторы 64–71)
  ✓ самопроверка brk — ok
  ✓ самопроверка frames — ok
  ✓ самопроверка mem — ok
  ✓ самопроверка irq — ok
  ✓ самопроверка timers — ok
  ✓ самопроверка smp — ok
  ✓ самопроверка ports — ok
  ✓ IPC ping-pong — 21027 нс за круг на одном ЦП-ядре, 450255 нс между ЦП-ядрами
  ✓ IPC между процессами — 80477 нс за круг на одном ЦП-ядре, 428047 нс между ЦП-ядрами
  ✓ кольца — 114935 нс за вход с 32 операциями (122154 — на зарегистрированном дескрипторе), 354860 нс за 32 системных вызова
  ✓ стек ядра — 20952 из 65536 байт (31%), ЦП-ядро 0
  ✗ AID-RUN-0005 init: код выхода 1
      [init] ПРОВАЛ: опрос: цепочка с UNDO на границе прохода дорабатывается, а не откатывается
      как исправить: Найти проверку по строке «ПРОВАЛ:» в находке и разобрать её в user/init.
Итог: ошибок 1, предупреждений 0 → код выхода 1 (подробно: aidctl explain <код>)
Отчёт: target/aidctl/last-report.json
STOP: verification/aid_core.py returned 1
```
