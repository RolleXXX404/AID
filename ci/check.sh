#!/usr/bin/env bash
# The same entry points run locally and in the language-only GitHub workflow.
set -euo pipefail
cd "$(dirname "$0")/.."
export CARGO_NET_OFFLINE=true PYTHONDONTWRITEBYTECODE=1
if [[ $# != 1 ]]; then
    echo "Usage: bash ci/check.sh source|portable|msrv|compiler" >&2
    exit 2
fi
case "$1" in
    source)
        bash -n ci/check.sh
        python3 -B tools/manifest.py
        python3 -B -m unittest discover -s tests -p test_manifest.py -v
        ;;
    portable)
        python3 -B -u verify.py --portable
        ;;
    msrv)
        rustc -V
        cargo check --offline --locked --all-targets --all-features
        ;;
    compiler)
        rustc -V
        cargo -V
        z3 -version
        node --version
        linker=$(command -v wasm-ld || command -v wasm-ld-19) || {
            echo 'Install wasm-ld or wasm-ld-19 for the Wasm host checks.' >&2
            exit 1
        }
        "$linker" --version
        python3 -B -c 'import platform, solver_bridge, aidllvm; print("Python",platform.python_version(),"libz3",solver_bridge.version(),"LLVM",aidllvm.version())'
        cargo fmt --all -- --check
        cargo clippy --locked --offline --all-targets --all-features -- -D warnings
        cargo test --locked --offline --all-features -- --test-threads=1
        # Builds both check_corpus profiles and the independent release CLI.
        python3 -B -u verification/rust_frontend.py
        python3 -B -u verification/system_contracts.py --rust
        python3 -B -u verification/grouped_proofs.py
        python3 -B -u verification/retry_contracts.py --rust
        python3 -B -u -m verification.guide
        python3 -B -u -m verification.records_host
        python3 -B -u -m verification.arithmetic.interval_edges
        python3 -B -u -m verification.arithmetic.branch_edges
        python3 -B -u -m verification.arithmetic.saved_flags
        python3 -B -u -m verification.arithmetic.when_flags
        PYTHONPATH=tests python3 -B -m unittest -v test_reviewed.ReviewTests.test_all_reviews_are_accounted_for
        PYTHONPATH=tests python3 -B -m unittest -v \
            test_guide test_intervals test_interval_fusion test_cell_evidence test_join_evidence \
            test_computed_guards test_pattern_facts test_boolean test_logic test_saved_flags test_condition_flags \
            test_flag_cells test_flag_joins test_field_writes test_row_borrow test_run_buffer test_costs test_front \
            test_case_compat test_proof_groups test_claim_strategy test_proof_profile test_unknown_profile \
            test_mutation_archive test_symbolic_witness \
            test_corpus_batches test_report test_core_revisions test_guest_totals test_specialize_flags test_flag_identity test_when_flags test_wasm_host \
            test_finite test_finite_graph test_finite_session \
            test_cases test_case_domain test_case_reachable test_case_session test_truth_table test_difference_order
        python3 -B -u verification/doccheck.py
        ;;
    *)
        echo "Unknown CI profile: $1" >&2
        exit 2
        ;;
esac
