# Self-contained Lean build

`Erdos625SelfContained.lean` is generated deterministically from the complete
local import closure of `Erdos625.lean`. It contains no local import commands;
the only remaining imports are external Mathlib modules supplied by the pinned
toolchain. Thus the artifact is standalone with respect to this project, not
with respect to Lean or Mathlib.

```text
lake exe cache get
python scripts/generate_self_contained.py --check
lake env lean -DwarningAsError=true Erdos625SelfContained.lean
```

Generated source metrics:

- local source modules: 483;
- external Mathlib imports: 86;
- lines: 91,243;
- normalized-LF SHA-256: `bbbfd1867af9996e2aa058defc5bbc020319a5967e5e8b86e693c60f01ee3368`.

The top-level theorem is
`Erdos625.erdos625 : Erdos625.Erdos625Statement`. Its printed axiom closure
contains only `propext`, `Classical.choice`, and `Quot.sound`.
The file also contains the three five-size phase-gain modules described in
`README.md`. Apart from those modules and the root module's added imports and
documentation, it is identical to the standalone file at source commit
`824e4b609466d2e26b216a76ecf103184dac2663`.

## `Erdos625HPSelfContained.lean` (v3 auxiliary closure)

`Erdos625HPSelfContained.lean` is generated deterministically from the complete
local import closure of `Erdos625HP.lean` (which includes `Erdos625.lean`, the
two `Erdos625/HPRoute*` modules, and all 30 modules in `Erdos625HP/`, ending
with `Erdos625HP/AxiomAudit.lean`):

```text
lake exe cache get
python scripts/generate_hp_self_contained.py --check
lake env lean -DwarningAsError=true Erdos625HPSelfContained.lean
```

Generated source metrics:

- local source modules: 516 (485 under `Erdos625` + 31 under `Erdos625HP`, i.e. 30 in `Erdos625HP/` + root `Erdos625HP.lean`);
- external Lean/Mathlib imports: 89 (`Lean.LibrarySuggestions.Basic` + 88 `Mathlib` modules);
- lines: 173,527 (`8,838,172` bytes);
- normalized-LF SHA-256: `a0fb5a0d691b7d8ae1da7b073cb3feab6787fda14795083ff98b50d6078c4e7b`. The transcripts below were made for the earlier bundle `bf148565…`, which differs only by one reflowed doc-comment line in `Erdos625HP/PeriodicPhaseConcavityAndSharpJointPsi2.lean` (the repository CI rejects comment lines that begin with the word "axioms"); `STANDALONE_516_CI_CLEAN_LEANPATH.log` compiles the current bundle with the same external-only `LEAN_PATH`;
- from-scratch verification transcripts: `PROCIDA_STANDALONE_69788.log` (`procida` SLURM `Job 69788` replay of all 516 modules: `MODULAR_EXIT=0` in `425s`, `EXACT_TYPE_CHECK_EXIT=0`, `.lake/build` wiped, both generator `--check` runs and `STATIC_SCAN=PASS`, `STANDALONE_EXIT=0` in `1098s` under `lean -DwarningAsError=true Erdos625HPSelfContained.lean`, `AXIOM_AUDIT_MODULE_COUNT=266`, `ZERO_SORRYAX_IN_AXIOM_AUDIT=PASS`, `AGY_E625HP_STANDALONE_516_PASS`, `[propext, Classical.choice, Quot.sound]` only) and `STANDALONE_516_CLEAN_LEANPATH.log` (local single-threaded standalone compile of all 516 modules exiting `0` in `1271.3s` under `lean -DwarningAsError=true` with external-only `LEAN_PATH` — `9` `.lake/packages` entries, zero project `.olean` directories — `0` warnings/errors, and unclipped `266`-declaration `Erdos625HP/AxiomAudit.lean` `#print axioms` output out of `1,969` total `#print axioms` outputs across the file (`1,965` `depends on axioms` + `4` constructive `does not depend on any axioms`), including zero-hypothesis `Erdos625HP.erdos625_phaseRefinement_unconditional`, `Erdos625HP.erdos625_phaseRefinement_movingCorridor_unconditional`, `Erdos625HP.erdos625_mainTheorem_unconditional`, `Erdos625HP.erdos625_individualLaws_unconditional`, `Erdos625HP.sharp_linearCombination_oscillation_and_cor81`, `Erdos625HP.boundaryPenaltyPsi_c1_convex_and_quadratic_bounds`, `Erdos625HP.erdos625_individualLaws_smooth_and_joint2D_unconditional`, `Erdos625HP.boundaryPenaltyPsi_c2_criticalCurvature_and_sharpBounds`, `Erdos625HP.explicit_fourthOrder_corridorRoot_and_benchmarks`, `Erdos625HP.erdos625_explicitIndividualLaws_and_criticalCurvature_unconditional`, `Erdos625HP.phaseGain7_smooth_strictAnti_strictConcave_and_sharpBounds`, `Erdos625HP.upsilonStar_periodic_continuous_strictConcave_and_base2Series`, `Erdos625HP.sharp_joint2D_orliczPsi2_and_simultaneous_fluctuations`, and `Erdos625HP.erdos625_periodicPhase_base2Series_and_sharpJointLaws_unconditional`; stdout also includes informational `ring_nf` / `linarith` traces from upstream `Erdos625` modules; note that the manuscript's printed peak bracket `Υ_*(δ_{\max}) ∈ (3.7089, 3.70893)` matches the exported `37089/10000 < Upsilon_star d_max < 37090/10000` in `PeriodicPhaseConcavityAndSharpJointPsi2.lean` and is backed directly by its internal tangent bound `hpeak_hi : Upsilon_star_v17 d_max < 3708924/1000000` used to prove `Theta_star < 10224/10000`), alongside `PROCIDA_STANDALONE_69748.log`, `PROCIDA_STANDALONE_69728.log`, & `STANDALONE_515_CLEAN_LEANPATH.log` (`515`-module `v16`), `PROCIDA_STANDALONE_69707.log` & `STANDALONE_514_CLEAN_LEANPATH.log` (`514`-module `v15`), `STANDALONE_513_CLEAN_LEANPATH.log` (`513`-module `v14`), `STANDALONE_512_CLEAN_LEANPATH.log` (`512`-module `v13`), and `PROCIDA_STANDALONE_69570.log` (`510`-module `procida` SLURM `Job 69570`).

Around `Erdos625.Section9MinimalEvenCycleTour` (the sole module using
`grind +suggestions`), the generator scopes
`set_library_suggestions open Lean.LibrarySuggestions in sineQuaNonSelector.filterGrindAnnotated`
so multi-module concatenation does not inject unrelated current-file theorems
from `env.constants.map₂`. Every exported theorem in both `Erdos625` and
`Erdos625HP` depends solely on `propext`, `Classical.choice`, and `Quot.sound`.
