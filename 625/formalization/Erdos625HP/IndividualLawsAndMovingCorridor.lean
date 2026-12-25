import Erdos625HP.UnconditionalSecondMomentAndMainTheorem

/-!
# v14 Individual Full-Sequence `o(n / (log n)³)` Laws for `χ(G_n)` & `ζ(G_n)`, Boundary Penalty `Ψ(δ)` Strict Decrease, Oscillation-`1` Concentration, and Coupling-Uniform Moving-Corridor `Phase Refinement`

This module formalizes all `v14` mathematical upgrades across the Abstract, Introduction,
`Phase Refinement`, Corollary 8.1, and Section 9 (Theorem 9.1 and unified final assembly) using
**zero** public definitions (`0` public `def`/`abbrev`/`structure` declarations) and only the
standard Lean kernel foundations (`propext`, `Classical.choice`, `Quot.sound`):

1. **Corollary 8.1 (`c = 1`) & Theorem 9.1(ii) — Oscillation-`1` non-asymptotic concentration,
   Orlicz `ψ₂`, central `L^p`, running-supremum `ψ₂`, and `√(1/2 n log n)` fluctuations for
   `χ(G_n)` and `ζ(G_n)`:**
   - `cor81_oscillationOne_subgaussian_and_fluctuations` (`0` external hypotheses).

2. **Section 9 — Moving-corridor scale monotonicity & zero-hypothesis (`0`-binder) closure of the
   coupling-uniform moving-corridor `Phase Refinement`:**
   - `strictMonoOn_movingCorridorRate`: proves strict increase of `x (log log x)² / (log x)⁸` on
     `[e⁸, ∞)` and `√x (log log x)² / (log x)⁸` on `[e¹⁶, ∞)`.
   - `erdos625_phaseRefinement_movingCorridor_unconditional` (`0` external hypotheses): proves
     coupling-independent `∃ N_mov : ℕ` tail-union `ℙ(∃ m ≥ n : W_m ∉ I_m) ≤ 2 exp(-n (log log n)² / (2 (log n)⁸))`,
     almost-sure eventual membership `W_n ∈ I_n`, and running-supremum corridor-distance Orlicz
     `ψ₂` bound `‖sup_{m ≥ n} dist(W_m, I_m)‖_{ψ₂} ≤ 4 (log n)^(7/2) / √n → 0` alongside square-exponential
     and `L^p` convergence and the `[c', C']` (`(0.080, 0.086)`) package.

3. **Theorem 9.1(i) — Boundary-corrected dual `𝓕_*(δ)` and boundary penalty `Ψ(δ)` regularity:**
   - `boundaryPenaltyPsi_continuity_pos_and_strictAntiOn` (`0` external hypotheses): proves
     continuity of `Ψ` on `[0, 1)`, strict decrease and positivity on `[0, x₀)` with
     `Ψ(0) = (𝓕_{S_{≥ 1}}(T₀) - 𝓕_{S_{≥ 2}}(T₀)) / (4 log 2) > 0`, and `Ψ ≡ 0` on `[x₀, 1)`.

4. **Theorem 9.1(i)–(iii) — Zero-hypothesis (`0`-binder) full-sequence individual laws for BOTH
   `χ(G_n)` and `ζ(G_n)` across all phases `δ_n ∈ [0, 1)` and explicit gap cancellation:**
   - `erdos625_individualLaws_unconditional` (`0` external hypotheses).
-/

namespace Erdos625HP

open Erdos625 Erdos625.FiveSizeEntropyGap FiveSizePhaseGainSharp FiveSizePhaseGainCertificate
open Filter Asymptotics MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

noncomputable section

set_option autoImplicit false

/-!
## 1. Corollary 8.1 (`c = 1`) & Theorem 9.1(ii) Oscillation-`1` Concentration and Bootstrap
-/

private def prefixMaxSeq_v14 (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => |f 0|
  | K + 1 => max (prefixMaxSeq_v14 f K) |f (K + 1)|

private theorem prefixMaxSeq_nonneg_v14 (f : ℕ → ℝ) (K : ℕ) : 0 ≤ prefixMaxSeq_v14 f K := by
  induction K with
  | zero => exact abs_nonneg _
  | succ K ih => exact ih.trans (le_max_left _ _)

private theorem prefixMaxSeq_mono_v14 (f : ℕ → ℝ) : Monotone (prefixMaxSeq_v14 f) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

private theorem abs_le_prefixMaxSeq_v14 (f : ℕ → ℝ) {j K : ℕ} (hj : j ≤ K) :
    |f j| ≤ prefixMaxSeq_v14 f K := by
  induction K with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; exact le_rfl
  | succ K ih =>
    rcases Nat.of_le_succ hj with hle | rfl
    · exact (ih hle).trans (le_max_left _ _)
    · exact le_max_right _ _

private theorem prefixMaxSeq_le_of_forall_v14 (f : ℕ → ℝ) {B : ℝ} (K : ℕ)
    (h : ∀ j ≤ K, |f j| ≤ B) : prefixMaxSeq_v14 f K ≤ B := by
  induction K with
  | zero => exact h 0 le_rfl
  | succ K ih =>
    exact max_le (ih fun j hj ↦ h j (Nat.le_succ_of_le hj)) (h (K + 1) le_rfl)

private theorem measurable_prefixMaxSeq_v14 {Ω : Type*} [MeasurableSpace Ω]
    {f : ℕ → Ω → ℝ} (hf : ∀ k, Measurable (f k)) (K : ℕ) :
    Measurable (fun ω ↦ prefixMaxSeq_v14 (fun k ↦ f k ω) K) := by
  induction K with
  | zero => exact (hf 0).abs
  | succ K ih => exact ih.max (hf (K + 1)).abs

private theorem exp_prefixMaxSeq_le_sum_excess_v14 (f : ℕ → ℝ) {s : ℝ} (_hs : 0 < s) (K : ℕ) :
    Real.exp ((prefixMaxSeq_v14 f K) ^ 2 / s ^ 2) ≤
      (7 / 4 : ℝ) +
        ∑ k ∈ Finset.range (K + 1), max 0 (Real.exp (|f k| ^ 2 / s ^ 2) - 7 / 4) := by
  induction K with
  | zero =>
    rw [prefixMaxSeq_v14, Nat.zero_add, Finset.range_one, Finset.sum_singleton]
    have h1 : Real.exp (|f 0| ^ 2 / s ^ 2) - 7 / 4 ≤
        max 0 (Real.exp (|f 0| ^ 2 / s ^ 2) - 7 / 4) := le_max_right _ _
    linarith
  | succ K ih =>
    rw [prefixMaxSeq_v14, Finset.sum_range_succ]
    have hexp_max :
        Real.exp ((max (prefixMaxSeq_v14 f K) |f (K + 1)|) ^ 2 / s ^ 2) =
          max (Real.exp ((prefixMaxSeq_v14 f K) ^ 2 / s ^ 2))
            (Real.exp (|f (K + 1)| ^ 2 / s ^ 2)) := by
      rcases le_total (prefixMaxSeq_v14 f K) |f (K + 1)| with hle | hle
      · have hsq : (prefixMaxSeq_v14 f K) ^ 2 / s ^ 2 ≤ |f (K + 1)| ^ 2 / s ^ 2 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (prefixMaxSeq_nonneg_v14 f K) hle 2) (sq_nonneg s)
        rw [max_eq_right hle, max_eq_right (Real.exp_le_exp.mpr hsq)]
      · have hsq : |f (K + 1)| ^ 2 / s ^ 2 ≤ (prefixMaxSeq_v14 f K) ^ 2 / s ^ 2 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hle 2) (sq_nonneg s)
        rw [max_eq_left hle, max_eq_left (Real.exp_le_exp.mpr hsq)]
    rw [hexp_max]
    refine max_le ?_ ?_
    · have hnn : 0 ≤ max 0 (Real.exp (|f (K + 1)| ^ 2 / s ^ 2) - 7 / 4) := le_max_left 0 _
      linarith
    · have hsum_nn :
          0 ≤ ∑ k ∈ Finset.range (K + 1), max 0 (Real.exp (|f k| ^ 2 / s ^ 2) - 7 / 4) :=
        Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
      have hlast : Real.exp (|f (K + 1)| ^ 2 / s ^ 2) - 7 / 4 ≤
          max 0 (Real.exp (|f (K + 1)| ^ 2 / s ^ 2) - 7 / 4) := le_max_right _ _
      linarith

private theorem integrable_exp_linear_sub_half_sq_v14 (m : ℝ) :
    Integrable (fun s : ℝ ↦ Real.exp (s * m - s ^ 2 / 2)) := by
  have hbase : Integrable (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hmul := (hbase.comp_sub_right m).const_mul (Real.exp (m ^ 2 / 2))
  refine hmul.congr (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring

private theorem fintype_sqExpMoment_le_of_subgaussian_mgf_v14
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (ℙ : Measure Ω) [IsFiniteMeasure ℙ]
    {X : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hmgf : ∀ lam : ℝ, (∫ ω : Ω, Real.exp (lam * X ω) ∂ℙ) ≤ Real.exp (σ ^ 2 * lam ^ 2 / 2))
    {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    (∫ ω : Ω, Real.exp (θ * (X ω) ^ 2 / σ ^ 2) ∂ℙ) ≤ (1 - 2 * θ) ^ (-(1 / 2 : ℝ)) := by
  have h1m2θ_pos : 0 < 1 - 2 * θ := by linarith [hθ.2]
  have hsqrt2pi_pos : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)
  set c : ℝ := Real.sqrt (2 * θ) / σ
  have hc_sq : σ ^ 2 * c ^ 2 / 2 = θ := by
    dsimp [c]
    rw [div_pow, Real.sq_sqrt (by linarith [hθ.1] : 0 ≤ 2 * θ)]
    field_simp [hσ.ne']
  have hlhs :
      (∫ ω : Ω, Real.exp (θ * (X ω) ^ 2 / σ ^ 2) ∂ℙ) =
        (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ s : ℝ, ∑ ω : Ω, ℙ.real {ω} * Real.exp (s * (c * X ω) - s ^ 2 / 2) := by
    rw [integral_fintype Integrable.of_finite]
    simp_rw [smul_eq_mul, exp_quad_eq_gaussian_integral hσ hθ.1]
    have hpull :
        (∑ ω : Ω, ℙ.real {ω} *
            ((Real.sqrt (2 * Real.pi))⁻¹ *
              ∫ s : ℝ, Real.exp (s * (c * X ω) - s ^ 2 / 2))) =
          (Real.sqrt (2 * Real.pi))⁻¹ *
            ∑ ω : Ω, ∫ s : ℝ, ℙ.real {ω} * Real.exp (s * (c * X ω) - s ^ 2 / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [integral_const_mul]; ring
    rw [hpull]
    congr 1
    exact (integral_finsetSum Finset.univ fun ω _ ↦
      (integrable_exp_linear_sub_half_sq_v14 (c * X ω)).const_mul (ℙ.real {ω})).symm
  have hpt : ∀ s : ℝ,
      (∑ ω : Ω, ℙ.real {ω} * Real.exp (s * (c * X ω) - s ^ 2 / 2)) ≤
        Real.exp (-((1 - 2 * θ) / 2) * s ^ 2) := by
    intro s
    have hsplit :
        (∑ ω : Ω, ℙ.real {ω} * Real.exp (s * (c * X ω) - s ^ 2 / 2)) =
          Real.exp (-s ^ 2 / 2) * ∑ ω : Ω, ℙ.real {ω} * Real.exp ((s * c) * X ω) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [show s * (c * X ω) - s ^ 2 / 2 = -s ^ 2 / 2 + (s * c) * X ω by ring, Real.exp_add]; ring
    have hfin_int :
        (∑ ω : Ω, ℙ.real {ω} * Real.exp ((s * c) * X ω)) =
          ∫ ω : Ω, Real.exp ((s * c) * X ω) ∂ℙ := by
      rw [integral_fintype Integrable.of_finite]; simp_rw [smul_eq_mul]
    rw [hsplit, hfin_int]
    have hm := mul_le_mul_of_nonneg_left (hmgf (s * c)) (Real.exp_pos (-s ^ 2 / 2)).le
    refine hm.trans (le_of_eq ?_)
    rw [← Real.exp_add]; congr 1
    have h1 : σ ^ 2 * (s * c) ^ 2 / 2 = θ * s ^ 2 := by
      calc σ ^ 2 * (s * c) ^ 2 / 2 = (σ ^ 2 * c ^ 2 / 2) * s ^ 2 := by ring
        _ = θ * s ^ 2 := by rw [hc_sq]
    rw [h1]; ring
  have hint_lhs :
      Integrable (fun s : ℝ ↦ ∑ ω : Ω, ℙ.real {ω} * Real.exp (s * (c * X ω) - s ^ 2 / 2)) :=
    integrable_finsetSum Finset.univ fun ω _ ↦
      (integrable_exp_linear_sub_half_sq_v14 (c * X ω)).const_mul (ℙ.real {ω})
  have hint_rhs : Integrable (fun s : ℝ ↦ Real.exp (-((1 - 2 * θ) / 2) * s ^ 2)) :=
    integrable_exp_neg_mul_sq (half_pos h1m2θ_pos)
  have hint_le := integral_mono hint_lhs hint_rhs hpt
  have hrhs_val :
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ s : ℝ, Real.exp (-((1 - 2 * θ) / 2) * s ^ 2) =
        (1 - 2 * θ) ^ (-(1 / 2 : ℝ)) := by
    rw [integral_gaussian ((1 - 2 * θ) / 2)]
    have hdiv_eq : Real.pi / ((1 - 2 * θ) / 2) = (2 * Real.pi) / (1 - 2 * θ) := by
      field_simp [h1m2θ_pos.ne']
    rw [hdiv_eq, Real.sqrt_div (mul_pos two_pos Real.pi_pos).le]
    have h1 : (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.sqrt (2 * Real.pi) / Real.sqrt (1 - 2 * θ)) = (Real.sqrt (1 - 2 * θ))⁻¹ := by
      field_simp [hsqrt2pi_pos.ne']
    rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_neg h1m2θ_pos.le]
  rw [hlhs]
  exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hsqrt2pi_pos.le)).trans
    (le_of_eq hrhs_val)

private theorem rpow_neg_one_add_le_inv_mul_diff_v14 {x η : ℝ} (hx : 1 ≤ x) (hη : 0 < η) :
    (x + 1) ^ (-η - 1) ≤ (1 / η) * (x ^ (-η) - (x + 1) ^ (-η)) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hderiv : ∀ t ∈ Set.Icc x (x + 1),
      HasDerivAt (fun u : ℝ ↦ -(1 / η) * u ^ (-η)) (t ^ (-η - 1)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hx_pos ht.1
    exact ((Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).const_mul (-(1 / η))).congr_deriv
      (by field_simp [hη.ne'])
  have hcont : ContinuousOn (fun u : ℝ ↦ -(1 / η) * u ^ (-η)) (Set.Icc x (x + 1)) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun u : ℝ ↦ -(1 / η) * u ^ (-η)) (interior (Set.Icc x (x + 1))) := by
    rw [interior_Icc]
    exact fun t ht ↦ (hderiv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  have hlo : ∀ t ∈ interior (Set.Icc x (x + 1)),
      (x + 1) ^ (-η - 1) ≤ deriv (fun u : ℝ ↦ -(1 / η) * u ^ (-η)) t := by
    rw [interior_Icc]
    intro t ht
    rw [(hderiv t (Ioo_subset_Icc_self ht)).deriv]
    have ht_pos : 0 < t := lt_trans hx_pos ht.1
    have hexp_neg : -η - 1 ≤ 0 := by linarith
    exact Real.rpow_le_rpow_of_nonpos ht_pos ht.2.le hexp_neg
  have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc x (x + 1)) hcont hdiff hlo
    x (left_mem_Icc.mpr (by linarith)) (x + 1) (right_mem_Icc.mpr (by linarith)) (by linarith)
  have hrw1 : (x + 1) ^ (-η - 1) * (x + 1 - x) = (x + 1) ^ (-η - 1) := by ring
  have hrw2 : -(1 / η) * (x + 1) ^ (-η) - -(1 / η) * x ^ (-η) =
      (1 / η) * (x ^ (-η) - (x + 1) ^ (-η)) := by ring
  rwa [hrw1, hrw2] at hmvt

private theorem weight_mul_max_sub_le_sqrt_ind_v14 {w u c : ℝ} (hw : 0 ≤ w) (hc : 0 ≤ c) :
    w * max 0 (u - c) ≤
      (Real.sqrt w * (if c < u then (1 : ℝ) else 0)) * (Real.sqrt w * u) := by
  have h1 :
      (Real.sqrt w * (if c < u then (1 : ℝ) else 0)) * (Real.sqrt w * u) =
        w * ((if c < u then (1 : ℝ) else 0) * u) := by
    calc (Real.sqrt w * (if c < u then (1 : ℝ) else 0)) * (Real.sqrt w * u)
        = (Real.sqrt w * Real.sqrt w) * ((if c < u then (1 : ℝ) else 0) * u) := by ring
      _ = w * ((if c < u then (1 : ℝ) else 0) * u) := by rw [Real.mul_self_sqrt hw]
  rw [h1]
  apply mul_le_mul_of_nonneg_left _ hw
  split_ifs with hgt
  · rw [one_mul, max_eq_right (by linarith only [hgt])]; linarith only [hc]
  · rw [zero_mul, max_eq_left (by linarith only [hgt])]

private theorem ae_eventually_notMem_of_tailUnion_tendsto_zero_v14
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {E : ℕ → Set Ω} {b : ℕ → ℝ}
    (htail : ∀ᶠ n : ℕ in atTop, ℙ.real {ω : Ω | ∃ m ≥ n, ω ∈ E m} ≤ b n)
    (hb_zero : Tendsto b atTop (nhds 0)) :
    ∀ᵐ ω ∂ℙ, ∀ᶠ m : ℕ in atTop, ω ∉ E m := by
  let S : Set Ω := {ω : Ω | ¬ ∀ᶠ m : ℕ in atTop, ω ∉ E m}
  have hS_sub : ∀ n : ℕ, S ⊆ {ω : Ω | ∃ m ≥ n, ω ∈ E m} := by
    intro n ω hω
    rw [Set.mem_setOf_eq]
    by_contra hnone
    apply hω
    rw [Filter.eventually_atTop]
    exact ⟨n, fun m hm hmem ↦ hnone ⟨m, hm, hmem⟩⟩
  have htoReal_zero : (ℙ S).toReal = 0 := by
    apply le_antisymm _ ENNReal.toReal_nonneg
    by_contra hpos
    have heps : 0 < (ℙ S).toReal := not_le.mp hpos
    have hb_small : ∀ᶠ n : ℕ in atTop, b n < (ℙ S).toReal :=
      hb_zero.eventually (Iio_mem_nhds heps)
    obtain ⟨n, hn_tail, hn_lt⟩ := (htail.and hb_small).exists
    have hle : (ℙ S).toReal ≤ b n := (measureReal_mono (hS_sub n)).trans hn_tail
    linarith
  rw [ae_iff]
  exact (ENNReal.toReal_eq_zero_iff _).mp htoReal_zero |>.resolve_right (measure_ne_top ℙ S)

private theorem sum_inv_sq_range_le_two_div_v14 {n : ℕ} (hn2 : 2 ≤ n) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), (1 / ((n + k : ℕ) : ℝ) ^ 2)) ≤ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hterm : ∀ k : ℕ,
      1 / ((n + k : ℕ) : ℝ) ^ 2 ≤
        1 / ((n + k - 1 : ℕ) : ℝ) - 1 / ((n + k : ℕ) : ℝ) := by
    intro k
    set m : ℕ := n + k
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < m - 1 by dsimp [m]; omega)
    have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by dsimp [m]; omega : 1 ≤ m), Nat.cast_one]
    have hdiff : 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) = 1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ)) := by
      field_simp [hm1_pos.ne', hm_pos.ne']; rw [hm1_eq]; ring
    rw [hdiff]
    refine div_le_div_of_nonneg_left zero_le_one (mul_pos hm1_pos hm_pos) ?_
    rw [hm1_eq]; nlinarith
  let g : ℕ → ℝ := fun k ↦ 1 / ((n - 1 + k : ℕ) : ℝ)
  have htel :
      (∑ k ∈ Finset.range (K + 1), (1 / ((n + k - 1 : ℕ) : ℝ) - 1 / ((n + k : ℕ) : ℝ))) =
        1 / ((n - 1 : ℕ) : ℝ) - 1 / ((n + K : ℕ) : ℝ) := by
    have hcongr : ∀ k : ℕ,
        1 / ((n + k - 1 : ℕ) : ℝ) - 1 / ((n + k : ℕ) : ℝ) = g k - g (k + 1) := by
      intro k
      dsimp [g]
      rw [show n + k - 1 = n - 1 + k by omega, show n + k = n - 1 + (k + 1) by omega]
    simp_rw [hcongr]
    have hs := Finset.sum_range_sub' g (K + 1)
    dsimp [g] at hs
    simpa only [Nat.add_zero, show n - 1 + (K + 1) = n + K by omega] using hs
  calc (∑ k ∈ Finset.range (K + 1), (1 / ((n + k : ℕ) : ℝ) ^ 2))
      ≤ ∑ k ∈ Finset.range (K + 1), (1 / ((n + k - 1 : ℕ) : ℝ) - 1 / ((n + k : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 1 / ((n - 1 : ℕ) : ℝ) - 1 / ((n + K : ℕ) : ℝ) := htel
    _ ≤ 1 / ((n - 1 : ℕ) : ℝ) := by
        have : 0 ≤ 1 / ((n + K : ℕ) : ℝ) := by positivity
        linarith
    _ ≤ 2 / (n : ℝ) := by
        rw [div_le_div_iff₀ hn1_pos hn_pos, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith

private theorem monotoneOn_sqrt_div_log_pow_six_v14 :
    MonotoneOn (fun x : ℝ ↦ Real.sqrt x / (Real.log x) ^ 6) (Set.Ici (Real.exp 12)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.sqrt x / (Real.log x) ^ 6) (Set.Ici (Real.exp 12)) := by
    refine Real.continuous_sqrt.continuousOn.div ?_ ?_
    · exact (Real.continuousOn_log.mono fun x hx ↦ (lt_of_lt_of_le (Real.exp_pos 12) hx).ne').pow 6
    · intro x hx
      have hlog12 : (12 : ℝ) ≤ Real.log x := by
        have h := Real.log_le_log (Real.exp_pos 12) hx; rwa [Real.log_exp] at h
      exact pow_ne_zero 6 (by linarith)
  have hderiv : ∀ x > Real.exp 12,
      HasDerivAt (fun y : ℝ ↦ Real.sqrt y / (Real.log y) ^ 6)
        (((1 / (2 * Real.sqrt x)) * (Real.log x) ^ 6 -
            Real.sqrt x * (((6 : ℕ) * (Real.log x) ^ (6 - 1)) * x⁻¹)) /
          ((Real.log x) ^ 6) ^ 2) x := by
    intro x hx
    have hx_pos : 0 < x := lt_trans (Real.exp_pos 12) hx
    have hlog12 : 12 < Real.log x := by
      have h := Real.log_lt_log (Real.exp_pos 12) hx; rwa [Real.log_exp] at h
    exact (Real.hasDerivAt_sqrt hx_pos.ne').div
      ((Real.hasDerivAt_log hx_pos.ne').pow 6) (pow_pos (by linarith) 6).ne'
  apply monotoneOn_of_deriv_nonneg (convex_Ici (Real.exp 12)) hcont
  · intro x hx; rw [interior_Ici] at hx; exact (hderiv x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_trans (Real.exp_pos 12) hx
    have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hlog12 : 12 < Real.log x := by
      have h := Real.log_lt_log (Real.exp_pos 12) hx; rwa [Real.log_exp] at h
    have hlog_pos : 0 < Real.log x := by linarith
    rw [(hderiv x hx).deriv]
    have hx_sq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
    have hnum :
        (1 / (2 * Real.sqrt x)) * (Real.log x) ^ 6 -
            Real.sqrt x * (((6 : ℕ) * (Real.log x) ^ (6 - 1)) * x⁻¹) =
          ((Real.log x) ^ 5 * (Real.log x - 12)) / (2 * Real.sqrt x) := by
      push_cast; field_simp [hs_pos.ne', hx_pos.ne']; rw [hx_sq]; ring
    rw [hnum]
    exact div_nonneg (div_nonneg (mul_nonneg (pow_nonneg hlog_pos.le 5) (by linarith))
      (by positivity)) (sq_nonneg _)

private theorem exp_neg_le_256_div_pow_four_v14 {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) ≤ 256 / y ^ 4 := by
  have h1 : y / 4 ≤ Real.exp (y / 4) := by linarith [Real.add_one_le_exp (y / 4)]
  have hpow : (y / 4) ^ 4 ≤ Real.exp y := by
    calc (y / 4) ^ 4 ≤ (Real.exp (y / 4)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = Real.exp (((4 : ℕ) : ℝ) * (y / 4)) := (Real.exp_nat_mul (y / 4) 4).symm
      _ = Real.exp y := by push_cast; congr 1; ring
  have hmul : Real.exp (-y) * (y ^ 4 / 256) ≤ 1 := by
    rw [show y ^ 4 / 256 = (y / 4) ^ 4 by ring]
    calc Real.exp (-y) * (y / 4) ^ 4
        ≤ Real.exp (-y) * Real.exp y := mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp (-y + y) := (Real.exp_add (-y) y).symm
      _ = 1 := by simp
  rw [le_div_iff₀ (pow_pos hy 4)]; linarith

private theorem oscillationOne_coupling_fluctuations_v14.{u}
    (A : ∀ n : ℕ, LabeledGraph n → ℝ) (r c_shift : ℕ → ℝ)
    (htailA : ∀ {n : ℕ}, 2 ≤ n → ∀ {t : ℝ}, 0 ≤ t →
      (randomGraphMeasure n).real
          {G : LabeledGraph n |
            t ≤ |A n G - (∫ H : LabeledGraph n, A n H ∂randomGraphMeasure n)|} ≤
        2 * Real.exp (-2 * t ^ 2 / ((n - 1 : ℕ) : ℝ)))
    {Ω : Type u} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (G : ∀ m : ℕ, Ω → LabeledGraph m)
    (hMarg : ∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) :
    let meanA : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, A n H ∂randomGraphMeasure n
    let X : ∀ n : ℕ, LabeledGraph n → ℝ := fun n H ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (A n H - r n) - c_shift n
    let meanX : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X n H ∂randomGraphMeasure n
    (∀ {n : ℕ} {η : ℝ}, 2 ≤ n → 0 < η →
      ℙ.real {ω : Ω | ∃ m ≥ n,
          Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤
            |A m (G m ω) - meanA m|} ≤
        2 * (1 / η + 1 / (n : ℝ)) * (n : ℝ) ^ (-η)) ∧
    ((∀ {eps : ℝ}, 0 < eps →
        ∀ᵐ ω ∂ℙ, ∀ᶠ n : ℕ in atTop,
          |A n (G n ω) - meanA n| ≤
            (1 + eps) * Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)) ∧
          |X n (G n ω) - meanX n| ≤
            (1 + eps) * (Real.logb 2 (n : ℝ)) ^ 3 *
              Real.sqrt (Real.log (n : ℝ) / (2 * (n : ℝ)))) ∧
      (∀ᵐ ω ∂ℙ,
        Filter.limsup (fun n : ℕ ↦
          ENNReal.ofReal (|A n (G n ω) - meanA n| /
            Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)))) atTop ≤ 1)) := by
  intro meanA X meanX
  have hX_center : ∀ n : ℕ, ∀ H : LabeledGraph n,
      X n H - meanX n = (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (A n H - meanA n) := by
    intro n H
    have hmeanX : meanX n =
        (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (meanA n - r n) - c_shift n := by
      dsimp [meanX, X]
      rw [integral_sub Integrable.of_finite (integrable_const _),
        integral_const_mul, integral_sub Integrable.of_finite (integrable_const _)]
      simp [integral_const, probReal_univ, meanA]
    dsimp [X]; rw [hmeanX]; ring
  have hfluct_union : ∀ {n : ℕ} {η : ℝ}, 2 ≤ n → 0 < η →
      ℙ.real {ω : Ω | ∃ m ≥ n,
          Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤
            |A m (G m ω) - meanA m|} ≤
        2 * (1 / η + 1 / (n : ℝ)) * (n : ℝ) ^ (-η) := by
    intro n η hn hη
    let Bad : ∀ m : ℕ, Set (LabeledGraph m) := fun m ↦
      {H | Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤ |A m H - meanA m|}
    let E_pre : ℕ → Set Ω := fun k ↦ (G (n + k)) ⁻¹' (Bad (n + k))
    let maj : ℕ → ℝ := fun k ↦ 2 * ((n + k : ℕ) : ℝ) ^ (-(1 + η))
    have hterm_le : ∀ k : ℕ, ℙ.real (E_pre k) ≤ maj k := by
      intro k
      set m : ℕ := n + k
      have hm2 : 2 ≤ m := by omega
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hlog_nn : 0 ≤ Real.log (m : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
      have haem := aemeasurable_of_map_eq_randomGraphMeasure (hMarg m hm2)
      have hms : MeasurableSet (Bad m) := (Set.toFinite _).measurableSet
      have hpre_eq : ℙ.real (E_pre k) = (randomGraphMeasure m).real (Bad m) := by
        dsimp only [E_pre, m, Measure.real]
        rw [← Measure.map_apply_of_aemeasurable haem hms, hMarg m hm2]
      rw [hpre_eq]
      set t_m : ℝ := Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ))
      have hrad_nn : 0 ≤ 1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ) := by positivity
      have htm_nn : 0 ≤ t_m := Real.sqrt_nonneg _
      have htail := htailA hm2 htm_nn
      have hexp_eq : -2 * t_m ^ 2 / ((m - 1 : ℕ) : ℝ) = -(1 + η) * Real.log (m : ℝ) := by
        dsimp [t_m]; rw [Real.sq_sqrt hrad_nn]; field_simp [hm1_pos.ne']
      have hrpow_eq : Real.exp (-(1 + η) * Real.log (m : ℝ)) = (m : ℝ) ^ (-(1 + η)) := by
        rw [Real.rpow_def_of_pos hm_pos, mul_comm]
      dsimp [Bad, maj, m, meanA] at htail ⊢
      rwa [hexp_eq, hrpow_eq] at htail
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hpart_sum_le : ∀ K : ℕ,
        (∑ k ∈ Finset.range K, maj k) ≤ 2 * (1 / η + 1 / (n : ℝ)) * (n : ℝ) ^ (-η) := by
      intro K
      rcases K with _ | K
      · simp only [Finset.range_zero, Finset.sum_empty]; positivity
      · rw [Finset.sum_range_succ']
        have hk0 : maj 0 = 2 * (1 / (n : ℝ)) * (n : ℝ) ^ (-η) := by
          dsimp [maj]
          rw [show -(1 + η) = -1 + (-η) by ring, Real.rpow_add hn_pos, Real.rpow_neg_one]; ring
        have hstep : ∀ j : ℕ,
            maj (j + 1) ≤
              2 * (1 / η) * (((n + j : ℕ) : ℝ) ^ (-η) - ((n + (j + 1) : ℕ) : ℝ) ^ (-η)) := by
          intro j
          dsimp [maj]
          rw [show ((n + (j + 1) : ℕ) : ℝ) = ((n + j : ℕ) : ℝ) + 1 by push_cast; ring]
          have hx1 : (1 : ℝ) ≤ ((n + j : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + j by omega)
          rw [show -(1 + η) = -η - 1 by ring, mul_assoc]
          exact mul_le_mul_of_nonneg_left (rpow_neg_one_add_le_inv_mul_diff_v14 hx1 hη) zero_le_two
        have htel :
            (∑ j ∈ Finset.range K,
                2 * (1 / η) * (((n + j : ℕ) : ℝ) ^ (-η) - ((n + (j + 1) : ℕ) : ℝ) ^ (-η))) =
              2 * (1 / η) * ((n : ℝ) ^ (-η) - ((n + K : ℕ) : ℝ) ^ (-η)) := by
          rw [← Finset.mul_sum]; congr 1
          let g_t : ℕ → ℝ := fun j ↦ ((n + j : ℕ) : ℝ) ^ (-η)
          simpa only [g_t, Nat.add_zero] using Finset.sum_range_sub' g_t K
        have hsum_tail : (∑ j ∈ Finset.range K, maj (j + 1)) ≤ 2 * (1 / η) * (n : ℝ) ^ (-η) := by
          calc (∑ j ∈ Finset.range K, maj (j + 1))
              ≤ _ := Finset.sum_le_sum fun j _ ↦ hstep j
            _ = _ := htel
            _ ≤ 2 * (1 / η) * (n : ℝ) ^ (-η) := by
                have hpos_end : 0 ≤ ((n + K : ℕ) : ℝ) ^ (-η) :=
                  Real.rpow_nonneg (Nat.cast_nonneg _) _
                nlinarith [div_pos one_pos hη]
        rw [hk0]; linarith
    have hmaj_nn : ∀ k : ℕ, 0 ≤ maj k := fun k ↦ by
      dsimp [maj]; exact mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hsum_maj : Summable maj := summable_of_sum_range_le hmaj_nn hpart_sum_le
    have htsum_maj_le := hsum_maj.tsum_le_of_sum_range_le hpart_sum_le
    have hsum_pre : Summable (fun k : ℕ ↦ ℙ.real (E_pre k)) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hterm_le hsum_maj
    have hsub_u :
        {ω : Ω | ∃ m ≥ n,
          Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤
            |A m (G m ω) - meanA m|} ⊆ ⋃ k : ℕ, E_pre k := by
      rintro ω ⟨m, hmn, hm_bad⟩
      rw [Set.mem_iUnion]
      exact ⟨m - n, by dsimp [E_pre, Bad]; rwa [Nat.add_sub_of_le hmn]⟩
    have hmeas_u : ℙ {ω : Ω | ∃ m ≥ n,
        Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤
          |A m (G m ω) - meanA m|} ≤
        ENNReal.ofReal (∑' k : ℕ, ℙ.real (E_pre k)) := by
      calc ℙ _ ≤ ℙ (⋃ k : ℕ, E_pre k) := measure_mono hsub_u
        _ ≤ ∑' k : ℕ, ℙ (E_pre k) := measure_iUnion_le _
        _ ≤ ENNReal.ofReal (∑' k : ℕ, ℙ.real (E_pre k)) := by
            rw [ENNReal.tsum_eq_iSup_sum]
            refine iSup_le fun s ↦ ?_
            have heq : ∑ k ∈ s, ℙ (E_pre k) = ENNReal.ofReal (∑ k ∈ s, ℙ.real (E_pre k)) := by
              rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
              exact Finset.sum_congr rfl fun k _ ↦ (ENNReal.ofReal_toReal (measure_ne_top ℙ _)).symm
            rw [heq]
            exact ENNReal.ofReal_le_ofReal (hsum_pre.sum_le_tsum s (fun _ _ ↦ measureReal_nonneg))
    have hreal_u : ℙ.real {ω : Ω | ∃ m ≥ n,
        Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤
          |A m (G m ω) - meanA m|} ≤ ∑' k : ℕ, ℙ.real (E_pre k) := by
      have hnn : 0 ≤ ∑' k : ℕ, ℙ.real (E_pre k) := tsum_nonneg fun _ ↦ measureReal_nonneg
      have htr := (ENNReal.toReal_le_toReal (measure_ne_top ℙ _) ENNReal.ofReal_ne_top).mpr hmeas_u
      rwa [ENNReal.toReal_ofReal hnn] at htr
    exact hreal_u.trans ((hsum_pre.tsum_le_tsum hterm_le hsum_maj).trans htsum_maj_le)
  have hae_env : ∀ {eps : ℝ}, 0 < eps →
      ∀ᵐ ω ∂ℙ, ∀ᶠ n : ℕ in atTop,
        |A n (G n ω) - meanA n| ≤
          (1 + eps) * Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)) ∧
        |X n (G n ω) - meanX n| ≤
          (1 + eps) * (Real.logb 2 (n : ℝ)) ^ 3 *
            Real.sqrt (Real.log (n : ℝ) / (2 * (n : ℝ))) := by
    intro eps heps
    set η : ℝ := (1 + eps) ^ 2 - 1
    have hη_pos : 0 < η := by dsimp [η]; nlinarith
    have h1pη : 1 + η = (1 + eps) ^ 2 := by dsimp [η]; ring
    let E_bad : ℕ → Set Ω := fun m ↦
      {ω : Ω | (1 + eps) * Real.sqrt (1 / 2 * (m : ℝ) * Real.log (m : ℝ)) < |A m (G m ω) - meanA m|}
    let U_maj : ℕ → ℝ := fun n ↦ 2 * (1 / η + 1) * (n : ℝ) ^ (-η)
    have htail_le : ∀ᶠ n : ℕ in atTop, ℙ.real {ω : Ω | ∃ m ≥ n, ω ∈ E_bad m} ≤ U_maj n := by
      filter_upwards [eventually_ge_atTop 2] with n hn2
      have hsub : {ω : Ω | ∃ m ≥ n, ω ∈ E_bad m} ⊆
          {ω : Ω | ∃ m ≥ n,
            Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤
              |A m (G m ω) - meanA m|} := by
        rintro ω ⟨m, hmn, hbad⟩
        refine ⟨m, hmn, ?_⟩
        have hm2 : 2 ≤ m := le_trans hn2 hmn
        have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
        have hlog_nn : 0 ≤ Real.log (m : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
        have hrad_le :
            1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ) ≤
              ((1 + eps) * Real.sqrt (1 / 2 * (m : ℝ) * Real.log (m : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), h1pη]
          have hm_le := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hm1_le (by positivity : 0 ≤ 1 / 2 * (1 + eps) ^ 2)) hlog_nn
          linarith
        exact (Real.sqrt_le_iff.mpr ⟨by positivity, hrad_le⟩).trans hbad.le
      have hn_ge1 : 1 / (n : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ n by omega)) (Nat.cast_nonneg n)
      exact (measureReal_mono hsub).trans ((hfluct_union hn2 hη_pos).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hn_ge1]) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    have hmaj_zero : Tendsto U_maj atTop (nhds 0) := by
      have ht := (tendsto_rpow_neg_atTop hη_pos).comp tendsto_natCast_atTop_atTop
      have hm := ht.const_mul (2 * (1 / η + 1))
      rwa [mul_zero] at hm
    have hae_not := ae_eventually_notMem_of_tailUnion_tendsto_zero_v14 ℙ htail_le hmaj_zero
    filter_upwards [hae_not] with ω hω
    filter_upwards [hω, eventually_ge_atTop 2] with n hn_not hn2
    have hA_le : |A n (G n ω) - meanA n| ≤
        (1 + eps) * Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)) := not_lt.mp hn_not
    refine ⟨hA_le, ?_⟩
    have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn1
    have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hlb_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos one_lt_two hn1
    set sc : ℝ := (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ)
    have hsc_pos : 0 < sc := div_pos (pow_pos hlb_pos 3) hn_pos
    rw [hX_center n (G n ω), abs_mul, abs_of_pos hsc_pos]
    have hm := mul_le_mul_of_nonneg_left hA_le hsc_pos.le
    refine hm.trans_eq ?_
    dsimp [sc]
    have hsq_id :
        Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ) =
          Real.sqrt (Real.log (n : ℝ) / (2 * (n : ℝ))) := by
      have h1 :
          Real.sqrt ((1 / 2 * (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ) ^ 2) =
            Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le]
      rw [← h1]
      congr 1
      calc (1 / 2 * (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ) ^ 2
          = ((n : ℝ) * Real.log (n : ℝ)) / ((n : ℝ) * (2 * (n : ℝ))) := by ring
        _ = Real.log (n : ℝ) / (2 * (n : ℝ)) := mul_div_mul_left _ _ hn_pos.ne'
    calc (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
            ((1 + eps) * Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)))
        = (1 + eps) * (Real.logb 2 (n : ℝ)) ^ 3 *
            (Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ)) := by ring
      _ = _ := by rw [hsq_id]
  have hae_limsup :
      ∀ᵐ ω ∂ℙ,
        Filter.limsup (fun n : ℕ ↦
          ENNReal.ofReal (|A n (G n ω) - meanA n| /
            Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)))) atTop ≤ 1 := by
    have hall : ∀ᵐ ω ∂ℙ, ∀ r_idx : ℕ,
        ∀ᶠ n : ℕ in atTop,
          |A n (G n ω) - meanA n| ≤
            (1 + 1 / ((r_idx + 1 : ℕ) : ℝ)) * Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)) :=
      ae_all_iff.mpr fun r_idx ↦
        (hae_env (div_pos one_pos (by positivity : (0 : ℝ) < ((r_idx + 1 : ℕ) : ℝ)))).mono
          fun _ h ↦ h.mono fun _ hn ↦ hn.1
    filter_upwards [hall] with ω hω
    have hle_r : ∀ r_idx : ℕ,
        Filter.limsup (fun n : ℕ ↦
          ENNReal.ofReal (|A n (G n ω) - meanA n| /
            Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)))) atTop ≤
          ENNReal.ofReal (1 + 1 / ((r_idx + 1 : ℕ) : ℝ)) := by
      intro r_idx
      apply Filter.limsup_le_of_le ⟨0, fun _ _ ↦ zero_le⟩
      filter_upwards [hω r_idx, eventually_ge_atTop 2] with n hn hn2
      have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      have hden_pos : 0 < Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)) :=
        Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) (lt_trans zero_lt_one hn1)) (Real.log_pos hn1))
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hden_pos).mpr hn)
    have htend : Tendsto (fun r_idx : ℕ ↦ ENNReal.ofReal (1 + 1 / ((r_idx + 1 : ℕ) : ℝ)))
        atTop (nhds 1) := by
      have hreal : Tendsto (fun r_idx : ℕ ↦ 1 + 1 / ((r_idx + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have ht0 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
      rw [ENNReal.ofReal_one] at ht0
      exact ht0
    exact ge_of_tendsto htend (Eventually.of_forall hle_r)
  exact ⟨hfluct_union, hae_env, hae_limsup⟩

private theorem oscillationOne_marginal_excess_le_v14
    (X : ∀ m : ℕ, LabeledGraph m → ℝ) (meanX : ℕ → ℝ)
    (htailX : ∀ {m : ℕ}, 2 ≤ m → ∀ {u_thr : ℝ}, 0 ≤ u_thr →
      (randomGraphMeasure m).real {H : LabeledGraph m | u_thr ≤ |X m H - meanX m|} ≤
        2 * Real.exp (-2 * u_thr ^ 2 * (m : ℝ) / (Real.logb 2 (m : ℝ)) ^ 6))
    (hsqExpX : ∀ {m : ℕ}, 2 ≤ m → ∀ {θ : ℝ}, θ ∈ Set.Ico (0 : ℝ) (1 / 2) →
      (∫ H : LabeledGraph m,
          Real.exp (4 * θ * (m : ℝ) * (X m H - meanX m) ^ 2 / (Real.logb 2 (m : ℝ)) ^ 6)
          ∂randomGraphMeasure m) ≤ (1 - 2 * θ) ^ (-(1 / 2 : ℝ)))
    {n m : ℕ} (hn12 : Real.exp 12 ≤ (n : ℝ)) (hnm : n ≤ m) :
    let s_n : ℝ := 2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
    (∫ H : LabeledGraph m,
        max 0 (Real.exp ((X m H - meanX m) ^ 2 / s_n ^ 2) - 7 / 4)
        ∂randomGraphMeasure m) ≤
      (2 / 81 : ℝ) * (n : ℝ) / (m : ℝ) ^ 2 := by
  intro s_n
  have hexp12_gt2 : (2 : ℝ) < Real.exp 12 :=
    lt_trans (lt_trans (by norm_num) Real.exp_one_gt_d9) (Real.exp_lt_exp.mpr (by norm_num))
  have hn_gt2 : (2 : ℝ) < (n : ℝ) := lt_of_lt_of_le hexp12_gt2 hn12
  have hn2 : 2 ≤ n := by
    have hlt : 2 < n := by exact_mod_cast hn_gt2
    omega
  have hm2 : 2 ≤ m := le_trans hn2 hnm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm_cast : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hn_pos hnm_cast
  have hLn12 : (12 : ℝ) ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 12) hn12; rwa [Real.log_exp] at h
  have hLn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hLm12 : (12 : ℝ) ≤ Real.log (m : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 12) (hn12.trans hnm_cast); rwa [Real.log_exp] at h
  have hLm_pos : 0 < Real.log (m : ℝ) := by linarith
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlbn_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hLn_pos hq_pos
  have hlbm_pos : 0 < Real.logb 2 (m : ℝ) := div_pos hLm_pos hq_pos
  have hs_pos : 0 < s_n :=
    mul_pos (mul_pos two_pos (pow_pos hlbn_pos 3)) (Real.sqrt_pos.mpr (div_pos hLn_pos hn_pos))
  let φ : LabeledGraph m → ℝ := fun H ↦
    max 0 (Real.exp ((X m H - meanX m) ^ 2 / s_n ^ 2) - 7 / 4)
  set a_m : ℝ := 2 * s_n ^ 2 * (m : ℝ) / (Real.logb 2 (m : ℝ)) ^ 6
  have hs_sq : s_n ^ 2 = 4 * (Real.logb 2 (n : ℝ)) ^ 6 * (Real.log (n : ℝ) / (n : ℝ)) := by
    dsimp [s_n]; rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hLn_pos.le hn_pos.le)]; ring
  have ha_eq :
      a_m = 8 * Real.log (n : ℝ) *
        (((Real.log (n : ℝ)) ^ 6 / (n : ℝ)) * ((m : ℝ) / (Real.log (m : ℝ)) ^ 6)) := by
    dsimp [a_m]; rw [hs_sq, Real.logb, Real.logb, div_pow, div_pow]
    field_simp [hn_pos.ne', hLm_pos.ne', hq_pos.ne']; ring
  have hmono := monotoneOn_sqrt_div_log_pow_six_v14 hn12 (hn12.trans hnm_cast) hnm_cast
  have hratio :
      Real.sqrt ((m : ℝ) / (n : ℝ)) ≤
        ((Real.log (n : ℝ)) ^ 6 / (n : ℝ)) * ((m : ℝ) / (Real.log (m : ℝ)) ^ 6) := by
    have hmul := mul_le_mul_of_nonneg_left hmono
      (div_nonneg (mul_nonneg (pow_pos hLn_pos 6).le (Real.sqrt_nonneg (m : ℝ))) hn_pos.le)
    have hlhs :
        ((Real.log (n : ℝ)) ^ 6 * Real.sqrt (m : ℝ) / (n : ℝ)) *
            (Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 6) =
          Real.sqrt ((m : ℝ) / (n : ℝ)) := by
      rw [Real.sqrt_div hm_pos.le]
      have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      field_simp [hn_pos.ne', hLn_pos.ne', hsn_ne]; exact Real.sq_sqrt hn_pos.le
    have hrhs :
        ((Real.log (n : ℝ)) ^ 6 * Real.sqrt (m : ℝ) / (n : ℝ)) *
            (Real.sqrt (m : ℝ) / (Real.log (m : ℝ)) ^ 6) =
          ((Real.log (n : ℝ)) ^ 6 / (n : ℝ)) * ((m : ℝ) / (Real.log (m : ℝ)) ^ 6) := by
      field_simp [hn_pos.ne', hLm_pos.ne']; exact Real.sq_sqrt hm_pos.le
    rwa [hlhs, hrhs] at hmul
  have ha_ge : 8 * Real.log (n : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ)) ≤ a_m := by
    rw [ha_eq]; exact mul_le_mul_of_nonneg_left hratio (by positivity)
  have hsqrt_ge1 : 1 ≤ Real.sqrt ((m : ℝ) / (n : ℝ)) := by
    rw [Real.le_sqrt zero_le_one (div_nonneg hm_pos.le hn_pos.le), one_pow]
    exact (one_le_div hn_pos).mpr hnm_cast
  have ha_ge96 : 96 ≤ a_m := by
    have h1 : 8 * Real.log (n : ℝ) * 1 ≤ a_m :=
      (mul_le_mul_of_nonneg_left hsqrt_ge1 (by positivity)).trans ha_ge
    linarith
  have ha_pos : 0 < a_m := by linarith
  have hexp1 : Real.exp (-(a_m / 8)) ≤ (n : ℝ)⁻¹ := by
    have ha8_ge_Ln : Real.log (n : ℝ) ≤ a_m / 8 := by
      have h1 : 8 * Real.log (n : ℝ) * 1 ≤ a_m :=
        (mul_le_mul_of_nonneg_left hsqrt_ge1 (by positivity)).trans ha_ge
      linarith
    calc Real.exp (-(a_m / 8))
        ≤ Real.exp (-Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
      _ = (n : ℝ)⁻¹ := by rw [Real.exp_log hn_pos]
  have ha8_ge_12 : 12 * Real.sqrt ((m : ℝ) / (n : ℝ)) ≤ a_m / 8 := by
    have h1 : 12 * Real.sqrt ((m : ℝ) / (n : ℝ)) ≤
        Real.log (n : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hLn12 (Real.sqrt_nonneg _)
    linarith
  have hpow4 : 20736 * ((m : ℝ) / (n : ℝ)) ^ 2 ≤ (a_m / 8) ^ 4 := by
    have hsq_r : (Real.sqrt ((m : ℝ) / (n : ℝ))) ^ 4 = ((m : ℝ) / (n : ℝ)) ^ 2 := by
      calc (Real.sqrt ((m : ℝ) / (n : ℝ))) ^ 4
          = ((Real.sqrt ((m : ℝ) / (n : ℝ))) ^ 2) ^ 2 := by ring
        _ = ((m : ℝ) / (n : ℝ)) ^ 2 := by rw [Real.sq_sqrt (div_nonneg hm_pos.le hn_pos.le)]
    calc 20736 * ((m : ℝ) / (n : ℝ)) ^ 2
        = (12 * Real.sqrt ((m : ℝ) / (n : ℝ))) ^ 4 := by rw [mul_pow, hsq_r]; norm_num
      _ ≤ (a_m / 8) ^ 4 := pow_le_pow_left₀ (by positivity) ha8_ge_12 4
  have hexp2 : Real.exp (-(a_m / 8)) ≤ (1 / 81 : ℝ) * (n : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
    calc Real.exp (-(a_m / 8))
        ≤ 256 / (a_m / 8) ^ 4 := exp_neg_le_256_div_pow_four_v14 (by positivity)
      _ ≤ 256 / (20736 * ((m : ℝ) / (n : ℝ)) ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow4
      _ = (1 / 81 : ℝ) * (n : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
          field_simp [hn_pos.ne', hm_pos.ne']; ring
  have hdecay : 2 * Real.exp (-a_m / 4) ≤ (2 / 81 : ℝ) * (n : ℝ) / (m : ℝ) ^ 2 := by
    rw [show Real.exp (-a_m / 4) = Real.exp (-(a_m / 8)) * Real.exp (-(a_m / 8)) by
      rw [← Real.exp_add]; exact congrArg Real.exp (by ring)]
    calc 2 * (Real.exp (-(a_m / 8)) * Real.exp (-(a_m / 8)))
        ≤ 2 * ((n : ℝ)⁻¹ * ((1 / 81 : ℝ) * (n : ℝ) ^ 2 / (m : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hexp1 hexp2 (Real.exp_pos _).le (inv_nonneg.mpr hn_pos.le)) zero_le_two
      _ = (2 / 81 : ℝ) * (n : ℝ) / (m : ℝ) ^ 2 := by field_simp [hn_pos.ne', hm_pos.ne']
  let u_m : LabeledGraph m → ℝ := fun H ↦ Real.exp ((X m H - meanX m) ^ 2 / s_n ^ 2)
  have hexp_half_lt : Real.exp (1 / 2 : ℝ) < 7 / 4 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (7 / 4 : ℝ) ^ 2 := by
      rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  set u_thr : ℝ := s_n / Real.sqrt 2
  have huthr_nn : 0 ≤ u_thr := div_nonneg hs_pos.le (Real.sqrt_nonneg 2)
  have hsub_tail :
      {H : LabeledGraph m | (7 / 4 : ℝ) < u_m H} ⊆
        {H : LabeledGraph m | u_thr ≤ |X m H - meanX m|} := by
    intro H hH
    rw [Set.mem_setOf_eq] at hH ⊢
    have hhalf_lt := Real.exp_lt_exp.mp (lt_trans hexp_half_lt hH)
    have hsq_le : u_thr ^ 2 ≤ |X m H - meanX m| ^ 2 := by
      dsimp [u_thr]; rw [div_pow, Real.sq_sqrt zero_le_two, sq_abs]
      have hm := (lt_div_iff₀ (sq_pos_of_pos hs_pos)).mp hhalf_lt
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (abs_nonneg _) hsq_le
  have hprob_le :
      (randomGraphMeasure m).real {H : LabeledGraph m | (7 / 4 : ℝ) < u_m H} ≤
        2 * Real.exp (-a_m / 2) := by
    have ht := (measureReal_mono hsub_tail).trans (htailX hm2 huthr_nn)
    have hexp_eq :
        -2 * u_thr ^ 2 * (m : ℝ) / (Real.logb 2 (m : ℝ)) ^ 6 = -a_m / 2 := by
      dsimp [u_thr, a_m]; rw [div_pow, Real.sq_sqrt zero_le_two]
      field_simp [hlbm_pos.ne']
    rwa [hexp_eq] at ht
  have hint_sq_le : (∫ H : LabeledGraph m, (u_m H) ^ 2 ∂randomGraphMeasure m) ≤ 2 := by
    have hpt : ∀ H : LabeledGraph m,
        (u_m H) ^ 2 ≤
          Real.exp (4 * (3 / 8 : ℝ) * (m : ℝ) * (X m H - meanX m) ^ 2 /
            (Real.logb 2 (m : ℝ)) ^ 6) := by
      intro H
      dsimp [u_m]; rw [sq, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hrew : (X m H - meanX m) ^ 2 / s_n ^ 2 + (X m H - meanX m) ^ 2 / s_n ^ 2 =
          (4 / a_m) * ((m : ℝ) * (X m H - meanX m) ^ 2 / (Real.logb 2 (m : ℝ)) ^ 6) := by
        dsimp [a_m]; field_simp [hs_pos.ne', hm_pos.ne', hlbm_pos.ne']; ring
      rw [hrew]
      have h4a : 4 / a_m ≤ 4 * (3 / 8 : ℝ) := by rw [div_le_iff₀ ha_pos]; linarith
      calc (4 / a_m) * ((m : ℝ) * (X m H - meanX m) ^ 2 / (Real.logb 2 (m : ℝ)) ^ 6)
          ≤ (4 * (3 / 8 : ℝ)) * ((m : ℝ) * (X m H - meanX m) ^ 2 / (Real.logb 2 (m : ℝ)) ^ 6) :=
            mul_le_mul_of_nonneg_right h4a (by positivity)
        _ = _ := by ring
    have hsq38 := hsqExpX hm2
      (show (3 / 8 : ℝ) ∈ Set.Ico (0 : ℝ) (1 / 2) by constructor <;> norm_num)
    have htwo : ((1 : ℝ) - 2 * (3 / 8 : ℝ)) ^ (-(1 / 2 : ℝ)) = 2 := by
      have h1 : (1 : ℝ) - 2 * (3 / 8 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
      rw [h1, ← Real.rpow_mul two_pos.le]; norm_num
    rw [htwo] at hsq38
    exact (integral_mono Integrable.of_finite Integrable.of_finite hpt).trans hsq38
  classical
  let w : LabeledGraph m → ℝ := fun H ↦ (randomGraphMeasure m).real {H}
  let ind : LabeledGraph m → ℝ := fun H ↦ if (7 / 4 : ℝ) < u_m H then 1 else 0
  have hw_nn : ∀ H, 0 ≤ w H := fun _ ↦ measureReal_nonneg
  have hmax_le : ∀ H : LabeledGraph m,
      w H * max 0 (u_m H - 7 / 4) ≤
        (Real.sqrt (w H) * ind H) * (Real.sqrt (w H) * u_m H) :=
    fun H ↦ weight_mul_max_sub_le_sqrt_ind_v14 (hw_nn H) (by norm_num)
  have hint_lhs : (∫ H : LabeledGraph m, φ H ∂randomGraphMeasure m) =
      ∑ H : LabeledGraph m, w H * max 0 (u_m H - 7 / 4) := by
    rw [integral_fintype Integrable.of_finite]; simp_rw [smul_eq_mul, w, φ, u_m]
  have hsum_ind :
      (∑ H : LabeledGraph m, (Real.sqrt (w H) * ind H) ^ 2) =
        (randomGraphMeasure m).real {H : LabeledGraph m | (7 / 4 : ℝ) < u_m H} := by
    let E_ind : Set (LabeledGraph m) := {H' : LabeledGraph m | (7 / 4 : ℝ) < u_m H'}
    have hpt_i : ∀ H : LabeledGraph m,
        (Real.sqrt (w H) * ind H) ^ 2 =
          (E_ind.indicator (fun _ ↦ (1 : ℝ)) H) * w H := by
      intro H; rw [mul_pow, Real.sq_sqrt (hw_nn H)]; dsimp [ind]
      by_cases hgt : (7 / 4 : ℝ) < u_m H
      · have hm_in : H ∈ E_ind := hgt
        rw [if_pos hgt, Set.indicator_of_mem hm_in]; ring
      · have hm_not : H ∉ E_ind := hgt
        rw [if_neg hgt, Set.indicator_of_notMem hm_not]; ring
    simp_rw [hpt_i, mul_comm _ (w _)]
    have hi :
        (∑ H : LabeledGraph m,
            w H * (E_ind.indicator (fun _ ↦ (1 : ℝ)) H)) =
          ∫ H : LabeledGraph m,
            (E_ind.indicator (fun _ ↦ (1 : ℝ)) H)
            ∂randomGraphMeasure m := by
      rw [integral_fintype Integrable.of_finite]; simp_rw [smul_eq_mul, w]
    rw [hi, integral_indicator_const _ (Set.toFinite E_ind).measurableSet, smul_eq_mul, mul_one]
  have hsum_u2 :
      (∑ H : LabeledGraph m, (Real.sqrt (w H) * u_m H) ^ 2) =
        ∫ H : LabeledGraph m, (u_m H) ^ 2 ∂randomGraphMeasure m := by
    rw [integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun H _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_nn H), smul_eq_mul]
  have hint_nn : 0 ≤ ∫ H : LabeledGraph m, φ H ∂randomGraphMeasure m :=
    integral_nonneg fun _ ↦ le_max_left 0 _
  have hcs_sq :
      (∫ H : LabeledGraph m, φ H ∂randomGraphMeasure m) ^ 2 ≤
        (2 * Real.exp (-a_m / 4)) ^ 2 := by
    have hle1 : (∫ H : LabeledGraph m, φ H ∂randomGraphMeasure m) ≤
        ∑ H : LabeledGraph m, (Real.sqrt (w H) * ind H) * (Real.sqrt (w H) * u_m H) := by
      rw [hint_lhs]; exact Finset.sum_le_sum fun H _ ↦ hmax_le H
    have hexp_sq : (2 * Real.exp (-a_m / 2)) * 2 = (2 * Real.exp (-a_m / 4)) ^ 2 := by
      have he : Real.exp (-a_m / 2) = Real.exp (-a_m / 4) * Real.exp (-a_m / 4) := by
        rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
      rw [he]; ring
    calc (∫ H : LabeledGraph m, φ H ∂randomGraphMeasure m) ^ 2
        ≤ _ := pow_le_pow_left₀ hint_nn hle1 2
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = ((randomGraphMeasure m).real {H : LabeledGraph m | (7 / 4 : ℝ) < u_m H}) *
            (∫ H : LabeledGraph m, (u_m H) ^ 2 ∂randomGraphMeasure m) := by
          rw [hsum_ind, hsum_u2]
      _ ≤ (2 * Real.exp (-a_m / 2)) * 2 :=
          mul_le_mul hprob_le hint_sq_le (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      _ = (2 * Real.exp (-a_m / 4)) ^ 2 := hexp_sq
  exact (le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hcs_sq).trans hdecay

private theorem oscillationOne_coupling_supPsi2_v14.{u}
    (X : ∀ m : ℕ, LabeledGraph m → ℝ) (meanX : ℕ → ℝ)
    (htailX : ∀ {m : ℕ}, 2 ≤ m → ∀ {u_thr : ℝ}, 0 ≤ u_thr →
      (randomGraphMeasure m).real {H : LabeledGraph m | u_thr ≤ |X m H - meanX m|} ≤
        2 * Real.exp (-2 * u_thr ^ 2 * (m : ℝ) / (Real.logb 2 (m : ℝ)) ^ 6))
    (hsqExpX : ∀ {m : ℕ}, 2 ≤ m → ∀ {θ : ℝ}, θ ∈ Set.Ico (0 : ℝ) (1 / 2) →
      (∫ H : LabeledGraph m,
          Real.exp (4 * θ * (m : ℝ) * (X m H - meanX m) ^ 2 / (Real.logb 2 (m : ℝ)) ^ 6)
          ∂randomGraphMeasure m) ≤ (1 - 2 * θ) ^ (-(1 / 2 : ℝ)))
    {Ω : Type u} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (G : ∀ m : ℕ, Ω → LabeledGraph m)
    (hMarg : ∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m)
    (hae_env1 : ∀ᵐ ω ∂ℙ, ∀ᶠ m : ℕ in atTop,
      |X m (G m ω) - meanX m| ≤
        (1 + (1 : ℝ)) * (Real.logb 2 (m : ℝ)) ^ 3 *
          Real.sqrt (Real.log (m : ℝ) / (2 * (m : ℝ))))
    {n : ℕ} (hn12 : Real.exp 12 ≤ (n : ℝ)) :
    let SupX : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X m.1 (G m.1 ω) - meanX m.1|
    let S_supX : Set ℝ := {s : ℝ | 0 < s ∧
      Integrable (fun ω ↦ Real.exp ((SupX ω) ^ 2 / s ^ 2)) ℙ ∧
      (∫ ω : Ω, Real.exp ((SupX ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
    (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X m.1 (G m.1 ω) - meanX m.1|)) ∧
      AEStronglyMeasurable SupX ℙ ∧
      S_supX.Nonempty ∧ BddBelow S_supX ∧
      sInf S_supX ≤ 2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
  intro SupX S_supX
  have hexp12_gt2 : (2 : ℝ) < Real.exp 12 :=
    lt_trans (lt_trans (by norm_num) Real.exp_one_gt_d9) (Real.exp_lt_exp.mpr (by norm_num))
  have hn_gt2 : (2 : ℝ) < (n : ℝ) := lt_of_lt_of_le hexp12_gt2 hn12
  have hn2 : 2 ≤ n := by
    have hlt : 2 < n := by exact_mod_cast hn_gt2
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hLn12 : (12 : ℝ) ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 12) hn12; rwa [Real.log_exp] at h
  have hLn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlbn_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hLn_pos hq_pos
  set s_n : ℝ := 2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
  have hs_pos : 0 < s_n :=
    mul_pos (mul_pos two_pos (pow_pos hlbn_pos 3)) (Real.sqrt_pos.mpr (div_pos hLn_pos hn_pos))
  have hb_zero : Tendsto (fun m : ℕ ↦
      (1 + (1 : ℝ)) * (Real.logb 2 (m : ℝ)) ^ 3 *
        Real.sqrt (Real.log (m : ℝ) / (2 * (m : ℝ)))) atTop (nhds 0) := by
    have ho : (fun x : ℝ ↦ (Real.log x) ^ ((7 / 2 : ℝ))) =o[atTop]
        (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) :=
      isLittleO_log_rpow_rpow_atTop (7 / 2 : ℝ) (by norm_num)
    have ht1 := ((ho.comp_tendsto tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero).const_mul
      (Real.sqrt 2 / (Real.log 2) ^ 3)
    rw [mul_zero] at ht1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht1
      (by filter_upwards [eventually_ge_atTop 2] with m hm2
          have hL_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
          have hlb_nn : 0 ≤ Real.logb 2 (m : ℝ) := div_nonneg hL_nn hq_pos.le
          positivity)
      (by filter_upwards [eventually_ge_atTop 3] with m hm3
          have hL_gt1 : 1 < Real.log (m : ℝ) := by
            have he_lt3 : Real.exp 1 < (m : ℝ) :=
              lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))
                (show (3 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm3)
            simpa using Real.log_lt_log (Real.exp_pos 1) he_lt3
          have hL_pos : 0 < Real.log (m : ℝ) := lt_trans zero_lt_one hL_gt1
          rw [Real.logb, div_pow, Real.sqrt_div hL_pos.le, Real.sqrt_mul zero_le_two,
            Real.sqrt_eq_rpow (Real.log (m : ℝ)), Real.sqrt_eq_rpow (m : ℝ),
            ← Real.rpow_natCast (Real.log (m : ℝ)) 3]
          have hadd_p : (Real.log (m : ℝ)) ^ ((3 : ℕ) : ℝ) * (Real.log (m : ℝ)) ^ (1 / 2 : ℝ) =
              (Real.log (m : ℝ)) ^ (7 / 2 : ℝ) := by
            rw [← Real.rpow_add hL_pos]; norm_num
          have hsq2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
            have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
            field_simp [hs2_ne]; exact (Real.sq_sqrt zero_le_two).symm
          calc (1 + (1 : ℝ)) * ((Real.log (m : ℝ)) ^ ((3 : ℕ) : ℝ) / (Real.log 2) ^ 3) *
                  ((Real.log (m : ℝ)) ^ (1 / 2 : ℝ) / (Real.sqrt 2 * (m : ℝ) ^ (1 / 2 : ℝ)))
              = ((2 / Real.sqrt 2) / (Real.log 2) ^ 3) *
                  (((Real.log (m : ℝ)) ^ ((3 : ℕ) : ℝ) * (Real.log (m : ℝ)) ^ (1 / 2 : ℝ)) /
                    (m : ℝ) ^ (1 / 2 : ℝ)) := by ring
            _ = (Real.sqrt 2 / (Real.log 2) ^ 3) *
                  ((Real.log (m : ℝ)) ^ (7 / 2 : ℝ) / (m : ℝ) ^ (1 / 2 : ℝ)) := by
                  rw [hsq2, hadd_p]
            _ ≤ _ := le_rfl)
  have hdet_le1 := hb_zero.eventually (ge_mem_nhds zero_lt_one)
  have hae_bdd :
      ∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X m.1 (G m.1 ω) - meanX m.1|) := by
    filter_upwards [hae_env1] with ω hω
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hω.and hdet_le1)
    let B : ℝ := max 1 (prefixMaxSeq_v14 (fun k ↦ |X (n + k) (G (n + k) ω) - meanX (n + k)|) M₀)
    refine ⟨B, ?_⟩
    rintro _ ⟨⟨m, hmn⟩, rfl⟩
    by_cases hmM : m ≤ n + M₀
    · have hk : m - n ≤ M₀ := by omega
      have h1 := abs_le_prefixMaxSeq_v14 (fun k ↦ |X (n + k) (G (n + k) ω) - meanX (n + k)|) hk
      rw [Nat.add_sub_of_le hmn, abs_abs] at h1
      exact h1.trans (le_max_right _ _)
    · obtain ⟨hXm, hb1⟩ := hM₀ m (by omega)
      exact (hXm.trans hb1).trans (le_max_left _ _)
  let Fseq : ℕ → Ω → ℝ := fun k ω ↦ |X (n + k) (G (n + k) ω) - meanX (n + k)|
  have hF_aem : ∀ k : ℕ, AEMeasurable (Fseq k) ℙ := by
    intro k
    have hm2 : 2 ≤ n + k := by omega
    have hGm := aemeasurable_of_map_eq_randomGraphMeasure (hMarg (n + k) hm2)
    exact (measurable_of_finite
      (fun H : LabeledGraph (n + k) ↦ |X (n + k) H - meanX (n + k)|)).comp_aemeasurable hGm
  let F' : ℕ → Ω → ℝ := fun k ↦ (hF_aem k).mk (Fseq k)
  have hF'_meas : ∀ k : ℕ, Measurable (F' k) := fun k ↦ (hF_aem k).measurable_mk
  have hF'_ae_all : ∀ᵐ ω ∂ℙ, ∀ k : ℕ, F' k ω = Fseq k ω :=
    ae_all_iff.mpr fun k ↦ (hF_aem k).ae_eq_mk.symm
  let M' : ℕ → Ω → ℝ := fun K ω ↦ prefixMaxSeq_v14 (fun k ↦ F' k ω) K
  have hM'_meas : ∀ K : ℕ, Measurable (M' K) := fun K ↦ measurable_prefixMaxSeq_v14 hF'_meas K
  have hM'_tendsto_ae : ∀ᵐ ω ∂ℙ,
      SupX ω = (⨆ K : ℕ, M' K ω) ∧ Tendsto (fun K ↦ M' K ω) atTop (nhds (SupX ω)) := by
    filter_upwards [hae_bdd, hF'_ae_all] with ω hBdd hEq
    have hF'_abs : ∀ k : ℕ, |F' k ω| = Fseq k ω := fun k ↦ by
      rw [hEq k]; exact abs_of_nonneg (abs_nonneg _)
    have hM'_le_sup : ∀ K : ℕ, M' K ω ≤ SupX ω := by
      intro K
      refine prefixMaxSeq_le_of_forall_v14 _ K fun j _ ↦ ?_
      rw [hF'_abs j]
      exact le_ciSup hBdd (⟨n + j, Nat.le_add_right n j⟩ : {m : ℕ // n ≤ m})
    have hBddM' : BddAbove (Set.range fun K : ℕ ↦ M' K ω) :=
      ⟨SupX ω, by rintro _ ⟨K, rfl⟩; exact hM'_le_sup K⟩
    have hsup_eq : SupX ω = ⨆ K : ℕ, M' K ω := by
      apply le_antisymm
      · refine ciSup_le fun ⟨m, hmn⟩ ↦ ?_
        have h1 : Fseq (m - n) ω ≤ M' (m - n) ω := by
          rw [← hF'_abs (m - n)]
          exact abs_le_prefixMaxSeq_v14 (fun k ↦ F' k ω) le_rfl
        have h2 : M' (m - n) ω ≤ ⨆ K : ℕ, M' K ω := le_ciSup hBddM' (m - n)
        dsimp [Fseq] at h1; rw [Nat.add_sub_of_le hmn] at h1
        exact h1.trans h2
      · exact ciSup_le hM'_le_sup
    exact ⟨hsup_eq, hsup_eq ▸ tendsto_atTop_ciSup (fun a b hab ↦ prefixMaxSeq_mono_v14 _ hab) hBddM'⟩
  have hSup_aem : AEStronglyMeasurable SupX ℙ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun K ↦ (hM'_meas K).aestronglyMeasurable)
      (hM'_tendsto_ae.mono fun _ h ↦ h.2)
  let V' : ℕ → Ω → ℝ := fun K ω ↦ Real.exp ((M' K ω) ^ 2 / s_n ^ 2)
  have hV'_meas : ∀ K : ℕ, Measurable (V' K) := by
    intro K
    have hc : Continuous (fun x : ℝ ↦ Real.exp (x ^ 2 / s_n ^ 2)) := by fun_prop
    exact hc.measurable.comp (hM'_meas K)
  have hV'_lint_le : ∀ K : ℕ, (∫⁻ ω : Ω, ENNReal.ofReal (V' K ω) ∂ℙ) ≤ 2 := by
    intro K
    let exc : ℕ → Ω → ℝ := fun k ω ↦ max 0 (Real.exp ((Fseq k ω) ^ 2 / s_n ^ 2) - 7 / 4)
    have hexc_int : ∀ k : ℕ, Integrable (exc k) ℙ ∧
        (∫ ω : Ω, exc k ω ∂ℙ) ≤ (2 / 81 : ℝ) * (n : ℝ) / ((n + k : ℕ) : ℝ) ^ 2 := by
      intro k
      set m : ℕ := n + k
      have hm2 : 2 ≤ m := by omega
      have hGm := aemeasurable_of_map_eq_randomGraphMeasure (hMarg m hm2)
      let φ : LabeledGraph m → ℝ := fun H ↦
        max 0 (Real.exp ((X m H - meanX m) ^ 2 / s_n ^ 2) - 7 / 4)
      have hφ_int_map : Integrable φ (Measure.map (G m) ℙ) := by
        rw [hMarg m hm2]; exact Integrable.of_finite
      have hexc_eq : exc k = φ ∘ G m := by funext ω; dsimp [exc, φ, Fseq, m]; rw [sq_abs]
      rw [hexc_eq]
      refine ⟨hφ_int_map.comp_aemeasurable hGm, ?_⟩
      dsimp only [Function.comp_apply]
      rw [← integral_map hGm hφ_int_map.aestronglyMeasurable, hMarg m hm2]
      exact oscillationOne_marginal_excess_le_v14 X meanX htailX hsqExpX hn12 (Nat.le_add_right n k)
    let maj : Ω → ℝ := fun ω ↦ (7 / 4 : ℝ) + ∑ k ∈ Finset.range (K + 1), exc k ω
    have hmaj_int : Integrable maj ℙ :=
      (integrable_const (7 / 4 : ℝ)).add
        (integrable_finsetSum (Finset.range (K + 1)) fun k _ ↦ (hexc_int k).1)
    have hV'_le_maj : ∀ᵐ ω ∂ℙ, V' K ω ≤ maj ω := by
      filter_upwards [hF'_ae_all] with ω hEq
      have hb := exp_prefixMaxSeq_le_sum_excess_v14 (fun k ↦ F' k ω) hs_pos K
      have hsum_eq :
          (∑ k ∈ Finset.range (K + 1), max 0 (Real.exp (|F' k ω| ^ 2 / s_n ^ 2) - 7 / 4)) =
            ∑ k ∈ Finset.range (K + 1), exc k ω :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hEq k, sq_abs]
      dsimp [V', M', maj]; rwa [hsum_eq] at hb
    have hmaj_int_le2 : (∫ ω : Ω, maj ω ∂ℙ) ≤ 2 := by
      have hint_eq : (∫ ω : Ω, maj ω ∂ℙ) =
          (7 / 4 : ℝ) + ∑ k ∈ Finset.range (K + 1), ∫ ω : Ω, exc k ω ∂ℙ := by
        dsimp [maj]
        rw [integral_add (integrable_const _)
          (integrable_finsetSum _ fun k _ ↦ (hexc_int k).1),
          integral_finsetSum _ fun k _ ↦ (hexc_int k).1]
        simp [integral_const, probReal_univ]
      rw [hint_eq]
      have hsum_le : (∑ k ∈ Finset.range (K + 1), ∫ ω : Ω, exc k ω ∂ℙ) ≤ 4 / 81 := by
        calc (∑ k ∈ Finset.range (K + 1), ∫ ω : Ω, exc k ω ∂ℙ)
            ≤ ∑ k ∈ Finset.range (K + 1), ((2 / 81 : ℝ) * (n : ℝ) / ((n + k : ℕ) : ℝ) ^ 2) :=
              Finset.sum_le_sum fun k _ ↦ (hexc_int k).2
          _ = ((2 / 81 : ℝ) * (n : ℝ)) *
                ∑ k ∈ Finset.range (K + 1), (1 / ((n + k : ℕ) : ℝ) ^ 2) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ ((2 / 81 : ℝ) * (n : ℝ)) * (2 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_inv_sq_range_le_two_div_v14 hn2 K) (by positivity)
          _ = 4 / 81 := by field_simp [hn_pos.ne']; ring
      linarith
    have hmaj_nn : ∀ ω : Ω, 0 ≤ maj ω := fun ω ↦
      add_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _)
    calc (∫⁻ ω : Ω, ENNReal.ofReal (V' K ω) ∂ℙ)
        ≤ ∫⁻ ω : Ω, ENNReal.ofReal (maj ω) ∂ℙ :=
          lintegral_mono_ae (hV'_le_maj.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h)
      _ = ENNReal.ofReal (∫ ω : Ω, maj ω ∂ℙ) :=
          (ofReal_integral_eq_lintegral_ofReal hmaj_int (Eventually.of_forall hmaj_nn)).symm
      _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hmaj_int_le2
      _ = 2 := by norm_num
  have hmono_enn : Monotone (fun K ω ↦ ENNReal.ofReal (V' K ω)) := fun a b hab ω ↦
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (prefixMaxSeq_nonneg_v14 _ a) (prefixMaxSeq_mono_v14 _ hab) 2)
        (sq_nonneg s_n)))
  have hSup_enn_ae : ∀ᵐ ω ∂ℙ,
      ENNReal.ofReal (Real.exp ((SupX ω) ^ 2 / s_n ^ 2)) =
        ⨆ K : ℕ, ENNReal.ofReal (V' K ω) := by
    filter_upwards [hM'_tendsto_ae] with ω ⟨_, hM'_lim⟩
    have hc : Continuous (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (x ^ 2 / s_n ^ 2))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    exact tendsto_nhds_unique ((hc.tendsto (SupX ω)).comp hM'_lim)
      (tendsto_atTop_iSup fun a b hab ↦ hmono_enn hab ω)
  have hlint_sup_le2 :
      (∫⁻ ω : Ω, ENNReal.ofReal (Real.exp ((SupX ω) ^ 2 / s_n ^ 2)) ∂ℙ) ≤ 2 := by
    rw [lintegral_congr_ae hSup_enn_ae,
      lintegral_iSup (fun K ↦ (hV'_meas K).ennreal_ofReal) hmono_enn]
    exact iSup_le hV'_lint_le
  have hexp_aem : AEStronglyMeasurable (fun ω ↦ Real.exp ((SupX ω) ^ 2 / s_n ^ 2)) ℙ := by
    have hc : Continuous (fun x : ℝ ↦ Real.exp (x ^ 2 / s_n ^ 2)) := by fun_prop
    exact hc.comp_aestronglyMeasurable hSup_aem
  have hexp_int : Integrable (fun ω ↦ Real.exp ((SupX ω) ^ 2 / s_n ^ 2)) ℙ := by
    refine ⟨hexp_aem, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact lt_of_le_of_lt hlint_sup_le2 (by norm_num)
  have hint_le2 : (∫ ω : Ω, Real.exp ((SupX ω) ^ 2 / s_n ^ 2) ∂ℙ) ≤ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hexp_aem]
    simpa using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hlint_sup_le2
  have hs_mem : s_n ∈ S_supX := ⟨hs_pos, hexp_int, hint_le2⟩
  have hbdd : BddBelow S_supX := ⟨0, fun s hs ↦ hs.1.le⟩
  exact ⟨hae_bdd, hSup_aem, ⟨s_n, hs_mem⟩, hbdd, csInf_le hbdd hs_mem⟩

private theorem oscillationOne_full_concentration_v14.{u}
    (A : ∀ n : ℕ, LabeledGraph n → ℝ)
    (hOsc : ∀ n : ℕ, HasVertexDeletionOscillation (A n) (fun _ ↦ (1 : ℝ≥0)))
    (r c_shift : ℕ → ℝ) :
    let meanA : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, A n H ∂randomGraphMeasure n
    let X : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (A n G - r n) - c_shift n
    let meanX : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X n H ∂randomGraphMeasure n
    (∀ n : ℕ,
      (∫ G : LabeledGraph n, (A n G - meanA n) ^ 2 ∂randomGraphMeasure n) ≤
        ((n - 1 : ℕ) : ℝ) / 4) ∧
    (∀ n : ℕ, ∀ lam : ℝ,
      (∫ G : LabeledGraph n, Real.exp (lam * (A n G - meanA n)) ∂randomGraphMeasure n) ≤
        Real.exp (((n - 1 : ℕ) : ℝ) * lam ^ 2 / 8)) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ {t : ℝ}, 0 ≤ t →
      (randomGraphMeasure n).real {G : LabeledGraph n | t ≤ |A n G - meanA n|} ≤
        2 * Real.exp (-2 * t ^ 2 / ((n - 1 : ℕ) : ℝ))) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ lam : ℝ,
      0 ≤ Real.log (∫ G : LabeledGraph n, Real.exp (lam * X n G) ∂randomGraphMeasure n) -
          lam * meanX n ∧
        Real.log (∫ G : LabeledGraph n, Real.exp (lam * X n G) ∂randomGraphMeasure n) -
          lam * meanX n ≤
        lam ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ))) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ {u_thr : ℝ}, 0 ≤ u_thr →
      (randomGraphMeasure n).real {G : LabeledGraph n | u_thr ≤ |X n G - meanX n|} ≤
        2 * Real.exp (-2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ {θ : ℝ}, θ ∈ Set.Ico (0 : ℝ) (1 / 2) →
      (∫ G : LabeledGraph n,
          Real.exp (4 * θ * (A n G - meanA n) ^ 2 / ((n - 1 : ℕ) : ℝ))
          ∂randomGraphMeasure n) ≤ (1 - 2 * θ) ^ (-(1 / 2 : ℝ)) ∧
      (∫ G : LabeledGraph n,
          Real.exp (4 * θ * (n : ℝ) * (X n G - meanX n) ^ 2 / (Real.logb 2 (n : ℝ)) ^ 6)
          ∂randomGraphMeasure n) ≤ (1 - 2 * θ) ^ (-(1 / 2 : ℝ))) ∧
    (∀ {n : ℕ}, 2 ≤ n →
      let S_A : Set ℝ := {s : ℝ | 0 < s ∧
        (∫ G : LabeledGraph n, Real.exp ((A n G - meanA n) ^ 2 / s ^ 2)
          ∂randomGraphMeasure n) ≤ 2}
      let S_X : Set ℝ := {s : ℝ | 0 < s ∧
        (∫ G : LabeledGraph n, Real.exp ((X n G - meanX n) ^ 2 / s ^ 2)
          ∂randomGraphMeasure n) ≤ 2}
      (S_A.Nonempty ∧ BddBelow S_A ∧
        sInf S_A ≤ Real.sqrt (2 / 3 * ((n - 1 : ℕ) : ℝ))) ∧
      (S_X.Nonempty ∧ BddBelow S_X ∧
        sInf S_X ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ))) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℝ}, 1 ≤ p →
      (∫ G : LabeledGraph n, |A n G - meanA n| ^ p ∂randomGraphMeasure n) ≤
        2 * (p / (4 * Real.exp 1) * ((n - 1 : ℕ) : ℝ)) ^ (p / 2) ∧
      (∫ G : LabeledGraph n, |X n G - meanX n| ^ p ∂randomGraphMeasure n) ≤
        2 * (p * (Real.logb 2 (n : ℝ)) ^ 6 / (4 * Real.exp 1 * (n : ℝ))) ^ (p / 2)) ∧
    (∀ {Ω : Type u} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
      (G : ∀ m : ℕ, Ω → LabeledGraph m),
      (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
      (∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
        let SupX : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X m.1 (G m.1 ω) - meanX m.1|
        let S_supX : Set ℝ := {s : ℝ | 0 < s ∧
          Integrable (fun ω ↦ Real.exp ((SupX ω) ^ 2 / s ^ 2)) ℙ ∧
          (∫ ω : Ω, Real.exp ((SupX ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
        (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X m.1 (G m.1 ω) - meanX m.1|)) ∧
          AEStronglyMeasurable SupX ℙ ∧
          S_supX.Nonempty ∧ BddBelow S_supX ∧
          sInf S_supX ≤ 2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ∧
      (∀ {n : ℕ} {η : ℝ}, 2 ≤ n → 0 < η →
        ℙ.real {ω : Ω | ∃ m ≥ n,
            Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤
              |A m (G m ω) - meanA m|} ≤
          2 * (1 / η + 1 / (n : ℝ)) * (n : ℝ) ^ (-η)) ∧
      ((∀ {eps : ℝ}, 0 < eps →
          ∀ᵐ ω ∂ℙ, ∀ᶠ n : ℕ in atTop,
            |A n (G n ω) - meanA n| ≤
              (1 + eps) * Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)) ∧
            |X n (G n ω) - meanX n| ≤
              (1 + eps) * (Real.logb 2 (n : ℝ)) ^ 3 *
                Real.sqrt (Real.log (n : ℝ) / (2 * (n : ℝ)))) ∧
        (∀ᵐ ω ∂ℙ,
          Filter.limsup (fun n : ℕ ↦
            ENNReal.ofReal (|A n (G n ω) - meanA n| /
              Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)))) atTop ≤ 1))) := by
  intro meanA X meanX
  have hX_center : ∀ n : ℕ, ∀ G : LabeledGraph n,
      X n G - meanX n = (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (A n G - meanA n) := by
    intro n G
    have hmeanX : meanX n =
        (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (meanA n - r n) - c_shift n := by
      dsimp [meanX, X]
      rw [integral_sub Integrable.of_finite (integrable_const _),
        integral_const_mul, integral_sub Integrable.of_finite (integrable_const _)]
      simp [integral_const, probReal_univ, meanA]
    dsimp [X]; rw [hmeanX]; ring
  have hvarA : ∀ n : ℕ,
      (∫ G : LabeledGraph n, (A n G - meanA n) ^ 2 ∂randomGraphMeasure n) ≤
        ((n - 1 : ℕ) : ℝ) / 4 := by
    intro n
    have h := (randomGraph_variance_mgf_and_tails_of_const_vertexDeletionOscillation (hOsc n)).1
    simpa [meanA] using h
  have hmgfA : ∀ n : ℕ, ∀ lam : ℝ,
      (∫ G : LabeledGraph n, Real.exp (lam * (A n G - meanA n)) ∂randomGraphMeasure n) ≤
        Real.exp (((n - 1 : ℕ) : ℝ) * lam ^ 2 / 8) := by
    intro n lam
    have h := (randomGraph_variance_mgf_and_tails_of_const_vertexDeletionOscillation (hOsc n)).2.1 lam
    simpa [meanA] using h
  have htailA : ∀ {n : ℕ}, 2 ≤ n → ∀ {t : ℝ}, 0 ≤ t →
      (randomGraphMeasure n).real {G : LabeledGraph n | t ≤ |A n G - meanA n|} ≤
        2 * Real.exp (-2 * t ^ 2 / ((n - 1 : ℕ) : ℝ)) := by
    intro n hn t ht
    have h := ((randomGraph_variance_mgf_and_tails_of_const_vertexDeletionOscillation (hOsc n)).2.2
      hn zero_lt_one ht).2.2
    simpa [meanA] using h
  have hcgfX : ∀ {n : ℕ}, 2 ≤ n → ∀ lam : ℝ,
      0 ≤ Real.log (∫ G : LabeledGraph n, Real.exp (lam * X n G) ∂randomGraphMeasure n) -
          lam * meanX n ∧
        Real.log (∫ G : LabeledGraph n, Real.exp (lam * X n G) ∂randomGraphMeasure n) -
          lam * meanX n ≤
        lam ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ)) := by
    intro n hn lam
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    set sc : ℝ := (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ)
    have hpull :
        (∫ G : LabeledGraph n, Real.exp (lam * X n G) ∂randomGraphMeasure n) =
          Real.exp (lam * meanX n) *
            ∫ G : LabeledGraph n, Real.exp ((lam * sc) * (A n G - meanA n)) ∂randomGraphMeasure n := by
      have hcongr : ∀ G : LabeledGraph n,
          Real.exp (lam * X n G) =
            Real.exp (lam * meanX n) * Real.exp ((lam * sc) * (A n G - meanA n)) := by
        intro G
        rw [← Real.exp_add]; congr 1
        have hc := hX_center n G
        dsimp [sc] at *; linear_combination lam * hc
      simp_rw [hcongr]
      exact integral_const_mul _ _
    have hcenter_ge1 :
        1 ≤ ∫ G : LabeledGraph n, Real.exp ((lam * sc) * (A n G - meanA n)) ∂randomGraphMeasure n := by
      have hpt : ∀ G : LabeledGraph n,
          1 + (lam * sc) * (A n G - meanA n) ≤ Real.exp ((lam * sc) * (A n G - meanA n)) :=
        fun G ↦ by linarith [Real.add_one_le_exp ((lam * sc) * (A n G - meanA n))]
      have hint := integral_mono (μ := randomGraphMeasure n) Integrable.of_finite Integrable.of_finite hpt
      have hlhs :
          (∫ G : LabeledGraph n, (1 + (lam * sc) * (A n G - meanA n)) ∂randomGraphMeasure n) = 1 := by
        rw [integral_add (integrable_const _) Integrable.of_finite, integral_const_mul,
          integral_sub Integrable.of_finite (integrable_const _)]
        simp [integral_const, probReal_univ, meanA]
      linarith
    have hcenter_pos :
        0 < ∫ G : LabeledGraph n, Real.exp ((lam * sc) * (A n G - meanA n)) ∂randomGraphMeasure n :=
      lt_of_lt_of_le zero_lt_one hcenter_ge1
    have hlog_eq :
        Real.log (∫ G : LabeledGraph n, Real.exp (lam * X n G) ∂randomGraphMeasure n) -
            lam * meanX n =
          Real.log (∫ G : LabeledGraph n, Real.exp ((lam * sc) * (A n G - meanA n))
            ∂randomGraphMeasure n) := by
      rw [hpull, Real.log_mul (Real.exp_pos _).ne' hcenter_pos.ne', Real.log_exp]; ring
    rw [hlog_eq]
    refine ⟨Real.log_nonneg hcenter_ge1, ?_⟩
    have hm := (Real.log_le_log hcenter_pos (hmgfA n (lam * sc))).trans_eq (Real.log_exp _)
    have hle : ((n - 1 : ℕ) : ℝ) * (lam * sc) ^ 2 / 8 ≤
        lam ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ)) := by
      calc ((n - 1 : ℕ) : ℝ) * (lam * sc) ^ 2 / 8
          ≤ (n : ℝ) * (lam * sc) ^ 2 / 8 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn1_le (sq_nonneg _)) (by norm_num)
        _ = lam ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ)) := by
            dsimp [sc]; field_simp [hn_pos.ne']
    exact hm.trans hle
  have htailX : ∀ {n : ℕ}, 2 ≤ n → ∀ {u_thr : ℝ}, 0 ≤ u_thr →
      (randomGraphMeasure n).real {G : LabeledGraph n | u_thr ≤ |X n G - meanX n|} ≤
        2 * Real.exp (-2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) := by
    intro n hn u_thr hu
    have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn1
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hlb_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos one_lt_two hn1
    set sc : ℝ := (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ)
    have hsc_pos : 0 < sc := div_pos (pow_pos hlb_pos 3) hn_pos
    set t : ℝ := u_thr / sc
    have ht_nn : 0 ≤ t := div_nonneg hu hsc_pos.le
    have hsub : {G : LabeledGraph n | u_thr ≤ |X n G - meanX n|} ⊆
        {G : LabeledGraph n | t ≤ |A n G - meanA n|} := by
      intro G hG
      rw [Set.mem_setOf_eq] at hG ⊢
      rw [hX_center n G, abs_mul, abs_of_pos hsc_pos] at hG
      dsimp [t]; rwa [div_le_iff₀' hsc_pos]
    have hexp_le :
        Real.exp (-2 * t ^ 2 / ((n - 1 : ℕ) : ℝ)) ≤
          Real.exp (-2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) := by
      apply Real.exp_le_exp.mpr
      have hden : 2 * t ^ 2 / (n : ℝ) ≤ 2 * t ^ 2 / ((n - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hn1_pos hn1_le
      have hid : 2 * t ^ 2 / (n : ℝ) = 2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6 := by
        dsimp [t, sc]; field_simp [hn_pos.ne', hlb_pos.ne']
      rw [show -2 * t ^ 2 / ((n - 1 : ℕ) : ℝ) = -(2 * t ^ 2 / ((n - 1 : ℕ) : ℝ)) by ring,
        show -2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6 =
          -(2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) by ring]
      exact neg_le_neg (hid ▸ hden)
    exact (measureReal_mono hsub).trans ((htailA hn ht_nn).trans (mul_le_mul_of_nonneg_left hexp_le zero_le_two))
  have hsqExp : ∀ {n : ℕ}, 2 ≤ n → ∀ {θ : ℝ}, θ ∈ Set.Ico (0 : ℝ) (1 / 2) →
      (∫ G : LabeledGraph n,
          Real.exp (4 * θ * (A n G - meanA n) ^ 2 / ((n - 1 : ℕ) : ℝ))
          ∂randomGraphMeasure n) ≤ (1 - 2 * θ) ^ (-(1 / 2 : ℝ)) ∧
      (∫ G : LabeledGraph n,
          Real.exp (4 * θ * (n : ℝ) * (X n G - meanX n) ^ 2 / (Real.logb 2 (n : ℝ)) ^ 6)
          ∂randomGraphMeasure n) ≤ (1 - 2 * θ) ^ (-(1 / 2 : ℝ)) := by
    intro n hn θ hθ
    have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn1
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hlb_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos one_lt_two hn1
    set σ : ℝ := Real.sqrt ((n - 1 : ℕ) : ℝ) / 2
    have hσ_pos : 0 < σ := div_pos (Real.sqrt_pos.mpr hn1_pos) two_pos
    have hσ_sq : σ ^ 2 = ((n - 1 : ℕ) : ℝ) / 4 := by
      dsimp [σ]; rw [div_pow, Real.sq_sqrt hn1_pos.le]; ring
    have hmgf' : ∀ lam : ℝ,
        (∫ G : LabeledGraph n, Real.exp (lam * (A n G - meanA n)) ∂randomGraphMeasure n) ≤
          Real.exp (σ ^ 2 * lam ^ 2 / 2) := by
      intro lam
      refine (hmgfA n lam).trans_eq ?_
      congr 1; rw [hσ_sq]; ring
    have hA_sq : (∫ G : LabeledGraph n,
        Real.exp (4 * θ * (A n G - meanA n) ^ 2 / ((n - 1 : ℕ) : ℝ))
        ∂randomGraphMeasure n) ≤ (1 - 2 * θ) ^ (-(1 / 2 : ℝ)) := by
      have hres := fintype_sqExpMoment_le_of_subgaussian_mgf_v14 (randomGraphMeasure n) hσ_pos hmgf' hθ
      refine (le_of_eq ?_).trans hres
      refine integral_congr_ae (Eventually.of_forall fun G ↦ ?_)
      dsimp only; congr 1; rw [hσ_sq]; field_simp [hn1_pos.ne']
    refine ⟨hA_sq, ?_⟩
    refine (integral_mono Integrable.of_finite Integrable.of_finite fun G ↦ ?_).trans hA_sq
    dsimp only
    apply Real.exp_le_exp.mpr
    have hid : 4 * θ * (n : ℝ) * (X n G - meanX n) ^ 2 / (Real.logb 2 (n : ℝ)) ^ 6 =
        4 * θ * (A n G - meanA n) ^ 2 / (n : ℝ) := by
      rw [hX_center n G]; field_simp [hn_pos.ne', hlb_pos.ne']
    rw [hid]
    exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hθ.1) (sq_nonneg _))
      hn1_pos hn1_le
  have hpsi2 : ∀ {n : ℕ}, 2 ≤ n →
      let S_A : Set ℝ := {s : ℝ | 0 < s ∧
        (∫ G : LabeledGraph n, Real.exp ((A n G - meanA n) ^ 2 / s ^ 2)
          ∂randomGraphMeasure n) ≤ 2}
      let S_X : Set ℝ := {s : ℝ | 0 < s ∧
        (∫ G : LabeledGraph n, Real.exp ((X n G - meanX n) ^ 2 / s ^ 2)
          ∂randomGraphMeasure n) ≤ 2}
      (S_A.Nonempty ∧ BddBelow S_A ∧
        sInf S_A ≤ Real.sqrt (2 / 3 * ((n - 1 : ℕ) : ℝ))) ∧
      (S_X.Nonempty ∧ BddBelow S_X ∧
        sInf S_X ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) := by
    intro n hn S_A S_X
    have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn1
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hlb_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos one_lt_two hn1
    obtain ⟨hsqA, hsqX⟩ := hsqExp hn
      (show (3 / 8 : ℝ) ∈ Set.Ico (0 : ℝ) (1 / 2) by constructor <;> norm_num)
    have htwo : ((1 : ℝ) - 2 * (3 / 8 : ℝ)) ^ (-(1 / 2 : ℝ)) = 2 := by
      have h1 : (1 : ℝ) - 2 * (3 / 8 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
      rw [h1, ← Real.rpow_mul two_pos.le]; norm_num
    rw [htwo] at hsqA hsqX
    set sA : ℝ := Real.sqrt (2 / 3 * ((n - 1 : ℕ) : ℝ))
    have hsA_pos : 0 < sA := Real.sqrt_pos.mpr (by positivity)
    have hsA_sq : sA ^ 2 = 2 / 3 * ((n - 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    have hsA_mem : sA ∈ S_A := by
      refine ⟨hsA_pos, (le_of_eq ?_).trans hsqA⟩
      refine integral_congr_ae (Eventually.of_forall fun G ↦ ?_)
      dsimp only; congr 1; rw [hsA_sq]; field_simp [hn1_pos.ne']; ring
    set sX : ℝ := Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)
    have hsX_pos : 0 < sX :=
      div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (pow_pos hlb_pos 3))
        (Real.sqrt_pos.mpr hn_pos)
    have hsX_sq : sX ^ 2 = (2 / 3 : ℝ) * (Real.logb 2 (n : ℝ)) ^ 6 / (n : ℝ) := by
      dsimp [sX]
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3), Real.sq_sqrt hn_pos.le]
      ring
    have hsX_mem : sX ∈ S_X := by
      refine ⟨hsX_pos, (le_of_eq ?_).trans hsqX⟩
      refine integral_congr_ae (Eventually.of_forall fun G ↦ ?_)
      dsimp only; congr 1; rw [hsX_sq]; field_simp [hn_pos.ne', hlb_pos.ne']; ring
    have hbA : BddBelow S_A := ⟨0, fun s hs ↦ hs.1.le⟩
    have hbX : BddBelow S_X := ⟨0, fun s hs ↦ hs.1.le⟩
    exact ⟨⟨⟨sA, hsA_mem⟩, hbA, csInf_le hbA hsA_mem⟩,
      ⟨⟨sX, hsX_mem⟩, hbX, csInf_le hbX hsX_mem⟩⟩
  have hlp : ∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℝ}, 1 ≤ p →
      (∫ G : LabeledGraph n, |A n G - meanA n| ^ p ∂randomGraphMeasure n) ≤
        2 * (p / (4 * Real.exp 1) * ((n - 1 : ℕ) : ℝ)) ^ (p / 2) ∧
      (∫ G : LabeledGraph n, |X n G - meanX n| ^ p ∂randomGraphMeasure n) ≤
        2 * (p * (Real.logb 2 (n : ℝ)) ^ 6 / (4 * Real.exp 1 * (n : ℝ))) ^ (p / 2) := by
    intro n hn p hp
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
    have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn1
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hlb_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos one_lt_two hn1
    set σ2 : ℝ := ((n - 1 : ℕ) : ℝ) / 4
    have hσ2_pos : 0 < σ2 := by dsimp [σ2]; positivity
    set lam : ℝ := Real.sqrt (p / σ2)
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hp_pos hσ2_pos)
    set c_p : ℝ := (p / (Real.exp 1 * lam)) ^ p
    have hcp_pos : 0 < c_p := Real.rpow_pos_of_pos (by positivity) p
    have hpt : ∀ G : LabeledGraph n,
        |A n G - meanA n| ^ p ≤
          c_p * (Real.exp (lam * (A n G - meanA n)) + Real.exp ((-lam) * (A n G - meanA n))) := by
      intro G
      have h1 := rpow_le_mul_exp_of_pos (abs_nonneg (A n G - meanA n)) hp_pos hlam_pos
      have hexp_abs : Real.exp (lam * |A n G - meanA n|) ≤
          Real.exp (lam * (A n G - meanA n)) + Real.exp ((-lam) * (A n G - meanA n)) := by
        rcases le_or_gt 0 (A n G - meanA n) with hnn | hneg
        · rw [abs_of_nonneg hnn]; linarith [Real.exp_pos ((-lam) * (A n G - meanA n))]
        · rw [abs_of_neg hneg, show lam * -(A n G - meanA n) = (-lam) * (A n G - meanA n) by ring]
          linarith [Real.exp_pos (lam * (A n G - meanA n))]
      exact h1.trans (mul_le_mul_of_nonneg_left hexp_abs hcp_pos.le)
    have hint := integral_mono (μ := randomGraphMeasure n) Integrable.of_finite Integrable.of_finite hpt
    rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite] at hint
    have hm1 := hmgfA n lam
    have hm2 := hmgfA n (-lam)
    rw [show (-lam) ^ 2 = lam ^ 2 by ring] at hm2
    have hexp_val : ((n - 1 : ℕ) : ℝ) * lam ^ 2 / 8 = p / 2 := by
      dsimp [lam, σ2]; rw [Real.sq_sqrt (div_nonneg hp_pos.le hσ2_pos.le)]
      field_simp [hn1_pos.ne']; ring
    rw [hexp_val] at hm1 hm2
    have hprod_eq :
        c_p * (2 * Real.exp (p / 2)) =
          2 * (p / (4 * Real.exp 1) * ((n - 1 : ℕ) : ℝ)) ^ (p / 2) := by
      have hlam_sq : lam ^ 2 = p / σ2 := Real.sq_sqrt (div_nonneg hp_pos.le hσ2_pos.le)
      have hc_rw : p / (Real.exp 1 * lam) =
          Real.sqrt (p / ((Real.exp 1) ^ 2) * σ2) := by
        have hlhs_pos : 0 < p / (Real.exp 1 * lam) := by positivity
        rw [← Real.sqrt_sq hlhs_pos.le]; congr 1
        rw [div_pow, mul_pow, hlam_sq]
        field_simp [hp_pos.ne', hσ2_pos.ne', (Real.exp_pos 1).ne']
      dsimp [c_p]
      rw [hc_rw, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      have hexp_p2 : Real.exp (p / 2) = (Real.exp 1) ^ (p / 2) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
      rw [show (1 / 2 : ℝ) * p = p / 2 by ring, hexp_p2]
      have hmul_rpow := (Real.mul_rpow (x := p / (Real.exp 1) ^ 2 * σ2) (y := Real.exp 1)
        (by positivity) (Real.exp_pos 1).le (z := p / 2)).symm
      have hbase_eq : p / (Real.exp 1) ^ 2 * σ2 * Real.exp 1 =
          p / (4 * Real.exp 1) * ((n - 1 : ℕ) : ℝ) := by
        dsimp [σ2]; field_simp [(Real.exp_pos 1).ne']
      rw [hbase_eq] at hmul_rpow
      calc (p / (Real.exp 1) ^ 2 * σ2) ^ (p / 2) * (2 * (Real.exp 1) ^ (p / 2))
          = 2 * ((p / (Real.exp 1) ^ 2 * σ2) ^ (p / 2) * (Real.exp 1) ^ (p / 2)) := by ring
        _ = 2 * (p / (4 * Real.exp 1) * ((n - 1 : ℕ) : ℝ)) ^ (p / 2) := by rw [hmul_rpow]
    have hA_lp : (∫ G : LabeledGraph n, |A n G - meanA n| ^ p ∂randomGraphMeasure n) ≤
        2 * (p / (4 * Real.exp 1) * ((n - 1 : ℕ) : ℝ)) ^ (p / 2) := by
      have hsum_le :
          (∫ a, Real.exp (lam * (A n a - meanA n)) ∂randomGraphMeasure n) +
            (∫ a, Real.exp (-lam * (A n a - meanA n)) ∂randomGraphMeasure n) ≤
          2 * Real.exp (p / 2) := by linarith
      exact hint.trans ((mul_le_mul_of_nonneg_left hsum_le hcp_pos.le).trans_eq hprod_eq)
    refine ⟨hA_lp, ?_⟩
    set sc : ℝ := (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ)
    have hsc_nn : 0 ≤ sc := div_nonneg (pow_nonneg hlb_pos.le 3) hn_pos.le
    have hrewX :
        (∫ G : LabeledGraph n, |X n G - meanX n| ^ p ∂randomGraphMeasure n) =
          sc ^ p * ∫ G : LabeledGraph n, |A n G - meanA n| ^ p ∂randomGraphMeasure n := by
      have hcongr : ∀ G : LabeledGraph n,
          |X n G - meanX n| ^ p = sc ^ p * |A n G - meanA n| ^ p := by
        intro G
        rw [hX_center n G, abs_mul, abs_of_nonneg hsc_nn, Real.mul_rpow hsc_nn (abs_nonneg _)]
      simp_rw [hcongr]
      exact integral_const_mul _ _
    rw [hrewX]
    have hm_sc := mul_le_mul_of_nonneg_left hA_lp (Real.rpow_nonneg hsc_nn p)
    refine hm_sc.trans ?_
    have hsc_sq : sc ^ p = (sc ^ 2) ^ (p / 2) := by
      rw [← Real.rpow_natCast sc 2, ← Real.rpow_mul hsc_nn]
      congr 1; push_cast; ring
    rw [hsc_sq]
    calc (sc ^ 2) ^ (p / 2) * (2 * (p / (4 * Real.exp 1) * ((n - 1 : ℕ) : ℝ)) ^ (p / 2))
        = 2 * ((sc ^ 2) ^ (p / 2) * (p / (4 * Real.exp 1) * ((n - 1 : ℕ) : ℝ)) ^ (p / 2)) := by ring
      _ = 2 * (sc ^ 2 * (p / (4 * Real.exp 1) * ((n - 1 : ℕ) : ℝ))) ^ (p / 2) := by
          rw [← Real.mul_rpow (sq_nonneg sc) (by positivity)]
      _ ≤ 2 * (sc ^ 2 * (p / (4 * Real.exp 1) * (n : ℝ))) ^ (p / 2) := by
          apply mul_le_mul_of_nonneg_left _ zero_le_two
          exact Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hn1_le (by positivity)) (sq_nonneg sc)) (by positivity)
      _ = 2 * (p * (Real.logb 2 (n : ℝ)) ^ 6 / (4 * Real.exp 1 * (n : ℝ))) ^ (p / 2) := by
          congr 2; dsimp [sc]; field_simp [hn_pos.ne']
  refine ⟨hvarA, hmgfA, htailA, hcgfX, htailX, hsqExp, hpsi2, hlp, ?_⟩
  intro Ω _ ℙ _ G hMarg
  obtain ⟨hfluct_union, hae_env, hae_limsup⟩ :=
    oscillationOne_coupling_fluctuations_v14 A r c_shift htailA ℙ G hMarg
  have hae_env1 : ∀ᵐ ω ∂ℙ, ∀ᶠ m : ℕ in atTop,
      |X m (G m ω) - meanX m| ≤
        (1 + (1 : ℝ)) * (Real.logb 2 (m : ℝ)) ^ 3 *
          Real.sqrt (Real.log (m : ℝ) / (2 * (m : ℝ))) :=
    (hae_env zero_lt_one).mono fun _ h ↦ h.mono fun _ hm ↦ hm.2
  refine ⟨fun {_} hn12 ↦ oscillationOne_coupling_supPsi2_v14 X meanX htailX
    (fun {_} hm2 {_} hθ ↦ (hsqExp hm2 hθ).2) ℙ G hMarg hae_env1 hn12,
    hfluct_union, hae_env, hae_limsup⟩

/-- **Corollary 8.1 (`c = 1`) & Theorem 9.1(ii) oscillation-`1` concentration, central moments,
running-supremum `ψ₂`, and `√(1/2 n log n)` fluctuations (`main.tex` lines 1101–1128, 1227–1233):**
proves with **zero** hypotheses for both `χ(G_n)` and `ζ(G_n)` (and for any deterministic shifts
`r, c_shift : ℕ → ℝ` defining `X_n(G) := ((log₂ n)³ / n) (A_n(G) - r_n) - c_shift_n`):
- `Var(A_n) ≤ (n - 1) / 4` and `E[exp(λ(A_n - E[A_n]))] ≤ exp((n - 1) λ² / 8)`;
- `P(|A_n - E[A_n]| ≥ t) ≤ 2 exp(-2 t² / (n - 1))` (`n ≥ 2`, `t ≥ 0`);
- `0 ≤ log E[exp(λ X_n)] - λ E[X_n] ≤ λ² (log₂ n)⁶ / (8 n)` and
  `P(|X_n - E[X_n]| ≥ u) ≤ 2 exp(-2 u² n / (log₂ n)⁶)` (`n ≥ 2`, `u ≥ 0`);
- `E[exp(4θ (A_n - E[A_n])² / (n - 1))] ≤ (1 - 2θ)^(-1/2)` and
  `E[exp(4θ n (X_n - E[X_n])² / (log₂ n)⁶)] ≤ (1 - 2θ)^(-1/2)` (`n ≥ 2`, `θ ∈ [0, 1/2)`);
- `‖A_n - E[A_n]‖_{ψ₂} ≤ √(2/3 · (n - 1))` and `‖X_n - E[X_n]‖_{ψ₂} ≤ √(2/3) (log₂ n)³ / √n`;
- `E[|A_n - E[A_n]|^p] ≤ 2 (p / (4 e) · (n - 1))^(p / 2)` and
  `E[|X_n - E[X_n]|^p] ≤ 2 (p (log₂ n)⁶ / (4 e n))^(p / 2)` (`1 ≤ p < ∞`);
- under every coupling of `(G_m)_{m ≥ 2}` with marginals `G(m, 1/2)`:
  `‖sup_{m ≥ n} |X_m - E[X_m]|‖_{ψ₂} ≤ 2 (log₂ n)³ √((log n) / n)` (`n ≥ exp 12`),
  `ℙ(∃ m ≥ n : |A_m - E[A_m]| ≥ √(1/2 (1 + η)(m - 1) log m)) ≤ 2 (1/η + 1/n) n^(-η)`,
  and almost surely `limsup |A_n - E[A_n]| / √(1/2 n log n) ≤ 1`. -/
theorem cor81_oscillationOne_subgaussian_and_fluctuations.{u} :
    ∀ (r c_shift : ℕ → ℝ),
      (let A : ∀ n : ℕ, LabeledGraph n → ℝ := fun _ G ↦ (chromaticNumberNat G : ℝ)
       let meanA : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, A n H ∂randomGraphMeasure n
       let X : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
         (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (A n G - r n) - c_shift n
       let meanX : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X n H ∂randomGraphMeasure n
       (∀ n : ℕ,
         (∫ G : LabeledGraph n, (A n G - meanA n) ^ 2 ∂randomGraphMeasure n) ≤
           ((n - 1 : ℕ) : ℝ) / 4) ∧
       (∀ n : ℕ, ∀ lam : ℝ,
         (∫ G : LabeledGraph n, Real.exp (lam * (A n G - meanA n)) ∂randomGraphMeasure n) ≤
           Real.exp (((n - 1 : ℕ) : ℝ) * lam ^ 2 / 8)) ∧
       (∀ {n : ℕ}, 2 ≤ n → ∀ {t : ℝ}, 0 ≤ t →
         (randomGraphMeasure n).real {G : LabeledGraph n | t ≤ |A n G - meanA n|} ≤
           2 * Real.exp (-2 * t ^ 2 / ((n - 1 : ℕ) : ℝ))) ∧
       (∀ {n : ℕ}, 2 ≤ n → ∀ lam : ℝ,
         0 ≤ Real.log (∫ G : LabeledGraph n, Real.exp (lam * X n G) ∂randomGraphMeasure n) -
             lam * meanX n ∧
           Real.log (∫ G : LabeledGraph n, Real.exp (lam * X n G) ∂randomGraphMeasure n) -
             lam * meanX n ≤
           lam ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ))) ∧
       (∀ {n : ℕ}, 2 ≤ n → ∀ {u_thr : ℝ}, 0 ≤ u_thr →
         (randomGraphMeasure n).real {G : LabeledGraph n | u_thr ≤ |X n G - meanX n|} ≤
           2 * Real.exp (-2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
       (∀ {n : ℕ}, 2 ≤ n → ∀ {θ : ℝ}, θ ∈ Set.Ico (0 : ℝ) (1 / 2) →
         (∫ G : LabeledGraph n,
             Real.exp (4 * θ * (A n G - meanA n) ^ 2 / ((n - 1 : ℕ) : ℝ))
             ∂randomGraphMeasure n) ≤ (1 - 2 * θ) ^ (-(1 / 2 : ℝ)) ∧
         (∫ G : LabeledGraph n,
             Real.exp (4 * θ * (n : ℝ) * (X n G - meanX n) ^ 2 / (Real.logb 2 (n : ℝ)) ^ 6)
             ∂randomGraphMeasure n) ≤ (1 - 2 * θ) ^ (-(1 / 2 : ℝ))) ∧
       (∀ {n : ℕ}, 2 ≤ n →
         let S_A : Set ℝ := {s : ℝ | 0 < s ∧
           (∫ G : LabeledGraph n, Real.exp ((A n G - meanA n) ^ 2 / s ^ 2)
             ∂randomGraphMeasure n) ≤ 2}
         let S_X : Set ℝ := {s : ℝ | 0 < s ∧
           (∫ G : LabeledGraph n, Real.exp ((X n G - meanX n) ^ 2 / s ^ 2)
             ∂randomGraphMeasure n) ≤ 2}
         (S_A.Nonempty ∧ BddBelow S_A ∧
           sInf S_A ≤ Real.sqrt (2 / 3 * ((n - 1 : ℕ) : ℝ))) ∧
         (S_X.Nonempty ∧ BddBelow S_X ∧
           sInf S_X ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ))) ∧
       (∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℝ}, 1 ≤ p →
         (∫ G : LabeledGraph n, |A n G - meanA n| ^ p ∂randomGraphMeasure n) ≤
           2 * (p / (4 * Real.exp 1) * ((n - 1 : ℕ) : ℝ)) ^ (p / 2) ∧
         (∫ G : LabeledGraph n, |X n G - meanX n| ^ p ∂randomGraphMeasure n) ≤
           2 * (p * (Real.logb 2 (n : ℝ)) ^ 6 / (4 * Real.exp 1 * (n : ℝ))) ^ (p / 2)) ∧
       (∀ {Ω : Type u} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
         (G : ∀ m : ℕ, Ω → LabeledGraph m),
         (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
         (∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
           let SupX : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X m.1 (G m.1 ω) - meanX m.1|
           let S_supX : Set ℝ := {s : ℝ | 0 < s ∧
             Integrable (fun ω ↦ Real.exp ((SupX ω) ^ 2 / s ^ 2)) ℙ ∧
             (∫ ω : Ω, Real.exp ((SupX ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
           (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X m.1 (G m.1 ω) - meanX m.1|)) ∧
             AEStronglyMeasurable SupX ℙ ∧
             S_supX.Nonempty ∧ BddBelow S_supX ∧
             sInf S_supX ≤ 2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ∧
         (∀ {n : ℕ} {η : ℝ}, 2 ≤ n → 0 < η →
           ℙ.real {ω : Ω | ∃ m ≥ n,
               Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤
                 |A m (G m ω) - meanA m|} ≤
             2 * (1 / η + 1 / (n : ℝ)) * (n : ℝ) ^ (-η)) ∧
         ((∀ {eps : ℝ}, 0 < eps →
             ∀ᵐ ω ∂ℙ, ∀ᶠ n : ℕ in atTop,
               |A n (G n ω) - meanA n| ≤
                 (1 + eps) * Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)) ∧
               |X n (G n ω) - meanX n| ≤
                 (1 + eps) * (Real.logb 2 (n : ℝ)) ^ 3 *
                   Real.sqrt (Real.log (n : ℝ) / (2 * (n : ℝ)))) ∧
           (∀ᵐ ω ∂ℙ,
             Filter.limsup (fun n : ℕ ↦
               ENNReal.ofReal (|A n (G n ω) - meanA n| /
                 Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)))) atTop ≤ 1)))) ∧
      (let A : ∀ n : ℕ, LabeledGraph n → ℝ := fun _ G ↦ (cochromaticNumber G : ℝ)
       let meanA : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, A n H ∂randomGraphMeasure n
       let X : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
         (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (A n G - r n) - c_shift n
       let meanX : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X n H ∂randomGraphMeasure n
       (∀ n : ℕ,
         (∫ G : LabeledGraph n, (A n G - meanA n) ^ 2 ∂randomGraphMeasure n) ≤
           ((n - 1 : ℕ) : ℝ) / 4) ∧
       (∀ n : ℕ, ∀ lam : ℝ,
         (∫ G : LabeledGraph n, Real.exp (lam * (A n G - meanA n)) ∂randomGraphMeasure n) ≤
           Real.exp (((n - 1 : ℕ) : ℝ) * lam ^ 2 / 8)) ∧
       (∀ {n : ℕ}, 2 ≤ n → ∀ {t : ℝ}, 0 ≤ t →
         (randomGraphMeasure n).real {G : LabeledGraph n | t ≤ |A n G - meanA n|} ≤
           2 * Real.exp (-2 * t ^ 2 / ((n - 1 : ℕ) : ℝ))) ∧
       (∀ {n : ℕ}, 2 ≤ n → ∀ lam : ℝ,
         0 ≤ Real.log (∫ G : LabeledGraph n, Real.exp (lam * X n G) ∂randomGraphMeasure n) -
             lam * meanX n ∧
           Real.log (∫ G : LabeledGraph n, Real.exp (lam * X n G) ∂randomGraphMeasure n) -
             lam * meanX n ≤
           lam ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ))) ∧
       (∀ {n : ℕ}, 2 ≤ n → ∀ {u_thr : ℝ}, 0 ≤ u_thr →
         (randomGraphMeasure n).real {G : LabeledGraph n | u_thr ≤ |X n G - meanX n|} ≤
           2 * Real.exp (-2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
       (∀ {n : ℕ}, 2 ≤ n → ∀ {θ : ℝ}, θ ∈ Set.Ico (0 : ℝ) (1 / 2) →
         (∫ G : LabeledGraph n,
             Real.exp (4 * θ * (A n G - meanA n) ^ 2 / ((n - 1 : ℕ) : ℝ))
             ∂randomGraphMeasure n) ≤ (1 - 2 * θ) ^ (-(1 / 2 : ℝ)) ∧
         (∫ G : LabeledGraph n,
             Real.exp (4 * θ * (n : ℝ) * (X n G - meanX n) ^ 2 / (Real.logb 2 (n : ℝ)) ^ 6)
             ∂randomGraphMeasure n) ≤ (1 - 2 * θ) ^ (-(1 / 2 : ℝ))) ∧
       (∀ {n : ℕ}, 2 ≤ n →
         let S_A : Set ℝ := {s : ℝ | 0 < s ∧
           (∫ G : LabeledGraph n, Real.exp ((A n G - meanA n) ^ 2 / s ^ 2)
             ∂randomGraphMeasure n) ≤ 2}
         let S_X : Set ℝ := {s : ℝ | 0 < s ∧
           (∫ G : LabeledGraph n, Real.exp ((X n G - meanX n) ^ 2 / s ^ 2)
             ∂randomGraphMeasure n) ≤ 2}
         (S_A.Nonempty ∧ BddBelow S_A ∧
           sInf S_A ≤ Real.sqrt (2 / 3 * ((n - 1 : ℕ) : ℝ))) ∧
         (S_X.Nonempty ∧ BddBelow S_X ∧
           sInf S_X ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ))) ∧
       (∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℝ}, 1 ≤ p →
         (∫ G : LabeledGraph n, |A n G - meanA n| ^ p ∂randomGraphMeasure n) ≤
           2 * (p / (4 * Real.exp 1) * ((n - 1 : ℕ) : ℝ)) ^ (p / 2) ∧
         (∫ G : LabeledGraph n, |X n G - meanX n| ^ p ∂randomGraphMeasure n) ≤
           2 * (p * (Real.logb 2 (n : ℝ)) ^ 6 / (4 * Real.exp 1 * (n : ℝ))) ^ (p / 2)) ∧
       (∀ {Ω : Type u} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
         (G : ∀ m : ℕ, Ω → LabeledGraph m),
         (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
         (∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
           let SupX : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X m.1 (G m.1 ω) - meanX m.1|
           let S_supX : Set ℝ := {s : ℝ | 0 < s ∧
             Integrable (fun ω ↦ Real.exp ((SupX ω) ^ 2 / s ^ 2)) ℙ ∧
             (∫ ω : Ω, Real.exp ((SupX ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
           (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X m.1 (G m.1 ω) - meanX m.1|)) ∧
             AEStronglyMeasurable SupX ℙ ∧
             S_supX.Nonempty ∧ BddBelow S_supX ∧
             sInf S_supX ≤ 2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ∧
         (∀ {n : ℕ} {η : ℝ}, 2 ≤ n → 0 < η →
           ℙ.real {ω : Ω | ∃ m ≥ n,
               Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤
                 |A m (G m ω) - meanA m|} ≤
             2 * (1 / η + 1 / (n : ℝ)) * (n : ℝ) ^ (-η)) ∧
         ((∀ {eps : ℝ}, 0 < eps →
             ∀ᵐ ω ∂ℙ, ∀ᶠ n : ℕ in atTop,
               |A n (G n ω) - meanA n| ≤
                 (1 + eps) * Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)) ∧
               |X n (G n ω) - meanX n| ≤
                 (1 + eps) * (Real.logb 2 (n : ℝ)) ^ 3 *
                   Real.sqrt (Real.log (n : ℝ) / (2 * (n : ℝ)))) ∧
           (∀ᵐ ω ∂ℙ,
             Filter.limsup (fun n : ℕ ↦
               ENNReal.ofReal (|A n (G n ω) - meanA n| /
                 Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)))) atTop ≤ 1)))) :=
  fun r c_shift ↦
    ⟨oscillationOne_full_concentration_v14.{u} (fun _ G ↦ (chromaticNumberNat G : ℝ))
        chromaticNumberNat_hasVertexDeletionOscillation r c_shift,
     oscillationOne_full_concentration_v14.{u} (fun _ G ↦ (cochromaticNumber G : ℝ))
        cochromaticNumber_hasVertexDeletionOscillation r c_shift⟩

/-!
## 2. Moving-Corridor Scale Monotonicity and Unconditional `v14` `Phase Refinement`
-/

/-- **Section 9 moving-corridor sub-Gaussian exponent monotonicity (`main.tex` lines 1195–1198):**
1. `x ↦ x (log log x)² / (log x)⁸` is strictly increasing on `[e⁸, ∞)`;
2. `x ↦ √x (log log x)² / (log x)⁸` is strictly increasing on `[e¹⁶, ∞)`. -/
theorem strictMonoOn_movingCorridorRate :
    StrictMonoOn (fun x : ℝ ↦ x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 8)
        (Set.Ici (Real.exp 8)) ∧
      StrictMonoOn (fun x : ℝ ↦ Real.sqrt x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 8)
        (Set.Ici (Real.exp 16)) := by
  have hexp8_gt1 : (1 : ℝ) < Real.exp 8 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hexp16_gt1 : (1 : ℝ) < Real.exp 16 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hlog_ge8 : ∀ {x : ℝ}, Real.exp 8 ≤ x → (8 : ℝ) ≤ Real.log x := fun hx ↦ by
    have h := Real.log_le_log (Real.exp_pos 8) hx; rwa [Real.log_exp] at h
  have hlog_ge16 : ∀ {x : ℝ}, Real.exp 16 ≤ x → (16 : ℝ) ≤ Real.log x := fun hx ↦ by
    have h := Real.log_le_log (Real.exp_pos 16) hx; rwa [Real.log_exp] at h
  have hcont1 : ContinuousOn (fun x : ℝ ↦ x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 8)
      (Set.Ici (Real.exp 8)) := by
    have hc_log : ContinuousOn Real.log (Set.Ici (Real.exp 8)) :=
      Real.continuousOn_log.mono fun x hx ↦ (lt_trans zero_lt_one (lt_of_lt_of_le hexp8_gt1 hx)).ne'
    have hc_ll : ContinuousOn (fun x : ℝ ↦ Real.log (Real.log x)) (Set.Ici (Real.exp 8)) :=
      Real.continuousOn_log.comp hc_log fun x hx ↦ ne_of_gt (by linarith [hlog_ge8 hx])
    exact (continuousOn_id.mul (hc_ll.pow 2)).div (hc_log.pow 8) fun x hx ↦
      pow_ne_zero 8 (ne_of_gt (by linarith [hlog_ge8 hx]))
  have hcont2 : ContinuousOn
      (fun x : ℝ ↦ Real.sqrt x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 8)
      (Set.Ici (Real.exp 16)) := by
    have hc_log : ContinuousOn Real.log (Set.Ici (Real.exp 16)) :=
      Real.continuousOn_log.mono fun x hx ↦ (lt_trans zero_lt_one (lt_of_lt_of_le hexp16_gt1 hx)).ne'
    have hc_ll : ContinuousOn (fun x : ℝ ↦ Real.log (Real.log x)) (Set.Ici (Real.exp 16)) :=
      Real.continuousOn_log.comp hc_log fun x hx ↦ ne_of_gt (by linarith [hlog_ge16 hx])
    exact (Real.continuous_sqrt.continuousOn.mul (hc_ll.pow 2)).div (hc_log.pow 8) fun x hx ↦
      pow_ne_zero 8 (ne_of_gt (by linarith [hlog_ge16 hx]))
  refine ⟨?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ici (Real.exp 8)) hcont1
    intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_trans (Real.exp_pos 8) hx
    have hL_gt8 : (8 : ℝ) < Real.log x := by
      have h := Real.log_lt_log (Real.exp_pos 8) hx; rwa [Real.log_exp] at h
    have hL_pos : 0 < Real.log x := by linarith
    have hll_pos : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
    have hd_L : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_pos.ne'
    have hd_ll : HasDerivAt (fun y : ℝ ↦ Real.log (Real.log y))
        ((Real.log x)⁻¹ * x⁻¹) x :=
      HasDerivAt.comp x (Real.hasDerivAt_log hL_pos.ne') hd_L
    have hd_num : HasDerivAt (fun y : ℝ ↦ y * (Real.log (Real.log y)) ^ 2)
        (1 * (Real.log (Real.log x)) ^ 2 +
          x * (((2 : ℕ) * (Real.log (Real.log x)) ^ (2 - 1)) * ((Real.log x)⁻¹ * x⁻¹))) x :=
      (hasDerivAt_id x).mul (hd_ll.pow 2)
    have hd_den : HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ 8)
        (((8 : ℕ) * (Real.log x) ^ (8 - 1)) * x⁻¹) x := hd_L.pow 8
    have hd_q : HasDerivAt (fun y : ℝ ↦ y * (Real.log (Real.log y)) ^ 2 / (Real.log y) ^ 8) _ x :=
      hd_num.div hd_den (pow_pos hL_pos 8).ne'
    rw [hd_q.deriv]
    have hnum_id :
        (1 * (Real.log (Real.log x)) ^ 2 +
            x * (((2 : ℕ) * (Real.log (Real.log x)) ^ (2 - 1)) * ((Real.log x)⁻¹ * x⁻¹))) *
            (Real.log x) ^ 8 -
          x * (Real.log (Real.log x)) ^ 2 * (((8 : ℕ) * (Real.log x) ^ (8 - 1)) * x⁻¹) =
        (Real.log x) ^ 7 * (Real.log (Real.log x)) *
          ((Real.log x - 8) * Real.log (Real.log x) + 2) := by
      push_cast; field_simp [hx_pos.ne', hL_pos.ne']; ring
    rw [hnum_id]
    exact div_pos (mul_pos (mul_pos (pow_pos hL_pos 7) hll_pos)
      (by nlinarith [hL_gt8, hll_pos])) (by positivity)
  · apply strictMonoOn_of_deriv_pos (convex_Ici (Real.exp 16)) hcont2
    intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_trans (Real.exp_pos 16) hx
    have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hL_gt16 : (16 : ℝ) < Real.log x := by
      have h := Real.log_lt_log (Real.exp_pos 16) hx; rwa [Real.log_exp] at h
    have hL_pos : 0 < Real.log x := by linarith
    have hll_pos : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
    have hd_L : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_pos.ne'
    have hd_ll : HasDerivAt (fun y : ℝ ↦ Real.log (Real.log y))
        ((Real.log x)⁻¹ * x⁻¹) x :=
      HasDerivAt.comp x (Real.hasDerivAt_log hL_pos.ne') hd_L
    have hd_num : HasDerivAt (fun y : ℝ ↦ Real.sqrt y * (Real.log (Real.log y)) ^ 2)
        ((1 / (2 * Real.sqrt x)) * (Real.log (Real.log x)) ^ 2 +
          Real.sqrt x * (((2 : ℕ) * (Real.log (Real.log x)) ^ (2 - 1)) * ((Real.log x)⁻¹ * x⁻¹))) x :=
      (Real.hasDerivAt_sqrt hx_pos.ne').mul (hd_ll.pow 2)
    have hd_den : HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ 8)
        (((8 : ℕ) * (Real.log x) ^ (8 - 1)) * x⁻¹) x := hd_L.pow 8
    have hd_q : HasDerivAt
        (fun y : ℝ ↦ Real.sqrt y * (Real.log (Real.log y)) ^ 2 / (Real.log y) ^ 8) _ x :=
      hd_num.div hd_den (pow_pos hL_pos 8).ne'
    rw [hd_q.deriv]
    have hx_sq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
    have hnum_id :
        ((1 / (2 * Real.sqrt x)) * (Real.log (Real.log x)) ^ 2 +
            Real.sqrt x * (((2 : ℕ) * (Real.log (Real.log x)) ^ (2 - 1)) * ((Real.log x)⁻¹ * x⁻¹))) *
            (Real.log x) ^ 8 -
          Real.sqrt x * (Real.log (Real.log x)) ^ 2 * (((8 : ℕ) * (Real.log x) ^ (8 - 1)) * x⁻¹) =
        (Real.log x) ^ 7 * Real.log (Real.log x) *
          ((Real.log x - 16) * Real.log (Real.log x) + 4) / (2 * Real.sqrt x) := by
      push_cast; field_simp [hx_pos.ne', hs_pos.ne', hL_pos.ne']; rw [hx_sq]; ring
    rw [hnum_id]
    exact div_pos (div_pos (mul_pos (mul_pos (pow_pos hL_pos 7) hll_pos)
      (by nlinarith [hL_gt16, hll_pos])) (by positivity)) (by positivity)

/-- **Unconditional `v14` `Phase Refinement` with coupling-uniform moving-corridor tail-union,
almost-sure membership, and running-supremum `ψ₂`/`L^p` convergence (`main.tex` lines 228–252, `0` binders):**
strengthens `erdos625_phaseRefinement_unconditional` so the moving `O(log log n / log n)` corridor
`I_n := [(log 2)² / 4 · A₇(δ̃_n) - ε_n, (log 2)² / 4 · (2 log 2 - A₇(δ̃_n)) + ε_n]` itself satisfies:
- eventual expectation membership `E[W_n] ∈ I_n` and single-`n` bound
  `P(W_n ∉ I_n) ≤ 2 exp(-n (log log n)² / (2 (log n)⁸))`;
- **coupling-independent `∃ N_mov : ℕ`** such that for **every** coupling `(Ω, ℙ, G)` of `(G_m)_{m ≥ 2}`
  with marginals `G(m, 1/2)`:
  * `∀ n ≥ N_mov, ℙ(∃ m ≥ n : W_m ∉ I_m) ≤ 2 exp(-n (log log n)² / (2 (log n)⁸))`,
  * `∀ᵐ ω ∂ℙ, ∀ᶠ n in atTop, W_n ∈ I_n`,
  * for `D_n^{\mathrm{ph}}(ω) := ⨆_{m ≥ n} dist(W_m, I_m)`:
    `∀ n ≥ N_mov`, `‖D_n^{\mathrm{ph}}‖_{ψ₂} ≤ 4 (log n)^(7/2) / √n`,
    `‖D_n^{\mathrm{ph}}‖_{ψ₂} → 0`, `E[exp(M (D_n^{\mathrm{ph}})²)] → 1` (`M ≥ 0`), and
    `E[(D_n^{\mathrm{ph}})^p] → 0` (`1 ≤ p < ∞`). -/
theorem erdos625_phaseRefinement_movingCorridor_unconditional.{u₁, u₂} :
    let c₇ : ℝ := (Real.log 2) ^ 2 / 4 * sInf (phaseGain7 '' Set.Icc deltaStar (1 + deltaStar))
    let C₇ : ℝ := (Real.log 2) ^ 3 / 2 - c₇
    let W : ∀ m : ℕ, LabeledGraph m → ℝ := fun m G ↦
      (Real.log (m : ℝ)) ^ 3 / (m : ℝ) *
        ((chromaticNumberNat G : ℝ) - (cochromaticNumber G : ℝ))
    let corrDist : ℝ → ℝ → ℝ → ℝ := fun x a b ↦ max (a - x) (max 0 (x - b))
    (ContinuousOn phaseGain7 (Set.Icc deltaStar (1 + deltaStar)) ∧
      phaseGain7 (1 + deltaStar) < phaseGain7 deltaStar ∧
      (∀ td ∈ Set.Icc deltaStar (1 + deltaStar),
        0 < phaseGain7 td ∧ Real.log (391 / 200) < phaseGain7 td) ∧
      80 / 1000 < (Real.log 2) ^ 2 / 4 * Real.log (391 / 200) ∧
      (Real.log 2) ^ 2 / 4 * Real.log (391 / 200) < c₇ ∧
      C₇ < (Real.log 2) ^ 2 / 4 * Real.log (800 / 391) ∧
      (Real.log 2) ^ 2 / 4 * Real.log (800 / 391) < 86 / 1000) ∧
    (∃ eps : ℕ → ℝ,
      let lo : ℕ → ℝ := fun m ↦ lowerPhaseCoeff7 (shiftedPhase (phaseDelta m)) - eps m
      let hi : ℕ → ℝ := fun m ↦ upperPhaseCoeff7 (shiftedPhase (phaseDelta m)) + eps m
      (∃ C₁ : ℝ, 0 < C₁ ∧ (∀ n : ℕ, 0 ≤ eps n) ∧
        ∀ n : ℕ, 3 ≤ n → eps n ≤ C₁ * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ∧
      (∀ᶠ n : ℕ in atTop,
        (randomGraphMeasure n).real
            {G : LabeledGraph n | W n G ∉ Set.Icc (lo n) (hi n)} ≤
          2 * Real.exp (-(n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 /
            (2 * (Real.log (n : ℝ)) ^ 8))) ∧
      (∀ᶠ n : ℕ in atTop,
        lo n ≤ (∫ G : LabeledGraph n, W n G ∂randomGraphMeasure n) ∧
          (∫ G : LabeledGraph n, W n G ∂randomGraphMeasure n) ≤ hi n) ∧
      (∃ N_mov : ℕ,
        ∀ {Ω : Type u₁} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
          (G : ∀ m : ℕ, Ω → LabeledGraph m),
          (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
          let D_ph : ℕ → Ω → ℝ := fun n ω ↦
            ⨆ m : {m : ℕ // n ≤ m}, corrDist (W m.1 (G m.1 ω)) (lo m.1) (hi m.1)
          let S_Dph : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
            Integrable (fun ω ↦ Real.exp ((D_ph n ω) ^ 2 / s ^ 2)) ℙ ∧
            (∫ ω : Ω, Real.exp ((D_ph n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
          (∀ n ≥ N_mov,
            ℙ.real {ω : Ω | ∃ m ≥ n, W m (G m ω) ∉ Set.Icc (lo m) (hi m)} ≤
              2 * Real.exp (-(n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 /
                (2 * (Real.log (n : ℝ)) ^ 8))) ∧
          (∀ᵐ ω ∂ℙ, ∀ᶠ n : ℕ in atTop, W n (G n ω) ∈ Set.Icc (lo n) (hi n)) ∧
          (∀ n ≥ N_mov,
            (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦
              corrDist (W m.1 (G m.1 ω)) (lo m.1) (hi m.1))) ∧
            AEStronglyMeasurable (D_ph n) ℙ ∧
            (S_Dph n).Nonempty ∧ BddBelow (S_Dph n) ∧
            sInf (S_Dph n) ≤ 4 * (Real.log (n : ℝ)) ^ (7 / 2 : ℝ) / Real.sqrt (n : ℝ)) ∧
          Tendsto (fun n : ℕ ↦ sInf (S_Dph n)) atTop (nhds 0) ∧
          (∀ {M : ℝ}, 0 ≤ M →
            (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ Real.exp (M * (D_ph n ω) ^ 2)) ℙ) ∧
              Tendsto (fun n : ℕ ↦ ∫ ω : Ω, Real.exp (M * (D_ph n ω) ^ 2) ∂ℙ) atTop (nhds 1)) ∧
          (∀ {p : ℝ}, 1 ≤ p →
            (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ (D_ph n ω) ^ p) ℙ) ∧
              Tendsto (fun n : ℕ ↦ ∫ ω : Ω, (D_ph n ω) ^ p ∂ℙ) atTop (nhds 0)))) ∧
    (∀ {c' C' ϑ : ℝ}, c' < c₇ → C₇ < C' → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
      let η₀ : ℝ := min (c₇ - c') (C' - C₇)
      (∀ᶠ n : ℕ in atTop,
        (randomGraphMeasure n).real (twoSidedGapEvent c' C' n)ᶜ ≤
          2 * Real.exp (-ϑ ^ 2 * η₀ ^ 2 * (n : ℝ) / (2 * (Real.log (n : ℝ)) ^ 6))) ∧
      (∀ᶠ n : ℕ in atTop,
        c' * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) ≤
            (∫ G : LabeledGraph n,
              ((chromaticNumberNat G : ℝ) - (cochromaticNumber G : ℝ))
              ∂randomGraphMeasure n) ∧
          (∫ G : LabeledGraph n,
              ((chromaticNumberNat G : ℝ) - (cochromaticNumber G : ℝ))
              ∂randomGraphMeasure n) ≤
            C' * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3)) ∧
      (∃ N : ℕ,
        ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
          (G : ∀ m : ℕ, Ω → LabeledGraph m),
          (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
          (∀ n ≥ N,
            ℙ.real {ω : Ω | ∃ m ≥ n, W m (G m ω) ∉ Set.Icc c' C'} ≤
              2 * Real.exp (-ϑ ^ 2 * η₀ ^ 2 * (n : ℝ) / (2 * (Real.log (n : ℝ)) ^ 6))) ∧
          (∀ᵐ ω ∂ℙ, ∀ᶠ n : ℕ in atTop,
            c' * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) ≤
                (chromaticNumberNat (G n ω) : ℝ) - (cochromaticNumber (G n ω) : ℝ) ∧
              (chromaticNumberNat (G n ω) : ℝ) - (cochromaticNumber (G n ω) : ℝ) ≤
                C' * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3)))) := by
  intro c₇ C₇ W corrDist
  obtain ⟨hA7_block, ⟨eps₀, ⟨C₀, hC₀_pos, heps₀_nn, heps₀_ub⟩, _, hexp_in₀⟩, hfixed_block⟩ :=
    erdos625_phaseRefinement_unconditional.{u₂}
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Widen `eps₀` by `2 * log(log n) / log n` (`n ≥ 3`) so `E[W_m]` sits at distance `≥ 2 ℓ_m / L_m`
  let eps : ℕ → ℝ := fun n ↦
    if 3 ≤ n then eps₀ n + 2 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) else 0
  let lo : ℕ → ℝ := fun m ↦ lowerPhaseCoeff7 (shiftedPhase (phaseDelta m)) - eps m
  let hi : ℕ → ℝ := fun m ↦ upperPhaseCoeff7 (shiftedPhase (phaseDelta m)) + eps m
  have heps_spec : ∃ C₁ : ℝ, 0 < C₁ ∧ (∀ n : ℕ, 0 ≤ eps n) ∧
      ∀ n : ℕ, 3 ≤ n → eps n ≤ C₁ * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
    refine ⟨C₀ + 2, by linarith, fun n ↦ ?_, fun n hn3 ↦ ?_⟩
    · dsimp [eps]; split_ifs with hn3
      · have hL_gt1 : 1 < Real.log (n : ℝ) := by
          have he_lt3 : Real.exp 1 < (n : ℝ) :=
            lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))
              (show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn3)
          simpa using Real.log_lt_log (Real.exp_pos 1) he_lt3
        exact add_nonneg (heps₀_nn n)
          (div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg hL_gt1.le)) (by linarith))
      · exact le_rfl
    · simp only [eps, if_pos hn3]
      have h0 := heps₀_ub n hn3
      linarith [show (C₀ + 2) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) =
        C₀ * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) +
          2 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) by ring]
  -- Eventual interior margin `lo m + 2 ℓ_m / L_m ≤ E[W m] ≤ hi m - 2 ℓ_m / L_m`
  have hmean_margin_ev : ∀ᶠ m : ℕ in atTop,
      lo m + 2 * Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ) ≤
          (∫ G : LabeledGraph m, W m G ∂randomGraphMeasure m) ∧
        (∫ G : LabeledGraph m, W m G ∂randomGraphMeasure m) ≤
          hi m - 2 * Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ) := by
    filter_upwards [eventually_ge_atTop 3, hexp_in₀] with m hm3 ⟨hm_lo, hm_hi⟩
    have hpull : (∫ G : LabeledGraph m, W m G ∂randomGraphMeasure m) =
        (Real.log (m : ℝ)) ^ 3 / (m : ℝ) *
          ∫ G : LabeledGraph m,
            ((chromaticNumberNat G : ℝ) - (cochromaticNumber G : ℝ)) ∂randomGraphMeasure m := by
      dsimp [W]; exact integral_const_mul _ _
    rw [hpull]
    simp only [lo, hi, eps, if_pos hm3]
    exact ⟨by linarith, by linarith⟩
  have hmean_in_ev : ∀ᶠ m : ℕ in atTop,
      lo m ≤ (∫ G : LabeledGraph m, W m G ∂randomGraphMeasure m) ∧
        (∫ G : LabeledGraph m, W m G ∂randomGraphMeasure m) ≤ hi m := by
    filter_upwards [eventually_ge_atTop 3, hmean_margin_ev] with m hm3 ⟨hlo_m, hhi_m⟩
    have hL_gt1 : 1 < Real.log (m : ℝ) := by
      have he_lt3 : Real.exp 1 < (m : ℝ) :=
        lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))
          (show (3 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm3)
      simpa using Real.log_lt_log (Real.exp_pos 1) he_lt3
    have hpad_nn : 0 ≤ 2 * Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ) :=
      div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg hL_gt1.le)) (by linarith)
    exact ⟨by linarith, by linarith⟩
  -- Sharpened single-`m` bound `P(W_m ∉ [lo m, hi m]) ≤ 2 exp(-2 m ℓ_m² / L_m⁸)`
  have hsharp_single_ev : ∀ᶠ m : ℕ in atTop,
      (randomGraphMeasure m).real {G : LabeledGraph m | W m G ∉ Set.Icc (lo m) (hi m)} ≤
        2 * Real.exp (-2 * (m : ℝ) * (Real.log (Real.log (m : ℝ))) ^ 2 /
          (Real.log (m : ℝ)) ^ 8) := by
    filter_upwards [eventually_ge_atTop 3, hmean_margin_ev] with m hm3 ⟨hlo_m, hhi_m⟩
    have hm2 : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
    have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have hL_gt1 : 1 < Real.log (m : ℝ) := by
      have he_lt3 : Real.exp 1 < (m : ℝ) :=
        lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))
          (show (3 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm3)
      simpa using Real.log_lt_log (Real.exp_pos 1) he_lt3
    set L : ℝ := Real.log (m : ℝ)
    set ell : ℝ := Real.log L
    have hL_pos : 0 < L := lt_trans zero_lt_one hL_gt1
    have hell_nn : 0 ≤ ell := Real.log_nonneg hL_gt1.le
    set D : LabeledGraph m → ℝ := fun G ↦ (chromaticNumberNat G : ℝ) - (cochromaticNumber G : ℝ)
    set meanD : ℝ := ∫ G : LabeledGraph m, D G ∂randomGraphMeasure m
    have hmeanW_eq : (∫ G : LabeledGraph m, W m G ∂randomGraphMeasure m) =
        L ^ 3 / (m : ℝ) * meanD := by
      dsimp [W, L, meanD, D]; exact integral_const_mul _ _
    set t : ℝ := 2 * (m : ℝ) * ell / L ^ 4
    have ht_nn : 0 ≤ t := by dsimp [t]; positivity
    have hsub : {G : LabeledGraph m | W m G ∉ Set.Icc (lo m) (hi m)} ⊆
        {G : LabeledGraph m | t ≤ |D G - meanD|} := by
      intro G hGnot
      rw [Set.mem_setOf_eq] at hGnot ⊢
      by_contra hlt_not
      obtain ⟨hd_lo, hd_hi⟩ := abs_lt.mp (not_le.mp hlt_not)
      apply hGnot
      have hsc_pos : 0 < L ^ 3 / (m : ℝ) := by positivity
      have hm1_in := mul_lt_mul_of_pos_left hd_lo hsc_pos
      have hm2_in := mul_lt_mul_of_pos_left hd_hi hsc_pos
      have hc1 : L ^ 3 / (m : ℝ) * (-t) = -(2 * ell / L) := by
        dsimp [t]; field_simp [hm_pos.ne', hL_pos.ne']
      have hc2 : L ^ 3 / (m : ℝ) * t = 2 * ell / L := by
        dsimp [t]; field_simp [hm_pos.ne', hL_pos.ne']
      have hcW : L ^ 3 / (m : ℝ) * (D G - meanD) = W m G - L ^ 3 / (m : ℝ) * meanD := by
        dsimp [W, D, L]; ring
      rw [hc1, hcW] at hm1_in
      rw [hc2, hcW] at hm2_in
      rw [hmeanW_eq] at hlo_m hhi_m
      exact ⟨by linarith, by linarith⟩
    have hconc := randomGraph_abs_chromaticSubCochromatic_sub_mean_ge_le hm2 ht_nn
    have hexp_le :
        Real.exp (-t ^ 2 / (2 * ((m - 1 : ℕ) : ℝ))) ≤
          Real.exp (-2 * (m : ℝ) * ell ^ 2 / L ^ 8) := by
      apply Real.exp_le_exp.mpr
      have hden : t ^ 2 / (2 * (m : ℝ)) ≤ t ^ 2 / (2 * ((m - 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have hid : t ^ 2 / (2 * (m : ℝ)) = 2 * (m : ℝ) * ell ^ 2 / L ^ 8 := by
        dsimp [t]; field_simp [hm_pos.ne', hL_pos.ne']
      rw [neg_div, show -2 * (m : ℝ) * ell ^ 2 / L ^ 8 = -(2 * (m : ℝ) * ell ^ 2 / L ^ 8) by ring]
      exact neg_le_neg (hid ▸ hden)
    exact (measureReal_mono hsub).trans (hconc.trans (mul_le_mul_of_nonneg_left hexp_le zero_le_two))
  have hsingle_ev : ∀ᶠ n : ℕ in atTop,
      (randomGraphMeasure n).real {G : LabeledGraph n | W n G ∉ Set.Icc (lo n) (hi n)} ≤
        2 * Real.exp (-(n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 /
          (2 * (Real.log (n : ℝ)) ^ 8)) := by
    filter_upwards [eventually_ge_atTop 3, hsharp_single_ev] with n hn3 hsh
    refine hsh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have hnn : 0 ≤ (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 / (Real.log (n : ℝ)) ^ 8 := by
      have hL_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      positivity
    linarith [show -2 * (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 / (Real.log (n : ℝ)) ^ 8 =
      -2 * ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 / (Real.log (n : ℝ)) ^ 8) by ring,
      show -(n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 / (2 * (Real.log (n : ℝ)) ^ 8) =
      -(1 / 2 : ℝ) * ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 / (Real.log (n : ℝ)) ^ 8) by ring]
  -- Summability of remainder `2 exp(-3 m ℓ_m² / (2 L_m⁸))` via `summable_phaseRefinementSubgaussianTail`
  let g_mov : ℕ → ℝ := fun m ↦
    2 * Real.exp (-(m : ℝ) * (Real.log (Real.log (m : ℝ))) ^ 2 / (2 * (Real.log (m : ℝ)) ^ 8))
  have hg_mov_sum : Summable g_mov := summable_phaseRefinementSubgaussianTail.mul_left 2
  have htail_g_zero : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, g_mov (k + n)) atTop (nhds 0) := by
    have hpart := hg_mov_sum.hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun n : ℕ ↦ (∑' i : ℕ, g_mov i) - ∑ i ∈ Finset.range n, g_mov i)
        atTop (nhds 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := ∑' i : ℕ, g_mov i)).sub hpart
    exact hsub.congr fun n ↦ by linarith [hg_mov_sum.sum_add_tsum_nat_add n]
  obtain ⟨N_s, hN_s⟩ := Filter.eventually_atTop.mp hsharp_single_ev
  obtain ⟨N_m, hN_m⟩ := Filter.eventually_atTop.mp hmean_in_ev
  obtain ⟨N_g, hN_g⟩ := Filter.eventually_atTop.mp
    (htail_g_zero.eventually (Iio_mem_nhds two_pos))
  set N_mov : ℕ := max (max 3 (Nat.ceil (Real.exp 12))) (max N_s (max N_m N_g))
  refine ⟨hA7_block, ⟨eps, heps_spec, hsingle_ev, hmean_in_ev, N_mov, ?_⟩, hfixed_block⟩
  intro Ω _ ℙ _ G hMarg D_ph S_Dph
  -- 1. Coupling-uniform tail-union bound on `W_m ∉ [lo m, hi m]`
  have hunion_mov : ∀ n ≥ N_mov,
      ℙ.real {ω : Ω | ∃ m ≥ n, W m (G m ω) ∉ Set.Icc (lo m) (hi m)} ≤
        2 * Real.exp (-(n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 /
          (2 * (Real.log (n : ℝ)) ^ 8)) := by
    intro n hnN
    have hn3 : 3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnN
    have hn_exp12 : Real.exp 12 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast
        (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnN))
    have hn_exp8 : Real.exp 8 ≤ (n : ℝ) :=
      (Real.exp_le_exp.mpr (by norm_num)).trans hn_exp12
    have hn_Ns : N_s ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnN
    have hn_Ng : N_g ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hnN
    have htsum_le2 : (∑' k : ℕ, g_mov (k + n)) ≤ 2 := (hN_g n hn_Ng).le
    let Bad_m : ∀ m : ℕ, Set (LabeledGraph m) := fun m ↦ {H | W m H ∉ Set.Icc (lo m) (hi m)}
    let E_pre : ℕ → Set Ω := fun m ↦ (G m) ⁻¹' (Bad_m m)
    have hterm_le : ∀ k : ℕ,
        ℙ.real (E_pre (k + n)) ≤
          Real.exp (-(n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 /
            (2 * (Real.log (n : ℝ)) ^ 8)) * g_mov (k + n) := by
      intro k
      set m : ℕ := k + n
      have hmn : n ≤ m := Nat.le_add_left n k
      have hm2 : 2 ≤ m := by omega
      have haem := aemeasurable_of_map_eq_randomGraphMeasure (hMarg m hm2)
      have hms : MeasurableSet (Bad_m m) := (Set.toFinite _).measurableSet
      have hpre_eq : ℙ.real (E_pre m) = (randomGraphMeasure m).real (Bad_m m) := by
        dsimp only [E_pre, Measure.real]
        rw [← Measure.map_apply_of_aemeasurable haem hms, hMarg m hm2]
      rw [hpre_eq]
      have hm_sh := hN_s m (le_trans hn_Ns hmn)
      have hmono_nm :
          (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 / (Real.log (n : ℝ)) ^ 8 ≤
            (m : ℝ) * (Real.log (Real.log (m : ℝ))) ^ 2 / (Real.log (m : ℝ)) ^ 8 := by
        rcases eq_or_lt_of_le hmn with heq | hlt
        · rw [heq]
        · exact (strictMonoOn_movingCorridorRate.1 hn_exp8
            (hn_exp8.trans (by exact_mod_cast hmn)) (by exact_mod_cast hlt)).le
      have hm_nn :
          0 ≤ (m : ℝ) * (Real.log (Real.log (m : ℝ))) ^ 2 / (Real.log (m : ℝ)) ^ 8 := by
        have hLm_pos : 0 < Real.log (m : ℝ) :=
          Real.log_pos (by exact_mod_cast (show 1 < m by omega))
        positivity
      refine hm_sh.trans ?_
      dsimp [g_mov]
      have hexp_mul_eq :
          Real.exp (-(n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 /
              (2 * (Real.log (n : ℝ)) ^ 8)) *
            (2 * Real.exp (-(m : ℝ) * (Real.log (Real.log (m : ℝ))) ^ 2 /
              (2 * (Real.log (m : ℝ)) ^ 8))) =
          2 * Real.exp (-(n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 /
              (2 * (Real.log (n : ℝ)) ^ 8) +
            (-(m : ℝ) * (Real.log (Real.log (m : ℝ))) ^ 2 /
              (2 * (Real.log (m : ℝ)) ^ 8))) := by
        calc Real.exp (-(n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 /
                (2 * (Real.log (n : ℝ)) ^ 8)) *
              (2 * Real.exp (-(m : ℝ) * (Real.log (Real.log (m : ℝ))) ^ 2 /
                (2 * (Real.log (m : ℝ)) ^ 8)))
            = 2 * (Real.exp (-(n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 /
                (2 * (Real.log (n : ℝ)) ^ 8)) *
              Real.exp (-(m : ℝ) * (Real.log (Real.log (m : ℝ))) ^ 2 /
                (2 * (Real.log (m : ℝ)) ^ 8))) := by ring
          _ = 2 * Real.exp (-(n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 /
                (2 * (Real.log (n : ℝ)) ^ 8) +
              (-(m : ℝ) * (Real.log (Real.log (m : ℝ))) ^ 2 /
                (2 * (Real.log (m : ℝ)) ^ 8))) := by rw [← Real.exp_add]
      rw [hexp_mul_eq]
      apply mul_le_mul_of_nonneg_left _ zero_le_two
      apply Real.exp_le_exp.mpr
      linarith [show -2 * (m : ℝ) * (Real.log (Real.log (m : ℝ))) ^ 2 / (Real.log (m : ℝ)) ^ 8 =
        -2 * ((m : ℝ) * (Real.log (Real.log (m : ℝ))) ^ 2 / (Real.log (m : ℝ)) ^ 8) by ring,
        show -(n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 / (2 * (Real.log (n : ℝ)) ^ 8) =
        -(1 / 2 : ℝ) * ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 / (Real.log (n : ℝ)) ^ 8) by ring,
        show -(m : ℝ) * (Real.log (Real.log (m : ℝ))) ^ 2 / (2 * (Real.log (m : ℝ)) ^ 8) =
        -(1 / 2 : ℝ) * ((m : ℝ) * (Real.log (Real.log (m : ℝ))) ^ 2 / (Real.log (m : ℝ)) ^ 8) by ring]
    have hsum_dom : Summable (fun k : ℕ ↦
        Real.exp (-(n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 /
          (2 * (Real.log (n : ℝ)) ^ 8)) * g_mov (k + n)) :=
      (hg_mov_sum.comp_injective (add_left_injective n)).mul_left _
    have hsum_pre : Summable (fun k : ℕ ↦ ℙ.real (E_pre (k + n))) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hterm_le hsum_dom
    have hsub_u : {ω : Ω | ∃ m ≥ n, W m (G m ω) ∉ Set.Icc (lo m) (hi m)} ⊆
        ⋃ k : ℕ, E_pre (k + n) := by
      rintro ω ⟨m, hmn, hm_bad⟩
      rw [Set.mem_iUnion]
      exact ⟨m - n, by dsimp [E_pre, Bad_m]; rwa [Nat.sub_add_cancel hmn]⟩
    have hmeas_u : ℙ {ω : Ω | ∃ m ≥ n, W m (G m ω) ∉ Set.Icc (lo m) (hi m)} ≤
        ENNReal.ofReal (∑' k : ℕ, ℙ.real (E_pre (k + n))) := by
      calc ℙ _ ≤ ℙ (⋃ k : ℕ, E_pre (k + n)) := measure_mono hsub_u
        _ ≤ ∑' k : ℕ, ℙ (E_pre (k + n)) := measure_iUnion_le _
        _ ≤ ENNReal.ofReal (∑' k : ℕ, ℙ.real (E_pre (k + n))) := by
            rw [ENNReal.tsum_eq_iSup_sum]
            refine iSup_le fun s ↦ ?_
            have heq : ∑ k ∈ s, ℙ (E_pre (k + n)) =
                ENNReal.ofReal (∑ k ∈ s, ℙ.real (E_pre (k + n))) := by
              rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
              exact Finset.sum_congr rfl fun k _ ↦
                (ENNReal.ofReal_toReal (measure_ne_top ℙ _)).symm
            rw [heq]
            exact ENNReal.ofReal_le_ofReal
              (hsum_pre.sum_le_tsum s (fun _ _ ↦ measureReal_nonneg))
    have hreal_u : ℙ.real {ω : Ω | ∃ m ≥ n, W m (G m ω) ∉ Set.Icc (lo m) (hi m)} ≤
        ∑' k : ℕ, ℙ.real (E_pre (k + n)) := by
      have hnn : 0 ≤ ∑' k : ℕ, ℙ.real (E_pre (k + n)) := tsum_nonneg fun _ ↦ measureReal_nonneg
      have htr := (ENNReal.toReal_le_toReal (measure_ne_top ℙ _) ENNReal.ofReal_ne_top).mpr hmeas_u
      rwa [ENNReal.toReal_ofReal hnn] at htr
    calc ℙ.real {ω : Ω | ∃ m ≥ n, W m (G m ω) ∉ Set.Icc (lo m) (hi m)}
        ≤ ∑' k : ℕ, ℙ.real (E_pre (k + n)) := hreal_u
      _ ≤ _ := hsum_pre.tsum_le_tsum hterm_le hsum_dom
      _ = Real.exp (-(n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 /
            (2 * (Real.log (n : ℝ)) ^ 8)) * (∑' k : ℕ, g_mov (k + n)) := tsum_mul_left
      _ ≤ Real.exp (-(n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 /
            (2 * (Real.log (n : ℝ)) ^ 8)) * 2 :=
          mul_le_mul_of_nonneg_left htsum_le2 (Real.exp_pos _).le
      _ = _ := mul_comm _ 2
  -- 2. Almost-sure eventual membership `W_n ∈ [lo n, hi n]`
  have hae_mov : ∀ᵐ ω ∂ℙ, ∀ᶠ n : ℕ in atTop, W n (G n ω) ∈ Set.Icc (lo n) (hi n) := by
    have hunion_ev : ∀ᶠ n : ℕ in atTop,
        ℙ.real {ω : Ω | ∃ m ≥ n, ω ∈ {ω' | W m (G m ω') ∉ Set.Icc (lo m) (hi m)}} ≤ g_mov n := by
      filter_upwards [eventually_ge_atTop N_mov] with n hn
      exact hunion_mov n hn
    filter_upwards [ae_eventually_notMem_of_tailUnion_tendsto_zero_v14 ℙ hunion_ev
      hg_mov_sum.tendsto_atTop_zero] with ω hω
    filter_upwards [hω] with n hn
    exact not_not.mp hn
  -- 3. Pointwise bound `0 ≤ corrDist (W m G) (lo m) (hi m) ≤ (log 2)³ |Y m G - E[Y m]|` for `m ≥ N_m`
  let Y : ∀ m : ℕ, LabeledGraph m → ℝ := fun m H ↦
    (Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ) *
      ((chromaticNumberNat H : ℝ) - (cochromaticNumber H : ℝ))
  let meanY : ℕ → ℝ := fun m ↦ ∫ H : LabeledGraph m, Y m H ∂randomGraphMeasure m
  have hcorr_nn : ∀ x a b : ℝ, 0 ≤ corrDist x a b := fun _ _ _ ↦
    (le_max_left 0 _).trans (le_max_right _ _)
  have hcorr_le_q3 : ∀ {m : ℕ}, N_m ≤ m → ∀ H : LabeledGraph m,
      corrDist (W m H) (lo m) (hi m) ≤ (Real.log 2) ^ 3 * |Y m H - meanY m| := by
    intro m hm H
    obtain ⟨hlo_m, hhi_m⟩ := hN_m m hm
    set μW : ℝ := ∫ G' : LabeledGraph m, W m G' ∂randomGraphMeasure m
    have hW_eq : ∀ G' : LabeledGraph m, W m G' = (Real.log 2) ^ 3 * Y m G' := by
      intro G'; dsimp [W, Y]; rw [Real.logb, div_pow]; field_simp [hq_pos.ne']
    have hμW_eq : μW = (Real.log 2) ^ 3 * meanY m := by
      dsimp [μW, meanY]; simp_rw [hW_eq]; exact integral_const_mul _ _
    have hdist_le_abs : corrDist (W m H) (lo m) (hi m) ≤ |W m H - μW| := by
      dsimp [corrDist]
      refine max_le ?_ (max_le (abs_nonneg _) ?_)
      · exact (by linarith : lo m - W m H ≤ -(W m H - μW)).trans (neg_le_abs _)
      · exact (by linarith : W m H - hi m ≤ W m H - μW).trans (le_abs_self _)
    calc corrDist (W m H) (lo m) (hi m)
        ≤ |W m H - μW| := hdist_le_abs
      _ = |(Real.log 2) ^ 3 * (Y m H - meanY m)| := by rw [hW_eq H, hμW_eq]; congr 1; ring
      _ = (Real.log 2) ^ 3 * |Y m H - meanY m| := by
          rw [abs_mul, abs_of_pos (pow_pos hq_pos 3)]
  -- 4. Running-supremum Orlicz `ψ₂` bound `≤ 4 (log n)^(7/2) / √n` for `n ≥ N_mov`
  have hpsi2_mov : ∀ n ≥ N_mov,
      (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦
        corrDist (W m.1 (G m.1 ω)) (lo m.1) (hi m.1))) ∧
      AEStronglyMeasurable (D_ph n) ℙ ∧
      (S_Dph n).Nonempty ∧ BddBelow (S_Dph n) ∧
      sInf (S_Dph n) ≤ 4 * (Real.log (n : ℝ)) ^ (7 / 2 : ℝ) / Real.sqrt (n : ℝ) := by
    intro n hnN
    have hn3 : 3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnN
    have hn_exp12 : Real.exp 12 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast
        (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnN))
    have hn_Nm : N_m ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hnN
    obtain ⟨hbdd_Y, haesm_Y, hSY_ne, _, hsInf_Y⟩ :=
      coupling_orliczPsi2_sup_normalizedGap_center_le ℙ G hMarg hn_exp12
    set SupY : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |Y m.1 (G m.1 ω) - meanY m.1|
    have hbdd_D : ∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦
        corrDist (W m.1 (G m.1 ω)) (lo m.1) (hi m.1)) := by
      filter_upwards [hbdd_Y] with ω ⟨B, hB⟩
      refine ⟨(Real.log 2) ^ 3 * max 0 B, ?_⟩
      rintro _ ⟨⟨m, hmn⟩, rfl⟩
      exact (hcorr_le_q3 (le_trans hn_Nm hmn) (G m ω)).trans
        (mul_le_mul_of_nonneg_left
          ((hB ⟨⟨m, hmn⟩, rfl⟩).trans (le_max_right 0 B)) (pow_pos hq_pos 3).le)
    -- Measurability of `D_ph n` via `prefixMaxSeq_v14`
    let Cseq : ℕ → Ω → ℝ := fun k ω ↦
      corrDist (W (n + k) (G (n + k) ω)) (lo (n + k)) (hi (n + k))
    have hC_aem : ∀ k : ℕ, AEMeasurable (Cseq k) ℙ := by
      intro k
      have hm2 : 2 ≤ n + k := by omega
      have hGm := aemeasurable_of_map_eq_randomGraphMeasure (hMarg (n + k) hm2)
      exact (measurable_of_finite
        (fun H : LabeledGraph (n + k) ↦ corrDist (W (n + k) H) (lo (n + k)) (hi (n + k)))).comp_aemeasurable hGm
    let C' : ℕ → Ω → ℝ := fun k ↦ (hC_aem k).mk (Cseq k)
    have hC'_meas : ∀ k : ℕ, Measurable (C' k) := fun k ↦ (hC_aem k).measurable_mk
    have hC'_ae : ∀ᵐ ω ∂ℙ, ∀ k : ℕ, C' k ω = Cseq k ω :=
      ae_all_iff.mpr fun k ↦ (hC_aem k).ae_eq_mk.symm
    let M' : ℕ → Ω → ℝ := fun K ω ↦ prefixMaxSeq_v14 (fun k ↦ C' k ω) K
    have hM'_meas : ∀ K : ℕ, Measurable (M' K) := fun K ↦ measurable_prefixMaxSeq_v14 hC'_meas K
    have hM'_lim : ∀ᵐ ω ∂ℙ, Tendsto (fun K ↦ M' K ω) atTop (nhds (D_ph n ω)) := by
      filter_upwards [hbdd_D, hC'_ae] with ω hBdd hEq
      have hC'_abs : ∀ k : ℕ, |C' k ω| = Cseq k ω := fun k ↦ by
        rw [hEq k]; exact abs_of_nonneg (hcorr_nn _ _ _)
      have hM'_le : ∀ K : ℕ, M' K ω ≤ D_ph n ω := fun K ↦
        prefixMaxSeq_le_of_forall_v14 _ K fun j _ ↦ by
          rw [hC'_abs j]
          exact le_ciSup hBdd (⟨n + j, Nat.le_add_right n j⟩ : {m : ℕ // n ≤ m})
      have hBddM' : BddAbove (Set.range fun K : ℕ ↦ M' K ω) :=
        ⟨D_ph n ω, by rintro _ ⟨K, rfl⟩; exact hM'_le K⟩
      have hsup_eq : D_ph n ω = ⨆ K : ℕ, M' K ω := by
        apply le_antisymm
        · refine ciSup_le fun ⟨m, hmn⟩ ↦ ?_
          have h1 : Cseq (m - n) ω ≤ M' (m - n) ω := by
            rw [← hC'_abs (m - n)]; exact abs_le_prefixMaxSeq_v14 (fun k ↦ C' k ω) le_rfl
          have h2 : M' (m - n) ω ≤ ⨆ K : ℕ, M' K ω := le_ciSup hBddM' (m - n)
          dsimp [Cseq] at h1; rw [Nat.add_sub_of_le hmn] at h1; exact h1.trans h2
        · exact ciSup_le hM'_le
      rw [hsup_eq]
      exact tendsto_atTop_ciSup (fun a b hab ↦ prefixMaxSeq_mono_v14 _ hab) hBddM'
    have haesm_D : AEStronglyMeasurable (D_ph n) ℙ :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun K ↦ (hM'_meas K).aestronglyMeasurable) hM'_lim
    -- Dominate `D_ph n ω ≤ (log 2)³ * SupY ω` a.e.
    have hD_le_SupY : ∀ᵐ ω ∂ℙ, 0 ≤ D_ph n ω ∧ D_ph n ω ≤ (Real.log 2) ^ 3 * SupY ω := by
      filter_upwards [hbdd_Y] with ω hBddY
      have hBddD_ω : BddAbove (Set.range fun j : {j : ℕ // n ≤ j} ↦
          corrDist (W j.1 (G j.1 ω)) (lo j.1) (hi j.1)) := by
        rcases hBddY with ⟨BY, hBY⟩
        refine ⟨(Real.log 2) ^ 3 * max 0 BY, ?_⟩
        rintro _ ⟨⟨m, hmn⟩, rfl⟩
        exact (hcorr_le_q3 (le_trans hn_Nm hmn) (G m ω)).trans
          (mul_le_mul_of_nonneg_left
            ((hBY ⟨⟨m, hmn⟩, rfl⟩).trans (le_max_right 0 BY)) (pow_pos hq_pos 3).le)
      have h0 : 0 ≤ D_ph n ω :=
        (hcorr_nn _ _ _).trans (le_ciSup hBddD_ω (⟨n, le_rfl⟩ : {j : ℕ // n ≤ j}))
      refine ⟨h0, ciSup_le fun ⟨m, hmn⟩ ↦ ?_⟩
      exact (hcorr_le_q3 (le_trans hn_Nm hmn) (G m ω)).trans
        (mul_le_mul_of_nonneg_left
          (le_ciSup (f := fun j : {j : ℕ // n ≤ j} ↦ |Y j.1 (G j.1 ω) - meanY j.1|) hBddY ⟨m, hmn⟩)
          (pow_pos hq_pos 3).le)
    have hscale_transfer : ∀ {s : ℝ},
        s ∈ {s' : ℝ | 0 < s' ∧
          Integrable (fun ω ↦ Real.exp ((SupY ω) ^ 2 / s' ^ 2)) ℙ ∧
          (∫ ω : Ω, Real.exp ((SupY ω) ^ 2 / s' ^ 2) ∂ℙ) ≤ 2} →
        (Real.log 2) ^ 3 * s ∈ S_Dph n := by
      intro s ⟨hs_pos, hInt_s, hle2_s⟩
      set s' : ℝ := (Real.log 2) ^ 3 * s
      have hs'_pos : 0 < s' := mul_pos (pow_pos hq_pos 3) hs_pos
      have hexp_aem_D : AEStronglyMeasurable (fun ω ↦ Real.exp ((D_ph n ω) ^ 2 / s' ^ 2)) ℙ := by
        have hc : Continuous (fun x : ℝ ↦ Real.exp (x ^ 2 / s' ^ 2)) := by fun_prop
        exact hc.comp_aestronglyMeasurable haesm_D
      have hdom_ae : ∀ᵐ ω ∂ℙ,
          Real.exp ((D_ph n ω) ^ 2 / s' ^ 2) ≤ Real.exp ((SupY ω) ^ 2 / s ^ 2) := by
        filter_upwards [hD_le_SupY] with ω ⟨hD_nn, hD_le⟩
        apply Real.exp_le_exp.mpr
        have hsq := pow_le_pow_left₀ hD_nn hD_le 2
        calc (D_ph n ω) ^ 2 / s' ^ 2
            ≤ ((Real.log 2) ^ 3 * SupY ω) ^ 2 / ((Real.log 2) ^ 3 * s) ^ 2 :=
              div_le_div_of_nonneg_right hsq (sq_nonneg _)
          _ = (SupY ω) ^ 2 / s ^ 2 := by
              rw [mul_pow, mul_pow, mul_div_mul_left _ _ (pow_pos (pow_pos hq_pos 3) 2).ne']
      have hInt_D : Integrable (fun ω ↦ Real.exp ((D_ph n ω) ^ 2 / s' ^ 2)) ℙ :=
        hInt_s.mono' hexp_aem_D
          (hdom_ae.mono fun ω h ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact h)
      refine ⟨hs'_pos, hInt_D, (integral_mono_ae hInt_D hInt_s hdom_ae).trans hle2_s⟩
    rcases hSY_ne with ⟨s₀, hs₀⟩
    have hSD_ne : (S_Dph n).Nonempty := ⟨(Real.log 2) ^ 3 * s₀, hscale_transfer hs₀⟩
    have hSD_bdd : BddBelow (S_Dph n) := ⟨0, fun s hs ↦ hs.1.le⟩
    have hsInf_le_mul :
        sInf (S_Dph n) ≤
          (Real.log 2) ^ 3 *
            (4 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) := by
      refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      have hδ' : 0 < δ / (Real.log 2) ^ 3 := div_pos hδ (pow_pos hq_pos 3)
      obtain ⟨s₁, hs₁_mem, hs₁_lt⟩ := exists_lt_of_csInf_lt ⟨s₀, hs₀⟩
        (lt_of_le_of_lt hsInf_Y (lt_add_of_pos_right _ hδ'))
      have hm := mul_lt_mul_of_pos_left hs₁_lt (pow_pos hq_pos 3)
      rw [mul_add, mul_div_cancel₀ _ (pow_pos hq_pos 3).ne'] at hm
      exact lt_of_le_of_lt (csInf_le hSD_bdd (hscale_transfer hs₁_mem)) hm
    have hrhs_eq :
        (Real.log 2) ^ 3 *
            (4 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) =
          4 * (Real.log (n : ℝ)) ^ (7 / 2 : ℝ) / Real.sqrt (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 12) hn_exp12
      have hLn_pos : 0 < Real.log (n : ℝ) := by
        have h := Real.log_le_log (Real.exp_pos 12) hn_exp12; rw [Real.log_exp] at h; linarith
      rw [Real.logb, div_pow, Real.sqrt_div hLn_pos.le, Real.sqrt_eq_rpow (Real.log (n : ℝ)),
        ← Real.rpow_natCast (Real.log (n : ℝ)) 3]
      have hpow_add :
          (Real.log (n : ℝ)) ^ ((3 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) =
            (Real.log (n : ℝ)) ^ (7 / 2 : ℝ) := by
        rw [← Real.rpow_add hLn_pos]; norm_num
      field_simp [hq_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
      exact hpow_add
    exact ⟨hbdd_D, haesm_D, hSD_ne, hSD_bdd, hsInf_le_mul.trans_eq hrhs_eq⟩
  -- 5. Convergence `sInf (S_Dph n) → 0`, square-exponential moments `→ 1`, and `L^p` moments `→ 0`
  have hsInf_zero : Tendsto (fun n : ℕ ↦ sInf (S_Dph n)) atTop (nhds 0) := by
    have ho : (fun x : ℝ ↦ (Real.log x) ^ ((7 / 2 : ℝ))) =o[atTop]
        (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) :=
      isLittleO_log_rpow_rpow_atTop (7 / 2 : ℝ) (by norm_num)
    have ht := ((ho.comp_tendsto tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero).const_mul 4
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (by filter_upwards [eventually_ge_atTop N_mov] with n hn
          obtain ⟨_, _, hne, _, _⟩ := hpsi2_mov n hn
          exact le_csInf hne fun s hs ↦ hs.1.le)
      (by filter_upwards [eventually_ge_atTop N_mov] with n hn
          refine (hpsi2_mov n hn).2.2.2.2.trans_eq ?_
          dsimp only [Function.comp_apply]
          rw [Real.sqrt_eq_rpow]; ring)
  -- Measurable tail wrapper `Z_tail k := D_ph (max N_mov k)` for `tendsto_sqExpMoment_one` & `tendsto_lp_zero`
  let Z_tail : ℕ → Ω → ℝ := fun k ↦ if h : N_mov ≤ k then D_ph k else fun _ ↦ 0
  have hZ_aem : ∀ k : ℕ, AEStronglyMeasurable (Z_tail k) ℙ := by
    intro k; dsimp [Z_tail]; split_ifs with hk
    · exact (hpsi2_mov k hk).2.1
    · exact aestronglyMeasurable_const
  have hZ_ne : ∀ᶠ k : ℕ in atTop,
      ({s : ℝ | 0 < s ∧
        Integrable (fun ω ↦ Real.exp ((Z_tail k ω) ^ 2 / s ^ 2)) ℙ ∧
        (∫ ω, Real.exp ((Z_tail k ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}).Nonempty := by
    filter_upwards [eventually_ge_atTop N_mov] with k hk
    simp only [Z_tail, dif_pos hk]
    exact (hpsi2_mov k hk).2.2.1
  have hZ_psi2 : Tendsto (fun k : ℕ ↦
      sInf {s : ℝ | 0 < s ∧
        Integrable (fun ω ↦ Real.exp ((Z_tail k ω) ^ 2 / s ^ 2)) ℙ ∧
        (∫ ω, Real.exp ((Z_tail k ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}) atTop (nhds 0) :=
    hsInf_zero.congr' (by
      filter_upwards [eventually_ge_atTop N_mov] with k hk
      simp only [Z_tail, dif_pos hk]; rfl)
  refine ⟨hunion_mov, hae_mov, hpsi2_mov, hsInf_zero, ?_, ?_⟩
  · intro M hM
    obtain ⟨hIntZ, hLimZ⟩ :=
      tendsto_sqExpMoment_one_of_orliczPsi2_tendsto_zero (fun _ ↦ ℙ) Z_tail hZ_aem hZ_ne hZ_psi2 hM
    refine ⟨?_, hLimZ.congr' ?_⟩
    · filter_upwards [eventually_ge_atTop N_mov, hIntZ] with k hk hI
      simpa only [Z_tail, dif_pos hk] using hI
    · filter_upwards [eventually_ge_atTop N_mov] with k hk
      simp only [Z_tail, dif_pos hk]
  · intro p hp
    obtain ⟨hIntZ, hLimZ⟩ :=
      tendsto_lp_zero_of_orliczPsi2_tendsto_zero (fun _ ↦ ℙ) Z_tail hZ_aem hZ_ne hZ_psi2 hp
    have hD_nn_ae : ∀ k ≥ N_mov, ∀ᵐ ω ∂ℙ, 0 ≤ D_ph k ω := by
      intro k hk
      have hk_exp12 : Real.exp 12 ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast
          (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk))
      have hk_Nm : N_m ≤ k :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hk
      obtain ⟨hbdd_Y, -, -, -, -⟩ :=
        coupling_orliczPsi2_sup_normalizedGap_center_le ℙ G hMarg hk_exp12
      filter_upwards [hbdd_Y] with ω ⟨BY, hBY⟩
      have hBddD_ω : BddAbove (Set.range fun j : {j : ℕ // k ≤ j} ↦
          corrDist (W j.1 (G j.1 ω)) (lo j.1) (hi j.1)) := by
        refine ⟨(Real.log 2) ^ 3 * max 0 BY, ?_⟩
        rintro _ ⟨⟨m, hmk⟩, rfl⟩
        exact (hcorr_le_q3 (le_trans hk_Nm hmk) (G m ω)).trans
          (mul_le_mul_of_nonneg_left
            ((hBY ⟨⟨m, hmk⟩, rfl⟩).trans (le_max_right 0 BY)) (pow_pos hq_pos 3).le)
      exact (hcorr_nn _ _ _).trans
        (le_ciSup hBddD_ω (⟨k, le_rfl⟩ : {m : ℕ // k ≤ m}))
    refine ⟨?_, hLimZ.congr' ?_⟩
    · filter_upwards [eventually_ge_atTop N_mov, hIntZ] with k hk hI
      simp only [Z_tail, dif_pos hk] at hI
      exact hI.congr (by
        filter_upwards [hD_nn_ae k hk] with ω hnn
        rw [abs_of_nonneg hnn])
    · filter_upwards [eventually_ge_atTop N_mov] with k hk
      simp only [Z_tail, dif_pos hk]
      refine integral_congr_ae ?_
      filter_upwards [hD_nn_ae k hk] with ω hnn
      rw [abs_of_nonneg hnn]

/-!
## 3. Boundary-Penalty Function `Ψ(δ)` Continuity, Positivity, and Strict Decrease (`Theorem 9.1(i)`)
-/

private theorem continuousOn_sge1Tilt_Ioi_one_v14 :
    ContinuousOn sge1Tilt (Set.Ioi (1 : ℝ)) := by
  have hcont_ext : ContinuousOn (extendedGaussianTilt q) (Set.Ioi (-1 : ℝ)) := by
    rw [Metric.continuousOn_iff]
    intro t0 ht0 eps heps
    set mu0 := extendedGaussianTilt q t0
    have hm0 : extendedGaussianMean q mu0 = t0 := extendedGaussianMean_extendedGaussianTilt q_pos ht0
    have hsm := strictMono_extendedGaussianMean q q_pos
    set tlo := extendedGaussianMean q (mu0 - eps)
    set thi := extendedGaussianMean q (mu0 + eps)
    have hlo : tlo < t0 := by rw [← hm0]; exact hsm (by linarith)
    have hhi : t0 < thi := by rw [← hm0]; exact hsm (by linarith)
    refine ⟨min (t0 - tlo) (thi - t0), lt_min (by linarith) (by linarith), fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hmt : extendedGaussianMean q (extendedGaussianTilt q t) = t :=
      extendedGaussianMean_extendedGaussianTilt q_pos ht
    have ht_gt : tlo < t := by linarith [(abs_lt.mp (lt_of_lt_of_le hdist (min_le_left _ _))).1]
    have ht_lt : t < thi := by linarith [(abs_lt.mp (lt_of_lt_of_le hdist (min_le_right _ _))).2]
    have h1 : extendedGaussianMean q (mu0 - eps) < extendedGaussianMean q (extendedGaussianTilt q t) := by
      dsimp [tlo] at ht_gt; rwa [hmt]
    have h2 : extendedGaussianMean q (extendedGaussianTilt q t) < extendedGaussianMean q (mu0 + eps) := by
      dsimp [thi] at ht_lt; rwa [hmt]
    exact abs_lt.mpr ⟨by linarith [hsm.lt_iff_lt.mp h1], by linarith [hsm.lt_iff_lt.mp h2]⟩
  unfold sge1Tilt
  exact (hcont_ext.comp (continuous_id.sub continuous_const).continuousOn
    fun T hT ↦ Set.mem_Ioi.mpr (by dsimp only [id]; linarith [Set.mem_Ioi.mp hT])).add continuousOn_const

private theorem hasDerivAt_dualValue_Sge1_v14 {T : ℝ} (hT : 1 < T) :
    HasDerivAt (dualValue Sge1) (-sge1Tilt T) T := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hcont_at : ContinuousAt sge1Tilt T :=
    (continuousOn_sge1Tilt_Ioi_one_v14 T hT).continuousAt (Ioi_mem_nhds hT)
  have hnear : ∀ᶠ T' : ℝ in nhds T, 1 < T' ∧ |sge1Tilt T' - sge1Tilt T| ≤ c :=
    (eventually_gt_nhds hT).and ((hcont_at.tendsto.eventually (Metric.ball_mem_nhds _ hc)).mono
      fun T' h ↦ (Real.dist_eq _ _ ▸ h).le)
  filter_upwards [hnear] with T' ⟨hT'1, hlt_c⟩
  have h1 : dualValue Sge1 T' ≤ Real.log (partitionFn Sge1 (sge1Tilt T)) - sge1Tilt T * T' :=
    ciInf_le ⟨Real.log (partitionFn Sge1 (sge1Tilt T')) - sge1Tilt T' * T', by
      rintro _ ⟨l, rfl⟩
      rw [← dualValue_Sge1_eq_at_sge1Tilt hT'1]
      exact ciInf_le (by
        exact ⟨Real.log (partitionFn Sge1 (sge1Tilt T')) - sge1Tilt T' * T', by
          rintro _ ⟨l', rfl⟩
          dsimp only
          have ht : -1 < T' - 2 := by linarith
          have hrew : ∀ x : ℝ,
              Real.log (partitionFn Sge1 x) - x * T' =
                (Real.log (extendedGaussianPartition q (x - 2 * q)) - (x - 2 * q) * (T' - 2)) -
                  2 * q * (T' - 1) := by
            intro x
            rw [partitionFn_Sge1_eq_shift_extendedGaussian x,
              Real.log_mul (Real.exp_pos _).ne' (extendedGaussianPartition_ne_zero q_pos),
              Real.log_exp]; ring
          rw [hrew (sge1Tilt T'), hrew l', show sge1Tilt T' - 2 * q = extendedGaussianTilt q (T' - 2) by
            unfold sge1Tilt; ring]
          have hmean_μ := extendedGaussianMean_extendedGaussianTilt q_pos ht
          set μ : ℝ := extendedGaussianTilt q (T' - 2)
          let φ : ℝ → ℝ := fun x ↦ Real.log (extendedGaussianPartition q x) - x * (T' - 2)
          have hderiv : ∀ x : ℝ, HasDerivAt φ (extendedGaussianMean q x - (T' - 2)) x := by
            intro x
            have hZ := hasDerivAt_extendedGaussianPartition q x q_pos
            have hlog := hZ.log (extendedGaussianPartition_ne_zero q_pos)
            have hlin : HasDerivAt (fun y : ℝ ↦ y * (T' - 2)) (T' - 2) x := by
              simpa using (hasDerivAt_id x).mul_const (T' - 2)
            refine (hlog.sub hlin).congr_deriv ?_
            unfold extendedGaussianMean; ring
          have hφ_min : φ μ ≤ φ (l' - 2 * q) := by
            rcases le_total μ (l' - 2 * q) with hle | hge
            · exact monotoneOn_of_deriv_nonneg (convex_Icc μ (l' - 2 * q))
                (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
                (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
                (fun x hx ↦ by
                  rw [interior_Icc] at hx; rw [(hderiv x).deriv, ← hmean_μ]
                  linarith [strictMono_extendedGaussianMean q q_pos hx.1])
                (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
            · exact antitoneOn_of_deriv_nonpos (convex_Icc (l' - 2 * q) μ)
                (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
                (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
                (fun x hx ↦ by
                  rw [interior_Icc] at hx; rw [(hderiv x).deriv, ← hmean_μ]
                  linarith [strictMono_extendedGaussianMean q q_pos hx.2])
                (left_mem_Icc.mpr hge) (right_mem_Icc.mpr hge) hge
          dsimp [φ, μ] at hφ_min; linarith⟩) l⟩ (sge1Tilt T)
  -- Wait: extract a clean reusable `bddBelow_dual_Sge1_v14`! Let's prove the other direction symmetrically:
  have h1' : dualValue Sge1 T' - dualValue Sge1 T ≤ -sge1Tilt T * (T' - T) := by
    rw [dualValue_Sge1_eq_at_sge1Tilt hT]; linarith
  have h2 : dualValue Sge1 T ≤ Real.log (partitionFn Sge1 (sge1Tilt T')) - sge1Tilt T' * T := by
    -- Symmetrical evaluation at `sge1Tilt T'`
    have ht : -1 < T - 2 := by linarith
    rw [dualValue_Sge1_eq_at_sge1Tilt hT]
    have hrew : ∀ x : ℝ,
        Real.log (partitionFn Sge1 x) - x * T =
          (Real.log (extendedGaussianPartition q (x - 2 * q)) - (x - 2 * q) * (T - 2)) -
            2 * q * (T - 1) := by
      intro x
      rw [partitionFn_Sge1_eq_shift_extendedGaussian x,
        Real.log_mul (Real.exp_pos _).ne' (extendedGaussianPartition_ne_zero q_pos),
        Real.log_exp]; ring
    rw [hrew (sge1Tilt T), hrew (sge1Tilt T'),
      show sge1Tilt T - 2 * q = extendedGaussianTilt q (T - 2) by unfold sge1Tilt; ring]
    have hmean_μ := extendedGaussianMean_extendedGaussianTilt q_pos ht
    set μ : ℝ := extendedGaussianTilt q (T - 2)
    set l' : ℝ := sge1Tilt T' - 2 * q
    let φ : ℝ → ℝ := fun x ↦ Real.log (extendedGaussianPartition q x) - x * (T - 2)
    have hderiv : ∀ x : ℝ, HasDerivAt φ (extendedGaussianMean q x - (T - 2)) x := by
      intro x
      have hZ := hasDerivAt_extendedGaussianPartition q x q_pos
      have hlog := hZ.log (extendedGaussianPartition_ne_zero q_pos)
      have hlin : HasDerivAt (fun y : ℝ ↦ y * (T - 2)) (T - 2) x := by
        simpa using (hasDerivAt_id x).mul_const (T - 2)
      refine (hlog.sub hlin).congr_deriv ?_
      unfold extendedGaussianMean; ring
    have hφ_min : φ μ ≤ φ l' := by
      rcases le_total μ l' with hle | hge
      · exact monotoneOn_of_deriv_nonneg (convex_Icc μ l')
          (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            rw [interior_Icc] at hx; rw [(hderiv x).deriv, ← hmean_μ]
            linarith [strictMono_extendedGaussianMean q q_pos hx.1])
          (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
      · exact antitoneOn_of_deriv_nonpos (convex_Icc l' μ)
          (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            rw [interior_Icc] at hx; rw [(hderiv x).deriv, ← hmean_μ]
            linarith [strictMono_extendedGaussianMean q q_pos hx.2])
          (left_mem_Icc.mpr hge) (right_mem_Icc.mpr hge) hge
    dsimp [φ, μ, l'] at hφ_min; linarith
  have h2' : -sge1Tilt T' * (T' - T) ≤ dualValue Sge1 T' - dualValue Sge1 T := by
    rw [dualValue_Sge1_eq_at_sge1Tilt hT'1]; linarith
  simp only [smul_eq_mul, Real.norm_eq_abs]
  have hhi_err : dualValue Sge1 T' - dualValue Sge1 T - (T' - T) * (-sge1Tilt T) ≤ 0 := by linarith
  have hlo_err : -(sge1Tilt T' - sge1Tilt T) * (T' - T) ≤
      dualValue Sge1 T' - dualValue Sge1 T - (T' - T) * (-sge1Tilt T) := by linarith
  have habs_prod : |-(sge1Tilt T' - sge1Tilt T) * (T' - T)| ≤ c * |T' - T| := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right hlt_c (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith [neg_abs_le (-(sge1Tilt T' - sge1Tilt T) * (T' - T)), habs_prod],
    by linarith [hhi_err, mul_nonneg hc.le (abs_nonneg (T' - T))]⟩

private theorem hasDerivAt_phiInfAux_v14 {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt phiInfAux ((-p - Real.log (1 - p)) / p ^ 2) p ∧
      0 < (-p - Real.log (1 - p)) / p ^ 2 ∧
      (-p - Real.log (1 - p)) / p ^ 2 < 1 / (2 * (1 - p)) := by
  have hp0 : p ≠ 0 := hp.1.ne'
  have h1p : 1 - p ≠ 0 := by linarith [hp.2]
  have hd_1mp : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) p :=
    ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).congr_deriv (by ring)
  have hd_num : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (1 - t))
      ((-1) * Real.log (1 - p) + (1 - p) * ((-1) / (1 - p))) p :=
    hd_1mp.mul (hd_1mp.log h1p)
  have hd_q : HasDerivAt phiInfAux ((-p - Real.log (1 - p)) / p ^ 2) p := by
    unfold phiInfAux
    have h0 : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (1 - t) / t) _ p :=
      hd_num.div (hasDerivAt_id p) hp0
    exact h0.congr_deriv (by field_simp [hp0, h1p]; ring)
  have hlog_lt : Real.log (1 - p) < -p := by
    have h := Real.log_lt_sub_one_of_pos (by linarith [hp.2] : 0 < 1 - p) (by linarith [hp.1])
    linarith
  have hpos : 0 < (-p - Real.log (1 - p)) / p ^ 2 := div_pos (by linarith) (sq_pos_of_pos hp.1)
  -- Upper bound `-p - log(1 - p) < p² / (2(1 - p))`
  let f : ℝ → ℝ := fun x ↦ x ^ 2 / (2 * (1 - x)) + x + Real.log (1 - x)
  have hdf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (x ^ 2 / (2 * (1 - x) ^ 2)) x := by
    intro x hx
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have h2x : 2 * (1 - x) ≠ 0 := by linarith [hx.2]
    have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hd_den : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t)) (-2) x :=
      (hd1.const_mul 2).congr_deriv (by ring)
    have hraw : HasDerivAt f _ x := ((hd_sq.div hd_den h2x).add (hasDerivAt_id x)).add (hd1.log h1x)
    exact hraw.congr_deriv (by field_simp [h1x]; ring)
  have hcontf : ContinuousOn f (Set.Icc 0 p) := by
    intro x hx
    have h1x : 1 - x ≠ 0 := by linarith [hx.2, hp.2]
    have h2x : 2 * (1 - x) ≠ 0 := by linarith [hx.2, hp.2]
    exact (((continuousAt_id.pow 2).div
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) h2x).add
      continuousAt_id |>.add ((continuousAt_const.sub continuousAt_id).log h1x)).continuousWithinAt
  have hmonof : StrictMonoOn f (Set.Icc 0 p) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 p) hcontf fun x hx ↦ by
      rw [interior_Icc] at hx
      have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 hp.2⟩
      rw [(hdf x hx01).deriv]
      exact div_pos (sq_pos_of_pos hx01.1) (mul_pos two_pos (sq_pos_of_pos (sub_pos.mpr hx01.2)))
  have hfp_pos : 0 < f p := by
    have hf0 : f 0 = 0 := by simp [f]
    rw [← hf0]; exact hmonof ⟨le_rfl, hp.1.le⟩ ⟨hp.1.le, le_rfl⟩ hp.1
  have hnum_lt : -p - Real.log (1 - p) < p ^ 2 / (2 * (1 - p)) := by dsimp [f] at hfp_pos; linarith
  have hhi : (-p - Real.log (1 - p)) / p ^ 2 < 1 / (2 * (1 - p)) := by
    rw [div_lt_iff₀ (sq_pos_of_pos hp.1)]
    calc -p - Real.log (1 - p) < p ^ 2 / (2 * (1 - p)) := hnum_lt
      _ = 1 / (2 * (1 - p)) * p ^ 2 := by ring
  exact ⟨hd_q, hpos, hhi⟩

private theorem hasDerivAt_capThresholdTheta_v14 {d : ℝ}
    (hd : d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0) :
    let θ : ℝ := capThresholdTheta d
    let g' : ℝ := (-θ - Real.log (1 - θ)) / θ ^ 2
    θ ∈ Set.Ioo (0 : ℝ) (1 / 40) ∧
      0 < g' ∧
      HasDerivAt capThresholdTheta ((Real.log 2 / 2) / g') d ∧
      1 / 2 < (Real.log 2 / 2) / g' := by
  intro θ g'
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨⟨hth_lo, _⟩, -, -⟩ := capThresholdTheta_pos_spec ⟨hd.1, hd.2.le⟩
  obtain ⟨-, hth_hi40⟩ := capThresholdTheta_lt_one_div_40 ⟨hd.1.le, hd.2.le⟩
  have hθ_pos : 0 < θ := lt_trans (mul_pos (half_pos hq_pos) hd.1) hth_lo
  have hθ_ioo40 : θ ∈ Set.Ioo (0 : ℝ) (1 / 40) := ⟨hθ_pos, hth_hi40⟩
  have hθ_ioo1 : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hθ_pos, by linarith⟩
  obtain ⟨hd_g, hg'_pos, hg'_hi⟩ := hasDerivAt_phiInfAux_v14 hθ_ioo1
  refine ⟨hθ_ioo40, hg'_pos, ?_, ?_⟩
  · rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    set ε₁ : ℝ := min (g' / 2) (c * g' ^ 2 / Real.log 2)
    have hε₁_pos : 0 < ε₁ := lt_min (half_pos hg'_pos) (by positivity)
    have hε₁_le_half : ε₁ ≤ g' / 2 := min_le_left _ _
    have hε₁_le_c : ε₁ ≤ c * g' ^ 2 / Real.log 2 := min_le_right _ _
    have hg_little := (hasDerivAt_iff_isLittleO.mp hd_g).bound hε₁_pos
    have hcont_th : ContinuousAt capThresholdTheta d :=
      (continuousOn_capThresholdTheta d ⟨hd.1.le, hd.2.le⟩).continuousAt (Icc_mem_nhds hd.1 hd.2)
    have hnear : ∀ᶠ d' : ℝ in nhds d,
        d' ∈ Set.Ioo (0 : ℝ) criticalPhaseX0 ∧
        ‖phiInfAux (capThresholdTheta d') - phiInfAux θ - (capThresholdTheta d' - θ) • g'‖ ≤
          ε₁ * ‖capThresholdTheta d' - θ‖ :=
      ((eventually_gt_nhds hd.1).and (eventually_lt_nhds hd.2)).and
        (hcont_th.tendsto.eventually hg_little)
    filter_upwards [hnear] with d' ⟨hd'_mem, herr⟩
    simp only [smul_eq_mul, Real.norm_eq_abs] at herr ⊢
    set θ' : ℝ := capThresholdTheta d'
    have hdiff_g : phiInfAux θ' - phiInfAux θ = (Real.log 2 / 2) * (d' - d) := by
      have h1 := phiInfAux_capThresholdTheta_add_target ⟨hd'_mem.1, hd'_mem.2.le⟩ d
      have h2 := phiInfAux_capThresholdTheta_add_target ⟨hd.1, hd.2.le⟩ d
      rw [sub_self, mul_zero] at h2
      dsimp [θ', θ]; linarith
    rw [hdiff_g] at herr
    have hrev_tri :
        g' * |θ' - θ| - |(Real.log 2 / 2) * (d' - d)| ≤
          |(Real.log 2 / 2) * (d' - d) - (θ' - θ) * g'| := by
      have h := abs_sub_abs_le_abs_sub ((θ' - θ) * g') ((Real.log 2 / 2) * (d' - d))
      rw [abs_sub_comm, abs_mul, abs_of_pos hg'_pos, mul_comm] at h
      exact h
    have hθ_lip_raw : (g' / 2) * |θ' - θ| ≤ (Real.log 2 / 2) * |d' - d| := by
      have habs_rhs : |(Real.log 2 / 2) * (d' - d)| = (Real.log 2 / 2) * |d' - d| := by
        rw [abs_mul, abs_of_pos (half_pos hq_pos)]
      have hm_e : ε₁ * |θ' - θ| ≤ (g' / 2) * |θ' - θ| :=
        mul_le_mul_of_nonneg_right hε₁_le_half (abs_nonneg _)
      linarith
    have hθ_lip : |θ' - θ| ≤ (Real.log 2 / g') * |d' - d| := by
      have hG_pos : 0 < g' := hg'_pos
      generalize g' = G at hG_pos hθ_lip_raw ⊢
      rw [← le_div_iff₀' (half_pos hG_pos)] at hθ_lip_raw
      refine hθ_lip_raw.trans_eq ?_
      field_simp [hG_pos.ne']
    have halg :
        θ' - θ - (d' - d) * (Real.log 2 / 2 / g') =
          -((Real.log 2 / 2 * (d' - d) - (θ' - θ) * g') / g') := by
      have hG_ne : g' ≠ 0 := hg'_pos.ne'
      generalize g' = G at hG_ne ⊢
      field_simp [hG_ne]; ring
    rw [halg, abs_neg, abs_div, abs_of_pos hg'_pos, div_le_iff₀ hg'_pos]
    calc |Real.log 2 / 2 * (d' - d) - (θ' - θ) * g'|
        ≤ ε₁ * |θ' - θ| := herr
      _ ≤ ε₁ * ((Real.log 2 / g') * |d' - d|) :=
          mul_le_mul_of_nonneg_left hθ_lip hε₁_pos.le
      _ ≤ (c * g' ^ 2 / Real.log 2) * ((Real.log 2 / g') * |d' - d|) :=
          mul_le_mul_of_nonneg_right hε₁_le_c (by positivity)
      _ = c * |d' - d| * g' := by
          have hG_ne : g' ≠ 0 := hg'_pos.ne'
          generalize g' = G at hG_ne ⊢
          field_simp [hq_pos.ne', hG_ne]
  · have hq_gt : (2 / 3 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have h1mθ_pos : 0 < 1 - θ := by linarith [hθ_ioo40.2]
    have hlo : Real.log 2 * (1 - θ) < (Real.log 2 / 2) / g' := by
      rw [lt_div_iff₀ hg'_pos]
      have hm := mul_lt_mul_of_pos_left hg'_hi (mul_pos hq_pos h1mθ_pos)
      have hrhs : Real.log 2 * (1 - θ) * (1 / (2 * (1 - θ))) = Real.log 2 / 2 := by
        field_simp [h1mθ_pos.ne']
      rwa [hrhs] at hm
    nlinarith [hθ_ioo40.2, hq_gt, hlo]

private theorem partitionFn_Sge1_pos_v14 (l : ℝ) : 0 < partitionFn Sge1 l := by
  rw [partitionFn_Sge1_eq_shift_extendedGaussian]
  exact mul_pos (Real.exp_pos _) (extendedGaussianPartition_pos q_pos)

private theorem partitionFn_Sge1_recurrence_v14 (l : ℝ) :
    partitionFn Sge1 l =
      Real.exp (l - Real.log 2 / 2) * (1 + partitionFn Sge1 (l - Real.log 2)) := by
  have hsum_all := summable_gaussWeight l
  have hs1 : Summable (({1} : Set ℤ).indicator (gaussWeight l)) := hsum_all.indicator {1}
  have hs2 : Summable ((Sge1 \ {1}).indicator (gaussWeight l)) := hsum_all.indicator (Sge1 \ {1})
  have hpt : ∀ i : ℤ, Sge1.indicator (gaussWeight l) i =
      ({1} : Set ℤ).indicator (gaussWeight l) i + (Sge1 \ {1}).indicator (gaussWeight l) i := by
    intro i
    by_cases hi1 : i = 1
    · subst hi1
      have h1_mem : (1 : ℤ) ∈ Sge1 := by simp [Sge1]
      simp [h1_mem]
    · by_cases hiS : i ∈ Sge1
      · have hdiff : i ∈ Sge1 \ {1} := ⟨hiS, hi1⟩
        simp [hiS, hi1, hdiff]
      · have hndiff : i ∉ Sge1 \ {1} := fun h ↦ hiS h.1
        simp [hiS, hi1, hndiff]
  have hts1 : (∑' x : ℤ, ({1} : Set ℤ).indicator (gaussWeight l) x) = gaussWeight l 1 := by
    rw [(hasSum_single (1 : ℤ)
      (fun b hb ↦ Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hb) _)).tsum_eq,
      Set.indicator_of_mem (Set.mem_singleton (1 : ℤ)) _]
  have hsplit : partitionFn Sge1 l = gaussWeight l 1 + partitionFn (Sge1 \ {1}) l := by
    unfold partitionFn
    rw [tsum_subtype Sge1 (gaussWeight l), tsum_subtype (Sge1 \ {1}) (gaussWeight l)]
    simp_rw [hpt]
    rw [(hs1.hasSum.add hs2.hasSum).tsum_eq, hts1]
  have hdiff_eq : Sge1 \ {1} = shiftSupportOne Sge1 := by
    ext j
    simp only [shiftSupportOne, Sge1, Set.mem_setOf_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    omega
  have hw1 : gaussWeight l 1 = Real.exp (l - Real.log 2 / 2) := by
    unfold gaussWeight; push_cast; congr 1; ring
  rw [hsplit, hdiff_eq, partitionFn_shiftSupportOne Sge1 l, hw1]
  ring

private theorem sge1Tilt_reduced_eq_sub_log_two_v14 {T : ℝ} (hT : 2 < T) :
    let p₁ : ℝ := gibbsProb Sge1 (sge1Tilt T) 1
    p₁ ∈ Set.Ioo (0 : ℝ) 1 ∧
      sge1Tilt ((T - 1) / (1 - p₁)) = sge1Tilt T - Real.log 2 ∧
      Real.log ((1 - p₁) / p₁) = Real.log (partitionFn Sge1 (sge1Tilt T - Real.log 2)) := by
  intro p₁
  set lam : ℝ := sge1Tilt T
  have hZ_pos : 0 < partitionFn Sge1 lam := partitionFn_Sge1_pos_v14 lam
  have hZ_shift_pos : 0 < partitionFn Sge1 (lam - Real.log 2) :=
    partitionFn_Sge1_pos_v14 (lam - Real.log 2)
  have hrec := partitionFn_Sge1_recurrence_v14 lam
  have hw1 : gaussWeight lam 1 = Real.exp (lam - Real.log 2 / 2) := by
    unfold gaussWeight; push_cast; congr 1; ring
  have hp₁_formula : p₁ = 1 / (1 + partitionFn Sge1 (lam - Real.log 2)) := by
    dsimp [p₁]; unfold gibbsProb
    rw [hw1, hrec]
    field_simp [(Real.exp_pos _).ne', (by linarith : 1 + partitionFn Sge1 (lam - Real.log 2) ≠ 0)]
  have hp₁_mem : p₁ ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hp₁_formula]
    exact ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hlog_ratio : Real.log ((1 - p₁) / p₁) = Real.log (partitionFn Sge1 (lam - Real.log 2)) := by
    congr 1
    rw [hp₁_formula]
    field_simp [(by linarith : 1 + partitionFn Sge1 (lam - Real.log 2) ≠ 0)]
    ring
  refine ⟨hp₁_mem, ?_, hlog_ratio⟩
  have h1mp₁_pos : 0 < 1 - p₁ := sub_pos.mpr hp₁_mem.2
  have hderiv_Z : ∀ l : ℝ,
      HasDerivAt (partitionFn Sge1)
        ((2 + extendedGaussianMean q (l - 2 * q)) * partitionFn Sge1 l) l := by
    intro l
    have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x - 2 * q))
        (2 * Real.exp (2 * l - 2 * q)) l := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x - 2 * q) 2 l :=
        (((hasDerivAt_id l).const_mul (2 : ℝ)).sub (hasDerivAt_const l (2 * q))).congr_deriv (by ring)
      exact hlin.exp.congr_deriv (mul_comm _ _)
    have hsub : HasDerivAt (fun x : ℝ ↦ x - 2 * q) 1 l :=
      ((hasDerivAt_id l).sub (hasDerivAt_const l (2 * q))).congr_deriv (by ring)
    have hd_ext0 : HasDerivAt ((extendedGaussianPartition q) ∘ (fun x : ℝ ↦ x - 2 * q))
        (extendedGaussianFirstNumerator q (l - 2 * q) * 1) l :=
      HasDerivAt.comp l (hasDerivAt_extendedGaussianPartition q (l - 2 * q) q_pos) hsub
    have hd_ext : HasDerivAt (fun x : ℝ ↦ extendedGaussianPartition q (x - 2 * q))
        (extendedGaussianFirstNumerator q (l - 2 * q)) l :=
      hd_ext0.congr_deriv (mul_one _)
    have hmul : HasDerivAt (partitionFn Sge1)
        (2 * Real.exp (2 * l - 2 * q) * extendedGaussianPartition q (l - 2 * q) +
          Real.exp (2 * l - 2 * q) * extendedGaussianFirstNumerator q (l - 2 * q)) l :=
      (hd_exp.mul hd_ext).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ partitionFn_Sge1_eq_shift_extendedGaussian x)
    refine hmul.congr_deriv ?_
    rw [partitionFn_Sge1_eq_shift_extendedGaussian l]
    unfold extendedGaussianMean
    field_simp [extendedGaussianPartition_ne_zero (lambda := l - 2 * q) q_pos]
  have hd_lhs := hderiv_Z lam
  have hd_rhs :
      HasDerivAt (fun l : ℝ ↦ Real.exp (l - Real.log 2 / 2) * (1 + partitionFn Sge1 (l - Real.log 2)))
        (Real.exp (lam - Real.log 2 / 2) * (1 + partitionFn Sge1 (lam - Real.log 2)) +
          Real.exp (lam - Real.log 2 / 2) *
            ((2 + extendedGaussianMean q (lam - Real.log 2 - 2 * q)) *
              partitionFn Sge1 (lam - Real.log 2))) lam := by
    have hlin1 : HasDerivAt (fun l : ℝ ↦ l - Real.log 2 / 2) 1 lam :=
      ((hasDerivAt_id lam).sub (hasDerivAt_const lam (Real.log 2 / 2))).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun l : ℝ ↦ Real.exp (l - Real.log 2 / 2))
        (Real.exp (lam - Real.log 2 / 2)) lam :=
      hlin1.exp.congr_deriv (mul_one _)
    have hsh : HasDerivAt (fun l : ℝ ↦ l - Real.log 2) 1 lam :=
      ((hasDerivAt_id lam).sub (hasDerivAt_const lam (Real.log 2))).congr_deriv (by ring)
    have hcomp : HasDerivAt (fun l : ℝ ↦ partitionFn Sge1 (l - Real.log 2))
        ((2 + extendedGaussianMean q (lam - Real.log 2 - 2 * q)) *
          partitionFn Sge1 (lam - Real.log 2)) lam := by
      have hc0 : HasDerivAt ((partitionFn Sge1) ∘ (fun l : ℝ ↦ l - Real.log 2)) _ lam :=
        HasDerivAt.comp lam (hderiv_Z (lam - Real.log 2)) hsh
      exact (show HasDerivAt (fun l : ℝ ↦ partitionFn Sge1 (l - Real.log 2)) _ lam from hc0).congr_deriv
        (mul_one _)
    have hd2 : HasDerivAt (fun l : ℝ ↦ 1 + partitionFn Sge1 (l - Real.log 2))
        ((2 + extendedGaussianMean q (lam - Real.log 2 - 2 * q)) *
          partitionFn Sge1 (lam - Real.log 2)) lam :=
      ((hasDerivAt_const lam (1 : ℝ)).add hcomp).congr_deriv (zero_add _)
    exact (hd1.mul hd2).congr_deriv (by ring)
  rw [← funext partitionFn_Sge1_recurrence_v14] at hd_rhs
  have heq_deriv := hd_lhs.unique hd_rhs
  have hmean_lam : 2 + extendedGaussianMean q (lam - 2 * q) = T := by
    have hl : lam - 2 * q = extendedGaussianTilt q (T - 2) := by
      dsimp [lam]; unfold sge1Tilt; ring
    rw [hl, extendedGaussianMean_extendedGaussianTilt q_pos (by linarith : -1 < T - 2)]; ring
  rw [hmean_lam, ← hrec] at heq_deriv
  have h1mp₁_Z :
      Real.exp (lam - Real.log 2 / 2) * partitionFn Sge1 (lam - Real.log 2) =
        (1 - p₁) * partitionFn Sge1 lam := by
    dsimp [p₁]; unfold gibbsProb
    rw [hw1, sub_mul, div_mul_cancel₀ _ hZ_pos.ne', hrec]; ring
  have hbalance :
      T * partitionFn Sge1 lam =
        partitionFn Sge1 lam +
          (1 - p₁) * partitionFn Sge1 lam *
            (2 + extendedGaussianMean q (lam - Real.log 2 - 2 * q)) := by
    calc T * partitionFn Sge1 lam
        = partitionFn Sge1 lam +
            Real.exp (lam - Real.log 2 / 2) *
              ((2 + extendedGaussianMean q (lam - Real.log 2 - 2 * q)) *
                partitionFn Sge1 (lam - Real.log 2)) := heq_deriv
      _ = partitionFn Sge1 lam +
            (Real.exp (lam - Real.log 2 / 2) * partitionFn Sge1 (lam - Real.log 2)) *
              (2 + extendedGaussianMean q (lam - Real.log 2 - 2 * q)) := by ring
      _ = _ := by rw [h1mp₁_Z]
  have hdivZ : T - 1 = (1 - p₁) * (2 + extendedGaussianMean q (lam - Real.log 2 - 2 * q)) :=
    mul_right_cancel₀ hZ_pos.ne' (by linarith)
  have hmean_red :
      extendedGaussianMean q (lam - Real.log 2 - 2 * q) = (T - 1) / (1 - p₁) - 2 := by
    rw [eq_sub_iff_add_eq, eq_div_iff h1mp₁_pos.ne']; linarith
  have htarget_gt : -1 < (T - 1) / (1 - p₁) - 2 := by
    have h1 : 1 < (T - 1) / (1 - p₁) := by rw [lt_div_iff₀ h1mp₁_pos]; linarith [hp₁_mem.1]
    linarith
  have htilt_eq := eq_extendedGaussianTilt_of_extendedGaussianMean_eq q_pos htarget_gt hmean_red
  unfold sge1Tilt; rw [← htilt_eq]; dsimp [lam]; unfold sge1Tilt; ring

private theorem log_partitionFn_Sge1_sub_ge_at_tilt_v14 {u : ℝ} (hu : 1 < u) (l : ℝ) :
    Real.log (partitionFn Sge1 (sge1Tilt u)) - sge1Tilt u * u ≤
      Real.log (partitionFn Sge1 l) - l * u := by
  have ht : -1 < u - 2 := by linarith
  have hrew : ∀ x : ℝ,
      Real.log (partitionFn Sge1 x) - x * u =
        (Real.log (extendedGaussianPartition q (x - 2 * q)) - (x - 2 * q) * (u - 2)) -
          2 * q * (u - 1) := by
    intro x
    rw [partitionFn_Sge1_eq_shift_extendedGaussian x,
      Real.log_mul (Real.exp_pos _).ne' (extendedGaussianPartition_ne_zero q_pos),
      Real.log_exp]; ring
  rw [hrew (sge1Tilt u), hrew l,
    show sge1Tilt u - 2 * q = extendedGaussianTilt q (u - 2) by unfold sge1Tilt; ring]
  have hmean_μ := extendedGaussianMean_extendedGaussianTilt q_pos ht
  set μ : ℝ := extendedGaussianTilt q (u - 2)
  set l' : ℝ := l - 2 * q
  let φ : ℝ → ℝ := fun x ↦ Real.log (extendedGaussianPartition q x) - x * (u - 2)
  have hderiv : ∀ x : ℝ, HasDerivAt φ (extendedGaussianMean q x - (u - 2)) x := by
    intro x
    have hZ := hasDerivAt_extendedGaussianPartition q x q_pos
    have hlog := hZ.log (extendedGaussianPartition_ne_zero q_pos)
    have hlin : HasDerivAt (fun y : ℝ ↦ y * (u - 2)) (u - 2) x := by
      simpa using (hasDerivAt_id x).mul_const (u - 2)
    exact (hlog.sub hlin).congr_deriv (by unfold extendedGaussianMean; ring)
  have hφ_min : φ μ ≤ φ l' := by
    rcases le_total μ l' with hle | hge
    · exact monotoneOn_of_deriv_nonneg (convex_Icc μ l')
        (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hderiv x).deriv, ← hmean_μ]
          linarith [strictMono_extendedGaussianMean q q_pos hx.1])
        (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
    · exact antitoneOn_of_deriv_nonpos (convex_Icc l' μ)
        (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hderiv x).deriv, ← hmean_μ]
          linarith [strictMono_extendedGaussianMean q q_pos hx.2])
        (left_mem_Icc.mpr hge) (right_mem_Icc.mpr hge) hge
  dsimp [φ, μ, l'] at hφ_min; linarith

private theorem hasDerivAt_binEntropy_v14 {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt binEntropy (Real.log ((1 - θ) / θ)) θ := by
  unfold binEntropy
  have hθ_ne : θ ≠ 0 := hθ.1.ne'
  have h1mθ_ne : 1 - θ ≠ 0 := (sub_pos.mpr hθ.2).ne'
  have hd1 : HasDerivAt (fun t : ℝ ↦ -t * Real.log t) (-Real.log θ - 1) θ := by
    have hm := (hasDerivAt_id θ).neg.mul (Real.hasDerivAt_log hθ_ne)
    exact hm.congr_deriv (by simp only [Pi.neg_apply, id_eq]; field_simp [hθ_ne]; ring)
  have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) θ :=
    ((hasDerivAt_const θ 1).sub (hasDerivAt_id θ)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (1 - t)) (-Real.log (1 - θ) - 1) θ :=
    (hd_sub.mul (hd_sub.log h1mθ_ne)).congr_deriv (by field_simp [h1mθ_ne]; ring)
  exact (hd1.sub hd2).congr_deriv (by rw [Real.log_div h1mθ_ne hθ_ne]; ring)

private theorem deriv_boundaryPenaltyPsi_neg_v14 {d : ℝ}
    (hd_int : d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0) :
    deriv (fun x : ℝ ↦
      (dualValue Sge1 (phaseTarget x) -
        (if x ≤ criticalPhaseX0 then
          cappedDualValue Sge1 (capThresholdTheta x) (phaseTarget x)
         else
          dualValue Sge1 (phaseTarget x))) / (4 * Real.log 2)) d < 0 := by
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨⟨_, hx0_hi⟩, -, -, -⟩ := criticalPhaseX0_bounds_and_sign
  obtain ⟨h2lo, _⟩ := two_div_log_two_bounds
  obtain ⟨hθ_ioo40, _, hd_θ, hθ'_gt_half⟩ := hasDerivAt_capThresholdTheta_v14 hd_int
  set θ : ℝ := capThresholdTheta d
  set T : ℝ := phaseTarget d
  set θ' : ℝ := (Real.log 2 / 2) / ((-θ - Real.log (1 - θ)) / θ ^ 2)
  have hT_gt3 : 3 < T := by unfold T phaseTarget; linarith [hd_int.2, hx0_hi, h2lo]
  have h1mθ_pos : 0 < 1 - θ := by linarith [hθ_ioo40.2]
  set u : ℝ := (T - 1) / (1 - θ)
  have hu_gt2 : 2 < u := by dsimp [u]; rw [lt_div_iff₀ h1mθ_pos]; linarith [hθ_ioo40.1]
  set lam : ℝ := sge1Tilt T
  set μ : ℝ := sge1Tilt u
  set p₁ : ℝ := gibbsProb Sge1 lam 1
  have hd_T : HasDerivAt phaseTarget (-1) d := by
    unfold phaseTarget
    exact ((hasDerivAt_const d _).sub (hasDerivAt_id d)).congr_deriv (by ring)
  have hd_F1 : HasDerivAt (fun x : ℝ ↦ dualValue Sge1 (phaseTarget x)) lam d :=
    (HasDerivAt.comp d (hasDerivAt_dualValue_Sge1_v14 (by linarith : 1 < T)) hd_T).congr_deriv
      (by dsimp [lam]; ring)
  have hd_bin_at : HasDerivAt binEntropy (Real.log ((1 - θ) / θ)) θ :=
    hasDerivAt_binEntropy_v14 ⟨hθ_ioo40.1, lt_trans hθ_ioo40.2 (by norm_num)⟩
  have hd_bin_comp : HasDerivAt (fun x : ℝ ↦ binEntropy (capThresholdTheta x))
      (θ' * Real.log ((1 - θ) / θ)) d := by
    have hc0 : HasDerivAt (binEntropy ∘ capThresholdTheta) _ d :=
      HasDerivAt.comp d hd_bin_at hd_θ
    exact (show HasDerivAt (fun x : ℝ ↦ binEntropy (capThresholdTheta x)) _ d from hc0).congr_deriv
      (mul_comm _ _)
  let u_fn : ℝ → ℝ := fun x ↦ (phaseTarget x - 1) / (1 - capThresholdTheta x)
  have hd_1mθ : HasDerivAt (fun x : ℝ ↦ 1 - capThresholdTheta x) (-θ') d :=
    ((hasDerivAt_const d 1).sub hd_θ).congr_deriv (by ring)
  have hd_Tm1 : HasDerivAt (fun x : ℝ ↦ phaseTarget x - 1) (-1) d :=
    (hd_T.sub (hasDerivAt_const d 1)).congr_deriv (by ring)
  have hd_u : HasDerivAt u_fn ((-1 * (1 - θ) - (T - 1) * (-θ')) / (1 - θ) ^ 2) d :=
    hd_Tm1.div hd_1mθ h1mθ_pos.ne'
  have hu_fn_d : u_fn d = u := rfl
  have hd_dual_u : HasDerivAt (fun x : ℝ ↦ dualValue Sge1 (u_fn x))
      ((-μ) * ((-1 * (1 - θ) - (T - 1) * (-θ')) / (1 - θ) ^ 2)) d := by
    have hc0 : HasDerivAt ((dualValue Sge1) ∘ u_fn) _ d :=
      HasDerivAt.comp d (hasDerivAt_dualValue_Sge1_v14 (hu_fn_d ▸ (by linarith only [hu_gt2] : 1 < u))) hd_u
    exact show HasDerivAt (fun x : ℝ ↦ dualValue Sge1 (u_fn x)) _ d from hc0
  have hd_prod : HasDerivAt (fun x : ℝ ↦ (1 - capThresholdTheta x) * dualValue Sge1 (u_fn x))
      ((-θ') * dualValue Sge1 u +
        (1 - θ) * ((-μ) * ((-1 * (1 - θ) - (T - 1) * (-θ')) / (1 - θ) ^ 2))) d :=
    hd_1mθ.mul hd_dual_u
  have hd_lin : HasDerivAt (fun x : ℝ ↦ Real.log 2 * (phaseTarget x - 1 / 2)) (-Real.log 2) d :=
    ((hd_T.sub (hasDerivAt_const d (1 / 2))).const_mul (Real.log 2)).congr_deriv (by ring)
  let F_smooth : ℝ → ℝ := fun x ↦
    binEntropy (capThresholdTheta x) - Real.log 2 * (phaseTarget x - 1 / 2) +
      (1 - capThresholdTheta x) * dualValue Sge1 (u_fn x)
  have hd_Fsmooth : HasDerivAt F_smooth
      ((μ + Real.log 2) + θ' * (Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ))) d := by
    have hraw := (hd_bin_comp.sub hd_lin).add hd_prod
    refine hraw.congr_deriv ?_
    rw [dualValue_Sge1_eq_at_sge1Tilt (by linarith only [hu_gt2] : 1 < u)]
    change (θ' * Real.log ((1 - θ) / θ) - (-Real.log 2)) +
        ((-θ') * (Real.log (partitionFn Sge1 μ) - μ * u) +
          (1 - θ) * ((-μ) * ((-1 * (1 - θ) - (T - 1) * (-θ')) / (1 - θ) ^ 2))) = _
    dsimp [u]
    field_simp [h1mθ_pos.ne']
    ring
  let Psi_fn : ℝ → ℝ := fun x ↦
    (dualValue Sge1 (phaseTarget x) -
      (if x ≤ criticalPhaseX0 then
        cappedDualValue Sge1 (capThresholdTheta x) (phaseTarget x)
       else
        dualValue Sge1 (phaseTarget x))) / (4 * Real.log 2)
  have heq_nhds : Psi_fn =ᶠ[nhds d]
      fun x ↦ (dualValue Sge1 (phaseTarget x) - F_smooth x) / (4 * Real.log 2) := by
    filter_upwards [Ioo_mem_nhds hd_int.1 hd_int.2] with x hx
    suffices hFs : cappedDualValue Sge1 (capThresholdTheta x) (phaseTarget x) = F_smooth x by
      dsimp only [Psi_fn]
      rw [if_pos hx.2.le, hFs]
    obtain ⟨hx_th0, hx_th40⟩ := capThresholdTheta_lt_one_div_40 ⟨hx.1.le, hx.2.le⟩
    have hx_1m_pos : 0 < 1 - capThresholdTheta x :=
      sub_pos.mpr (lt_trans hx_th40 (by norm_num))
    have hx_u1 : 1 < (phaseTarget x - 1) / (1 - capThresholdTheta x) := by
      rw [lt_div_iff₀ hx_1m_pos]; unfold phaseTarget
      linarith only [hx.2, hx0_hi, h2lo, hx_th0]
    have hdiff_eq : Sge1 \ {1} = shiftSupportOne Sge1 := by
      ext j; simp only [shiftSupportOne, Sge1, Set.mem_setOf_eq, Set.mem_sdiff,
        Set.mem_singleton_iff]; omega
    have harg : (phaseTarget x - capThresholdTheta x) / (1 - capThresholdTheta x) =
        (phaseTarget x - 1) / (1 - capThresholdTheta x) + 1 := by
      field_simp [hx_1m_pos.ne']; ring
    have h1_sge1 : (1 : ℤ) ∈ Sge1 := show (1 : ℤ) ≤ 1 from le_rfl
    have hsh := dualValue_shiftSupportOne (S := Sge1) ⟨1, h1_sge1⟩
      ⟨Real.log (partitionFn Sge1 (sge1Tilt ((phaseTarget x - 1) / (1 - capThresholdTheta x)))) -
        sge1Tilt ((phaseTarget x - 1) / (1 - capThresholdTheta x)) *
          ((phaseTarget x - 1) / (1 - capThresholdTheta x)), by
        rintro _ ⟨l, rfl⟩
        exact log_partitionFn_Sge1_sub_ge_at_tilt_v14 hx_u1 l⟩
    dsimp only [F_smooth, u_fn]
    unfold cappedDualValue
    rw [hdiff_eq, harg, hsh]
    generalize dualValue Sge1 ((phaseTarget x - 1) / (1 - capThresholdTheta x)) = DV
    generalize binEntropy (capThresholdTheta x) = BE
    generalize capThresholdTheta x = th at hx_1m_pos ⊢
    generalize phaseTarget x = Tx
    have hth_ne : 1 - th ≠ 0 := hx_1m_pos.ne'
    field_simp [hth_ne]; ring
  have hd_Psi : HasDerivAt Psi_fn
      (((lam - (μ + Real.log 2)) -
          θ' * (Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ))) /
        (4 * Real.log 2)) d := by
    have hd_num := (hd_F1.sub hd_Fsmooth).div_const (4 * Real.log 2)
    exact (hd_num.congr_of_eventuallyEq heq_nhds).congr_deriv (by ring)
  change deriv Psi_fn d < 0
  rw [hd_Psi.deriv]
  have hθ_lt_p1 : θ < p₁ := capThresholdTheta_lt_p1Inf_of_lt_x0 ⟨hd_int.1.le, hd_int.2⟩
  obtain ⟨hp1_ioo, hu_star_tilt, hlog_p1⟩ :=
    sge1Tilt_reduced_eq_sub_log_two_v14 (by linarith only [hT_gt3] : 2 < T)
  have hu_lt_ustar : u < (T - 1) / (1 - p₁) :=
    div_lt_div_of_pos_left (by linarith only [hT_gt3]) (sub_pos.mpr hp1_ioo.2)
      (by linarith only [hθ_lt_p1])
  have hustar_gt2 : 2 < (T - 1) / (1 - p₁) := lt_trans hu_gt2 hu_lt_ustar
  have hμ_lt : μ < lam - Real.log 2 := by
    have hlt_ext :
        extendedGaussianTilt q (u - 2) <
          extendedGaussianTilt q ((T - 1) / (1 - p₁) - 2) := by
      have hm1 := extendedGaussianMean_extendedGaussianTilt q_pos (by linarith only [hu_gt2] : -1 < u - 2)
      have hm2 := extendedGaussianMean_extendedGaussianTilt q_pos
        (by linarith only [hustar_gt2] : -1 < (T - 1) / (1 - p₁) - 2)
      exact (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp (by linarith only [hm1, hm2, hu_lt_ustar])
    have h1 : μ = extendedGaussianTilt q (u - 2) + 2 * q := rfl
    have h2 : sge1Tilt ((T - 1) / (1 - p₁)) =
        extendedGaussianTilt q ((T - 1) / (1 - p₁) - 2) + 2 * q := rfl
    change sge1Tilt ((T - 1) / (1 - p₁)) = lam - Real.log 2 at hu_star_tilt
    linarith only [hu_star_tilt, hlt_ext, h1, h2]
  have hdiff_pos : 0 < lam - (μ + Real.log 2) := by linarith only [hμ_lt]
  have hZ_diff_ge :
      u * (lam - (μ + Real.log 2)) ≤
        Real.log (partitionFn Sge1 (lam - Real.log 2)) - Real.log (partitionFn Sge1 μ) := by
    have hmin := log_partitionFn_Sge1_sub_ge_at_tilt_v14 (by linarith only [hu_gt2] : 1 < u) (lam - Real.log 2)
    have hμ_def : sge1Tilt u = μ := rfl
    rw [hμ_def] at hmin
    linarith only [hmin]
  have hZ_diff_gt2 :
      2 * (lam - (μ + Real.log 2)) <
        Real.log (partitionFn Sge1 (lam - Real.log 2)) - Real.log (partitionFn Sge1 μ) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hu_gt2 hdiff_pos) hZ_diff_ge
  have hlog_gt : Real.log ((1 - p₁) / p₁) < Real.log ((1 - θ) / θ) := by
    have hfrac_lt : (1 - p₁) / p₁ < (1 - θ) / θ := by
      rw [div_lt_div_iff₀ hp1_ioo.1 hθ_ioo40.1]; nlinarith only [hθ_lt_p1, hp1_ioo.1, hθ_ioo40.1]
    exact Real.log_lt_log (div_pos (sub_pos.mpr hp1_ioo.2) hp1_ioo.1) hfrac_lt
  change Real.log ((1 - p₁) / p₁) = Real.log (partitionFn Sge1 (lam - Real.log 2)) at hlog_p1
  have hgap_gt2 :
      2 * (lam - (μ + Real.log 2)) <
        Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ) := by
    linarith only [hZ_diff_gt2, hlog_gt, hlog_p1]
  have hgap_pos : 0 < Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ) := by
    linarith only [hgap_gt2, hdiff_pos]
  have hprod_gt :
      lam - (μ + Real.log 2) <
        θ' * (Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ)) := by
    nlinarith only [hθ'_gt_half, hgap_gt2, hgap_pos, hdiff_pos]
  exact div_neg_of_neg_of_pos (by linarith only [hprod_gt]) (by positivity)

/-- **Theorem 9.1(i) regularity of the boundary-corrected dual `𝓕_*(δ)` and penalty `Ψ(δ)` (`0` binders):**
with `F_star(δ) := 𝓕_{S_{≥ 1}}^{=θ(δ)}(T_δ)` on `[0, x₀]` and `𝓕_{S_{≥ 1}}(T_δ)` on `(x₀, 1)` and
`Ψ(δ) := (𝓕_{S_{≥ 1}}(T_δ) - F_star(δ)) / (4 log 2)`:
1. `F_star` and `Ψ` are continuous on `[0, 1)`;
2. `Ψ` is strictly decreasing on `[0, x₀]` (`StrictAntiOn`);
3. `Ψ(0) = (𝓕_{S_{≥ 1}}(T₀) - 𝓕_{S_{≥ 2}}(T₀)) / (4 log 2) > 0`;
4. `Ψ(δ) > 0` for all `δ ∈ [0, x₀)` and `Ψ(δ) = 0` for all `δ ∈ [x₀, 1)`. -/
theorem boundaryPenaltyPsi_continuity_pos_and_strictAntiOn :
    let F_star : ℝ → ℝ := fun d ↦
      if d ≤ criticalPhaseX0 then
        cappedDualValue Sge1 (capThresholdTheta d) (phaseTarget d)
      else
        dualValue Sge1 (phaseTarget d)
    let Psi : ℝ → ℝ := fun d ↦
      (dualValue Sge1 (phaseTarget d) - F_star d) / (4 * Real.log 2)
    ContinuousOn F_star (Set.Ico (0 : ℝ) 1) ∧
      ContinuousOn Psi (Set.Ico (0 : ℝ) 1) ∧
      StrictAntiOn Psi (Set.Icc (0 : ℝ) criticalPhaseX0) ∧
      Psi 0 =
        (dualValue Sge1 (phaseTarget 0) -
          dualValue (shiftSupportOne Sge1) (phaseTarget 0)) / (4 * Real.log 2) ∧
      0 < Psi 0 ∧
      (∀ d ∈ Set.Ico (0 : ℝ) criticalPhaseX0, 0 < Psi d) ∧
      (∀ d ∈ Set.Ico criticalPhaseX0 1, Psi d = 0) := by
  intro F_star Psi
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨⟨hx0_lo, hx0_hi⟩, -, -, -⟩ := criticalPhaseX0_bounds_and_sign
  obtain ⟨h2lo, _⟩ := two_div_log_two_bounds
  obtain ⟨hcont_cap, _⟩ := continuousOn_and_tendstoUniformlyOn_cappedDualValue_Sge1_zero
  -- Continuity of `d ↦ dualValue Sge1 (phaseTarget d)` on `[0, 1)`
  have hcont_dual_all : ContinuousOn (fun d : ℝ ↦ dualValue Sge1 (phaseTarget d))
      (Set.Ico (0 : ℝ) 1) := by
    have hc_arg : Continuous (phaseTarget) := by
      unfold phaseTarget; exact continuous_const.sub continuous_id
    have hc_S : ContinuousOn (dualValue Sge1) (Set.Ioi (1 : ℝ)) :=
      fun T hT ↦ (hasDerivAt_dualValue_Sge1_v14 hT).continuousAt.continuousWithinAt
    exact hc_S.comp hc_arg.continuousOn fun d hd ↦
      Set.mem_Ioi.mpr (by unfold phaseTarget; linarith [hd.2, h2lo])
  -- Value at `x₀`: `cappedDualValue Sge1 (capThresholdTheta x₀) (phaseTarget x₀) = dualValue Sge1 (phaseTarget x₀)`
  have hTx0_gt2 : 2 < phaseTarget criticalPhaseX0 := by
    unfold phaseTarget; linarith [h2lo, hx0_hi]
  have heq_at_x0 :
      cappedDualValue Sge1 (capThresholdTheta criticalPhaseX0) (phaseTarget criticalPhaseX0) =
        dualValue Sge1 (phaseTarget criticalPhaseX0) := by
    obtain ⟨-, -, heq_opt, -⟩ := cappedDualValue_Sge1_concave_strictMono_and_eq_dualValue hTx0_gt2
    rw [capThresholdTheta_x0_eq_p1Inf]
    exact heq_opt
  -- Continuity of `F_star` on `[0, 1)` by pasting `[0, x₀]` and `[x₀, 1)`
  have hcont_left : ContinuousOn
      (fun d : ℝ ↦ cappedDualValue Sge1 (capThresholdTheta d) (phaseTarget d))
      (Set.Icc (0 : ℝ) criticalPhaseX0) := by
    have hc_pair : ContinuousOn (fun d : ℝ ↦ (capThresholdTheta d, phaseTarget d))
        (Set.Icc (0 : ℝ) criticalPhaseX0) :=
      continuousOn_capThresholdTheta.prodMk
        (by unfold phaseTarget; exact (continuous_const.sub continuous_id).continuousOn)
    exact hcont_cap.comp hc_pair fun d hd ↦ by
      obtain ⟨hth0, hth40⟩ := capThresholdTheta_lt_one_div_40 hd
      refine ⟨⟨hth0, by linarith⟩, ?_⟩
      unfold phaseTarget KcapInterval
      exact ⟨by linarith [hd.2, hx0_hi], by linarith [hd.1]⟩
  have hF_star_cont : ContinuousOn F_star (Set.Ico (0 : ℝ) 1) := by
    intro d hd
    by_cases hlt : d < criticalPhaseX0
    · have hmem_nhds : Set.Iio criticalPhaseX0 ∈ nhdsWithin d (Set.Ico (0 : ℝ) 1) :=
        nhdsWithin_le_nhds (Iio_mem_nhds hlt)
      have hc_at : ContinuousWithinAt
          (fun x : ℝ ↦ cappedDualValue Sge1 (capThresholdTheta x) (phaseTarget x))
          (Set.Ico (0 : ℝ) 1) d := by
        have hc1 := hcont_left d ⟨hd.1, hlt.le⟩
        refine Filter.Tendsto.mono_left hc1 (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
        filter_upwards [self_mem_nhdsWithin, hmem_nhds] with x hx_ico hx_lt
        exact ⟨hx_ico.1, hx_lt.le⟩
      exact hc_at.congr_of_eventuallyEq
        (by filter_upwards [hmem_nhds] with x hx; dsimp [F_star]; rw [if_pos hx.le])
        (by dsimp [F_star]; rw [if_pos hlt.le])
    · by_cases hgt : criticalPhaseX0 < d
      · have hmem_nhds : Set.Ioi criticalPhaseX0 ∈ nhdsWithin d (Set.Ico (0 : ℝ) 1) :=
          nhdsWithin_le_nhds (Ioi_mem_nhds hgt)
        exact (hcont_dual_all d hd).congr_of_eventuallyEq
          (by filter_upwards [hmem_nhds] with x hx
              dsimp [F_star]; rw [if_neg (not_le.mpr hx)])
          (by dsimp [F_star]; rw [if_neg (not_le.mpr hgt)])
      · have hd_eq : d = criticalPhaseX0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        subst hd_eq
        rw [Metric.continuousWithinAt_iff]
        intro eps heps
        obtain ⟨r1, hr1_pos, hr1⟩ := Metric.continuousWithinAt_iff.mp
          (hcont_left criticalPhaseX0 ⟨by linarith, le_rfl⟩) eps heps
        obtain ⟨r2, hr2_pos, hr2⟩ := Metric.continuousWithinAt_iff.mp
          (hcont_dual_all criticalPhaseX0 hd) eps heps
        refine ⟨min r1 r2, lt_min hr1_pos hr2_pos, fun x hx hdist ↦ ?_⟩
        dsimp [F_star]
        rw [if_pos le_rfl]
        split_ifs with hx_le
        · exact hr1 ⟨hx.1, hx_le⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
        · rw [heq_at_x0]
          exact hr2 hx (lt_of_lt_of_le hdist (min_le_right _ _))
  have hPsi_cont : ContinuousOn Psi (Set.Ico (0 : ℝ) 1) :=
    (hcont_dual_all.sub hF_star_cont).div_const (4 * Real.log 2)
  -- `Ψ = 0` on `[x₀, 1)`
  have hPsi_zero_ge : ∀ d ∈ Set.Ico criticalPhaseX0 1, Psi d = 0 := by
    intro d hd
    dsimp [Psi, F_star]
    split_ifs with hle
    · have hdeq : d = criticalPhaseX0 := le_antisymm hle hd.1
      subst hdeq; rw [heq_at_x0, sub_self, zero_div]
    · rw [sub_self, zero_div]
  -- `Ψ(0)` formula
  have hPsi_zero_at_0 :
      Psi 0 =
        (dualValue Sge1 (phaseTarget 0) -
          dualValue (shiftSupportOne Sge1) (phaseTarget 0)) / (4 * Real.log 2) := by
    dsimp [Psi, F_star]
    rw [if_pos (by linarith : (0 : ℝ) ≤ criticalPhaseX0), capThresholdTheta_zero,
      cappedDualValue_zero]
    have hdiff_eq : Sge1 \ {1} = shiftSupportOne Sge1 := by
      ext j
      simp only [shiftSupportOne, Sge1, Set.mem_setOf_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      omega
    rw [hdiff_eq]
  -- Strict decrease `StrictAntiOn Psi (Set.Icc 0 criticalPhaseX0)` via exact derivative `< 0` on `(0, x₀)`
  have hPsi_strictAnti : StrictAntiOn Psi (Set.Icc (0 : ℝ) criticalPhaseX0) := by
    have hcont_Icc : ContinuousOn Psi (Set.Icc (0 : ℝ) criticalPhaseX0) :=
      hPsi_cont.mono fun d hd ↦ ⟨hd.1, lt_of_le_of_lt hd.2 (by linarith)⟩
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 criticalPhaseX0) hcont_Icc
    intro d hd_int
    rw [interior_Icc] at hd_int
    exact deriv_boundaryPenaltyPsi_neg_v14 hd_int
  have hPsi_x0 : Psi criticalPhaseX0 = 0 := hPsi_zero_ge criticalPhaseX0 ⟨le_rfl, by linarith⟩
  have hPsi_pos_ico : ∀ d ∈ Set.Ico (0 : ℝ) criticalPhaseX0, 0 < Psi d := fun d hd ↦ by
    rw [← hPsi_x0]
    exact hPsi_strictAnti ⟨hd.1, hd.2.le⟩ ⟨by linarith, le_rfl⟩ hd.2
  exact ⟨hF_star_cont, hPsi_cont, hPsi_strictAnti, hPsi_zero_at_0,
    hPsi_pos_ico 0 ⟨le_rfl, by linarith⟩, hPsi_pos_ico, hPsi_zero_ge⟩

/-!
## 4. Full-Sequence Individual `o(n / (log n)³)` Laws and Explicit Cancellation (`Theorem 9.1(i)–(iii)`)
-/

private theorem dualValue_S0M_le_Sge1_v14 {M' : ℕ} (hM' : 7 ≤ M') {v : ℝ}
    (hv : v ∈ Set.Ioo (2 : ℝ) 5) :
    dualValue (S0M M') v ≤ dualValue Sge1 v := by
  have hm4 := mean_condition (ProfileEntropyS4.mean_tilt_eq fourGaussianScore hv)
  have hS4_sub : S4 ⊆ S0M M' := by
    intro i hi
    simp only [S4, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    simp only [S0M, Set.mem_setOf_eq]
    have : (7 : ℤ) ≤ (M' : ℤ) := by exact_mod_cast hM'
    omega
  have hsub_sge1 : S0M M' ⊆ Sge1 := fun i hi ↦ by
    simp only [S0M, Sge1, Set.mem_setOf_eq] at hi ⊢; exact hi.1
  refine le_ciInf fun l ↦ (ciInf_le (bddBelow_dual hS4_sub hm4) l).trans ?_
  have h1_mem : (1 : ℤ) ∈ S0M M' := by simp [S0M]; omega
  have hZ_pos : 0 < partitionFn (S0M M') l := by
    unfold partitionFn
    rw [tsum_subtype]
    have hle1 := ((summable_gaussWeight l).indicator (S0M M')).le_tsum 1
      (fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ (gaussWeight_pos l _).le) k)
    rw [Set.indicator_of_mem h1_mem] at hle1
    exact lt_of_lt_of_le (gaussWeight_pos l 1) hle1
  have hZ_le : partitionFn (S0M M') l ≤ partitionFn Sge1 l := partitionFn_mono hsub_sge1 l
  linarith [Real.log_le_log hZ_pos hZ_le]

private theorem cappedDualValue_S0M_le_Sge1_v14 {M : ℕ} (hM : 8 ≤ M)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (1 / 20)) {T : ℝ} (hT : T ∈ KcapInterval) :
    cappedDualValue (S0M M) θ T ≤ cappedDualValue Sge1 θ T := by
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds
  have h1m_pos : 0 < 1 - θ := by linarith [hθ.2]
  set v : ℝ := (T - 1) / (1 - θ)
  have hv_ioo : v ∈ Set.Ioo (2 : ℝ) 5 := by
    dsimp [v]
    unfold KcapInterval at hT
    exact ⟨by rw [lt_div_iff₀ h1m_pos]; nlinarith [hθ.1, hθ.2, hT.1, h2lo],
      by rw [div_lt_iff₀ h1m_pos]; nlinarith [hθ.1, hθ.2, hT.2, h2hi]⟩
  have harg : (T - θ) / (1 - θ) = v + 1 := by dsimp [v]; field_simp [h1m_pos.ne']; ring
  have hm4 := mean_condition (ProfileEntropyS4.mean_tilt_eq fourGaussianScore hv_ioo)
  have hS4_sub : S4 ⊆ S0M (M - 1) := by
    intro i hi
    simp only [S4, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    simp only [S0M, Set.mem_setOf_eq]
    have : (7 : ℤ) ≤ ((M - 1 : ℕ) : ℤ) := by exact_mod_cast (show 7 ≤ M - 1 by omega)
    omega
  have hd1 : Sge1 \ {1} = shiftSupportOne Sge1 := by
    ext j; simp only [shiftSupportOne, Sge1, Set.mem_setOf_eq, Set.mem_sdiff,
      Set.mem_singleton_iff]; omega
  have hd2 : S0M M \ {1} = shiftSupportOne (S0M (M - 1)) := by
    ext j; simp only [shiftSupportOne, S0M, Set.mem_setOf_eq, Set.mem_sdiff,
      Set.mem_singleton_iff]
    have : ((M - 1 : ℕ) : ℤ) + 1 = (M : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one, sub_add_cancel]
    omega
  have hsh := dualValue_diff_shiftSupportOne (R := Sge1) (S := S0M (M - 1)) (T := v)
    ⟨1, by simp [Sge1]⟩ ⟨1, by simp [S0M]; omega⟩
    (bddBelow_dual S4_subset_Sge1 hm4)
    (bddBelow_dual hS4_sub hm4)
  have hle_v := dualValue_S0M_le_Sge1_v14 (show 7 ≤ M - 1 by omega) hv_ioo
  unfold cappedDualValue
  rw [hd1, hd2, harg]
  have hle_sh : dualValue (shiftSupportOne (S0M (M - 1))) (v + 1) ≤
      dualValue (shiftSupportOne Sge1) (v + 1) := by linarith
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hle_sh h1m_pos.le)

private theorem individual_bracket_prob_le_four_quasiExpTail_v14
    {n : ℕ} (A_nat : LabeledGraph n → ℕ)
    {k_low k_up : ℕ}
    {eps r_ref r_low r_up D_1 F_st D_low D_up K_sep_tot pad_err : ℝ}
    (hn3 : 3 ≤ n)
    (hr_low : r_low - pad_err ≤ (k_low : ℝ))
    (hr_up : (k_up : ℝ) + universalAllowance n ≤ r_up + pad_err)
    (hsep_low :
      |(r_low - r_ref) - (Real.log 2) ^ 2 / 4 * (D_1 - D_low) *
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 3)| ≤
        K_sep_tot * (n : ℝ) * Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 4)
    (hsep_up :
      |(r_up - r_ref) - (Real.log 2) ^ 2 / 4 * (D_1 - D_up) *
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 3)| ≤
        K_sep_tot * (n : ℝ) * Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 4)
    (hD_sand : D_up ≤ F_st ∧ F_st ≤ D_low)
    (hD_gap : (Real.log 2) ^ 2 / 4 * (D_low - D_up) ≤ 2 * ((Real.log 2) ^ 3 * eps) / 3)
    (herr_small :
      (Real.log (n : ℝ)) ^ 3 / ((Real.log 2) ^ 3 * (n : ℝ)) *
        (K_sep_tot * (n : ℝ) * Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 4 +
          pad_err) ≤ eps / 3)
    (hp_low : (randomGraphMeasure n).real {G : LabeledGraph n | A_nat G ≤ k_low} ≤
      3 * quasiExpTail n)
    (hp_up : (randomGraphMeasure n).real
      {G : LabeledGraph n | (k_up : ℝ) + universalAllowance n < (A_nat G : ℝ)} ≤
      quasiExpTail n) :
    (randomGraphMeasure n).real
        {G : LabeledGraph n |
          eps < |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((A_nat G : ℝ) - r_ref) -
            (D_1 - F_st) / (4 * Real.log 2)|} ≤
      4 * quasiExpTail n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set L : ℝ := Real.log (n : ℝ)
  set ell : ℝ := Real.log L
  set sc : ℝ := L ^ 3 / ((Real.log 2) ^ 3 * (n : ℝ))
  have hsc_pos : 0 < sc := by dsimp [sc]; positivity
  have hsc_eq : (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) = sc := by
    dsimp [sc, L]; rw [Real.logb, div_pow, div_div]
  have hgap_div : (D_low - D_up) / (4 * Real.log 2) ≤ 2 * eps / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have hq24_pos : 0 < (Real.log 2) ^ 2 / 4 := by positivity
    have h1 := (le_div_iff₀' hq24_pos).mpr hD_gap
    refine h1.trans_eq ?_
    field_simp [hq_pos.ne']
  have hsub_bad :
      {G : LabeledGraph n |
        eps < |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((A_nat G : ℝ) - r_ref) -
          (D_1 - F_st) / (4 * Real.log 2)|} ⊆
      {G : LabeledGraph n | A_nat G ≤ k_low} ∪
        {G : LabeledGraph n | (k_up : ℝ) + universalAllowance n < (A_nat G : ℝ)} := by
    intro G hGbad
    by_cases h1 : A_nat G ≤ k_low
    · exact Or.inl h1
    · by_cases h2 : (k_up : ℝ) + universalAllowance n < (A_nat G : ℝ)
      · exact Or.inr h2
      · exfalso
        rw [Set.mem_setOf_eq, hsc_eq] at hGbad
        have hA_ge : (k_low : ℝ) ≤ (A_nat G : ℝ) := Nat.cast_le.mpr (not_le.mp h1).le
        have hA_le : (A_nat G : ℝ) ≤ (k_up : ℝ) + universalAllowance n := not_lt.mp h2
        set E_sep : ℝ := K_sep_tot * (n : ℝ) * ell / L ^ 4
        have hlo_A :
            (Real.log 2) ^ 2 / 4 * (D_1 - D_low) * ((n : ℝ) / L ^ 3) - (E_sep + pad_err) ≤
              (A_nat G : ℝ) - r_ref := by
          linarith only [hA_ge, hr_low, (abs_le.mp hsep_low).1]
        have hhi_A :
            (A_nat G : ℝ) - r_ref ≤
              (Real.log 2) ^ 2 / 4 * (D_1 - D_up) * ((n : ℝ) / L ^ 3) + (E_sep + pad_err) := by
          linarith only [hA_le, hr_up, (abs_le.mp hsep_up).2]
        have hm_lo := mul_le_mul_of_nonneg_left hlo_A hsc_pos.le
        have hm_hi := mul_le_mul_of_nonneg_left hhi_A hsc_pos.le
        have hc_lo :
            sc * ((Real.log 2) ^ 2 / 4 * (D_1 - D_low) * ((n : ℝ) / L ^ 3)) =
              (D_1 - D_low) / (4 * Real.log 2) := by
          dsimp [sc]; field_simp [hq_pos.ne', hn_pos.ne', hL_pos.ne']
        have hc_hi :
            sc * ((Real.log 2) ^ 2 / 4 * (D_1 - D_up) * ((n : ℝ) / L ^ 3)) =
              (D_1 - D_up) / (4 * Real.log 2) := by
          dsimp [sc]; field_simp [hq_pos.ne', hn_pos.ne', hL_pos.ne']
        rw [mul_sub, hc_lo] at hm_lo
        rw [mul_add, hc_hi] at hm_hi
        have hd_lo : -((D_low - D_up) / (4 * Real.log 2)) ≤
            (D_1 - D_low) / (4 * Real.log 2) - (D_1 - F_st) / (4 * Real.log 2) := by
          have h2 : (D_1 - D_low) / (4 * Real.log 2) - (D_1 - F_st) / (4 * Real.log 2) =
              -((D_low - F_st) / (4 * Real.log 2)) := by ring
          rw [h2]
          exact neg_le_neg (div_le_div_of_nonneg_right (by linarith [hD_sand.1, hD_sand.2])
            (by positivity))
        have hd_hi :
            (D_1 - D_up) / (4 * Real.log 2) - (D_1 - F_st) / (4 * Real.log 2) ≤
              (D_low - D_up) / (4 * Real.log 2) := by
          rw [show (D_1 - D_up) / (4 * Real.log 2) - (D_1 - F_st) / (4 * Real.log 2) =
            (F_st - D_up) / (4 * Real.log 2) by ring]
          exact div_le_div_of_nonneg_right (by linarith [hD_sand.1, hD_sand.2]) (by positivity)
        have habs_le :
            |sc * ((A_nat G : ℝ) - r_ref) - (D_1 - F_st) / (4 * Real.log 2)| ≤ eps :=
          abs_le.mpr ⟨by linarith only [hm_lo, hd_lo, hgap_div, herr_small],
            by linarith only [hm_hi, hd_hi, hgap_div, herr_small]⟩
        linarith only [hGbad, habs_le]
  calc (randomGraphMeasure n).real _
      ≤ (randomGraphMeasure n).real {G | A_nat G ≤ k_low} +
          (randomGraphMeasure n).real {G | (k_up : ℝ) + universalAllowance n < (A_nat G : ℝ)} :=
        (measureReal_mono hsub_bad).trans (measureReal_union_le _ _)
    _ ≤ 4 * quasiExpTail n := by linarith only [hp_low, hp_up]

private theorem abs_exp_sub_one_le_exp_one_mul_v14 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1| ≤ Real.exp 1 * |x| := by
  have hx_bds := abs_le.mp hx
  rcases le_total 0 x with hnn | hnp
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hnn)), abs_of_nonneg hnn]
    have h1 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
    have h2 : Real.exp x - 1 = Real.exp x * (1 - Real.exp (-x)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [h2]
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx_bds.2) hnn)
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hnp)), abs_of_nonpos hnp, neg_sub]
    have h1 : 1 - Real.exp x ≤ -x := by linarith [Real.add_one_le_exp x]
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    calc 1 - Real.exp x ≤ 1 * (-x) := by linarith
      _ ≤ Real.exp 1 * (-x) := mul_le_mul_of_nonneg_right he1 (by linarith)

private theorem oscillationOne_supX0_coupl_v14.{u₃}
    (X : ∀ n : ℕ, LabeledGraph n → ℝ)
    (meanX : ℕ → ℝ)
    (hmeanX_zero : Tendsto meanX atTop (nhds 0))
    {Ω : Type u₃} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (G : ∀ m : ℕ, Ω → LabeledGraph m)
    (hMarg : ∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m)
    (hsup_c : ∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
      let SupX : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X m.1 (G m.1 ω) - meanX m.1|
      let S_supX : Set ℝ := {s : ℝ | 0 < s ∧
        Integrable (fun ω ↦ Real.exp ((SupX ω) ^ 2 / s ^ 2)) ℙ ∧
        (∫ ω : Ω, Real.exp ((SupX ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
      (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X m.1 (G m.1 ω) - meanX m.1|)) ∧
        AEStronglyMeasurable SupX ℙ ∧
        S_supX.Nonempty ∧ BddBelow S_supX ∧
        sInf S_supX ≤ 2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) :
    let SupMeanX : ℕ → ℝ := fun n ↦ ⨆ m : {m : ℕ // n ≤ m}, |meanX m.1|
    let SupX0 : ℕ → Ω → ℝ := fun n ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X m.1 (G m.1 ω)|
    let S_supX0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
      Integrable (fun ω ↦ Real.exp ((SupX0 n ω) ^ 2 / s ^ 2)) ℙ ∧
      (∫ ω : Ω, Real.exp ((SupX0 n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
    (∀ {n : ℕ}, 2 ≤ n →
      BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |meanX m.1|) ∧
      (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X m.1 (G m.1 ω)|)) ∧
      AEStronglyMeasurable (SupX0 n) ℙ) ∧
    (∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
      (S_supX0 n).Nonempty ∧ BddBelow (S_supX0 n) ∧
        sInf (S_supX0 n) ≤
          2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
            SupMeanX n / Real.sqrt (Real.log 2)) ∧
    Tendsto (fun n : ℕ ↦ sInf (S_supX0 n)) atTop (nhds 0) ∧
    (∀ {M : ℝ}, 0 ≤ M →
      (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ Real.exp (M * (SupX0 n ω) ^ 2)) ℙ) ∧
        Tendsto (fun n : ℕ ↦ ∫ ω : Ω, Real.exp (M * (SupX0 n ω) ^ 2) ∂ℙ) atTop (nhds 1)) ∧
    (∀ {p : ℝ}, 1 ≤ p →
      (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ (SupX0 n ω) ^ p) ℙ) ∧
        Tendsto (fun n : ℕ ↦ ∫ ω : Ω, (SupX0 n ω) ^ p ∂ℙ) atTop (nhds 0)) := by
  intro SupMeanX SupX0 S_supX0
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have herr_zero : Tendsto (fun m : ℕ ↦ |meanX m|) atTop (nhds 0) := by
    simpa using hmeanX_zero.abs
  have hBddMean_all : ∀ n : ℕ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |meanX m.1|) := by
    intro n
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (herr_zero.eventually (ge_mem_nhds zero_lt_one))
    refine ⟨max 1 (prefixMaxSeq_v14 (fun k ↦ |meanX (n + k)|) M₀), ?_⟩
    rintro _ ⟨⟨m, hmn⟩, rfl⟩
    by_cases hmM : m ≤ n + M₀
    · have h1 := abs_le_prefixMaxSeq_v14 (fun k ↦ |meanX (n + k)|) (show m - n ≤ M₀ by omega)
      rw [Nat.add_sub_of_le hmn, abs_abs] at h1
      exact h1.trans (le_max_right _ _)
    · exact (hM₀ m (by omega)).trans (le_max_left _ _)
  have hSupMean_zero : Tendsto SupMeanX atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro eps heps
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      (herr_zero.eventually (ge_mem_nhds (half_pos heps)))
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hnn : 0 ≤ SupMeanX n := Real.iSup_nonneg fun _ ↦ abs_nonneg _
    have hle : SupMeanX n ≤ eps / 2 := ciSup_le fun ⟨m, hmn⟩ ↦ hN₀ m (hn.trans hmn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith
  have hReg_ge2 : ∀ {n : ℕ}, 2 ≤ n →
      BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |meanX m.1|) ∧
      (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X m.1 (G m.1 ω)|)) ∧
      AEStronglyMeasurable (SupX0 n) ℙ ∧
      (∀ᵐ ω ∂ℙ, 0 ≤ SupX0 n ω ∧ SupX0 n ω ≤
        (⨆ m : {m : ℕ // n ≤ m}, |X m.1 (G m.1 ω) - meanX m.1|) + SupMeanX n) := by
    intro n hn2
    set N_big : ℕ := max n (Nat.ceil (Real.exp 12))
    have hN_12 : Real.exp 12 ≤ (N_big : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right n _)
    obtain ⟨hae_bddN, -, -, -, -⟩ := hsup_c hN_12
    have hae_bdd_center :
        ∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X m.1 (G m.1 ω) - meanX m.1|) := by
      filter_upwards [hae_bddN] with ω ⟨BN, hBN⟩
      refine ⟨max BN (prefixMaxSeq_v14 (fun k ↦ |X (n + k) (G (n + k) ω) - meanX (n + k)|)
        (N_big - n)), ?_⟩
      rintro _ ⟨⟨m, hmn⟩, rfl⟩
      by_cases hmN : m ≤ N_big
      · have h1 := abs_le_prefixMaxSeq_v14
          (fun k ↦ |X (n + k) (G (n + k) ω) - meanX (n + k)|) (show m - n ≤ N_big - n by omega)
        rw [Nat.add_sub_of_le hmn, abs_abs] at h1
        exact h1.trans (le_max_right _ _)
      · exact (hBN ⟨⟨m, by omega⟩, rfl⟩).trans (le_max_left _ _)
    have hae_bdd0 :
        ∀ᵐ ω ∂ℙ,
          BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X m.1 (G m.1 ω)|) ∧
          0 ≤ SupX0 n ω ∧
          SupX0 n ω ≤
            (⨆ m : {m : ℕ // n ≤ m}, |X m.1 (G m.1 ω) - meanX m.1|) + SupMeanX n := by
      filter_upwards [hae_bdd_center] with ω hBddC
      have hpt : ∀ m : {m : ℕ // n ≤ m},
          |X m.1 (G m.1 ω)| ≤
            (⨆ j : {j : ℕ // n ≤ j}, |X j.1 (G j.1 ω) - meanX j.1|) + SupMeanX n := by
        intro m
        have htri : |X m.1 (G m.1 ω)| ≤ |X m.1 (G m.1 ω) - meanX m.1| + |meanX m.1| := by
          simpa using abs_add_le (X m.1 (G m.1 ω) - meanX m.1) (meanX m.1)
        exact htri.trans (add_le_add (le_ciSup hBddC m) (le_ciSup (hBddMean_all n) m))
      have hBddQ : BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X m.1 (G m.1 ω)|) :=
        ⟨_, by rintro _ ⟨m, rfl⟩; exact hpt m⟩
      have hnn : 0 ≤ SupX0 n ω :=
        (abs_nonneg _).trans (le_ciSup hBddQ (⟨n, le_rfl⟩ : {m : ℕ // n ≤ m}))
      exact ⟨hBddQ, hnn, ciSup_le hpt⟩
    let Qk : ℕ → Ω → ℝ := fun k ω ↦ |X (n + k) (G (n + k) ω)|
    have hQk_aem : ∀ k : ℕ, AEMeasurable (Qk k) ℙ := fun k ↦
      (measurable_of_finite (fun H : LabeledGraph (n + k) ↦ |X (n + k) H|)).comp_aemeasurable
        (aemeasurable_of_map_eq_randomGraphMeasure (hMarg (n + k) (by omega)))
    let Qk' : ℕ → Ω → ℝ := fun k ↦ (hQk_aem k).mk (Qk k)
    have hQk'_meas : ∀ k : ℕ, Measurable (Qk' k) := fun k ↦ (hQk_aem k).measurable_mk
    have hQk'_ae : ∀ᵐ ω ∂ℙ, ∀ k : ℕ, Qk' k ω = Qk k ω :=
      ae_all_iff.mpr fun k ↦ (hQk_aem k).ae_eq_mk.symm
    let MQ' : ℕ → Ω → ℝ := fun K ω ↦ prefixMaxSeq_v14 (fun k ↦ Qk' k ω) K
    have hMQ'_meas : ∀ K : ℕ, Measurable (MQ' K) := fun K ↦ measurable_prefixMaxSeq_v14 hQk'_meas K
    have hMQ'_lim : ∀ᵐ ω ∂ℙ, Tendsto (fun K ↦ MQ' K ω) atTop (nhds (SupX0 n ω)) := by
      filter_upwards [hae_bdd0, hQk'_ae] with ω ⟨hBddQ, _⟩ hEq
      have habs_k : ∀ k : ℕ, |Qk' k ω| = Qk k ω := fun k ↦ by
        rw [hEq k]; exact abs_of_nonneg (abs_nonneg _)
      have hle_sup : ∀ K : ℕ, MQ' K ω ≤ SupX0 n ω := fun K ↦
        prefixMaxSeq_le_of_forall_v14 _ K fun j _ ↦ by
          rw [habs_k j]
          exact le_ciSup hBddQ (⟨n + j, Nat.le_add_right n j⟩ : {m : ℕ // n ≤ m})
      have hBddMQ : BddAbove (Set.range fun K : ℕ ↦ MQ' K ω) :=
        ⟨SupX0 n ω, by rintro _ ⟨K, rfl⟩; exact hle_sup K⟩
      have hsup_eq : SupX0 n ω = ⨆ K : ℕ, MQ' K ω := by
        apply le_antisymm
        · refine ciSup_le fun ⟨m, hmn⟩ ↦ ?_
          have h1 : Qk (m - n) ω ≤ MQ' (m - n) ω := by
            rw [← habs_k (m - n)]; exact abs_le_prefixMaxSeq_v14 (fun k ↦ Qk' k ω) le_rfl
          dsimp [Qk] at h1; rw [Nat.add_sub_of_le hmn] at h1
          exact h1.trans (le_ciSup hBddMQ (m - n))
        · exact ciSup_le hle_sup
      rw [hsup_eq]
      exact tendsto_atTop_ciSup (fun a b hab ↦ prefixMaxSeq_mono_v14 _ hab) hBddMQ
    exact ⟨hBddMean_all n, hae_bdd0.mono fun _ h ↦ h.1,
      aestronglyMeasurable_of_tendsto_ae atTop (fun K ↦ (hMQ'_meas K).aestronglyMeasurable) hMQ'_lim,
      hae_bdd0.mono fun _ h ↦ h.2⟩
  have hpsi2_sup : ∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
      (S_supX0 n).Nonempty ∧ BddBelow (S_supX0 n) ∧
        sInf (S_supX0 n) ≤
          2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
            SupMeanX n / Real.sqrt (Real.log 2) := by
    intro n hn12
    have hn2 : 2 ≤ n := by
      have hgt : (2 : ℝ) < (n : ℝ) :=
        lt_of_lt_of_le (lt_trans (by norm_num)
          (lt_trans Real.exp_one_gt_d9 (Real.exp_lt_exp.mpr (by norm_num)))) hn12
      have hlt : 2 < n := by exact_mod_cast hgt
      omega
    obtain ⟨-, -, haesm_0, hdom_0⟩ := hReg_ge2 hn2
    obtain ⟨-, haesm_c, hSc_ne, _, hsInf_c⟩ := hsup_c hn12
    obtain ⟨hconst, hsubadd⟩ := orliczPsi2_const_and_add_le ℙ
    obtain ⟨hSm_ne, _, hSm_eq⟩ := hconst (SupMeanX n)
    set SupC : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X m.1 (G m.1 ω) - meanX m.1|
    let C_fn : Ω → ℝ := fun _ ↦ SupMeanX n
    have hSC_eq :
        {s : ℝ | 0 < s ∧ Integrable (fun ω ↦ Real.exp ((C_fn ω) ^ 2 / s ^ 2)) ℙ ∧
          (∫ ω, Real.exp ((C_fn ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2} =
        {s : ℝ | 0 < s ∧ (∫ _ : Ω, Real.exp ((SupMeanX n) ^ 2 / s ^ 2) ∂ℙ) ≤ 2} := by
      ext s; simp only [Set.mem_setOf_eq, C_fn, integrable_const, true_and]
    obtain ⟨hSsum_ne, _, hSsum_le⟩ := hsubadd haesm_c aestronglyMeasurable_const
      hSc_ne (by rwa [hSC_eq])
    rw [hSC_eq, hSm_eq] at hSsum_le
    have hsub_set :
        {s : ℝ | 0 < s ∧ Integrable (fun ω ↦ Real.exp ((SupC ω + C_fn ω) ^ 2 / s ^ 2)) ℙ ∧
          (∫ ω, Real.exp ((SupC ω + C_fn ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2} ⊆ S_supX0 n := by
      rintro s ⟨hs_pos, hInt_sum, hle2_sum⟩
      have hexp_aem : AEStronglyMeasurable (fun ω ↦ Real.exp ((SupX0 n ω) ^ 2 / s ^ 2)) ℙ :=
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (x ^ 2 / s ^ 2)).comp_aestronglyMeasurable haesm_0
      have hdom_exp : ∀ᵐ ω ∂ℙ,
          Real.exp ((SupX0 n ω) ^ 2 / s ^ 2) ≤ Real.exp ((SupC ω + C_fn ω) ^ 2 / s ^ 2) := by
        filter_upwards [hdom_0] with ω ⟨hnn, hle⟩
        exact Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ hnn hle 2) (sq_nonneg s))
      have hInt0 : Integrable (fun ω ↦ Real.exp ((SupX0 n ω) ^ 2 / s ^ 2)) ℙ :=
        hInt_sum.mono' hexp_aem
          (hdom_exp.mono fun _ h ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact h)
      exact ⟨hs_pos, hInt0, (integral_mono_ae hInt0 hInt_sum hdom_exp).trans hle2_sum⟩
    have hbdd0 : BddBelow (S_supX0 n) := ⟨0, fun s hs ↦ hs.1.le⟩
    have hSM_nn : 0 ≤ SupMeanX n := Real.iSup_nonneg fun _ ↦ abs_nonneg _
    rw [abs_of_nonneg hSM_nn] at hSsum_le
    exact ⟨hSsum_ne.mono hsub_set, hbdd0,
      (csInf_le_csInf hbdd0 hSsum_ne hsub_set).trans (by linarith only [hSsum_le, hsInf_c])⟩
  have hsInf_sup_zero : Tendsto (fun n : ℕ ↦ sInf (S_supX0 n)) atTop (nhds 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦
        2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))
        atTop (nhds 0) := by
      have ho : (fun x : ℝ ↦ (Real.log x) ^ ((7 / 2 : ℝ))) =o[atTop]
          (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) :=
        isLittleO_log_rpow_rpow_atTop (7 / 2 : ℝ) (by norm_num)
      have h0 := ((ho.comp_tendsto tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero).const_mul
        (2 / (Real.log 2) ^ 3)
      rw [mul_zero] at h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (by filter_upwards [eventually_ge_atTop 2] with n hn2
            have hL_nn : 0 ≤ Real.log (n : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
            have hlb_nn : 0 ≤ Real.logb 2 (n : ℝ) := div_nonneg hL_nn hq_pos.le
            positivity)
        (by filter_upwards [eventually_ge_atTop 3] with n hn3
            have hL_pos : 0 < Real.log (n : ℝ) :=
              Real.log_pos (by exact_mod_cast (show 1 < n by omega))
            dsimp only [Function.comp_apply]
            rw [Real.logb, div_pow, Real.sqrt_div hL_pos.le,
              Real.sqrt_eq_rpow (Real.log (n : ℝ)), Real.sqrt_eq_rpow (n : ℝ),
              ← Real.rpow_natCast (Real.log (n : ℝ)) 3]
            have hp : (Real.log (n : ℝ)) ^ ((3 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) =
                (Real.log (n : ℝ)) ^ (7 / 2 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
            refine le_of_eq ?_; rw [← hp]; ring)
    have ht2 : Tendsto (fun n : ℕ ↦ SupMeanX n / Real.sqrt (Real.log 2)) atTop (nhds 0) := by
      simpa using hSupMean_zero.div_const (Real.sqrt (Real.log 2))
    have hsum := ht1.add ht2; rw [add_zero] at hsum
    set N12 : ℕ := Nat.ceil (Real.exp 12)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (by filter_upwards [eventually_ge_atTop N12] with n hn
          have hn12 : Real.exp 12 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
          exact le_csInf (hpsi2_sup hn12).1 fun s hs ↦ hs.1.le)
      (by filter_upwards [eventually_ge_atTop N12] with n hn
          exact (hpsi2_sup ((Nat.le_ceil _).trans (by exact_mod_cast hn))).2.2)
  set N12 : ℕ := max 2 (Nat.ceil (Real.exp 12))
  let Z_sup : ℕ → Ω → ℝ := fun k ↦ if N12 ≤ k then SupX0 k else fun _ ↦ 0
  have hZ_aem : ∀ k : ℕ, AEStronglyMeasurable (Z_sup k) ℙ := by
    intro k; dsimp [Z_sup]; split_ifs with hk
    · exact (hReg_ge2 (le_trans (le_max_left _ _) hk)).2.2.1
    · exact aestronglyMeasurable_const
  have hZ_ne : ∀ᶠ k : ℕ in atTop,
      ({s : ℝ | 0 < s ∧ Integrable (fun ω ↦ Real.exp ((Z_sup k ω) ^ 2 / s ^ 2)) ℙ ∧
        (∫ ω, Real.exp ((Z_sup k ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}).Nonempty := by
    filter_upwards [eventually_ge_atTop N12] with k hk
    simp only [Z_sup, if_pos hk]
    exact (hpsi2_sup ((Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hk))).1
  have hZ_psi2 : Tendsto (fun k : ℕ ↦
      sInf {s : ℝ | 0 < s ∧ Integrable (fun ω ↦ Real.exp ((Z_sup k ω) ^ 2 / s ^ 2)) ℙ ∧
        (∫ ω, Real.exp ((Z_sup k ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}) atTop (nhds 0) :=
    hsInf_sup_zero.congr' (by
      filter_upwards [eventually_ge_atTop N12] with k hk; simp only [Z_sup, if_pos hk]; rfl)
  refine ⟨fun hn2 ↦ ⟨(hReg_ge2 hn2).1, (hReg_ge2 hn2).2.1, (hReg_ge2 hn2).2.2.1⟩,
    hpsi2_sup, hsInf_sup_zero, ?_, ?_⟩
  · intro M hM
    obtain ⟨hIntZ, hLimZ⟩ :=
      tendsto_sqExpMoment_one_of_orliczPsi2_tendsto_zero (fun _ ↦ ℙ) Z_sup hZ_aem hZ_ne hZ_psi2 hM
    refine ⟨?_, hLimZ.congr' ?_⟩
    · filter_upwards [eventually_ge_atTop N12, hIntZ] with k hk hI
      simpa only [Z_sup, if_pos hk] using hI
    · filter_upwards [eventually_ge_atTop N12] with k hk; simp only [Z_sup, if_pos hk]
  · intro p hp
    obtain ⟨hIntZ, hLimZ⟩ :=
      tendsto_lp_zero_of_orliczPsi2_tendsto_zero (fun _ ↦ ℙ) Z_sup hZ_aem hZ_ne hZ_psi2 hp
    refine ⟨?_, hLimZ.congr' ?_⟩
    · filter_upwards [eventually_ge_atTop N12, hIntZ] with k hk hI
      simp only [Z_sup, if_pos hk] at hI
      exact hI.congr (by
        filter_upwards [(hReg_ge2 (le_trans (le_max_left _ _) hk)).2.2.2] with ω ⟨hnn, _⟩
        rw [abs_of_nonneg hnn])
    · filter_upwards [eventually_ge_atTop N12] with k hk
      simp only [Z_sup, if_pos hk]
      refine integral_congr_ae ?_
      filter_upwards [(hReg_ge2 (le_trans (le_max_left _ _) hk)).2.2.2] with ω ⟨hnn, _⟩
      rw [abs_of_nonneg hnn]

private theorem oscillationOne_cgf_mgf_unif_v14
    (X : ∀ n : ℕ, LabeledGraph n → ℝ)
    (meanX : ℕ → ℝ)
    (hmeanX_zero : Tendsto meanX atTop (nhds 0))
    (hcgfX : ∀ {n : ℕ}, 2 ≤ n → ∀ lam : ℝ,
      0 ≤ Real.log (∫ G : LabeledGraph n, Real.exp (lam * X n G) ∂randomGraphMeasure n) -
          lam * meanX n ∧
        Real.log (∫ G : LabeledGraph n, Real.exp (lam * X n G) ∂randomGraphMeasure n) -
          lam * meanX n ≤
        lam ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ)))
    {T : ℝ} (hT : 0 ≤ T) :
    TendstoUniformlyOn
      (fun n t ↦ Real.log (∫ G : LabeledGraph n, Real.exp (t * X n G) ∂randomGraphMeasure n))
      (fun _ ↦ 0) atTop (Set.Icc (-T) T) ∧
    TendstoUniformlyOn
      (fun n t ↦ ∫ G : LabeledGraph n, Real.exp (t * X n G) ∂randomGraphMeasure n)
      (fun _ ↦ 1) atTop (Set.Icc (-T) T) ∧
    Tendsto
      (fun n : ℕ ↦ sSup ((fun t : ℝ ↦
        |Real.log (∫ G : LabeledGraph n, Real.exp (t * X n G) ∂randomGraphMeasure n)|) ''
        Set.Icc (-T) T))
      atTop (nhds 0) ∧
    Tendsto
      (fun n : ℕ ↦ sSup ((fun t : ℝ ↦
        |(∫ G : LabeledGraph n, Real.exp (t * X n G) ∂randomGraphMeasure n) - 1|) ''
        Set.Icc (-T) T))
      atTop (nhds 0) := by
  let errCgf : ℕ → ℝ := fun n ↦
    T * |meanX n| + T ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ))
  have herr_lim : Tendsto errCgf atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ T * |meanX n|) atTop (nhds 0) := by
      simpa using hmeanX_zero.abs.const_mul T
    have h2 : Tendsto (fun n : ℕ ↦ T ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ)))
        atTop (nhds 0) := by
      have ho : (fun x : ℝ ↦ (Real.log x) ^ ((6 : ℕ) : ℝ)) =o[atTop]
          (fun x : ℝ ↦ x ^ (1 : ℝ)) :=
        isLittleO_log_rpow_rpow_atTop ((6 : ℕ) : ℝ) zero_lt_one
      have h0 := ((ho.comp_tendsto tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero).const_mul
        (T ^ 2 / (8 * (Real.log 2) ^ 6))
      rw [mul_zero] at h0
      refine h0.congr fun n ↦ ?_
      change (T ^ 2 / (8 * (Real.log 2) ^ 6)) *
          ((Real.log (n : ℝ)) ^ ((6 : ℕ) : ℝ) / (n : ℝ) ^ (1 : ℝ)) = _
      rw [Real.rpow_natCast, Real.rpow_one, Real.logb, div_pow]; ring
    simpa using h1.add h2
  have hcgf_pt : ∀ {n : ℕ}, 2 ≤ n → ∀ t ∈ Set.Icc (-T) T,
      |Real.log (∫ G : LabeledGraph n, Real.exp (t * X n G) ∂randomGraphMeasure n)| ≤ errCgf n := by
    intro n hn2 t ht
    have ht_abs : |t| ≤ T := abs_le.mpr ht
    have ht_sq : t ^ 2 ≤ T ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
    obtain ⟨hlo, hhi⟩ := hcgfX hn2 t
    have htm_abs : |t * meanX n| ≤ T * |meanX n| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right ht_abs (abs_nonneg _)
    have hquad : t ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ)) ≤
        T ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht_sq (by positivity)) (by positivity)
    obtain ⟨htm_lo, htm_hi⟩ := abs_le.mp htm_abs
    dsimp [errCgf]
    exact abs_le.mpr ⟨by linarith [abs_nonneg (meanX n), hT, hquad], by linarith⟩
  have hmgf_pos : ∀ n : ℕ, ∀ t : ℝ,
      0 < ∫ G : LabeledGraph n, Real.exp (t * X n G) ∂randomGraphMeasure n := by
    intro n t
    by_contra hnp
    have heq0 : (∫ G : LabeledGraph n, Real.exp (t * X n G) ∂randomGraphMeasure n) = 0 :=
      le_antisymm (not_lt.mp hnp) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    rw [integral_fintype Integrable.of_finite] at heq0
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun G _ ↦
      smul_nonneg (measureReal_nonneg) (Real.exp_pos _).le).mp heq0
    have hsum_prob : (∑ G : LabeledGraph n, (randomGraphMeasure n).real {G}) = 1 := by
      have h1 : (∫ _ : LabeledGraph n, (1 : ℝ) ∂randomGraphMeasure n) = 1 := by
        simp [integral_const, probReal_univ]
      rw [integral_fintype Integrable.of_finite] at h1
      simp only [smul_eq_mul, mul_one] at h1
      exact h1
    have hsum0 : (∑ G : LabeledGraph n, (randomGraphMeasure n).real {G}) = 0 := by
      refine Finset.sum_eq_zero fun G hG ↦ ?_
      have hG0 := hall0 G hG
      rw [smul_eq_mul, mul_eq_zero] at hG0
      exact hG0.resolve_right (Real.exp_pos _).ne'
    linarith
  have hmgf_pt : ∀ {n : ℕ}, 2 ≤ n → errCgf n ≤ 1 → ∀ t ∈ Set.Icc (-T) T,
      |(∫ G : LabeledGraph n, Real.exp (t * X n G) ∂randomGraphMeasure n) - 1| ≤
        Real.exp 1 * errCgf n := by
    intro n hn2 herr1 t ht
    have hc := hcgf_pt hn2 t ht
    have hexp_log := Real.exp_log (hmgf_pos n t)
    rw [← hexp_log]
    exact (abs_exp_sub_one_le_exp_one_mul_v14 (hc.trans herr1)).trans
      (mul_le_mul_of_nonneg_left hc (Real.exp_pos 1).le)
  have hIcc_ne : (Set.Icc (-T) T).Nonempty := ⟨0, by linarith, by linarith⟩
  have hunif_cgf : TendstoUniformlyOn
      (fun n t ↦ Real.log (∫ G : LabeledGraph n, Real.exp (t * X n G) ∂randomGraphMeasure n))
      (fun _ ↦ 0) atTop (Set.Icc (-T) T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro eps heps
    filter_upwards [eventually_ge_atTop 2, herr_lim.eventually (gt_mem_nhds heps)] with
      n hn2 herr_n t ht
    rw [Real.dist_eq, zero_sub, abs_neg]
    exact (hcgf_pt hn2 t ht).trans_lt herr_n
  have hunif_mgf : TendstoUniformlyOn
      (fun n t ↦ ∫ G : LabeledGraph n, Real.exp (t * X n G) ∂randomGraphMeasure n)
      (fun _ ↦ 1) atTop (Set.Icc (-T) T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro eps heps
    have heps' : 0 < min 1 (eps / (2 * Real.exp 1)) := lt_min zero_lt_one (by positivity)
    filter_upwards [eventually_ge_atTop 2, herr_lim.eventually (gt_mem_nhds heps')] with
      n hn2 herr_n t ht
    rw [Real.dist_eq, abs_sub_comm]
    have h1 : errCgf n ≤ 1 := herr_n.le.trans (min_le_left _ _)
    have h2 : errCgf n < eps / (2 * Real.exp 1) := herr_n.trans_le (min_le_right _ _)
    have hm := mul_lt_mul_of_pos_left h2 (Real.exp_pos 1)
    have hc : Real.exp 1 * (eps / (2 * Real.exp 1)) = eps / 2 := by
      field_simp [(Real.exp_pos 1).ne']
    exact (hmgf_pt hn2 h1 t ht).trans_lt (by linarith)
  have hsup_cgf : Tendsto
      (fun n : ℕ ↦ sSup ((fun t : ℝ ↦
        |Real.log (∫ G : LabeledGraph n, Real.exp (t * X n G) ∂randomGraphMeasure n)|) ''
        Set.Icc (-T) T))
      atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_lim
      (Eventually.of_forall fun n ↦
        (abs_nonneg _).trans (le_csSup
          ((isCompact_Icc.image (by
            have hc1 : Continuous fun t : ℝ ↦
                ∫ G : LabeledGraph n, Real.exp (t * X n G) ∂randomGraphMeasure n := by
              simp_rw [integral_fintype Integrable.of_finite, smul_eq_mul]
              exact continuous_finsetSum _ fun G _ ↦ continuous_const.mul (by fun_prop)
            exact continuous_abs.comp (hc1.log fun t ↦ (hmgf_pos n t).ne'))).bddAbove)
          ⟨0, ⟨by linarith, by linarith⟩, rfl⟩))
      (by filter_upwards [eventually_ge_atTop 2] with n hn2
          exact csSup_le (hIcc_ne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact hcgf_pt hn2 t ht))
  have hsup_mgf : Tendsto
      (fun n : ℕ ↦ sSup ((fun t : ℝ ↦
        |(∫ G : LabeledGraph n, Real.exp (t * X n G) ∂randomGraphMeasure n) - 1|) ''
        Set.Icc (-T) T))
      atTop (nhds 0) := by
    have herr_e : Tendsto (fun n : ℕ ↦ Real.exp 1 * errCgf n) atTop (nhds 0) := by
      simpa using herr_lim.const_mul (Real.exp 1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_e
      (Eventually.of_forall fun n ↦
        (abs_nonneg _).trans (le_csSup
          ((isCompact_Icc.image (by
            have hc1 : Continuous fun t : ℝ ↦
                ∫ G : LabeledGraph n, Real.exp (t * X n G) ∂randomGraphMeasure n := by
              simp_rw [integral_fintype Integrable.of_finite, smul_eq_mul]
              exact continuous_finsetSum _ fun G _ ↦ continuous_const.mul (by fun_prop)
            exact continuous_abs.comp (hc1.sub continuous_const))).bddAbove)
          ⟨0, ⟨by linarith, by linarith⟩, rfl⟩))
      (by filter_upwards [eventually_ge_atTop 2, herr_lim.eventually (ge_mem_nhds zero_lt_one)] with
            n hn2 herr1
          exact csSup_le (hIcc_ne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact hmgf_pt hn2 herr1 t ht))
  exact ⟨hunif_cgf, hunif_mgf, hsup_cgf, hsup_mgf⟩

private theorem oscillationOne_laws_of_quasiExpTail_v14.{u₁, u₂, u₃}
    (A : ∀ n : ℕ, LabeledGraph n → ℝ)
    (hOsc : ∀ n : ℕ, HasVertexDeletionOscillation (A n) (fun _ ↦ (1 : ℝ≥0)))
    (r c_shift : ℕ → ℝ)
    (htail : ∀ eps : ℝ, 0 < eps →
      (fun n : ℕ ↦ (randomGraphMeasure n).real
        {G : LabeledGraph n |
          eps < |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (A n G - r n) - c_shift n|})
        =O[atTop] quasiExpTail)
    (hbdd_X : ∀ᶠ n : ℕ in atTop, ∀ G : LabeledGraph n,
      |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (A n G - r n) - c_shift n| ≤
        2 * (Real.logb 2 (n : ℝ)) ^ 3) :
    let X : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (A n G - r n) - c_shift n
    let meanX : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X n H ∂randomGraphMeasure n
    let S_X0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
      (∫ G : LabeledGraph n, Real.exp ((X n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
    (∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ᶠ n : ℕ in atTop,
        (randomGraphMeasure n).real {G : LabeledGraph n | eps < |X n G|} ≤
          2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
    (∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ N : ℕ,
        ∀ {Ω : Type u₁} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
          (G : ∀ m : ℕ, Ω → LabeledGraph m),
          (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
          ∀ n ≥ N,
            ℙ.real {ω : Ω | ∃ m ≥ n, eps < |X m (G m ω)|} ≤
              2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
    (∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
      (G : ∀ m : ℕ, Ω → LabeledGraph m),
      (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
      ∀ᵐ ω ∂ℙ, Tendsto (fun n : ℕ ↦ X n (G n ω)) atTop (nhds 0)) ∧
    Tendsto meanX atTop (nhds 0) ∧
    (∀ {n : ℕ}, 2 ≤ n →
      (S_X0 n).Nonempty ∧ BddBelow (S_X0 n) ∧
        sInf (S_X0 n) ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
          |meanX n| / Real.sqrt (Real.log 2)) ∧
    Tendsto (fun n : ℕ ↦ sInf (S_X0 n)) atTop (nhds 0) ∧
    (∀ {Ω : Type u₃} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
      (G : ∀ m : ℕ, Ω → LabeledGraph m),
      (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
      let SupMeanX : ℕ → ℝ := fun n ↦ ⨆ m : {m : ℕ // n ≤ m}, |meanX m.1|
      let SupX0 : ℕ → Ω → ℝ := fun n ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X m.1 (G m.1 ω)|
      let S_supX0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
        Integrable (fun ω ↦ Real.exp ((SupX0 n ω) ^ 2 / s ^ 2)) ℙ ∧
        (∫ ω : Ω, Real.exp ((SupX0 n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
      (∀ {n : ℕ}, 2 ≤ n →
        BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |meanX m.1|) ∧
        (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X m.1 (G m.1 ω)|)) ∧
        AEStronglyMeasurable (SupX0 n) ℙ) ∧
      (∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
        (S_supX0 n).Nonempty ∧ BddBelow (S_supX0 n) ∧
          sInf (S_supX0 n) ≤
            2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
              SupMeanX n / Real.sqrt (Real.log 2)) ∧
      Tendsto (fun n : ℕ ↦ sInf (S_supX0 n)) atTop (nhds 0) ∧
      (∀ {M : ℝ}, 0 ≤ M →
        (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ Real.exp (M * (SupX0 n ω) ^ 2)) ℙ) ∧
          Tendsto (fun n : ℕ ↦ ∫ ω : Ω, Real.exp (M * (SupX0 n ω) ^ 2) ∂ℙ) atTop (nhds 1)) ∧
      (∀ {p : ℝ}, 1 ≤ p →
        (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ (SupX0 n ω) ^ p) ℙ) ∧
          Tendsto (fun n : ℕ ↦ ∫ ω : Ω, (SupX0 n ω) ^ p ∂ℙ) atTop (nhds 0))) ∧
    (∀ {M : ℝ}, 0 ≤ M →
      Tendsto (fun n : ℕ ↦
          ∫ G : LabeledGraph n, Real.exp (M * (X n G) ^ 2) ∂randomGraphMeasure n)
        atTop (nhds 1)) ∧
    (∀ {p : ℝ}, 1 ≤ p →
      Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, |X n G| ^ p ∂randomGraphMeasure n)
        atTop (nhds 0)) ∧
    (∀ {T : ℝ}, 0 ≤ T →
      TendstoUniformlyOn
        (fun n t ↦ Real.log (∫ G : LabeledGraph n, Real.exp (t * X n G) ∂randomGraphMeasure n))
        (fun _ ↦ 0) atTop (Set.Icc (-T) T) ∧
      TendstoUniformlyOn
        (fun n t ↦ ∫ G : LabeledGraph n, Real.exp (t * X n G) ∂randomGraphMeasure n)
        (fun _ ↦ 1) atTop (Set.Icc (-T) T) ∧
      Tendsto
        (fun n : ℕ ↦ sSup ((fun t : ℝ ↦
          |Real.log (∫ G : LabeledGraph n, Real.exp (t * X n G) ∂randomGraphMeasure n)|) ''
          Set.Icc (-T) T))
        atTop (nhds 0) ∧
      Tendsto
        (fun n : ℕ ↦ sSup ((fun t : ℝ ↦
          |(∫ G : LabeledGraph n, Real.exp (t * X n G) ∂randomGraphMeasure n) - 1|) ''
          Set.Icc (-T) T))
        atTop (nhds 0)) := by
  intro X meanX S_X0
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨-, -, -, hcgfX, htailX, -, hpsi2_c, -, -⟩ :=
    oscillationOne_full_concentration_v14.{0} A hOsc r c_shift
  -- 1. First moment `E[|X_n|] → 0`, hence `meanX n → 0`
  have hl1_zero : Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, |X n G| ∂randomGraphMeasure n)
      atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro delta hdelta
    set eps : ℝ := delta / 2
    have heps : 0 < eps := half_pos hdelta
    obtain ⟨C_t, hC_t_pos, hCt_ev⟩ := (htail eps heps).exists_pos
    rw [Asymptotics.IsBigOWith] at hCt_ev
    have ho13 : (fun x : ℝ ↦ (Real.log x) ^ ((13 : ℕ) : ℝ)) =o[atTop]
        (fun x : ℝ ↦ x ^ (1 : ℝ)) :=
      isLittleO_log_rpow_rpow_atTop ((13 : ℕ) : ℝ) zero_lt_one
    have hrem_zero : Tendsto (fun n : ℕ ↦
        (C_t / (Real.log 2) ^ 3) *
          ((Real.log (n : ℝ)) ^ ((13 : ℕ) : ℝ) / (n : ℝ) ^ (1 : ℝ))) atTop (nhds 0) := by
      have h0 := ((ho13.comp_tendsto tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero).const_mul
        (C_t / (Real.log 2) ^ 3)
      rwa [mul_zero] at h0
    filter_upwards [eventually_ge_atTop 3, hbdd_X, hCt_ev,
      hrem_zero.eventually (gt_mem_nhds heps)] with n hn3 hX_ub hCt_n hrem_lt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hq_tail_pos : 0 < quasiExpTail n := by unfold quasiExpTail; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
      Real.norm_eq_abs, abs_of_pos hq_tail_pos] at hCt_n
    let Eset : Set (LabeledGraph n) := {G | eps < |X n G|}
    have hpt : ∀ G : LabeledGraph n,
        |X n G| ≤ eps + Eset.indicator (fun _ ↦ 2 * (Real.logb 2 (n : ℝ)) ^ 3) G := by
      intro G
      by_cases hG : G ∈ Eset
      · rw [Set.indicator_of_mem hG]; linarith [hX_ub G]
      · rw [Set.indicator_of_notMem hG, add_zero]; exact not_lt.mp hG
    have hint_le :
        (∫ G : LabeledGraph n, |X n G| ∂randomGraphMeasure n) ≤
          eps + 2 * (Real.logb 2 (n : ℝ)) ^ 3 * (randomGraphMeasure n).real Eset := by
      calc (∫ G : LabeledGraph n, |X n G| ∂randomGraphMeasure n)
          ≤ ∫ G : LabeledGraph n,
              (eps + Eset.indicator (fun _ ↦ 2 * (Real.logb 2 (n : ℝ)) ^ 3) G)
              ∂randomGraphMeasure n :=
            integral_mono Integrable.of_finite Integrable.of_finite hpt
        _ = eps + 2 * (Real.logb 2 (n : ℝ)) ^ 3 * (randomGraphMeasure n).real Eset := by
            rw [integral_add (integrable_const _) Integrable.of_finite, integral_const,
              probReal_univ, one_smul, integral_indicator_const _ (Set.toFinite _).measurableSet,
              smul_eq_mul, mul_comm]
    have hqexp_le : quasiExpTail n ≤ (Real.log (n : ℝ)) ^ 10 / (2 * (n : ℝ)) := by
      unfold quasiExpTail
      have h1 : 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 10 ≤
          Real.exp (2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 10) := by
        linarith [Real.add_one_le_exp (2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 10)]
      have hmul :
          Real.exp (-2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 10) *
            (2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 10) ≤ 1 := by
        calc Real.exp (-2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 10) *
                (2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 10)
            ≤ Real.exp (-2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 10) *
                Real.exp (2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 10) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      rw [le_div_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left hmul (pow_pos hL_pos 10).le
      have hc : (Real.log (n : ℝ)) ^ 10 *
          (Real.exp (-2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 10) *
            (2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 10)) =
          Real.exp (-2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 10) * (2 * (n : ℝ)) := by
        field_simp [hL_pos.ne']
      linarith
    have hprod_le :
        2 * (Real.logb 2 (n : ℝ)) ^ 3 * (randomGraphMeasure n).real Eset ≤
          (C_t / (Real.log 2) ^ 3) *
            ((Real.log (n : ℝ)) ^ ((13 : ℕ) : ℝ) / (n : ℝ) ^ (1 : ℝ)) := by
      have hlb_nn : 0 ≤ 2 * (Real.logb 2 (n : ℝ)) ^ 3 := by
        rw [Real.logb]; positivity
      calc 2 * (Real.logb 2 (n : ℝ)) ^ 3 * (randomGraphMeasure n).real Eset
          ≤ 2 * (Real.logb 2 (n : ℝ)) ^ 3 * (C_t * ((Real.log (n : ℝ)) ^ 10 / (2 * (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (hCt_n.trans (mul_le_mul_of_nonneg_left hqexp_le hC_t_pos.le)) hlb_nn
        _ = (C_t / (Real.log 2) ^ 3) *
              ((Real.log (n : ℝ)) ^ ((13 : ℕ) : ℝ) / (n : ℝ) ^ (1 : ℝ)) := by
            rw [Real.rpow_natCast, Real.rpow_one, Real.logb, div_pow]
            field_simp [hn_pos.ne', hq_pos.ne']
    have hint_nn : 0 ≤ ∫ G : LabeledGraph n, |X n G| ∂randomGraphMeasure n :=
      integral_nonneg fun _ ↦ abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hint_nn]
    dsimp [eps] at hint_le hrem_lt
    linarith
  have hmeanX_zero : Tendsto meanX atTop (nhds 0) :=
    squeeze_zero_norm (fun n ↦ by
      rw [Real.norm_eq_abs]; exact abs_integral_le_integral_abs) hl1_zero
  -- 2. Single-`n` sub-Gaussian tail `2 exp(-2 ϑ² eps² n / (log₂ n)⁶)`
  have hsubg_single : ∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ᶠ n : ℕ in atTop,
        (randomGraphMeasure n).real {G : LabeledGraph n | eps < |X n G|} ≤
          2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) := by
    intro eps ϑ heps hϑ
    have hrem_pos : 0 < (1 - ϑ) * eps := mul_pos (sub_pos.mpr hϑ.2) heps
    have hmean_small : ∀ᶠ n : ℕ in atTop, |meanX n| ≤ (1 - ϑ) * eps :=
      (hmeanX_zero.abs.eventually (ge_mem_nhds (by rwa [abs_zero] : |0| < (1 - ϑ) * eps)))
    filter_upwards [eventually_ge_atTop 2, hmean_small] with n hn2 hm_le
    set u_thr : ℝ := ϑ * eps
    have hu_nn : 0 ≤ u_thr := mul_nonneg hϑ.1.le heps.le
    have hsub : {G : LabeledGraph n | eps < |X n G|} ⊆
        {G : LabeledGraph n | u_thr ≤ |X n G - meanX n|} := by
      intro G hG
      rw [Set.mem_setOf_eq] at hG ⊢
      have htri : |X n G| ≤ |X n G - meanX n| + |meanX n| := by
        simpa using abs_add_le (X n G - meanX n) (meanX n)
      dsimp [u_thr]; linarith
    refine (measureReal_mono hsub).trans ((htailX hn2 hu_nn).trans_eq ?_)
    dsimp [u_thr]; ring_nf
  -- 3. Coupling-independent `∃ N : ℕ` tail-union bound
  have hsubg_union : ∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ N : ℕ,
        ∀ {Ω : Type u₁} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
          (G : ∀ m : ℕ, Ω → LabeledGraph m),
          (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
          ∀ n ≥ N,
            ℙ.real {ω : Ω | ∃ m ≥ n, eps < |X m (G m ω)|} ≤
              2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) := by
    intro eps ϑ heps hϑ
    have ha_pos : 0 < 4 * eps ^ 2 * (Real.log 2) ^ 6 := by positivity
    obtain ⟨N_u, hN_u⟩ := eventually_coupling_tailUnion_of_subgaussian_marginals
      (fun m ↦ {H : LabeledGraph m | eps < |X m H|}) ha_pos
      (fun {ϑ₁} hϑ₁ ↦ by
        filter_upwards [eventually_ge_atTop 2, hsubg_single heps hϑ₁] with m hm2 hm_tail
        have hL_pos : 0 < Real.log (m : ℝ) :=
          Real.log_pos (by exact_mod_cast (show 1 < m by omega))
        have hrw : -2 * ϑ₁ ^ 2 * eps ^ 2 * (m : ℝ) / (Real.logb 2 (m : ℝ)) ^ 6 =
            -ϑ₁ ^ 2 * (4 * eps ^ 2 * (Real.log 2) ^ 6) * (m : ℝ) / (2 * (Real.log (m : ℝ)) ^ 6) := by
          rw [Real.logb, div_pow]; field_simp [hL_pos.ne', hq_pos.ne']; ring
        rwa [hrw] at hm_tail)
      hϑ
    refine ⟨max 2 N_u, ?_⟩
    intro Ω _ ℙ _ G hMarg n hn
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hn_Nu : N_u ≤ n := le_trans (le_max_right _ _) hn
    have hbound := hN_u ℙ G hMarg n hn_Nu
    have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hrw : -2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6 =
        -ϑ ^ 2 * (4 * eps ^ 2 * (Real.log 2) ^ 6) * (n : ℝ) / (2 * (Real.log (n : ℝ)) ^ 6) := by
      rw [Real.logb, div_pow]; field_simp [hL_pos.ne', hq_pos.ne']; ring
    rwa [← hrw] at hbound
  -- 4. Almost-sure convergence `X_n → 0` under every coupling (`u₂`)
  have hae_zero : ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
      (G : ∀ m : ℕ, Ω → LabeledGraph m),
      (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
      ∀ᵐ ω ∂ℙ, Tendsto (fun n : ℕ ↦ X n (G n ω)) atTop (nhds 0) := by
    intro Ω _ ℙ _ G hMarg
    have hall : ∀ᵐ ω ∂ℙ, ∀ r_idx : ℕ, ∀ᶠ m : ℕ in atTop,
        |X m (G m ω)| ≤ 1 / ((r_idx : ℝ) + 1) := by
      rw [ae_all_iff]
      intro r_idx
      set eps_r : ℝ := 1 / ((r_idx : ℝ) + 1)
      have heps_r : 0 < eps_r := by dsimp [eps_r]; positivity
      have ha_pos : 0 < 4 * eps_r ^ 2 * (Real.log 2) ^ 6 := by positivity
      obtain ⟨N_u, hN_u⟩ := eventually_coupling_tailUnion_of_subgaussian_marginals
        (fun m ↦ {H : LabeledGraph m | eps_r < |X m H|}) ha_pos
        (fun {ϑ₁} hϑ₁ ↦ by
          filter_upwards [eventually_ge_atTop 2, hsubg_single heps_r hϑ₁] with m hm2 hm_tail
          have hL_pos : 0 < Real.log (m : ℝ) :=
            Real.log_pos (by exact_mod_cast (show 1 < m by omega))
          have hrw : -2 * ϑ₁ ^ 2 * eps_r ^ 2 * (m : ℝ) / (Real.logb 2 (m : ℝ)) ^ 6 =
              -ϑ₁ ^ 2 * (4 * eps_r ^ 2 * (Real.log 2) ^ 6) * (m : ℝ) /
                (2 * (Real.log (m : ℝ)) ^ 6) := by
            rw [Real.logb, div_pow]; field_simp [hL_pos.ne', hq_pos.ne']; ring
          rwa [hrw] at hm_tail)
        (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
      have hunion_r : ∀ᶠ n : ℕ in atTop,
          ℙ.real {ω : Ω | ∃ m ≥ n, ω ∈ {ω' : Ω | eps_r < |X m (G m ω')|}} ≤
            2 * Real.exp (-((1 / 2 : ℝ) ^ 2 * (4 * eps_r ^ 2 * (Real.log 2) ^ 6) / 2) *
              (n : ℝ) / (Real.log (n : ℝ)) ^ 6) := by
        filter_upwards [eventually_ge_atTop N_u] with n hn_Nu
        refine (hN_u ℙ G hMarg n hn_Nu).trans_eq ?_
        congr 2; ring
      have hae_r := ae_eventually_notMem_of_tailUnion_tendsto_zero_v14 ℙ hunion_r
        ((summable_subgaussianGapTail (c := (1 / 2 : ℝ) ^ 2 * (4 * eps_r ^ 2 * (Real.log 2) ^ 6) /
          (2 * (Real.log 2) ^ 6)) (by positivity)).mul_left 2 |>.tendsto_atTop_zero.congr' (by
            filter_upwards [eventually_ge_atTop 2] with n hn2
            have hL_pos : 0 < Real.log (n : ℝ) :=
              Real.log_pos (by exact_mod_cast (show 1 < n by omega))
            congr 2; rw [Real.logb, div_pow]; field_simp [hL_pos.ne', hq_pos.ne']))
      filter_upwards [hae_r] with ω hω
      filter_upwards [hω] with m hm
      exact not_lt.mp hm
    filter_upwards [hall] with ω hω
    rw [Metric.tendsto_nhds]
    intro delta hdelta
    obtain ⟨r_idx, hr_idx⟩ := exists_nat_one_div_lt hdelta
    filter_upwards [hω r_idx] with m hm
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt hm hr_idx
  -- 5. Marginal Orlicz `ψ₂` bound, `‖X_n‖_{ψ₂} → 0`, `E[exp(M X_n²)] → 1`, and `E[|X_n|^p] → 0`
  have hpsi2_X0 : ∀ {n : ℕ}, 2 ≤ n →
      (S_X0 n).Nonempty ∧ BddBelow (S_X0 n) ∧
        sInf (S_X0 n) ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
          |meanX n| / Real.sqrt (Real.log 2) := by
    intro n hn2
    obtain ⟨hconst, hsubadd⟩ := orliczPsi2_const_and_add_le (randomGraphMeasure n)
    obtain ⟨-, ⟨hSc_ne, _, hSc_ub⟩⟩ := hpsi2_c hn2
    obtain ⟨hSm_ne, _, hSm_eq⟩ := hconst (meanX n)
    let Xc : LabeledGraph n → ℝ := fun G ↦ X n G - meanX n
    let Xm : LabeledGraph n → ℝ := fun _ ↦ meanX n
    have hSXc :
        {s : ℝ | 0 < s ∧ Integrable (fun G ↦ Real.exp ((Xc G) ^ 2 / s ^ 2)) (randomGraphMeasure n) ∧
          (∫ G, Real.exp ((Xc G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} =
        {s : ℝ | 0 < s ∧
          (∫ G, Real.exp ((X n G - meanX n) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} := by
      ext s; simp only [Set.mem_setOf_eq, Xc, Integrable.of_finite, true_and]
    have hSXm :
        {s : ℝ | 0 < s ∧ Integrable (fun G ↦ Real.exp ((Xm G) ^ 2 / s ^ 2)) (randomGraphMeasure n) ∧
          (∫ G, Real.exp ((Xm G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} =
        {s : ℝ | 0 < s ∧
          (∫ _ : LabeledGraph n, Real.exp ((meanX n) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} := by
      ext s; simp only [Set.mem_setOf_eq, Xm, Integrable.of_finite, true_and]
    have hSsum :
        {s : ℝ | 0 < s ∧
          Integrable (fun G ↦ Real.exp ((Xc G + Xm G) ^ 2 / s ^ 2)) (randomGraphMeasure n) ∧
          (∫ G, Real.exp ((Xc G + Xm G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} = S_X0 n := by
      ext s
      have hadd : ∀ G, Xc G + Xm G = X n G := fun G ↦ by dsimp [Xc, Xm]; ring
      simp only [Set.mem_setOf_eq, S_X0, hadd, Integrable.of_finite, true_and]
    have htri := hsubadd
      (Integrable.of_finite : Integrable Xc (randomGraphMeasure n)).aestronglyMeasurable
      aestronglyMeasurable_const
      (by rwa [hSXc]) (by rwa [hSXm])
    rw [hSXc, hSXm, hSsum, hSm_eq] at htri
    exact ⟨htri.1, htri.2.1, by linarith [htri.2.2, hSc_ub]⟩
  have hpsi2_X0_zero : Tendsto (fun n : ℕ ↦ sInf (S_X0 n)) atTop (nhds 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦
        Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
      have ho : (fun x : ℝ ↦ (Real.log x) ^ ((3 : ℕ) : ℝ)) =o[atTop]
          (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) :=
        isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ) (by norm_num)
      have h0 := ((ho.comp_tendsto tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero).const_mul
        (Real.sqrt (2 / 3) / (Real.log 2) ^ 3)
      rw [mul_zero] at h0
      refine h0.congr fun n ↦ ?_
      change (Real.sqrt (2 / 3) / (Real.log 2) ^ 3) *
          ((Real.log (n : ℝ)) ^ ((3 : ℕ) : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) = _
      rw [Real.rpow_natCast, Real.logb, div_pow, ← Real.sqrt_eq_rpow]; ring
    have ht2 : Tendsto (fun n : ℕ ↦ |meanX n| / Real.sqrt (Real.log 2)) atTop (nhds 0) := by
      simpa using hmeanX_zero.abs.div_const (Real.sqrt (Real.log 2))
    have hsum := ht1.add ht2; rw [add_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (by filter_upwards [eventually_ge_atTop 2] with n hn2
          exact le_csInf (hpsi2_X0 hn2).1 fun s hs ↦ hs.1.le)
      (by filter_upwards [eventually_ge_atTop 2] with n hn2; exact (hpsi2_X0 hn2).2.2)
  have hS_X0_int : ∀ n : ℕ,
      {s : ℝ | 0 < s ∧
        Integrable (fun G : LabeledGraph n ↦ Real.exp ((X n G) ^ 2 / s ^ 2))
          (randomGraphMeasure n) ∧
        (∫ G : LabeledGraph n, Real.exp ((X n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} =
      S_X0 n := by
    intro n; ext s; simp only [S_X0, Set.mem_setOf_eq, Integrable.of_finite, true_and]
  have hsqExp_marg : ∀ {M : ℝ}, 0 ≤ M →
      Tendsto (fun n : ℕ ↦
          ∫ G : LabeledGraph n, Real.exp (M * (X n G) ^ 2) ∂randomGraphMeasure n)
        atTop (nhds 1) := fun hM ↦
    (tendsto_sqExpMoment_one_of_orliczPsi2_tendsto_zero
      (Ω := fun n ↦ LabeledGraph n) (ℙ := fun n ↦ randomGraphMeasure n) (Z := X)
      (fun n ↦ (Integrable.of_finite : Integrable (X n) (randomGraphMeasure n)).aestronglyMeasurable)
      (by filter_upwards [eventually_ge_atTop 2] with n hn2; rw [hS_X0_int n]; exact (hpsi2_X0 hn2).1)
      (by simpa only [hS_X0_int] using hpsi2_X0_zero) hM).2
  have hlp_marg : ∀ {p : ℝ}, 1 ≤ p →
      Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, |X n G| ^ p ∂randomGraphMeasure n)
        atTop (nhds 0) := fun hp ↦
    (tendsto_lp_zero_of_orliczPsi2_tendsto_zero
      (Ω := fun n ↦ LabeledGraph n) (ℙ := fun n ↦ randomGraphMeasure n) (Z := X)
      (fun n ↦ (Integrable.of_finite : Integrable (X n) (randomGraphMeasure n)).aestronglyMeasurable)
      (by filter_upwards [eventually_ge_atTop 2] with n hn2; rw [hS_X0_int n]; exact (hpsi2_X0 hn2).1)
      (by simpa only [hS_X0_int] using hpsi2_X0_zero) hp).2
  -- 6. Running-supremum `SupX0` Orlicz `ψ₂`, square-exponential, and `L^p` convergence (`u₃`)
  have hsup_coupl : ∀ {Ω : Type u₃} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
      (G : ∀ m : ℕ, Ω → LabeledGraph m),
      (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
      let SupMeanX : ℕ → ℝ := fun n ↦ ⨆ m : {m : ℕ // n ≤ m}, |meanX m.1|
      let SupX0 : ℕ → Ω → ℝ := fun n ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X m.1 (G m.1 ω)|
      let S_supX0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
        Integrable (fun ω ↦ Real.exp ((SupX0 n ω) ^ 2 / s ^ 2)) ℙ ∧
        (∫ ω : Ω, Real.exp ((SupX0 n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
      (∀ {n : ℕ}, 2 ≤ n →
        BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |meanX m.1|) ∧
        (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X m.1 (G m.1 ω)|)) ∧
        AEStronglyMeasurable (SupX0 n) ℙ) ∧
      (∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
        (S_supX0 n).Nonempty ∧ BddBelow (S_supX0 n) ∧
          sInf (S_supX0 n) ≤
            2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
              SupMeanX n / Real.sqrt (Real.log 2)) ∧
      Tendsto (fun n : ℕ ↦ sInf (S_supX0 n)) atTop (nhds 0) ∧
      (∀ {M : ℝ}, 0 ≤ M →
        (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ Real.exp (M * (SupX0 n ω) ^ 2)) ℙ) ∧
          Tendsto (fun n : ℕ ↦ ∫ ω : Ω, Real.exp (M * (SupX0 n ω) ^ 2) ∂ℙ) atTop (nhds 1)) ∧
      (∀ {p : ℝ}, 1 ≤ p →
        (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ (SupX0 n ω) ^ p) ℙ) ∧
          Tendsto (fun n : ℕ ↦ ∫ ω : Ω, (SupX0 n ω) ^ p ∂ℙ) atTop (nhds 0)) := by
    intro Ω _ ℙ _ G hMarg
    obtain ⟨hsup_c_u3, -, -⟩ :=
      (oscillationOne_full_concentration_v14.{u₃} A hOsc r c_shift).2.2.2.2.2.2.2.2 ℙ G hMarg
    exact oscillationOne_supX0_coupl_v14 X meanX hmeanX_zero ℙ G hMarg hsup_c_u3
  exact ⟨hsubg_single, hsubg_union, hae_zero, hmeanX_zero, hpsi2_X0, hpsi2_X0_zero,
    hsup_coupl, hsqExp_marg, hlp_marg,
    fun hT ↦ oscillationOne_cgf_mgf_unif_v14 X meanX hmeanX_zero hcgfX hT⟩

private theorem individualLaws_err_small_ev_v14 {eps K_sep : ℝ}
    (heps : 0 < eps) (_hK : 0 < K_sep) :
    ∀ᶠ n : ℕ in atTop,
      let pad_err : ℝ :=
        (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 3 / (Real.log (n : ℝ)) ^ 4 +
          8 * universalShift n + Real.log (n : ℝ) + 20
      (Real.log (n : ℝ)) ^ 3 / ((Real.log 2) ^ 3 * (n : ℝ)) *
        ((2 * K_sep) * (n : ℝ) * Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 4 +
          pad_err) ≤ eps / 3 := by
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ho_w3 : (fun x : ℝ ↦ (Real.log x) ^ ((3 : ℕ) : ℝ)) =o[atTop] (fun x : ℝ ↦ x ^ (1 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ) zero_lt_one
  set c_small : ℝ := (Real.log 2) ^ 3 * eps / (18 * (2 * K_sep + 2))
  have hbw := (ho_w3.comp_tendsto tendsto_logOrder_atTop).bound
    (show 0 < c_small from div_pos (mul_pos (pow_pos hq_pos 3) heps) (by positivity))
  have ho_L4 : (fun x : ℝ ↦ (Real.log x) ^ ((4 : ℕ) : ℝ)) =o[atTop] (fun x : ℝ ↦ x ^ (1 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop ((4 : ℕ) : ℝ) zero_lt_one
  set c_L4 : ℝ := (Real.log 2) ^ 3 * eps / 126
  have hbL4 := (ho_L4.comp_tendsto tendsto_natCast_atTop_atTop).bound
    (show 0 < c_L4 from div_pos (mul_pos (pow_pos hq_pos 3) heps) (by norm_num))
  set L_thresh : ℝ := max 20 (Real.sqrt (144 / ((Real.log 2) ^ 3 * eps)) + 1)
  filter_upwards [eventually_ge_atTop 4,
    tendsto_logOrder_atTop.eventually_ge_atTop L_thresh,
    tendsto_logLogOrder_atTop.eventually_ge_atTop 1,
    hbw, hbL4] with n hn4 hLbig hw1 hbw_n hbL4_n
  intro pad_err
  dsimp [logOrder] at hLbig
  set L : ℝ := Real.log (n : ℝ)
  set ell : ℝ := Real.log L
  have hL20 : 20 ≤ L := (le_max_left _ _).trans hLbig
  have hL_pos : 0 < L := by linarith only [hL20]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hell1 : 1 ≤ ell := by dsimp [ell, L]; unfold logLogOrder logOrder at hw1; exact hw1
  have hell_pos : 0 < ell := lt_of_lt_of_le zero_lt_one hell1
  dsimp only [Function.comp_apply] at hbw_n hbL4_n
  change ‖ell ^ ((3 : ℕ) : ℝ)‖ ≤ c_small * ‖L ^ (1 : ℝ)‖ at hbw_n
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs, abs_of_pos (pow_pos hell_pos 3),
    Real.norm_eq_abs, abs_of_pos hL_pos] at hbw_n
  change ‖L ^ ((4 : ℕ) : ℝ)‖ ≤ c_L4 * ‖(n : ℝ) ^ (1 : ℝ)‖ at hbL4_n
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs, abs_of_pos (pow_pos hL_pos 4),
    Real.norm_eq_abs, abs_of_pos hn_pos] at hbL4_n
  have hell_le3 : ell ≤ ell ^ 3 := by simpa using pow_le_pow_right₀ hell1 (by omega : 1 ≤ 3)
  have hb1 : L ^ 3 / ((Real.log 2) ^ 3 * (n : ℝ)) *
      ((2 * K_sep) * (n : ℝ) * ell / L ^ 4 + (n : ℝ) * ell ^ 3 / L ^ 4) ≤ eps / 9 := by
    have h1 : (2 * K_sep) * (n : ℝ) * ell / L ^ 4 + (n : ℝ) * ell ^ 3 / L ^ 4 ≤
        (2 * K_sep + 2) * (n : ℝ) * ell ^ 3 / L ^ 4 := by
      have hm := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hell_le3 (by positivity : 0 ≤ 2 * K_sep * (n : ℝ)))
        (pow_pos hL_pos 4).le
      have hnn_e3 : 0 ≤ (n : ℝ) * ell ^ 3 / L ^ 4 := by positivity
      linarith [hm, hnn_e3, show (2 * K_sep + 2) * (n : ℝ) * ell ^ 3 / L ^ 4 =
        2 * K_sep * (n : ℝ) * ell ^ 3 / L ^ 4 + 2 * ((n : ℝ) * ell ^ 3 / L ^ 4) by ring]
    calc L ^ 3 / ((Real.log 2) ^ 3 * (n : ℝ)) *
            ((2 * K_sep) * (n : ℝ) * ell / L ^ 4 + (n : ℝ) * ell ^ 3 / L ^ 4)
        ≤ L ^ 3 / ((Real.log 2) ^ 3 * (n : ℝ)) *
            ((2 * K_sep + 2) * (n : ℝ) * ell ^ 3 / L ^ 4) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 * K_sep + 2) / (Real.log 2) ^ 3 * (ell ^ 3 / L) := by
          field_simp [hq_pos.ne', hn_pos.ne', hL_pos.ne']
      _ ≤ (2 * K_sep + 2) / (Real.log 2) ^ 3 * c_small :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hL_pos).mpr hbw_n) (by positivity)
      _ = eps / 18 := by
          dsimp [c_small]; field_simp [hq_pos.ne', (show (0 : ℝ) < 2 * K_sep + 2 by positivity).ne']
      _ ≤ eps / 9 := by linarith only [heps]
  have hb2 : L ^ 3 / ((Real.log 2) ^ 3 * (n : ℝ)) * (8 * universalShift n) ≤ eps / 9 := by
    have hL_sq : 144 / ((Real.log 2) ^ 3 * eps) ≤ L ^ 2 := by
      have hsr : Real.sqrt (144 / ((Real.log 2) ^ 3 * eps)) ≤ L := by
        have := (le_max_right 20 _).trans hLbig; linarith only [this]
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsr 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hrew : L ^ 3 / ((Real.log 2) ^ 3 * (n : ℝ)) * (8 * universalShift n) =
        8 / ((Real.log 2) ^ 3 * L ^ 2) := by
      unfold universalShift; dsimp [L] at *; field_simp [hq_pos.ne', hn_pos.ne', hL_pos.ne']
    rw [hrew, div_le_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_left hL_sq
      (show (0 : ℝ) ≤ eps / 9 * (Real.log 2) ^ 3 by positivity)
    have hc : eps / 9 * (Real.log 2) ^ 3 * (144 / ((Real.log 2) ^ 3 * eps)) = 16 := by
      field_simp [hq_pos.ne', heps.ne']; norm_num
    linarith [hm, hc, show eps / 9 * ((Real.log 2) ^ 3 * L ^ 2) =
      eps / 9 * (Real.log 2) ^ 3 * L ^ 2 by ring]
  have hb3 : L ^ 3 / ((Real.log 2) ^ 3 * (n : ℝ)) * (L + 20) ≤ eps / 9 := by
    have h20 : L + 20 ≤ 4 * L := by linarith only [hL20]
    calc L ^ 3 / ((Real.log 2) ^ 3 * (n : ℝ)) * (L + 20)
        ≤ L ^ 3 / ((Real.log 2) ^ 3 * (n : ℝ)) * (4 * L) :=
          mul_le_mul_of_nonneg_left h20 (by positivity)
      _ = 4 / (Real.log 2) ^ 3 * (L ^ 4 / (n : ℝ)) := by ring
      _ ≤ 4 / (Real.log 2) ^ 3 * c_L4 :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hn_pos).mpr hbL4_n) (by positivity)
      _ = 4 * eps / 126 := by dsimp [c_L4]; field_simp [hq_pos.ne']
      _ ≤ eps / 9 := by linarith only [heps]
  have hsplit :
      L ^ 3 / ((Real.log 2) ^ 3 * (n : ℝ)) * ((2 * K_sep) * (n : ℝ) * ell / L ^ 4 + pad_err) =
      L ^ 3 / ((Real.log 2) ^ 3 * (n : ℝ)) *
          ((2 * K_sep) * (n : ℝ) * ell / L ^ 4 + (n : ℝ) * ell ^ 3 / L ^ 4) +
        L ^ 3 / ((Real.log 2) ^ 3 * (n : ℝ)) * (8 * universalShift n) +
        L ^ 3 / ((Real.log 2) ^ 3 * (n : ℝ)) * (L + 20) := by
    dsimp [pad_err, L, ell]; ring
  linarith only [hsplit, hb1, hb2, hb3]

private theorem individualLaws_corr_and_mu_ev_v14 (C_all : ℝ) :
    (∀ᶠ n : ℕ in atTop,
      0 ≤ logLogOrder n * phaseRootGapRadius n ∧
      ∀ r ∈ Set.Icc (phaseRootCenter n - C_all * logLogOrder n * phaseRootGapRadius n)
                    (phaseRootCenter n + C_all * logLogOrder n * phaseRootGapRadius n),
        0 ≤ r) ∧
    (∀ᶠ n : ℕ in atTop,
      mu n (phaseNat n + 1) ≤ universalShift n ∧
        (phaseDelta n ≤ deltaStar → mu n (phaseNat n) ≤ universalShift n)) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_phaseRoot_domain_pos_and_target_corridor,
      eventually_logOrder_le_phaseNat_and_phaseNat_le_four_logOrder,
      tendsto_logOrder_atTop.eventually_ge_atTop (max 4 (C_all + 1)),
      tendsto_logLogOrder_atTop.eventually_ge_atTop 1] with n hcenterDom hPh hLbig hw1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hcenterDom.1.1)
    have hs0_pos : 0 < phaseRootCenter n := div_pos hn_pos hcenterDom.2.1
    have hL_ge4 : 4 ≤ logOrder n := (le_max_left _ _).trans hLbig
    have hL_geC : C_all + 1 ≤ logOrder n := (le_max_right _ _).trans hLbig
    have hL_pos : 0 < logOrder n := by linarith only [hL_ge4]
    have hw_le_L : logLogOrder n ≤ logOrder n := by
      unfold logLogOrder; exact (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
    have hprod_le : C_all * logLogOrder n ≤ (phaseNat n : ℝ) ^ 2 := by
      calc C_all * logLogOrder n
          ≤ logOrder n * logOrder n :=
            mul_le_mul (by linarith only [hL_geC]) hw_le_L (by linarith only [hw1]) hL_pos.le
        _ = (logOrder n) ^ 2 := (sq _).symm
        _ ≤ (phaseNat n : ℝ) ^ 2 := pow_le_pow_left₀ hL_pos.le hPh.1 2
    have ha_sq_pos : 0 < (phaseNat n : ℝ) ^ 2 := sq_pos_of_pos (lt_of_lt_of_le hL_pos hPh.1)
    have hgap_nn : 0 ≤ logLogOrder n * phaseRootGapRadius n := by
      unfold phaseRootGapRadius
      exact mul_nonneg (by linarith only [hw1]) (div_nonneg hs0_pos.le ha_sq_pos.le)
    refine ⟨hgap_nn, fun r hr ↦ ?_⟩
    have hsub_le : C_all * logLogOrder n * phaseRootGapRadius n ≤ phaseRootCenter n := by
      unfold phaseRootGapRadius
      calc C_all * logLogOrder n * (phaseRootCenter n / (phaseNat n : ℝ) ^ 2)
          = (C_all * logLogOrder n / (phaseNat n : ℝ) ^ 2) * phaseRootCenter n := by ring
        _ ≤ 1 * phaseRootCenter n :=
            mul_le_mul_of_nonneg_right ((div_le_one ha_sq_pos).mpr hprod_le) hs0_pos.le
        _ = phaseRootCenter n := one_mul _
    linarith only [hr.1, hsub_le]
  · obtain ⟨C₂, _, hC₂_pos, _, hmu_ev⟩ := exists_uniform_phaseExpansion_and_adjacent_bounds
    have hsucc_small : ∀ᶠ n : ℕ in atTop,
        C₂ * (Real.log (n : ℝ)) ^ (2 / q - 1 / 2 + 5 : ℝ) ≤ (n : ℝ) := by
      have ho := isLittleO_log_rpow_rpow_atTop (2 / q - 1 / 2 + 5 : ℝ) zero_lt_one
      filter_upwards [(ho.comp_tendsto tendsto_natCast_atTop_atTop).bound
        (inv_pos.mpr hC₂_pos), eventually_gt_atTop 2] with n hn hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      dsimp only [Function.comp_apply] at hn
      rw [Real.rpow_one, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL_pos _),
        Real.norm_eq_abs, abs_of_pos hn_pos] at hn
      have hm := mul_le_mul_of_nonneg_left hn hC₂_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hC₂_pos.ne', one_mul] at hm
    have hL5_small : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 5 ≤ Real.sqrt (n : ℝ) := by
      have ho := isLittleO_log_rpow_rpow_atTop ((5 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
      filter_upwards [(ho.comp_tendsto tendsto_natCast_atTop_atTop).bound zero_lt_one,
        eventually_gt_atTop 2] with n hn hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      dsimp only [Function.comp_apply] at hn
      rwa [Real.rpow_natCast, Real.norm_eq_abs, abs_of_pos (pow_pos hL_pos 5), Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hn_pos _), one_mul, ← Real.sqrt_eq_rpow] at hn
    have hll_small : ∀ᶠ n : ℕ in atTop,
        (2 / q) * logLogOrder n + C₂ ≤ (1 / 4 : ℝ) * logOrder n := by
      have hb := logLogOrder_isLittleO_logOrder.bound
        (show (0 : ℝ) < (1 / 8) / (2 / q) by have := q_pos; positivity)
      filter_upwards [hb, tendsto_logOrder_atTop.eventually_ge_atTop (8 * C₂ + 16),
        tendsto_logLogOrder_atTop.eventually_gt_atTop 0] with n h1 hL hll
      have hL_pos : 0 < logOrder n := by linarith
      rw [Real.norm_eq_abs, abs_of_pos hll, Real.norm_eq_abs, abs_of_pos hL_pos] at h1
      have hm := mul_le_mul_of_nonneg_left h1 (div_pos two_pos q_pos).le
      have hc : (2 / q) * ((1 / 8) / (2 / q) * logOrder n) = (1 / 8 : ℝ) * logOrder n := by
        field_simp [q_pos.ne']
      rw [hc] at hm; linarith
    filter_upwards [hmu_ev, hsucc_small, hL5_small, hll_small,
      tendsto_logOrder_atTop.eventually_ge_atTop 16, eventually_gt_atTop 2] with
      n hmu hsucc hL5 hll hL16 hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    refine ⟨?_, ?_⟩
    · unfold universalShift
      rw [le_div_iff₀ (pow_pos hL_pos 5)]
      calc mu n (phaseNat n + 1) * (Real.log (n : ℝ)) ^ 5
          ≤ (C₂ * (logOrder n) ^ (2 / q - 1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ 5 :=
            mul_le_mul_of_nonneg_right hmu.2.1 (pow_nonneg hL_pos.le 5)
        _ = C₂ * (Real.log (n : ℝ)) ^ (2 / q - 1 / 2 + 5 : ℝ) := by
            unfold logOrder
            rw [mul_assoc, ← Real.rpow_natCast (Real.log (n : ℝ)) 5, ← Real.rpow_add hL_pos]
            push_cast; rfl
        _ ≤ (n : ℝ) := hsucc
    · intro hd
      rcases eq_or_lt_of_le (mu_nonneg n (phaseNat n)) with h0 | hmu_pos
      · rw [← h0]; unfold universalShift; positivity
      · have hlog_hi := (abs_le.mp hmu.1).2
        have hd_nn : 0 ≤ phaseDelta n := phaseDelta_nonneg n
        have hll_nn : 0 ≤ logLogOrder n :=
          Real.log_nonneg (by unfold logOrder at hL16 ⊢; linarith)
        have hcoef : (2 / q - 1 / 2 - phaseDelta n) * logLogOrder n ≤ (2 / q) * logLogOrder n :=
          mul_le_mul_of_nonneg_right (by linarith) hll_nn
        have hd_L : phaseDelta n * logOrder n ≤ (1 / 4 : ℝ) * logOrder n := by
          unfold deltaStar at hd
          exact mul_le_mul_of_nonneg_right (by linarith) (by unfold logOrder; linarith)
        have hlog_le : Real.log (mu n (phaseNat n)) ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
          unfold logOrder at hlog_hi hd_L hll; linarith
        have hmu_le_sqrt : mu n (phaseNat n) ≤ Real.sqrt (n : ℝ) := by
          rw [← Real.exp_log hmu_pos, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, mul_comm]
          exact Real.exp_le_exp.mpr hlog_le
        unfold universalShift
        rw [le_div_iff₀ (pow_pos hL_pos 5)]
        calc mu n (phaseNat n) * (Real.log (n : ℝ)) ^ 5
            ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
              mul_le_mul hmu_le_sqrt hL5 (pow_nonneg hL_pos.le 5) (Real.sqrt_nonneg _)
          _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le

private theorem individualLaws_pad_bounds_v14 {n : ℕ}
    (hL_pos : 0 < Real.log (n : ℝ))
    (hell1 : 1 ≤ Real.log (Real.log (n : ℝ)))
    (hMuAdj : mu n (phaseNat n + 1) ≤ universalShift n ∧
      (phaseDelta n ≤ deltaStar → mu n (phaseNat n) ≤ universalShift n)) :
    let L : ℝ := Real.log (n : ℝ)
    let ell : ℝ := Real.log L
    let pad_err : ℝ := (n : ℝ) * ell ^ 3 / L ^ 4 + 8 * universalShift n + L + 20
    (∀ {c k_low : ℕ} {r : ℝ}, c ≤ 4 →
      (k_low : ℤ) = ⌊r⌋ - (Nat.ceil ((n : ℝ) * ell ^ 3 / L ^ 4) : ℤ) -
        (c : ℤ) * (Nat.ceil (mu n (phaseNat n + 1) + universalShift n) : ℤ) →
      r - pad_err ≤ (k_low : ℝ)) ∧
    (∀ {c k_low : ℕ} {r : ℝ}, c ≤ 4 → phaseDelta n ≤ deltaStar →
      (k_low : ℤ) = ⌊r⌋ - (Nat.ceil ((n : ℝ) * ell ^ 2 / L ^ 4) : ℤ) -
        (c : ℤ) * (Nat.ceil (mu n (phaseNat n) + universalShift n) : ℤ) →
      r - pad_err ≤ (k_low : ℝ)) ∧
    (∀ {r_upCo r_up0 : ℝ}, 0 ≤ r_upCo → 0 ≤ r_up0 →
      ((Nat.ceil r_upCo + 16 : ℕ) : ℝ) + universalAllowance n ≤ r_upCo + pad_err ∧
      ((Nat.ceil r_up0 + Nat.ceil L : ℕ) : ℝ) + universalAllowance n ≤ r_up0 + pad_err) := by
  intro L ell pad_err
  have htn_nn : 0 ≤ universalShift n := by unfold universalShift; positivity
  refine ⟨?_, ?_, ?_⟩
  · intro c k_low r hc hk_int
    have hk_real : (k_low : ℝ) = (⌊r⌋ : ℝ) - (Nat.ceil ((n : ℝ) * ell ^ 3 / L ^ 4) : ℝ) -
        (c : ℝ) * (Nat.ceil (mu n (phaseNat n + 1) + universalShift n) : ℝ) := by
      have h0 := congrArg (fun z : ℤ ↦ (z : ℝ)) hk_int
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using h0
    have hfl : r - 1 ≤ (⌊r⌋ : ℝ) := (Int.sub_one_lt_floor r).le
    have hsh : (Nat.ceil ((n : ℝ) * ell ^ 3 / L ^ 4) : ℝ) ≤ (n : ℝ) * ell ^ 3 / L ^ 4 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hd_le : (Nat.ceil (mu n (phaseNat n + 1) + universalShift n) : ℝ) ≤
        2 * universalShift n + 1 := by
      have h1 := (Nat.ceil_lt_add_one (add_nonneg (mu_nonneg n (phaseNat n + 1)) htn_nn)).le
      linarith only [h1, hMuAdj.1]
    have hcd : (c : ℝ) * (Nat.ceil (mu n (phaseNat n + 1) + universalShift n) : ℝ) ≤
        8 * universalShift n + 4 := by
      have hc4 : (c : ℝ) ≤ 4 := by exact_mod_cast hc
      exact (mul_le_mul hc4 hd_le (Nat.cast_nonneg _) (by norm_num)).trans_eq (by ring)
    dsimp [pad_err]; linarith only [hk_real, hfl, hsh, hcd, hL_pos]
  · intro c k_low r hc hd_ds hk_int
    have hk_real : (k_low : ℝ) = (⌊r⌋ : ℝ) - (Nat.ceil ((n : ℝ) * ell ^ 2 / L ^ 4) : ℝ) -
        (c : ℝ) * (Nat.ceil (mu n (phaseNat n) + universalShift n) : ℝ) := by
      have h0 := congrArg (fun z : ℤ ↦ (z : ℝ)) hk_int
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using h0
    have hfl : r - 1 ≤ (⌊r⌋ : ℝ) := (Int.sub_one_lt_floor r).le
    have hell23 : (n : ℝ) * ell ^ 2 / L ^ 4 ≤ (n : ℝ) * ell ^ 3 / L ^ 4 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hell1 (by omega)) (Nat.cast_nonneg n))
        (by positivity)
    have hsh : (Nat.ceil ((n : ℝ) * ell ^ 2 / L ^ 4) : ℝ) ≤ (n : ℝ) * ell ^ 3 / L ^ 4 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith only [hell23])
    have hd_le : (Nat.ceil (mu n (phaseNat n) + universalShift n) : ℝ) ≤
        2 * universalShift n + 1 := by
      have h1 := (Nat.ceil_lt_add_one (add_nonneg (mu_nonneg n (phaseNat n)) htn_nn)).le
      linarith only [h1, hMuAdj.2 hd_ds]
    have hcd : (c : ℝ) * (Nat.ceil (mu n (phaseNat n) + universalShift n) : ℝ) ≤
        8 * universalShift n + 4 := by
      have hc4 : (c : ℝ) ≤ 4 := by exact_mod_cast hc
      exact (mul_le_mul hc4 hd_le (Nat.cast_nonneg _) (by norm_num)).trans_eq (by ring)
    dsimp [pad_err]; linarith only [hk_real, hfl, hsh, hcd, hL_pos]
  · intro r_upCo r_up0 h1 h2
    have h2t : universalAllowance n = 2 * universalShift n := by
      unfold universalAllowance universalShift; ring
    have ht_nn : 0 ≤ (n : ℝ) * ell ^ 3 / L ^ 4 := by positivity
    have hc1 := (Nat.ceil_lt_add_one h1).le
    have hc2 := (Nat.ceil_lt_add_one h2).le
    have hcL := (Nat.ceil_lt_add_one hL_pos.le).le
    refine ⟨by push_cast; rw [h2t]; dsimp [pad_err]; linarith only [hc1, ht_nn, htn_nn, hL_pos],
      by push_cast; rw [h2t]; dsimp [pad_err]; linarith only [hc2, hcL, ht_nn, htn_nn]⟩

private theorem individualLaws_case_zero_ev_v14
    {N_root : ℕ} {C_root : ℝ} (hC_root_pos : 0 < C_root)
    (r_ch r_co : ℕ → ℝ)
    (hr_zeros : ∀ n ≥ N_root,
      let obj_Sge1 : ℝ → ℝ → ℝ := fun tau s ↦
        (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + s - s * Real.log s +
          s * (profileDeficitAffineA (phaseNat n) +
            profileDeficitAffineB (phaseNat n) * fourSizeTarget n (phaseNat n) s +
            (⨅ l : ℝ,
              (Real.log (∑ i ∈ Finset.Ico 1 (phaseNat n),
                  Real.exp (l * (i : ℝ) +
                    (Real.log ((phaseNat n).descFactorial i : ℝ) -
                      (i : ℝ) * Real.log (phaseNat n : ℝ) -
                      Real.log 2 / 2 * (i : ℝ) ^ 2))) -
                l * fourSizeTarget n (phaseNat n) s)) + tau)
      let Ioo_n : Set ℝ := Set.Ioo
        (phaseRootCenter n - C_root * logLogOrder n * phaseRootGapRadius n)
        (phaseRootCenter n + C_root * logLogOrder n * phaseRootGapRadius n)
      r_ch n ∈ Ioo_n ∧ obj_Sge1 0 (r_ch n) = 0 ∧
      r_co n ∈ Ioo_n ∧ obj_Sge1 (Real.log 2) (r_co n) = 0)
    {eps δ₀ a₁ : ℝ} {M₀ : ℕ}
    (heps : 0 < eps)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) (1 / 1000))
    (ha₁ : a₁ ∈ Set.Ioo (0 : ℝ) ((criticalPhaseX0 - δ₀) / 3))
    (hM₀ : 7 ≤ M₀)
    (h_zero :
      let θBar₀ : ℝ := capThresholdTheta (2 * a₁)
      θBar₀ ∈ Set.Ioc (0 : ℝ) (1 / 20) ∧
      ∀ δ ∈ Set.Icc (0 : ℝ) a₁,
        θBar₀ ≤ p1Inf δ ∧
        Real.log 2 / 2 * a₁ ≤ phiInfAux θBar₀ + Real.log 2 / 2 * (phaseTarget δ - 1) ∧
        (Real.log 2) ^ 2 / 4 *
          |(cappedDualValue Sge1 θBar₀ (phaseTarget δ) -
            dualValue (shiftSupportOne (S0M M₀)) (phaseTarget δ))| <
          2 * ((Real.log 2) ^ 3 * eps) / 3) :
    let F_star : ℝ → ℝ := fun d ↦
      if d ≤ criticalPhaseX0 then
        cappedDualValue Sge1 (capThresholdTheta d) (phaseTarget d)
      else
        dualValue Sge1 (phaseTarget d)
    let Psi : ℝ → ℝ := fun d ↦
      (dualValue Sge1 (phaseTarget d) - F_star d) / (4 * Real.log 2)
    ∀ᶠ n : ℕ in atTop, phaseDelta n ∈ Set.Icc (0 : ℝ) a₁ →
      (randomGraphMeasure n).real {G : LabeledGraph n |
        eps < |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
          ((chromaticNumberNat G : ℝ) - r_ch n) - Psi (phaseDelta n)|} ≤ 4 * quasiExpTail n ∧
      (randomGraphMeasure n).real {G : LabeledGraph n |
        eps < |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
          ((cochromaticNumber G : ℝ) - r_co n) - Psi (phaseDelta n)|} ≤ 4 * quasiExpTail n := by
  intro F_star Psi
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have htau0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.log 2) := ⟨le_rfl, hq_pos.le⟩
  have htauL : Real.log 2 ∈ Set.Icc (0 : ℝ) (Real.log 2) := ⟨hq_pos.le, le_rfl⟩
  obtain ⟨⟨hx0_lo, hx0_hi⟩, -, -, -⟩ := criticalPhaseX0_bounds_and_sign
  obtain ⟨h2lo, _⟩ := two_div_log_two_bounds
  have ha₁_lt_ds : a₁ < deltaStar := by unfold deltaStar; linarith only [ha₁.2, hx0_hi, hδ₀.1]
  have h1_mem_U : (1 : ℝ) ∈ Set.Ioc criticalPhaseX0 (1 + deltaStar) := by
    unfold deltaStar; exact ⟨by linarith only [hx0_hi], by norm_num⟩
  obtain ⟨C_low_zero, _, hLow_zero_ev⟩ :=
    eventually_randomGraph_lowerTails_prop41_iii h_zero.1
      (show 0 < Real.log 2 / 4 * a₁ by have := ha₁.1; positivity)
  obtain ⟨C_up_zero, _, _, _, hUp_zero_ev⟩ :=
    eventually_prop73_and_cor81_upperTails_regimeU hM₀ le_rfl h1_mem_U
  set C_all : ℝ := max C_root (max C_low_zero C_up_zero)
  have hC_all_pos : 0 < C_all := lt_max_of_lt_left hC_root_pos
  obtain ⟨K_sep, hK_sep_pos, hSep_ev⟩ :=
    eventually_allSupport_corridorRoot_separation_and_prop53_iii (M₀ + 1) C_all hC_all_pos.le
  have herr_ev := individualLaws_err_small_ev_v14 heps hK_sep_pos
  obtain ⟨hcorr_nn_ev, hmu_adj_ev⟩ := individualLaws_corr_and_mu_ev_v14 C_all
  filter_upwards [eventually_ge_atTop (max 4 N_root),
    tendsto_logOrder_atTop.eventually_ge_atTop 4,
    tendsto_logLogOrder_atTop.eventually_ge_atTop 1,
    hmu_adj_ev, hcorr_nn_ev, herr_ev, hSep_ev,
    hLow_zero_ev, hUp_zero_ev] with
    n hn_max hL4 hw1 hMuAdj ⟨hgap_nn, hcorr_nn⟩ herr_n hSep hLow_zero hUp_zero hd_zero
  have hn3 : 3 ≤ n := le_trans (by omega : 3 ≤ 4) (le_trans (le_max_left _ _) hn_max)
  have hn_Nr : N_root ≤ n := le_trans (le_max_right _ _) hn_max
  have hL_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) hL4
  set L : ℝ := Real.log (n : ℝ)
  set ell : ℝ := Real.log L
  have hell1 : 1 ≤ ell := by dsimp [ell, L]; unfold logLogOrder logOrder at hw1; exact hw1
  obtain ⟨_, hpad_iii, hpad_up⟩ := individualLaws_pad_bounds_v14 hL_pos hell1 hMuAdj
  let Corr_n : Set ℝ := Set.Icc
    (phaseRootCenter n - C_all * logLogOrder n * phaseRootGapRadius n)
    (phaseRootCenter n + C_all * logLogOrder n * phaseRootGapRadius n)
  have hsub_corr : ∀ {C' : ℝ}, C' ≤ C_all →
      Set.Icc (phaseRootCenter n - C' * logLogOrder n * phaseRootGapRadius n)
              (phaseRootCenter n + C' * logLogOrder n * phaseRootGapRadius n) ⊆ Corr_n := by
    intro C' hC' x hx
    have hm := mul_le_mul_of_nonneg_right hC' hgap_nn
    exact ⟨by linarith only [hx.1, hm], by linarith only [hx.2, hm]⟩
  obtain ⟨hch_in, hch_z, hco_in, hco_z⟩ := hr_zeros n hn_Nr
  have hr_ch_all : r_ch n ∈ Corr_n := hsub_corr (le_max_left _ _) (Ioo_subset_Icc_self hch_in)
  have hr_co_all : r_co n ∈ Corr_n := hsub_corr (le_max_left _ _) (Ioo_subset_Icc_self hco_in)
  set δ_n : ℝ := phaseDelta n
  set T_n : ℝ := phaseTarget δ_n
  set D_1 : ℝ := dualValue Sge1 T_n
  set F_st : ℝ := F_star δ_n
  set θBar₀ : ℝ := capThresholdTheta (2 * a₁)
  have hS1_eq : {j : ℤ | ((1 : ℕ) : ℤ) ≤ j} = Sge1 := by ext m_idx; simp [Sge1]
  have hd_ds : δ_n ∈ Set.Icc (0 : ℝ) deltaStar := ⟨hd_zero.1, hd_zero.2.trans ha₁_lt_ds.le⟩
  have hdx0 : δ_n ≤ criticalPhaseX0 := by linarith only [hd_zero.2, ha₁.2, hx0_lo, hδ₀.1]
  obtain ⟨hth_le_p1, hgap_zero, hdual_zero⟩ := h_zero.2 δ_n hd_zero
  obtain ⟨⟨r_low0, ⟨hr_low0_ioo, hz_low0⟩, _⟩, ⟨r_lowCo, ⟨hr_lowCo_ioo, hz_lowCo⟩, _⟩, hLowT⟩ :=
    hLow_zero hd_ds hth_le_p1 (by linarith only [hgap_zero])
  obtain ⟨_, _, _, hk_chi_int, hk_zeta_int, _, _, hp_chi_low, hp_zeta_low⟩ :=
    hLowT r_low0 (Ioo_subset_Icc_self hr_low0_ioo) hz_low0
      r_lowCo (Ioo_subset_Icc_self hr_lowCo_ioo) hz_lowCo
  have htd1 : δ_n + ((1 : ℕ) : ℝ) ∈ Set.Icc 1 (1 + deltaStar) := by
    push_cast; exact ⟨by linarith only [hd_ds.1], by linarith only [hd_ds.2]⟩
  obtain ⟨⟨r_upCo, ⟨hr_upCo_ioo, hz_upCo⟩, _⟩, ⟨r_up0, ⟨hr_up0_ioo, hz_up0⟩, _⟩, hUpT⟩ :=
    hUp_zero htd1
  obtain ⟨_, _, hp_co_up, hp_ch_up⟩ := hUpT hr_upCo_ioo hz_upCo hr_up0_ioo hz_up0
  have hr_low0_all := hsub_corr ((le_max_left _ _).trans (le_max_right _ _)) (Ioo_subset_Icc_self hr_low0_ioo)
  have hr_lowCo_all := hsub_corr ((le_max_left _ _).trans (le_max_right _ _)) (Ioo_subset_Icc_self hr_lowCo_ioo)
  have hr_upCo_all := hsub_corr ((le_max_right _ _).trans (le_max_right _ _)) (Ioo_subset_Icc_self hr_upCo_ioo)
  have hr_up0_all := hsub_corr ((le_max_right _ _).trans (le_max_right _ _)) (Ioo_subset_Icc_self hr_up0_ioo)
  have hIcc_eq : Finset.Icc 2 (M₀ + 1) = Finset.Icc (1 + 1) (1 + M₀) := by rw [Nat.add_comm 1 M₀]
  have hF_zero_eq :
      (fun T : ℝ ↦
        binEntropy 0 - Real.log 2 / 2 * 0 +
          (1 - 0) * (⨅ l : ℝ,
            (Real.log (∑ i ∈ Finset.Icc 2 (M₀ + 1),
                Real.exp (l * (i : ℝ) +
                  (Real.log ((phaseNat n).descFactorial i : ℝ) -
                    (i : ℝ) * Real.log (phaseNat n : ℝ) -
                    Real.log 2 / 2 * (i : ℝ) ^ 2))) -
              l * ((T - 0) / (1 - 0))))) =
      (fun T : ℝ ↦ ⨅ l : ℝ,
        (Real.log (∑ i ∈ Finset.Icc (1 + 1) (1 + M₀),
            Real.exp (l * (i : ℝ) +
              (Real.log ((phaseNat n).descFactorial i : ℝ) -
                (i : ℝ) * Real.log (phaseNat n : ℝ) -
                Real.log 2 / 2 * (i : ℝ) ^ 2))) - l * T)) := by
    funext T; unfold binEntropy; simp [hIcc_eq]
  have hS_diff_eq : S0M (M₀ + 1) \ {1} = shiftSupportOne (S0M M₀) := by
    ext m_idx
    simp only [S0M, shiftSupportOne, Set.mem_sdiff, Set.mem_setOf_eq, Set.mem_singleton_iff]
    push_cast; omega
  have hdual_cap0 :
      cappedDualValue (S0M (M₀ + 1)) 0 T_n = dualValue (shiftSupportOne (S0M M₀)) T_n := by
    rw [cappedDualValue_zero, hS_diff_eq]
  set D_low : ℝ := cappedDualValue Sge1 θBar₀ T_n
  set D_up : ℝ := dualValue (shiftSupportOne (S0M M₀)) T_n
  have hT_gt2 : 2 < T_n := by
    unfold T_n phaseTarget; unfold deltaStar at hd_ds; linarith only [hd_ds.2, h2lo]
  obtain ⟨-, hmono_cap, -, -⟩ := cappedDualValue_Sge1_concave_strictMono_and_eq_dualValue hT_gt2
  have hFst_eq : F_st = cappedDualValue Sge1 (capThresholdTheta δ_n) T_n := by
    dsimp [F_st, F_star]; rw [if_pos hdx0]
  have hth_lt_bar : capThresholdTheta δ_n < θBar₀ :=
    strictMonoOn_capThresholdTheta ⟨hd_zero.1, hdx0⟩
      ⟨by linarith only [ha₁.1], by linarith only [ha₁.2, hx0_lo, hδ₀.1]⟩
      (by linarith only [hd_zero.2, ha₁.1])
  obtain ⟨hth_nn, _⟩ := capThresholdTheta_lt_one_div_40 ⟨hd_zero.1, hdx0⟩
  have hFst_le_low : F_st ≤ D_low := by
    rw [hFst_eq]
    exact (hmono_cap ⟨hth_nn, hth_lt_bar.le.trans hth_le_p1⟩ ⟨h_zero.1.1.le, hth_le_p1⟩ hth_lt_bar).le
  have hup_le_Fst : D_up ≤ F_st := by
    have hT_kcap : T_n ∈ KcapInterval := by
      unfold T_n phaseTarget KcapInterval; unfold deltaStar at hd_ds
      exact ⟨by linarith only [hd_ds.2], by linarith only [hd_ds.1]⟩
    have h1 := cappedDualValue_S0M_le_Sge1_v14 (M := M₀ + 1) (by omega)
      ⟨le_rfl, by norm_num⟩ hT_kcap
    rw [hdual_cap0] at h1
    have h2 : cappedDualValue Sge1 0 T_n ≤ F_st := by
      rw [hFst_eq]
      rcases eq_or_lt_of_le hth_nn with h0 | hpos
      · rw [← h0]
      · exact (hmono_cap ⟨le_rfl, (hth_lt_bar.le.trans hth_le_p1).trans' hpos.le⟩
          ⟨hth_nn, hth_lt_bar.le.trans hth_le_p1⟩ hpos).le
    exact h1.trans h2
  have hD_gap : (Real.log 2) ^ 2 / 4 * (D_low - D_up) ≤ 2 * ((Real.log 2) ^ 3 * eps) / 3 := by
    have hnn : 0 ≤ D_low - D_up := by linarith only [hup_le_Fst, hFst_le_low]
    have h : (Real.log 2) ^ 2 / 4 * |D_low - D_up| ≤ 2 * ((Real.log 2) ^ 3 * eps) / 3 := hdual_zero.le
    rwa [abs_of_nonneg hnn] at h
  have hth0_icc : θBar₀ ∈ Set.Icc (0 : ℝ) (1 / 20) := ⟨h_zero.1.1.le, h_zero.1.2⟩
  have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 20) := ⟨le_rfl, by norm_num⟩
  have hSep_0 := hSep.2.1 (by omega) hd_ds (M₀ + 1) (by omega) le_rfl
    θBar₀ hth0_icc 0 h0_icc 0 htau0 0 htau0 r_up0 hr_up0_all
    (by have hFz := congrFun hF_zero_eq (fourSizeTarget n (phaseNat n) r_up0)
        dsimp only at hFz hz_up0 ⊢; rwa [hFz])
  have hSep_L := hSep.2.1 (by omega) hd_ds (M₀ + 1) (by omega) le_rfl
    θBar₀ hth0_icc 0 h0_icc (Real.log 2) htauL (Real.log 2) htauL r_upCo hr_upCo_all
    (by have hFz := congrFun hF_zero_eq (fourSizeTarget n (phaseNat n) r_upCo)
        dsimp only at hFz hz_upCo ⊢; rwa [hFz])
  have hs_ch_up_raw := hSep_0.2 1 (by omega) (r_ch n) hr_ch_all hch_z
  have hs_ch_lo_raw := hSep_0.1 r_low0 hr_low0_all hz_low0
  have hs_co_up_raw := hSep_L.2 1 (by omega) (r_co n) hr_co_all hco_z
  have hs_co_lo_raw := hSep_L.1 r_lowCo hr_lowCo_all hz_lowCo
  rw [hS1_eq, hdual_cap0, sub_self, zero_add] at hs_ch_up_raw hs_co_up_raw
  rw [hdual_cap0, sub_self, zero_add] at hs_ch_lo_raw hs_co_lo_raw
  have herr_nn : 0 ≤ K_sep * (n : ℝ) * ell / L ^ 4 := by
    have : 0 ≤ ell := by linarith only [hell1]
    positivity
  have hsep_ch_up :
      |(r_up0 - r_ch n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_up) * ((n : ℝ) / L ^ 3)| ≤
        (2 * K_sep) * (n : ℝ) * ell / L ^ 4 := by
    rw [show (r_up0 - r_ch n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_up) * ((n : ℝ) / L ^ 3) =
      -((r_ch n - r_up0) - (Real.log 2) ^ 2 / 4 * (D_up - D_1) * ((n : ℝ) / L ^ 3)) by ring,
      abs_neg]
    linarith only [hs_ch_up_raw, herr_nn,
      show (2 * K_sep) * (n : ℝ) * ell / L ^ 4 = 2 * (K_sep * (n : ℝ) * ell / L ^ 4) by ring]
  have hsep_ch_lo :
      |(r_low0 - r_ch n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_low) * ((n : ℝ) / L ^ 3)| ≤
        (2 * K_sep) * (n : ℝ) * ell / L ^ 4 := by
    rw [show (r_low0 - r_ch n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_low) * ((n : ℝ) / L ^ 3) =
      ((r_low0 - r_up0) - (Real.log 2) ^ 2 / 4 * (D_up - D_low) * ((n : ℝ) / L ^ 3)) -
        ((r_ch n - r_up0) - (Real.log 2) ^ 2 / 4 * (D_up - D_1) * ((n : ℝ) / L ^ 3)) by ring]
    exact (abs_sub _ _).trans (by
      linarith only [hs_ch_lo_raw, hs_ch_up_raw,
        show (2 * K_sep) * (n : ℝ) * ell / L ^ 4 =
          K_sep * (n : ℝ) * ell / L ^ 4 + K_sep * (n : ℝ) * ell / L ^ 4 by ring])
  have hsep_co_up :
      |(r_upCo - r_co n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_up) * ((n : ℝ) / L ^ 3)| ≤
        (2 * K_sep) * (n : ℝ) * ell / L ^ 4 := by
    rw [show (r_upCo - r_co n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_up) * ((n : ℝ) / L ^ 3) =
      -((r_co n - r_upCo) - (Real.log 2) ^ 2 / 4 * (D_up - D_1) * ((n : ℝ) / L ^ 3)) by ring,
      abs_neg]
    linarith only [hs_co_up_raw, herr_nn,
      show (2 * K_sep) * (n : ℝ) * ell / L ^ 4 = 2 * (K_sep * (n : ℝ) * ell / L ^ 4) by ring]
  have hsep_co_lo :
      |(r_lowCo - r_co n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_low) * ((n : ℝ) / L ^ 3)| ≤
        (2 * K_sep) * (n : ℝ) * ell / L ^ 4 := by
    rw [show (r_lowCo - r_co n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_low) * ((n : ℝ) / L ^ 3) =
      ((r_lowCo - r_upCo) - (Real.log 2) ^ 2 / 4 * (D_up - D_low) * ((n : ℝ) / L ^ 3)) -
        ((r_co n - r_upCo) - (Real.log 2) ^ 2 / 4 * (D_up - D_1) * ((n : ℝ) / L ^ 3)) by ring]
    exact (abs_sub _ _).trans (by
      linarith only [hs_co_lo_raw, hs_co_up_raw,
        show (2 * K_sep) * (n : ℝ) * ell / L ^ 4 =
          K_sep * (n : ℝ) * ell / L ^ 4 + K_sep * (n : ℝ) * ell / L ^ 4 by ring])
  obtain ⟨hpad_upCo, hpad_up0⟩ := hpad_up (hcorr_nn _ hr_upCo_all) (hcorr_nn _ hr_up0_all)
  exact ⟨individual_bracket_prob_le_four_quasiExpTail_v14 chromaticNumberNat hn3
      (hpad_iii (by norm_num) hd_ds.2 hk_chi_int) hpad_up0 hsep_ch_lo hsep_ch_up
      ⟨hup_le_Fst, hFst_le_low⟩ hD_gap herr_n hp_chi_low hp_ch_up,
    individual_bracket_prob_le_four_quasiExpTail_v14 cochromaticNumber hn3
      (hpad_iii le_rfl hd_ds.2 hk_zeta_int) hpad_upCo hsep_co_lo hsep_co_up
      ⟨hup_le_Fst, hFst_le_low⟩ hD_gap herr_n hp_zeta_low hp_co_up⟩

private theorem individualLaws_case_mesh_ev_v14
    {N_root : ℕ} {C_root : ℝ} (hC_root_pos : 0 < C_root)
    (r_ch r_co : ℕ → ℝ)
    (hr_zeros : ∀ n ≥ N_root,
      let obj_Sge1 : ℝ → ℝ → ℝ := fun tau s ↦
        (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + s - s * Real.log s +
          s * (profileDeficitAffineA (phaseNat n) +
            profileDeficitAffineB (phaseNat n) * fourSizeTarget n (phaseNat n) s +
            (⨅ l : ℝ,
              (Real.log (∑ i ∈ Finset.Ico 1 (phaseNat n),
                  Real.exp (l * (i : ℝ) +
                    (Real.log ((phaseNat n).descFactorial i : ℝ) -
                      (i : ℝ) * Real.log (phaseNat n : ℝ) -
                      Real.log 2 / 2 * (i : ℝ) ^ 2))) -
                l * fourSizeTarget n (phaseNat n) s)) + tau)
      let Ioo_n : Set ℝ := Set.Ioo
        (phaseRootCenter n - C_root * logLogOrder n * phaseRootGapRadius n)
        (phaseRootCenter n + C_root * logLogOrder n * phaseRootGapRadius n)
      r_ch n ∈ Ioo_n ∧ obj_Sge1 0 (r_ch n) = 0 ∧
      r_co n ∈ Ioo_n ∧ obj_Sge1 (Real.log 2) (r_co n) = 0)
    {eps δ₀ a₁ : ℝ} {N_mesh M_cap : ℕ}
    (heps : 0 < eps)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) (1 / 1000))
    (ha₁ : a₁ ∈ Set.Ioo (0 : ℝ) ((criticalPhaseX0 - δ₀) / 3))
    (hN_mesh : 1 ≤ N_mesh)
    (hM_cap : 8 ≤ M_cap)
    (h_mesh_step : (criticalPhaseX0 - δ₀ - a₁) / (N_mesh : ℝ) ∈ Set.Ioo (0 : ℝ) (min (a₁ / 2) (δ₀ / 2)))
    (j : Fin N_mesh)
    (h_j :
      let h : ℝ := (criticalPhaseX0 - δ₀ - a₁) / (N_mesh : ℝ)
      let a_lo : ℝ := a₁ + (j.1 : ℝ) * h
      let a_hi : ℝ := a₁ + ((j.1 + 1 : ℕ) : ℝ) * h
      let θBar_j : ℝ := capThresholdTheta (a_hi + h)
      let θUnder_j : ℝ := capThresholdTheta (a_lo - h)
      θBar_j ∈ Set.Ioc (0 : ℝ) (1 / 20) ∧
      θUnder_j ∈ Set.Ioc (0 : ℝ) (1 / 40) ∧
      ∀ δ ∈ Set.Icc a_lo a_hi,
        δ ∈ Set.Icc a₁ deltaStar ∧
        θBar_j ≤ p1Inf δ ∧
        Real.log 2 / 2 * h ≤ phiInfAux θBar_j + Real.log 2 / 2 * (phaseTarget δ - 1) ∧
        phiInfAux θUnder_j + Real.log 2 / 2 * (phaseTarget δ - 1) ≤ -(Real.log 2 / 2 * h) ∧
        0 ≤ cappedDualValue Sge1 θBar_j (phaseTarget δ) -
            cappedDualValue (S0M M_cap) θUnder_j (phaseTarget δ) ∧
        (Real.log 2) ^ 2 / 4 *
          (cappedDualValue Sge1 θBar_j (phaseTarget δ) -
            cappedDualValue (S0M M_cap) θUnder_j (phaseTarget δ)) <
          2 * ((Real.log 2) ^ 3 * eps) / 3) :
    let h : ℝ := (criticalPhaseX0 - δ₀ - a₁) / (N_mesh : ℝ)
    let F_star : ℝ → ℝ := fun d ↦
      if d ≤ criticalPhaseX0 then
        cappedDualValue Sge1 (capThresholdTheta d) (phaseTarget d)
      else
        dualValue Sge1 (phaseTarget d)
    let Psi : ℝ → ℝ := fun d ↦
      (dualValue Sge1 (phaseTarget d) - F_star d) / (4 * Real.log 2)
    ∀ᶠ n : ℕ in atTop,
      phaseDelta n ∈ Set.Icc (a₁ + (j.1 : ℝ) * h) (a₁ + ((j.1 + 1 : ℕ) : ℝ) * h) →
      (randomGraphMeasure n).real {G : LabeledGraph n |
        eps < |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
          ((chromaticNumberNat G : ℝ) - r_ch n) - Psi (phaseDelta n)|} ≤ 4 * quasiExpTail n ∧
      (randomGraphMeasure n).real {G : LabeledGraph n |
        eps < |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
          ((cochromaticNumber G : ℝ) - r_co n) - Psi (phaseDelta n)|} ≤ 4 * quasiExpTail n := by
  intro h F_star Psi
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have htau0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.log 2) := ⟨le_rfl, hq_pos.le⟩
  have htauL : Real.log 2 ∈ Set.Icc (0 : ℝ) (Real.log 2) := ⟨hq_pos.le, le_rfl⟩
  obtain ⟨⟨_, hx0_hi⟩, -, -, -⟩ := criticalPhaseX0_bounds_and_sign
  obtain ⟨h2lo, _⟩ := two_div_log_two_bounds
  have ha₁_lt_ds : a₁ < deltaStar := by unfold deltaStar; linarith only [ha₁.2, hx0_hi, hδ₀.1]
  have ha₁_mem_C : a₁ ∈ Set.Ioc (0 : ℝ) deltaStar := ⟨ha₁.1, ha₁_lt_ds.le⟩
  obtain ⟨hthBar_j, hthUnder_j, h_j_spec⟩ := h_j
  obtain ⟨C_low_j, _, hLow_j_ev⟩ :=
    eventually_randomGraph_lowerTails_prop41_iii hthBar_j
      (show 0 < Real.log 2 / 4 * h by have := h_mesh_step.1; positivity)
  obtain ⟨C_up_j, _, _, _, hUp_j_ev⟩ :=
    eventually_prop73_and_cor81_upperTails_regimeC hM_cap hthUnder_j ha₁_mem_C
      (show 0 < Real.log 2 / 2 * h by have := h_mesh_step.1; positivity)
  set C_all : ℝ := max C_root (max C_low_j C_up_j)
  have hC_all_pos : 0 < C_all := lt_max_of_lt_left hC_root_pos
  obtain ⟨K_sep, hK_sep_pos, hSep_ev⟩ :=
    eventually_allSupport_corridorRoot_separation_and_prop53_iii M_cap C_all hC_all_pos.le
  have herr_ev := individualLaws_err_small_ev_v14 heps hK_sep_pos
  obtain ⟨hcorr_nn_ev, hmu_adj_ev⟩ := individualLaws_corr_and_mu_ev_v14 C_all
  filter_upwards [eventually_ge_atTop (max 4 N_root),
    tendsto_logOrder_atTop.eventually_ge_atTop 4,
    tendsto_logLogOrder_atTop.eventually_ge_atTop 1,
    hmu_adj_ev, hcorr_nn_ev, herr_ev, hSep_ev,
    hLow_j_ev, hUp_j_ev] with
    n hn_max hL4 hw1 hMuAdj ⟨hgap_nn, hcorr_nn⟩ herr_n hSep hLow_j hUp_j hd_j
  have hn3 : 3 ≤ n := le_trans (by omega : 3 ≤ 4) (le_trans (le_max_left _ _) hn_max)
  have hn_Nr : N_root ≤ n := le_trans (le_max_right _ _) hn_max
  have hL_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) hL4
  set L : ℝ := Real.log (n : ℝ)
  set ell : ℝ := Real.log L
  have hell1 : 1 ≤ ell := by dsimp [ell, L]; unfold logLogOrder logOrder at hw1; exact hw1
  obtain ⟨_, hpad_iii, hpad_up⟩ := individualLaws_pad_bounds_v14 hL_pos hell1 hMuAdj
  let Corr_n : Set ℝ := Set.Icc
    (phaseRootCenter n - C_all * logLogOrder n * phaseRootGapRadius n)
    (phaseRootCenter n + C_all * logLogOrder n * phaseRootGapRadius n)
  have hsub_corr : ∀ {C' : ℝ}, C' ≤ C_all →
      Set.Icc (phaseRootCenter n - C' * logLogOrder n * phaseRootGapRadius n)
              (phaseRootCenter n + C' * logLogOrder n * phaseRootGapRadius n) ⊆ Corr_n := by
    intro C' hC' x hx
    have hm := mul_le_mul_of_nonneg_right hC' hgap_nn
    exact ⟨by linarith only [hx.1, hm], by linarith only [hx.2, hm]⟩
  obtain ⟨hch_in, hch_z, hco_in, hco_z⟩ := hr_zeros n hn_Nr
  have hr_ch_all : r_ch n ∈ Corr_n := hsub_corr (le_max_left _ _) (Ioo_subset_Icc_self hch_in)
  have hr_co_all : r_co n ∈ Corr_n := hsub_corr (le_max_left _ _) (Ioo_subset_Icc_self hco_in)
  set δ_n : ℝ := phaseDelta n
  set T_n : ℝ := phaseTarget δ_n
  set D_1 : ℝ := dualValue Sge1 T_n
  set F_st : ℝ := F_star δ_n
  have hS1_eq : {m_idx : ℤ | ((1 : ℕ) : ℤ) ≤ m_idx} = Sge1 := by ext m_idx; simp [Sge1]
  obtain ⟨hd_a1_ds, hth_le_p1, hgap_lo_j, hgap_hi_j, _, hdual_lt_j⟩ := h_j_spec δ_n hd_j
  have hd_ds : δ_n ∈ Set.Icc (0 : ℝ) deltaStar := ⟨le_trans ha₁.1.le hd_a1_ds.1, hd_a1_ds.2⟩
  have h_hi_x0 : a₁ + ((j.1 + 1 : ℕ) : ℝ) * h + h ≤ criticalPhaseX0 := by
    have hj_le : ((j.1 + 1 : ℕ) : ℝ) ≤ (N_mesh : ℝ) := by exact_mod_cast j.2
    have hm : ((j.1 + 1 : ℕ) : ℝ) * h ≤ (N_mesh : ℝ) * h :=
      mul_le_mul_of_nonneg_right hj_le h_mesh_step.1.le
    have hc : (N_mesh : ℝ) * h = criticalPhaseX0 - δ₀ - a₁ := by
      dsimp [h]; exact mul_div_cancel₀ _ (by exact_mod_cast (show 0 < N_mesh by omega).ne')
    have hh_lt : h < δ₀ / 2 := lt_of_lt_of_le h_mesh_step.2 (min_le_right _ _)
    linarith only [hm, hc, hh_lt, hδ₀.1]
  have hdx0 : δ_n ≤ criticalPhaseX0 := by linarith only [hd_j.2, h_hi_x0, h_mesh_step.1]
  obtain ⟨⟨r_low0, ⟨hr_low0_ioo, hz_low0⟩, _⟩, ⟨r_lowCo, ⟨hr_lowCo_ioo, hz_lowCo⟩, _⟩, hLowT⟩ :=
    hLow_j hd_ds hth_le_p1 (by linarith only [hgap_lo_j])
  obtain ⟨_, _, _, hk_chi_int, hk_zeta_int, _, _, hp_chi_low, hp_zeta_low⟩ :=
    hLowT r_low0 (Ioo_subset_Icc_self hr_low0_ioo) hz_low0
      r_lowCo (Ioo_subset_Icc_self hr_lowCo_ioo) hz_lowCo
  obtain ⟨⟨r_upCo, ⟨hr_upCo_ioo, hz_upCo⟩, _⟩, ⟨r_up0, ⟨hr_up0_ioo, hz_up0⟩, _⟩, hUpT⟩ :=
    hUp_j hd_a1_ds hgap_hi_j
  obtain ⟨_, _, hp_co_up, hp_ch_up⟩ := hUpT hr_upCo_ioo hz_upCo hr_up0_ioo hz_up0
  have hr_low0_all := hsub_corr ((le_max_left _ _).trans (le_max_right _ _)) (Ioo_subset_Icc_self hr_low0_ioo)
  have hr_lowCo_all := hsub_corr ((le_max_left _ _).trans (le_max_right _ _)) (Ioo_subset_Icc_self hr_lowCo_ioo)
  have hr_upCo_all := hsub_corr ((le_max_right _ _).trans (le_max_right _ _)) (Ioo_subset_Icc_self hr_upCo_ioo)
  have hr_up0_all := hsub_corr ((le_max_right _ _).trans (le_max_right _ _)) (Ioo_subset_Icc_self hr_up0_ioo)
  set θBar_j : ℝ := capThresholdTheta (a₁ + ((j.1 + 1 : ℕ) : ℝ) * h + h)
  set θUnder_j : ℝ := capThresholdTheta (a₁ + (j.1 : ℝ) * h - h)
  set D_low : ℝ := cappedDualValue Sge1 θBar_j T_n
  set D_up : ℝ := cappedDualValue (S0M M_cap) θUnder_j T_n
  have hT_gt2 : 2 < T_n := by
    unfold T_n phaseTarget; unfold deltaStar at hd_ds; linarith only [hd_ds.2, h2lo]
  obtain ⟨-, hmono_cap, -, -⟩ := cappedDualValue_Sge1_concave_strictMono_and_eq_dualValue hT_gt2
  have hFst_eq : F_st = cappedDualValue Sge1 (capThresholdTheta δ_n) T_n := by
    dsimp [F_st, F_star]; rw [if_pos hdx0]
  have hth_lt_bar : capThresholdTheta δ_n < θBar_j :=
    strictMonoOn_capThresholdTheta ⟨hd_ds.1, hdx0⟩
      ⟨by have : 0 ≤ ((j.1 + 1 : ℕ) : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) h_mesh_step.1.le
          linarith only [this, ha₁.1, h_mesh_step.1],
       h_hi_x0⟩
      (by linarith only [hd_j.2, h_mesh_step.1])
  have hh_lt_a1 : h < a₁ / 2 := lt_of_lt_of_le h_mesh_step.2 (min_le_left _ _)
  have hth_gt_under : θUnder_j < capThresholdTheta δ_n :=
    strictMonoOn_capThresholdTheta
      ⟨by have : 0 ≤ (j.1 : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) h_mesh_step.1.le
          linarith only [this, hh_lt_a1, ha₁.1],
       by linarith only [hd_j.1, hdx0, h_mesh_step.1]⟩
      ⟨hd_ds.1, hdx0⟩ (by linarith only [hd_j.1, h_mesh_step.1])
  obtain ⟨hth_nn, _⟩ := capThresholdTheta_lt_one_div_40 ⟨hd_ds.1, hdx0⟩
  have hFst_le_low : F_st ≤ D_low := by
    rw [hFst_eq]
    exact (hmono_cap ⟨hth_nn, hth_lt_bar.le.trans hth_le_p1⟩
      ⟨hthBar_j.1.le, hth_le_p1⟩ hth_lt_bar).le
  have hup_le_Fst : D_up ≤ F_st := by
    have hT_kcap : T_n ∈ KcapInterval := by
      unfold T_n phaseTarget KcapInterval; unfold deltaStar at hd_ds
      exact ⟨by linarith only [hd_ds.2], by linarith only [hd_ds.1]⟩
    have h1 := cappedDualValue_S0M_le_Sge1_v14 hM_cap
      ⟨hthUnder_j.1.le, hthUnder_j.2.trans (by norm_num)⟩ hT_kcap
    have h2 : cappedDualValue Sge1 θUnder_j T_n ≤ F_st := by
      rw [hFst_eq]
      exact (hmono_cap ⟨hthUnder_j.1.le, (hth_gt_under.le.trans hth_lt_bar.le).trans hth_le_p1⟩
        ⟨hth_nn, hth_lt_bar.le.trans hth_le_p1⟩ hth_gt_under).le
    exact h1.trans h2
  have hthBar_icc : θBar_j ∈ Set.Icc 0 (1 / 20) := ⟨hthBar_j.1.le, hthBar_j.2⟩
  have hthUnder_icc : θUnder_j ∈ Set.Icc 0 (1 / 20) :=
    ⟨hthUnder_j.1.le, hthUnder_j.2.trans (by norm_num)⟩
  have hSep_0 := hSep.2.1 hM_cap hd_ds M_cap hM_cap le_rfl
    θBar_j hthBar_icc θUnder_j hthUnder_icc 0 htau0 0 htau0 r_up0 hr_up0_all hz_up0
  have hSep_L := hSep.2.1 hM_cap hd_ds M_cap hM_cap le_rfl
    θBar_j hthBar_icc θUnder_j hthUnder_icc (Real.log 2) htauL (Real.log 2) htauL r_upCo hr_upCo_all hz_upCo
  have hs_ch_up_raw := hSep_0.2 1 (by omega) (r_ch n) hr_ch_all hch_z
  have hs_ch_lo_raw := hSep_0.1 r_low0 hr_low0_all hz_low0
  have hs_co_up_raw := hSep_L.2 1 (by omega) (r_co n) hr_co_all hco_z
  have hs_co_lo_raw := hSep_L.1 r_lowCo hr_lowCo_all hz_lowCo
  rw [hS1_eq, sub_self, zero_add] at hs_ch_up_raw hs_co_up_raw
  rw [sub_self, zero_add] at hs_ch_lo_raw hs_co_lo_raw
  have herr_nn : 0 ≤ K_sep * (n : ℝ) * ell / L ^ 4 := by
    have : 0 ≤ ell := by linarith only [hell1]
    positivity
  have hsep_ch_up :
      |(r_up0 - r_ch n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_up) * ((n : ℝ) / L ^ 3)| ≤
        (2 * K_sep) * (n : ℝ) * ell / L ^ 4 := by
    rw [show (r_up0 - r_ch n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_up) * ((n : ℝ) / L ^ 3) =
      -((r_ch n - r_up0) - (Real.log 2) ^ 2 / 4 * (D_up - D_1) * ((n : ℝ) / L ^ 3)) by ring,
      abs_neg]
    linarith only [hs_ch_up_raw, herr_nn,
      show (2 * K_sep) * (n : ℝ) * ell / L ^ 4 = 2 * (K_sep * (n : ℝ) * ell / L ^ 4) by ring]
  have hsep_ch_lo :
      |(r_low0 - r_ch n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_low) * ((n : ℝ) / L ^ 3)| ≤
        (2 * K_sep) * (n : ℝ) * ell / L ^ 4 := by
    rw [show (r_low0 - r_ch n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_low) * ((n : ℝ) / L ^ 3) =
      ((r_low0 - r_up0) - (Real.log 2) ^ 2 / 4 * (D_up - D_low) * ((n : ℝ) / L ^ 3)) -
        ((r_ch n - r_up0) - (Real.log 2) ^ 2 / 4 * (D_up - D_1) * ((n : ℝ) / L ^ 3)) by ring]
    exact (abs_sub _ _).trans (by
      linarith only [hs_ch_lo_raw, hs_ch_up_raw,
        show (2 * K_sep) * (n : ℝ) * ell / L ^ 4 =
          K_sep * (n : ℝ) * ell / L ^ 4 + K_sep * (n : ℝ) * ell / L ^ 4 by ring])
  have hsep_co_up :
      |(r_upCo - r_co n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_up) * ((n : ℝ) / L ^ 3)| ≤
        (2 * K_sep) * (n : ℝ) * ell / L ^ 4 := by
    rw [show (r_upCo - r_co n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_up) * ((n : ℝ) / L ^ 3) =
      -((r_co n - r_upCo) - (Real.log 2) ^ 2 / 4 * (D_up - D_1) * ((n : ℝ) / L ^ 3)) by ring,
      abs_neg]
    linarith only [hs_co_up_raw, herr_nn,
      show (2 * K_sep) * (n : ℝ) * ell / L ^ 4 = 2 * (K_sep * (n : ℝ) * ell / L ^ 4) by ring]
  have hsep_co_lo :
      |(r_lowCo - r_co n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_low) * ((n : ℝ) / L ^ 3)| ≤
        (2 * K_sep) * (n : ℝ) * ell / L ^ 4 := by
    rw [show (r_lowCo - r_co n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_low) * ((n : ℝ) / L ^ 3) =
      ((r_lowCo - r_upCo) - (Real.log 2) ^ 2 / 4 * (D_up - D_low) * ((n : ℝ) / L ^ 3)) -
        ((r_co n - r_upCo) - (Real.log 2) ^ 2 / 4 * (D_up - D_1) * ((n : ℝ) / L ^ 3)) by ring]
    exact (abs_sub _ _).trans (by
      linarith only [hs_co_lo_raw, hs_co_up_raw,
        show (2 * K_sep) * (n : ℝ) * ell / L ^ 4 =
          K_sep * (n : ℝ) * ell / L ^ 4 + K_sep * (n : ℝ) * ell / L ^ 4 by ring])
  obtain ⟨hpad_upCo, hpad_up0⟩ := hpad_up (hcorr_nn _ hr_upCo_all) (hcorr_nn _ hr_up0_all)
  exact ⟨individual_bracket_prob_le_four_quasiExpTail_v14 chromaticNumberNat hn3
      (hpad_iii (by norm_num) hd_ds.2 hk_chi_int) hpad_up0 hsep_ch_lo hsep_ch_up
      ⟨hup_le_Fst, hFst_le_low⟩ hdual_lt_j.le herr_n hp_chi_low hp_ch_up,
    individual_bracket_prob_le_four_quasiExpTail_v14 cochromaticNumber hn3
      (hpad_iii le_rfl hd_ds.2 hk_zeta_int) hpad_upCo hsep_co_lo hsep_co_up
      ⟨hup_le_Fst, hFst_le_low⟩ hdual_lt_j.le herr_n hp_zeta_low hp_co_up⟩

private theorem individualLaws_case_tr_ev_v14
    {N_root : ℕ} {C_root : ℝ} (hC_root_pos : 0 < C_root)
    (r_ch r_co : ℕ → ℝ)
    (hr_zeros : ∀ n ≥ N_root,
      let obj_Sge1 : ℝ → ℝ → ℝ := fun tau s ↦
        (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + s - s * Real.log s +
          s * (profileDeficitAffineA (phaseNat n) +
            profileDeficitAffineB (phaseNat n) * fourSizeTarget n (phaseNat n) s +
            (⨅ l : ℝ,
              (Real.log (∑ i ∈ Finset.Ico 1 (phaseNat n),
                  Real.exp (l * (i : ℝ) +
                    (Real.log ((phaseNat n).descFactorial i : ℝ) -
                      (i : ℝ) * Real.log (phaseNat n : ℝ) -
                      Real.log 2 / 2 * (i : ℝ) ^ 2))) -
                l * fourSizeTarget n (phaseNat n) s)) + tau)
      let Ioo_n : Set ℝ := Set.Ioo
        (phaseRootCenter n - C_root * logLogOrder n * phaseRootGapRadius n)
        (phaseRootCenter n + C_root * logLogOrder n * phaseRootGapRadius n)
      r_ch n ∈ Ioo_n ∧ obj_Sge1 0 (r_ch n) = 0 ∧
      r_co n ∈ Ioo_n ∧ obj_Sge1 (Real.log 2) (r_co n) = 0)
    {eps δ₀ : ℝ} {M_tr : ℕ}
    (heps : 0 < eps)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) (1 / 1000))
    (hM_tr : 8 ≤ M_tr)
    (h_tr :
      let p_tr : ℝ := capThresholdTheta (criticalPhaseX0 - 2 * δ₀)
      p_tr ∈ Set.Ioc (0 : ℝ) (1 / 40) ∧
      ∀ δ ∈ Set.Icc (criticalPhaseX0 - δ₀) (criticalPhaseX0 + δ₀),
        δ ∈ Set.Icc (0 : ℝ) deltaStar ∧
        phiInfAux p_tr + Real.log 2 / 2 * (phaseTarget δ - 1) ≤ -(Real.log 2 / 2 * δ₀) ∧
        0 ≤ dualValue Sge1 (phaseTarget δ) -
            cappedDualValue (S0M M_tr) p_tr (phaseTarget δ) ∧
        (Real.log 2) ^ 2 / 4 *
          (dualValue Sge1 (phaseTarget δ) -
            cappedDualValue (S0M M_tr) p_tr (phaseTarget δ)) <
          2 * ((Real.log 2) ^ 3 * eps) / 3) :
    let F_star : ℝ → ℝ := fun d ↦
      if d ≤ criticalPhaseX0 then
        cappedDualValue Sge1 (capThresholdTheta d) (phaseTarget d)
      else
        dualValue Sge1 (phaseTarget d)
    let Psi : ℝ → ℝ := fun d ↦
      (dualValue Sge1 (phaseTarget d) - F_star d) / (4 * Real.log 2)
    ∀ᶠ n : ℕ in atTop,
      phaseDelta n ∈ Set.Icc (criticalPhaseX0 - δ₀) (criticalPhaseX0 + δ₀) →
      (randomGraphMeasure n).real {G : LabeledGraph n |
        eps < |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
          ((chromaticNumberNat G : ℝ) - r_ch n) - Psi (phaseDelta n)|} ≤ 4 * quasiExpTail n ∧
      (randomGraphMeasure n).real {G : LabeledGraph n |
        eps < |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
          ((cochromaticNumber G : ℝ) - r_co n) - Psi (phaseDelta n)|} ≤ 4 * quasiExpTail n := by
  intro F_star Psi
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have htau0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.log 2) := ⟨le_rfl, hq_pos.le⟩
  have htauL : Real.log 2 ∈ Set.Icc (0 : ℝ) (Real.log 2) := ⟨hq_pos.le, le_rfl⟩
  obtain ⟨⟨hx0_lo, hx0_hi⟩, -, -, -⟩ := criticalPhaseX0_bounds_and_sign
  obtain ⟨h2lo, _⟩ := two_div_log_two_bounds
  have hx0_sub_mem : criticalPhaseX0 - δ₀ ∈ Set.Ioc (0 : ℝ) deltaStar := by
    unfold deltaStar; exact ⟨by linarith only [hx0_lo, hδ₀.2], by linarith only [hx0_hi, hδ₀.1]⟩
  obtain ⟨C_low_ii, _, hLow_ii_ev⟩ := eventually_randomGraph_lowerTails_prop41_ii
  obtain ⟨C_up_tr, _, _, _, hUp_tr_ev⟩ :=
    eventually_prop73_and_cor81_upperTails_regimeC hM_tr h_tr.1 hx0_sub_mem
      (show 0 < Real.log 2 / 2 * δ₀ by have := hδ₀.1; positivity)
  set C_all : ℝ := max C_root (max C_low_ii C_up_tr)
  have hC_all_pos : 0 < C_all := lt_max_of_lt_left hC_root_pos
  obtain ⟨K_sep, hK_sep_pos, hSep_ev⟩ :=
    eventually_allSupport_corridorRoot_separation_and_prop53_iii M_tr C_all hC_all_pos.le
  have herr_ev := individualLaws_err_small_ev_v14 heps hK_sep_pos
  obtain ⟨hcorr_nn_ev, hmu_adj_ev⟩ := individualLaws_corr_and_mu_ev_v14 C_all
  filter_upwards [eventually_ge_atTop (max 4 N_root),
    tendsto_logOrder_atTop.eventually_ge_atTop 4,
    tendsto_logLogOrder_atTop.eventually_ge_atTop 1,
    hmu_adj_ev, hcorr_nn_ev, herr_ev, hSep_ev,
    hLow_ii_ev, hUp_tr_ev] with
    n hn_max hL4 hw1 hMuAdj ⟨hgap_nn, hcorr_nn⟩ herr_n hSep hLow_ii hUp_tr hd_tr
  have hn3 : 3 ≤ n := le_trans (by omega : 3 ≤ 4) (le_trans (le_max_left _ _) hn_max)
  have hn_Nr : N_root ≤ n := le_trans (le_max_right _ _) hn_max
  have hL_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) hL4
  set L : ℝ := Real.log (n : ℝ)
  set ell : ℝ := Real.log L
  have hell1 : 1 ≤ ell := by dsimp [ell, L]; unfold logLogOrder logOrder at hw1; exact hw1
  obtain ⟨hpad_ii, _, hpad_up⟩ := individualLaws_pad_bounds_v14 hL_pos hell1 hMuAdj
  let Corr_n : Set ℝ := Set.Icc
    (phaseRootCenter n - C_all * logLogOrder n * phaseRootGapRadius n)
    (phaseRootCenter n + C_all * logLogOrder n * phaseRootGapRadius n)
  have hsub_corr : ∀ {C' : ℝ}, C' ≤ C_all →
      Set.Icc (phaseRootCenter n - C' * logLogOrder n * phaseRootGapRadius n)
              (phaseRootCenter n + C' * logLogOrder n * phaseRootGapRadius n) ⊆ Corr_n := by
    intro C' hC' x hx
    have hm := mul_le_mul_of_nonneg_right hC' hgap_nn
    exact ⟨by linarith only [hx.1, hm], by linarith only [hx.2, hm]⟩
  obtain ⟨hch_in, hch_z, hco_in, hco_z⟩ := hr_zeros n hn_Nr
  have hr_ch_all : r_ch n ∈ Corr_n := hsub_corr (le_max_left _ _) (Ioo_subset_Icc_self hch_in)
  have hr_co_all : r_co n ∈ Corr_n := hsub_corr (le_max_left _ _) (Ioo_subset_Icc_self hco_in)
  set δ_n : ℝ := phaseDelta n
  set T_n : ℝ := phaseTarget δ_n
  set D_1 : ℝ := dualValue Sge1 T_n
  set F_st : ℝ := F_star δ_n
  set p_tr : ℝ := capThresholdTheta (criticalPhaseX0 - 2 * δ₀)
  have hS1_eq : {j : ℤ | ((1 : ℕ) : ℤ) ≤ j} = Sge1 := by ext m_idx; simp [Sge1]
  obtain ⟨hd_ds, hgap_tr, hdual_nn_tr, hdual_lt_tr⟩ := h_tr.2 δ_n hd_tr
  obtain ⟨⟨r_low0, ⟨hr_low0_ioo, hz_low0⟩, _⟩, ⟨r_lowCo, ⟨hr_lowCo_ioo, hz_lowCo⟩, _⟩, hLowT⟩ := hLow_ii
  obtain ⟨_, _, _, hk_chi_int, hk_zeta_int, _, _, hp_chi_low, hp_zeta_low⟩ :=
    hLowT r_low0 (Ioo_subset_Icc_self hr_low0_ioo) hz_low0
      r_lowCo (Ioo_subset_Icc_self hr_lowCo_ioo) hz_lowCo
  obtain ⟨⟨r_upCo, ⟨hr_upCo_ioo, hz_upCo⟩, _⟩, ⟨r_up0, ⟨hr_up0_ioo, hz_up0⟩, _⟩, hUpT⟩ :=
    hUp_tr ⟨hd_tr.1, hd_ds.2⟩ hgap_tr
  obtain ⟨_, _, hp_co_up, hp_ch_up⟩ := hUpT hr_upCo_ioo hz_upCo hr_up0_ioo hz_up0
  have hr_low0_all := hsub_corr ((le_max_left _ _).trans (le_max_right _ _)) (Ioo_subset_Icc_self hr_low0_ioo)
  have hr_lowCo_all := hsub_corr ((le_max_left _ _).trans (le_max_right _ _)) (Ioo_subset_Icc_self hr_lowCo_ioo)
  have hr_upCo_all := hsub_corr ((le_max_right _ _).trans (le_max_right _ _)) (Ioo_subset_Icc_self hr_upCo_ioo)
  have hr_up0_all := hsub_corr ((le_max_right _ _).trans (le_max_right _ _)) (Ioo_subset_Icc_self hr_up0_ioo)
  set D_up : ℝ := cappedDualValue (S0M M_tr) p_tr T_n
  have hD_sand : D_up ≤ F_st ∧ F_st ≤ D_1 := by
    dsimp [F_st, F_star, D_1, T_n]
    split_ifs with hdx0
    · have hT_gt2 : 2 < phaseTarget δ_n := by
        unfold phaseTarget; unfold deltaStar at hd_ds; linarith only [hd_ds.2, h2lo]
      obtain ⟨-, hmono_cap, -, hle_d⟩ :=
        cappedDualValue_Sge1_concave_strictMono_and_eq_dualValue hT_gt2
      obtain ⟨hth_nn, hth_40⟩ := capThresholdTheta_lt_one_div_40 ⟨hd_ds.1, hdx0⟩
      have hptr_lt : p_tr < capThresholdTheta δ_n :=
        strictMonoOn_capThresholdTheta
          ⟨by linarith only [hx0_lo, hδ₀.2], by linarith only [hδ₀.1]⟩
          ⟨hd_ds.1, hdx0⟩ (by linarith only [hd_tr.1, hδ₀.1])
      have hth_le_p1 : capThresholdTheta δ_n ≤ p1Inf δ_n := by
        rcases eq_or_lt_of_le hdx0 with heq | hlt
        · rw [heq]; exact le_of_eq capThresholdTheta_x0_eq_p1Inf
        · exact (capThresholdTheta_lt_p1Inf_of_lt_x0 ⟨hd_ds.1, hlt⟩).le
      have hT_kcap : phaseTarget δ_n ∈ KcapInterval := by
        unfold phaseTarget KcapInterval; unfold deltaStar at hd_ds
        exact ⟨by linarith only [hd_ds.2], by linarith only [hd_ds.1]⟩
      have h1 := cappedDualValue_S0M_le_Sge1_v14 hM_tr
        ⟨h_tr.1.1.le, h_tr.1.2.trans (by norm_num)⟩ hT_kcap
      have h2 := (hmono_cap ⟨h_tr.1.1.le, hptr_lt.le.trans hth_le_p1⟩
        ⟨hth_nn, hth_le_p1⟩ hptr_lt).le
      exact ⟨h1.trans h2, hle_d _ ⟨hth_nn, hth_40.trans (by norm_num)⟩⟩
    · exact ⟨by linarith only [hdual_nn_tr], le_rfl⟩
  have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 20) := ⟨le_rfl, by norm_num⟩
  have hptr_icc : p_tr ∈ Set.Icc (0 : ℝ) (1 / 20) := ⟨h_tr.1.1.le, h_tr.1.2.trans (by norm_num)⟩
  have hSep_0 := hSep.2.1 hM_tr hd_ds M_tr hM_tr le_rfl
    0 h0_icc p_tr hptr_icc 0 htau0 0 htau0 r_up0 hr_up0_all hz_up0
  have hSep_L := hSep.2.1 hM_tr hd_ds M_tr hM_tr le_rfl
    0 h0_icc p_tr hptr_icc (Real.log 2) htauL (Real.log 2) htauL r_upCo hr_upCo_all hz_upCo
  have hs_ch_up_raw := hSep_0.2 1 (by omega) (r_ch n) hr_ch_all hch_z
  have hs_ch_lo_raw := hSep_0.2 1 (by omega) r_low0 hr_low0_all hz_low0
  have hs_co_up_raw := hSep_L.2 1 (by omega) (r_co n) hr_co_all hco_z
  have hs_co_lo_raw := hSep_L.2 1 (by omega) r_lowCo hr_lowCo_all hz_lowCo
  rw [hS1_eq, sub_self, zero_add] at hs_ch_up_raw hs_ch_lo_raw hs_co_up_raw hs_co_lo_raw
  have herr_nn : 0 ≤ K_sep * (n : ℝ) * ell / L ^ 4 := by
    have : 0 ≤ ell := by linarith only [hell1]
    positivity
  have hsep_ch_up :
      |(r_up0 - r_ch n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_up) * ((n : ℝ) / L ^ 3)| ≤
        (2 * K_sep) * (n : ℝ) * ell / L ^ 4 := by
    rw [show (r_up0 - r_ch n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_up) * ((n : ℝ) / L ^ 3) =
      -((r_ch n - r_up0) - (Real.log 2) ^ 2 / 4 * (D_up - D_1) * ((n : ℝ) / L ^ 3)) by ring,
      abs_neg]
    linarith only [hs_ch_up_raw, herr_nn,
      show (2 * K_sep) * (n : ℝ) * ell / L ^ 4 = 2 * (K_sep * (n : ℝ) * ell / L ^ 4) by ring]
  have hsep_ch_lo :
      |(r_low0 - r_ch n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_1) * ((n : ℝ) / L ^ 3)| ≤
        (2 * K_sep) * (n : ℝ) * ell / L ^ 4 := by
    rw [show (r_low0 - r_ch n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_1) * ((n : ℝ) / L ^ 3) =
      ((r_low0 - r_up0) - (Real.log 2) ^ 2 / 4 * (D_up - D_1) * ((n : ℝ) / L ^ 3)) -
        ((r_ch n - r_up0) - (Real.log 2) ^ 2 / 4 * (D_up - D_1) * ((n : ℝ) / L ^ 3)) by ring]
    exact (abs_sub _ _).trans (by
      linarith only [hs_ch_lo_raw, hs_ch_up_raw,
        show (2 * K_sep) * (n : ℝ) * ell / L ^ 4 =
          K_sep * (n : ℝ) * ell / L ^ 4 + K_sep * (n : ℝ) * ell / L ^ 4 by ring])
  have hsep_co_up :
      |(r_upCo - r_co n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_up) * ((n : ℝ) / L ^ 3)| ≤
        (2 * K_sep) * (n : ℝ) * ell / L ^ 4 := by
    rw [show (r_upCo - r_co n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_up) * ((n : ℝ) / L ^ 3) =
      -((r_co n - r_upCo) - (Real.log 2) ^ 2 / 4 * (D_up - D_1) * ((n : ℝ) / L ^ 3)) by ring,
      abs_neg]
    linarith only [hs_co_up_raw, herr_nn,
      show (2 * K_sep) * (n : ℝ) * ell / L ^ 4 = 2 * (K_sep * (n : ℝ) * ell / L ^ 4) by ring]
  have hsep_co_lo :
      |(r_lowCo - r_co n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_1) * ((n : ℝ) / L ^ 3)| ≤
        (2 * K_sep) * (n : ℝ) * ell / L ^ 4 := by
    rw [show (r_lowCo - r_co n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_1) * ((n : ℝ) / L ^ 3) =
      ((r_lowCo - r_upCo) - (Real.log 2) ^ 2 / 4 * (D_up - D_1) * ((n : ℝ) / L ^ 3)) -
        ((r_co n - r_upCo) - (Real.log 2) ^ 2 / 4 * (D_up - D_1) * ((n : ℝ) / L ^ 3)) by ring]
    exact (abs_sub _ _).trans (by
      linarith only [hs_co_lo_raw, hs_co_up_raw,
        show (2 * K_sep) * (n : ℝ) * ell / L ^ 4 =
          K_sep * (n : ℝ) * ell / L ^ 4 + K_sep * (n : ℝ) * ell / L ^ 4 by ring])
  obtain ⟨hpad_upCo, hpad_up0⟩ := hpad_up (hcorr_nn _ hr_upCo_all) (hcorr_nn _ hr_up0_all)
  exact ⟨individual_bracket_prob_le_four_quasiExpTail_v14 chromaticNumberNat hn3
      (hpad_ii (by norm_num) hk_chi_int) hpad_up0 hsep_ch_lo hsep_ch_up
      hD_sand hdual_lt_tr.le herr_n hp_chi_low hp_ch_up,
    individual_bracket_prob_le_four_quasiExpTail_v14 cochromaticNumber hn3
      (hpad_ii le_rfl hk_zeta_int) hpad_upCo hsep_co_lo hsep_co_up
      hD_sand hdual_lt_tr.le herr_n hp_zeta_low hp_co_up⟩

private theorem individualLaws_case_main_ev_v14
    {N_root : ℕ} {C_root : ℝ} (hC_root_pos : 0 < C_root)
    (r_ch r_co : ℕ → ℝ)
    (hr_zeros : ∀ n ≥ N_root,
      let obj_Sge1 : ℝ → ℝ → ℝ := fun tau s ↦
        (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + s - s * Real.log s +
          s * (profileDeficitAffineA (phaseNat n) +
            profileDeficitAffineB (phaseNat n) * fourSizeTarget n (phaseNat n) s +
            (⨅ l : ℝ,
              (Real.log (∑ i ∈ Finset.Ico 1 (phaseNat n),
                  Real.exp (l * (i : ℝ) +
                    (Real.log ((phaseNat n).descFactorial i : ℝ) -
                      (i : ℝ) * Real.log (phaseNat n : ℝ) -
                      Real.log 2 / 2 * (i : ℝ) ^ 2))) -
                l * fourSizeTarget n (phaseNat n) s)) + tau)
      let Ioo_n : Set ℝ := Set.Ioo
        (phaseRootCenter n - C_root * logLogOrder n * phaseRootGapRadius n)
        (phaseRootCenter n + C_root * logLogOrder n * phaseRootGapRadius n)
      r_ch n ∈ Ioo_n ∧ obj_Sge1 0 (r_ch n) = 0 ∧
      r_co n ∈ Ioo_n ∧ obj_Sge1 (Real.log 2) (r_co n) = 0)
    {eps δ₀ : ℝ} {M_main : ℕ}
    (heps : 0 < eps)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) (1 / 1000))
    (hM_main : 7 ≤ M_main)
    (h_main : ∀ δ ∈ Set.Ico (criticalPhaseX0 + δ₀) 1,
      0 ≤ dualValue Sge1 (phaseTarget δ) - dualValue (S0M M_main) (phaseTarget δ) ∧
      (Real.log 2) ^ 2 / 4 *
        (dualValue Sge1 (phaseTarget δ) - dualValue (S0M M_main) (phaseTarget δ)) <
        2 * ((Real.log 2) ^ 3 * eps) / 3) :
    let F_star : ℝ → ℝ := fun d ↦
      if d ≤ criticalPhaseX0 then
        cappedDualValue Sge1 (capThresholdTheta d) (phaseTarget d)
      else
        dualValue Sge1 (phaseTarget d)
    let Psi : ℝ → ℝ := fun d ↦
      (dualValue Sge1 (phaseTarget d) - F_star d) / (4 * Real.log 2)
    ∀ᶠ n : ℕ in atTop,
      phaseDelta n ∈ Set.Ico (criticalPhaseX0 + δ₀) 1 →
      (randomGraphMeasure n).real {G : LabeledGraph n |
        eps < |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
          ((chromaticNumberNat G : ℝ) - r_ch n) - Psi (phaseDelta n)|} ≤ 4 * quasiExpTail n ∧
      (randomGraphMeasure n).real {G : LabeledGraph n |
        eps < |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
          ((cochromaticNumber G : ℝ) - r_co n) - Psi (phaseDelta n)|} ≤ 4 * quasiExpTail n := by
  intro F_star Psi
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have htau0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.log 2) := ⟨le_rfl, hq_pos.le⟩
  have htauL : Real.log 2 ∈ Set.Icc (0 : ℝ) (Real.log 2) := ⟨hq_pos.le, le_rfl⟩
  obtain ⟨⟨_, hx0_hi⟩, -, -, -⟩ := criticalPhaseX0_bounds_and_sign
  have hx0_add_mem : criticalPhaseX0 + δ₀ ∈ Set.Ioc criticalPhaseX0 (1 + deltaStar) := by
    unfold deltaStar; exact ⟨by linarith only [hδ₀.1], by linarith only [hx0_hi, hδ₀.2]⟩
  obtain ⟨C_low_ii, _, hLow_ii_ev⟩ := eventually_randomGraph_lowerTails_prop41_ii
  obtain ⟨C_up_main, _, _, _, hUp_main_ev⟩ :=
    eventually_prop73_and_cor81_upperTails_regimeU hM_main (Nat.zero_le 1) hx0_add_mem
  set C_all : ℝ := max C_root (max C_low_ii C_up_main)
  have hC_all_pos : 0 < C_all := lt_max_of_lt_left hC_root_pos
  obtain ⟨K_sep, hK_sep_pos, hSep_ev⟩ :=
    eventually_allSupport_corridorRoot_separation_and_prop53_iii M_main C_all hC_all_pos.le
  have herr_ev := individualLaws_err_small_ev_v14 heps hK_sep_pos
  obtain ⟨hcorr_nn_ev, hmu_adj_ev⟩ := individualLaws_corr_and_mu_ev_v14 C_all
  filter_upwards [eventually_ge_atTop (max 4 N_root),
    tendsto_logOrder_atTop.eventually_ge_atTop 4,
    tendsto_logLogOrder_atTop.eventually_ge_atTop 1,
    hmu_adj_ev, hcorr_nn_ev, herr_ev, hSep_ev,
    hLow_ii_ev, hUp_main_ev] with
    n hn_max hL4 hw1 hMuAdj ⟨hgap_nn, hcorr_nn⟩ herr_n hSep hLow_ii hUp_main hd_main
  have hn3 : 3 ≤ n := le_trans (by omega : 3 ≤ 4) (le_trans (le_max_left _ _) hn_max)
  have hn_Nr : N_root ≤ n := le_trans (le_max_right _ _) hn_max
  have hL_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) hL4
  set L : ℝ := Real.log (n : ℝ)
  set ell : ℝ := Real.log L
  have hell1 : 1 ≤ ell := by dsimp [ell, L]; unfold logLogOrder logOrder at hw1; exact hw1
  obtain ⟨hpad_ii, _, hpad_up⟩ := individualLaws_pad_bounds_v14 hL_pos hell1 hMuAdj
  let Corr_n : Set ℝ := Set.Icc
    (phaseRootCenter n - C_all * logLogOrder n * phaseRootGapRadius n)
    (phaseRootCenter n + C_all * logLogOrder n * phaseRootGapRadius n)
  have hsub_corr : ∀ {C' : ℝ}, C' ≤ C_all →
      Set.Icc (phaseRootCenter n - C' * logLogOrder n * phaseRootGapRadius n)
              (phaseRootCenter n + C' * logLogOrder n * phaseRootGapRadius n) ⊆ Corr_n := by
    intro C' hC' x hx
    have hm := mul_le_mul_of_nonneg_right hC' hgap_nn
    exact ⟨by linarith only [hx.1, hm], by linarith only [hx.2, hm]⟩
  obtain ⟨hch_in, hch_z, hco_in, hco_z⟩ := hr_zeros n hn_Nr
  have hr_ch_all : r_ch n ∈ Corr_n := hsub_corr (le_max_left _ _) (Ioo_subset_Icc_self hch_in)
  have hr_co_all : r_co n ∈ Corr_n := hsub_corr (le_max_left _ _) (Ioo_subset_Icc_self hco_in)
  set δ_n : ℝ := phaseDelta n
  set T_n : ℝ := phaseTarget δ_n
  set D_1 : ℝ := dualValue Sge1 T_n
  set F_st : ℝ := F_star δ_n
  have hS1_eq : {j : ℤ | ((1 : ℕ) : ℤ) ≤ j} = Sge1 := by ext m_idx; simp [Sge1]
  have hSM_eq :
      {j : ℤ | ((0 + 1 : ℕ) : ℤ) ≤ j ∧ j ≤ ((0 + M_main : ℕ) : ℤ)} = S0M M_main := by
    ext m_idx; simp [S0M]
  obtain ⟨hdual_nn_m, hdual_lt_m⟩ := h_main δ_n hd_main
  obtain ⟨⟨r_low0, ⟨hr_low0_ioo, hz_low0⟩, _⟩, ⟨r_lowCo, ⟨hr_lowCo_ioo, hz_lowCo⟩, _⟩, hLowT⟩ := hLow_ii
  obtain ⟨_, _, _, hk_chi_int, hk_zeta_int, _, _, hp_chi_low, hp_zeta_low⟩ :=
    hLowT r_low0 (Ioo_subset_Icc_self hr_low0_ioo) hz_low0
      r_lowCo (Ioo_subset_Icc_self hr_lowCo_ioo) hz_lowCo
  have htd_m : δ_n + ((0 : ℕ) : ℝ) ∈ Set.Icc (criticalPhaseX0 + δ₀) (1 + deltaStar) := by
    push_cast; rw [add_zero]; unfold deltaStar; exact ⟨hd_main.1, by linarith only [hd_main.2]⟩
  obtain ⟨⟨r_upCo, ⟨hr_upCo_ioo, hz_upCo⟩, _⟩, ⟨r_up0, ⟨hr_up0_ioo, hz_up0⟩, _⟩, hUpT⟩ :=
    hUp_main htd_m
  obtain ⟨_, _, hp_co_up, hp_ch_up⟩ := hUpT hr_upCo_ioo hz_upCo hr_up0_ioo hz_up0
  have hr_low0_all := hsub_corr ((le_max_left _ _).trans (le_max_right _ _)) (Ioo_subset_Icc_self hr_low0_ioo)
  have hr_lowCo_all := hsub_corr ((le_max_left _ _).trans (le_max_right _ _)) (Ioo_subset_Icc_self hr_lowCo_ioo)
  have hr_upCo_all := hsub_corr ((le_max_right _ _).trans (le_max_right _ _)) (Ioo_subset_Icc_self hr_upCo_ioo)
  have hr_up0_all := hsub_corr ((le_max_right _ _).trans (le_max_right _ _)) (Ioo_subset_Icc_self hr_up0_ioo)
  set D_up : ℝ := dualValue (S0M M_main) T_n
  have hFst_eq : F_st = D_1 := by
    dsimp [F_st, F_star, D_1]; rw [if_neg (by linarith only [hd_main.1, hδ₀.1])]
  have hD_sand : D_up ≤ F_st ∧ F_st ≤ D_1 := by
    rw [hFst_eq]; exact ⟨by linarith only [hdual_nn_m], le_rfl⟩
  have hs_ch_up_raw := hSep.1 1 0 M_main (by omega) (Nat.zero_le 1) hM_main le_rfl
    0 htau0 0 htau0 (r_ch n) hr_ch_all r_up0 hr_up0_all hch_z hz_up0
  have hs_ch_lo_raw := hSep.1 1 0 M_main (by omega) (Nat.zero_le 1) hM_main le_rfl
    0 htau0 0 htau0 r_low0 hr_low0_all r_up0 hr_up0_all hz_low0 hz_up0
  have hs_co_up_raw := hSep.1 1 0 M_main (by omega) (Nat.zero_le 1) hM_main le_rfl
    (Real.log 2) htauL (Real.log 2) htauL (r_co n) hr_co_all r_upCo hr_upCo_all hco_z hz_upCo
  have hs_co_lo_raw := hSep.1 1 0 M_main (by omega) (Nat.zero_le 1) hM_main le_rfl
    (Real.log 2) htauL (Real.log 2) htauL r_lowCo hr_lowCo_all r_upCo hr_upCo_all hz_lowCo hz_upCo
  rw [hS1_eq, hSM_eq, sub_self, zero_add] at hs_ch_up_raw hs_ch_lo_raw hs_co_up_raw hs_co_lo_raw
  have herr_nn : 0 ≤ K_sep * (n : ℝ) * ell / L ^ 4 := by
    have : 0 ≤ ell := by linarith only [hell1]
    positivity
  have hsep_ch_up :
      |(r_up0 - r_ch n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_up) * ((n : ℝ) / L ^ 3)| ≤
        (2 * K_sep) * (n : ℝ) * ell / L ^ 4 := by
    rw [show (r_up0 - r_ch n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_up) * ((n : ℝ) / L ^ 3) =
      -((r_ch n - r_up0) - (Real.log 2) ^ 2 / 4 * (D_up - D_1) * ((n : ℝ) / L ^ 3)) by ring,
      abs_neg]
    linarith only [hs_ch_up_raw, herr_nn,
      show (2 * K_sep) * (n : ℝ) * ell / L ^ 4 = 2 * (K_sep * (n : ℝ) * ell / L ^ 4) by ring]
  have hsep_ch_lo :
      |(r_low0 - r_ch n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_1) * ((n : ℝ) / L ^ 3)| ≤
        (2 * K_sep) * (n : ℝ) * ell / L ^ 4 := by
    rw [show (r_low0 - r_ch n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_1) * ((n : ℝ) / L ^ 3) =
      ((r_low0 - r_up0) - (Real.log 2) ^ 2 / 4 * (D_up - D_1) * ((n : ℝ) / L ^ 3)) -
        ((r_ch n - r_up0) - (Real.log 2) ^ 2 / 4 * (D_up - D_1) * ((n : ℝ) / L ^ 3)) by ring]
    exact (abs_sub _ _).trans (by
      linarith only [hs_ch_lo_raw, hs_ch_up_raw,
        show (2 * K_sep) * (n : ℝ) * ell / L ^ 4 =
          K_sep * (n : ℝ) * ell / L ^ 4 + K_sep * (n : ℝ) * ell / L ^ 4 by ring])
  have hsep_co_up :
      |(r_upCo - r_co n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_up) * ((n : ℝ) / L ^ 3)| ≤
        (2 * K_sep) * (n : ℝ) * ell / L ^ 4 := by
    rw [show (r_upCo - r_co n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_up) * ((n : ℝ) / L ^ 3) =
      -((r_co n - r_upCo) - (Real.log 2) ^ 2 / 4 * (D_up - D_1) * ((n : ℝ) / L ^ 3)) by ring,
      abs_neg]
    linarith only [hs_co_up_raw, herr_nn,
      show (2 * K_sep) * (n : ℝ) * ell / L ^ 4 = 2 * (K_sep * (n : ℝ) * ell / L ^ 4) by ring]
  have hsep_co_lo :
      |(r_lowCo - r_co n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_1) * ((n : ℝ) / L ^ 3)| ≤
        (2 * K_sep) * (n : ℝ) * ell / L ^ 4 := by
    rw [show (r_lowCo - r_co n) - (Real.log 2) ^ 2 / 4 * (D_1 - D_1) * ((n : ℝ) / L ^ 3) =
      ((r_lowCo - r_upCo) - (Real.log 2) ^ 2 / 4 * (D_up - D_1) * ((n : ℝ) / L ^ 3)) -
        ((r_co n - r_upCo) - (Real.log 2) ^ 2 / 4 * (D_up - D_1) * ((n : ℝ) / L ^ 3)) by ring]
    exact (abs_sub _ _).trans (by
      linarith only [hs_co_lo_raw, hs_co_up_raw,
        show (2 * K_sep) * (n : ℝ) * ell / L ^ 4 =
          K_sep * (n : ℝ) * ell / L ^ 4 + K_sep * (n : ℝ) * ell / L ^ 4 by ring])
  obtain ⟨hpad_upCo, hpad_up0⟩ := hpad_up (hcorr_nn _ hr_upCo_all) (hcorr_nn _ hr_up0_all)
  exact ⟨individual_bracket_prob_le_four_quasiExpTail_v14 chromaticNumberNat hn3
      (hpad_ii (by norm_num) hk_chi_int) hpad_up0 hsep_ch_lo hsep_ch_up
      hD_sand hdual_lt_m.le herr_n hp_chi_low hp_ch_up,
    individual_bracket_prob_le_four_quasiExpTail_v14 cochromaticNumber hn3
      (hpad_ii le_rfl hk_zeta_int) hpad_upCo hsep_co_lo hsep_co_up
      hD_sand hdual_lt_m.le herr_n hp_zeta_low hp_co_up⟩

private theorem individualLaws_quasiExpTail_both_v14
    {N_root : ℕ} {C_root : ℝ} (hC_root_pos : 0 < C_root)
    (r_ch r_co : ℕ → ℝ)
    (hr_zeros : ∀ n ≥ N_root,
      let obj_Sge1 : ℝ → ℝ → ℝ := fun tau s ↦
        (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + s - s * Real.log s +
          s * (profileDeficitAffineA (phaseNat n) +
            profileDeficitAffineB (phaseNat n) * fourSizeTarget n (phaseNat n) s +
            (⨅ l : ℝ,
              (Real.log (∑ i ∈ Finset.Ico 1 (phaseNat n),
                  Real.exp (l * (i : ℝ) +
                    (Real.log ((phaseNat n).descFactorial i : ℝ) -
                      (i : ℝ) * Real.log (phaseNat n : ℝ) -
                      Real.log 2 / 2 * (i : ℝ) ^ 2))) -
                l * fourSizeTarget n (phaseNat n) s)) + tau)
      let Ioo_n : Set ℝ := Set.Ioo
        (phaseRootCenter n - C_root * logLogOrder n * phaseRootGapRadius n)
        (phaseRootCenter n + C_root * logLogOrder n * phaseRootGapRadius n)
      r_ch n ∈ Ioo_n ∧ obj_Sge1 0 (r_ch n) = 0 ∧
      r_co n ∈ Ioo_n ∧ obj_Sge1 (Real.log 2) (r_co n) = 0)
    (eps : ℝ) (heps : 0 < eps) :
    let F_star : ℝ → ℝ := fun d ↦
      if d ≤ criticalPhaseX0 then
        cappedDualValue Sge1 (capThresholdTheta d) (phaseTarget d)
      else
        dualValue Sge1 (phaseTarget d)
    let Psi : ℝ → ℝ := fun d ↦
      (dualValue Sge1 (phaseTarget d) - F_star d) / (4 * Real.log 2)
    (fun n : ℕ ↦ (randomGraphMeasure n).real
      {G : LabeledGraph n |
        eps < |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
          ((chromaticNumberNat G : ℝ) - r_ch n) - Psi (phaseDelta n)|})
      =O[atTop] quasiExpTail ∧
    (fun n : ℕ ↦ (randomGraphMeasure n).real
      {G : LabeledGraph n |
        eps < |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
          ((cochromaticNumber G : ℝ) - r_co n) - Psi (phaseDelta n)|})
      =O[atTop] quasiExpTail := by
  intro F_star Psi
  obtain ⟨δ₀, M_tr, M_main, a₁, M₀, N_mesh, M_cap,
    hδ₀, hM_tr, hM_main, ha₁, hM₀, hN_mesh, hM_cap,
    h_tr, h_main, h_zero, h_mesh, h_cov⟩ := exists_finite_phase_cover_dual_budget heps
  have h_ev_zero :=
    individualLaws_case_zero_ev_v14 hC_root_pos r_ch r_co hr_zeros heps hδ₀ ha₁ hM₀ h_zero
  have h_ev_mesh := Filter.eventually_all.mpr fun j : Fin N_mesh ↦
    individualLaws_case_mesh_ev_v14 hC_root_pos r_ch r_co hr_zeros heps hδ₀ ha₁
      hN_mesh hM_cap h_mesh.1 j (h_mesh.2 j)
  have h_ev_tr :=
    individualLaws_case_tr_ev_v14 hC_root_pos r_ch r_co hr_zeros heps hδ₀ hM_tr h_tr
  have h_ev_main :=
    individualLaws_case_main_ev_v14 hC_root_pos r_ch r_co hr_zeros heps hδ₀ hM_main h_main
  have hpt_both : ∀ᶠ n : ℕ in atTop,
      (randomGraphMeasure n).real {G : LabeledGraph n |
        eps < |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
          ((chromaticNumberNat G : ℝ) - r_ch n) - Psi (phaseDelta n)|} ≤ 4 * quasiExpTail n ∧
      (randomGraphMeasure n).real {G : LabeledGraph n |
        eps < |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
          ((cochromaticNumber G : ℝ) - r_co n) - Psi (phaseDelta n)|} ≤ 4 * quasiExpTail n := by
    filter_upwards [h_ev_zero, h_ev_mesh, h_ev_tr, h_ev_main] with n hz hm htr hmn
    rcases h_cov (phaseDelta n) ⟨phaseDelta_nonneg n, phaseDelta_lt_one n⟩ with
      hd0 | ⟨j, hdj⟩ | hdtr | hdm
    · exact hz hd0
    · exact hm j hdj
    · exact htr hdtr
    · exact hmn hdm
  refine ⟨IsBigO.of_bound 4 ?_, IsBigO.of_bound 4 ?_⟩
  · filter_upwards [hpt_both] with n hn_pt
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
      Real.norm_eq_abs, abs_of_pos (by unfold quasiExpTail; positivity)]
    exact hn_pt.1
  · filter_upwards [hpt_both] with n hn_pt
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
      Real.norm_eq_abs, abs_of_pos (by unfold quasiExpTail; positivity)]
    exact hn_pt.2

/-- **Unconditional Theorem 9.1 `(i)–(iii)` (`main.tex` lines 1211–1246, `0` external hypotheses):**
proves with **zero** hypotheses the complete full-sequence individual `o(n / (log n)³)` laws and
explicit boundary-penalty cancellation for BOTH `χ(G_n)` and `ζ(G_n)` across all phases `δ_n ∈ [0, 1)`:
- constructs `N_root : ℕ`, `C_root > 0`, `A_root > 0`, and `r_ch, r_co : ℕ → ℝ` equal to `0` for
  `n < N_root` and equal for `n ≥ N_root` to the unique corridor zeros `r_{S_{≥ 1}, 0}` and
  `r_{S_{≥ 1}, log 2}` of `𝓛_{S_{≥ 1}}(n, ·)` and `𝓛_{S_{≥ 1}}(n, ·) + (log 2) ·`;
- `(i)` proves continuity, strict decrease on `[0, x₀]`, positivity on `[0, x₀)`, and vanishing on
  `[x₀, 1)` of `Ψ(δ) := (𝓕_{S_{≥ 1}}(T_δ) - 𝓕_*(δ)) / (4 log 2)`, the `(1/4 + O(log log n / log n)) n / (log₂ n)³`
  root separation `r_ch n - r_co n`, and the exact pointwise cancellation identity
  `Y_n(G) - 1/4 = (X_n^χ(G) - X_n^ζ(G)) + ((log₂ n)³ / n · (r_ch n - r_co n) - 1/4)` (hence
  `|(Y_n(G) - 1/4) - (X_n^χ(G) - X_n^ζ(G))| = O(log log n / log n)` uniformly in `G`);
- `(ii)` proves all non-asymptotic oscillation-`1` CGF, sub-Gaussian tail, `√(2/3)` Orlicz `ψ₂`,
  central `L^p`, and running-supremum `ψ₂` (`n ≥ exp 12`) bounds for both `X_n^χ` and `X_n^ζ`;
- `(iii)` proves for both `X_n^χ` and `X_n^ζ` the eventual `2 exp(-2 ϑ² ε² n / (log₂ n)⁶)` single-`n`
  and coupling-independent `∃ N : ℕ` tail-union bounds, almost-sure and expectation convergence to `0`,
  marginal and running-supremum (`S_n^• := ⨆_{m ≥ n} |X_m^•|`) Orlicz `ψ₂` bounds and convergence to `0`,
  square-exponential moment convergence `→ 1` (`M ≥ 0`), `L^p` convergence `→ 0` (`1 ≤ p < ∞`), and
  compact-uniform CGF (`→ 0`) and MGF (`→ 1`) convergence on `[-T, T]` (`T ≥ 0`). -/
theorem erdos625_individualLaws_unconditional.{u₁, u₂, u₃, u₄} :
    let F_star : ℝ → ℝ := fun d ↦
      if d ≤ criticalPhaseX0 then
        cappedDualValue Sge1 (capThresholdTheta d) (phaseTarget d)
      else
        dualValue Sge1 (phaseTarget d)
    let Psi : ℝ → ℝ := fun d ↦
      (dualValue Sge1 (phaseTarget d) - F_star d) / (4 * Real.log 2)
    let obj_Sge1 : ℕ → ℝ → ℝ → ℝ := fun n tau s ↦
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + s - s * Real.log s +
        s * (profileDeficitAffineA (phaseNat n) +
          profileDeficitAffineB (phaseNat n) * fourSizeTarget n (phaseNat n) s +
          (⨅ l : ℝ,
            (Real.log (∑ i ∈ Finset.Ico 1 (phaseNat n),
                Real.exp (l * (i : ℝ) +
                  (Real.log ((phaseNat n).descFactorial i : ℝ) -
                    (i : ℝ) * Real.log (phaseNat n : ℝ) -
                    Real.log 2 / 2 * (i : ℝ) ^ 2))) -
              l * fourSizeTarget n (phaseNat n) s)) + tau)
    (ContinuousOn F_star (Set.Ico (0 : ℝ) 1) ∧
      ContinuousOn Psi (Set.Ico (0 : ℝ) 1) ∧
      StrictAntiOn Psi (Set.Icc (0 : ℝ) criticalPhaseX0) ∧
      Psi 0 =
        (dualValue Sge1 (phaseTarget 0) -
          dualValue (shiftSupportOne Sge1) (phaseTarget 0)) / (4 * Real.log 2) ∧
      0 < Psi 0 ∧
      (∀ d ∈ Set.Ico (0 : ℝ) criticalPhaseX0, 0 < Psi d) ∧
      (∀ d ∈ Set.Ico criticalPhaseX0 1, Psi d = 0)) ∧
    ∃ (N_root : ℕ) (C_root A_root : ℝ) (r_ch r_co : ℕ → ℝ),
      0 < C_root ∧ 0 < A_root ∧
      (∀ n < N_root, r_ch n = 0 ∧ r_co n = 0) ∧
      (∀ n ≥ N_root,
        let Ioo_n : Set ℝ := Set.Ioo
          (phaseRootCenter n - C_root * logLogOrder n * phaseRootGapRadius n)
          (phaseRootCenter n + C_root * logLogOrder n * phaseRootGapRadius n)
        r_ch n ∈ Ioo_n ∧ obj_Sge1 n 0 (r_ch n) = 0 ∧
        (∀ y ∈ Ioo_n, obj_Sge1 n 0 y = 0 → y = r_ch n) ∧
        r_co n ∈ Ioo_n ∧ obj_Sge1 n (Real.log 2) (r_co n) = 0 ∧
        (∀ y ∈ Ioo_n, obj_Sge1 n (Real.log 2) y = 0 → y = r_co n) ∧
        |fourSizeTarget n (phaseNat n) (r_ch n) - phaseTarget (phaseDelta n)| ≤
          A_root * logLogOrder n / logOrder n ∧
        |fourSizeTarget n (phaseNat n) (r_co n) - phaseTarget (phaseDelta n)| ≤
          A_root * logLogOrder n / logOrder n) ∧
      (let Y : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
         (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
           ((chromaticNumberNat G : ℝ) - (cochromaticNumber G : ℝ))
       let X_chi : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
         (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
           ((chromaticNumberNat G : ℝ) - r_ch n) - Psi (phaseDelta n)
       let X_zeta : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
         (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
           ((cochromaticNumber G : ℝ) - r_co n) - Psi (phaseDelta n)
       ((∃ K_sep : ℝ, 0 < K_sep ∧ ∀ᶠ n : ℕ in atTop,
           |(r_ch n - r_co n) - (1 / 4 : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3)| ≤
             K_sep * (n : ℝ) * Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 4 ∧
           |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (r_ch n - r_co n) - 1 / 4| ≤
             K_sep * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ∧
         (∀ n : ℕ, ∀ G : LabeledGraph n,
           Y n G - 1 / 4 =
             (X_chi n G - X_zeta n G) +
               ((Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (r_ch n - r_co n) - 1 / 4))) ∧
       ((let meanX : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X_chi n H ∂randomGraphMeasure n
         (∀ {n : ℕ}, 2 ≤ n → ∀ lam : ℝ,
           0 ≤ Real.log (∫ G : LabeledGraph n, Real.exp (lam * X_chi n G) ∂randomGraphMeasure n) -
               lam * meanX n ∧
             Real.log (∫ G : LabeledGraph n, Real.exp (lam * X_chi n G) ∂randomGraphMeasure n) -
               lam * meanX n ≤
             lam ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ))) ∧
         (∀ {n : ℕ}, 2 ≤ n → ∀ {u_thr : ℝ}, 0 ≤ u_thr →
           (randomGraphMeasure n).real {G : LabeledGraph n | u_thr ≤ |X_chi n G - meanX n|} ≤
             2 * Real.exp (-2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
         (∀ {n : ℕ}, 2 ≤ n →
           let S_X : Set ℝ := {s : ℝ | 0 < s ∧
             (∫ G : LabeledGraph n, Real.exp ((X_chi n G - meanX n) ^ 2 / s ^ 2)
               ∂randomGraphMeasure n) ≤ 2}
           S_X.Nonempty ∧ BddBelow S_X ∧
             sInf S_X ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) ∧
         (∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℝ}, 1 ≤ p →
           (∫ G : LabeledGraph n, |X_chi n G - meanX n| ^ p ∂randomGraphMeasure n) ≤
             2 * (p * (Real.logb 2 (n : ℝ)) ^ 6 / (4 * Real.exp 1 * (n : ℝ))) ^ (p / 2)) ∧
         (∀ {Ω : Type u₁} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
           (G : ∀ m : ℕ, Ω → LabeledGraph m),
           (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
           ∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
             let SupX : Ω → ℝ := fun ω ↦
               ⨆ m : {m : ℕ // n ≤ m}, |X_chi m.1 (G m.1 ω) - meanX m.1|
             let S_supX : Set ℝ := {s : ℝ | 0 < s ∧
               Integrable (fun ω ↦ Real.exp ((SupX ω) ^ 2 / s ^ 2)) ℙ ∧
               (∫ ω : Ω, Real.exp ((SupX ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
             (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦
               |X_chi m.1 (G m.1 ω) - meanX m.1|)) ∧
               AEStronglyMeasurable SupX ℙ ∧
               S_supX.Nonempty ∧ BddBelow S_supX ∧
               sInf S_supX ≤
                 2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))) ∧
        (let meanX : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X_zeta n H ∂randomGraphMeasure n
         (∀ {n : ℕ}, 2 ≤ n → ∀ lam : ℝ,
           0 ≤ Real.log (∫ G : LabeledGraph n, Real.exp (lam * X_zeta n G) ∂randomGraphMeasure n) -
               lam * meanX n ∧
             Real.log (∫ G : LabeledGraph n, Real.exp (lam * X_zeta n G) ∂randomGraphMeasure n) -
               lam * meanX n ≤
             lam ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ))) ∧
         (∀ {n : ℕ}, 2 ≤ n → ∀ {u_thr : ℝ}, 0 ≤ u_thr →
           (randomGraphMeasure n).real {G : LabeledGraph n | u_thr ≤ |X_zeta n G - meanX n|} ≤
             2 * Real.exp (-2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
         (∀ {n : ℕ}, 2 ≤ n →
           let S_X : Set ℝ := {s : ℝ | 0 < s ∧
             (∫ G : LabeledGraph n, Real.exp ((X_zeta n G - meanX n) ^ 2 / s ^ 2)
               ∂randomGraphMeasure n) ≤ 2}
           S_X.Nonempty ∧ BddBelow S_X ∧
             sInf S_X ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) ∧
         (∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℝ}, 1 ≤ p →
           (∫ G : LabeledGraph n, |X_zeta n G - meanX n| ^ p ∂randomGraphMeasure n) ≤
             2 * (p * (Real.logb 2 (n : ℝ)) ^ 6 / (4 * Real.exp 1 * (n : ℝ))) ^ (p / 2)) ∧
         (∀ {Ω : Type u₁} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
           (G : ∀ m : ℕ, Ω → LabeledGraph m),
           (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
           ∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
             let SupX : Ω → ℝ := fun ω ↦
               ⨆ m : {m : ℕ // n ≤ m}, |X_zeta m.1 (G m.1 ω) - meanX m.1|
             let S_supX : Set ℝ := {s : ℝ | 0 < s ∧
               Integrable (fun ω ↦ Real.exp ((SupX ω) ^ 2 / s ^ 2)) ℙ ∧
               (∫ ω : Ω, Real.exp ((SupX ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
             (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦
               |X_zeta m.1 (G m.1 ω) - meanX m.1|)) ∧
               AEStronglyMeasurable SupX ℙ ∧
               S_supX.Nonempty ∧ BddBelow S_supX ∧
               sInf S_supX ≤
                 2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))))) ∧
       ((let meanX : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X_chi n H ∂randomGraphMeasure n
         let S_X0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
           (∫ G : LabeledGraph n, Real.exp ((X_chi n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
         (∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
           ∀ᶠ n : ℕ in atTop,
             (randomGraphMeasure n).real {G : LabeledGraph n | eps < |X_chi n G|} ≤
               2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
         (∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
           ∃ N : ℕ,
             ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
               (G : ∀ m : ℕ, Ω → LabeledGraph m),
               (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
               ∀ n ≥ N,
                 ℙ.real {ω : Ω | ∃ m ≥ n, eps < |X_chi m (G m ω)|} ≤
                   2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
         (∀ {Ω : Type u₃} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
           (G : ∀ m : ℕ, Ω → LabeledGraph m),
           (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
           ∀ᵐ ω ∂ℙ, Tendsto (fun n : ℕ ↦ X_chi n (G n ω)) atTop (nhds 0)) ∧
         Tendsto meanX atTop (nhds 0) ∧
         (∀ {n : ℕ}, 2 ≤ n →
           (S_X0 n).Nonempty ∧ BddBelow (S_X0 n) ∧
             sInf (S_X0 n) ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
               |meanX n| / Real.sqrt (Real.log 2)) ∧
         Tendsto (fun n : ℕ ↦ sInf (S_X0 n)) atTop (nhds 0) ∧
         (∀ {Ω : Type u₄} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
           (G : ∀ m : ℕ, Ω → LabeledGraph m),
           (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
           let SupMeanX : ℕ → ℝ := fun n ↦ ⨆ m : {m : ℕ // n ≤ m}, |meanX m.1|
           let SupX0 : ℕ → Ω → ℝ := fun n ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X_chi m.1 (G m.1 ω)|
           let S_supX0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
             Integrable (fun ω ↦ Real.exp ((SupX0 n ω) ^ 2 / s ^ 2)) ℙ ∧
             (∫ ω : Ω, Real.exp ((SupX0 n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
           (∀ {n : ℕ}, 2 ≤ n →
             BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |meanX m.1|) ∧
             (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X_chi m.1 (G m.1 ω)|)) ∧
             AEStronglyMeasurable (SupX0 n) ℙ) ∧
           (∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
             (S_supX0 n).Nonempty ∧ BddBelow (S_supX0 n) ∧
               sInf (S_supX0 n) ≤
                 2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
                   SupMeanX n / Real.sqrt (Real.log 2)) ∧
           Tendsto (fun n : ℕ ↦ sInf (S_supX0 n)) atTop (nhds 0) ∧
           (∀ {M : ℝ}, 0 ≤ M →
             (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ Real.exp (M * (SupX0 n ω) ^ 2)) ℙ) ∧
               Tendsto (fun n : ℕ ↦ ∫ ω : Ω, Real.exp (M * (SupX0 n ω) ^ 2) ∂ℙ) atTop (nhds 1)) ∧
           (∀ {p : ℝ}, 1 ≤ p →
             (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ (SupX0 n ω) ^ p) ℙ) ∧
               Tendsto (fun n : ℕ ↦ ∫ ω : Ω, (SupX0 n ω) ^ p ∂ℙ) atTop (nhds 0))) ∧
         (∀ {M : ℝ}, 0 ≤ M →
           Tendsto (fun n : ℕ ↦
               ∫ G : LabeledGraph n, Real.exp (M * (X_chi n G) ^ 2) ∂randomGraphMeasure n)
             atTop (nhds 1)) ∧
         (∀ {p : ℝ}, 1 ≤ p →
           Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, |X_chi n G| ^ p ∂randomGraphMeasure n)
             atTop (nhds 0)) ∧
         (∀ {T : ℝ}, 0 ≤ T →
           TendstoUniformlyOn
             (fun n t ↦ Real.log (∫ G : LabeledGraph n, Real.exp (t * X_chi n G) ∂randomGraphMeasure n))
             (fun _ ↦ 0) atTop (Set.Icc (-T) T) ∧
           TendstoUniformlyOn
             (fun n t ↦ ∫ G : LabeledGraph n, Real.exp (t * X_chi n G) ∂randomGraphMeasure n)
             (fun _ ↦ 1) atTop (Set.Icc (-T) T) ∧
           Tendsto
             (fun n : ℕ ↦ sSup ((fun t : ℝ ↦
               |Real.log (∫ G : LabeledGraph n, Real.exp (t * X_chi n G) ∂randomGraphMeasure n)|) ''
               Set.Icc (-T) T))
             atTop (nhds 0) ∧
           Tendsto
             (fun n : ℕ ↦ sSup ((fun t : ℝ ↦
               |(∫ G : LabeledGraph n, Real.exp (t * X_chi n G) ∂randomGraphMeasure n) - 1|) ''
               Set.Icc (-T) T))
             atTop (nhds 0))) ∧
        (let meanX : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X_zeta n H ∂randomGraphMeasure n
         let S_X0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
           (∫ G : LabeledGraph n, Real.exp ((X_zeta n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
         (∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
           ∀ᶠ n : ℕ in atTop,
             (randomGraphMeasure n).real {G : LabeledGraph n | eps < |X_zeta n G|} ≤
               2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
         (∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
           ∃ N : ℕ,
             ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
               (G : ∀ m : ℕ, Ω → LabeledGraph m),
               (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
               ∀ n ≥ N,
                 ℙ.real {ω : Ω | ∃ m ≥ n, eps < |X_zeta m (G m ω)|} ≤
                   2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
         (∀ {Ω : Type u₃} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
           (G : ∀ m : ℕ, Ω → LabeledGraph m),
           (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
           ∀ᵐ ω ∂ℙ, Tendsto (fun n : ℕ ↦ X_zeta n (G n ω)) atTop (nhds 0)) ∧
         Tendsto meanX atTop (nhds 0) ∧
         (∀ {n : ℕ}, 2 ≤ n →
           (S_X0 n).Nonempty ∧ BddBelow (S_X0 n) ∧
             sInf (S_X0 n) ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
               |meanX n| / Real.sqrt (Real.log 2)) ∧
         Tendsto (fun n : ℕ ↦ sInf (S_X0 n)) atTop (nhds 0) ∧
         (∀ {Ω : Type u₄} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
           (G : ∀ m : ℕ, Ω → LabeledGraph m),
           (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
           let SupMeanX : ℕ → ℝ := fun n ↦ ⨆ m : {m : ℕ // n ≤ m}, |meanX m.1|
           let SupX0 : ℕ → Ω → ℝ := fun n ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X_zeta m.1 (G m.1 ω)|
           let S_supX0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
             Integrable (fun ω ↦ Real.exp ((SupX0 n ω) ^ 2 / s ^ 2)) ℙ ∧
             (∫ ω : Ω, Real.exp ((SupX0 n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
           (∀ {n : ℕ}, 2 ≤ n →
             BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |meanX m.1|) ∧
             (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X_zeta m.1 (G m.1 ω)|)) ∧
             AEStronglyMeasurable (SupX0 n) ℙ) ∧
           (∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
             (S_supX0 n).Nonempty ∧ BddBelow (S_supX0 n) ∧
               sInf (S_supX0 n) ≤
                 2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
                   SupMeanX n / Real.sqrt (Real.log 2)) ∧
           Tendsto (fun n : ℕ ↦ sInf (S_supX0 n)) atTop (nhds 0) ∧
           (∀ {M : ℝ}, 0 ≤ M →
             (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ Real.exp (M * (SupX0 n ω) ^ 2)) ℙ) ∧
               Tendsto (fun n : ℕ ↦ ∫ ω : Ω, Real.exp (M * (SupX0 n ω) ^ 2) ∂ℙ) atTop (nhds 1)) ∧
           (∀ {p : ℝ}, 1 ≤ p →
             (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ (SupX0 n ω) ^ p) ℙ) ∧
               Tendsto (fun n : ℕ ↦ ∫ ω : Ω, (SupX0 n ω) ^ p ∂ℙ) atTop (nhds 0))) ∧
         (∀ {M : ℝ}, 0 ≤ M →
           Tendsto (fun n : ℕ ↦
               ∫ G : LabeledGraph n, Real.exp (M * (X_zeta n G) ^ 2) ∂randomGraphMeasure n)
             atTop (nhds 1)) ∧
         (∀ {p : ℝ}, 1 ≤ p →
           Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, |X_zeta n G| ^ p ∂randomGraphMeasure n)
             atTop (nhds 0)) ∧
         (∀ {T : ℝ}, 0 ≤ T →
           TendstoUniformlyOn
             (fun n t ↦ Real.log (∫ G : LabeledGraph n, Real.exp (t * X_zeta n G) ∂randomGraphMeasure n))
             (fun _ ↦ 0) atTop (Set.Icc (-T) T) ∧
           TendstoUniformlyOn
             (fun n t ↦ ∫ G : LabeledGraph n, Real.exp (t * X_zeta n G) ∂randomGraphMeasure n)
             (fun _ ↦ 1) atTop (Set.Icc (-T) T) ∧
           Tendsto
             (fun n : ℕ ↦ sSup ((fun t : ℝ ↦
               |Real.log (∫ G : LabeledGraph n, Real.exp (t * X_zeta n G) ∂randomGraphMeasure n)|) ''
               Set.Icc (-T) T))
             atTop (nhds 0) ∧
           Tendsto
             (fun n : ℕ ↦ sSup ((fun t : ℝ ↦
               |(∫ G : LabeledGraph n, Real.exp (t * X_zeta n G) ∂randomGraphMeasure n) - 1|) ''
               Set.Icc (-T) T))
             atTop (nhds 0))))) := by
  intro F_star Psi obj_Sge1
  have hPsi_pkg := boundaryPenaltyPsi_continuity_pos_and_strictAntiOn
  refine ⟨hPsi_pkg, ?_⟩
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have htau0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.log 2) := ⟨le_rfl, hq_pos.le⟩
  have htauL : Real.log 2 ∈ Set.Icc (0 : ℝ) (Real.log 2) := ⟨hq_pos.le, le_rfl⟩
  obtain ⟨C_root, A_root, hC_root_pos, hA_root_pos, hInf_ev⟩ :=
    exists_pos_eventually_existsUnique_infinitePhaseObjective_zero_logLogCorridor
  have hr_bds_ev : ∀ᶠ n : ℕ in atTop,
      ∀ r ∈ Set.Ioo (phaseRootCenter n - C_root * logLogOrder n * phaseRootGapRadius n)
                    (phaseRootCenter n + C_root * logLogOrder n * phaseRootGapRadius n),
        |(n : ℝ) / r - phaseRootS0 n| ≤ A_root * logLogOrder n / logOrder n →
        0 < r ∧ r ≤ (n : ℝ) := by
    have hsmall : ∀ᶠ n : ℕ in atTop, A_root * logLogOrder n / logOrder n ≤ 1 := by
      have hb := logLogOrder_isLittleO_logOrder.bound (show (0 : ℝ) < 1 / (A_root + 1) by positivity)
      filter_upwards [hb, tendsto_logOrder_atTop.eventually_ge_atTop 1,
        tendsto_logLogOrder_atTop.eventually_gt_atTop 0] with n h1 hL hll
      have hL_pos : 0 < logOrder n := lt_of_lt_of_le zero_lt_one hL
      rw [Real.norm_eq_abs, abs_of_pos hll, Real.norm_eq_abs, abs_of_pos hL_pos] at h1
      rw [div_le_iff₀ hL_pos]
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ A_root + 1)
      have hc : (A_root + 1) * (1 / (A_root + 1) * logOrder n) = logOrder n := by
        field_simp [(show (0 : ℝ) < A_root + 1 by positivity).ne']
      have ha : A_root * logLogOrder n ≤ (A_root + 1) * logLogOrder n :=
        mul_le_mul_of_nonneg_right (by linarith) hll.le
      linarith
    filter_upwards [eventually_ge_atTop 4, eventually_five_lt_phaseNat,
      eventually_phaseRoot_domain_pos_and_target_corridor, hsmall] with n hn4 h5 hdom hsm r _ hinv
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    obtain ⟨_, h2hi⟩ := two_div_log_two_bounds
    have hs0_ge2 : (2 : ℝ) ≤ phaseRootS0 n := by
      rw [phaseRootS0, alphaZero_eq_phaseNat_add_delta hdom.1]
      unfold q
      have ha6 : (6 : ℝ) ≤ (phaseNat n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h5
      linarith [phaseDelta_nonneg n, h2hi, ha6]
    have hdiv_ge1 : 1 ≤ (n : ℝ) / r := by linarith [(abs_le.mp hinv).1, hs0_ge2, hsm]
    have hr_pos : 0 < r := by
      by_contra hnp
      have hle0 : (n : ℝ) / r ≤ 0 := div_nonpos_of_nonneg_of_nonpos hn_pos.le (not_lt.mp hnp)
      linarith
    exact ⟨hr_pos, (one_le_div hr_pos).mp hdiv_ge1⟩
  obtain ⟨N_root, hN_root⟩ := Filter.eventually_atTop.mp (hInf_ev.and hr_bds_ev)
  let r_ch : ℕ → ℝ := fun n ↦
    if h : N_root ≤ n then ((hN_root n h).1 1 (by omega) 0 htau0).2.1.choose else 0
  let r_co : ℕ → ℝ := fun n ↦
    if h : N_root ≤ n then ((hN_root n h).1 1 (by omega) (Real.log 2) htauL).2.1.choose else 0
  have hr_below : ∀ n < N_root, r_ch n = 0 ∧ r_co n = 0 := fun n hn ↦ by
    dsimp [r_ch, r_co]; rw [dif_neg (not_le.mpr hn), dif_neg (not_le.mpr hn)]; exact ⟨rfl, rfl⟩
  have hr_above : ∀ n ≥ N_root,
      let Ioo_n : Set ℝ := Set.Ioo
        (phaseRootCenter n - C_root * logLogOrder n * phaseRootGapRadius n)
        (phaseRootCenter n + C_root * logLogOrder n * phaseRootGapRadius n)
      r_ch n ∈ Ioo_n ∧ obj_Sge1 n 0 (r_ch n) = 0 ∧
      (∀ y ∈ Ioo_n, obj_Sge1 n 0 y = 0 → y = r_ch n) ∧
      r_co n ∈ Ioo_n ∧ obj_Sge1 n (Real.log 2) (r_co n) = 0 ∧
      (∀ y ∈ Ioo_n, obj_Sge1 n (Real.log 2) y = 0 → y = r_co n) ∧
      |fourSizeTarget n (phaseNat n) (r_ch n) - phaseTarget (phaseDelta n)| ≤
        A_root * logLogOrder n / logOrder n ∧
      |fourSizeTarget n (phaseNat n) (r_co n) - phaseTarget (phaseDelta n)| ≤
        A_root * logLogOrder n / logOrder n := by
    intro n hn Ioo_n
    have hch_ex := ((hN_root n hn).1 1 (by omega) 0 htau0).2.1
    have hco_ex := ((hN_root n hn).1 1 (by omega) (Real.log 2) htauL).2.1
    have hch_tar := ((hN_root n hn).1 1 (by omega) 0 htau0).2.2
    have hco_tar := ((hN_root n hn).1 1 (by omega) (Real.log 2) htauL).2.2
    obtain ⟨⟨hch_in, hch_z⟩, hch_uniq⟩ := hch_ex.choose_spec
    obtain ⟨⟨hco_in, hco_z⟩, hco_uniq⟩ := hco_ex.choose_spec
    have hrch_eq : r_ch n = hch_ex.choose := dif_pos hn
    have hrco_eq : r_co n = hco_ex.choose := dif_pos hn
    rw [hrch_eq, hrco_eq]
    exact ⟨hch_in, hch_z, fun y hy hz ↦ hch_uniq y ⟨hy, hz⟩,
      hco_in, hco_z, fun y hy hz ↦ hco_uniq y ⟨hy, hz⟩,
      (hch_tar _ hch_in hch_z).2, (hco_tar _ hco_in hco_z).2⟩
  have hr_0n : ∀ n : ℕ, (0 ≤ r_ch n ∧ r_ch n ≤ (n : ℝ)) ∧ (0 ≤ r_co n ∧ r_co n ≤ (n : ℝ)) := by
    intro n
    by_cases hn : N_root ≤ n
    · obtain ⟨hch_in, hch_z, -, hco_in, hco_z, -, -, -⟩ := hr_above n hn
      have hi_ch := (((hN_root n hn).1 1 (by omega) 0 htau0).2.2 (r_ch n) hch_in hch_z).1
      have hi_co := (((hN_root n hn).1 1 (by omega) (Real.log 2) htauL).2.2 (r_co n) hco_in hco_z).1
      obtain ⟨hch_pos, hch_le⟩ := (hN_root n hn).2 (r_ch n) hch_in hi_ch
      obtain ⟨hco_pos, hco_le⟩ := (hN_root n hn).2 (r_co n) hco_in hi_co
      exact ⟨⟨hch_pos.le, hch_le⟩, ⟨hco_pos.le, hco_le⟩⟩
    · obtain ⟨hz1, hz2⟩ := hr_below n (not_le.mp hn)
      rw [hz1, hz2]; exact ⟨⟨le_rfl, Nat.cast_nonneg n⟩, ⟨le_rfl, Nat.cast_nonneg n⟩⟩
  refine ⟨N_root, C_root, A_root, r_ch, r_co, hC_root_pos, hA_root_pos, hr_below, hr_above, ?_⟩
  intro Y X_chi X_zeta
  have hpart_i :
      (∃ K_sep : ℝ, 0 < K_sep ∧ ∀ᶠ n : ℕ in atTop,
        |(r_ch n - r_co n) - (1 / 4 : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3)| ≤
          K_sep * (n : ℝ) * Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 4 ∧
        |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (r_ch n - r_co n) - 1 / 4| ≤
          K_sep * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ∧
      (∀ n : ℕ, ∀ G : LabeledGraph n,
        Y n G - 1 / 4 =
          (X_chi n G - X_zeta n G) +
            ((Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (r_ch n - r_co n) - 1 / 4)) := by
    refine ⟨?_, fun n G ↦ by dsimp [Y, X_chi, X_zeta]; ring⟩
    obtain ⟨C_w7, _, hC_w7_pos, _, hWin7_ev⟩ :=
      exists_pos_eventually_existsUnique_windowPhaseObjective_zero_logLogCorridor (M := 7) le_rfl
    set C_s0 : ℝ := max C_root C_w7
    have hCs0_pos : 0 < C_s0 := lt_max_of_lt_left hC_root_pos
    obtain ⟨K₀, hK₀_pos, hSep7_ev⟩ :=
      eventually_allSupport_corridorRoot_separation_and_prop53_iii 7 C_s0 hCs0_pos.le
    set K_out : ℝ := max (2 * K₀) (2 * K₀ / (Real.log 2) ^ 3)
    have hK_out_pos : 0 < K_out := lt_max_of_lt_left (by positivity)
    refine ⟨K_out, hK_out_pos, ?_⟩
    filter_upwards [eventually_ge_atTop (max 3 N_root),
      tendsto_logLogOrder_atTop.eventually_ge_atTop 1,
      eventually_phaseRoot_domain_pos_and_target_corridor,
      hWin7_ev, hSep7_ev] with n hn_max hw1 hdom hW7 hSep7
    have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn_max
    have hn_Nr : N_root ≤ n := le_trans (le_max_right _ _) hn_max
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := by unfold logLogOrder logOrder at hw1; linarith
    have hgap_nn : 0 ≤ logLogOrder n * phaseRootGapRadius n := by
      unfold phaseRootGapRadius
      exact mul_nonneg (by linarith) (div_nonneg (div_nonneg hn_pos.le hdom.2.1.le) (sq_nonneg _))
    obtain ⟨hch_in, hch_z, -, hco_in, hco_z, -, -, -⟩ := hr_above n hn_Nr
    obtain ⟨r_w7, ⟨hr_w7_in, hz_w7⟩, _⟩ := (hW7 0 (Nat.zero_le 1) 0 htau0).2.1
    have hsub_r : ∀ {C' : ℝ}, C' ≤ C_s0 →
        Set.Ioo (phaseRootCenter n - C' * logLogOrder n * phaseRootGapRadius n)
                (phaseRootCenter n + C' * logLogOrder n * phaseRootGapRadius n) ⊆
        Set.Icc (phaseRootCenter n - C_s0 * logLogOrder n * phaseRootGapRadius n)
                (phaseRootCenter n + C_s0 * logLogOrder n * phaseRootGapRadius n) := by
      intro C' hC' x hx
      have hm := mul_le_mul_of_nonneg_right hC' hgap_nn
      exact ⟨by linarith [hx.1, hm], by linarith [hx.2, hm]⟩
    have hs_ch := hSep7.1 1 0 7 (by omega) (Nat.zero_le 1) le_rfl le_rfl
      0 htau0 0 htau0 (r_ch n) (hsub_r (le_max_left _ _) hch_in)
      r_w7 (hsub_r (le_max_right _ _) hr_w7_in) hch_z hz_w7
    have hs_co := hSep7.1 1 0 7 (by omega) (Nat.zero_le 1) le_rfl le_rfl
      (Real.log 2) htauL 0 htau0 (r_co n) (hsub_r (le_max_left _ _) hco_in)
      r_w7 (hsub_r (le_max_right _ _) hr_w7_in) hco_z hz_w7
    have hmain_id :
        (1 / 4 : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3) =
          (Real.log 2) ^ 2 / 4 * (Real.log 2) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) := by
      rw [Real.logb, div_pow]; field_simp [hn_pos.ne', hL_pos.ne', hq_pos.ne']
    have hdiff_id :
        ((r_ch n - r_co n) - (1 / 4 : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3)) =
          ((r_ch n - r_w7) - (Real.log 2) ^ 2 / 4 *
              ((0 : ℝ) - 0 +
                dualValue {j : ℤ | ((0 + 1 : ℕ) : ℤ) ≤ j ∧ j ≤ ((0 + 7 : ℕ) : ℤ)}
                  (phaseTarget (phaseDelta n)) -
                dualValue {j : ℤ | ((1 : ℕ) : ℤ) ≤ j} (phaseTarget (phaseDelta n))) *
              ((n : ℝ) / (Real.log (n : ℝ)) ^ 3)) -
            ((r_co n - r_w7) - (Real.log 2) ^ 2 / 4 *
              ((0 : ℝ) - Real.log 2 +
                dualValue {j : ℤ | ((0 + 1 : ℕ) : ℤ) ≤ j ∧ j ≤ ((0 + 7 : ℕ) : ℤ)}
                  (phaseTarget (phaseDelta n)) -
                dualValue {j : ℤ | ((1 : ℕ) : ℤ) ≤ j} (phaseTarget (phaseDelta n))) *
              ((n : ℝ) / (Real.log (n : ℝ)) ^ 3)) := by
      rw [hmain_id]; ring
    have hraw_sep :
        |(r_ch n - r_co n) - (1 / 4 : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3)| ≤
          2 * K₀ * (n : ℝ) * Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 4 := by
      rw [hdiff_id]
      exact (abs_sub _ _).trans (by
        linarith [hs_ch, hs_co,
          show 2 * K₀ * (n : ℝ) * Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 4 =
            K₀ * (n : ℝ) * Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 4 +
              K₀ * (n : ℝ) * Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 4 by ring])
    have hb1 :
        |(r_ch n - r_co n) - (1 / 4 : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3)| ≤
          K_out * (n : ℝ) * Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 4 :=
      hraw_sep.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hn_pos.le) hll_nn) (by positivity))
    have hsc_id :
        (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (r_ch n - r_co n) - 1 / 4 =
          ((Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ)) *
            ((r_ch n - r_co n) - (1 / 4 : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3)) := by
      have hlb_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hL_pos hq_pos
      field_simp [hn_pos.ne', hlb_pos.ne']
    have hb2 :
        |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (r_ch n - r_co n) - 1 / 4| ≤
          K_out * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
      have hlb_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hL_pos hq_pos
      rw [hsc_id, abs_mul, abs_of_pos (div_pos (pow_pos hlb_pos 3) hn_pos)]
      calc (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
              |(r_ch n - r_co n) - (1 / 4 : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3)|
          ≤ (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
              (2 * K₀ * (n : ℝ) * Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) :=
            mul_le_mul_of_nonneg_left hraw_sep (by positivity)
        _ = (2 * K₀ / (Real.log 2) ^ 3) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
            rw [Real.logb, div_pow]; field_simp [hn_pos.ne', hL_pos.ne', hq_pos.ne']
        _ ≤ K_out * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hll_nn) hL_pos.le
    exact ⟨hb1, hb2⟩
  have hPsi_bds : ∀ n : ℕ, 0 ≤ Psi (phaseDelta n) ∧ Psi (phaseDelta n) ≤ Psi 0 := by
    intro n
    obtain ⟨⟨hx0_lo, _⟩, -, -, -⟩ := criticalPhaseX0_bounds_and_sign
    have hd_ico : phaseDelta n ∈ Set.Ico (0 : ℝ) 1 := ⟨phaseDelta_nonneg n, phaseDelta_lt_one n⟩
    by_cases hlt : phaseDelta n < criticalPhaseX0
    · refine ⟨(hPsi_pkg.2.2.2.2.2.1 (phaseDelta n) ⟨hd_ico.1, hlt⟩).le, ?_⟩
      rcases eq_or_lt_of_le hd_ico.1 with h0 | hpos
      · rw [← h0]
      · exact (hPsi_pkg.2.2.1 ⟨le_rfl, by linarith⟩ ⟨hd_ico.1, hlt.le⟩ hpos).le
    · have hz : Psi (phaseDelta n) = 0 :=
        hPsi_pkg.2.2.2.2.2.2 (phaseDelta n) ⟨not_lt.mp hlt, hd_ico.2⟩
      rw [hz]
      exact ⟨le_rfl, hPsi_pkg.2.2.2.2.1.le⟩
  have hbdd_both : ∀ᶠ n : ℕ in atTop,
      (∀ G : LabeledGraph n, |X_chi n G| ≤ 2 * (Real.logb 2 (n : ℝ)) ^ 3) ∧
      (∀ G : LabeledGraph n, |X_zeta n G| ≤ 2 * (Real.logb 2 (n : ℝ)) ^ 3) := by
    filter_upwards [eventually_ge_atTop 2,
      tendsto_logOrder_atTop.eventually_ge_atTop (Real.log 2 * (Psi 0 + 1))] with n hn2 hL_big
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlb_ge : Psi 0 ≤ (Real.logb 2 (n : ℝ)) ^ 3 := by
      have hlb1 : Psi 0 + 1 ≤ Real.logb 2 (n : ℝ) := by
        rw [Real.logb, le_div_iff₀ hq_pos]
        unfold logOrder at hL_big; linarith
      have hpsi0_nn : 0 ≤ Psi 0 := hPsi_pkg.2.2.2.2.1.le
      have hge1 : 1 ≤ Real.logb 2 (n : ℝ) := by linarith
      have hpow : Real.logb 2 (n : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ 3 := by
        simpa using pow_le_pow_right₀ hge1 (by omega : 1 ≤ 3)
      linarith
    have hsc_nn : 0 ≤ (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) := by
      rw [Real.logb]
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have := Real.log_nonneg h1n
      positivity
    refine ⟨fun G ↦ ?_, fun G ↦ ?_⟩
    · have hchi_nn : (0 : ℝ) ≤ (chromaticNumberNat G : ℝ) := Nat.cast_nonneg _
      have hchi_le : (chromaticNumberNat G : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by simpa [Fintype.card_fin] using chromaticNumberNat_le_card G)
      have habs_diff : |(chromaticNumberNat G : ℝ) - r_ch n| ≤ (n : ℝ) :=
        abs_le.mpr ⟨by linarith [(hr_0n n).1.2, hchi_nn],
          by linarith [(hr_0n n).1.1, hchi_le]⟩
      have hterm1 : |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_ch n)| ≤
          (Real.logb 2 (n : ℝ)) ^ 3 := by
        rw [abs_mul, abs_of_nonneg hsc_nn]
        exact (mul_le_mul_of_nonneg_left habs_diff hsc_nn).trans_eq (div_mul_cancel₀ _ hn_pos.ne')
      dsimp [X_chi]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (hPsi_bds n).1]; linarith [(hPsi_bds n).2, hlb_ge])
    · have hzeta_nn : (0 : ℝ) ≤ (cochromaticNumber G : ℝ) := Nat.cast_nonneg _
      have hzeta_le : (cochromaticNumber G : ℝ) ≤ (n : ℝ) := by
        have h1 : cochromaticNumber G ≤ chromaticNumberNat G := cochromaticNumber_le_chromaticNumber G
        have h2 : chromaticNumberNat G ≤ n := by
          simpa [Fintype.card_fin] using chromaticNumberNat_le_card G
        exact_mod_cast h1.trans h2
      have habs_diff : |(cochromaticNumber G : ℝ) - r_co n| ≤ (n : ℝ) :=
        abs_le.mpr ⟨by linarith [(hr_0n n).2.2, hzeta_nn],
          by linarith [(hr_0n n).2.1, hzeta_le]⟩
      have hterm1 : |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_co n)| ≤
          (Real.logb 2 (n : ℝ)) ^ 3 := by
        rw [abs_mul, abs_of_nonneg hsc_nn]
        exact (mul_le_mul_of_nonneg_left habs_diff hsc_nn).trans_eq (div_mul_cancel₀ _ hn_pos.ne')
      dsimp [X_zeta]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (hPsi_bds n).1]; linarith [(hPsi_bds n).2, hlb_ge])
  have hr_zeros : ∀ n ≥ N_root,
      let Ioo_n : Set ℝ := Set.Ioo
        (phaseRootCenter n - C_root * logLogOrder n * phaseRootGapRadius n)
        (phaseRootCenter n + C_root * logLogOrder n * phaseRootGapRadius n)
      r_ch n ∈ Ioo_n ∧ obj_Sge1 n 0 (r_ch n) = 0 ∧
      r_co n ∈ Ioo_n ∧ obj_Sge1 n (Real.log 2) (r_co n) = 0 := fun n hn ↦ by
    obtain ⟨h1, h2, -, h3, h4, -, -, -⟩ := hr_above n hn
    exact ⟨h1, h2, h3, h4⟩
  have htail_both : ∀ eps : ℝ, 0 < eps →
      (fun n : ℕ ↦ (randomGraphMeasure n).real {G : LabeledGraph n | eps < |X_chi n G|})
        =O[atTop] quasiExpTail ∧
      (fun n : ℕ ↦ (randomGraphMeasure n).real {G : LabeledGraph n | eps < |X_zeta n G|})
        =O[atTop] quasiExpTail := fun eps heps ↦
    individualLaws_quasiExpTail_both_v14 hC_root_pos r_ch r_co hr_zeros eps heps
  have hpart_iii_chi :=
    oscillationOne_laws_of_quasiExpTail_v14.{u₂, u₃, u₄}
      (fun _ G ↦ (chromaticNumberNat G : ℝ))
      chromaticNumberNat_hasVertexDeletionOscillation
      r_ch (fun n ↦ Psi (phaseDelta n))
      (fun eps heps ↦ (htail_both eps heps).1)
      (hbdd_both.mono fun _ h ↦ h.1)
  have hpart_iii_zeta :=
    oscillationOne_laws_of_quasiExpTail_v14.{u₂, u₃, u₄}
      (fun _ G ↦ (cochromaticNumber G : ℝ))
      cochromaticNumber_hasVertexDeletionOscillation
      r_co (fun n ↦ Psi (phaseDelta n))
      (fun eps heps ↦ (htail_both eps heps).2)
      (hbdd_both.mono fun _ h ↦ h.2)
  have hcor_chi :=
    (cor81_oscillationOne_subgaussian_and_fluctuations.{u₁} r_ch (fun n ↦ Psi (phaseDelta n))).1
  have hcor_zeta :=
    (cor81_oscillationOne_subgaussian_and_fluctuations.{u₁} r_co (fun n ↦ Psi (phaseDelta n))).2
  exact ⟨hpart_i,
    ⟨⟨hcor_chi.2.2.2.1, hcor_chi.2.2.2.2.1,
      fun {n} hn2 ↦ (hcor_chi.2.2.2.2.2.2.1 (n := n) hn2).2,
      fun {n} hn2 {p} hp ↦ (hcor_chi.2.2.2.2.2.2.2.1 (n := n) hn2 (p := p) hp).2,
      fun {Ω} [MeasurableSpace Ω] ℙ [IsProbabilityMeasure ℙ] G hMarg {n} hn12 ↦
        (hcor_chi.2.2.2.2.2.2.2.2 (Ω := Ω) ℙ G hMarg).1 (n := n) hn12⟩,
     ⟨hcor_zeta.2.2.2.1, hcor_zeta.2.2.2.2.1,
      fun {n} hn2 ↦ (hcor_zeta.2.2.2.2.2.2.1 (n := n) hn2).2,
      fun {n} hn2 {p} hp ↦ (hcor_zeta.2.2.2.2.2.2.2.1 (n := n) hn2 (p := p) hp).2,
      fun {Ω} [MeasurableSpace Ω] ℙ [IsProbabilityMeasure ℙ] G hMarg {n} hn12 ↦
        (hcor_zeta.2.2.2.2.2.2.2.2 (Ω := Ω) ℙ G hMarg).1 (n := n) hn12⟩⟩,
    hpart_iii_chi, hpart_iii_zeta⟩

end

end Erdos625HP
