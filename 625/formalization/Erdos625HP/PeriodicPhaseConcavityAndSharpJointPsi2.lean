import Erdos625
import Erdos625HP.ExplicitAsymptoticsAndCriticalCurvature

/-!
# Periodic Phase Concavity, Pure Base-`2` Series, `[0.08063, 0.08589]` `A₇` Concavity, and `(3 / √10)` Joint `ψ₂` Laws (`v17`)

This module closes all three analytic and probabilistic pillars of the `v17` upgrade
(`main.tex` Abstract, Introduction, `Phase Refinement`, `Lemma 5.1`, `Corollary 8.1`,
`Theorem 9.1(i)–(iii)`, and `Appendix B`) with **zero** public definitions (`0` public
`def`/`abbrev`/`structure`/`inductive` declarations) and only the three standard Lean 4
kernel axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`phaseGain7_smooth_strictAnti_strictConcave_and_sharpBounds` (`Pillar 2`):**
   - `C^∞` smoothness (`ContDiffOn ℝ (⊤ : ℕ∞)`), strict decrease (`A₇' < log(52127/52232) < -1/500`),
     and strict concavity (`A₇'' < 100/141 - 250/351 < -1/350`) of `A₇` on `[0, 1 + δ_*]`.
   - Exact endpoint extrema on `[δ_*, 1 + δ_*]` (`min = A₇(1 + δ_*) ∈ (0.67129, 0.67130)`,
     `max = A₇(δ_*) ∈ (0.69030, 0.69031)`, `A₇(0) ∈ (0.69038, 0.69039)`), exact constant
     identities `c₇ = ((log 2)² / 4) A₇(1 + δ_*) ∈ (0.08063, 0.08064)` and
     `C₇ = (log 2)³ / 2 - c₇ ∈ (0.08588, 0.08589)`, and the tightened unconditional
     `[0.08063, 0.08589]` `Phase Refinement` corridor.

2. **`upsilonStar_periodic_continuous_strictConcave_and_base2Series` (`Pillar 1`):**
   - `C^∞` smoothness, strict decrease (`Υ' < -1/200`), strict concavity (`Υ'' < -1/120`),
     and integer-crossing jump `Υ(0) - lim_{δ ↑ 1} Υ(δ) = 4 (log 2) Ψ(0) > 0` of `Υ` on `[0, 1]`.
   - Boundary-cap continuity repair `lim_{δ ↑ 1} Υ_*(δ) = Υ_*(0) ∈ (3.6888, 3.6889)`, global
     continuity of the `1`-periodic extension `Υ̃_*(x) := Υ_*(x - ⌊x⌋)` on `ℝ`, strict concavity
     of `Υ_*` (`Υ_*(1) := Υ_*(0)`) on `[0, 1]`, unique interior peak
     `δ_max ∈ (0.0288, 0.0289) ⊂ (0, x₀)` with `Υ_*(δ_max) ∈ (3.7089, 3.7090)` and oscillation
     `Υ_*(δ_max) - Υ_*(0) ∈ (0.02008, 0.02010)`, `Θ_*(δ) ∈ (1.0151, 1.0224)`, and the
     `log log 2`-free base-`2` representation and 5-term pure `(log₂ n, log₂ log₂ n)` series
     `r_poly^χ(n), r_poly^ζ(n)` (`n ≥ 5`).

3. **`sharp_joint2D_orliczPsi2_and_simultaneous_fluctuations` (`Pillar 3`):**
   - Sharpened `(3 / √10) < 1` joint 2D Orlicz `ψ₂` norm via `e^{max(A, B)} ≤ e^A + e^B - 1`,
     joint square-exponential `2 (1 - 2θ)^{-1/2} - 1`, central `L^p`, and simultaneous
     `4 (η⁻¹ + n⁻¹) n^{-η}` / `limsup ≤ 1` fluctuation laws for `(χ(G_n), ζ(G_n))`.

4. **`erdos625_periodicPhase_base2Series_and_sharpJointLaws_unconditional` (`Complete v17 Synthesis`):**
   - Combines Pillars 1–3 and transfers all single-coordinate and sharpened `(3 / √10)` joint 2D
     laws simultaneously to `(X_n^χ, X_n^ζ, M_n)`, `(X̃_n^χ, X̃_n^ζ, M̃_n)`, and
     `(X̂_n^χ, X̂_n^ζ, M̂_n)`.
-/

namespace Erdos625HP

open Erdos625 Erdos625.FiveSizeEntropyGap Erdos625.FiveSizePhaseGainSharp
  Erdos625.FiveSizePhaseGainCertificate
open Filter MeasureTheory Set Asymptotics
open scoped BigOperators Topology NNReal ENNReal

set_option autoImplicit false

noncomputable section

/-!
## 1. `C^∞` Smoothness of Infinite and Finite Gaussian Tilts and Dual Profiles
-/

private def natMomentSeries_v17 (k : ℕ) (l : ℝ) : ℝ :=
  ∑' d : ℕ, (d : ℝ) ^ k * extendedGaussianNaturalTerm q l d

private theorem summable_natMomentSeries_v17 (k : ℕ) (l : ℝ) :
    Summable (fun d : ℕ ↦ (d : ℝ) ^ k * extendedGaussianNaturalTerm q l d) := by
  have hdom : Summable (fun d : ℕ ↦
      (k.factorial : ℝ) * extendedGaussianNaturalTerm q (l + 1) d) :=
    (summable_extendedGaussianNaturalTerm (a := q) (lambda := l + 1) q_pos).mul_left _
  refine Summable.of_nonneg_of_le
    (fun d ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg d) k)
      (extendedGaussianNaturalTerm_pos q l d).le)
    (fun d ↦ ?_) hdom
  have hpow : (d : ℝ) ^ k ≤ (k.factorial : ℝ) * Real.exp (d : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)).mp
      (Real.pow_div_factorial_le_exp (d : ℝ) (Nat.cast_nonneg d) k)
  have hterm : Real.exp (d : ℝ) * extendedGaussianNaturalTerm q l d =
      extendedGaussianNaturalTerm q (l + 1) d := by
    unfold extendedGaussianNaturalTerm
    rw [← Real.exp_add]; congr 1; ring
  calc (d : ℝ) ^ k * extendedGaussianNaturalTerm q l d
      ≤ ((k.factorial : ℝ) * Real.exp (d : ℝ)) * extendedGaussianNaturalTerm q l d :=
        mul_le_mul_of_nonneg_right hpow (extendedGaussianNaturalTerm_pos q l d).le
    _ = (k.factorial : ℝ) * (Real.exp (d : ℝ) * extendedGaussianNaturalTerm q l d) := by ring
    _ = (k.factorial : ℝ) * extendedGaussianNaturalTerm q (l + 1) d := by rw [hterm]

private theorem hasDerivAt_natMomentSeries_v17 (k : ℕ) (l₀ : ℝ) :
    HasDerivAt (natMomentSeries_v17 k) (natMomentSeries_v17 (k + 1) l₀) l₀ := by
  let t : Set ℝ := Set.Ioo (l₀ - 1) (l₀ + 1)
  have ht_open : IsOpen t := isOpen_Ioo
  have ht_pre : IsPreconnected t := isPreconnected_Ioo
  have hl₀ : l₀ ∈ t := ⟨by linarith, by linarith⟩
  have hmaj : Summable (fun d : ℕ ↦
      (d : ℝ) ^ (k + 1) * extendedGaussianNaturalTerm q (l₀ + 1) d) :=
    summable_natMomentSeries_v17 (k + 1) (l₀ + 1)
  have hg : ∀ (d : ℕ) (y : ℝ), y ∈ t →
      HasDerivAt (fun z : ℝ ↦ (d : ℝ) ^ k * extendedGaussianNaturalTerm q z d)
        ((d : ℝ) ^ (k + 1) * extendedGaussianNaturalTerm q y d) y := by
    intro d y _
    unfold extendedGaussianNaturalTerm
    have hlin : HasDerivAt (fun z : ℝ ↦ z * (d : ℝ) - q / 2 * (d : ℝ) ^ 2) (d : ℝ) y := by
      simpa using ((hasDerivAt_id y).mul_const (d : ℝ)).sub_const (q / 2 * (d : ℝ) ^ 2)
    exact (hlin.exp.const_mul ((d : ℝ) ^ k)).congr_deriv (by rw [pow_succ]; ring)
  have hg' : ∀ (d : ℕ) (y : ℝ), y ∈ t →
      ‖(d : ℝ) ^ (k + 1) * extendedGaussianNaturalTerm q y d‖ ≤
        (d : ℝ) ^ (k + 1) * extendedGaussianNaturalTerm q (l₀ + 1) d := by
    intro d y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg d) _)
      (extendedGaussianNaturalTerm_pos q y d).le)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg d) _)
    unfold extendedGaussianNaturalTerm
    exact Real.exp_le_exp.mpr
      (sub_le_sub_right (mul_le_mul_of_nonneg_right hy.2.le (Nat.cast_nonneg d)) _)
  exact hasDerivAt_tsum_of_isPreconnected hmaj ht_open ht_pre hg hg' hl₀
    (summable_natMomentSeries_v17 k l₀) hl₀

private theorem contDiff_natMomentSeries_v17 (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (natMomentSeries_v17 k) := by
  have hall : ∀ (r : ℕ) (m : ℕ), ContDiff ℝ r (natMomentSeries_v17 m) := by
    intro r
    induction r with
    | zero =>
      intro m
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_natMomentSeries_v17 m x).continuousAt)
    | succ r ih =>
      intro m
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hasDerivAt_natMomentSeries_v17 m x).differentiableAt,
        fun h ↦ by simp at h, ?_⟩
      have hderiv_eq : deriv (natMomentSeries_v17 m) = natMomentSeries_v17 (m + 1) :=
        funext fun x ↦ (hasDerivAt_natMomentSeries_v17 m x).deriv
      rw [hderiv_eq]
      exact ih (m + 1)
  exact contDiff_infty.mpr fun r ↦ hall r k

private theorem contDiff_extendedGaussian_core_v17 :
    ContDiff ℝ (⊤ : ℕ∞) (extendedGaussianPartition q) ∧
      ContDiff ℝ (⊤ : ℕ∞) (extendedGaussianFirstNumerator q) ∧
      ContDiff ℝ (⊤ : ℕ∞) (extendedGaussianSecondNumerator q) ∧
      ContDiff ℝ (⊤ : ℕ∞) (extendedGaussianMean q) ∧
      ContDiff ℝ (⊤ : ℕ∞) (extendedGaussianRawVariance q) ∧
      ContDiff ℝ (⊤ : ℕ∞) (partitionFn Sge1) ∧
      ContDiff ℝ (⊤ : ℕ∞) (partitionFn Sge0) := by
  have hexc : ContDiff ℝ (⊤ : ℕ∞) (extendedGaussianExceptionalAtom q) := by
    unfold extendedGaussianExceptionalAtom; fun_prop
  have hp : ContDiff ℝ (⊤ : ℕ∞) (extendedGaussianPartition q) := by
    have hp_eq : extendedGaussianPartition q =
        fun l ↦ extendedGaussianExceptionalAtom q l + natMomentSeries_v17 0 l := by
      ext l; unfold extendedGaussianPartition natMomentSeries_v17; simp
    rw [hp_eq]
    exact hexc.add (contDiff_natMomentSeries_v17 0)
  have hf1 : ContDiff ℝ (⊤ : ℕ∞) (extendedGaussianFirstNumerator q) := by
    have h1 : extendedGaussianFirstNumerator q =
        fun l ↦ -extendedGaussianExceptionalAtom q l + natMomentSeries_v17 1 l := by
      ext l; unfold extendedGaussianFirstNumerator natMomentSeries_v17; simp
    rw [h1]; exact hexc.neg.add (contDiff_natMomentSeries_v17 1)
  have hf2 : ContDiff ℝ (⊤ : ℕ∞) (extendedGaussianSecondNumerator q) := by
    have h2 : extendedGaussianSecondNumerator q =
        fun l ↦ extendedGaussianExceptionalAtom q l + natMomentSeries_v17 2 l := by
      ext l; unfold extendedGaussianSecondNumerator natMomentSeries_v17; rfl
    rw [h2]; exact hexc.add (contDiff_natMomentSeries_v17 2)
  have hp_ne : ∀ l : ℝ, extendedGaussianPartition q l ≠ 0 :=
    fun _ ↦ extendedGaussianPartition_ne_zero q_pos
  have hmean : ContDiff ℝ (⊤ : ℕ∞) (extendedGaussianMean q) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun l ↦ extendedGaussianFirstNumerator q l / extendedGaussianPartition q l)
    exact hf1.div hp hp_ne
  have hvar : ContDiff ℝ (⊤ : ℕ∞) (extendedGaussianRawVariance q) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun l ↦
      extendedGaussianSecondNumerator q l / extendedGaussianPartition q l -
        (extendedGaussianMean q l) ^ 2)
    exact (hf2.div hp hp_ne).sub (hmean.pow 2)
  have hZ1 : ContDiff ℝ (⊤ : ℕ∞) (partitionFn Sge1) := by
    have heq : partitionFn Sge1 =
        fun l ↦ Real.exp (2 * l - 2 * q) * extendedGaussianPartition q (l - 2 * q) :=
      funext partitionFn_Sge1_eq_shift_extendedGaussian
    rw [heq]
    exact (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun l : ℝ ↦ Real.exp (2 * l - 2 * q)).mul
      (hp.comp (by fun_prop))
  have hZ0 : ContDiff ℝ (⊤ : ℕ∞) (partitionFn Sge0) := by
    have heq : partitionFn Sge0 =
        fun l ↦ Real.exp (l - Real.log 2 / 2) * extendedGaussianPartition q (l - Real.log 2) := by
      ext l
      rw [← shiftSupportOne_Splus, partitionFn_shiftSupportOne Splus l, partitionFn_Splus]
    rw [heq]
    exact (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun l : ℝ ↦ Real.exp (l - Real.log 2 / 2)).mul
      (hp.comp (by fun_prop))
  exact ⟨hp, hf1, hf2, hmean, hvar, hZ1, hZ0⟩

private theorem hasDerivAt_sge1Tilt_local_v17 {u : ℝ} (hu : 1 < u) :
    HasDerivAt sge1Tilt
      (1 / extendedGaussianRawVariance q (sge1Tilt u - 2 * q)) u := by
  have ht : -1 < u - 2 := by linarith
  set t : ℝ := u - 2
  set μ : ℝ := extendedGaussianTilt q t
  have hsge1_μ : sge1Tilt u - 2 * q = μ := by unfold sge1Tilt; dsimp [μ, t]; ring
  set V : ℝ := extendedGaussianRawVariance q μ
  have hV_pos : 0 < V := extendedGaussianRawVariance_pos q μ q_pos
  have hd_mean : HasDerivAt (extendedGaussianMean q) V μ :=
    hasDerivAt_extendedGaussianMean q μ q_pos
  have hcont_ext : ContinuousAt (extendedGaussianTilt q) t := by
    rw [Metric.continuousAt_iff]
    intro eps heps
    have hm0 : extendedGaussianMean q μ = t := extendedGaussianMean_extendedGaussianTilt q_pos ht
    have hsm := strictMono_extendedGaussianMean q q_pos
    set tlo := extendedGaussianMean q (μ - eps)
    set thi := extendedGaussianMean q (μ + eps)
    have hlo : tlo < t := hm0 ▸ hsm (by linarith)
    have hhi : t < thi := hm0 ▸ hsm (by linarith)
    set r : ℝ := min (t - (-1)) (min (t - tlo) (thi - t))
    have hr : 0 < r := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    refine ⟨r, hr, fun t' hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hd1 : |t' - t| < t - (-1) := lt_of_lt_of_le hdist (min_le_left _ _)
    have hd2 : |t' - t| < t - tlo := lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))
    have hd3 : |t' - t| < thi - t := lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))
    have ht'_gt : -1 < t' := by linarith [(abs_lt.mp hd1).1]
    have hmt' : extendedGaussianMean q (extendedGaussianTilt q t') = t' :=
      extendedGaussianMean_extendedGaussianTilt q_pos ht'_gt
    have h1 : extendedGaussianMean q (μ - eps) < extendedGaussianMean q (extendedGaussianTilt q t') := by
      rw [hmt']; dsimp [tlo] at hd2; linarith [(abs_lt.mp hd2).1]
    have h2 : extendedGaussianMean q (extendedGaussianTilt q t') < extendedGaussianMean q (μ + eps) := by
      rw [hmt']; dsimp [thi] at hd3; linarith [(abs_lt.mp hd3).2]
    exact abs_lt.mpr ⟨by linarith [hsm.lt_iff_lt.mp h1], by linarith [hsm.lt_iff_lt.mp h2]⟩
  have hd_ext : HasDerivAt (extendedGaussianTilt q) (1 / V) t := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    set ε₁ : ℝ := min (V / 2) (c * V ^ 2 / 2)
    have hε₁_pos : 0 < ε₁ := lt_min (half_pos hV_pos) (by positivity)
    have h_lit := (hasDerivAt_iff_isLittleO.mp hd_mean).bound hε₁_pos
    have hnear : ∀ᶠ t' : ℝ in nhds t,
        -1 < t' ∧
        ‖extendedGaussianMean q (extendedGaussianTilt q t') - extendedGaussianMean q μ -
          (extendedGaussianTilt q t' - μ) • V‖ ≤ ε₁ * ‖extendedGaussianTilt q t' - μ‖ :=
      (eventually_gt_nhds ht).and (hcont_ext.tendsto.eventually h_lit)
    filter_upwards [hnear] with t' ⟨ht'_gt, herr⟩
    simp only [smul_eq_mul, Real.norm_eq_abs] at herr ⊢
    set μ' : ℝ := extendedGaussianTilt q t'
    rw [extendedGaussianMean_extendedGaussianTilt q_pos ht'_gt,
      extendedGaussianMean_extendedGaussianTilt q_pos ht] at herr
    have hrev : V * |μ' - μ| - |t' - t| ≤ |t' - t - (μ' - μ) * V| := by
      have h := abs_sub_abs_le_abs_sub ((μ' - μ) * V) (t' - t)
      rwa [abs_sub_comm ((μ' - μ) * V) (t' - t), abs_mul, abs_of_pos hV_pos, mul_comm] at h
    have hlip_raw : (V / 2) * |μ' - μ| ≤ |t' - t| := by
      have hm_e : ε₁ * |μ' - μ| ≤ (V / 2) * |μ' - μ| :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      linarith
    have hlip : |μ' - μ| ≤ (2 / V) * |t' - t| := by
      rw [← le_div_iff₀' (half_pos hV_pos)] at hlip_raw
      exact hlip_raw.trans_eq (by field_simp [hV_pos.ne'])
    have halg : μ' - μ - (t' - t) * (1 / V) = -((t' - t - (μ' - μ) * V) / V) := by
      field_simp [hV_pos.ne']; ring
    rw [halg, abs_neg, abs_div, abs_of_pos hV_pos, div_le_iff₀ hV_pos]
    calc |t' - t - (μ' - μ) * V|
        ≤ ε₁ * |μ' - μ| := herr
      _ ≤ ε₁ * ((2 / V) * |t' - t|) := mul_le_mul_of_nonneg_left hlip hε₁_pos.le
      _ ≤ (c * V ^ 2 / 2) * ((2 / V) * |t' - t|) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = c * |t' - t| * V := by field_simp [hV_pos.ne']
  have hd_sub : HasDerivAt (fun x : ℝ ↦ x - 2) 1 u :=
    ((hasDerivAt_id u).sub (hasDerivAt_const u 2)).congr_deriv (by ring)
  have hd_comp : HasDerivAt ((extendedGaussianTilt q) ∘ (fun x : ℝ ↦ x - 2)) ((1 / V) * 1) u :=
    HasDerivAt.comp u hd_ext hd_sub
  have hd_sge1 : HasDerivAt (fun x : ℝ ↦ extendedGaussianTilt q (x - 2) + 2 * q) (1 / V) u :=
    ((show HasDerivAt (fun x : ℝ ↦ extendedGaussianTilt q (x - 2)) _ u from hd_comp).add
      (hasDerivAt_const u (2 * q))).congr_deriv (by ring)
  rw [hsge1_μ]; exact hd_sge1

private theorem contDiffOn_sge1Tilt_and_dualValue_v17 :
    ContDiffOn ℝ (⊤ : ℕ∞) sge1Tilt (Set.Ioi 1) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (dualValue Sge1) (Set.Ioi 1) ∧
      (∀ {u : ℝ}, 1 < u → HasDerivAt (dualValue Sge1) (-sge1Tilt u) u) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (dualValue Sge0) (Set.Ioo 0 6) ∧
      (∀ {T : ℝ}, T ∈ Set.Ioo (0 : ℝ) 6 →
        dualValue Sge0 T = dualValue Sge1 (T + 1) + Real.log 2 * (T + 1 / 2) ∧
        HasDerivAt (dualValue Sge0) (-(sge1Tilt (T + 1) - Real.log 2)) T) := by
  obtain ⟨_, _, _, _, hV_smooth, hZ1_smooth, _⟩ := contDiff_extendedGaussian_core_v17
  have hsge1_r : ∀ r : ℕ, ContDiffOn ℝ r sge1Tilt (Set.Ioi 1) := by
    intro r
    induction r with
    | zero =>
      exact contDiffOn_zero.mpr fun u hu ↦
        (hasDerivAt_sge1Tilt_local_v17 hu).continuousAt.continuousWithinAt
    | succ r ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun u hu ↦ (hasDerivAt_sge1Tilt_local_v17 hu).differentiableAt.differentiableWithinAt,
        fun h ↦ by simp at h, ?_⟩
      have hV_r : ContDiff ℝ r (extendedGaussianRawVariance q) := (contDiff_infty.mp hV_smooth) r
      have hsub : ContDiffOn ℝ r (fun u : ℝ ↦ sge1Tilt u - 2 * q) (Set.Ioi 1) :=
        ih.sub contDiffOn_const
      have hcomp : ContDiffOn ℝ r
          (fun u : ℝ ↦ (extendedGaussianRawVariance q (sge1Tilt u - 2 * q))⁻¹) (Set.Ioi 1) :=
        (hV_r.comp_contDiffOn hsub).inv fun u _ ↦
          (extendedGaussianRawVariance_pos q _ q_pos).ne'
      refine hcomp.congr fun u hu ↦ ?_
      rw [(hasDerivAt_sge1Tilt_local_v17 hu).deriv, one_div]
  have hsge1 : ContDiffOn ℝ (⊤ : ℕ∞) sge1Tilt (Set.Ioi 1) := contDiffOn_infty.mpr hsge1_r
  have hZ1_pos : ∀ l : ℝ, 0 < partitionFn Sge1 l := fun l ↦ by
    rw [partitionFn_Sge1_eq_shift_extendedGaussian]
    exact mul_pos (Real.exp_pos _) (extendedGaussianPartition_pos q_pos)
  have hlogZ1 : ContDiff ℝ (⊤ : ℕ∞) (fun l : ℝ ↦ Real.log (partitionFn Sge1 l)) :=
    hZ1_smooth.log fun l ↦ (hZ1_pos l).ne'
  have hdual1 : ContDiffOn ℝ (⊤ : ℕ∞) (dualValue Sge1) (Set.Ioi 1) := by
    have hform : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u : ℝ ↦ Real.log (partitionFn Sge1 (sge1Tilt u)) - sge1Tilt u * u) (Set.Ioi 1) :=
      (hlogZ1.comp_contDiffOn hsge1).sub (hsge1.mul contDiffOn_id)
    exact hform.congr fun u hu ↦ dualValue_Sge1_eq_at_sge1Tilt hu
  have hd_dual1 : ∀ {u : ℝ}, 1 < u → HasDerivAt (dualValue Sge1) (-sge1Tilt u) u := by
    intro u hu
    have hd_Z : ∀ l : ℝ, HasDerivAt (partitionFn Sge1)
        ((2 + extendedGaussianMean q (l - 2 * q)) * partitionFn Sge1 l) l := fun l ↦ by
      have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x - 2 * q))
          (2 * Real.exp (2 * l - 2 * q)) l :=
        ((((hasDerivAt_id l).const_mul (2 : ℝ)).sub
          (hasDerivAt_const l (2 * q))).congr_deriv (by ring)).exp.congr_deriv (mul_comm _ _)
      have hsh : HasDerivAt (fun x : ℝ ↦ x - 2 * q) 1 l :=
        ((hasDerivAt_id l).sub (hasDerivAt_const l (2 * q))).congr_deriv (by ring)
      have hd_ext : HasDerivAt (fun x : ℝ ↦ extendedGaussianPartition q (x - 2 * q))
          (extendedGaussianFirstNumerator q (l - 2 * q)) l :=
        (show HasDerivAt ((extendedGaussianPartition q) ∘ (fun x : ℝ ↦ x - 2 * q)) _ l from
          HasDerivAt.comp l (hasDerivAt_extendedGaussianPartition q (l - 2 * q) q_pos) hsh).congr_deriv
          (mul_one _)
      refine ((hd_exp.mul hd_ext).congr_of_eventuallyEq
        (Eventually.of_forall partitionFn_Sge1_eq_shift_extendedGaussian)).congr_deriv ?_
      rw [partitionFn_Sge1_eq_shift_extendedGaussian l]; unfold extendedGaussianMean
      field_simp [extendedGaussianPartition_ne_zero (lambda := l - 2 * q) q_pos]
    set lam : ℝ := sge1Tilt u
    have hmean_u : 2 + extendedGaussianMean q (lam - 2 * q) = u := by
      have hl : lam - 2 * q = extendedGaussianTilt q (u - 2) := by dsimp [lam]; unfold sge1Tilt; ring
      rw [hl, extendedGaussianMean_extendedGaussianTilt q_pos (by linarith : -1 < u - 2)]; ring
    have hd_l := hasDerivAt_sge1Tilt_local_v17 hu
    have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (partitionFn Sge1 (sge1Tilt x)))
        (u * (1 / extendedGaussianRawVariance q (lam - 2 * q))) u := by
      have h1 : HasDerivAt (fun l ↦ Real.log (partitionFn Sge1 l)) u lam :=
        ((hd_Z lam).log (hZ1_pos lam).ne').congr_deriv
          (by rw [hmean_u]; field_simp [(hZ1_pos lam).ne'])
      exact show HasDerivAt ((fun l ↦ Real.log (partitionFn Sge1 l)) ∘ sge1Tilt) _ u from
        HasDerivAt.comp u h1 hd_l
    have hd_prod : HasDerivAt (fun x : ℝ ↦ sge1Tilt x * x)
        ((1 / extendedGaussianRawVariance q (lam - 2 * q)) * u + lam * 1) u :=
      hd_l.mul (hasDerivAt_id u)
    have hev : dualValue Sge1 =ᶠ[nhds u]
        fun x : ℝ ↦ Real.log (partitionFn Sge1 (sge1Tilt x)) - sge1Tilt x * x := by
      filter_upwards [Ioi_mem_nhds hu] with x hx
      exact dualValue_Sge1_eq_at_sge1Tilt hx
    exact ((hd_log.sub hd_prod).congr_of_eventuallyEq hev).congr_deriv (by dsimp [lam]; ring)
  -- Shift equivariance `dualValue Sge0 T = dualValue Sge1 (T + 1) + log 2 * (T + 1/2)` for `T > 0`:
  have hsge0_eq : ∀ {T : ℝ}, 0 < T →
      dualValue Sge0 T = dualValue Sge1 (T + 1) + Real.log 2 * (T + 1 / 2) := by
    intro T hT
    have hbdd : BddBelow (Set.range fun mu : ℝ ↦ Real.log (partitionFn Sge0 mu) - mu * T) := by
      -- Since `T > 0`, pick `T' := T + 1 > 1` on `Sge1`:
      -- `log Z_{Sge0}(mu) - mu * T = (log Z_{Sge1}(mu + log 2) - (mu + log 2) * (T + 1)) + log 2 * (T + 1/2)`
      refine ⟨dualValue Sge1 (T + 1) + Real.log 2 * (T + 1 / 2), ?_⟩
      rintro _ ⟨mu, rfl⟩
      dsimp only
      have hpos0 : 0 < partitionFn Sge0 mu := by
        rw [partitionFn_Sge0_eq_tsum_natTerm]
        exact lt_of_lt_of_le zero_lt_one (one_le_tsum_extendedGaussianNaturalTerm q_pos)
      have hsh := partitionFn_shiftSupportOne Sge0 (mu + Real.log 2)
      rw [shiftSupportOne_Sge0, add_sub_cancel_right] at hsh
      have hlog : Real.log (partitionFn Sge1 (mu + Real.log 2)) =
          (mu + Real.log 2 - Real.log 2 / 2) + Real.log (partitionFn Sge0 mu) := by
        rw [hsh, Real.log_mul (Real.exp_pos _).ne' hpos0.ne', Real.log_exp]
      have h1 : dualValue Sge1 (T + 1) ≤
          Real.log (partitionFn Sge1 (mu + Real.log 2)) - (mu + Real.log 2) * (T + 1) := by
        rw [dualValue_Sge1_eq_at_sge1Tilt (by linarith : 1 < T + 1)]
        have ht : -1 < (T + 1) - 2 := by linarith
        have hrew : ∀ x : ℝ,
            Real.log (partitionFn Sge1 x) - x * (T + 1) =
              (Real.log (extendedGaussianPartition q (x - 2 * q)) - (x - 2 * q) * (T - 1)) -
                2 * q * T := fun x ↦ by
          rw [partitionFn_Sge1_eq_shift_extendedGaussian x,
            Real.log_mul (Real.exp_pos _).ne' (extendedGaussianPartition_ne_zero q_pos),
            Real.log_exp]; ring
        rw [hrew (sge1Tilt (T + 1)), hrew (mu + Real.log 2),
          show sge1Tilt (T + 1) - 2 * q = extendedGaussianTilt q (T - 1) by unfold sge1Tilt; ring_nf]
        set μ₀ : ℝ := extendedGaussianTilt q (T - 1)
        set l' : ℝ := mu + Real.log 2 - 2 * q
        have hm0 := extendedGaussianMean_extendedGaussianTilt q_pos (by linarith : -1 < T - 1)
        let φ : ℝ → ℝ := fun x ↦ Real.log (extendedGaussianPartition q x) - x * (T - 1)
        have hderiv : ∀ x : ℝ, HasDerivAt φ (extendedGaussianMean q x - (T - 1)) x := fun x ↦ by
          have hlg := (hasDerivAt_extendedGaussianPartition q x q_pos).log
            (extendedGaussianPartition_ne_zero q_pos)
          exact (hlg.sub ((hasDerivAt_id x).mul_const (T - 1))).congr_deriv
            (by unfold extendedGaussianMean; ring)
        have hmin : φ μ₀ ≤ φ l' := by
          rcases le_total μ₀ l' with hle | hge
          · exact monotoneOn_of_deriv_nonneg (convex_Icc μ₀ l')
              (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
              (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
              (fun x hx ↦ by
                rw [interior_Icc] at hx; rw [(hderiv x).deriv, ← hm0]
                linarith [strictMono_extendedGaussianMean q q_pos hx.1])
              (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
          · exact antitoneOn_of_deriv_nonpos (convex_Icc l' μ₀)
              (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
              (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
              (fun x hx ↦ by
                rw [interior_Icc] at hx; rw [(hderiv x).deriv, ← hm0]
                linarith [strictMono_extendedGaussianMean q q_pos hx.2])
              (left_mem_Icc.mpr hge) (right_mem_Icc.mpr hge) hge
        dsimp [φ, μ₀, l'] at hmin; linarith
      linarith
    have hshift := dualValue_shiftSupportOne (S := Sge0) ⟨0, by simp [Sge0]⟩ hbdd
    rw [shiftSupportOne_Sge0] at hshift
    linarith
  have hdual0 : ContDiffOn ℝ (⊤ : ℕ∞) (dualValue Sge0) (Set.Ioo 0 6) := by
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun T : ℝ ↦ dualValue Sge1 (T + 1) + Real.log 2 * (T + 1 / 2)) (Set.Ioo 0 6) :=
      (hdual1.comp (contDiffOn_id.add contDiffOn_const) fun T hT ↦ by
        dsimp only [id_eq]; simp only [Set.mem_Ioi]; linarith [hT.1]).add
        (contDiffOn_const.mul (contDiffOn_id.add contDiffOn_const))
    exact hcomp.congr fun T hT ↦ hsge0_eq hT.1
  refine ⟨hsge1, hdual1, hd_dual1, hdual0, ?_⟩
  intro T hT
  refine ⟨hsge0_eq hT.1, ?_⟩
  have hev : dualValue Sge0 =ᶠ[nhds T]
      fun x : ℝ ↦ dualValue Sge1 (x + 1) + Real.log 2 * (x + 1 / 2) := by
    filter_upwards [Ioo_mem_nhds hT.1 hT.2] with x hx
    exact hsge0_eq hx.1
  have hd1 : HasDerivAt (fun x : ℝ ↦ dualValue Sge1 (x + 1)) (-sge1Tilt (T + 1)) T :=
    (show HasDerivAt ((dualValue Sge1) ∘ (fun x : ℝ ↦ x + 1)) _ T from
      HasDerivAt.comp T (hd_dual1 (by linarith [hT.1] : 1 < T + 1))
        ((hasDerivAt_id T).add_const 1)).congr_deriv (mul_one _)
  have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log 2 * (x + 1 / 2)) (Real.log 2) T :=
    (((hasDerivAt_id T).add_const (1 / 2 : ℝ)).const_mul (Real.log 2)).congr_deriv (mul_one _)
  exact ((hd1.add hd2).congr_of_eventuallyEq hev).congr_deriv (by ring)

-- Finite 7-size support `S07 = {1, ..., 7}` partition, mean, variance, tilt, and `C^∞` dual:
private def s07PartL_v17 (l : ℝ) : ℝ :=
  ∑ i ∈ F07, gaussWeight l i

private def s07FirstL_v17 (l : ℝ) : ℝ :=
  ∑ i ∈ F07, (i : ℝ) * gaussWeight l i

private def s07SecondL_v17 (l : ℝ) : ℝ :=
  ∑ i ∈ F07, (i : ℝ) ^ 2 * gaussWeight l i

private def s07MeanL_v17 (l : ℝ) : ℝ :=
  s07FirstL_v17 l / s07PartL_v17 l

private def s07VarL_v17 (l : ℝ) : ℝ :=
  s07SecondL_v17 l / s07PartL_v17 l - (s07MeanL_v17 l) ^ 2

private theorem s07_smooth_pos_and_strictMono_v17 :
    (∀ l : ℝ, 0 < s07PartL_v17 l ∧ partitionFn S07 l = s07PartL_v17 l) ∧
      ContDiff ℝ (⊤ : ℕ∞) s07PartL_v17 ∧
      ContDiff ℝ (⊤ : ℕ∞) s07MeanL_v17 ∧
      ContDiff ℝ (⊤ : ℕ∞) s07VarL_v17 ∧
      (∀ l : ℝ, HasDerivAt s07PartL_v17 (s07FirstL_v17 l) l) ∧
      (∀ l : ℝ, HasDerivAt s07MeanL_v17 (s07VarL_v17 l) l) ∧
      (∀ l : ℝ, 0 < s07VarL_v17 l) ∧
      StrictMono s07MeanL_v17 ∧
      (∀ T ∈ Set.Ioo (1 : ℝ) 7, ∃! l : ℝ, s07MeanL_v17 l = T) := by
  have hgw_smooth : ∀ i : ℤ, ContDiff ℝ (⊤ : ℕ∞) (fun l : ℝ ↦ gaussWeight l i) := fun i ↦ by
    unfold gaussWeight; fun_prop
  have hgw_deriv : ∀ (i : ℤ) (l : ℝ),
      HasDerivAt (fun x : ℝ ↦ gaussWeight x i) ((i : ℝ) * gaussWeight l i) l := fun i l ↦ by
    unfold gaussWeight
    exact (((hasDerivAt_id l).mul_const (i : ℝ)).sub_const _).exp.congr_deriv (by dsimp only [id_eq]; ring)
  have hZ_pos : ∀ l : ℝ, 0 < s07PartL_v17 l ∧ partitionFn S07 l = s07PartL_v17 l := fun l ↦
    ⟨sum_gaussWeight_pos F07 ⟨1, by simp [F07]⟩ l, partitionFn_S07 l⟩
  have hp_sm : ContDiff ℝ (⊤ : ℕ∞) s07PartL_v17 := by
    unfold s07PartL_v17; exact ContDiff.sum fun i _ ↦ hgw_smooth i
  have hf1_sm : ContDiff ℝ (⊤ : ℕ∞) s07FirstL_v17 := by
    unfold s07FirstL_v17; exact ContDiff.sum fun i _ ↦ contDiff_const.mul (hgw_smooth i)
  have hf2_sm : ContDiff ℝ (⊤ : ℕ∞) s07SecondL_v17 := by
    unfold s07SecondL_v17; exact ContDiff.sum fun i _ ↦ contDiff_const.mul (hgw_smooth i)
  have hm_sm : ContDiff ℝ (⊤ : ℕ∞) s07MeanL_v17 :=
    hf1_sm.div hp_sm fun l ↦ (hZ_pos l).1.ne'
  have hv_sm : ContDiff ℝ (⊤ : ℕ∞) s07VarL_v17 :=
    (hf2_sm.div hp_sm fun l ↦ (hZ_pos l).1.ne').sub (hm_sm.pow 2)
  have hd_p : ∀ l : ℝ, HasDerivAt s07PartL_v17 (s07FirstL_v17 l) l := fun l ↦ by
    unfold s07PartL_v17 s07FirstL_v17
    exact (HasDerivAt.sum (u := F07) fun i _ ↦ hgw_deriv i l).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp)
  have hd_f1 : ∀ l : ℝ, HasDerivAt s07FirstL_v17 (s07SecondL_v17 l) l := fun l ↦ by
    unfold s07FirstL_v17 s07SecondL_v17
    refine ((HasDerivAt.sum (u := F07) fun i _ ↦ (hgw_deriv i l).const_mul (i : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp)).congr_deriv ?_
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hd_m : ∀ l : ℝ, HasDerivAt s07MeanL_v17 (s07VarL_v17 l) l := fun l ↦ by
    have hZ := (hZ_pos l).1
    refine ((hd_f1 l).div (hd_p l) hZ.ne').congr_deriv ?_
    unfold s07VarL_v17 s07MeanL_v17
    field_simp [hZ.ne']
  have hv_eq_centered : ∀ (l c : ℝ),
      (∑ i ∈ F07, ((i : ℝ) - c) ^ 2 * gaussWeight l i) =
        (s07VarL_v17 l + (s07MeanL_v17 l - c) ^ 2) * s07PartL_v17 l := by
    intro l c
    have hZ := (hZ_pos l).1
    have h1 : (∑ i ∈ F07, ((i : ℝ) - c) ^ 2 * gaussWeight l i) =
        s07SecondL_v17 l - 2 * c * s07FirstL_v17 l + c ^ 2 * s07PartL_v17 l := by
      unfold s07SecondL_v17 s07FirstL_v17 s07PartL_v17
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1]; unfold s07VarL_v17 s07MeanL_v17
    field_simp [hZ.ne']; ring
  have hv_pos : ∀ l : ℝ, 0 < s07VarL_v17 l := by
    intro l
    have hZ := (hZ_pos l).1
    set m := s07MeanL_v17 l
    have hsum := hv_eq_centered l m
    rw [sub_self, zero_pow (by norm_num), add_zero] at hsum
    have h12 : (1 - m) ^ 2 * gaussWeight l 1 + (2 - m) ^ 2 * gaussWeight l 2 ≤
        ∑ i ∈ F07, ((i : ℝ) - m) ^ 2 * gaussWeight l i := by
      rw [sum_F07]; push_cast
      linarith [mul_nonneg (sq_nonneg (3 - m)) (gaussWeight_pos l 3).le,
        mul_nonneg (sq_nonneg (4 - m)) (gaussWeight_pos l 4).le,
        mul_nonneg (sq_nonneg (5 - m)) (gaussWeight_pos l 5).le,
        mul_nonneg (sq_nonneg (6 - m)) (gaussWeight_pos l 6).le,
        mul_nonneg (sq_nonneg (7 - m)) (gaussWeight_pos l 7).le]
    have hpos12 : 0 < (1 - m) ^ 2 * gaussWeight l 1 + (2 - m) ^ 2 * gaussWeight l 2 := by
      by_cases hm1 : m = 1
      · rw [hm1]; norm_num; exact gaussWeight_pos l 2
      · have hsq : 0 < (1 - m) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hm1))
        exact add_pos_of_pos_of_nonneg (mul_pos hsq (gaussWeight_pos l 1))
          (mul_nonneg (sq_nonneg _) (gaussWeight_pos l 2).le)
    have hmul_pos : 0 < s07VarL_v17 l * s07PartL_v17 l := lt_of_lt_of_le hpos12 (h12.trans_eq hsum)
    exact (mul_pos_iff_of_pos_right hZ).mp hmul_pos
  have hsm_m : StrictMono s07MeanL_v17 :=
    strictMono_of_deriv_pos fun l ↦ by rw [(hd_m l).deriv]; exact hv_pos l
  -- Surjectivity onto `(1, 7)` via `yTilt y`:
  have hmean_y : ∀ {y : ℝ}, 0 < y → s07MeanL_v17 (yTilt y) = sevenMeanY y := by
    intro y hy
    obtain ⟨-, -, w1, w2, w3, w4, w5, w6, w7⟩ := weights_yTilt y hy
    have hp_y : s07PartL_v17 (yTilt y) = sevenPartY y := by
      unfold s07PartL_v17; rw [sum_F07_yTilt y hy]
    have hf_y : s07FirstL_v17 (yTilt y) = sevenFirstY y := by
      unfold s07FirstL_v17 sevenFirstY
      rw [sum_F07, w1, w2, w3, w4, w5, w6, w7]; push_cast; ring
    unfold s07MeanL_v17 sevenMeanY; rw [hp_y, hf_y]
  refine ⟨hZ_pos, hp_sm, hm_sm, hv_sm, hd_p, hd_m, hv_pos, hsm_m, ?_⟩
  intro T hT
  -- Find `ya < yb` with `sevenMeanY ya < T < sevenMeanY yb`:
  -- As `y → 0⁺`, `sevenMeanY y → 1`; as `y → ∞`, `sevenMeanY y → 7`.
  set eps_lo : ℝ := min (1 / 2) ((T - 1) / 40)
  have heps_lo_pos : 0 < eps_lo := lt_min (by norm_num) (by linarith [hT.1])
  have heps_lo_le : eps_lo ≤ 1 / 2 := min_le_left _ _
  have hM_lo : sevenMeanY eps_lo < T := by
    have hP_pos := sevenPartY_pos heps_lo_pos
    unfold sevenMeanY
    rw [div_lt_iff₀ hP_pos]
    have h3 : eps_lo ^ 3 ≤ eps_lo ^ 2 := by nlinarith
    have h4 : eps_lo ^ 4 ≤ eps_lo ^ 2 := by nlinarith
    have h5 : eps_lo ^ 5 ≤ eps_lo ^ 2 := by nlinarith
    have h6 : eps_lo ^ 6 ≤ eps_lo ^ 2 := by nlinarith
    have h7 : eps_lo ^ 7 ≤ eps_lo ^ 2 := by nlinarith
    have hF_ub : sevenFirstY eps_lo ≤ eps_lo + 2 * eps_lo ^ 2 := by
      unfold sevenFirstY; linarith [sq_nonneg eps_lo]
    have hP_lb : eps_lo < sevenPartY eps_lo := by
      unfold sevenPartY
      linarith [pow_pos heps_lo_pos 2, pow_pos heps_lo_pos 3, pow_pos heps_lo_pos 4,
        pow_pos heps_lo_pos 5, pow_pos heps_lo_pos 6, pow_pos heps_lo_pos 7]
    have hT_ge : 1 + 40 * eps_lo ≤ T := by
      have he40 : eps_lo ≤ (T - 1) / 40 := min_le_right _ _
      linarith
    have hTP : eps_lo + 40 * eps_lo ^ 2 < T * sevenPartY eps_lo := by
      have h1 : (1 + 40 * eps_lo) * eps_lo ≤ T * eps_lo :=
        mul_le_mul_of_nonneg_right hT_ge heps_lo_pos.le
      have h2' : T * eps_lo < T * sevenPartY eps_lo :=
        mul_lt_mul_of_pos_left hP_lb (by linarith [hT.1])
      linarith
    linarith [sq_pos_of_pos heps_lo_pos]
  set Y_hi : ℝ := max 128 (40000000 / (7 - T))
  have hY128 : (128 : ℝ) ≤ Y_hi := le_max_left _ _
  have hY_hi_pos : 0 < Y_hi := lt_of_lt_of_le (by norm_num) hY128
  have hM_hi : T < sevenMeanY Y_hi := by
    have hP_pos := sevenPartY_pos hY_hi_pos
    unfold sevenMeanY
    rw [lt_div_iff₀ hP_pos]
    have hY_gap : (7 - T) * Y_hi ≥ 40000000 := by
      have h1 : 40000000 / (7 - T) ≤ Y_hi := le_max_right _ _
      exact (div_le_iff₀' (by linarith [hT.2])).mp h1
    have h7term : 40000000 * (Y_hi ^ 6 / 2097152) ≤ (7 - T) * (Y_hi ^ 7 / 2097152) := by
      have hm := mul_le_mul_of_nonneg_right hY_gap (by positivity : (0 : ℝ) ≤ Y_hi ^ 6 / 2097152)
      linarith [show (7 - T) * Y_hi * (Y_hi ^ 6 / 2097152) = (7 - T) * (Y_hi ^ 7 / 2097152) by ring]
    have hY1 : (1 : ℝ) ≤ Y_hi := by linarith
    have hp1 : Y_hi ≤ Y_hi ^ 6 := by simpa using pow_le_pow_right₀ hY1 (by omega : 1 ≤ 6)
    have hp2 : Y_hi ^ 2 ≤ Y_hi ^ 6 := pow_le_pow_right₀ hY1 (by omega)
    have hp3 : Y_hi ^ 3 ≤ Y_hi ^ 6 := pow_le_pow_right₀ hY1 (by omega)
    have hp4 : Y_hi ^ 4 ≤ Y_hi ^ 6 := pow_le_pow_right₀ hY1 (by omega)
    have hp5 : Y_hi ^ 5 ≤ Y_hi ^ 6 := pow_le_pow_right₀ hY1 (by omega)
    have ht1 : (1 - T) * Y_hi ≥ -6 * Y_hi := by nlinarith [hT.2, hY_hi_pos]
    have ht2 : (2 - T) * (Y_hi ^ 2 / 2) ≥ -5 * (Y_hi ^ 2 / 2) := by nlinarith [hT.2, pow_pos hY_hi_pos 2]
    have ht3 : (3 - T) * (Y_hi ^ 3 / 8) ≥ -4 * (Y_hi ^ 3 / 8) := by nlinarith [hT.2, pow_pos hY_hi_pos 3]
    have ht4 : (4 - T) * (Y_hi ^ 4 / 64) ≥ -3 * (Y_hi ^ 4 / 64) := by nlinarith [hT.2, pow_pos hY_hi_pos 4]
    have ht5 : (5 - T) * (Y_hi ^ 5 / 1024) ≥ -2 * (Y_hi ^ 5 / 1024) := by nlinarith [hT.2, pow_pos hY_hi_pos 5]
    have ht6 : (6 - T) * (Y_hi ^ 6 / 32768) ≥ -1 * (Y_hi ^ 6 / 32768) := by nlinarith [hT.2, pow_pos hY_hi_pos 6]
    unfold sevenFirstY sevenPartY
    linarith [pow_pos hY_hi_pos 6]
  have hab : yTilt eps_lo ≤ yTilt Y_hi := by
    have hlt_ey : eps_lo ≤ Y_hi := by linarith [heps_lo_le, hY128]
    unfold yTilt; linarith [Real.log_le_log heps_lo_pos hlt_ey]
  have hmem : T ∈ Set.Icc (s07MeanL_v17 (yTilt eps_lo)) (s07MeanL_v17 (yTilt Y_hi)) := by
    rw [hmean_y heps_lo_pos, hmean_y hY_hi_pos]
    exact ⟨hM_lo.le, hM_hi.le⟩
  obtain ⟨l₀, _, hl₀⟩ := intermediate_value_Icc hab hm_sm.continuous.continuousOn hmem
  exact ⟨l₀, hl₀, fun l hl ↦ hsm_m.injective (hl.trans hl₀.symm)⟩

private noncomputable def s07Tilt_v17 (T : ℝ) : ℝ :=
  if h : T ∈ Set.Ioo (1 : ℝ) 7 then
    (s07_smooth_pos_and_strictMono_v17.2.2.2.2.2.2.2.2 T h).choose
  else 0

private theorem s07Tilt_spec_and_smooth_v17 :
    (∀ {T : ℝ}, T ∈ Set.Ioo (1 : ℝ) 7 → s07MeanL_v17 (s07Tilt_v17 T) = T) ∧
      (∀ {T l : ℝ}, T ∈ Set.Ioo (1 : ℝ) 7 → s07MeanL_v17 l = T → l = s07Tilt_v17 T) ∧
      (∀ {T : ℝ}, T ∈ Set.Ioo (1 : ℝ) 7 →
        HasDerivAt s07Tilt_v17 (1 / s07VarL_v17 (s07Tilt_v17 T)) T) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) s07Tilt_v17 (Set.Ioo 1 7) ∧
      (∀ {T : ℝ}, T ∈ Set.Ioo (1 : ℝ) 7 →
        dualValue S07 T = Real.log (partitionFn S07 (s07Tilt_v17 T)) - s07Tilt_v17 T * T) ∧
      (∀ {T : ℝ}, T ∈ Set.Ioo (1 : ℝ) 7 → HasDerivAt (dualValue S07) (-s07Tilt_v17 T) T) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (dualValue S07) (Set.Ioo 1 7) := by
  obtain ⟨hZ_pos, hp_sm, _, hv_sm, hd_p, hd_m, hv_pos, hsm_m, hexu⟩ :=
    s07_smooth_pos_and_strictMono_v17
  have hspec : ∀ {T : ℝ}, T ∈ Set.Ioo (1 : ℝ) 7 → s07MeanL_v17 (s07Tilt_v17 T) = T := by
    intro T hT; unfold s07Tilt_v17; rw [dif_pos hT]; exact (hexu T hT).choose_spec.1
  have huniq : ∀ {T l : ℝ}, T ∈ Set.Ioo (1 : ℝ) 7 → s07MeanL_v17 l = T → l = s07Tilt_v17 T := by
    intro T l hT hl; exact hsm_m.injective (hl.trans (hspec hT).symm)
  have hd_tilt : ∀ {T : ℝ}, T ∈ Set.Ioo (1 : ℝ) 7 →
      HasDerivAt s07Tilt_v17 (1 / s07VarL_v17 (s07Tilt_v17 T)) T := by
    intro T hT
    set μ : ℝ := s07Tilt_v17 T
    set V : ℝ := s07VarL_v17 μ
    have hV_pos : 0 < V := hv_pos μ
    have hcont : ContinuousAt s07Tilt_v17 T := by
      rw [Metric.continuousAt_iff]
      intro eps heps
      have hm0 := hspec hT
      set tlo := s07MeanL_v17 (μ - eps)
      set thi := s07MeanL_v17 (μ + eps)
      have hlo : tlo < T := hm0 ▸ hsm_m (by linarith)
      have hhi : T < thi := hm0 ▸ hsm_m (by linarith)
      set r : ℝ := min (min (T - 1) (7 - T)) (min (T - tlo) (thi - T))
      have hr : 0 < r := lt_min (lt_min (by linarith [hT.1]) (by linarith [hT.2]))
        (lt_min (by linarith) (by linarith))
      refine ⟨r, hr, fun T' hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hd1a : |T' - T| < T - 1 := lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _))
      have hd1b : |T' - T| < 7 - T := lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _))
      have hd2 : |T' - T| < T - tlo := lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))
      have hd3 : |T' - T| < thi - T := lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))
      have hT'_in : T' ∈ Set.Ioo (1 : ℝ) 7 :=
        ⟨by linarith [(abs_lt.mp hd1a).1], by linarith [(abs_lt.mp hd1b).2]⟩
      have hmT' := hspec hT'_in
      have h1 : s07MeanL_v17 (μ - eps) < s07MeanL_v17 (s07Tilt_v17 T') := by
        rw [hmT']; dsimp [tlo] at hd2; linarith [(abs_lt.mp hd2).1]
      have h2 : s07MeanL_v17 (s07Tilt_v17 T') < s07MeanL_v17 (μ + eps) := by
        rw [hmT']; dsimp [thi] at hd3; linarith [(abs_lt.mp hd3).2]
      exact abs_lt.mpr ⟨by linarith [hsm_m.lt_iff_lt.mp h1], by linarith [hsm_m.lt_iff_lt.mp h2]⟩
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    set ε₁ : ℝ := min (V / 2) (c * V ^ 2 / 2)
    have hε₁_pos : 0 < ε₁ := lt_min (half_pos hV_pos) (by positivity)
    have h_lit := (hasDerivAt_iff_isLittleO.mp (hd_m μ)).bound hε₁_pos
    filter_upwards [Ioo_mem_nhds hT.1 hT.2, hcont.tendsto.eventually h_lit] with T' hT'_in herr
    simp only [smul_eq_mul, Real.norm_eq_abs] at herr ⊢
    set μ' : ℝ := s07Tilt_v17 T'
    rw [hspec hT'_in, hspec hT] at herr
    have hrev : V * |μ' - μ| - |T' - T| ≤ |T' - T - (μ' - μ) * V| := by
      have h := abs_sub_abs_le_abs_sub ((μ' - μ) * V) (T' - T)
      rwa [abs_sub_comm ((μ' - μ) * V) (T' - T), abs_mul, abs_of_pos hV_pos, mul_comm] at h
    have hlip_raw : (V / 2) * |μ' - μ| ≤ |T' - T| := by
      have hm_e : ε₁ * |μ' - μ| ≤ (V / 2) * |μ' - μ| :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      linarith
    have hlip : |μ' - μ| ≤ (2 / V) * |T' - T| := by
      rw [← le_div_iff₀' (half_pos hV_pos)] at hlip_raw
      exact hlip_raw.trans_eq (by field_simp [hV_pos.ne'])
    have halg : μ' - μ - (T' - T) * (1 / V) = -((T' - T - (μ' - μ) * V) / V) := by
      field_simp [hV_pos.ne']; ring
    rw [halg, abs_neg, abs_div, abs_of_pos hV_pos, div_le_iff₀ hV_pos]
    calc |T' - T - (μ' - μ) * V|
        ≤ ε₁ * |μ' - μ| := herr
      _ ≤ ε₁ * ((2 / V) * |T' - T|) := mul_le_mul_of_nonneg_left hlip hε₁_pos.le
      _ ≤ (c * V ^ 2 / 2) * ((2 / V) * |T' - T|) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = c * |T' - T| * V := by field_simp [hV_pos.ne']
  have hs07_r : ∀ r : ℕ, ContDiffOn ℝ r s07Tilt_v17 (Set.Ioo 1 7) := by
    intro r
    induction r with
    | zero =>
      exact contDiffOn_zero.mpr fun T hT ↦
        (hd_tilt hT).continuousAt.continuousWithinAt
    | succ r ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun T hT ↦ (hd_tilt hT).differentiableAt.differentiableWithinAt,
        fun h ↦ by simp at h, ?_⟩
      have hv_r : ContDiff ℝ r s07VarL_v17 := (contDiff_infty.mp hv_sm) r
      have hcomp : ContDiffOn ℝ r (fun T : ℝ ↦ (s07VarL_v17 (s07Tilt_v17 T))⁻¹) (Set.Ioo 1 7) :=
        (hv_r.comp_contDiffOn ih).inv fun T _ ↦ (hv_pos _).ne'
      exact hcomp.congr fun T hT ↦ by rw [(hd_tilt hT).deriv, one_div]
  have hs07_sm : ContDiffOn ℝ (⊤ : ℕ∞) s07Tilt_v17 (Set.Ioo 1 7) := contDiffOn_infty.mpr hs07_r
  have hdual_eq : ∀ {T : ℝ}, T ∈ Set.Ioo (1 : ℝ) 7 →
      dualValue S07 T = Real.log (partitionFn S07 (s07Tilt_v17 T)) - s07Tilt_v17 T * T := by
    intro T hT
    set μ := s07Tilt_v17 T
    have hm0 := hspec hT
    let φ : ℝ → ℝ := fun l ↦ Real.log (partitionFn S07 l) - l * T
    have hφ_eq : ∀ l : ℝ, φ l = Real.log (s07PartL_v17 l) - l * T := fun l ↦ by
      dsimp [φ]; rw [(hZ_pos l).2]
    have hd_φ : ∀ l : ℝ, HasDerivAt φ (s07MeanL_v17 l - T) l := fun l ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (s07PartL_v17 x) - x * T) (s07MeanL_v17 l - T) l :=
        (((hd_p l).log (hZ_pos l).1.ne').sub
          ((hasDerivAt_id l).mul_const T)).congr_deriv (by unfold s07MeanL_v17; ring)
      exact h1.congr_of_eventuallyEq (Eventually.of_forall hφ_eq)
    have hmin : ∀ l : ℝ, φ μ ≤ φ l := fun l ↦ by
      rcases le_total μ l with hle | hge
      · exact monotoneOn_of_deriv_nonneg (convex_Icc μ l)
          (fun x _ ↦ (hd_φ x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hd_φ x).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by rw [interior_Icc] at hx; rw [(hd_φ x).deriv, ← hm0]; linarith [hsm_m hx.1])
          (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
      · exact antitoneOn_of_deriv_nonpos (convex_Icc l μ)
          (fun x _ ↦ (hd_φ x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hd_φ x).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by rw [interior_Icc] at hx; rw [(hd_φ x).deriv, ← hm0]; linarith [hsm_m hx.2])
          (left_mem_Icc.mpr hge) (right_mem_Icc.mpr hge) hge
    apply le_antisymm
    · exact ciInf_le ⟨φ μ, by rintro _ ⟨l, rfl⟩; exact hmin l⟩ μ
    · exact le_ciInf hmin
  have hd_dual7 : ∀ {T : ℝ}, T ∈ Set.Ioo (1 : ℝ) 7 → HasDerivAt (dualValue S07) (-s07Tilt_v17 T) T := by
    intro T hT
    set μ := s07Tilt_v17 T
    have hm0 := hspec hT
    have hd_t := hd_tilt hT
    have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (s07PartL_v17 (s07Tilt_v17 x)))
        (T * (1 / s07VarL_v17 μ)) T := by
      have h1 : HasDerivAt (fun l ↦ Real.log (s07PartL_v17 l)) T μ := by
        refine ((hd_p μ).log (hZ_pos μ).1.ne').congr_deriv ?_
        have : s07FirstL_v17 μ = T * s07PartL_v17 μ := by
          rw [← hm0]; unfold s07MeanL_v17; exact (div_mul_cancel₀ _ (hZ_pos μ).1.ne').symm
        rw [this]; field_simp [(hZ_pos μ).1.ne']
      exact show HasDerivAt ((fun l ↦ Real.log (s07PartL_v17 l)) ∘ s07Tilt_v17) _ T from
        HasDerivAt.comp T h1 hd_t
    have hd_prod : HasDerivAt (fun x : ℝ ↦ s07Tilt_v17 x * x)
        ((1 / s07VarL_v17 μ) * T + μ * 1) T := hd_t.mul (hasDerivAt_id T)
    have hev : dualValue S07 =ᶠ[nhds T]
        fun x : ℝ ↦ Real.log (s07PartL_v17 (s07Tilt_v17 x)) - s07Tilt_v17 x * x := by
      filter_upwards [Ioo_mem_nhds hT.1 hT.2] with x hx
      rw [hdual_eq hx, (hZ_pos _).2]
    exact ((hd_log.sub hd_prod).congr_of_eventuallyEq hev).congr_deriv (by dsimp [μ]; ring)
  have hdual7_sm : ContDiffOn ℝ (⊤ : ℕ∞) (dualValue S07) (Set.Ioo 1 7) := by
    have hlogp : ContDiff ℝ (⊤ : ℕ∞) (fun l : ℝ ↦ Real.log (s07PartL_v17 l)) :=
      hp_sm.log fun l ↦ (hZ_pos l).1.ne'
    have hform : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun T : ℝ ↦ Real.log (s07PartL_v17 (s07Tilt_v17 T)) - s07Tilt_v17 T * T) (Set.Ioo 1 7) :=
      (hlogp.comp_contDiffOn hs07_sm).sub (hs07_sm.mul contDiffOn_id)
    exact hform.congr fun T hT ↦ by rw [hdual_eq hT, (hZ_pos _).2]
  exact ⟨hspec, huniq, hd_tilt, hs07_sm, hdual_eq, hd_dual7, hdual7_sm⟩

private theorem s07MeanL_yTilt_v17 {y : ℝ} (hy : 0 < y) :
    s07MeanL_v17 (yTilt y) = sevenMeanY y := by
  obtain ⟨-, -, w1, w2, w3, w4, w5, w6, w7⟩ := weights_yTilt y hy
  have hp_y : s07PartL_v17 (yTilt y) = sevenPartY y := by
    unfold s07PartL_v17; exact sum_F07_yTilt y hy
  have hf_y : s07FirstL_v17 (yTilt y) = sevenFirstY y := by
    unfold s07FirstL_v17 sevenFirstY
    rw [sum_F07, w1, w2, w3, w4, w5, w6, w7]; push_cast; ring
  unfold s07MeanL_v17 sevenMeanY; rw [hp_y, hf_y]

/-!
## 2. Degree-`10` Midpoint Polynomial Engine & Sharp Variance Certificates
-/

private def ninePartY_v17 (y : ℝ) : ℝ :=
  sevenPartY y + y ^ 8 / 268435456 + y ^ 9 / 68719476736

private def nineFirstY_v17 (y : ℝ) : ℝ :=
  sevenFirstY y + 8 * (y ^ 8 / 268435456) + 9 * (y ^ 9 / 68719476736)

private def nineMeanY_v17 (y : ℝ) : ℝ := nineFirstY_v17 y / ninePartY_v17 y

private def sge1Bound9Y_v17 (y : ℝ) : ℝ :=
  ninePartY_v17 y + 8 / 7 * (y ^ 10 / 35184372088832)

private def sge1MeanUb9Y_v17 (y : ℝ) : ℝ :=
  (nineFirstY_v17 y + 80 / 7 * (y ^ 10 / 35184372088832)) / ninePartY_v17 y

private def nineCenteredVarUbY_v17 (y c : ℝ) : ℝ :=
  ((1 - c) ^ 2 * y + (2 - c) ^ 2 * (y ^ 2 / 2) + (3 - c) ^ 2 * (y ^ 3 / 8) +
    (4 - c) ^ 2 * (y ^ 4 / 64) + (5 - c) ^ 2 * (y ^ 5 / 1024) +
    (6 - c) ^ 2 * (y ^ 6 / 32768) + (7 - c) ^ 2 * (y ^ 7 / 2097152) +
    (8 - c) ^ 2 * (y ^ 8 / 268435456) + (9 - c) ^ 2 * (y ^ 9 / 68719476736) +
    8 / 7 * (10 - c) ^ 2 * (y ^ 10 / 35184372088832))

private theorem two_div_log_two_bounds_d8_v17 :
    (288539008 / 100000000 : ℝ) < 2 / Real.log 2 ∧
      2 / Real.log 2 < 288539009 / 100000000 := by
  have hq0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  constructor
  · rw [lt_div_iff₀ hq0]; linarith [Real.log_two_lt_d9]
  · rw [div_lt_iff₀ hq0]; linarith [Real.log_two_gt_d9]

private theorem shifted_weights_nine_v17 {y : ℝ} (hy : 0 < y) :
    let mu := yTilt y - 2 * q
    let S := y ^ 2 / 2
    S * extendedGaussianExceptionalAtom q mu = y ∧
      S * extendedGaussianNaturalTerm q mu 0 = y ^ 2 / 2 ∧
      S * extendedGaussianNaturalTerm q mu 1 = y ^ 3 / 8 ∧
      S * extendedGaussianNaturalTerm q mu 2 = y ^ 4 / 64 ∧
      S * extendedGaussianNaturalTerm q mu 3 = y ^ 5 / 1024 ∧
      S * extendedGaussianNaturalTerm q mu 4 = y ^ 6 / 32768 ∧
      S * extendedGaussianNaturalTerm q mu 5 = y ^ 7 / 2097152 ∧
      S * extendedGaussianNaturalTerm q mu 6 = y ^ 8 / 268435456 ∧
      S * extendedGaussianNaturalTerm q mu 7 = y ^ 9 / 68719476736 ∧
      S * extendedGaussianNaturalTerm q mu 8 = y ^ 10 / 35184372088832 := by
  intro mu S
  have hS : S = Real.exp (2 * yTilt y - 2 * q) := by
    dsimp [S]; unfold yTilt q
    rw [show 2 * (Real.log 2 / 2 + Real.log y) - 2 * Real.log 2 =
      2 * Real.log y - Real.log 2 by ring, Real.exp_sub,
      show (2 : ℝ) * Real.log y = ((2 : ℕ) : ℝ) * Real.log y by norm_num,
      Real.exp_nat_mul, Real.exp_log hy, Real.exp_log two_pos]
  have hterm (d : ℕ) :
      S * extendedGaussianNaturalTerm q mu d = gaussWeight (yTilt y) ((d : ℤ) + 2) := by
    rw [hS]; unfold extendedGaussianNaturalTerm gaussWeight; dsimp [mu]; unfold q
    rw [← Real.exp_add]; push_cast; congr 1; ring
  have hexc : S * extendedGaussianExceptionalAtom q mu = gaussWeight (yTilt y) 1 := by
    rw [hS]; unfold extendedGaussianExceptionalAtom gaussWeight; dsimp [mu]; unfold q
    rw [← Real.exp_add]; push_cast; congr 1; ring
  obtain ⟨-, -, w1, w2, w3, w4, w5, w6, w7⟩ := weights_yTilt y hy
  have w8 : gaussWeight (yTilt y) 8 = y ^ 8 / 268435456 := by
    rw [gaussWeight_yTilt y hy 8 8 28 (by norm_num) (by norm_num)]; norm_num
  have w9 : gaussWeight (yTilt y) 9 = y ^ 9 / 68719476736 := by
    rw [gaussWeight_yTilt y hy 9 9 36 (by norm_num) (by norm_num)]; norm_num
  have w10 : gaussWeight (yTilt y) 10 = y ^ 10 / 35184372088832 := by
    rw [gaussWeight_yTilt y hy 10 10 45 (by norm_num) (by norm_num)]; norm_num
  exact ⟨by rw [hexc, w1], by simpa using (hterm 0).trans w2, by simpa using (hterm 1).trans w3,
    by simpa using (hterm 2).trans w4, by simpa using (hterm 3).trans w5,
    by simpa using (hterm 4).trans w6, by simpa using (hterm 5).trans w7,
    by simpa using (hterm 6).trans w8, by simpa using (hterm 7).trans w9,
    by simpa using (hterm 8).trans w10⟩

private theorem sge1_bounds_at_yTilt_v17 {y : ℝ} (hy : 0 < y) (hy16 : y ≤ 16) :
    let mu := yTilt y - 2 * q
    let S := y ^ 2 / 2
    ninePartY_v17 y ≤ S * extendedGaussianPartition q mu ∧
      S * extendedGaussianPartition q mu ≤ sge1Bound9Y_v17 y ∧
      nineMeanY_v17 y ≤ extendedGaussianMean q mu + 2 ∧
      extendedGaussianMean q mu + 2 ≤ sge1MeanUb9Y_v17 y := by
  intro mu S
  have hSpos : 0 < S := by dsimp [S]; positivity
  have hmu_le : mu ≤ 9 * q / 2 := by dsimp [mu]; linarith [yTilt_le_nine_q_half hy hy16, q_pos]
  obtain ⟨he, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := shifted_weights_nine_v17 hy
  have hs0 := summable_extendedGaussianNaturalTerm (lambda := mu) q_pos
  have hs1 := summable_extendedGaussianFirstMoment (lambda := mu) q_pos
  have hpart_split :
      S * extendedGaussianPartition q mu =
        ninePartY_v17 y + S * ∑' n : ℕ, extendedGaussianNaturalTerm q mu (n + 8) := by
    unfold extendedGaussianPartition
    rw [← hs0.sum_add_tsum_nat_add 8, mul_add, mul_add, Finset.mul_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    dsimp [S, mu] at he h0 h1 h2 h3 h4 h5 h6 h7 ⊢
    rw [he, h0, h1, h2, h3, h4, h5, h6, h7]; unfold ninePartY_v17 sevenPartY; ring
  have htail0_nonneg : 0 ≤ ∑' n : ℕ, extendedGaussianNaturalTerm q mu (n + 8) :=
    tsum_nonneg fun n ↦ (extendedGaussianNaturalTerm_pos q mu _).le
  have hgeom0 : ∀ n : ℕ, extendedGaussianNaturalTerm q mu (n + 8) ≤
      (1 / 8 : ℝ) ^ n * extendedGaussianNaturalTerm q mu 8 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [(by omega : n + 1 + 8 = n + 8 + 1)]
      exact (natTerm_succ_le mu hmu_le (n + 8) (by omega)).trans
        ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))
  have htail0_ub : ∑' n : ℕ, extendedGaussianNaturalTerm q mu (n + 8) ≤
      8 / 7 * extendedGaussianNaturalTerm q mu 8 := by
    calc ∑' n : ℕ, extendedGaussianNaturalTerm q mu (n + 8)
        ≤ ∑' n : ℕ, (1 / 8 : ℝ) ^ n * extendedGaussianNaturalTerm q mu 8 :=
          Summable.tsum_le_tsum hgeom0 ((summable_nat_add_iff 8).mpr hs0)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
      _ = 8 / 7 * extendedGaussianNaturalTerm q mu 8 := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)]
          norm_num
  have hP_lo : ninePartY_v17 y ≤ S * extendedGaussianPartition q mu := by
    rw [hpart_split]; linarith [mul_nonneg hSpos.le htail0_nonneg]
  have hP_hi : S * extendedGaussianPartition q mu ≤ sge1Bound9Y_v17 y := by
    rw [hpart_split]
    have hmul := mul_le_mul_of_nonneg_left htail0_ub hSpos.le
    dsimp [S, mu] at h8 hmul ⊢; unfold sge1Bound9Y_v17; linarith
  have hfirst_split :
      S * (extendedGaussianFirstNumerator q mu + 2 * extendedGaussianPartition q mu) =
        nineFirstY_v17 y +
          S * (∑' n : ℕ, ((n + 8 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8) +
            2 * ∑' n : ℕ, extendedGaussianNaturalTerm q mu (n + 8)) := by
    unfold extendedGaussianFirstNumerator extendedGaussianPartition
    rw [← hs1.sum_add_tsum_nat_add 8, ← hs0.sum_add_tsum_nat_add 8]
    have hfin1 :
        S * (-extendedGaussianExceptionalAtom q mu +
            ∑ d ∈ Finset.range 8, (d : ℝ) * extendedGaussianNaturalTerm q mu d +
            2 * (extendedGaussianExceptionalAtom q mu +
              ∑ d ∈ Finset.range 8, extendedGaussianNaturalTerm q mu d)) =
          nineFirstY_v17 y := by
      have hsum1 : S * ∑ d ∈ Finset.range 8, (d : ℝ) * extendedGaussianNaturalTerm q mu d =
          ∑ d ∈ Finset.range 8, (d : ℝ) * (S * extendedGaussianNaturalTerm q mu d) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by ring
      have hsum2 : S * ∑ d ∈ Finset.range 8, extendedGaussianNaturalTerm q mu d =
          ∑ d ∈ Finset.range 8, S * extendedGaussianNaturalTerm q mu d := Finset.mul_sum _ _ _
      have hexpnd :
          S * (-extendedGaussianExceptionalAtom q mu +
              ∑ d ∈ Finset.range 8, (d : ℝ) * extendedGaussianNaturalTerm q mu d +
              2 * (extendedGaussianExceptionalAtom q mu +
                ∑ d ∈ Finset.range 8, extendedGaussianNaturalTerm q mu d)) =
            S * extendedGaussianExceptionalAtom q mu +
              (∑ d ∈ Finset.range 8, (d : ℝ) * (S * extendedGaussianNaturalTerm q mu d)) +
              2 * (∑ d ∈ Finset.range 8, (S * extendedGaussianNaturalTerm q mu d)) := by
        calc _ = S * extendedGaussianExceptionalAtom q mu +
                S * ∑ d ∈ Finset.range 8, (d : ℝ) * extendedGaussianNaturalTerm q mu d +
                2 * (S * ∑ d ∈ Finset.range 8, extendedGaussianNaturalTerm q mu d) := by ring
          _ = _ := by rw [hsum1, hsum2]
      rw [hexpnd]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      dsimp [S, mu] at he h0 h1 h2 h3 h4 h5 h6 h7 ⊢
      rw [he, h0, h1, h2, h3, h4, h5, h6, h7]; push_cast; unfold nineFirstY_v17 sevenFirstY; ring
    linarith
  have hmu_le5 : mu ≤ 5 * q / 2 := by dsimp [mu]; linarith [yTilt_le_nine_q_half hy hy16]
  have hexp_neg_six_q : Real.exp (-(6 * q)) = 1 / 64 := by
    rw [Real.exp_neg, show (6 : ℝ) * q = ((6 : ℕ) : ℝ) * Real.log 2 by unfold q; norm_num,
      Real.exp_nat_mul, Real.exp_log two_pos]; norm_num
  have hstep10 : ∀ d : ℕ, 8 ≤ d →
      ((d + 1 + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (d + 1) ≤
        1 / 8 * (((d + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu d) := by
    intro d hd
    have hterm_eq : extendedGaussianNaturalTerm q mu (d + 1) =
        Real.exp (mu - q / 2 * (2 * (d : ℝ) + 1)) * extendedGaussianNaturalTerm q mu d := by
      unfold extendedGaussianNaturalTerm; rw [← Real.exp_add]; push_cast; congr 1; ring
    have hdR : (8 : ℝ) ≤ d := by exact_mod_cast hd
    have h64 : Real.exp (mu - q / 2 * (2 * (d : ℝ) + 1)) ≤ 1 / 64 := by
      rw [← hexp_neg_six_q]; exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hdR q_pos.le])
    have hrat : ((d + 1 + 2 : ℕ) : ℝ) * (1 / 64) ≤ 1 / 8 * ((d + 2 : ℕ) : ℝ) := by
      push_cast; linarith
    rw [hterm_eq]
    calc ((d + 1 + 2 : ℕ) : ℝ) *
            (Real.exp (mu - q / 2 * (2 * (d : ℝ) + 1)) * extendedGaussianNaturalTerm q mu d)
        ≤ ((d + 1 + 2 : ℕ) : ℝ) * (1 / 64 * extendedGaussianNaturalTerm q mu d) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h64 (extendedGaussianNaturalTerm_pos q mu d).le) (by positivity)
      _ = (((d + 1 + 2 : ℕ) : ℝ) * (1 / 64)) * extendedGaussianNaturalTerm q mu d := by ring
      _ ≤ (1 / 8 * ((d + 2 : ℕ) : ℝ)) * extendedGaussianNaturalTerm q mu d :=
          mul_le_mul_of_nonneg_right hrat (extendedGaussianNaturalTerm_pos q mu d).le
      _ = 1 / 8 * (((d + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu d) := by ring
  have hs_comb : Summable (fun n : ℕ ↦
      ((n + 8 + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8)) := by
    refine (((summable_nat_add_iff 8).mpr hs1).add
      (((summable_nat_add_iff 8).mpr hs0).mul_left 2)).congr fun n ↦ ?_
    push_cast; ring
  have htsum_comb_eq :
      ∑' n : ℕ, ((n + 8 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8) +
        2 * ∑' n : ℕ, extendedGaussianNaturalTerm q mu (n + 8) =
      ∑' n : ℕ, ((n + 8 + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8) := by
    rw [← tsum_mul_left, ← ((summable_nat_add_iff 8).mpr hs1).tsum_add
      (((summable_nat_add_iff 8).mpr hs0).mul_left 2)]
    exact tsum_congr fun n ↦ by push_cast; ring
  have hgeom10 : ∀ n : ℕ,
      ((n + 8 + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8) ≤
        (1 / 8 : ℝ) ^ n * (10 * extendedGaussianNaturalTerm q mu 8) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show n + 1 + 8 = (n + 8) + 1 by omega]
      exact (hstep10 (n + 8) (by omega)).trans
        ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))
  have htail10_ub :
      ∑' n : ℕ, ((n + 8 + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8) ≤
        80 / 7 * extendedGaussianNaturalTerm q mu 8 := by
    calc ∑' n : ℕ, ((n + 8 + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8)
        ≤ ∑' n : ℕ, (1 / 8 : ℝ) ^ n * (10 * extendedGaussianNaturalTerm q mu 8) :=
          Summable.tsum_le_tsum hgeom10 hs_comb
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
      _ = 80 / 7 * extendedGaussianNaturalTerm q mu 8 := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)]
          ring
  have hP9pos : 0 < ninePartY_v17 y := by
    have := sevenPartY_pos hy; unfold ninePartY_v17; positivity
  have hM9_lt_10 : nineMeanY_v17 y < 10 := by
    unfold nineMeanY_v17; rw [div_lt_iff₀ hP9pos]
    have := sevenPartY_pos hy; unfold nineFirstY_v17 sevenFirstY ninePartY_v17 sevenPartY
    nlinarith [pow_pos hy 2, pow_pos hy 3, pow_pos hy 4, pow_pos hy 5,
      pow_pos hy 6, pow_pos hy 7, pow_pos hy 8, pow_pos hy 9]
  have htail_dom :
      nineMeanY_v17 y * ∑' n : ℕ, extendedGaussianNaturalTerm q mu (n + 8) ≤
        ∑' n : ℕ, ((n + 8 + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (((summable_nat_add_iff 8).mpr hs0).mul_left _) hs_comb
    have h10 : nineMeanY_v17 y ≤ ((n + 8 + 2 : ℕ) : ℝ) := by
      have : (10 : ℝ) ≤ ((n + 8 + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 10 ≤ n + 8 + 2)
      linarith
    exact mul_le_mul_of_nonneg_right h10 (extendedGaussianNaturalTerm_pos q mu _).le
  have hZpos := extendedGaussianPartition_pos q_pos (lambda := mu)
  have hmean2_eq :
      extendedGaussianMean q mu + 2 =
        (S * (extendedGaussianFirstNumerator q mu + 2 * extendedGaussianPartition q mu)) /
          (S * extendedGaussianPartition q mu) := by
    unfold extendedGaussianMean; field_simp [hSpos.ne', hZpos.ne']
  refine ⟨hP_lo, hP_hi, ?_, ?_⟩
  · rw [hmean2_eq, le_div_iff₀ (mul_pos hSpos hZpos), hpart_split, hfirst_split, htsum_comb_eq]
    have h9eq : nineMeanY_v17 y * ninePartY_v17 y = nineFirstY_v17 y := div_mul_cancel₀ _ hP9pos.ne'
    linarith [mul_le_mul_of_nonneg_left htail_dom hSpos.le]
  · rw [hmean2_eq, div_le_iff₀ (mul_pos hSpos hZpos), hfirst_split, htsum_comb_eq]
    unfold sge1MeanUb9Y_v17
    have hnum_ub :
        nineFirstY_v17 y + S * ∑' n : ℕ, ((n + 8 + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8) ≤
          nineFirstY_v17 y + 80 / 7 * (y ^ 10 / 35184372088832) := by
      have hmul := mul_le_mul_of_nonneg_left htail10_ub hSpos.le
      dsimp [S, mu] at h8 hmul ⊢; linarith
    have hpos_ub : 0 ≤ nineFirstY_v17 y + 80 / 7 * (y ^ 10 / 35184372088832) := by
      have := sevenPartY_pos hy; unfold nineFirstY_v17 sevenFirstY; positivity
    calc nineFirstY_v17 y + S * ∑' n : ℕ, ((n + 8 + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8)
        ≤ nineFirstY_v17 y + 80 / 7 * (y ^ 10 / 35184372088832) := hnum_ub
      _ = ((nineFirstY_v17 y + 80 / 7 * (y ^ 10 / 35184372088832)) / ninePartY_v17 y) * ninePartY_v17 y := by
          rw [div_mul_cancel₀ _ hP9pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hP_lo (div_nonneg hpos_ub hP9pos.le)

private theorem poly10_neg_of_midpoint_v17
    {lo hi y P : ℝ} (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 : ℝ)
    (hy : y ∈ Set.Icc lo hi)
    (hP : P = d0 + d1 * (y - (lo + hi) / 2) + d2 * (y - (lo + hi) / 2) ^ 2 +
      d3 * (y - (lo + hi) / 2) ^ 3 + d4 * (y - (lo + hi) / 2) ^ 4 +
      d5 * (y - (lo + hi) / 2) ^ 5 + d6 * (y - (lo + hi) / 2) ^ 6 +
      d7 * (y - (lo + hi) / 2) ^ 7 + d8 * (y - (lo + hi) / 2) ^ 8 +
      d9 * (y - (lo + hi) / 2) ^ 9 + d10 * (y - (lo + hi) / 2) ^ 10)
    (hub : d0 + |d1| * ((hi - lo) / 2) + |d2| * ((hi - lo) / 2) ^ 2 +
      |d3| * ((hi - lo) / 2) ^ 3 + |d4| * ((hi - lo) / 2) ^ 4 +
      |d5| * ((hi - lo) / 2) ^ 5 + |d6| * ((hi - lo) / 2) ^ 6 +
      |d7| * ((hi - lo) / 2) ^ 7 + |d8| * ((hi - lo) / 2) ^ 8 +
      |d9| * ((hi - lo) / 2) ^ 9 + |d10| * ((hi - lo) / 2) ^ 10 < 0) :
    P < 0 := by
  set h : ℝ := y - (lo + hi) / 2
  set r : ℝ := (hi - lo) / 2
  have hh_abs : |h| ≤ r := by
    dsimp [h, r]; rw [abs_le]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hterm : ∀ (d : ℝ) (k : ℕ), d * h ^ k ≤ |d| * r ^ k := fun d k ↦ by
    calc d * h ^ k ≤ |d * h ^ k| := le_abs_self _
      _ = |d| * |h| ^ k := by rw [abs_mul, abs_pow]
      _ ≤ |d| * r ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg h) hh_abs k)
          (abs_nonneg d)
  have h1 := hterm d1 1; rw [pow_one, pow_one] at h1
  rw [hP]
  linarith [h1, hterm d2 2, hterm d3 3, hterm d4 4, hterm d5 5,
    hterm d6 6, hterm d7 7, hterm d8 8, hterm d9 9, hterm d10 10]

-- 1. `V_{[7]}(yTilt y) < 351 / 250` on `[121 / 25, 209 / 20]`:
private theorem s07VarL_cell_v17 {y c0 : ℝ} (hy_pos : 0 < y)
    (hp : 0 + ((1 - c0) ^ 2 - 351 / 250) * y + (((2 - c0) ^ 2 - 351 / 250) / 2) * y ^ 2 +
      (((3 - c0) ^ 2 - 351 / 250) / 8) * y ^ 3 + (((4 - c0) ^ 2 - 351 / 250) / 64) * y ^ 4 +
      (((5 - c0) ^ 2 - 351 / 250) / 1024) * y ^ 5 +
      (((6 - c0) ^ 2 - 351 / 250) / 32768) * y ^ 6 +
      (((7 - c0) ^ 2 - 351 / 250) / 2097152) * y ^ 7 +
      0 * y ^ 8 + 0 * y ^ 9 + 0 * y ^ 10 < 0) :
    s07VarL_v17 (yTilt y) < 351 / 250 := by
  obtain ⟨-, -, w1, w2, w3, w4, w5, w6, w7⟩ := weights_yTilt y hy_pos
  have hZ := (s07_smooth_pos_and_strictMono_v17.1 (yTilt y)).1
  have hcent : (∑ i ∈ F07, ((i : ℝ) - c0) ^ 2 * gaussWeight (yTilt y) i) =
      (s07VarL_v17 (yTilt y) + (s07MeanL_v17 (yTilt y) - c0) ^ 2) * s07PartL_v17 (yTilt y) := by
    have h1 : (∑ i ∈ F07, ((i : ℝ) - c0) ^ 2 * gaussWeight (yTilt y) i) =
        s07SecondL_v17 (yTilt y) - 2 * c0 * s07FirstL_v17 (yTilt y) +
          c0 ^ 2 * s07PartL_v17 (yTilt y) := by
      unfold s07SecondL_v17 s07FirstL_v17 s07PartL_v17
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1]; unfold s07VarL_v17 s07MeanL_v17; field_simp [hZ.ne']; ring
  have hdiff_eq :
      (∑ i ∈ F07, ((i : ℝ) - c0) ^ 2 * gaussWeight (yTilt y) i) -
          (351 / 250 : ℝ) * s07PartL_v17 (yTilt y) =
        0 + ((1 - c0) ^ 2 - 351 / 250) * y + (((2 - c0) ^ 2 - 351 / 250) / 2) * y ^ 2 +
          (((3 - c0) ^ 2 - 351 / 250) / 8) * y ^ 3 + (((4 - c0) ^ 2 - 351 / 250) / 64) * y ^ 4 +
          (((5 - c0) ^ 2 - 351 / 250) / 1024) * y ^ 5 +
          (((6 - c0) ^ 2 - 351 / 250) / 32768) * y ^ 6 +
          (((7 - c0) ^ 2 - 351 / 250) / 2097152) * y ^ 7 +
          0 * y ^ 8 + 0 * y ^ 9 + 0 * y ^ 10 := by
    unfold s07PartL_v17; rw [sum_F07, sum_F07, w1, w2, w3, w4, w5, w6, w7]; push_cast; ring
  rw [← hdiff_eq, hcent] at hp
  have hsq_nn : 0 ≤ (s07MeanL_v17 (yTilt y) - c0) ^ 2 * s07PartL_v17 (yTilt y) :=
    mul_nonneg (sq_nonneg _) hZ.le
  have hmul_lt : s07VarL_v17 (yTilt y) * s07PartL_v17 (yTilt y) <
      (351 / 250 : ℝ) * s07PartL_v17 (yTilt y) := by linarith
  exact lt_of_mul_lt_mul_right hmul_lt hZ.le

private theorem s07VarL_lt_351_div_250_on_band_v17 {l : ℝ}
    (hl : l ∈ Set.Icc (yTilt (121 / 25)) (yTilt (209 / 20))) :
    s07VarL_v17 l < 351 / 250 := by
  set y : ℝ := Real.exp (l - q / 2)
  have hy_pos : 0 < y := Real.exp_pos _
  have hl_eq : l = yTilt y := by dsimp [y]; unfold yTilt q; rw [Real.log_exp]; ring
  have hy_lo : 121 / 25 ≤ y := by
    have h1 : Real.log (121 / 25) ≤ l - q / 2 := by
      have := hl.1; unfold yTilt at this; unfold q; linarith
    calc (121 / 25 : ℝ) = Real.exp (Real.log (121 / 25)) := (Real.exp_log (by norm_num)).symm
      _ ≤ y := Real.exp_le_exp.mpr h1
  have hy_hi : y ≤ 209 / 20 := by
    have h1 : l - q / 2 ≤ Real.log (209 / 20) := by
      have := hl.2; unfold yTilt at this; unfold q; linarith
    calc y ≤ Real.exp (Real.log (209 / 20)) := Real.exp_le_exp.mpr h1
      _ = 209 / 20 := Real.exp_log (by norm_num)
  rw [hl_eq]
  rcases le_total y (11/2) with h1 | h1
  · exact s07VarL_cell_v17 hy_pos (c0 := 293/100) (poly10_neg_of_midpoint_v17 (-13601929209928832028917243/2097152000000000000000000) (-6013503448259706748153/20971520000000000000000) (721496831546449214673/209715200000000000000) (566506392959560223/419430400000000000) (846336654884819/4194304000000000) (3033373333221/209715200000000) (1062010571/2097152000000) (151609/20971520000) (0) (0) (0) ⟨hy_lo, h1⟩ (by ring) (by norm_num))
  rcases le_total y (129/20) with h2 | h2
  · exact s07VarL_cell_v17 hy_pos (c0 := 78/25) (poly10_neg_of_midpoint_v17 (-2840921483431590972343/429496729600000000000) (1487608917316916721/10737418240000000000) (1128318339165040477/268435456000000000) (2041958400970961/1342177280000000) (7164480198719/33554432000000) (60812554003/4194304000000) (50595679/104857600000) (17063/2621440000) (0) (0) (0) ⟨h1, h2⟩ (by ring) (by norm_num))
  rcases le_total y (153/20) with h3 | h3
  · exact s07VarL_cell_v17 hy_pos (c0 := 167/50) (poly10_neg_of_midpoint_v17 (-41515991324257451481/6710886400000000000) (306918904532115093/335544320000000000) (90717253543713659/16777216000000000) (297905221676813/167772160000000) (1934101004673/8388608000000) (30638494799/2097152000000) (47738393/104857600000) (29979/5242880000) (0) (0) (0) ⟨h2, h3⟩ (by ring) (by norm_num))
  rcases le_total y (177/20) with h4 | h4
  · exact s07VarL_cell_v17 hy_pos (c0 := 89/25) (poly10_neg_of_midpoint_v17 (-211286046802611/42949672960000) (13902608309947/10737418240000) (18063096935697/2684354560000) (1375897099751/671088640000) (41531976199/167772160000) (4910661/335544320) (4467419/10485760000) (13037/2621440000) (0) (0) (0) ⟨h3, h4⟩ (by ring) (by norm_num))
  rcases le_total y (193/20) with h5 | h5
  · exact s07VarL_cell_v17 hy_pos (c0 := 93/25) (poly10_neg_of_midpoint_v17 (-146923444155959/42949672960000) (2946759289847/2147483648000) (21321794217669/2684354560000) (61597066191/26843545600) (43964963371/167772160000) (615317257/41943040000) (848539/2097152000) (11693/2621440000) (0) (0) (0) ⟨h4, h5⟩ (by ring) (by norm_num))
  rcases le_total y (401/40) with h6 | h6
  · exact s07VarL_cell_v17 hy_pos (c0 := 19/5) (poly10_neg_of_midpoint_v17 (-27732784824157049908133/10995116277760000000000) (268691883272693511727/137438953472000000000) (15362416230891488223/1717986918400000000) (10641142017145303/4294967296000000) (14658072741549/53687091200000) (49617607101/3355443200000) (16567461/41943040000) (2209/524288000) (0) (0) (0) ⟨h5, h6⟩ (by ring) (by norm_num))
  · exact s07VarL_cell_v17 hy_pos (c0 := 193/50) (poly10_neg_of_midpoint_v17 (-220686119622957033553599/109951162777600000000000) (1580699424256928968733/1374389534720000000000) (159254387162062703181/17179869184000000000) (109694705212582613/42949672960000000) (148669114367447/536870912000000) (494085272679/33554432000000) (161837567/419430400000) (21139/5242880000) (0) (0) (0) ⟨h6, hy_hi⟩ (by ring) (by norm_num))

-- 2. `V_{S_{≥ 1}}(yTilt y) < 57 / 40` on `[19 / 4, 209 / 20]`:
private theorem sge1Var_cell_v17 {y c0 : ℝ} (hy_pos : 0 < y) (hy16 : y ≤ 16)
    (hc0 : c0 ∈ Set.Icc (0 : ℝ) 4)
    (hp : 0 + ((1 - c0) ^ 2 - 57 / 40) * y + (((2 - c0) ^ 2 - 57 / 40) / 2) * y ^ 2 +
      (((3 - c0) ^ 2 - 57 / 40) / 8) * y ^ 3 + (((4 - c0) ^ 2 - 57 / 40) / 64) * y ^ 4 +
      (((5 - c0) ^ 2 - 57 / 40) / 1024) * y ^ 5 +
      (((6 - c0) ^ 2 - 57 / 40) / 32768) * y ^ 6 +
      (((7 - c0) ^ 2 - 57 / 40) / 2097152) * y ^ 7 +
      (((8 - c0) ^ 2 - 57 / 40) / 268435456) * y ^ 8 +
      (((9 - c0) ^ 2 - 57 / 40) / 68719476736) * y ^ 9 +
      ((8 / 7) * (10 - c0) ^ 2 / 35184372088832) * y ^ 10 < 0) :
    extendedGaussianRawVariance q (yTilt y - 2 * q) < 57 / 40 := by
  set mu : ℝ := yTilt y - 2 * q
  set S : ℝ := y ^ 2 / 2
  have hSpos : 0 < S := by dsimp [S]; positivity
  obtain ⟨hP_lo, _, _, _⟩ := sge1_bounds_at_yTilt_v17 hy_pos hy16
  have hs0 := summable_extendedGaussianNaturalTerm (lambda := mu) q_pos
  have hs1 := summable_extendedGaussianFirstMoment (lambda := mu) q_pos
  have hs2 := summable_extendedGaussianSecondMoment (lambda := mu) q_pos
  set a := c0 - 2
  have hs_var : Summable (fun d : ℕ ↦ ((d : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu d) := by
    refine ((hs2.sub (hs1.mul_left (2 * a))).add (hs0.mul_left (a ^ 2))).congr fun d ↦ ?_; ring
  have hquad :
      (-1 - a) ^ 2 * extendedGaussianExceptionalAtom q mu +
          ∑' d : ℕ, ((d : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu d =
        (extendedGaussianRawVariance q mu + (extendedGaussianMean q mu - a) ^ 2) *
          extendedGaussianPartition q mu := by
    have hfun : (fun d : ℕ ↦ ((d : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu d) =
        fun d : ℕ ↦ ((d : ℝ) ^ 2 * extendedGaussianNaturalTerm q mu d -
          2 * a * ((d : ℝ) * extendedGaussianNaturalTerm q mu d)) +
          a ^ 2 * extendedGaussianNaturalTerm q mu d := by funext d; ring
    rw [hfun, ((hs2.sub (hs1.mul_left (2 * a))).tsum_add (hs0.mul_left (a ^ 2))),
      hs2.tsum_sub (hs1.mul_left (2 * a)), tsum_mul_left, tsum_mul_left]
    have hZpos := extendedGaussianPartition_pos q_pos (lambda := mu)
    have hmZ : extendedGaussianMean q mu * extendedGaussianPartition q mu =
        extendedGaussianFirstNumerator q mu := div_mul_cancel₀ _ hZpos.ne'
    unfold extendedGaussianRawVariance
    change (-1 - a) ^ 2 * extendedGaussianExceptionalAtom q mu +
        ((∑' d : ℕ, (d : ℝ) ^ 2 * extendedGaussianNaturalTerm q mu d -
            2 * a * ∑' d : ℕ, (d : ℝ) * extendedGaussianNaturalTerm q mu d) +
          a ^ 2 * ∑' d : ℕ, extendedGaussianNaturalTerm q mu d) =
      ((extendedGaussianSecondNumerator q mu / extendedGaussianPartition q mu -
          (extendedGaussianMean q mu) ^ 2) +
        (extendedGaussianMean q mu - a) ^ 2) * extendedGaussianPartition q mu
    rw [add_mul, sub_mul, div_mul_cancel₀ _ hZpos.ne']
    have e1 : extendedGaussianSecondNumerator q mu = extendedGaussianExceptionalAtom q mu +
        ∑' d : ℕ, (d : ℝ) ^ 2 * extendedGaussianNaturalTerm q mu d := rfl
    have e2 : extendedGaussianFirstNumerator q mu = -extendedGaussianExceptionalAtom q mu +
        ∑' d : ℕ, (d : ℝ) * extendedGaussianNaturalTerm q mu d := rfl
    have e3 : extendedGaussianPartition q mu = extendedGaussianExceptionalAtom q mu +
        ∑' d : ℕ, extendedGaussianNaturalTerm q mu d := rfl
    rw [e3] at hmZ; rw [e1, e3]; nlinarith only [hmZ, e2]
  have hmu_le5 : mu ≤ 5 * q / 2 := by dsimp [mu]; linarith [yTilt_le_nine_q_half hy_pos hy16]
  have hexp6 : Real.exp (-(6 * q)) = 1 / 64 := by
    rw [Real.exp_neg, show (6 : ℝ) * q = ((6 : ℕ) : ℝ) * Real.log 2 by unfold q; norm_num,
      Real.exp_nat_mul, Real.exp_log two_pos]; norm_num
  have hstep : ∀ d : ℕ, 8 ≤ d →
      (((d + 1 : ℕ) : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu (d + 1) ≤
        1 / 8 * (((d : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu d) := by
    intro d hd
    have hterm_eq : extendedGaussianNaturalTerm q mu (d + 1) =
        Real.exp (mu - q / 2 * (2 * (d : ℝ) + 1)) * extendedGaussianNaturalTerm q mu d := by
      unfold extendedGaussianNaturalTerm; rw [← Real.exp_add]; push_cast; congr 1; ring
    have hdR : (8 : ℝ) ≤ d := by exact_mod_cast hd
    have h64 : Real.exp (mu - q / 2 * (2 * (d : ℝ) + 1)) ≤ 1 / 64 := by
      rw [← hexp6]; exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hdR q_pos.le])
    have ha_hi : a ≤ 2 := by dsimp [a]; linarith [hc0.2]
    have hrat : (((d + 1 : ℕ) : ℝ) - a) ^ 2 * (1 / 64) ≤ 1 / 8 * ((d : ℝ) - a) ^ 2 := by
      push_cast; have h6 : 6 ≤ (d : ℝ) - a := by linarith
      nlinarith only [h6]
    rw [hterm_eq]
    calc (((d + 1 : ℕ) : ℝ) - a) ^ 2 *
            (Real.exp (mu - q / 2 * (2 * (d : ℝ) + 1)) * extendedGaussianNaturalTerm q mu d)
        ≤ (((d + 1 : ℕ) : ℝ) - a) ^ 2 * (1 / 64 * extendedGaussianNaturalTerm q mu d) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h64 (extendedGaussianNaturalTerm_pos q mu d).le)
            (sq_nonneg _)
      _ = ((((d + 1 : ℕ) : ℝ) - a) ^ 2 * (1 / 64)) * extendedGaussianNaturalTerm q mu d := by ring
      _ ≤ (1 / 8 * ((d : ℝ) - a) ^ 2) * extendedGaussianNaturalTerm q mu d :=
          mul_le_mul_of_nonneg_right hrat (extendedGaussianNaturalTerm_pos q mu d).le
      _ = 1 / 8 * (((d : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu d) := by ring
  have hgeom : ∀ n : ℕ,
      (((n + 8 : ℕ) : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu (n + 8) ≤
        (1 / 8 : ℝ) ^ n * (((8 : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu 8) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [show n + 1 + 8 = (n + 8) + 1 by omega]
      exact (hstep (n + 8) (by omega)).trans
        ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))
  have htail :
      ∑' n : ℕ, (((n + 8 : ℕ) : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu (n + 8) ≤
        8 / 7 * (((8 : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu 8) := by
    calc ∑' n : ℕ, (((n + 8 : ℕ) : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu (n + 8)
        ≤ ∑' n : ℕ, (1 / 8 : ℝ) ^ n * (((8 : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu 8) :=
          Summable.tsum_le_tsum hgeom ((summable_nat_add_iff 8).mpr hs_var)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
      _ = 8 / 7 * (((8 : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu 8) := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)]; ring
  obtain ⟨he, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8⟩ := shifted_weights_nine_v17 hy_pos
  have hnum_ub :
      S * (extendedGaussianRawVariance q mu * extendedGaussianPartition q mu) ≤
        nineCenteredVarUbY_v17 y c0 := by
    have hsq_nn : 0 ≤ S * ((extendedGaussianMean q mu - a) ^ 2 * extendedGaussianPartition q mu) :=
      mul_nonneg hSpos.le (mul_nonneg (sq_nonneg _) (extendedGaussianPartition_pos q_pos).le)
    have h1 : S * (extendedGaussianRawVariance q mu * extendedGaussianPartition q mu) ≤
        S * ((-1 - a) ^ 2 * extendedGaussianExceptionalAtom q mu +
          ∑' d : ℕ, ((d : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu d) := by
      rw [hquad]; linarith
    refine h1.trans ?_
    rw [← hs_var.sum_add_tsum_nat_add 8, mul_add, mul_add]
    have hfin8 :
        S * ((-1 - a) ^ 2 * extendedGaussianExceptionalAtom q mu) +
            S * ∑ d ∈ Finset.range 8, ((d : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu d =
          (1 - c0) ^ 2 * y + (2 - c0) ^ 2 * (y ^ 2 / 2) + (3 - c0) ^ 2 * (y ^ 3 / 8) +
            (4 - c0) ^ 2 * (y ^ 4 / 64) + (5 - c0) ^ 2 * (y ^ 5 / 1024) +
            (6 - c0) ^ 2 * (y ^ 6 / 32768) + (7 - c0) ^ 2 * (y ^ 7 / 2097152) +
            (8 - c0) ^ 2 * (y ^ 8 / 268435456) + (9 - c0) ^ 2 * (y ^ 9 / 68719476736) := by
      have hms : S * ∑ d ∈ Finset.range 8, ((d : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu d =
          ∑ d ∈ Finset.range 8, ((d : ℝ) - a) ^ 2 * (S * extendedGaussianNaturalTerm q mu d) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by ring
      rw [hms]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      dsimp [S, mu] at he hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 ⊢
      rw [show y ^ 2 / 2 * ((-1 - a) ^ 2 * extendedGaussianExceptionalAtom q (yTilt y - 2 * q)) =
        (-1 - a) ^ 2 * (y ^ 2 / 2 * extendedGaussianExceptionalAtom q (yTilt y - 2 * q)) by ring]
      rw [he, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
      push_cast; dsimp [a]; ring
    have hmul_t := mul_le_mul_of_nonneg_left htail hSpos.le
    have ht8_eq : S * (8 / 7 * (((8 : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu 8)) =
        8 / 7 * (10 - c0) ^ 2 * (y ^ 10 / 35184372088832) := by
      dsimp [S, mu] at hw8 ⊢
      rw [show y ^ 2 / 2 * (8 / 7 * ((8 - a) ^ 2 * extendedGaussianNaturalTerm q (yTilt y - 2 * q) 8)) =
        8 / 7 * (8 - a) ^ 2 * (y ^ 2 / 2 * extendedGaussianNaturalTerm q (yTilt y - 2 * q) 8) by ring, hw8]
      dsimp [a]; ring
    unfold nineCenteredVarUbY_v17
    linarith
  have hpoly_eq :
      nineCenteredVarUbY_v17 y c0 - (57 / 40 : ℝ) * ninePartY_v17 y =
        0 + ((1 - c0) ^ 2 - 57 / 40) * y + (((2 - c0) ^ 2 - 57 / 40) / 2) * y ^ 2 +
          (((3 - c0) ^ 2 - 57 / 40) / 8) * y ^ 3 + (((4 - c0) ^ 2 - 57 / 40) / 64) * y ^ 4 +
          (((5 - c0) ^ 2 - 57 / 40) / 1024) * y ^ 5 +
          (((6 - c0) ^ 2 - 57 / 40) / 32768) * y ^ 6 +
          (((7 - c0) ^ 2 - 57 / 40) / 2097152) * y ^ 7 +
          (((8 - c0) ^ 2 - 57 / 40) / 268435456) * y ^ 8 +
          (((9 - c0) ^ 2 - 57 / 40) / 68719476736) * y ^ 9 +
          ((8 / 7) * (10 - c0) ^ 2 / 35184372088832) * y ^ 10 := by
    unfold nineCenteredVarUbY_v17 ninePartY_v17 sevenPartY; ring
  have hZpos := extendedGaussianPartition_pos q_pos (lambda := mu)
  have hmul_lt : extendedGaussianRawVariance q mu * (S * extendedGaussianPartition q mu) <
      (57 / 40 : ℝ) * (S * extendedGaussianPartition q mu) := by
    have h1 : (57 / 40 : ℝ) * ninePartY_v17 y ≤ (57 / 40 : ℝ) * (S * extendedGaussianPartition q mu) :=
      mul_le_mul_of_nonneg_left hP_lo (by norm_num)
    linarith
  exact lt_of_mul_lt_mul_right hmul_lt (mul_pos hSpos hZpos).le

private theorem sge1Var_lt_57_div_40_on_band_v17 {l : ℝ}
    (hl : l ∈ Set.Icc (yTilt (19 / 4)) (yTilt (209 / 20))) :
    extendedGaussianRawVariance q (l - 2 * q) < 57 / 40 := by
  set y : ℝ := Real.exp (l - q / 2)
  have hy_pos : 0 < y := Real.exp_pos _
  have hl_eq : l = yTilt y := by dsimp [y]; unfold yTilt q; rw [Real.log_exp]; ring
  have hy_lo : 19 / 4 ≤ y := by
    have h1 : Real.log (19 / 4) ≤ l - q / 2 := by
      have := hl.1; unfold yTilt at this; unfold q; linarith
    calc (19 / 4 : ℝ) = Real.exp (Real.log (19 / 4)) := (Real.exp_log (by norm_num)).symm
      _ ≤ y := Real.exp_le_exp.mpr h1
  have hy_hi : y ≤ 209 / 20 := by
    have h1 : l - q / 2 ≤ Real.log (209 / 20) := by
      have := hl.2; unfold yTilt at this; unfold q; linarith
    calc y ≤ Real.exp (Real.log (209 / 20)) := Real.exp_le_exp.mpr h1
      _ = 209 / 20 := Real.exp_log (by norm_num)
  have hy16 : y ≤ 16 := by linarith
  rw [hl_eq]
  rcases le_total y (11/2) with h1 | h1
  · exact sge1Var_cell_v17 hy_pos hy16 (c0 := 73/25) ⟨by norm_num, by norm_num⟩ (poly10_neg_of_midpoint_v17 (-30875653676505753132165507/4132070672510939561984000) (-1122602528262777377659507/1291272085159668613120000) (1063426139709759517283149/322818021289917153280000) (6761128714849464383991/5044031582654955520000) (73610365404512181567/360287970189639680000) (340761620172391569/22517998136852480000) (3261067460684559/5629499534213120000) (14158520543639/1231453023109120000) (143597141917/1231453023109120000) (46228813/76965813944320000) (31329/19241453486080000) ⟨hy_lo, h1⟩ (by ring) (by norm_num))
  rcases le_total y (129/20) with h2 | h2
  · exact sge1Var_cell_v17 hy_pos hy16 (c0 := 78/25) ⟨by norm_num, by norm_num⟩ (poly10_neg_of_midpoint_v17 (-102656285952229281168489431296331/12610078956637388800000000000000) (-17136951413433636318717696687/31525197391593472000000000000) (1301667141428502137008233149/315251973915934720000000000) (7575267429684709542739031/4925812092436480000000000) (15486634866034750881623/70368744177664000000000) (68277925328516965169/4398046511104000000000) (25239879782665331/43980465111040000000) (4288993444563/384829069721600000) (43030604717/384829069721600000) (2762369/4810363371520000) (1849/1202590842880000) ⟨h1, h2⟩ (by ring) (by norm_num))
  rcases le_total y (153/20) with h3 | h3
  · exact sge1Var_cell_v17 hy_pos hy16 (c0 := 167/50) ⟨by norm_num, by norm_num⟩ (poly10_neg_of_midpoint_v17 (-6738755018322719108589968513871/788129934789836800000000000000) (89827767381130201580200497/788129934789836800000000000) (2135111379455653910943435409/394064967394918400000000000) (4498965373723309590508231/2462906046218240000000000) (17099381934190276861539/70368744177664000000000) (142318268399592693581/8796093022208000000000) (20167201321487599/35184372088832000000) (166689775030743/15393162788864000000) (659283858713/6157265115545600000) (84203093/153931627888640000) (110889/76965813944320000) ⟨h2, h3⟩ (by ring) (by norm_num))
  rcases le_total y (177/20) with h4 | h4
  · exact sge1Var_cell_v17 hy_pos hy16 (c0 := 89/25) ⟨by norm_num, by norm_num⟩ (poly10_neg_of_midpoint_v17 (-4771119231914777875221/576460752303423488000) (246008963054554250723/360287970189639680000) (1259747843435915466603/180143985094819840000) (12222235324281459529/5629499534213120000) (1518167930840630447/5629499534213120000) (11936616461170233/703687441776640000) (202419660507151/351843720888320000) (232105977481/21990232555520000) (4516441611/43980465111040000) (2864483/5497558138880000) (3703/2748779069440000) ⟨h3, h4⟩ (by ring) (by norm_num))
  rcases le_total y (193/20) with h5 | h5
  · exact sge1Var_cell_v17 hy_pos hy16 (c0 := 93/25) ⟨by norm_num, by norm_num⟩ (poly10_neg_of_midpoint_v17 (-146716309842518439212703/20176126330619822080000) (755879420825441684221/504403158265495552000) (87074510807689890713/10088063165309911040) (98888603363431205419/39406496739491840000) (1662836586663234271/5629499534213120000) (12499219126147317/703687441776640000) (40930581932523/70368744177664000) (1603188840731/153931627888640000) (30759264301/307863255777280000) (19373969/38482906972160000) (24649/19241453486080000) ⟨h4, h5⟩ (by ring) (by norm_num))
  · exact sge1Var_cell_v17 hy_pos hy16 (c0 := 96/25) ⟨by norm_num, by norm_num⟩ (poly10_neg_of_midpoint_v17 (-40944951592755629097607290633/7036874417766400000000000000) (2667678892082805900543467/1407374883553280000000000) (35192302129741275053572327/3518437208883200000000000) (61372729898508631890753/21990232555520000000000) (1391289716280564864499/4398046511104000000000) (10121070873819659741/549755813888000000000) (1291447026930063/2199023255552000000) (1418646950929/137438953472000000) (5383839119/54975581388800000) (674259/1374389534720000) (847/687194767360000) ⟨h5, hy_hi⟩ (by ring) (by norm_num))

-- 3. `Sge0` rational partition/mean bounds & `V_{S_{≥ 0}}(yTilt y) > 141 / 100` on `[5, 21 / 2]`:
private def sge0Part9Y_v17 (y : ℝ) : ℝ := 1 + ninePartY_v17 y
private def sge0Bound9Y_v17 (y : ℝ) : ℝ := 1 + sge1Bound9Y_v17 y
private def sge0MeanLb9Y_v17 (y : ℝ) : ℝ := nineFirstY_v17 y / sge0Bound9Y_v17 y
private def sge0MeanUb9Y_v17 (y : ℝ) : ℝ :=
  (nineFirstY_v17 y + 80 / 7 * (y ^ 10 / 35184372088832)) / sge0Part9Y_v17 y

private theorem sge0_bounds_at_yTilt_v17 {y : ℝ} (hy : 0 < y) (hy16 : y ≤ 16) :
    sge0Part9Y_v17 y ≤ partitionFn Sge0 (yTilt y) ∧
      partitionFn Sge0 (yTilt y) ≤ sge0Bound9Y_v17 y ∧
      sge0MeanLb9Y_v17 y ≤ 1 + extendedGaussianMean q (yTilt y - q) ∧
      1 + extendedGaussianMean q (yTilt y - q) ≤ sge0MeanUb9Y_v17 y := by
  obtain ⟨hP1_lo, hP1_hi, hM1_lo, _⟩ := sge1_bounds_at_yTilt_v17 hy hy16
  set mu : ℝ := yTilt y - 2 * q
  set S : ℝ := y ^ 2 / 2
  have hSpos : 0 < S := by dsimp [S]; positivity
  have hZ1_eq : S * extendedGaussianPartition q mu = partitionFn Sge1 (yTilt y) := by
    rw [partitionFn_Sge1_eq_shift_extendedGaussian]
    congr 1; dsimp [S]; unfold yTilt q
    rw [show 2 * (Real.log 2 / 2 + Real.log y) - 2 * Real.log 2 = 2 * Real.log y - Real.log 2 by ring,
      Real.exp_sub, show (2 : ℝ) * Real.log y = ((2 : ℕ) : ℝ) * Real.log y by norm_num,
      Real.exp_nat_mul, Real.exp_log hy, Real.exp_log two_pos]
  have hZ0_all : ∀ l : ℝ, partitionFn Sge0 l = 1 + partitionFn Sge1 l := fun l ↦ by
    have hs_all := summable_gaussWeight l
    have hpt : ∀ i : ℤ, Sge0.indicator (gaussWeight l) i =
        ({0} : Set ℤ).indicator (gaussWeight l) i + Sge1.indicator (gaussWeight l) i := by
      intro i
      by_cases hi0 : i = 0
      · subst hi0
        rw [Set.indicator_of_mem (show (0 : ℤ) ∈ Sge0 by simp [Sge0]),
          Set.indicator_of_mem (Set.mem_singleton 0),
          Set.indicator_of_notMem (show (0 : ℤ) ∉ Sge1 by simp [Sge1]), add_zero]
      · by_cases hi1 : i ∈ Sge1
        · rw [Set.indicator_of_mem (Sge1_subset_Sge0 hi1),
            Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hi0),
            Set.indicator_of_mem hi1, zero_add]
        · have hnin : i ∉ Sge0 := fun h ↦ hi1 (by simp only [Sge0, Sge1, Set.mem_setOf_eq] at h ⊢; omega)
          rw [Set.indicator_of_notMem hnin,
            Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hi0),
            Set.indicator_of_notMem hi1, add_zero]
    unfold partitionFn
    rw [tsum_subtype Sge0, tsum_subtype Sge1]
    simp_rw [hpt]; rw [((hs_all.indicator {0}).hasSum.add (hs_all.indicator Sge1).hasSum).tsum_eq]
    rw [(hasSum_single (0 : ℤ) fun b hb ↦
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hb) _).tsum_eq,
      Set.indicator_of_mem (Set.mem_singleton (0 : ℤ)) _]
    unfold gaussWeight; simp
  have hZ0_eq : partitionFn Sge0 (yTilt y) = 1 + partitionFn Sge1 (yTilt y) := hZ0_all (yTilt y)
  rw [hZ1_eq] at hP1_lo hP1_hi
  have hZ0_lo : sge0Part9Y_v17 y ≤ partitionFn Sge0 (yTilt y) := by
    rw [hZ0_eq]; unfold sge0Part9Y_v17; linarith
  have hZ0_hi : partitionFn Sge0 (yTilt y) ≤ sge0Bound9Y_v17 y := by
    rw [hZ0_eq]; unfold sge0Bound9Y_v17; linarith
  have hmean_rel :
      (1 + extendedGaussianMean q (yTilt y - q)) * partitionFn Sge0 (yTilt y) =
        (extendedGaussianMean q mu + 2) * partitionFn Sge1 (yTilt y) := by
    have hZ0_shift : ∀ l : ℝ,
        partitionFn Sge0 l = Real.exp (l - q / 2) * extendedGaussianPartition q (l - q) := fun l ↦ by
      rw [← shiftSupportOne_Splus, partitionFn_shiftSupportOne Splus l, partitionFn_Splus]; unfold q; rfl
    have hd_lhs : HasDerivAt (partitionFn Sge0)
        ((1 + extendedGaussianMean q (yTilt y - q)) * partitionFn Sge0 (yTilt y)) (yTilt y) := by
      have hd_e : HasDerivAt (fun l : ℝ ↦ Real.exp (l - q / 2)) (Real.exp (yTilt y - q / 2)) (yTilt y) :=
        (((hasDerivAt_id (yTilt y)).sub_const (q / 2)).exp).congr_deriv (mul_one _)
      have hd_p : HasDerivAt (fun l : ℝ ↦ extendedGaussianPartition q (l - q))
          (extendedGaussianFirstNumerator q (yTilt y - q)) (yTilt y) :=
        (show HasDerivAt ((extendedGaussianPartition q) ∘ (fun l : ℝ ↦ l - q)) _ (yTilt y) from
          HasDerivAt.comp (yTilt y) (hasDerivAt_extendedGaussianPartition q (yTilt y - q) q_pos)
            ((hasDerivAt_id (yTilt y)).sub_const q)).congr_deriv (mul_one _)
      refine ((hd_e.mul hd_p).congr_of_eventuallyEq (Eventually.of_forall hZ0_shift)).congr_deriv ?_
      rw [hZ0_shift (yTilt y)]; unfold extendedGaussianMean
      field_simp [extendedGaussianPartition_ne_zero (lambda := yTilt y - q) q_pos]
    have hd_rhs : HasDerivAt (fun l : ℝ ↦ 1 + partitionFn Sge1 l)
        ((extendedGaussianMean q mu + 2) * partitionFn Sge1 (yTilt y)) (yTilt y) := by
      have hd_e : HasDerivAt (fun l : ℝ ↦ Real.exp (2 * l - 2 * q))
          (2 * Real.exp (2 * yTilt y - 2 * q)) (yTilt y) :=
        ((((hasDerivAt_id (yTilt y)).const_mul (2 : ℝ)).sub_const (2 * q)).congr_deriv
          (by ring)).exp.congr_deriv (mul_comm _ _)
      have hd_p : HasDerivAt (fun l : ℝ ↦ extendedGaussianPartition q (l - 2 * q))
          (extendedGaussianFirstNumerator q mu) (yTilt y) :=
        (show HasDerivAt ((extendedGaussianPartition q) ∘ (fun l : ℝ ↦ l - 2 * q)) _ (yTilt y) from
          HasDerivAt.comp (yTilt y) (hasDerivAt_extendedGaussianPartition q mu q_pos)
            ((hasDerivAt_id (yTilt y)).sub_const (2 * q))).congr_deriv (mul_one _)
      have hd1 : HasDerivAt (partitionFn Sge1)
          ((extendedGaussianMean q mu + 2) * partitionFn Sge1 (yTilt y)) (yTilt y) := by
        refine ((hd_e.mul hd_p).congr_of_eventuallyEq
          (Eventually.of_forall partitionFn_Sge1_eq_shift_extendedGaussian)).congr_deriv ?_
        rw [partitionFn_Sge1_eq_shift_extendedGaussian (yTilt y)]; dsimp [mu]; unfold extendedGaussianMean
        field_simp [extendedGaussianPartition_ne_zero (lambda := yTilt y - 2 * q) q_pos]; ring
      exact ((hasDerivAt_const (yTilt y) (1 : ℝ)).add hd1).congr_deriv (zero_add _)
    rw [← funext hZ0_all] at hd_rhs
    exact hd_lhs.unique hd_rhs
  have hP9_pos : 0 < ninePartY_v17 y := by have := sevenPartY_pos hy; unfold ninePartY_v17; positivity
  have hZ1_pos : 0 < partitionFn Sge1 (yTilt y) := lt_of_lt_of_le hP9_pos hP1_lo
  have hZ0_pos : 0 < partitionFn Sge0 (yTilt y) := by rw [hZ0_eq]; linarith
  have hU0_pos : 0 < sge0Bound9Y_v17 y := lt_of_lt_of_le hZ0_pos hZ0_hi
  have hP0_pos : 0 < sge0Part9Y_v17 y := by unfold sge0Part9Y_v17; positivity
  have hM0_lb : sge0MeanLb9Y_v17 y ≤ 1 + extendedGaussianMean q (yTilt y - q) := by
    have hnum_ge : nineFirstY_v17 y ≤ (extendedGaussianMean q mu + 2) * partitionFn Sge1 (yTilt y) := by
      have h1 : nineMeanY_v17 y * ninePartY_v17 y = nineFirstY_v17 y := div_mul_cancel₀ _ hP9_pos.ne'
      have hnn : 0 ≤ nineMeanY_v17 y := by
        unfold nineMeanY_v17; exact div_nonneg (by have := sevenPartY_pos hy; unfold nineFirstY_v17 sevenFirstY; positivity) hP9_pos.le
      calc nineFirstY_v17 y = nineMeanY_v17 y * ninePartY_v17 y := h1.symm
        _ ≤ (extendedGaussianMean q mu + 2) * partitionFn Sge1 (yTilt y) :=
          mul_le_mul hM1_lo hP1_lo hP9_pos.le (hnn.trans hM1_lo)
    rw [← hmean_rel] at hnum_ge
    unfold sge0MeanLb9Y_v17
    rw [div_le_iff₀ hU0_pos]
    have hm_nn : 0 ≤ 1 + extendedGaussianMean q (yTilt y - q) :=
      nonneg_of_mul_nonneg_left
        ((by have := sevenPartY_pos hy; unfold nineFirstY_v17 sevenFirstY; positivity : (0 : ℝ) ≤ nineFirstY_v17 y).trans hnum_ge)
        hZ0_pos
    exact hnum_ge.trans (mul_le_mul_of_nonneg_left hZ0_hi hm_nn)
  refine ⟨hZ0_lo, hZ0_hi, hM0_lb, ?_⟩
  have hnum_le :
      (extendedGaussianMean q mu + 2) * partitionFn Sge1 (yTilt y) ≤
        nineFirstY_v17 y + 80 / 7 * (y ^ 10 / 35184372088832) := by
    rw [← hZ1_eq]
    have hZ_mu := extendedGaussianPartition_pos q_pos (lambda := mu)
    have hlhs : (extendedGaussianMean q mu + 2) * (S * extendedGaussianPartition q mu) =
        S * (extendedGaussianFirstNumerator q mu + 2 * extendedGaussianPartition q mu) := by
      unfold extendedGaussianMean; field_simp [hZ_mu.ne']
    rw [hlhs]
    have hs0 := summable_extendedGaussianNaturalTerm (lambda := mu) q_pos
    have hs1 := summable_extendedGaussianFirstMoment (lambda := mu) q_pos
    obtain ⟨hexc_w, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8⟩ := shifted_weights_nine_v17 hy
    unfold extendedGaussianFirstNumerator extendedGaussianPartition
    rw [← hs1.sum_add_tsum_nat_add 8, ← hs0.sum_add_tsum_nat_add 8]
    have hmu_le5 : mu ≤ 5 * q / 2 := by dsimp [mu]; linarith [yTilt_le_nine_q_half hy hy16]
    have hexp6 : Real.exp (-(6 * q)) = 1 / 64 := by
      rw [Real.exp_neg, show (6 : ℝ) * q = ((6 : ℕ) : ℝ) * Real.log 2 by unfold q; norm_num,
        Real.exp_nat_mul, Real.exp_log two_pos]; norm_num
    have hs_comb : Summable (fun n : ℕ ↦
        ((n + 8 + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8)) :=
      (((summable_nat_add_iff 8).mpr hs1).add
        (((summable_nat_add_iff 8).mpr hs0).mul_left 2)).congr fun n ↦ by push_cast; ring
    have hcomb_eq :
        ∑' n : ℕ, ((n + 8 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8) +
          2 * ∑' n : ℕ, extendedGaussianNaturalTerm q mu (n + 8) =
        ∑' n : ℕ, ((n + 8 + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8) := by
      rw [← tsum_mul_left, ← ((summable_nat_add_iff 8).mpr hs1).tsum_add
        (((summable_nat_add_iff 8).mpr hs0).mul_left 2)]
      exact tsum_congr fun n ↦ by push_cast; ring
    have hgeom : ∀ n : ℕ,
        ((n + 8 + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8) ≤
          (1 / 8 : ℝ) ^ n * (10 * extendedGaussianNaturalTerm q mu 8) := by
      intro n; induction n with
      | zero => norm_num
      | succ n ih =>
        rw [show n + 1 + 8 = (n + 8) + 1 by omega]
        set d := n + 8
        have hterm_eq : extendedGaussianNaturalTerm q mu (d + 1) =
            Real.exp (mu - q / 2 * (2 * (d : ℝ) + 1)) * extendedGaussianNaturalTerm q mu d := by
          unfold extendedGaussianNaturalTerm; rw [← Real.exp_add]; push_cast; congr 1; ring
        have hdR : (8 : ℝ) ≤ d := by exact_mod_cast (show 8 ≤ d by omega)
        have h64 : Real.exp (mu - q / 2 * (2 * (d : ℝ) + 1)) ≤ 1 / 64 := by
          rw [← hexp6]; exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hdR q_pos.le])
        have hrat : ((d + 1 + 2 : ℕ) : ℝ) * (1 / 64) ≤ 1 / 8 * ((d + 2 : ℕ) : ℝ) := by
          push_cast; linarith
        have hst : ((d + 1 + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (d + 1) ≤
            1 / 8 * (((d + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu d) := by
          rw [hterm_eq]
          calc ((d + 1 + 2 : ℕ) : ℝ) *
                  (Real.exp (mu - q / 2 * (2 * (d : ℝ) + 1)) * extendedGaussianNaturalTerm q mu d)
              ≤ ((d + 1 + 2 : ℕ) : ℝ) * (1 / 64 * extendedGaussianNaturalTerm q mu d) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right h64 (extendedGaussianNaturalTerm_pos q mu d).le)
                  (by positivity)
            _ = (((d + 1 + 2 : ℕ) : ℝ) * (1 / 64)) * extendedGaussianNaturalTerm q mu d := by ring
            _ ≤ (1 / 8 * ((d + 2 : ℕ) : ℝ)) * extendedGaussianNaturalTerm q mu d :=
                mul_le_mul_of_nonneg_right hrat (extendedGaussianNaturalTerm_pos q mu d).le
            _ = _ := by ring
        exact hst.trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))
    have htail10 :
        ∑' n : ℕ, ((n + 8 + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8) ≤
          80 / 7 * extendedGaussianNaturalTerm q mu 8 := by
      calc ∑' n : ℕ, ((n + 8 + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8)
          ≤ ∑' n : ℕ, (1 / 8 : ℝ) ^ n * (10 * extendedGaussianNaturalTerm q mu 8) :=
            Summable.tsum_le_tsum hgeom hs_comb
              ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
        _ = 80 / 7 * extendedGaussianNaturalTerm q mu 8 := by
            rw [tsum_mul_right, tsum_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)]; ring
    have hfin :
        S * (-extendedGaussianExceptionalAtom q mu +
            ∑ d ∈ Finset.range 8, (d : ℝ) * extendedGaussianNaturalTerm q mu d +
            2 * (extendedGaussianExceptionalAtom q mu +
              ∑ d ∈ Finset.range 8, extendedGaussianNaturalTerm q mu d)) =
          nineFirstY_v17 y := by
      have h1 : S * ∑ d ∈ Finset.range 8, (d : ℝ) * extendedGaussianNaturalTerm q mu d =
          ∑ d ∈ Finset.range 8, (d : ℝ) * (S * extendedGaussianNaturalTerm q mu d) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by ring
      have h2 : S * ∑ d ∈ Finset.range 8, extendedGaussianNaturalTerm q mu d =
          ∑ d ∈ Finset.range 8, S * extendedGaussianNaturalTerm q mu d := Finset.mul_sum _ _ _
      calc S * (-extendedGaussianExceptionalAtom q mu +
              ∑ d ∈ Finset.range 8, (d : ℝ) * extendedGaussianNaturalTerm q mu d +
              2 * (extendedGaussianExceptionalAtom q mu +
                ∑ d ∈ Finset.range 8, extendedGaussianNaturalTerm q mu d))
          = S * extendedGaussianExceptionalAtom q mu +
              S * ∑ d ∈ Finset.range 8, (d : ℝ) * extendedGaussianNaturalTerm q mu d +
              2 * (S * ∑ d ∈ Finset.range 8, extendedGaussianNaturalTerm q mu d) := by ring
        _ = S * extendedGaussianExceptionalAtom q mu +
              (∑ d ∈ Finset.range 8, (d : ℝ) * (S * extendedGaussianNaturalTerm q mu d)) +
              2 * (∑ d ∈ Finset.range 8, S * extendedGaussianNaturalTerm q mu d) := by rw [h1, h2]
        _ = nineFirstY_v17 y := by
              simp only [Finset.sum_range_succ, Finset.sum_range_zero]
              dsimp [S, mu] at hexc_w hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 ⊢
              rw [hexc_w, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
              push_cast; unfold nineFirstY_v17 sevenFirstY; ring
    have hsplit :
        S * (-extendedGaussianExceptionalAtom q mu +
            ((∑ d ∈ Finset.range 8, (d : ℝ) * extendedGaussianNaturalTerm q mu d) +
              ∑' n : ℕ, ((n + 8 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8)) +
            2 * (extendedGaussianExceptionalAtom q mu +
              ((∑ d ∈ Finset.range 8, extendedGaussianNaturalTerm q mu d) +
                ∑' n : ℕ, extendedGaussianNaturalTerm q mu (n + 8)))) =
          nineFirstY_v17 y + S * ∑' n : ℕ, ((n + 8 + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8) := by
      rw [← hcomb_eq]; linear_combination hfin
    rw [hsplit]
    have hm_tail := mul_le_mul_of_nonneg_left htail10 hSpos.le
    have h8w : S * (80 / 7 * extendedGaussianNaturalTerm q mu 8) =
        80 / 7 * (y ^ 10 / 35184372088832) := by
      dsimp [S, mu] at hw8 ⊢
      rw [show y ^ 2 / 2 * (80 / 7 * extendedGaussianNaturalTerm q (yTilt y - 2 * q) 8) =
        80 / 7 * (y ^ 2 / 2 * extendedGaussianNaturalTerm q (yTilt y - 2 * q) 8) by ring, hw8]
    linarith
  rw [← hmean_rel] at hnum_le
  unfold sge0MeanUb9Y_v17
  rw [le_div_iff₀ hP0_pos]
  have hm_nn : 0 ≤ 1 + extendedGaussianMean q (yTilt y - q) :=
    (show 0 ≤ sge0MeanLb9Y_v17 y by
      unfold sge0MeanLb9Y_v17
      exact div_nonneg (by have := sevenPartY_pos hy; unfold nineFirstY_v17 sevenFirstY; positivity)
        hU0_pos.le).trans hM0_lb
  exact (mul_le_mul_of_nonneg_left hZ0_lo hm_nn).trans hnum_le

private theorem sge0Var_cell_v17 {y lo hi c0 delta : ℝ} (hy_pos : 0 < y)
    (hlo_pos : 0 < lo) (hhi16 : hi ≤ 16) (hy_in : y ∈ Set.Icc lo hi)
    (hmlo : c0 - delta ≤ sge0MeanLb9Y_v17 lo) (hmhi : sge0MeanUb9Y_v17 hi ≤ c0 + delta)
    (hp : ((141 / 100 + delta ^ 2) - c0 ^ 2) +
      ((141 / 100 + delta ^ 2) - (1 - c0) ^ 2) * y +
      (((141 / 100 + delta ^ 2) - (2 - c0) ^ 2) / 2) * y ^ 2 +
      (((141 / 100 + delta ^ 2) - (3 - c0) ^ 2) / 8) * y ^ 3 +
      (((141 / 100 + delta ^ 2) - (4 - c0) ^ 2) / 64) * y ^ 4 +
      (((141 / 100 + delta ^ 2) - (5 - c0) ^ 2) / 1024) * y ^ 5 +
      (((141 / 100 + delta ^ 2) - (6 - c0) ^ 2) / 32768) * y ^ 6 +
      (((141 / 100 + delta ^ 2) - (7 - c0) ^ 2) / 2097152) * y ^ 7 +
      (((141 / 100 + delta ^ 2) - (8 - c0) ^ 2) / 268435456) * y ^ 8 +
      (((141 / 100 + delta ^ 2) - (9 - c0) ^ 2) / 68719476736) * y ^ 9 +
      ((141 / 100 + delta ^ 2) * (8 / 7) / 35184372088832) * y ^ 10 < 0) :
    (141 / 100 : ℝ) < extendedGaussianRawVariance q (yTilt y - q) := by
  have hy16 : y ≤ 16 := hy_in.2.trans hhi16
  obtain ⟨_, hZ0_hi, _, _⟩ := sge0_bounds_at_yTilt_v17 hy_pos hy16
  obtain ⟨_, _, hM_lo_a, _⟩ := sge0_bounds_at_yTilt_v17 hlo_pos (hy_in.1.trans hy16)
  obtain ⟨_, _, _, hM_hi_b⟩ := sge0_bounds_at_yTilt_v17 (lt_of_lt_of_le hy_pos hy_in.2) hhi16
  have hmean_mono_lo : 1 + extendedGaussianMean q (yTilt lo - q) ≤
      1 + extendedGaussianMean q (yTilt y - q) := by
    have hlt : yTilt lo - q ≤ yTilt y - q := by
      unfold yTilt; linarith [Real.log_le_log hlo_pos hy_in.1]
    linarith [(strictMono_extendedGaussianMean q q_pos).monotone hlt]
  have hmean_mono_hi : 1 + extendedGaussianMean q (yTilt y - q) ≤
      1 + extendedGaussianMean q (yTilt hi - q) := by
    have hlt : yTilt y - q ≤ yTilt hi - q := by
      unfold yTilt; linarith [Real.log_le_log hy_pos hy_in.2]
    linarith [(strictMono_extendedGaussianMean q q_pos).monotone hlt]
  set M0 : ℝ := 1 + extendedGaussianMean q (yTilt y - q)
  have hM0_diff : (M0 - c0) ^ 2 ≤ delta ^ 2 := by
    have h1 : c0 - delta ≤ M0 := hmlo.trans (hM_lo_a.trans hmean_mono_lo)
    have h2 : M0 ≤ c0 + delta := hmean_mono_hi.trans (hM_hi_b.trans hmhi)
    nlinarith
  set mu0 : ℝ := yTilt y - q
  have hS0 : Real.exp (yTilt y - q / 2) = y := by
    have hexp_arg : yTilt y - q / 2 = Real.log y := by unfold yTilt q; ring
    rw [hexp_arg, Real.exp_log hy_pos]
  have hZ0_eq : partitionFn Sge0 (yTilt y) = y * extendedGaussianPartition q mu0 := by
    rw [← shiftSupportOne_Splus, partitionFn_shiftSupportOne Splus (yTilt y), partitionFn_Splus]
    have h1 : Real.exp (yTilt y - Real.log 2 / 2) = y := by unfold q at hS0; exact hS0
    have h2 : yTilt y - Real.log 2 = mu0 := by dsimp [mu0]; unfold q; rfl
    rw [h1, h2]
  have hs0 := summable_extendedGaussianNaturalTerm (lambda := mu0) q_pos
  have hs1 := summable_extendedGaussianFirstMoment (lambda := mu0) q_pos
  have hs2 := summable_extendedGaussianSecondMoment (lambda := mu0) q_pos
  set a := c0 - 1
  have hs_var : Summable (fun d : ℕ ↦ ((d : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu0 d) :=
    ((hs2.sub (hs1.mul_left (2 * a))).add (hs0.mul_left (a ^ 2))).congr fun d ↦ by ring
  have hquad :
      (-1 - a) ^ 2 * extendedGaussianExceptionalAtom q mu0 +
          ∑' d : ℕ, ((d : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu0 d =
        (extendedGaussianRawVariance q mu0 + (extendedGaussianMean q mu0 - a) ^ 2) *
          extendedGaussianPartition q mu0 := by
    have hfun : (fun d : ℕ ↦ ((d : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu0 d) =
        fun d : ℕ ↦ ((d : ℝ) ^ 2 * extendedGaussianNaturalTerm q mu0 d -
          2 * a * ((d : ℝ) * extendedGaussianNaturalTerm q mu0 d)) +
          a ^ 2 * extendedGaussianNaturalTerm q mu0 d := by funext d; ring
    rw [hfun, ((hs2.sub (hs1.mul_left (2 * a))).tsum_add (hs0.mul_left (a ^ 2))),
      hs2.tsum_sub (hs1.mul_left (2 * a)), tsum_mul_left, tsum_mul_left]
    have hZp := extendedGaussianPartition_pos q_pos (lambda := mu0)
    have hmZ : extendedGaussianMean q mu0 * extendedGaussianPartition q mu0 =
        extendedGaussianFirstNumerator q mu0 := div_mul_cancel₀ _ hZp.ne'
    unfold extendedGaussianRawVariance
    change (-1 - a) ^ 2 * extendedGaussianExceptionalAtom q mu0 +
        ((∑' d : ℕ, (d : ℝ) ^ 2 * extendedGaussianNaturalTerm q mu0 d -
            2 * a * ∑' d : ℕ, (d : ℝ) * extendedGaussianNaturalTerm q mu0 d) +
          a ^ 2 * ∑' d : ℕ, extendedGaussianNaturalTerm q mu0 d) =
      ((extendedGaussianSecondNumerator q mu0 / extendedGaussianPartition q mu0 -
          (extendedGaussianMean q mu0) ^ 2) +
        (extendedGaussianMean q mu0 - a) ^ 2) * extendedGaussianPartition q mu0
    rw [add_mul, sub_mul, div_mul_cancel₀ _ hZp.ne']
    have e1 : extendedGaussianSecondNumerator q mu0 = extendedGaussianExceptionalAtom q mu0 +
        ∑' d : ℕ, (d : ℝ) ^ 2 * extendedGaussianNaturalTerm q mu0 d := rfl
    have e2 : extendedGaussianFirstNumerator q mu0 = -extendedGaussianExceptionalAtom q mu0 +
        ∑' d : ℕ, (d : ℝ) * extendedGaussianNaturalTerm q mu0 d := rfl
    have e3 : extendedGaussianPartition q mu0 = extendedGaussianExceptionalAtom q mu0 +
        ∑' d : ℕ, extendedGaussianNaturalTerm q mu0 d := rfl
    rw [e3] at hmZ; rw [e1, e3]; nlinarith only [hmZ, e2]
  have hfin9_le := hs_var.sum_le_tsum (Finset.range 9) fun d _ ↦
    mul_nonneg (sq_nonneg _) (extendedGaussianNaturalTerm_pos q mu0 d).le
  obtain ⟨-, w0, w1, w2, w3, w4, w5, w6, w7⟩ := weights_yTilt y hy_pos
  have w8 : gaussWeight (yTilt y) 8 = y ^ 8 / 268435456 := by
    rw [gaussWeight_yTilt y hy_pos 8 8 28 (by norm_num) (by norm_num)]; norm_num
  have w9 : gaussWeight (yTilt y) 9 = y ^ 9 / 68719476736 := by
    rw [gaussWeight_yTilt y hy_pos 9 9 36 (by norm_num) (by norm_num)]; norm_num
  have hexc0 : y * extendedGaussianExceptionalAtom q mu0 = 1 := by
    calc y * extendedGaussianExceptionalAtom q mu0
        = Real.exp (yTilt y - q / 2) * extendedGaussianExceptionalAtom q mu0 := by rw [hS0]
      _ = 1 := by
          unfold extendedGaussianExceptionalAtom; dsimp [mu0]
          rw [← Real.exp_add]; convert Real.exp_zero; ring
  have hnat0 : ∀ d : ℕ, y * extendedGaussianNaturalTerm q mu0 d =
      gaussWeight (yTilt y) ((d : ℤ) + 1) := fun d ↦ by
    calc y * extendedGaussianNaturalTerm q mu0 d
        = Real.exp (yTilt y - q / 2) * extendedGaussianNaturalTerm q mu0 d := by rw [hS0]
      _ = gaussWeight (yTilt y) ((d : ℤ) + 1) := by
          unfold extendedGaussianNaturalTerm gaussWeight; dsimp [mu0]; unfold q
          rw [← Real.exp_add]; push_cast; congr 1; ring
  have hsum10_le :
      c0 ^ 2 + (1 - c0) ^ 2 * y + (2 - c0) ^ 2 * (y ^ 2 / 2) + (3 - c0) ^ 2 * (y ^ 3 / 8) +
          (4 - c0) ^ 2 * (y ^ 4 / 64) + (5 - c0) ^ 2 * (y ^ 5 / 1024) +
          (6 - c0) ^ 2 * (y ^ 6 / 32768) + (7 - c0) ^ 2 * (y ^ 7 / 2097152) +
          (8 - c0) ^ 2 * (y ^ 8 / 268435456) + (9 - c0) ^ 2 * (y ^ 9 / 68719476736) ≤
        (extendedGaussianRawVariance q mu0 + (M0 - c0) ^ 2) * partitionFn Sge0 (yTilt y) := by
    rw [hZ0_eq, show (extendedGaussianRawVariance q mu0 + (M0 - c0) ^ 2) *
        (y * extendedGaussianPartition q mu0) =
      y * ((extendedGaussianRawVariance q mu0 + (extendedGaussianMean q mu0 - a) ^ 2) *
        extendedGaussianPartition q mu0) by dsimp [M0, a, mu0]; ring, ← hquad]
    have hm := mul_le_mul_of_nonneg_left (add_le_add (le_refl ((-1 - a) ^ 2 * extendedGaussianExceptionalAtom q mu0)) hfin9_le) hy_pos.le
    refine (le_of_eq ?_).trans hm
    rw [mul_add, Finset.mul_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    have r_e : y * ((-1 - a) ^ 2 * extendedGaussianExceptionalAtom q mu0) = c0 ^ 2 := by
      rw [show y * ((-1 - a) ^ 2 * extendedGaussianExceptionalAtom q mu0) =
        (-1 - a) ^ 2 * (y * extendedGaussianExceptionalAtom q mu0) by ring, hexc0]; dsimp [a]; ring
    have r_d : ∀ d : ℕ, y * (((d : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu0 d) =
        (((d : ℝ) + 1 - c0) ^ 2) * gaussWeight (yTilt y) ((d : ℤ) + 1) := fun d ↦ by
      rw [show y * (((d : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu0 d) =
        ((d : ℝ) - a) ^ 2 * (y * extendedGaussianNaturalTerm q mu0 d) by ring, hnat0 d]
      dsimp [a]; ring
    rw [r_e, r_d 0, r_d 1, r_d 2, r_d 3, r_d 4, r_d 5, r_d 6, r_d 7, r_d 8]
    push_cast; rw [w1, w2, w3, w4, w5, w6, w7, w8, w9]; ring
  have hpoly_eq :
      (141 / 100 + delta ^ 2) * sge0Bound9Y_v17 y -
          (c0 ^ 2 + (1 - c0) ^ 2 * y + (2 - c0) ^ 2 * (y ^ 2 / 2) + (3 - c0) ^ 2 * (y ^ 3 / 8) +
            (4 - c0) ^ 2 * (y ^ 4 / 64) + (5 - c0) ^ 2 * (y ^ 5 / 1024) +
            (6 - c0) ^ 2 * (y ^ 6 / 32768) + (7 - c0) ^ 2 * (y ^ 7 / 2097152) +
            (8 - c0) ^ 2 * (y ^ 8 / 268435456) + (9 - c0) ^ 2 * (y ^ 9 / 68719476736)) =
        ((141 / 100 + delta ^ 2) - c0 ^ 2) +
          ((141 / 100 + delta ^ 2) - (1 - c0) ^ 2) * y +
          (((141 / 100 + delta ^ 2) - (2 - c0) ^ 2) / 2) * y ^ 2 +
          (((141 / 100 + delta ^ 2) - (3 - c0) ^ 2) / 8) * y ^ 3 +
          (((141 / 100 + delta ^ 2) - (4 - c0) ^ 2) / 64) * y ^ 4 +
          (((141 / 100 + delta ^ 2) - (5 - c0) ^ 2) / 1024) * y ^ 5 +
          (((141 / 100 + delta ^ 2) - (6 - c0) ^ 2) / 32768) * y ^ 6 +
          (((141 / 100 + delta ^ 2) - (7 - c0) ^ 2) / 2097152) * y ^ 7 +
          (((141 / 100 + delta ^ 2) - (8 - c0) ^ 2) / 268435456) * y ^ 8 +
          (((141 / 100 + delta ^ 2) - (9 - c0) ^ 2) / 68719476736) * y ^ 9 +
          ((141 / 100 + delta ^ 2) * (8 / 7) / 35184372088832) * y ^ 10 := by
    unfold sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; ring
  rw [← hpoly_eq] at hp
  have hZ0_pos : 0 < partitionFn Sge0 (yTilt y) := by
    rw [hZ0_eq]; exact mul_pos hy_pos (extendedGaussianPartition_pos q_pos)
  have h1 : (141 / 100 + delta ^ 2) * partitionFn Sge0 (yTilt y) ≤
      (141 / 100 + delta ^ 2) * sge0Bound9Y_v17 y :=
    mul_le_mul_of_nonneg_left hZ0_hi (by positivity)
  have h2 : (extendedGaussianRawVariance q mu0 + (M0 - c0) ^ 2) * partitionFn Sge0 (yTilt y) ≤
      (extendedGaussianRawVariance q mu0 + delta ^ 2) * partitionFn Sge0 (yTilt y) :=
    mul_le_mul_of_nonneg_right (by linarith) hZ0_pos.le
  have hmul_lt : (141 / 100 + delta ^ 2) * partitionFn Sge0 (yTilt y) <
      (extendedGaussianRawVariance q mu0 + delta ^ 2) * partitionFn Sge0 (yTilt y) := by linarith
  have hlt_add := lt_of_mul_lt_mul_right hmul_lt hZ0_pos.le
  linarith

private theorem sge0Var_gt_141_div_100_part1_v17 {y : ℝ} (hy_pos : 0 < y)
    (hy_lo : 5 ≤ y) (hy_hi : y ≤ 15 / 2) :
    (141 / 100 : ℝ) < extendedGaussianRawVariance q (yTilt y - q) := by
  rcases le_total y (41/8) with h1 | h1
  · exact sge0Var_cell_v17 hy_pos (lo := 5) (hi := 41/8) (c0 := 57/20) (delta := 39/2000)
      (by norm_num) (by norm_num) ⟨hy_lo, h1⟩
      (by unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (by unfold sge0MeanUb9Y_v17 nineFirstY_v17 sevenFirstY sge0Part9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (poly10_neg_of_midpoint_v17 (-21737325729192964042125721960623/135399691796838467567091712000000) (-3882257087063313938686433346299/4231240368651202111471616000000) (-424358323560561518034572601031/105781009216280052786790400000) (-6066842617762873972339466577/4132070672510939561984000000) (-6394509313574854005910477/29514790517935282585600000) (-14581075102295212578827/922337203685477580800000) (-69159380280319303341/115292150460684697600000) (-745050207660555793/63050394783186944000000) (-741719323766951/6305039478318694400000) (-519719332731/985162418487296000000) (5641521/123145302310912000000) ⟨hy_lo, h1⟩ (by ring) (by norm_num))
  rcases le_total y (21/4) with h2 | h2
  · exact sge0Var_cell_v17 hy_pos (lo := 41/8) (hi := 21/4) (c0 := 72/25) (delta := 49/2500)
      (by norm_num) (by norm_num) ⟨h1, h2⟩
      (by unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (by unfold sge0MeanUb9Y_v17 nineFirstY_v17 sevenFirstY sge0Part9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (poly10_neg_of_midpoint_v17 (-60308706740330514988250491382819/211562018432560105573580800000000) (-1450082864916093515341693237489/1322262615203500659834880000000) (-689936169824427289257723354243/165282826900437582479360000000) (-9704036327915198971658549191/6456360425798343065600000000) (-50592843858865607896302141/230584300921369395200000000) (-114445683188895830176233/7205759403792793600000000) (-21591666391928500349/36028797018963968000000) (-1158900738745631319/98516241848729600000000) (-5755058702963271/49258120924364800000000) (-803727770901/1539316278886400000000) (8814901/192414534860800000000) ⟨h1, h2⟩ (by ring) (by norm_num))
  rcases le_total y (11/2) with h3 | h3
  · exact sge0Var_cell_v17 hy_pos (lo := 21/4) (hi := 11/2) (c0 := 293/100) (delta := 89/2500)
      (by norm_num) (by norm_num) ⟨h2, h3⟩
      (by unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (by unfold sge0MeanUb9Y_v17 nineFirstY_v17 sevenFirstY sge0Part9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (poly10_neg_of_midpoint_v17 (-89455157036299410723617937987/206603533625546978099200000000) (-15062325739514923189301632877/12912720851596686131200000000) (-2798560028700479472753886259/645636042579834306560000000) (-77671774441463837548108159/50440315826549555200000000) (-160032226224721237584793/720575940379279360000000) (-716898159630149875501/45035996273704960000000) (-6714364211835133793/11258999068426240000000) (-143498527633146671/12314530231091200000000) (-284181685517371/2462906046218240000000) (-394960295053/769658139443200000000) (8820421/192414534860800000000) ⟨h2, h3⟩ (by ring) (by norm_num))
  rcases le_total y (6) with h4 | h4
  · exact sge0Var_cell_v17 hy_pos (lo := 11/2) (hi := 6) (c0 := 303/100) (delta := 129/2000)
      (by norm_num) (by norm_num) ⟨h3, h4⟩
      (by unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (by unfold sge0MeanUb9Y_v17 nineFirstY_v17 sevenFirstY sge0Part9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (poly10_neg_of_midpoint_v17 (-85530382258925711547127407/129127208515966861312000000) (-17774061396568942806054029/16140901064495857664000000) (-37039262563402988326039379/8070450532247928832000000) (-404260787615332760969527/252201579132747776000000) (-8160986386411865154913/36028797018963968000000) (-71828223174251185937/4503599627370496000000) (-1327751689900573009/2251799813685248000000) (-11253831397944663/985162418487296000000) (-221575573600963/1970324836974592000000) (-122018121549/246290604621824000000) (5656641/123145302310912000000) ⟨h3, h4⟩ (by ring) (by norm_num))
  rcases le_total y (13/2) with h5 | h5
  · exact sge0Var_cell_v17 hy_pos (lo := 6) (hi := 13/2) (c0 := 63/20) (delta := 607/10000)
      (by norm_num) (by norm_num) ⟨h4, h5⟩
      (by unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (by unfold sge0MeanUb9Y_v17 nineFirstY_v17 sevenFirstY sge0Part9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (poly10_neg_of_midpoint_v17 (-4327921615865056057999373903/3228180212899171532800000000) (-532139605673566819878378691/403522526612396441600000000) (-1021401011179083427109624979/201761263306198220800000000) (-10781257416338078035976793/6305039478318694400000000) (-211193968489164159388353/900719925474099200000000) (-1812925850578438418751/112589990684262400000000) (-32894630308452336209/56294995342131200000000) (-275400958996034937/24629060462182400000000) (-5375860786872483/49258120924364800000000) (-2921998813571/6157265115545600000000) (141368449/3078632557772800000000) ⟨h4, h5⟩ (by ring) (by norm_num))
  rcases le_total y (7) with h6 | h6
  · exact sge0Var_cell_v17 hy_pos (lo := 13/2) (hi := 7) (c0 := 163/50) (delta := 141/2500)
      (by norm_num) (by norm_num) ⟨h5, h6⟩
      (by unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (by unfold sge0MeanUb9Y_v17 nineFirstY_v17 sevenFirstY sge0Part9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (poly10_neg_of_midpoint_v17 (-440474301977921415558708139/201761263306198220800000000) (-8236986231189546587872561/5044031582654955520000000) (-14140297837673271069489723/2522015791327477760000000) (-721061006094889796710519/394064967394918400000000) (-13710283742228738070101/56294995342131200000000) (-114818959442934043977/7036874417766400000000) (-3271821971944237/5629499534213120000) (-16905341977093351/1539316278886400000000) (-327003249686511/3078632557772800000000) (-175400375189/384829069721600000000) (8832381/192414534860800000000) ⟨h5, h6⟩ (by ring) (by norm_num))
  · exact sge0Var_cell_v17 hy_pos (lo := 7) (hi := 15/2) (c0 := 84/25) (delta := 503/10000)
      (by norm_num) (by norm_num) ⟨h6, hy_hi⟩
      (by unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (by unfold sge0MeanUb9Y_v17 nineFirstY_v17 sevenFirstY sge0Part9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (poly10_neg_of_midpoint_v17 (-10467606526837043779155182087/3228180212899171532800000000) (-871545275593697028460743359/403522526612396441600000000) (-252798800573286889301819463/40352252661239644160000000) (-12411406685312206107582037/6305039478318694400000000) (-45781651760551301114373/180143985094819840000000) (-373969465354968498207/22517998136852480000000) (-1307097485245075961/2251799813685248000000) (-266631691853090373/24629060462182400000000) (-1021572027637983/9851624184872960000000) (-2703095777631/6157265115545600000000) (141253009/3078632557772800000000) ⟨h6, hy_hi⟩ (by ring) (by norm_num))

private theorem sge0Var_gt_141_div_100_part2_v17 {y : ℝ} (hy_pos : 0 < y)
    (hy_lo : 15 / 2 ≤ y) (hy_hi : y ≤ 21 / 2) :
    (141 / 100 : ℝ) < extendedGaussianRawVariance q (yTilt y - q) := by
  rcases le_total y (8) with h1 | h1
  · exact sge0Var_cell_v17 hy_pos (lo := 15/2) (hi := 8) (c0 := 173/50) (delta := 513/10000)
      (by norm_num) (by norm_num) ⟨hy_lo, h1⟩
      (by unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (by unfold sge0MeanUb9Y_v17 nineFirstY_v17 sevenFirstY sge0Part9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (poly10_neg_of_midpoint_v17 (-14235086982542943673808421631/3228180212899171532800000000) (-184483753421843823520673441/80704505322479288320000000) (-54956859195886393015757707/8070450532247928832000000) (-13178348762641056366321711/6305039478318694400000000) (-237119302324401151468401/900719925474099200000000) (-1895141333932117984809/112589990684262400000000) (-6511231727208626109/11258999068426240000000) (-262422163127073199/24629060462182400000000) (-4980771841117651/49258120924364800000000) (-2601499769381/6157265115545600000000) (141263169/3078632557772800000000) ⟨hy_lo, h1⟩ (by ring) (by norm_num))
  rcases le_total y (17/2) with h2 | h2
  · exact sge0Var_cell_v17 hy_pos (lo := 8) (hi := 17/2) (c0 := 177/50) (delta := 243/5000)
      (by norm_num) (by norm_num) ⟨h1, h2⟩
      (by unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (by unfold sge0MeanUb9Y_v17 nineFirstY_v17 sevenFirstY sge0Part9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (poly10_neg_of_midpoint_v17 (-4751676684175415397592166343/807045053224792883200000000) (-359744546465498693780377091/100880631653099110400000000) (-394428707842010177877729851/50440315826549555200000000) (-3599266810839133351637193/1576259869579673600000000) (-62604096667166422473257/225179981368524800000000) (-487306606119772872223/28147497671065600000000) (-8204888922002127081/14073748835532800000000) (-65193239852527177/6157265115545600000000) (-1223877322651387/12314530231091200000000) (-630316939011/1539316278886400000000) (35309049/769658139443200000000) ⟨h1, h2⟩ (by ring) (by norm_num))
  rcases le_total y (9) with h3 | h3
  · exact sge0Var_cell_v17 hy_pos (lo := 17/2) (hi := 9) (c0 := 363/100) (delta := 83/2000)
      (by norm_num) (by norm_num) ⟨h2, h3⟩
      (by unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (by unfold sge0MeanUb9Y_v17 nineFirstY_v17 sevenFirstY sge0Part9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (poly10_neg_of_midpoint_v17 (-143146662616317456268530329/18446744073709551616000000) (-8729920371116920667376863/2305843009213693952000000) (-9755634757041790833468477/1152921504606846976000000) (-87204794167662098134069/36028797018963968000000) (-10381231951216337192433/36028797018963968000000) (-79182757110944839581/4503599627370496000000) (-1311516984240247529/2251799813685248000000) (-1470749269570341/140737488355328000000) (-27346049028549/281474976710656000000) (-13900518783/35184372088832000000) (5646889/123145302310912000000) ⟨h2, h3⟩ (by ring) (by norm_num))
  rcases le_total y (19/2) with h4 | h4
  · exact sge0Var_cell_v17 hy_pos (lo := 9) (hi := 19/2) (c0 := 371/100) (delta := 393/10000)
      (by norm_num) (by norm_num) ⟨h3, h4⟩
      (by unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (by unfold sge0MeanUb9Y_v17 nineFirstY_v17 sevenFirstY sge0Part9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (poly10_neg_of_midpoint_v17 (-31869786294036042526009647031/3228180212899171532800000000) (-362801121219247285012551979/80704505322479288320000000) (-75296817560496053316508827/8070450532247928832000000) (-16342358974396017924903181/6305039478318694400000000) (-270971665798762801357129/900719925474099200000000) (-2022570722006160431283/112589990684262400000000) (-6585028861338401917/11258999068426240000000) (-255140824899400669/24629060462182400000000) (-4695131758780299/49258120924364800000000) (-2354787400631/6157265115545600000000) (141154449/3078632557772800000000) ⟨h3, h4⟩ (by ring) (by norm_num))
  rcases le_total y (10) with h5 | h5
  · exact sge0Var_cell_v17 hy_pos (lo := 19/2) (hi := 10) (c0 := 379/100) (delta := 83/2000)
      (by norm_num) (by norm_num) ⟨h4, h5⟩
      (by unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (by unfold sge0MeanUb9Y_v17 nineFirstY_v17 sevenFirstY sge0Part9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (poly10_neg_of_midpoint_v17 (-1579533389813301256226525607/129127208515966861312000000) (-76240627746309608828048389/16140901064495857664000000) (-16280755409828258379443919/1614090106449585766400000) (-693325288708753637801727/252201579132747776000000) (-2250875648056588022933/7205759403792793600000) (-16478301046112177877/900719925474099200000) (-263992044673053669/450359962737049600000) (-10104344539029983/985162418487296000000) (-36817742469279/394064967394918400000) (-91123698501/246290604621824000000) (5646889/123145302310912000000) ⟨h4, h5⟩ (by ring) (by norm_num))
  · exact sge0Var_cell_v17 hy_pos (lo := 10) (hi := 21/2) (c0 := 193/50) (delta := 47/1250)
      (by norm_num) (by norm_num) ⟨h5, hy_hi⟩
      (by unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (by unfold sge0MeanUb9Y_v17 nineFirstY_v17 sevenFirstY sge0Part9Y_v17 ninePartY_v17 sevenPartY; norm_num)
      (poly10_neg_of_midpoint_v17 (-383952603514347195751486533/25220157913274777600000000) (-3718077962980456365559933/630503947831869440000000) (-3529199791409568773659549/315251973915934720000000) (-145557468673529861723683/49258120924364800000000) (-2303248772503512048043/7036874417766400000000) (-16504252016470410437/879609302220800000000) (-51976126581841663/87960930222080000000) (-1963293747387587/192414534860800000000) (-35383745560033/384829069721600000000) (-17279683633/48103633715200000000) (1102667/24051816857600000000) ⟨h5, hy_hi⟩ (by ring) (by norm_num))

private theorem sge0Var_gt_141_div_100_on_band_v17 {l : ℝ}
    (hl : l ∈ Set.Icc (yTilt 5) (yTilt (21 / 2))) :
    (141 / 100 : ℝ) < extendedGaussianRawVariance q (l - q) := by
  set y : ℝ := Real.exp (l - q / 2)
  have hy_pos : 0 < y := Real.exp_pos _
  have hl_eq : l = yTilt y := by dsimp [y]; unfold yTilt q; rw [Real.log_exp]; ring
  have hy_lo : 5 ≤ y := by
    have h1 : Real.log 5 ≤ l - q / 2 := by have := hl.1; unfold yTilt at this; unfold q; linarith
    calc (5 : ℝ) = Real.exp (Real.log 5) := (Real.exp_log (by norm_num)).symm
      _ ≤ y := Real.exp_le_exp.mpr h1
  have hy_hi : y ≤ 21 / 2 := by
    have h1 : l - q / 2 ≤ Real.log (21 / 2) := by have := hl.2; unfold yTilt at this; unfold q; linarith
    calc y ≤ Real.exp (Real.log (21 / 2)) := Real.exp_le_exp.mpr h1
      _ = 21 / 2 := Real.exp_log (by norm_num)
  rw [hl_eq]
  rcases le_total y (15 / 2) with hmid | hmid
  · exact sge0Var_gt_141_div_100_part1_v17 hy_pos hy_lo hmid
  · exact sge0Var_gt_141_div_100_part2_v17 hy_pos hmid hy_hi

/-!
## 3. Pillar 2 — Smooth Strict Monotonicity, Strict Concavity, and `[0.08063, 0.08589]` Certificates for `A₇`
-/



private theorem dualValue_Sge0_eq_at_tilt_v17 {T : ℝ} (hT : 0 < T) :
    let lam0 : ℝ := sge1Tilt (T + 1) - Real.log 2
    1 + extendedGaussianMean q (lam0 - q) = T ∧
      (∀ l : ℝ, 1 + extendedGaussianMean q (l - q) = T → l = lam0) ∧
      dualValue Sge0 T = Real.log (partitionFn Sge0 lam0) - lam0 * T ∧
      ∀ l : ℝ, Real.log (partitionFn Sge0 lam0) - lam0 * T ≤
        Real.log (partitionFn Sge0 l) - l * T := by
  intro lam0
  have hT1 : 1 < T + 1 := by linarith
  have hlam_eq : lam0 - q = extendedGaussianTilt q (T - 1) := by
    dsimp [lam0]; unfold sge1Tilt q; ring_nf
  have hmean : 1 + extendedGaussianMean q (lam0 - q) = T := by
    rw [hlam_eq, extendedGaussianMean_extendedGaussianTilt q_pos (by linarith : -1 < T - 1)]; ring
  have huniq : ∀ l : ℝ, 1 + extendedGaussianMean q (l - q) = T → l = lam0 := by
    intro l hl
    have heq : extendedGaussianMean q (l - q) = extendedGaussianMean q (lam0 - q) := by linarith
    have hinj := (strictMono_extendedGaussianMean q q_pos).injective heq
    linarith
  have hZ_rel : ∀ l : ℝ,
      Real.log (partitionFn Sge0 l) - l * T =
        (Real.log (partitionFn Sge1 (l + Real.log 2)) - (l + Real.log 2) * (T + 1)) +
          Real.log 2 * (T + 1 / 2) := by
    intro l
    have hpos0 : 0 < partitionFn Sge0 l := by
      rw [partitionFn_Sge0_eq_tsum_natTerm]
      exact lt_of_lt_of_le zero_lt_one (one_le_tsum_extendedGaussianNaturalTerm q_pos)
    have hsh := partitionFn_shiftSupportOne Sge0 (l + Real.log 2)
    rw [shiftSupportOne_Sge0, add_sub_cancel_right] at hsh
    rw [hsh, Real.log_mul (Real.exp_pos _).ne' hpos0.ne', Real.log_exp]; ring
  have hdual1_min : ∀ l' : ℝ,
      Real.log (partitionFn Sge1 (sge1Tilt (T + 1))) - sge1Tilt (T + 1) * (T + 1) ≤
        Real.log (partitionFn Sge1 l') - l' * (T + 1) := by
    intro l'
    have hrew : ∀ x : ℝ,
        Real.log (partitionFn Sge1 x) - x * (T + 1) =
          (Real.log (extendedGaussianPartition q (x - 2 * q)) - (x - 2 * q) * (T - 1)) -
            2 * q * T := fun x ↦ by
      rw [partitionFn_Sge1_eq_shift_extendedGaussian x,
        Real.log_mul (Real.exp_pos _).ne' (extendedGaussianPartition_ne_zero q_pos),
        Real.log_exp]; ring
    rw [hrew (sge1Tilt (T + 1)), hrew l',
      show sge1Tilt (T + 1) - 2 * q = extendedGaussianTilt q (T - 1) by unfold sge1Tilt; ring_nf]
    set μ₀ := extendedGaussianTilt q (T - 1)
    set μ' := l' - 2 * q
    have hm0 := extendedGaussianMean_extendedGaussianTilt q_pos (by linarith : -1 < T - 1)
    let φ : ℝ → ℝ := fun x ↦ Real.log (extendedGaussianPartition q x) - x * (T - 1)
    have hd : ∀ x : ℝ, HasDerivAt φ (extendedGaussianMean q x - (T - 1)) x := fun x ↦
      (((hasDerivAt_extendedGaussianPartition q x q_pos).log
        (extendedGaussianPartition_ne_zero q_pos)).sub
        ((hasDerivAt_id x).mul_const (T - 1))).congr_deriv (by unfold extendedGaussianMean; ring)
    have hmin : φ μ₀ ≤ φ μ' := by
      rcases le_total μ₀ μ' with hle | hge
      · exact monotoneOn_of_deriv_nonneg (convex_Icc μ₀ μ')
          (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by rw [interior_Icc] at hx; rw [(hd x).deriv, ← hm0]; linarith [strictMono_extendedGaussianMean q q_pos hx.1])
          (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
      · exact antitoneOn_of_deriv_nonpos (convex_Icc μ' μ₀)
          (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by rw [interior_Icc] at hx; rw [(hd x).deriv, ← hm0]; linarith [strictMono_extendedGaussianMean q q_pos hx.2])
          (left_mem_Icc.mpr hge) (right_mem_Icc.mpr hge) hge
    dsimp [φ, μ₀, μ'] at hmin; linarith
  have hmin0 : ∀ l : ℝ,
      Real.log (partitionFn Sge0 lam0) - lam0 * T ≤ Real.log (partitionFn Sge0 l) - l * T := by
    intro l
    rw [hZ_rel lam0, hZ_rel l, show lam0 + Real.log 2 = sge1Tilt (T + 1) by dsimp [lam0]; ring]
    linarith [hdual1_min (l + Real.log 2)]
  have hdual0 : dualValue Sge0 T = Real.log (partitionFn Sge0 lam0) - lam0 * T := by
    apply le_antisymm
    · exact ciInf_le ⟨_, by rintro _ ⟨l, rfl⟩; exact hmin0 l⟩ lam0
    · exact le_ciInf hmin0
  exact ⟨hmean, huniq, hdual0, hmin0⟩

private theorem phaseGain7_twoSided_of_yTilt_brackets_v17
    {ya7 yb7 za0 zb0 T : ℝ}
    (hya7 : 0 < ya7) (hyb7 : 0 < yb7) (_ : ya7 ≤ yb7)
    (hza0 : 0 < za0) (hzb0 : 0 < zb0) (hzb0_16 : zb0 ≤ 16) (hza0_le : za0 ≤ zb0)
    (hT_7lo : sevenMeanY ya7 ≤ T) (hT_7hi : T ≤ sevenMeanY yb7)
    (hT_0lo : sge0MeanUb9Y_v17 za0 ≤ T) (hT_0hi : T ≤ sge0MeanLb9Y_v17 zb0)
    (hT_25 : T ∈ Set.Ioo (2 : ℝ) 5) :
    Real.log (2 * sevenPartY ya7 / sge0Bound9Y_v17 za0) +
        T * Real.log (za0 / yb7) + sevenMeanY ya7 * Real.log (yb7 / ya7) ≤
      Real.log 2 - dualValue Sge0 T + dualValue S07 T ∧
    Real.log 2 - dualValue Sge0 T + dualValue S07 T ≤
      Real.log (2 * sevenPartY ya7 / sge0Part9Y_v17 za0) +
        T * Real.log (zb0 / ya7) - sge0MeanLb9Y_v17 za0 * Real.log (zb0 / za0) := by
  have hT_17 : T ∈ Set.Ioo (1 : ℝ) 7 := ⟨by linarith [hT_25.1], by linarith [hT_25.2]⟩
  obtain ⟨hspec7, _, _, _, hdual7_eq, _, _⟩ := s07Tilt_spec_and_smooth_v17
  obtain ⟨hZ7_pos, _, _, _, _, _, _, hsm7, _⟩ := s07_smooth_pos_and_strictMono_v17
  obtain ⟨hmean0, _, hdual0_eq, hmin0⟩ := dualValue_Sge0_eq_at_tilt_v17 (by linarith [hT_25.1] : 0 < T)
  -- `s07MeanL_v17 (yTilt y) = sevenMeanY y`:
  have hm7_y : ∀ {y : ℝ}, 0 < y → s07MeanL_v17 (yTilt y) = sevenMeanY y := fun {y} hy ↦ by
    obtain ⟨-, -, w1, w2, w3, w4, w5, w6, w7⟩ := weights_yTilt y hy
    unfold s07MeanL_v17 sevenMeanY
    have hp : s07PartL_v17 (yTilt y) = sevenPartY y := sum_F07_yTilt y hy
    have hf : s07FirstL_v17 (yTilt y) = sevenFirstY y := by
      unfold s07FirstL_v17 sevenFirstY; rw [sum_F07, w1, w2, w3, w4, w5, w6, w7]; push_cast; ring
    rw [hp, hf]
  -- Bounds on `dualValue S07 T`:
  set lam7 := s07Tilt_v17 T
  have hlam7_hi : lam7 ≤ yTilt yb7 := by
    apply hsm7.le_iff_le.mp; rw [hspec7 hT_17, hm7_y hyb7]; exact hT_7hi
  have hF7_ub : dualValue S07 T ≤ Real.log (sevenPartY ya7) - yTilt ya7 * T := by
    have h1 : dualValue S07 T ≤ Real.log (partitionFn S07 (yTilt ya7)) - yTilt ya7 * T := by
      have hm4 := mean_condition (ProfileEntropyS4.mean_tilt_eq fourGaussianScore hT_25)
      exact dualValue_le_at S4_subset_S07 hm4 (yTilt ya7)
    rwa [partitionFn_S07, sum_F07_yTilt ya7 hya7] at h1
  have hF7_lb : Real.log (sevenPartY ya7) - yTilt yb7 * T +
      (yTilt yb7 - yTilt ya7) * sevenMeanY ya7 ≤ dualValue S07 T := by
    rw [hdual7_eq hT_17]
    have htan := seven_dual_lower ya7 hya7 lam7
    have hT_ge : 0 ≤ T - sevenMeanY ya7 := sub_nonneg.mpr hT_7lo
    have hmul : (lam7 - yTilt yb7) * (T - sevenMeanY ya7) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlam7_hi) hT_ge
    linarith
  -- Bounds on `dualValue Sge0 T`:
  have hza0_16 : za0 ≤ 16 := hza0_le.trans hzb0_16
  obtain ⟨hP0_za, hU0_za, hM0_za_lo, hM0_za_hi⟩ := sge0_bounds_at_yTilt_v17 hza0 hza0_16
  obtain ⟨_, _, hM0_zb_lo, _⟩ := sge0_bounds_at_yTilt_v17 hzb0 hzb0_16
  set lam0 := sge1Tilt (T + 1) - Real.log 2
  have hlam0_hi : lam0 ≤ yTilt zb0 := by
    by_contra hgt
    have hlt : yTilt zb0 - q < lam0 - q := by linarith [not_le.mp hgt]
    linarith [strictMono_extendedGaussianMean q q_pos hlt, hmean0, hT_0hi, hM0_zb_lo]
  have hP0_za_pos : 0 < sge0Part9Y_v17 za0 := by
    have := sevenPartY_pos hza0; unfold sge0Part9Y_v17 ninePartY_v17; positivity
  have hZ0_za_pos : 0 < partitionFn Sge0 (yTilt za0) := lt_of_lt_of_le hP0_za_pos hP0_za
  have hU0_za_pos : 0 < sge0Bound9Y_v17 za0 := lt_of_lt_of_le hZ0_za_pos hU0_za
  have hF0_ub : dualValue Sge0 T ≤ Real.log (sge0Bound9Y_v17 za0) - yTilt za0 * T := by
    rw [hdual0_eq]
    have h1 := hmin0 (yTilt za0)
    have h2 := Real.log_le_log hZ0_za_pos hU0_za
    linarith
  -- Tangent lower bound on `dualValue Sge0 T` at `yTilt za0`:
  set ua0 : ℝ := 1 + extendedGaussianMean q (yTilt za0 - q)
  have hua0_pos : 0 < ua0 := by
    have h0 : 0 < sge0MeanLb9Y_v17 za0 := by
      unfold sge0MeanLb9Y_v17
      exact div_pos (by have := sevenPartY_pos hza0; unfold nineFirstY_v17 sevenFirstY; positivity) hU0_za_pos
    exact lt_of_lt_of_le h0 hM0_za_lo
  obtain ⟨_, huniq_ua0, _, hmin_ua0⟩ := dualValue_Sge0_eq_at_tilt_v17 hua0_pos
  have htilt_ua0 : sge1Tilt (ua0 + 1) - Real.log 2 = yTilt za0 :=
    (huniq_ua0 (yTilt za0) rfl).symm
  have htan0 : Real.log (partitionFn Sge0 (yTilt za0)) - yTilt za0 * ua0 ≤
      Real.log (partitionFn Sge0 lam0) - lam0 * ua0 := by
    have h := hmin_ua0 lam0; rwa [htilt_ua0] at h
  have hF0_lb : Real.log (sge0Part9Y_v17 za0) - yTilt zb0 * T +
      (yTilt zb0 - yTilt za0) * sge0MeanLb9Y_v17 za0 ≤ dualValue Sge0 T := by
    rw [hdual0_eq]
    have hlog_ge := Real.log_le_log hP0_za_pos hP0_za
    have hT_ge_ua : 0 ≤ T - ua0 := by linarith [hM0_za_hi, hT_0lo]
    have hua_ge_lb : 0 ≤ ua0 - sge0MeanLb9Y_v17 za0 := sub_nonneg.mpr hM0_za_lo
    have hyz_nn : 0 ≤ yTilt zb0 - yTilt za0 := by
      unfold yTilt; linarith [Real.log_le_log hza0 hza0_le]
    have hm1 : (lam0 - yTilt zb0) * (T - ua0) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlam0_hi) hT_ge_ua
    have hm2 : 0 ≤ (yTilt zb0 - yTilt za0) * (ua0 - sge0MeanLb9Y_v17 za0) :=
      mul_nonneg hyz_nn hua_ge_lb
    linarith
  have hP7_pos := sevenPartY_pos hya7
  -- Assemble both bounds via logarithm identities:
  have hlog_lb_id :
      Real.log (2 * sevenPartY ya7 / sge0Bound9Y_v17 za0) +
          T * Real.log (za0 / yb7) + sevenMeanY ya7 * Real.log (yb7 / ya7) =
        Real.log 2 + (Real.log (sevenPartY ya7) - yTilt yb7 * T +
            (yTilt yb7 - yTilt ya7) * sevenMeanY ya7) -
          (Real.log (sge0Bound9Y_v17 za0) - yTilt za0 * T) := by
    rw [Real.log_div (mul_pos two_pos hP7_pos).ne' hU0_za_pos.ne',
      Real.log_mul two_ne_zero hP7_pos.ne',
      Real.log_div hza0.ne' hyb7.ne', Real.log_div hyb7.ne' hya7.ne']
    unfold yTilt; ring
  have hlog_ub_id :
      Real.log (2 * sevenPartY ya7 / sge0Part9Y_v17 za0) +
          T * Real.log (zb0 / ya7) - sge0MeanLb9Y_v17 za0 * Real.log (zb0 / za0) =
        Real.log 2 + (Real.log (sevenPartY ya7) - yTilt ya7 * T) -
          (Real.log (sge0Part9Y_v17 za0) - yTilt zb0 * T +
            (yTilt zb0 - yTilt za0) * sge0MeanLb9Y_v17 za0) := by
    rw [Real.log_div (mul_pos two_pos hP7_pos).ne' hP0_za_pos.ne',
      Real.log_mul two_ne_zero hP7_pos.ne',
      Real.log_div hzb0.ne' hya7.ne', Real.log_div hzb0.ne' hza0.ne']
    unfold yTilt; ring
  exact ⟨by rw [hlog_lb_id]; linarith, by rw [hlog_ub_id]; linarith⟩

private theorem phaseGain7_at_one_add_deltaStar_v17 :
    (67129 / 100000 : ℝ) < phaseGain7 (1 + deltaStar) ∧
      phaseGain7 (1 + deltaStar) < 671297 / 1000000 := by
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v17
  set T := phaseTarget (1 + deltaStar)
  have hT_lo : 1 + 288539008 / 100000000 - 207 / 200 ≤ T := by
    dsimp [T]; unfold phaseTarget deltaStar; linarith
  have hT_hi : T ≤ 1 + 288539009 / 100000000 - 207 / 200 := by
    dsimp [T]; unfold phaseTarget deltaStar; linarith
  have hbr := phaseGain7_twoSided_of_yTilt_brackets_v17
    (ya7 := 12101 / 2500) (yb7 := 9681 / 2000)
    (za0 := 12677 / 2500) (zb0 := 50709 / 10000) (T := T)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by unfold sevenMeanY sevenFirstY sevenPartY; norm_num) hT_lo)
    (hT_hi.trans (by unfold sevenMeanY sevenFirstY sevenPartY; norm_num))
    (le_trans (by unfold sge0MeanUb9Y_v17 nineFirstY_v17 sevenFirstY sge0Part9Y_v17 ninePartY_v17 sevenPartY; norm_num) hT_lo)
    (hT_hi.trans (by unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num))
    ⟨by linarith, by linarith⟩
  change _ ≤ phaseGain7 (1 + deltaStar) ∧ phaseGain7 (1 + deltaStar) ≤ _ at hbr
  have hl1 := log_ge_of_artanh
    (m := 2 * sevenPartY (12101 / 2500) / sge0Bound9Y_v17 (12677 / 2500))
    (c := 1) (u := 13152161 / 50000000) (lc := 0) (L := 538750089 / 1000000000)
    (by norm_num) log_one_ge (by norm_num) (by norm_num)
    (by unfold sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num) 6
    (by norm_num [Finset.sum_range_succ])
  have hl2 := log_ge_of_artanh (m := (12677 / 2500) / (9681 / 2000))
    (c := 1) (u := 232361 / 10000000) (lc := 0) (L := 23240283 / 500000000)
    (by norm_num) log_one_ge (by norm_num) (by norm_num) (by norm_num) 6
    (by norm_num [Finset.sum_range_succ])
  have hl3 := log_ge_of_artanh (m := (9681 / 2000) / (12101 / 2500))
    (c := 1) (u := 129 / 12500000) (lc := 0) (L := 129 / 6250000)
    (by norm_num) log_one_ge (by norm_num) (by norm_num) (by norm_num) 6
    (by norm_num [Finset.sum_range_succ])
  have hu1 := log_ge_of_artanh
    (m := (2 * sevenPartY (12101 / 2500) / sge0Part9Y_v17 (12677 / 2500))⁻¹)
    (c := 1 / 2) (u := 3852277 / 50000000) (lc := -0.6931471808) (L := 77198533 / 500000000)
    (by norm_num) log_half_ge (by norm_num) (by norm_num)
    (by unfold sge0Part9Y_v17 ninePartY_v17 sevenPartY; norm_num) 6
    (by norm_num [Finset.sum_range_succ])
  rw [Real.log_inv] at hu1
  have hu2 := log_ge_of_artanh (m := ((50709 / 10000) / (12101 / 2500))⁻¹)
    (c := 1 / 2) (u := 31249957 / 100000000) (lc := -0.6931471808) (L := 323313083 / 500000000)
    (by norm_num) log_half_ge (by norm_num) (by norm_num) (by norm_num) 6
    (by norm_num [Finset.sum_range_succ])
  rw [Real.log_inv] at hu2
  have hu3 := log_ge_of_artanh (m := (50709 / 10000) / (12677 / 2500))
    (c := 1) (u := 493 / 50000000) (lc := 0) (L := 493 / 25000000)
    (by norm_num) log_one_ge (by norm_num) (by norm_num) (by norm_num) 6
    (by norm_num [Finset.sum_range_succ])
  have hT_pos : 0 < T := by linarith
  have hm7_nn : (0 : ℝ) ≤ sevenMeanY (12101 / 2500) := by
    unfold sevenMeanY sevenFirstY sevenPartY; norm_num
  have hm0_nn : (0 : ℝ) ≤ sge0MeanLb9Y_v17 (12677 / 2500) := by
    unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num
  have hnum_lo : (67129 / 100000 : ℝ) <
      (0 + 538750089 / 1000000000) +
        (1 + 288539008 / 100000000 - 207 / 200) * (23240283 / 500000000) +
        sevenMeanY (12101 / 2500) * (129 / 6250000) := by
    unfold sevenMeanY sevenFirstY sevenPartY; norm_num
  have hnum_hi :
      (0.6931471808 - 77198533 / 500000000) +
        (1 + 288539009 / 100000000 - 207 / 200) * (0.6931471808 - 323313083 / 500000000) -
        sge0MeanLb9Y_v17 (12677 / 2500) * (493 / 25000000) < 671297 / 1000000 := by
    unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num
  constructor
  · have ht1 : (1 + 288539008 / 100000000 - 207 / 200) * (23240283 / 500000000) ≤
        T * Real.log ((12677 / 2500) / (9681 / 2000)) :=
      mul_le_mul hT_lo (by linarith) (by norm_num) hT_pos.le
    have ht2 := mul_le_mul_of_nonneg_left (by simpa using hl3) hm7_nn
    linarith [hbr.1]
  · have ht1 : T * Real.log ((50709 / 10000) / (12101 / 2500)) ≤
        (1 + 288539009 / 100000000 - 207 / 200) * (0.6931471808 - 323313083 / 500000000) := by
      have hlg_ub : Real.log ((50709 / 10000) / (12101 / 2500)) ≤
          0.6931471808 - 323313083 / 500000000 := by linarith
      exact (mul_le_mul_of_nonneg_left hlg_ub hT_pos.le).trans
        (mul_le_mul_of_nonneg_right hT_hi (by norm_num))
    have ht2 := mul_le_mul_of_nonneg_left (by simpa using hu3) hm0_nn
    linarith [hbr.2]

private theorem phaseGain7_at_deltaStar_v17 :
    (69030 / 100000 : ℝ) < phaseGain7 deltaStar ∧
      phaseGain7 deltaStar < 69031 / 100000 := by
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v17
  set T := phaseTarget deltaStar
  have hT_lo : 1 + 288539008 / 100000000 - 7 / 200 ≤ T := by
    dsimp [T]; unfold phaseTarget deltaStar; linarith
  have hT_hi : T ≤ 1 + 288539009 / 100000000 - 7 / 200 := by
    dsimp [T]; unfold phaseTarget deltaStar; linarith
  have hbr := phaseGain7_twoSided_of_yTilt_brackets_v17
    (ya7 := 1271 / 125) (yb7 := 101681 / 10000)
    (za0 := 50979 / 5000) (zb0 := 2549 / 250) (T := T)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by unfold sevenMeanY sevenFirstY sevenPartY; norm_num) hT_lo)
    (hT_hi.trans (by unfold sevenMeanY sevenFirstY sevenPartY; norm_num))
    (le_trans (by unfold sge0MeanUb9Y_v17 nineFirstY_v17 sevenFirstY sge0Part9Y_v17 ninePartY_v17 sevenPartY; norm_num) hT_lo)
    (hT_hi.trans (by unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num))
    ⟨by linarith, by linarith⟩
  change _ ≤ phaseGain7 deltaStar ∧ phaseGain7 deltaStar ≤ _ at hbr
  have hl1 := log_ge_of_artanh
    (m := 2 * sevenPartY (1271 / 125) / sge0Bound9Y_v17 (50979 / 5000))
    (c := 1) (u := 1023073 / 3125000) (lc := 0) (L := 679789261 / 1000000000)
    (by norm_num) log_one_ge (by norm_num) (by norm_num)
    (by unfold sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num) 6
    (by norm_num [Finset.sum_range_succ])
  have hl2 := log_ge_of_artanh (m := (50979 / 5000) / (101681 / 10000))
    (c := 1) (u := 5441 / 4000000) (lc := 0) (L := 2720501 / 1000000000)
    (by norm_num) log_one_ge (by norm_num) (by norm_num) (by norm_num) 6
    (by norm_num [Finset.sum_range_succ])
  have hl3 := log_ge_of_artanh (m := (101681 / 10000) / (1271 / 125))
    (c := 1) (u := 491 / 100000000) (lc := 0) (L := 491 / 50000000)
    (by norm_num) log_one_ge (by norm_num) (by norm_num) (by norm_num) 6
    (by norm_num [Finset.sum_range_succ])
  have hu1 := log_ge_of_artanh
    (m := (2 * sevenPartY (1271 / 125) / sge0Part9Y_v17 (50979 / 5000))⁻¹)
    (c := 1 / 2) (u := 333921 / 50000000) (lc := -0.6931471808) (L := 6678519 / 500000000)
    (by norm_num) log_half_ge (by norm_num) (by norm_num)
    (by unfold sge0Part9Y_v17 ninePartY_v17 sevenPartY; norm_num) 6
    (by norm_num [Finset.sum_range_succ])
  rw [Real.log_inv] at hu1
  have hu2 := log_ge_of_artanh (m := ((2549 / 250) / (1271 / 125))⁻¹)
    (c := 1 / 2) (u := 33211057 / 100000000) (lc := -0.6931471808) (L := 2157491 / 3125000)
    (by norm_num) log_half_ge (by norm_num) (by norm_num) (by norm_num) 6
    (by norm_num [Finset.sum_range_succ])
  rw [Real.log_inv] at hu2
  have hu3 := log_ge_of_artanh (m := (2549 / 250) / (50979 / 5000))
    (c := 1) (u := 49 / 5000000) (lc := 0) (L := 49 / 2500000)
    (by norm_num) log_one_ge (by norm_num) (by norm_num) (by norm_num) 6
    (by norm_num [Finset.sum_range_succ])
  have hT_pos : 0 < T := by linarith
  have hm7_nn : (0 : ℝ) ≤ sevenMeanY (1271 / 125) := by
    unfold sevenMeanY sevenFirstY sevenPartY; norm_num
  have hm0_nn : (0 : ℝ) ≤ sge0MeanLb9Y_v17 (50979 / 5000) := by
    unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num
  have hnum_lo : (69030 / 100000 : ℝ) <
      (679789261 / 1000000000) +
        (1 + 288539008 / 100000000 - 7 / 200) * (2720501 / 1000000000) +
        sevenMeanY (1271 / 125) * (491 / 50000000) := by
    unfold sevenMeanY sevenFirstY sevenPartY; norm_num
  have hnum_hi :
      (0.6931471808 - 6678519 / 500000000) +
        (1 + 288539009 / 100000000 - 7 / 200) * (0.6931471808 - 2157491 / 3125000) -
        sge0MeanLb9Y_v17 (50979 / 5000) * (49 / 2500000) < 69031 / 100000 := by
    unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num
  constructor
  · have ht1 : (1 + 288539008 / 100000000 - 7 / 200) * (2720501 / 1000000000) ≤
        T * Real.log ((50979 / 5000) / (101681 / 10000)) :=
      mul_le_mul hT_lo (by linarith) (by norm_num) hT_pos.le
    have ht2 := mul_le_mul_of_nonneg_left (by simpa using hl3) hm7_nn
    linarith [hbr.1]
  · have ht1 : T * Real.log ((2549 / 250) / (1271 / 125)) ≤
        (1 + 288539009 / 100000000 - 7 / 200) * (0.6931471808 - 2157491 / 3125000) := by
      have hlg_ub : Real.log ((2549 / 250) / (1271 / 125)) ≤
          0.6931471808 - 2157491 / 3125000 := by linarith
      exact (mul_le_mul_of_nonneg_left hlg_ub hT_pos.le).trans
        (mul_le_mul_of_nonneg_right hT_hi (by norm_num))
    have ht2 := mul_le_mul_of_nonneg_left (by simpa using hu3) hm0_nn
    linarith [hbr.2]

private theorem phaseGain7_at_zero_v17 :
    (69038 / 100000 : ℝ) < phaseGain7 0 ∧ phaseGain7 0 < 69039 / 100000 := by
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v17
  set T := phaseTarget 0
  have hT_lo : 1 + 288539008 / 100000000 ≤ T := by dsimp [T]; unfold phaseTarget; linarith
  have hT_hi : T ≤ 1 + 288539009 / 100000000 := by dsimp [T]; unfold phaseTarget; linarith
  have hbr := phaseGain7_twoSided_of_yTilt_brackets_v17
    (ya7 := 104253 / 10000) (yb7 := 52127 / 5000)
    (za0 := 20893 / 2000) (zb0 := 104467 / 10000) (T := T)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by unfold sevenMeanY sevenFirstY sevenPartY; norm_num) hT_lo)
    (hT_hi.trans (by unfold sevenMeanY sevenFirstY sevenPartY; norm_num))
    (le_trans (by unfold sge0MeanUb9Y_v17 nineFirstY_v17 sevenFirstY sge0Part9Y_v17 ninePartY_v17 sevenPartY; norm_num) hT_lo)
    (hT_hi.trans (by unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num))
    ⟨by linarith, by linarith⟩
  change _ ≤ phaseGain7 0 ∧ phaseGain7 0 ≤ _ at hbr
  have hl1 := log_ge_of_artanh
    (m := 2 * sevenPartY (104253 / 10000) / sge0Bound9Y_v17 (20893 / 2000))
    (c := 1) (u := 32858957 / 100000000) (lc := 0) (L := 682492477 / 1000000000)
    (by norm_num) log_one_ge (by norm_num) (by norm_num)
    (by unfold sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num) 6
    (by norm_num [Finset.sum_range_succ])
  have hl2 := log_ge_of_artanh (m := (20893 / 2000) / (52127 / 5000))
    (c := 1) (u := 25273 / 25000000) (lc := 0) (L := 25273 / 12500000)
    (by norm_num) log_one_ge (by norm_num) (by norm_num) (by norm_num) 6
    (by norm_num [Finset.sum_range_succ])
  have hl3 := log_ge_of_artanh (m := (52127 / 5000) / (104253 / 10000))
    (c := 1) (u := 479 / 100000000) (lc := 0) (L := 479 / 50000000)
    (by norm_num) log_one_ge (by norm_num) (by norm_num) (by norm_num) 6
    (by norm_num [Finset.sum_range_succ])
  have hu1 := log_ge_of_artanh
    (m := (2 * sevenPartY (104253 / 10000) / sge0Part9Y_v17 (20893 / 2000))⁻¹)
    (c := 1 / 2) (u := 13317 / 2500000) (lc := -0.6931471808) (L := 106537 / 10000000)
    (by norm_num) log_half_ge (by norm_num) (by norm_num)
    (by unfold sge0Part9Y_v17 ninePartY_v17 sevenPartY; norm_num) 6
    (by norm_num [Finset.sum_range_succ])
  rw [Real.log_inv] at hu1
  have hu2 := log_ge_of_artanh (m := ((104467 / 10000) / (104253 / 10000))⁻¹)
    (c := 1 / 2) (u := 8310541 / 25000000) (lc := -0.6931471808) (L := 691096467 / 1000000000)
    (by norm_num) log_half_ge (by norm_num) (by norm_num) (by norm_num) 6
    (by norm_num [Finset.sum_range_succ])
  rw [Real.log_inv] at hu2
  have hu3 := log_ge_of_artanh (m := (104467 / 10000) / (20893 / 2000))
    (c := 1) (u := 957 / 100000000) (lc := 0) (L := 957 / 50000000)
    (by norm_num) log_one_ge (by norm_num) (by norm_num) (by norm_num) 6
    (by norm_num [Finset.sum_range_succ])
  have hT_pos : 0 < T := by linarith
  have hm7_nn : (0 : ℝ) ≤ sevenMeanY (104253 / 10000) := by
    unfold sevenMeanY sevenFirstY sevenPartY; norm_num
  have hm0_nn : (0 : ℝ) ≤ sge0MeanLb9Y_v17 (20893 / 2000) := by
    unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num
  have hnum_lo : (69038 / 100000 : ℝ) <
      (682492477 / 1000000000) +
        (1 + 288539008 / 100000000) * (25273 / 12500000) +
        sevenMeanY (104253 / 10000) * (479 / 50000000) := by
    unfold sevenMeanY sevenFirstY sevenPartY; norm_num
  have hnum_hi :
      (0.6931471808 - 106537 / 10000000) +
        (1 + 288539009 / 100000000) * (0.6931471808 - 691096467 / 1000000000) -
        sge0MeanLb9Y_v17 (20893 / 2000) * (957 / 50000000) < 69039 / 100000 := by
    unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num
  constructor
  · have ht1 : (1 + 288539008 / 100000000) * (25273 / 12500000) ≤
        T * Real.log ((20893 / 2000) / (52127 / 5000)) :=
      mul_le_mul hT_lo (by linarith) (by norm_num) hT_pos.le
    have ht2 := mul_le_mul_of_nonneg_left (by simpa using hl3) hm7_nn
    linarith [hbr.1]
  · have ht1 : T * Real.log ((104467 / 10000) / (104253 / 10000)) ≤
        (1 + 288539009 / 100000000) * (0.6931471808 - 691096467 / 1000000000) := by
      have hlg_ub : Real.log ((104467 / 10000) / (104253 / 10000)) ≤
          0.6931471808 - 691096467 / 1000000000 := by linarith
      exact (mul_le_mul_of_nonneg_left hlg_ub hT_pos.le).trans
        (mul_le_mul_of_nonneg_right hT_hi (by norm_num))
    have ht2 := mul_le_mul_of_nonneg_left (by simpa using hu3) hm0_nn
    linarith [hbr.2]

private theorem phaseGain7_sharp_endpoint_values_v17 :
    Real.log (391 / 200) < 67129 / 100000 ∧
      (67129 / 100000 : ℝ) < phaseGain7 (1 + deltaStar) ∧
      phaseGain7 (1 + deltaStar) < 671297 / 1000000 ∧
      phaseGain7 (1 + deltaStar) < 67130 / 100000 ∧
      (69030 / 100000 : ℝ) < phaseGain7 deltaStar ∧
      phaseGain7 deltaStar < 69031 / 100000 ∧
      (69038 / 100000 : ℝ) < phaseGain7 0 ∧
      phaseGain7 0 < 69039 / 100000 := by
  have hlog391 : Real.log (391 / 200) < 67129 / 100000 := by
    have hinv := log_ge_of_artanh (m := 200 / 391) (c := 1 / 2) (u := 9 / 791)
      (lc := -0.6931471808) (L := 18 / 791)
      (by norm_num) log_half_ge (by norm_num) (by norm_num) (by norm_num) 2
      (by norm_num [Finset.sum_range_succ])
    rw [show (200 / 391 : ℝ) = (391 / 200 : ℝ)⁻¹ by norm_num, Real.log_inv] at hinv
    linarith
  exact ⟨hlog391, phaseGain7_at_one_add_deltaStar_v17.1, phaseGain7_at_one_add_deltaStar_v17.2,
    lt_trans phaseGain7_at_one_add_deltaStar_v17.2 (by norm_num),
    phaseGain7_at_deltaStar_v17.1, phaseGain7_at_deltaStar_v17.2,
    phaseGain7_at_zero_v17.1, phaseGain7_at_zero_v17.2⟩

private theorem phaseGain7_slope0_lt_v17 :
    s07Tilt_v17 (phaseTarget 0) - (sge1Tilt (phaseTarget 0 + 1) - Real.log 2) <
        Real.log (52127 / 52232) ∧
      Real.log (52127 / 52232) < -(1 / 500 : ℝ) := by
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v17
  obtain ⟨hspec7, _, _, _, _, _, _⟩ := s07Tilt_spec_and_smooth_v17
  obtain ⟨_, _, _, _, _, _, _, hsm7, _⟩ := s07_smooth_pos_and_strictMono_v17
  set T0 := phaseTarget 0
  have hT0_lo : 388539008 / 100000000 ≤ T0 := by dsimp [T0]; unfold phaseTarget; linarith
  have hT0_hi : T0 ≤ 388539009 / 100000000 := by dsimp [T0]; unfold phaseTarget; linarith
  have hT0_17 : T0 ∈ Set.Ioo (1 : ℝ) 7 := ⟨by linarith, by linarith⟩
  have hl7_lt : s07Tilt_v17 T0 < yTilt (52127 / 5000) := by
    apply hsm7.lt_iff_lt.mp; rw [hspec7 hT0_17, s07MeanL_yTilt_v17 (by norm_num)]
    exact lt_of_le_of_lt hT0_hi (by unfold sevenMeanY sevenFirstY sevenPartY; norm_num)
  obtain ⟨hmean0, _, _, _⟩ := dualValue_Sge0_eq_at_tilt_v17 (by linarith : 0 < T0)
  obtain ⟨_, _, _, hM0_ub⟩ := sge0_bounds_at_yTilt_v17 (y := 52232 / 5000) (by norm_num) (by norm_num)
  have hl0_gt : yTilt (52232 / 5000) < sge1Tilt (T0 + 1) - Real.log 2 := by
    by_contra hle
    have hm := (strictMono_extendedGaussianMean q q_pos).monotone
      (show (sge1Tilt (T0 + 1) - Real.log 2) - q ≤ yTilt (52232 / 5000) - q by linarith)
    have hnum : sge0MeanUb9Y_v17 (52232 / 5000) < 388539008 / 100000000 := by
      unfold sge0MeanUb9Y_v17 nineFirstY_v17 sevenFirstY sge0Part9Y_v17 ninePartY_v17 sevenPartY; norm_num
    linarith [hmean0, hM0_ub, hnum, hT0_lo]
  have hdiff_y' : yTilt (52127 / 5000) - yTilt (52232 / 5000) = Real.log (52127 / 52232) := by
    unfold yTilt
    have h1 := Real.log_div (by norm_num : (52127 / 5000 : ℝ) ≠ 0) (by norm_num : (52232 / 5000 : ℝ) ≠ 0)
    rw [show (52127 / 5000 : ℝ) / (52232 / 5000) = 52127 / 52232 by norm_num] at h1
    linarith
  have hlog_ub : Real.log (52127 / 52232) < -(1 / 500 : ℝ) := by
    have hinv := log_ge_of_artanh (m := 52232 / 52127) (c := 1) (u := 50307 / 50000000)
      (lc := 0) (L := 50307 / 25000000)
      (by norm_num) log_one_ge (by norm_num) (by norm_num) (by norm_num) 5
      (by norm_num [Finset.sum_range_succ])
    rw [show (52232 / 52127 : ℝ) = (52127 / 52232 : ℝ)⁻¹ by norm_num, Real.log_inv] at hinv
    linarith
  exact ⟨by linarith, hlog_ub⟩

private theorem mul_scale_cancel_v17 {c n_r L : ℝ} (hn : n_r ≠ 0) (hL : L ≠ 0) :
    L ^ 3 / n_r * (c * (n_r / L ^ 3)) = c := by
  field_simp

private theorem phaseGain7_smooth_and_concavity_core_v17 :
    let lam_7 : ℝ → ℝ := fun T ↦ -deriv (dualValue S07) T
    let lam_0 : ℝ → ℝ := fun T ↦ sge1Tilt (T + 1) - Real.log 2
    let V_7 : ℝ → ℝ := fun l ↦
      (∑ i ∈ F07, (i : ℝ) ^ 2 * gaussWeight l i) / (∑ i ∈ F07, gaussWeight l i) -
        ((∑ i ∈ F07, (i : ℝ) * gaussWeight l i) / (∑ i ∈ F07, gaussWeight l i)) ^ 2
    let V_0 : ℝ → ℝ := fun l ↦ extendedGaussianRawVariance q (l - q)
    (ContDiffOn ℝ (⊤ : ℕ∞) phaseGain7 (Set.Icc 0 (1 + deltaStar)) ∧
      (∀ r : ℕ, ContDiffOn ℝ r phaseGain7 (Set.Icc 0 (1 + deltaStar))) ∧
      (∀ {T : ℝ}, T ∈ Set.Ioo (1 : ℝ) 7 →
        (∑ i ∈ F07, (i : ℝ) * gaussWeight (lam_7 T) i) / partitionFn S07 (lam_7 T) = T ∧
          (∀ l : ℝ, (∑ i ∈ F07, (i : ℝ) * gaussWeight l i) / partitionFn S07 l = T → l = lam_7 T) ∧
          dualValue S07 T = Real.log (partitionFn S07 (lam_7 T)) - lam_7 T * T) ∧
      (∀ {T : ℝ}, 0 < T →
        1 + extendedGaussianMean q (lam_0 T - q) = T ∧
          (∀ l : ℝ, 1 + extendedGaussianMean q (l - q) = T → l = lam_0 T) ∧
          dualValue Sge0 T = Real.log (partitionFn Sge0 (lam_0 T)) - lam_0 T * T)) ∧
    ((∀ td ∈ Set.Icc (0 : ℝ) (1 + deltaStar),
        HasDerivAt phaseGain7 (lam_7 (phaseTarget td) - lam_0 (phaseTarget td)) td ∧
          deriv phaseGain7 td = lam_7 (phaseTarget td) - lam_0 (phaseTarget td) ∧
          deriv phaseGain7 td ≤ deriv phaseGain7 0) ∧
      deriv phaseGain7 0 < Real.log (52127 / 52232) ∧
      Real.log (52127 / 52232) < -(1 / 500 : ℝ) ∧
      (∀ td ∈ Set.Icc (0 : ℝ) (1 + deltaStar),
        V_7 (lam_7 (phaseTarget td)) < 351 / 250 ∧
          (141 / 100 : ℝ) < V_0 (lam_0 (phaseTarget td)) ∧
          HasDerivAt (deriv phaseGain7)
            ((V_0 (lam_0 (phaseTarget td)))⁻¹ - (V_7 (lam_7 (phaseTarget td)))⁻¹) td ∧
          deriv (deriv phaseGain7) td =
            (V_0 (lam_0 (phaseTarget td)))⁻¹ - (V_7 (lam_7 (phaseTarget td)))⁻¹ ∧
          deriv (deriv phaseGain7) td < 100 / 141 - 250 / 351) ∧
      (100 / 141 - 250 / 351 : ℝ) < -(1 / 350 : ℝ) ∧
      StrictAntiOn phaseGain7 (Set.Icc 0 (1 + deltaStar)) ∧
      StrictConcaveOn ℝ (Set.Icc 0 (1 + deltaStar)) phaseGain7) := by
  intro lam_7 lam_0 V_7 V_0
  obtain ⟨_, _, _, hdual0_sm, hd_dual0_pack⟩ := contDiffOn_sge1Tilt_and_dualValue_v17
  obtain ⟨hspec7, huniq7, hd_tilt7, _, hdual7_eq, hd_dual7, hdual7_sm⟩ :=
    s07Tilt_spec_and_smooth_v17
  have hlam7_eq : ∀ {T : ℝ}, T ∈ Set.Ioo (1 : ℝ) 7 → lam_7 T = s07Tilt_v17 T := fun hT ↦ by
    dsimp [lam_7]; rw [(hd_dual7 hT).deriv, neg_neg]
  have hV7_eq : V_7 = s07VarL_v17 := rfl
  let U_7 : Set ℝ := {td : ℝ | phaseTarget td ∈ Set.Ioo (2 : ℝ) 5}
  have hU7_open : IsOpen U_7 := isOpen_Ioo.preimage (by unfold phaseTarget; fun_prop)
  have hsub_U7 : Set.Icc (0 : ℝ) (1 + deltaStar) ⊆ U_7 := fun td htd ↦ by
    show phaseTarget td ∈ Set.Ioo (2 : ℝ) 5
    obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v17
    unfold phaseTarget; unfold deltaStar at htd
    exact ⟨by linarith [htd.2], by linarith [htd.1]⟩
  have hT_sm : ContDiff ℝ (⊤ : ℕ∞) phaseTarget := by unfold phaseTarget; fun_prop
  have hA7_sm_U7 : ContDiffOn ℝ (⊤ : ℕ∞) phaseGain7 U_7 := by
    unfold phaseGain7
    refine (contDiffOn_const.sub ?_).add ?_
    · exact hdual0_sm.comp hT_sm.contDiffOn fun td htd ↦
        ⟨by linarith [(show phaseTarget td ∈ Set.Ioo 2 5 from htd).1],
         by linarith [(show phaseTarget td ∈ Set.Ioo 2 5 from htd).2]⟩
    · exact hdual7_sm.comp hT_sm.contDiffOn fun td htd ↦
        ⟨by linarith [(show phaseTarget td ∈ Set.Ioo 2 5 from htd).1],
         by linarith [(show phaseTarget td ∈ Set.Ioo 2 5 from htd).2]⟩
  have hA7_sm : ContDiffOn ℝ (⊤ : ℕ∞) phaseGain7 (Set.Icc 0 (1 + deltaStar)) :=
    hA7_sm_U7.mono hsub_U7
  have hd_A7_U7 : ∀ td ∈ U_7,
      HasDerivAt phaseGain7 (s07Tilt_v17 (phaseTarget td) - lam_0 (phaseTarget td)) td := by
    intro td htd
    have hT25 : phaseTarget td ∈ Set.Ioo (2 : ℝ) 5 := htd
    have hd_T : HasDerivAt phaseTarget (-1) td :=
      ((hasDerivAt_const td _).sub (hasDerivAt_id td)).congr_deriv (by ring)
    have hd0 := HasDerivAt.comp td
      ((hd_dual0_pack ⟨by linarith [hT25.1], by linarith [hT25.2]⟩).2) hd_T
    have hd7 := HasDerivAt.comp td
      (hd_dual7 ⟨by linarith [hT25.1], by linarith [hT25.2]⟩) hd_T
    unfold phaseGain7
    exact (((hasDerivAt_const td (Real.log 2)).sub
      (show HasDerivAt (fun x ↦ dualValue Sge0 (phaseTarget x)) _ td from hd0)).add
      (show HasDerivAt (fun x ↦ dualValue S07 (phaseTarget x)) _ td from hd7)).congr_deriv
      (by dsimp [lam_0]; ring)
  have hd2_A7_U7 : ∀ td ∈ U_7,
      HasDerivAt (deriv phaseGain7)
        ((V_0 (lam_0 (phaseTarget td)))⁻¹ - (V_7 (s07Tilt_v17 (phaseTarget td)))⁻¹) td := by
    intro td htd
    have hT25 : phaseTarget td ∈ Set.Ioo (2 : ℝ) 5 := htd
    have hd_T : HasDerivAt phaseTarget (-1) td :=
      ((hasDerivAt_const td _).sub (hasDerivAt_id td)).congr_deriv (by ring)
    have hd_l7 : HasDerivAt (fun x ↦ s07Tilt_v17 (phaseTarget x))
        (-(V_7 (s07Tilt_v17 (phaseTarget td)))⁻¹) td :=
      (show HasDerivAt (s07Tilt_v17 ∘ phaseTarget) _ td from
        HasDerivAt.comp td (hd_tilt7 ⟨by linarith [hT25.1], by linarith [hT25.2]⟩) hd_T).congr_deriv
        (by rw [hV7_eq]; ring)
    have hd_l0 : HasDerivAt (fun x ↦ lam_0 (phaseTarget x))
        (-(V_0 (lam_0 (phaseTarget td)))⁻¹) td := by
      have hd_sh : HasDerivAt (fun x ↦ phaseTarget x + 1) (-1) td := hd_T.add_const 1
      have hd1 := (show HasDerivAt (sge1Tilt ∘ fun x ↦ phaseTarget x + 1) _ td from
        HasDerivAt.comp td (hasDerivAt_sge1Tilt_local_v17 (by linarith [hT25.1] : 1 < phaseTarget td + 1))
          hd_sh)
      exact (hd1.sub_const (Real.log 2)).congr_deriv (by
        dsimp [V_0, lam_0]; unfold q
        rw [one_div, mul_neg_one]
        congr 2; congr 1; ring)
    have hev : deriv phaseGain7 =ᶠ[nhds td]
        fun x ↦ s07Tilt_v17 (phaseTarget x) - lam_0 (phaseTarget x) := by
      filter_upwards [hU7_open.mem_nhds htd] with x hx
      exact (hd_A7_U7 x hx).deriv
    exact ((hd_l7.sub hd_l0).congr_of_eventuallyEq hev).congr_deriv (by ring)
  have hvar_bds : ∀ td ∈ Set.Icc (0 : ℝ) (1 + deltaStar),
      V_7 (lam_7 (phaseTarget td)) < 351 / 250 ∧
        (141 / 100 : ℝ) < V_0 (lam_0 (phaseTarget td)) ∧
        HasDerivAt (deriv phaseGain7)
          ((V_0 (lam_0 (phaseTarget td)))⁻¹ - (V_7 (lam_7 (phaseTarget td)))⁻¹) td ∧
        deriv (deriv phaseGain7) td =
          (V_0 (lam_0 (phaseTarget td)))⁻¹ - (V_7 (lam_7 (phaseTarget td)))⁻¹ ∧
        deriv (deriv phaseGain7) td < 100 / 141 - 250 / 351 := by
    intro td htd
    obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v17
    have htd_U7 := hsub_U7 htd
    have hT17 : phaseTarget td ∈ Set.Ioo (1 : ℝ) 7 :=
      ⟨by linarith [(show phaseTarget td ∈ Set.Ioo 2 5 from htd_U7).1],
       by linarith [(show phaseTarget td ∈ Set.Ioo 2 5 from htd_U7).2]⟩
    have hl7 := hlam7_eq hT17
    set T := phaseTarget td
    have hT_lo : 285039008 / 100000000 ≤ T := by
      dsimp [T]; unfold phaseTarget; unfold deltaStar at htd; linarith [htd.2]
    have hT_hi : T ≤ 388539009 / 100000000 := by
      dsimp [T]; unfold phaseTarget; linarith [htd.1]
    obtain ⟨_, _, _, _, _, _, _, hsm7, _⟩ := s07_smooth_pos_and_strictMono_v17
    have hm7_y : ∀ {y : ℝ}, 0 < y → s07MeanL_v17 (yTilt y) = sevenMeanY y := fun hy ↦ s07MeanL_yTilt_v17 hy
    have hl7_in : s07Tilt_v17 T ∈ Set.Icc (yTilt (121 / 25)) (yTilt (209 / 20)) := by
      constructor
      · apply hsm7.le_iff_le.mp; rw [hm7_y (by norm_num), hspec7 hT17]
        exact le_trans (by unfold sevenMeanY sevenFirstY sevenPartY; norm_num) hT_lo
      · apply hsm7.le_iff_le.mp; rw [hspec7 hT17, hm7_y (by norm_num)]
        exact hT_hi.trans (by unfold sevenMeanY sevenFirstY sevenPartY; norm_num)
    have hV7_lt : V_7 (lam_7 T) < 351 / 250 := by
      rw [hl7, hV7_eq]; exact s07VarL_lt_351_div_250_on_band_v17 hl7_in
    obtain ⟨hmean0, _, _, _⟩ := dualValue_Sge0_eq_at_tilt_v17 (by linarith : 0 < T)
    obtain ⟨_, _, _, hM0_5_ub⟩ := sge0_bounds_at_yTilt_v17 (y := 5) (by norm_num) (by norm_num)
    obtain ⟨_, _, hM0_21_lb, _⟩ := sge0_bounds_at_yTilt_v17 (y := 21 / 2) (by norm_num) (by norm_num)
    have hl0_in : lam_0 T ∈ Set.Icc (yTilt 5) (yTilt (21 / 2)) := by
      constructor
      · by_contra hlt
        have hm := strictMono_extendedGaussianMean q q_pos (show lam_0 T - q < yTilt 5 - q by linarith)
        have h5 : sge0MeanUb9Y_v17 5 < 285039008 / 100000000 := by
          unfold sge0MeanUb9Y_v17 nineFirstY_v17 sevenFirstY sge0Part9Y_v17 ninePartY_v17 sevenPartY; norm_num
        linarith [hmean0, hM0_5_ub, h5, hT_lo]
      · by_contra hgt
        have hm := strictMono_extendedGaussianMean q q_pos (show yTilt (21 / 2) - q < lam_0 T - q by linarith)
        have h21 : (388539009 / 100000000 : ℝ) < sge0MeanLb9Y_v17 (21 / 2) := by
          unfold sge0MeanLb9Y_v17 nineFirstY_v17 sevenFirstY sge0Bound9Y_v17 sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num
        linarith [hmean0, hM0_21_lb, h21, hT_hi]
    have hV0_gt : (141 / 100 : ℝ) < V_0 (lam_0 T) := sge0Var_gt_141_div_100_on_band_v17 hl0_in
    have hd2 := hd2_A7_U7 td htd_U7
    rw [← hl7] at hd2
    have hV7_pos : 0 < V_7 (lam_7 T) := by
      rw [hl7, hV7_eq]; exact s07_smooth_pos_and_strictMono_v17.2.2.2.2.2.2.1 _
    have hinv0 : (V_0 (lam_0 T))⁻¹ < 100 / 141 := by
      rw [inv_lt_comm₀ (lt_trans (by norm_num) hV0_gt) (by norm_num)]; norm_num; exact hV0_gt
    have hinv7 : (250 / 351 : ℝ) < (V_7 (lam_7 T))⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) hV7_pos]; norm_num; exact hV7_lt
    exact ⟨hV7_lt, hV0_gt, hd2, hd2.deriv, by rw [hd2.deriv]; linarith⟩
  have hanti_d1 : StrictAntiOn (deriv phaseGain7) (Set.Icc 0 (1 + deltaStar)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 (1 + deltaStar))
      (fun td htd ↦ (hvar_bds td htd).2.2.1.continuousAt.continuousWithinAt)
    intro td htd; rw [interior_Icc] at htd
    linarith [(hvar_bds td ⟨htd.1.le, htd.2.le⟩).2.2.2.2]
  have hconc_A7 : StrictConcaveOn ℝ (Set.Icc 0 (1 + deltaStar)) phaseGain7 := by
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 (1 + deltaStar))
      hA7_sm.continuousOn ?_
    rw [interior_Icc]; exact hanti_d1.mono Set.Ioo_subset_Icc_self
  have hd0_lt : deriv phaseGain7 0 < Real.log (52127 / 52232) ∧
      Real.log (52127 / 52232) < -(1 / 500 : ℝ) := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 + deltaStar) := ⟨le_rfl, by unfold deltaStar; norm_num⟩
    rw [(hd_A7_U7 0 (hsub_U7 h0_mem)).deriv]
    exact phaseGain7_slope0_lt_v17
  have hanti_A7 : StrictAntiOn phaseGain7 (Set.Icc 0 (1 + deltaStar)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 (1 + deltaStar)) hA7_sm.continuousOn
    intro td htd; rw [interior_Icc] at htd
    have hle0 := hanti_d1.antitoneOn ⟨le_rfl, by unfold deltaStar; norm_num⟩ ⟨htd.1.le, htd.2.le⟩ htd.1.le
    linarith [hd0_lt.1, hd0_lt.2]
  refine ⟨⟨hA7_sm, fun r ↦ (contDiffOn_infty.mp hA7_sm) r, ?_, fun hT ↦ ?_⟩,
    ⟨?_, hd0_lt.1, hd0_lt.2, hvar_bds, by norm_num, hanti_A7, hconc_A7⟩⟩
  · intro T hT
    rw [hlam7_eq hT]
    refine ⟨?_, fun l hl ↦ huniq7 hT ?_, hdual7_eq hT⟩
    · rw [partitionFn_S07]; exact hspec7 hT
    · unfold s07MeanL_v17 s07FirstL_v17 s07PartL_v17; rwa [partitionFn_S07] at hl
  · obtain ⟨hm0, hu0, hd0, _⟩ := dualValue_Sge0_eq_at_tilt_v17 hT
    exact ⟨hm0, hu0, hd0⟩
  · intro td htd
    have htd_U7 := hsub_U7 htd
    have hT17 : phaseTarget td ∈ Set.Ioo (1 : ℝ) 7 :=
      ⟨by linarith [(show phaseTarget td ∈ Set.Ioo 2 5 from htd_U7).1],
       by linarith [(show phaseTarget td ∈ Set.Ioo 2 5 from htd_U7).2]⟩
    have hd1 := hd_A7_U7 td htd_U7
    rw [← hlam7_eq hT17] at hd1
    exact ⟨hd1, hd1.deriv, hanti_d1.antitoneOn ⟨le_rfl, by unfold deltaStar; norm_num⟩ htd htd.1⟩


private theorem phaseGain7_extrema_and_c7_C7_bounds_v17 :
    let c₇ : ℝ := (Real.log 2) ^ 2 / 4 * sInf (phaseGain7 '' Set.Icc deltaStar (1 + deltaStar))
    let C₇ : ℝ := (Real.log 2) ^ 3 / 2 - c₇
    (sInf (phaseGain7 '' Set.Icc deltaStar (1 + deltaStar)) = phaseGain7 (1 + deltaStar) ∧
      sSup (phaseGain7 '' Set.Icc deltaStar (1 + deltaStar)) = phaseGain7 deltaStar ∧
      (∀ td ∈ Set.Icc deltaStar (1 + deltaStar),
        phaseGain7 (1 + deltaStar) ≤ phaseGain7 td ∧ phaseGain7 td ≤ phaseGain7 deltaStar) ∧
      Real.log (391 / 200) < 67129 / 100000 ∧
      (67129 / 100000 : ℝ) < phaseGain7 (1 + deltaStar) ∧
      phaseGain7 (1 + deltaStar) < 67130 / 100000 ∧
      (69030 / 100000 : ℝ) < phaseGain7 deltaStar ∧
      phaseGain7 deltaStar < 69031 / 100000 ∧
      (69038 / 100000 : ℝ) < phaseGain7 0 ∧
      phaseGain7 0 < 69039 / 100000) ∧
    (c₇ = (Real.log 2) ^ 2 / 4 * phaseGain7 (1 + deltaStar) ∧
      c₇ = lowerPhaseCoeff7 (1 + deltaStar) ∧
      C₇ = upperPhaseCoeff7 (1 + deltaStar) ∧
      (8063 / 100000 : ℝ) < c₇ ∧ c₇ < 8064 / 100000 ∧
      (8588 / 100000 : ℝ) < C₇ ∧ C₇ < 8589 / 100000 ∧
      (∀ n : ℕ,
        c₇ ≤ lowerPhaseCoeff7 (shiftedPhase (phaseDelta n)) ∧
          upperPhaseCoeff7 (shiftedPhase (phaseDelta n)) ≤ C₇)) := by
  intro c₇ C₇
  have hqlo := Real.log_two_gt_d9
  have hqhi := Real.log_two_lt_d9
  obtain ⟨_, _, _, _, _, _, hanti_A7, _⟩ := phaseGain7_smooth_and_concavity_core_v17
  have hsub_d : Set.Icc deltaStar (1 + deltaStar) ⊆ Set.Icc 0 (1 + deltaStar) :=
    fun x hx ↦ ⟨by unfold deltaStar at hx; linarith [hx.1], hx.2⟩
  have hmin_max : ∀ td ∈ Set.Icc deltaStar (1 + deltaStar),
      phaseGain7 (1 + deltaStar) ≤ phaseGain7 td ∧ phaseGain7 td ≤ phaseGain7 deltaStar := by
    intro td htd
    exact ⟨hanti_A7.antitoneOn (hsub_d htd) (hsub_d ⟨by linarith [htd.1, htd.2], le_rfl⟩) htd.2,
      hanti_A7.antitoneOn (hsub_d ⟨le_rfl, by linarith⟩) (hsub_d htd) htd.1⟩
  have hsInf_eq : sInf (phaseGain7 '' Set.Icc deltaStar (1 + deltaStar)) =
      phaseGain7 (1 + deltaStar) := by
    apply le_antisymm
    · exact csInf_le ⟨phaseGain7 (1 + deltaStar), by rintro _ ⟨td, htd, rfl⟩; exact (hmin_max td htd).1⟩
        ⟨1 + deltaStar, ⟨by linarith, le_rfl⟩, rfl⟩
    · exact le_csInf ⟨phaseGain7 deltaStar, deltaStar, ⟨le_rfl, by linarith⟩, rfl⟩
        (by rintro _ ⟨td, htd, rfl⟩; exact (hmin_max td htd).1)
  have hsSup_eq : sSup (phaseGain7 '' Set.Icc deltaStar (1 + deltaStar)) =
      phaseGain7 deltaStar := by
    apply le_antisymm
    · exact csSup_le ⟨phaseGain7 deltaStar, deltaStar, ⟨le_rfl, by linarith⟩, rfl⟩
        (by rintro _ ⟨td, htd, rfl⟩; exact (hmin_max td htd).2)
    · exact le_csSup ⟨phaseGain7 deltaStar, by rintro _ ⟨td, htd, rfl⟩; exact (hmin_max td htd).2⟩
        ⟨deltaStar, ⟨le_rfl, by linarith⟩, rfl⟩
  obtain ⟨h391, h1d_lo, h1d_hi_tight, h1d_hi, hd_lo, hd_hi, h0_lo, h0_hi⟩ :=
    phaseGain7_sharp_endpoint_values_v17
  have hc7_eq : c₇ = (Real.log 2) ^ 2 / 4 * phaseGain7 (1 + deltaStar) := by
    dsimp [c₇]; rw [hsInf_eq]
  have hc7_lpc : c₇ = lowerPhaseCoeff7 (1 + deltaStar) := hc7_eq
  have hC7_upc : C₇ = upperPhaseCoeff7 (1 + deltaStar) := by
    dsimp [C₇]; rw [hc7_lpc]; unfold lowerPhaseCoeff7 upperPhaseCoeff7; ring
  have hc7_tight : (8063 / 100000 : ℝ) < c₇ ∧ c₇ < 80632 / 1000000 := by
    rw [hc7_eq]
    have hq2_lo : (0.6931471803 : ℝ) ^ 2 / 4 < (Real.log 2) ^ 2 / 4 := by nlinarith
    have hq2_hi : (Real.log 2) ^ 2 / 4 < (0.6931471808 : ℝ) ^ 2 / 4 := by nlinarith
    have hm1 : (0.6931471803 : ℝ) ^ 2 / 4 * (67129 / 100000) <
        (Real.log 2) ^ 2 / 4 * phaseGain7 (1 + deltaStar) :=
      mul_lt_mul'' hq2_lo h1d_lo (by norm_num) (by norm_num)
    have hm2 : (Real.log 2) ^ 2 / 4 * phaseGain7 (1 + deltaStar) <
        (0.6931471808 : ℝ) ^ 2 / 4 * (671297 / 1000000) :=
      mul_lt_mul'' hq2_hi h1d_hi_tight (by positivity) (by linarith)
    exact ⟨lt_trans (by norm_num) hm1, lt_trans hm2 (by norm_num)⟩
  have hc7_bds : (8063 / 100000 : ℝ) < c₇ ∧ c₇ < 8064 / 100000 :=
    ⟨hc7_tight.1, by linarith [hc7_tight.2]⟩
  have hC7_bds : (8588 / 100000 : ℝ) < C₇ ∧ C₇ < 8589 / 100000 := by
    dsimp [C₇]
    have hq3_lo : (0.6931471803 : ℝ) ^ 3 / 2 < (Real.log 2) ^ 3 / 2 := by
      have := pow_lt_pow_left₀ hqlo (by norm_num) (by norm_num : 3 ≠ 0); linarith
    have hq3_hi : (Real.log 2) ^ 3 / 2 < (0.6931471808 : ℝ) ^ 3 / 2 := by
      have := pow_lt_pow_left₀ hqhi (Real.log_pos one_lt_two).le (by norm_num : 3 ≠ 0); linarith
    have hr1 : (8588 / 100000 : ℝ) < (0.6931471803 : ℝ) ^ 3 / 2 - 80632 / 1000000 := by norm_num
    have hr2 : (0.6931471808 : ℝ) ^ 3 / 2 - 8063 / 100000 < (8589 / 100000 : ℝ) := by norm_num
    exact ⟨by linarith [hc7_tight.2, hr1, hq3_lo], by linarith [hc7_bds.1, hr2, hq3_hi]⟩
  refine ⟨⟨hsInf_eq, hsSup_eq, hmin_max, h391, h1d_lo, h1d_hi, hd_lo, hd_hi, h0_lo, h0_hi⟩,
    ⟨hc7_eq, hc7_lpc, hC7_upc, hc7_bds.1, hc7_bds.2, hC7_bds.1, hC7_bds.2, fun n ↦ ?_⟩⟩
  have htd_mem := shiftedPhase_mem_Icc_deltaStar (phaseDelta_mem_Ico n)
  have hge := (hmin_max _ htd_mem).1
  have hq2_nn : 0 ≤ (Real.log 2) ^ 2 / 4 := by positivity
  exact ⟨by rw [hc7_lpc]; unfold lowerPhaseCoeff7; exact mul_le_mul_of_nonneg_left hge hq2_nn,
    by rw [hC7_upc]; unfold upperPhaseCoeff7; exact mul_le_mul_of_nonneg_left (by linarith) hq2_nn⟩

/-- **Pillar 2 (`v17` Lemma 5.1, Phase Refinement, & Appendix B, `0` hypotheses):**
proves `C^∞` smoothness, strict decrease (`A₇' < log(52127/52232) < -1/500`), and strict
concavity (`A₇'' < 100/141 - 250/351 < -1/350`) of `A₇` on `[0, 1 + δ_*]`, identifies the exact
extrema `min_{[δ_*, 1 + δ_*]} A₇ = A₇(1 + δ_*) ∈ (0.67129, 0.67130)` and
`max_{[δ_*, 1 + δ_*]} A₇ = A₇(δ_*) ∈ (0.69030, 0.69031)` (`A₇(0) ∈ (0.69038, 0.69039)`),
certifies `c₇ = ((log 2)² / 4) A₇(1 + δ_*) ∈ (0.08063, 0.08064)` and
`C₇ = (log 2)³ / 2 - c₇ ∈ (0.08588, 0.08589)`, and establishes the tightened `[0.08063, 0.08589]`
and general `[c', C']` / moving-corridor `Phase Refinement` laws. -/
theorem phaseGain7_smooth_strictAnti_strictConcave_and_sharpBounds.{u₁, u₂} :
    let lam_7 : ℝ → ℝ := fun T ↦ -deriv (dualValue S07) T
    let lam_0 : ℝ → ℝ := fun T ↦ sge1Tilt (T + 1) - Real.log 2
    let V_7 : ℝ → ℝ := fun l ↦
      (∑ i ∈ F07, (i : ℝ) ^ 2 * gaussWeight l i) / (∑ i ∈ F07, gaussWeight l i) -
        ((∑ i ∈ F07, (i : ℝ) * gaussWeight l i) / (∑ i ∈ F07, gaussWeight l i)) ^ 2
    let V_0 : ℝ → ℝ := fun l ↦ extendedGaussianRawVariance q (l - q)
    let c₇ : ℝ := (Real.log 2) ^ 2 / 4 * sInf (phaseGain7 '' Set.Icc deltaStar (1 + deltaStar))
    let C₇ : ℝ := (Real.log 2) ^ 3 / 2 - c₇
    let W : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      (Real.log (n : ℝ)) ^ 3 / (n : ℝ) *
        ((chromaticNumberNat G : ℝ) - (cochromaticNumber G : ℝ))
    let corrDist : ℝ → ℝ → ℝ → ℝ := fun x a b ↦ max (a - x) (max 0 (x - b))
    -- 1. `C^∞` smoothness, tilt characterizations, `A₇' < -1/500`, `A₇'' < -1/350`, strict monotonicity & concavity:
    ((ContDiffOn ℝ (⊤ : ℕ∞) phaseGain7 (Set.Icc 0 (1 + deltaStar)) ∧
      (∀ r : ℕ, ContDiffOn ℝ r phaseGain7 (Set.Icc 0 (1 + deltaStar))) ∧
      (∀ {T : ℝ}, T ∈ Set.Ioo (1 : ℝ) 7 →
        (∑ i ∈ F07, (i : ℝ) * gaussWeight (lam_7 T) i) / partitionFn S07 (lam_7 T) = T ∧
          (∀ l : ℝ, (∑ i ∈ F07, (i : ℝ) * gaussWeight l i) / partitionFn S07 l = T → l = lam_7 T) ∧
          dualValue S07 T = Real.log (partitionFn S07 (lam_7 T)) - lam_7 T * T) ∧
      (∀ {T : ℝ}, 0 < T →
        1 + extendedGaussianMean q (lam_0 T - q) = T ∧
          (∀ l : ℝ, 1 + extendedGaussianMean q (l - q) = T → l = lam_0 T) ∧
          dualValue Sge0 T = Real.log (partitionFn Sge0 (lam_0 T)) - lam_0 T * T)) ∧
     ((∀ td ∈ Set.Icc (0 : ℝ) (1 + deltaStar),
        HasDerivAt phaseGain7 (lam_7 (phaseTarget td) - lam_0 (phaseTarget td)) td ∧
          deriv phaseGain7 td = lam_7 (phaseTarget td) - lam_0 (phaseTarget td) ∧
          deriv phaseGain7 td ≤ deriv phaseGain7 0) ∧
      deriv phaseGain7 0 < Real.log (52127 / 52232) ∧
      Real.log (52127 / 52232) < -(1 / 500 : ℝ) ∧
      (∀ td ∈ Set.Icc (0 : ℝ) (1 + deltaStar),
        V_7 (lam_7 (phaseTarget td)) < 351 / 250 ∧
          (141 / 100 : ℝ) < V_0 (lam_0 (phaseTarget td)) ∧
          HasDerivAt (deriv phaseGain7)
            ((V_0 (lam_0 (phaseTarget td)))⁻¹ - (V_7 (lam_7 (phaseTarget td)))⁻¹) td ∧
          deriv (deriv phaseGain7) td =
            (V_0 (lam_0 (phaseTarget td)))⁻¹ - (V_7 (lam_7 (phaseTarget td)))⁻¹ ∧
          deriv (deriv phaseGain7) td < 100 / 141 - 250 / 351) ∧
      (100 / 141 - 250 / 351 : ℝ) < -(1 / 350 : ℝ) ∧
      StrictAntiOn phaseGain7 (Set.Icc 0 (1 + deltaStar)) ∧
      StrictConcaveOn ℝ (Set.Icc 0 (1 + deltaStar)) phaseGain7)) ∧
    -- 2. Exact endpoint extrema and `[0.08063, 0.08589]` rational brackets:
    ((sInf (phaseGain7 '' Set.Icc deltaStar (1 + deltaStar)) = phaseGain7 (1 + deltaStar) ∧
      sSup (phaseGain7 '' Set.Icc deltaStar (1 + deltaStar)) = phaseGain7 deltaStar ∧
      (∀ td ∈ Set.Icc deltaStar (1 + deltaStar),
        phaseGain7 (1 + deltaStar) ≤ phaseGain7 td ∧ phaseGain7 td ≤ phaseGain7 deltaStar) ∧
      Real.log (391 / 200) < 67129 / 100000 ∧
      (67129 / 100000 : ℝ) < phaseGain7 (1 + deltaStar) ∧
      phaseGain7 (1 + deltaStar) < 67130 / 100000 ∧
      (69030 / 100000 : ℝ) < phaseGain7 deltaStar ∧
      phaseGain7 deltaStar < 69031 / 100000 ∧
      (69038 / 100000 : ℝ) < phaseGain7 0 ∧
      phaseGain7 0 < 69039 / 100000) ∧
     (c₇ = (Real.log 2) ^ 2 / 4 * phaseGain7 (1 + deltaStar) ∧
      c₇ = lowerPhaseCoeff7 (1 + deltaStar) ∧
      C₇ = upperPhaseCoeff7 (1 + deltaStar) ∧
      (8063 / 100000 : ℝ) < c₇ ∧ c₇ < 8064 / 100000 ∧
      (8588 / 100000 : ℝ) < C₇ ∧ C₇ < 8589 / 100000 ∧
      (∀ n : ℕ,
        c₇ ≤ lowerPhaseCoeff7 (shiftedPhase (phaseDelta n)) ∧
          upperPhaseCoeff7 (shiftedPhase (phaseDelta n)) ≤ C₇))) ∧
    -- 3. Moving-corridor (`u₁`) and constant-corridor (`u₂`, including `[0.08063, 0.08589]`) `Phase Refinement`:
    ((∃ eps : ℕ → ℝ,
        (∃ C₁ : ℝ, 0 < C₁ ∧ (∀ n : ℕ, 0 ≤ eps n) ∧
          ∀ n : ℕ, 3 ≤ n → eps n ≤ C₁ * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ∧
        (let lo : ℕ → ℝ := fun n ↦ lowerPhaseCoeff7 (shiftedPhase (phaseDelta n)) - eps n
         let hi : ℕ → ℝ := fun n ↦ upperPhaseCoeff7 (shiftedPhase (phaseDelta n)) + eps n
         (∀ᶠ n : ℕ in atTop,
           (randomGraphMeasure n).real {G : LabeledGraph n | W n G ∉ Set.Icc (lo n) (hi n)} ≤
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
                 Tendsto (fun n : ℕ ↦ ∫ ω : Ω, (D_ph n ω) ^ p ∂ℙ) atTop (nhds 0))))) ∧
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
                  C' * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3)))) ∧
      (∀ {ϑ : ℝ}, ϑ ∈ Set.Ioo (0 : ℝ) 1 →
        let η_sharp : ℝ := min (c₇ - 8063 / 100000) (8589 / 100000 - C₇)
        0 < η_sharp ∧
        (∀ᶠ n : ℕ in atTop,
          (randomGraphMeasure n).real (twoSidedGapEvent (8063 / 100000) (8589 / 100000) n)ᶜ ≤
            2 * Real.exp (-ϑ ^ 2 * η_sharp ^ 2 * (n : ℝ) / (2 * (Real.log (n : ℝ)) ^ 6))) ∧
        (∃ N : ℕ,
          ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
            (G : ∀ m : ℕ, Ω → LabeledGraph m),
            (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
            (∀ n ≥ N,
              ℙ.real {ω : Ω | ∃ m ≥ n, W m (G m ω) ∉ Set.Icc (8063 / 100000) (8589 / 100000)} ≤
                2 * Real.exp (-ϑ ^ 2 * η_sharp ^ 2 * (n : ℝ) / (2 * (Real.log (n : ℝ)) ^ 6))) ∧
            (∀ᵐ ω ∂ℙ, ∀ᶠ n : ℕ in atTop,
              W n (G n ω) ∈ Set.Icc (8063 / 100000) (8589 / 100000))))) := by
  intro lam_7 lam_0 V_7 V_0 c₇ C₇ W corrDist
  have hext := phaseGain7_extrema_and_c7_C7_bounds_v17
  obtain ⟨_, hmov_pack, hconst_pack⟩ :=
    erdos625_phaseRefinement_movingCorridor_unconditional.{u₁, u₂}
  refine ⟨phaseGain7_smooth_and_concavity_core_v17, hext, ⟨hmov_pack, hconst_pack, ?_⟩⟩
  intro ϑ hϑ η_sharp
  have hc7_lo : (8063 / 100000 : ℝ) < c₇ := hext.2.2.2.2.1
  have hC7_hi : C₇ < 8589 / 100000 := hext.2.2.2.2.2.2.2.1
  have hη_pos : 0 < η_sharp := lt_min (sub_pos.mpr hc7_lo) (sub_pos.mpr hC7_hi)
  obtain ⟨ht1, _, N, hN⟩ := hconst_pack hc7_lo hC7_hi hϑ
  refine ⟨hη_pos, ht1, N, ?_⟩
  intro Ω _ ℙ _ G hMarg
  refine ⟨(hN ℙ G hMarg).1, ?_⟩
  filter_upwards [(hN ℙ G hMarg).2] with ω hω
  filter_upwards [hω, eventually_ge_atTop 2] with n hn hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hsc_nn : 0 ≤ (Real.log (n : ℝ)) ^ 3 / (n : ℝ) := div_nonneg (pow_nonneg hL_pos.le 3) hn_pos.le
  exact ⟨(mul_scale_cancel_v17 hn_pos.ne' hL_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left hn.1 hsc_nn),
    (mul_le_mul_of_nonneg_left hn.2 hsc_nn).trans_eq (mul_scale_cancel_v17 hn_pos.ne' hL_pos.ne')⟩

/-!
## 4. Pillar 1 — Periodic Continuity, Strict Concavity & Interior Peak of `Υ_*`, and Pure Base-`2` Series
-/

private theorem gaussWeight_and_partitionFn_Sge1_mono_v17 {l₁ l₂ : ℝ} (hle : l₁ ≤ l₂) :
    (∀ i : ℤ, 1 ≤ i → gaussWeight l₁ i ≤ gaussWeight l₂ i) ∧
      partitionFn Sge1 l₁ ≤ partitionFn Sge1 l₂ := by
  have hw : ∀ i : ℤ, 1 ≤ i → gaussWeight l₁ i ≤ gaussWeight l₂ i := by
    intro i hi
    unfold gaussWeight
    exact Real.exp_le_exp.mpr (sub_le_sub_right
      (mul_le_mul_of_nonneg_right hle (by exact_mod_cast (by omega : 0 ≤ i))) _)
  refine ⟨hw, ?_⟩
  unfold partitionFn
  rw [tsum_subtype Sge1 (gaussWeight l₁), tsum_subtype Sge1 (gaussWeight l₂)]
  refine Summable.tsum_le_tsum (fun i ↦ ?_)
    ((summable_gaussWeight l₁).indicator Sge1) ((summable_gaussWeight l₂).indicator Sge1)
  by_cases hi : i ∈ Sge1
  · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi]; exact hw i hi
  · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi]

private theorem partitionFn_Sge1_yTilt_bounds_v17 {y : ℝ} (hy : 0 < y) (hy16 : y ≤ 16) :
    ninePartY_v17 y ≤ partitionFn Sge1 (yTilt y) ∧
      partitionFn Sge1 (yTilt y) ≤ sge1Bound9Y_v17 y := by
  obtain ⟨hlo, hhi, -, -⟩ := sge1_bounds_at_yTilt_v17 hy hy16
  rw [partitionFn_Sge1_eq_shift_extendedGaussian]
  have hS : Real.exp (2 * yTilt y - 2 * q) = y ^ 2 / 2 := by
    unfold yTilt q
    rw [show 2 * (Real.log 2 / 2 + Real.log y) - 2 * Real.log 2 =
      2 * Real.log y - Real.log 2 by ring, Real.exp_sub,
      show (2 : ℝ) * Real.log y = ((2 : ℕ) : ℝ) * Real.log y by norm_num,
      Real.exp_nat_mul, Real.exp_log hy, Real.exp_log two_pos]
  rw [hS]
  exact ⟨hlo, hhi⟩

private theorem log_partitionFn_Sge1_sub_ge_at_tilt_v17 {u : ℝ} (hu : 1 < u) (l : ℝ) :
    Real.log (partitionFn Sge1 (sge1Tilt u)) - sge1Tilt u * u ≤
      Real.log (partitionFn Sge1 l) - l * u := by
  have ht : -1 < u - 2 := by linarith
  have hrew : ∀ x : ℝ,
      Real.log (partitionFn Sge1 x) - x * u =
        (Real.log (extendedGaussianPartition q (x - 2 * q)) - (x - 2 * q) * (u - 2)) -
          2 * q * (u - 1) := fun x ↦ by
    rw [partitionFn_Sge1_eq_shift_extendedGaussian x,
      Real.log_mul (Real.exp_pos _).ne' (extendedGaussianPartition_ne_zero q_pos),
      Real.log_exp]; ring
  rw [hrew (sge1Tilt u), hrew l,
    show sge1Tilt u - 2 * q = extendedGaussianTilt q (u - 2) by unfold sge1Tilt; ring]
  have hmean_μ := extendedGaussianMean_extendedGaussianTilt q_pos ht
  set μ : ℝ := extendedGaussianTilt q (u - 2)
  set l' : ℝ := l - 2 * q
  let φ : ℝ → ℝ := fun x ↦ Real.log (extendedGaussianPartition q x) - x * (u - 2)
  have hderiv : ∀ x : ℝ, HasDerivAt φ (extendedGaussianMean q x - (u - 2)) x := fun x ↦ by
    have hlog := (hasDerivAt_extendedGaussianPartition q x q_pos).log
      (extendedGaussianPartition_ne_zero q_pos)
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

private theorem dualValue_Sge1_bounds_of_yTilt_bracket_v17 {ya yb T : ℝ}
    (hya : 0 < ya) (hya16 : ya ≤ 16) (hyb : 0 < yb) (hyb16 : yb ≤ 16) (hyab : ya ≤ yb)
    (hm_gt1 : 1 < nineMeanY_v17 ya)
    (hT_lo : sge1MeanUb9Y_v17 ya ≤ T) (hT_hi : T ≤ nineMeanY_v17 yb) :
    Real.log (ninePartY_v17 ya) - yTilt ya * nineMeanY_v17 ya - yTilt yb * (T - nineMeanY_v17 ya) ≤
        dualValue Sge1 T ∧
      dualValue Sge1 T ≤ Real.log (sge1Bound9Y_v17 ya) - yTilt ya * T := by
  obtain ⟨_, _, hM_ya_lo, hM_ya_hi⟩ := sge1_bounds_at_yTilt_v17 hya hya16
  obtain ⟨_, _, hM_yb_lo, _⟩ := sge1_bounds_at_yTilt_v17 hyb hyb16
  set u_a : ℝ := extendedGaussianMean q (yTilt ya - 2 * q) + 2
  have hu_a_gt1 : 1 < u_a := lt_of_lt_of_le hm_gt1 hM_ya_lo
  have hT_gt1 : 1 < T := lt_of_lt_of_le hu_a_gt1 (hM_ya_hi.trans hT_lo)
  obtain ⟨hZ_ya_lo, hZ_ya_hi⟩ := partitionFn_Sge1_yTilt_bounds_v17 hya hya16
  have hP9_pos : 0 < ninePartY_v17 ya := by
    have := sevenPartY_pos hya; unfold ninePartY_v17; positivity
  have hZya_pos : 0 < partitionFn Sge1 (yTilt ya) := lt_of_lt_of_le hP9_pos hZ_ya_lo
  have hdual_eq := dualValue_Sge1_eq_at_sge1Tilt hT_gt1
  refine ⟨?_, ?_⟩
  · set lam : ℝ := sge1Tilt T
    have hmean_lam : extendedGaussianMean q (lam - 2 * q) = T - 2 := by
      have hl : lam - 2 * q = extendedGaussianTilt q (T - 2) := by dsimp [lam]; unfold sge1Tilt; ring
      rw [hl, extendedGaussianMean_extendedGaussianTilt q_pos (by linarith : -1 < T - 2)]
    have hlam_le : lam ≤ yTilt yb := by
      by_contra hgt
      have hlt : yTilt yb - 2 * q < lam - 2 * q := by linarith
      linarith [strictMono_extendedGaussianMean q q_pos hlt, hmean_lam, hT_hi, hM_yb_lo]
    have htilt_ua : sge1Tilt u_a = yTilt ya := by
      have ht : extendedGaussianTilt q (u_a - 2) = yTilt ya - 2 * q :=
        (eq_extendedGaussianTilt_of_extendedGaussianMean_eq q_pos
          (by linarith : -1 < u_a - 2) (by dsimp [u_a]; ring)).symm
      unfold sge1Tilt; linarith
    have hmin_ua := log_partitionFn_Sge1_sub_ge_at_tilt_v17 hu_a_gt1 lam
    rw [htilt_ua] at hmin_ua
    have hlog_ge : Real.log (ninePartY_v17 ya) ≤ Real.log (partitionFn Sge1 (yTilt ya)) :=
      Real.log_le_log hP9_pos hZ_ya_lo
    have hyTilt_le : yTilt ya ≤ yTilt yb := by
      unfold yTilt; linarith [Real.log_le_log hya hyab]
    have hT_ge_ua : 0 ≤ T - u_a := by linarith [hM_ya_hi, hT_lo]
    have hua_ge_m9 : 0 ≤ u_a - nineMeanY_v17 ya := by linarith [hM_ya_lo]
    have h1 : -lam * (T - u_a) ≥ -yTilt yb * (T - u_a) := by nlinarith
    have h2 : (yTilt yb - yTilt ya) * (u_a - nineMeanY_v17 ya) ≥ 0 :=
      mul_nonneg (by linarith) hua_ge_m9
    rw [hdual_eq]
    change _ ≤ Real.log (partitionFn Sge1 lam) - lam * T
    linarith
  · rw [hdual_eq]
    have hmin_T := log_partitionFn_Sge1_sub_ge_at_tilt_v17 hT_gt1 (yTilt ya)
    have hlog_le : Real.log (partitionFn Sge1 (yTilt ya)) ≤ Real.log (sge1Bound9Y_v17 ya) :=
      Real.log_le_log hZya_pos hZ_ya_hi
    linarith

private noncomputable def F_star_v17 (d : ℝ) : ℝ :=
  if d ≤ criticalPhaseX0 then
    cappedDualValue Sge1 (capThresholdTheta d) (phaseTarget d)
  else
    dualValue Sge1 (phaseTarget d)

private noncomputable def Psi_v17 (d : ℝ) : ℝ :=
  (dualValue Sge1 (phaseTarget d) - F_star_v17 d) / (4 * Real.log 2)

private noncomputable def kappa_st_v17 : ℝ :=
  3 - Real.log 2 + (1 - 2 / Real.log 2) * Real.log (Real.log 2) -
    (1 / 2 : ℝ) * Real.log (Real.pi * Real.log 2)

private noncomputable def Upsilon_v17 (d : ℝ) : ℝ :=
  kappa_st_v17 + (Real.log 2 / 2) * (phaseTarget d) ^ 2 + dualValue Sge1 (phaseTarget d)

private noncomputable def Upsilon_star_v17 (d : ℝ) : ℝ :=
  kappa_st_v17 + (Real.log 2 / 2) * (phaseTarget d) ^ 2 + F_star_v17 d

private noncomputable def tilde_Upsilon_star_v17 (x : ℝ) : ℝ :=
  Upsilon_star_v17 (x - (⌊x⌋ : ℝ))

private noncomputable def Theta_v17 (d : ℝ) : ℝ :=
  (3 - Real.log 2 - (1 / 2 : ℝ) * Real.log Real.pi +
      (Real.log 2 / 2) * (phaseTarget d) ^ 2 + dualValue Sge1 (phaseTarget d)) /
    (4 * Real.log 2)

private noncomputable def Theta_star_v17 (d : ℝ) : ℝ :=
  Theta_v17 d - Psi_v17 d

private noncomputable def g1_v17 (x : ℝ) : ℝ := (-x - Real.log (1 - x)) / x ^ 2

private noncomputable def θ1_fn_v17 (x : ℝ) : ℝ := (Real.log 2 / 2) / g1_v17 (capThresholdTheta x)

private noncomputable def u_fn_v17 (x : ℝ) : ℝ := (phaseTarget x - 1) / (1 - capThresholdTheta x)

private noncomputable def r_star_chi_v17 (n : ℕ) : ℝ :=
  if 5 ≤ n then
    (n : ℝ) / phaseRootS0 n -
      (Real.log 2) ^ 2 / 4 *
        ((2 / Real.log 2 - 1 / 2) * Real.log (Real.log (n : ℝ)) +
          Upsilon_star_v17 (phaseDelta n)) *
        ((n : ℝ) / (Real.log (n : ℝ)) ^ 3)
  else 0

private noncomputable def r_star_zeta_v17 (n : ℕ) : ℝ :=
  if 5 ≤ n then
    r_star_chi_v17 n - (1 / 4 : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3)
  else 0

private noncomputable def r_poly_chi_v17 (n : ℕ) : ℝ :=
  if 5 ≤ n then
    (n : ℝ) / (2 * Real.logb 2 (n : ℝ)) +
      (Real.logb 2 (Real.logb 2 (n : ℝ)) + 1) / 2 *
        ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) +
      ((1 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 +
          (9 / 8 - 1 / (2 * Real.log 2)) * Real.logb 2 (Real.logb 2 (n : ℝ)) +
          1 / 2 - Theta_star_v17 (phaseDelta n)) *
        ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3)
  else 0

private noncomputable def r_poly_zeta_v17 (n : ℕ) : ℝ :=
  if 5 ≤ n then
    r_poly_chi_v17 n - (1 / 4 : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3)
  else 0

private theorem upsilon_slope0_lt_v17 :
    sge1Tilt (phaseTarget 0) - Real.log 2 * phaseTarget 0 < -(1 / 200 : ℝ) := by
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hqlo := Real.log_two_gt_d9
  have hqhi := Real.log_two_lt_d9
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v17
  set T0 : ℝ := phaseTarget 0
  have hT0_def : T0 = 1 + 2 / Real.log 2 := by unfold T0 phaseTarget; ring
  obtain ⟨_, _, hM_yb, _⟩ := sge1_bounds_at_yTilt_v17 (y := 51979 / 5000) (by norm_num) (by norm_num)
  have hyb_gt : T0 < nineMeanY_v17 (51979 / 5000) := by
    have : 1 + (288539009 / 100000000 : ℝ) < nineMeanY_v17 (51979 / 5000) := by
      unfold nineMeanY_v17 nineFirstY_v17 sevenFirstY ninePartY_v17 sevenPartY; norm_num
    linarith only [this, hT0_def, h2hi]
  have hM_t0 : 2 + extendedGaussianMean q (sge1Tilt T0 - 2 * q) = T0 := by
    have hl : sge1Tilt T0 - 2 * q = extendedGaussianTilt q (T0 - 2) := by unfold sge1Tilt; ring
    rw [hl, extendedGaussianMean_extendedGaussianTilt q_pos (by linarith only [hT0_def, h2lo])]; ring
  have hl0_le : sge1Tilt T0 < yTilt (51979 / 5000) := by
    have hlt : sge1Tilt T0 - 2 * q < yTilt (51979 / 5000) - 2 * q := by
      apply (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp
      calc extendedGaussianMean q (sge1Tilt T0 - 2 * q)
          = T0 - 2 := by linarith only [hM_t0]
        _ < nineMeanY_v17 (51979 / 5000) - 2 := sub_lt_sub_right hyb_gt 2
        _ ≤ extendedGaussianMean q (yTilt (51979 / 5000) - 2 * q) := sub_le_iff_le_add.mpr hM_yb
    linarith only [hlt]
  have hc16 : -(4 * (0.6931471808 : ℝ)) ≤ Real.log (1 / 16) := by
    rw [one_div, Real.log_inv, show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith only [hqhi]
  have hinv := log_ge_of_artanh (m := 5000 / 51979) (c := 1 / 16) (u := 1326963 / 6250000)
    (lc := -(4 * (0.6931471808 : ℝ))) (L := 215593421 / 500000000)
    (by norm_num) hc16 (by norm_num) (by norm_num) (by norm_num) 6
    (by norm_num [Finset.sum_range_succ])
  rw [show (5000 / 51979 : ℝ) = (51979 / 5000 : ℝ)⁻¹ by norm_num, Real.log_inv] at hinv
  have hprod : Real.log 2 * T0 = Real.log 2 + 2 := by
    rw [hT0_def]; field_simp [hq_pos.ne']
  unfold yTilt at hl0_le
  linarith only [hl0_le, hinv, hprod, hqlo]

private theorem upsilon_smooth_concavity_and_jump_v17 :
    ContDiffOn ℝ (⊤ : ℕ∞) Upsilon_v17 (Set.Icc 0 1) ∧
    (∀ r : ℕ, ContDiffOn ℝ r Upsilon_v17 (Set.Icc 0 1)) ∧
    (∀ d ∈ Set.Icc (0 : ℝ) 1,
      extendedGaussianRawVariance q (sge1Tilt (phaseTarget d) - 2 * q) < 57 / 40 ∧
      HasDerivAt Upsilon_v17 (sge1Tilt (phaseTarget d) - Real.log 2 * phaseTarget d) d ∧
      deriv Upsilon_v17 d = sge1Tilt (phaseTarget d) - Real.log 2 * phaseTarget d ∧
      deriv Upsilon_v17 d ≤ deriv Upsilon_v17 0 ∧
      HasDerivAt (deriv Upsilon_v17)
        (Real.log 2 - (extendedGaussianRawVariance q (sge1Tilt (phaseTarget d) - 2 * q))⁻¹) d ∧
      deriv (deriv Upsilon_v17) d =
        Real.log 2 - (extendedGaussianRawVariance q (sge1Tilt (phaseTarget d) - 2 * q))⁻¹ ∧
      deriv (deriv Upsilon_v17) d < -(1 / 120 : ℝ)) ∧
    deriv Upsilon_v17 0 < -(1 / 200 : ℝ) ∧
    StrictAntiOn Upsilon_v17 (Set.Icc 0 1) ∧
    StrictConcaveOn ℝ (Set.Icc 0 1) Upsilon_v17 ∧
    Tendsto Upsilon_v17 (nhdsWithin 1 (Set.Iio 1)) (nhds (Upsilon_v17 1)) ∧
    Upsilon_v17 0 - Upsilon_v17 1 = 4 * Real.log 2 * Psi_v17 0 ∧
    0 < Upsilon_v17 0 - Upsilon_v17 1 ∧
    (∀ d ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ Upsilon_v17 d ∧ DifferentiableAt ℝ (deriv Upsilon_v17) d) := by
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hqhi := Real.log_two_lt_d9
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v17
  obtain ⟨_, hdual1_sm, hd_dual1, _, _⟩ := contDiffOn_sge1Tilt_and_dualValue_v17
  let U_open : Set ℝ := Set.Ioo (-1 : ℝ) 2
  have hU_open : IsOpen U_open := isOpen_Ioo
  have hsub_U : Set.Icc (0 : ℝ) 1 ⊆ U_open := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hT_gt1_U : ∀ d ∈ U_open, 1 < phaseTarget d := fun d hd ↦ by
    unfold phaseTarget; linarith [hd.2, h2lo]
  have hT_sm : ContDiff ℝ (⊤ : ℕ∞) phaseTarget := by unfold phaseTarget; fun_prop
  have hUps_sm_U : ContDiffOn ℝ (⊤ : ℕ∞) Upsilon_v17 U_open := by
    unfold Upsilon_v17
    exact (contDiffOn_const.add (contDiffOn_const.mul (hT_sm.contDiffOn.pow 2))).add
      (hdual1_sm.comp hT_sm.contDiffOn fun d hd ↦ hT_gt1_U d hd)
  have hUps_sm : ContDiffOn ℝ (⊤ : ℕ∞) Upsilon_v17 (Set.Icc 0 1) := hUps_sm_U.mono hsub_U
  have hd1_U : ∀ d ∈ U_open,
      HasDerivAt Upsilon_v17 (sge1Tilt (phaseTarget d) - Real.log 2 * phaseTarget d) d := by
    intro d hd
    have hd_T : HasDerivAt phaseTarget (-1) d :=
      ((hasDerivAt_const d _).sub (hasDerivAt_id d)).congr_deriv (by ring)
    have hd_sq : HasDerivAt (fun x ↦ (Real.log 2 / 2) * (phaseTarget x) ^ 2)
        (-Real.log 2 * phaseTarget d) d :=
      ((hd_T.pow 2).const_mul (Real.log 2 / 2)).congr_deriv (by ring)
    have hd_F : HasDerivAt (fun x ↦ dualValue Sge1 (phaseTarget x))
        (sge1Tilt (phaseTarget d)) d :=
      (show HasDerivAt ((dualValue Sge1) ∘ phaseTarget) _ d from
        HasDerivAt.comp d (hd_dual1 (hT_gt1_U d hd)) hd_T).congr_deriv (by ring)
    unfold Upsilon_v17
    exact (((hasDerivAt_const d kappa_st_v17).add hd_sq).add hd_F).congr_deriv (by ring)
  have hd2_U : ∀ d ∈ U_open,
      HasDerivAt (deriv Upsilon_v17)
        (Real.log 2 - (extendedGaussianRawVariance q (sge1Tilt (phaseTarget d) - 2 * q))⁻¹) d := by
    intro d hd
    have hd_T : HasDerivAt phaseTarget (-1) d :=
      ((hasDerivAt_const d _).sub (hasDerivAt_id d)).congr_deriv (by ring)
    have hd_lam : HasDerivAt (fun x ↦ sge1Tilt (phaseTarget x))
        (-(extendedGaussianRawVariance q (sge1Tilt (phaseTarget d) - 2 * q))⁻¹) d :=
      (show HasDerivAt (sge1Tilt ∘ phaseTarget) _ d from
        HasDerivAt.comp d (hasDerivAt_sge1Tilt_local_v17 (hT_gt1_U d hd)) hd_T).congr_deriv
        (by ring)
    have hd_lin : HasDerivAt (fun x ↦ Real.log 2 * phaseTarget x) (-Real.log 2) d :=
      (hd_T.const_mul (Real.log 2)).congr_deriv (by ring)
    have hev : deriv Upsilon_v17 =ᶠ[nhds d]
        fun x ↦ sge1Tilt (phaseTarget x) - Real.log 2 * phaseTarget x := by
      filter_upwards [hU_open.mem_nhds hd] with x hx
      exact (hd1_U x hx).deriv
    exact ((hd_lam.sub hd_lin).congr_of_eventuallyEq hev).congr_deriv (by ring)
  have hV_lt : ∀ d ∈ Set.Icc (0 : ℝ) 1,
      extendedGaussianRawVariance q (sge1Tilt (phaseTarget d) - 2 * q) < 57 / 40 := by
    intro d hd
    set T := phaseTarget d
    have hT_lo : 288539008 / 100000000 ≤ T := by dsimp [T]; unfold phaseTarget; linarith [hd.2, h2lo]
    have hT_hi : T ≤ 388539009 / 100000000 := by dsimp [T]; unfold phaseTarget; linarith [hd.1, h2hi]
    have hM_T : 2 + extendedGaussianMean q (sge1Tilt T - 2 * q) = T := by
      have hl : sge1Tilt T - 2 * q = extendedGaussianTilt q (T - 2) := by unfold sge1Tilt; ring
      rw [hl, extendedGaussianMean_extendedGaussianTilt q_pos (by linarith)]; ring
    obtain ⟨_, _, _, hM_a⟩ := sge1_bounds_at_yTilt_v17 (y := 19 / 4) (by norm_num) (by norm_num)
    obtain ⟨_, _, hM_b, _⟩ := sge1_bounds_at_yTilt_v17 (y := 209 / 20) (by norm_num) (by norm_num)
    have hlam_in : sge1Tilt T ∈ Set.Icc (yTilt (19 / 4)) (yTilt (209 / 20)) := by
      constructor
      · by_contra hlt
        have hm := strictMono_extendedGaussianMean q q_pos
          (show sge1Tilt T - 2 * q < yTilt (19 / 4) - 2 * q by linarith)
        have ha : sge1MeanUb9Y_v17 (19 / 4) < 288539008 / 100000000 := by
          unfold sge1MeanUb9Y_v17 nineFirstY_v17 sevenFirstY ninePartY_v17 sevenPartY; norm_num
        linarith only [hm, hM_T, hM_a, ha, hT_lo]
      · by_contra hgt
        have hm := strictMono_extendedGaussianMean q q_pos
          (show yTilt (209 / 20) - 2 * q < sge1Tilt T - 2 * q by linarith)
        have hb : (388539009 / 100000000 : ℝ) < nineMeanY_v17 (209 / 20) := by
          unfold nineMeanY_v17 nineFirstY_v17 sevenFirstY ninePartY_v17 sevenPartY; norm_num
        linarith only [hm, hM_T, hM_b, hb, hT_hi]
    exact sge1Var_lt_57_div_40_on_band_v17 hlam_in
  have hd2_neg : ∀ d ∈ Set.Icc (0 : ℝ) 1,
      deriv (deriv Upsilon_v17) d < -(1 / 120 : ℝ) := by
    intro d hd
    have hV := hV_lt d hd
    have hV_pos := extendedGaussianRawVariance_pos q (sge1Tilt (phaseTarget d) - 2 * q) q_pos
    have hinv : (40 / 57 : ℝ) <
        (extendedGaussianRawVariance q (sge1Tilt (phaseTarget d) - 2 * q))⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) hV_pos]; norm_num; exact hV
    rw [(hd2_U d (hsub_U hd)).deriv]
    linarith [hqhi, hinv]
  have hanti_d1 : StrictAntiOn (deriv Upsilon_v17) (Set.Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (fun d hd ↦ (hd2_U d (hsub_U hd)).continuousAt.continuousWithinAt)
    intro d hd; rw [interior_Icc] at hd
    linarith [hd2_neg d ⟨hd.1.le, hd.2.le⟩]
  have hconc : StrictConcaveOn ℝ (Set.Icc 0 1) Upsilon_v17 := by
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 1) hUps_sm.continuousOn ?_
    rw [interior_Icc]; exact hanti_d1.mono Set.Ioo_subset_Icc_self
  have hd0_lt : deriv Upsilon_v17 0 < -(1 / 200 : ℝ) := by
    rw [(hd1_U 0 (hsub_U ⟨le_rfl, zero_le_one⟩)).deriv]
    exact upsilon_slope0_lt_v17
  have hanti : StrictAntiOn Upsilon_v17 (Set.Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 1) hUps_sm.continuousOn
    intro d hd; rw [interior_Icc] at hd
    have hle0 := hanti_d1.antitoneOn ⟨le_rfl, zero_le_one⟩ ⟨hd.1.le, hd.2.le⟩ hd.1.le
    linarith [hd0_lt, hle0]
  have htend1 : Tendsto Upsilon_v17 (nhdsWithin 1 (Set.Iio 1)) (nhds (Upsilon_v17 1)) :=
    ((hUps_sm_U.continuousOn 1 (hsub_U ⟨zero_le_one, le_rfl⟩)).continuousAt
      (hU_open.mem_nhds (hsub_U ⟨zero_le_one, le_rfl⟩))).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hPsi0_eq, hPsi0_lo, _, _, _, _, _, _, _, _⟩ :=
    boundaryPenaltyPsi_c1_convex_and_quadratic_bounds
  change Psi_v17 0 = (dualValue Sge1 (phaseTarget 0) -
    dualValue (shiftSupportOne Sge1) (phaseTarget 0)) / (4 * Real.log 2) at hPsi0_eq
  change (73 / 10000 : ℝ) < Psi_v17 0 at hPsi0_lo
  set T0 : ℝ := phaseTarget 0
  have hT0_def : T0 = 1 + 2 / Real.log 2 := by unfold T0 phaseTarget; ring
  have hT1_eq : phaseTarget 1 = T0 - 1 := by unfold T0 phaseTarget; ring
  have hT0m1_gt1 : 1 < T0 - 1 := by linarith [hT0_def, h2lo]
  have hshift_T0 : dualValue (shiftSupportOne Sge1) T0 =
      dualValue Sge1 (T0 - 1) - 2 - Real.log 2 / 2 := by
    have h := dualValue_shiftSupportOne (S := Sge1) (T := T0 - 1) ⟨1, show (1 : ℤ) ≤ 1 from le_rfl⟩
      ⟨Real.log (partitionFn Sge1 (sge1Tilt (T0 - 1))) - sge1Tilt (T0 - 1) * (T0 - 1), by
        rintro _ ⟨l, rfl⟩; exact log_partitionFn_Sge1_sub_ge_at_tilt_v17 hT0m1_gt1 l⟩
    rw [show T0 - 1 + 1 = T0 by ring] at h
    rw [h, hT0_def]
    have hmul : Real.log 2 * (1 + 2 / Real.log 2) = Real.log 2 + 2 := by field_simp [hq_pos.ne']
    linarith
  have hjump : Upsilon_v17 0 - Upsilon_v17 1 = 4 * Real.log 2 * Psi_v17 0 := by
    rw [hPsi0_eq, show 4 * Real.log 2 *
        ((dualValue Sge1 T0 - dualValue (shiftSupportOne Sge1) T0) / (4 * Real.log 2)) =
      dualValue Sge1 T0 - dualValue (shiftSupportOne Sge1) T0 by field_simp [hq_pos.ne']]
    unfold Upsilon_v17
    rw [show phaseTarget 0 = T0 from rfl, hT1_eq, hshift_T0]
    have hsq_diff : (Real.log 2 / 2) * T0 ^ 2 - (Real.log 2 / 2) * (T0 - 1) ^ 2 =
        2 + Real.log 2 / 2 := by
      rw [hT0_def]; field_simp [hq_pos.ne']; ring
    linarith
  refine ⟨hUps_sm, fun r ↦ (contDiffOn_infty.mp hUps_sm) r, fun d hd ↦ ?_,
    hd0_lt, hanti, hconc, htend1, hjump, by rw [hjump]; positivity,
    fun d hd ↦ ⟨(hd1_U d (hsub_U ⟨hd.1.le, hd.2.le⟩)).differentiableAt,
      (hd2_U d (hsub_U ⟨hd.1.le, hd.2.le⟩)).differentiableAt⟩⟩
  exact ⟨hV_lt d hd, hd1_U d (hsub_U hd), (hd1_U d (hsub_U hd)).deriv,
    hanti_d1.antitoneOn ⟨le_rfl, zero_le_one⟩ hd hd.1,
    hd2_U d (hsub_U hd), (hd2_U d (hsub_U hd)).deriv, hd2_neg d hd⟩

private theorem upsilon_star_continuity_and_periodic_v17 :
    Upsilon_star_v17 0 = Upsilon_v17 1 ∧
    Upsilon_star_v17 1 = Upsilon_star_v17 0 ∧
    (∀ d : ℝ, criticalPhaseX0 ≤ d → Upsilon_star_v17 d = Upsilon_v17 d) ∧
    ContinuousOn Upsilon_star_v17 (Set.Icc 0 1) ∧
    Tendsto Upsilon_star_v17 (nhdsWithin 1 (Set.Iio 1)) (nhds (Upsilon_star_v17 0)) ∧
    ContDiffOn ℝ 1 Upsilon_star_v17 (Set.Ioo 0 1) ∧
    ContDiffOn ℝ 2 Upsilon_star_v17 (Set.Ioo 0 criticalPhaseX0) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) Upsilon_star_v17 (Set.Ioo criticalPhaseX0 1) ∧
    (∀ x : ℝ, tilde_Upsilon_star_v17 (x + 1) = tilde_Upsilon_star_v17 x) ∧
    (∀ d ∈ Set.Ico (0 : ℝ) 1, tilde_Upsilon_star_v17 d = Upsilon_star_v17 d) ∧
    tilde_Upsilon_star_v17 1 = Upsilon_star_v17 0 ∧
    Continuous tilde_Upsilon_star_v17 ∧
    ContDiffOn ℝ 1 tilde_Upsilon_star_v17 {x : ℝ | ∀ m : ℤ, x ≠ (m : ℝ)} ∧
    ContDiffOn ℝ 2 tilde_Upsilon_star_v17
      {x : ℝ | (∀ m : ℤ, x ≠ (m : ℝ)) ∧ (∀ m : ℤ, x ≠ criticalPhaseX0 + (m : ℝ))} := by
  obtain ⟨⟨hx0_lo, hx0_hi⟩, _, _, _⟩ := criticalPhaseX0_bounds_and_sign
  have hx0_pos : 0 < criticalPhaseX0 := lt_trans (by norm_num) hx0_lo
  have hx0_lt1 : criticalPhaseX0 < 1 := lt_trans hx0_hi (by norm_num)
  obtain ⟨hUps_sm, hUps_r, _, _, _, _, _, hjump, _, _⟩ := upsilon_smooth_concavity_and_jump_v17
  obtain ⟨_, _, _, _, _, _, hPsi_C1, _, _, _, _, _, _, _, _, _, _, _, _, hPsi_zero_Ico⟩ :=
    boundaryPenaltyPsi_c1_convex_and_quadratic_bounds
  obtain ⟨_, _, ⟨_, hPsi_C2_0x0, _⟩, _, _, _, _⟩ :=
    boundaryPenaltyPsi_c2_criticalCurvature_and_sharpBounds
  obtain ⟨_, ⟨hUps_rel, _, hUps_star_cont_Ico, _⟩, _, _⟩ :=
    explicit_fourthOrder_corridorRoot_and_benchmarks
  change ContDiffOn ℝ 1 Psi_v17 (Set.Ioo 0 1) at hPsi_C1
  change ContDiffOn ℝ 2 Psi_v17 (Set.Ioo 0 criticalPhaseX0) at hPsi_C2_0x0
  change ∀ d ∈ Set.Ico criticalPhaseX0 1, Psi_v17 d = 0 at hPsi_zero_Ico
  change ∀ d : ℝ, Upsilon_star_v17 d = Upsilon_v17 d - 4 * Real.log 2 * Psi_v17 d at hUps_rel
  change ContinuousOn Upsilon_star_v17 (Set.Ico 0 1) at hUps_star_cont_Ico
  have hUps_star_eq_ge : ∀ d : ℝ, criticalPhaseX0 ≤ d → Upsilon_star_v17 d = Upsilon_v17 d := by
    intro d hd
    rcases eq_or_lt_of_le hd with rfl | hgt
    · rw [hUps_rel, hPsi_zero_Ico criticalPhaseX0 ⟨le_rfl, hx0_lt1⟩, mul_zero, sub_zero]
    · unfold Upsilon_star_v17 Upsilon_v17 F_star_v17
      rw [if_neg (not_le.mpr hgt)]
  have hUps_star_0 : Upsilon_star_v17 0 = Upsilon_v17 1 := by
    rw [hUps_rel 0]; linarith only [hjump]
  have hUps_star_1 : Upsilon_star_v17 1 = Upsilon_star_v17 0 := by
    rw [hUps_star_eq_ge 1 hx0_lt1.le, hUps_star_0]
  have hUps_star_cont_Icc : ContinuousOn Upsilon_star_v17 (Set.Icc 0 1) := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hlt1
    · have h1 : ContinuousWithinAt Upsilon_v17 (Set.Icc 0 1) 1 :=
        hUps_sm.continuousOn 1 ⟨zero_le_one, le_rfl⟩
      refine h1.congr_of_eventuallyEq ?_ (hUps_star_eq_ge 1 hx0_lt1.le)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx0_lt1)] with y hy
      exact hUps_star_eq_ge y (le_of_lt hy)
    · refine (hUps_star_cont_Ico x ⟨hx.1, hlt1⟩).mono_of_mem_nhdsWithin ?_
      exact Filter.mem_of_superset
        (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlt1)))
        fun y ⟨hy1, hy2⟩ ↦ ⟨hy1.1, hy2⟩
  have htend1_star : Tendsto Upsilon_star_v17 (nhdsWithin 1 (Set.Iio 1)) (nhds (Upsilon_star_v17 0)) := by
    rw [← hUps_star_1]
    refine (hUps_star_cont_Icc 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left ?_
    rw [nhdsWithin_le_iff]
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with y hy1 hy0
    exact ⟨le_of_lt hy0, le_of_lt hy1⟩
  have hUps_star_fun : Upsilon_star_v17 = fun d ↦ Upsilon_v17 d - 4 * Real.log 2 * Psi_v17 d :=
    funext hUps_rel
  have hC1_star : ContDiffOn ℝ 1 Upsilon_star_v17 (Set.Ioo 0 1) := by
    rw [hUps_star_fun]
    exact ((hUps_r 1).mono Set.Ioo_subset_Icc_self).sub (contDiffOn_const.mul hPsi_C1)
  have hC2_star_0x0 : ContDiffOn ℝ 2 Upsilon_star_v17 (Set.Ioo 0 criticalPhaseX0) := by
    rw [hUps_star_fun]
    exact ((hUps_r 2).mono fun x hx ↦ ⟨hx.1.le, le_trans hx.2.le hx0_lt1.le⟩).sub
      (contDiffOn_const.mul hPsi_C2_0x0)
  have hCinf_star_x01 : ContDiffOn ℝ (⊤ : ℕ∞) Upsilon_star_v17 (Set.Ioo criticalPhaseX0 1) :=
    (hUps_sm.mono fun x hx ↦ ⟨le_trans hx0_pos.le hx.1.le, hx.2.le⟩).congr
      fun x hx ↦ hUps_star_eq_ge x hx.1.le
  have hper : ∀ x : ℝ, tilde_Upsilon_star_v17 (x + 1) = tilde_Upsilon_star_v17 x := by
    intro x; unfold tilde_Upsilon_star_v17
    rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Int.floor_add_intCast, Int.cast_add, Int.cast_one]
    congr 1; ring
  have hon_Ico : ∀ d ∈ Set.Ico (0 : ℝ) 1, tilde_Upsilon_star_v17 d = Upsilon_star_v17 d := by
    intro d hd; unfold tilde_Upsilon_star_v17
    have hfl : ⌊d⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hd.1, by simpa using hd.2⟩
    rw [hfl]; simp
  have hat_1 : tilde_Upsilon_star_v17 1 = Upsilon_star_v17 0 := by
    have h0 := hper 0; rw [zero_add] at h0
    rw [h0, hon_Ico 0 ⟨le_rfl, zero_lt_one⟩]
  have hlocal_eq : ∀ (m : ℤ) {x : ℝ}, x ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1) →
      tilde_Upsilon_star_v17 x = Upsilon_star_v17 (x - (m : ℝ)) := by
    intro m x hx
    unfold tilde_Upsilon_star_v17
    have hfl : ⌊x⌋ = m := Int.floor_eq_iff.mpr ⟨hx.1.le, hx.2⟩
    rw [hfl]
  have hcont_tilde : Continuous tilde_Upsilon_star_v17 := by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hint : ∃ m : ℤ, x₀ = (m : ℝ)
    · rcases hint with ⟨m, rfl⟩
      have hval_m : tilde_Upsilon_star_v17 (m : ℝ) = Upsilon_star_v17 0 := by
        unfold tilde_Upsilon_star_v17; rw [Int.floor_intCast, sub_self]
      rw [continuousAt_iff_continuous_left_right]
      constructor
      · rw [ContinuousWithinAt, hval_m, ← hUps_star_1]
        have hmap : Tendsto (fun x : ℝ ↦ x - ((m : ℝ) - 1))
            (nhdsWithin (m : ℝ) (Set.Iic (m : ℝ))) (nhdsWithin 1 (Set.Icc 0 1)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have ht : Tendsto (fun x : ℝ ↦ x - ((m : ℝ) - 1))
                (nhdsWithin (m : ℝ) (Set.Iic (m : ℝ))) (nhds ((m : ℝ) - ((m : ℝ) - 1))) :=
              ((continuous_id.sub continuous_const).tendsto (m : ℝ)).mono_left nhdsWithin_le_nhds
            rwa [show (m : ℝ) - ((m : ℝ) - 1) = 1 by ring] at ht
          · filter_upwards [self_mem_nhdsWithin,
              nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : (m : ℝ) - 1 < (m : ℝ)))] with x hx1 hx2
            have hx_le : x ≤ (m : ℝ) := hx1
            have hx_gt : (m : ℝ) - 1 < x := hx2
            exact ⟨by linarith only [hx_gt], by linarith only [hx_le]⟩
        refine ((hUps_star_cont_Icc 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hmap).congr' ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : (m : ℝ) - 1 < (m : ℝ)))] with x hx1 hx2
        have hx_le : x ≤ (m : ℝ) := hx1
        have hx_gt : (m : ℝ) - 1 < x := hx2
        rcases eq_or_lt_of_le hx_le with rfl | hlt
        · dsimp only [Function.comp_apply]
          rw [show (m : ℝ) - ((m : ℝ) - 1) = 1 by ring, hval_m, hUps_star_1]
        · dsimp only [Function.comp_apply]
          have hfl : ⌊x⌋ = m - 1 := Int.floor_eq_iff.mpr
            ⟨by push_cast; linarith only [hx_gt], by push_cast; linarith only [hlt]⟩
          unfold tilde_Upsilon_star_v17; rw [hfl]; push_cast; rfl
      · rw [ContinuousWithinAt, hval_m]
        have hmap : Tendsto (fun x : ℝ ↦ x - (m : ℝ))
            (nhdsWithin (m : ℝ) (Set.Ici (m : ℝ))) (nhdsWithin 0 (Set.Icc 0 1)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · rw [show (0 : ℝ) = (m : ℝ) - (m : ℝ) by ring]
            exact ((continuous_id.sub continuous_const :
              Continuous fun x : ℝ ↦ x - (m : ℝ)).tendsto (m : ℝ)).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin,
              nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : (m : ℝ) < (m : ℝ) + 1))] with x hx1 hx2
            have hx_ge : (m : ℝ) ≤ x := hx1
            have hx_lt : x < (m : ℝ) + 1 := hx2
            exact ⟨by linarith only [hx_ge], by linarith only [hx_lt]⟩
        refine ((hUps_star_cont_Icc 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hmap).congr' ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : (m : ℝ) < (m : ℝ) + 1))] with x hx1 hx2
        have hx_ge : (m : ℝ) ≤ x := hx1
        rcases eq_or_lt_of_le hx_ge with rfl | hgt
        · dsimp only [Function.comp_apply]; rw [sub_self, hval_m]
        · exact (hlocal_eq m ⟨hgt, hx2⟩).symm
    · have hint' : ∀ m : ℤ, x₀ ≠ (m : ℝ) := fun m hm ↦ hint ⟨m, hm⟩
      set m : ℤ := ⌊x₀⌋
      have hx_in : x₀ ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1) :=
        ⟨lt_of_le_of_ne (Int.floor_le x₀) (hint' m).symm, Int.lt_floor_add_one x₀⟩
      have hd_in : x₀ - (m : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by linarith only [hx_in.1], by linarith only [hx_in.2]⟩
      have hsub_at : ContinuousAt (fun x : ℝ ↦ x - (m : ℝ)) x₀ :=
        (continuous_id.sub continuous_const).continuousAt
      have hc_at : ContinuousAt (fun x : ℝ ↦ Upsilon_star_v17 (x - (m : ℝ))) x₀ :=
        show ContinuousAt (Upsilon_star_v17 ∘ fun x : ℝ ↦ x - (m : ℝ)) x₀ from
          ContinuousAt.comp
            ((hC1_star.continuousOn _ hd_in).continuousAt (Ioo_mem_nhds hd_in.1 hd_in.2))
            hsub_at
      refine hc_at.congr ?_
      filter_upwards [Ioo_mem_nhds hx_in.1 hx_in.2] with x hx
      exact (hlocal_eq m hx).symm
  have hC1_tilde : ContDiffOn ℝ 1 tilde_Upsilon_star_v17 {x : ℝ | ∀ m : ℤ, x ≠ (m : ℝ)} := by
    intro x₀ hx₀
    set m : ℤ := ⌊x₀⌋
    have hx_in : x₀ ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1) :=
      ⟨lt_of_le_of_ne (Int.floor_le x₀) (hx₀ m).symm, Int.lt_floor_add_one x₀⟩
    have hd_in : x₀ - (m : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith only [hx_in.1], by linarith only [hx_in.2]⟩
    have hc : ContDiffAt ℝ 1 (fun x : ℝ ↦ Upsilon_star_v17 (x - (m : ℝ))) x₀ :=
      (hC1_star.contDiffAt (Ioo_mem_nhds hd_in.1 hd_in.2)).comp x₀
        (contDiff_id.sub contDiff_const).contDiffAt
    refine (hc.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [Ioo_mem_nhds hx_in.1 hx_in.2] with x hx
    exact hlocal_eq m hx
  have hC2_tilde : ContDiffOn ℝ 2 tilde_Upsilon_star_v17
      {x : ℝ | (∀ m : ℤ, x ≠ (m : ℝ)) ∧ (∀ m : ℤ, x ≠ criticalPhaseX0 + (m : ℝ))} := by
    intro x₀ ⟨hx_int, hx_crit⟩
    set m : ℤ := ⌊x₀⌋
    have hx_in : x₀ ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1) :=
      ⟨lt_of_le_of_ne (Int.floor_le x₀) (hx_int m).symm, Int.lt_floor_add_one x₀⟩
    have hd_in : x₀ - (m : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith only [hx_in.1], by linarith only [hx_in.2]⟩
    have hd_ne : x₀ - (m : ℝ) ≠ criticalPhaseX0 := by
      intro heq; exact hx_crit m (by linarith only [heq])
    have hc_base : ContDiffAt ℝ 2 Upsilon_star_v17 (x₀ - (m : ℝ)) := by
      rcases lt_or_gt_of_ne hd_ne with hlt | hgt
      · exact hC2_star_0x0.contDiffAt (Ioo_mem_nhds hd_in.1 hlt)
      · exact ((contDiffOn_infty.mp hCinf_star_x01) 2).contDiffAt (Ioo_mem_nhds hgt hd_in.2)
    have hc : ContDiffAt ℝ 2 (fun x : ℝ ↦ Upsilon_star_v17 (x - (m : ℝ))) x₀ :=
      hc_base.comp x₀ (contDiff_id.sub contDiff_const).contDiffAt
    refine (hc.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [Ioo_mem_nhds hx_in.1 hx_in.2] with x hx
    exact hlocal_eq m hx
  exact ⟨hUps_star_0, hUps_star_1, hUps_star_eq_ge, hUps_star_cont_Icc, htend1_star,
    hC1_star, hC2_star_0x0, hCinf_star_x01, hper, hon_Ico, hat_1,
    hcont_tilde, hC1_tilde, hC2_tilde⟩

private theorem phiInfAux_deg5_and_g1_bounds_v17 {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt phiInfAux (g1_v17 p) p ∧
    1 / 2 + p / 3 < g1_v17 p ∧
    g1_v17 p < 1 / 2 + p / (3 * (1 - p)) ∧
    (1 - p) * (-1 - p / 2 - p ^ 2 / 3 - p ^ 3 / 4) - p ^ 4 / 5 < phiInfAux p ∧
    phiInfAux p < (1 - p) * (-1 - p / 2 - p ^ 2 / 3 - p ^ 3 / 4) := by
  have hp0 : p ≠ 0 := hp.1.ne'
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have h1mp : 1 - p ≠ 0 := h1mp_pos.ne'
  have hd_1mp : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) p :=
    ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).congr_deriv (by ring)
  have hd_g : HasDerivAt phiInfAux (g1_v17 p) p := by
    unfold phiInfAux
    exact ((hd_1mp.mul (hd_1mp.log h1mp)).div (hasDerivAt_id p) hp0).congr_deriv
      (by simp only [Pi.mul_apply, id_eq]; unfold g1_v17; field_simp [hp0, h1mp]; ring)
  have hlog_deg4_ub : Real.log (1 - p) < -p - p ^ 2 / 2 - p ^ 3 / 3 - p ^ 4 / 4 := by
    let f4 : ℝ → ℝ := fun x ↦ -Real.log (1 - x) - x - x ^ 2 / 2 - x ^ 3 / 3 - x ^ 4 / 4
    have hdf4 : ∀ x ∈ Set.Icc (0 : ℝ) p, HasDerivAt f4 (x ^ 4 / (1 - x)) x := fun x hx ↦ by
      have h1x : 1 - x ≠ 0 := by linarith [hx.2, hp.2]
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
        ((hasDerivAt_const x 1).sub (hasDerivAt_id x)).congr_deriv (by ring)
      exact ((((((hd1.log h1x).neg.sub (hasDerivAt_id x)).sub
        ((hasDerivAt_pow 2 x).div_const 2)).sub
        ((hasDerivAt_pow 3 x).div_const 3)).sub
        ((hasDerivAt_pow 4 x).div_const 4))).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.reduceSub]; field_simp [h1x]; ring)
    have hcont4 : ContinuousOn f4 (Set.Icc 0 p) :=
      fun x hx ↦ (hdf4 x hx).continuousAt.continuousWithinAt
    have hpos : 0 < f4 p := by
      have hf0 : f4 0 = 0 := by simp [f4]
      rw [← hf0]
      exact strictMonoOn_of_deriv_pos (convex_Icc 0 p) hcont4 (fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(hdf4 x ⟨hx.1.le, hx.2.le⟩).deriv]
        exact div_pos (pow_pos hx.1 4) (by linarith [hx.2, hp.2]))
        ⟨le_rfl, hp.1.le⟩ ⟨hp.1.le, le_rfl⟩ hp.1
    dsimp [f4] at hpos; linarith
  have hg1_hi : g1_v17 p < 1 / 2 + p / (3 * (1 - p)) := by
    let k3 : ℝ → ℝ := fun x ↦ Real.log (1 - x) + x + x ^ 2 / 2 + x ^ 3 / (3 * (1 - p))
    have hdk3 : ∀ x ∈ Set.Icc (0 : ℝ) p,
        HasDerivAt k3 (x ^ 2 / (1 - p) - x ^ 2 / (1 - x)) x := fun x hx ↦ by
      have h1x : 1 - x ≠ 0 := by linarith [hx.2, hp.2]
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
        ((hasDerivAt_const x 1).sub (hasDerivAt_id x)).congr_deriv (by ring)
      exact (((((hd1.log h1x).add (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 3 x).div_const (3 * (1 - p))))).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.reduceSub]; field_simp [h1x, h1mp]; ring)
    have hcont3 : ContinuousOn k3 (Set.Icc 0 p) :=
      fun x hx ↦ (hdk3 x hx).continuousAt.continuousWithinAt
    have hpos : 0 < k3 p := by
      have hk0 : k3 0 = 0 := by simp [k3]
      rw [← hk0]
      exact strictMonoOn_of_deriv_pos (convex_Icc 0 p) hcont3 (fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(hdk3 x ⟨hx.1.le, hx.2.le⟩).deriv, sub_pos]
        exact div_lt_div_of_pos_left (pow_pos hx.1 2) h1mp_pos (by linarith [hx.2]))
        ⟨le_rfl, hp.1.le⟩ ⟨hp.1.le, le_rfl⟩ hp.1
    dsimp [k3] at hpos
    unfold g1_v17; rw [div_lt_iff₀ (sq_pos_of_pos hp.1)]
    have hrew : (1 / 2 + p / (3 * (1 - p))) * p ^ 2 = p ^ 2 / 2 + p ^ 3 / (3 * (1 - p)) := by ring
    linarith
  have hlog_deg5_lb :
      -(p + p ^ 2 / 2 + p ^ 3 / 3 + p ^ 4 / 4 + p ^ 5 / (5 * (1 - p))) < Real.log (1 - p) := by
    let k5 : ℝ → ℝ :=
      fun x ↦ Real.log (1 - x) + x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4 + x ^ 5 / (5 * (1 - p))
    have hdk5 : ∀ x ∈ Set.Icc (0 : ℝ) p,
        HasDerivAt k5 (x ^ 4 / (1 - p) - x ^ 4 / (1 - x)) x := fun x hx ↦ by
      have h1x : 1 - x ≠ 0 := by linarith [hx.2, hp.2]
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
        ((hasDerivAt_const x 1).sub (hasDerivAt_id x)).congr_deriv (by ring)
      exact (((((((hd1.log h1x).add (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 3 x).div_const 3)).add
        ((hasDerivAt_pow 4 x).div_const 4)).add
        ((hasDerivAt_pow 5 x).div_const (5 * (1 - p))))).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.reduceSub]; field_simp [h1x, h1mp]; ring)
    have hcont5 : ContinuousOn k5 (Set.Icc 0 p) :=
      fun x hx ↦ (hdk5 x hx).continuousAt.continuousWithinAt
    have hpos : 0 < k5 p := by
      have hk0 : k5 0 = 0 := by simp [k5]
      rw [← hk0]
      exact strictMonoOn_of_deriv_pos (convex_Icc 0 p) hcont5 (fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(hdk5 x ⟨hx.1.le, hx.2.le⟩).deriv, sub_pos]
        exact div_lt_div_of_pos_left (pow_pos hx.1 4) h1mp_pos (by linarith [hx.2]))
        ⟨le_rfl, hp.1.le⟩ ⟨hp.1.le, le_rfl⟩ hp.1
    dsimp [k5] at hpos; linarith
  have hg1_lo : 1 / 2 + p / 3 < g1_v17 p := by
    unfold g1_v17; rw [lt_div_iff₀ (sq_pos_of_pos hp.1)]
    have hp4 : 0 < p ^ 4 / 4 := by positivity
    nlinarith [hlog_deg4_ub, hp4]
  have hphi_ub : phiInfAux p < (1 - p) * (-1 - p / 2 - p ^ 2 / 3 - p ^ 3 / 4) := by
    unfold phiInfAux; rw [div_lt_iff₀ hp.1]
    have hm := mul_lt_mul_of_pos_left hlog_deg4_ub h1mp_pos
    linarith [show (1 - p) * (-p - p ^ 2 / 2 - p ^ 3 / 3 - p ^ 4 / 4) =
      (1 - p) * (-1 - p / 2 - p ^ 2 / 3 - p ^ 3 / 4) * p by ring]
  have hphi_lb : (1 - p) * (-1 - p / 2 - p ^ 2 / 3 - p ^ 3 / 4) - p ^ 4 / 5 < phiInfAux p := by
    unfold phiInfAux; rw [lt_div_iff₀ hp.1]
    have hm := mul_lt_mul_of_pos_left hlog_deg5_lb h1mp_pos
    have hid : (1 - p) * (-(p + p ^ 2 / 2 + p ^ 3 / 3 + p ^ 4 / 4 + p ^ 5 / (5 * (1 - p)))) =
        ((1 - p) * (-1 - p / 2 - p ^ 2 / 3 - p ^ 3 / 4) - p ^ 4 / 5) * p := by
      field_simp [h1mp]; ring
    linarith
  exact ⟨hd_g, hg1_lo, hg1_hi, hphi_lb, hphi_ub⟩

private theorem hasDerivAt_capThresholdTheta_local_v17 {d : ℝ}
    (hd : d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0) :
    capThresholdTheta d ∈ Set.Ioo (0 : ℝ) (2 / 99) ∧
      HasDerivAt capThresholdTheta (θ1_fn_v17 d) d := by
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hth_299 := boundaryPenaltyPsi_c1_convex_and_quadratic_bounds.1
  set θ : ℝ := capThresholdTheta d
  obtain ⟨⟨hth_lo, _⟩, -, -⟩ := capThresholdTheta_pos_spec ⟨hd.1, hd.2.le⟩
  have hθ_pos : 0 < θ := lt_trans (mul_pos (half_pos hq_pos) hd.1) hth_lo
  have hθ_hi : θ < 2 / 99 := (hth_299 d ⟨hd.1.le, hd.2.le⟩).2
  have hθ_ioo1 : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hθ_pos, by linarith only [hθ_hi]⟩
  obtain ⟨hd_g, hg1_lo, _, _, _⟩ := phiInfAux_deg5_and_g1_bounds_v17 hθ_ioo1
  have hg1_pos : 0 < g1_v17 θ := lt_trans (by positivity : (0 : ℝ) < 1 / 2 + θ / 3) hg1_lo
  refine ⟨⟨hθ_pos, hθ_hi⟩, ?_⟩
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set ε₁ : ℝ := min (g1_v17 θ / 2) (c * (g1_v17 θ) ^ 2 / Real.log 2)
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hg1_pos) (by positivity)
  have hg_little := (hasDerivAt_iff_isLittleO.mp hd_g).bound hε₁_pos
  have hcont_th : ContinuousAt capThresholdTheta d :=
    (continuousOn_capThresholdTheta d ⟨hd.1.le, hd.2.le⟩).continuousAt (Icc_mem_nhds hd.1 hd.2)
  have hnear : ∀ᶠ d' : ℝ in nhds d,
      d' ∈ Set.Ioo (0 : ℝ) criticalPhaseX0 ∧
      ‖phiInfAux (capThresholdTheta d') - phiInfAux θ - (capThresholdTheta d' - θ) • g1_v17 θ‖ ≤
        ε₁ * ‖capThresholdTheta d' - θ‖ :=
    ((eventually_gt_nhds hd.1).and (eventually_lt_nhds hd.2)).and
      (hcont_th.tendsto.eventually hg_little)
  filter_upwards [hnear] with d' ⟨hd'_mem, herr⟩
  simp only [smul_eq_mul, Real.norm_eq_abs] at herr ⊢
  set θ_d' : ℝ := capThresholdTheta d'
  have hdiff_g : phiInfAux θ_d' - phiInfAux θ = (Real.log 2 / 2) * (d' - d) := by
    have h1 := phiInfAux_capThresholdTheta_add_target ⟨hd'_mem.1, hd'_mem.2.le⟩ d
    have h2 := phiInfAux_capThresholdTheta_add_target ⟨hd.1, hd.2.le⟩ d
    rw [sub_self, mul_zero] at h2; dsimp [θ_d', θ]; linarith only [h1, h2]
  rw [hdiff_g] at herr
  have hrev : g1_v17 θ * |θ_d' - θ| - |(Real.log 2 / 2) * (d' - d)| ≤
      |(Real.log 2 / 2) * (d' - d) - (θ_d' - θ) * g1_v17 θ| := by
    have h := abs_sub_abs_le_abs_sub ((θ_d' - θ) * g1_v17 θ) ((Real.log 2 / 2) * (d' - d))
    rwa [abs_sub_comm, abs_mul, abs_of_pos hg1_pos, mul_comm] at h
  have hlip_raw : (g1_v17 θ / 2) * |θ_d' - θ| ≤ (Real.log 2 / 2) * |d' - d| := by
    have habs_rhs : |(Real.log 2 / 2) * (d' - d)| = (Real.log 2 / 2) * |d' - d| := by
      rw [abs_mul, abs_of_pos (half_pos hq_pos)]
    have hm_e : ε₁ * |θ_d' - θ| ≤ (g1_v17 θ / 2) * |θ_d' - θ| :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
    linarith only [herr, hrev, habs_rhs, hm_e]
  have hlip : |θ_d' - θ| ≤ (Real.log 2 / g1_v17 θ) * |d' - d| := by
    rw [← le_div_iff₀' (half_pos hg1_pos)] at hlip_raw
    exact hlip_raw.trans_eq (by field_simp [hg1_pos.ne'])
  have halg : θ_d' - θ - (d' - d) * θ1_fn_v17 d =
      -((Real.log 2 / 2 * (d' - d) - (θ_d' - θ) * g1_v17 θ) / g1_v17 θ) := by
    have hg1_ne : g1_v17 θ ≠ 0 := hg1_pos.ne'
    change θ_d' - θ - (d' - d) * ((Real.log 2 / 2) / g1_v17 θ) = _
    generalize g1_v17 θ = G at hg1_ne ⊢
    field_simp [hg1_ne]; ring
  rw [halg, abs_neg, abs_div, abs_of_pos hg1_pos, div_le_iff₀ hg1_pos]
  calc |Real.log 2 / 2 * (d' - d) - (θ_d' - θ) * g1_v17 θ|
      ≤ ε₁ * |θ_d' - θ| := herr
    _ ≤ ε₁ * ((Real.log 2 / g1_v17 θ) * |d' - d|) := mul_le_mul_of_nonneg_left hlip hε₁_pos.le
    _ ≤ (c * (g1_v17 θ) ^ 2 / Real.log 2) * ((Real.log 2 / g1_v17 θ) * |d' - d|) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = c * |d' - d| * g1_v17 θ := by field_simp [hq_pos.ne', hg1_pos.ne']

private theorem upsilon_star_strictConcave_and_formulas_v17 :
    (∀ d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0,
      deriv (deriv Upsilon_star_v17) d < -(119 / 5 : ℝ)) ∧
    (∀ d ∈ Set.Ioo criticalPhaseX0 1,
      deriv (deriv Upsilon_star_v17) d = deriv (deriv Upsilon_v17) d ∧
        deriv (deriv Upsilon_star_v17) d < -(1 / 120 : ℝ)) ∧
    StrictAntiOn (deriv Upsilon_star_v17) (Set.Ioo 0 1) ∧
    StrictConcaveOn ℝ (Set.Icc 0 1) Upsilon_star_v17 ∧
    (∀ d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0,
      capThresholdTheta d ∈ Set.Ioo (0 : ℝ) (2 / 99) ∧
      HasDerivAt capThresholdTheta (θ1_fn_v17 d) d ∧
      Upsilon_star_v17 d =
        kappa_st_v17 + (Real.log 2 / 2) * (2 / Real.log 2 - d) ^ 2 +
          (capThresholdTheta d * Real.log (1 / capThresholdTheta d) +
            capThresholdTheta d * (1 - Real.log 2 / 2 * d)) +
          (1 - capThresholdTheta d) * dualValue Sge1 (u_fn_v17 d) ∧
      deriv Upsilon_star_v17 d =
        sge1Tilt (u_fn_v17 d) + Real.log 2 * d - 2 +
          θ1_fn_v17 d * (Real.log ((1 - capThresholdTheta d) / capThresholdTheta d) -
            Real.log (partitionFn Sge1 (sge1Tilt (u_fn_v17 d))))) := by
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hqlo := Real.log_two_gt_d9
  obtain ⟨h2lo, _⟩ := two_div_log_two_bounds_d8_v17
  obtain ⟨⟨hx0_lo, hx0_hi⟩, _, _, _⟩ := criticalPhaseX0_bounds_and_sign
  have hx0_pos : 0 < criticalPhaseX0 := lt_trans (by norm_num) hx0_lo
  have hx0_lt1 : criticalPhaseX0 < 1 := lt_trans hx0_hi (by norm_num)
  obtain ⟨_, _, hUps_d, _, _, _, _, _, _, hUps_diff⟩ := upsilon_smooth_concavity_and_jump_v17
  obtain ⟨_, _, hUps_star_eq_ge, hUps_star_cont_Icc, _, hC1_star, _, _, _, _, _, _, _, _⟩ :=
    upsilon_star_continuity_and_periodic_v17
  obtain ⟨_, _, hd_dual1, _, _⟩ := contDiffOn_sge1Tilt_and_dualValue_v17
  obtain ⟨_, _, _, hPsi_d2_gt435, _, _, _⟩ :=
    boundaryPenaltyPsi_c2_criticalCurvature_and_sharpBounds
  obtain ⟨_, ⟨hUps_rel, _, _, _⟩, _, _⟩ :=
    explicit_fourthOrder_corridorRoot_and_benchmarks
  change ∀ d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0, (43 / 5 : ℝ) < deriv (deriv Psi_v17) d at hPsi_d2_gt435
  change ∀ d : ℝ, Upsilon_star_v17 d = Upsilon_v17 d - 4 * Real.log 2 * Psi_v17 d at hUps_rel
  obtain ⟨_, _, _, _, _, hPsi_diff_01, _, _, _, _, _, _, _, _, _, _, hPsi_diff2_0x0, _, _, _⟩ :=
    boundaryPenaltyPsi_c1_convex_and_quadratic_bounds
  change DifferentiableOn ℝ Psi_v17 (Set.Ioo 0 1) at hPsi_diff_01
  change ∀ d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0,
    DifferentiableAt ℝ (deriv Psi_v17) d ∧ 8 < deriv (deriv Psi_v17) d at hPsi_diff2_0x0
  have hd2_0x0 : ∀ d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0,
      deriv (deriv Upsilon_star_v17) d < -(119 / 5 : ℝ) := by
    intro d hd
    have hev_d1 : deriv Upsilon_star_v17 =ᶠ[nhds d]
        fun x ↦ deriv Upsilon_v17 x - 4 * Real.log 2 * deriv Psi_v17 x := by
      filter_upwards [Ioo_mem_nhds hd.1 hd.2] with x hx
      have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 hx0_lt1⟩
      have hdU := (hUps_diff x hx01).1.hasDerivAt
      have hdP := ((hPsi_diff_01 x hx01).differentiableAt (Ioo_mem_nhds hx01.1 hx01.2)).hasDerivAt
      exact ((hdU.sub (hdP.const_mul (4 * Real.log 2))).congr_of_eventuallyEq
        (Eventually.of_forall hUps_rel)).deriv
    have hd_U2 := (hUps_diff d ⟨hd.1, lt_trans hd.2 hx0_lt1⟩).2.hasDerivAt
    have hd_P2 := (hPsi_diff2_0x0 d hd).1.hasDerivAt
    have hd2_eq : deriv (deriv Upsilon_star_v17) d =
        deriv (deriv Upsilon_v17) d - 4 * Real.log 2 * deriv (deriv Psi_v17) d :=
      ((hd_U2.sub (hd_P2.const_mul (4 * Real.log 2))).congr_of_eventuallyEq hev_d1).deriv
    rw [hd2_eq]
    have hU_neg := (hUps_d d ⟨hd.1.le, (lt_trans hd.2 hx0_lt1).le⟩).2.2.2.2.2.2
    have hP_pos := hPsi_d2_gt435 d hd
    nlinarith only [hqlo, hU_neg, hP_pos]
  have hd2_x01 : ∀ d ∈ Set.Ioo criticalPhaseX0 1,
      deriv (deriv Upsilon_star_v17) d = deriv (deriv Upsilon_v17) d ∧
        deriv (deriv Upsilon_star_v17) d < -(1 / 120 : ℝ) := by
    intro d hd
    have hev_d1 : deriv Upsilon_star_v17 =ᶠ[nhds d] deriv Upsilon_v17 := by
      filter_upwards [Ioo_mem_nhds hd.1 hd.2] with x hx
      have hev_x : Upsilon_star_v17 =ᶠ[nhds x] Upsilon_v17 := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact hUps_star_eq_ge y hy.1.le
      exact hev_x.deriv_eq
    have heq2 : deriv (deriv Upsilon_star_v17) d = deriv (deriv Upsilon_v17) d := hev_d1.deriv_eq
    exact ⟨heq2, heq2 ▸ (hUps_d d ⟨(lt_trans hx0_pos hd.1).le, hd.2.le⟩).2.2.2.2.2.2⟩
  have hCont_d1 : ContinuousOn (deriv Upsilon_star_v17) (Set.Ioo 0 1) := by
    have h01 : ContDiffOn ℝ (0 + 1) Upsilon_star_v17 (Set.Ioo 0 1) := hC1_star
    exact contDiffOn_zero.mp (((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp h01).2.2)
  have hanti_left : ∀ {a b : ℝ}, 0 < a → a < b → b ≤ criticalPhaseX0 →
      deriv Upsilon_star_v17 b < deriv Upsilon_star_v17 a := by
    intro a b ha hab hb
    exact strictAntiOn_of_deriv_neg (convex_Icc a b)
      (hCont_d1.mono fun x hx ↦ ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 (lt_of_le_of_lt hb hx0_lt1)⟩)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        linarith only [hd2_0x0 x ⟨lt_trans ha hx.1, lt_of_lt_of_le hx.2 hb⟩])
      ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  have hanti_right : ∀ {a b : ℝ}, criticalPhaseX0 ≤ a → a < b → b < 1 →
      deriv Upsilon_star_v17 b < deriv Upsilon_star_v17 a := by
    intro a b ha hab hb
    exact strictAntiOn_of_deriv_neg (convex_Icc a b)
      (hCont_d1.mono fun x hx ↦ ⟨lt_of_lt_of_le (lt_of_lt_of_le hx0_pos ha) hx.1, lt_of_le_of_lt hx.2 hb⟩)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        linarith only [(hd2_x01 x ⟨lt_of_le_of_lt ha hx.1, lt_trans hx.2 hb⟩).2])
      ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  have hanti_d1_01 : StrictAntiOn (deriv Upsilon_star_v17) (Set.Ioo 0 1) := by
    intro a ha b hb hab
    by_cases hb_le : b ≤ criticalPhaseX0
    · exact hanti_left ha.1 hab hb_le
    · by_cases ha_ge : criticalPhaseX0 ≤ a
      · exact hanti_right ha_ge hab hb.2
      · exact lt_trans (hanti_right le_rfl (not_le.mp hb_le) hb.2)
          (hanti_left ha.1 (not_le.mp ha_ge) le_rfl)
  have hconc_star : StrictConcaveOn ℝ (Set.Icc 0 1) Upsilon_star_v17 :=
    StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 1) hUps_star_cont_Icc (by rwa [interior_Icc])
  have hval_raw : ∀ x ∈ Set.Ioo (0 : ℝ) criticalPhaseX0,
      Upsilon_star_v17 x =
        kappa_st_v17 + (Real.log 2 / 2) * (2 / Real.log 2 - x) ^ 2 +
          binEntropy (capThresholdTheta x) +
          (1 - capThresholdTheta x) * dualValue Sge1 (u_fn_v17 x) := by
    intro x hx
    obtain ⟨hx_th, _⟩ := hasDerivAt_capThresholdTheta_local_v17 hx
    have h1m_pos : 0 < 1 - capThresholdTheta x := by linarith only [hx_th.2]
    have hu_gt1 : 1 < u_fn_v17 x := by
      unfold u_fn_v17 phaseTarget; rw [lt_div_iff₀ h1m_pos]
      linarith only [hx.2, hx0_hi, h2lo, hx_th.1]
    have hdiff_eq : Sge1 \ {1} = shiftSupportOne Sge1 := by
      ext j; simp only [shiftSupportOne, Sge1, Set.mem_setOf_eq, Set.mem_sdiff,
        Set.mem_singleton_iff]; omega
    have harg : (phaseTarget x - capThresholdTheta x) / (1 - capThresholdTheta x) = u_fn_v17 x + 1 := by
      unfold u_fn_v17; field_simp [h1m_pos.ne']; ring
    have hsh := dualValue_shiftSupportOne (S := Sge1) (T := u_fn_v17 x) ⟨1, show (1 : ℤ) ≤ 1 from le_rfl⟩
      ⟨Real.log (partitionFn Sge1 (sge1Tilt (u_fn_v17 x))) - sge1Tilt (u_fn_v17 x) * u_fn_v17 x, by
        rintro _ ⟨l, rfl⟩; exact log_partitionFn_Sge1_sub_ge_at_tilt_v17 hu_gt1 l⟩
    have h1mu : (1 - capThresholdTheta x) * u_fn_v17 x = phaseTarget x - 1 := by
      unfold u_fn_v17; field_simp [h1m_pos.ne']
    unfold Upsilon_star_v17 F_star_v17 kappa_st_v17
    rw [if_pos hx.2.le]
    unfold cappedDualValue
    rw [hdiff_eq, harg, hsh]
    unfold phaseTarget at h1mu ⊢
    linear_combination -Real.log 2 * h1mu
  refine ⟨hd2_0x0, hd2_x01, hanti_d1_01, hconc_star, fun d hd ↦ ?_⟩
  obtain ⟨hθ_ioo, hd_θ⟩ := hasDerivAt_capThresholdTheta_local_v17 hd
  set θ : ℝ := capThresholdTheta d
  set θ' : ℝ := θ1_fn_v17 d
  set u : ℝ := u_fn_v17 d
  have h1mθ_pos : 0 < 1 - θ := by linarith only [hθ_ioo.2]
  have hu_gt1 : 1 < u := by
    dsimp [u]; unfold u_fn_v17 phaseTarget; rw [lt_div_iff₀ h1mθ_pos]
    linarith only [hd.2, hx0_hi, h2lo, hθ_ioo.1]
  have hbin_eq : binEntropy θ = θ * Real.log (1 / θ) + θ * (1 - Real.log 2 / 2 * d) := by
    obtain ⟨_, _, hθ_spec⟩ := capThresholdTheta_pos_spec ⟨hd.1, hd.2.le⟩
    rw [half_log_two_mul_phaseTarget_sub_one] at hθ_spec
    have hphi_eq : phiInfAux θ = -1 + Real.log 2 / 2 * d := by dsimp [θ]; linarith only [hθ_spec]
    unfold phiInfAux at hphi_eq
    have h1mlog : (1 - θ) * Real.log (1 - θ) = (-1 + Real.log 2 / 2 * d) * θ :=
      (div_eq_iff hθ_ioo.1.ne').mp hphi_eq
    unfold binEntropy
    rw [h1mlog, one_div, Real.log_inv]; ring
  have hval_d : Upsilon_star_v17 d =
      kappa_st_v17 + (Real.log 2 / 2) * (2 / Real.log 2 - d) ^ 2 +
        (θ * Real.log (1 / θ) + θ * (1 - Real.log 2 / 2 * d)) +
        (1 - θ) * dualValue Sge1 u := by
    rw [hval_raw d hd, ← hbin_eq]
  have hd_sq : HasDerivAt (fun x ↦ (Real.log 2 / 2) * (2 / Real.log 2 - x) ^ 2)
      (Real.log 2 * d - 2) d := by
    have hs : HasDerivAt (fun x ↦ 2 / Real.log 2 - x) (-1) d :=
      ((hasDerivAt_const d _).sub (hasDerivAt_id d)).congr_deriv (by ring)
    exact ((hs.pow 2).const_mul (Real.log 2 / 2)).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub]; field_simp [hq_pos.ne']; ring)
  have hd_bin_at : HasDerivAt binEntropy (Real.log ((1 - θ) / θ)) θ := by
    unfold binEntropy
    have hθ_ne : θ ≠ 0 := hθ_ioo.1.ne'
    have h1mθ_ne : 1 - θ ≠ 0 := h1mθ_pos.ne'
    have hd1 : HasDerivAt (fun t : ℝ ↦ -t * Real.log t) (-Real.log θ - 1) θ :=
      ((hasDerivAt_id θ).neg.mul (Real.hasDerivAt_log hθ_ne)).congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; field_simp [hθ_ne]; ring)
    have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) θ :=
      ((hasDerivAt_const θ 1).sub (hasDerivAt_id θ)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (1 - t)) (-Real.log (1 - θ) - 1) θ :=
      (hd_sub.mul (hd_sub.log h1mθ_ne)).congr_deriv (by field_simp [h1mθ_ne]; ring)
    exact (hd1.sub hd2).congr_deriv (by rw [Real.log_div h1mθ_ne hθ_ne]; ring)
  have hd_bin_comp : HasDerivAt (fun x ↦ binEntropy (capThresholdTheta x))
      (θ' * Real.log ((1 - θ) / θ)) d :=
    (show HasDerivAt (binEntropy ∘ capThresholdTheta) _ d from
      HasDerivAt.comp d hd_bin_at hd_θ).congr_deriv (mul_comm _ _)
  have hd_1mθ : HasDerivAt (fun x ↦ 1 - capThresholdTheta x) (-θ') d :=
    ((hasDerivAt_const d 1).sub hd_θ).congr_deriv (by ring)
  have hd_Tm1 : HasDerivAt (fun x ↦ phaseTarget x - 1) (-1) d := by
    unfold phaseTarget
    exact (((hasDerivAt_const d _).sub (hasDerivAt_id d)).sub (hasDerivAt_const d 1)).congr_deriv (by ring)
  have hd_u : HasDerivAt u_fn_v17 ((θ' * u - 1) / (1 - θ)) d := by
    have h1mu : u * (1 - θ) = phaseTarget d - 1 := by
      dsimp [u, θ]; unfold u_fn_v17; exact div_mul_cancel₀ _ h1mθ_pos.ne'
    exact (hd_Tm1.div hd_1mθ h1mθ_pos.ne').congr_deriv (by
      change ((-1) * (1 - θ) - (phaseTarget d - 1) * (-θ')) / (1 - θ) ^ 2 = (θ' * u - 1) / (1 - θ)
      rw [← h1mu]; field_simp [h1mθ_pos.ne']; ring)
  have hd_Fu : HasDerivAt (fun x ↦ dualValue Sge1 (u_fn_v17 x))
      (-sge1Tilt u * ((θ' * u - 1) / (1 - θ))) d :=
    show HasDerivAt ((dualValue Sge1) ∘ u_fn_v17) _ d from HasDerivAt.comp d (hd_dual1 hu_gt1) hd_u
  have hd_prod : HasDerivAt (fun x ↦ (1 - capThresholdTheta x) * dualValue Sge1 (u_fn_v17 x))
      ((-θ') * dualValue Sge1 u + (1 - θ) * (-sge1Tilt u * ((θ' * u - 1) / (1 - θ)))) d :=
    hd_1mθ.mul hd_Fu
  have hd_tot := (((hasDerivAt_const d kappa_st_v17).add hd_sq).add hd_bin_comp).add hd_prod
  have hev_val : Upsilon_star_v17 =ᶠ[nhds d]
      fun x ↦ kappa_st_v17 + (Real.log 2 / 2) * (2 / Real.log 2 - x) ^ 2 +
        binEntropy (capThresholdTheta x) +
        (1 - capThresholdTheta x) * dualValue Sge1 (u_fn_v17 x) := by
    filter_upwards [Ioo_mem_nhds hd.1 hd.2] with x hx
    exact hval_raw x hx
  have hd_star : HasDerivAt Upsilon_star_v17
      (sge1Tilt u + Real.log 2 * d - 2 +
        θ' * (Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 (sge1Tilt u)))) d :=
    (hd_tot.congr_of_eventuallyEq hev_val).congr_deriv (by
      rw [dualValue_Sge1_eq_at_sge1Tilt hu_gt1]
      field_simp [h1mθ_pos.ne']; ring)
  exact ⟨hθ_ioo, hd_θ, hval_d, hd_star.deriv⟩

private theorem kappa_st_and_log_q_pi_certs_v17 :
    (0.6931471803 : ℝ) + 451582483 / 1000000000 ≤ Real.log Real.pi ∧
    Real.log Real.pi ≤ 2 * (0.6931471808 : ℝ) - 241564363 / 1000000000 ∧
    -(0.6931471808 : ℝ) + 163317129 / 500000000 ≤ Real.log (Real.log 2) ∧
    Real.log (Real.log 2) ≤ -(183256459 / 500000000 : ℝ) ∧
    3 - (0.6931471808 : ℝ) + (288539008 / 100000000 - 1) * (183256459 / 500000000) -
        (1 / 2 : ℝ) * ((2 * (0.6931471808 : ℝ) - 241564363 / 1000000000) +
          -(183256459 / 500000000 : ℝ)) ≤ kappa_st_v17 ∧
    kappa_st_v17 ≤
      3 - (0.6931471803 : ℝ) +
        (288539009 / 100000000 - 1) * ((0.6931471808 : ℝ) - 163317129 / 500000000) -
        (1 / 2 : ℝ) * (((0.6931471803 : ℝ) + 451582483 / 1000000000) +
          (-(0.6931471808 : ℝ) + 163317129 / 500000000)) := by
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hqlo := Real.log_two_gt_d9
  have hqhi := Real.log_two_lt_d9
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v17
  have hpilo : (3141592 / 1000000 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d6; norm_num at h ⊢; exact h
  have hpihi : Real.pi < (3141593 / 1000000 : ℝ) := by
    have h := Real.pi_lt_d6; norm_num at h ⊢; exact h
  have hlog_pi_lb : (0.6931471803 : ℝ) + 451582483 / 1000000000 ≤ Real.log Real.pi :=
    (log_ge_of_artanh (m := 3141592 / 1000000) (c := 2) (u := 222030841 / 1000000000)
      (lc := 0.6931471803) (L := 451582483 / 1000000000)
      (by norm_num) hqlo.le (by norm_num) (by norm_num) (by norm_num) 5
      (by norm_num [Finset.sum_range_succ])).trans (Real.log_le_log (by norm_num) hpilo.le)
  have hlog_pi_ub : Real.log Real.pi ≤ 2 * (0.6931471808 : ℝ) - 241564363 / 1000000000 := by
    have hc4 : -(2 * (0.6931471808 : ℝ)) ≤ Real.log (1 / 4) := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith only [hqhi]
    have hinv := log_ge_of_artanh (m := 1000000 / 3141593) (c := 1 / 4)
      (u := 30049563 / 250000000) (lc := -(2 * (0.6931471808 : ℝ))) (L := 241564363 / 1000000000)
      (by norm_num) hc4 (by norm_num) (by norm_num) (by norm_num) 5
      (by norm_num [Finset.sum_range_succ])
    rw [show (1000000 / 3141593 : ℝ) = (3141593 / 1000000 : ℝ)⁻¹ by norm_num, Real.log_inv] at hinv
    exact (Real.log_le_log Real.pi_pos hpihi.le).trans (by linarith only [hinv])
  have hlog_q_lb : -(0.6931471808 : ℝ) + 163317129 / 500000000 ≤ Real.log (Real.log 2) := by
    have hc2 : -(0.6931471808 : ℝ) ≤ Real.log (1 / 2) := by
      rw [one_div, Real.log_inv]; linarith only [hqhi]
    exact (log_ge_of_artanh (m := 0.6931471803) (c := 1 / 2) (u := 161880431 / 1000000000)
      (lc := -(0.6931471808 : ℝ)) (L := 163317129 / 500000000)
      (by norm_num) hc2 (by norm_num) (by norm_num) (by norm_num) 5
      (by norm_num [Finset.sum_range_succ])).trans (Real.log_le_log (by norm_num) hqlo.le)
  have hlog_q_ub : Real.log (Real.log 2) ≤ -(183256459 / 500000000 : ℝ) := by
    have hinv := log_ge_of_artanh (m := 1 / 0.6931471808) (c := 1) (u := 90616109 / 500000000)
      (lc := 0) (L := 183256459 / 500000000)
      (by norm_num) log_one_ge (by norm_num) (by norm_num) (by norm_num) 5
      (by norm_num [Finset.sum_range_succ])
    rw [one_div, Real.log_inv, zero_add] at hinv
    exact (Real.log_le_log hq_pos hqhi.le).trans (by linarith only [hinv])
  refine ⟨hlog_pi_lb, hlog_pi_ub, hlog_q_lb, hlog_q_ub, ?_, ?_⟩
  all_goals
    unfold kappa_st_v17
    rw [Real.log_mul Real.pi_ne_zero hq_pos.ne',
      show (1 - 2 / Real.log 2) * Real.log (Real.log 2) =
        (2 / Real.log 2 - 1) * (-Real.log (Real.log 2)) by ring]
  · have hm_lo : (288539008 / 100000000 - 1 : ℝ) * (183256459 / 500000000) ≤
        (2 / Real.log 2 - 1) * (-Real.log (Real.log 2)) :=
      mul_le_mul (by linarith only [h2lo]) (by linarith only [hlog_q_ub])
        (by norm_num) (by linarith only [h2lo])
    linarith only [hqhi, hm_lo, hlog_pi_ub, hlog_q_ub]
  · have hm_hi : (2 / Real.log 2 - 1) * (-Real.log (Real.log 2)) ≤
        (288539009 / 100000000 - 1 : ℝ) * (0.6931471808 - 163317129 / 500000000) :=
      mul_le_mul (by linarith only [h2hi]) (by linarith only [hlog_q_lb])
        (by linarith only [hlog_q_ub]) (by norm_num)
    linarith only [hqlo, hm_hi, hlog_pi_lb, hlog_q_lb]

private theorem upsilon_star_zero_bounds_v17 :
    (368883 / 100000 : ℝ) < Upsilon_star_v17 0 ∧
      Upsilon_star_v17 0 < 368884 / 100000 := by
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hqlo := Real.log_two_gt_d9
  have hqhi := Real.log_two_lt_d9
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v17
  obtain ⟨_, _, _, _, hk_lo, hk_hi⟩ := kappa_st_and_log_q_pi_certs_v17
  have hUps0_eq : Upsilon_star_v17 0 =
      kappa_st_v17 + 2 / Real.log 2 + dualValue Sge1 (2 / Real.log 2) := by
    rw [upsilon_star_continuity_and_periodic_v17.1]
    unfold Upsilon_v17 phaseTarget
    have h1 : 1 + 2 / Real.log 2 - 1 = 2 / Real.log 2 := by ring
    rw [h1]
    have h2 : (Real.log 2 / 2) * (2 / Real.log 2) ^ 2 = 2 / Real.log 2 := by field_simp [hq_pos.ne']
    linarith only [h2]
  have hbr := dualValue_Sge1_bounds_of_yTilt_bracket_v17
    (ya := 49761 / 10000) (yb := 24881 / 5000) (T := 2 / Real.log 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold nineMeanY_v17 nineFirstY_v17 sevenFirstY ninePartY_v17 sevenPartY; norm_num)
    ((by unfold sge1MeanUb9Y_v17 nineFirstY_v17 sevenFirstY ninePartY_v17 sevenPartY; norm_num :
      sge1MeanUb9Y_v17 (49761 / 10000) ≤ 288539008 / 100000000).trans h2lo.le)
    (h2hi.le.trans (by unfold nineMeanY_v17 nineFirstY_v17 sevenFirstY ninePartY_v17 sevenPartY; norm_num))
  have he1 : 5 * (0.6931471803 : ℝ) + 358972179 / 1000000000 ≤
      Real.log (ninePartY_v17 (49761 / 10000)) := by
    have hc : 5 * (0.6931471803 : ℝ) ≤ Real.log 32 := by
      rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [hqlo]
    exact log_ge_of_artanh (m := ninePartY_v17 (49761 / 10000)) (c := 32)
      (u := 17758321 / 100000000) (lc := 5 * (0.6931471803 : ℝ)) (L := 358972179 / 1000000000)
      (by norm_num) hc (by norm_num) (by norm_num)
      (by unfold ninePartY_v17 sevenPartY; norm_num) 6 (by norm_num [Finset.sum_range_succ])
  have he2 : Real.log (24881 / 5000) ≤ 3 * (0.6931471808 : ℝ) - 7418359 / 15625000 := by
    have hc : -(3 * (0.6931471808 : ℝ)) ≤ Real.log (1 / 8) := by
      rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith only [hqhi]
    have hinv := log_ge_of_artanh (m := 5000 / 24881) (c := 1 / 8)
      (u := 23302661 / 100000000) (lc := -(3 * (0.6931471808 : ℝ))) (L := 7418359 / 15625000)
      (by norm_num) hc (by norm_num) (by norm_num) (by norm_num) 6 (by norm_num [Finset.sum_range_succ])
    rw [show (5000 / 24881 : ℝ) = (24881 / 5000 : ℝ)⁻¹ by norm_num, Real.log_inv] at hinv
    linarith only [hinv]
  have he3 : (251 / 12500000 : ℝ) ≤ yTilt (24881 / 5000) - yTilt (49761 / 10000) := by
    have h1 := log_ge_of_artanh (m := (24881 / 5000) / (49761 / 10000)) (c := 1)
      (u := 251 / 25000000) (lc := 0) (L := 251 / 12500000)
      (by norm_num) log_one_ge (by norm_num) (by norm_num) (by norm_num) 6
      (by norm_num [Finset.sum_range_succ])
    have hd : yTilt (24881 / 5000) - yTilt (49761 / 10000) =
        Real.log ((24881 / 5000 : ℝ) / (49761 / 10000)) := by
      unfold yTilt
      rw [Real.log_div (by norm_num : (24881 / 5000 : ℝ) ≠ 0) (by norm_num : (49761 / 10000 : ℝ) ≠ 0)]
      ring
    linarith only [h1, hd]
  have he4 : Real.log (sge1Bound9Y_v17 (49761 / 10000)) ≤
      6 * (0.6931471808 : ℝ) - 334174977 / 1000000000 := by
    have hc : -(6 * (0.6931471808 : ℝ)) ≤ Real.log (1 / 64) := by
      rw [one_div, Real.log_inv, show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith only [hqhi]
    have hinv := log_ge_of_artanh (m := (sge1Bound9Y_v17 (49761 / 10000))⁻¹) (c := 1 / 64)
      (u := 16554973 / 100000000) (lc := -(6 * (0.6931471808 : ℝ))) (L := 334174977 / 1000000000)
      (by norm_num) hc (by norm_num) (by norm_num)
      (by unfold sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num) 6 (by norm_num [Finset.sum_range_succ])
    rw [Real.log_inv] at hinv; linarith only [hinv]
  have he5 : 2 * (0.6931471803 : ℝ) + 109176043 / 500000000 ≤ Real.log (49761 / 10000) := by
    have hc : 2 * (0.6931471803 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [hqlo]
    exact log_ge_of_artanh (m := 49761 / 10000) (c := 4)
      (u := 10874433 / 100000000) (lc := 2 * (0.6931471803 : ℝ)) (L := 109176043 / 500000000)
      (by norm_num) hc (by norm_num) (by norm_num) (by norm_num) 6 (by norm_num [Finset.sum_range_succ])
  rw [hUps0_eq]
  have hrew_lb : Real.log (ninePartY_v17 (49761 / 10000)) -
      yTilt (49761 / 10000) * nineMeanY_v17 (49761 / 10000) -
      yTilt (24881 / 5000) * (2 / Real.log 2 - nineMeanY_v17 (49761 / 10000)) =
      Real.log (ninePartY_v17 (49761 / 10000)) - yTilt (24881 / 5000) * (2 / Real.log 2) +
        (yTilt (24881 / 5000) - yTilt (49761 / 10000)) * nineMeanY_v17 (49761 / 10000) := by ring
  rw [hrew_lb] at hbr
  have hm9_ge : (2885 / 1000 : ℝ) ≤ nineMeanY_v17 (49761 / 10000) := by
    unfold nineMeanY_v17 nineFirstY_v17 sevenFirstY ninePartY_v17 sevenPartY; norm_num
  constructor
  · have hyb_hi : yTilt (24881 / 5000) ≤
        0.6931471808 / 2 + 3 * (0.6931471808 : ℝ) - 7418359 / 15625000 := by
      unfold yTilt; linarith only [hqhi, he2]
    have hm1 : yTilt (24881 / 5000) * (2 / Real.log 2) ≤
        (0.6931471808 / 2 + 3 * (0.6931471808 : ℝ) - 7418359 / 15625000) * (288539009 / 100000000) :=
      mul_le_mul hyb_hi h2hi.le (by positivity) (by norm_num)
    have hm2 : (251 / 12500000 : ℝ) * (2885 / 1000) ≤
        (yTilt (24881 / 5000) - yTilt (49761 / 10000)) * nineMeanY_v17 (49761 / 10000) :=
      mul_le_mul he3 hm9_ge (by norm_num) (by linarith only [he3])
    have hrat : (368883 / 100000 : ℝ) <
        (3 - (0.6931471808 : ℝ) + (288539008 / 100000000 - 1) * (183256459 / 500000000) -
          (1 / 2 : ℝ) * ((2 * (0.6931471808 : ℝ) - 241564363 / 1000000000) +
            -(183256459 / 500000000 : ℝ))) +
        288539008 / 100000000 +
        ((5 * (0.6931471803 : ℝ) + 358972179 / 1000000000) -
          (0.6931471808 / 2 + 3 * (0.6931471808 : ℝ) - 7418359 / 15625000) * (288539009 / 100000000) +
          (251 / 12500000) * (2885 / 1000)) := by norm_num
    have hbr_l := hbr.1
    linarith only [hk_lo, h2lo, hbr_l, he1, hm1, hm2, hrat]
  · have hya_lo : 0.6931471803 / 2 + 2 * (0.6931471803 : ℝ) + 109176043 / 500000000 ≤
        yTilt (49761 / 10000) := by
      unfold yTilt; linarith only [hqlo, he5]
    have hm1 : (0.6931471803 / 2 + 2 * (0.6931471803 : ℝ) + 109176043 / 500000000) *
        (288539008 / 100000000) ≤ yTilt (49761 / 10000) * (2 / Real.log 2) :=
      mul_le_mul hya_lo h2lo.le (by norm_num) (by linarith only [hya_lo])
    have hrat :
        (3 - (0.6931471803 : ℝ) +
          (288539009 / 100000000 - 1) * ((0.6931471808 : ℝ) - 163317129 / 500000000) -
          (1 / 2 : ℝ) * (((0.6931471803 : ℝ) + 451582483 / 1000000000) +
            (-(0.6931471808 : ℝ) + 163317129 / 500000000))) +
        288539009 / 100000000 +
        ((6 * (0.6931471808 : ℝ) - 334174977 / 1000000000) -
          (0.6931471803 / 2 + 2 * (0.6931471803 : ℝ) + 109176043 / 500000000) *
            (288539008 / 100000000)) < (368884 / 100000 : ℝ) := by norm_num
    have hbr_r := hbr.2
    linarith only [hk_hi, h2hi, hbr_r, he4, hm1, hrat]

private theorem upsilon_star_00288_log_certs_A_v17 :
    2 * (0.6931471803 : ℝ) + 241215263 / 1000000000 ≤ Real.log (254559 / 50000) ∧
    Real.log (3182 / 625) ≤ 3 * (0.6931471808 : ℝ) - 451927977 / 1000000000 ∧
    5 * (0.6931471803 : ℝ) + 425272157 / 1000000000 ≤
      Real.log (ninePartY_v17 (254559 / 50000)) ∧
    Real.log (sge1Bound9Y_v17 (3182 / 625)) ≤
      6 * (0.6931471808 : ℝ) - 267863551 / 1000000000 ∧
    Real.log (sge1Bound9Y_v17 (254559 / 50000)) ≤
      6 * (0.6931471808 : ℝ) - 133937497 / 500000000 := by
  have hqlo := Real.log_two_gt_d9
  have hqhi := Real.log_two_lt_d9
  have hc4 : 2 * (0.6931471803 : ℝ) ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [hqlo]
  have hc32 : 5 * (0.6931471803 : ℝ) ≤ Real.log 32 := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [hqlo]
  have hc8_inv : -(3 * (0.6931471808 : ℝ)) ≤ Real.log (1 / 8) := by
    rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith only [hqhi]
  have hc64_inv : -(6 * (0.6931471808 : ℝ)) ≤ Real.log (1 / 64) := by
    rw [one_div, Real.log_inv, show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith only [hqhi]
  have h1 := log_ge_of_artanh (m := 254559 / 50000) (c := 4)
    (u := 6001311 / 50000000) (lc := 2 * (0.6931471803 : ℝ)) (L := 241215263 / 1000000000)
    (by norm_num) hc4 (by norm_num) (by norm_num) (by norm_num) 6 (by norm_num [Finset.sum_range_succ])
  have h2 := log_ge_of_artanh (m := 625 / 3182) (c := 1 / 8)
    (u := 11109753 / 50000000) (lc := -(3 * (0.6931471808 : ℝ))) (L := 451927977 / 1000000000)
    (by norm_num) hc8_inv (by norm_num) (by norm_num) (by norm_num) 6 (by norm_num [Finset.sum_range_succ])
  rw [show (625 / 3182 : ℝ) = (3182 / 625 : ℝ)⁻¹ by norm_num, Real.log_inv] at h2
  have h3 := log_ge_of_artanh (m := ninePartY_v17 (254559 / 50000)) (c := 32)
    (u := 5237207 / 25000000) (lc := 5 * (0.6931471803 : ℝ)) (L := 425272157 / 1000000000)
    (by norm_num) hc32 (by norm_num) (by norm_num)
    (by unfold ninePartY_v17 sevenPartY; norm_num) 6 (by norm_num [Finset.sum_range_succ])
  have h4 := log_ge_of_artanh (m := (sge1Bound9Y_v17 (3182 / 625))⁻¹) (c := 1 / 64)
    (u := 13313667 / 100000000) (lc := -(6 * (0.6931471808 : ℝ))) (L := 267863551 / 1000000000)
    (by norm_num) hc64_inv (by norm_num) (by norm_num)
    (by unfold sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num) 6 (by norm_num [Finset.sum_range_succ])
  rw [Real.log_inv] at h4
  have h5 := log_ge_of_artanh (m := (sge1Bound9Y_v17 (254559 / 50000))⁻¹) (c := 1 / 64)
    (u := 13314229 / 100000000) (lc := -(6 * (0.6931471808 : ℝ))) (L := 133937497 / 500000000)
    (by norm_num) hc64_inv (by norm_num) (by norm_num)
    (by unfold sge1Bound9Y_v17 ninePartY_v17 sevenPartY; norm_num) 6 (by norm_num [Finset.sum_range_succ])
  rw [Real.log_inv] at h5
  exact ⟨h1, by linarith only [h2], h3, by linarith only [h4], by linarith only [h5]⟩

private theorem upsilon_star_00288_log_certs_B_v17 :
    (49 / 12500000 : ℝ) ≤ yTilt (3182 / 625) - yTilt (254559 / 50000) ∧
    5 * (0.6931471803 : ℝ) + 54347663 / 125000000 ≤
      Real.log ((1 - 79321 / 4000000 : ℝ) / (79321 / 4000000)) ∧
    Real.log ((1 - 396603 / 20000000 : ℝ) / (396603 / 20000000)) ≤
      6 * (0.6931471808 : ℝ) - 64590177 / 250000000 ∧
    5 * (0.6931471803 : ℝ) + 56851353 / 125000000 ≤
      Real.log (1 / (79321 / 4000000 : ℝ)) ∧
    Real.log (1 / (396603 / 20000000 : ℝ)) ≤
      6 * (0.6931471808 : ℝ) - 119165653 / 500000000 := by
  have hqlo := Real.log_two_gt_d9
  have hqhi := Real.log_two_lt_d9
  have hc32 : 5 * (0.6931471803 : ℝ) ≤ Real.log 32 := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [hqlo]
  have hc64_inv : -(6 * (0.6931471808 : ℝ)) ≤ Real.log (1 / 64) := by
    rw [one_div, Real.log_inv, show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith only [hqhi]
  have h1 := log_ge_of_artanh (m := (3182 / 625) / (254559 / 50000)) (c := 1)
    (u := 49 / 25000000) (lc := 0) (L := 49 / 12500000)
    (by norm_num) log_one_ge (by norm_num) (by norm_num) (by norm_num) 6 (by norm_num [Finset.sum_range_succ])
  have hd : yTilt (3182 / 625) - yTilt (254559 / 50000) =
      Real.log ((3182 / 625 : ℝ) / (254559 / 50000)) := by
    unfold yTilt
    rw [Real.log_div (by norm_num : (3182 / 625 : ℝ) ≠ 0) (by norm_num : (254559 / 50000 : ℝ) ≠ 0)]
    ring
  have h2 := log_ge_of_artanh (m := (1 - 79321 / 4000000 : ℝ) / (79321 / 4000000)) (c := 32)
    (u := 5350741 / 25000000) (lc := 5 * (0.6931471803 : ℝ)) (L := 54347663 / 125000000)
    (by norm_num) hc32 (by norm_num) (by norm_num) (by norm_num) 6 (by norm_num [Finset.sum_range_succ])
  have h3 := log_ge_of_artanh (m := ((1 - 396603 / 20000000 : ℝ) / (396603 / 20000000))⁻¹) (c := 1 / 64)
    (u := 2569331 / 20000000) (lc := -(6 * (0.6931471808 : ℝ))) (L := 64590177 / 250000000)
    (by norm_num) hc64_inv (by norm_num) (by norm_num) (by norm_num) 6 (by norm_num [Finset.sum_range_succ])
  rw [Real.log_inv] at h3
  have h4 := log_ge_of_artanh (m := 1 / (79321 / 4000000 : ℝ)) (c := 32)
    (u := 2794561 / 12500000) (lc := 5 * (0.6931471803 : ℝ)) (L := 56851353 / 125000000)
    (by norm_num) hc32 (by norm_num) (by norm_num) (by norm_num) 6 (by norm_num [Finset.sum_range_succ])
  have h5 := log_ge_of_artanh (m := (1 / (396603 / 20000000 : ℝ))⁻¹) (c := 1 / 64)
    (u := 11860477 / 100000000) (lc := -(6 * (0.6931471808 : ℝ))) (L := 119165653 / 500000000)
    (by norm_num) hc64_inv (by norm_num) (by norm_num) (by norm_num) 6 (by norm_num [Finset.sum_range_succ])
  rw [Real.log_inv] at h5
  exact ⟨by linarith only [h1, hd], h2, by linarith only [h3], h4, by linarith only [h5]⟩

private theorem capThresholdTheta_and_tilt_00288_v17 :
    (396603 / 20000000 : ℝ) < capThresholdTheta (36 / 1250) ∧
      capThresholdTheta (36 / 1250) < 79321 / 4000000 ∧
      (288539008 / 100000000 - 36 / 1250) / (1 - 396603 / 20000000) ≤ u_fn_v17 (36 / 1250) ∧
      u_fn_v17 (36 / 1250) ≤ (288539009 / 100000000 - 36 / 1250) / (1 - 79321 / 4000000) ∧
      yTilt (254559 / 50000) ≤ sge1Tilt (u_fn_v17 (36 / 1250)) ∧
      sge1Tilt (u_fn_v17 (36 / 1250)) ≤ yTilt (3182 / 625) := by
  have hqlo := Real.log_two_gt_d9
  have hqhi := Real.log_two_lt_d9
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v17
  obtain ⟨⟨hx0_lo, _⟩, _, _, _⟩ := criticalPhaseX0_bounds_and_sign
  have hd1_mem : (36 / 1250 : ℝ) ∈ Set.Ioo (0 : ℝ) criticalPhaseX0 :=
    ⟨by norm_num, lt_trans (by norm_num) hx0_lo⟩
  obtain ⟨_, hθ_mem, hθ_spec⟩ := capThresholdTheta_pos_spec ⟨hd1_mem.1, hd1_mem.2.le⟩
  rw [half_log_two_mul_phaseTarget_sub_one] at hθ_spec
  have hg_eq : phiInfAux (capThresholdTheta (36 / 1250)) = -1 + Real.log 2 / 2 * (36 / 1250) := by
    linarith only [hθ_spec]
  have hlo_lt : phiInfAux (396603 / 20000000) < -1 + 0.6931471803 / 2 * (36 / 1250) :=
    lt_trans (phiInfAux_deg5_and_g1_bounds_v17 (p := 396603 / 20000000) ⟨by norm_num, by norm_num⟩).2.2.2.2
      (by norm_num)
  have hhi_gt : -1 + 0.6931471808 / 2 * (36 / 1250) < phiInfAux (79321 / 4000000) :=
    lt_trans (by norm_num)
      (phiInfAux_deg5_and_g1_bounds_v17 (p := 79321 / 4000000) ⟨by norm_num, by norm_num⟩).2.2.2.1
  have hθ_gt : (396603 / 20000000 : ℝ) < capThresholdTheta (36 / 1250) := by
    by_contra hle
    have hm := strictMonoOn_phiInfAux.monotoneOn hθ_mem ⟨by norm_num, by norm_num⟩ (not_lt.mp hle)
    linarith only [hm, hg_eq, hlo_lt, hqlo]
  have hθ_lt : capThresholdTheta (36 / 1250) < 79321 / 4000000 := by
    by_contra hge
    have hm := strictMonoOn_phiInfAux.monotoneOn ⟨by norm_num, by norm_num⟩ hθ_mem (not_lt.mp hge)
    linarith only [hm, hg_eq, hhi_gt, hqhi]
  have hu_lo : (288539008 / 100000000 - 36 / 1250) / (1 - 396603 / 20000000) ≤ u_fn_v17 (36 / 1250) := by
    unfold u_fn_v17 phaseTarget
    rw [div_le_div_iff₀ (by norm_num) (by linarith only [hθ_lt])]
    have h1 : (288539008 / 100000000 - 36 / 1250 : ℝ) ≤ 1 + 2 / Real.log 2 - 36 / 1250 - 1 := by
      linarith only [h2lo]
    have h2 : 1 - capThresholdTheta (36 / 1250) ≤ 1 - 396603 / 20000000 := by linarith only [hθ_gt]
    have h3 : (0 : ℝ) ≤ 288539008 / 100000000 - 36 / 1250 := by norm_num
    nlinarith only [h1, h2, h3, hθ_lt]
  have hu_hi : u_fn_v17 (36 / 1250) ≤ (288539009 / 100000000 - 36 / 1250) / (1 - 79321 / 4000000) := by
    unfold u_fn_v17 phaseTarget
    exact div_le_div₀ (by norm_num) (by linarith only [h2hi]) (by norm_num) (by linarith only [hθ_lt])
  have hM_u : 2 + extendedGaussianMean q (sge1Tilt (u_fn_v17 (36 / 1250)) - 2 * q) = u_fn_v17 (36 / 1250) := by
    have hl : sge1Tilt (u_fn_v17 (36 / 1250)) - 2 * q = extendedGaussianTilt q (u_fn_v17 (36 / 1250) - 2) := by
      unfold sge1Tilt; ring
    have hu2 : 2 < u_fn_v17 (36 / 1250) := lt_of_lt_of_le (by norm_num) hu_lo
    rw [hl, extendedGaussianMean_extendedGaussianTilt q_pos (by linarith only [hu2])]; ring
  obtain ⟨_, _, _, hM_za⟩ := sge1_bounds_at_yTilt_v17 (y := 254559 / 50000) (by norm_num) (by norm_num)
  obtain ⟨_, _, hM_zb, _⟩ := sge1_bounds_at_yTilt_v17 (y := 3182 / 625) (by norm_num) (by norm_num)
  have hμ_ge : yTilt (254559 / 50000) ≤ sge1Tilt (u_fn_v17 (36 / 1250)) := by
    by_contra hlt
    have hm := strictMono_extendedGaussianMean q q_pos
      (show sge1Tilt (u_fn_v17 (36 / 1250)) - 2 * q < yTilt (254559 / 50000) - 2 * q by linarith only [hlt])
    have ha : sge1MeanUb9Y_v17 (254559 / 50000) <
        (288539008 / 100000000 - 36 / 1250) / (1 - 396603 / 20000000) := by
      unfold sge1MeanUb9Y_v17 nineFirstY_v17 sevenFirstY ninePartY_v17 sevenPartY; norm_num
    linarith only [hm, hM_u, hM_za, ha, hu_lo]
  have hμ_le : sge1Tilt (u_fn_v17 (36 / 1250)) ≤ yTilt (3182 / 625) := by
    by_contra hgt
    have hm := strictMono_extendedGaussianMean q q_pos
      (show yTilt (3182 / 625) - 2 * q < sge1Tilt (u_fn_v17 (36 / 1250)) - 2 * q by linarith only [hgt])
    have hb : (288539009 / 100000000 - 36 / 1250) / (1 - 79321 / 4000000) < nineMeanY_v17 (3182 / 625) := by
      unfold nineMeanY_v17 nineFirstY_v17 sevenFirstY ninePartY_v17 sevenPartY; norm_num
    linarith only [hm, hM_u, hM_zb, hb, hu_hi]
  exact ⟨hθ_gt, hθ_lt, hu_lo, hu_hi, hμ_ge, hμ_le⟩

private theorem upsilon_star_slope_00288_bounds_v17 :
    (0 : ℝ) < deriv Upsilon_star_v17 (36 / 1250) ∧
      deriv Upsilon_star_v17 (36 / 1250) < 6 / 10000 := by
  have hqlo := Real.log_two_gt_d9
  have hqhi := Real.log_two_lt_d9
  obtain ⟨⟨hx0_lo, _⟩, _, _, _⟩ := criticalPhaseX0_bounds_and_sign
  have hd1_mem : (36 / 1250 : ℝ) ∈ Set.Ioo (0 : ℝ) criticalPhaseX0 :=
    ⟨by norm_num, lt_trans (by norm_num) hx0_lo⟩
  obtain ⟨_, _, _, _, hform⟩ := upsilon_star_strictConcave_and_formulas_v17
  obtain ⟨hθ_ioo, _, _, hd_eq⟩ := hform (36 / 1250) hd1_mem
  obtain ⟨hθ_gt, hθ_lt, _, _, hμ_ge, hμ_le⟩ := capThresholdTheta_and_tilt_00288_v17
  obtain ⟨hf_za1, hf_zb1, hf_P9, hf_U19, _⟩ := upsilon_star_00288_log_certs_A_v17
  obtain ⟨_, hf_odds_lb, hf_odds_ub, _, _⟩ := upsilon_star_00288_log_certs_B_v17
  have hθ_lt1 : capThresholdTheta (36 / 1250) < 1 := lt_trans hθ_ioo.2 (by norm_num)
  obtain ⟨_, hg1_lo, hg1_hi, _, _⟩ :=
    phiInfAux_deg5_and_g1_bounds_v17 ⟨hθ_ioo.1, hθ_lt1⟩
  rw [hd_eq]
  set θ := capThresholdTheta (36 / 1250)
  set μ := sge1Tilt (u_fn_v17 (36 / 1250))
  have hP9_pos : 0 < ninePartY_v17 (254559 / 50000) := by
    unfold ninePartY_v17 sevenPartY; norm_num
  have hZ_lo : ninePartY_v17 (254559 / 50000) ≤ partitionFn Sge1 μ :=
    (partitionFn_Sge1_yTilt_bounds_v17 (by norm_num) (by norm_num)).1.trans
      (gaussWeight_and_partitionFn_Sge1_mono_v17 hμ_ge).2
  have hZ_hi : partitionFn Sge1 μ ≤ sge1Bound9Y_v17 (3182 / 625) :=
    (gaussWeight_and_partitionFn_Sge1_mono_v17 hμ_le).2.trans
      (partitionFn_Sge1_yTilt_bounds_v17 (by norm_num) (by norm_num)).2
  have hlogZ_lb : 5 * (0.6931471803 : ℝ) + 425272157 / 1000000000 ≤ Real.log (partitionFn Sge1 μ) :=
    hf_P9.trans (Real.log_le_log hP9_pos hZ_lo)
  have hlogZ_ub : Real.log (partitionFn Sge1 μ) ≤ 6 * (0.6931471808 : ℝ) - 267863551 / 1000000000 :=
    (Real.log_le_log (lt_of_lt_of_le hP9_pos hZ_lo) hZ_hi).trans hf_U19
  have hodds_ge : (1 - 79321 / 4000000 : ℝ) / (79321 / 4000000) ≤ (1 - θ) / θ := by
    rw [div_le_div_iff₀ (by norm_num) hθ_ioo.1]
    have hθ_pos := hθ_ioo.1
    nlinarith only [hθ_lt, hθ_pos]
  have hodds_le : (1 - θ) / θ ≤ (1 - 396603 / 20000000 : ℝ) / (396603 / 20000000) := by
    rw [div_le_div_iff₀ hθ_ioo.1 (by norm_num)]
    have hθ_pos := hθ_ioo.1
    nlinarith only [hθ_gt, hθ_pos]
  have hodds_lb : 5 * (0.6931471803 : ℝ) + 54347663 / 125000000 ≤ Real.log ((1 - θ) / θ) :=
    hf_odds_lb.trans (Real.log_le_log (by norm_num) hodds_ge)
  have hodds_ub : Real.log ((1 - θ) / θ) ≤ 6 * (0.6931471808 : ℝ) - 64590177 / 250000000 :=
    (Real.log_le_log (div_pos (sub_pos.mpr hθ_lt1) hθ_ioo.1) hodds_le).trans hf_odds_ub
  have hg1_pos : 0 < g1_v17 θ := lt_trans (by have := hθ_ioo.1; positivity : (0 : ℝ) < 1 / 2 + θ / 3) hg1_lo
  have hg1_ub_val : g1_v17 θ ≤ 1 / 2 + (79321 / 4000000 : ℝ) / (3 * (1 - 79321 / 4000000)) := by
    refine hg1_hi.le.trans (add_le_add le_rfl ?_)
    rw [div_le_div_iff₀ (by linarith only [hθ_lt]) (by norm_num)]
    have hθ_pos := hθ_ioo.1
    nlinarith only [hθ_lt, hθ_pos]
  have hg1_lb_val : 1 / 2 + (396603 / 20000000 : ℝ) / 3 ≤ g1_v17 θ := by
    linarith only [hg1_lo, hθ_gt]
  have hθp_lo : (0.6931471803 / 2) / (1 / 2 + (79321 / 4000000 : ℝ) / (3 * (1 - 79321 / 4000000))) ≤
      θ1_fn_v17 (36 / 1250) := by
    unfold θ1_fn_v17
    exact div_le_div₀ (by linarith only [hqlo]) (by linarith only [hqlo]) hg1_pos hg1_ub_val
  have hθp_hi : θ1_fn_v17 (36 / 1250) ≤ (0.6931471808 / 2) / (1 / 2 + (396603 / 20000000 : ℝ) / 3) := by
    unfold θ1_fn_v17
    exact div_le_div₀ (by norm_num) (by linarith only [hqhi]) (by norm_num) hg1_lb_val
  set G_lo : ℝ := (5 * (0.6931471803 : ℝ) + 54347663 / 125000000) -
      (6 * (0.6931471808 : ℝ) - 267863551 / 1000000000)
  set G_hi : ℝ := (6 * (0.6931471808 : ℝ) - 64590177 / 250000000) -
      (5 * (0.6931471803 : ℝ) + 425272157 / 1000000000)
  have hG_lo_pos : 0 < G_lo := by norm_num [G_lo]
  have hμ_lo_val : 0.6931471803 / 2 + 2 * (0.6931471803 : ℝ) + 241215263 / 1000000000 ≤ μ := by
    have ht : 0.6931471803 / 2 + 2 * (0.6931471803 : ℝ) + 241215263 / 1000000000 ≤ yTilt (254559 / 50000) := by
      unfold yTilt; linarith only [hqlo, hf_za1]
    linarith only [ht, hμ_ge]
  have hμ_hi_val : μ ≤ 0.6931471808 / 2 + 3 * (0.6931471808 : ℝ) - 451927977 / 1000000000 := by
    have ht : yTilt (3182 / 625) ≤ 0.6931471808 / 2 + 3 * (0.6931471808 : ℝ) - 451927977 / 1000000000 := by
      unfold yTilt; linarith only [hqhi, hf_zb1]
    linarith only [ht, hμ_le]
  constructor
  · have hm : ((0.6931471803 / 2) / (1 / 2 + (79321 / 4000000 : ℝ) / (3 * (1 - 79321 / 4000000)))) *
        G_lo ≤ θ1_fn_v17 (36 / 1250) * (Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ)) :=
      mul_le_mul hθp_lo (by linarith only [hodds_lb, hlogZ_ub]) hG_lo_pos.le
        (le_trans (by norm_num) hθp_lo)
    have hrat : (0 : ℝ) < (0.6931471803 / 2 + 2 * (0.6931471803 : ℝ) + 241215263 / 1000000000) +
        0.6931471803 * (36 / 1250) - 2 +
        ((0.6931471803 / 2) / (1 / 2 + (79321 / 4000000 : ℝ) / (3 * (1 - 79321 / 4000000)))) * G_lo := by
      norm_num [G_lo]
    have hqd_lo : 0.6931471803 * (36 / 1250) ≤ Real.log 2 * (36 / 1250) := by linarith only [hqlo]
    linarith only [hμ_lo_val, hqd_lo, hm, hrat]
  · have hm : θ1_fn_v17 (36 / 1250) * (Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ)) ≤
        ((0.6931471808 / 2) / (1 / 2 + (396603 / 20000000 : ℝ) / 3)) * G_hi :=
      mul_le_mul hθp_hi (by linarith only [hodds_ub, hlogZ_lb])
        (by linarith only [hG_lo_pos, hodds_lb, hlogZ_ub]) (by norm_num)
    have hrat : (0.6931471808 / 2 + 3 * (0.6931471808 : ℝ) - 451927977 / 1000000000) +
        0.6931471808 * (36 / 1250) - 2 +
        ((0.6931471808 / 2) / (1 / 2 + (396603 / 20000000 : ℝ) / 3)) * G_hi < 6 / 10000 := by
      norm_num [G_hi]
    have hqd_hi : Real.log 2 * (36 / 1250) ≤ 0.6931471808 * (36 / 1250) := by linarith only [hqhi]
    linarith only [hμ_hi_val, hqd_hi, hm, hrat]

private theorem upsilon_star_val_00288_bounds_v17 :
    (370892 / 100000 : ℝ) < Upsilon_star_v17 (36 / 1250) ∧
      Upsilon_star_v17 (36 / 1250) < 3708923 / 1000000 := by
  have hqlo := Real.log_two_gt_d9
  have hqhi := Real.log_two_lt_d9
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v17
  obtain ⟨⟨hx0_lo, _⟩, _, _, _⟩ := criticalPhaseX0_bounds_and_sign
  obtain ⟨_, _, _, _, hk_lo, hk_hi⟩ := kappa_st_and_log_q_pi_certs_v17
  have hd1_mem : (36 / 1250 : ℝ) ∈ Set.Ioo (0 : ℝ) criticalPhaseX0 :=
    ⟨by norm_num, lt_trans (by norm_num) hx0_lo⟩
  obtain ⟨_, _, _, _, hform⟩ := upsilon_star_strictConcave_and_formulas_v17
  obtain ⟨hθ_ioo, _, hval_eq, _⟩ := hform (36 / 1250) hd1_mem
  obtain ⟨hθ_gt, hθ_lt, hu_lo, hu_hi, _, _⟩ := capThresholdTheta_and_tilt_00288_v17
  obtain ⟨hf_za1, hf_zb1, hf_P9, _, hf_U19_za⟩ := upsilon_star_00288_log_certs_A_v17
  obtain ⟨hf_zbza, _, _, hf_inv_lb, hf_inv_ub⟩ := upsilon_star_00288_log_certs_B_v17
  rw [hval_eq]
  set θ := capThresholdTheta (36 / 1250)
  set u := u_fn_v17 (36 / 1250)
  have hbr := dualValue_Sge1_bounds_of_yTilt_bracket_v17
    (ya := 254559 / 50000) (yb := 3182 / 625) (T := u)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold nineMeanY_v17 nineFirstY_v17 sevenFirstY ninePartY_v17 sevenPartY; norm_num)
    ((by unfold sge1MeanUb9Y_v17 nineFirstY_v17 sevenFirstY ninePartY_v17 sevenPartY; norm_num :
      sge1MeanUb9Y_v17 (254559 / 50000) ≤
        (288539008 / 100000000 - 36 / 1250) / (1 - 396603 / 20000000)).trans hu_lo)
    (hu_hi.trans (by unfold nineMeanY_v17 nineFirstY_v17 sevenFirstY ninePartY_v17 sevenPartY; norm_num))
  have hrew_lb : Real.log (ninePartY_v17 (254559 / 50000)) -
      yTilt (254559 / 50000) * nineMeanY_v17 (254559 / 50000) -
      yTilt (3182 / 625) * (u - nineMeanY_v17 (254559 / 50000)) =
      Real.log (ninePartY_v17 (254559 / 50000)) - yTilt (3182 / 625) * u +
        (yTilt (3182 / 625) - yTilt (254559 / 50000)) * nineMeanY_v17 (254559 / 50000) := by ring
  rw [hrew_lb] at hbr
  have hm9_ge : (29 / 10 : ℝ) ≤ nineMeanY_v17 (254559 / 50000) := by
    unfold nineMeanY_v17 nineFirstY_v17 sevenFirstY ninePartY_v17 sevenPartY; norm_num
  set F_lo : ℝ := (5 * (0.6931471803 : ℝ) + 425272157 / 1000000000) -
      (0.6931471808 / 2 + 3 * (0.6931471808 : ℝ) - 451927977 / 1000000000) *
        ((288539009 / 100000000 - 36 / 1250) / (1 - 79321 / 4000000)) +
      (49 / 12500000) * (29 / 10)
  set F_hi : ℝ := (6 * (0.6931471808 : ℝ) - 133937497 / 500000000) -
      (0.6931471803 / 2 + 2 * (0.6931471803 : ℝ) + 241215263 / 1000000000) *
        ((288539008 / 100000000 - 36 / 1250) / (1 - 396603 / 20000000))
  have hF_lo_le : F_lo ≤ dualValue Sge1 u := by
    have hzb_hi : yTilt (3182 / 625) ≤
        0.6931471808 / 2 + 3 * (0.6931471808 : ℝ) - 451927977 / 1000000000 := by
      unfold yTilt; linarith only [hqhi, hf_zb1]
    have hu_pos : 0 ≤ u := le_trans (by norm_num) hu_lo
    have hm1 := mul_le_mul hzb_hi hu_hi hu_pos (by norm_num)
    have hm2 : (49 / 12500000 : ℝ) * (29 / 10) ≤
        (yTilt (3182 / 625) - yTilt (254559 / 50000)) * nineMeanY_v17 (254559 / 50000) :=
      mul_le_mul hf_zbza hm9_ge (by norm_num) (by linarith only [hf_zbza])
    have hbr_l := hbr.1
    dsimp only [F_lo]
    linarith only [hbr_l, hf_P9, hm1, hm2]
  have hF_hi_ge : dualValue Sge1 u ≤ F_hi := by
    have hza_lo : 0.6931471803 / 2 + 2 * (0.6931471803 : ℝ) + 241215263 / 1000000000 ≤
        yTilt (254559 / 50000) := by
      unfold yTilt; linarith only [hqlo, hf_za1]
    have hm1 := mul_le_mul hza_lo hu_lo (by norm_num) (by linarith only [hza_lo])
    have hbr_r := hbr.2
    dsimp only [F_hi]
    linarith only [hbr_r, hf_U19_za, hm1]
  have hF_hi_neg : F_hi < 0 := by norm_num [F_hi]
  have hinv_lo : 5 * (0.6931471803 : ℝ) + 56851353 / 125000000 ≤ Real.log (1 / θ) :=
    hf_inv_lb.trans (Real.log_le_log (by norm_num)
      (one_div_le_one_div_of_le hθ_ioo.1 hθ_lt.le))
  have hinv_hi : Real.log (1 / θ) ≤ 6 * (0.6931471808 : ℝ) - 119165653 / 500000000 :=
    (Real.log_le_log (one_div_pos.mpr hθ_ioo.1)
      (one_div_le_one_div_of_le (by norm_num) hθ_gt.le)).trans hf_inv_ub
  have hsq_lo : (0.6931471803 / 2) * (288539008 / 100000000 - 36 / 1250) ^ 2 ≤
      (Real.log 2 / 2) * (2 / Real.log 2 - 36 / 1250) ^ 2 :=
    mul_le_mul (by linarith only [hqlo])
      (pow_le_pow_left₀ (by norm_num) (by linarith only [h2lo]) 2) (by norm_num) (by linarith only [hqlo])
  have hsq_hi : (Real.log 2 / 2) * (2 / Real.log 2 - 36 / 1250) ^ 2 ≤
      (0.6931471808 / 2) * (288539009 / 100000000 - 36 / 1250) ^ 2 :=
    mul_le_mul (by linarith only [hqhi])
      (pow_le_pow_left₀ (by linarith only [h2lo]) (by linarith only [h2hi]) 2)
      (sq_nonneg _) (by norm_num)
  have hbin_lo : (396603 / 20000000 : ℝ) * (5 * (0.6931471803 : ℝ) + 56851353 / 125000000) +
      (396603 / 20000000 : ℝ) * (1 - 0.6931471808 / 2 * (36 / 1250)) ≤
      θ * Real.log (1 / θ) + θ * (1 - Real.log 2 / 2 * (36 / 1250)) :=
    add_le_add (mul_le_mul hθ_gt.le hinv_lo (by norm_num) hθ_ioo.1.le)
      (mul_le_mul hθ_gt.le (by linarith only [hqhi]) (by norm_num) hθ_ioo.1.le)
  have hbin_hi : θ * Real.log (1 / θ) + θ * (1 - Real.log 2 / 2 * (36 / 1250)) ≤
      (79321 / 4000000 : ℝ) * (6 * (0.6931471808 : ℝ) - 119165653 / 500000000) +
      (79321 / 4000000 : ℝ) * (1 - 0.6931471803 / 2 * (36 / 1250)) :=
    add_le_add (mul_le_mul hθ_lt.le hinv_hi (le_trans (by norm_num) hinv_lo) (by norm_num))
      (mul_le_mul hθ_lt.le (by linarith only [hqlo]) (by linarith only [hqhi]) (by norm_num))
  have hprod_lo : (1 - 396603 / 20000000 : ℝ) * F_lo ≤ (1 - θ) * dualValue Sge1 u := by
    have hF_lo_neg : F_lo < 0 := lt_of_le_of_lt (hF_lo_le.trans hF_hi_ge) hF_hi_neg
    have h1 : (1 - 396603 / 20000000 : ℝ) * F_lo ≤ (1 - θ) * F_lo :=
      mul_le_mul_of_nonpos_right (by linarith only [hθ_gt]) hF_lo_neg.le
    exact h1.trans (mul_le_mul_of_nonneg_left hF_lo_le (by linarith only [hθ_lt]))
  have hprod_hi : (1 - θ) * dualValue Sge1 u ≤ (1 - 79321 / 4000000 : ℝ) * F_hi := by
    have h1 : (1 - θ) * dualValue Sge1 u ≤ (1 - θ) * F_hi :=
      mul_le_mul_of_nonneg_left hF_hi_ge (by linarith only [hθ_lt])
    exact h1.trans (mul_le_mul_of_nonpos_right (by linarith only [hθ_lt]) hF_hi_neg.le)
  constructor
  · have hrat : (370892 / 100000 : ℝ) <
        (3 - (0.6931471808 : ℝ) + (288539008 / 100000000 - 1) * (183256459 / 500000000) -
          (1 / 2 : ℝ) * ((2 * (0.6931471808 : ℝ) - 241564363 / 1000000000) +
            -(183256459 / 500000000 : ℝ))) +
        (0.6931471803 / 2) * (288539008 / 100000000 - 36 / 1250) ^ 2 +
        ((396603 / 20000000 : ℝ) * (5 * (0.6931471803 : ℝ) + 56851353 / 125000000) +
          (396603 / 20000000 : ℝ) * (1 - 0.6931471808 / 2 * (36 / 1250))) +
        (1 - 396603 / 20000000 : ℝ) * F_lo := by norm_num [F_lo]
    linarith only [hk_lo, hsq_lo, hbin_lo, hprod_lo, hrat]
  · have hrat :
        (3 - (0.6931471803 : ℝ) +
          (288539009 / 100000000 - 1) * ((0.6931471808 : ℝ) - 163317129 / 500000000) -
          (1 / 2 : ℝ) * (((0.6931471803 : ℝ) + 451582483 / 1000000000) +
            (-(0.6931471808 : ℝ) + 163317129 / 500000000))) +
        (0.6931471808 / 2) * (288539009 / 100000000 - 36 / 1250) ^ 2 +
        ((79321 / 4000000 : ℝ) * (6 * (0.6931471808 : ℝ) - 119165653 / 500000000) +
          (79321 / 4000000 : ℝ) * (1 - 0.6931471803 / 2 * (36 / 1250))) +
        (1 - 79321 / 4000000 : ℝ) * F_hi < (3708923 / 1000000 : ℝ) := by norm_num [F_hi]
    linarith only [hk_hi, hsq_hi, hbin_hi, hprod_hi, hrat]

private theorem upsilon_star_slope_00289_neg_v17 :
    deriv Upsilon_star_v17 (289 / 10000) < 0 := by
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hqlo := Real.log_two_gt_d9
  have hqhi := Real.log_two_lt_d9
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v17
  obtain ⟨⟨hx0_lo, _⟩, _, _, _⟩ := criticalPhaseX0_bounds_and_sign
  have hd2_mem : (289 / 10000 : ℝ) ∈ Set.Ioo (0 : ℝ) criticalPhaseX0 :=
    ⟨by norm_num, lt_trans (by norm_num) hx0_lo⟩
  obtain ⟨_, _, _, _, hform⟩ := upsilon_star_strictConcave_and_formulas_v17
  obtain ⟨hθ_ioo, _, _, hd_eq⟩ := hform (289 / 10000) hd2_mem
  obtain ⟨_, hθ_mem, hθ_spec⟩ := capThresholdTheta_pos_spec ⟨hd2_mem.1, hd2_mem.2.le⟩
  rw [half_log_two_mul_phaseTarget_sub_one] at hθ_spec
  have hg_eq : phiInfAux (capThresholdTheta (289 / 10000)) = -1 + Real.log 2 / 2 * (289 / 10000) := by
    linarith only [hθ_spec]
  have hlo_lt : phiInfAux (9949 / 500000) < -1 + 0.6931471803 / 2 * (289 / 10000) :=
    lt_trans (phiInfAux_deg5_and_g1_bounds_v17 (p := 9949 / 500000) ⟨by norm_num, by norm_num⟩).2.2.2.2
      (by norm_num)
  have hhi_gt : -1 + 0.6931471808 / 2 * (289 / 10000) < phiInfAux (19899 / 1000000) :=
    lt_trans (by norm_num)
      (phiInfAux_deg5_and_g1_bounds_v17 (p := 19899 / 1000000) ⟨by norm_num, by norm_num⟩).2.2.2.1
  have hθ_gt : (9949 / 500000 : ℝ) < capThresholdTheta (289 / 10000) := by
    by_contra hle
    have hm := strictMonoOn_phiInfAux.monotoneOn hθ_mem ⟨by norm_num, by norm_num⟩ (not_lt.mp hle)
    linarith only [hm, hg_eq, hlo_lt, hqlo]
  have hθ_lt : capThresholdTheta (289 / 10000) < 19899 / 1000000 := by
    by_contra hge
    have hm := strictMonoOn_phiInfAux.monotoneOn ⟨by norm_num, by norm_num⟩ hθ_mem (not_lt.mp hge)
    linarith only [hm, hg_eq, hhi_gt, hqhi]
  have hu_lo : (288539008 / 100000000 - 289 / 10000) / (1 - 9949 / 500000) ≤ u_fn_v17 (289 / 10000) := by
    unfold u_fn_v17 phaseTarget
    rw [div_le_div_iff₀ (by norm_num) (by linarith only [hθ_lt])]
    have h1 : (288539008 / 100000000 - 289 / 10000 : ℝ) ≤ 1 + 2 / Real.log 2 - 289 / 10000 - 1 := by
      linarith only [h2lo]
    have h2 : 1 - capThresholdTheta (289 / 10000) ≤ 1 - 9949 / 500000 := by linarith only [hθ_gt]
    have h3 : (0 : ℝ) ≤ 288539008 / 100000000 - 289 / 10000 := by norm_num
    nlinarith only [h1, h2, h3, hθ_lt]
  have hu_hi : u_fn_v17 (289 / 10000) ≤ (288539009 / 100000000 - 289 / 10000) / (1 - 19899 / 1000000) := by
    unfold u_fn_v17 phaseTarget
    exact div_le_div₀ (by norm_num) (by linarith only [h2hi]) (by norm_num) (by linarith only [hθ_lt])
  have hM_u : 2 + extendedGaussianMean q (sge1Tilt (u_fn_v17 (289 / 10000)) - 2 * q) = u_fn_v17 (289 / 10000) := by
    have hl : sge1Tilt (u_fn_v17 (289 / 10000)) - 2 * q = extendedGaussianTilt q (u_fn_v17 (289 / 10000) - 2) := by
      unfold sge1Tilt; ring
    have hu2 : 2 < u_fn_v17 (289 / 10000) := lt_of_lt_of_le (by norm_num) hu_lo
    rw [hl, extendedGaussianMean_extendedGaussianTilt q_pos (by linarith only [hu2])]; ring
  obtain ⟨_, _, _, hM_za⟩ := sge1_bounds_at_yTilt_v17 (y := 254579 / 50000) (by norm_num) (by norm_num)
  obtain ⟨_, _, hM_zb, _⟩ := sge1_bounds_at_yTilt_v17 (y := 254581 / 50000) (by norm_num) (by norm_num)
  have hμ_ge : yTilt (254579 / 50000) ≤ sge1Tilt (u_fn_v17 (289 / 10000)) := by
    by_contra hlt
    have hm := strictMono_extendedGaussianMean q q_pos
      (show sge1Tilt (u_fn_v17 (289 / 10000)) - 2 * q < yTilt (254579 / 50000) - 2 * q by linarith only [hlt])
    have ha : sge1MeanUb9Y_v17 (254579 / 50000) <
        (288539008 / 100000000 - 289 / 10000) / (1 - 9949 / 500000) := by
      unfold sge1MeanUb9Y_v17 nineFirstY_v17 sevenFirstY ninePartY_v17 sevenPartY; norm_num
    linarith only [hm, hM_u, hM_za, ha, hu_lo]
  have hμ_le : sge1Tilt (u_fn_v17 (289 / 10000)) ≤ yTilt (254581 / 50000) := by
    by_contra hgt
    have hm := strictMono_extendedGaussianMean q q_pos
      (show yTilt (254581 / 50000) - 2 * q < sge1Tilt (u_fn_v17 (289 / 10000)) - 2 * q by linarith only [hgt])
    have hb : (288539009 / 100000000 - 289 / 10000) / (1 - 19899 / 1000000) < nineMeanY_v17 (254581 / 50000) := by
      unfold nineMeanY_v17 nineFirstY_v17 sevenFirstY ninePartY_v17 sevenPartY; norm_num
    linarith only [hm, hM_u, hM_zb, hb, hu_hi]
  have hc8_inv : -(3 * (0.6931471808 : ℝ)) ≤ Real.log (1 / 8) := by
    rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith only [hqhi]
  have hc32 : 5 * (0.6931471803 : ℝ) ≤ Real.log 32 := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [hqlo]
  have hc64_inv : -(6 * (0.6931471808 : ℝ)) ≤ Real.log (1 / 64) := by
    rw [one_div, Real.log_inv, show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith only [hqhi]
  have hg_zb2 := log_ge_of_artanh (m := 50000 / 254581) (c := 1 / 8)
    (u := 4443117 / 20000000) (lc := -(3 * (0.6931471808 : ℝ))) (L := 90369097 / 200000000)
    (by norm_num) hc8_inv (by norm_num) (by norm_num) (by norm_num) 6 (by norm_num [Finset.sum_range_succ])
  rw [show (50000 / 254581 : ℝ) = (254581 / 50000 : ℝ)⁻¹ by norm_num, Real.log_inv] at hg_zb2
  have hg_P9 := log_ge_of_artanh (m := ninePartY_v17 (254579 / 50000)) (c := 32)
    (u := 10479887 / 50000000) (lc := 5 * (0.6931471803 : ℝ)) (L := 425501131 / 1000000000)
    (by norm_num) hc32 (by norm_num) (by norm_num)
    (by unfold ninePartY_v17 sevenPartY; norm_num) 6 (by norm_num [Finset.sum_range_succ])
  have hg_odds := log_ge_of_artanh (m := ((1 - 9949 / 500000 : ℝ) / (9949 / 500000))⁻¹) (c := 1 / 64)
    (u := 3254497 / 25000000) (lc := -(6 * (0.6931471808 : ℝ))) (L := 261845653 / 1000000000)
    (by norm_num) hc64_inv (by norm_num) (by norm_num) (by norm_num) 6 (by norm_num [Finset.sum_range_succ])
  rw [Real.log_inv] at hg_odds
  rw [hd_eq]
  set θ := capThresholdTheta (289 / 10000)
  set μ := sge1Tilt (u_fn_v17 (289 / 10000))
  have hP9_pos : 0 < ninePartY_v17 (254579 / 50000) := by
    unfold ninePartY_v17 sevenPartY; norm_num
  have hZ_lo : ninePartY_v17 (254579 / 50000) ≤ partitionFn Sge1 μ :=
    (partitionFn_Sge1_yTilt_bounds_v17 (by norm_num) (by norm_num)).1.trans
      (gaussWeight_and_partitionFn_Sge1_mono_v17 hμ_ge).2
  have hlogZ_lb : 5 * (0.6931471803 : ℝ) + 425501131 / 1000000000 ≤ Real.log (partitionFn Sge1 μ) :=
    hg_P9.trans (Real.log_le_log hP9_pos hZ_lo)
  have hθ_lt1 : θ < 1 := lt_trans hθ_ioo.2 (by norm_num)
  have hodds_le2 : (1 - θ) / θ ≤ (1 - 9949 / 500000 : ℝ) / (9949 / 500000) := by
    rw [div_le_div_iff₀ hθ_ioo.1 (by norm_num)]
    have hθ_pos := hθ_ioo.1
    nlinarith only [hθ_gt, hθ_pos]
  have hodds_ub : Real.log ((1 - θ) / θ) ≤ 6 * (0.6931471808 : ℝ) - 261845653 / 1000000000 :=
    (Real.log_le_log (div_pos (sub_pos.mpr hθ_lt1) hθ_ioo.1) hodds_le2).trans
      (by linarith only [hg_odds])
  obtain ⟨_, hg1_lo, _, _, _⟩ :=
    phiInfAux_deg5_and_g1_bounds_v17 ⟨hθ_ioo.1, hθ_lt1⟩
  have hθp_pos : 0 ≤ θ1_fn_v17 (289 / 10000) := by
    unfold θ1_fn_v17
    exact div_nonneg (half_pos hq_pos).le
      (lt_trans (by have := hθ_ioo.1; positivity : (0 : ℝ) < 1 / 2 + θ / 3) hg1_lo).le
  have hθp_hi : θ1_fn_v17 (289 / 10000) ≤ (0.6931471808 / 2) / (1 / 2 + (9949 / 500000 : ℝ) / 3) := by
    unfold θ1_fn_v17
    exact div_le_div₀ (by norm_num) (by linarith only [hqhi]) (by norm_num) (by linarith only [hg1_lo, hθ_gt])
  set G2_hi : ℝ := (6 * (0.6931471808 : ℝ) - 261845653 / 1000000000) -
      (5 * (0.6931471803 : ℝ) + 425501131 / 1000000000)
  have hm : θ1_fn_v17 (289 / 10000) * (Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ)) ≤
      ((0.6931471808 / 2) / (1 / 2 + (9949 / 500000 : ℝ) / 3)) * G2_hi := by
    rcases le_or_gt 0 (Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ)) with hnn | hneg
    · exact mul_le_mul hθp_hi (by linarith only [hodds_ub, hlogZ_lb]) hnn (by norm_num)
    · exact (mul_nonpos_of_nonneg_of_nonpos hθp_pos hneg.le).trans (by norm_num [G2_hi])
  have hμ_hi_val : μ ≤ 0.6931471808 / 2 + 3 * (0.6931471808 : ℝ) - 90369097 / 200000000 := by
    have ht : yTilt (254581 / 50000) ≤ 0.6931471808 / 2 + 3 * (0.6931471808 : ℝ) - 90369097 / 200000000 := by
      unfold yTilt; linarith only [hqhi, hg_zb2]
    linarith only [ht, hμ_le]
  have hqd_hi : Real.log 2 * (289 / 10000) ≤ 0.6931471808 * (289 / 10000) := by linarith only [hqhi]
  have hrat : (0.6931471808 / 2 + 3 * (0.6931471808 : ℝ) - 90369097 / 200000000) +
      0.6931471808 * (289 / 10000) - 2 +
      ((0.6931471808 / 2) / (1 / 2 + (9949 / 500000 : ℝ) / 3)) * G2_hi < 0 := by
    norm_num [G2_hi]
  linarith only [hμ_hi_val, hqd_hi, hm, hrat]

private theorem upsilon_star_peak_osc_and_theta_star_v17 :
    (36888 / 10000 : ℝ) < Upsilon_star_v17 0 ∧
    Upsilon_star_v17 0 < 36889 / 10000 ∧
    (∃ d_max : ℝ,
      d_max ∈ Set.Ioo (36 / 1250 : ℝ) (289 / 10000) ∧
      d_max < criticalPhaseX0 ∧
      deriv Upsilon_star_v17 d_max = 0 ∧
      StrictMonoOn Upsilon_star_v17 (Set.Icc 0 d_max) ∧
      StrictAntiOn Upsilon_star_v17 (Set.Icc d_max 1) ∧
      (∀ d ∈ Set.Icc (0 : ℝ) 1,
        Upsilon_star_v17 0 ≤ Upsilon_star_v17 d ∧ Upsilon_star_v17 d ≤ Upsilon_star_v17 d_max) ∧
      (∀ d ∈ Set.Icc (0 : ℝ) 1, d ≠ d_max → Upsilon_star_v17 d < Upsilon_star_v17 d_max) ∧
      (37089 / 10000 : ℝ) < Upsilon_star_v17 d_max ∧
      Upsilon_star_v17 d_max < 37090 / 10000 ∧
      (2008 / 100000 : ℝ) < Upsilon_star_v17 d_max - Upsilon_star_v17 0 ∧
      Upsilon_star_v17 d_max - Upsilon_star_v17 0 < 2010 / 100000) ∧
    (∀ d : ℝ,
      Theta_star_v17 d =
        (3 - Real.log 2 - (1 / 2 : ℝ) * Real.log Real.pi +
          (Real.log 2 / 2) * (phaseTarget d) ^ 2 + F_star_v17 d) / (4 * Real.log 2) ∧
      Theta_star_v17 d =
        (Upsilon_star_v17 d + (2 / Real.log 2 - 1 / 2) * Real.log (Real.log 2)) /
          (4 * Real.log 2)) ∧
    (∀ d ∈ Set.Icc (0 : ℝ) 1,
      (10151 / 10000 : ℝ) < Theta_star_v17 d ∧ Theta_star_v17 d < 10224 / 10000) := by
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hqlo := Real.log_two_gt_d9
  have hqhi := Real.log_two_lt_d9
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v17
  obtain ⟨⟨hx0_lo, _⟩, _, _, _⟩ := criticalPhaseX0_bounds_and_sign
  obtain ⟨_, hUps_star_1, _, hUps_star_cont, _, hC1_star, _, _, _, _, _, _, _, _⟩ :=
    upsilon_star_continuity_and_periodic_v17
  obtain ⟨_, _, hanti_d1, _, _⟩ := upsilon_star_strictConcave_and_formulas_v17
  obtain ⟨hu0_lo, hu0_hi⟩ := upsilon_star_zero_bounds_v17
  obtain ⟨hd1_pos, hd1_hi⟩ := upsilon_star_slope_00288_bounds_v17
  obtain ⟨hv1_lo, hv1_hi⟩ := upsilon_star_val_00288_bounds_v17
  have hd2_neg := upsilon_star_slope_00289_neg_v17
  obtain ⟨_, _, hlog_q_lb, hlog_q_ub, _, _⟩ := kappa_st_and_log_q_pi_certs_v17
  have hCont_d1 : ContinuousOn (deriv Upsilon_star_v17) (Set.Ioo 0 1) := by
    have h01 : ContDiffOn ℝ (0 + 1) Upsilon_star_v17 (Set.Ioo 0 1) := hC1_star
    exact contDiffOn_zero.mp (((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp h01).2.2)
  have hDiff_01 : DifferentiableOn ℝ Upsilon_star_v17 (Set.Ioo 0 1) := by
    have h01 : ContDiffOn ℝ (0 + 1) Upsilon_star_v17 (Set.Ioo 0 1) := hC1_star
    exact ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp h01).1
  have hivt : (0 : ℝ) ∈ deriv Upsilon_star_v17 '' Set.Icc (36 / 1250) (289 / 10000) :=
    intermediate_value_Icc' (by norm_num)
      (hCont_d1.mono fun x hx ↦ ⟨by linarith only [hx.1], by linarith only [hx.2]⟩)
      ⟨hd2_neg.le, hd1_pos.le⟩
  rcases hivt with ⟨d_max, hd_icc, hd_zero⟩
  have hd_gt1 : (36 / 1250 : ℝ) < d_max :=
    lt_of_le_of_ne hd_icc.1 fun heq ↦ by rw [← heq] at hd_zero; linarith only [hd_zero, hd1_pos]
  have hd_lt2 : d_max < 289 / 10000 :=
    lt_of_le_of_ne hd_icc.2 fun heq ↦ by rw [heq] at hd_zero; linarith only [hd_zero, hd2_neg]
  have hd_ioo : d_max ∈ Set.Ioo (36 / 1250 : ℝ) (289 / 10000) := ⟨hd_gt1, hd_lt2⟩
  have hd_lt_x0 : d_max < criticalPhaseX0 := lt_trans (lt_trans hd_lt2 (by norm_num)) hx0_lo
  have hd_01 : d_max ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith only [hd_gt1], by linarith only [hd_lt2]⟩
  have hmono_left : StrictMonoOn Upsilon_star_v17 (Set.Icc 0 d_max) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 d_max)
      (hUps_star_cont.mono fun x hx ↦ ⟨hx.1, le_trans hx.2 hd_01.2.le⟩)
    intro x hx; rw [interior_Icc] at hx
    have hgt := hanti_d1 ⟨hx.1, lt_trans hx.2 hd_01.2⟩ hd_01 hx.2
    linarith only [hgt, hd_zero]
  have hanti_right : StrictAntiOn Upsilon_star_v17 (Set.Icc d_max 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc d_max 1)
      (hUps_star_cont.mono fun x hx ↦ ⟨le_trans hd_01.1.le hx.1, hx.2⟩)
    intro x hx; rw [interior_Icc] at hx
    have hlt := hanti_d1 hd_01 ⟨lt_trans hd_01.1 hx.1, hx.2⟩ hx.1
    linarith only [hlt, hd_zero]
  have hmin_max : ∀ d ∈ Set.Icc (0 : ℝ) 1,
      Upsilon_star_v17 0 ≤ Upsilon_star_v17 d ∧ Upsilon_star_v17 d ≤ Upsilon_star_v17 d_max := by
    intro d hd
    rcases le_total d d_max with hle | hge
    · exact ⟨hmono_left.monotoneOn ⟨le_rfl, hd_01.1.le⟩ ⟨hd.1, hle⟩ hd.1,
        hmono_left.monotoneOn ⟨hd.1, hle⟩ ⟨hd_01.1.le, le_rfl⟩ hle⟩
    · refine ⟨?_, hanti_right.antitoneOn ⟨le_rfl, hd_01.2.le⟩ ⟨hge, hd.2⟩ hge⟩
      rw [← hUps_star_1]
      exact hanti_right.antitoneOn ⟨hge, hd.2⟩ ⟨hd_01.2.le, le_rfl⟩ hd.2
  have huniq : ∀ d ∈ Set.Icc (0 : ℝ) 1, d ≠ d_max → Upsilon_star_v17 d < Upsilon_star_v17 d_max := by
    intro d hd hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono_left ⟨hd.1, hlt.le⟩ ⟨hd_01.1.le, le_rfl⟩ hlt
    · exact hanti_right ⟨le_rfl, hd_01.2.le⟩ ⟨hgt.le, hd.2⟩ hgt
  have hpeak_lo : (370892 / 100000 : ℝ) < Upsilon_star_v17 d_max :=
    hv1_lo.trans (hmono_left ⟨by norm_num, hd_gt1.le⟩ ⟨hd_01.1.le, le_rfl⟩ hd_gt1)
  have hpeak_hi : Upsilon_star_v17 d_max < 3708924 / 1000000 := by
    have hmvt : Upsilon_star_v17 d_max - Upsilon_star_v17 (36 / 1250) ≤
        deriv Upsilon_star_v17 (36 / 1250) * (d_max - 36 / 1250) :=
      Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc (36 / 1250) d_max)
        (hUps_star_cont.mono fun x hx ↦ ⟨by linarith only [hx.1], le_trans hx.2 hd_01.2.le⟩)
        (hDiff_01.mono fun x hx ↦ by
          rw [interior_Icc] at hx; exact ⟨by linarith only [hx.1], lt_trans hx.2 hd_01.2⟩)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact (hanti_d1 ⟨by norm_num, by norm_num⟩ ⟨by linarith only [hx.1], lt_trans hx.2 hd_01.2⟩ hx.1).le)
        (36 / 1250) ⟨le_rfl, hd_gt1.le⟩ d_max ⟨hd_gt1.le, le_rfl⟩ hd_gt1.le
    have hgap : d_max - 36 / 1250 < 1 / 10000 := by linarith only [hd_lt2]
    have hprod : deriv Upsilon_star_v17 (36 / 1250) * (d_max - 36 / 1250) <
        (6 / 10000) * (1 / 10000) :=
      mul_lt_mul'' hd1_hi hgap hd1_pos.le (by linarith only [hd_gt1])
    linarith only [hv1_hi, hmvt, hprod]
  have hTheta_id : ∀ d : ℝ,
      Theta_star_v17 d =
        (3 - Real.log 2 - (1 / 2 : ℝ) * Real.log Real.pi +
          (Real.log 2 / 2) * (phaseTarget d) ^ 2 + F_star_v17 d) / (4 * Real.log 2) ∧
      Theta_star_v17 d =
        (Upsilon_star_v17 d + (2 / Real.log 2 - 1 / 2) * Real.log (Real.log 2)) /
          (4 * Real.log 2) := by
    intro d
    have h1 : Theta_star_v17 d =
        (3 - Real.log 2 - (1 / 2 : ℝ) * Real.log Real.pi +
          (Real.log 2 / 2) * (phaseTarget d) ^ 2 + F_star_v17 d) / (4 * Real.log 2) := by
      unfold Theta_star_v17 Theta_v17 Psi_v17
      field_simp [hq_pos.ne']; ring
    refine ⟨h1, ?_⟩
    rw [h1]; congr 1
    unfold Upsilon_star_v17 kappa_st_v17
    rw [Real.log_mul Real.pi_ne_zero hq_pos.ne']; ring
  have hTheta_bds : ∀ d ∈ Set.Icc (0 : ℝ) 1,
      (10151 / 10000 : ℝ) < Theta_star_v17 d ∧ Theta_star_v17 d < 10224 / 10000 := by
    intro d hd
    rw [(hTheta_id d).2]
    obtain ⟨hd_lo, hd_hi⟩ := hmin_max d hd
    have hrew : (2 / Real.log 2 - 1 / 2) * Real.log (Real.log 2) =
        -((2 / Real.log 2 - 1 / 2) * (-Real.log (Real.log 2))) := by ring
    rw [hrew]
    have hm_hi : (2 / Real.log 2 - 1 / 2) * (-Real.log (Real.log 2)) ≤
        (288539009 / 100000000 - 1 / 2) * (0.6931471808 - 163317129 / 500000000) :=
      mul_le_mul (by linarith only [h2hi]) (by linarith only [hlog_q_lb])
        (by linarith only [hlog_q_ub]) (by norm_num)
    have hm_lo : (288539008 / 100000000 - 1 / 2) * (183256459 / 500000000) ≤
        (2 / Real.log 2 - 1 / 2) * (-Real.log (Real.log 2)) :=
      mul_le_mul (by linarith only [h2lo]) (by linarith only [hlog_q_ub])
        (by norm_num) (by linarith only [h2lo])
    constructor
    · rw [lt_div_iff₀ (by positivity)]
      linarith only [hu0_lo, hd_lo, hm_hi, hqhi]
    · rw [div_lt_iff₀ (by positivity)]
      linarith only [hpeak_hi, hd_hi, hm_lo, hqlo]
  exact ⟨by linarith only [hu0_lo], by linarith only [hu0_hi],
    ⟨d_max, hd_ioo, hd_lt_x0, hd_zero, hmono_left, hanti_right, hmin_max, huniq,
      by linarith only [hpeak_lo], by linarith only [hpeak_hi],
      by linarith only [hpeak_lo, hu0_hi], by linarith only [hpeak_hi, hu0_lo]⟩,
    hTheta_id, hTheta_bds⟩

private theorem phaseRootS0_base2_formula_v17 {n : ℕ} (hn1 : 1 < n) :
    phaseRootS0 n =
      (2 / q) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) + Real.log q - q) := by
  unfold phaseRootS0
  rw [alphaZero_eq_two_phaseS_div_q_add_one hn1]
  unfold phaseS phaseC logLogOrder logOrder
  field_simp [q_ne_zero]; ring

private theorem base2_bridge_asymp_v17 :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ n : ℕ in atTop,
        let ell2 : ℝ := Real.logb 2 (Real.logb 2 (n : ℝ))
        c₁ * (Real.log (Real.log (n : ℝ))) ^ 3 / Real.log (n : ℝ) ≤
          (ell2 + 1) ^ 3 / phaseRootS0 n ∧
        (ell2 + 1) ^ 3 / phaseRootS0 n ≤
          c₂ * (Real.log (Real.log (n : ℝ))) ^ 3 / Real.log (n : ℝ)) ∧
    Tendsto (fun n : ℕ ↦
      if 5 ≤ n then (Real.logb 2 (Real.logb 2 (n : ℝ)) + 1) ^ 3 / phaseRootS0 n else 0)
      atTop (nhds 0) := by
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hqlo := Real.log_two_gt_d9
  have hqhi := Real.log_two_lt_d9
  obtain ⟨_, _, hlog_q_lb, hlog_q_ub, _, _⟩ := kappa_st_and_log_q_pi_certs_v17
  have hL_big := tendsto_logOrder_atTop.eventually_ge_atTop 20
  have hell_big := tendsto_logLogOrder_atTop.eventually_ge_atTop 4
  have hll_o := logLogOrder_isLittleO_logOrder.bound (by norm_num : (0 : ℝ) < 1 / 4)
  have hev_bds : ∀ᶠ n : ℕ in atTop,
      5 ≤ n ∧
      (1 / 3 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 3 / Real.log (n : ℝ) ≤
        (Real.logb 2 (Real.logb 2 (n : ℝ)) + 1) ^ 3 / phaseRootS0 n ∧
      (Real.logb 2 (Real.logb 2 (n : ℝ)) + 1) ^ 3 / phaseRootS0 n ≤
        27 * (Real.log (Real.log (n : ℝ))) ^ 3 / Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 5, hL_big, hell_big, hll_o] with n hn5 hL20 hell4 hllo
    set L := Real.log (n : ℝ)
    set ell := Real.log (Real.log (n : ℝ))
    change 20 ≤ L at hL20
    change 4 ≤ ell at hell4
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hllo
    change |ell| ≤ (1 / 4 : ℝ) * |L| at hllo
    rw [abs_of_pos (by linarith only [hell4]), abs_of_pos (by linarith only [hL20])] at hllo
    have hell2_eq : Real.logb 2 (Real.logb 2 (n : ℝ)) = (ell - Real.log (Real.log 2)) / Real.log 2 := by
      rw [Real.logb, Real.logb, Real.log_div (by linarith only [hL20] : L ≠ 0) hq_pos.ne']
    have hell2_lo : ell ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) + 1 := by
      rw [hell2_eq]
      have h1 : ell ≤ (ell - Real.log (Real.log 2)) / Real.log 2 := by
        rw [le_div_iff₀ hq_pos]; nlinarith only [hqhi, hlog_q_ub, hell4]
      linarith only [h1]
    have hell2_hi : Real.logb 2 (Real.logb 2 (n : ℝ)) + 1 ≤ 3 * ell := by
      rw [hell2_eq]
      have h1 : (ell - Real.log (Real.log 2)) / Real.log 2 ≤ 2 * ell := by
        rw [div_le_iff₀ hq_pos]; nlinarith only [hqlo, hlog_q_lb, hell4]
      linarith only [h1, hell4]
    have hs0_eq := phaseRootS0_base2_formula_v17 (by omega : 1 < n)
    change phaseRootS0 n = (2 / Real.log 2) * (L - ell + Real.log (Real.log 2) - Real.log 2) at hs0_eq
    have hs0_div : phaseRootS0 n =
        2 * (L - ell + Real.log (Real.log 2) - Real.log 2) / Real.log 2 := by
      rw [hs0_eq]; ring
    have hs0_lo : L ≤ phaseRootS0 n := by
      rw [hs0_div, le_div_iff₀ hq_pos]
      nlinarith only [hqhi, hlog_q_lb, hllo, hL20]
    have hs0_hi : phaseRootS0 n ≤ 3 * L := by
      rw [hs0_div, div_le_iff₀ hq_pos]
      nlinarith only [hqlo, hlog_q_ub, hell4, hL20]
    have hs0_pos : 0 < phaseRootS0 n := lt_of_lt_of_le (by linarith only [hL20]) hs0_lo
    have hlo_q : (1 / 3 : ℝ) * ell ^ 3 / L ≤
        (Real.logb 2 (Real.logb 2 (n : ℝ)) + 1) ^ 3 / phaseRootS0 n := by
      rw [show (1 / 3 : ℝ) * ell ^ 3 / L = ell ^ 3 / (3 * L) by ring]
      exact div_le_div₀ (pow_nonneg (by linarith only [hell2_lo, hell4]) 3)
        (pow_le_pow_left₀ (by linarith only [hell4]) hell2_lo 3) hs0_pos hs0_hi
    have hhi_q : (Real.logb 2 (Real.logb 2 (n : ℝ)) + 1) ^ 3 / phaseRootS0 n ≤
        27 * ell ^ 3 / L := by
      rw [show 27 * ell ^ 3 / L = (3 * ell) ^ 3 / L by ring]
      exact div_le_div₀ (pow_nonneg (by linarith only [hell4]) 3)
        (pow_le_pow_left₀ (by linarith only [hell2_lo, hell4]) hell2_hi 3)
        (by linarith only [hL20]) hs0_lo
    exact ⟨hn5, hlo_q, hhi_q⟩
  have hrate0 : Tendsto (fun n : ℕ ↦ 27 * (Real.log (Real.log (n : ℝ))) ^ 3 / Real.log (n : ℝ))
      atTop (nhds 0) := by
    have ho : (fun x : ℝ ↦ (Real.log x) ^ (3 : ℝ)) =o[atTop] (fun x : ℝ ↦ x ^ (1 : ℝ)) :=
      isLittleO_log_rpow_rpow_atTop (3 : ℝ) zero_lt_one
    have h0 := ((ho.comp_tendsto tendsto_logOrder_atTop).tendsto_div_nhds_zero).const_mul 27
    rw [mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n _
    dsimp only [Function.comp_apply, logOrder]
    rw [Real.rpow_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have htend0 : Tendsto (fun n : ℕ ↦
      if 5 ≤ n then (Real.logb 2 (Real.logb 2 (n : ℝ)) + 1) ^ 3 / phaseRootS0 n else 0)
      atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate0
      (by filter_upwards [hev_bds] with n ⟨hn5, hlo, _⟩
          rw [if_pos hn5]
          have hL_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
          have hell_nn : 0 ≤ Real.log (Real.log (n : ℝ)) :=
            Real.log_nonneg (by
              have hgt : (4 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 4 < n)
              have hl4 : Real.log 4 = 2 * Real.log 2 := by
                rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
              linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 4) hgt, hl4, Real.log_two_gt_d9])
          exact le_trans (by positivity) hlo)
      (by filter_upwards [hev_bds] with n ⟨hn5, _, hhi⟩; rw [if_pos hn5]; exact hhi)
  exact ⟨⟨1 / 3, 27, by norm_num, by norm_num, hev_bds.mono fun _ h ↦ ⟨h.2.1, h.2.2⟩⟩, htend0⟩

private theorem base2_series_identities_and_asymptotics_v17 :
    phaseRootS0 2 = 0 ∧ phaseRootS0 4 = 0 ∧
    (∀ {n : ℕ}, 5 ≤ n →
      let L2 : ℝ := Real.logb 2 (n : ℝ)
      let ell2 : ℝ := Real.logb 2 (Real.logb 2 (n : ℝ))
      phaseRootS0 n = 2 * (L2 - ell2 - 1) ∧
      0 < 2 * (L2 - ell2 - 1) ∧
      r_star_chi_v17 n =
        (n : ℝ) / (2 * (L2 - ell2 - 1)) -
          ((1 / (2 * Real.log 2) - 1 / 8) * ell2 + Theta_star_v17 (phaseDelta n)) *
            ((n : ℝ) / L2 ^ 3) ∧
      r_star_chi_v17 n - r_poly_chi_v17 n =
        (ell2 + 1) ^ 3 * (n : ℝ) / (L2 ^ 3 * phaseRootS0 n) ∧
      r_star_zeta_v17 n - r_poly_zeta_v17 n =
        (ell2 + 1) ^ 3 * (n : ℝ) / (L2 ^ 3 * phaseRootS0 n) ∧
      r_poly_chi_v17 n - r_poly_zeta_v17 n =
        (1 / 4 : ℝ) * ((n : ℝ) / L2 ^ 3) ∧
      (∀ G : LabeledGraph n,
        let tilde_X_chi : ℝ := L2 ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_star_chi_v17 n)
        let tilde_X_zeta : ℝ := L2 ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_star_zeta_v17 n)
        let hat_X_chi : ℝ := L2 ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_poly_chi_v17 n)
        let hat_X_zeta : ℝ := L2 ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_poly_zeta_v17 n)
        let Y_n : ℝ := L2 ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - (cochromaticNumber G : ℝ))
        hat_X_chi - tilde_X_chi = (ell2 + 1) ^ 3 / phaseRootS0 n ∧
        hat_X_zeta - tilde_X_zeta = (ell2 + 1) ^ 3 / phaseRootS0 n ∧
        Y_n - 1 / 4 = hat_X_chi - hat_X_zeta)) ∧
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ n : ℕ in atTop,
        let ell2 : ℝ := Real.logb 2 (Real.logb 2 (n : ℝ))
        c₁ * (Real.log (Real.log (n : ℝ))) ^ 3 / Real.log (n : ℝ) ≤
          (ell2 + 1) ^ 3 / phaseRootS0 n ∧
        (ell2 + 1) ^ 3 / phaseRootS0 n ≤
          c₂ * (Real.log (Real.log (n : ℝ))) ^ 3 / Real.log (n : ℝ)) ∧
    Tendsto (fun n : ℕ ↦
      if 5 ≤ n then (Real.logb 2 (Real.logb 2 (n : ℝ)) + 1) ^ 3 / phaseRootS0 n else 0)
      atTop (nhds 0) := by
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨_, _, _, hTheta_id, _⟩ := upsilon_star_peak_osc_and_theta_star_v17
  obtain ⟨_, _, _, ⟨⟨hs0_2, hs0_4, hs0_pos_ge5⟩, _, _, _⟩⟩ := explicit_fourthOrder_corridorRoot_and_benchmarks
  refine ⟨hs0_2, hs0_4, ?_, base2_bridge_asymp_v17.1, base2_bridge_asymp_v17.2⟩
  intro n hn5 L2 ell2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hL2_pos : 0 < L2 := Real.logb_pos one_lt_two hn1
  have hL2_def : L2 = Real.log (n : ℝ) / Real.log 2 := rfl
  have hell2_eq : ell2 = (Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2)) / Real.log 2 := by
    dsimp [ell2, L2]; rw [Real.logb, Real.logb, Real.log_div hL_pos.ne' hq_pos.ne']
  have hs0_eq : phaseRootS0 n = 2 * (L2 - ell2 - 1) := by
    rw [phaseRootS0_base2_formula_v17 (by omega : 1 < n), hL2_def, hell2_eq]
    unfold q; field_simp [hq_pos.ne']; ring
  have hs0_pos : 0 < phaseRootS0 n := hs0_pos_ge5 hn5
  have hs0_pos' : 0 < 2 * (L2 - ell2 - 1) := hs0_eq ▸ hs0_pos
  have hsub_ne : L2 - ell2 - 1 ≠ 0 := by linarith only [hs0_pos']
  have hL_eq : Real.log (n : ℝ) = Real.log 2 * L2 := by
    rw [hL2_def]; field_simp [hq_pos.ne']
  have hell_eq : Real.log (Real.log (n : ℝ)) = Real.log 2 * ell2 + Real.log (Real.log 2) := by
    rw [hell2_eq]; field_simp [hq_pos.ne']; ring
  have hUps_th : Upsilon_star_v17 (phaseDelta n) =
      4 * Real.log 2 * Theta_star_v17 (phaseDelta n) -
        (2 / Real.log 2 - 1 / 2) * Real.log (Real.log 2) := by
    have hid := (hTheta_id (phaseDelta n)).2
    rw [eq_div_iff (by positivity : (4 * Real.log 2) ≠ 0)] at hid
    linarith only [hid]
  have hr_star_eq : r_star_chi_v17 n =
      (n : ℝ) / (2 * (L2 - ell2 - 1)) -
        ((1 / (2 * Real.log 2) - 1 / 8) * ell2 + Theta_star_v17 (phaseDelta n)) *
          ((n : ℝ) / L2 ^ 3) := by
    unfold r_star_chi_v17; rw [if_pos hn5, hs0_eq, hell_eq, hL_eq, hUps_th]
    field_simp [hq_pos.ne', hL2_pos.ne']; ring
  have hdiff_chi : r_star_chi_v17 n - r_poly_chi_v17 n =
      (ell2 + 1) ^ 3 * (n : ℝ) / (L2 ^ 3 * phaseRootS0 n) := by
    rw [hr_star_eq, hs0_eq]
    unfold r_poly_chi_v17; rw [if_pos hn5]
    change (n : ℝ) / (2 * (L2 - ell2 - 1)) -
        ((1 / (2 * Real.log 2) - 1 / 8) * ell2 + Theta_star_v17 (phaseDelta n)) *
          ((n : ℝ) / L2 ^ 3) -
        ((n : ℝ) / (2 * L2) + (ell2 + 1) / 2 * ((n : ℝ) / L2 ^ 2) +
          ((1 / 2 : ℝ) * ell2 ^ 2 + (9 / 8 - 1 / (2 * Real.log 2)) * ell2 +
            1 / 2 - Theta_star_v17 (phaseDelta n)) * ((n : ℝ) / L2 ^ 3)) =
      (ell2 + 1) ^ 3 * (n : ℝ) / (L2 ^ 3 * (2 * (L2 - ell2 - 1)))
    field_simp [hq_pos.ne', hL2_pos.ne', hsub_ne]; ring
  have hdiff_zeta : r_star_zeta_v17 n - r_poly_zeta_v17 n =
      (ell2 + 1) ^ 3 * (n : ℝ) / (L2 ^ 3 * phaseRootS0 n) := by
    unfold r_star_zeta_v17 r_poly_zeta_v17
    rw [if_pos hn5, if_pos hn5]; linarith only [hdiff_chi]
  have hpoly_diff : r_poly_chi_v17 n - r_poly_zeta_v17 n =
      (1 / 4 : ℝ) * ((n : ℝ) / L2 ^ 3) := by
    unfold r_poly_zeta_v17; rw [if_pos hn5]; dsimp [L2]; ring
  refine ⟨hs0_eq, hs0_pos', hr_star_eq, hdiff_chi, hdiff_zeta, hpoly_diff, fun G ↦ ?_⟩
  intro tilde_X_chi tilde_X_zeta hat_X_chi hat_X_zeta Y_n
  have h1 : hat_X_chi - tilde_X_chi = L2 ^ 3 / (n : ℝ) * (r_star_chi_v17 n - r_poly_chi_v17 n) := by
    dsimp [hat_X_chi, tilde_X_chi]; ring
  have h2 : hat_X_zeta - tilde_X_zeta = L2 ^ 3 / (n : ℝ) * (r_star_zeta_v17 n - r_poly_zeta_v17 n) := by
    dsimp [hat_X_zeta, tilde_X_zeta]; ring
  have h3 : Y_n - (hat_X_chi - hat_X_zeta) = L2 ^ 3 / (n : ℝ) * (r_poly_chi_v17 n - r_poly_zeta_v17 n) := by
    dsimp [Y_n, hat_X_chi, hat_X_zeta]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, hdiff_chi]; field_simp [hn_pos.ne', hL2_pos.ne', hs0_pos.ne']
  · rw [h2, hdiff_zeta]; field_simp [hn_pos.ne', hL2_pos.ne', hs0_pos.ne']
  · rw [hpoly_diff] at h3
    have hc : L2 ^ 3 / (n : ℝ) * ((1 / 4 : ℝ) * ((n : ℝ) / L2 ^ 3)) = 1 / 4 := by
      field_simp [hn_pos.ne', hL2_pos.ne']
    linarith only [h3, hc]

/-- **Pillar 1 (`v17` Theorem 9.1(i)–(iii) & Appendix B, `0` hypotheses):**
proves `C^∞` smoothness, strict decrease (`Υ' < -1/200`), strict concavity (`Υ'' < -1/120`), and
integer-crossing jump `Υ(0) - lim_{δ ↑ 1} Υ(δ) = 4 (log 2) Ψ(0) > 0` of `Υ` on `[0, 1]`; proves
boundary-cap continuity repair `lim_{δ ↑ 1} Υ_*(δ) = Υ_*(0) = Υ_*(1) ∈ (3.6888, 3.6889)` and
global continuity of the `1`-periodic extension `Υ̃_*(x) := Υ_*(x - ⌊x⌋)` on `ℝ`; proves strict
concavity of `Υ_*` on `[0, 1]` (`Υ_*'' < -119/5` on `(0, x₀)`, `Υ_*'' = Υ'' < -1/120` on
`(x₀, 1)`) around a unique interior peak `δ_max ∈ (0.0288, 0.0289) ⊂ (0, x₀)` with
`Υ_*(δ_max) ∈ (3.7089, 3.7090)` and oscillation `Υ_*(δ_max) - Υ_*(0) ∈ (0.02008, 0.02010)`; and
establishes the `log log 2`-free base-`2` representation `Θ_*(δ) ∈ (1.0151, 1.0224)` and the
5-term pure `(log₂ n, log₂ log₂ n)` series `r_poly^χ(n), r_poly^ζ(n)` (`n ≥ 5`) with exact bridge
`X̂_n^• - X̃_n^• = (ℓ₂ + 1)³ / s₀(n) = Θ((log log n)³ / log n) → 0`. -/
theorem upsilonStar_periodic_continuous_strictConcave_and_base2Series :
    let F_star : ℝ → ℝ := fun d ↦
      if d ≤ criticalPhaseX0 then
        cappedDualValue Sge1 (capThresholdTheta d) (phaseTarget d)
      else
        dualValue Sge1 (phaseTarget d)
    let Psi : ℝ → ℝ := fun d ↦
      (dualValue Sge1 (phaseTarget d) - F_star d) / (4 * Real.log 2)
    let kappa_st : ℝ :=
      3 - Real.log 2 + (1 - 2 / Real.log 2) * Real.log (Real.log 2) -
        (1 / 2 : ℝ) * Real.log (Real.pi * Real.log 2)
    let Upsilon : ℝ → ℝ := fun d ↦
      kappa_st + (Real.log 2 / 2) * (phaseTarget d) ^ 2 + dualValue Sge1 (phaseTarget d)
    let Upsilon_star : ℝ → ℝ := fun d ↦
      kappa_st + (Real.log 2 / 2) * (phaseTarget d) ^ 2 + F_star d
    let tilde_Upsilon_star : ℝ → ℝ := fun x ↦ Upsilon_star (x - (⌊x⌋ : ℝ))
    let Theta : ℝ → ℝ := fun d ↦
      (3 - Real.log 2 - (1 / 2 : ℝ) * Real.log Real.pi +
        (Real.log 2 / 2) * (phaseTarget d) ^ 2 + dualValue Sge1 (phaseTarget d)) /
        (4 * Real.log 2)
    let Theta_star : ℝ → ℝ := fun d ↦ Theta d - Psi d
    let r_star_chi : ℕ → ℝ := fun n ↦
      if 5 ≤ n then
        (n : ℝ) / phaseRootS0 n -
          (Real.log 2) ^ 2 / 4 *
            ((2 / Real.log 2 - 1 / 2) * Real.log (Real.log (n : ℝ)) +
              Upsilon_star (phaseDelta n)) *
            ((n : ℝ) / (Real.log (n : ℝ)) ^ 3)
      else 0
    let r_star_zeta : ℕ → ℝ := fun n ↦
      if 5 ≤ n then
        r_star_chi n - (1 / 4 : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3)
      else 0
    let r_poly_chi : ℕ → ℝ := fun n ↦
      if 5 ≤ n then
        (n : ℝ) / (2 * Real.logb 2 (n : ℝ)) +
          (Real.logb 2 (Real.logb 2 (n : ℝ)) + 1) / 2 *
            ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) +
          ((1 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 +
              (9 / 8 - 1 / (2 * Real.log 2)) * Real.logb 2 (Real.logb 2 (n : ℝ)) +
              1 / 2 - Theta_star (phaseDelta n)) *
            ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3)
      else 0
    let r_poly_zeta : ℕ → ℝ := fun n ↦
      if 5 ≤ n then
        r_poly_chi n - (1 / 4 : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3)
      else 0
    -- 1. `C^∞` smoothness, strict decrease/concavity, and integer-crossing jump of `Upsilon`:
    (ContDiffOn ℝ (⊤ : ℕ∞) Upsilon (Set.Icc 0 1) ∧
      (∀ r : ℕ, ContDiffOn ℝ r Upsilon (Set.Icc 0 1)) ∧
      (∀ d ∈ Set.Icc (0 : ℝ) 1,
        extendedGaussianRawVariance q (sge1Tilt (phaseTarget d) - 2 * q) < 57 / 40 ∧
        HasDerivAt Upsilon (sge1Tilt (phaseTarget d) - Real.log 2 * phaseTarget d) d ∧
        deriv Upsilon d = sge1Tilt (phaseTarget d) - Real.log 2 * phaseTarget d ∧
        deriv Upsilon d ≤ deriv Upsilon 0 ∧
        HasDerivAt (deriv Upsilon)
          (Real.log 2 - (extendedGaussianRawVariance q (sge1Tilt (phaseTarget d) - 2 * q))⁻¹) d ∧
        deriv (deriv Upsilon) d =
          Real.log 2 - (extendedGaussianRawVariance q (sge1Tilt (phaseTarget d) - 2 * q))⁻¹ ∧
        deriv (deriv Upsilon) d < -(1 / 120 : ℝ)) ∧
      deriv Upsilon 0 < -(1 / 200 : ℝ) ∧
      StrictAntiOn Upsilon (Set.Icc 0 1) ∧
      StrictConcaveOn ℝ (Set.Icc 0 1) Upsilon ∧
      Tendsto Upsilon (nhdsWithin 1 (Set.Iio 1)) (nhds (Upsilon 1)) ∧
      Upsilon 0 - Upsilon 1 = 4 * Real.log 2 * Psi 0 ∧
      0 < Upsilon 0 - Upsilon 1) ∧
    -- 2. Boundary-cap continuity repair & global `1`-periodic `C(ℝ)` extension `tilde_Upsilon_star`:
    (Upsilon_star 0 = Upsilon 1 ∧
      Upsilon_star 1 = Upsilon_star 0 ∧
      (∀ d : ℝ, criticalPhaseX0 ≤ d → Upsilon_star d = Upsilon d) ∧
      ContinuousOn Upsilon_star (Set.Icc 0 1) ∧
      Tendsto Upsilon_star (nhdsWithin 1 (Set.Iio 1)) (nhds (Upsilon_star 0)) ∧
      ContDiffOn ℝ 1 Upsilon_star (Set.Ioo 0 1) ∧
      ContDiffOn ℝ 2 Upsilon_star (Set.Ioo 0 criticalPhaseX0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Upsilon_star (Set.Ioo criticalPhaseX0 1) ∧
      (∀ x : ℝ, tilde_Upsilon_star (x + 1) = tilde_Upsilon_star x) ∧
      (∀ d ∈ Set.Ico (0 : ℝ) 1, tilde_Upsilon_star d = Upsilon_star d) ∧
      tilde_Upsilon_star 1 = Upsilon_star 0 ∧
      Continuous tilde_Upsilon_star ∧
      ContDiffOn ℝ 1 tilde_Upsilon_star {x : ℝ | ∀ m : ℤ, x ≠ (m : ℝ)} ∧
      ContDiffOn ℝ 2 tilde_Upsilon_star
        {x : ℝ | (∀ m : ℤ, x ≠ (m : ℝ)) ∧ (∀ m : ℤ, x ≠ criticalPhaseX0 + (m : ℝ))}) ∧
    -- 3. Strict concavity, unique interior peak `δ_max ∈ (0.0288, 0.0289)`, & `Θ_*` bounds:
    ((∀ d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0, deriv (deriv Upsilon_star) d < -(119 / 5 : ℝ)) ∧
      (∀ d ∈ Set.Ioo criticalPhaseX0 1,
        deriv (deriv Upsilon_star) d = deriv (deriv Upsilon) d ∧
          deriv (deriv Upsilon_star) d < -(1 / 120 : ℝ)) ∧
      StrictAntiOn (deriv Upsilon_star) (Set.Ioo 0 1) ∧
      StrictConcaveOn ℝ (Set.Icc 0 1) Upsilon_star ∧
      (36888 / 10000 : ℝ) < Upsilon_star 0 ∧ Upsilon_star 0 < 36889 / 10000 ∧
      (∃ d_max : ℝ,
        d_max ∈ Set.Ioo (36 / 1250 : ℝ) (289 / 10000) ∧
        d_max < criticalPhaseX0 ∧
        deriv Upsilon_star d_max = 0 ∧
        StrictMonoOn Upsilon_star (Set.Icc 0 d_max) ∧
        StrictAntiOn Upsilon_star (Set.Icc d_max 1) ∧
        (∀ d ∈ Set.Icc (0 : ℝ) 1,
          Upsilon_star 0 ≤ Upsilon_star d ∧ Upsilon_star d ≤ Upsilon_star d_max) ∧
        (∀ d ∈ Set.Icc (0 : ℝ) 1, d ≠ d_max → Upsilon_star d < Upsilon_star d_max) ∧
        (37089 / 10000 : ℝ) < Upsilon_star d_max ∧
        Upsilon_star d_max < 37090 / 10000 ∧
        (2008 / 100000 : ℝ) < Upsilon_star d_max - Upsilon_star 0 ∧
        Upsilon_star d_max - Upsilon_star 0 < 2010 / 100000) ∧
      (∀ d : ℝ,
        Theta_star d =
          (3 - Real.log 2 - (1 / 2 : ℝ) * Real.log Real.pi +
            (Real.log 2 / 2) * (phaseTarget d) ^ 2 + F_star d) / (4 * Real.log 2) ∧
        Theta_star d =
          (Upsilon_star d + (2 / Real.log 2 - 1 / 2) * Real.log (Real.log 2)) /
            (4 * Real.log 2)) ∧
      (∀ d ∈ Set.Icc (0 : ℝ) 1,
        (10151 / 10000 : ℝ) < Theta_star d ∧ Theta_star d < 10224 / 10000)) ∧
    -- 4. `log log 2`-free base-`2` representation & 5-term pure `(log₂ n, log₂ log₂ n)` series:
    (phaseRootS0 2 = 0 ∧ phaseRootS0 4 = 0 ∧
      (∀ {n : ℕ}, 5 ≤ n →
        let L2 : ℝ := Real.logb 2 (n : ℝ)
        let ell2 : ℝ := Real.logb 2 (Real.logb 2 (n : ℝ))
        phaseRootS0 n = 2 * (L2 - ell2 - 1) ∧
        0 < 2 * (L2 - ell2 - 1) ∧
        r_star_chi n =
          (n : ℝ) / (2 * (L2 - ell2 - 1)) -
            ((1 / (2 * Real.log 2) - 1 / 8) * ell2 + Theta_star (phaseDelta n)) *
              ((n : ℝ) / L2 ^ 3) ∧
        r_star_chi n - r_poly_chi n =
          (ell2 + 1) ^ 3 * (n : ℝ) / (L2 ^ 3 * phaseRootS0 n) ∧
        r_star_zeta n - r_poly_zeta n =
          (ell2 + 1) ^ 3 * (n : ℝ) / (L2 ^ 3 * phaseRootS0 n) ∧
        r_poly_chi n - r_poly_zeta n =
          (1 / 4 : ℝ) * ((n : ℝ) / L2 ^ 3) ∧
        (∀ G : LabeledGraph n,
          let tilde_X_chi : ℝ := L2 ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_star_chi n)
          let tilde_X_zeta : ℝ := L2 ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_star_zeta n)
          let hat_X_chi : ℝ := L2 ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_poly_chi n)
          let hat_X_zeta : ℝ := L2 ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_poly_zeta n)
          let Y_n : ℝ := L2 ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - (cochromaticNumber G : ℝ))
          hat_X_chi - tilde_X_chi = (ell2 + 1) ^ 3 / phaseRootS0 n ∧
          hat_X_zeta - tilde_X_zeta = (ell2 + 1) ^ 3 / phaseRootS0 n ∧
          Y_n - 1 / 4 = hat_X_chi - hat_X_zeta)) ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ᶠ n : ℕ in atTop,
          let ell2 : ℝ := Real.logb 2 (Real.logb 2 (n : ℝ))
          c₁ * (Real.log (Real.log (n : ℝ))) ^ 3 / Real.log (n : ℝ) ≤
            (ell2 + 1) ^ 3 / phaseRootS0 n ∧
          (ell2 + 1) ^ 3 / phaseRootS0 n ≤
            c₂ * (Real.log (Real.log (n : ℝ))) ^ 3 / Real.log (n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦
        if 5 ≤ n then (Real.logb 2 (Real.logb 2 (n : ℝ)) + 1) ^ 3 / phaseRootS0 n else 0)
        atTop (nhds 0)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := upsilon_smooth_concavity_and_jump_v17
  obtain ⟨hd2_0x0, hd2_x01, hanti_d1, hconc_star, _⟩ := upsilon_star_strictConcave_and_formulas_v17
  obtain ⟨hu0_lo, hu0_hi, hpeak, hTh_id, hTh_bds⟩ := upsilon_star_peak_osc_and_theta_star_v17
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩,
    upsilon_star_continuity_and_periodic_v17,
    ⟨hd2_0x0, hd2_x01, hanti_d1, hconc_star, hu0_lo, hu0_hi, hpeak, hTh_id, hTh_bds⟩,
    base2_series_identities_and_asymptotics_v17⟩

/-!
## 5. Pillar 3 — Sharpened `(3 / √10) < 1` Joint 2D Orlicz `ψ₂` Norm, Square-Exponential & Central `L^p` Moments, and Simultaneous Fluctuations
-/

private theorem exp_max_le_add_sub_one_v17 {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Real.exp (max A B) ≤ Real.exp A + Real.exp B - 1 := by
  rcases le_total A B with hle | hle
  · rw [max_eq_right hle]; linarith [Real.one_le_exp hA]
  · rw [max_eq_left hle]; linarith [Real.one_le_exp hB]

private theorem rpow_five_eighteenths_eval_v17 :
    (1 - 2 * (5 / 18 : ℝ)) ^ (-(1 / 2 : ℝ)) = 3 / 2 := by
  have h49 : (1 - 2 * (5 / 18 : ℝ)) = (2 / 3 : ℝ) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  rw [h49, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
    show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  norm_num

private theorem three_div_sqrt_ten_lt_one_v17 : (3 / Real.sqrt 10 : ℝ) < 1 := by
  have h10_pos : (0 : ℝ) < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_one h10_pos]
  have hsq : (3 : ℝ) ^ 2 < (Real.sqrt 10) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
  exact lt_of_pow_lt_pow_left₀ 2 h10_pos.le hsq

private theorem uncentered_joint_orliczPsi2_sharp_v17
    (c_const : ℝ)
    (X₁ X₂ : ∀ n : ℕ, LabeledGraph n → ℝ)
    (hMc : ∀ {n : ℕ}, 2 ≤ n →
      let μ₁ : ℝ := ∫ H : LabeledGraph n, X₁ n H ∂randomGraphMeasure n
      let μ₂ : ℝ := ∫ H : LabeledGraph n, X₂ n H ∂randomGraphMeasure n
      let M_c : LabeledGraph n → ℝ := fun G ↦ max |X₁ n G - μ₁| |X₂ n G - μ₂|
      let S_Mc : Set ℝ := {s : ℝ | 0 < s ∧
        (∫ G : LabeledGraph n, Real.exp ((M_c G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
      S_Mc.Nonempty ∧ BddBelow S_Mc ∧
        sInf S_Mc ≤ c_const * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) :
    let μ₁ : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X₁ n H ∂randomGraphMeasure n
    let μ₂ : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X₂ n H ∂randomGraphMeasure n
    let M_jt : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦ max |X₁ n G| |X₂ n G|
    let S_M0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
      (∫ G : LabeledGraph n, Real.exp ((M_jt n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
    ∀ {n : ℕ}, 2 ≤ n →
      (S_M0 n).Nonempty ∧ BddBelow (S_M0 n) ∧
        sInf (S_M0 n) ≤
          c_const * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
            max |μ₁ n| |μ₂ n| / Real.sqrt (Real.log 2) := by
  intro μ₁ μ₂ M_jt S_M0 n hn2
  obtain ⟨hconst, hsubadd⟩ := orliczPsi2_const_and_add_le (randomGraphMeasure n)
  obtain ⟨hSMc_ne, _, hSMc_ub⟩ := hMc hn2
  set μ_jt : ℝ := max |μ₁ n| |μ₂ n|
  obtain ⟨hSm_ne, _, hSm_eq⟩ := hconst μ_jt
  let Mc_fn : LabeledGraph n → ℝ := fun G ↦ max |X₁ n G - μ₁ n| |X₂ n G - μ₂ n|
  let C_fn : LabeledGraph n → ℝ := fun _ ↦ μ_jt
  have hSMc_eq :
      {s : ℝ | 0 < s ∧ Integrable (fun G ↦ Real.exp ((Mc_fn G) ^ 2 / s ^ 2)) (randomGraphMeasure n) ∧
        (∫ G, Real.exp ((Mc_fn G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} =
      {s : ℝ | 0 < s ∧ (∫ G, Real.exp ((Mc_fn G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} := by
    ext s; simp only [Set.mem_setOf_eq, Integrable.of_finite, true_and]
  have hSC_eq :
      {s : ℝ | 0 < s ∧ Integrable (fun G ↦ Real.exp ((C_fn G) ^ 2 / s ^ 2)) (randomGraphMeasure n) ∧
        (∫ G, Real.exp ((C_fn G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} =
      {s : ℝ | 0 < s ∧ (∫ _ : LabeledGraph n, Real.exp (μ_jt ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} := by
    ext s; simp only [Set.mem_setOf_eq, C_fn, Integrable.of_finite, true_and]
  obtain ⟨hSsum_ne, _, hSsum_le⟩ := hsubadd
    (Integrable.of_finite : Integrable Mc_fn (randomGraphMeasure n)).aestronglyMeasurable
    aestronglyMeasurable_const (by rwa [hSMc_eq]) (by rwa [hSC_eq])
  have hμ_nn : 0 ≤ μ_jt := le_trans (abs_nonneg _) (le_max_left _ _)
  rw [hSMc_eq, hSC_eq, hSm_eq, abs_of_nonneg hμ_nn] at hSsum_le
  have hsub_M0 :
      {s : ℝ | 0 < s ∧ Integrable (fun G ↦ Real.exp ((Mc_fn G + C_fn G) ^ 2 / s ^ 2))
          (randomGraphMeasure n) ∧
        (∫ G, Real.exp ((Mc_fn G + C_fn G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} ⊆ S_M0 n := by
    rintro s ⟨hs_pos, _, hle2⟩
    refine ⟨hs_pos, (integral_mono Integrable.of_finite Integrable.of_finite fun G ↦ ?_).trans hle2⟩
    dsimp only [Mc_fn, C_fn]
    have hnn : 0 ≤ M_jt n G := le_trans (abs_nonneg _) (le_max_left _ _)
    have htri1 : |X₁ n G| ≤ |X₁ n G - μ₁ n| + |μ₁ n| := by
      simpa using abs_add_le (X₁ n G - μ₁ n) (μ₁ n)
    have htri2 : |X₂ n G| ≤ |X₂ n G - μ₂ n| + |μ₂ n| := by
      simpa using abs_add_le (X₂ n G - μ₂ n) (μ₂ n)
    have hle_sum : M_jt n G ≤ Mc_fn G + μ_jt := max_le
      (htri1.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (htri2.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ hnn hle_sum 2) (sq_nonneg s))
  have hbdd_M0 : BddBelow (S_M0 n) := ⟨0, fun s hs ↦ hs.1.le⟩
  exact ⟨hSsum_ne.mono hsub_M0, hbdd_M0,
    (csInf_le_csInf hbdd_M0 hSsum_ne hsub_M0).trans (by linarith only [hSsum_le, hSMc_ub])⟩

/-- **Pillar 3 (`v17` Corollary 8.1 & Theorem 9.1(ii)–(iii), `0` hypotheses):**
proves via `e^{max(A, B)} ≤ e^A + e^B - 1` (`A, B ≥ 0`) the sharpened `(3 / √10) < 1` joint 2D
Orlicz `ψ₂` bounds (`θ = 5 / 18`), joint `2 (1 - 2θ)^{-1/2} - 1` square-exponential moments,
joint central `L^p` bounds (`1 ≤ p < ∞`), uncentered joint `ψ₂` triangle-inequality bounds for
arbitrary centering sequences, and the coupling-uniform `4 (η⁻¹ + n⁻¹) n^{-η}` / `limsup ≤ 1`
simultaneous 2D fluctuation package for `(χ(G_n), ζ(G_n))`. -/
theorem sharp_joint2D_orliczPsi2_and_simultaneous_fluctuations.{u} :
    let meanChi_raw : ℕ → ℝ := fun n ↦
      ∫ H : LabeledGraph n, (chromaticNumberNat H : ℝ) ∂randomGraphMeasure n
    let meanZeta_raw : ℕ → ℝ := fun n ↦
      ∫ H : LabeledGraph n, (cochromaticNumber H : ℝ) ∂randomGraphMeasure n
    let W_circ : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      max |(chromaticNumberNat G : ℝ) - meanChi_raw n|
          |(cochromaticNumber G : ℝ) - meanZeta_raw n|
    let M_circ : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * W_circ n G
    -- 1. Pointwise exponential inequality & strict sub-unit constant `3 / √10 < 1`:
    ((∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B → Real.exp (max A B) ≤ Real.exp A + Real.exp B - 1) ∧
      (3 / Real.sqrt 10 : ℝ) < 1) ∧
    -- 2. Non-asymptotic joint 2D tails, square-exponential moments, `(3 / √10)` Orlicz `ψ₂`, & central `L^p`:
    ((∀ {n : ℕ}, 2 ≤ n → ∀ {t : ℝ}, 0 ≤ t →
        (randomGraphMeasure n).real {G : LabeledGraph n | t ≤ W_circ n G} ≤
          4 * Real.exp (-2 * t ^ 2 / ((n - 1 : ℕ) : ℝ))) ∧
      (∀ {n : ℕ}, 2 ≤ n → ∀ {u_thr : ℝ}, 0 ≤ u_thr →
        (randomGraphMeasure n).real {G : LabeledGraph n | u_thr ≤ M_circ n G} ≤
          4 * Real.exp (-2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
      (∀ {n : ℕ}, 2 ≤ n → ∀ {θ : ℝ}, θ ∈ Set.Ico (0 : ℝ) (1 / 2) →
        (∫ G : LabeledGraph n,
            Real.exp (4 * θ * (W_circ n G) ^ 2 / ((n - 1 : ℕ) : ℝ))
            ∂randomGraphMeasure n) ≤ 2 * (1 - 2 * θ) ^ (-(1 / 2 : ℝ)) - 1 ∧
        (∫ G : LabeledGraph n,
            Real.exp (4 * θ * (n : ℝ) * (M_circ n G) ^ 2 / (Real.logb 2 (n : ℝ)) ^ 6)
            ∂randomGraphMeasure n) ≤ 2 * (1 - 2 * θ) ^ (-(1 / 2 : ℝ)) - 1) ∧
      (∀ {n : ℕ}, 2 ≤ n →
        let S_W : Set ℝ := {s : ℝ | 0 < s ∧
          (∫ G : LabeledGraph n, Real.exp ((W_circ n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
        let S_Mc : Set ℝ := {s : ℝ | 0 < s ∧
          (∫ G : LabeledGraph n, Real.exp ((M_circ n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
        (S_W.Nonempty ∧ BddBelow S_W ∧
          sInf S_W ≤ (3 / Real.sqrt 10) * Real.sqrt ((n - 1 : ℕ) : ℝ)) ∧
        (S_Mc.Nonempty ∧ BddBelow S_Mc ∧
          sInf S_Mc ≤ (3 / Real.sqrt 10) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ))) ∧
      (∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℝ}, 1 ≤ p →
        (∫ G : LabeledGraph n, (W_circ n G) ^ p ∂randomGraphMeasure n) ≤
          4 * (p * ((n - 1 : ℕ) : ℝ) / (4 * Real.exp 1)) ^ (p / 2) ∧
        (∫ G : LabeledGraph n, (M_circ n G) ^ p ∂randomGraphMeasure n) ≤
          4 * (p * (Real.logb 2 (n : ℝ)) ^ 6 / (4 * Real.exp 1 * (n : ℝ))) ^ (p / 2))) ∧
    -- 3. Arbitrary-benchmark uncentered joint `ψ₂` bound `(3 / √10) L₂³ / √n + μ_n^jt / √(log 2)`:
    (∀ (c_chi c_zeta d_shift : ℕ → ℝ) {n : ℕ}, 2 ≤ n →
      let X₁ : LabeledGraph n → ℝ := fun G ↦
        (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - c_chi n) - d_shift n
      let X₂ : LabeledGraph n → ℝ := fun G ↦
        (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - c_zeta n) - d_shift n
      let μ₁ : ℝ := ∫ H : LabeledGraph n, X₁ H ∂randomGraphMeasure n
      let μ₂ : ℝ := ∫ H : LabeledGraph n, X₂ H ∂randomGraphMeasure n
      let Z_jt : LabeledGraph n → ℝ := fun G ↦ max |X₁ G| |X₂ G|
      let S_Zjt : Set ℝ := {s : ℝ | 0 < s ∧
        (∫ G : LabeledGraph n, Real.exp ((Z_jt G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
      S_Zjt.Nonempty ∧ BddBelow S_Zjt ∧
        sInf S_Zjt ≤
          (3 / Real.sqrt 10) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
            max |μ₁| |μ₂| / Real.sqrt (Real.log 2)) ∧
    -- 4. Coupling-uniform simultaneous 2D fluctuation law (`Corollary 8.1`):
    (∀ {Ω : Type u} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
      (G : ∀ m : ℕ, Ω → LabeledGraph m),
      (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
      (∀ {n : ℕ} {η : ℝ}, 2 ≤ n → 0 < η →
        ℙ.real {ω : Ω | ∃ m ≥ n,
            Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤
              W_circ m (G m ω)} ≤
          4 * (1 / η + 1 / (n : ℝ)) * (n : ℝ) ^ (-η)) ∧
      (∀ {eps : ℝ}, 0 < eps →
        ∀ᵐ ω ∂ℙ, ∀ᶠ n : ℕ in atTop,
          W_circ n (G n ω) ≤ (1 + eps) * Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ))) ∧
      (∀ᵐ ω ∂ℙ,
        Filter.limsup (fun n : ℕ ↦
          ENNReal.ofReal (W_circ n (G n ω) /
            Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)))) atTop ≤ 1)) := by
  intro meanChi_raw meanZeta_raw W_circ M_circ
  obtain ⟨_, _, _, hcor81⟩ := sharp_linearCombination_oscillation_and_cor81.{u}
  obtain ⟨_, _, _, ht_chi, hsq_chi, _, hlp_chi, hfl_chi⟩ :=
    hcor81 (a := 1) (b := 0) (by simp)
  obtain ⟨_, _, _, ht_zeta, hsq_zeta, _, hlp_zeta, hfl_zeta⟩ :=
    hcor81 (a := 0) (b := 1) (by simp)
  -- Simplify `(1 * χ + 0 * ζ)` and `(0 * χ + 1 * ζ)`:
  have hc10 : |(1 : ℝ)| + |(0 : ℝ)| = 1 := by norm_num
  have hc01 : |(0 : ℝ)| + |(1 : ℝ)| = 1 := by norm_num
  simp only [hc10, one_pow, one_mul, zero_mul, add_zero, mul_one] at ht_chi hsq_chi hlp_chi hfl_chi
  simp only [hc01, one_pow, one_mul, zero_mul, zero_add, mul_one] at ht_zeta hsq_zeta hlp_zeta hfl_zeta
  -- 1. Tail of `W_circ` and `M_circ`:
  have htail_W : ∀ {n : ℕ}, 2 ≤ n → ∀ {t : ℝ}, 0 ≤ t →
      (randomGraphMeasure n).real {G : LabeledGraph n | t ≤ W_circ n G} ≤
        4 * Real.exp (-2 * t ^ 2 / ((n - 1 : ℕ) : ℝ)) := by
    intro n hn2 t ht
    let E1 : Set (LabeledGraph n) := {G | t ≤ |(chromaticNumberNat G : ℝ) - meanChi_raw n|}
    let E2 : Set (LabeledGraph n) := {G | t ≤ |(cochromaticNumber G : ℝ) - meanZeta_raw n|}
    have hsub : {G : LabeledGraph n | t ≤ W_circ n G} ⊆ E1 ∪ E2 := fun G hG ↦ by
      dsimp [W_circ] at hG
      rcases le_max_iff.mp hG with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2
    calc (randomGraphMeasure n).real {G : LabeledGraph n | t ≤ W_circ n G}
        ≤ (randomGraphMeasure n).real (E1 ∪ E2) := measureReal_mono hsub
      _ ≤ (randomGraphMeasure n).real E1 + (randomGraphMeasure n).real E2 :=
          measureReal_union_le E1 E2
      _ ≤ 2 * Real.exp (-2 * t ^ 2 / ((n - 1 : ℕ) : ℝ)) +
            2 * Real.exp (-2 * t ^ 2 / ((n - 1 : ℕ) : ℝ)) :=
          add_le_add (ht_chi hn2 ht) (ht_zeta hn2 ht)
      _ = 4 * Real.exp (-2 * t ^ 2 / ((n - 1 : ℕ) : ℝ)) := by ring
  have htail_M : ∀ {n : ℕ}, 2 ≤ n → ∀ {u_thr : ℝ}, 0 ≤ u_thr →
      (randomGraphMeasure n).real {G : LabeledGraph n | u_thr ≤ M_circ n G} ≤
        4 * Real.exp (-2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) := by
    intro n hn2 u_thr hu
    have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn1
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hlb_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos one_lt_two hn1
    set sc : ℝ := (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ)
    have hsc_pos : 0 < sc := div_pos (pow_pos hlb_pos 3) hn_pos
    have hset : {G : LabeledGraph n | u_thr ≤ M_circ n G} =
        {G : LabeledGraph n | u_thr / sc ≤ W_circ n G} := by
      ext G; dsimp [M_circ, sc]; exact (div_le_iff₀' hsc_pos).symm
    rw [hset]
    refine (htail_W hn2 (div_nonneg hu hsc_pos.le)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hden : 2 * (u_thr / sc) ^ 2 / (n : ℝ) ≤ 2 * (u_thr / sc) ^ 2 / ((n - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hn1_pos hn1_le
    have hid : 2 * (u_thr / sc) ^ 2 / (n : ℝ) =
        2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6 := by
      dsimp [sc]; field_simp [hn_pos.ne', hlb_pos.ne']
    rw [show -2 * (u_thr / sc) ^ 2 / ((n - 1 : ℕ) : ℝ) = -(2 * (u_thr / sc) ^ 2 / ((n - 1 : ℕ) : ℝ)) by ring,
      show -2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6 =
        -(2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) by ring]
    linarith
  -- 2. Joint square-exponential moment (`θ ∈ [0, 1/2)`):
  have hsqExp_WM : ∀ {n : ℕ}, 2 ≤ n → ∀ {θ : ℝ}, θ ∈ Set.Ico (0 : ℝ) (1 / 2) →
      (∫ G : LabeledGraph n,
          Real.exp (4 * θ * (W_circ n G) ^ 2 / ((n - 1 : ℕ) : ℝ))
          ∂randomGraphMeasure n) ≤ 2 * (1 - 2 * θ) ^ (-(1 / 2 : ℝ)) - 1 ∧
      (∫ G : LabeledGraph n,
          Real.exp (4 * θ * (n : ℝ) * (M_circ n G) ^ 2 / (Real.logb 2 (n : ℝ)) ^ 6)
          ∂randomGraphMeasure n) ≤ 2 * (1 - 2 * θ) ^ (-(1 / 2 : ℝ)) - 1 := by
    intro n hn2 θ hθ
    have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn1
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hlb_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos one_lt_two hn1
    have hW_le : (∫ G : LabeledGraph n,
        Real.exp (4 * θ * (W_circ n G) ^ 2 / ((n - 1 : ℕ) : ℝ)) ∂randomGraphMeasure n) ≤
        2 * (1 - 2 * θ) ^ (-(1 / 2 : ℝ)) - 1 := by
      let fA : LabeledGraph n → ℝ := fun G ↦
        Real.exp (4 * θ * ((chromaticNumberNat G : ℝ) - meanChi_raw n) ^ 2 / ((n - 1 : ℕ) : ℝ))
      let fB : LabeledGraph n → ℝ := fun G ↦
        Real.exp (4 * θ * ((cochromaticNumber G : ℝ) - meanZeta_raw n) ^ 2 / ((n - 1 : ℕ) : ℝ))
      have hpt : ∀ G : LabeledGraph n,
          Real.exp (4 * θ * (W_circ n G) ^ 2 / ((n - 1 : ℕ) : ℝ)) ≤ fA G + fB G - 1 := by
        intro G
        dsimp [W_circ, fA, fB]
        rcases le_total |(chromaticNumberNat G : ℝ) - meanChi_raw n|
            |(cochromaticNumber G : ℝ) - meanZeta_raw n| with hle | hle
        · rw [max_eq_right hle, sq_abs]
          have hA0 : 0 ≤ 4 * θ * ((chromaticNumberNat G : ℝ) - meanChi_raw n) ^ 2 / ((n - 1 : ℕ) : ℝ) := by
            have := hθ.1; positivity
          linarith [Real.one_le_exp hA0]
        · rw [max_eq_left hle, sq_abs]
          have hB0 : 0 ≤ 4 * θ * ((cochromaticNumber G : ℝ) - meanZeta_raw n) ^ 2 / ((n - 1 : ℕ) : ℝ) := by
            have := hθ.1; positivity
          linarith [Real.one_le_exp hB0]
      have hint := integral_mono (μ := randomGraphMeasure n) Integrable.of_finite Integrable.of_finite hpt
      have hrhs_eq : (∫ G : LabeledGraph n, (fA G + fB G - 1) ∂randomGraphMeasure n) =
          (∫ G, fA G ∂randomGraphMeasure n) + (∫ G, fB G ∂randomGraphMeasure n) - 1 := by
        rw [integral_sub (Integrable.of_finite.add Integrable.of_finite) (integrable_const 1),
          integral_add Integrable.of_finite Integrable.of_finite]
        simp [integral_const, probReal_univ]
      rw [hrhs_eq] at hint
      linarith [hsq_chi hn2 hθ, hsq_zeta hn2 hθ]
    refine ⟨hW_le, (integral_mono Integrable.of_finite Integrable.of_finite fun G ↦ ?_).trans hW_le⟩
    dsimp only [M_circ]
    apply Real.exp_le_exp.mpr
    have hid : 4 * θ * (n : ℝ) * ((Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * W_circ n G) ^ 2 /
        (Real.logb 2 (n : ℝ)) ^ 6 = 4 * θ * (W_circ n G) ^ 2 / (n : ℝ) := by
      field_simp [hn_pos.ne', hlb_pos.ne']
    rw [hid]
    have hθ_nn := hθ.1
    exact div_le_div_of_nonneg_left (by positivity) hn1_pos hn1_le
  -- 3. `(3 / √10)` Orlicz `ψ₂` at `θ = 5 / 18`:
  have hpsi2_WM : ∀ {n : ℕ}, 2 ≤ n →
      let S_W : Set ℝ := {s : ℝ | 0 < s ∧
        (∫ G : LabeledGraph n, Real.exp ((W_circ n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
      let S_Mc : Set ℝ := {s : ℝ | 0 < s ∧
        (∫ G : LabeledGraph n, Real.exp ((M_circ n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
      (S_W.Nonempty ∧ BddBelow S_W ∧
        sInf S_W ≤ (3 / Real.sqrt 10) * Real.sqrt ((n - 1 : ℕ) : ℝ)) ∧
      (S_Mc.Nonempty ∧ BddBelow S_Mc ∧
        sInf S_Mc ≤ (3 / Real.sqrt 10) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) := by
    intro n hn2 S_W S_Mc
    have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn1
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hlb_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos one_lt_two hn1
    have h10_pos : (0 : ℝ) < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
    obtain ⟨hW_518, hM_518⟩ := hsqExp_WM hn2
      (show (5 / 18 : ℝ) ∈ Set.Ico (0 : ℝ) (1 / 2) by constructor <;> norm_num)
    rw [rpow_five_eighteenths_eval_v17] at hW_518 hM_518
    set sW : ℝ := (3 / Real.sqrt 10) * Real.sqrt ((n - 1 : ℕ) : ℝ)
    set sM : ℝ := (3 / Real.sqrt 10) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)
    have hsW_pos : 0 < sW := mul_pos (div_pos (by norm_num) h10_pos) (Real.sqrt_pos.mpr hn1_pos)
    have hsM_pos : 0 < sM :=
      div_pos (mul_pos (div_pos (by norm_num) h10_pos) (pow_pos hlb_pos 3)) (Real.sqrt_pos.mpr hn_pos)
    have hsW_sq : sW ^ 2 = (9 / 10 : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      dsimp [sW]; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10), Real.sq_sqrt hn1_pos.le]; ring
    have hsM_sq : sM ^ 2 = (9 / 10 : ℝ) * (Real.logb 2 (n : ℝ)) ^ 6 / (n : ℝ) := by
      dsimp [sM]; rw [div_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10),
        Real.sq_sqrt hn_pos.le]; ring
    have hsW_mem : sW ∈ S_W := by
      refine ⟨hsW_pos, ?_⟩
      have heq : (∫ G : LabeledGraph n, Real.exp ((W_circ n G) ^ 2 / sW ^ 2) ∂randomGraphMeasure n) =
          ∫ G : LabeledGraph n, Real.exp (4 * (5 / 18 : ℝ) * (W_circ n G) ^ 2 / ((n - 1 : ℕ) : ℝ))
            ∂randomGraphMeasure n :=
        integral_congr_ae (Eventually.of_forall fun G ↦ by
          dsimp only; congr 1; rw [hsW_sq]; field_simp [hn1_pos.ne']; ring)
      rw [heq]; linarith
    have hsM_mem : sM ∈ S_Mc := by
      refine ⟨hsM_pos, ?_⟩
      have heq : (∫ G : LabeledGraph n, Real.exp ((M_circ n G) ^ 2 / sM ^ 2) ∂randomGraphMeasure n) =
          ∫ G : LabeledGraph n,
            Real.exp (4 * (5 / 18 : ℝ) * (n : ℝ) * (M_circ n G) ^ 2 / (Real.logb 2 (n : ℝ)) ^ 6)
            ∂randomGraphMeasure n :=
        integral_congr_ae (Eventually.of_forall fun G ↦ by
          dsimp only; congr 1; rw [hsM_sq]; field_simp [hn_pos.ne', hlb_pos.ne']; ring)
      rw [heq]; linarith
    have hbddW : BddBelow S_W := ⟨0, fun s hs ↦ hs.1.le⟩
    have hbddM : BddBelow S_Mc := ⟨0, fun s hs ↦ hs.1.le⟩
    exact ⟨⟨⟨sW, hsW_mem⟩, hbddW, csInf_le hbddW hsW_mem⟩,
      ⟨⟨sM, hsM_mem⟩, hbddM, csInf_le hbddM hsM_mem⟩⟩
  -- 4. Joint central `L^p` moments (`1 ≤ p`):
  have hlp_WM : ∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℝ}, 1 ≤ p →
      (∫ G : LabeledGraph n, (W_circ n G) ^ p ∂randomGraphMeasure n) ≤
        4 * (p * ((n - 1 : ℕ) : ℝ) / (4 * Real.exp 1)) ^ (p / 2) ∧
      (∫ G : LabeledGraph n, (M_circ n G) ^ p ∂randomGraphMeasure n) ≤
        4 * (p * (Real.logb 2 (n : ℝ)) ^ 6 / (4 * Real.exp 1 * (n : ℝ))) ^ (p / 2) := by
    intro n hn2 p hp
    have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn1
    have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hlb_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos one_lt_two hn1
    have hp_nn : 0 ≤ p := by linarith
    have hW_lp : (∫ G : LabeledGraph n, (W_circ n G) ^ p ∂randomGraphMeasure n) ≤
        4 * (p * ((n - 1 : ℕ) : ℝ) / (4 * Real.exp 1)) ^ (p / 2) := by
      have hpt : ∀ G : LabeledGraph n,
          (W_circ n G) ^ p ≤
            |(chromaticNumberNat G : ℝ) - meanChi_raw n| ^ p +
              |(cochromaticNumber G : ℝ) - meanZeta_raw n| ^ p := by
        intro G; dsimp [W_circ]
        rcases le_total |(chromaticNumberNat G : ℝ) - meanChi_raw n|
            |(cochromaticNumber G : ℝ) - meanZeta_raw n| with hle | hle
        · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (abs_nonneg ((chromaticNumberNat G : ℝ) - meanChi_raw n)) p]
        · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (abs_nonneg ((cochromaticNumber G : ℝ) - meanZeta_raw n)) p]
      have hint := integral_mono (μ := randomGraphMeasure n) Integrable.of_finite Integrable.of_finite hpt
      rw [integral_add Integrable.of_finite Integrable.of_finite] at hint
      have hc := hlp_chi hn2 hp
      have hz := hlp_zeta hn2 hp
      rw [show p / (4 * Real.exp 1) * ((n - 1 : ℕ) : ℝ) =
        p * ((n - 1 : ℕ) : ℝ) / (4 * Real.exp 1) by ring] at hc hz
      linarith
    refine ⟨hW_lp, ?_⟩
    set sc : ℝ := (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ)
    have hsc_pos : 0 < sc := div_pos (pow_pos hlb_pos 3) hn_pos
    have hM_eq : (∫ G : LabeledGraph n, (M_circ n G) ^ p ∂randomGraphMeasure n) =
        sc ^ p * ∫ G : LabeledGraph n, (W_circ n G) ^ p ∂randomGraphMeasure n := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun G ↦ ?_)
      dsimp only [M_circ, sc]
      exact Real.mul_rpow hsc_pos.le (le_trans (abs_nonneg _) (le_max_left _ _))
    rw [hM_eq]
    have hsc_rpow : sc ^ p = ((Real.logb 2 (n : ℝ)) ^ 6 / (n : ℝ) ^ 2) ^ (p / 2) := by
      have hsc_sq : sc = ((Real.logb 2 (n : ℝ)) ^ 6 / (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity),
          show (Real.logb 2 (n : ℝ)) ^ 6 = ((Real.logb 2 (n : ℝ)) ^ 3) ^ 2 by ring,
          Real.sqrt_sq (by positivity), Real.sqrt_sq hn_pos.le]
      rw [hsc_sq, ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * p = p / 2 by ring]
    calc sc ^ p * ∫ G : LabeledGraph n, (W_circ n G) ^ p ∂randomGraphMeasure n
        ≤ sc ^ p * (4 * (p * ((n - 1 : ℕ) : ℝ) / (4 * Real.exp 1)) ^ (p / 2)) :=
          mul_le_mul_of_nonneg_left hW_lp (by positivity)
      _ = 4 * (((Real.logb 2 (n : ℝ)) ^ 6 / (n : ℝ) ^ 2) *
            (p * ((n - 1 : ℕ) : ℝ) / (4 * Real.exp 1))) ^ (p / 2) := by
          rw [hsc_rpow, ← mul_left_comm, ← Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ 4 * (p * (Real.logb 2 (n : ℝ)) ^ 6 / (4 * Real.exp 1 * (n : ℝ))) ^ (p / 2) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) (by norm_num)
          have h1 : ((Real.logb 2 (n : ℝ)) ^ 6 / (n : ℝ) ^ 2) *
              (p * ((n - 1 : ℕ) : ℝ) / (4 * Real.exp 1)) ≤
              ((Real.logb 2 (n : ℝ)) ^ 6 / (n : ℝ) ^ 2) * (p * (n : ℝ) / (4 * Real.exp 1)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn1_le hp_nn) (by positivity))
              (by positivity)
          exact h1.trans_eq (by field_simp [hn_pos.ne'])
  refine ⟨⟨fun hA hB ↦ exp_max_le_add_sub_one_v17 hA hB, three_div_sqrt_ten_lt_one_v17⟩,
    ⟨htail_W, htail_M, hsqExp_WM, hpsi2_WM, hlp_WM⟩, ?_, ?_⟩
  · -- 3. Uncentered joint `ψ₂` for arbitrary centering sequences:
    intro c_chi c_zeta d_shift n hn2
    let X₁_all : ∀ m : ℕ, LabeledGraph m → ℝ := fun m G ↦
      (Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ) * ((chromaticNumberNat G : ℝ) - c_chi m) - d_shift m
    let X₂_all : ∀ m : ℕ, LabeledGraph m → ℝ := fun m G ↦
      (Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ) * ((cochromaticNumber G : ℝ) - c_zeta m) - d_shift m
    refine uncentered_joint_orliczPsi2_sharp_v17 (3 / Real.sqrt 10) X₁_all X₂_all (fun {m} hm2 ↦ ?_) hn2
    have hMc_eq : ∀ G : LabeledGraph m,
        max |X₁_all m G - ∫ H : LabeledGraph m, X₁_all m H ∂randomGraphMeasure m|
            |X₂_all m G - ∫ H : LabeledGraph m, X₂_all m H ∂randomGraphMeasure m| =
          M_circ m G := by
      intro G
      set sc := (Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ)
      have hsc_nn : 0 ≤ sc := by
        have hm1 : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
        exact div_nonneg (pow_nonneg (Real.logb_pos one_lt_two hm1).le 3) (by positivity)
      have hm1_eq : (∫ H : LabeledGraph m, X₁_all m H ∂randomGraphMeasure m) =
          sc * (meanChi_raw m - c_chi m) - d_shift m := by
        dsimp [X₁_all, sc, meanChi_raw]
        rw [integral_sub Integrable.of_finite (integrable_const _), integral_const_mul,
          integral_sub Integrable.of_finite (integrable_const _)]
        simp [integral_const, probReal_univ]
      have hm2_eq : (∫ H : LabeledGraph m, X₂_all m H ∂randomGraphMeasure m) =
          sc * (meanZeta_raw m - c_zeta m) - d_shift m := by
        dsimp [X₂_all, sc, meanZeta_raw]
        rw [integral_sub Integrable.of_finite (integrable_const _), integral_const_mul,
          integral_sub Integrable.of_finite (integrable_const _)]
        simp [integral_const, probReal_univ]
      rw [hm1_eq, hm2_eq]
      have ha : X₁_all m G - (sc * (meanChi_raw m - c_chi m) - d_shift m) =
          sc * ((chromaticNumberNat G : ℝ) - meanChi_raw m) := by dsimp [X₁_all, sc]; ring
      have hb : X₂_all m G - (sc * (meanZeta_raw m - c_zeta m) - d_shift m) =
          sc * ((cochromaticNumber G : ℝ) - meanZeta_raw m) := by dsimp [X₂_all, sc]; ring
      rw [ha, hb, abs_mul, abs_mul, abs_of_nonneg hsc_nn, ← mul_max_of_nonneg _ _ hsc_nn]
    simpa only [hMc_eq] using (hpsi2_WM hm2).2
  · -- 4. Coupling-uniform simultaneous 2D fluctuation law:
    intro Ω _ ℙ _ G hMarg
    obtain ⟨hfl_u_c, hae_c, _⟩ := hfl_chi ℙ G hMarg
    obtain ⟨hfl_u_z, hae_z, _⟩ := hfl_zeta ℙ G hMarg
    have hfl_u_jt : ∀ {n : ℕ} {η : ℝ}, 2 ≤ n → 0 < η →
        ℙ.real {ω : Ω | ∃ m ≥ n,
            Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤
              W_circ m (G m ω)} ≤
          4 * (1 / η + 1 / (n : ℝ)) * (n : ℝ) ^ (-η) := by
      intro n η hn2 hη
      let Ec : Set Ω := {ω | ∃ m ≥ n,
        Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤
          |(chromaticNumberNat (G m ω) : ℝ) - meanChi_raw m|}
      let Ez : Set Ω := {ω | ∃ m ≥ n,
        Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤
          |(cochromaticNumber (G m ω) : ℝ) - meanZeta_raw m|}
      have hsub : {ω : Ω | ∃ m ≥ n,
          Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤
            W_circ m (G m ω)} ⊆ Ec ∪ Ez := by
        rintro ω ⟨m, hmn, hm⟩
        dsimp [W_circ] at hm
        rcases le_max_iff.mp hm with h1 | h2
        · exact Or.inl ⟨m, hmn, h1⟩
        · exact Or.inr ⟨m, hmn, h2⟩
      calc ℙ.real _ ≤ ℙ.real (Ec ∪ Ez) := measureReal_mono hsub
        _ ≤ ℙ.real Ec + ℙ.real Ez := measureReal_union_le Ec Ez
        _ ≤ 2 * (1 / η + 1 / (n : ℝ)) * (n : ℝ) ^ (-η) +
              2 * (1 / η + 1 / (n : ℝ)) * (n : ℝ) ^ (-η) :=
            add_le_add (hfl_u_c hn2 hη) (hfl_u_z hn2 hη)
        _ = 4 * (1 / η + 1 / (n : ℝ)) * (n : ℝ) ^ (-η) := by ring
    have hae_env_jt : ∀ {eps : ℝ}, 0 < eps →
        ∀ᵐ ω ∂ℙ, ∀ᶠ n : ℕ in atTop,
          W_circ n (G n ω) ≤ (1 + eps) * Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)) := by
      intro eps heps
      filter_upwards [hae_c heps, hae_z heps] with ω hωc hωz
      filter_upwards [hωc, hωz] with n hnc hnz
      exact max_le hnc hnz
    refine ⟨hfl_u_jt, hae_env_jt, ?_⟩
    have hall : ∀ᵐ ω ∂ℙ, ∀ r_idx : ℕ, ∀ᶠ n : ℕ in atTop,
        W_circ n (G n ω) ≤
          (1 + 1 / ((r_idx + 1 : ℕ) : ℝ)) * Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)) :=
      ae_all_iff.mpr fun r_idx ↦
        hae_env_jt (div_pos one_pos (by positivity : (0 : ℝ) < ((r_idx + 1 : ℕ) : ℝ)))
    filter_upwards [hall] with ω hω
    have hle_r : ∀ r_idx : ℕ,
        Filter.limsup (fun n : ℕ ↦
          ENNReal.ofReal (W_circ n (G n ω) /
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
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have ht0 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
      rwa [ENNReal.ofReal_one] at ht0
    exact ge_of_tendsto htend (Eventually.of_forall hle_r)

/-!
## 6. Complete Unconditional `v17` Synthesis Across `(X_n^•, M_n)`, `(X̃_n^•, M̃_n)`, and `(X̂_n^•, M̂_n)`
-/

private def prefixMax_v17 (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => |f 0|
  | k + 1 => max (prefixMax_v17 f k) |f (k + 1)|

private theorem measurable_prefixMax_v17 {Ω : Type*} [MeasurableSpace Ω]
    {f : ℕ → Ω → ℝ} (hf : ∀ k, Measurable (f k)) :
    ∀ K, Measurable (fun ω ↦ prefixMax_v17 (fun k ↦ f k ω) K)
  | 0 => (hf 0).abs
  | k + 1 => (measurable_prefixMax_v17 hf k).max (hf (k + 1)).abs

private theorem prefixMax_mono_v17 (f : ℕ → ℝ) : Monotone (prefixMax_v17 f) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

private theorem abs_le_prefixMax_v17 (f : ℕ → ℝ) {j K : ℕ} (hj : j ≤ K) :
    |f j| ≤ prefixMax_v17 f K := by
  induction K with
  | zero => obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; exact le_rfl
  | succ k ih =>
    rcases Nat.of_le_succ hj with hle | rfl
    · exact (ih hle).trans (le_max_left _ _)
    · exact le_max_right _ _

private theorem prefixMax_le_of_forall_v17 (f : ℕ → ℝ) {B : ℝ} :
    ∀ K : ℕ, (∀ j ≤ K, |f j| ≤ B) → prefixMax_v17 f K ≤ B
  | 0, h => h 0 le_rfl
  | k + 1, h => max_le (prefixMax_le_of_forall_v17 f k fun j hj ↦ h j (Nat.le_succ_of_le hj))
      (h (k + 1) le_rfl)

private theorem finiteGraph_mgf_pos_v17 (n : ℕ) (f : LabeledGraph n → ℝ) :
    0 < ∫ G : LabeledGraph n, Real.exp (f G) ∂randomGraphMeasure n := by
  by_contra hnp
  have heq0 : (∫ G : LabeledGraph n, Real.exp (f G) ∂randomGraphMeasure n) = 0 :=
    le_antisymm (not_lt.mp hnp) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  rw [integral_fintype Integrable.of_finite] at heq0
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun G _ ↦
    smul_nonneg measureReal_nonneg (Real.exp_pos _).le).mp heq0
  have hsum_prob : (∑ G : LabeledGraph n, (randomGraphMeasure n).real {G}) = 1 := by
    have h1 : (∫ _ : LabeledGraph n, (1 : ℝ) ∂randomGraphMeasure n) = 1 := by
      simp [integral_const, probReal_univ]
    rw [integral_fintype Integrable.of_finite] at h1; simpa only [smul_eq_mul, mul_one] using h1
  have hsum0 : (∑ G : LabeledGraph n, (randomGraphMeasure n).real {G}) = 0 :=
    Finset.sum_eq_zero fun G hG ↦ by
      have hG0 := hall0 G hG; rw [smul_eq_mul, mul_eq_zero] at hG0
      exact hG0.resolve_right (Real.exp_pos _).ne'
  linarith only [hsum_prob, hsum0]

private theorem part_ii_sharp_all_benchmarks_v17.{u₁} (c_chi c_zeta d_shift : ℕ → ℝ) :
    let Z₁ : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - c_chi n) - d_shift n
    let Z₂ : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - c_zeta n) - d_shift n
    let μ₁ : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, Z₁ n H ∂randomGraphMeasure n
    let μ₂ : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, Z₂ n H ∂randomGraphMeasure n
    let M_c : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦ max |Z₁ n G - μ₁ n| |Z₂ n G - μ₂ n|
    -- 1. Centered 2D & 1D CGF sandwiches (`n ≥ 2`):
    (∀ {n : ℕ}, 2 ≤ n → ∀ s t : ℝ,
      0 ≤ Real.log (∫ G : LabeledGraph n,
          Real.exp (s * Z₁ n G + t * Z₂ n G) ∂randomGraphMeasure n) -
          (s * μ₁ n + t * μ₂ n) ∧
        Real.log (∫ G : LabeledGraph n,
          Real.exp (s * Z₁ n G + t * Z₂ n G) ∂randomGraphMeasure n) -
          (s * μ₁ n + t * μ₂ n) ≤
        (|s| + |t|) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ))) ∧
    -- 2. Single-coordinate & joint `M_c` tails (`n ≥ 2, u ≥ 0`):
    (∀ {n : ℕ}, 2 ≤ n → ∀ {u_thr : ℝ}, 0 ≤ u_thr →
      (randomGraphMeasure n).real {G : LabeledGraph n | u_thr ≤ |Z₁ n G - μ₁ n|} ≤
        2 * Real.exp (-2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
      (randomGraphMeasure n).real {G : LabeledGraph n | u_thr ≤ |Z₂ n G - μ₂ n|} ≤
        2 * Real.exp (-2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
      (randomGraphMeasure n).real {G : LabeledGraph n | u_thr ≤ M_c n G} ≤
        4 * Real.exp (-2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
    -- 3. Joint square-exponential moment `2 (1 - 2θ)^{-1/2} - 1` (`θ ∈ [0, 1/2)`):
    (∀ {n : ℕ}, 2 ≤ n → ∀ {θ : ℝ}, θ ∈ Set.Ico (0 : ℝ) (1 / 2) →
      (∫ G : LabeledGraph n,
          Real.exp (4 * θ * (n : ℝ) * (M_c n G) ^ 2 / (Real.logb 2 (n : ℝ)) ^ 6)
          ∂randomGraphMeasure n) ≤ 2 * (1 - 2 * θ) ^ (-(1 / 2 : ℝ)) - 1) ∧
    -- 4. Single-coordinate `√(2/3)` & sharpened `(3 / √10)` joint `M_c` Orlicz `ψ₂` (`n ≥ 2`):
    (∀ {n : ℕ}, 2 ≤ n →
      let S_chi_c : Set ℝ := {s : ℝ | 0 < s ∧
        (∫ G : LabeledGraph n, Real.exp ((Z₁ n G - μ₁ n) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
      let S_zeta_c : Set ℝ := {s : ℝ | 0 < s ∧
        (∫ G : LabeledGraph n, Real.exp ((Z₂ n G - μ₂ n) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
      let S_Mc : Set ℝ := {s : ℝ | 0 < s ∧
        (∫ G : LabeledGraph n, Real.exp ((M_c n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
      (S_chi_c.Nonempty ∧ BddBelow S_chi_c ∧
        sInf S_chi_c ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) ∧
      (S_zeta_c.Nonempty ∧ BddBelow S_zeta_c ∧
        sInf S_zeta_c ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) ∧
      (S_Mc.Nonempty ∧ BddBelow S_Mc ∧
        sInf S_Mc ≤ (3 / Real.sqrt 10) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ))) ∧
    -- 5. Single-coordinate & joint `M_c` central `L^p` moments (`n ≥ 2, 1 ≤ p`):
    (∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℝ}, 1 ≤ p →
      (∫ G : LabeledGraph n, |Z₁ n G - μ₁ n| ^ p ∂randomGraphMeasure n) ≤
        2 * (p * (Real.logb 2 (n : ℝ)) ^ 6 / (4 * Real.exp 1 * (n : ℝ))) ^ (p / 2) ∧
      (∫ G : LabeledGraph n, |Z₂ n G - μ₂ n| ^ p ∂randomGraphMeasure n) ≤
        2 * (p * (Real.logb 2 (n : ℝ)) ^ 6 / (4 * Real.exp 1 * (n : ℝ))) ^ (p / 2) ∧
      (∫ G : LabeledGraph n, (M_c n G) ^ p ∂randomGraphMeasure n) ≤
        4 * (p * (Real.logb 2 (n : ℝ)) ^ 6 / (4 * Real.exp 1 * (n : ℝ))) ^ (p / 2)) ∧
    -- 6. Coupling-uniform running-supremum `ψ₂` (`n ≥ e^{12}`):
    (∀ {Ω : Type u₁} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
      (G : ∀ m : ℕ, Ω → LabeledGraph m),
      (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
      ∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
        let SupChi : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |Z₁ m.1 (G m.1 ω) - μ₁ m.1|
        let SupZeta : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |Z₂ m.1 (G m.1 ω) - μ₂ m.1|
        let SupMc : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, M_c m.1 (G m.1 ω)
        let S_supChi : Set ℝ := {s : ℝ | 0 < s ∧
          Integrable (fun ω ↦ Real.exp ((SupChi ω) ^ 2 / s ^ 2)) ℙ ∧
          (∫ ω : Ω, Real.exp ((SupChi ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
        let S_supZeta : Set ℝ := {s : ℝ | 0 < s ∧
          Integrable (fun ω ↦ Real.exp ((SupZeta ω) ^ 2 / s ^ 2)) ℙ ∧
          (∫ ω : Ω, Real.exp ((SupZeta ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
        let S_supMc : Set ℝ := {s : ℝ | 0 < s ∧
          Integrable (fun ω ↦ Real.exp ((SupMc ω) ^ 2 / s ^ 2)) ℙ ∧
          (∫ ω : Ω, Real.exp ((SupMc ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
        (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ M_c m.1 (G m.1 ω))) ∧
          AEStronglyMeasurable SupMc ℙ ∧
          S_supChi.Nonempty ∧ BddBelow S_supChi ∧
          S_supZeta.Nonempty ∧ BddBelow S_supZeta ∧
          S_supMc.Nonempty ∧ BddBelow S_supMc ∧
          sInf S_supChi ≤ sInf S_supMc ∧
          sInf S_supZeta ≤ sInf S_supMc ∧
          sInf S_supMc ≤ 2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) := by
  intro Z₁ Z₂ μ₁ μ₂ M_c
  obtain ⟨_, ⟨hcgf_t, ⟨htail_sc, hpsi2_sc, hlp_sc⟩, _, hsup_sc⟩, _⟩ :=
    erdos625_explicitIndividualLaws_and_criticalCurvature_unconditional.{u₁, 0, 0, 0}
  obtain ⟨_, ⟨_, htail_Mc_raw, hsqExp_raw, hpsi2_Mc_raw, hlp_Mc_raw⟩, _, _⟩ :=
    sharp_joint2D_orliczPsi2_and_simultaneous_fluctuations.{0}
  -- Inline definitions matching `erdos625_explicitIndividualLaws_and_criticalCurvature_unconditional` by `rfl`:
  let r_star_chi_in : ℕ → ℝ := fun n ↦
    if 5 ≤ n then
      (n : ℝ) / phaseRootS0 n -
        (Real.log 2) ^ 2 / 4 *
          ((2 / Real.log 2 - 1 / 2) * Real.log (Real.log (n : ℝ)) +
            (3 - Real.log 2 + (1 - 2 / Real.log 2) * Real.log (Real.log 2) -
              (1 / 2 : ℝ) * Real.log (Real.pi * Real.log 2) +
              (Real.log 2 / 2) * (phaseTarget (phaseDelta n)) ^ 2 +
              if phaseDelta n ≤ criticalPhaseX0 then
                cappedDualValue Sge1 (capThresholdTheta (phaseDelta n)) (phaseTarget (phaseDelta n))
              else
                dualValue Sge1 (phaseTarget (phaseDelta n)))) *
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 3)
    else 0
  let r_star_zeta_in : ℕ → ℝ := fun n ↦
    if 5 ≤ n then r_star_chi_in n - (1 / 4 : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3) else 0
  let tilde_X_chi : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
    (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_star_chi_in n)
  let tilde_X_zeta : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
    (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_star_zeta_in n)
  let tilde_μ₁ : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, tilde_X_chi n H ∂randomGraphMeasure n
  let tilde_μ₂ : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, tilde_X_zeta n H ∂randomGraphMeasure n
  let meanChi_raw : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, (chromaticNumberNat H : ℝ) ∂randomGraphMeasure n
  let meanZeta_raw : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, (cochromaticNumber H : ℝ) ∂randomGraphMeasure n
  let M_circ : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
    (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
      max |(chromaticNumberNat G : ℝ) - meanChi_raw n| |(cochromaticNumber G : ℝ) - meanZeta_raw n|
  have hsh₁ : ∀ n G, Z₁ n G = tilde_X_chi n G +
      ((Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (r_star_chi_in n - c_chi n) - d_shift n) :=
    fun _ _ ↦ by dsimp [Z₁, tilde_X_chi]; ring
  have hsh₂ : ∀ n G, Z₂ n G = tilde_X_zeta n G +
      ((Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (r_star_zeta_in n - c_zeta n) - d_shift n) :=
    fun _ _ ↦ by dsimp [Z₂, tilde_X_zeta]; ring
  have hμ₁_sh : ∀ n, μ₁ n = tilde_μ₁ n +
      ((Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (r_star_chi_in n - c_chi n) - d_shift n) := fun n ↦ by
    have h1 : μ₁ n = ∫ H, (tilde_X_chi n H +
        ((Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (r_star_chi_in n - c_chi n) - d_shift n))
        ∂randomGraphMeasure n :=
      integral_congr_ae (Eventually.of_forall (hsh₁ n))
    rw [h1, integral_add Integrable.of_finite (integrable_const _)]
    simp [tilde_μ₁, integral_const, probReal_univ]
  have hμ₂_sh : ∀ n, μ₂ n = tilde_μ₂ n +
      ((Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (r_star_zeta_in n - c_zeta n) - d_shift n) := fun n ↦ by
    have h1 : μ₂ n = ∫ H, (tilde_X_zeta n H +
        ((Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (r_star_zeta_in n - c_zeta n) - d_shift n))
        ∂randomGraphMeasure n :=
      integral_congr_ae (Eventually.of_forall (hsh₂ n))
    rw [h1, integral_add Integrable.of_finite (integrable_const _)]
    simp [tilde_μ₂, integral_const, probReal_univ]
  have hc₁_eq : ∀ n G, Z₁ n G - μ₁ n = tilde_X_chi n G - tilde_μ₁ n := fun n G ↦ by
    rw [hsh₁ n G, hμ₁_sh n]; ring
  have hc₂_eq : ∀ n G, Z₂ n G - μ₂ n = tilde_X_zeta n G - tilde_μ₂ n := fun n G ↦ by
    rw [hsh₂ n G, hμ₂_sh n]; ring
  have hMc_circ : ∀ {n : ℕ}, 2 ≤ n → ∀ G : LabeledGraph n, M_c n G = M_circ n G := by
    intro n hn2 G
    set sc := (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ)
    have hsc_nn : 0 ≤ sc := by
      have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      exact div_nonneg (pow_nonneg (Real.logb_pos one_lt_two hn1).le 3) (by positivity)
    have hm1 : μ₁ n = sc * (meanChi_raw n - c_chi n) - d_shift n := by
      dsimp [Z₁, μ₁, sc, meanChi_raw]
      rw [integral_sub Integrable.of_finite (integrable_const _), integral_const_mul,
        integral_sub Integrable.of_finite (integrable_const _)]
      simp [integral_const, probReal_univ]
    have hm2 : μ₂ n = sc * (meanZeta_raw n - c_zeta n) - d_shift n := by
      dsimp [Z₂, μ₂, sc, meanZeta_raw]
      rw [integral_sub Integrable.of_finite (integrable_const _), integral_const_mul,
        integral_sub Integrable.of_finite (integrable_const _)]
      simp [integral_const, probReal_univ]
    dsimp [M_c, M_circ]; rw [hm1, hm2]
    have ha : Z₁ n G - (sc * (meanChi_raw n - c_chi n) - d_shift n) =
        sc * ((chromaticNumberNat G : ℝ) - meanChi_raw n) := by dsimp [Z₁, sc]; ring
    have hb : Z₂ n G - (sc * (meanZeta_raw n - c_zeta n) - d_shift n) =
        sc * ((cochromaticNumber G : ℝ) - meanZeta_raw n) := by dsimp [Z₂, sc]; ring
    rw [ha, hb, abs_mul, abs_mul, abs_of_nonneg hsc_nn, ← mul_max_of_nonneg _ _ hsc_nn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn2 s t
    set k₁ := (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (r_star_chi_in n - c_chi n) - d_shift n
    set k₂ := (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (r_star_zeta_in n - c_zeta n) - d_shift n
    have hmgf : (∫ G : LabeledGraph n, Real.exp (s * Z₁ n G + t * Z₂ n G) ∂randomGraphMeasure n) =
        Real.exp (s * k₁ + t * k₂) *
          ∫ G : LabeledGraph n, Real.exp (s * tilde_X_chi n G + t * tilde_X_zeta n G) ∂randomGraphMeasure n := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun G ↦ ?_)
      dsimp only; rw [hsh₁ n G, hsh₂ n G, ← Real.exp_add]; congr 1; ring
    have hcgf_eq :
        Real.log (∫ G : LabeledGraph n, Real.exp (s * Z₁ n G + t * Z₂ n G) ∂randomGraphMeasure n) -
          (s * μ₁ n + t * μ₂ n) =
        Real.log (∫ G : LabeledGraph n,
            Real.exp (s * tilde_X_chi n G + t * tilde_X_zeta n G) ∂randomGraphMeasure n) -
          (s * tilde_μ₁ n + t * tilde_μ₂ n) := by
      rw [hmgf, Real.log_mul (Real.exp_pos _).ne' (finiteGraph_mgf_pos_v17 n _).ne',
        Real.log_exp, hμ₁_sh n, hμ₂_sh n]; ring
    rw [hcgf_eq]; exact hcgf_t hn2 s t
  · intro n hn2 u_thr hu
    obtain ⟨hc_t, hz_t⟩ := htail_sc hn2 hu
    exact ⟨by simp_rw [hc₁_eq n]; exact hc_t,
      by simp_rw [hc₂_eq n]; exact hz_t,
      by simp_rw [hMc_circ hn2]; exact htail_Mc_raw hn2 hu⟩
  · intro n hn2 θ hθ
    simp_rw [hMc_circ hn2]; exact (hsqExp_raw hn2 hθ).2
  · intro n hn2
    obtain ⟨hp1, hp2⟩ := hpsi2_sc hn2
    exact ⟨by simp_rw [hc₁_eq n]; exact hp1,
      by simp_rw [hc₂_eq n]; exact hp2,
      by simp_rw [hMc_circ hn2]; exact (hpsi2_Mc_raw hn2).2⟩
  · intro n hn2 p hp
    obtain ⟨hl1, hl2⟩ := hlp_sc hn2 hp
    exact ⟨by simp_rw [hc₁_eq n]; exact hl1,
      by simp_rw [hc₂_eq n]; exact hl2,
      by simp_rw [hMc_circ hn2]; exact (hlp_Mc_raw hn2 hp).2⟩
  · intro Ω _ ℙ _ G hMarg n hn12
    have hraw := hsup_sc ℙ G hMarg hn12
    dsimp only [M_c]
    simp_rw [hc₁_eq, hc₂_eq]
    exact hraw

private theorem abstract_running_sup_orlicz_v17.{u₄}
    (F F_c : ∀ m : ℕ, LabeledGraph m → ℝ)
    (a_seq b_seq : ℕ → ℝ)
    (hF_nn : ∀ (m : ℕ) (H : LabeledGraph m), 0 ≤ F m H)
    (ha_nn : ∀ m : ℕ, 0 ≤ a_seq m)
    (ha_zero : Tendsto a_seq atTop (nhds 0))
    (hb_zero : Tendsto b_seq atTop (nhds 0))
    (hle_c : ∀ (m : ℕ) (H : LabeledGraph m), F m H ≤ F_c m H + a_seq m)
    (hle_tilde : ∀ (m : ℕ) (H : LabeledGraph m),
      let tilde_X_chi := (Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ) * ((chromaticNumberNat H : ℝ) - r_star_chi_v17 m)
      let tilde_X_zeta := (Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ) * ((cochromaticNumber H : ℝ) - r_star_zeta_v17 m)
      F m H ≤ max |tilde_X_chi| |tilde_X_zeta| + b_seq m)
    {Ω : Type u₄} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (G : ∀ m : ℕ, Ω → LabeledGraph m)
    (hMarg : ∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m)
    (hsup_Fc : ∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
      let SupFc : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, F_c m.1 (G m.1 ω)
      let S_supFc : Set ℝ := {s : ℝ | 0 < s ∧
        Integrable (fun ω ↦ Real.exp ((SupFc ω) ^ 2 / s ^ 2)) ℙ ∧
        (∫ ω : Ω, Real.exp ((SupFc ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
      (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ F_c m.1 (G m.1 ω))) ∧
        AEStronglyMeasurable SupFc ℙ ∧
        S_supFc.Nonempty ∧
        sInf S_supFc ≤ 2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) :
    let SupA : ℕ → ℝ := fun n ↦ ⨆ m : {m : ℕ // n ≤ m}, a_seq m.1
    let SupF : ℕ → Ω → ℝ := fun n ω ↦ ⨆ m : {m : ℕ // n ≤ m}, F m.1 (G m.1 ω)
    let S_supF : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
      Integrable (fun ω ↦ Real.exp ((SupF n ω) ^ 2 / s ^ 2)) ℙ ∧
      (∫ ω : Ω, Real.exp ((SupF n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
    (∀ {n : ℕ}, 2 ≤ n →
      BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ a_seq m.1) ∧
      (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ F m.1 (G m.1 ω))) ∧
      AEStronglyMeasurable (SupF n) ℙ) ∧
    (∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
      (S_supF n).Nonempty ∧ BddBelow (S_supF n) ∧
        sInf (S_supF n) ≤
          2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
            SupA n / Real.sqrt (Real.log 2)) ∧
    Tendsto (fun n : ℕ ↦ sInf (S_supF n)) atTop (nhds 0) ∧
    (∀ {M : ℝ}, 0 ≤ M →
      (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ Real.exp (M * (SupF n ω) ^ 2)) ℙ) ∧
        Tendsto (fun n : ℕ ↦ ∫ ω : Ω, Real.exp (M * (SupF n ω) ^ 2) ∂ℙ) atTop (nhds 1)) ∧
    (∀ {p : ℝ}, 1 ≤ p →
      (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ (SupF n ω) ^ p) ℙ) ∧
        Tendsto (fun n : ℕ ↦ ∫ ω : Ω, (SupF n ω) ^ p ∂ℙ) atTop (nhds 0)) := by
  intro SupA SupF S_supF
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, _, hsupJt_tilde, _, _, _⟩⟩ :=
    erdos625_explicitIndividualLaws_and_criticalCurvature_unconditional.{0, 0, 0, u₄}
  obtain ⟨B_a, hB_a⟩ := ha_zero.bddAbove_range
  obtain ⟨B_b, hB_b⟩ := hb_zero.bddAbove_range
  have hSupA_zero : Tendsto SupA atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro eps heps
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (ha_zero.eventually (ge_mem_nhds (half_pos heps)))
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hnn : 0 ≤ SupA n := Real.iSup_nonneg fun m ↦ ha_nn m.1
    have hle : SupA n ≤ eps / 2 := ciSup_le fun ⟨m, hmn⟩ ↦ hN₀ m (hn.trans hmn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith only [hle, heps]
  have hReg : ∀ {n : ℕ}, 2 ≤ n →
      BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ a_seq m.1) ∧
      (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ F m.1 (G m.1 ω))) ∧
      AEStronglyMeasurable (SupF n) ℙ ∧
      (∀ᵐ ω ∂ℙ, 0 ≤ SupF n ω) := by
    intro n hn2
    have hBa_n : BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ a_seq m.1) :=
      ⟨B_a, by rintro _ ⟨m, rfl⟩; exact hB_a ⟨m.1, rfl⟩⟩
    have hBdd_tilde := ((hsupJt_tilde ℙ G hMarg).1 hn2).2.1
    have hae_b : ∀ᵐ ω ∂ℙ,
        BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ F m.1 (G m.1 ω)) ∧ 0 ≤ SupF n ω := by
      filter_upwards [hBdd_tilde] with ω ⟨B₀, hB₀⟩
      have hb : BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ F m.1 (G m.1 ω)) :=
        ⟨B₀ + B_b, by
          rintro _ ⟨m, rfl⟩
          exact (hle_tilde m.1 (G m.1 ω)).trans (add_le_add (hB₀ ⟨m, rfl⟩) (hB_b ⟨m.1, rfl⟩))⟩
      exact ⟨hb, (hF_nn n (G n ω)).trans (le_ciSup hb ⟨n, le_rfl⟩)⟩
    let fk : ℕ → Ω → ℝ := fun k ω ↦ F (n + k) (G (n + k) ω)
    have hfk_aem : ∀ k : ℕ, AEMeasurable (fk k) ℙ := fun k ↦
      (measurable_of_finite (F (n + k))).comp_aemeasurable
        (aemeasurable_of_map_eq_randomGraphMeasure (hMarg (n + k) (by omega)))
    let fk' : ℕ → Ω → ℝ := fun k ↦ (hfk_aem k).mk (fk k)
    have hfk'_meas : ∀ k : ℕ, Measurable (fk' k) := fun k ↦ (hfk_aem k).measurable_mk
    have hfk'_ae : ∀ᵐ ω ∂ℙ, ∀ k : ℕ, fk' k ω = fk k ω := ae_all_iff.mpr fun k ↦ (hfk_aem k).ae_eq_mk.symm
    let mk' : ℕ → Ω → ℝ := fun K ω ↦ prefixMax_v17 (fun k ↦ fk' k ω) K
    have hmk'_meas : ∀ K : ℕ, Measurable (mk' K) := fun K ↦ measurable_prefixMax_v17 hfk'_meas K
    have hlim : ∀ᵐ ω ∂ℙ, Tendsto (fun K ↦ mk' K ω) atTop (nhds (SupF n ω)) := by
      filter_upwards [hae_b, hfk'_ae] with ω ⟨hBdd, _⟩ hEq
      have habs_k : ∀ k : ℕ, |fk' k ω| = fk k ω := fun k ↦ by
        rw [hEq k]; exact abs_of_nonneg (hF_nn (n + k) _)
      have hle_s : ∀ K : ℕ, mk' K ω ≤ SupF n ω := fun K ↦
        prefixMax_le_of_forall_v17 _ K fun j _ ↦ by
          rw [habs_k j]; exact le_ciSup hBdd (⟨n + j, Nat.le_add_right n j⟩ : {m : ℕ // n ≤ m})
      have hBddM : BddAbove (Set.range fun K : ℕ ↦ mk' K ω) := ⟨_, by rintro _ ⟨K, rfl⟩; exact hle_s K⟩
      have hsup_eq : SupF n ω = ⨆ K : ℕ, mk' K ω := by
        apply le_antisymm
        · refine ciSup_le fun ⟨m, hmn⟩ ↦ ?_
          have h1 : fk (m - n) ω ≤ mk' (m - n) ω := by
            rw [← habs_k (m - n)]; exact abs_le_prefixMax_v17 (fun k ↦ fk' k ω) le_rfl
          dsimp [fk] at h1; rw [Nat.add_sub_of_le hmn] at h1
          exact h1.trans (le_ciSup hBddM (m - n))
        · exact ciSup_le hle_s
      rw [hsup_eq]; exact tendsto_atTop_ciSup (fun a b hab ↦ prefixMax_mono_v17 _ hab) hBddM
    exact ⟨hBa_n, hae_b.mono fun _ h ↦ h.1,
      aestronglyMeasurable_of_tendsto_ae atTop (fun K ↦ (hmk'_meas K).aestronglyMeasurable) hlim,
      hae_b.mono fun _ h ↦ h.2⟩
  have hpsi2_sup : ∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
      (S_supF n).Nonempty ∧ BddBelow (S_supF n) ∧
        sInf (S_supF n) ≤
          2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
            SupA n / Real.sqrt (Real.log 2) := by
    intro n hn12
    have hn2 : 2 ≤ n := by
      have hgt : (2 : ℝ) < (n : ℝ) := lt_of_lt_of_le
        (lt_trans (lt_trans (by norm_num) Real.exp_one_gt_d9) (Real.exp_lt_exp.mpr (by norm_num))) hn12
      have hlt : 2 < n := by exact_mod_cast hgt
      omega
    obtain ⟨hBa_n, hBF_ae, hAemF, hnnF_ae⟩ := hReg hn2
    obtain ⟨hBFc_ae, hAemFc, hSFc_ne, hSFc_ub⟩ := hsup_Fc hn12
    obtain ⟨hconst, hsubadd⟩ := orliczPsi2_const_and_add_le ℙ
    obtain ⟨_, _, hSm_eq⟩ := hconst (SupA n)
    let SupFc_fn : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, F_c m.1 (G m.1 ω)
    let C_fn : Ω → ℝ := fun _ ↦ SupA n
    have hSC_eq :
        {s : ℝ | 0 < s ∧ Integrable (fun ω ↦ Real.exp ((C_fn ω) ^ 2 / s ^ 2)) ℙ ∧
          (∫ ω, Real.exp ((C_fn ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2} =
        {s : ℝ | 0 < s ∧ (∫ _ : Ω, Real.exp ((SupA n) ^ 2 / s ^ 2) ∂ℙ) ≤ 2} := by
      ext s; simp only [Set.mem_setOf_eq, C_fn, integrable_const, true_and]
    obtain ⟨hSsum_ne, _, hSsum_le⟩ := hsubadd hAemFc aestronglyMeasurable_const
      hSFc_ne (by rw [hSC_eq]; exact (hconst (SupA n)).1)
    have hSupA_nn : 0 ≤ SupA n := Real.iSup_nonneg fun m ↦ ha_nn m.1
    rw [hSC_eq, hSm_eq, abs_of_nonneg hSupA_nn] at hSsum_le
    have hdom_ae : ∀ᵐ ω ∂ℙ, SupF n ω ≤ SupFc_fn ω + C_fn ω := by
      filter_upwards [hBF_ae, hBFc_ae] with ω _ hBFc_ω
      exact ciSup_le fun m ↦
        (hle_c m.1 (G m.1 ω)).trans (add_le_add (le_ciSup hBFc_ω m) (le_ciSup hBa_n m))
    have hsub_set :
        {s : ℝ | 0 < s ∧ Integrable (fun ω ↦ Real.exp ((SupFc_fn ω + C_fn ω) ^ 2 / s ^ 2)) ℙ ∧
          (∫ ω, Real.exp ((SupFc_fn ω + C_fn ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2} ⊆ S_supF n := by
      rintro s ⟨hs_pos, hInt_sum, hle2_sum⟩
      have hexp_aem : AEStronglyMeasurable (fun ω ↦ Real.exp ((SupF n ω) ^ 2 / s ^ 2)) ℙ :=
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (x ^ 2 / s ^ 2)).comp_aestronglyMeasurable hAemF
      have hdom_exp : ∀ᵐ ω ∂ℙ,
          Real.exp ((SupF n ω) ^ 2 / s ^ 2) ≤ Real.exp ((SupFc_fn ω + C_fn ω) ^ 2 / s ^ 2) := by
        filter_upwards [hnnF_ae, hdom_ae] with ω hnn hle
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ hnn hle 2) (sq_nonneg s))
      have hInt0 : Integrable (fun ω ↦ Real.exp ((SupF n ω) ^ 2 / s ^ 2)) ℙ :=
        hInt_sum.mono' hexp_aem
          (hdom_exp.mono fun _ h ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact h)
      exact ⟨hs_pos, hInt0, (integral_mono_ae hInt0 hInt_sum hdom_exp).trans hle2_sum⟩
    have hbdd0 : BddBelow (S_supF n) := ⟨0, fun s hs ↦ hs.1.le⟩
    exact ⟨hSsum_ne.mono hsub_set, hbdd0,
      (csInf_le_csInf hbdd0 hSsum_ne hsub_set).trans (by linarith only [hSsum_le, hSFc_ub])⟩
  have hsInf_zero : Tendsto (fun n : ℕ ↦ sInf (S_supF n)) atTop (nhds 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦
        2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
      have ho : (fun x : ℝ ↦ (Real.log x) ^ ((7 / 2 : ℝ))) =o[atTop] (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) :=
        isLittleO_log_rpow_rpow_atTop (7 / 2 : ℝ) (by norm_num)
      have h0 := ((ho.comp_tendsto tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero).const_mul
        (2 / (Real.log 2) ^ 3)
      rw [mul_zero] at h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (by filter_upwards [eventually_ge_atTop 2] with n hn2
            have hL_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
            have hlb_nn : 0 ≤ Real.logb 2 (n : ℝ) := div_nonneg hL_nn hq_pos.le
            positivity)
        (by filter_upwards [eventually_ge_atTop 3] with n hn3
            have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
            dsimp only [Function.comp_apply]
            rw [Real.logb, div_pow, Real.sqrt_div hL_pos.le,
              Real.sqrt_eq_rpow (Real.log (n : ℝ)), Real.sqrt_eq_rpow (n : ℝ),
              ← Real.rpow_natCast (Real.log (n : ℝ)) 3]
            have hp : (Real.log (n : ℝ)) ^ ((3 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) =
                (Real.log (n : ℝ)) ^ (7 / 2 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
            refine le_of_eq ?_; rw [← hp]; ring)
    have ht2 : Tendsto (fun n : ℕ ↦ SupA n / Real.sqrt (Real.log 2)) atTop (nhds 0) := by
      simpa using hSupA_zero.div_const (Real.sqrt (Real.log 2))
    have hsum := ht1.add ht2; rw [add_zero] at hsum
    set N12 : ℕ := Nat.ceil (Real.exp 12)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (by filter_upwards [eventually_ge_atTop N12] with n hn
          exact le_csInf (hpsi2_sup ((Nat.le_ceil _).trans (by exact_mod_cast hn))).1 fun s hs ↦ hs.1.le)
      (by filter_upwards [eventually_ge_atTop N12] with n hn
          exact (hpsi2_sup ((Nat.le_ceil _).trans (by exact_mod_cast hn))).2.2)
  set N12 : ℕ := max 2 (Nat.ceil (Real.exp 12))
  let Z_sup : ℕ → Ω → ℝ := fun k ↦ if N12 ≤ k then SupF k else fun _ ↦ 0
  have hZ_aem : ∀ k : ℕ, AEStronglyMeasurable (Z_sup k) ℙ := fun k ↦ by
    dsimp [Z_sup]; split_ifs with hk
    · exact (hReg (le_trans (le_max_left _ _) hk)).2.2.1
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
    hsInf_zero.congr' (by filter_upwards [eventually_ge_atTop N12] with k hk; simp [Z_sup, S_supF, hk])
  refine ⟨fun hn2 ↦ ⟨(hReg hn2).1, (hReg hn2).2.1, (hReg hn2).2.2.1⟩,
    hpsi2_sup, hsInf_zero, ?_, ?_⟩
  · intro M hM
    obtain ⟨hIntZ, hLimZ⟩ :=
      tendsto_sqExpMoment_one_of_orliczPsi2_tendsto_zero (fun _ ↦ ℙ) Z_sup hZ_aem hZ_ne hZ_psi2 hM
    exact ⟨by filter_upwards [eventually_ge_atTop N12, hIntZ] with k hk hI; simpa [Z_sup, hk] using hI,
      hLimZ.congr' (by filter_upwards [eventually_ge_atTop N12] with k hk; simp [Z_sup, hk])⟩
  · intro p hp
    obtain ⟨hIntZ, hLimZ⟩ :=
      tendsto_lp_zero_of_orliczPsi2_tendsto_zero (fun _ ↦ ℙ) Z_sup hZ_aem hZ_ne hZ_psi2 hp
    refine ⟨?_, hLimZ.congr' ?_⟩
    · filter_upwards [eventually_ge_atTop N12, hIntZ] with k hk hI
      simp only [Z_sup, if_pos hk] at hI
      exact hI.congr (by filter_upwards [(hReg (le_trans (le_max_left _ _) hk)).2.2.2] with ω hnn; rw [abs_of_nonneg hnn])
    · filter_upwards [eventually_ge_atTop N12] with k hk
      simp only [Z_sup, if_pos hk]
      exact integral_congr_ae (by filter_upwards [(hReg (le_trans (le_max_left _ _) hk)).2.2.2] with ω hnn; rw [abs_of_nonneg hnn])

private theorem part_iii_compactUniform_2d_v17
    (Z₁ Z₂ : ∀ n : ℕ, LabeledGraph n → ℝ)
    (Delta_chi Delta_zeta : ℕ → ℝ)
    (hsh : ∀ (n : ℕ) (G : LabeledGraph n),
      Z₁ n G = (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_star_chi_v17 n) +
        Delta_chi n ∧
      Z₂ n G = (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_star_zeta_v17 n) +
        Delta_zeta n)
    (hDc : Tendsto Delta_chi atTop (nhds 0))
    (hDz : Tendsto Delta_zeta atTop (nhds 0))
    {T : ℝ} (hT : 0 ≤ T) :
    let K : Set (ℝ × ℝ) := Set.Icc (-T) T ×ˢ Set.Icc (-T) T
    TendstoUniformlyOn
      (fun n (st : ℝ × ℝ) ↦
        Real.log (∫ G : LabeledGraph n, Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) ∂randomGraphMeasure n))
      (fun _ ↦ 0) atTop K ∧
    TendstoUniformlyOn
      (fun n (st : ℝ × ℝ) ↦
        ∫ G : LabeledGraph n, Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) ∂randomGraphMeasure n)
      (fun _ ↦ 1) atTop K ∧
    Tendsto
      (fun n : ℕ ↦ sSup ((fun st : ℝ × ℝ ↦
        |Real.log (∫ G : LabeledGraph n,
          Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) ∂randomGraphMeasure n)|) '' K))
      atTop (nhds 0) ∧
    Tendsto
      (fun n : ℕ ↦ sSup ((fun st : ℝ × ℝ ↦
        |(∫ G : LabeledGraph n,
          Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) ∂randomGraphMeasure n) - 1|) '' K))
      atTop (nhds 0) := by
  intro K
  obtain ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcu_tilde⟩⟩ :=
    erdos625_explicitIndividualLaws_and_criticalCurvature_unconditional.{0, 0, 0, 0}
  obtain ⟨hcgf_t_u, _, _, _⟩ := hcu_tilde hT
  let tilde_X_chi : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
    (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_star_chi_v17 n)
  let tilde_X_zeta : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
    (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_star_zeta_v17 n)
  have hcgf_t_u' : TendstoUniformlyOn
      (fun n (st : ℝ × ℝ) ↦
        Real.log (∫ G : LabeledGraph n,
          Real.exp (st.1 * tilde_X_chi n G + st.2 * tilde_X_zeta n G) ∂randomGraphMeasure n))
      (fun _ ↦ 0) atTop K := hcgf_t_u
  have hcgf_eq : ∀ n (st : ℝ × ℝ),
      Real.log (∫ G : LabeledGraph n, Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) ∂randomGraphMeasure n) =
        Real.log (∫ G : LabeledGraph n,
          Real.exp (st.1 * tilde_X_chi n G + st.2 * tilde_X_zeta n G) ∂randomGraphMeasure n) +
          (st.1 * Delta_chi n + st.2 * Delta_zeta n) := fun n st ↦ by
    have hm : (∫ G : LabeledGraph n, Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) ∂randomGraphMeasure n) =
        Real.exp (st.1 * Delta_chi n + st.2 * Delta_zeta n) *
          ∫ G : LabeledGraph n,
            Real.exp (st.1 * tilde_X_chi n G + st.2 * tilde_X_zeta n G) ∂randomGraphMeasure n := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun G ↦ ?_)
      dsimp only; rw [(hsh n G).1, (hsh n G).2, ← Real.exp_add]; congr 1; ring
    rw [hm, Real.log_mul (Real.exp_pos _).ne' (finiteGraph_mgf_pos_v17 n _).ne', Real.log_exp]; ring
  have hcgf_u : TendstoUniformlyOn
      (fun n (st : ℝ × ℝ) ↦
        Real.log (∫ G : LabeledGraph n, Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) ∂randomGraphMeasure n))
      (fun _ ↦ 0) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro eps heps
    have h0 : Tendsto (fun n ↦ T * (|Delta_chi n| + |Delta_zeta n|)) atTop (nhds 0) := by
      simpa using (hDc.abs.add hDz.abs).const_mul T
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hcgf_t_u') (eps / 2) (half_pos heps),
      h0.eventually (gt_mem_nhds (half_pos heps))] with n hnt hnd st hst
    rw [Real.dist_eq, zero_sub, abs_neg, hcgf_eq n st]
    have ht1 : |Real.log (∫ G : LabeledGraph n,
        Real.exp (st.1 * tilde_X_chi n G + st.2 * tilde_X_zeta n G) ∂randomGraphMeasure n)| < eps / 2 := by
      simpa [Real.dist_eq] using hnt st hst
    have hs1 : |st.1| ≤ T := abs_le.mpr hst.1
    have hs2 : |st.2| ≤ T := abs_le.mpr hst.2
    have hle : |st.1 * Delta_chi n + st.2 * Delta_zeta n| ≤ T * (|Delta_chi n| + |Delta_zeta n|) := by
      calc |st.1 * Delta_chi n + st.2 * Delta_zeta n|
          ≤ |st.1| * |Delta_chi n| + |st.2| * |Delta_zeta n| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ T * |Delta_chi n| + T * |Delta_zeta n| :=
            add_le_add (mul_le_mul_of_nonneg_right hs1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hs2 (abs_nonneg _))
        _ = T * (|Delta_chi n| + |Delta_zeta n|) := by ring
    exact (abs_add_le _ _).trans_lt (by linarith only [ht1, hle, hnd])
  have hmgf_u : TendstoUniformlyOn
      (fun n (st : ℝ × ℝ) ↦
        ∫ G : LabeledGraph n, Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) ∂randomGraphMeasure n)
      (fun _ ↦ 1) atTop K := by
    have hexp_uc : UniformContinuousOn Real.exp (Set.Icc (-1 : ℝ) 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_exp.continuousOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro eps heps
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hexp_uc eps heps
    set r := min (1 / 2 : ℝ) δ
    have hr_pos : 0 < r := lt_min (by norm_num) hδ_pos
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hcgf_u) r hr_pos] with n hn st hst
    have hd_r : |Real.log (∫ G : LabeledGraph n,
        Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) ∂randomGraphMeasure n)| < r := by
      simpa [Real.dist_eq] using hn st hst
    have hmem : Real.log (∫ G : LabeledGraph n,
        Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) ∂randomGraphMeasure n) ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.mp (hd_r.le.trans ((min_le_left _ _).trans (by norm_num)))
    have hexp_d := hδ 0 ⟨by norm_num, by norm_num⟩ _ hmem
      (by simpa [Real.dist_eq] using hd_r.trans_le (min_le_right _ _))
    rwa [Real.exp_zero, Real.exp_log (finiteGraph_mgf_pos_v17 n _)] at hexp_d
  have hsSup_of_unif : ∀ (F_seq : ℕ → ℝ × ℝ → ℝ),
      (∀ n, ContinuousOn (F_seq n) K) →
      TendstoUniformlyOn F_seq (fun _ ↦ 0) atTop K →
      Tendsto (fun n ↦ sSup ((fun st ↦ |F_seq n st|) '' K)) atTop (nhds 0) := by
    intro F_seq hcont hunif
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hK_ne : K.Nonempty := ⟨(0, 0), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [Metric.tendsto_nhds]
    intro eps heps
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) (eps / 2) (half_pos heps)] with n hn
    have hbdd : BddAbove ((fun st ↦ |F_seq n st|) '' K) :=
      (hK_comp.image_of_continuousOn (continuous_abs.comp_continuousOn (hcont n))).bddAbove
    have hnn : 0 ≤ sSup ((fun st ↦ |F_seq n st|) '' K) :=
      (abs_nonneg (F_seq n (0, 0))).trans
        (le_csSup hbdd ⟨(0, 0), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩)
    have hle : sSup ((fun st ↦ |F_seq n st|) '' K) ≤ eps / 2 := by
      refine csSup_le (hK_ne.image _) ?_
      rintro _ ⟨st, hst, rfl⟩
      have hd := hn st hst; rw [Real.dist_eq, zero_sub, abs_neg] at hd; exact hd.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith only [hle, heps]
  have hcont_mgf : ∀ n, Continuous (fun st : ℝ × ℝ ↦
      ∫ G : LabeledGraph n, Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) ∂randomGraphMeasure n) := by
    intro n
    have heq : (fun st : ℝ × ℝ ↦
        ∫ G : LabeledGraph n, Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) ∂randomGraphMeasure n) =
        fun st ↦ ∑ G : LabeledGraph n,
          (randomGraphMeasure n).real {G} * Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) := by
      ext st; rw [integral_fintype Integrable.of_finite]; simp only [smul_eq_mul]
    rw [heq]; fun_prop
  have hcont_cgf : ∀ n, ContinuousOn (fun st : ℝ × ℝ ↦
      Real.log (∫ G : LabeledGraph n, Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) ∂randomGraphMeasure n)) K :=
    fun n ↦ ((hcont_mgf n).log fun st ↦ (finiteGraph_mgf_pos_v17 n _).ne').continuousOn
  have hmgf_sub_u : TendstoUniformlyOn
      (fun n (st : ℝ × ℝ) ↦
        (∫ G : LabeledGraph n, Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) ∂randomGraphMeasure n) - 1)
      (fun _ ↦ 0) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro eps heps
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hmgf_u) eps heps] with n hn st hst
    simpa [Real.dist_eq] using hn st hst
  exact ⟨hcgf_u, hmgf_u,
    hsSup_of_unif _ hcont_cgf hcgf_u,
    hsSup_of_unif _ (fun n ↦ ((hcont_mgf n).sub continuous_const).continuousOn) hmgf_sub_u⟩

private theorem part_iii_tails_ae_and_psi2_v17.{u₂, u₃}
    (c_chi c_zeta d_shift Delta_chi Delta_zeta : ℕ → ℝ)
    (hsh : ∀ (n : ℕ) (G : LabeledGraph n),
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - c_chi n) - d_shift n =
        (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_star_chi_v17 n) +
          Delta_chi n ∧
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - c_zeta n) - d_shift n =
        (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_star_zeta_v17 n) +
          Delta_zeta n)
    (hDc : Tendsto Delta_chi atTop (nhds 0))
    (hDz : Tendsto Delta_zeta atTop (nhds 0)) :
    let Z₁ : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - c_chi n) - d_shift n
    let Z₂ : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - c_zeta n) - d_shift n
    let μ₁ : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, Z₁ n H ∂randomGraphMeasure n
    let μ₂ : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, Z₂ n H ∂randomGraphMeasure n
    let Z_jt : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦ max |Z₁ n G| |Z₂ n G|
    let S_Z1 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
      (∫ G : LabeledGraph n, Real.exp ((Z₁ n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
    let S_Z2 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
      (∫ G : LabeledGraph n, Real.exp ((Z₂ n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
    let S_Zjt : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
      (∫ G : LabeledGraph n, Real.exp ((Z_jt n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
    ((∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
        ∀ᶠ n : ℕ in atTop,
          (randomGraphMeasure n).real {G : LabeledGraph n | eps < |Z₁ n G|} ≤
            2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
          (randomGraphMeasure n).real {G : LabeledGraph n | eps < |Z₂ n G|} ≤
            2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
          (randomGraphMeasure n).real {G : LabeledGraph n | eps < Z_jt n G} ≤
            4 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
      (∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
        ∃ N : ℕ,
          ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
            (G : ∀ m : ℕ, Ω → LabeledGraph m),
            (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
            ∀ n ≥ N,
              ℙ.real {ω : Ω | ∃ m ≥ n, eps < |Z₁ m (G m ω)|} ≤
                2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
              ℙ.real {ω : Ω | ∃ m ≥ n, eps < |Z₂ m (G m ω)|} ≤
                2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
              ℙ.real {ω : Ω | ∃ m ≥ n, eps < Z_jt m (G m ω)} ≤
                4 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6))) ∧
    ((∀ {Ω : Type u₃} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
        (G : ∀ m : ℕ, Ω → LabeledGraph m),
        (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
        ∀ᵐ ω ∂ℙ,
          Tendsto (fun n : ℕ ↦ Z₁ n (G n ω)) atTop (nhds 0) ∧
          Tendsto (fun n : ℕ ↦ Z₂ n (G n ω)) atTop (nhds 0) ∧
          Tendsto (fun n : ℕ ↦ Z_jt n (G n ω)) atTop (nhds 0)) ∧
      Tendsto μ₁ atTop (nhds 0) ∧
      Tendsto μ₂ atTop (nhds 0)) ∧
    ((∀ {n : ℕ}, 2 ≤ n →
        (S_Z1 n).Nonempty ∧ BddBelow (S_Z1 n) ∧
          sInf (S_Z1 n) ≤
            Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
              |μ₁ n| / Real.sqrt (Real.log 2)) ∧
      (∀ {n : ℕ}, 2 ≤ n →
        (S_Z2 n).Nonempty ∧ BddBelow (S_Z2 n) ∧
          sInf (S_Z2 n) ≤
            Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
              |μ₂ n| / Real.sqrt (Real.log 2)) ∧
      (∀ {n : ℕ}, 2 ≤ n →
        (S_Zjt n).Nonempty ∧ BddBelow (S_Zjt n) ∧
          sInf (S_Zjt n) ≤
            (3 / Real.sqrt 10) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
              max |μ₁ n| |μ₂ n| / Real.sqrt (Real.log 2)) ∧
      Tendsto (fun n : ℕ ↦ sInf (S_Z1 n)) atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ sInf (S_Z2 n)) atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ sInf (S_Zjt n)) atTop (nhds 0) ∧
      (∀ {M : ℝ}, 0 ≤ M →
        Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, Real.exp (M * (Z₁ n G) ^ 2) ∂randomGraphMeasure n)
          atTop (nhds 1) ∧
        Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, Real.exp (M * (Z₂ n G) ^ 2) ∂randomGraphMeasure n)
          atTop (nhds 1) ∧
        Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, Real.exp (M * (Z_jt n G) ^ 2) ∂randomGraphMeasure n)
          atTop (nhds 1)) ∧
      (∀ {p : ℝ}, 1 ≤ p →
        Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, |Z₁ n G| ^ p ∂randomGraphMeasure n) atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, |Z₂ n G| ^ p ∂randomGraphMeasure n) atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, (Z_jt n G) ^ p ∂randomGraphMeasure n) atTop (nhds 0))) := by
  intro Z₁ Z₂ μ₁ μ₂ Z_jt S_Z1 S_Z2 S_Zjt
  obtain ⟨_, _, ⟨⟨ht_t1, hu_t1, _, _, _, _, _⟩, ⟨ht_t2, hu_t2, _, _, _, _, _⟩,
    ht_tjt, hu_tjt, hae_t, hμ_t1, hμ_t2, _, _, _, _, _, _, _⟩⟩ :=
    erdos625_explicitIndividualLaws_and_criticalCurvature_unconditional.{0, u₂, u₃, 0}
  obtain ⟨_, _, hpsi2_Zjt_sharp, _⟩ := sharp_joint2D_orliczPsi2_and_simultaneous_fluctuations.{0}
  obtain ⟨_, _, _, _, _, _, hp2_sc1, _, _⟩ :=
    (cor81_oscillationOne_subgaussian_and_fluctuations.{0} c_chi d_shift).1
  obtain ⟨_, _, _, _, _, _, hp2_sc2, _, _⟩ :=
    (cor81_oscillationOne_subgaussian_and_fluctuations.{0} c_zeta d_shift).2
  let tilde_X_chi : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
    (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_star_chi_v17 n)
  let tilde_X_zeta : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
    (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_star_zeta_v17 n)
  let tilde_M_jt : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦ max |tilde_X_chi n G| |tilde_X_zeta n G|
  change ∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
    ∀ᶠ n : ℕ in atTop,
      (randomGraphMeasure n).real {G : LabeledGraph n | eps < |tilde_X_chi n G|} ≤
        2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) at ht_t1
  change ∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
    ∀ᶠ n : ℕ in atTop,
      (randomGraphMeasure n).real {G : LabeledGraph n | eps < |tilde_X_zeta n G|} ≤
        2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) at ht_t2
  change ∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
    ∀ᶠ n : ℕ in atTop,
      (randomGraphMeasure n).real {G : LabeledGraph n | eps < tilde_M_jt n G} ≤
        4 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) at ht_tjt
  change ∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
    ∃ N : ℕ,
      ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
        (G : ∀ m : ℕ, Ω → LabeledGraph m),
        (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
        ∀ n ≥ N,
          ℙ.real {ω : Ω | ∃ m ≥ n, eps < |tilde_X_chi m (G m ω)|} ≤
            2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) at hu_t1
  change ∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
    ∃ N : ℕ,
      ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
        (G : ∀ m : ℕ, Ω → LabeledGraph m),
        (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
        ∀ n ≥ N,
          ℙ.real {ω : Ω | ∃ m ≥ n, eps < |tilde_X_zeta m (G m ω)|} ≤
            2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) at hu_t2
  change ∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
    ∃ N : ℕ,
      ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
        (G : ∀ m : ℕ, Ω → LabeledGraph m),
        (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
        ∀ n ≥ N,
          ℙ.real {ω : Ω | ∃ m ≥ n, eps < tilde_M_jt m (G m ω)} ≤
            4 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) at hu_tjt
  change Tendsto (fun n : ℕ ↦ ∫ H : LabeledGraph n, tilde_X_chi n H ∂randomGraphMeasure n)
    atTop (nhds 0) at hμ_t1
  change Tendsto (fun n : ℕ ↦ ∫ H : LabeledGraph n, tilde_X_zeta n H ∂randomGraphMeasure n)
    atTop (nhds 0) at hμ_t2
  let delta_bm : ℕ → ℝ := fun n ↦ max |Delta_chi n| |Delta_zeta n|
  have hdbm_zero : Tendsto delta_bm atTop (nhds 0) := by simpa [delta_bm] using hDc.abs.max hDz.abs
  have hle1 : ∀ (n : ℕ) (G : LabeledGraph n), |Z₁ n G| ≤ |tilde_X_chi n G| + |Delta_chi n| :=
    fun n G ↦ by dsimp only [Z₁, tilde_X_chi]; rw [(hsh n G).1]; exact abs_add_le _ _
  have hle2 : ∀ (n : ℕ) (G : LabeledGraph n), |Z₂ n G| ≤ |tilde_X_zeta n G| + |Delta_zeta n| :=
    fun n G ↦ by dsimp only [Z₂, tilde_X_zeta]; rw [(hsh n G).2]; exact abs_add_le _ _
  have hle_jt : ∀ (n : ℕ) (G : LabeledGraph n), Z_jt n G ≤ tilde_M_jt n G + delta_bm n := fun n G ↦
    max_le ((hle1 n G).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((hle2 n G).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  have htails : (∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ᶠ n : ℕ in atTop,
        (randomGraphMeasure n).real {G : LabeledGraph n | eps < |Z₁ n G|} ≤
          2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
        (randomGraphMeasure n).real {G : LabeledGraph n | eps < |Z₂ n G|} ≤
          2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
        (randomGraphMeasure n).real {G : LabeledGraph n | eps < Z_jt n G} ≤
          4 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
    (∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ N : ℕ,
        ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
          (G : ∀ m : ℕ, Ω → LabeledGraph m),
          (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
          ∀ n ≥ N,
            ℙ.real {ω : Ω | ∃ m ≥ n, eps < |Z₁ m (G m ω)|} ≤
              2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
            ℙ.real {ω : Ω | ∃ m ≥ n, eps < |Z₂ m (G m ω)|} ≤
              2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
            ℙ.real {ω : Ω | ∃ m ≥ n, eps < Z_jt m (G m ω)} ≤
              4 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) := by
    constructor
    · intro eps ϑ heps hϑ
      set ϑ' := (1 + ϑ) / 2
      have hϑ' : ϑ' ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by dsimp [ϑ']; linarith only [hϑ.1], by dsimp [ϑ']; linarith only [hϑ.2]⟩
      set eps' := (ϑ / ϑ') * eps
      have heps' : 0 < eps' := mul_pos (div_pos hϑ.1 hϑ'.1) heps
      have hgap : 0 < eps - eps' := by
        have hlt : ϑ / ϑ' < 1 := (div_lt_one hϑ'.1).mpr (by dsimp [ϑ']; linarith only [hϑ.2])
        dsimp [eps']; linarith [mul_lt_mul_of_pos_right hlt heps]
      have hexp_eq : ∀ n : ℕ, -2 * ϑ' ^ 2 * eps' ^ 2 * (n : ℝ) = -2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) :=
        fun n ↦ by dsimp [eps']; field_simp [hϑ'.1.ne']
      filter_upwards [ht_t1 heps' hϑ', ht_t2 heps' hϑ', ht_tjt heps' hϑ',
        hdbm_zero.eventually (ge_mem_nhds hgap)] with n h1 h2 hjt hd
      have hd1 : |Delta_chi n| ≤ eps - eps' := (le_max_left _ _).trans hd
      have hd2 : |Delta_zeta n| ≤ eps - eps' := (le_max_right _ _).trans hd
      refine ⟨?_, ?_, ?_⟩
      · rw [← hexp_eq n]; exact (measureReal_mono fun G hG ↦ by
          rw [Set.mem_setOf_eq] at hG ⊢; have hb := hle1 n G; linarith only [hG, hd1, hb]).trans h1
      · rw [← hexp_eq n]; exact (measureReal_mono fun G hG ↦ by
          rw [Set.mem_setOf_eq] at hG ⊢; have hb := hle2 n G; linarith only [hG, hd2, hb]).trans h2
      · rw [← hexp_eq n]; exact (measureReal_mono fun G hG ↦ by
          rw [Set.mem_setOf_eq] at hG ⊢; have hb := hle_jt n G; linarith only [hG, hd, hb]).trans hjt
    · intro eps ϑ heps hϑ
      set ϑ' := (1 + ϑ) / 2
      have hϑ' : ϑ' ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by dsimp [ϑ']; linarith only [hϑ.1], by dsimp [ϑ']; linarith only [hϑ.2]⟩
      set eps' := (ϑ / ϑ') * eps
      have heps' : 0 < eps' := mul_pos (div_pos hϑ.1 hϑ'.1) heps
      have hgap : 0 < eps - eps' := by
        have hlt : ϑ / ϑ' < 1 := (div_lt_one hϑ'.1).mpr (by dsimp [ϑ']; linarith only [hϑ.2])
        dsimp [eps']; linarith [mul_lt_mul_of_pos_right hlt heps]
      have hexp_eq : ∀ n : ℕ, -2 * ϑ' ^ 2 * eps' ^ 2 * (n : ℝ) = -2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) :=
        fun n ↦ by dsimp [eps']; field_simp [hϑ'.1.ne']
      obtain ⟨N₁, hN₁⟩ := hu_t1 heps' hϑ'
      obtain ⟨N₂, hN₂⟩ := hu_t2 heps' hϑ'
      obtain ⟨N₃, hN₃⟩ := hu_tjt heps' hϑ'
      obtain ⟨N₄, hN₄⟩ := Filter.eventually_atTop.mp (hdbm_zero.eventually (ge_mem_nhds hgap))
      refine ⟨max (max N₁ N₂) (max N₃ N₄), ?_⟩
      intro Ω _ ℙ _ G hMarg n hn
      have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
      have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have hn4 : N₄ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      refine ⟨?_, ?_, ?_⟩
      · rw [← hexp_eq n]; refine (measureReal_mono ?_).trans (hN₁ ℙ G hMarg n hn1)
        rintro ω ⟨m, hmn, hm⟩
        have hd := (le_max_left _ _).trans (hN₄ m (hn4.trans hmn))
        have hb := hle1 m (G m ω)
        exact ⟨m, hmn, by linarith only [hm, hd, hb]⟩
      · rw [← hexp_eq n]; refine (measureReal_mono ?_).trans (hN₂ ℙ G hMarg n hn2)
        rintro ω ⟨m, hmn, hm⟩
        have hd := (le_max_right _ _).trans (hN₄ m (hn4.trans hmn))
        have hb := hle2 m (G m ω)
        exact ⟨m, hmn, by linarith only [hm, hd, hb]⟩
      · rw [← hexp_eq n]; refine (measureReal_mono ?_).trans (hN₃ ℙ G hMarg n hn3)
        rintro ω ⟨m, hmn, hm⟩
        have hd := hN₄ m (hn4.trans hmn)
        have hb := hle_jt m (G m ω)
        exact ⟨m, hmn, by linarith only [hm, hd, hb]⟩
  have hμ₁_zero : Tendsto μ₁ atTop (nhds 0) := by
    have hs := hμ_t1.add hDc; rw [add_zero] at hs
    refine hs.congr fun n ↦ ?_
    have h1 : μ₁ n = ∫ H, (tilde_X_chi n H + Delta_chi n) ∂randomGraphMeasure n :=
      integral_congr_ae (Eventually.of_forall fun H ↦ (hsh n H).1)
    rw [h1, integral_add Integrable.of_finite (integrable_const _), integral_const, probReal_univ, one_smul]
  have hμ₂_zero : Tendsto μ₂ atTop (nhds 0) := by
    have hs := hμ_t2.add hDz; rw [add_zero] at hs
    refine hs.congr fun n ↦ ?_
    have h1 : μ₂ n = ∫ H, (tilde_X_zeta n H + Delta_zeta n) ∂randomGraphMeasure n :=
      integral_congr_ae (Eventually.of_forall fun H ↦ (hsh n H).2)
    rw [h1, integral_add Integrable.of_finite (integrable_const _), integral_const, probReal_univ, one_smul]
  have hae : ∀ {Ω : Type u₃} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
      (G : ∀ m : ℕ, Ω → LabeledGraph m),
      (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
      ∀ᵐ ω ∂ℙ,
        Tendsto (fun n : ℕ ↦ Z₁ n (G n ω)) atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ Z₂ n (G n ω)) atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ Z_jt n (G n ω)) atTop (nhds 0) := by
    intro Ω _ ℙ _ G hMarg
    filter_upwards [hae_t ℙ G hMarg] with ω ⟨hc0, hz0, _⟩
    have h1 : Tendsto (fun n ↦ Z₁ n (G n ω)) atTop (nhds 0) := by
      have hs := hc0.add hDc; rw [add_zero] at hs
      exact hs.congr fun n ↦ ((hsh n (G n ω)).1).symm
    have h2 : Tendsto (fun n ↦ Z₂ n (G n ω)) atTop (nhds 0) := by
      have hs := hz0.add hDz; rw [add_zero] at hs
      exact hs.congr fun n ↦ ((hsh n (G n ω)).2).symm
    exact ⟨h1, h2, by simpa [Z_jt] using h1.abs.max h2.abs⟩
  have hpsi2_1 : ∀ {n : ℕ}, 2 ≤ n →
      (S_Z1 n).Nonempty ∧ BddBelow (S_Z1 n) ∧
        sInf (S_Z1 n) ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
          |μ₁ n| / Real.sqrt (Real.log 2) := by
    intro n hn2
    have hraw := uncentered_joint_orliczPsi2_sharp_v17 (Real.sqrt (2 / 3)) Z₁ Z₁
      (fun {m} hm2 ↦ by
        dsimp only
        simp only [max_self, sq_abs]
        exact (hp2_sc1 hm2).2) hn2
    dsimp only at hraw
    simp only [max_self, sq_abs] at hraw
    exact hraw
  have hpsi2_2 : ∀ {n : ℕ}, 2 ≤ n →
      (S_Z2 n).Nonempty ∧ BddBelow (S_Z2 n) ∧
        sInf (S_Z2 n) ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
          |μ₂ n| / Real.sqrt (Real.log 2) := by
    intro n hn2
    have hraw := uncentered_joint_orliczPsi2_sharp_v17 (Real.sqrt (2 / 3)) Z₂ Z₂
      (fun {m} hm2 ↦ by
        dsimp only
        simp only [max_self, sq_abs]
        exact (hp2_sc2 hm2).2) hn2
    dsimp only at hraw
    simp only [max_self, sq_abs] at hraw
    exact hraw
  have hpsi2_jt : ∀ {n : ℕ}, 2 ≤ n →
      (S_Zjt n).Nonempty ∧ BddBelow (S_Zjt n) ∧
        sInf (S_Zjt n) ≤ (3 / Real.sqrt 10) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
          max |μ₁ n| |μ₂ n| / Real.sqrt (Real.log 2) :=
    fun {n} hn2 ↦ hpsi2_Zjt_sharp c_chi c_zeta d_shift hn2
  have hrate_L2 : ∀ c : ℝ, Tendsto (fun n : ℕ ↦
      c * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
    intro c
    have ho : (fun x : ℝ ↦ (Real.log x) ^ ((3 : ℕ) : ℝ)) =o[atTop] (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) :=
      isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ) (by norm_num)
    have h0 := ((ho.comp_tendsto tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero).const_mul
      (c / (Real.log 2) ^ 3)
    rw [mul_zero] at h0
    refine h0.congr fun n ↦ ?_
    change (c / (Real.log 2) ^ 3) *
        ((Real.log (n : ℝ)) ^ ((3 : ℕ) : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) = _
    rw [Real.rpow_natCast, Real.logb, div_pow, ← Real.sqrt_eq_rpow]; ring
  have hsInf1_zero : Tendsto (fun n ↦ sInf (S_Z1 n)) atTop (nhds 0) := by
    have hs := (hrate_L2 (Real.sqrt (2 / 3))).add (hμ₁_zero.abs.div_const (Real.sqrt (Real.log 2)))
    rw [abs_zero, zero_div, add_zero] at hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (by filter_upwards [eventually_ge_atTop 2] with n hn2; exact le_csInf (hpsi2_1 hn2).1 fun s hs ↦ hs.1.le)
      (by filter_upwards [eventually_ge_atTop 2] with n hn2; exact (hpsi2_1 hn2).2.2)
  have hsInf2_zero : Tendsto (fun n ↦ sInf (S_Z2 n)) atTop (nhds 0) := by
    have hs := (hrate_L2 (Real.sqrt (2 / 3))).add (hμ₂_zero.abs.div_const (Real.sqrt (Real.log 2)))
    rw [abs_zero, zero_div, add_zero] at hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (by filter_upwards [eventually_ge_atTop 2] with n hn2; exact le_csInf (hpsi2_2 hn2).1 fun s hs ↦ hs.1.le)
      (by filter_upwards [eventually_ge_atTop 2] with n hn2; exact (hpsi2_2 hn2).2.2)
  have hsInfjt_zero : Tendsto (fun n ↦ sInf (S_Zjt n)) atTop (nhds 0) := by
    have hs := (hrate_L2 (3 / Real.sqrt 10)).add
      ((hμ₁_zero.abs.max hμ₂_zero.abs).div_const (Real.sqrt (Real.log 2)))
    rw [abs_zero, max_self, zero_div, add_zero] at hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (by filter_upwards [eventually_ge_atTop 2] with n hn2; exact le_csInf (hpsi2_jt hn2).1 fun s hs ↦ hs.1.le)
      (by filter_upwards [eventually_ge_atTop 2] with n hn2; exact (hpsi2_jt hn2).2.2)
  have hmom_of_psi2 : ∀ (W : ∀ n : ℕ, LabeledGraph n → ℝ)
      (S_W : ℕ → Set ℝ)
      (hSW_eq : ∀ n, {s : ℝ | 0 < s ∧ Integrable (fun G ↦ Real.exp ((W n G) ^ 2 / s ^ 2)) (randomGraphMeasure n) ∧
        (∫ G, Real.exp ((W n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} = S_W n)
      (hne : ∀ {n : ℕ}, 2 ≤ n → (S_W n).Nonempty)
      (hzero : Tendsto (fun n ↦ sInf (S_W n)) atTop (nhds 0)),
      (∀ {M : ℝ}, 0 ≤ M →
        Tendsto (fun n ↦ ∫ G : LabeledGraph n, Real.exp (M * (W n G) ^ 2) ∂randomGraphMeasure n) atTop (nhds 1)) ∧
      (∀ {p : ℝ}, 1 ≤ p →
        Tendsto (fun n ↦ ∫ G : LabeledGraph n, |W n G| ^ p ∂randomGraphMeasure n) atTop (nhds 0)) := by
    intro W S_W hSW_eq hne hzero
    exact ⟨fun hM ↦ (tendsto_sqExpMoment_one_of_orliczPsi2_tendsto_zero
        (Ω := fun n ↦ LabeledGraph n) (ℙ := fun n ↦ randomGraphMeasure n) (Z := W)
        (fun n ↦ (Integrable.of_finite : Integrable (W n) (randomGraphMeasure n)).aestronglyMeasurable)
        (by filter_upwards [eventually_ge_atTop 2] with n hn2; rw [hSW_eq n]; exact hne hn2)
        (by simpa only [hSW_eq] using hzero) hM).2,
      fun hp ↦ (tendsto_lp_zero_of_orliczPsi2_tendsto_zero
        (Ω := fun n ↦ LabeledGraph n) (ℙ := fun n ↦ randomGraphMeasure n) (Z := W)
        (fun n ↦ (Integrable.of_finite : Integrable (W n) (randomGraphMeasure n)).aestronglyMeasurable)
        (by filter_upwards [eventually_ge_atTop 2] with n hn2; rw [hSW_eq n]; exact hne hn2)
        (by simpa only [hSW_eq] using hzero) hp).2⟩
  obtain ⟨hsq1, hlp1⟩ := hmom_of_psi2 Z₁ S_Z1
    (fun n ↦ by ext s; simp [S_Z1, Integrable.of_finite]) (fun hn2 ↦ (hpsi2_1 hn2).1) hsInf1_zero
  obtain ⟨hsq2, hlp2⟩ := hmom_of_psi2 Z₂ S_Z2
    (fun n ↦ by ext s; simp [S_Z2, Integrable.of_finite]) (fun hn2 ↦ (hpsi2_2 hn2).1) hsInf2_zero
  obtain ⟨hsqjt, hlpjt_abs⟩ := hmom_of_psi2 Z_jt S_Zjt
    (fun n ↦ by ext s; simp [S_Zjt, Integrable.of_finite]) (fun hn2 ↦ (hpsi2_jt hn2).1) hsInfjt_zero
  have hlpjt : ∀ {p : ℝ}, 1 ≤ p →
      Tendsto (fun n ↦ ∫ G : LabeledGraph n, (Z_jt n G) ^ p ∂randomGraphMeasure n) atTop (nhds 0) :=
    fun hp ↦ (hlpjt_abs hp).congr fun n ↦ integral_congr_ae (Eventually.of_forall fun G ↦ by
      dsimp only; rw [abs_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))])
  exact ⟨htails, ⟨hae, hμ₁_zero, hμ₂_zero⟩,
    ⟨hpsi2_1, hpsi2_2, hpsi2_jt, hsInf1_zero, hsInf2_zero, hsInfjt_zero,
      fun hM ↦ ⟨hsq1 hM, hsq2 hM, hsqjt hM⟩, fun hp ↦ ⟨hlp1 hp, hlp2 hp, hlpjt hp⟩⟩⟩

private theorem part_iii_sharp_all_benchmarks_v17.{u₂, u₃, u₄}
    (c_chi c_zeta d_shift Delta_chi Delta_zeta : ℕ → ℝ)
    (hsh : ∀ (n : ℕ) (G : LabeledGraph n),
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - c_chi n) - d_shift n =
        (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_star_chi_v17 n) +
          Delta_chi n ∧
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - c_zeta n) - d_shift n =
        (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_star_zeta_v17 n) +
          Delta_zeta n)
    (hDc : Tendsto Delta_chi atTop (nhds 0))
    (hDz : Tendsto Delta_zeta atTop (nhds 0)) :
    let Z₁ : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - c_chi n) - d_shift n
    let Z₂ : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - c_zeta n) - d_shift n
    let μ₁ : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, Z₁ n H ∂randomGraphMeasure n
    let μ₂ : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, Z₂ n H ∂randomGraphMeasure n
    let Z_jt : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦ max |Z₁ n G| |Z₂ n G|
    let S_Z1 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
      (∫ G : LabeledGraph n, Real.exp ((Z₁ n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
    let S_Z2 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
      (∫ G : LabeledGraph n, Real.exp ((Z₂ n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
    let S_Zjt : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
      (∫ G : LabeledGraph n, Real.exp ((Z_jt n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
    ((∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
        ∀ᶠ n : ℕ in atTop,
          (randomGraphMeasure n).real {G : LabeledGraph n | eps < |Z₁ n G|} ≤
            2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
          (randomGraphMeasure n).real {G : LabeledGraph n | eps < |Z₂ n G|} ≤
            2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
          (randomGraphMeasure n).real {G : LabeledGraph n | eps < Z_jt n G} ≤
            4 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
      (∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
        ∃ N : ℕ,
          ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
            (G : ∀ m : ℕ, Ω → LabeledGraph m),
            (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
            ∀ n ≥ N,
              ℙ.real {ω : Ω | ∃ m ≥ n, eps < |Z₁ m (G m ω)|} ≤
                2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
              ℙ.real {ω : Ω | ∃ m ≥ n, eps < |Z₂ m (G m ω)|} ≤
                2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
              ℙ.real {ω : Ω | ∃ m ≥ n, eps < Z_jt m (G m ω)} ≤
                4 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6))) ∧
    ((∀ {Ω : Type u₃} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
        (G : ∀ m : ℕ, Ω → LabeledGraph m),
        (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
        ∀ᵐ ω ∂ℙ,
          Tendsto (fun n : ℕ ↦ Z₁ n (G n ω)) atTop (nhds 0) ∧
          Tendsto (fun n : ℕ ↦ Z₂ n (G n ω)) atTop (nhds 0) ∧
          Tendsto (fun n : ℕ ↦ Z_jt n (G n ω)) atTop (nhds 0)) ∧
      Tendsto μ₁ atTop (nhds 0) ∧
      Tendsto μ₂ atTop (nhds 0)) ∧
    ((∀ {n : ℕ}, 2 ≤ n →
        (S_Z1 n).Nonempty ∧ BddBelow (S_Z1 n) ∧
          sInf (S_Z1 n) ≤
            Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
              |μ₁ n| / Real.sqrt (Real.log 2)) ∧
      (∀ {n : ℕ}, 2 ≤ n →
        (S_Z2 n).Nonempty ∧ BddBelow (S_Z2 n) ∧
          sInf (S_Z2 n) ≤
            Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
              |μ₂ n| / Real.sqrt (Real.log 2)) ∧
      (∀ {n : ℕ}, 2 ≤ n →
        (S_Zjt n).Nonempty ∧ BddBelow (S_Zjt n) ∧
          sInf (S_Zjt n) ≤
            (3 / Real.sqrt 10) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
              max |μ₁ n| |μ₂ n| / Real.sqrt (Real.log 2)) ∧
      Tendsto (fun n : ℕ ↦ sInf (S_Z1 n)) atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ sInf (S_Z2 n)) atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ sInf (S_Zjt n)) atTop (nhds 0) ∧
      (∀ {M : ℝ}, 0 ≤ M →
        Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, Real.exp (M * (Z₁ n G) ^ 2) ∂randomGraphMeasure n)
          atTop (nhds 1) ∧
        Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, Real.exp (M * (Z₂ n G) ^ 2) ∂randomGraphMeasure n)
          atTop (nhds 1) ∧
        Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, Real.exp (M * (Z_jt n G) ^ 2) ∂randomGraphMeasure n)
          atTop (nhds 1)) ∧
      (∀ {p : ℝ}, 1 ≤ p →
        Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, |Z₁ n G| ^ p ∂randomGraphMeasure n) atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, |Z₂ n G| ^ p ∂randomGraphMeasure n) atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, (Z_jt n G) ^ p ∂randomGraphMeasure n) atTop (nhds 0))) ∧
    (∀ {Ω : Type u₄} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
      (G : ∀ m : ℕ, Ω → LabeledGraph m),
      (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
      let SupMean1 : ℕ → ℝ := fun n ↦ ⨆ m : {m : ℕ // n ≤ m}, |μ₁ m.1|
      let SupMean2 : ℕ → ℝ := fun n ↦ ⨆ m : {m : ℕ // n ≤ m}, |μ₂ m.1|
      let SupMeanJt : ℕ → ℝ := fun n ↦ ⨆ m : {m : ℕ // n ≤ m}, max |μ₁ m.1| |μ₂ m.1|
      let Sup1 : ℕ → Ω → ℝ := fun n ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |Z₁ m.1 (G m.1 ω)|
      let Sup2 : ℕ → Ω → ℝ := fun n ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |Z₂ m.1 (G m.1 ω)|
      let SupJt : ℕ → Ω → ℝ := fun n ω ↦ ⨆ m : {m : ℕ // n ≤ m}, Z_jt m.1 (G m.1 ω)
      let S_sup1 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
        Integrable (fun ω ↦ Real.exp ((Sup1 n ω) ^ 2 / s ^ 2)) ℙ ∧
        (∫ ω : Ω, Real.exp ((Sup1 n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
      let S_sup2 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
        Integrable (fun ω ↦ Real.exp ((Sup2 n ω) ^ 2 / s ^ 2)) ℙ ∧
        (∫ ω : Ω, Real.exp ((Sup2 n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
      let S_supJt : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
        Integrable (fun ω ↦ Real.exp ((SupJt n ω) ^ 2 / s ^ 2)) ℙ ∧
        (∫ ω : Ω, Real.exp ((SupJt n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
      (∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
        ((S_sup1 n).Nonempty ∧ BddBelow (S_sup1 n) ∧
          sInf (S_sup1 n) ≤
            2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
              SupMean1 n / Real.sqrt (Real.log 2)) ∧
        ((S_sup2 n).Nonempty ∧ BddBelow (S_sup2 n) ∧
          sInf (S_sup2 n) ≤
            2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
              SupMean2 n / Real.sqrt (Real.log 2)) ∧
        ((S_supJt n).Nonempty ∧ BddBelow (S_supJt n) ∧
          sInf (S_supJt n) ≤
            2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
              SupMeanJt n / Real.sqrt (Real.log 2))) ∧
      Tendsto (fun n : ℕ ↦ sInf (S_sup1 n)) atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ sInf (S_sup2 n)) atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ sInf (S_supJt n)) atTop (nhds 0) ∧
      (∀ {M : ℝ}, 0 ≤ M →
        Tendsto (fun n : ℕ ↦ ∫ ω : Ω, Real.exp (M * (Sup1 n ω) ^ 2) ∂ℙ) atTop (nhds 1) ∧
        Tendsto (fun n : ℕ ↦ ∫ ω : Ω, Real.exp (M * (Sup2 n ω) ^ 2) ∂ℙ) atTop (nhds 1) ∧
        Tendsto (fun n : ℕ ↦ ∫ ω : Ω, Real.exp (M * (SupJt n ω) ^ 2) ∂ℙ) atTop (nhds 1)) ∧
      (∀ {p : ℝ}, 1 ≤ p →
        Tendsto (fun n : ℕ ↦ ∫ ω : Ω, (Sup1 n ω) ^ p ∂ℙ) atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ ∫ ω : Ω, (Sup2 n ω) ^ p ∂ℙ) atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ ∫ ω : Ω, (SupJt n ω) ^ p ∂ℙ) atTop (nhds 0))) ∧
    (∀ {T : ℝ}, 0 ≤ T →
      let K : Set (ℝ × ℝ) := Set.Icc (-T) T ×ˢ Set.Icc (-T) T
      TendstoUniformlyOn
        (fun n (st : ℝ × ℝ) ↦
          Real.log (∫ G : LabeledGraph n, Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) ∂randomGraphMeasure n))
        (fun _ ↦ 0) atTop K ∧
      TendstoUniformlyOn
        (fun n (st : ℝ × ℝ) ↦
          ∫ G : LabeledGraph n, Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) ∂randomGraphMeasure n)
        (fun _ ↦ 1) atTop K ∧
      Tendsto
        (fun n : ℕ ↦ sSup ((fun st : ℝ × ℝ ↦
          |Real.log (∫ G : LabeledGraph n,
            Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) ∂randomGraphMeasure n)|) '' K))
        atTop (nhds 0) ∧
      Tendsto
        (fun n : ℕ ↦ sSup ((fun st : ℝ × ℝ ↦
          |(∫ G : LabeledGraph n,
            Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) ∂randomGraphMeasure n) - 1|) '' K))
        atTop (nhds 0)) := by
  intro Z₁ Z₂ μ₁ μ₂ Z_jt S_Z1 S_Z2 S_Zjt
  obtain ⟨htails, ⟨hae, hμ₁_zero, hμ₂_zero⟩, hpsi2_pack⟩ :=
    part_iii_tails_ae_and_psi2_v17.{u₂, u₃} c_chi c_zeta d_shift Delta_chi Delta_zeta hsh hDc hDz
  obtain ⟨_, _, _, _, _, _, _, _, hsup_c1⟩ :=
    (cor81_oscillationOne_subgaussian_and_fluctuations.{u₄} c_chi d_shift).1
  obtain ⟨_, _, _, _, _, _, _, _, hsup_c2⟩ :=
    (cor81_oscillationOne_subgaussian_and_fluctuations.{u₄} c_zeta d_shift).2
  obtain ⟨_, _, _, _, _, hsup_Mc⟩ := part_ii_sharp_all_benchmarks_v17.{u₄} c_chi c_zeta d_shift
  let delta_bm : ℕ → ℝ := fun n ↦ max |Delta_chi n| |Delta_zeta n|
  have hdbm_zero : Tendsto delta_bm atTop (nhds 0) := by simpa [delta_bm] using hDc.abs.max hDz.abs
  have hle1 : ∀ (n : ℕ) (G : LabeledGraph n),
      |Z₁ n G| ≤
        |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_star_chi_v17 n)| +
          |Delta_chi n| :=
    fun n G ↦ by dsimp only [Z₁]; rw [(hsh n G).1]; exact abs_add_le _ _
  have hle2 : ∀ (n : ℕ) (G : LabeledGraph n),
      |Z₂ n G| ≤
        |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_star_zeta_v17 n)| +
          |Delta_zeta n| :=
    fun n G ↦ by dsimp only [Z₂]; rw [(hsh n G).2]; exact abs_add_le _ _
  refine ⟨htails, ⟨hae, hμ₁_zero, hμ₂_zero⟩, hpsi2_pack, ?_,
    fun hT ↦ part_iii_compactUniform_2d_v17 Z₁ Z₂ Delta_chi Delta_zeta hsh hDc hDz hT⟩
  intro Ω _ ℙ _ G hMarg
  obtain ⟨_, hsup1_ub, hsup1_z, hsup1_sq, hsup1_lp⟩ :=
    abstract_running_sup_orlicz_v17.{u₄}
      (fun m H ↦ |Z₁ m H|) (fun m H ↦ |Z₁ m H - μ₁ m|) (fun m ↦ |μ₁ m|) (fun m ↦ |Delta_chi m|)
      (fun _ _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (by simpa using hμ₁_zero.abs) (by simpa using hDc.abs)
      (fun m H ↦ by simpa using abs_add_le (Z₁ m H - μ₁ m) (μ₁ m))
      (fun m H ↦ (hle1 m H).trans (add_le_add (le_max_left _ _) le_rfl))
      ℙ G hMarg (fun {n} hn12 ↦ by
        obtain ⟨hb, haem, hne, _, hub⟩ := (hsup_c1 ℙ G hMarg).1 hn12
        exact ⟨hb, haem, hne, hub⟩)
  obtain ⟨_, hsup2_ub, hsup2_z, hsup2_sq, hsup2_lp⟩ :=
    abstract_running_sup_orlicz_v17.{u₄}
      (fun m H ↦ |Z₂ m H|) (fun m H ↦ |Z₂ m H - μ₂ m|) (fun m ↦ |μ₂ m|) (fun m ↦ |Delta_zeta m|)
      (fun _ _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (by simpa using hμ₂_zero.abs) (by simpa using hDz.abs)
      (fun m H ↦ by simpa using abs_add_le (Z₂ m H - μ₂ m) (μ₂ m))
      (fun m H ↦ (hle2 m H).trans (add_le_add (le_max_right _ _) le_rfl))
      ℙ G hMarg (fun {n} hn12 ↦ by
        obtain ⟨hb, haem, hne, _, hub⟩ := (hsup_c2 ℙ G hMarg).1 hn12
        exact ⟨hb, haem, hne, hub⟩)
  obtain ⟨_, hsupjt_ub, hsupjt_z, hsupjt_sq, hsupjt_lp⟩ :=
    abstract_running_sup_orlicz_v17.{u₄}
      Z_jt (fun m H ↦ max |Z₁ m H - μ₁ m| |Z₂ m H - μ₂ m|)
      (fun m ↦ max |μ₁ m| |μ₂ m|) delta_bm
      (fun _ _ ↦ le_trans (abs_nonneg _) (le_max_left _ _))
      (fun _ ↦ le_trans (abs_nonneg _) (le_max_left _ _))
      (by simpa using hμ₁_zero.abs.max hμ₂_zero.abs) hdbm_zero
      (fun m H ↦ max_le
        ((by simpa using abs_add_le (Z₁ m H - μ₁ m) (μ₁ m) : |Z₁ m H| ≤ _).trans
          (add_le_add (le_max_left _ _) (le_max_left _ _)))
        ((by simpa using abs_add_le (Z₂ m H - μ₂ m) (μ₂ m) : |Z₂ m H| ≤ _).trans
          (add_le_add (le_max_right _ _) (le_max_right _ _))))
      (fun m H ↦ max_le
        ((hle1 m H).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
        ((hle2 m H).trans (add_le_add (le_max_right _ _) (le_max_right _ _))))
      ℙ G hMarg (fun {n} hn12 ↦ by
        obtain ⟨hb, haem, _, _, _, _, hne, _, _, _, hub⟩ := hsup_Mc ℙ G hMarg hn12
        exact ⟨hb, haem, hne, hub⟩)
  exact ⟨fun hn12 ↦ ⟨hsup1_ub hn12, hsup2_ub hn12, hsupjt_ub hn12⟩,
    hsup1_z, hsup2_z, hsupjt_z,
    fun hM ↦ ⟨(hsup1_sq hM).2, (hsup2_sq hM).2, (hsupjt_sq hM).2⟩,
    fun hp ↦ ⟨(hsup1_lp hp).2, (hsup2_lp hp).2, (hsupjt_lp hp).2⟩⟩

/-- **Complete Unconditional `v17` Synthesis (`0` hypotheses):**
unifies Pillars 1–3 (`phaseGain7` smooth strict monotonicity/concavity & `[0.08063, 0.08589]`
corridor, `Υ_*` global `1`-periodic continuity, strict concavity & interior peak
`δ_max ∈ (0.0288, 0.0289)` with `log log 2`-free 5-term pure `(log₂ n, log₂ log₂ n)` series
`r_poly^χ, r_poly^ζ`, and sharpened `(3 / √10) < 1` joint 2D Orlicz `ψ₂` & simultaneous
fluctuation laws) and transfers all Theorem 9.1(ii)–(iii) single-coordinate and sharpened
`(3 / √10)` joint 2D laws simultaneously across `(X_n^χ, X_n^ζ, M_n)`, `(X̃_n^χ, X̃_n^ζ, M̃_n)`,
and `(X̂_n^χ, X̂_n^ζ, M̂_n)`. -/
theorem erdos625_periodicPhase_base2Series_and_sharpJointLaws_unconditional.{u₁, u₂, u₃, u₄} :
    let F_star : ℝ → ℝ := fun d ↦
      if d ≤ criticalPhaseX0 then
        cappedDualValue Sge1 (capThresholdTheta d) (phaseTarget d)
      else
        dualValue Sge1 (phaseTarget d)
    let Psi : ℝ → ℝ := fun d ↦
      (dualValue Sge1 (phaseTarget d) - F_star d) / (4 * Real.log 2)
    let kappa_st : ℝ :=
      3 - Real.log 2 + (1 - 2 / Real.log 2) * Real.log (Real.log 2) -
        (1 / 2 : ℝ) * Real.log (Real.pi * Real.log 2)
    let Upsilon : ℝ → ℝ := fun d ↦
      kappa_st + (Real.log 2 / 2) * (phaseTarget d) ^ 2 + dualValue Sge1 (phaseTarget d)
    let Upsilon_star : ℝ → ℝ := fun d ↦
      kappa_st + (Real.log 2 / 2) * (phaseTarget d) ^ 2 + F_star d
    let Theta : ℝ → ℝ := fun d ↦
      (3 - Real.log 2 - (1 / 2 : ℝ) * Real.log Real.pi +
        (Real.log 2 / 2) * (phaseTarget d) ^ 2 + dualValue Sge1 (phaseTarget d)) /
        (4 * Real.log 2)
    let Theta_star : ℝ → ℝ := fun d ↦ Theta d - Psi d
    let r_star_chi : ℕ → ℝ := fun n ↦
      if 5 ≤ n then
        (n : ℝ) / phaseRootS0 n -
          (Real.log 2) ^ 2 / 4 *
            ((2 / Real.log 2 - 1 / 2) * Real.log (Real.log (n : ℝ)) +
              Upsilon_star (phaseDelta n)) *
            ((n : ℝ) / (Real.log (n : ℝ)) ^ 3)
      else 0
    let r_star_zeta : ℕ → ℝ := fun n ↦
      if 5 ≤ n then
        r_star_chi n - (1 / 4 : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3)
      else 0
    let r_poly_chi : ℕ → ℝ := fun n ↦
      if 5 ≤ n then
        (n : ℝ) / (2 * Real.logb 2 (n : ℝ)) +
          (Real.logb 2 (Real.logb 2 (n : ℝ)) + 1) / 2 *
            ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) +
          ((1 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 +
              (9 / 8 - 1 / (2 * Real.log 2)) * Real.logb 2 (Real.logb 2 (n : ℝ)) +
              1 / 2 - Theta_star (phaseDelta n)) *
            ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3)
      else 0
    let r_poly_zeta : ℕ → ℝ := fun n ↦
      if 5 ≤ n then
        r_poly_chi n - (1 / 4 : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3)
      else 0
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
    let HasSharpLaws : (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → Prop := fun c_chi c_zeta d_shift ↦
      let Z₁ : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
        (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - c_chi n) - d_shift n
      let Z₂ : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
        (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - c_zeta n) - d_shift n
      let μ₁ : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, Z₁ n H ∂randomGraphMeasure n
      let μ₂ : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, Z₂ n H ∂randomGraphMeasure n
      let M_c : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦ max |Z₁ n G - μ₁ n| |Z₂ n G - μ₂ n|
      let Z_jt : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦ max |Z₁ n G| |Z₂ n G|
      let S_Z1 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
        (∫ G : LabeledGraph n, Real.exp ((Z₁ n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
      let S_Z2 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
        (∫ G : LabeledGraph n, Real.exp ((Z₂ n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
      let S_Zjt : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
        (∫ G : LabeledGraph n, Real.exp ((Z_jt n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
      -- Part (ii):
      ((∀ {n : ℕ}, 2 ≤ n → ∀ s t : ℝ,
          0 ≤ Real.log (∫ G : LabeledGraph n,
              Real.exp (s * Z₁ n G + t * Z₂ n G) ∂randomGraphMeasure n) -
              (s * μ₁ n + t * μ₂ n) ∧
            Real.log (∫ G : LabeledGraph n,
              Real.exp (s * Z₁ n G + t * Z₂ n G) ∂randomGraphMeasure n) -
              (s * μ₁ n + t * μ₂ n) ≤
            (|s| + |t|) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ))) ∧
        (∀ {n : ℕ}, 2 ≤ n → ∀ {u_thr : ℝ}, 0 ≤ u_thr →
          (randomGraphMeasure n).real {G : LabeledGraph n | u_thr ≤ |Z₁ n G - μ₁ n|} ≤
            2 * Real.exp (-2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
          (randomGraphMeasure n).real {G : LabeledGraph n | u_thr ≤ |Z₂ n G - μ₂ n|} ≤
            2 * Real.exp (-2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
          (randomGraphMeasure n).real {G : LabeledGraph n | u_thr ≤ M_c n G} ≤
            4 * Real.exp (-2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
        (∀ {n : ℕ}, 2 ≤ n → ∀ {θ : ℝ}, θ ∈ Set.Ico (0 : ℝ) (1 / 2) →
          (∫ G : LabeledGraph n,
              Real.exp (4 * θ * (n : ℝ) * (M_c n G) ^ 2 / (Real.logb 2 (n : ℝ)) ^ 6)
              ∂randomGraphMeasure n) ≤ 2 * (1 - 2 * θ) ^ (-(1 / 2 : ℝ)) - 1) ∧
        (∀ {n : ℕ}, 2 ≤ n →
          let S_chi_c : Set ℝ := {s : ℝ | 0 < s ∧
            (∫ G : LabeledGraph n, Real.exp ((Z₁ n G - μ₁ n) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
          let S_zeta_c : Set ℝ := {s : ℝ | 0 < s ∧
            (∫ G : LabeledGraph n, Real.exp ((Z₂ n G - μ₂ n) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
          let S_Mc : Set ℝ := {s : ℝ | 0 < s ∧
            (∫ G : LabeledGraph n, Real.exp ((M_c n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
          (S_chi_c.Nonempty ∧ BddBelow S_chi_c ∧
            sInf S_chi_c ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) ∧
          (S_zeta_c.Nonempty ∧ BddBelow S_zeta_c ∧
            sInf S_zeta_c ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) ∧
          (S_Mc.Nonempty ∧ BddBelow S_Mc ∧
            sInf S_Mc ≤ (3 / Real.sqrt 10) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ))) ∧
        (∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℝ}, 1 ≤ p →
          (∫ G : LabeledGraph n, |Z₁ n G - μ₁ n| ^ p ∂randomGraphMeasure n) ≤
            2 * (p * (Real.logb 2 (n : ℝ)) ^ 6 / (4 * Real.exp 1 * (n : ℝ))) ^ (p / 2) ∧
          (∫ G : LabeledGraph n, |Z₂ n G - μ₂ n| ^ p ∂randomGraphMeasure n) ≤
            2 * (p * (Real.logb 2 (n : ℝ)) ^ 6 / (4 * Real.exp 1 * (n : ℝ))) ^ (p / 2) ∧
          (∫ G : LabeledGraph n, (M_c n G) ^ p ∂randomGraphMeasure n) ≤
            4 * (p * (Real.logb 2 (n : ℝ)) ^ 6 / (4 * Real.exp 1 * (n : ℝ))) ^ (p / 2)) ∧
        (∀ {Ω : Type u₁} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
          (G : ∀ m : ℕ, Ω → LabeledGraph m),
          (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
          ∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
            let SupChi : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |Z₁ m.1 (G m.1 ω) - μ₁ m.1|
            let SupZeta : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |Z₂ m.1 (G m.1 ω) - μ₂ m.1|
            let SupMc : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, M_c m.1 (G m.1 ω)
            let S_supChi : Set ℝ := {s : ℝ | 0 < s ∧
              Integrable (fun ω ↦ Real.exp ((SupChi ω) ^ 2 / s ^ 2)) ℙ ∧
              (∫ ω : Ω, Real.exp ((SupChi ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
            let S_supZeta : Set ℝ := {s : ℝ | 0 < s ∧
              Integrable (fun ω ↦ Real.exp ((SupZeta ω) ^ 2 / s ^ 2)) ℙ ∧
              (∫ ω : Ω, Real.exp ((SupZeta ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
            let S_supMc : Set ℝ := {s : ℝ | 0 < s ∧
              Integrable (fun ω ↦ Real.exp ((SupMc ω) ^ 2 / s ^ 2)) ℙ ∧
              (∫ ω : Ω, Real.exp ((SupMc ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
            (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ M_c m.1 (G m.1 ω))) ∧
              AEStronglyMeasurable SupMc ℙ ∧
              S_supChi.Nonempty ∧ BddBelow S_supChi ∧
              S_supZeta.Nonempty ∧ BddBelow S_supZeta ∧
              S_supMc.Nonempty ∧ BddBelow S_supMc ∧
              sInf S_supChi ≤ sInf S_supMc ∧
              sInf S_supZeta ≤ sInf S_supMc ∧
              sInf S_supMc ≤ 2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))) ∧
      -- Part (iii):
      (((∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
            ∀ᶠ n : ℕ in atTop,
              (randomGraphMeasure n).real {G : LabeledGraph n | eps < |Z₁ n G|} ≤
                2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
              (randomGraphMeasure n).real {G : LabeledGraph n | eps < |Z₂ n G|} ≤
                2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
              (randomGraphMeasure n).real {G : LabeledGraph n | eps < Z_jt n G} ≤
                4 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
          (∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
            ∃ N : ℕ,
              ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
                (G : ∀ m : ℕ, Ω → LabeledGraph m),
                (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
                ∀ n ≥ N,
                  ℙ.real {ω : Ω | ∃ m ≥ n, eps < |Z₁ m (G m ω)|} ≤
                    2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
                  ℙ.real {ω : Ω | ∃ m ≥ n, eps < |Z₂ m (G m ω)|} ≤
                    2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
                  ℙ.real {ω : Ω | ∃ m ≥ n, eps < Z_jt m (G m ω)} ≤
                    4 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6))) ∧
        ((∀ {Ω : Type u₃} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
            (G : ∀ m : ℕ, Ω → LabeledGraph m),
            (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
            ∀ᵐ ω ∂ℙ,
              Tendsto (fun n : ℕ ↦ Z₁ n (G n ω)) atTop (nhds 0) ∧
              Tendsto (fun n : ℕ ↦ Z₂ n (G n ω)) atTop (nhds 0) ∧
              Tendsto (fun n : ℕ ↦ Z_jt n (G n ω)) atTop (nhds 0)) ∧
          Tendsto μ₁ atTop (nhds 0) ∧
          Tendsto μ₂ atTop (nhds 0)) ∧
        ((∀ {n : ℕ}, 2 ≤ n →
            (S_Z1 n).Nonempty ∧ BddBelow (S_Z1 n) ∧
              sInf (S_Z1 n) ≤
                Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
                  |μ₁ n| / Real.sqrt (Real.log 2)) ∧
          (∀ {n : ℕ}, 2 ≤ n →
            (S_Z2 n).Nonempty ∧ BddBelow (S_Z2 n) ∧
              sInf (S_Z2 n) ≤
                Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
                  |μ₂ n| / Real.sqrt (Real.log 2)) ∧
          (∀ {n : ℕ}, 2 ≤ n →
            (S_Zjt n).Nonempty ∧ BddBelow (S_Zjt n) ∧
              sInf (S_Zjt n) ≤
                (3 / Real.sqrt 10) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
                  max |μ₁ n| |μ₂ n| / Real.sqrt (Real.log 2)) ∧
          Tendsto (fun n : ℕ ↦ sInf (S_Z1 n)) atTop (nhds 0) ∧
          Tendsto (fun n : ℕ ↦ sInf (S_Z2 n)) atTop (nhds 0) ∧
          Tendsto (fun n : ℕ ↦ sInf (S_Zjt n)) atTop (nhds 0) ∧
          (∀ {M : ℝ}, 0 ≤ M →
            Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, Real.exp (M * (Z₁ n G) ^ 2) ∂randomGraphMeasure n)
              atTop (nhds 1) ∧
            Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, Real.exp (M * (Z₂ n G) ^ 2) ∂randomGraphMeasure n)
              atTop (nhds 1) ∧
            Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, Real.exp (M * (Z_jt n G) ^ 2) ∂randomGraphMeasure n)
              atTop (nhds 1)) ∧
          (∀ {p : ℝ}, 1 ≤ p →
            Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, |Z₁ n G| ^ p ∂randomGraphMeasure n) atTop (nhds 0) ∧
            Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, |Z₂ n G| ^ p ∂randomGraphMeasure n) atTop (nhds 0) ∧
            Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, (Z_jt n G) ^ p ∂randomGraphMeasure n) atTop (nhds 0))) ∧
        (∀ {Ω : Type u₄} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
          (G : ∀ m : ℕ, Ω → LabeledGraph m),
          (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
          let SupMean1 : ℕ → ℝ := fun n ↦ ⨆ m : {m : ℕ // n ≤ m}, |μ₁ m.1|
          let SupMean2 : ℕ → ℝ := fun n ↦ ⨆ m : {m : ℕ // n ≤ m}, |μ₂ m.1|
          let SupMeanJt : ℕ → ℝ := fun n ↦ ⨆ m : {m : ℕ // n ≤ m}, max |μ₁ m.1| |μ₂ m.1|
          let Sup1 : ℕ → Ω → ℝ := fun n ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |Z₁ m.1 (G m.1 ω)|
          let Sup2 : ℕ → Ω → ℝ := fun n ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |Z₂ m.1 (G m.1 ω)|
          let SupJt : ℕ → Ω → ℝ := fun n ω ↦ ⨆ m : {m : ℕ // n ≤ m}, Z_jt m.1 (G m.1 ω)
          let S_sup1 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
            Integrable (fun ω ↦ Real.exp ((Sup1 n ω) ^ 2 / s ^ 2)) ℙ ∧
            (∫ ω : Ω, Real.exp ((Sup1 n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
          let S_sup2 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
            Integrable (fun ω ↦ Real.exp ((Sup2 n ω) ^ 2 / s ^ 2)) ℙ ∧
            (∫ ω : Ω, Real.exp ((Sup2 n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
          let S_supJt : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
            Integrable (fun ω ↦ Real.exp ((SupJt n ω) ^ 2 / s ^ 2)) ℙ ∧
            (∫ ω : Ω, Real.exp ((SupJt n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
          (∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
            ((S_sup1 n).Nonempty ∧ BddBelow (S_sup1 n) ∧
              sInf (S_sup1 n) ≤
                2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
                  SupMean1 n / Real.sqrt (Real.log 2)) ∧
            ((S_sup2 n).Nonempty ∧ BddBelow (S_sup2 n) ∧
              sInf (S_sup2 n) ≤
                2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
                  SupMean2 n / Real.sqrt (Real.log 2)) ∧
            ((S_supJt n).Nonempty ∧ BddBelow (S_supJt n) ∧
              sInf (S_supJt n) ≤
                2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
                  SupMeanJt n / Real.sqrt (Real.log 2))) ∧
          Tendsto (fun n : ℕ ↦ sInf (S_sup1 n)) atTop (nhds 0) ∧
          Tendsto (fun n : ℕ ↦ sInf (S_sup2 n)) atTop (nhds 0) ∧
          Tendsto (fun n : ℕ ↦ sInf (S_supJt n)) atTop (nhds 0) ∧
          (∀ {M : ℝ}, 0 ≤ M →
            Tendsto (fun n : ℕ ↦ ∫ ω : Ω, Real.exp (M * (Sup1 n ω) ^ 2) ∂ℙ) atTop (nhds 1) ∧
            Tendsto (fun n : ℕ ↦ ∫ ω : Ω, Real.exp (M * (Sup2 n ω) ^ 2) ∂ℙ) atTop (nhds 1) ∧
            Tendsto (fun n : ℕ ↦ ∫ ω : Ω, Real.exp (M * (SupJt n ω) ^ 2) ∂ℙ) atTop (nhds 1)) ∧
          (∀ {p : ℝ}, 1 ≤ p →
            Tendsto (fun n : ℕ ↦ ∫ ω : Ω, (Sup1 n ω) ^ p ∂ℙ) atTop (nhds 0) ∧
            Tendsto (fun n : ℕ ↦ ∫ ω : Ω, (Sup2 n ω) ^ p ∂ℙ) atTop (nhds 0) ∧
            Tendsto (fun n : ℕ ↦ ∫ ω : Ω, (SupJt n ω) ^ p ∂ℙ) atTop (nhds 0))) ∧
        (∀ {T : ℝ}, 0 ≤ T →
          let K : Set (ℝ × ℝ) := Set.Icc (-T) T ×ˢ Set.Icc (-T) T
          TendstoUniformlyOn
            (fun n (st : ℝ × ℝ) ↦
              Real.log (∫ G : LabeledGraph n, Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) ∂randomGraphMeasure n))
            (fun _ ↦ 0) atTop K ∧
          TendstoUniformlyOn
            (fun n (st : ℝ × ℝ) ↦
              ∫ G : LabeledGraph n, Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) ∂randomGraphMeasure n)
            (fun _ ↦ 1) atTop K ∧
          Tendsto
            (fun n : ℕ ↦ sSup ((fun st : ℝ × ℝ ↦
              |Real.log (∫ G : LabeledGraph n,
                Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) ∂randomGraphMeasure n)|) '' K))
            atTop (nhds 0) ∧
          Tendsto
            (fun n : ℕ ↦ sSup ((fun st : ℝ × ℝ ↦
              |(∫ G : LabeledGraph n,
                Real.exp (st.1 * Z₁ n G + st.2 * Z₂ n G) ∂randomGraphMeasure n) - 1|) '' K))
            atTop (nhds 0)))
    -- 0. Headline Pillars 1–3 analytic & constant certificates (`A₇`, `Υ`, `Υ_*`, `Θ_*`, `3 / √10 < 1`):
    ((ContDiffOn ℝ (⊤ : ℕ∞) phaseGain7 (Set.Icc 0 (1 + deltaStar)) ∧
      StrictAntiOn phaseGain7 (Set.Icc 0 (1 + deltaStar)) ∧
      StrictConcaveOn ℝ (Set.Icc 0 (1 + deltaStar)) phaseGain7 ∧
      (8063 / 100000 : ℝ) < (Real.log 2) ^ 2 / 4 * phaseGain7 (1 + deltaStar) ∧
      (Real.log 2) ^ 2 / 4 * phaseGain7 (1 + deltaStar) < 8064 / 100000 ∧
      (8588 / 100000 : ℝ) < (Real.log 2) ^ 3 / 2 - (Real.log 2) ^ 2 / 4 * phaseGain7 (1 + deltaStar) ∧
      (Real.log 2) ^ 3 / 2 - (Real.log 2) ^ 2 / 4 * phaseGain7 (1 + deltaStar) < 8589 / 100000) ∧
     (ContDiffOn ℝ (⊤ : ℕ∞) Upsilon (Set.Icc 0 1) ∧
      StrictAntiOn Upsilon (Set.Icc 0 1) ∧
      StrictConcaveOn ℝ (Set.Icc 0 1) Upsilon ∧
      Upsilon 0 - Upsilon 1 = 4 * Real.log 2 * Psi 0 ∧
      Upsilon_star 0 = Upsilon 1 ∧
      Upsilon_star 1 = Upsilon_star 0 ∧
      Continuous (fun x : ℝ ↦ Upsilon_star (x - (⌊x⌋ : ℝ))) ∧
      StrictConcaveOn ℝ (Set.Icc 0 1) Upsilon_star ∧
      (∃ d_max ∈ Set.Ioo (36 / 1250 : ℝ) (289 / 10000),
        d_max < criticalPhaseX0 ∧ deriv Upsilon_star d_max = 0 ∧
        StrictMonoOn Upsilon_star (Set.Icc 0 d_max) ∧
        StrictAntiOn Upsilon_star (Set.Icc d_max 1) ∧
        (36888 / 10000 : ℝ) < Upsilon_star 0 ∧ Upsilon_star 0 < 36889 / 10000 ∧
        (37089 / 10000 : ℝ) < Upsilon_star d_max ∧ Upsilon_star d_max < 37090 / 10000) ∧
      (∀ d ∈ Set.Icc (0 : ℝ) 1, (10151 / 10000 : ℝ) < Theta_star d ∧ Theta_star d < 10224 / 10000) ∧
      (3 / Real.sqrt 10 : ℝ) < 1)) ∧
    -- 1. `(X̃_n^χ, X̃_n^ζ, M̃_n)` (`s₀(n)` closed-form benchmark):
    HasSharpLaws r_star_chi r_star_zeta (fun _ ↦ 0) ∧
    -- 2. `(X̂_n^χ, X̂_n^ζ, M̂_n)` (5-term pure `(log₂ n, log₂ log₂ n)` series benchmark):
    HasSharpLaws r_poly_chi r_poly_zeta (fun _ ↦ 0) ∧
    -- 3. `(X_n^χ, X_n^ζ, M_n)` (`r_{≥ 1}` corridor-root benchmark with `- Ψ(δ_n)` shift):
    (∃ (N_root : ℕ) (C_root A_root : ℝ) (r_ch r_co : ℕ → ℝ),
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
      HasSharpLaws r_ch r_co (fun n ↦ Psi (phaseDelta n))) := by
  intro F_star Psi kappa_st Upsilon Upsilon_star Theta Theta_star
    r_star_chi r_star_zeta r_poly_chi r_poly_zeta obj_Sge1 HasSharpLaws
  -- 1. `(X̃_n^χ, X̃_n^ζ, M̃_n)`:
  have hsh_tilde : ∀ (n : ℕ) (G : LabeledGraph n),
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_star_chi n) - 0 =
        (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_star_chi_v17 n) + 0 ∧
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_star_zeta n) - 0 =
        (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_star_zeta_v17 n) + 0 := by
    intro n G
    have hrc : r_star_chi n = r_star_chi_v17 n := rfl
    have hrz : r_star_zeta n = r_star_zeta_v17 n := rfl
    rw [hrc, hrz, sub_zero, sub_zero, add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  have h_tilde : HasSharpLaws r_star_chi r_star_zeta (fun _ ↦ 0) :=
    ⟨part_ii_sharp_all_benchmarks_v17.{u₁} r_star_chi r_star_zeta (fun _ ↦ 0),
     part_iii_sharp_all_benchmarks_v17.{u₂, u₃, u₄} r_star_chi r_star_zeta (fun _ ↦ 0)
       (fun _ ↦ 0) (fun _ ↦ 0) hsh_tilde tendsto_const_nhds tendsto_const_nhds⟩
  -- 2. `(X̂_n^χ, X̂_n^ζ, M̂_n)`:
  obtain ⟨_, _, halg_poly, _, htend_poly⟩ := base2_series_identities_and_asymptotics_v17
  let Delta_poly : ℕ → ℝ := fun n ↦
    if 5 ≤ n then (Real.logb 2 (Real.logb 2 (n : ℝ)) + 1) ^ 3 / phaseRootS0 n else 0
  have hsh_poly : ∀ (n : ℕ) (G : LabeledGraph n),
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_poly_chi n) - 0 =
        (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_star_chi_v17 n) +
          Delta_poly n ∧
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_poly_zeta n) - 0 =
        (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_star_zeta_v17 n) +
          Delta_poly n := by
    intro n G
    have hrp_c : r_poly_chi n = r_poly_chi_v17 n := rfl
    have hrp_z : r_poly_zeta n = r_poly_zeta_v17 n := rfl
    rw [hrp_c, hrp_z, sub_zero, sub_zero]
    by_cases hn5 : 5 ≤ n
    · obtain ⟨_, _, _, _, _, _, hG⟩ := halg_poly hn5
      obtain ⟨hc_id, hz_id, _⟩ := hG G
      dsimp [Delta_poly]; rw [if_pos hn5]
      exact ⟨by linarith only [hc_id], by linarith only [hz_id]⟩
    · dsimp [Delta_poly]; rw [if_neg hn5]
      unfold r_poly_chi_v17 r_poly_zeta_v17 r_star_chi_v17 r_star_zeta_v17
      simp [if_neg hn5]
  have h_hat : HasSharpLaws r_poly_chi r_poly_zeta (fun _ ↦ 0) :=
    ⟨part_ii_sharp_all_benchmarks_v17.{u₁} r_poly_chi r_poly_zeta (fun _ ↦ 0),
     part_iii_sharp_all_benchmarks_v17.{u₂, u₃, u₄} r_poly_chi r_poly_zeta (fun _ ↦ 0)
       Delta_poly Delta_poly hsh_poly htend_poly htend_poly⟩
  -- 3. `(X_n^χ, X_n^ζ, M_n)` (`r_{≥ 1}` corridor-root benchmark):
  obtain ⟨_, N_r, C_r, A_r, r_ch, r_co, hCr_pos, hAr_pos, hr_lt, hr_ge, _, _, _⟩ :=
    erdos625_individualLaws_smooth_and_joint2D_unconditional.{0, 0, 0, 0}
  obtain ⟨_, _, _, ⟨_, _, _, hbridge_all⟩⟩ := explicit_fourthOrder_corridorRoot_and_benchmarks
  have hr_ev : ∀ᶠ n : ℕ in atTop,
      let Ioo_n : Set ℝ := Set.Ioo
        (phaseRootCenter n - C_r * logLogOrder n * phaseRootGapRadius n)
        (phaseRootCenter n + C_r * logLogOrder n * phaseRootGapRadius n)
      r_ch n ∈ Ioo_n ∧ obj_Sge1 n 0 (r_ch n) = 0 ∧
        r_co n ∈ Ioo_n ∧ obj_Sge1 n (Real.log 2) (r_co n) = 0 := by
    filter_upwards [eventually_ge_atTop N_r] with n hn
    obtain ⟨h1, h2, _, h3, h4, _, _, _⟩ := hr_ge n hn
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨_, _, ⟨Delta_c_old, Delta_z_old, hsh_old, hDc_old, hDz_old⟩⟩ :=
    hbridge_all hCr_pos r_ch r_co hr_ev
  have hsh_X : ∀ (n : ℕ) (G : LabeledGraph n),
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_ch n) - Psi (phaseDelta n) =
        (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_star_chi_v17 n) +
          (-Delta_c_old n) ∧
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_co n) - Psi (phaseDelta n) =
        (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_star_zeta_v17 n) +
          (-Delta_z_old n) := by
    intro n G
    obtain ⟨hc, hz⟩ := hsh_old n G
    change (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_star_chi_v17 n) =
      ((Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_ch n) - Psi (phaseDelta n)) +
        Delta_c_old n at hc
    change (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_star_zeta_v17 n) =
      ((Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_co n) - Psi (phaseDelta n)) +
        Delta_z_old n at hz
    exact ⟨by linarith only [hc], by linarith only [hz]⟩
  have h_X : HasSharpLaws r_ch r_co (fun n ↦ Psi (phaseDelta n)) :=
    ⟨part_ii_sharp_all_benchmarks_v17.{u₁} r_ch r_co (fun n ↦ Psi (phaseDelta n)),
     part_iii_sharp_all_benchmarks_v17.{u₂, u₃, u₄} r_ch r_co (fun n ↦ Psi (phaseDelta n))
       (fun n ↦ -Delta_c_old n) (fun n ↦ -Delta_z_old n) hsh_X
       (by simpa using hDc_old.neg) (by simpa using hDz_old.neg)⟩
  obtain ⟨⟨hA7_sm, _⟩, _, _, _, _, _, hA7_anti, hA7_conc⟩ := phaseGain7_smooth_and_concavity_core_v17
  obtain ⟨_, hc7_eq, _, _, hc7_lo, hc7_hi, hC7_lo, hC7_hi, _⟩ :=
    phaseGain7_extrema_and_c7_C7_bounds_v17
  rw [hc7_eq] at hc7_lo hc7_hi hC7_lo hC7_hi
  obtain ⟨⟨hUps_sm, _, _, _, hUps_anti, hUps_conc, _, hUps_jump, _⟩,
    ⟨hUs0, hUs1, _, _, _, _, _, _, _, _, _, hCont_per, _, _⟩,
    ⟨_, _, _, hUs_conc, hUs0_lo, hUs0_hi,
      ⟨d_max, hd_ioo, hd_x0, hd_z, hm_l, ha_r, _, _, hpk_lo, hpk_hi, _, _⟩, _, hTh_bds⟩, _⟩ :=
    upsilonStar_periodic_continuous_strictConcave_and_base2Series
  exact ⟨⟨⟨hA7_sm, hA7_anti, hA7_conc, hc7_lo, hc7_hi, hC7_lo, hC7_hi⟩,
    ⟨hUps_sm, hUps_anti, hUps_conc, hUps_jump, hUs0, hUs1, hCont_per, hUs_conc,
      ⟨d_max, hd_ioo, hd_x0, hd_z, hm_l, ha_r, hUs0_lo, hUs0_hi, hpk_lo, hpk_hi⟩,
      hTh_bds, three_div_sqrt_ten_lt_one_v17⟩⟩,
    h_tilde, h_hat, N_r, C_r, A_r, r_ch, r_co, hCr_pos, hAr_pos, hr_lt, hr_ge, h_X⟩

end

end Erdos625HP
