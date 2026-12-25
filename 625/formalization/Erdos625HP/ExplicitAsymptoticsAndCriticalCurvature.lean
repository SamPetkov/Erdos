import Erdos625
import Erdos625HP.SmoothBoundaryAndJointLaws

/-!
# Explicit Fourth-Order Benchmarks `r_*^χ(n), r_*^ζ(n)` and Critical Phase Curvature `κ₀` (`v16`)

This module closes the two analytic and probabilistic pillars of the `v16` Theorem 9.1 `(i)–(iii)`
upgrade (`main.tex` lines 1204–1380, Appendices A.2 and B):

1. **Exact Second-Order Phase Transition Curvature `κ₀` at `x₀`, Zero-Phase Singularity `κ_sing`,
   and Sharp `[43/10, 9]` Quadratic Sandwich (`boundaryPenaltyPsi_c2_criticalCurvature_and_sharpBounds`):**
   * Sharp first-atom probability bound `p_{1,∞}(δ), θ(δ) < 1001 / 50000` on `[0, x₀]`.
   * Exact conditional total-variance identity
     `V_{S_{≥ 1}}(λ₀) = (1 - p_{1,0}) V_{S_{≥ 1}}(λ₀ - log 2) + (p_{1,0} / (1 - p_{1,0})) (T_{x₀} - 1)²`,
     rational variance certificate `1411 / 1000 < V_{S_{≥ 1}}(λ₀) < 1417 / 1000`, and reduced-tilt
     variance floor `V_{S_{≥ 1}}(ξ) > 3 / 4` whenever `M_{S_{≥ 1}}(ξ) ∈ [2.85, 3]`.
   * Smoothness `Ψ ∈ (C¹((0, 1)) ∩ C²((0, x₀))) \ C²((0, 1))`, uniform strict convexity bound
     `Ψ''(δ) > 43 / 5` on `(0, x₀)`, left-hand critical curvature
     `lim_{δ ↑ x₀} Ψ''(δ) = κ₀ ∈ (43 / 5, 44 / 5)`, right-hand curvature `lim_{δ ↓ x₀} Ψ''(δ) = 0`,
     and critical quadratic limit `lim_{δ ↑ x₀} Ψ(δ) / (x₀ - δ)² = κ₀ / 2 ∈ (43 / 10, 22 / 5)`.
   * Exact logarithmic derivative singularity at `δ ↓ 0`:
     `lim_{δ ↓ 0} (Ψ'(δ) - (1 / 4) log δ) = κ_sing ∈ (22 / 25, 89 / 100)`,
     `lim_{δ ↓ 0} Ψ'(δ) / log(1 / δ) = -1 / 4`, and
     `lim_{δ ↓ 0} (Ψ(0) - Ψ(δ)) / (δ log(1 / δ)) = 1 / 4`.
   * Tightened global quadratic sandwich `(43 / 10)(x₀ - δ)² ≤ Ψ(δ) ≤ 9(x₀ - δ)²` on `[0, x₀]`
     (with `Ψ(1 / 80) < 16 / 10000 = 0.00160`).

2. **Explicit Closed-Form `o(n / (log n)³)` Asymptotic Benchmarks `r_*^χ(n), r_*^ζ(n)` Eliminating
   Implicit Corridor Roots (`explicit_fourthOrder_corridorRoot_and_benchmarks`)** and
3. **Complete Unconditional `v16` Theorem 9.1 `(i)–(iii)` Synthesis
   (`erdos625_explicitIndividualLaws_and_criticalCurvature_unconditional`)** (appended below).
-/

namespace Erdos625HP

open Erdos625 Erdos625.FiveSizeEntropyGap Erdos625.FiveSizePhaseGainSharp
  Erdos625.FiveSizePhaseGainCertificate
open Filter MeasureTheory Set Asymptotics
open scoped BigOperators Topology NNReal ENNReal

set_option autoImplicit false

noncomputable section

/-!
## 1. Nine-Term Rational Partition, Mean, and Two-Sided Variance Certificates
-/

private def ninePartY_v16 (y : ℝ) : ℝ :=
  sevenPartY y + y ^ 8 / 268435456 + y ^ 9 / 68719476736

private def nineFirstY_v16 (y : ℝ) : ℝ :=
  sevenFirstY y + 8 * (y ^ 8 / 268435456) + 9 * (y ^ 9 / 68719476736)

private def nineMeanY_v16 (y : ℝ) : ℝ := nineFirstY_v16 y / ninePartY_v16 y

private def sge1Bound9Y_v16 (y : ℝ) : ℝ :=
  ninePartY_v16 y + 8 / 7 * (y ^ 10 / 35184372088832)

private def sge1MeanUb9Y_v16 (y : ℝ) : ℝ :=
  (nineFirstY_v16 y + 80 / 7 * (y ^ 10 / 35184372088832)) / ninePartY_v16 y

private def nineCenteredVarUbY_v16 (y c : ℝ) : ℝ :=
  ((1 - c) ^ 2 * y + (2 - c) ^ 2 * (y ^ 2 / 2) + (3 - c) ^ 2 * (y ^ 3 / 8) +
    (4 - c) ^ 2 * (y ^ 4 / 64) + (5 - c) ^ 2 * (y ^ 5 / 1024) +
    (6 - c) ^ 2 * (y ^ 6 / 32768) + (7 - c) ^ 2 * (y ^ 7 / 2097152) +
    (8 - c) ^ 2 * (y ^ 8 / 268435456) + (9 - c) ^ 2 * (y ^ 9 / 68719476736) +
    8 / 7 * (10 - c) ^ 2 * (y ^ 10 / 35184372088832))

private theorem two_div_log_two_bounds_d8_v16 :
    (288539008 / 100000000 : ℝ) < 2 / Real.log 2 ∧
      2 / Real.log 2 < 288539009 / 100000000 := by
  have hq0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  constructor
  · rw [lt_div_iff₀ hq0]; linarith [Real.log_two_lt_d9]
  · rw [div_lt_iff₀ hq0]; linarith [Real.log_two_gt_d9]

private theorem shifted_weights_nine_v16 {y : ℝ} (hy : 0 < y) :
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

private theorem sge1_bounds_at_yTilt_v16 {y : ℝ} (hy : 0 < y) (hy16 : y ≤ 16) :
    let mu := yTilt y - 2 * q
    let S := y ^ 2 / 2
    ninePartY_v16 y ≤ S * extendedGaussianPartition q mu ∧
      S * extendedGaussianPartition q mu ≤ sge1Bound9Y_v16 y ∧
      nineMeanY_v16 y ≤ extendedGaussianMean q mu + 2 ∧
      extendedGaussianMean q mu + 2 ≤ sge1MeanUb9Y_v16 y := by
  intro mu S
  have hSpos : 0 < S := by dsimp [S]; positivity
  have hmu_le : mu ≤ 9 * q / 2 := by dsimp [mu]; linarith [yTilt_le_nine_q_half hy hy16, q_pos]
  obtain ⟨he, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := shifted_weights_nine_v16 hy
  have hs0 := summable_extendedGaussianNaturalTerm (lambda := mu) q_pos
  have hs1 := summable_extendedGaussianFirstMoment (lambda := mu) q_pos
  have hpart_split :
      S * extendedGaussianPartition q mu =
        ninePartY_v16 y + S * ∑' n : ℕ, extendedGaussianNaturalTerm q mu (n + 8) := by
    unfold extendedGaussianPartition
    rw [← hs0.sum_add_tsum_nat_add 8, mul_add, mul_add, Finset.mul_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    dsimp [S, mu] at he h0 h1 h2 h3 h4 h5 h6 h7 ⊢
    rw [he, h0, h1, h2, h3, h4, h5, h6, h7]; unfold ninePartY_v16 sevenPartY; ring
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
  have hP_lo : ninePartY_v16 y ≤ S * extendedGaussianPartition q mu := by
    rw [hpart_split]; linarith [mul_nonneg hSpos.le htail0_nonneg]
  have hP_hi : S * extendedGaussianPartition q mu ≤ sge1Bound9Y_v16 y := by
    rw [hpart_split]
    have hmul := mul_le_mul_of_nonneg_left htail0_ub hSpos.le
    dsimp [S, mu] at h8 hmul ⊢; unfold sge1Bound9Y_v16; linarith
  have hfirst_split :
      S * (extendedGaussianFirstNumerator q mu + 2 * extendedGaussianPartition q mu) =
        nineFirstY_v16 y +
          S * (∑' n : ℕ, ((n + 8 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8) +
            2 * ∑' n : ℕ, extendedGaussianNaturalTerm q mu (n + 8)) := by
    unfold extendedGaussianFirstNumerator extendedGaussianPartition
    rw [← hs1.sum_add_tsum_nat_add 8, ← hs0.sum_add_tsum_nat_add 8]
    have hfin1 :
        S * (-extendedGaussianExceptionalAtom q mu +
            ∑ d ∈ Finset.range 8, (d : ℝ) * extendedGaussianNaturalTerm q mu d +
            2 * (extendedGaussianExceptionalAtom q mu +
              ∑ d ∈ Finset.range 8, extendedGaussianNaturalTerm q mu d)) =
          nineFirstY_v16 y := by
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
      rw [he, h0, h1, h2, h3, h4, h5, h6, h7]; push_cast; unfold nineFirstY_v16 sevenFirstY; ring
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
  have hP9pos : 0 < ninePartY_v16 y := by
    have := sevenPartY_pos hy; unfold ninePartY_v16; positivity
  have hM9_lt_10 : nineMeanY_v16 y < 10 := by
    unfold nineMeanY_v16; rw [div_lt_iff₀ hP9pos]
    have := sevenPartY_pos hy; unfold nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY
    nlinarith [pow_pos hy 2, pow_pos hy 3, pow_pos hy 4, pow_pos hy 5,
      pow_pos hy 6, pow_pos hy 7, pow_pos hy 8, pow_pos hy 9]
  have htail_dom :
      nineMeanY_v16 y * ∑' n : ℕ, extendedGaussianNaturalTerm q mu (n + 8) ≤
        ∑' n : ℕ, ((n + 8 + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (((summable_nat_add_iff 8).mpr hs0).mul_left _) hs_comb
    have h10 : nineMeanY_v16 y ≤ ((n + 8 + 2 : ℕ) : ℝ) := by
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
    have h9eq : nineMeanY_v16 y * ninePartY_v16 y = nineFirstY_v16 y := div_mul_cancel₀ _ hP9pos.ne'
    linarith [mul_le_mul_of_nonneg_left htail_dom hSpos.le]
  · rw [hmean2_eq, div_le_iff₀ (mul_pos hSpos hZpos), hfirst_split, htsum_comb_eq]
    unfold sge1MeanUb9Y_v16
    have hnum_ub :
        nineFirstY_v16 y + S * ∑' n : ℕ, ((n + 8 + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8) ≤
          nineFirstY_v16 y + 80 / 7 * (y ^ 10 / 35184372088832) := by
      have hmul := mul_le_mul_of_nonneg_left htail10_ub hSpos.le
      dsimp [S, mu] at h8 hmul ⊢; linarith
    have hpos_ub : 0 ≤ nineFirstY_v16 y + 80 / 7 * (y ^ 10 / 35184372088832) := by
      have := sevenPartY_pos hy; unfold nineFirstY_v16 sevenFirstY; positivity
    calc nineFirstY_v16 y + S * ∑' n : ℕ, ((n + 8 + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8)
        ≤ nineFirstY_v16 y + 80 / 7 * (y ^ 10 / 35184372088832) := hnum_ub
      _ = ((nineFirstY_v16 y + 80 / 7 * (y ^ 10 / 35184372088832)) / ninePartY_v16 y) * ninePartY_v16 y := by
          rw [div_mul_cancel₀ _ hP9pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hP_lo (div_nonneg hpos_ub hP9pos.le)

private theorem gaussWeight_and_partitionFn_Sge1_mono_v16 {l₁ l₂ : ℝ} (hle : l₁ ≤ l₂) :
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

private theorem partitionFn_Sge1_yTilt_bounds_v16 {y : ℝ} (hy : 0 < y) (hy16 : y ≤ 16) :
    ninePartY_v16 y ≤ partitionFn Sge1 (yTilt y) ∧
      partitionFn Sge1 (yTilt y) ≤ sge1Bound9Y_v16 y := by
  obtain ⟨hlo, hhi, -, -⟩ := sge1_bounds_at_yTilt_v16 hy hy16
  rw [partitionFn_Sge1_eq_shift_extendedGaussian]
  have hS : Real.exp (2 * yTilt y - 2 * q) = y ^ 2 / 2 := by
    unfold yTilt q
    rw [show 2 * (Real.log 2 / 2 + Real.log y) - 2 * Real.log 2 =
      2 * Real.log y - Real.log 2 by ring, Real.exp_sub,
      show (2 : ℝ) * Real.log y = ((2 : ℕ) : ℝ) * Real.log y by norm_num,
      Real.exp_nat_mul, Real.exp_log hy, Real.exp_log two_pos]
  rw [hS]
  exact ⟨hlo, hhi⟩

private theorem log_partitionFn_Sge1_sub_ge_at_tilt_v16 {u : ℝ} (hu : 1 < u) (l : ℝ) :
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

private theorem dualValue_Sge1_bounds_of_yTilt_bracket_v16 {ya yb T : ℝ}
    (hya : 0 < ya) (hya16 : ya ≤ 16) (hyb : 0 < yb) (hyb16 : yb ≤ 16) (hyab : ya ≤ yb)
    (hm_gt1 : 1 < nineMeanY_v16 ya)
    (hT_lo : sge1MeanUb9Y_v16 ya ≤ T) (hT_hi : T ≤ nineMeanY_v16 yb) :
    Real.log (ninePartY_v16 ya) - yTilt ya * nineMeanY_v16 ya - yTilt yb * (T - nineMeanY_v16 ya) ≤
        dualValue Sge1 T ∧
      dualValue Sge1 T ≤ Real.log (sge1Bound9Y_v16 ya) - yTilt ya * T := by
  obtain ⟨hP_ya, hU_ya, hM_ya_lo, hM_ya_hi⟩ := sge1_bounds_at_yTilt_v16 hya hya16
  obtain ⟨_, _, hM_yb_lo, _⟩ := sge1_bounds_at_yTilt_v16 hyb hyb16
  set u_a : ℝ := extendedGaussianMean q (yTilt ya - 2 * q) + 2
  have hu_a_gt1 : 1 < u_a := lt_of_lt_of_le hm_gt1 hM_ya_lo
  have hT_gt1 : 1 < T := lt_of_lt_of_le hu_a_gt1 (hM_ya_hi.trans hT_lo)
  obtain ⟨hZ_ya_lo, hZ_ya_hi⟩ := partitionFn_Sge1_yTilt_bounds_v16 hya hya16
  have hP9_pos : 0 < ninePartY_v16 ya := by
    have := sevenPartY_pos hya; unfold ninePartY_v16; positivity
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
    have hmin_ua := log_partitionFn_Sge1_sub_ge_at_tilt_v16 hu_a_gt1 lam
    rw [htilt_ua] at hmin_ua
    have hlog_ge : Real.log (ninePartY_v16 ya) ≤ Real.log (partitionFn Sge1 (yTilt ya)) :=
      Real.log_le_log hP9_pos hZ_ya_lo
    have hyTilt_le : yTilt ya ≤ yTilt yb := by
      unfold yTilt; linarith [Real.log_le_log hya hyab]
    have hT_ge_ua : 0 ≤ T - u_a := by linarith [hM_ya_hi, hT_lo]
    have hua_ge_m9 : 0 ≤ u_a - nineMeanY_v16 ya := by linarith [hM_ya_lo]
    have h1 : -lam * (T - u_a) ≥ -yTilt yb * (T - u_a) := by nlinarith
    have h2 : (yTilt yb - yTilt ya) * (u_a - nineMeanY_v16 ya) ≥ 0 :=
      mul_nonneg (by linarith) hua_ge_m9
    rw [hdual_eq]
    change _ ≤ Real.log (partitionFn Sge1 lam) - lam * T
    linarith
  · rw [hdual_eq]
    have hmin_T := log_partitionFn_Sge1_sub_ge_at_tilt_v16 hT_gt1 (yTilt ya)
    have hlog_le : Real.log (partitionFn Sge1 (yTilt ya)) ≤ Real.log (sge1Bound9Y_v16 ya) :=
      Real.log_le_log hZya_pos hZ_ya_hi
    linarith

private theorem extendedGaussianRawVariance_mul_partitionFn_bounds_v16
    (l c : ℝ) (s : Finset ℕ) :
    let M : ℝ := 2 + extendedGaussianMean q (l - 2 * q)
    ((1 - M) ^ 2 * gaussWeight l 1 +
        ∑ d ∈ s, (((d : ℝ) + 2 - M) ^ 2 * gaussWeight l ((d : ℤ) + 2))) ≤
      extendedGaussianRawVariance q (l - 2 * q) * partitionFn Sge1 l ∧
    extendedGaussianRawVariance q (l - 2 * q) * partitionFn Sge1 l ≤
      Real.exp (2 * l - 2 * q) *
        ((-1 - (c - 2)) ^ 2 * extendedGaussianExceptionalAtom q (l - 2 * q) +
          ∑' d : ℕ, ((d : ℝ) - (c - 2)) ^ 2 * extendedGaussianNaturalTerm q (l - 2 * q) d) := by
  intro M
  set mu : ℝ := l - 2 * q
  set m : ℝ := extendedGaussianMean q mu
  set c0 : ℝ := c - 2
  have hZpos := extendedGaussianPartition_pos q_pos (lambda := mu)
  have hs0 := summable_extendedGaussianNaturalTerm (lambda := mu) q_pos
  have hs1 := summable_extendedGaussianFirstMoment (lambda := mu) q_pos
  have hs2 := summable_extendedGaussianSecondMoment (lambda := mu) q_pos
  have hs_var : ∀ a : ℝ,
      Summable (fun d : ℕ ↦ ((d : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu d) := fun a ↦ by
    refine ((hs2.sub (hs1.mul_left (2 * a))).add (hs0.mul_left (a ^ 2))).congr fun d ↦ ?_
    ring
  have htsum_quad : ∀ a : ℝ,
      (-1 - a) ^ 2 * extendedGaussianExceptionalAtom q mu +
          ∑' d : ℕ, ((d : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu d =
        (extendedGaussianRawVariance q mu + (m - a) ^ 2) * extendedGaussianPartition q mu := by
    intro a
    have hfun : (fun d : ℕ ↦ ((d : ℝ) - a) ^ 2 * extendedGaussianNaturalTerm q mu d) =
        fun d : ℕ ↦ ((d : ℝ) ^ 2 * extendedGaussianNaturalTerm q mu d -
          2 * a * ((d : ℝ) * extendedGaussianNaturalTerm q mu d)) +
          a ^ 2 * extendedGaussianNaturalTerm q mu d := by funext d; ring
    rw [hfun, ((hs2.sub (hs1.mul_left (2 * a))).tsum_add (hs0.mul_left (a ^ 2))),
      hs2.tsum_sub (hs1.mul_left (2 * a)), tsum_mul_left, tsum_mul_left]
    have hmZ : m * extendedGaussianPartition q mu = extendedGaussianFirstNumerator q mu := by
      dsimp [m]; unfold extendedGaussianMean; exact div_mul_cancel₀ _ hZpos.ne'
    unfold extendedGaussianRawVariance
    change (-1 - a) ^ 2 * extendedGaussianExceptionalAtom q mu +
        ((∑' d : ℕ, (d : ℝ) ^ 2 * extendedGaussianNaturalTerm q mu d -
            2 * a * ∑' d : ℕ, (d : ℝ) * extendedGaussianNaturalTerm q mu d) +
          a ^ 2 * ∑' d : ℕ, extendedGaussianNaturalTerm q mu d) =
      ((extendedGaussianSecondNumerator q mu / extendedGaussianPartition q mu - m ^ 2) +
        (m - a) ^ 2) * extendedGaussianPartition q mu
    rw [add_mul, sub_mul, div_mul_cancel₀ _ hZpos.ne']
    have h1 : extendedGaussianSecondNumerator q mu =
        extendedGaussianExceptionalAtom q mu +
          ∑' d : ℕ, (d : ℝ) ^ 2 * extendedGaussianNaturalTerm q mu d := rfl
    have h2 : extendedGaussianFirstNumerator q mu =
        -extendedGaussianExceptionalAtom q mu +
          ∑' d : ℕ, (d : ℝ) * extendedGaussianNaturalTerm q mu d := rfl
    have h3 : extendedGaussianPartition q mu =
        extendedGaussianExceptionalAtom q mu +
          ∑' d : ℕ, extendedGaussianNaturalTerm q mu d := rfl
    rw [h3] at hmZ
    rw [h1, h3]
    nlinarith only [hmZ, h2]
  set S : ℝ := Real.exp (2 * l - 2 * q)
  have hS_pos : 0 < S := Real.exp_pos _
  have hw1 : S * extendedGaussianExceptionalAtom q mu = gaussWeight l 1 := by
    dsimp [S, mu]; unfold extendedGaussianExceptionalAtom gaussWeight q
    rw [← Real.exp_add]; push_cast; congr 1; ring
  have hwd : ∀ d : ℕ, S * extendedGaussianNaturalTerm q mu d = gaussWeight l ((d : ℤ) + 2) := by
    intro d; dsimp [S, mu]; unfold extendedGaussianNaturalTerm gaussWeight q
    rw [← Real.exp_add]; push_cast; congr 1; ring
  rw [partitionFn_Sge1_eq_shift_extendedGaussian l]
  refine ⟨?_, ?_⟩
  · have hfin_le := (hs_var m).sum_le_tsum s fun d _ ↦
      mul_nonneg (sq_nonneg _) (extendedGaussianNaturalTerm_pos q mu d).le
    have hlhs_eq :
        (1 - M) ^ 2 * gaussWeight l 1 +
            ∑ d ∈ s, (((d : ℝ) + 2 - M) ^ 2 * gaussWeight l ((d : ℤ) + 2)) =
          S * ((-1 - m) ^ 2 * extendedGaussianExceptionalAtom q mu +
            ∑ d ∈ s, ((d : ℝ) - m) ^ 2 * extendedGaussianNaturalTerm q mu d) := by
      rw [mul_add, Finset.mul_sum, ← hw1, show 1 - M = -1 - m by dsimp [M, m, mu]; ring]
      have h1 : (-1 - m) ^ 2 * (S * extendedGaussianExceptionalAtom q mu) =
          S * ((-1 - m) ^ 2 * extendedGaussianExceptionalAtom q mu) := by ring
      rw [h1]; congr 1
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← hwd d, show (d : ℝ) + 2 - M = (d : ℝ) - m by dsimp [M, m, mu]; ring]; ring
    rw [hlhs_eq]
    have hts_m := htsum_quad m; rw [sub_self, zero_pow (by norm_num), add_zero] at hts_m
    calc S * ((-1 - m) ^ 2 * extendedGaussianExceptionalAtom q mu +
            ∑ d ∈ s, ((d : ℝ) - m) ^ 2 * extendedGaussianNaturalTerm q mu d)
        ≤ S * ((-1 - m) ^ 2 * extendedGaussianExceptionalAtom q mu +
            ∑' d : ℕ, ((d : ℝ) - m) ^ 2 * extendedGaussianNaturalTerm q mu d) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hfin_le) hS_pos.le
      _ = extendedGaussianRawVariance q mu * (S * extendedGaussianPartition q mu) := by
          rw [hts_m]; ring
  · have hts_c := htsum_quad c0
    dsimp only [mu, c0, S] at hts_c ⊢
    rw [hts_c]
    have hnn : 0 ≤ (m - (c - 2)) ^ 2 * extendedGaussianPartition q (l - 2 * q) :=
      mul_nonneg (sq_nonneg _) hZpos.le
    nlinarith only [hnn, hS_pos]

private theorem sge1RawVariance_ub_of_yTilt_bracket_v16 {ya yb c l : ℝ}
    (hya : 0 < ya) (hya16 : ya ≤ 16) (hyb : 0 < yb) (hyb16 : yb ≤ 16)
    (hc : c ∈ Set.Icc (0 : ℝ) 4)
    (hl : l ∈ Set.Icc (yTilt ya) (yTilt yb)) :
    extendedGaussianRawVariance q (l - 2 * q) ≤
      nineCenteredVarUbY_v16 yb c / ninePartY_v16 ya := by
  have hP9_pos : 0 < ninePartY_v16 ya := by
    have := sevenPartY_pos hya; unfold ninePartY_v16; positivity
  have hZ_lo : ninePartY_v16 ya ≤ partitionFn Sge1 l :=
    (partitionFn_Sge1_yTilt_bounds_v16 hya hya16).1.trans
      (gaussWeight_and_partitionFn_Sge1_mono_v16 hl.1).2
  have hV_pos := extendedGaussianRawVariance_pos q (l - 2 * q) q_pos
  have hub_l := (extendedGaussianRawVariance_mul_partitionFn_bounds_v16 l c ∅).2
  obtain ⟨hw_mono_b, _⟩ := gaussWeight_and_partitionFn_Sge1_mono_v16 hl.2
  -- Monotonicity of centered second moment numerator from `l` to `yTilt yb`:
  set mu_l : ℝ := l - 2 * q
  set mu_b : ℝ := yTilt yb - 2 * q
  set c0 : ℝ := c - 2
  have hs_var : ∀ mu : ℝ,
      Summable (fun d : ℕ ↦ ((d : ℝ) - c0) ^ 2 * extendedGaussianNaturalTerm q mu d) := fun mu ↦ by
    have hs0 := summable_extendedGaussianNaturalTerm (lambda := mu) q_pos
    have hs1 := summable_extendedGaussianFirstMoment (lambda := mu) q_pos
    have hs2 := summable_extendedGaussianSecondMoment (lambda := mu) q_pos
    exact ((hs2.sub (hs1.mul_left (2 * c0))).add (hs0.mul_left (c0 ^ 2))).congr fun d ↦ by ring
  have hSl : 0 < Real.exp (2 * l - 2 * q) := Real.exp_pos _
  have hSb_eq : Real.exp (2 * yTilt yb - 2 * q) = yb ^ 2 / 2 := by
    unfold yTilt q
    rw [show 2 * (Real.log 2 / 2 + Real.log yb) - 2 * Real.log 2 =
      2 * Real.log yb - Real.log 2 by ring, Real.exp_sub,
      show (2 : ℝ) * Real.log yb = ((2 : ℕ) : ℝ) * Real.log yb by norm_num,
      Real.exp_nat_mul, Real.exp_log hyb, Real.exp_log two_pos]
  have hw_exc : ∀ x : ℝ,
      Real.exp (2 * x - 2 * q) * extendedGaussianExceptionalAtom q (x - 2 * q) = gaussWeight x 1 := by
    intro x; unfold extendedGaussianExceptionalAtom gaussWeight q
    rw [← Real.exp_add]; push_cast; congr 1; ring
  have hw_nat : ∀ (x : ℝ) (d : ℕ),
      Real.exp (2 * x - 2 * q) * extendedGaussianNaturalTerm q (x - 2 * q) d =
        gaussWeight x ((d : ℤ) + 2) := by
    intro x d; unfold extendedGaussianNaturalTerm gaussWeight q
    rw [← Real.exp_add]; push_cast; congr 1; ring
  have hmono_num :
      Real.exp (2 * l - 2 * q) *
          ((-1 - c0) ^ 2 * extendedGaussianExceptionalAtom q mu_l +
            ∑' d : ℕ, ((d : ℝ) - c0) ^ 2 * extendedGaussianNaturalTerm q mu_l d) ≤
        (yb ^ 2 / 2) *
          ((-1 - c0) ^ 2 * extendedGaussianExceptionalAtom q mu_b +
            ∑' d : ℕ, ((d : ℝ) - c0) ^ 2 * extendedGaussianNaturalTerm q mu_b d) := by
    rw [← hSb_eq, mul_add, mul_add, ← tsum_mul_left, ← tsum_mul_left]
    refine add_le_add ?_ (Summable.tsum_le_tsum (fun d ↦ ?_)
      ((hs_var mu_l).mul_left _) ((hs_var mu_b).mul_left _))
    · rw [show Real.exp (2 * l - 2 * q) * ((-1 - c0) ^ 2 * extendedGaussianExceptionalAtom q mu_l) =
          (-1 - c0) ^ 2 * (Real.exp (2 * l - 2 * q) * extendedGaussianExceptionalAtom q mu_l) by ring,
        show Real.exp (2 * yTilt yb - 2 * q) * ((-1 - c0) ^ 2 * extendedGaussianExceptionalAtom q mu_b) =
          (-1 - c0) ^ 2 * (Real.exp (2 * yTilt yb - 2 * q) * extendedGaussianExceptionalAtom q mu_b) by ring,
        hw_exc l, hw_exc (yTilt yb)]
      exact mul_le_mul_of_nonneg_left (hw_mono_b 1 le_rfl) (sq_nonneg _)
    · rw [show Real.exp (2 * l - 2 * q) * (((d : ℝ) - c0) ^ 2 * extendedGaussianNaturalTerm q mu_l d) =
          ((d : ℝ) - c0) ^ 2 * (Real.exp (2 * l - 2 * q) * extendedGaussianNaturalTerm q mu_l d) by ring,
        show Real.exp (2 * yTilt yb - 2 * q) * (((d : ℝ) - c0) ^ 2 * extendedGaussianNaturalTerm q mu_b d) =
          ((d : ℝ) - c0) ^ 2 * (Real.exp (2 * yTilt yb - 2 * q) * extendedGaussianNaturalTerm q mu_b d) by ring,
        hw_nat l d, hw_nat (yTilt yb) d]
      exact mul_le_mul_of_nonneg_left (hw_mono_b ((d : ℤ) + 2) (by omega)) (sq_nonneg _)
  -- Geometric tail at `mu_b` (`yb ≤ 16`, `c ∈ [0, 4]` => `c0 ∈ [-2, 2]`):
  have hmub_le5 : mu_b ≤ 5 * q / 2 := by dsimp [mu_b]; linarith [yTilt_le_nine_q_half hyb hyb16]
  have hexp_neg_six_q : Real.exp (-(6 * q)) = 1 / 64 := by
    rw [Real.exp_neg, show (6 : ℝ) * q = ((6 : ℕ) : ℝ) * Real.log 2 by unfold q; norm_num,
      Real.exp_nat_mul, Real.exp_log two_pos]; norm_num
  have hstep_sq : ∀ d : ℕ, 8 ≤ d →
      (((d + 1 : ℕ) : ℝ) - c0) ^ 2 * extendedGaussianNaturalTerm q mu_b (d + 1) ≤
        1 / 8 * (((d : ℝ) - c0) ^ 2 * extendedGaussianNaturalTerm q mu_b d) := by
    intro d hd
    have hterm_eq : extendedGaussianNaturalTerm q mu_b (d + 1) =
        Real.exp (mu_b - q / 2 * (2 * (d : ℝ) + 1)) * extendedGaussianNaturalTerm q mu_b d := by
      unfold extendedGaussianNaturalTerm; rw [← Real.exp_add]; push_cast; congr 1; ring
    have hdR : (8 : ℝ) ≤ d := by exact_mod_cast hd
    have h64 : Real.exp (mu_b - q / 2 * (2 * (d : ℝ) + 1)) ≤ 1 / 64 := by
      rw [← hexp_neg_six_q]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hdR q_pos.le])
    have hc0_hi : c0 ≤ 2 := by dsimp [c0]; linarith [hc.2]
    have hrat_sq : (((d + 1 : ℕ) : ℝ) - c0) ^ 2 * (1 / 64) ≤ 1 / 8 * ((d : ℝ) - c0) ^ 2 := by
      push_cast
      have h6 : 6 ≤ (d : ℝ) - c0 := by linarith
      nlinarith only [h6]
    rw [hterm_eq]
    calc (((d + 1 : ℕ) : ℝ) - c0) ^ 2 *
            (Real.exp (mu_b - q / 2 * (2 * (d : ℝ) + 1)) * extendedGaussianNaturalTerm q mu_b d)
        ≤ (((d + 1 : ℕ) : ℝ) - c0) ^ 2 * (1 / 64 * extendedGaussianNaturalTerm q mu_b d) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h64 (extendedGaussianNaturalTerm_pos q mu_b d).le)
            (sq_nonneg _)
      _ = ((((d + 1 : ℕ) : ℝ) - c0) ^ 2 * (1 / 64)) * extendedGaussianNaturalTerm q mu_b d := by ring
      _ ≤ (1 / 8 * ((d : ℝ) - c0) ^ 2) * extendedGaussianNaturalTerm q mu_b d :=
          mul_le_mul_of_nonneg_right hrat_sq (extendedGaussianNaturalTerm_pos q mu_b d).le
      _ = 1 / 8 * (((d : ℝ) - c0) ^ 2 * extendedGaussianNaturalTerm q mu_b d) := by ring
  have hgeom_sq : ∀ n : ℕ,
      (((n + 8 : ℕ) : ℝ) - c0) ^ 2 * extendedGaussianNaturalTerm q mu_b (n + 8) ≤
        (1 / 8 : ℝ) ^ n * (((8 : ℝ) - c0) ^ 2 * extendedGaussianNaturalTerm q mu_b 8) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n + 1 + 8 = (n + 8) + 1 by omega]
      exact (hstep_sq (n + 8) (by omega)).trans
        ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))
  have htail_sq :
      ∑' n : ℕ, (((n + 8 : ℕ) : ℝ) - c0) ^ 2 * extendedGaussianNaturalTerm q mu_b (n + 8) ≤
        8 / 7 * (((8 : ℝ) - c0) ^ 2 * extendedGaussianNaturalTerm q mu_b 8) := by
    calc ∑' n : ℕ, (((n + 8 : ℕ) : ℝ) - c0) ^ 2 * extendedGaussianNaturalTerm q mu_b (n + 8)
        ≤ ∑' n : ℕ, (1 / 8 : ℝ) ^ n * (((8 : ℝ) - c0) ^ 2 * extendedGaussianNaturalTerm q mu_b 8) :=
          Summable.tsum_le_tsum hgeom_sq ((summable_nat_add_iff 8).mpr (hs_var mu_b))
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
      _ = 8 / 7 * (((8 : ℝ) - c0) ^ 2 * extendedGaussianNaturalTerm q mu_b 8) := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)]
          ring
  obtain ⟨he, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := shifted_weights_nine_v16 hyb
  have hnum_le_ub :
      (yb ^ 2 / 2) *
          ((-1 - c0) ^ 2 * extendedGaussianExceptionalAtom q mu_b +
            ∑' d : ℕ, ((d : ℝ) - c0) ^ 2 * extendedGaussianNaturalTerm q mu_b d) ≤
        nineCenteredVarUbY_v16 yb c := by
    rw [← (hs_var mu_b).sum_add_tsum_nat_add 8, mul_add, mul_add, Finset.mul_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    have hmul_tail := mul_le_mul_of_nonneg_left htail_sq (by positivity : (0 : ℝ) ≤ yb ^ 2 / 2)
    push_cast at hmul_tail ⊢
    dsimp [mu_b, c0] at he h0 h1 h2 h3 h4 h5 h6 h7 h8 hmul_tail ⊢
    have rw_e : yb ^ 2 / 2 * ((-1 - (c - 2)) ^ 2 * extendedGaussianExceptionalAtom q (yTilt yb - 2 * q)) =
        (1 - c) ^ 2 * yb := by
      calc yb ^ 2 / 2 * ((-1 - (c - 2)) ^ 2 * extendedGaussianExceptionalAtom q (yTilt yb - 2 * q))
          = (1 - c) ^ 2 * (yb ^ 2 / 2 * extendedGaussianExceptionalAtom q (yTilt yb - 2 * q)) := by ring
        _ = (1 - c) ^ 2 * yb := by rw [he]
    have rw_0 : yb ^ 2 / 2 * (((0 : ℝ) - (c - 2)) ^ 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 0) =
        (2 - c) ^ 2 * (yb ^ 2 / 2) := by
      calc yb ^ 2 / 2 * (((0 : ℝ) - (c - 2)) ^ 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 0)
          = (2 - c) ^ 2 * (yb ^ 2 / 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 0) := by ring
        _ = (2 - c) ^ 2 * (yb ^ 2 / 2) := by rw [h0]
    have rw_1 : yb ^ 2 / 2 * (((1 : ℝ) - (c - 2)) ^ 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 1) =
        (3 - c) ^ 2 * (yb ^ 3 / 8) := by
      calc yb ^ 2 / 2 * (((1 : ℝ) - (c - 2)) ^ 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 1)
          = (3 - c) ^ 2 * (yb ^ 2 / 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 1) := by ring
        _ = (3 - c) ^ 2 * (yb ^ 3 / 8) := by rw [h1]
    have rw_2 : yb ^ 2 / 2 * (((2 : ℝ) - (c - 2)) ^ 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 2) =
        (4 - c) ^ 2 * (yb ^ 4 / 64) := by
      calc yb ^ 2 / 2 * (((2 : ℝ) - (c - 2)) ^ 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 2)
          = (4 - c) ^ 2 * (yb ^ 2 / 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 2) := by ring
        _ = (4 - c) ^ 2 * (yb ^ 4 / 64) := by rw [h2]
    have rw_3 : yb ^ 2 / 2 * (((3 : ℝ) - (c - 2)) ^ 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 3) =
        (5 - c) ^ 2 * (yb ^ 5 / 1024) := by
      calc yb ^ 2 / 2 * (((3 : ℝ) - (c - 2)) ^ 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 3)
          = (5 - c) ^ 2 * (yb ^ 2 / 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 3) := by ring
        _ = (5 - c) ^ 2 * (yb ^ 5 / 1024) := by rw [h3]
    have rw_4 : yb ^ 2 / 2 * (((4 : ℝ) - (c - 2)) ^ 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 4) =
        (6 - c) ^ 2 * (yb ^ 6 / 32768) := by
      calc yb ^ 2 / 2 * (((4 : ℝ) - (c - 2)) ^ 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 4)
          = (6 - c) ^ 2 * (yb ^ 2 / 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 4) := by ring
        _ = (6 - c) ^ 2 * (yb ^ 6 / 32768) := by rw [h4]
    have rw_5 : yb ^ 2 / 2 * (((5 : ℝ) - (c - 2)) ^ 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 5) =
        (7 - c) ^ 2 * (yb ^ 7 / 2097152) := by
      calc yb ^ 2 / 2 * (((5 : ℝ) - (c - 2)) ^ 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 5)
          = (7 - c) ^ 2 * (yb ^ 2 / 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 5) := by ring
        _ = (7 - c) ^ 2 * (yb ^ 7 / 2097152) := by rw [h5]
    have rw_6 : yb ^ 2 / 2 * (((6 : ℝ) - (c - 2)) ^ 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 6) =
        (8 - c) ^ 2 * (yb ^ 8 / 268435456) := by
      calc yb ^ 2 / 2 * (((6 : ℝ) - (c - 2)) ^ 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 6)
          = (8 - c) ^ 2 * (yb ^ 2 / 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 6) := by ring
        _ = (8 - c) ^ 2 * (yb ^ 8 / 268435456) := by rw [h6]
    have rw_7 : yb ^ 2 / 2 * (((7 : ℝ) - (c - 2)) ^ 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 7) =
        (9 - c) ^ 2 * (yb ^ 9 / 68719476736) := by
      calc yb ^ 2 / 2 * (((7 : ℝ) - (c - 2)) ^ 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 7)
          = (9 - c) ^ 2 * (yb ^ 2 / 2 * extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 7) := by ring
        _ = (9 - c) ^ 2 * (yb ^ 9 / 68719476736) := by rw [h7]
    have rw_8 : yb ^ 2 / 2 * (8 / 7 * (((8 : ℝ) - (c - 2)) ^ 2 *
          extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 8)) =
        8 / 7 * (10 - c) ^ 2 * (yb ^ 10 / 35184372088832) := by
      calc yb ^ 2 / 2 * (8 / 7 * (((8 : ℝ) - (c - 2)) ^ 2 *
              extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 8))
          = 8 / 7 * (10 - c) ^ 2 * (yb ^ 2 / 2 *
              extendedGaussianNaturalTerm q (yTilt yb - 2 * q) 8) := by ring
        _ = _ := by rw [h8]
    rw [rw_e, rw_0, rw_1, rw_2, rw_3, rw_4, rw_5, rw_6, rw_7]
    rw [rw_8] at hmul_tail
    unfold nineCenteredVarUbY_v16
    linarith
  rw [le_div_iff₀ hP9_pos]
  have h1 : extendedGaussianRawVariance q (l - 2 * q) * ninePartY_v16 ya ≤
      extendedGaussianRawVariance q (l - 2 * q) * partitionFn Sge1 l :=
    mul_le_mul_of_nonneg_left hZ_lo hV_pos.le
  exact h1.trans (hub_l.trans (hmono_num.trans hnum_le_ub))

private def nineBracketVarLbY_v16 (ya T_lo T_hi : ℝ) : ℝ :=
  (T_lo - 1) ^ 2 * ya + (T_lo - 2) ^ 2 * (ya ^ 2 / 2) +
    (if 3 ≤ T_lo then (T_lo - 3) ^ 2 else 0) * (ya ^ 3 / 8) +
    (if T_hi ≤ 4 then (4 - T_hi) ^ 2 else 0) * (ya ^ 4 / 64) +
    (5 - T_hi) ^ 2 * (ya ^ 5 / 1024) + (6 - T_hi) ^ 2 * (ya ^ 6 / 32768) +
    (7 - T_hi) ^ 2 * (ya ^ 7 / 2097152) + (8 - T_hi) ^ 2 * (ya ^ 8 / 268435456) +
    (9 - T_hi) ^ 2 * (ya ^ 9 / 68719476736)

private theorem sge1RawVariance_lb_of_yTilt_bracket_v16 {ya yb T_lo T_hi l : ℝ}
    (hya : 0 < ya) (hyb : 0 < yb) (hyb16 : yb ≤ 16)
    (hl : l ∈ Set.Icc (yTilt ya) (yTilt yb))
    (hT_range : 2 ≤ T_lo ∧ T_hi ≤ 4)
    (hM : 2 + extendedGaussianMean q (l - 2 * q) ∈ Set.Icc T_lo T_hi) :
    nineBracketVarLbY_v16 ya T_lo T_hi / sge1Bound9Y_v16 yb ≤
      extendedGaussianRawVariance q (l - 2 * q) := by
  have hU_pos : 0 < sge1Bound9Y_v16 yb := by
    have := sevenPartY_pos hyb; unfold sge1Bound9Y_v16 ninePartY_v16; positivity
  have hZ_ub : partitionFn Sge1 l ≤ sge1Bound9Y_v16 yb :=
    (gaussWeight_and_partitionFn_Sge1_mono_v16 hl.2).2.trans
      (partitionFn_Sge1_yTilt_bounds_v16 hyb hyb16).2
  obtain ⟨hw_mono_a, _⟩ := gaussWeight_and_partitionFn_Sge1_mono_v16 hl.1
  have hV_pos := extendedGaussianRawVariance_pos q (l - 2 * q) q_pos
  have hvar_ge := (extendedGaussianRawVariance_mul_partitionFn_bounds_v16 l 0 (Finset.range 8)).1
  set M : ℝ := 2 + extendedGaussianMean q (l - 2 * q)
  obtain ⟨hM_lo, hM_hi⟩ : T_lo ≤ M ∧ M ≤ T_hi := hM
  change ((1 - M) ^ 2 * gaussWeight l 1 +
      ∑ d ∈ Finset.range 8, (((d : ℝ) + 2 - M) ^ 2 * gaussWeight l ((d : ℤ) + 2))) ≤
    extendedGaussianRawVariance q (l - 2 * q) * partitionFn Sge1 l at hvar_ge
  clear_value M
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hvar_ge
  push_cast at hvar_ge
  obtain ⟨-, -, w1, w2, w3, w4, w5, w6, w7⟩ := weights_yTilt ya hya
  have w8 : gaussWeight (yTilt ya) 8 = ya ^ 8 / 268435456 := by
    rw [gaussWeight_yTilt ya hya 8 8 28 (by norm_num) (by norm_num)]; norm_num
  have w9 : gaussWeight (yTilt ya) 9 = ya ^ 9 / 68719476736 := by
    rw [gaussWeight_yTilt ya hya 9 9 36 (by norm_num) (by norm_num)]; norm_num
  have ht1 : (T_lo - 1) ^ 2 * ya ≤ (1 - M) ^ 2 * gaussWeight l 1 := by
    rw [← w1]
    exact mul_le_mul (by nlinarith only [hM_lo, hT_range.1]) (hw_mono_a 1 (by norm_num))
      (gaussWeight_pos _ _).le (sq_nonneg _)
  have ht2 : (T_lo - 2) ^ 2 * (ya ^ 2 / 2) ≤ (((0 : ℕ) : ℝ) + 2 - M) ^ 2 * gaussWeight l (((0 : ℕ) : ℤ) + 2) := by
    push_cast; rw [← w2]
    exact mul_le_mul (by nlinarith only [hM_lo, hT_range.1]) (hw_mono_a 2 (by norm_num))
      (gaussWeight_pos _ _).le (sq_nonneg _)
  have ht3 : (if 3 ≤ T_lo then (T_lo - 3) ^ 2 else 0) * (ya ^ 3 / 8) ≤
      (((1 : ℕ) : ℝ) + 2 - M) ^ 2 * gaussWeight l (((1 : ℕ) : ℤ) + 2) := by
    push_cast
    split_ifs with h3
    · rw [← w3]; exact mul_le_mul (by nlinarith only [hM_lo, h3]) (hw_mono_a 3 (by norm_num))
        (gaussWeight_pos _ _).le (sq_nonneg _)
    · rw [zero_mul]; exact mul_nonneg (sq_nonneg _) (gaussWeight_pos _ _).le
  have ht4 : (if T_hi ≤ 4 then (4 - T_hi) ^ 2 else 0) * (ya ^ 4 / 64) ≤
      (((2 : ℕ) : ℝ) + 2 - M) ^ 2 * gaussWeight l (((2 : ℕ) : ℤ) + 2) := by
    push_cast
    split_ifs with h4
    · rw [← w4]; exact mul_le_mul (by nlinarith only [hM_hi, h4]) (hw_mono_a 4 (by norm_num))
        (gaussWeight_pos _ _).le (sq_nonneg _)
    · rw [zero_mul]; exact mul_nonneg (sq_nonneg _) (gaussWeight_pos _ _).le
  have ht5 : (5 - T_hi) ^ 2 * (ya ^ 5 / 1024) ≤
      (((3 : ℕ) : ℝ) + 2 - M) ^ 2 * gaussWeight l (((3 : ℕ) : ℤ) + 2) := by
    push_cast; rw [← w5]
    exact mul_le_mul (by nlinarith only [hM_hi, hT_range.2]) (hw_mono_a 5 (by norm_num))
      (gaussWeight_pos _ _).le (sq_nonneg _)
  have ht6 : (6 - T_hi) ^ 2 * (ya ^ 6 / 32768) ≤
      (((4 : ℕ) : ℝ) + 2 - M) ^ 2 * gaussWeight l (((4 : ℕ) : ℤ) + 2) := by
    push_cast; rw [← w6]
    exact mul_le_mul (by nlinarith only [hM_hi, hT_range.2]) (hw_mono_a 6 (by norm_num))
      (gaussWeight_pos _ _).le (sq_nonneg _)
  have ht7 : (7 - T_hi) ^ 2 * (ya ^ 7 / 2097152) ≤
      (((5 : ℕ) : ℝ) + 2 - M) ^ 2 * gaussWeight l (((5 : ℕ) : ℤ) + 2) := by
    push_cast; rw [← w7]
    exact mul_le_mul (by nlinarith only [hM_hi, hT_range.2]) (hw_mono_a 7 (by norm_num))
      (gaussWeight_pos _ _).le (sq_nonneg _)
  have ht8 : (8 - T_hi) ^ 2 * (ya ^ 8 / 268435456) ≤
      (((6 : ℕ) : ℝ) + 2 - M) ^ 2 * gaussWeight l (((6 : ℕ) : ℤ) + 2) := by
    push_cast; rw [← w8]
    exact mul_le_mul (by nlinarith only [hM_hi, hT_range.2]) (hw_mono_a 8 (by norm_num))
      (gaussWeight_pos _ _).le (sq_nonneg _)
  have ht9 : (9 - T_hi) ^ 2 * (ya ^ 9 / 68719476736) ≤
      (((7 : ℕ) : ℝ) + 2 - M) ^ 2 * gaussWeight l (((7 : ℕ) : ℤ) + 2) := by
    push_cast; rw [← w9]
    exact mul_le_mul (by nlinarith only [hM_hi, hT_range.2]) (hw_mono_a 9 (by norm_num))
      (gaussWeight_pos _ _).le (sq_nonneg _)
  rw [div_le_iff₀ hU_pos]
  have hrhs := mul_le_mul_of_nonneg_left hZ_ub hV_pos.le
  unfold nineBracketVarLbY_v16
  linarith only [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, hvar_ge, hrhs]

/-!
## 2. Critical Curvature `κ₀`, Zero-Phase Singularity `κ_sing`, `C²((0, x₀)) \ C²((0, 1))`, and `[43/10, 9]` Sandwich
-/

private theorem p1Inf_and_capThresholdTheta_lt_1001_div_50000_v16 :
    (∀ {d₁ d₂ : ℝ}, d₁ < d₂ → d₂ ≤ 291 / 10000 → p1Inf d₁ < p1Inf d₂) ∧
    (∀ d ∈ Set.Icc (0 : ℝ) criticalPhaseX0,
      p1Inf d < 1001 / 50000 ∧ capThresholdTheta d < 1001 / 50000) := by
  obtain ⟨h2lo, _⟩ := two_div_log_two_bounds_d8_v16
  obtain ⟨⟨_, hx0_hi⟩, -, -, -⟩ := criticalPhaseX0_bounds_and_sign
  have hp_mono : ∀ {d₁ d₂ : ℝ}, d₁ < d₂ → d₂ ≤ 291 / 10000 → p1Inf d₁ < p1Inf d₂ := by
    intro d₁ d₂ hlt hd₂
    rw [p1Inf_eq_p1AtTilt, p1Inf_eq_p1AtTilt]
    apply strictAnti_p1AtTilt
    have ht1 : -1 < phaseTarget d₁ - 2 := by unfold phaseTarget; linarith
    have ht2 : -1 < phaseTarget d₂ - 2 := by unfold phaseTarget; linarith
    apply (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp
    rw [extendedGaussianMean_extendedGaussianTilt q_pos ht2,
      extendedGaussianMean_extendedGaussianTilt q_pos ht1]
    unfold phaseTarget; linarith
  have hp_0291 : p1Inf (291 / 10000) < 1001 / 50000 := by
    set y : ℝ := 10184 / 1000
    have hy : 0 < y := by dsimp [y]; norm_num
    obtain ⟨hPlb, _, _, hMub⟩ := sge1_bounds_at_yTilt_v16 hy (by dsimp [y]; norm_num)
    have hMlt : sge1MeanUb9Y_v16 y < phaseTarget (291 / 10000) := by
      have : sge1MeanUb9Y_v16 y < 1 + (288539008 / 100000000 : ℝ) - 291 / 10000 := by
        dsimp [y]; unfold sge1MeanUb9Y_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num
      unfold phaseTarget; linarith
    have ht0 : -1 < phaseTarget (291 / 10000) - 2 := by unfold phaseTarget; linarith
    have htilt_gt : yTilt y - 2 * q < extendedGaussianTilt q (phaseTarget (291 / 10000) - 2) := by
      apply (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp
      rw [extendedGaussianMean_extendedGaussianTilt q_pos ht0]
      exact (le_sub_iff_add_le.mpr hMub).trans_lt (sub_lt_sub_right hMlt 2)
    rw [p1Inf_eq_p1AtTilt]
    refine (strictAnti_p1AtTilt htilt_gt).trans ?_
    unfold p1AtTilt
    obtain ⟨he, -, -, -, -, -, -, -, -, -⟩ := shifted_weights_nine_v16 hy
    have hZpos := extendedGaussianPartition_pos q_pos (lambda := yTilt y - 2 * q)
    have hP9pos : 0 < ninePartY_v16 y := by dsimp [y]; unfold ninePartY_v16 sevenPartY; norm_num
    have hle_phi : extendedGaussianExceptionalAtom q (yTilt y - 2 * q) /
        extendedGaussianPartition q (yTilt y - 2 * q) ≤ y / ninePartY_v16 y := by
      rw [div_le_iff₀ hZpos, div_mul_eq_mul_div, le_div_iff₀ hP9pos]
      calc extendedGaussianExceptionalAtom q (yTilt y - 2 * q) * ninePartY_v16 y
          ≤ extendedGaussianExceptionalAtom q (yTilt y - 2 * q) *
              (y ^ 2 / 2 * extendedGaussianPartition q (yTilt y - 2 * q)) :=
              mul_le_mul_of_nonneg_left hPlb (extendedGaussianExceptionalAtom_pos q _).le
        _ = (y ^ 2 / 2 * extendedGaussianExceptionalAtom q (yTilt y - 2 * q)) *
              extendedGaussianPartition q (yTilt y - 2 * q) := by ring
        _ = y * extendedGaussianPartition q (yTilt y - 2 * q) := by rw [he]
    have hrat : y / ninePartY_v16 y < 1001 / 50000 := by
      dsimp [y]; unfold ninePartY_v16 sevenPartY; norm_num
    exact lt_of_le_of_lt hle_phi hrat
  refine ⟨hp_mono, fun d hd ↦ ?_⟩
  have hp_d : p1Inf d < 1001 / 50000 :=
    (hp_mono (lt_of_le_of_lt hd.2 hx0_hi) le_rfl).trans hp_0291
  refine ⟨hp_d, ?_⟩
  rcases eq_or_lt_of_le hd.2 with rfl | hlt_x0
  · rw [capThresholdTheta_x0_eq_p1Inf]; exact hp_d
  · exact (capThresholdTheta_lt_p1Inf_of_lt_x0 ⟨hd.1, hlt_x0⟩).trans hp_d

private theorem phiInfAux_deriv_sharp_bounds_v16 {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let g1 : ℝ → ℝ := fun x ↦ (-x - Real.log (1 - x)) / x ^ 2
    let g2 : ℝ → ℝ := fun x ↦ (x ^ 2 / (1 - x) + 2 * x + 2 * Real.log (1 - x)) / x ^ 3
    HasDerivAt phiInfAux (g1 p) p ∧
      1 / 2 + p / 3 < g1 p ∧
      g1 p < 1 / 2 + p / (3 * (1 - p)) ∧
      HasDerivAt g1 (g2 p) p ∧
      0 < g2 p ∧
      Real.log (1 - p) < -p - p ^ 2 / 2 - p ^ 3 / 3 ∧
      phiInfAux p < -1 + p / 2 + p ^ 2 / 2 := by
  intro g1 g2
  have hp0 : p ≠ 0 := hp.1.ne'
  have h1p : 1 - p ≠ 0 := by linarith [hp.2]
  have hd_1mp : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) p :=
    ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).congr_deriv (by ring)
  have hd_g : HasDerivAt phiInfAux (g1 p) p := by
    unfold phiInfAux
    exact ((hd_1mp.mul (hd_1mp.log h1p)).div (hasDerivAt_id p) hp0).congr_deriv
      (by dsimp [g1]; field_simp [hp0, h1p]; ring)
  -- `f_lo(x) := -x - log(1 - x) - x²/2 - x³/3` has `f_lo(0) = 0`, `f_lo'(x) = x³/(1 - x) > 0`
  have hlog_cubic : Real.log (1 - p) < -p - p ^ 2 / 2 - p ^ 3 / 3 := by
    let f_lo : ℝ → ℝ := fun x ↦ -x - Real.log (1 - x) - x ^ 2 / 2 - x ^ 3 / 3
    have hdf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f_lo (x ^ 3 / (1 - x)) x := by
      intro x hx
      have h1x : 1 - x ≠ 0 := by linarith [hx.2]
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
        ((hasDerivAt_const x 1).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      have hd3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x := by
        simpa using ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
      exact ((((hasDerivAt_id x).neg.sub (hd1.log h1x)).sub hd2).sub hd3).congr_deriv
        (by field_simp [h1x]; ring)
    have hcont : ContinuousOn f_lo (Set.Icc 0 p) := fun x hx ↦ by
      have h1x : 1 - x ≠ 0 := by linarith [hx.2, hp.2]
      exact ((((continuousAt_id.neg).sub ((continuousAt_const.sub continuousAt_id).log h1x)).sub
        ((continuousAt_id.pow 2).div_const 2)).sub
        ((continuousAt_id.pow 3).div_const 3)).continuousWithinAt
    have hpos : 0 < f_lo p := by
      have hf0 : f_lo 0 = 0 := by simp [f_lo]
      rw [← hf0]
      exact strictMonoOn_of_deriv_pos (convex_Icc 0 p) hcont (fun x hx ↦ by
        rw [interior_Icc] at hx
        have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 hp.2⟩
        rw [(hdf x hx01).deriv]
        exact div_pos (pow_pos hx01.1 3) (sub_pos.mpr hx01.2))
        ⟨le_rfl, hp.1.le⟩ ⟨hp.1.le, le_rfl⟩ hp.1
    dsimp [f_lo] at hpos; linarith
  have hg1_lo : 1 / 2 + p / 3 < g1 p := by
    dsimp [g1]; rw [lt_div_iff₀ (sq_pos_of_pos hp.1)]
    have : (1 / 2 + p / 3) * p ^ 2 = p ^ 2 / 2 + p ^ 3 / 3 := by ring
    linarith
  have hphi_hi : phiInfAux p < -1 + p / 2 + p ^ 2 / 2 := by
    have hlog_q : Real.log (1 - p) < -p - p ^ 2 / 2 := by
      have := pow_pos hp.1 3; linarith
    have hfac : 0 < (1 - p) / p := div_pos (sub_pos.mpr hp.2) hp.1
    unfold phiInfAux
    rw [mul_div_right_comm]
    calc (1 - p) / p * Real.log (1 - p)
        < (1 - p) / p * (-p - p ^ 2 / 2) := mul_lt_mul_of_pos_left hlog_q hfac
      _ = -1 + p / 2 + p ^ 2 / 2 := by field_simp [hp0]; ring
  -- `f_hi(x) := x²/2 + x³/(3(1-x)) + x + log(1-x)` has `f_hi(0)=0`, `f_hi'(x) = x³/(3(1-x)²) > 0`
  have hg1_hi : g1 p < 1 / 2 + p / (3 * (1 - p)) := by
    let f_hi : ℝ → ℝ := fun x ↦ x ^ 2 / 2 + x ^ 3 / (3 * (1 - x)) + x + Real.log (1 - x)
    have hdf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f_hi (x ^ 3 / (3 * (1 - x) ^ 2)) x := by
      intro x hx
      have h1x : 1 - x ≠ 0 := by linarith [hx.2]
      have h3x : 3 * (1 - x) ≠ 0 := by linarith [hx.2]
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
        ((hasDerivAt_const x 1).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      have hd_cub : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
        simpa using hasDerivAt_pow 3 x
      have hd_den : HasDerivAt (fun t : ℝ ↦ 3 * (1 - t)) (-3) x :=
        (hd1.const_mul 3).congr_deriv (by ring)
      exact (((hd2.add (hd_cub.div hd_den h3x)).add (hasDerivAt_id x)).add
        (hd1.log h1x)).congr_deriv (by field_simp [h1x]; ring)
    have hcont : ContinuousOn f_hi (Set.Icc 0 p) := fun x hx ↦ by
      have h1x : 1 - x ≠ 0 := by linarith [hx.2, hp.2]
      have h3x : 3 * (1 - x) ≠ 0 := by linarith [hx.2, hp.2]
      exact ((((continuousAt_id.pow 2).div_const 2).add
        ((continuousAt_id.pow 3).div (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) h3x)).add
        continuousAt_id |>.add ((continuousAt_const.sub continuousAt_id).log h1x)).continuousWithinAt
    have hpos : 0 < f_hi p := by
      have hf0 : f_hi 0 = 0 := by simp [f_hi]
      rw [← hf0]
      exact strictMonoOn_of_deriv_pos (convex_Icc 0 p) hcont (fun x hx ↦ by
        rw [interior_Icc] at hx
        have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 hp.2⟩
        rw [(hdf x hx01).deriv]
        exact div_pos (pow_pos hx01.1 3) (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hx01.2))))
        ⟨le_rfl, hp.1.le⟩ ⟨hp.1.le, le_rfl⟩ hp.1
    dsimp [g1]; rw [div_lt_iff₀ (sq_pos_of_pos hp.1)]
    dsimp [f_hi] at hpos
    calc -p - Real.log (1 - p) < p ^ 2 / 2 + p ^ 3 / (3 * (1 - p)) := by linarith
      _ = (1 / 2 + p / (3 * (1 - p))) * p ^ 2 := by field_simp [h1p]
  have hd_g1 : HasDerivAt g1 (g2 p) p := by
    have hd_num : HasDerivAt (fun t : ℝ ↦ -t - Real.log (1 - t)) (-1 - (-1) / (1 - p)) p :=
      (hasDerivAt_id p).neg.sub (hd_1mp.log h1p)
    have hd_den : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * p) p := by simpa using hasDerivAt_pow 2 p
    exact (hd_num.div hd_den (pow_ne_zero 2 hp0)).congr_deriv
      (by dsimp [g2]; field_simp [hp0, h1p]; ring)
  have hg2_pos : 0 < g2 p := by
    let k₃ : ℝ → ℝ := fun x ↦ x ^ 2 / (1 - x) + 2 * x + 2 * Real.log (1 - x)
    have hdk3 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt k₃ (x ^ 2 / (1 - x) ^ 2) x := by
      intro x hx
      have h1x : 1 - x ≠ 0 := by linarith [hx.2]
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
        ((hasDerivAt_const x 1).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      exact (((hd_sq.div hd1 h1x).add ((hasDerivAt_id x).const_mul 2)).add
        ((hd1.log h1x).const_mul 2)).congr_deriv (by field_simp [h1x]; ring)
    have hcont3 : ContinuousOn k₃ (Set.Icc 0 p) := fun x hx ↦ by
      have h1x : 1 - x ≠ 0 := by linarith [hx.2, hp.2]
      exact (((continuousAt_id.pow 2).div (continuousAt_const.sub continuousAt_id) h1x).add
        (continuousAt_const.mul continuousAt_id) |>.add
        (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).log h1x))).continuousWithinAt
    have hpos3 : 0 < k₃ p := by
      have hk0 : k₃ 0 = 0 := by simp [k₃]
      rw [← hk0]
      exact strictMonoOn_of_deriv_pos (convex_Icc 0 p) hcont3 (fun x hx ↦ by
        rw [interior_Icc] at hx
        have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 hp.2⟩
        rw [(hdk3 x hx01).deriv]
        exact div_pos (sq_pos_of_pos hx01.1) (sq_pos_of_pos (sub_pos.mpr hx01.2)))
        ⟨le_rfl, hp.1.le⟩ ⟨hp.1.le, le_rfl⟩ hp.1
    dsimp [g2]; exact div_pos hpos3 (pow_pos hp.1 3)
  exact ⟨hd_g, hg1_lo, hg1_hi, hd_g1, hg2_pos, hlog_cubic, hphi_hi⟩

private theorem continuous_extendedGaussianRawVariance_q_v16 :
    Continuous (extendedGaussianRawVariance q) := by
  rw [continuous_iff_continuousAt]
  intro x
  set M : ℝ := |x| + 1
  exact (continuousOn_extendedGaussianRawVariance_Icc q M q_pos x
    ⟨by dsimp [M]; linarith [neg_abs_le x], by dsimp [M]; linarith [le_abs_self x]⟩).continuousAt
    (Icc_mem_nhds (by dsimp [M]; linarith [neg_abs_le x]) (by dsimp [M]; linarith [le_abs_self x]))

private theorem hasDerivAt_sge1Tilt_v16 {u : ℝ} (hu : 1 < u) :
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

private theorem continuousOn_sge1Tilt_v16 : ContinuousOn sge1Tilt (Set.Ioi (1 : ℝ)) :=
  fun _ hu ↦ (hasDerivAt_sge1Tilt_v16 hu).continuousAt.continuousWithinAt

private theorem hasDerivAt_partitionFn_Sge1_v16 (l : ℝ) :
    HasDerivAt (partitionFn Sge1)
      ((2 + extendedGaussianMean q (l - 2 * q)) * partitionFn Sge1 l) l := by
  have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x - 2 * q))
      (2 * Real.exp (2 * l - 2 * q)) l :=
    ((((hasDerivAt_id l).const_mul (2 : ℝ)).sub
      (hasDerivAt_const l (2 * q))).congr_deriv (by ring)).exp.congr_deriv (mul_comm _ _)
  have hsub : HasDerivAt (fun x : ℝ ↦ x - 2 * q) 1 l :=
    ((hasDerivAt_id l).sub (hasDerivAt_const l (2 * q))).congr_deriv (by ring)
  have hd_ext : HasDerivAt (fun x : ℝ ↦ extendedGaussianPartition q (x - 2 * q))
      (extendedGaussianFirstNumerator q (l - 2 * q)) l :=
    (show HasDerivAt ((extendedGaussianPartition q) ∘ (fun x : ℝ ↦ x - 2 * q)) _ l from
      HasDerivAt.comp l (hasDerivAt_extendedGaussianPartition q (l - 2 * q) q_pos) hsub).congr_deriv
      (mul_one _)
  refine ((hd_exp.mul hd_ext).congr_of_eventuallyEq
    (Eventually.of_forall partitionFn_Sge1_eq_shift_extendedGaussian)).congr_deriv ?_
  rw [partitionFn_Sge1_eq_shift_extendedGaussian l]; unfold extendedGaussianMean
  field_simp [extendedGaussianPartition_ne_zero (lambda := l - 2 * q) q_pos]

private theorem partitionFn_Sge1_recurrence_v16 (l : ℝ) :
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
      have h1_mem : (1 : ℤ) ∈ Sge1 := show (1 : ℤ) ≤ 1 from le_rfl
      have hn1 : (1 : ℤ) ∉ Sge1 \ {1} := fun h ↦ h.2 rfl
      rw [Set.indicator_of_mem h1_mem, Set.indicator_of_mem (Set.mem_singleton 1),
        Set.indicator_of_notMem hn1, add_zero]
    · by_cases hiS : i ∈ Sge1
      · have hdiff : i ∈ Sge1 \ {1} := ⟨hiS, hi1⟩; simp [hiS, hi1, hdiff]
      · have hndiff : i ∉ Sge1 \ {1} := fun h ↦ hiS h.1; simp [hiS, hi1, hndiff]
  have hts1 : (∑' x : ℤ, ({1} : Set ℤ).indicator (gaussWeight l) x) = gaussWeight l 1 := by
    rw [(hasSum_single (1 : ℤ)
      (fun b hb ↦ Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hb) _)).tsum_eq,
      Set.indicator_of_mem (Set.mem_singleton (1 : ℤ)) _]
  have hsplit : partitionFn Sge1 l = gaussWeight l 1 + partitionFn (Sge1 \ {1}) l := by
    unfold partitionFn
    rw [tsum_subtype Sge1 (gaussWeight l), tsum_subtype (Sge1 \ {1}) (gaussWeight l)]
    simp_rw [hpt]; rw [(hs1.hasSum.add hs2.hasSum).tsum_eq, hts1]
  have hdiff_eq : Sge1 \ {1} = shiftSupportOne Sge1 := by
    ext j; simp only [shiftSupportOne, Sge1, Set.mem_setOf_eq, Set.mem_sdiff,
      Set.mem_singleton_iff]; omega
  have hw1 : gaussWeight l 1 = Real.exp (l - Real.log 2 / 2) := by
    unfold gaussWeight; push_cast; congr 1; ring
  rw [hsplit, hdiff_eq, partitionFn_shiftSupportOne Sge1 l, hw1]; ring

private theorem sge1Tilt_reduced_and_total_variance_v16 {T : ℝ} (hT : 2 < T) :
    let lam : ℝ := sge1Tilt T
    let p₁ : ℝ := gibbsProb Sge1 lam 1
    p₁ ∈ Set.Ioo (0 : ℝ) 1 ∧
      sge1Tilt ((T - 1) / (1 - p₁)) = lam - Real.log 2 ∧
      Real.log ((1 - p₁) / p₁) = Real.log (partitionFn Sge1 (lam - Real.log 2)) ∧
      extendedGaussianRawVariance q (lam - 2 * q) =
        (1 - p₁) * extendedGaussianRawVariance q ((lam - Real.log 2) - 2 * q) +
          (p₁ / (1 - p₁)) * (T - 1) ^ 2 := by
  intro lam p₁
  have hZ_pos : 0 < partitionFn Sge1 lam := by
    rw [partitionFn_Sge1_eq_shift_extendedGaussian]
    exact mul_pos (Real.exp_pos _) (extendedGaussianPartition_pos q_pos)
  have hZ_shift_pos : 0 < partitionFn Sge1 (lam - Real.log 2) := by
    rw [partitionFn_Sge1_eq_shift_extendedGaussian]
    exact mul_pos (Real.exp_pos _) (extendedGaussianPartition_pos q_pos)
  have hrec := partitionFn_Sge1_recurrence_v16 lam
  have hw1 : gaussWeight lam 1 = Real.exp (lam - Real.log 2 / 2) := by
    unfold gaussWeight; push_cast; congr 1; ring
  have hp₁_formula : p₁ = 1 / (1 + partitionFn Sge1 (lam - Real.log 2)) := by
    dsimp [p₁]; unfold gibbsProb; rw [hw1, hrec]
    field_simp [(Real.exp_pos _).ne', (by linarith : 1 + partitionFn Sge1 (lam - Real.log 2) ≠ 0)]
  have hp₁_mem : p₁ ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hp₁_formula]; exact ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hlog_ratio : Real.log ((1 - p₁) / p₁) = Real.log (partitionFn Sge1 (lam - Real.log 2)) := by
    congr 1; rw [hp₁_formula]
    field_simp [(by linarith : 1 + partitionFn Sge1 (lam - Real.log 2) ≠ 0)]; ring
  have h1mp₁_pos : 0 < 1 - p₁ := sub_pos.mpr hp₁_mem.2
  have hd_lhs := hasDerivAt_partitionFn_Sge1_v16 lam
  have hd_rhs :
      HasDerivAt (fun l : ℝ ↦ Real.exp (l - Real.log 2 / 2) * (1 + partitionFn Sge1 (l - Real.log 2)))
        (Real.exp (lam - Real.log 2 / 2) * (1 + partitionFn Sge1 (lam - Real.log 2)) +
          Real.exp (lam - Real.log 2 / 2) *
            ((2 + extendedGaussianMean q (lam - Real.log 2 - 2 * q)) *
              partitionFn Sge1 (lam - Real.log 2))) lam := by
    have hd1 : HasDerivAt (fun l : ℝ ↦ Real.exp (l - Real.log 2 / 2))
        (Real.exp (lam - Real.log 2 / 2)) lam :=
      (((hasDerivAt_id lam).sub (hasDerivAt_const lam (Real.log 2 / 2))).congr_deriv
        (by ring)).exp.congr_deriv (mul_one _)
    have hsh : HasDerivAt (fun l : ℝ ↦ l - Real.log 2) 1 lam :=
      ((hasDerivAt_id lam).sub (hasDerivAt_const lam (Real.log 2))).congr_deriv (by ring)
    have hcomp : HasDerivAt (fun l : ℝ ↦ partitionFn Sge1 (l - Real.log 2))
        ((2 + extendedGaussianMean q (lam - Real.log 2 - 2 * q)) *
          partitionFn Sge1 (lam - Real.log 2)) lam :=
      (show HasDerivAt ((partitionFn Sge1) ∘ (fun l : ℝ ↦ l - Real.log 2)) _ lam from
        HasDerivAt.comp lam (hasDerivAt_partitionFn_Sge1_v16 (lam - Real.log 2)) hsh).congr_deriv
        (mul_one _)
    exact (hd1.mul (((hasDerivAt_const lam (1 : ℝ)).add hcomp).congr_deriv (zero_add _))).congr_deriv
      (by simp only [Pi.add_apply])
  rw [← funext partitionFn_Sge1_recurrence_v16] at hd_rhs
  have heq_deriv := hd_lhs.unique hd_rhs
  have hmean_lam : 2 + extendedGaussianMean q (lam - 2 * q) = T := by
    have hl : lam - 2 * q = extendedGaussianTilt q (T - 2) := by dsimp [lam]; unfold sge1Tilt; ring
    rw [hl, extendedGaussianMean_extendedGaussianTilt q_pos (by linarith : -1 < T - 2)]; ring
  rw [hmean_lam, ← hrec] at heq_deriv
  have h1mp₁_Z :
      Real.exp (lam - Real.log 2 / 2) * partitionFn Sge1 (lam - Real.log 2) =
        (1 - p₁) * partitionFn Sge1 lam := by
    dsimp [p₁]; unfold gibbsProb; rw [hw1, sub_mul, div_mul_cancel₀ _ hZ_pos.ne', hrec]; ring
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
  have hsge1_red : sge1Tilt ((T - 1) / (1 - p₁)) = lam - Real.log 2 := by
    unfold sge1Tilt; rw [← htilt_eq]; dsimp [lam]; unfold sge1Tilt; ring
  refine ⟨hp₁_mem, hsge1_red, hlog_ratio, ?_⟩
  -- Total-variance identity via shift by `1` on `ℕ`:
  set mu : ℝ := lam - 2 * q
  set mup : ℝ := (lam - Real.log 2) - 2 * q
  have hmup_eq : mup = mu - q := by dsimp [mup, mu]; unfold q; ring
  set S1 : ℝ := Real.exp (mu - q / 2)
  have hS1_pos : 0 < S1 := Real.exp_pos _
  set e : ℝ := extendedGaussianExceptionalAtom q mu
  set ep : ℝ := extendedGaussianExceptionalAtom q mup
  set mp : ℝ := ∑' d : ℕ, extendedGaussianNaturalTerm q mup d
  set M1p : ℝ := ∑' d : ℕ, (d : ℝ) * extendedGaussianNaturalTerm q mup d
  set M2p : ℝ := ∑' d : ℕ, (d : ℝ) ^ 2 * extendedGaussianNaturalTerm q mup d
  have hs0 := summable_extendedGaussianNaturalTerm (lambda := mu) q_pos
  have hs1 := summable_extendedGaussianFirstMoment (lambda := mu) q_pos
  have hs2 := summable_extendedGaussianSecondMoment (lambda := mu) q_pos
  have hs0p := summable_extendedGaussianNaturalTerm (lambda := mup) q_pos
  have hs1p := summable_extendedGaussianFirstMoment (lambda := mup) q_pos
  have hs2p := summable_extendedGaussianSecondMoment (lambda := mup) q_pos
  have hnat0 : extendedGaussianNaturalTerm q mu 0 = S1 * ep := by
    dsimp [S1, ep]; rw [hmup_eq]
    unfold extendedGaussianNaturalTerm extendedGaussianExceptionalAtom
    rw [← Real.exp_add]; push_cast; congr 1; ring
  have hnat_succ : ∀ d : ℕ,
      extendedGaussianNaturalTerm q mu (d + 1) = S1 * extendedGaussianNaturalTerm q mup d := by
    intro d; dsimp [S1]; rw [hmup_eq]
    unfold extendedGaussianNaturalTerm; rw [← Real.exp_add]; push_cast; congr 1; ring
  have hm_eq : (∑' d : ℕ, extendedGaussianNaturalTerm q mu d) = S1 * (ep + mp) := by
    rw [← hs0.sum_add_tsum_nat_add 1, Finset.sum_range_one, hnat0]
    simp_rw [hnat_succ, tsum_mul_left]; dsimp [mp]; ring
  have hM1_eq : (∑' d : ℕ, (d : ℝ) * extendedGaussianNaturalTerm q mu d) = S1 * (M1p + mp) := by
    rw [← hs1.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    have h0 : ((0 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu 0 = 0 := by simp
    have htail : (∑' d : ℕ, ((d + 1 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (d + 1)) =
        S1 * (M1p + mp) := by
      have hcongr : (fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (d + 1)) =
          fun d : ℕ ↦ S1 * ((d : ℝ) * extendedGaussianNaturalTerm q mup d +
            extendedGaussianNaturalTerm q mup d) := by
        funext d; rw [hnat_succ d]; push_cast; ring
      rw [hcongr, tsum_mul_left, hs1p.tsum_add hs0p]
    rw [h0, zero_add, htail]
  have hM2_eq : (∑' d : ℕ, (d : ℝ) ^ 2 * extendedGaussianNaturalTerm q mu d) =
      S1 * (M2p + 2 * M1p + mp) := by
    rw [← hs2.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    have h0 : ((0 : ℕ) : ℝ) ^ 2 * extendedGaussianNaturalTerm q mu 0 = 0 := by simp
    have htail : (∑' d : ℕ, ((d + 1 : ℕ) : ℝ) ^ 2 * extendedGaussianNaturalTerm q mu (d + 1)) =
        S1 * (M2p + 2 * M1p + mp) := by
      have hcongr : (fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ) ^ 2 * extendedGaussianNaturalTerm q mu (d + 1)) =
          fun d : ℕ ↦ S1 * (((d : ℝ) ^ 2 * extendedGaussianNaturalTerm q mup d +
            2 * ((d : ℝ) * extendedGaussianNaturalTerm q mup d)) +
            extendedGaussianNaturalTerm q mup d) := by
        funext d; rw [hnat_succ d]; push_cast; ring
      rw [hcongr, tsum_mul_left, (hs2p.add (hs1p.mul_left 2)).tsum_add hs0p,
        hs2p.tsum_add (hs1p.mul_left 2), tsum_mul_left]
    rw [h0, zero_add, htail]
  have he_pos : 0 < e := extendedGaussianExceptionalAtom_pos q mu
  have hep_pos : 0 < ep := extendedGaussianExceptionalAtom_pos q mup
  have hmp_pos : 0 < mp := lt_of_lt_of_le zero_lt_one (one_le_tsum_extendedGaussianNaturalTerm q_pos)
  have hZp_pos : 0 < ep + mp := add_pos hep_pos hmp_pos
  have hZ_mu_pos : 0 < e + S1 * (ep + mp) := add_pos he_pos (mul_pos hS1_pos hZp_pos)
  have hp₁_e : p₁ = e / (e + S1 * (ep + mp)) := by
    have hp_eq : p₁ = p1AtTilt mu := by
      dsimp [p₁, lam, mu]
      have h1 := p1Inf_eq_p1AtTilt (1 + 2 / Real.log 2 - T)
      unfold p1Inf phaseTarget at h1
      have harg : 1 + 2 / Real.log 2 - (1 + 2 / Real.log 2 - T) = T := by ring
      rw [harg] at h1
      have hs : sge1Tilt T - 2 * q = extendedGaussianTilt q (T - 2) := by unfold sge1Tilt; ring
      rwa [← hs] at h1
    rw [hp_eq]; unfold p1AtTilt extendedGaussianPartition
    dsimp [e]; rw [hm_eq]
  have hT_e : T = 2 + (-e + S1 * (M1p + mp)) / (e + S1 * (ep + mp)) := by
    rw [← hmean_lam]; unfold extendedGaussianMean extendedGaussianFirstNumerator extendedGaussianPartition
    dsimp [mu, e]; rw [hm_eq, hM1_eq]
  change extendedGaussianRawVariance q mu =
    (1 - p₁) * extendedGaussianRawVariance q mup + (p₁ / (1 - p₁)) * (T - 1) ^ 2
  unfold extendedGaussianRawVariance extendedGaussianMean
    extendedGaussianSecondNumerator extendedGaussianFirstNumerator extendedGaussianPartition
  change (e + ∑' d : ℕ, (d : ℝ) ^ 2 * extendedGaussianNaturalTerm q mu d) /
      (e + ∑' d : ℕ, extendedGaussianNaturalTerm q mu d) -
    ((-e + ∑' d : ℕ, (d : ℝ) * extendedGaussianNaturalTerm q mu d) /
      (e + ∑' d : ℕ, extendedGaussianNaturalTerm q mu d)) ^ 2 =
    (1 - p₁) * ((ep + M2p) / (ep + mp) - ((-ep + M1p) / (ep + mp)) ^ 2) +
      (p₁ / (1 - p₁)) * (T - 1) ^ 2
  rw [hm_eq, hM1_eq, hM2_eq, hp₁_e, hT_e]
  have h1m_ne : 1 - e / (e + S1 * (ep + mp)) ≠ 0 := by
    rw [← hp₁_e]; exact h1mp₁_pos.ne'
  field_simp [hZ_mu_pos.ne', hZp_pos.ne', h1m_ne, hS1_pos.ne']
  ring

private theorem hasDerivAt_phiInf_v16 {d : ℝ} (hd : d ≤ 1) :
    let g1 : ℝ → ℝ := fun x ↦ (-x - Real.log (1 - x)) / x ^ 2
    let p₁ : ℝ := p1Inf d
    let V : ℝ := extendedGaussianRawVariance q (sge1Tilt (phaseTarget d) - 2 * q)
    HasDerivAt phiInf (g1 p₁ * p₁ * (phaseTarget d - 1) / V - Real.log 2 / 2) d := by
  intro g1 p₁ V
  obtain ⟨h2lo, _⟩ := two_div_log_two_bounds_d8_v16
  have hT_gt2 : 2 < phaseTarget d := by unfold phaseTarget; linarith
  have hd_T : HasDerivAt phaseTarget (-1) d := by
    unfold phaseTarget; exact ((hasDerivAt_const d _).sub (hasDerivAt_id d)).congr_deriv (by ring)
  have hd_tilt : HasDerivAt (fun x : ℝ ↦ extendedGaussianTilt q (phaseTarget x - 2))
      (-1 / V) d := by
    have hd_lam : HasDerivAt (fun x : ℝ ↦ sge1Tilt (phaseTarget x)) (-1 / V) d :=
      (show HasDerivAt (sge1Tilt ∘ phaseTarget) _ d from
        HasDerivAt.comp d (hasDerivAt_sge1Tilt_v16 (by linarith : 1 < phaseTarget d)) hd_T).congr_deriv
        (by dsimp [V]; ring)
    exact (hd_lam.sub (hasDerivAt_const d (2 * q))).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply]; unfold sge1Tilt; ring) |>.congr_deriv (sub_zero _)
  set mu : ℝ := extendedGaussianTilt q (phaseTarget d - 2)
  have hmean_mu : extendedGaussianMean q mu + 1 = phaseTarget d - 1 := by
    dsimp [mu]; rw [extendedGaussianMean_extendedGaussianTilt q_pos (by linarith : -1 < phaseTarget d - 2)]; ring
  have hd_p1_at : HasDerivAt p1AtTilt (-p1AtTilt mu * (phaseTarget d - 1)) mu := by
    have he : HasDerivAt (extendedGaussianExceptionalAtom q)
        (-extendedGaussianExceptionalAtom q mu) mu := by
      unfold extendedGaussianExceptionalAtom
      simpa only [Pi.neg_apply, id_eq, mul_neg, mul_one] using
        (((hasDerivAt_id mu).neg.sub_const (q / 2)).exp)
    have hZ := hasDerivAt_extendedGaussianPartition q mu q_pos
    have hZpos := extendedGaussianPartition_pos q_pos (lambda := mu)
    refine (he.div hZ hZpos.ne').congr_deriv ?_
    rw [← hmean_mu]; unfold p1AtTilt extendedGaussianMean
    field_simp [hZpos.ne']; ring
  have hp1_eq : p₁ = p1AtTilt mu := p1Inf_eq_p1AtTilt d
  have hp1_ioo : p₁ ∈ Set.Ioo (0 : ℝ) 1 := hp1_eq ▸ p1AtTilt_mem_Ioo mu
  have hd_p1 : HasDerivAt p1Inf (p₁ * (phaseTarget d - 1) / V) d := by
    have hc : HasDerivAt (p1AtTilt ∘ fun x ↦ extendedGaussianTilt q (phaseTarget x - 2))
        ((-p1AtTilt mu * (phaseTarget d - 1)) * (-1 / V)) d :=
      HasDerivAt.comp d hd_p1_at hd_tilt
    exact ((show HasDerivAt (fun x ↦ p1AtTilt (extendedGaussianTilt q (phaseTarget x - 2))) _ d from hc).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ p1Inf_eq_p1AtTilt x)).congr_deriv
      (by rw [← hp1_eq]; ring)
  obtain ⟨hd_g, _, _, _, _, _, _⟩ := phiInfAux_deriv_sharp_bounds_v16 hp1_ioo
  have hd_g_comp : HasDerivAt (fun x ↦ phiInfAux (p1Inf x))
      (g1 p₁ * (p₁ * (phaseTarget d - 1) / V)) d :=
    show HasDerivAt (phiInfAux ∘ p1Inf) _ d from HasDerivAt.comp d hd_g hd_p1
  have hd_lin : HasDerivAt (fun x ↦ Real.log 2 / 2 * (phaseTarget x - 1)) (-Real.log 2 / 2) d :=
    ((hd_T.sub (hasDerivAt_const d 1)).const_mul (Real.log 2 / 2)).congr_deriv (by ring)
  unfold phiInf
  exact (hd_g_comp.add hd_lin).congr_deriv (by ring)

private abbrev F_star_v16 (d : ℝ) : ℝ :=
  if d ≤ criticalPhaseX0 then
    cappedDualValue Sge1 (capThresholdTheta d) (phaseTarget d)
  else
    dualValue Sge1 (phaseTarget d)

private abbrev Psi_v16 (d : ℝ) : ℝ :=
  (dualValue Sge1 (phaseTarget d) - F_star_v16 d) / (4 * Real.log 2)

private abbrev g1_v16 (x : ℝ) : ℝ := (-x - Real.log (1 - x)) / x ^ 2

private abbrev g2_v16 (x : ℝ) : ℝ := (x ^ 2 / (1 - x) + 2 * x + 2 * Real.log (1 - x)) / x ^ 3

private abbrev θ1_fn_v16 (x : ℝ) : ℝ := (Real.log 2 / 2) / g1_v16 (capThresholdTheta x)

private abbrev θ2_fn_v16 (x : ℝ) : ℝ :=
  -(Real.log 2 / 2) * g2_v16 (capThresholdTheta x) * θ1_fn_v16 x /
    (g1_v16 (capThresholdTheta x)) ^ 2

private abbrev u_fn_v16 (x : ℝ) : ℝ := (phaseTarget x - 1) / (1 - capThresholdTheta x)

private abbrev u1_fn_v16 (x : ℝ) : ℝ :=
  (θ1_fn_v16 x * u_fn_v16 x - 1) / (1 - capThresholdTheta x)

private abbrev Psi1_v16 (x : ℝ) : ℝ :=
  ((sge1Tilt (phaseTarget x) - (sge1Tilt (u_fn_v16 x) + Real.log 2)) -
      θ1_fn_v16 x * (Real.log ((1 - capThresholdTheta x) / capThresholdTheta x) -
        Real.log (partitionFn Sge1 (sge1Tilt (u_fn_v16 x))))) /
    (4 * Real.log 2)

private abbrev Psi2_v16 (x : ℝ) : ℝ :=
  ((θ1_fn_v16 x) ^ 2 / (capThresholdTheta x * (1 - capThresholdTheta x)) -
      1 / extendedGaussianRawVariance q (sge1Tilt (phaseTarget x) - 2 * q) +
      (1 - capThresholdTheta x) * (u1_fn_v16 x) ^ 2 /
        extendedGaussianRawVariance q (sge1Tilt (u_fn_v16 x) - 2 * q) -
      θ2_fn_v16 x * (Real.log ((1 - capThresholdTheta x) / capThresholdTheta x) -
        Real.log (partitionFn Sge1 (sge1Tilt (u_fn_v16 x))))) /
    (4 * Real.log 2)

private theorem hasDerivAt_capThresholdTheta_v16 {d : ℝ}
    (hd : d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0) :
    capThresholdTheta d ∈ Set.Ioo (0 : ℝ) (1001 / 50000) ∧
      HasDerivAt capThresholdTheta (θ1_fn_v16 d) d ∧
      Real.log 2 * (1 - capThresholdTheta d) < θ1_fn_v16 d ∧
      θ1_fn_v16 d < Real.log 2 ∧
      HasDerivAt θ1_fn_v16 (θ2_fn_v16 d) d ∧
      θ2_fn_v16 d < 0 := by
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set θ : ℝ := capThresholdTheta d
  obtain ⟨⟨hth_lo, _⟩, -, -⟩ := capThresholdTheta_pos_spec ⟨hd.1, hd.2.le⟩
  have hθ_pos : 0 < θ := lt_trans (mul_pos (half_pos hq_pos) hd.1) hth_lo
  have hθ_hi : θ < 1001 / 50000 :=
    (p1Inf_and_capThresholdTheta_lt_1001_div_50000_v16.2 d ⟨hd.1.le, hd.2.le⟩).2
  have hθ_ioo1 : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hθ_pos, by linarith⟩
  obtain ⟨hd_g, hg1_lo, hg1_hi, hd_g1, hg2_pos, _, _⟩ := phiInfAux_deriv_sharp_bounds_v16 hθ_ioo1
  have hg1_pos : 0 < g1_v16 θ := lt_trans (by positivity : (0 : ℝ) < 1 / 2 + θ / 3) hg1_lo
  have hd_θ : HasDerivAt capThresholdTheta (θ1_fn_v16 d) d := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    set ε₁ : ℝ := min (g1_v16 θ / 2) (c * (g1_v16 θ) ^ 2 / Real.log 2)
    have hε₁_pos : 0 < ε₁ := lt_min (half_pos hg1_pos) (by positivity)
    have hg_little := (hasDerivAt_iff_isLittleO.mp hd_g).bound hε₁_pos
    have hcont_th : ContinuousAt capThresholdTheta d :=
      (continuousOn_capThresholdTheta d ⟨hd.1.le, hd.2.le⟩).continuousAt (Icc_mem_nhds hd.1 hd.2)
    have hnear : ∀ᶠ d' : ℝ in nhds d,
        d' ∈ Set.Ioo (0 : ℝ) criticalPhaseX0 ∧
        ‖phiInfAux (capThresholdTheta d') - phiInfAux θ - (capThresholdTheta d' - θ) • g1_v16 θ‖ ≤
          ε₁ * ‖capThresholdTheta d' - θ‖ :=
      ((eventually_gt_nhds hd.1).and (eventually_lt_nhds hd.2)).and
        (hcont_th.tendsto.eventually hg_little)
    filter_upwards [hnear] with d' ⟨hd'_mem, herr⟩
    simp only [smul_eq_mul, Real.norm_eq_abs] at herr ⊢
    set θ_d' : ℝ := capThresholdTheta d'
    have hdiff_g : phiInfAux θ_d' - phiInfAux θ = (Real.log 2 / 2) * (d' - d) := by
      have h1 := phiInfAux_capThresholdTheta_add_target ⟨hd'_mem.1, hd'_mem.2.le⟩ d
      have h2 := phiInfAux_capThresholdTheta_add_target ⟨hd.1, hd.2.le⟩ d
      rw [sub_self, mul_zero] at h2; dsimp [θ_d', θ]; linarith
    rw [hdiff_g] at herr
    have hrev : g1_v16 θ * |θ_d' - θ| - |(Real.log 2 / 2) * (d' - d)| ≤
        |(Real.log 2 / 2) * (d' - d) - (θ_d' - θ) * g1_v16 θ| := by
      have h := abs_sub_abs_le_abs_sub ((θ_d' - θ) * g1_v16 θ) ((Real.log 2 / 2) * (d' - d))
      rwa [abs_sub_comm, abs_mul, abs_of_pos hg1_pos, mul_comm] at h
    have hlip_raw : (g1_v16 θ / 2) * |θ_d' - θ| ≤ (Real.log 2 / 2) * |d' - d| := by
      have habs_rhs : |(Real.log 2 / 2) * (d' - d)| = (Real.log 2 / 2) * |d' - d| := by
        rw [abs_mul, abs_of_pos (half_pos hq_pos)]
      have hm_e : ε₁ * |θ_d' - θ| ≤ (g1_v16 θ / 2) * |θ_d' - θ| :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      linarith
    have hlip : |θ_d' - θ| ≤ (Real.log 2 / g1_v16 θ) * |d' - d| := by
      rw [← le_div_iff₀' (half_pos hg1_pos)] at hlip_raw
      exact hlip_raw.trans_eq (by field_simp [hg1_pos.ne'])
    have halg : θ_d' - θ - (d' - d) * θ1_fn_v16 d =
        -((Real.log 2 / 2 * (d' - d) - (θ_d' - θ) * g1_v16 θ) / g1_v16 θ) := by
      have hg1_ne : g1_v16 θ ≠ 0 := hg1_pos.ne'
      change θ_d' - θ - (d' - d) * ((Real.log 2 / 2) / g1_v16 θ) = _
      generalize g1_v16 θ = G at hg1_ne ⊢
      field_simp [hg1_ne]; ring
    rw [halg, abs_neg, abs_div, abs_of_pos hg1_pos, div_le_iff₀ hg1_pos]
    calc |Real.log 2 / 2 * (d' - d) - (θ_d' - θ) * g1_v16 θ|
        ≤ ε₁ * |θ_d' - θ| := herr
      _ ≤ ε₁ * ((Real.log 2 / g1_v16 θ) * |d' - d|) := mul_le_mul_of_nonneg_left hlip hε₁_pos.le
      _ ≤ (c * (g1_v16 θ) ^ 2 / Real.log 2) * ((Real.log 2 / g1_v16 θ) * |d' - d|) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = c * |d' - d| * g1_v16 θ := by field_simp [hq_pos.ne', hg1_pos.ne']
  have h1mθ_pos : 0 < 1 - θ := by linarith
  have hg1_1m : g1_v16 θ < 1 / (2 * (1 - θ)) := by
    refine hg1_hi.trans ?_
    have : 1 / (2 * (1 - θ)) - (1 / 2 + θ / (3 * (1 - θ))) = θ / (6 * (1 - θ)) := by
      field_simp [h1mθ_pos.ne']; ring
    have hpos_diff : 0 < θ / (6 * (1 - θ)) := div_pos hθ_pos (by positivity)
    linarith
  have hlo_q : Real.log 2 * (1 - θ) < θ1_fn_v16 d := by
    unfold θ1_fn_v16; rw [lt_div_iff₀ hg1_pos]
    have hm := mul_lt_mul_of_pos_left hg1_1m (mul_pos hq_pos h1mθ_pos)
    rwa [show Real.log 2 * (1 - θ) * (1 / (2 * (1 - θ))) = Real.log 2 / 2 by
      field_simp [h1mθ_pos.ne']] at hm
  have hhi_q : θ1_fn_v16 d < Real.log 2 := by
    unfold θ1_fn_v16; rw [div_lt_iff₀ hg1_pos]
    have hhalf_lt : 1 / 2 < g1_v16 θ := lt_trans (by linarith : (1 / 2 : ℝ) < 1 / 2 + θ / 3) hg1_lo
    linarith [mul_lt_mul_of_pos_left hhalf_lt hq_pos]
  have hd_g1_comp : HasDerivAt (fun x : ℝ ↦ g1_v16 (capThresholdTheta x))
      (g2_v16 θ * θ1_fn_v16 d) d := by
    have hc0 : HasDerivAt (g1_v16 ∘ capThresholdTheta) _ d := HasDerivAt.comp d hd_g1 hd_θ
    exact show HasDerivAt (fun x : ℝ ↦ g1_v16 (capThresholdTheta x)) _ d from hc0
  have hd_θ1 : HasDerivAt θ1_fn_v16 (θ2_fn_v16 d) d := by
    have hg1_ne : g1_v16 (capThresholdTheta d) ≠ 0 := hg1_pos.ne'
    have h0 := (hasDerivAt_const d (Real.log 2 / 2)).div hd_g1_comp hg1_ne
    exact h0.congr_deriv (by unfold θ2_fn_v16; dsimp [θ]; field_simp [hg1_ne]; ring)
  have hθ1_pos : 0 < θ1_fn_v16 d := lt_trans (mul_pos hq_pos h1mθ_pos) hlo_q
  have hθ2_neg : θ2_fn_v16 d < 0 := by
    unfold θ2_fn_v16
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (half_pos hq_pos)) hg2_pos) hθ1_pos)
      (sq_pos_of_pos hg1_pos)
  exact ⟨⟨hθ_pos, hθ_hi⟩, hd_θ, hlo_q, hhi_q, hd_θ1, hθ2_neg⟩

private theorem hasDerivAt_dualValue_Sge1_v16 {T : ℝ} (hT : 1 < T) :
    HasDerivAt (dualValue Sge1) (-sge1Tilt T) T := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hcont : ContinuousAt sge1Tilt T := (continuousOn_sge1Tilt_v16 T hT).continuousAt (Ioi_mem_nhds hT)
  have hnear : ∀ᶠ T' : ℝ in nhds T, 1 < T' ∧ |sge1Tilt T' - sge1Tilt T| ≤ c :=
    (eventually_gt_nhds hT).and (hcont.tendsto.eventually (Metric.closedBall_mem_nhds _ hc))
  filter_upwards [hnear] with T' ⟨hT'_gt, hlt_c⟩
  simp only [smul_eq_mul, Real.norm_eq_abs]
  rw [dualValue_Sge1_eq_at_sge1Tilt hT'_gt, dualValue_Sge1_eq_at_sge1Tilt hT]
  have h1 := log_partitionFn_Sge1_sub_ge_at_tilt_v16 hT'_gt (sge1Tilt T)
  have h2 := log_partitionFn_Sge1_sub_ge_at_tilt_v16 hT (sge1Tilt T')
  have hhi_err : (Real.log (partitionFn Sge1 (sge1Tilt T')) - sge1Tilt T' * T') -
      (Real.log (partitionFn Sge1 (sge1Tilt T)) - sge1Tilt T * T) -
      (T' - T) * (-sge1Tilt T) ≤ 0 := by linarith
  have hlo_err : -(sge1Tilt T' - sge1Tilt T) * (T' - T) ≤
      (Real.log (partitionFn Sge1 (sge1Tilt T')) - sge1Tilt T' * T') -
      (Real.log (partitionFn Sge1 (sge1Tilt T)) - sge1Tilt T * T) -
      (T' - T) * (-sge1Tilt T) := by linarith
  have habs_prod : |-(sge1Tilt T' - sge1Tilt T) * (T' - T)| ≤ c * |T' - T| := by
    rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right hlt_c (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith [neg_abs_le (-(sge1Tilt T' - sge1Tilt T) * (T' - T)), habs_prod],
    by linarith [hhi_err, mul_nonneg hc.le (abs_nonneg (T' - T))]⟩

private theorem sge1RawVariance_high_band_bounds_v16 :
    (∀ d ∈ Set.Icc ((9 / 10 : ℝ) * criticalPhaseX0) criticalPhaseX0,
      (7 / 5 : ℝ) < extendedGaussianRawVariance q (sge1Tilt (phaseTarget d) - 2 * q) ∧
        extendedGaussianRawVariance q (sge1Tilt (u_fn_v16 d) - 2 * q) < 13 / 10) ∧
    (1411 / 1000 : ℝ) <
      extendedGaussianRawVariance q (sge1Tilt (phaseTarget criticalPhaseX0) - 2 * q) ∧
    extendedGaussianRawVariance q (sge1Tilt (phaseTarget criticalPhaseX0) - 2 * q) < 1417 / 1000 := by
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v16
  obtain ⟨⟨hx0_lo, hx0_hi⟩, -, -, -⟩ := criticalPhaseX0_bounds_and_sign
  have hqlo := Real.log_two_gt_d9
  -- Part A: `[(9/10) x₀, x₀]` bounds `V_lam > 7/5` and `V_μ < 13/10`
  have hband : ∀ d ∈ Set.Icc ((9 / 10 : ℝ) * criticalPhaseX0) criticalPhaseX0,
      (7 / 5 : ℝ) < extendedGaussianRawVariance q (sge1Tilt (phaseTarget d) - 2 * q) ∧
        extendedGaussianRawVariance q (sge1Tilt (u_fn_v16 d) - 2 * q) < 13 / 10 := by
    intro d hd
    have hd0 : 0 ≤ d := by linarith [hx0_lo, hd.1]
    set T : ℝ := phaseTarget d
    set T_lo : ℝ := 1 + 288539008 / 100000000 - 291 / 10000
    set T_hi : ℝ := 1 + 288539009 / 100000000 - (9 / 10 : ℝ) * (290 / 10000)
    have hT_mem : T ∈ Set.Icc T_lo T_hi := by
      dsimp [T, T_lo, T_hi]; unfold phaseTarget
      exact ⟨by linarith [hd.2, hx0_hi, h2lo], by linarith [hd.1, hx0_lo, h2hi]⟩
    set lam : ℝ := sge1Tilt T
    have hM_lam : 2 + extendedGaussianMean q (lam - 2 * q) = T := by
      have hl : lam - 2 * q = extendedGaussianTilt q (T - 2) := by dsimp [lam]; unfold sge1Tilt; ring
      rw [hl, extendedGaussianMean_extendedGaussianTilt q_pos (by dsimp [T_lo] at hT_mem; linarith [hT_mem.1])]; ring
    obtain ⟨_, _, _, hM_ya⟩ := sge1_bounds_at_yTilt_v16 (y := 1273 / 125) (by norm_num) (by norm_num)
    obtain ⟨_, _, hM_yb, _⟩ := sge1_bounds_at_yTilt_v16 (y := 1276 / 125) (by norm_num) (by norm_num)
    have hya_lt : sge1MeanUb9Y_v16 (1273 / 125) < T_lo := by
      dsimp [T_lo]; unfold sge1MeanUb9Y_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num
    have hyb_gt : T_hi < nineMeanY_v16 (1276 / 125) := by
      dsimp [T_hi]; unfold nineMeanY_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num
    have hlam_ge : yTilt (1273 / 125) ≤ lam := by
      have hlt : yTilt (1273 / 125) - 2 * q < lam - 2 * q := by
        apply (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp
        calc extendedGaussianMean q (yTilt (1273 / 125) - 2 * q)
            ≤ sge1MeanUb9Y_v16 (1273 / 125) - 2 := le_sub_iff_add_le.mpr hM_ya
          _ < T_lo - 2 := sub_lt_sub_right hya_lt 2
          _ ≤ T - 2 := sub_le_sub_right hT_mem.1 2
          _ = extendedGaussianMean q (lam - 2 * q) := by rw [← hM_lam]; ring
      linarith
    have hlam_le : lam ≤ yTilt (1276 / 125) := by
      have hlt : lam - 2 * q < yTilt (1276 / 125) - 2 * q := by
        apply (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp
        calc extendedGaussianMean q (lam - 2 * q)
            = T - 2 := by rw [← hM_lam]; ring
          _ ≤ T_hi - 2 := sub_le_sub_right hT_mem.2 2
          _ < nineMeanY_v16 (1276 / 125) - 2 := sub_lt_sub_right hyb_gt 2
          _ ≤ extendedGaussianMean q (yTilt (1276 / 125) - 2 * q) := sub_le_iff_le_add.mpr hM_yb
      linarith
    have hVlam_gt : (7 / 5 : ℝ) < extendedGaussianRawVariance q (lam - 2 * q) := by
      rcases le_total lam (yTilt (2549 / 250)) with hmid | hmid
      · have hlb := sge1RawVariance_lb_of_yTilt_bracket_v16 (by norm_num) (by norm_num) (by norm_num)
          ⟨hlam_ge, hmid⟩ ⟨by dsimp [T_lo]; norm_num, by dsimp [T_hi]; norm_num⟩ (hM_lam.symm ▸ hT_mem)
        have hrat : (7 / 5 : ℝ) < nineBracketVarLbY_v16 (1273 / 125) T_lo T_hi / sge1Bound9Y_v16 (2549 / 250) := by
          dsimp [T_lo, T_hi]
          unfold nineBracketVarLbY_v16 sge1Bound9Y_v16 ninePartY_v16 sevenPartY
          norm_num
        exact lt_of_lt_of_le hrat hlb
      · have hlb := sge1RawVariance_lb_of_yTilt_bracket_v16 (by norm_num) (by norm_num) (by norm_num)
          ⟨hmid, hlam_le⟩ ⟨by dsimp [T_lo]; norm_num, by dsimp [T_hi]; norm_num⟩ (hM_lam.symm ▸ hT_mem)
        have hrat : (7 / 5 : ℝ) < nineBracketVarLbY_v16 (2549 / 250) T_lo T_hi / sge1Bound9Y_v16 (1276 / 125) := by
          dsimp [T_lo, T_hi]
          unfold nineBracketVarLbY_v16 sge1Bound9Y_v16 ninePartY_v16 sevenPartY
          norm_num
        exact lt_of_lt_of_le hrat hlb
    -- Upper bound `V_μ < 13 / 10` via `[5063/1000, 1017/200, 5107/1000]`:
    set θ : ℝ := capThresholdTheta d
    have hθ_hi : θ < 1001 / 50000 :=
      (p1Inf_and_capThresholdTheta_lt_1001_div_50000_v16.2 d ⟨hd0, hd.2⟩).2
    have hθ_lo_bi := (capThresholdTheta_biLipschitz_bounds ⟨hd0, hd.2⟩).1
    set θ_lo : ℝ := (40 / 41 : ℝ) * 0.6931471803 * ((9 / 10 : ℝ) * (290 / 10000))
    have hθ_ge : θ_lo ≤ θ := by
      dsimp [θ_lo]
      have h1 : (40 / 41 : ℝ) * 0.6931471803 ≤ (40 / 41 : ℝ) * Real.log 2 := by linarith [hqlo]
      have h2 : (9 / 10 : ℝ) * (290 / 10000) ≤ d := by linarith [hd.1, hx0_lo]
      have hm : (40 / 41 : ℝ) * 0.6931471803 * ((9 / 10 : ℝ) * (290 / 10000)) ≤
          (40 / 41 : ℝ) * Real.log 2 * d :=
        mul_le_mul h1 h2 (by norm_num) (by positivity)
      exact hm.trans hθ_lo_bi
    set u : ℝ := u_fn_v16 d
    set u_lo : ℝ := (T_lo - 1) / (1 - θ_lo)
    set u_hi : ℝ := (T_hi - 1) / (1 - 1001 / 50000)
    have hu_lo : u_lo ≤ u := by
      dsimp [u, u_fn_v16, u_lo]
      have h1 : 0 < 1 - θ_lo := by dsimp [θ_lo]; norm_num
      have h2 : 0 < 1 - θ := by linarith [hθ_hi]
      rw [div_le_div_iff₀ h1 h2]
      have hT1 : T_lo - 1 ≤ T - 1 := by linarith [hT_mem.1]
      have hT1_nn : 0 ≤ T_lo - 1 := by dsimp [T_lo]; norm_num
      have hth1 : 1 - θ ≤ 1 - θ_lo := by linarith [hθ_ge]
      nlinarith
    have hu_hi : u ≤ u_hi := by
      dsimp [u, u_fn_v16, u_hi]
      exact div_le_div₀ (by dsimp [T_hi]; norm_num) (by linarith [hT_mem.2])
        (by norm_num) (by linarith [hθ_hi])
    set μ : ℝ := sge1Tilt u
    have hM_μ : 2 + extendedGaussianMean q (μ - 2 * q) = u := by
      have hl : μ - 2 * q = extendedGaussianTilt q (u - 2) := by dsimp [μ]; unfold sge1Tilt; ring
      have hu2 : 2 < u := lt_of_lt_of_le (by dsimp [u_lo, T_lo, θ_lo]; norm_num) hu_lo
      rw [hl, extendedGaussianMean_extendedGaussianTilt q_pos (by linarith : -1 < u - 2)]; ring
    obtain ⟨_, _, _, hM_za⟩ := sge1_bounds_at_yTilt_v16 (y := 5063 / 1000) (by norm_num) (by norm_num)
    obtain ⟨_, _, hM_zb, _⟩ := sge1_bounds_at_yTilt_v16 (y := 5107 / 1000) (by norm_num) (by norm_num)
    have hza_lt : sge1MeanUb9Y_v16 (5063 / 1000) < u_lo := by
      dsimp [u_lo, T_lo, θ_lo]; unfold sge1MeanUb9Y_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num
    have hzb_gt : u_hi < nineMeanY_v16 (5107 / 1000) := by
      dsimp [u_hi, T_hi]; unfold nineMeanY_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num
    have hμ_ge : yTilt (5063 / 1000) ≤ μ := by
      have hlt : yTilt (5063 / 1000) - 2 * q < μ - 2 * q := by
        apply (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp
        calc extendedGaussianMean q (yTilt (5063 / 1000) - 2 * q)
            ≤ sge1MeanUb9Y_v16 (5063 / 1000) - 2 := le_sub_iff_add_le.mpr hM_za
          _ < u_lo - 2 := sub_lt_sub_right hza_lt 2
          _ ≤ u - 2 := sub_le_sub_right hu_lo 2
          _ = extendedGaussianMean q (μ - 2 * q) := by rw [← hM_μ]; ring
      linarith
    have hμ_le : μ ≤ yTilt (5107 / 1000) := by
      have hlt : μ - 2 * q < yTilt (5107 / 1000) - 2 * q := by
        apply (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp
        calc extendedGaussianMean q (μ - 2 * q)
            = u - 2 := by rw [← hM_μ]; ring
          _ ≤ u_hi - 2 := sub_le_sub_right hu_hi 2
          _ < nineMeanY_v16 (5107 / 1000) - 2 := sub_lt_sub_right hzb_gt 2
          _ ≤ extendedGaussianMean q (yTilt (5107 / 1000) - 2 * q) := sub_le_iff_le_add.mpr hM_zb
      linarith
    have hVμ_lt : extendedGaussianRawVariance q (μ - 2 * q) < 13 / 10 := by
      rcases le_total μ (yTilt (1017 / 200)) with hmid | hmid
      · have hub := sge1RawVariance_ub_of_yTilt_bracket_v16 (c := 292 / 100)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨hμ_ge, hmid⟩
        have hrat : nineCenteredVarUbY_v16 (1017 / 200) (292 / 100) / ninePartY_v16 (5063 / 1000) < 13 / 10 := by
          unfold nineCenteredVarUbY_v16 ninePartY_v16 sevenPartY; norm_num
        exact lt_of_le_of_lt hub hrat
      · have hub := sge1RawVariance_ub_of_yTilt_bracket_v16 (c := 292 / 100)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨hmid, hμ_le⟩
        have hrat : nineCenteredVarUbY_v16 (5107 / 1000) (292 / 100) / ninePartY_v16 (1017 / 200) < 13 / 10 := by
          unfold nineCenteredVarUbY_v16 ninePartY_v16 sevenPartY; norm_num
        exact lt_of_le_of_lt hub hrat
    exact ⟨hVlam_gt, hVμ_lt⟩
  -- Part B: `1411/1000 < V₀ < 1417/1000` at `x₀` via `[1273/125, 2547/250]`:
  set Tx0 : ℝ := phaseTarget criticalPhaseX0
  set Tx0_lo : ℝ := 1 + 288539008 / 100000000 - 291 / 10000
  set Tx0_hi : ℝ := 1 + 288539009 / 100000000 - 290 / 10000
  have hTx0_mem : Tx0 ∈ Set.Icc Tx0_lo Tx0_hi := by
    dsimp [Tx0, Tx0_lo, Tx0_hi]; unfold phaseTarget
    exact ⟨by linarith [hx0_hi, h2lo], by linarith [hx0_lo, h2hi]⟩
  set lam0 : ℝ := sge1Tilt Tx0
  have hM_lam0 : 2 + extendedGaussianMean q (lam0 - 2 * q) = Tx0 := by
    have hl : lam0 - 2 * q = extendedGaussianTilt q (Tx0 - 2) := by dsimp [lam0]; unfold sge1Tilt; ring
    rw [hl, extendedGaussianMean_extendedGaussianTilt q_pos (by dsimp [Tx0_lo] at hTx0_mem; linarith [hTx0_mem.1])]; ring
  obtain ⟨_, _, _, hM0_ya⟩ := sge1_bounds_at_yTilt_v16 (y := 1273 / 125) (by norm_num) (by norm_num)
  obtain ⟨_, _, hM0_yb, _⟩ := sge1_bounds_at_yTilt_v16 (y := 2547 / 250) (by norm_num) (by norm_num)
  have hya0_lt : sge1MeanUb9Y_v16 (1273 / 125) < Tx0_lo := by
    dsimp [Tx0_lo]; unfold sge1MeanUb9Y_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num
  have hyb0_gt : Tx0_hi < nineMeanY_v16 (2547 / 250) := by
    dsimp [Tx0_hi]; unfold nineMeanY_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num
  have hlam0_icc : lam0 ∈ Set.Icc (yTilt (1273 / 125)) (yTilt (2547 / 250)) := by
    constructor
    · have hlt : yTilt (1273 / 125) - 2 * q < lam0 - 2 * q := by
        apply (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp
        calc extendedGaussianMean q (yTilt (1273 / 125) - 2 * q)
            ≤ sge1MeanUb9Y_v16 (1273 / 125) - 2 := le_sub_iff_add_le.mpr hM0_ya
          _ < Tx0_lo - 2 := sub_lt_sub_right hya0_lt 2
          _ ≤ Tx0 - 2 := sub_le_sub_right hTx0_mem.1 2
          _ = extendedGaussianMean q (lam0 - 2 * q) := by rw [← hM_lam0]; ring
      linarith
    · have hlt : lam0 - 2 * q < yTilt (2547 / 250) - 2 * q := by
        apply (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp
        calc extendedGaussianMean q (lam0 - 2 * q)
            = Tx0 - 2 := by rw [← hM_lam0]; ring
          _ ≤ Tx0_hi - 2 := sub_le_sub_right hTx0_mem.2 2
          _ < nineMeanY_v16 (2547 / 250) - 2 := sub_lt_sub_right hyb0_gt 2
          _ ≤ extendedGaussianMean q (yTilt (2547 / 250) - 2 * q) := sub_le_iff_le_add.mpr hM0_yb
      linarith
  have hV0_lo : (1411 / 1000 : ℝ) < extendedGaussianRawVariance q (lam0 - 2 * q) := by
    have hlb := sge1RawVariance_lb_of_yTilt_bracket_v16 (by norm_num) (by norm_num) (by norm_num)
      hlam0_icc ⟨by dsimp [Tx0_lo]; norm_num, by dsimp [Tx0_hi]; norm_num⟩ (hM_lam0.symm ▸ hTx0_mem)
    have hrat : (1411 / 1000 : ℝ) < nineBracketVarLbY_v16 (1273 / 125) Tx0_lo Tx0_hi / sge1Bound9Y_v16 (2547 / 250) := by
      dsimp [Tx0_lo, Tx0_hi]; unfold nineBracketVarLbY_v16 sge1Bound9Y_v16 ninePartY_v16 sevenPartY; norm_num
    exact lt_of_lt_of_le hrat hlb
  have hV0_hi : extendedGaussianRawVariance q (lam0 - 2 * q) < 1417 / 1000 := by
    have hub := sge1RawVariance_ub_of_yTilt_bracket_v16 (c := 3856 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam0_icc
    have hrat : nineCenteredVarUbY_v16 (2547 / 250) (3856 / 1000) / ninePartY_v16 (1273 / 125) < 1417 / 1000 := by
      unfold nineCenteredVarUbY_v16 ninePartY_v16 sevenPartY; norm_num
    exact lt_of_le_of_lt hub hrat
  exact ⟨hband, hV0_lo, hV0_hi⟩

private theorem sge1RawVariance_gt_three_quarters_on_reduced_v16 :
    ∀ ξ : ℝ, 2 + extendedGaussianMean q (ξ - 2 * q) ∈ Set.Icc (285 / 100 : ℝ) 3 →
      3 / 4 < extendedGaussianRawVariance q (ξ - 2 * q) := by
  intro ξ hM
  obtain ⟨_, _, _, hM_47⟩ := sge1_bounds_at_yTilt_v16 (y := 47 / 10) (by norm_num) (by norm_num)
  obtain ⟨_, _, hM_28, _⟩ := sge1_bounds_at_yTilt_v16 (y := 28 / 5) (by norm_num) (by norm_num)
  have h47_lt : sge1MeanUb9Y_v16 (47 / 10) < 285 / 100 := by
    unfold sge1MeanUb9Y_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num
  have h28_gt : (3 : ℝ) < nineMeanY_v16 (28 / 5) := by
    unfold nineMeanY_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num
  have hξ_ge : yTilt (47 / 10) ≤ ξ := by
    have hlt : yTilt (47 / 10) - 2 * q < ξ - 2 * q :=
      (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp (by linarith [hM_47, h47_lt, hM.1])
    linarith
  have hξ_le : ξ ≤ yTilt (28 / 5) := by
    have hlt : ξ - 2 * q < yTilt (28 / 5) - 2 * q :=
      (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp (by linarith [hM_28, h28_gt, hM.2])
    linarith
  rcases le_total ξ (yTilt (49 / 10)) with h1 | h1
  · have hlb := sge1RawVariance_lb_of_yTilt_bracket_v16 (by norm_num) (by norm_num) (by norm_num)
      ⟨hξ_ge, h1⟩ ⟨by norm_num, by norm_num⟩ hM
    exact lt_of_lt_of_le (by unfold nineBracketVarLbY_v16 sge1Bound9Y_v16 ninePartY_v16 sevenPartY; norm_num) hlb
  · rcases le_total ξ (yTilt (51 / 10)) with h2 | h2
    · have hlb := sge1RawVariance_lb_of_yTilt_bracket_v16 (by norm_num) (by norm_num) (by norm_num)
        ⟨h1, h2⟩ ⟨by norm_num, by norm_num⟩ hM
      exact lt_of_lt_of_le (by unfold nineBracketVarLbY_v16 sge1Bound9Y_v16 ninePartY_v16 sevenPartY; norm_num) hlb
    · rcases le_total ξ (yTilt (107 / 20)) with h3 | h3
      · have hlb := sge1RawVariance_lb_of_yTilt_bracket_v16 (by norm_num) (by norm_num) (by norm_num)
          ⟨h2, h3⟩ ⟨by norm_num, by norm_num⟩ hM
        exact lt_of_lt_of_le (by unfold nineBracketVarLbY_v16 sge1Bound9Y_v16 ninePartY_v16 sevenPartY; norm_num) hlb
      · have hlb := sge1RawVariance_lb_of_yTilt_bracket_v16 (by norm_num) (by norm_num) (by norm_num)
          ⟨h3, hξ_le⟩ ⟨by norm_num, by norm_num⟩ hM
        exact lt_of_lt_of_le (by unfold nineBracketVarLbY_v16 sge1Bound9Y_v16 ninePartY_v16 sevenPartY; norm_num) hlb

private theorem boundaryPenaltyPsi_deriv1_on_v16 :
    ∀ d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0, HasDerivAt Psi_v16 (Psi1_v16 d) d := by
  obtain ⟨⟨_, hx0_hi⟩, -, -, -⟩ := criticalPhaseX0_bounds_and_sign
  obtain ⟨h2lo, _⟩ := two_div_log_two_bounds_d8_v16
  intro d hd_int
  obtain ⟨hθ_ioo, hd_θ, _, _, _, _⟩ := hasDerivAt_capThresholdTheta_v16 hd_int
  set θ : ℝ := capThresholdTheta d
  set T : ℝ := phaseTarget d
  set θ' : ℝ := θ1_fn_v16 d
  have hT_gt3 : 3 < T := by unfold T phaseTarget; linarith [hd_int.2, hx0_hi, h2lo]
  have h1mθ_pos : 0 < 1 - θ := by linarith [hθ_ioo.2]
  set u : ℝ := u_fn_v16 d
  have hu_gt2 : 2 < u := by dsimp [u, u_fn_v16]; rw [lt_div_iff₀ h1mθ_pos]; linarith [hθ_ioo.1]
  have hd_T : HasDerivAt phaseTarget (-1) d := by
    unfold phaseTarget; exact ((hasDerivAt_const d _).sub (hasDerivAt_id d)).congr_deriv (by ring)
  have hd_F1 : HasDerivAt (fun x : ℝ ↦ dualValue Sge1 (phaseTarget x)) (sge1Tilt T) d :=
    (HasDerivAt.comp d (hasDerivAt_dualValue_Sge1_v16 (by linarith : 1 < T)) hd_T).congr_deriv (by ring)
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
  have hd_bin_comp : HasDerivAt (fun x : ℝ ↦ binEntropy (capThresholdTheta x))
      (θ' * Real.log ((1 - θ) / θ)) d :=
    (show HasDerivAt (binEntropy ∘ capThresholdTheta) _ d from
      HasDerivAt.comp d hd_bin_at hd_θ).congr_deriv (mul_comm _ _)
  have hd_1mθ : HasDerivAt (fun x : ℝ ↦ 1 - capThresholdTheta x) (-θ') d :=
    ((hasDerivAt_const d 1).sub hd_θ).congr_deriv (by ring)
  have hd_Tm1 : HasDerivAt (fun x : ℝ ↦ phaseTarget x - 1) (-1) d :=
    (hd_T.sub (hasDerivAt_const d 1)).congr_deriv (by ring)
  have hd_u : HasDerivAt u_fn_v16 ((-1 * (1 - θ) - (T - 1) * (-θ')) / (1 - θ) ^ 2) d :=
    hd_Tm1.div hd_1mθ h1mθ_pos.ne'
  have hd_dual_u : HasDerivAt (fun x : ℝ ↦ dualValue Sge1 (u_fn_v16 x))
      ((-sge1Tilt u) * ((-1 * (1 - θ) - (T - 1) * (-θ')) / (1 - θ) ^ 2)) d :=
    show HasDerivAt ((dualValue Sge1) ∘ u_fn_v16) _ d from
      HasDerivAt.comp d (hasDerivAt_dualValue_Sge1_v16 (by linarith only [hu_gt2] : 1 < u)) hd_u
  have hd_prod := hd_1mθ.mul hd_dual_u
  have hd_lin : HasDerivAt (fun x : ℝ ↦ Real.log 2 * (phaseTarget x - 1 / 2)) (-Real.log 2) d :=
    ((hd_T.sub (hasDerivAt_const d (1 / 2))).const_mul (Real.log 2)).congr_deriv (by ring)
  let F_smooth : ℝ → ℝ := fun x ↦
    binEntropy (capThresholdTheta x) - Real.log 2 * (phaseTarget x - 1 / 2) +
      (1 - capThresholdTheta x) * dualValue Sge1 (u_fn_v16 x)
  have hd_Fsmooth : HasDerivAt F_smooth
      ((sge1Tilt u + Real.log 2) +
        θ' * (Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 (sge1Tilt u)))) d := by
    refine ((hd_bin_comp.sub hd_lin).add hd_prod).congr_deriv ?_
    rw [dualValue_Sge1_eq_at_sge1Tilt (by linarith only [hu_gt2] : 1 < u)]
    change (θ' * Real.log ((1 - θ) / θ) - (-Real.log 2)) +
        ((-θ') * (Real.log (partitionFn Sge1 (sge1Tilt u)) - sge1Tilt u * u) +
          (1 - θ) * ((-sge1Tilt u) * ((-1 * (1 - θ) - (T - 1) * (-θ')) / (1 - θ) ^ 2))) = _
    have hTu : T - 1 = u * (1 - θ) := by
      dsimp [u, u_fn_v16, T, θ]; exact (div_mul_cancel₀ _ h1mθ_pos.ne').symm
    rw [hTu]; field_simp [h1mθ_pos.ne']; ring
  have heq_nhds : Psi_v16 =ᶠ[nhds d]
      fun x ↦ (dualValue Sge1 (phaseTarget x) - F_smooth x) / (4 * Real.log 2) := by
    filter_upwards [Ioo_mem_nhds hd_int.1 hd_int.2] with x hx
    suffices hFs : cappedDualValue Sge1 (capThresholdTheta x) (phaseTarget x) = F_smooth x by
      unfold Psi_v16 F_star_v16; rw [if_pos hx.2.le, hFs]
    obtain ⟨hx_th0, hx_th40⟩ := capThresholdTheta_lt_one_div_40 ⟨hx.1.le, hx.2.le⟩
    have hx_1m_pos : 0 < 1 - capThresholdTheta x := sub_pos.mpr (lt_trans hx_th40 (by norm_num))
    have hx_u1 : 1 < (phaseTarget x - 1) / (1 - capThresholdTheta x) := by
      rw [lt_div_iff₀ hx_1m_pos]; unfold phaseTarget; linarith only [hx.2, hx0_hi, h2lo, hx_th0]
    have hdiff_eq : Sge1 \ {1} = shiftSupportOne Sge1 := by
      ext j; simp only [shiftSupportOne, Sge1, Set.mem_setOf_eq, Set.mem_sdiff,
        Set.mem_singleton_iff]; omega
    have harg : (phaseTarget x - capThresholdTheta x) / (1 - capThresholdTheta x) =
        (phaseTarget x - 1) / (1 - capThresholdTheta x) + 1 := by
      field_simp [hx_1m_pos.ne']; ring
    have hsh := dualValue_shiftSupportOne (S := Sge1) ⟨1, show (1 : ℤ) ≤ 1 from le_rfl⟩
      ⟨Real.log (partitionFn Sge1 (sge1Tilt ((phaseTarget x - 1) / (1 - capThresholdTheta x)))) -
        sge1Tilt ((phaseTarget x - 1) / (1 - capThresholdTheta x)) *
          ((phaseTarget x - 1) / (1 - capThresholdTheta x)), by
        rintro _ ⟨l, rfl⟩; exact log_partitionFn_Sge1_sub_ge_at_tilt_v16 hx_u1 l⟩
    dsimp only [F_smooth, u_fn_v16]; unfold cappedDualValue; rw [hdiff_eq, harg, hsh]
    generalize dualValue Sge1 ((phaseTarget x - 1) / (1 - capThresholdTheta x)) = DV
    generalize binEntropy (capThresholdTheta x) = BE
    generalize capThresholdTheta x = th at hx_1m_pos ⊢
    generalize phaseTarget x = Tx
    have hth_ne : 1 - th ≠ 0 := hx_1m_pos.ne'
    field_simp [hth_ne]; ring
  exact (((hd_F1.sub hd_Fsmooth).div_const (4 * Real.log 2)).congr_of_eventuallyEq
    heq_nhds).congr_deriv (by unfold Psi1_v16; dsimp [T, u, θ', θ]; ring)

private theorem boundaryPenaltyPsi_deriv2_on_v16 :
    ∀ d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0,
      HasDerivAt (deriv Psi_v16) (Psi2_v16 d) d ∧ (43 / 5 : ℝ) < Psi2_v16 d := by
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hqlo := Real.log_two_gt_d9
  have hqhi := Real.log_two_lt_d9
  obtain ⟨⟨_, hx0_hi⟩, -, -, -⟩ := criticalPhaseX0_bounds_and_sign
  obtain ⟨h2lo, _⟩ := two_div_log_two_bounds_d8_v16
  obtain ⟨_, hVlam_54, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    boundaryPenaltyPsi_c1_convex_and_quadratic_bounds
  have hPsi_deriv1_on := boundaryPenaltyPsi_deriv1_on_v16
  obtain ⟨hhigh_band, -, -⟩ := sge1RawVariance_high_band_bounds_v16
  intro d hd_int
  obtain ⟨hθ_ioo, hd_θ, hθ'_lo_q, _, hd_θ1, hθ2_neg⟩ := hasDerivAt_capThresholdTheta_v16 hd_int
  set θ : ℝ := capThresholdTheta d
  set T : ℝ := phaseTarget d
  set θ' : ℝ := θ1_fn_v16 d
  set θ'' : ℝ := θ2_fn_v16 d
  have hT_gt3 : 3 < T := by unfold T phaseTarget; linarith [hd_int.2, hx0_hi, h2lo]
  have h1mθ_pos : 0 < 1 - θ := by linarith [hθ_ioo.2]
  set u : ℝ := u_fn_v16 d
  set u' : ℝ := u1_fn_v16 d
  have hu_gt2 : 2 < u := by dsimp [u, u_fn_v16]; rw [lt_div_iff₀ h1mθ_pos]; linarith [hθ_ioo.1]
  set lam : ℝ := sge1Tilt T
  set μ : ℝ := sge1Tilt u
  set V_lam : ℝ := extendedGaussianRawVariance q (lam - 2 * q)
  set V_μ : ℝ := extendedGaussianRawVariance q (μ - 2 * q)
  have hVlam_gt54 : 5 / 4 < V_lam := hVlam_54 d ⟨hd_int.1.le, hd_int.2.le⟩
  have hVlam_pos : 0 < V_lam := lt_trans (by norm_num) hVlam_gt54
  have hVμ_pos : 0 < V_μ := extendedGaussianRawVariance_pos q (μ - 2 * q) q_pos
  have hd_T : HasDerivAt phaseTarget (-1) d := by
    unfold phaseTarget; exact ((hasDerivAt_const d _).sub (hasDerivAt_id d)).congr_deriv (by ring)
  have hd_lam : HasDerivAt (fun x : ℝ ↦ sge1Tilt (phaseTarget x)) (-1 / V_lam) d :=
    (show HasDerivAt (sge1Tilt ∘ phaseTarget) _ d from
      HasDerivAt.comp d (hasDerivAt_sge1Tilt_v16 (by linarith : 1 < T)) hd_T).congr_deriv
      (by dsimp [V_lam, lam, T]; ring)
  have hd_1mθ : HasDerivAt (fun x : ℝ ↦ 1 - capThresholdTheta x) (-θ') d :=
    ((hasDerivAt_const d 1).sub hd_θ).congr_deriv (by ring)
  have hd_Tm1 : HasDerivAt (fun x : ℝ ↦ phaseTarget x - 1) (-1) d :=
    (hd_T.sub (hasDerivAt_const d 1)).congr_deriv (by ring)
  have hd_u : HasDerivAt u_fn_v16 u' d := by
    refine (hd_Tm1.div hd_1mθ h1mθ_pos.ne').congr_deriv ?_
    have h1m_ne : 1 - capThresholdTheta d ≠ 0 := h1mθ_pos.ne'
    dsimp [u', u1_fn_v16, u, u_fn_v16, T, θ', θ]; field_simp [h1m_ne]; ring
  have hd_μ : HasDerivAt (fun x : ℝ ↦ sge1Tilt (u_fn_v16 x)) (u' / V_μ) d :=
    (show HasDerivAt (sge1Tilt ∘ u_fn_v16) _ d from
      HasDerivAt.comp d (hasDerivAt_sge1Tilt_v16 (by linarith only [hu_gt2] : 1 < u)) hd_u).congr_deriv
      (by dsimp [V_μ, μ, u]; ring)
  have hd_log_odds :
      HasDerivAt (fun x : ℝ ↦ Real.log ((1 - capThresholdTheta x) / capThresholdTheta x))
        (-θ' / (θ * (1 - θ))) d := by
    have hθ_ne : θ ≠ 0 := hθ_ioo.1.ne'
    have h1mθ_ne : 1 - θ ≠ 0 := h1mθ_pos.ne'
    have hd_quot : HasDerivAt (fun x : ℝ ↦ (1 - capThresholdTheta x) / capThresholdTheta x)
        ((-θ' * θ - (1 - θ) * θ') / θ ^ 2) d := hd_1mθ.div hd_θ hθ_ne
    exact (hd_quot.log (div_pos h1mθ_pos hθ_ioo.1).ne').congr_deriv
      (by dsimp [θ] at hθ_ne h1mθ_ne ⊢; field_simp [hθ_ne, h1mθ_ne]; ring)
  have hmean_μ : 2 + extendedGaussianMean q (μ - 2 * q) = u := by
    have hl : μ - 2 * q = extendedGaussianTilt q (u - 2) := by dsimp [μ]; unfold sge1Tilt; ring
    rw [hl, extendedGaussianMean_extendedGaussianTilt q_pos (by linarith : -1 < u - 2)]; ring
  have hd_logZ_at : HasDerivAt (fun l : ℝ ↦ Real.log (partitionFn Sge1 l)) u μ := by
    have hZ_pos : 0 < partitionFn Sge1 μ := by
      rw [partitionFn_Sge1_eq_shift_extendedGaussian]
      exact mul_pos (Real.exp_pos _) (extendedGaussianPartition_pos q_pos)
    exact ((hasDerivAt_partitionFn_Sge1_v16 μ).log hZ_pos.ne').congr_deriv
      (by rw [hmean_μ]; field_simp [hZ_pos.ne'])
  have hd_logZ_comp :
      HasDerivAt (fun x : ℝ ↦ Real.log (partitionFn Sge1 (sge1Tilt (u_fn_v16 x))))
        (u * (u' / V_μ)) d :=
    show HasDerivAt ((fun l : ℝ ↦ Real.log (partitionFn Sge1 l)) ∘ (fun x ↦ sge1Tilt (u_fn_v16 x))) _ d from
      HasDerivAt.comp d hd_logZ_at hd_μ
  set G_gap : ℝ := Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ)
  have hd_Psi1 : HasDerivAt Psi1_v16 (Psi2_v16 d) d := by
    have hd_gap := hd_log_odds.sub hd_logZ_comp
    have hd_mul := hd_θ1.mul hd_gap
    have hd_top := (hd_lam.sub (hd_μ.add (hasDerivAt_const d (Real.log 2)))).sub hd_mul
    refine (hd_top.div_const (4 * Real.log 2)).congr_deriv ?_
    have hu_rel : θ' * u - 1 = (1 - θ) * u' := by
      dsimp [u', u1_fn_v16, θ', u, θ]; rw [mul_div_cancel₀ _ h1mθ_pos.ne']
    unfold Psi2_v16
    change ((-1 / V_lam - (u' / V_μ + 0)) -
        (θ'' * G_gap + θ' * (-θ' / (θ * (1 - θ)) - u * (u' / V_μ)))) / (4 * Real.log 2) =
      (θ' ^ 2 / (θ * (1 - θ)) - 1 / V_lam + (1 - θ) * u' ^ 2 / V_μ - θ'' * G_gap) /
        (4 * Real.log 2)
    have h2 : (-1 / V_lam - (u' / V_μ + 0)) -
        (θ'' * G_gap + θ' * (-θ' / (θ * (1 - θ)) - u * (u' / V_μ))) =
        θ' ^ 2 / (θ * (1 - θ)) - 1 / V_lam + (θ' * u - 1) * u' / V_μ - θ'' * G_gap := by ring
    rw [h2, hu_rel]; ring
  have heq_deriv : deriv Psi_v16 =ᶠ[nhds d] Psi1_v16 := by
    filter_upwards [Ioo_mem_nhds hd_int.1 hd_int.2] with x hx
    exact (hPsi_deriv1_on x hx).deriv
  refine ⟨hd_Psi1.congr_of_eventuallyEq heq_deriv, ?_⟩
  -- Prove `G_gap > 0` on `(0, x₀)`:
  set p₁ : ℝ := gibbsProb Sge1 lam 1
  have hθ_lt_p1 : θ < p₁ := capThresholdTheta_lt_p1Inf_of_lt_x0 ⟨hd_int.1.le, hd_int.2⟩
  obtain ⟨hp1_ioo, hu_star_tilt, hlog_p1, _⟩ :=
    sge1Tilt_reduced_and_total_variance_v16 (by linarith only [hT_gt3] : 2 < T)
  have hu_lt_ustar : u < (T - 1) / (1 - p₁) :=
    div_lt_div_of_pos_left (by linarith only [hT_gt3]) (sub_pos.mpr hp1_ioo.2)
      (by linarith only [hθ_lt_p1])
  have hμ_le_lamq : μ ≤ lam - Real.log 2 := by
    have hm1 := extendedGaussianMean_extendedGaussianTilt q_pos (by linarith only [hu_gt2] : -1 < u - 2)
    have hm2 := extendedGaussianMean_extendedGaussianTilt q_pos
      (by linarith only [hu_gt2, hu_lt_ustar] : -1 < (T - 1) / (1 - p₁) - 2)
    have hlt_ext : extendedGaussianTilt q (u - 2) <
        extendedGaussianTilt q ((T - 1) / (1 - p₁) - 2) :=
      (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp (by linarith only [hm1, hm2, hu_lt_ustar])
    have h1 : μ = extendedGaussianTilt q (u - 2) + 2 * q := rfl
    have h2 : sge1Tilt ((T - 1) / (1 - p₁)) =
        extendedGaussianTilt q ((T - 1) / (1 - p₁) - 2) + 2 * q := rfl
    change sge1Tilt ((T - 1) / (1 - p₁)) = lam - Real.log 2 at hu_star_tilt
    linarith only [hu_star_tilt, hlt_ext, h1, h2]
  have hZ_μ_pos : 0 < partitionFn Sge1 μ := by
    rw [partitionFn_Sge1_eq_shift_extendedGaussian]
    exact mul_pos (Real.exp_pos _) (extendedGaussianPartition_pos q_pos)
  have hlogZ_le : Real.log (partitionFn Sge1 μ) ≤ Real.log (partitionFn Sge1 (lam - Real.log 2)) :=
    Real.log_le_log hZ_μ_pos (gaussWeight_and_partitionFn_Sge1_mono_v16 hμ_le_lamq).2
  have hlog_odds_gt : Real.log ((1 - p₁) / p₁) < Real.log ((1 - θ) / θ) := by
    refine Real.log_lt_log (div_pos (sub_pos.mpr hp1_ioo.2) hp1_ioo.1) ?_
    rw [div_lt_div_iff₀ hp1_ioo.1 hθ_ioo.1]; nlinarith only [hθ_lt_p1, hp1_ioo.1, hθ_ioo.1]
  change Real.log ((1 - p₁) / p₁) = Real.log (partitionFn Sge1 (lam - Real.log 2)) at hlog_p1
  have hG_pos : 0 < G_gap := by dsimp [G_gap]; linarith only [hlogZ_le, hlog_odds_gt, hlog_p1]
  have hterm_g2_pos : 0 < -θ'' * G_gap := mul_pos (neg_pos.mpr hθ2_neg) hG_pos
  -- Split `d ≤ (9/10) x₀` vs `d ≥ (9/10) x₀`:
  unfold Psi2_v16
  change (43 / 5 : ℝ) < (θ' ^ 2 / (θ * (1 - θ)) - 1 / V_lam + (1 - θ) * u' ^ 2 / V_μ - θ'' * G_gap) /
    (4 * Real.log 2)
  rw [lt_div_iff₀ (by positivity)]
  rcases le_or_gt d ((9 / 10 : ℝ) * criticalPhaseX0) with hd_low | hd_high
  · -- Low band `(0, (9/10) x₀]`: `θ < 1/55`, `V_lam > 5/4`
    obtain ⟨⟨_, hθ_qd⟩, -, -⟩ := capThresholdTheta_pos_spec ⟨hd_int.1, hd_int.2.le⟩
    have hθ_lt55 : θ < 1 / 55 := by
      have h1 : Real.log 2 * d ≤ Real.log 2 * ((9 / 10 : ℝ) * criticalPhaseX0) :=
        mul_le_mul_of_nonneg_left hd_low hq_pos.le
      nlinarith [hθ_qd, h1, hqhi, hx0_hi]
    have h54_lt : (54 : ℝ) < (1 - θ) / θ := by rw [lt_div_iff₀ hθ_ioo.1]; linarith
    have hθ'_sq : (Real.log 2 * (1 - θ)) ^ 2 < θ' ^ 2 :=
      pow_lt_pow_left₀ hθ'_lo_q (mul_nonneg hq_pos.le h1mθ_pos.le) (by norm_num)
    have hfirst_gt : 54 * (Real.log 2) ^ 2 < θ' ^ 2 / (θ * (1 - θ)) := by
      calc (54 : ℝ) * (Real.log 2) ^ 2
          < ((1 - θ) / θ) * (Real.log 2) ^ 2 := mul_lt_mul_of_pos_right h54_lt (sq_pos_of_pos hq_pos)
        _ = (Real.log 2 * (1 - θ)) ^ 2 / (θ * (1 - θ)) := by field_simp [hθ_ioo.1.ne', h1mθ_pos.ne']
        _ < θ' ^ 2 / (θ * (1 - θ)) := div_lt_div_of_pos_right hθ'_sq (mul_pos hθ_ioo.1 h1mθ_pos)
    have hinv_V : 1 / V_lam < 4 / 5 := by rw [div_lt_iff₀ hVlam_pos]; linarith
    have hquad_nn : 0 ≤ (1 - θ) * u' ^ 2 / V_μ :=
      div_nonneg (mul_nonneg h1mθ_pos.le (sq_nonneg u')) hVμ_pos.le
    have hnum_gt : (43 / 5 : ℝ) * (4 * Real.log 2) < 54 * (Real.log 2) ^ 2 - 4 / 5 := by
      have hsq : (0.6931471803 : ℝ) ^ 2 < (Real.log 2) ^ 2 :=
        pow_lt_pow_left₀ hqlo (by norm_num) (by norm_num)
      linarith [hqhi, hsq]
    linarith only [hfirst_gt, hinv_V, hquad_nn, hterm_g2_pos, hnum_gt]
  · -- High band `[(9/10) x₀, x₀)`: `V_lam > 7/5`, `V_μ < 13/10`, `g'(θ) < 1/2 + θ/(3(1-θ))`
    obtain ⟨hVlam_75, hVμ_1310⟩ := hhigh_band d ⟨hd_high.le, hd_int.2.le⟩
    change (7 / 5 : ℝ) < V_lam at hVlam_75
    change V_μ < 13 / 10 at hVμ_1310
    have hinv_V : 1 / V_lam < 5 / 7 := by rw [div_lt_iff₀ hVlam_pos]; linarith
    have hu_prod : Real.log 2 * (1 - θ) * u = 2 - Real.log 2 * d := by
      dsimp [u, u_fn_v16, T, θ]; unfold phaseTarget
      have h1m_ne : 1 - capThresholdTheta d ≠ 0 := h1mθ_pos.ne'
      field_simp [h1m_ne, hq_pos.ne']; ring
    have h48_lt : (48 / 49 : ℝ) < θ' * u - 1 := by
      have hu_pos : 0 < u := by linarith only [hu_gt2]
      have hm := mul_lt_mul_of_pos_right hθ'_lo_q hu_pos
      rw [hu_prod] at hm
      have hqd : Real.log 2 * d < 1 / 49 := by
        nlinarith only [hd_int.1, hd_int.2, hx0_hi, hq_pos, hqhi]
      linarith only [hm, hqd]
    have hu'_term_gt : (48 / 49 : ℝ) ^ 2 / (13 / 10) < (1 - θ) * u' ^ 2 / V_μ := by
      have hrew : (1 - θ) * u' ^ 2 / V_μ = (θ' * u - 1) ^ 2 / ((1 - θ) * V_μ) := by
        change (1 - θ) * (((θ' * u - 1) / (1 - θ)) ^ 2) / V_μ = _
        generalize θ' * u - 1 = num
        generalize 1 - θ = den at h1mθ_pos ⊢
        field_simp [h1mθ_pos.ne', hVμ_pos.ne']
      rw [hrew]
      have hsq_gt : (48 / 49 : ℝ) ^ 2 < (θ' * u - 1) ^ 2 :=
        pow_lt_pow_left₀ h48_lt (by norm_num) (by norm_num)
      have hden_lt : (1 - θ) * V_μ < 13 / 10 := by
        nlinarith only [hθ_ioo.1, hVμ_pos, hVμ_1310]
      exact (div_lt_div_of_pos_right hsq_gt (by norm_num)).trans
        (div_lt_div_of_pos_left (sq_pos_of_pos (lt_trans (by norm_num) h48_lt))
          (mul_pos h1mθ_pos hVμ_pos) hden_lt)
    obtain ⟨_, hg1_lo, hg1_hi, _, _, _, _⟩ :=
      phiInfAux_deriv_sharp_bounds_v16 ⟨hθ_ioo.1, by linarith only [h1mθ_pos]⟩
    set th_ub : ℝ := 1001 / 50000
    have hg1_ub : g1_v16 θ < 1 / 2 + th_ub / (3 * (1 - th_ub)) := by
      refine hg1_hi.trans ?_
      have : θ / (3 * (1 - θ)) < th_ub / (3 * (1 - th_ub)) := by
        rw [div_lt_div_iff₀ (by linarith only [h1mθ_pos]) (by dsimp [th_ub]; norm_num)]
        dsimp [th_ub] at hθ_ioo ⊢; linarith only [hθ_ioo.2]
      linarith only [this]
    set th_p_lb : ℝ := (0.6931471803 / 2) / (1 / 2 + th_ub / (3 * (1 - th_ub)))
    have hth_p_pos : 0 < th_p_lb := by dsimp [th_p_lb, th_ub]; norm_num
    have hth_den_pos : 0 < th_ub * (1 - th_ub) := by dsimp [th_ub]; norm_num
    have hθ'_gt_lb : th_p_lb < θ' := by
      dsimp [θ', θ1_fn_v16, th_p_lb]
      have hg1_pos : 0 < g1_v16 θ := lt_trans (by linarith only [hθ_ioo.1]) hg1_lo
      rw [div_lt_div_iff₀ (by dsimp [th_ub]; norm_num) hg1_pos]
      exact mul_lt_mul'' (by linarith only [hqlo] : (0.6931471803 : ℝ) / 2 < Real.log 2 / 2)
        hg1_ub (by norm_num) hg1_pos.le
    have hden_ub : θ * (1 - θ) < th_ub * (1 - th_ub) := by
      dsimp [th_ub] at hθ_ioo ⊢; nlinarith only [hθ_ioo.1, hθ_ioo.2]
    have hnum_check :
        (43 / 5 : ℝ) * (4 * 0.6931471808) <
          th_p_lb ^ 2 / (th_ub * (1 - th_ub)) - 5 / 7 + (48 / 49 : ℝ) ^ 2 / (13 / 10) := by
      dsimp [th_p_lb, th_ub]; norm_num
    clear_value th_ub th_p_lb
    have hfirst_gt : th_p_lb ^ 2 / (th_ub * (1 - th_ub)) < θ' ^ 2 / (θ * (1 - θ)) := by
      have hsq : th_p_lb ^ 2 < θ' ^ 2 := pow_lt_pow_left₀ hθ'_gt_lb hth_p_pos.le (by norm_num)
      exact (div_lt_div_of_pos_right hsq hth_den_pos).trans
        (div_lt_div_of_pos_left (sq_pos_of_pos (lt_trans hth_p_pos hθ'_gt_lb))
          (mul_pos hθ_ioo.1 h1mθ_pos) hden_ub)
    linarith only [hfirst_gt, hinv_V, hu'_term_gt, hterm_g2_pos, hnum_check, hqhi]

private theorem boundaryPenaltyPsi_deriv1_deriv2_and_c2_v16 :
    (∀ d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0, HasDerivAt Psi_v16 (Psi1_v16 d) d) ∧
    (∀ d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0,
      HasDerivAt (deriv Psi_v16) (Psi2_v16 d) d ∧ (43 / 5 : ℝ) < Psi2_v16 d) ∧
    ContDiffOn ℝ 2 Psi_v16 (Set.Ioo (0 : ℝ) criticalPhaseX0) := by
  obtain ⟨⟨_, hx0_hi⟩, -, -, -⟩ := criticalPhaseX0_bounds_and_sign
  obtain ⟨h2lo, _⟩ := two_div_log_two_bounds_d8_v16
  have hPsi_deriv1_on := boundaryPenaltyPsi_deriv1_on_v16
  have hPsi_deriv2_on := boundaryPenaltyPsi_deriv2_on_v16
  -- `ContDiffOn ℝ 2 Psi_v16 (Set.Ioo 0 criticalPhaseX0)`:
  have hCont_Psi2 : ContinuousOn Psi2_v16 (Set.Ioo (0 : ℝ) criticalPhaseX0) := by
    intro d hd
    obtain ⟨hθ_ioo, hd_θ, _, _, hd_θ1, _⟩ := hasDerivAt_capThresholdTheta_v16 hd
    have h1mθ_pos : 0 < 1 - capThresholdTheta d := by linarith [hθ_ioo.2]
    have hT_gt1 : 1 < phaseTarget d := by unfold phaseTarget; linarith [hd.2, hx0_hi, h2lo]
    have hu_gt1 : 1 < u_fn_v16 d := by
      dsimp [u_fn_v16]; rw [lt_div_iff₀ h1mθ_pos]; unfold phaseTarget; linarith [hd.2, hx0_hi, h2lo, hθ_ioo.1]
    have hc_θ : ContinuousAt capThresholdTheta d := hd_θ.continuousAt
    have hc_1mθ : ContinuousAt (fun x ↦ 1 - capThresholdTheta x) d := continuousAt_const.sub hc_θ
    have hc_θ1 : ContinuousAt θ1_fn_v16 d := hd_θ1.continuousAt
    obtain ⟨_, hg1_lo, _, hd_g1, _, _, _⟩ :=
      phiInfAux_deriv_sharp_bounds_v16 ⟨hθ_ioo.1, by linarith only [h1mθ_pos]⟩
    have hg1_pos : 0 < g1_v16 (capThresholdTheta d) := by
      change 1 / 2 + capThresholdTheta d / 3 < g1_v16 (capThresholdTheta d) at hg1_lo
      exact lt_trans (by linarith only [hθ_ioo.1]) hg1_lo
    have hc_g1 : ContinuousAt (fun x ↦ g1_v16 (capThresholdTheta x)) d :=
      hd_g1.continuousAt.comp hc_θ
    have hc_g2_at : ContinuousAt g2_v16 (capThresholdTheta d) := by
      unfold g2_v16
      exact ((((continuousAt_id.pow 2).div (continuousAt_const.sub continuousAt_id) h1mθ_pos.ne').add
        (continuousAt_const.mul continuousAt_id)).add
        (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).log h1mθ_pos.ne'))).div
        (continuousAt_id.pow 3) (pow_ne_zero 3 hθ_ioo.1.ne')
    have hc_θ2 : ContinuousAt θ2_fn_v16 d := by
      unfold θ2_fn_v16
      exact ((continuousAt_const.mul (hc_g2_at.comp hc_θ)).mul hc_θ1).div
        (hc_g1.pow 2) (pow_ne_zero 2 hg1_pos.ne')
    have hc_T : ContinuousAt phaseTarget d :=
      (by unfold phaseTarget; exact continuous_const.sub continuous_id : Continuous phaseTarget).continuousAt
    have hc_u : ContinuousAt u_fn_v16 d :=
      (hc_T.sub continuousAt_const).div hc_1mθ h1mθ_pos.ne'
    have hc_u1 : ContinuousAt u1_fn_v16 d :=
      ((hc_θ1.mul hc_u).sub continuousAt_const).div hc_1mθ h1mθ_pos.ne'
    have hc_lam : ContinuousAt (fun x ↦ sge1Tilt (phaseTarget x)) d :=
      ((continuousOn_sge1Tilt_v16 _ hT_gt1).continuousAt (Ioi_mem_nhds hT_gt1)).comp hc_T
    have hc_μ : ContinuousAt (fun x ↦ sge1Tilt (u_fn_v16 x)) d :=
      ((continuousOn_sge1Tilt_v16 _ hu_gt1).continuousAt (Ioi_mem_nhds hu_gt1)).comp hc_u
    have hc_Vlam : ContinuousAt (fun x ↦ extendedGaussianRawVariance q (sge1Tilt (phaseTarget x) - 2 * q)) d :=
      continuous_extendedGaussianRawVariance_q_v16.continuousAt.comp (hc_lam.sub continuousAt_const)
    have hc_Vμ : ContinuousAt (fun x ↦ extendedGaussianRawVariance q (sge1Tilt (u_fn_v16 x) - 2 * q)) d :=
      continuous_extendedGaussianRawVariance_q_v16.continuousAt.comp (hc_μ.sub continuousAt_const)
    have hc_log_odds : ContinuousAt (fun x ↦ Real.log ((1 - capThresholdTheta x) / capThresholdTheta x)) d :=
      (hc_1mθ.div hc_θ hθ_ioo.1.ne').log (div_pos h1mθ_pos hθ_ioo.1).ne'
    have hZ_pos : 0 < partitionFn Sge1 (sge1Tilt (u_fn_v16 d)) := by
      rw [partitionFn_Sge1_eq_shift_extendedGaussian]
      exact mul_pos (Real.exp_pos _) (extendedGaussianPartition_pos q_pos)
    have hc_logZ : ContinuousAt (fun x ↦ Real.log (partitionFn Sge1 (sge1Tilt (u_fn_v16 x)))) d :=
      ((hasDerivAt_partitionFn_Sge1_v16 _).continuousAt.comp hc_μ).log hZ_pos.ne'
    have hVlam_ne : extendedGaussianRawVariance q (sge1Tilt (phaseTarget d) - 2 * q) ≠ 0 :=
      (extendedGaussianRawVariance_pos q _ q_pos).ne'
    have hVμ_ne : extendedGaussianRawVariance q (sge1Tilt (u_fn_v16 d) - 2 * q) ≠ 0 :=
      (extendedGaussianRawVariance_pos q _ q_pos).ne'
    unfold Psi2_v16
    exact (((((hc_θ1.pow 2).div (hc_θ.mul hc_1mθ) (mul_pos hθ_ioo.1 h1mθ_pos).ne').sub
      (continuousAt_const.div hc_Vlam hVlam_ne)).add
      ((hc_1mθ.mul (hc_u1.pow 2)).div hc_Vμ hVμ_ne)).sub
      (hc_θ2.mul (hc_log_odds.sub hc_logZ)) |>.div_const (4 * Real.log 2)).continuousWithinAt
  have hContDiff2 : ContDiffOn ℝ 2 Psi_v16 (Set.Ioo (0 : ℝ) criticalPhaseX0) := by
    have hDiff_Ioo : DifferentiableOn ℝ Psi_v16 (Set.Ioo (0 : ℝ) criticalPhaseX0) :=
      fun x hx ↦ (hPsi_deriv1_on x hx).differentiableAt.differentiableWithinAt
    have hDiff_d1 : DifferentiableOn ℝ (deriv Psi_v16) (Set.Ioo (0 : ℝ) criticalPhaseX0) :=
      fun x hx ↦ (hPsi_deriv2_on x hx).1.differentiableAt.differentiableWithinAt
    have hCont_d2 : ContinuousOn (deriv (deriv Psi_v16)) (Set.Ioo (0 : ℝ) criticalPhaseX0) :=
      hCont_Psi2.congr fun x hx ↦ (hPsi_deriv2_on x hx).1.deriv
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨hDiff_Ioo, by simp, ?_⟩
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨hDiff_d1, by simp, contDiffOn_zero.mpr hCont_d2⟩
  exact ⟨hPsi_deriv1_on, hPsi_deriv2_on, hContDiff2⟩

private theorem kappa_sing_bounds_v16 :
    let kappa_sing : ℝ :=
      (sge1Tilt (phaseTarget 0) - sge1Tilt (phaseTarget 0 - 1) - Real.log 2) /
          (4 * Real.log 2) +
        (1 / 4 : ℝ) * Real.log (Real.log 2 * partitionFn Sge1 (sge1Tilt (phaseTarget 0 - 1)))
    (22 / 25 : ℝ) < kappa_sing ∧ kappa_sing < 89 / 100 := by
  intro kappa_sing
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hqlo := Real.log_two_gt_d9
  have hqhi := Real.log_two_lt_d9
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v16
  set T0 : ℝ := phaseTarget 0
  have hT0_def : T0 = 1 + 2 / Real.log 2 := by unfold T0 phaseTarget; ring
  set ya : ℝ := 25989 / 2500
  set yb : ℝ := 51979 / 5000
  set za : ℝ := 49761 / 10000
  set zb : ℝ := 49763 / 10000
  obtain ⟨_, _, _, hM_ya⟩ := sge1_bounds_at_yTilt_v16 (y := ya) (by dsimp [ya]; norm_num) (by dsimp [ya]; norm_num)
  obtain ⟨_, _, hM_yb, _⟩ := sge1_bounds_at_yTilt_v16 (y := yb) (by dsimp [yb]; norm_num) (by dsimp [yb]; norm_num)
  obtain ⟨_, _, _, hM_za⟩ := sge1_bounds_at_yTilt_v16 (y := za) (by dsimp [za]; norm_num) (by dsimp [za]; norm_num)
  obtain ⟨_, _, hM_zb, _⟩ := sge1_bounds_at_yTilt_v16 (y := zb) (by dsimp [zb]; norm_num) (by dsimp [zb]; norm_num)
  have hya_lt : sge1MeanUb9Y_v16 ya < T0 := by
    have : sge1MeanUb9Y_v16 ya < 1 + (288539008 / 100000000 : ℝ) := by
      dsimp [ya]; unfold sge1MeanUb9Y_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num
    linarith only [this, hT0_def, h2lo]
  have hyb_gt : T0 < nineMeanY_v16 yb := by
    have : 1 + (288539009 / 100000000 : ℝ) < nineMeanY_v16 yb := by
      dsimp [yb]; unfold nineMeanY_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num
    linarith only [this, hT0_def, h2hi]
  have hza_lt : sge1MeanUb9Y_v16 za < T0 - 1 := by
    have : sge1MeanUb9Y_v16 za < (288539008 / 100000000 : ℝ) := by
      dsimp [za]; unfold sge1MeanUb9Y_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num
    linarith only [this, hT0_def, h2lo]
  have hzb_gt : T0 - 1 < nineMeanY_v16 zb := by
    have : (288539009 / 100000000 : ℝ) < nineMeanY_v16 zb := by
      dsimp [zb]; unfold nineMeanY_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num
    linarith only [this, hT0_def, h2hi]
  have hM_t0 : 2 + extendedGaussianMean q (sge1Tilt T0 - 2 * q) = T0 := by
    have hl : sge1Tilt T0 - 2 * q = extendedGaussianTilt q (T0 - 2) := by unfold sge1Tilt; ring
    rw [hl, extendedGaussianMean_extendedGaussianTilt q_pos (by linarith only [hT0_def, h2lo])]; ring
  have hM_t0m1 : 2 + extendedGaussianMean q (sge1Tilt (T0 - 1) - 2 * q) = T0 - 1 := by
    have hl : sge1Tilt (T0 - 1) - 2 * q = extendedGaussianTilt q ((T0 - 1) - 2) := by unfold sge1Tilt; ring
    rw [hl, extendedGaussianMean_extendedGaussianTilt q_pos (by linarith only [hT0_def, h2lo])]; ring
  have hl0_ge : yTilt ya ≤ sge1Tilt T0 := by
    have hlt : yTilt ya - 2 * q < sge1Tilt T0 - 2 * q := by
      apply (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp
      calc extendedGaussianMean q (yTilt ya - 2 * q)
          ≤ sge1MeanUb9Y_v16 ya - 2 := le_sub_iff_add_le.mpr hM_ya
        _ < T0 - 2 := sub_lt_sub_right hya_lt 2
        _ = extendedGaussianMean q (sge1Tilt T0 - 2 * q) := by linarith only [hM_t0]
    linarith only [hlt]
  have hl0_le : sge1Tilt T0 ≤ yTilt yb := by
    have hlt : sge1Tilt T0 - 2 * q < yTilt yb - 2 * q := by
      apply (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp
      calc extendedGaussianMean q (sge1Tilt T0 - 2 * q)
          = T0 - 2 := by linarith only [hM_t0]
        _ < nineMeanY_v16 yb - 2 := sub_lt_sub_right hyb_gt 2
        _ ≤ extendedGaussianMean q (yTilt yb - 2 * q) := sub_le_iff_le_add.mpr hM_yb
    linarith only [hlt]
  have hl1_ge : yTilt za ≤ sge1Tilt (T0 - 1) := by
    have hlt : yTilt za - 2 * q < sge1Tilt (T0 - 1) - 2 * q := by
      apply (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp
      calc extendedGaussianMean q (yTilt za - 2 * q)
          ≤ sge1MeanUb9Y_v16 za - 2 := le_sub_iff_add_le.mpr hM_za
        _ < (T0 - 1) - 2 := sub_lt_sub_right hza_lt 2
        _ = extendedGaussianMean q (sge1Tilt (T0 - 1) - 2 * q) := by linarith only [hM_t0m1]
    linarith only [hlt]
  have hl1_le : sge1Tilt (T0 - 1) ≤ yTilt zb := by
    have hlt : sge1Tilt (T0 - 1) - 2 * q < yTilt zb - 2 * q := by
      apply (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp
      calc extendedGaussianMean q (sge1Tilt (T0 - 1) - 2 * q)
          = (T0 - 1) - 2 := by linarith only [hM_t0m1]
        _ < nineMeanY_v16 zb - 2 := sub_lt_sub_right hzb_gt 2
        _ ≤ extendedGaussianMean q (yTilt zb - 2 * q) := sub_le_iff_le_add.mpr hM_zb
    linarith only [hlt]
  have hZ1_lo : ninePartY_v16 za ≤ partitionFn Sge1 (sge1Tilt (T0 - 1)) :=
    (partitionFn_Sge1_yTilt_bounds_v16 (by dsimp [za]; norm_num) (by dsimp [za]; norm_num)).1.trans
      (gaussWeight_and_partitionFn_Sge1_mono_v16 hl1_ge).2
  have hZ1_hi : partitionFn Sge1 (sge1Tilt (T0 - 1)) ≤ sge1Bound9Y_v16 zb :=
    (gaussWeight_and_partitionFn_Sge1_mono_v16 hl1_le).2.trans
      (partitionFn_Sge1_yTilt_bounds_v16 (by dsimp [zb]; norm_num) (by dsimp [zb]; norm_num)).2
  have hlog_ya_lb : 3 * (0.6931471803 : ℝ) + 8185659289 / 31250000000 ≤ Real.log ya := by
    have hc8 : 3 * (0.6931471803 : ℝ) ≤ Real.log 8 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [hqlo]
    exact log_ge_of_artanh (m := ya) (c := 8) (u := 130226793 / 1000000000)
      (lc := 3 * (0.6931471803 : ℝ)) (L := 8185659289 / 31250000000)
      (by norm_num) hc8 (by norm_num) (by norm_num) (by dsimp [ya]; norm_num) 5
      (by norm_num [Finset.sum_range_succ])
  have hlog_yb_ub : Real.log yb ≤ 4 * (0.6931471808 : ℝ) - 215593417889 / 500000000000 := by
    have hc16 : -(4 * (0.6931471808 : ℝ)) ≤ Real.log (1 / 16) := by
      rw [one_div, Real.log_inv, show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith only [hqhi]
    have hinv := log_ge_of_artanh (m := 1 / yb) (c := 1 / 16) (u := 1326963 / 6250000)
      (lc := -(4 * (0.6931471808 : ℝ))) (L := 215593417889 / 500000000000)
      (by norm_num) hc16 (by norm_num) (by norm_num) (by dsimp [yb]; norm_num) 5
      (by norm_num [Finset.sum_range_succ])
    rw [one_div, Real.log_inv] at hinv; linarith only [hinv]
  have hlog_za_lb : 2 * (0.6931471803 : ℝ) + 218352090227 / 1000000000000 ≤ Real.log za := by
    have hc4 : 2 * (0.6931471803 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [hqlo]
    exact log_ge_of_artanh (m := za) (c := 4) (u := 27186083 / 250000000)
      (lc := 2 * (0.6931471803 : ℝ)) (L := 218352090227 / 1000000000000)
      (by norm_num) hc4 (by norm_num) (by norm_num) (by dsimp [za]; norm_num) 5
      (by norm_num [Finset.sum_range_succ])
  have hlog_zb_ub : Real.log zb ≤ 3 * (0.6931471808 : ℝ) - 474754875981 / 1000000000000 := by
    have hc8 : -(3 * (0.6931471808 : ℝ)) ≤ Real.log (1 / 8) := by
      rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith only [hqhi]
    have hinv := log_ge_of_artanh (m := 1 / zb) (c := 1 / 8) (u := 46603423 / 200000000)
      (lc := -(3 * (0.6931471808 : ℝ))) (L := 474754875981 / 1000000000000)
      (by norm_num) hc8 (by norm_num) (by norm_num) (by dsimp [zb]; norm_num) 5
      (by norm_num [Finset.sum_range_succ])
    rw [one_div, Real.log_inv] at hinv; linarith only [hinv]
  have hlog_q_lb : -(0.6931471808 : ℝ) + 163317129 / 500000000 ≤ Real.log (Real.log 2) := by
    have hc2 : -(0.6931471808 : ℝ) ≤ Real.log (1 / 2) := by
      rw [one_div, Real.log_inv]; linarith only [hqhi]
    have h1 := log_ge_of_artanh (m := 0.6931471803) (c := 1 / 2) (u := 161880431 / 1000000000)
      (lc := -(0.6931471808 : ℝ)) (L := 163317129 / 500000000)
      (by norm_num) hc2 (by norm_num) (by norm_num) (by norm_num) 5
      (by norm_num [Finset.sum_range_succ])
    exact h1.trans (Real.log_le_log (by norm_num) hqlo.le)
  have hlog_q_ub : Real.log (Real.log 2) ≤ -(183256459 / 500000000 : ℝ) := by
    have hinv := log_ge_of_artanh (m := 1 / 0.6931471808) (c := 1) (u := 90616109 / 500000000)
      (lc := 0) (L := 183256459 / 500000000)
      (by norm_num) log_one_ge (by norm_num) (by norm_num) (by norm_num) 5
      (by norm_num [Finset.sum_range_succ])
    rw [one_div, Real.log_inv, zero_add] at hinv
    exact (Real.log_le_log hq_pos hqhi.le).trans (by linarith only [hinv])
  have hPza_pos : 0 < ninePartY_v16 za := by dsimp [za]; unfold ninePartY_v16 sevenPartY; norm_num
  have hlog_Z1_lb : 5 * (0.6931471803 : ℝ) + 358972193 / 1000000000 ≤
      Real.log (partitionFn Sge1 (sge1Tilt (T0 - 1))) := by
    have hc32 : 5 * (0.6931471803 : ℝ) ≤ Real.log 32 := by
      rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [hqlo]
    have h1 := log_ge_of_artanh (m := ninePartY_v16 za) (c := 32) (u := 177583217 / 1000000000)
      (lc := 5 * (0.6931471803 : ℝ)) (L := 358972193 / 1000000000)
      (by norm_num) hc32 (by norm_num) (by norm_num)
      (by dsimp [za]; unfold ninePartY_v16 sevenPartY; norm_num) 5
      (by norm_num [Finset.sum_range_succ])
    exact h1.trans (Real.log_le_log hPza_pos hZ1_lo)
  have hlog_Z1_ub : Real.log (partitionFn Sge1 (sge1Tilt (T0 - 1))) ≤
      6 * (0.6931471808 : ℝ) - 334059009 / 1000000000 := by
    have hc64 : -(6 * (0.6931471808 : ℝ)) ≤ Real.log (1 / 64) := by
      rw [one_div, Real.log_inv, show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith only [hqhi]
    have hinv := log_ge_of_artanh (m := 1 / sge1Bound9Y_v16 zb) (c := 1 / 64)
      (u := 33098667 / 200000000) (lc := -(6 * (0.6931471808 : ℝ))) (L := 334059009 / 1000000000)
      (by norm_num) hc64 (by norm_num) (by norm_num)
      (by dsimp [zb]; unfold sge1Bound9Y_v16 ninePartY_v16 sevenPartY; norm_num) 5
      (by norm_num [Finset.sum_range_succ])
    rw [one_div, Real.log_inv] at hinv
    exact (Real.log_le_log (lt_of_lt_of_le hPza_pos hZ1_lo) hZ1_hi).trans (by linarith only [hinv])
  have hlog_prod : Real.log (Real.log 2 * partitionFn Sge1 (sge1Tilt (T0 - 1))) =
      Real.log (Real.log 2) + Real.log (partitionFn Sge1 (sge1Tilt (T0 - 1))) :=
    Real.log_mul hq_pos.ne' (lt_of_lt_of_le hPza_pos hZ1_lo).ne'
  clear_value ya yb za zb
  have hdiff_lo : Real.log ya - Real.log zb - Real.log 2 ≤
      sge1Tilt T0 - sge1Tilt (T0 - 1) - Real.log 2 := by
    have : yTilt ya - yTilt zb = Real.log ya - Real.log zb := by unfold yTilt; ring
    linarith only [hl0_ge, hl1_le, this]
  have hdiff_hi : sge1Tilt T0 - sge1Tilt (T0 - 1) - Real.log 2 ≤
      Real.log yb - Real.log za - Real.log 2 := by
    have : yTilt yb - yTilt za = Real.log yb - Real.log za := by unfold yTilt; ring
    linarith only [hl0_le, hl1_ge, this]
  dsimp [kappa_sing, T0] at hlog_prod hdiff_lo hdiff_hi hlog_Z1_lb hlog_Z1_ub ⊢
  rw [hlog_prod]
  have hnum_pos : 0 < (3 * (0.6931471803 : ℝ) + 8185659289 / 31250000000) -
      (3 * (0.6931471808 : ℝ) - 474754875981 / 1000000000000) - 0.6931471808 := by norm_num
  have hq_div_lo :
      ((3 * (0.6931471803 : ℝ) + 8185659289 / 31250000000) -
        (3 * (0.6931471808 : ℝ) - 474754875981 / 1000000000000) - 0.6931471808) /
        (4 * 0.6931471808) ≤
      (sge1Tilt (phaseTarget 0) - sge1Tilt (phaseTarget 0 - 1) - Real.log 2) / (4 * Real.log 2) :=
    div_le_div₀ (by linarith only [hnum_pos, hlog_ya_lb, hlog_zb_ub, hqhi, hdiff_lo])
      (by linarith only [hlog_ya_lb, hlog_zb_ub, hqhi, hdiff_lo])
      (by positivity) (by linarith only [hqhi])
  have hq_div_hi :
      (sge1Tilt (phaseTarget 0) - sge1Tilt (phaseTarget 0 - 1) - Real.log 2) / (4 * Real.log 2) ≤
      ((4 * (0.6931471808 : ℝ) - 215593417889 / 500000000000) -
        (2 * (0.6931471803 : ℝ) + 218352090227 / 1000000000000) - 0.6931471803) /
        (4 * 0.6931471803) :=
    div_le_div₀ (by norm_num)
      (by linarith only [hlog_yb_ub, hlog_za_lb, hqlo, hdiff_hi])
      (by norm_num) (by linarith only [hqlo])
  exact ⟨by linarith only [hq_div_lo, hlog_q_lb, hlog_Z1_lb],
    by linarith only [hq_div_hi, hlog_q_ub, hlog_Z1_ub]⟩

private theorem zeroPhase_singularity_and_limits_v16 :
    let Psi : ℝ → ℝ := Psi_v16
    let kappa_sing : ℝ :=
      (sge1Tilt (phaseTarget 0) - sge1Tilt (phaseTarget 0 - 1) - Real.log 2) /
          (4 * Real.log 2) +
        (1 / 4 : ℝ) * Real.log (Real.log 2 * partitionFn Sge1 (sge1Tilt (phaseTarget 0 - 1)))
    (22 / 25 : ℝ) < kappa_sing ∧ kappa_sing < 89 / 100 ∧
      Tendsto (fun d : ℝ ↦ deriv Psi d - (1 / 4 : ℝ) * Real.log d)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds kappa_sing) ∧
      Tendsto (fun d : ℝ ↦ deriv Psi d / Real.log (1 / d))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 4 : ℝ))) ∧
      Tendsto (fun d : ℝ ↦ (Psi 0 - Psi d) / (d * Real.log (1 / d)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 4 : ℝ)) := by
  intro Psi kappa_sing
  have hPsi_def : Psi = Psi_v16 := rfl
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨h2lo, _⟩ := two_div_log_two_bounds_d8_v16
  obtain ⟨⟨hx0_lo, hx0_hi⟩, _, _, _⟩ := criticalPhaseX0_bounds_and_sign
  have hx0_pos : 0 < criticalPhaseX0 := lt_trans (by norm_num) hx0_lo
  have hx0_lt1 : criticalPhaseX0 < 1 := lt_trans hx0_hi (by norm_num)
  obtain ⟨_, _, _, _, hPsi_cont, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    boundaryPenaltyPsi_c1_convex_and_quadratic_bounds
  change ContinuousOn Psi (Set.Ico 0 1) at hPsi_cont
  have hPsi_d1_on := boundaryPenaltyPsi_deriv1_on_v16
  have hkappa_sing_bds : (22 / 25 : ℝ) < kappa_sing ∧ kappa_sing < 89 / 100 := kappa_sing_bounds_v16
  -- `Tendsto (fun d ↦ deriv Psi d - (1/4) * Real.log d) (nhdsWithin 0 (Ioi 0)) (nhds kappa_sing)`:
  have htend_sing :
      Tendsto (fun d : ℝ ↦ deriv Psi d - (1 / 4 : ℝ) * Real.log d)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds kappa_sing) := by
    have ht_θ0 : Tendsto capThresholdTheta (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc := (continuousOn_capThresholdTheta 0 ⟨le_rfl, hx0_pos.le⟩).tendsto
      rw [capThresholdTheta_zero] at hc
      refine hc.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hx0_pos)] with x h1 h2
      have h1' : 0 < x := h1
      exact ⟨h1'.le, h2.le⟩
    have ht_ratio : Tendsto (fun d : ℝ ↦ capThresholdTheta d / d) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Real.log 2)) := by
      have hlb_tend : Tendsto (fun d : ℝ ↦ Real.log 2 - (Real.log 2) ^ 2 * d)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log 2)) := by
        have hc := ((continuous_const.sub (continuous_const.mul continuous_id) :
          Continuous fun d : ℝ ↦ Real.log 2 - (Real.log 2) ^ 2 * d).tendsto 0).mono_left
          (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0)
        simpa using hc
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tend tendsto_const_nhds ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hx0_pos)] with d hd_pos hd_lt
        have hd_pos' : 0 < d := hd_pos
        obtain ⟨⟨_, hθ_qd⟩, hθ_mem, hθ_eq⟩ := capThresholdTheta_pos_spec ⟨hd_pos', hd_lt.le⟩
        have hphi_hi := (phiInfAux_deriv_sharp_bounds_v16 hθ_mem).2.2.2.2.2.2
        have hval : phiInfAux (capThresholdTheta d) = -1 + Real.log 2 / 2 * d := by
          rw [half_log_two_mul_phaseTarget_sub_one] at hθ_eq; linarith
        have h1 : Real.log 2 * d < capThresholdTheta d + (capThresholdTheta d) ^ 2 := by
          linarith [hphi_hi, hval]
        have h2 : (capThresholdTheta d) ^ 2 < (Real.log 2 * d) ^ 2 :=
          pow_lt_pow_left₀ hθ_qd hθ_mem.1.le (by norm_num)
        rw [le_div_iff₀ hd_pos']
        have : (Real.log 2 - (Real.log 2) ^ 2 * d) * d = Real.log 2 * d - (Real.log 2 * d) ^ 2 := by ring
        linarith
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hx0_pos)] with d hd_pos hd_lt
        have hd_pos' : 0 < d := hd_pos
        exact (div_le_iff₀ hd_pos').mpr (capThresholdTheta_pos_spec ⟨hd_pos', hd_lt.le⟩).1.2.le
    have ht_θ1_q : Tendsto θ1_fn_v16 (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log 2)) := by
      have hlo_t : Tendsto (fun x : ℝ ↦ Real.log 2 * (1 - capThresholdTheta x))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log 2)) := by
        have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_θ0).const_mul (Real.log 2)
        rwa [sub_zero, mul_one] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t tendsto_const_nhds ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hx0_pos)] with d hd_pos hd_lt
        exact (hasDerivAt_capThresholdTheta_v16 ⟨hd_pos, hd_lt⟩).2.2.1.le
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hx0_pos)] with d hd_pos hd_lt
        exact (hasDerivAt_capThresholdTheta_v16 ⟨hd_pos, hd_lt⟩).2.2.2.1.le
    have ht_rem_log : Tendsto (fun d : ℝ ↦ (θ1_fn_v16 d - Real.log 2) * Real.log d)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hmullog : Tendsto (fun d : ℝ ↦ (Real.log 2) ^ 2 * (d * |Real.log d|))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : Tendsto (fun d : ℝ ↦ d * Real.log d) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have h0 := (Real.continuous_mul_log.tendsto (0 : ℝ)).mono_left
            (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0)
          rwa [zero_mul] at h0
        have ha : Tendsto (fun d : ℝ ↦ (Real.log 2) ^ 2 * |d * Real.log d|)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have h1 := hc.abs.const_mul ((Real.log 2) ^ 2)
          rwa [abs_zero, mul_zero] at h1
        refine ha.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with d hd_pos
        have hd_pos' : 0 < d := hd_pos
        rw [abs_mul, abs_of_pos hd_pos']
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmullog
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hx0_pos)] with d hd_pos hd_lt
      have hd_pos' : 0 < d := hd_pos
      obtain ⟨_, _, hlo_q, hhi_q, _, _⟩ := hasDerivAt_capThresholdTheta_v16 ⟨hd_pos', hd_lt⟩
      obtain ⟨⟨_, hθ_qd⟩, _, _⟩ := capThresholdTheta_pos_spec ⟨hd_pos', hd_lt.le⟩
      have habs_θ1 : |θ1_fn_v16 d - Real.log 2| ≤ (Real.log 2) ^ 2 * d := by
        rw [abs_le]
        exact ⟨by nlinarith [hlo_q, hθ_qd, hq_pos], by nlinarith [hhi_q, hq_pos, hd_pos']⟩
      rw [Real.norm_eq_abs, abs_mul]
      calc |θ1_fn_v16 d - Real.log 2| * |Real.log d|
          ≤ ((Real.log 2) ^ 2 * d) * |Real.log d| := mul_le_mul_of_nonneg_right habs_θ1 (abs_nonneg _)
        _ = (Real.log 2) ^ 2 * (d * |Real.log d|) := by ring
    have ht_T0 : Tendsto phaseTarget (nhdsWithin 0 (Set.Ioi 0)) (nhds (phaseTarget 0)) :=
      (by unfold phaseTarget; exact continuous_const.sub continuous_id : Continuous phaseTarget).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht_u0 : Tendsto u_fn_v16 (nhdsWithin 0 (Set.Ioi 0)) (nhds (phaseTarget 0 - 1)) := by
      have h := (ht_T0.sub (tendsto_const_nhds (x := (1 : ℝ)))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_θ0) (by norm_num)
      rwa [sub_zero, div_one] at h
    have hT0_gt1 : 1 < phaseTarget 0 := by unfold phaseTarget; linarith [h2lo]
    have hT0m1_gt1 : 1 < phaseTarget 0 - 1 := by unfold phaseTarget; linarith [h2lo]
    have ht_lam0 : Tendsto (fun d ↦ sge1Tilt (phaseTarget d)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (sge1Tilt (phaseTarget 0))) :=
      ((continuousOn_sge1Tilt_v16 _ hT0_gt1).continuousAt (Ioi_mem_nhds hT0_gt1)).tendsto.comp ht_T0
    have ht_μ0 : Tendsto (fun d ↦ sge1Tilt (u_fn_v16 d)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (sge1Tilt (phaseTarget 0 - 1))) :=
      ((continuousOn_sge1Tilt_v16 _ hT0m1_gt1).continuousAt (Ioi_mem_nhds hT0m1_gt1)).tendsto.comp ht_u0
    have hZ0_pos : 0 < partitionFn Sge1 (sge1Tilt (phaseTarget 0 - 1)) := by
      rw [partitionFn_Sge1_eq_shift_extendedGaussian]
      exact mul_pos (Real.exp_pos _) (extendedGaussianPartition_pos q_pos)
    have ht_logZ0 : Tendsto (fun d ↦ Real.log (partitionFn Sge1 (sge1Tilt (u_fn_v16 d))))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Real.log (partitionFn Sge1 (sge1Tilt (phaseTarget 0 - 1))))) :=
      (Real.continuousAt_log hZ0_pos.ne').tendsto.comp
        ((hasDerivAt_partitionFn_Sge1_v16 _).continuousAt.tendsto.comp ht_μ0)
    have ht_log_1mθ : Tendsto (fun d ↦ Real.log (1 - capThresholdTheta d))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1m : Tendsto (fun x : ℝ ↦ 1 - capThresholdTheta x)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht_θ0
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1m
    have ht_log_ratio : Tendsto (fun d ↦ Real.log (capThresholdTheta d / d))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (Real.log 2))) :=
      (Real.continuousAt_log hq_pos.ne').tendsto.comp ht_ratio
    have ht_comb := (((ht_lam0.sub (ht_μ0.add (tendsto_const_nhds (x := Real.log 2)))).sub
      (ht_θ1_q.mul ht_log_1mθ)).add (ht_θ1_q.mul ht_log_ratio) |>.add ht_rem_log |>.add
      (ht_θ1_q.mul ht_logZ0)).div_const (4 * Real.log 2)
    have hlim_id :
        (((sge1Tilt (phaseTarget 0) - (sge1Tilt (phaseTarget 0 - 1) + Real.log 2) -
          Real.log 2 * 0 + Real.log 2 * Real.log (Real.log 2) + 0 +
          Real.log 2 * Real.log (partitionFn Sge1 (sge1Tilt (phaseTarget 0 - 1)))) /
          (4 * Real.log 2))) = kappa_sing := by
      dsimp [kappa_sing]
      rw [Real.log_mul hq_pos.ne' hZ0_pos.ne']
      field_simp [hq_pos.ne']; ring
    rw [← hlim_id, hPsi_def]
    refine ht_comb.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hx0_pos)] with d hd_pos hd_lt
    have hd_pos' : 0 < d := hd_pos
    rw [(hPsi_d1_on d ⟨hd_pos', hd_lt⟩).deriv]
    obtain ⟨hθ_ioo, -, -, -, -, -⟩ := hasDerivAt_capThresholdTheta_v16 ⟨hd_pos', hd_lt⟩
    have h1mθ_pos : 0 < 1 - capThresholdTheta d := by linarith [hθ_ioo.2]
    have hlog_split :
        Real.log ((1 - capThresholdTheta d) / capThresholdTheta d) =
          Real.log (1 - capThresholdTheta d) - Real.log (capThresholdTheta d / d) - Real.log d := by
      rw [Real.log_div h1mθ_pos.ne' hθ_ioo.1.ne', Real.log_div hθ_ioo.1.ne' hd_pos'.ne']; ring
    unfold Psi1_v16
    rw [hlog_split]
    field_simp [hq_pos.ne']; ring
  -- `Tendsto (fun d ↦ deriv Psi d / Real.log (1 / d)) (nhdsWithin 0 (Ioi 0)) (nhds (-1/4))`:
  have hlog_inv_atTop : Tendsto (fun d : ℝ ↦ Real.log (1 / d)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (Real.exp_pos (-B)))] with
      d hd_pos hd_lt
    have hd_pos' : 0 < d := hd_pos
    rw [one_div, Real.log_inv]
    have := Real.log_lt_log hd_pos' hd_lt
    rw [Real.log_exp] at this; linarith
  have htend_d1_ratio :
      Tendsto (fun d : ℝ ↦ deriv Psi d / Real.log (1 / d))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 4 : ℝ))) := by
    have hdiv0 : Tendsto (fun d : ℝ ↦ (deriv Psi d - (1 / 4 : ℝ) * Real.log d) / Real.log (1 / d))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      htend_sing.div_atTop hlog_inv_atTop
    have hsum := (tendsto_const_nhds (x := -(1 / 4 : ℝ))).add hdiv0
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with d hd_pos hd_lt1
    have hd_pos' : 0 < d := hd_pos
    have hlog_neg : Real.log d < 0 := Real.log_neg hd_pos' hd_lt1
    have hlog_pos : 0 < Real.log (1 / d) := by rw [one_div, Real.log_inv]; linarith only [hlog_neg]
    have hlog_d : Real.log d = -Real.log (1 / d) := by rw [one_div, Real.log_inv, neg_neg]
    rw [hlog_d]; field_simp [hlog_pos.ne']; ring
  -- `Tendsto (fun d ↦ (Psi 0 - Psi d) / (d * Real.log (1 / d))) (nhdsWithin 0 (Ioi 0)) (nhds (1/4))`:
  have htend_sec_ratio :
      Tendsto (fun d : ℝ ↦ (Psi 0 - Psi d) / (d * Real.log (1 / d)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 4 : ℝ)) := by
    have hnear := htend_sing.eventually (Metric.ball_mem_nhds kappa_sing zero_lt_one)
    obtain ⟨U, hU_open, h0_U, hUV⟩ := mem_nhdsWithin.mp hnear
    obtain ⟨r₀, hr₀_pos, hr₀_U⟩ := Metric.isOpen_iff.mp hU_open 0 h0_U
    set r : ℝ := min (min (criticalPhaseX0 / 2) (1 / 2)) (r₀ / 2)
    have hr_pos : 0 < r := lt_min (lt_min (half_pos hx0_pos) (by norm_num)) (half_pos hr₀_pos)
    set M_bd : ℝ := |kappa_sing| + 1
    have hd1_near_bd : ∀ t ∈ Set.Ioo (0 : ℝ) r,
        |deriv Psi t - (1 / 4 : ℝ) * Real.log t| ≤ M_bd := by
      intro t ht
      have ht_U : t ∈ U := hr₀_U (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact ht.2.trans_le ((min_le_right _ _).trans (half_lt_self hr₀_pos).le))
      have hd : dist (deriv Psi t - (1 / 4 : ℝ) * Real.log t) kappa_sing < 1 := hUV ⟨ht_U, ht.1⟩
      rw [Real.dist_eq] at hd
      have hsub := abs_sub_abs_le_abs_sub (deriv Psi t - (1 / 4 : ℝ) * Real.log t) kappa_sing
      dsimp [M_bd]; linarith [hsub, hd.le]
    let F_log : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * (t * Real.log t - t)
    have hFlog_cont : Continuous F_log :=
      continuous_const.mul (Real.continuous_mul_log.sub continuous_id)
    have hFlog_deriv : ∀ t > 0, HasDerivAt F_log ((1 / 4 : ℝ) * Real.log t) t := fun t ht ↦ by
      have hd_tl : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (1 * Real.log t + t * t⁻¹) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')
      exact ((hd_tl.sub (hasDerivAt_id t)).const_mul (1 / 4 : ℝ)).congr_deriv
        (by field_simp [ht.ne']; ring)
    have hint_bd : ∀ d ∈ Set.Ioo (0 : ℝ) r,
        |(Psi 0 - Psi d) + F_log d| ≤ M_bd * d := by
      intro d hd
      have hd_lt_x0 : d < criticalPhaseX0 :=
        hd.2.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (half_lt_self hx0_pos).le)
      have hsub_01 : Set.Icc 0 d ⊆ Set.Ico (0 : ℝ) 1 :=
        fun x hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 (lt_trans hd_lt_x0 hx0_lt1)⟩
      let g_p : ℝ → ℝ := fun t ↦ Psi t - F_log t - M_bd * t
      let g_m : ℝ → ℝ := fun t ↦ F_log t - Psi t - M_bd * t
      have hanti_p : AntitoneOn g_p (Set.Icc 0 d) := by
        apply antitoneOn_of_deriv_nonpos (f := g_p) (convex_Icc 0 d)
          (((hPsi_cont.mono hsub_01).sub hFlog_cont.continuousOn).sub
            (continuous_const.mul continuous_id).continuousOn)
        · intro t ht; rw [interior_Icc] at ht
          exact (((hPsi_d1_on t ⟨ht.1, lt_trans ht.2 hd_lt_x0⟩).differentiableAt.sub
            (hFlog_deriv t ht.1).differentiableAt).sub
            ((hasDerivAt_id t).const_mul M_bd).differentiableAt).differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht
          have hd_p : HasDerivAt g_p (Psi1_v16 t - (1 / 4 : ℝ) * Real.log t - M_bd * 1) t :=
            ((hPsi_def ▸ hPsi_d1_on t ⟨ht.1, lt_trans ht.2 hd_lt_x0⟩).sub (hFlog_deriv t ht.1)).sub
              ((hasDerivAt_id t).const_mul M_bd)
          rw [hd_p.deriv]
          have hb := (abs_le.mp (hd1_near_bd t ⟨ht.1, lt_trans ht.2 hd.2⟩)).2
          rw [hPsi_def, (hPsi_d1_on t ⟨ht.1, lt_trans ht.2 hd_lt_x0⟩).deriv] at hb; linarith
      have hanti_m : AntitoneOn g_m (Set.Icc 0 d) := by
        apply antitoneOn_of_deriv_nonpos (f := g_m) (convex_Icc 0 d)
          ((hFlog_cont.continuousOn.sub (hPsi_cont.mono hsub_01)).sub
            (continuous_const.mul continuous_id).continuousOn)
        · intro t ht; rw [interior_Icc] at ht
          exact (((hFlog_deriv t ht.1).differentiableAt.sub
            (hPsi_d1_on t ⟨ht.1, lt_trans ht.2 hd_lt_x0⟩).differentiableAt).sub
            ((hasDerivAt_id t).const_mul M_bd).differentiableAt).differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht
          have hd_m : HasDerivAt g_m ((1 / 4 : ℝ) * Real.log t - Psi1_v16 t - M_bd * 1) t :=
            ((hFlog_deriv t ht.1).sub (hPsi_def ▸ hPsi_d1_on t ⟨ht.1, lt_trans ht.2 hd_lt_x0⟩)).sub
              ((hasDerivAt_id t).const_mul M_bd)
          rw [hd_m.deriv]
          have hb := (abs_le.mp (hd1_near_bd t ⟨ht.1, lt_trans ht.2 hd.2⟩)).1
          rw [hPsi_def, (hPsi_d1_on t ⟨ht.1, lt_trans ht.2 hd_lt_x0⟩).deriv] at hb; linarith
      have h1 := hanti_p ⟨le_rfl, hd.1.le⟩ ⟨hd.1.le, le_rfl⟩ hd.1.le
      have h2 := hanti_m ⟨le_rfl, hd.1.le⟩ ⟨hd.1.le, le_rfl⟩ hd.1.le
      have hF0 : F_log 0 = 0 := by simp [F_log]
      dsimp [g_p, g_m] at h1 h2; rw [hF0, mul_zero, sub_zero] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have herr0 : Tendsto (fun d : ℝ ↦ (M_bd + 1 / 4) / Real.log (1 / d))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog_inv_atTop
    rw [Metric.tendsto_nhds]
    intro eps heps
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr_pos),
      herr0.eventually (gt_mem_nhds heps)] with d hd_pos hd_lt_r herr_lt
    have hd_pos' : 0 < d := hd_pos
    have hd_lt_half : d < 1 / 2 :=
      hd_lt_r.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hlog_inv_pos : 0 < Real.log (1 / d) := by
      rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg hd_pos' (by linarith))
    have hrew : (Psi 0 - Psi d) / (d * Real.log (1 / d)) - 1 / 4 =
        (((Psi 0 - Psi d) + F_log d) / d + 1 / 4) / Real.log (1 / d) := by
      dsimp [F_log]
      have hlog_d : Real.log d = -Real.log (1 / d) := by rw [one_div, Real.log_inv, neg_neg]
      rw [hlog_d]; field_simp [hd_pos'.ne', hlog_inv_pos.ne']; ring
    have hb := hint_bd d ⟨hd_pos', hd_lt_r⟩
    have hnum_le : |((Psi 0 - Psi d) + F_log d) / d + 1 / 4| ≤ M_bd + 1 / 4 := by
      have hd_div : |((Psi 0 - Psi d) + F_log d) / d| ≤ M_bd := by
        rw [abs_div, abs_of_pos hd_pos', div_le_iff₀ hd_pos']; exact hb
      exact (abs_add_le _ _).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith)
    rw [Real.dist_eq, hrew, abs_div, abs_of_pos hlog_inv_pos]
    exact (div_le_div_of_nonneg_right hnum_le hlog_inv_pos.le).trans_lt herr_lt
  exact ⟨hkappa_sing_bds.1, hkappa_sing_bds.2, htend_sing, htend_d1_ratio, htend_sec_ratio⟩

private theorem psi80_log_certs_v16 :
    Real.log (sge1Bound9Y_v16 (1029 / 100)) ≤
        10 * (0.6931471808 : ℝ) - 329479909 / 500000000 ∧
      3 * (0.6931471803 : ℝ) + 251731007 / 1000000000 ≤ Real.log (1029 / 100) ∧
      5 * (0.6931471803 : ℝ) + 385518439 / 1000000000 ≤
        Real.log (ninePartY_v16 (2511 / 500)) ∧
      Real.log (2511 / 500) ≤ 3 * (0.6931471808 : ℝ) - 465613263 / 1000000000 ∧
      Real.log (2513 / 500) ≤ 3 * (0.6931471808 : ℝ) - 116204271 / 250000000 ∧
      Real.log (43 / 5000) ≤ -(6 * (0.6931471803 : ℝ) + 597109753 / 1000000000) := by
  have hqlo := Real.log_two_gt_d9
  have hqhi := Real.log_two_lt_d9
  have hl_U80 : Real.log (sge1Bound9Y_v16 (1029 / 100)) ≤
      10 * (0.6931471808 : ℝ) - 329479909 / 500000000 := by
    have hc : -(10 * (0.6931471808 : ℝ)) ≤ Real.log (1 / 1024) := by
      rw [one_div, Real.log_inv, show (1024 : ℝ) = 2 ^ (10 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith only [hqhi]
    have hinv := log_ge_of_artanh (m := 1 / sge1Bound9Y_v16 (1029 / 100)) (c := 1 / 1024)
      (u := 79513419 / 250000000) (lc := -(10 * (0.6931471808 : ℝ))) (L := 329479909 / 500000000)
      (by norm_num) hc (by norm_num) (by norm_num)
      (by unfold sge1Bound9Y_v16 ninePartY_v16 sevenPartY; norm_num) 5
      (by norm_num [Finset.sum_range_succ])
    rw [one_div, Real.log_inv] at hinv; linarith only [hinv]
  have hl_y80 : 3 * (0.6931471803 : ℝ) + 251731007 / 1000000000 ≤ Real.log (1029 / 100) := by
    have hc : 3 * (0.6931471803 : ℝ) ≤ Real.log 8 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [hqlo]
    exact log_ge_of_artanh (m := 1029 / 100) (c := 8) (u := 12520503 / 100000000)
      (lc := 3 * (0.6931471803 : ℝ)) (L := 251731007 / 1000000000)
      (by norm_num) hc (by norm_num) (by norm_num) (by norm_num) 5
      (by norm_num [Finset.sum_range_succ])
  have hl_Pz80 : 5 * (0.6931471803 : ℝ) + 385518439 / 1000000000 ≤
      Real.log (ninePartY_v16 (2511 / 500)) := by
    have hc : 5 * (0.6931471803 : ℝ) ≤ Real.log 32 := by
      rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [hqlo]
    exact log_ge_of_artanh (m := ninePartY_v16 (2511 / 500)) (c := 32)
      (u := 190406783 / 1000000000) (lc := 5 * (0.6931471803 : ℝ)) (L := 385518439 / 1000000000)
      (by norm_num) hc (by norm_num) (by norm_num)
      (by unfold ninePartY_v16 sevenPartY; norm_num) 5
      (by norm_num [Finset.sum_range_succ])
  have hl_za80 : Real.log (2511 / 500) ≤ 3 * (0.6931471808 : ℝ) - 465613263 / 1000000000 := by
    have hc : -(3 * (0.6931471808 : ℝ)) ≤ Real.log (1 / 8) := by
      rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith only [hqhi]
    have hinv := log_ge_of_artanh (m := 500 / 2511) (c := 1 / 8)
      (u := 228689909 / 1000000000) (lc := -(3 * (0.6931471808 : ℝ))) (L := 465613263 / 1000000000)
      (by norm_num) hc (by norm_num) (by norm_num) (by norm_num) 5
      (by norm_num [Finset.sum_range_succ])
    rw [show (500 / 2511 : ℝ) = (2511 / 500 : ℝ)⁻¹ by norm_num, Real.log_inv] at hinv
    linarith only [hinv]
  have hl_zb80 : Real.log (2513 / 500) ≤ 3 * (0.6931471808 : ℝ) - 116204271 / 250000000 := by
    have hc : -(3 * (0.6931471808 : ℝ)) ≤ Real.log (1 / 8) := by
      rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith only [hqhi]
    have hinv := log_ge_of_artanh (m := 500 / 2513) (c := 1 / 8)
      (u := 45662521 / 200000000) (lc := -(3 * (0.6931471808 : ℝ))) (L := 116204271 / 250000000)
      (by norm_num) hc (by norm_num) (by norm_num) (by norm_num) 5
      (by norm_num [Finset.sum_range_succ])
    rw [show (500 / 2513 : ℝ) = (2513 / 500 : ℝ)⁻¹ by norm_num, Real.log_inv] at hinv
    linarith only [hinv]
  have hl_p0 : Real.log (43 / 5000) ≤ -(6 * (0.6931471803 : ℝ) + 597109753 / 1000000000) := by
    have hc : 6 * (0.6931471803 : ℝ) ≤ Real.log 64 := by
      rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [hqlo]
    have hinv := log_ge_of_artanh (m := 5000 / 43) (c := 64)
      (u := 3624871 / 12500000) (lc := 6 * (0.6931471803 : ℝ)) (L := 597109753 / 1000000000)
      (by norm_num) hc (by norm_num) (by norm_num) (by norm_num) 5
      (by norm_num [Finset.sum_range_succ])
    rw [show (5000 / 43 : ℝ) = (43 / 5000 : ℝ)⁻¹ by norm_num, Real.log_inv] at hinv
    linarith only [hinv]
  exact ⟨hl_U80, hl_y80, hl_Pz80, hl_za80, hl_zb80, hl_p0⟩

private theorem psi_at_one_div_80_lt_v16 : Psi_v16 (1 / 80) < 16 / 10000 := by
  have hqlo := Real.log_two_gt_d9
  have hqhi := Real.log_two_lt_d9
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v16
  obtain ⟨⟨hx0_lo, _⟩, _, _, _⟩ := criticalPhaseX0_bounds_and_sign
  have hd80 : (1 / 80 : ℝ) ∈ Set.Ioo (0 : ℝ) criticalPhaseX0 :=
    ⟨by norm_num, by linarith only [hx0_lo]⟩
  set T80 : ℝ := phaseTarget (1 / 80)
  have hT80_gt3 : 3 < T80 := by unfold T80 phaseTarget; linarith only [h2lo]
  have hp0_mem : (43 / 5000 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlog_1mp0 : Real.log (1 - (43 / 5000 : ℝ)) <
      -(43 / 5000 : ℝ) - (43 / 5000 : ℝ) ^ 2 / 2 - (43 / 5000 : ℝ) ^ 3 / 3 :=
    (phiInfAux_deriv_sharp_bounds_v16 hp0_mem).2.2.2.2.2.1
  have hg_p0_lt : phiInfAux (43 / 5000) < -1 + Real.log 2 / 2 * (1 / 80) := by
    unfold phiInfAux
    have h1 : (1 - (43 / 5000 : ℝ)) * Real.log (1 - (43 / 5000 : ℝ)) / (43 / 5000) <
        (1 - (43 / 5000 : ℝ)) * (-(43 / 5000 : ℝ) - (43 / 5000 : ℝ) ^ 2 / 2 - (43 / 5000 : ℝ) ^ 3 / 3) /
          (43 / 5000) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlog_1mp0 (by norm_num)) (by norm_num)
    have h2 : (1 - (43 / 5000 : ℝ)) *
        (-(43 / 5000 : ℝ) - (43 / 5000 : ℝ) ^ 2 / 2 - (43 / 5000 : ℝ) ^ 3 / 3) / (43 / 5000) <
        -1 + 0.6931471803 / 2 * (1 / 80) := by norm_num
    linarith only [h1, h2, hqlo]
  obtain ⟨_, hθ80_mem, hθ80_zero⟩ := capThresholdTheta_pos_spec ⟨hd80.1, hd80.2.le⟩
  have hg_θ80_eq : phiInfAux (capThresholdTheta (1 / 80)) = -1 + Real.log 2 / 2 * (1 / 80) := by
    rw [half_log_two_mul_phaseTarget_sub_one] at hθ80_zero; linarith only [hθ80_zero]
  have hp0_lt_θ80 : (43 / 5000 : ℝ) < capThresholdTheta (1 / 80) := by
    by_contra hge
    have hm := strictMonoOn_phiInfAux.monotoneOn hθ80_mem hp0_mem (not_lt.mp hge)
    linarith only [hm, hg_p0_lt, hg_θ80_eq]
  have hθ80_lt_p1 : capThresholdTheta (1 / 80) < p1Inf (1 / 80) :=
    capThresholdTheta_lt_p1Inf_of_lt_x0 ⟨hd80.1.le, hd80.2⟩
  have hcap_mono := (cappedDualValue_Sge1_concave_strictMono_and_eq_dualValue
    (T := T80) (by linarith only [hT80_gt3] : 2 < T80)).2.1
  have hFstar_gt : cappedDualValue Sge1 (43 / 5000) T80 < F_star_v16 (1 / 80) := by
    unfold F_star_v16; rw [if_pos hd80.2.le]
    exact hcap_mono ⟨by norm_num, (hp0_lt_θ80.trans hθ80_lt_p1).le⟩
      ⟨hθ80_mem.1.le, hθ80_lt_p1.le⟩ hp0_lt_θ80
  set u80 : ℝ := (T80 - 1) / (1 - 43 / 5000)
  have hu80_gt1 : 1 < u80 := by
    dsimp [u80]; rw [lt_div_iff₀ (by norm_num)]; linarith only [hT80_gt3]
  have hFcap_eq : cappedDualValue Sge1 (43 / 5000) T80 =
      binEntropy (43 / 5000) - Real.log 2 * (T80 - 1 / 2) + (1 - 43 / 5000) * dualValue Sge1 u80 := by
    have hdiff_eq : Sge1 \ {1} = shiftSupportOne Sge1 := by
      ext j; simp only [shiftSupportOne, Sge1, Set.mem_setOf_eq, Set.mem_sdiff,
        Set.mem_singleton_iff]; omega
    have harg : (T80 - 43 / 5000) / (1 - 43 / 5000) = u80 + 1 := by
      dsimp [u80]; ring
    have hsh := dualValue_shiftSupportOne (S := Sge1) (T := u80) ⟨1, show (1 : ℤ) ≤ 1 from le_rfl⟩
      ⟨Real.log (partitionFn Sge1 (sge1Tilt u80)) - sge1Tilt u80 * u80, by
        rintro _ ⟨l, rfl⟩; exact log_partitionFn_Sge1_sub_ge_at_tilt_v16 hu80_gt1 l⟩
    unfold cappedDualValue; rw [hdiff_eq, harg, hsh]
    generalize dualValue Sge1 u80 = DV; generalize binEntropy (43 / 5000) = BE; ring
  have hbr_T80 := dualValue_Sge1_bounds_of_yTilt_bracket_v16
    (ya := 1029 / 100) (yb := 1031 / 100) (T := T80)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold nineMeanY_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num)
    (by have hb : sge1MeanUb9Y_v16 (1029 / 100) < 1 + 288539008 / 100000000 - 1 / 80 := by
          unfold sge1MeanUb9Y_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num
        unfold T80 phaseTarget; linarith only [hb, h2lo])
    (by have hb : 1 + 288539009 / 100000000 - 1 / 80 < nineMeanY_v16 (1031 / 100) := by
          unfold nineMeanY_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num
        unfold T80 phaseTarget; linarith only [hb, h2hi])
  have hbr_u80 := dualValue_Sge1_bounds_of_yTilt_bracket_v16
    (ya := 2511 / 500) (yb := 2513 / 500) (T := u80)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold nineMeanY_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num)
    (by have hb : sge1MeanUb9Y_v16 (2511 / 500) < (288539008 / 100000000 - 1 / 80) / (1 - 43 / 5000) := by
          unfold sge1MeanUb9Y_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num
        dsimp [u80]; rw [le_div_iff₀ (by norm_num)]
        have hm := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 43 / 5000)).mp hb
        unfold T80 phaseTarget; linarith only [h2lo, hm])
    (by have hb : (288539009 / 100000000 - 1 / 80) / (1 - 43 / 5000) < nineMeanY_v16 (2513 / 500) := by
          unfold nineMeanY_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num
        dsimp [u80]; rw [div_le_iff₀ (by norm_num)]
        have hm := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 1 - 43 / 5000)).mp hb
        unfold T80 phaseTarget; linarith only [h2hi, hm])
  obtain ⟨hl_U80, hl_y80, hl_Pz80, hl_za80, hl_zb80, hl_p0⟩ := psi80_log_certs_v16
  have hT80_lo : 1 + 288539008 / 100000000 - 1 / 80 < T80 := by unfold T80 phaseTarget; linarith only [h2lo]
  have hT80_hi : T80 < 1 + 288539009 / 100000000 - 1 / 80 := by unfold T80 phaseTarget; linarith only [h2hi]
  have hu80_le_hi : u80 ≤ (288539009 / 100000000 - 1 / 80) / (1 - 43 / 5000) := by
    dsimp [u80]; exact div_le_div_of_nonneg_right (by linarith only [hT80_hi]) (by norm_num)
  have hu80_sub_nn : 0 ≤ u80 - nineMeanY_v16 (2511 / 500) := by
    have hb : nineMeanY_v16 (2511 / 500) < (288539008 / 100000000 - 1 / 80) / (1 - 43 / 5000) := by
      unfold nineMeanY_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num
    have hlo : (288539008 / 100000000 - 1 / 80) / (1 - 43 / 5000) ≤ u80 := by
      dsimp [u80]; exact div_le_div_of_nonneg_right (by linarith only [hT80_lo]) (by norm_num)
    linarith only [hb, hlo]
  have hF1_ub : dualValue Sge1 T80 ≤
      (10 * (0.6931471808 : ℝ) - 329479909 / 500000000) -
        (0.6931471803 / 2 + 3 * 0.6931471803 + 251731007 / 1000000000) *
          (1 + 288539008 / 100000000 - 1 / 80) := by
    have hy_lo : 0.6931471803 / 2 + 3 * 0.6931471803 + 251731007 / 1000000000 ≤ yTilt (1029 / 100) := by
      unfold yTilt; linarith only [hqlo, hl_y80]
    have hm := mul_le_mul hy_lo hT80_lo.le (by norm_num) (by linarith only [hy_lo])
    have hb2 := hbr_T80.2
    linarith only [hb2, hl_U80, hm]
  have hFu_lb :
      (5 * (0.6931471803 : ℝ) + 385518439 / 1000000000) -
          (0.6931471808 / 2 + 3 * 0.6931471808 - 465613263 / 1000000000) * nineMeanY_v16 (2511 / 500) -
          (0.6931471808 / 2 + 3 * 0.6931471808 - 116204271 / 250000000) *
            ((288539009 / 100000000 - 1 / 80) / (1 - 43 / 5000) - nineMeanY_v16 (2511 / 500)) ≤
        dualValue Sge1 u80 := by
    have hza_hi : yTilt (2511 / 500) ≤ 0.6931471808 / 2 + 3 * 0.6931471808 - 465613263 / 1000000000 := by
      unfold yTilt; linarith only [hqhi, hl_za80]
    have hzb_hi : yTilt (2513 / 500) ≤ 0.6931471808 / 2 + 3 * 0.6931471808 - 116204271 / 250000000 := by
      unfold yTilt; linarith only [hqhi, hl_zb80]
    have hmean_nn : 0 ≤ nineMeanY_v16 (2511 / 500) := by
      unfold nineMeanY_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num
    have hm1 := mul_le_mul_of_nonneg_right hza_hi hmean_nn
    have hm2 := mul_le_mul hzb_hi (sub_le_sub_right hu80_le_hi _) hu80_sub_nn (by norm_num)
    have hb1 := hbr_u80.1
    linarith only [hb1, hl_Pz80, hm1, hm2]
  have hbin_lb :
      -(43 / 5000 : ℝ) * (-(6 * (0.6931471803 : ℝ) + 597109753 / 1000000000)) -
          (1 - (43 / 5000 : ℝ)) * (-(43 / 5000 : ℝ) - (43 / 5000 : ℝ) ^ 2 / 2 - (43 / 5000 : ℝ) ^ 3 / 3) ≤
        binEntropy (43 / 5000) := by
    unfold binEntropy
    have h1 := mul_le_mul_of_nonpos_left hl_p0 (by norm_num : (-43 / 5000 : ℝ) ≤ 0)
    have h2 := mul_le_mul_of_nonneg_left hlog_1mp0.le (by norm_num : (0 : ℝ) ≤ 1 - 43 / 5000)
    linarith only [h1, h2]
  have hlin_ub : Real.log 2 * (T80 - 1 / 2) ≤
      0.6931471808 * (1 + 288539009 / 100000000 - 1 / 80 - 1 / 2) :=
    mul_le_mul hqhi.le (by linarith only [hT80_hi]) (by linarith only [hT80_gt3]) (by norm_num)
  have hFcap_lb := add_le_add (sub_le_sub hbin_lb hlin_ub)
    (mul_le_mul_of_nonneg_left hFu_lb (by norm_num : (0 : ℝ) ≤ 1 - 43 / 5000))
  rw [← hFcap_eq] at hFcap_lb
  change (dualValue Sge1 T80 - F_star_v16 (1 / 80)) / (4 * Real.log 2) < 16 / 10000
  rw [div_lt_iff₀ (by positivity)]
  have hrat_final :
      ((10 * (0.6931471808 : ℝ) - 329479909 / 500000000) -
        (0.6931471803 / 2 + 3 * 0.6931471803 + 251731007 / 1000000000) *
          (1 + 288539008 / 100000000 - 1 / 80)) -
        ((-(43 / 5000 : ℝ) * (-(6 * (0.6931471803 : ℝ) + 597109753 / 1000000000)) -
          (1 - (43 / 5000 : ℝ)) * (-(43 / 5000 : ℝ) - (43 / 5000 : ℝ) ^ 2 / 2 - (43 / 5000 : ℝ) ^ 3 / 3)) -
          0.6931471808 * (1 + 288539009 / 100000000 - 1 / 80 - 1 / 2) +
          (1 - (43 / 5000 : ℝ)) *
            ((5 * (0.6931471803 : ℝ) + 385518439 / 1000000000) -
              (0.6931471808 / 2 + 3 * 0.6931471808 - 465613263 / 1000000000) *
                nineMeanY_v16 (2511 / 500) -
              (0.6931471808 / 2 + 3 * 0.6931471808 - 116204271 / 250000000) *
                ((288539009 / 100000000 - 1 / 80) / (1 - 43 / 5000) - nineMeanY_v16 (2511 / 500)))) <
      (16 / 10000 : ℝ) * (4 * 0.6931471803) := by
    unfold nineMeanY_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num
  linarith only [hF1_ub, hFcap_lb, hFstar_gt, hrat_final, hqlo]

private theorem psi1_slope_ub_v16 :
    ∀ t ∈ Set.Ioo (0 : ℝ) criticalPhaseX0,
      -Psi1_v16 t < (27 / 100 : ℝ) * (criticalPhaseX0 - t) / t + (5 / 3 : ℝ) * (criticalPhaseX0 - t) := by
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hqlo := Real.log_two_gt_d9
  have hqhi := Real.log_two_lt_d9
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v16
  obtain ⟨⟨_, hx0_hi⟩, hx0_phi, _, _⟩ := criticalPhaseX0_bounds_and_sign
  have hTx0_gt3 : 3 < phaseTarget criticalPhaseX0 := by unfold phaseTarget; linarith only [hx0_hi, h2lo]
  obtain ⟨hp10_ioo, _, _, _⟩ :=
    sge1Tilt_reduced_and_total_variance_v16 (by linarith only [hTx0_gt3] : 2 < phaseTarget criticalPhaseX0)
  intro t ht
  obtain ⟨hθ_ioo, _, _, hθ'_lt_q, _, _⟩ := hasDerivAt_capThresholdTheta_v16 ht
  set θ : ℝ := capThresholdTheta t
  set T : ℝ := phaseTarget t
  set lam : ℝ := sge1Tilt T
  set p₁ : ℝ := gibbsProb Sge1 lam 1
  set u : ℝ := u_fn_v16 t
  set u_star : ℝ := (T - 1) / (1 - p₁)
  set μ : ℝ := sge1Tilt u
  have hθ_lt_p1 : θ < p₁ := capThresholdTheta_lt_p1Inf_of_lt_x0 ⟨ht.1.le, ht.2⟩
  have hp1_ub : p₁ < 1001 / 50000 :=
    (p1Inf_and_capThresholdTheta_lt_1001_div_50000_v16.2 t ⟨ht.1.le, ht.2.le⟩).1
  have hT_gt3 : 3 < T := by unfold T phaseTarget; linarith only [ht.2, hx0_hi, h2lo]
  obtain ⟨hp1_ioo, hu_star_tilt, hlog_p1, _⟩ :=
    sge1Tilt_reduced_and_total_variance_v16 (by linarith only [hT_gt3] : 2 < T)
  change sge1Tilt u_star = lam - Real.log 2 at hu_star_tilt
  change Real.log ((1 - p₁) / p₁) = Real.log (partitionFn Sge1 (lam - Real.log 2)) at hlog_p1
  have hp1_sub_θ : p₁ - θ < Real.log 2 * (criticalPhaseX0 - t) := by
    have hmvt_g : (1 / 2 : ℝ) * (p₁ - θ) ≤ phiInfAux p₁ - phiInfAux θ :=
      Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc θ p₁)
        (continuousOn_phiInfAux.mono fun x hx ↦ ⟨lt_of_lt_of_le hθ_ioo.1 hx.1, lt_of_le_of_lt hx.2 hp1_ioo.2⟩)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact (phiInfAux_deriv_sharp_bounds_v16 ⟨lt_trans hθ_ioo.1 hx.1, lt_trans hx.2 hp1_ioo.2⟩).1.differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          obtain ⟨hd_gx, hlo_gx, _, _, _, _, _⟩ :=
            phiInfAux_deriv_sharp_bounds_v16 ⟨lt_trans hθ_ioo.1 hx.1, lt_trans hx.2 hp1_ioo.2⟩
          rw [hd_gx.deriv]; have hpos := lt_trans hθ_ioo.1 hx.1; linarith only [hpos, hlo_gx])
        θ (left_mem_Icc.mpr hθ_lt_p1.le) p₁ (right_mem_Icc.mpr hθ_lt_p1.le) hθ_lt_p1.le
    obtain ⟨_, _, hθ_zero⟩ := capThresholdTheta_pos_spec ⟨ht.1, ht.2.le⟩
    have hphi_t_eq : phiInfAux p₁ - phiInfAux θ = phiInf t := by
      change phiInfAux (p1Inf t) - phiInfAux θ = phiInf t
      unfold phiInf; dsimp [θ, T] at hθ_zero ⊢; linarith only [hθ_zero]
    have hp_lt_x0 : p1Inf t < p1Inf criticalPhaseX0 :=
      p1Inf_and_capThresholdTheta_lt_1001_div_50000_v16.1 ht.2 hx0_hi.le
    have hphi_lt : phiInfAux (p1Inf t) < phiInfAux (p1Inf criticalPhaseX0) :=
      strictMonoOn_phiInfAux hp1_ioo hp10_ioo hp_lt_x0
    have hphi_le : phiInf t < Real.log 2 / 2 * (criticalPhaseX0 - t) := by
      have h1 : phiInf t - phiInf criticalPhaseX0 =
          (phiInfAux (p1Inf t) - phiInfAux (p1Inf criticalPhaseX0)) +
            Real.log 2 / 2 * (criticalPhaseX0 - t) := by
        unfold phiInf phaseTarget; ring
      linarith only [hx0_phi, h1, hphi_lt]
    linarith only [hmvt_g, hphi_t_eq, hphi_le]
  have hθ_bi := (capThresholdTheta_biLipschitz_bounds ⟨ht.1.le, ht.2.le⟩).1
  have h1mθ_pos : 0 < 1 - θ := by linarith only [hθ_ioo.2]
  have h1mp1_pos : 0 < 1 - p₁ := by linarith only [hp1_ub]
  have hlog_odds_ub :
      Real.log ((1 - θ) / θ) - Real.log ((1 - p₁) / p₁) <
        (108 / 100 : ℝ) * (criticalPhaseX0 - t) / t := by
    rw [← Real.log_div (div_pos h1mθ_pos hθ_ioo.1).ne' (div_pos h1mp1_pos hp1_ioo.1).ne']
    have hquot : ((1 - θ) / θ) / ((1 - p₁) / p₁) = 1 + (p₁ - θ) / (θ * (1 - p₁)) := by
      field_simp [hθ_ioo.1.ne', hp1_ioo.1.ne', h1mp1_pos.ne']; ring
    rw [hquot]
    have hlog1 : Real.log (1 + (p₁ - θ) / (θ * (1 - p₁))) ≤ (p₁ - θ) / (θ * (1 - p₁)) := by
      have hq_pos_arg : 0 < (p₁ - θ) / (θ * (1 - p₁)) :=
        div_pos (sub_pos.mpr hθ_lt_p1) (mul_pos hθ_ioo.1 h1mp1_pos)
      have hb := Real.log_le_sub_one_of_pos (by linarith only [hq_pos_arg] : 0 < 1 + (p₁ - θ) / (θ * (1 - p₁)))
      linarith only [hb]
    have hden_ge : (40 / 41 : ℝ) * (1 - 1001 / 50000) * (Real.log 2 * t) ≤ θ * (1 - p₁) := by
      have h1 : 1 - 1001 / 50000 ≤ 1 - p₁ := by linarith only [hp1_ub]
      change (40 / 41 : ℝ) * Real.log 2 * t ≤ θ at hθ_bi
      have hm := mul_le_mul hθ_bi h1 (by norm_num) hθ_ioo.1.le
      linarith only [hm]
    refine hlog1.trans_lt ?_
    have hstep1 : (p₁ - θ) / (θ * (1 - p₁)) <
        (Real.log 2 * (criticalPhaseX0 - t)) / ((40 / 41 : ℝ) * (1 - 1001 / 50000) * (Real.log 2 * t)) :=
      (div_lt_div_of_pos_right hp1_sub_θ (mul_pos hθ_ioo.1 h1mp1_pos)).trans_le
        (div_le_div_of_nonneg_left (mul_nonneg hq_pos.le (sub_pos.mpr ht.2).le)
          (mul_pos (by norm_num) (mul_pos hq_pos ht.1)) hden_ge)
    have hsimp : (Real.log 2 * (criticalPhaseX0 - t)) /
        ((40 / 41 : ℝ) * (1 - 1001 / 50000) * (Real.log 2 * t)) =
        (1 / ((40 / 41 : ℝ) * (1 - 1001 / 50000))) * ((criticalPhaseX0 - t) / t) := by
      field_simp [hq_pos.ne', ht.1.ne']
    rw [hsimp] at hstep1
    have hrat : (1 / ((40 / 41 : ℝ) * (1 - 1001 / 50000)) : ℝ) < 108 / 100 := by norm_num
    have hm := mul_lt_mul_of_pos_right hrat (div_pos (sub_pos.mpr ht.2) ht.1)
    have hrew_r : (108 / 100 : ℝ) * ((criticalPhaseX0 - t) / t) =
        (108 / 100 : ℝ) * (criticalPhaseX0 - t) / t := by ring
    linarith only [hstep1, hm, hrew_r]
  have hu_gt_285 : 285 / 100 ≤ u := by
    have hu_eq : u = (T - 1) / (1 - θ) := rfl
    rw [hu_eq, le_div_iff₀ h1mθ_pos]
    have hT_lo : 3856 / 1000 ≤ T := by unfold T phaseTarget; linarith only [ht.2, hx0_hi, h2lo]
    linarith only [hT_lo, hθ_ioo.1, hθ_ioo.2]
  have hustar_lt_3 : u_star ≤ 3 := by
    dsimp [u_star]; rw [div_le_iff₀ h1mp1_pos]
    have hT_hi : T ≤ 389 / 100 := by unfold T phaseTarget; linarith only [ht.1, h2hi]
    linarith only [hT_hi, hp1_ub]
  have hu_lt_ustar : u < u_star :=
    div_lt_div_of_pos_left (by linarith only [hT_gt3]) h1mp1_pos (by linarith only [hθ_lt_p1])
  have hmean_μ : 2 + extendedGaussianMean q (μ - 2 * q) = u := by
    have hl : μ - 2 * q = extendedGaussianTilt q (u - 2) := by dsimp [μ]; unfold sge1Tilt; ring
    rw [hl, extendedGaussianMean_extendedGaussianTilt q_pos (by linarith only [hu_gt_285] : -1 < u - 2)]; ring
  have hmean_lamq : 2 + extendedGaussianMean q ((lam - Real.log 2) - 2 * q) = u_star := by
    rw [← hu_star_tilt]
    have hl : sge1Tilt u_star - 2 * q = extendedGaussianTilt q (u_star - 2) := by unfold sge1Tilt; ring
    rw [hl, extendedGaussianMean_extendedGaussianTilt q_pos (by linarith only [hu_gt_285, hu_lt_ustar] : -1 < u_star - 2)]; ring
  have hμ_lt_lamq : μ < lam - Real.log 2 := by
    by_contra hge
    have hle_m := (strictMono_extendedGaussianMean q q_pos).monotone
      (show (lam - Real.log 2) - 2 * q ≤ μ - 2 * q by linarith only [hge])
    linarith only [hle_m, hmean_μ, hmean_lamq, hu_lt_ustar]
  have hM_in : ∀ ξ ∈ Set.Icc μ (lam - Real.log 2),
      2 + extendedGaussianMean q (ξ - 2 * q) ∈ Set.Icc (285 / 100 : ℝ) 3 := fun ξ hξ ↦ by
    have hlo := (strictMono_extendedGaussianMean q q_pos).monotone (show μ - 2 * q ≤ ξ - 2 * q by linarith only [hξ.1])
    have hhi := (strictMono_extendedGaussianMean q q_pos).monotone (show ξ - 2 * q ≤ (lam - Real.log 2) - 2 * q by linarith only [hξ.2])
    exact ⟨by linarith only [hu_gt_285, hmean_μ, hlo], by linarith only [hustar_lt_3, hmean_lamq, hhi]⟩
  have hd_M_fn : ∀ ξ : ℝ, HasDerivAt (fun x : ℝ ↦ 2 + extendedGaussianMean q (x - 2 * q))
      (extendedGaussianRawVariance q (ξ - 2 * q)) ξ := fun ξ ↦ by
    have hsub : HasDerivAt (fun x : ℝ ↦ x - 2 * q) 1 ξ :=
      ((hasDerivAt_id ξ).sub (hasDerivAt_const ξ (2 * q))).congr_deriv (by ring)
    exact ((hasDerivAt_const ξ 2).add
      ((show HasDerivAt ((extendedGaussianMean q) ∘ (fun x : ℝ ↦ x - 2 * q)) _ ξ from
        HasDerivAt.comp ξ (hasDerivAt_extendedGaussianMean q (ξ - 2 * q) q_pos) hsub).congr_deriv
        (mul_one _))).congr_deriv (zero_add _)
  have htilt_gap_le : (3 / 4 : ℝ) * ((lam - Real.log 2) - μ) ≤ u_star - u := by
    have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc μ (lam - Real.log 2))
      (fun ξ _ ↦ (hd_M_fn ξ).continuousAt.continuousWithinAt)
      (fun ξ _ ↦ (hd_M_fn ξ).differentiableAt.differentiableWithinAt)
      (fun ξ hξ ↦ by
        rw [interior_Icc] at hξ; rw [(hd_M_fn ξ).deriv]
        exact (sge1RawVariance_gt_three_quarters_on_reduced_v16 ξ (hM_in ξ (Ioo_subset_Icc_self hξ))).le)
      μ (left_mem_Icc.mpr hμ_lt_lamq.le) (lam - Real.log 2) (right_mem_Icc.mpr hμ_lt_lamq.le) hμ_lt_lamq.le
    rwa [hmean_lamq, hmean_μ] at hmvt
  have hd_logZ_fn : ∀ ξ : ℝ, HasDerivAt (fun x : ℝ ↦ Real.log (partitionFn Sge1 x))
      (2 + extendedGaussianMean q (ξ - 2 * q)) ξ := fun ξ ↦ by
    have hZ_pos : 0 < partitionFn Sge1 ξ := by
      rw [partitionFn_Sge1_eq_shift_extendedGaussian]
      exact mul_pos (Real.exp_pos _) (extendedGaussianPartition_pos q_pos)
    exact ((hasDerivAt_partitionFn_Sge1_v16 ξ).log hZ_pos.ne').congr_deriv (by field_simp [hZ_pos.ne'])
  have hlogZ_diff_le :
      Real.log (partitionFn Sge1 (lam - Real.log 2)) - Real.log (partitionFn Sge1 μ) ≤
        3 * ((lam - Real.log 2) - μ) :=
    Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc μ (lam - Real.log 2))
      (fun ξ _ ↦ (hd_logZ_fn ξ).continuousAt.continuousWithinAt)
      (fun ξ _ ↦ (hd_logZ_fn ξ).differentiableAt.differentiableWithinAt)
      (fun ξ hξ ↦ by rw [interior_Icc] at hξ; rw [(hd_logZ_fn ξ).deriv]; exact (hM_in ξ (Ioo_subset_Icc_self hξ)).2)
      μ (left_mem_Icc.mpr hμ_lt_lamq.le) (lam - Real.log 2) (right_mem_Icc.mpr hμ_lt_lamq.le) hμ_lt_lamq.le
  have hustar_sub_u : u_star - u ≤ (31 / 10 : ℝ) * (p₁ - θ) := by
    have hid : u_star - u = ((T - 1) / ((1 - p₁) * (1 - θ))) * (p₁ - θ) := by
      have hu_eq : u = (T - 1) / (1 - θ) := rfl
      rw [hu_eq]; dsimp [u_star]; field_simp [h1mp1_pos.ne', h1mθ_pos.ne']; ring
    rw [hid]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith only [hθ_lt_p1])
    rw [div_le_iff₀ (mul_pos h1mp1_pos h1mθ_pos)]
    have hTm1 : T - 1 ≤ 289 / 100 := by unfold T phaseTarget; linarith only [ht.1, h2hi]
    have hden_lb : (1 - 1001 / 50000 : ℝ) ^ 2 ≤ (1 - p₁) * (1 - θ) := by
      rw [sq]
      exact mul_le_mul (by linarith only [hp1_ub]) (by linarith only [hθ_ioo.2])
        (by norm_num) (by linarith only [hp1_ub])
    have hnum_le : T - 1 ≤ (31 / 10 : ℝ) * (1 - 1001 / 50000) ^ 2 := by
      linarith only [hTm1]
    exact hnum_le.trans (mul_le_mul_of_nonneg_left hden_lb (by norm_num))
  have hZ_μ_pos : 0 < partitionFn Sge1 μ := by
    rw [partitionFn_Sge1_eq_shift_extendedGaussian]
    exact mul_pos (Real.exp_pos _) (extendedGaussianPartition_pos q_pos)
  have hlogZ_le : Real.log (partitionFn Sge1 μ) ≤ Real.log (partitionFn Sge1 (lam - Real.log 2)) :=
    Real.log_le_log hZ_μ_pos (gaussWeight_and_partitionFn_Sge1_mono_v16 hμ_lt_lamq.le).2
  have hlog_odds_gt : Real.log ((1 - p₁) / p₁) < Real.log ((1 - θ) / θ) := by
    refine Real.log_lt_log (div_pos h1mp1_pos hp1_ioo.1) ?_
    rw [div_lt_div_iff₀ hp1_ioo.1 hθ_ioo.1]; nlinarith only [hθ_lt_p1, hp1_ioo.1, hθ_ioo.1]
  have hG_pos : 0 < Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ) := by
    linarith only [hlogZ_le, hlog_odds_gt, hlog_p1]
  have hprod_lt :
      θ1_fn_v16 t * (Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ)) -
          ((lam - Real.log 2) - μ) <
        Real.log 2 * ((108 / 100 : ℝ) * (criticalPhaseX0 - t) / t) +
          (3 * Real.log 2 - 1) * ((4 / 3 : ℝ) * (31 / 10) * (Real.log 2 * (criticalPhaseX0 - t))) := by
    have hm1 : θ1_fn_v16 t * (Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ)) <
        Real.log 2 * (Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ)) :=
      mul_lt_mul_of_pos_right hθ'_lt_q hG_pos
    have hm2 : Real.log 2 * (Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ)) ≤
        Real.log 2 * ((108 / 100 : ℝ) * (criticalPhaseX0 - t) / t + 3 * ((lam - Real.log 2) - μ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlog_odds_ub, hlog_p1, hlogZ_diff_le]) hq_pos.le
    have h3q : 0 < 3 * Real.log 2 - 1 := by linarith only [hqlo]
    have hm3 : (lam - Real.log 2) - μ < (4 / 3 : ℝ) * (31 / 10) * (Real.log 2 * (criticalPhaseX0 - t)) :=
      by linarith only [htilt_gap_le, hustar_sub_u, hp1_sub_θ]
    nlinarith only [hm1, hm2, h3q, hm3]
  unfold Psi1_v16
  change -(((lam - (μ + Real.log 2)) -
      θ1_fn_v16 t * (Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ))) / (4 * Real.log 2)) < _
  rw [← neg_div, div_lt_iff₀ (by positivity)]
  have hrew_num : -((lam - (μ + Real.log 2)) -
      θ1_fn_v16 t * (Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ))) =
      θ1_fn_v16 t * (Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ)) -
        ((lam - Real.log 2) - μ) := by ring
  rw [hrew_num]
  refine hprod_lt.trans_le ?_
  have hc1 : Real.log 2 * ((108 / 100 : ℝ) * (criticalPhaseX0 - t) / t) =
      ((27 / 100 : ℝ) * (criticalPhaseX0 - t) / t) * (4 * Real.log 2) := by ring
  have hc2 : (3 * Real.log 2 - 1) * ((4 / 3 : ℝ) * (31 / 10) * (Real.log 2 * (criticalPhaseX0 - t))) ≤
      ((5 / 3 : ℝ) * (criticalPhaseX0 - t)) * (4 * Real.log 2) := by
    have hcoeff : (3 * Real.log 2 - 1) * ((4 / 3 : ℝ) * (31 / 10)) ≤ (5 / 3 : ℝ) * 4 := by
      linarith only [hqhi]
    have hm := mul_le_mul_of_nonneg_right hcoeff (mul_pos hq_pos (sub_pos.mpr ht.2)).le
    linarith only [hm]
  rw [hc1, add_mul]; exact add_le_add_right hc2 _

private theorem psi_sharp_quadratic_sandwich_v16 :
    ∀ d ∈ Set.Icc (0 : ℝ) criticalPhaseX0,
      (43 / 10 : ℝ) * (criticalPhaseX0 - d) ^ 2 ≤ Psi_v16 d ∧
        Psi_v16 d ≤ 9 * (criticalPhaseX0 - d) ^ 2 := by
  let Psi : ℝ → ℝ := Psi_v16
  have hPsi_def : Psi = Psi_v16 := rfl
  have hqhi := Real.log_two_lt_d9
  obtain ⟨⟨hx0_lo, hx0_hi⟩, _, _, _⟩ := criticalPhaseX0_bounds_and_sign
  have hx0_pos : 0 < criticalPhaseX0 := lt_trans (by norm_num) hx0_lo
  have hx0_lt1 : criticalPhaseX0 < 1 := lt_trans hx0_hi (by norm_num)
  obtain ⟨_, _, _, _, hPsi_cont, _, hC1_01, hConv_01, _, _,
    _, _, hPsi0_hi, _, _, hderiv_x0, _, _, _, hPsi_zero_ge⟩ :=
    boundaryPenaltyPsi_c1_convex_and_quadratic_bounds
  change ContinuousOn Psi (Set.Ico 0 1) at hPsi_cont
  change ContDiffOn ℝ 1 Psi (Set.Ioo 0 1) at hC1_01
  change ConvexOn ℝ (Set.Ico 0 1) Psi at hConv_01
  change Psi 0 < 731 / 100000 at hPsi0_hi
  change deriv Psi criticalPhaseX0 = 0 at hderiv_x0
  change ∀ d ∈ Set.Ico criticalPhaseX0 1, Psi d = 0 at hPsi_zero_ge
  have hCont_d1_all : ContinuousOn (deriv Psi) (Set.Ioo (0 : ℝ) 1) := by
    have h01 : ContDiffOn ℝ (0 + 1) Psi (Set.Ioo (0 : ℝ) 1) := hC1_01
    exact contDiffOn_zero.mp (((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp h01).2.2)
  have hPsi_d1_on := boundaryPenaltyPsi_deriv1_on_v16
  have hPsi_d2_on := boundaryPenaltyPsi_deriv2_on_v16
  have hPsi_80 : Psi (1 / 80) < 16 / 10000 := psi_at_one_div_80_lt_v16
  have hPsi1_slope_ub := psi1_slope_ub_v16
  -- Global quadratic sandwich `(43/10)*(x₀ - d)² ≤ Psi d ≤ 9*(x₀ - d)²` on `[0, x₀]`:
  have hPsi_sandwich : ∀ d ∈ Set.Icc (0 : ℝ) criticalPhaseX0,
      (43 / 10 : ℝ) * (criticalPhaseX0 - d) ^ 2 ≤ Psi d ∧
        Psi d ≤ 9 * (criticalPhaseX0 - d) ^ 2 := by
    intro d hd
    have hlo_4310 : (43 / 10 : ℝ) * (criticalPhaseX0 - d) ^ 2 ≤ Psi d := by
      rcases eq_or_lt_of_le hd.2 with rfl | hlt
      · rw [sub_self, zero_pow (by norm_num), mul_zero, hPsi_zero_ge criticalPhaseX0 ⟨le_rfl, hx0_lt1⟩]
      · have hd1_lt : ∀ t ∈ Set.Ioo (0 : ℝ) criticalPhaseX0,
            deriv Psi t < -(43 / 5 : ℝ) * (criticalPhaseX0 - t) := by
          intro t ht
          let h1 : ℝ → ℝ := fun x ↦ deriv Psi x + (43 / 5 : ℝ) * (criticalPhaseX0 - x)
          have hmono : StrictMonoOn h1 (Set.Icc t criticalPhaseX0) := by
            apply strictMonoOn_of_deriv_pos (f := h1) (convex_Icc t criticalPhaseX0)
              ((hCont_d1_all.mono fun x hx ↦ ⟨lt_of_lt_of_le ht.1 hx.1, lt_of_le_of_lt hx.2 hx0_lt1⟩).add
                (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn)
            intro s hs; rw [interior_Icc] at hs
            have hs_int : s ∈ Set.Ioo (0 : ℝ) criticalPhaseX0 := ⟨lt_trans ht.1 hs.1, hs.2⟩
            have hd_lin : HasDerivAt (fun x ↦ (43 / 5 : ℝ) * (criticalPhaseX0 - x)) (-(43 / 5)) s :=
              (((hasDerivAt_const s criticalPhaseX0).sub (hasDerivAt_id s)).const_mul _).congr_deriv (by ring)
            have hd_s : HasDerivAt h1 (Psi2_v16 s + -(43 / 5)) s :=
              (hPsi_def ▸ (hPsi_d2_on s hs_int).1).add hd_lin
            rw [hd_s.deriv]; linarith [(hPsi_d2_on s hs_int).2]
          have hlt_m := hmono ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2
          dsimp [h1] at hlt_m; rw [hderiv_x0, sub_self, mul_zero, add_zero] at hlt_m; linarith
        let g_lo : ℝ → ℝ := fun s ↦ Psi s - (43 / 10 : ℝ) * (criticalPhaseX0 - s) ^ 2
        have hanti : StrictAntiOn g_lo (Set.Icc 0 criticalPhaseX0) := by
          apply strictAntiOn_of_deriv_neg (f := g_lo) (convex_Icc 0 criticalPhaseX0)
            ((hPsi_cont.mono fun x hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 hx0_lt1⟩).sub
              (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn)
          intro s hs; rw [interior_Icc] at hs
          have hd_sq : HasDerivAt (fun x ↦ (43 / 10 : ℝ) * (criticalPhaseX0 - x) ^ 2)
              (-(43 / 5 : ℝ) * (criticalPhaseX0 - s)) s := by
            have hsub : HasDerivAt (fun x ↦ criticalPhaseX0 - x) (-1) s :=
              ((hasDerivAt_const s criticalPhaseX0).sub (hasDerivAt_id s)).congr_deriv (by ring)
            exact ((hsub.pow 2).const_mul (43 / 10)).congr_deriv (by ring)
          have hd_g : HasDerivAt g_lo (Psi1_v16 s - -(43 / 5 : ℝ) * (criticalPhaseX0 - s)) s :=
            (hPsi_def ▸ hPsi_d1_on s hs).sub hd_sq
          rw [hd_g.deriv]
          have hb := hd1_lt s hs; rw [hPsi_def, (hPsi_d1_on s hs).deriv] at hb; linarith
        have hgt := hanti hd ⟨hx0_pos.le, le_rfl⟩ hlt
        dsimp [g_lo] at hgt; rw [hPsi_zero_ge criticalPhaseX0 ⟨le_rfl, hx0_lt1⟩, sub_self] at hgt
        linarith
    refine ⟨hlo_4310, ?_⟩
    by_cases hd_80 : (1 / 80 : ℝ) ≤ d
    · rcases eq_or_lt_of_le hd.2 with rfl | hlt
      · rw [sub_self, zero_pow (by norm_num), mul_zero, hPsi_zero_ge criticalPhaseX0 ⟨le_rfl, hx0_lt1⟩]
      · -- First bound `Psi d ≤ I_ub d` on `[1/80, x₀]` via `hPsi1_slope_ub`:
        let I_ub : ℝ → ℝ := fun x ↦
          (27 / 100 : ℝ) * criticalPhaseX0 *
            (Real.log (criticalPhaseX0 / x) - 1 + x / criticalPhaseX0) +
          (5 / 6 : ℝ) * (criticalPhaseX0 - x) ^ 2
        have hd_Iub : ∀ x > 0, HasDerivAt I_ub
            (-((27 / 100 : ℝ) * (criticalPhaseX0 - x) / x + (5 / 3 : ℝ) * (criticalPhaseX0 - x))) x := by
          intro x hx
          have hd_q : HasDerivAt (fun s ↦ criticalPhaseX0 / s) (-criticalPhaseX0 / x ^ 2) x :=
            ((hasDerivAt_const x criticalPhaseX0).div (hasDerivAt_id x) hx.ne').congr_deriv (by dsimp; ring)
          have hd_l : HasDerivAt (fun s ↦ Real.log (criticalPhaseX0 / s)) (-1 / x) x :=
            (hd_q.log (div_pos hx0_pos hx).ne').congr_deriv (by field_simp [hx0_pos.ne', hx.ne'])
          have hd_lin : HasDerivAt (fun s ↦ s / criticalPhaseX0) (1 / criticalPhaseX0) x := by
            simpa using (hasDerivAt_id x).div_const criticalPhaseX0
          have hd_sq : HasDerivAt (fun s ↦ (5 / 6 : ℝ) * (criticalPhaseX0 - s) ^ 2)
              (-(5 / 3 : ℝ) * (criticalPhaseX0 - x)) x := by
            have hs : HasDerivAt (fun s ↦ criticalPhaseX0 - s) (-1) x :=
              ((hasDerivAt_const x criticalPhaseX0).sub (hasDerivAt_id x)).congr_deriv (by ring)
            exact ((hs.pow 2).const_mul (5 / 6)).congr_deriv (by ring)
          dsimp [I_ub]
          exact ((((hd_l.sub (hasDerivAt_const x 1)).add hd_lin).const_mul
            ((27 / 100 : ℝ) * criticalPhaseX0)).add hd_sq).congr_deriv
            (by field_simp [hx0_pos.ne', hx.ne']; ring)
        have hPsi_le_Iub : Psi d ≤ I_ub d := by
          let g_i : ℝ → ℝ := fun x ↦ I_ub x - Psi x
          have hIub_cont : ContinuousOn I_ub (Set.Icc (1 / 80) criticalPhaseX0) :=
            fun x hx ↦ (hd_Iub x (lt_of_lt_of_le (by norm_num) hx.1)).continuousAt.continuousWithinAt
          have hanti_gi : StrictAntiOn g_i (Set.Icc (1 / 80) criticalPhaseX0) := by
            apply strictAntiOn_of_deriv_neg (f := g_i) (convex_Icc (1 / 80) criticalPhaseX0)
              (hIub_cont.sub
                (hPsi_cont.mono fun x hx ↦ ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 hx0_lt1⟩))
            intro s hs; rw [interior_Icc] at hs
            have hs_int : s ∈ Set.Ioo (0 : ℝ) criticalPhaseX0 := ⟨lt_trans (by norm_num) hs.1, hs.2⟩
            have hd_gi : HasDerivAt g_i
                (-((27 / 100 : ℝ) * (criticalPhaseX0 - s) / s + (5 / 3 : ℝ) * (criticalPhaseX0 - s)) -
                  Psi1_v16 s) s :=
              (hd_Iub s hs_int.1).sub (hPsi_def ▸ hPsi_d1_on s hs_int)
            rw [hd_gi.deriv]
            linarith [hPsi1_slope_ub s hs_int]
          have hgt := hanti_gi ⟨hd_80, hd.2⟩ ⟨by linarith [hx0_lo], le_rfl⟩ hlt
          dsimp [g_i, I_ub] at hgt
          rw [div_self hx0_pos.ne', Real.log_one, hPsi_zero_ge criticalPhaseX0 ⟨le_rfl, hx0_lt1⟩] at hgt
          dsimp [I_ub]; linarith
        -- Second, prove `I_ub d < 9 * (x₀ - d)²` on `[1/80, x₀)` via unimodality of `H` at `81/4900`:
        let H_fn : ℝ → ℝ := fun x ↦ 9 * (criticalPhaseX0 - x) ^ 2 - I_ub x
        have hd_H : ∀ x > 0, HasDerivAt H_fn
            ((criticalPhaseX0 - x) * ((27 / 100 : ℝ) / x - 49 / 3)) x := fun x hx ↦ by
          have hd9 : HasDerivAt (fun s ↦ 9 * (criticalPhaseX0 - s) ^ 2)
              (-18 * (criticalPhaseX0 - x)) x := by
            have hs : HasDerivAt (fun s ↦ criticalPhaseX0 - s) (-1) x :=
              ((hasDerivAt_const x criticalPhaseX0).sub (hasDerivAt_id x)).congr_deriv (by ring)
            exact ((hs.pow 2).const_mul 9).congr_deriv (by ring)
          exact (hd9.sub (hd_Iub x hx)).congr_deriv (by field_simp [hx.ne']; ring)
        have hH80_pos : 0 < H_fn (1 / 80) := by
          have hc4 : -(2 * (0.6931471808 : ℝ)) ≤ Real.log (1 / 4) := by
            rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
            push_cast; linarith [hqhi]
          have hinv := log_ge_of_artanh (m := 125 / 291) (c := 1 / 4)
            (u := 264222503 / 1000000000) (lc := -(2 * (0.6931471808 : ℝ))) (L := 270642373 / 500000000)
            (by norm_num) hc4 (by norm_num) (by norm_num) (by norm_num) 5
            (by norm_num [Finset.sum_range_succ])
          rw [show (125 / 291 : ℝ) = (291 / 125 : ℝ)⁻¹ by norm_num, Real.log_inv] at hinv
          have hlog_ub : Real.log (criticalPhaseX0 / (1 / 80)) ≤
              2 * (0.6931471808 : ℝ) - 270642373 / 500000000 := by
            have hle : criticalPhaseX0 / (1 / 80) ≤ 291 / 125 := by linarith [hx0_hi]
            exact (Real.log_le_log (div_pos hx0_pos (by norm_num)) hle).trans (by linarith)
          have hsq_lo : (290 / 10000 - 1 / 80 : ℝ) ^ 2 ≤ (criticalPhaseX0 - 1 / 80) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [hx0_lo]) 2
          dsimp [H_fn, I_ub]
          have hdiv_x0 : criticalPhaseX0 * ((1 / 80 : ℝ) / criticalPhaseX0) = 1 / 80 :=
            mul_div_cancel₀ _ hx0_pos.ne'
          have hrew : (27 / 100 : ℝ) * criticalPhaseX0 *
              (Real.log (criticalPhaseX0 / (1 / 80)) - 1 + (1 / 80) / criticalPhaseX0) =
              (27 / 100 : ℝ) * (criticalPhaseX0 * (Real.log (criticalPhaseX0 / (1 / 80)) - 1) + 1 / 80) := by
            calc _ = (27 / 100 : ℝ) * (criticalPhaseX0 * (Real.log (criticalPhaseX0 / (1 / 80)) - 1) +
                    criticalPhaseX0 * ((1 / 80) / criticalPhaseX0)) := by ring
              _ = _ := by rw [hdiv_x0]
          rw [hrew]
          have hprod_ub_exact : criticalPhaseX0 * (Real.log (criticalPhaseX0 / (1 / 80)) - 1) ≤
              (290 / 10000) * (2 * (0.6931471808 : ℝ) - 270642373 / 500000000 - 1) := by
            have h1 := mul_le_mul_of_nonneg_left (by linarith [hlog_ub] :
                Real.log (criticalPhaseX0 / (1 / 80)) - 1 ≤ 2 * 0.6931471808 - 270642373 / 500000000 - 1)
              hx0_pos.le
            have hneg : 2 * (0.6931471808 : ℝ) - 270642373 / 500000000 - 1 < 0 := by norm_num
            nlinarith [hx0_lo, h1, hneg]
          linarith [hsq_lo, hprod_ub_exact]
        have hH_pos : 0 ≤ H_fn d := by
          rcases le_or_gt d (81 / 4900) with hd_left | hd_right
          · have hmono_H : MonotoneOn H_fn (Set.Icc (1 / 80) (81 / 4900)) := by
              apply monotoneOn_of_deriv_nonneg (f := H_fn) (convex_Icc (1 / 80) (81 / 4900))
                (fun x hx ↦ (hd_H x (lt_of_lt_of_le (by norm_num) hx.1)).continuousAt.continuousWithinAt)
                (fun x hx ↦ by rw [interior_Icc] at hx; exact (hd_H x (lt_trans (by norm_num) hx.1)).differentiableAt.differentiableWithinAt)
              intro s hs; rw [interior_Icc] at hs
              have hs_pos : 0 < s := lt_trans (by norm_num) hs.1
              rw [(hd_H s hs_pos).deriv]
              have h1 : 0 < (27 / 100 : ℝ) / s - 49 / 3 := by
                rw [sub_pos, lt_div_iff₀ hs_pos]; linarith [hs.2]
              exact mul_nonneg (by linarith [hx0_lo, hs.2]) h1.le
            exact hH80_pos.le.trans (hmono_H ⟨le_rfl, by norm_num⟩ ⟨hd_80, hd_left⟩ hd_80)
          · have hanti_H : AntitoneOn H_fn (Set.Icc (81 / 4900) criticalPhaseX0) := by
              apply antitoneOn_of_deriv_nonpos (f := H_fn) (convex_Icc (81 / 4900) criticalPhaseX0)
                (fun x hx ↦ (hd_H x (lt_of_lt_of_le (by norm_num) hx.1)).continuousAt.continuousWithinAt)
                (fun x hx ↦ by rw [interior_Icc] at hx; exact (hd_H x (lt_trans (by norm_num) hx.1)).differentiableAt.differentiableWithinAt)
              intro s hs; rw [interior_Icc] at hs
              have hs_pos : 0 < s := lt_trans (by norm_num) hs.1
              rw [(hd_H s hs_pos).deriv]
              have h1 : (27 / 100 : ℝ) / s - 49 / 3 < 0 := by
                rw [sub_neg, div_lt_iff₀ hs_pos]; linarith [hs.1]
              exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hs.2]) h1.le
            have hHx0 : H_fn criticalPhaseX0 = 0 := by
              dsimp [H_fn, I_ub]; rw [div_self hx0_pos.ne', Real.log_one]; ring
            rw [← hHx0]
            exact hanti_H ⟨hd_right.le, hd.2⟩ ⟨by linarith [hx0_lo], le_rfl⟩ hd.2
        dsimp [H_fn] at hH_pos; linarith [hPsi_le_Iub, hH_pos]
    · -- On `[0, 1/80]`: convexity of `Psi` + `Psi 0 < 731/100000` + `Psi (1/80) < 16/10000`:
      have hd_lt80 : d < 1 / 80 := not_le.mp hd_80
      set w : ℝ := 80 * d
      have hw0 : 0 ≤ w := by dsimp [w]; linarith [hd.1]
      have hw1 : 0 ≤ 1 - w := by dsimp [w]; linarith [hd_lt80]
      have hconv := hConv_01.2 (show (0 : ℝ) ∈ Set.Ico 0 1 by norm_num)
        (show (1 / 80 : ℝ) ∈ Set.Ico 0 1 by norm_num) hw1 hw0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add] at hconv
      have hpt : w * (1 / 80 : ℝ) = d := by dsimp [w]; ring
      rw [hpt] at hconv
      have hsec_ub : Psi d ≤ (1 - 80 * d) * (731 / 100000) + (80 * d) * (16 / 10000) := by
        dsimp [w] at hconv; nlinarith [hconv, hPsi0_hi, hPsi_80, hw0, hw1]
      have hquad_lo : 9 * (290 / 10000 - d) ^ 2 ≤ 9 * (criticalPhaseX0 - d) ^ 2 := by
        have : 290 / 10000 - d ≤ criticalPhaseX0 - d := by linarith [hx0_lo]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hd_lt80]) this 2) (by norm_num)
      have hdisc : (1 - 80 * d) * (731 / 100000 : ℝ) + (80 * d) * (16 / 10000) <
          9 * (290 / 10000 - d) ^ 2 := by
        have hsq_id : 9 * (290 / 10000 - d) ^ 2 -
            ((1 - 80 * d) * (731 / 100000 : ℝ) + (80 * d) * (16 / 10000)) =
            9 * (d - 163 / 45000) ^ 2 + 15853 / 112500000 := by ring
        nlinarith [sq_nonneg (d - 163 / 45000), hsq_id]
      linarith [hsec_ub, hdisc, hquad_lo]
  exact hPsi_sandwich

private theorem tendsto_psi_div_sq_x0_v16 {kappa : ℝ}
    (htend_d2_left :
      Tendsto (deriv (deriv Psi_v16)) (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0))
        (nhds kappa)) :
    Tendsto (fun d : ℝ ↦ Psi_v16 d / (criticalPhaseX0 - d) ^ 2)
      (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0)) (nhds (kappa / 2)) := by
  let Psi : ℝ → ℝ := Psi_v16
  have hPsi_def : Psi = Psi_v16 := rfl
  obtain ⟨⟨hx0_lo, hx0_hi⟩, _, _, _⟩ := criticalPhaseX0_bounds_and_sign
  have hx0_pos : 0 < criticalPhaseX0 := lt_trans (by norm_num) hx0_lo
  have hx0_lt1 : criticalPhaseX0 < 1 := lt_trans hx0_hi (by norm_num)
  obtain ⟨_, _, _, _, hPsi_cont, _, hC1_01, _, _, _,
    _, _, _, _, _, hderiv_x0, _, _, _, hPsi_zero_ge⟩ :=
    boundaryPenaltyPsi_c1_convex_and_quadratic_bounds
  change ContinuousOn Psi (Set.Ico 0 1) at hPsi_cont
  change ContDiffOn ℝ 1 Psi (Set.Ioo 0 1) at hC1_01
  change deriv Psi criticalPhaseX0 = 0 at hderiv_x0
  change ∀ d ∈ Set.Ico criticalPhaseX0 1, Psi d = 0 at hPsi_zero_ge
  have hCont_d1_all : ContinuousOn (deriv Psi) (Set.Ioo (0 : ℝ) 1) := by
    have h01 : ContDiffOn ℝ (0 + 1) Psi (Set.Ioo (0 : ℝ) 1) := hC1_01
    exact contDiffOn_zero.mp (((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp h01).2.2)
  have hPsi_d1_on := boundaryPenaltyPsi_deriv1_on_v16
  have hPsi_d2_on := boundaryPenaltyPsi_deriv2_on_v16
  rw [Metric.tendsto_nhds]
  intro eps heps
  have hball := htend_d2_left.eventually (Metric.ball_mem_nhds kappa heps)
  obtain ⟨U, hU_open, hx0_U, hUV⟩ := mem_nhdsWithin.mp hball
  obtain ⟨r₀, hr₀_pos, hr₀_U⟩ := Metric.isOpen_iff.mp hU_open criticalPhaseX0 hx0_U
  set r : ℝ := min (criticalPhaseX0 / 2) (r₀ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hx0_pos) (half_pos hr₀_pos)
  have hd2_band : ∀ s ∈ Set.Ioo (criticalPhaseX0 - r) criticalPhaseX0,
      kappa - eps < deriv (deriv Psi) s ∧ deriv (deriv Psi) s < kappa + eps := by
    intro s hs
    have hs_U : s ∈ U := hr₀_U (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2), neg_sub]
      exact (by linarith only [hs.1] : criticalPhaseX0 - s < r).trans_le
        ((min_le_right _ _).trans (half_lt_self hr₀_pos).le))
    have hs_in : s ∈ U ∩ Set.Iio criticalPhaseX0 := ⟨hs_U, hs.2⟩
    have hdist : dist (deriv (deriv Psi) s) kappa < eps := hUV hs_in
    rw [Real.dist_eq] at hdist
    obtain ⟨hl, hr'⟩ := abs_lt.mp hdist
    exact ⟨by linarith only [hl], by linarith only [hr']⟩
  have hd1_band : ∀ t ∈ Set.Ioo (criticalPhaseX0 - r) criticalPhaseX0,
      -(kappa + eps) * (criticalPhaseX0 - t) ≤ deriv Psi t ∧
        deriv Psi t ≤ -(kappa - eps) * (criticalPhaseX0 - t) := by
    intro t ht
    have ht_pos : 0 < t := by
      have hm := min_le_left (criticalPhaseX0 / 2) (r₀ / 2)
      have ht1 : criticalPhaseX0 - r < t := ht.1
      linarith only [ht1, hm, hx0_pos]
    have hsub_01 : Set.Icc t criticalPhaseX0 ⊆ Set.Ioo (0 : ℝ) 1 :=
      fun x hx ↦ ⟨lt_of_lt_of_le ht_pos hx.1, lt_of_le_of_lt hx.2 hx0_lt1⟩
    let f_lo : ℝ → ℝ := fun x ↦ deriv Psi x + (kappa - eps) * (criticalPhaseX0 - x)
    let f_hi : ℝ → ℝ := fun x ↦ deriv Psi x + (kappa + eps) * (criticalPhaseX0 - x)
    have hmono_lo : StrictMonoOn f_lo (Set.Icc t criticalPhaseX0) := by
      apply strictMonoOn_of_deriv_pos (f := f_lo) (convex_Icc t criticalPhaseX0)
        ((hCont_d1_all.mono hsub_01).add (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn)
      intro s hs; rw [interior_Icc] at hs
      have hs_int : s ∈ Set.Ioo (0 : ℝ) criticalPhaseX0 := ⟨lt_trans ht_pos hs.1, hs.2⟩
      have hd_lin : HasDerivAt (fun x ↦ (kappa - eps) * (criticalPhaseX0 - x)) (-(kappa - eps)) s :=
        (((hasDerivAt_const s criticalPhaseX0).sub (hasDerivAt_id s)).const_mul _).congr_deriv (by ring)
      have hd_s : HasDerivAt f_lo (Psi2_v16 s + -(kappa - eps)) s :=
        (hPsi_def ▸ (hPsi_d2_on s hs_int).1).add hd_lin
      rw [hd_s.deriv]
      have hb := (hd2_band s ⟨lt_trans ht.1 hs.1, hs.2⟩).1
      rw [hPsi_def, (hPsi_d2_on s hs_int).1.deriv] at hb; linarith only [hb]
    have hanti_hi : StrictAntiOn f_hi (Set.Icc t criticalPhaseX0) := by
      apply strictAntiOn_of_deriv_neg (f := f_hi) (convex_Icc t criticalPhaseX0)
        ((hCont_d1_all.mono hsub_01).add (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn)
      intro s hs; rw [interior_Icc] at hs
      have hs_int : s ∈ Set.Ioo (0 : ℝ) criticalPhaseX0 := ⟨lt_trans ht_pos hs.1, hs.2⟩
      have hd_lin : HasDerivAt (fun x ↦ (kappa + eps) * (criticalPhaseX0 - x)) (-(kappa + eps)) s :=
        (((hasDerivAt_const s criticalPhaseX0).sub (hasDerivAt_id s)).const_mul _).congr_deriv (by ring)
      have hd_s : HasDerivAt f_hi (Psi2_v16 s + -(kappa + eps)) s :=
        (hPsi_def ▸ (hPsi_d2_on s hs_int).1).add hd_lin
      rw [hd_s.deriv]
      have hb := (hd2_band s ⟨lt_trans ht.1 hs.1, hs.2⟩).2
      rw [hPsi_def, (hPsi_d2_on s hs_int).1.deriv] at hb; linarith only [hb]
    have h1 := hmono_lo ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2
    have h2 := hanti_hi ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2
    dsimp [f_lo, f_hi] at h1 h2
    rw [hderiv_x0, sub_self, mul_zero, add_zero] at h1 h2
    exact ⟨by linarith only [h2], by linarith only [h1]⟩
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (sub_lt_self criticalPhaseX0 hr_pos)),
    self_mem_nhdsWithin] with d hd_gt hd_lt
  have hd_pos : 0 < d := by
    have hr_le : r ≤ criticalPhaseX0 / 2 := min_le_left _ _
    have hd_gt' : criticalPhaseX0 - r < d := hd_gt
    linarith only [hr_le, hd_gt', hx0_pos]
  have hsub_01 : Set.Icc d criticalPhaseX0 ⊆ Set.Ico (0 : ℝ) 1 :=
    fun x hx ↦ ⟨le_trans hd_pos.le hx.1, lt_of_le_of_lt hx.2 hx0_lt1⟩
  let q_lo : ℝ → ℝ := fun x ↦ Psi x - ((kappa - eps) / 2) * (criticalPhaseX0 - x) ^ 2
  let q_hi : ℝ → ℝ := fun x ↦ Psi x - ((kappa + eps) / 2) * (criticalPhaseX0 - x) ^ 2
  have hd_sq_lo : ∀ s : ℝ, HasDerivAt (fun x ↦ ((kappa - eps) / 2) * (criticalPhaseX0 - x) ^ 2)
      (-(kappa - eps) * (criticalPhaseX0 - s)) s := fun s ↦ by
    have hsub : HasDerivAt (fun x ↦ criticalPhaseX0 - x) (-1) s :=
      ((hasDerivAt_const s criticalPhaseX0).sub (hasDerivAt_id s)).congr_deriv (by ring)
    exact ((hsub.pow 2).const_mul ((kappa - eps) / 2)).congr_deriv (by ring)
  have hd_sq_hi : ∀ s : ℝ, HasDerivAt (fun x ↦ ((kappa + eps) / 2) * (criticalPhaseX0 - x) ^ 2)
      (-(kappa + eps) * (criticalPhaseX0 - s)) s := fun s ↦ by
    have hsub : HasDerivAt (fun x ↦ criticalPhaseX0 - x) (-1) s :=
      ((hasDerivAt_const s criticalPhaseX0).sub (hasDerivAt_id s)).congr_deriv (by ring)
    exact ((hsub.pow 2).const_mul ((kappa + eps) / 2)).congr_deriv (by ring)
  have hanti_qlo : AntitoneOn q_lo (Set.Icc d criticalPhaseX0) := by
    apply antitoneOn_of_deriv_nonpos (f := q_lo) (convex_Icc d criticalPhaseX0)
      ((hPsi_cont.mono hsub_01).sub (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn)
    · intro s hs; rw [interior_Icc] at hs
      have hs_int : s ∈ Set.Ioo (0 : ℝ) criticalPhaseX0 := ⟨lt_trans hd_pos hs.1, hs.2⟩
      exact ((hPsi_d1_on s hs_int).differentiableAt.sub (hd_sq_lo s).differentiableAt).differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      have hs_int : s ∈ Set.Ioo (0 : ℝ) criticalPhaseX0 := ⟨lt_trans hd_pos hs.1, hs.2⟩
      have hd_q : HasDerivAt q_lo (Psi1_v16 s - -(kappa - eps) * (criticalPhaseX0 - s)) s :=
        (hPsi_def ▸ hPsi_d1_on s hs_int).sub (hd_sq_lo s)
      rw [hd_q.deriv]
      have hb := (hd1_band s ⟨lt_trans hd_gt hs.1, hs.2⟩).2
      rw [hPsi_def, (hPsi_d1_on s hs_int).deriv] at hb; linarith only [hb]
  have hmono_qhi : MonotoneOn q_hi (Set.Icc d criticalPhaseX0) := by
    apply monotoneOn_of_deriv_nonneg (f := q_hi) (convex_Icc d criticalPhaseX0)
      ((hPsi_cont.mono hsub_01).sub (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn)
    · intro s hs; rw [interior_Icc] at hs
      have hs_int : s ∈ Set.Ioo (0 : ℝ) criticalPhaseX0 := ⟨lt_trans hd_pos hs.1, hs.2⟩
      exact ((hPsi_d1_on s hs_int).differentiableAt.sub (hd_sq_hi s).differentiableAt).differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      have hs_int : s ∈ Set.Ioo (0 : ℝ) criticalPhaseX0 := ⟨lt_trans hd_pos hs.1, hs.2⟩
      have hd_q : HasDerivAt q_hi (Psi1_v16 s - -(kappa + eps) * (criticalPhaseX0 - s)) s :=
        (hPsi_def ▸ hPsi_d1_on s hs_int).sub (hd_sq_hi s)
      rw [hd_q.deriv]
      have hb := (hd1_band s ⟨lt_trans hd_gt hs.1, hs.2⟩).1
      rw [hPsi_def, (hPsi_d1_on s hs_int).deriv] at hb; linarith only [hb]
  have h1 := hanti_qlo ⟨le_rfl, hd_lt.le⟩ ⟨hd_lt.le, le_rfl⟩ hd_lt.le
  have h2 := hmono_qhi ⟨le_rfl, hd_lt.le⟩ ⟨hd_lt.le, le_rfl⟩ hd_lt.le
  dsimp [q_lo, q_hi] at h1 h2
  rw [hPsi_zero_ge criticalPhaseX0 ⟨le_rfl, hx0_lt1⟩, sub_self, zero_pow (by norm_num), mul_zero, sub_zero] at h1 h2
  have hsq_pos : 0 < (criticalPhaseX0 - d) ^ 2 := sq_pos_of_pos (sub_pos.mpr hd_lt)
  have hdiv_lo : (kappa - eps) / 2 ≤ Psi d / (criticalPhaseX0 - d) ^ 2 :=
    (le_div_iff₀ hsq_pos).mpr (by linarith only [h1])
  have hdiv_hi : Psi d / (criticalPhaseX0 - d) ^ 2 ≤ (kappa + eps) / 2 :=
    (div_le_iff₀ hsq_pos).mpr (by linarith only [h2])
  change dist (Psi d / (criticalPhaseX0 - d) ^ 2) (kappa / 2) < eps
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hdiv_lo, heps], by linarith only [hdiv_hi, heps]⟩

/-- **Pillar 2 (`v16` Theorem 9.1(i) & Appendix B, `0` hypotheses):**
exact critical curvature `κ₀ ∈ (43/5, 44/5)` at `x₀`, conditional total-variance identity,
`C¹((0, 1)) ∩ C²((0, x₀)) \ C²((0, 1))` regularity, uniform strict convexity `Ψ'' > 43/5` on `(0, x₀)`,
zero-phase derivative singularity `κ_sing ∈ (22/25, 89/100)`, and sharp `[43/10, 9]` quadratic
sandwich on `[0, x₀]`. -/
theorem boundaryPenaltyPsi_c2_criticalCurvature_and_sharpBounds :
    let F_star : ℝ → ℝ := fun d ↦
      if d ≤ criticalPhaseX0 then
        cappedDualValue Sge1 (capThresholdTheta d) (phaseTarget d)
      else
        dualValue Sge1 (phaseTarget d)
    let Psi : ℝ → ℝ := fun d ↦
      (dualValue Sge1 (phaseTarget d) - F_star d) / (4 * Real.log 2)
    let g_prime : ℝ → ℝ := fun p ↦ (-p - Real.log (1 - p)) / p ^ 2
    let p1_0 : ℝ := p1Inf criticalPhaseX0
    let lam_0 : ℝ := sge1Tilt (phaseTarget criticalPhaseX0)
    let V_Sge1 : ℝ → ℝ := fun l ↦ extendedGaussianRawVariance q (l - 2 * q)
    let kappa_0 : ℝ :=
      (deriv phiInf criticalPhaseX0) ^ 2 * V_Sge1 lam_0 /
        (4 * Real.log 2 * p1_0 * (1 - p1_0) ^ 2 * (g_prime p1_0) ^ 2 *
          V_Sge1 (lam_0 - Real.log 2))
    let kappa_sing : ℝ :=
      (sge1Tilt (phaseTarget 0) - sge1Tilt (phaseTarget 0 - 1) - Real.log 2) /
          (4 * Real.log 2) +
        (1 / 4 : ℝ) * Real.log (Real.log 2 * partitionFn Sge1 (sge1Tilt (phaseTarget 0 - 1)))
    (∀ d ∈ Set.Icc (0 : ℝ) criticalPhaseX0,
      p1Inf d < 1001 / 50000 ∧ capThresholdTheta d < 1001 / 50000) ∧
    (V_Sge1 lam_0 =
        (1 - p1_0) * V_Sge1 (lam_0 - Real.log 2) +
          (p1_0 / (1 - p1_0)) * (phaseTarget criticalPhaseX0 - 1) ^ 2 ∧
      (1411 / 1000 : ℝ) < V_Sge1 lam_0 ∧ V_Sge1 lam_0 < 1417 / 1000 ∧
      ∀ ξ : ℝ, 2 + extendedGaussianMean q (ξ - 2 * q) ∈ Set.Icc (285 / 100 : ℝ) 3 →
        3 / 4 < V_Sge1 ξ) ∧
    (ContDiffOn ℝ 1 Psi (Set.Ioo (0 : ℝ) 1) ∧
      ContDiffOn ℝ 2 Psi (Set.Ioo (0 : ℝ) criticalPhaseX0) ∧
      ¬ ContDiffOn ℝ 2 Psi (Set.Ioo (0 : ℝ) 1)) ∧
    (∀ d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0, (43 / 5 : ℝ) < deriv (deriv Psi) d) ∧
    ((43 / 5 : ℝ) < kappa_0 ∧ kappa_0 < 44 / 5 ∧
      Tendsto (deriv (deriv Psi)) (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0))
        (nhds kappa_0) ∧
      Tendsto (deriv (deriv Psi)) (nhdsWithin criticalPhaseX0 (Set.Ioi criticalPhaseX0))
        (nhds 0) ∧
      Tendsto (fun d : ℝ ↦ Psi d / (criticalPhaseX0 - d) ^ 2)
        (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0)) (nhds (kappa_0 / 2)) ∧
      (43 / 10 : ℝ) < kappa_0 / 2 ∧ kappa_0 / 2 < 22 / 5) ∧
    ((22 / 25 : ℝ) < kappa_sing ∧ kappa_sing < 89 / 100 ∧
      Tendsto (fun d : ℝ ↦ deriv Psi d - (1 / 4 : ℝ) * Real.log d)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds kappa_sing) ∧
      Tendsto (fun d : ℝ ↦ deriv Psi d / Real.log (1 / d))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 4 : ℝ))) ∧
      Tendsto (fun d : ℝ ↦ (Psi 0 - Psi d) / (d * Real.log (1 / d)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 4 : ℝ))) ∧
    (Psi (1 / 80) < 16 / 10000 ∧
      ∀ d ∈ Set.Icc (0 : ℝ) criticalPhaseX0,
        (43 / 10 : ℝ) * (criticalPhaseX0 - d) ^ 2 ≤ Psi d ∧
          Psi d ≤ 9 * (criticalPhaseX0 - d) ^ 2) := by
  intro F_star Psi g_prime p1_0 lam_0 V_Sge1 kappa_0 kappa_sing
  have hPsi_def : Psi = Psi_v16 := rfl
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hqlo := Real.log_two_gt_d9
  have hqhi := Real.log_two_lt_d9
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v16
  obtain ⟨⟨hx0_lo, hx0_hi⟩, _, _, _⟩ := criticalPhaseX0_bounds_and_sign
  have hx0_pos : 0 < criticalPhaseX0 := lt_trans (by norm_num) hx0_lo
  have hx0_lt1 : criticalPhaseX0 < 1 := lt_trans hx0_hi (by norm_num)
  obtain ⟨_, _, _, _, _, _, hC1_01, _, _, _,
    _, _, _, _, _, _, _, _, _, hPsi_zero_ge⟩ :=
    boundaryPenaltyPsi_c1_convex_and_quadratic_bounds
  obtain ⟨_, hPsi_d2_on, hC2_0x0⟩ := boundaryPenaltyPsi_deriv1_deriv2_and_c2_v16
  obtain ⟨_, hV0_lo, hV0_hi⟩ := sge1RawVariance_high_band_bounds_v16
  -- 1. Total variance at `x₀`:
  have hTx0_gt3 : 3 < phaseTarget criticalPhaseX0 := by unfold phaseTarget; linarith [hx0_hi, h2lo]
  obtain ⟨hp10_ioo, hu0_tilt, hlog_p10, htot_var⟩ :=
    sge1Tilt_reduced_and_total_variance_v16 (by linarith only [hTx0_gt3] : 2 < phaseTarget criticalPhaseX0)
  have hp10_gibbs : gibbsProb Sge1 lam_0 1 = p1_0 := rfl
  change V_Sge1 lam_0 = (1 - gibbsProb Sge1 lam_0 1) * V_Sge1 (lam_0 - Real.log 2) +
    (gibbsProb Sge1 lam_0 1 / (1 - gibbsProb Sge1 lam_0 1)) * (phaseTarget criticalPhaseX0 - 1) ^ 2 at htot_var
  rw [hp10_gibbs] at htot_var hu0_tilt hlog_p10
  -- 2. Strict convexity `deriv (deriv Psi) d > 43 / 5` on `(0, x₀)`:
  have hPsi_d2_gt435 : ∀ d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0,
      (43 / 5 : ℝ) < deriv (deriv Psi) d := fun d hd ↦ by
    rw [hPsi_def, (hPsi_d2_on d hd).1.deriv]; exact (hPsi_d2_on d hd).2
  -- 3. `κ₀ ∈ (43/5, 44/5)` and left/right limits of `deriv (deriv Psi)` at `x₀`:
  have hd_phi_x0 := hasDerivAt_phiInf_v16 hx0_lt1.le
  have hderiv_phi_x0 : deriv phiInf criticalPhaseX0 =
      g_prime p1_0 * p1_0 * (phaseTarget criticalPhaseX0 - 1) / V_Sge1 lam_0 - Real.log 2 / 2 :=
    hd_phi_x0.deriv
  -- Bracket `p1_0` via `[1273/125, 2547/250]`:
  have hp10_bds :
      (1273 / 125 : ℝ) / sge1Bound9Y_v16 (2547 / 250) ≤ p1_0 ∧
        p1_0 ≤ (2547 / 250 : ℝ) / ninePartY_v16 (1273 / 125) := by
    set Tx0_lo : ℝ := 1 + 288539008 / 100000000 - 291 / 10000
    set Tx0_hi : ℝ := 1 + 288539009 / 100000000 - 290 / 10000
    have hTx0_mem : phaseTarget criticalPhaseX0 ∈ Set.Icc Tx0_lo Tx0_hi := by
      dsimp [Tx0_lo, Tx0_hi]; unfold phaseTarget
      exact ⟨by linarith [hx0_hi, h2lo], by linarith [hx0_lo, h2hi]⟩
    have hM_lam0 : 2 + extendedGaussianMean q (lam_0 - 2 * q) = phaseTarget criticalPhaseX0 := by
      have hl : lam_0 - 2 * q = extendedGaussianTilt q (phaseTarget criticalPhaseX0 - 2) := by
        dsimp [lam_0]; unfold sge1Tilt; ring
      rw [hl, extendedGaussianMean_extendedGaussianTilt q_pos
        (by dsimp [Tx0_lo] at hTx0_mem; linarith [hTx0_mem.1])]; ring
    obtain ⟨_, _, _, hM0_ya⟩ := sge1_bounds_at_yTilt_v16 (y := 1273 / 125) (by norm_num) (by norm_num)
    obtain ⟨_, _, hM0_yb, _⟩ := sge1_bounds_at_yTilt_v16 (y := 2547 / 250) (by norm_num) (by norm_num)
    have hya0_lt : sge1MeanUb9Y_v16 (1273 / 125) < Tx0_lo := by
      dsimp [Tx0_lo]; unfold sge1MeanUb9Y_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num
    have hyb0_gt : Tx0_hi < nineMeanY_v16 (2547 / 250) := by
      dsimp [Tx0_hi]; unfold nineMeanY_v16 nineFirstY_v16 sevenFirstY ninePartY_v16 sevenPartY; norm_num
    have hlam0_ge : yTilt (1273 / 125) ≤ lam_0 := by
      have hlt : yTilt (1273 / 125) - 2 * q < lam_0 - 2 * q := by
        apply (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp
        calc extendedGaussianMean q (yTilt (1273 / 125) - 2 * q)
            ≤ sge1MeanUb9Y_v16 (1273 / 125) - 2 := le_sub_iff_add_le.mpr hM0_ya
          _ < Tx0_lo - 2 := sub_lt_sub_right hya0_lt 2
          _ ≤ phaseTarget criticalPhaseX0 - 2 := sub_le_sub_right hTx0_mem.1 2
          _ = extendedGaussianMean q (lam_0 - 2 * q) := by rw [← hM_lam0]; ring
      linarith
    have hlam0_le : lam_0 ≤ yTilt (2547 / 250) := by
      have hlt : lam_0 - 2 * q < yTilt (2547 / 250) - 2 * q := by
        apply (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp
        calc extendedGaussianMean q (lam_0 - 2 * q)
            = phaseTarget criticalPhaseX0 - 2 := by rw [← hM_lam0]; ring
          _ ≤ Tx0_hi - 2 := sub_le_sub_right hTx0_mem.2 2
          _ < nineMeanY_v16 (2547 / 250) - 2 := sub_lt_sub_right hyb0_gt 2
          _ ≤ extendedGaussianMean q (yTilt (2547 / 250) - 2 * q) := sub_le_iff_le_add.mpr hM0_yb
      linarith
    obtain ⟨hw_a, hZ_a⟩ := gaussWeight_and_partitionFn_Sge1_mono_v16 hlam0_ge
    obtain ⟨hw_b, hZ_b⟩ := gaussWeight_and_partitionFn_Sge1_mono_v16 hlam0_le
    obtain ⟨hZa_lb, _⟩ := partitionFn_Sge1_yTilt_bounds_v16 (y := 1273 / 125) (by norm_num) (by norm_num)
    obtain ⟨_, hZb_ub⟩ := partitionFn_Sge1_yTilt_bounds_v16 (y := 2547 / 250) (by norm_num) (by norm_num)
    obtain ⟨-, -, w1a, -, -, -, -, -, -⟩ := weights_yTilt (1273 / 125) (by norm_num)
    obtain ⟨-, -, w1b, -, -, -, -, -, -⟩ := weights_yTilt (2547 / 250) (by norm_num)
    have hZ0_pos : 0 < partitionFn Sge1 lam_0 :=
      lt_of_lt_of_le (by unfold ninePartY_v16 sevenPartY; norm_num) (hZa_lb.trans hZ_a)
    dsimp [p1_0]; unfold p1Inf; dsimp [lam_0] at *
    exact ⟨div_le_div₀ (gaussWeight_pos _ _).le (w1a ▸ hw_a 1 le_rfl) hZ0_pos (hZ_b.trans hZb_ub),
      div_le_div₀ (by norm_num) (w1b ▸ hw_b 1 le_rfl)
        (by unfold ninePartY_v16 sevenPartY; norm_num) (hZa_lb.trans hZ_a)⟩
  have hkappa0_bds : (43 / 5 : ℝ) < kappa_0 ∧ kappa_0 < 44 / 5 := by
    obtain ⟨_, hg1_0_lo, hg1_0_hi, _, _, _, _⟩ := phiInfAux_deriv_sharp_bounds_v16 hp10_ioo
    change 1 / 2 + p1_0 / 3 < g_prime p1_0 at hg1_0_lo
    change g_prime p1_0 < 1 / 2 + p1_0 / (3 * (1 - p1_0)) at hg1_0_hi
    have hg1_0_pos : 0 < g_prime p1_0 := lt_trans (by linarith [hp10_ioo.1]) hg1_0_lo
    have h1mp10_pos : 0 < 1 - p1_0 := sub_pos.mpr hp10_ioo.2
    have hV0_pos : 0 < V_Sge1 lam_0 := lt_trans (by norm_num) hV0_lo
    have hV1_pos : 0 < V_Sge1 (lam_0 - Real.log 2) := extendedGaussianRawVariance_pos q _ q_pos
    -- Rewrite `kappa_0` using `V_0 / ((1 - p1_0) * V_1) = 1 / (1 - p1_0*(Tx0-1)²/((1-p1_0)*V_0))`:
    set A : ℝ := Real.log 2 / (2 * g_prime p1_0) -
      p1_0 * (phaseTarget criticalPhaseX0 - 1) / V_Sge1 lam_0
    set R_v : ℝ := 1 - p1_0 * (phaseTarget criticalPhaseX0 - 1) ^ 2 / ((1 - p1_0) * V_Sge1 lam_0)
    have hR_eq : (1 - p1_0) * V_Sge1 (lam_0 - Real.log 2) = R_v * V_Sge1 lam_0 := by
      have ht : (1 - p1_0) * V_Sge1 (lam_0 - Real.log 2) =
          V_Sge1 lam_0 - (p1_0 / (1 - p1_0)) * (phaseTarget criticalPhaseX0 - 1) ^ 2 := by
        linarith only [htot_var]
      rw [ht]; dsimp [R_v]; field_simp [h1mp10_pos.ne', hV0_pos.ne']
    have hR_pos : 0 < R_v := by
      have : 0 < R_v * V_Sge1 lam_0 := hR_eq ▸ mul_pos h1mp10_pos hV1_pos
      exact (mul_pos_iff_of_pos_right hV0_pos).mp this
    have hA_eq : -(deriv phiInf criticalPhaseX0 / g_prime p1_0) = A := by
      rw [hderiv_phi_x0]; dsimp [A]; field_simp [hg1_0_pos.ne', hV0_pos.ne']; ring
    have hkappa_rew : kappa_0 = A ^ 2 / (4 * Real.log 2 * p1_0 * (1 - p1_0) * R_v) := by
      have hsq_A : (deriv phiInf criticalPhaseX0) ^ 2 = A ^ 2 * (g_prime p1_0) ^ 2 := by
        rw [← hA_eq]; field_simp [hg1_0_pos.ne']
      dsimp [kappa_0]; rw [hsq_A]
      have hden : 4 * Real.log 2 * p1_0 * (1 - p1_0) ^ 2 * (g_prime p1_0) ^ 2 * V_Sge1 (lam_0 - Real.log 2) =
          (4 * Real.log 2 * p1_0 * (1 - p1_0) * R_v) * ((g_prime p1_0) ^ 2 * V_Sge1 lam_0) := by
        calc 4 * Real.log 2 * p1_0 * (1 - p1_0) ^ 2 * (g_prime p1_0) ^ 2 * V_Sge1 (lam_0 - Real.log 2)
            = 4 * Real.log 2 * p1_0 * (1 - p1_0) * (g_prime p1_0) ^ 2 *
                ((1 - p1_0) * V_Sge1 (lam_0 - Real.log 2)) := by ring
          _ = _ := by rw [hR_eq]; ring
      rw [hden]; field_simp [hq_pos.ne', hp10_ioo.1.ne', h1mp10_pos.ne', hR_pos.ne', hg1_0_pos.ne', hV0_pos.ne']
    rw [hkappa_rew]
    set p_lo : ℝ := (1273 / 125 : ℝ) / sge1Bound9Y_v16 (2547 / 250)
    set p_hi : ℝ := (2547 / 250 : ℝ) / ninePartY_v16 (1273 / 125)
    set Tm1_lo : ℝ := 288539008 / 100000000 - 291 / 10000
    set Tm1_hi : ℝ := 288539009 / 100000000 - 290 / 10000
    have hTm1_lo : Tm1_lo ≤ phaseTarget criticalPhaseX0 - 1 := by
      dsimp [Tm1_lo]; unfold phaseTarget; linarith [hx0_hi, h2lo]
    have hTm1_hi : phaseTarget criticalPhaseX0 - 1 ≤ Tm1_hi := by
      dsimp [Tm1_hi]; unfold phaseTarget; linarith [hx0_lo, h2hi]
    have hTm1_lo_pos : 0 < Tm1_lo := by dsimp [Tm1_lo]; norm_num
    have hp_lo_pos : 0 < p_lo := by dsimp [p_lo]; unfold sge1Bound9Y_v16 ninePartY_v16 sevenPartY; norm_num
    have hp_hi_lt1 : p_hi < 1 := by dsimp [p_hi]; unfold ninePartY_v16 sevenPartY; norm_num
    set g_lo : ℝ := 1 / 2 + p_lo / 3
    set g_hi : ℝ := 1 / 2 + p_hi / (3 * (1 - p_hi))
    set A_lo : ℝ := 0.6931471803 / (2 * g_hi) - p_hi * Tm1_hi / (1411 / 1000)
    set A_hi : ℝ := 0.6931471808 / (2 * g_lo) - p_lo * Tm1_lo / (1417 / 1000)
    set R_lo : ℝ := 1 - p_hi * Tm1_hi ^ 2 / ((1 - p_hi) * (1411 / 1000))
    set R_hi : ℝ := 1 - p_lo * Tm1_lo ^ 2 / ((1 - p_lo) * (1417 / 1000))
    have hA_lo_pos : 0 < A_lo := by
      dsimp [A_lo, g_hi, p_hi, Tm1_hi]; unfold ninePartY_v16 sevenPartY; norm_num
    have hR_lo_pos : 0 < R_lo := by
      dsimp [R_lo, p_hi, Tm1_hi]; unfold ninePartY_v16 sevenPartY; norm_num
    have hrat_lo : (43 / 5 : ℝ) < A_lo ^ 2 / (4 * 0.6931471808 * p_hi * (1 - p_lo) * R_hi) := by
      dsimp [A_lo, R_hi, g_hi, p_lo, p_hi, Tm1_lo, Tm1_hi]
      unfold sge1Bound9Y_v16 ninePartY_v16 sevenPartY; norm_num
    have hrat_hi : A_hi ^ 2 / (4 * 0.6931471803 * p_lo * (1 - p_hi) * R_lo) < 44 / 5 := by
      dsimp [A_hi, R_lo, g_lo, p_lo, p_hi, Tm1_lo, Tm1_hi]
      unfold sge1Bound9Y_v16 ninePartY_v16 sevenPartY; norm_num
    have hg_lo_def : g_lo = 1 / 2 + p_lo / 3 := rfl
    have hg_hi_def : g_hi = 1 / 2 + p_hi / (3 * (1 - p_hi)) := rfl
    have hA_lo_def : A_lo = 0.6931471803 / (2 * g_hi) - p_hi * Tm1_hi / (1411 / 1000) := rfl
    have hA_hi_def : A_hi = 0.6931471808 / (2 * g_lo) - p_lo * Tm1_lo / (1417 / 1000) := rfl
    have hR_lo_def : R_lo = 1 - p_hi * Tm1_hi ^ 2 / ((1 - p_hi) * (1411 / 1000)) := rfl
    have hR_hi_def : R_hi = 1 - p_lo * Tm1_lo ^ 2 / ((1 - p_lo) * (1417 / 1000)) := rfl
    clear_value p_lo p_hi Tm1_lo Tm1_hi g_lo g_hi A_lo A_hi R_lo R_hi
    have hp_hi_pos : 0 < p_hi := lt_of_lt_of_le hp10_ioo.1 hp10_bds.2
    have hp_lo_lt1 : p_lo < 1 := lt_of_le_of_lt hp10_bds.1 hp10_ioo.2
    have hTm1_pos : 0 < phaseTarget criticalPhaseX0 - 1 := lt_of_lt_of_le hTm1_lo_pos hTm1_lo
    have hTm1_hi_pos : 0 < Tm1_hi := lt_of_lt_of_le hTm1_pos hTm1_hi
    have hg_lo : g_lo ≤ g_prime p1_0 := by rw [hg_lo_def]; linarith only [hp10_bds.1, hg1_0_lo]
    have hg_hi : g_prime p1_0 ≤ g_hi := by
      rw [hg_hi_def]
      have : p1_0 / (3 * (1 - p1_0)) ≤ p_hi / (3 * (1 - p_hi)) := by
        rw [div_le_div_iff₀ (by linarith only [h1mp10_pos]) (by linarith only [hp_hi_lt1])]
        linarith only [hp10_bds.2]
      linarith only [hg1_0_hi, this]
    have hA_ge : A_lo ≤ A := by
      dsimp [A]; rw [hA_lo_def]
      have h1 : 0.6931471803 / (2 * g_hi) ≤ Real.log 2 / (2 * g_prime p1_0) :=
        div_le_div₀ hq_pos.le hqlo.le (by linarith only [hg1_0_pos]) (by linarith only [hg_hi])
      have h2 : p1_0 * (phaseTarget criticalPhaseX0 - 1) / V_Sge1 lam_0 ≤ p_hi * Tm1_hi / (1411 / 1000) :=
        div_le_div₀ (mul_nonneg hp_hi_pos.le hTm1_hi_pos.le)
          (mul_le_mul hp10_bds.2 hTm1_hi hTm1_pos.le hp_hi_pos.le)
          (by norm_num) hV0_lo.le
      linarith only [h1, h2]
    have hA_le : A ≤ A_hi := by
      dsimp [A]; rw [hA_hi_def]
      have hg_lo_pos : 0 < g_lo := by rw [hg_lo_def]; linarith only [hp_lo_pos]
      have h1 : Real.log 2 / (2 * g_prime p1_0) ≤ 0.6931471808 / (2 * g_lo) :=
        div_le_div₀ (by norm_num) hqhi.le (by linarith only [hg_lo_pos]) (by linarith only [hg_lo])
      have h2 : p_lo * Tm1_lo / (1417 / 1000) ≤ p1_0 * (phaseTarget criticalPhaseX0 - 1) / V_Sge1 lam_0 :=
        div_le_div₀ (mul_nonneg hp10_ioo.1.le hTm1_pos.le)
          (mul_le_mul hp10_bds.1 hTm1_lo hTm1_lo_pos.le hp10_ioo.1.le)
          hV0_pos hV0_hi.le
      linarith only [h1, h2]
    have hR_ge : R_lo ≤ R_v := by
      dsimp [R_v]; rw [hR_lo_def]
      have hsq : (phaseTarget criticalPhaseX0 - 1) ^ 2 ≤ Tm1_hi ^ 2 :=
        pow_le_pow_left₀ hTm1_pos.le hTm1_hi 2
      have hnum : p1_0 * (phaseTarget criticalPhaseX0 - 1) ^ 2 ≤ p_hi * Tm1_hi ^ 2 :=
        mul_le_mul hp10_bds.2 hsq (sq_nonneg _) hp_hi_pos.le
      have hden : (1 - p_hi) * (1411 / 1000) ≤ (1 - p1_0) * V_Sge1 lam_0 :=
        mul_le_mul (by linarith only [hp10_bds.2]) hV0_lo.le (by norm_num) h1mp10_pos.le
      have hq_le := div_le_div₀ (mul_nonneg hp_hi_pos.le (sq_nonneg _))
        hnum (mul_pos (sub_pos.mpr hp_hi_lt1) (by norm_num)) hden
      exact sub_le_sub_left hq_le 1
    have hR_le : R_v ≤ R_hi := by
      dsimp [R_v]; rw [hR_hi_def]
      have hsq : Tm1_lo ^ 2 ≤ (phaseTarget criticalPhaseX0 - 1) ^ 2 :=
        pow_le_pow_left₀ hTm1_lo_pos.le hTm1_lo 2
      have hnum : p_lo * Tm1_lo ^ 2 ≤ p1_0 * (phaseTarget criticalPhaseX0 - 1) ^ 2 :=
        mul_le_mul hp10_bds.1 hsq (sq_nonneg _) hp10_ioo.1.le
      have hden : (1 - p1_0) * V_Sge1 lam_0 ≤ (1 - p_lo) * (1417 / 1000) :=
        mul_le_mul (by linarith only [hp10_bds.1]) hV0_hi.le hV0_pos.le (sub_pos.mpr hp_lo_lt1).le
      have hq_le := div_le_div₀ (mul_nonneg hp10_ioo.1.le (sq_nonneg _)) hnum
        (mul_pos h1mp10_pos hV0_pos) hden
      exact sub_le_sub_left hq_le 1
    have hR_hi_pos : 0 < R_hi := lt_of_lt_of_le hR_pos hR_le
    constructor
    · refine lt_of_lt_of_le hrat_lo (div_le_div₀ (sq_nonneg A) (pow_le_pow_left₀ hA_lo_pos.le hA_ge 2)
        (mul_pos (mul_pos (mul_pos (by positivity) hp10_ioo.1) h1mp10_pos) hR_pos) ?_)
      have hm1 : 4 * Real.log 2 * p1_0 ≤ 4 * 0.6931471808 * p_hi :=
        mul_le_mul (by linarith only [hqhi]) hp10_bds.2 hp10_ioo.1.le (by norm_num)
      have hm2 : (1 - p1_0) * R_v ≤ (1 - p_lo) * R_hi :=
        mul_le_mul (by linarith only [hp10_bds.1]) hR_le hR_pos.le (sub_pos.mpr hp_lo_lt1).le
      calc 4 * Real.log 2 * p1_0 * (1 - p1_0) * R_v
          = (4 * Real.log 2 * p1_0) * ((1 - p1_0) * R_v) := by ring
        _ ≤ (4 * 0.6931471808 * p_hi) * ((1 - p_lo) * R_hi) :=
            mul_le_mul hm1 hm2 (mul_pos h1mp10_pos hR_pos).le (mul_pos (by norm_num) hp_hi_pos).le
        _ = _ := by ring
    · refine lt_of_le_of_lt (div_le_div₀ (sq_nonneg A_hi)
        (pow_le_pow_left₀ (lt_of_lt_of_le hA_lo_pos hA_ge).le hA_le 2)
        (mul_pos (mul_pos (mul_pos (by norm_num) hp_lo_pos) (sub_pos.mpr hp_hi_lt1)) hR_lo_pos) ?_) hrat_hi
      have hm1 : 4 * 0.6931471803 * p_lo ≤ 4 * Real.log 2 * p1_0 :=
        mul_le_mul (by linarith only [hqlo]) hp10_bds.1 hp_lo_pos.le (by positivity)
      have hm2 : (1 - p_hi) * R_lo ≤ (1 - p1_0) * R_v :=
        mul_le_mul (by linarith only [hp10_bds.2]) hR_ge hR_lo_pos.le h1mp10_pos.le
      calc 4 * 0.6931471803 * p_lo * (1 - p_hi) * R_lo
          = (4 * 0.6931471803 * p_lo) * ((1 - p_hi) * R_lo) := by ring
        _ ≤ (4 * Real.log 2 * p1_0) * ((1 - p1_0) * R_v) :=
            mul_le_mul hm1 hm2 (mul_pos (sub_pos.mpr hp_hi_lt1) hR_lo_pos).le
              (mul_pos (by positivity) hp10_ioo.1).le
        _ = _ := by ring
  -- `lim_{d ↑ x₀} deriv (deriv Psi) d = kappa_0`:
  have htend_d2_left :
      Tendsto (deriv (deriv Psi)) (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0))
        (nhds kappa_0) := by
    have hθ0_eq : capThresholdTheta criticalPhaseX0 = p1_0 := capThresholdTheta_x0_eq_p1Inf
    have h1mp10_pos : 0 < 1 - p1_0 := sub_pos.mpr hp10_ioo.2
    have hu0_eq : u_fn_v16 criticalPhaseX0 = (phaseTarget criticalPhaseX0 - 1) / (1 - p1_0) := by
      unfold u_fn_v16; rw [hθ0_eq]
    have hu0_gt2 : 2 < u_fn_v16 criticalPhaseX0 := by
      rw [hu0_eq, lt_div_iff₀ h1mp10_pos]; linarith [hTx0_gt3, hp10_ioo.1]
    have ht_θ : Tendsto capThresholdTheta (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0))
        (nhds p1_0) := by
      rw [← hθ0_eq]
      refine (continuousOn_capThresholdTheta criticalPhaseX0 ⟨hx0_pos.le, le_rfl⟩).mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx0_pos), self_mem_nhdsWithin] with x h1 h2
      exact ⟨h1.le, h2.le⟩
    have ht_1mθ : Tendsto (fun x ↦ 1 - capThresholdTheta x)
        (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0)) (nhds (1 - p1_0)) :=
      tendsto_const_nhds.sub ht_θ
    have ht_T : Tendsto phaseTarget (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0))
        (nhds (phaseTarget criticalPhaseX0)) :=
      (by unfold phaseTarget; exact continuous_const.sub continuous_id : Continuous phaseTarget).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht_u : Tendsto u_fn_v16 (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0))
        (nhds (u_fn_v16 criticalPhaseX0)) := by
      rw [hu0_eq]; exact (ht_T.sub tendsto_const_nhds).div ht_1mθ h1mp10_pos.ne'
    obtain ⟨_, hg1_0_lo, _, hd_g1_0, _, _, _⟩ := phiInfAux_deriv_sharp_bounds_v16 hp10_ioo
    have hg1_0_pos : 0 < g1_v16 p1_0 := by
      change 1 / 2 + p1_0 / 3 < g1_v16 p1_0 at hg1_0_lo
      exact lt_trans (by linarith [hp10_ioo.1]) hg1_0_lo
    have ht_g1 : Tendsto (fun x ↦ g1_v16 (capThresholdTheta x))
        (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0)) (nhds (g1_v16 p1_0)) :=
      hd_g1_0.continuousAt.tendsto.comp ht_θ
    have ht_θ1 : Tendsto θ1_fn_v16 (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0))
        (nhds ((Real.log 2 / 2) / g1_v16 p1_0)) :=
      tendsto_const_nhds.div ht_g1 hg1_0_pos.ne'
    have hc_g2_0 : ContinuousAt g2_v16 p1_0 := by
      unfold g2_v16
      exact ((((continuousAt_id.pow 2).div (continuousAt_const.sub continuousAt_id) h1mp10_pos.ne').add
        (continuousAt_const.mul continuousAt_id)).add
        (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).log h1mp10_pos.ne'))).div
        (continuousAt_id.pow 3) (pow_ne_zero 3 hp10_ioo.1.ne')
    have ht_θ2 : Tendsto θ2_fn_v16 (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0))
        (nhds (-(Real.log 2 / 2) * g2_v16 p1_0 * ((Real.log 2 / 2) / g1_v16 p1_0) / (g1_v16 p1_0) ^ 2)) :=
      ((tendsto_const_nhds.mul (hc_g2_0.tendsto.comp ht_θ)).mul ht_θ1).div (ht_g1.pow 2)
        (pow_ne_zero 2 hg1_0_pos.ne')
    have ht_u1 : Tendsto u1_fn_v16 (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0))
        (nhds ((((Real.log 2 / 2) / g1_v16 p1_0) * u_fn_v16 criticalPhaseX0 - 1) / (1 - p1_0))) :=
      ((ht_θ1.mul ht_u).sub tendsto_const_nhds).div ht_1mθ h1mp10_pos.ne'
    have ht_lam : Tendsto (fun x ↦ sge1Tilt (phaseTarget x))
        (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0)) (nhds lam_0) :=
      ((continuousOn_sge1Tilt_v16 _ (by linarith only [hTx0_gt3] : 1 < phaseTarget criticalPhaseX0)).continuousAt
        (Ioi_mem_nhds (by linarith only [hTx0_gt3]))).tendsto.comp ht_T
    have ht_μ : Tendsto (fun x ↦ sge1Tilt (u_fn_v16 x))
        (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0)) (nhds (lam_0 - Real.log 2)) := by
      have h0 : sge1Tilt (u_fn_v16 criticalPhaseX0) = lam_0 - Real.log 2 := by rw [hu0_eq]; exact hu0_tilt
      rw [← h0]
      exact ((continuousOn_sge1Tilt_v16 _ (by linarith only [hu0_gt2] : 1 < u_fn_v16 criticalPhaseX0)).continuousAt
        (Ioi_mem_nhds (by linarith only [hu0_gt2]))).tendsto.comp ht_u
    have ht_Vlam : Tendsto (fun x ↦ extendedGaussianRawVariance q (sge1Tilt (phaseTarget x) - 2 * q))
        (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0)) (nhds (V_Sge1 lam_0)) :=
      continuous_extendedGaussianRawVariance_q_v16.continuousAt.tendsto.comp (ht_lam.sub tendsto_const_nhds)
    have ht_Vμ : Tendsto (fun x ↦ extendedGaussianRawVariance q (sge1Tilt (u_fn_v16 x) - 2 * q))
        (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0)) (nhds (V_Sge1 (lam_0 - Real.log 2))) :=
      continuous_extendedGaussianRawVariance_q_v16.continuousAt.tendsto.comp (ht_μ.sub tendsto_const_nhds)
    have ht_log_odds : Tendsto (fun x ↦ Real.log ((1 - capThresholdTheta x) / capThresholdTheta x))
        (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0)) (nhds (Real.log ((1 - p1_0) / p1_0))) :=
      (Real.continuousAt_log (div_pos h1mp10_pos hp10_ioo.1).ne').tendsto.comp
        (ht_1mθ.div ht_θ hp10_ioo.1.ne')
    have hZ_pos : 0 < partitionFn Sge1 (lam_0 - Real.log 2) := by
      rw [partitionFn_Sge1_eq_shift_extendedGaussian]
      exact mul_pos (Real.exp_pos _) (extendedGaussianPartition_pos q_pos)
    have ht_logZ : Tendsto (fun x ↦ Real.log (partitionFn Sge1 (sge1Tilt (u_fn_v16 x))))
        (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0))
        (nhds (Real.log (partitionFn Sge1 (lam_0 - Real.log 2)))) :=
      (Real.continuousAt_log hZ_pos.ne').tendsto.comp
        ((hasDerivAt_partitionFn_Sge1_v16 _).continuousAt.tendsto.comp ht_μ)
    have hV0_pos : 0 < V_Sge1 lam_0 := lt_trans (by norm_num) hV0_lo
    have hV1_pos : 0 < V_Sge1 (lam_0 - Real.log 2) := extendedGaussianRawVariance_pos q _ q_pos
    have ht_Psi2 : Tendsto Psi2_v16 (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0))
        (nhds (((((Real.log 2 / 2) / g1_v16 p1_0) ^ 2 / (p1_0 * (1 - p1_0)) -
          1 / V_Sge1 lam_0 +
          (1 - p1_0) * ((((Real.log 2 / 2) / g1_v16 p1_0) * u_fn_v16 criticalPhaseX0 - 1) / (1 - p1_0)) ^ 2 /
            V_Sge1 (lam_0 - Real.log 2) -
          (-(Real.log 2 / 2) * g2_v16 p1_0 * ((Real.log 2 / 2) / g1_v16 p1_0) / (g1_v16 p1_0) ^ 2) *
            (Real.log ((1 - p1_0) / p1_0) - Real.log (partitionFn Sge1 (lam_0 - Real.log 2)))) /
          (4 * Real.log 2)))) := by
      unfold Psi2_v16
      exact ((((ht_θ1.pow 2).div (ht_θ.mul ht_1mθ) (mul_pos hp10_ioo.1 h1mp10_pos).ne').sub
        (tendsto_const_nhds.div ht_Vlam hV0_pos.ne')).add
        ((ht_1mθ.mul (ht_u1.pow 2)).div ht_Vμ hV1_pos.ne') |>.sub
        (ht_θ2.mul (ht_log_odds.sub ht_logZ))).div_const (4 * Real.log 2)
    have hlim_eq :
        ((((Real.log 2 / 2) / g1_v16 p1_0) ^ 2 / (p1_0 * (1 - p1_0)) -
          1 / V_Sge1 lam_0 +
          (1 - p1_0) * ((((Real.log 2 / 2) / g1_v16 p1_0) * u_fn_v16 criticalPhaseX0 - 1) / (1 - p1_0)) ^ 2 /
            V_Sge1 (lam_0 - Real.log 2) -
          (-(Real.log 2 / 2) * g2_v16 p1_0 * ((Real.log 2 / 2) / g1_v16 p1_0) / (g1_v16 p1_0) ^ 2) *
            (Real.log ((1 - p1_0) / p1_0) - Real.log (partitionFn Sge1 (lam_0 - Real.log 2)))) /
          (4 * Real.log 2)) = kappa_0 := by
      rw [hlog_p10, sub_self, mul_zero, sub_zero, hu0_eq]
      have hg_same : g_prime p1_0 = g1_v16 p1_0 := rfl
      dsimp only [kappa_0]; rw [hderiv_phi_x0, hg_same]
      have hg0_ne : g1_v16 p1_0 ≠ 0 := hg1_0_pos.ne'
      have hp0_ne : p1_0 ≠ 0 := hp10_ioo.1.ne'
      have h1mp0_ne : 1 - p1_0 ≠ 0 := h1mp10_pos.ne'
      have hV0_ne : V_Sge1 lam_0 ≠ 0 := hV0_pos.ne'
      have hV1_ne : V_Sge1 (lam_0 - Real.log 2) ≠ 0 := hV1_pos.ne'
      generalize g1_v16 p1_0 = G0 at hg0_ne ⊢
      field_simp [hq_pos.ne', hp0_ne, h1mp0_ne, hg0_ne, hV0_ne, hV1_ne]
      rw [htot_var]
      field_simp [h1mp0_ne]
      ring
    rw [← hlim_eq, hPsi_def]
    refine ht_Psi2.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx0_pos), self_mem_nhdsWithin] with x hx_pos hx_lt
    exact ((hPsi_d2_on x ⟨hx_pos, hx_lt⟩).1.deriv).symm
  -- `lim_{d ↓ x₀} deriv (deriv Psi) d = 0` and `¬ ContDiffOn ℝ 2 Psi (Set.Ioo 0 1)`:
  have hd2_zero_above : ∀ x ∈ Set.Ioo criticalPhaseX0 1, deriv (deriv Psi) x = 0 := by
    intro x hx
    have heq0 : Psi =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact hPsi_zero_ge y ⟨hy.1.le, hy.2⟩
    have hd1_zero : deriv Psi =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      have hy_eq : Psi =ᶠ[nhds y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
        exact hPsi_zero_ge z ⟨hz.1.le, hz.2⟩
      exact ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hy_eq).deriv
    exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hd1_zero).deriv
  have htend_d2_right :
      Tendsto (deriv (deriv Psi)) (nhdsWithin criticalPhaseX0 (Set.Ioi criticalPhaseX0))
        (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hx0_lt1)] with x hx_gt hx_lt1
    exact (hd2_zero_above x ⟨hx_gt, hx_lt1⟩).symm
  have hnot_C2_01 : ¬ ContDiffOn ℝ 2 Psi (Set.Ioo (0 : ℝ) 1) := by
    intro hc2
    have hc2' : ContDiffOn ℝ (1 + 1) Psi (Set.Ioo (0 : ℝ) 1) := hc2
    have hc1 : ContDiffOn ℝ (0 + 1) (deriv Psi) (Set.Ioo (0 : ℝ) 1) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hc2').2.2
    have hc0 : ContinuousOn (deriv (deriv Psi)) (Set.Ioo (0 : ℝ) 1) :=
      contDiffOn_zero.mp (((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hc1).2.2)
    have hcont_at : ContinuousAt (deriv (deriv Psi)) criticalPhaseX0 :=
      (hc0 criticalPhaseX0 ⟨hx0_pos, hx0_lt1⟩).continuousAt (Ioo_mem_nhds hx0_pos hx0_lt1)
    haveI : (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact Set.mem_Iic.mpr le_rfl)
    haveI : (nhdsWithin criticalPhaseX0 (Set.Ioi criticalPhaseX0)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl)
    have heq_l : deriv (deriv Psi) criticalPhaseX0 = kappa_0 :=
      tendsto_nhds_unique (hcont_at.tendsto.mono_left nhdsWithin_le_nhds) htend_d2_left
    have heq_r : deriv (deriv Psi) criticalPhaseX0 = 0 :=
      tendsto_nhds_unique (hcont_at.tendsto.mono_left nhdsWithin_le_nhds) htend_d2_right
    linarith [hkappa0_bds.1, heq_l, heq_r]
  -- `lim_{d ↑ x₀} Psi d / (x₀ - d)² = kappa_0 / 2`:
  have htend_quad_x0 :
      Tendsto (fun d : ℝ ↦ Psi d / (criticalPhaseX0 - d) ^ 2)
        (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0)) (nhds (kappa_0 / 2)) :=
    hPsi_def ▸ tendsto_psi_div_sq_x0_v16 (hPsi_def ▸ htend_d2_left)
  obtain ⟨hks_lo, hks_hi, htend_sing, htend_d1_ratio, htend_sec_ratio⟩ :=
    zeroPhase_singularity_and_limits_v16
  have hPsi_80 : Psi (1 / 80) < 16 / 10000 := psi_at_one_div_80_lt_v16
  have hPsi_sandwich : ∀ d ∈ Set.Icc (0 : ℝ) criticalPhaseX0,
      (43 / 10 : ℝ) * (criticalPhaseX0 - d) ^ 2 ≤ Psi d ∧
        Psi d ≤ 9 * (criticalPhaseX0 - d) ^ 2 := psi_sharp_quadratic_sandwich_v16
  exact ⟨p1Inf_and_capThresholdTheta_lt_1001_div_50000_v16.2,
    ⟨htot_var, hV0_lo, hV0_hi, sge1RawVariance_gt_three_quarters_on_reduced_v16⟩,
    ⟨hC1_01, hC2_0x0, hnot_C2_01⟩,
    hPsi_d2_gt435,
    ⟨hkappa0_bds.1, hkappa0_bds.2, htend_d2_left, htend_d2_right, htend_quad_x0,
      by linarith [hkappa0_bds.1], by linarith [hkappa0_bds.2]⟩,
    ⟨hks_lo, hks_hi, htend_sing, htend_d1_ratio, htend_sec_ratio⟩,
    ⟨hPsi_80, hPsi_sandwich⟩⟩

/-!
## 3. Universal Fourth-Order Corridor-Root Expansion & Explicit Closed-Form Benchmarks (`Pillar 1`)
-/

private noncomputable def kappa_st_v16 : ℝ :=
  3 - Real.log 2 + (1 - 2 / Real.log 2) * Real.log (Real.log 2) -
    (1 / 2 : ℝ) * Real.log (Real.pi * Real.log 2)

private noncomputable def Upsilon_v16 (d : ℝ) : ℝ :=
  kappa_st_v16 + (Real.log 2 / 2) * (phaseTarget d) ^ 2 + dualValue Sge1 (phaseTarget d)

private noncomputable def Upsilon_star_v16 (d : ℝ) : ℝ :=
  kappa_st_v16 + (Real.log 2 / 2) * (phaseTarget d) ^ 2 + F_star_v16 d

private noncomputable def obj_Sge1_v16 (n : ℕ) (tau s : ℝ) : ℝ :=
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

private theorem kappa_st_bounds_and_upsilon_props_v16 :
    (260876 / 100000 : ℝ) < kappa_st_v16 ∧ kappa_st_v16 < 260877 / 100000 ∧
      (∀ d : ℝ, Upsilon_star_v16 d = Upsilon_v16 d - 4 * Real.log 2 * Psi_v16 d) ∧
      ContinuousOn Upsilon_v16 (Set.Ico (0 : ℝ) 1) ∧
      ContinuousOn Upsilon_star_v16 (Set.Ico (0 : ℝ) 1) ∧
      ∃ B_ups : ℝ, 0 < B_ups ∧
        ∀ d ∈ Set.Ico (0 : ℝ) 1, |Upsilon_v16 d| ≤ B_ups ∧ |Upsilon_star_v16 d| ≤ B_ups := by
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hqlo := Real.log_two_gt_d9
  have hqhi := Real.log_two_lt_d9
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v16
  have hpilo : (3141592 / 1000000 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d6; norm_num at h ⊢; exact h
  have hpihi : Real.pi < (3141593 / 1000000 : ℝ) := by
    have h := Real.pi_lt_d6; norm_num at h ⊢; exact h
  have hlog_pi_lb : (0.6931471803 : ℝ) + 451582483 / 1000000000 ≤ Real.log Real.pi := by
    have h1 := log_ge_of_artanh (m := 3141592 / 1000000) (c := 2) (u := 222030841 / 1000000000)
      (lc := 0.6931471803) (L := 451582483 / 1000000000)
      (by norm_num) hqlo.le (by norm_num) (by norm_num) (by norm_num) 5
      (by norm_num [Finset.sum_range_succ])
    exact h1.trans (Real.log_le_log (by norm_num) hpilo.le)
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
    have h1 := log_ge_of_artanh (m := 0.6931471803) (c := 1 / 2) (u := 161880431 / 1000000000)
      (lc := -(0.6931471808 : ℝ)) (L := 163317129 / 500000000)
      (by norm_num) hc2 (by norm_num) (by norm_num) (by norm_num) 5
      (by norm_num [Finset.sum_range_succ])
    exact h1.trans (Real.log_le_log (by norm_num) hqlo.le)
  have hlog_q_ub : Real.log (Real.log 2) ≤ -(183256459 / 500000000 : ℝ) := by
    have hinv := log_ge_of_artanh (m := 1 / 0.6931471808) (c := 1) (u := 90616109 / 500000000)
      (lc := 0) (L := 183256459 / 500000000)
      (by norm_num) log_one_ge (by norm_num) (by norm_num) (by norm_num) 5
      (by norm_num [Finset.sum_range_succ])
    rw [one_div, Real.log_inv, zero_add] at hinv
    exact (Real.log_le_log hq_pos hqhi.le).trans (by linarith only [hinv])
  have hk_bds : (260876 / 100000 : ℝ) < kappa_st_v16 ∧ kappa_st_v16 < 260877 / 100000 := by
    unfold kappa_st_v16
    rw [Real.log_mul Real.pi_ne_zero hq_pos.ne']
    have hrew : (1 - 2 / Real.log 2) * Real.log (Real.log 2) =
        (2 / Real.log 2 - 1) * (-Real.log (Real.log 2)) := by ring
    rw [hrew]
    have hm_lo : (288539008 / 100000000 - 1 : ℝ) * (183256459 / 500000000) ≤
        (2 / Real.log 2 - 1) * (-Real.log (Real.log 2)) :=
      mul_le_mul (by linarith only [h2lo]) (by linarith only [hlog_q_ub])
        (by norm_num) (by linarith only [h2lo])
    have hm_hi : (2 / Real.log 2 - 1) * (-Real.log (Real.log 2)) ≤
        (288539009 / 100000000 - 1 : ℝ) * (0.6931471808 - 163317129 / 500000000) :=
      mul_le_mul (by linarith only [h2hi]) (by linarith only [hlog_q_lb])
        (by linarith only [hlog_q_ub]) (by norm_num)
    exact ⟨by linarith only [hqhi, hm_lo, hlog_pi_ub, hlog_q_ub],
      by linarith only [hqlo, hm_hi, hlog_pi_lb, hlog_q_lb]⟩
  have hUps_rel : ∀ d : ℝ, Upsilon_star_v16 d = Upsilon_v16 d - 4 * Real.log 2 * Psi_v16 d := by
    intro d; unfold Upsilon_star_v16 Upsilon_v16 Psi_v16; field_simp [hq_pos.ne']; ring
  obtain ⟨_, _, _, _, hPsi_cont, _, _, _, hAnti_Psi, _,
    _, _, hPsi0_hi, _, _, _, _, _, _, hPsi_zero_ge⟩ :=
    boundaryPenaltyPsi_c1_convex_and_quadratic_bounds
  change ContinuousOn Psi_v16 (Set.Ico 0 1) at hPsi_cont
  change StrictAntiOn Psi_v16 (Set.Icc 0 criticalPhaseX0) at hAnti_Psi
  change Psi_v16 0 < 731 / 100000 at hPsi0_hi
  change ∀ d ∈ Set.Ico criticalPhaseX0 1, Psi_v16 d = 0 at hPsi_zero_ge
  have hUps_cont_Icc : ContinuousOn Upsilon_v16 (Set.Icc (0 : ℝ) 1) := by
    intro d hd
    have hT_gt1 : 1 < phaseTarget d := by unfold phaseTarget; linarith only [hd.2, h2lo]
    have hc_T : ContinuousAt phaseTarget d :=
      (by unfold phaseTarget; exact continuous_const.sub continuous_id : Continuous phaseTarget).continuousAt
    have hc_dual : ContinuousAt (fun x : ℝ ↦ dualValue Sge1 (phaseTarget x)) d :=
      (hasDerivAt_dualValue_Sge1_v16 hT_gt1).continuousAt.comp hc_T
    unfold Upsilon_v16
    exact ((continuousAt_const.add (continuousAt_const.mul (hc_T.pow 2))).add hc_dual).continuousWithinAt
  have hUps_cont : ContinuousOn Upsilon_v16 (Set.Ico (0 : ℝ) 1) :=
    hUps_cont_Icc.mono Set.Ico_subset_Icc_self
  have hUps_star_cont : ContinuousOn Upsilon_star_v16 (Set.Ico (0 : ℝ) 1) := by
    have hcongr : Upsilon_star_v16 = fun d ↦ Upsilon_v16 d - 4 * Real.log 2 * Psi_v16 d :=
      funext hUps_rel
    rw [hcongr]
    exact hUps_cont.sub (continuousOn_const.mul hPsi_cont)
  obtain ⟨M_u, hMu⟩ := bddAbove_def.mp
    (isCompact_Icc.bddAbove_image (continuous_abs.comp_continuousOn hUps_cont_Icc))
  have hPsi_le1 : ∀ d ∈ Set.Ico (0 : ℝ) 1, |Psi_v16 d| ≤ 1 := by
    intro d hd
    by_cases hdx : d ≤ criticalPhaseX0
    · have hle0 : Psi_v16 d ≤ Psi_v16 0 :=
        hAnti_Psi.antitoneOn ⟨le_rfl, (lt_trans (by norm_num) criticalPhaseX0_bounds_and_sign.1.1).le⟩
          ⟨hd.1, hdx⟩ hd.1
      have hge0 : 0 ≤ Psi_v16 d := by
        have hx0_lt1 : criticalPhaseX0 < 1 := lt_trans criticalPhaseX0_bounds_and_sign.1.2 (by norm_num)
        have h := hAnti_Psi.antitoneOn ⟨hd.1, hdx⟩
          ⟨(lt_trans (by norm_num) criticalPhaseX0_bounds_and_sign.1.1).le, le_rfl⟩ hdx
        rw [hPsi_zero_ge criticalPhaseX0 ⟨le_rfl, hx0_lt1⟩] at h; exact h
      rw [abs_of_nonneg hge0]; linarith only [hle0, hPsi0_hi]
    · rw [hPsi_zero_ge d ⟨(not_le.mp hdx).le, hd.2⟩, abs_zero]; norm_num
  set B_ups : ℝ := max 1 M_u + 4
  refine ⟨hk_bds.1, hk_bds.2, hUps_rel, hUps_cont, hUps_star_cont, B_ups, by positivity, ?_⟩
  intro d hd
  have hU_le : |Upsilon_v16 d| ≤ M_u :=
    hMu (|Upsilon_v16 d|) ⟨d, Set.Ico_subset_Icc_self hd, rfl⟩
  have h1 : |Upsilon_v16 d| ≤ B_ups := by
    dsimp [B_ups]; linarith only [hU_le, le_max_right 1 M_u]
  have h2 : |Upsilon_star_v16 d| ≤ B_ups := by
    rw [hUps_rel d]
    have htri := abs_sub (Upsilon_v16 d) (4 * Real.log 2 * Psi_v16 d)
    have hmul : |4 * Real.log 2 * Psi_v16 d| ≤ 4 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.log 2)]
      have hm := mul_le_mul_of_nonneg_left (hPsi_le1 d hd) (by positivity : 0 ≤ 4 * Real.log 2)
      linarith only [hm, hqhi]
    dsimp [B_ups]; linarith only [htri, hU_le, hmul, le_max_right 1 M_u]
  exact ⟨h1, h2⟩

private theorem dualValue_Sge1_lipschitz_on_band_v16 :
    ∃ M_lip : ℝ, 0 < M_lip ∧
      ∀ {T₁ T₂ : ℝ}, T₁ ∈ Set.Icc (9 / 4 : ℝ) (9 / 2) → T₂ ∈ Set.Icc (9 / 4 : ℝ) (9 / 2) →
        |dualValue Sge1 T₁ - dualValue Sge1 T₂| ≤ M_lip * |T₁ - T₂| := by
  have hsub_gt1 : ∀ x ∈ Set.Icc (9 / 4 : ℝ) (9 / 2), 1 < x := fun _ hx ↦ by linarith only [hx.1]
  have hc_tilt : ContinuousOn (fun x : ℝ ↦ |-sge1Tilt x|) (Set.Icc (9 / 4 : ℝ) (9 / 2)) :=
    continuous_abs.comp_continuousOn ((continuousOn_sge1Tilt_v16.mono hsub_gt1).neg)
  obtain ⟨M₀, hM₀⟩ := bddAbove_def.mp (isCompact_Icc.bddAbove_image hc_tilt)
  set M_lip : ℝ := max 1 M₀
  refine ⟨M_lip, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro T₁ T₂ hT₁ hT₂
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (9 / 4 : ℝ) (9 / 2))
    (f := dualValue Sge1) (C := M_lip)
    (fun x hx ↦ (hasDerivAt_dualValue_Sge1_v16 (hsub_gt1 x hx)).differentiableAt)
    (fun x hx ↦ by
      rw [(hasDerivAt_dualValue_Sge1_v16 (hsub_gt1 x hx)).deriv, Real.norm_eq_abs]
      exact (hM₀ _ ⟨x, hx, rfl⟩).trans (le_max_right 1 M₀))
    (convex_Icc _ _) hT₂ hT₁
  simpa only [Real.norm_eq_abs] using hmv

private theorem abs_log_one_add_le_two_abs_v16 {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x)| ≤ 2 * |x| := by
  have hnx : |-x| ≤ 1 / 2 := by rwa [abs_neg]
  have h := abs_neg_log_one_sub_sub_le hnx
  rw [sub_neg_eq_add, sub_neg_eq_add, neg_sq] at h
  have htri : |Real.log (1 + x)| ≤ |-Real.log (1 + x) + x| + |x| := by
    have h1 := abs_sub (-Real.log (1 + x) + x) x
    rwa [add_sub_cancel_right, abs_neg] at h1
  have hsq : 2 * x ^ 2 ≤ |x| := by
    have hle := mul_le_mul_of_nonneg_left hx (abs_nonneg x)
    rw [← sq, sq_abs] at hle; linarith only [hle]
  linarith only [htri, h, hsq]

private theorem phaseRootScalarTerm_asymptotic_expansion_v16 :
    ∃ K_sc : ℝ, 0 < K_sc ∧ ∀ᶠ n : ℕ in atTop,
      |phaseRootScalarTerm n -
          ((2 / Real.log 2 - 1 / 2) * logLogOrder n + kappa_st_v16 +
            (Real.log 2 / 2) * (phaseTarget (phaseDelta n)) ^ 2)| ≤
        K_sc * (logLogOrder n) ^ 2 / logOrder n := by
  have hq_def : q = Real.log 2 := rfl
  have hq_pos : 0 < q := q_pos
  obtain ⟨C_exp, hC_exp_pos, h_exp⟩ := phaseExpansionResidual_isBigO.exists_pos
  obtain ⟨C_st, hC_st_pos, h_st⟩ := phaseStirlingResidual_isBigO_inv_logOrder.exists_pos
  rw [Asymptotics.IsBigOWith] at h_exp h_st
  set K_sc : ℝ := C_exp + C_st + 40
  refine ⟨K_sc, by positivity, ?_⟩
  have hL_big : ∀ᶠ n : ℕ in atTop, 20 ≤ logOrder n :=
    tendsto_logOrder_atTop.eventually_ge_atTop 20
  have hell_big : ∀ᶠ n : ℕ in atTop, 4 ≤ logLogOrder n :=
    tendsto_logLogOrder_atTop.eventually_ge_atTop 4
  have hll_o : ∀ᶠ n : ℕ in atTop, ‖logLogOrder n‖ ≤ (1 / 16 : ℝ) * ‖logOrder n‖ :=
    logLogOrder_isLittleO_logOrder.bound (by norm_num)
  filter_upwards [eventually_phaseRoot_domain_pos_and_target_corridor,
    eventually_logOrder_le_phaseNat_and_phaseNat_le_four_logOrder,
    eventually_five_lt_phaseNat, hL_big, hell_big, hll_o, h_exp, h_st] with
    n ⟨hn_dom, hs0_pos, _⟩ hph ha5 hL20 hell4 hll_le hexp_n hst_n
  have hL_pos : 0 < logOrder n := lt_of_lt_of_le (by norm_num) hL20
  have hell_pos : 0 < logLogOrder n := lt_of_lt_of_le (by norm_num) hell4
  have ha_pos : 0 < phaseNat n := lt_trans (by norm_num) ha5
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hn_dom.1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hell_pos, abs_of_pos hL_pos] at hll_le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos (sq_pos_of_pos hell_pos) hL_pos)] at hexp_n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos)] at hst_n
  have hcore := phaseRootScalarTerm_eq_core hn_dom hs0_pos ha_pos
  have hrem_st : |stirlingLogRemainder (phaseNat n)| ≤ 1 / logOrder n := by
    rw [abs_of_nonneg (stirlingLogRemainder_nonneg ha_pos)]
    have h1 := stirlingLogRemainder_le ha_pos
    have h2 : (1 : ℝ) / (12 * (phaseNat n : ℝ)) ≤ 1 / logOrder n :=
      one_div_le_one_div_of_le hL_pos (by linarith only [hph.1, hL_pos])
    exact h1.trans h2
  -- Exact algebraic core decomposition:
  have hlog_center : Real.log (phaseRootCenter n) = logOrder n - Real.log (phaseRootS0 n) := by
    unfold phaseRootCenter logOrder
    exact Real.log_div hn_pos.ne' hs0_pos.ne'
  have hcore_split : phaseRootAlgebraicCore n =
      (phaseRootAlgebraicNoLog n - logOrder n) + Real.log (phaseRootS0 n) := by
    unfold phaseRootAlgebraicCore phaseRootAlgebraicNoLog
    rw [hlog_center]; ring
  have hNoLog_exact :
      phaseRootAlgebraicNoLog n - logOrder n =
        (1 + 2 / q - phaseDelta n) * Real.log (phaseNat n : ℝ) +
        (phaseDelta n - 5 / 2) * logLogOrder n +
        phaseK (phaseDelta n) +
        (1 + 2 / q - phaseDelta n) * (2 * phaseC + q / 2 - q * phaseDelta n) -
        (2 * phaseC / q + phaseB n) - phaseDelta n + 2 + 2 / q := by
    have hpre : phaseRootAlgebraicNoLog n - logOrder n =
        (1 + 2 / q - phaseDelta n) * Real.log (phaseNat n : ℝ) +
        phaseK (phaseDelta n) + (2 / q - 1 / 2) * logLogOrder n +
        (1 + 2 / q - phaseDelta n) * (q * (phaseNat n : ℝ) - q / 2 - logOrder n) +
        phaseDelta n * (logOrder n - logLogOrder n) -
        ((phaseNat n : ℝ) + phaseDelta n - 1 - 2 / q) + 1 - logOrder n := by
      unfold phaseRootAlgebraicNoLog
      rw [show phaseRootDeficitTarget n = 1 + 2 / q - phaseDelta n from phaseRoot_target_identity hn_dom]
      rw [show phaseRootS0 n = (phaseNat n : ℝ) + phaseDelta n - 1 - 2 / q by
        unfold phaseRootS0; rw [alphaZero_eq_phaseNat_add_delta hn_dom]]
      unfold phaseExpansionMain profileDeficitAffineB; ring
    rw [hpre]
    have hp : (phaseNat n : ℝ) * q =
        2 * logOrder n - 2 * logLogOrder n + 2 * phaseC + q * phaseB n := by
      rw [phaseNat_cast_eq_two_phaseS_div_q_add_phaseB hn_dom]
      unfold phaseS; field_simp [q_ne_zero]
    rw [show phaseB n = 1 - phaseDelta n from rfl] at hp ⊢
    field_simp [q_ne_zero] at hp ⊢
    linear_combination (2 * q - 2 * q * phaseDelta n + 2) * hp
  -- Expand `Real.log (phaseNat n)` and `Real.log (phaseRootS0 n)`:
  have hlog_base : Real.log (2 * logOrder n / q) = q + logLogOrder n - Real.log q := by
    rw [Real.log_div (mul_pos two_pos hL_pos).ne' hq_pos.ne',
      Real.log_mul two_pos.ne' hL_pos.ne']
    rfl
  have hq_bds : (1 / 2 : ℝ) < q ∧ q < 1 :=
    ⟨lt_trans (by norm_num) Real.log_two_gt_d9, lt_trans Real.log_two_lt_d9 (by norm_num)⟩
  have hlogq_abs : |Real.log q| ≤ 1 := by
    rw [abs_le]
    have hlo : -1 ≤ Real.log q := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq_pos)
      rw [Real.log_inv] at h
      have hinv : q⁻¹ - 1 ≤ 1 := by rw [inv_eq_one_div, div_sub_one hq_pos.ne', div_le_one hq_pos]; linarith only [hq_bds.1]
      linarith only [h, hinv]
    exact ⟨hlo, (Real.log_neg hq_pos hq_bds.2).le.trans (by norm_num)⟩
  have hshift_abs : |phaseRelativeShift n| ≤ 2 * logLogOrder n / logOrder n := by
    unfold phaseRelativeShift phaseShiftNumerator phaseC
    rw [abs_div, abs_of_pos hL_pos]
    refine div_le_div_of_nonneg_right ?_ hL_pos.le
    obtain ⟨hlq1, hlq2⟩ := abs_le.mp hlogq_abs
    have hb0 := phaseB_pos n; have hb1 := phaseB_le_one n
    rw [abs_le]
    exact ⟨by nlinarith only [hell4, hlq1, hlq2, hq_bds.1, hq_bds.2, hb0, hb1],
      by nlinarith only [hell4, hlq1, hlq2, hq_bds.1, hq_bds.2, hb0, hb1]⟩
  have hshift_half : |phaseRelativeShift n| ≤ 1 / 2 := by
    have h1 : 2 * logLogOrder n / logOrder n ≤ 1 / 2 := by
      rw [div_le_iff₀ hL_pos]; linarith only [hll_le, hL_pos]
    exact hshift_abs.trans h1
  have hlog_alpha :
      Real.log (phaseNat n : ℝ) =
        (q + logLogOrder n - Real.log q) + Real.log (1 + phaseRelativeShift n) := by
    rw [phaseNat_cast_eq_base_mul_one_add_shift hn_dom hL_pos,
      Real.log_mul (div_pos (mul_pos two_pos hL_pos) hq_pos).ne'
        (by linarith only [(abs_le.mp hshift_half).1] : 0 < 1 + phaseRelativeShift n).ne',
      hlog_base]
  set u0 : ℝ := (-logLogOrder n + Real.log q - q) / logOrder n
  have hs0_fact : phaseRootS0 n = (2 * logOrder n / q) * (1 + u0) := by
    unfold phaseRootS0
    rw [alphaZero_eq_two_phaseS_div_q_add_one hn_dom.1]
    dsimp [u0]; unfold phaseS phaseC
    field_simp [q_ne_zero, hL_pos.ne']; ring
  have hu0_abs : |u0| ≤ 2 * logLogOrder n / logOrder n := by
    dsimp [u0]; rw [abs_div, abs_of_pos hL_pos]
    refine div_le_div_of_nonneg_right ?_ hL_pos.le
    obtain ⟨hlq1, hlq2⟩ := abs_le.mp hlogq_abs
    rw [abs_le]
    exact ⟨by linarith only [hell4, hlq1, hlq2, hq_bds.1, hq_bds.2],
      by linarith only [hell4, hlq1, hlq2, hq_bds.1, hq_bds.2]⟩
  have hu0_half : |u0| ≤ 1 / 2 :=
    hu0_abs.trans (by rw [div_le_iff₀ hL_pos]; linarith only [hll_le, hL_pos])
  have hlog_s0 :
      Real.log (phaseRootS0 n) = (q + logLogOrder n - Real.log q) + Real.log (1 + u0) := by
    rw [hs0_fact, Real.log_mul (div_pos (mul_pos two_pos hL_pos) hq_pos).ne'
      (by linarith only [(abs_le.mp hu0_half).1] : 0 < 1 + u0).ne', hlog_base]
  -- Exact polynomial cancellation for the `L`-free main terms:
  have hcore_id :
      phaseRootAlgebraicCore n -
          ((2 / Real.log 2 - 1 / 2) * logLogOrder n + kappa_st_v16 +
            (Real.log 2 / 2) * (phaseTarget (phaseDelta n)) ^ 2) =
        (1 + 2 / q - phaseDelta n) * Real.log (1 + phaseRelativeShift n) +
          Real.log (1 + u0) := by
    rw [hcore_split, hNoLog_exact, hlog_alpha, hlog_s0]
    unfold kappa_st_v16 phaseK phaseC phaseB phaseTarget
    rw [Real.log_mul two_pos.ne' Real.pi_ne_zero,
      Real.log_mul Real.pi_ne_zero (Real.log_pos one_lt_two).ne', ← hq_def]
    field_simp [hq_pos.ne']; ring
  have hr1_le : |(1 + 2 / q - phaseDelta n) * Real.log (1 + phaseRelativeShift n)| ≤
      20 * logLogOrder n / logOrder n := by
    rw [abs_mul]
    have hT_abs : |1 + 2 / q - phaseDelta n| ≤ 5 := by
      have hd0 := phaseDelta_nonneg n; have hd1 := phaseDelta_lt_one n
      have h2q : 2 / q < 4 := by rw [div_lt_iff₀ hq_pos]; linarith only [hq_bds.1]
      have h2q0 : 1 < 2 / q := by rw [lt_div_iff₀ hq_pos]; linarith only [hq_bds.2]
      rw [abs_of_pos (by linarith only [hd1, h2q0])]; linarith only [hd0, h2q]
    have hl_le := (abs_log_one_add_le_two_abs_v16 hshift_half).trans
      (mul_le_mul_of_nonneg_left hshift_abs zero_le_two)
    calc |1 + 2 / q - phaseDelta n| * |Real.log (1 + phaseRelativeShift n)|
        ≤ 5 * (2 * (2 * logLogOrder n / logOrder n)) :=
          mul_le_mul hT_abs hl_le (abs_nonneg _) (by norm_num)
      _ = 20 * logLogOrder n / logOrder n := by ring
  have hr2_le : |Real.log (1 + u0)| ≤ 4 * logLogOrder n / logOrder n := by
    have hl := (abs_log_one_add_le_two_abs_v16 hu0_half).trans
      (mul_le_mul_of_nonneg_left hu0_abs zero_le_two)
    linarith only [hl, show 2 * (2 * logLogOrder n / logOrder n) = 4 * logLogOrder n / logOrder n by ring]
  have hcore_err :
      |phaseRootAlgebraicCore n -
          ((2 / Real.log 2 - 1 / 2) * logLogOrder n + kappa_st_v16 +
            (Real.log 2 / 2) * (phaseTarget (phaseDelta n)) ^ 2)| ≤
        24 * (logLogOrder n) ^ 2 / logOrder n := by
    rw [hcore_id]
    have hsum := (abs_add_le _ _).trans (add_le_add hr1_le hr2_le)
    have hsq_ge : logLogOrder n ≤ (logLogOrder n) ^ 2 := by nlinarith only [hell4]
    have h24 : 20 * logLogOrder n / logOrder n + 4 * logLogOrder n / logOrder n ≤
        24 * (logLogOrder n) ^ 2 / logOrder n := by
      rw [show 20 * logLogOrder n / logOrder n + 4 * logLogOrder n / logOrder n =
        24 * logLogOrder n / logOrder n by ring]
      exact div_le_div_of_nonneg_right (by linarith only [hsq_ge]) hL_pos.le
    exact hsum.trans h24
  have hinv_le : (logOrder n)⁻¹ ≤ (logLogOrder n) ^ 2 / logOrder n := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by nlinarith only [hell4]) hL_pos.le
  have hsplit_tot :
      phaseRootScalarTerm n -
          ((2 / Real.log 2 - 1 / 2) * logLogOrder n + kappa_st_v16 +
            (Real.log 2 / 2) * (phaseTarget (phaseDelta n)) ^ 2) =
        (phaseRootAlgebraicCore n -
          ((2 / Real.log 2 - 1 / 2) * logLogOrder n + kappa_st_v16 +
            (Real.log 2 / 2) * (phaseTarget (phaseDelta n)) ^ 2)) +
          phaseExpansionResidual n - phaseStirlingResidual n - stirlingLogRemainder (phaseNat n) := by
    rw [hcore]; ring
  rw [hsplit_tot]
  have ht1 := abs_sub
    ((phaseRootAlgebraicCore n -
      ((2 / Real.log 2 - 1 / 2) * logLogOrder n + kappa_st_v16 +
        (Real.log 2 / 2) * (phaseTarget (phaseDelta n)) ^ 2)) +
      phaseExpansionResidual n - phaseStirlingResidual n)
    (stirlingLogRemainder (phaseNat n))
  have ht2 := abs_sub
    ((phaseRootAlgebraicCore n -
      ((2 / Real.log 2 - 1 / 2) * logLogOrder n + kappa_st_v16 +
        (Real.log 2 / 2) * (phaseTarget (phaseDelta n)) ^ 2)) +
      phaseExpansionResidual n)
    (phaseStirlingResidual n)
  have ht3 := abs_add_le
    (phaseRootAlgebraicCore n -
      ((2 / Real.log 2 - 1 / 2) * logLogOrder n + kappa_st_v16 +
        (Real.log 2 / 2) * (phaseTarget (phaseDelta n)) ^ 2))
    (phaseExpansionResidual n)
  have hst_sq : |phaseStirlingResidual n| ≤ C_st * ((logLogOrder n) ^ 2 / logOrder n) :=
    hst_n.trans (mul_le_mul_of_nonneg_left hinv_le hC_st_pos.le)
  have hrem_sq : |stirlingLogRemainder (phaseNat n)| ≤ (logLogOrder n) ^ 2 / logOrder n := by
    rw [← inv_eq_one_div] at hrem_st; exact hrem_st.trans hinv_le
  dsimp [K_sc]
  have hcomb : (C_exp + C_st + 40) * (logLogOrder n) ^ 2 / logOrder n =
      24 * (logLogOrder n) ^ 2 / logOrder n + C_exp * ((logLogOrder n) ^ 2 / logOrder n) +
        C_st * ((logLogOrder n) ^ 2 / logOrder n) + 16 * ((logLogOrder n) ^ 2 / logOrder n) := by ring
  have hnn : 0 ≤ (logLogOrder n) ^ 2 / logOrder n := div_nonneg (sq_nonneg _) hL_pos.le
  linarith only [ht1, ht2, ht3, hcore_err, hexp_n, hst_sq, hrem_sq, hcomb, hnn]

private theorem corridorRoot_fourthOrder_expansion_v16 :
    ∀ {C : ℝ}, 0 < C →
      ∃ K_root : ℝ, 0 < K_root ∧ ∀ᶠ n : ℕ in atTop,
        ∀ tau ∈ Set.Icc (0 : ℝ) (Real.log 2),
          ∀ r ∈ Set.Ioo
              (phaseRootCenter n - C * logLogOrder n * phaseRootGapRadius n)
              (phaseRootCenter n + C * logLogOrder n * phaseRootGapRadius n),
            obj_Sge1_v16 n tau r = 0 →
              |r - ((n : ℝ) / phaseRootS0 n -
                  (Real.log 2) ^ 2 / 4 *
                    ((2 / Real.log 2 - 1 / 2) * Real.log (Real.log (n : ℝ)) +
                      Upsilon_v16 (phaseDelta n) + tau) *
                    ((n : ℝ) / (Real.log (n : ℝ)) ^ 3))| ≤
                K_root * (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 /
                  (Real.log (n : ℝ)) ^ 4 := by
  intro C hC_pos
  have hq_def : q = Real.log 2 := rfl
  have hq_pos : 0 < q := q_pos
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v16
  obtain ⟨K_sc, hK_sc_pos, h_sc_ev⟩ := phaseRootScalarTerm_asymptotic_expansion_v16
  obtain ⟨C_dual, Alpha₀, hC_dual_pos, _, h_dual_all⟩ := abs_infiniteFiniteEntropy_sub_dualValue_le
  obtain ⟨M_lip, hM_lip_pos, h_lip⟩ := dualValue_Sge1_lipschitz_on_band_v16
  set K_s : ℝ := K_sc + C_dual + 6 * M_lip * C + 36 * C + 12 * C
  set K_root : ℝ := 46 * C + K_s
  refine ⟨K_root, by positivity, ?_⟩
  have hL_big : ∀ᶠ n : ℕ in atTop, max 20 ((Alpha₀ : ℝ) + 1) ≤ logOrder n :=
    tendsto_logOrder_atTop.eventually_ge_atTop _
  have hell_big : ∀ᶠ n : ℕ in atTop, 4 ≤ logLogOrder n :=
    tendsto_logLogOrder_atTop.eventually_ge_atTop 4
  have hll_small : ∀ᶠ n : ℕ in atTop,
      ‖logLogOrder n‖ ≤ min (1 / 16 : ℝ) (1 / (32 * (C + 1))) * ‖logOrder n‖ :=
    logLogOrder_isLittleO_logOrder.bound (lt_min (by norm_num) (by positivity))
  filter_upwards [eventually_phaseRoot_domain_pos_and_target_corridor,
    eventually_logOrder_le_phaseNat_and_phaseNat_le_four_logOrder,
    eventually_five_lt_phaseNat, hL_big, hell_big, hll_small, h_sc_ev] with
    n ⟨hn_dom, hs0_pos, _⟩ hph _ hL_max hell4 hll_bd hsc_n tau htau r hr_in hobj_zero
  set L : ℝ := logOrder n
  set ell : ℝ := logLogOrder n
  set s0 : ℝ := phaseRootS0 n
  set c : ℝ := phaseRootCenter n
  have hL20 : 20 ≤ L := le_trans (le_max_left _ _) hL_max
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL20
  have hell_pos : 0 < ell := lt_of_lt_of_le (by norm_num) hell4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hn_dom.1)
  have hc_pos : 0 < c := div_pos hn_pos hs0_pos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hell_pos, abs_of_pos hL_pos] at hll_bd
  have hll_16 : ell ≤ (1 / 16 : ℝ) * L :=
    hll_bd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hL_pos.le)
  have hll_C : (C + 1) * ell ≤ (1 / 32 : ℝ) * L := by
    have h1 := hll_bd.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hL_pos.le)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C + 1)
    have hc_eq : (C + 1) * (1 / (32 * (C + 1)) * L) = (1 / 32 : ℝ) * L := by
      field_simp [(by positivity : C + 1 ≠ 0)]
    linarith only [h2, hc_eq]
  have hAlpha_le : Alpha₀ ≤ phaseNat n := by
    have h1 : (Alpha₀ : ℝ) ≤ (phaseNat n : ℝ) :=
      (by linarith only [le_trans (le_max_right _ _) hL_max] : (Alpha₀ : ℝ) ≤ L).trans hph.1
    exact_mod_cast h1
  -- Bounds on `s0`: `L ≤ s0 ≤ 4 * L` and `|q * s0 - 2 * L| ≤ 4 * ell`
  have hqs0_eq : q * s0 - 2 * L = 2 * (-ell + Real.log q - q) := by
    dsimp [s0, L, ell]; unfold phaseRootS0
    rw [alphaZero_eq_two_phaseS_div_q_add_one hn_dom.1]
    unfold phaseS phaseC; field_simp [q_ne_zero]; ring
  have hq_bds : (3 / 5 : ℝ) < q ∧ q < 1 :=
    ⟨lt_trans (by norm_num) Real.log_two_gt_d9, lt_trans Real.log_two_lt_d9 (by norm_num)⟩
  have hlogq_bds : -1 ≤ Real.log q ∧ Real.log q ≤ 0 := by
    have hlo : -1 ≤ Real.log q := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq_pos)
      rw [Real.log_inv] at h
      have hinv : q⁻¹ - 1 ≤ 1 := by rw [inv_eq_one_div, div_sub_one hq_pos.ne', div_le_one hq_pos]; linarith only [hq_bds.1]
      linarith only [h, hinv]
    exact ⟨hlo, (Real.log_neg hq_pos hq_bds.2).le⟩
  have hqs0_diff : |q * s0 - 2 * L| ≤ 4 * ell := by
    rw [hqs0_eq, abs_le]
    exact ⟨by linarith only [hell4, hlogq_bds.1, hlogq_bds.2, hq_bds.1, hq_bds.2],
      by linarith only [hell4, hlogq_bds.1, hlogq_bds.2, hq_bds.1, hq_bds.2]⟩
  have hs0_bds : L ≤ s0 ∧ s0 ≤ 4 * L := by
    obtain ⟨h1, h2⟩ := abs_le.mp hqs0_diff
    have hq_s0_lo : (7 / 4 : ℝ) * L ≤ q * s0 := by linarith only [h1, hll_16]
    have hq_s0_hi : q * s0 ≤ (9 / 4 : ℝ) * L := by linarith only [h2, hll_16]
    constructor
    · have hm : q * L ≤ q * s0 := by nlinarith only [hq_s0_lo, hq_bds.2, hL_pos]
      exact le_of_mul_le_mul_left hm hq_pos
    · have hm : q * s0 ≤ q * (4 * L) := by nlinarith only [hq_s0_hi, hq_bds.1, hL_pos]
      exact le_of_mul_le_mul_left hm hq_pos
  -- Corridor bounds on `r` and `s := n / r`:
  have hrad_le : C * ell * phaseRootGapRadius n ≤ (C * ell / L ^ 2) * c := by
    unfold phaseRootGapRadius
    have hsq : L ^ 2 ≤ (phaseNat n : ℝ) ^ 2 := pow_le_pow_left₀ hL_pos.le hph.1 2
    calc C * ell * (c / (phaseNat n : ℝ) ^ 2)
        = (C * ell * c) / (phaseNat n : ℝ) ^ 2 := by ring
      _ ≤ (C * ell * c) / L ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hL_pos) hsq
      _ = (C * ell / L ^ 2) * c := by ring
  have hCell_L2 : C * ell / L ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]
    have h1 : C * ell ≤ (1 / 32 : ℝ) * L := by linarith only [hll_C, hell_pos]
    nlinarith only [h1, hL20]
  have hr_abs_c : |r - c| ≤ (C * ell / L ^ 2) * c :=
    (abs_le.mpr ⟨by linarith only [hr_in.1], by linarith only [hr_in.2]⟩).trans hrad_le
  have hr_lo : (3 / 4 : ℝ) * c ≤ r := by linarith only [(abs_le.mp hr_abs_c).1, mul_le_mul_of_nonneg_right hCell_L2 hc_pos.le]
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_lo
  set s : ℝ := (n : ℝ) / r
  have hs_pos : 0 < s := div_pos hn_pos hr_pos
  have hs_sub_s0_id : s - s0 = (c - r) * s0 / r := by
    dsimp [s, c]; rw [show phaseRootCenter n = (n : ℝ) / s0 from rfl]
    field_simp [hr_pos.ne', hs0_pos.ne']
  have hs_sub_s0_le : |s - s0| ≤ 6 * C * ell / L := by
    rw [hs_sub_s0_id, abs_div, abs_mul, abs_sub_comm, abs_of_pos hs0_pos, abs_of_pos hr_pos]
    have hnum : |r - c| * s0 ≤ (C * ell / L ^ 2) * c * (4 * L) :=
      mul_le_mul hr_abs_c hs0_bds.2 hs0_pos.le (by positivity)
    have hquot : |r - c| * s0 / r ≤ ((C * ell / L ^ 2) * c * (4 * L)) / ((3 / 4 : ℝ) * c) :=
      (div_le_div_of_nonneg_right hnum hr_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hr_lo)
    have hsimp : ((C * ell / L ^ 2) * c * (4 * L)) / ((3 / 4 : ℝ) * c) =
        (16 / 3 : ℝ) * C * ell / L := by
      field_simp [hc_pos.ne', hL_pos.ne']; ring
    rw [hsimp] at hquot
    have h56 : (16 / 3 : ℝ) * C * ell / L ≤ 6 * C * ell / L :=
      div_le_div_of_nonneg_right (by linarith only [mul_pos hC_pos hell_pos]) hL_pos.le
    exact hquot.trans h56
  have hs_sub_3_16 : |s - s0| ≤ 3 / 16 := by
    have h1 : 6 * C * ell ≤ (3 / 16 : ℝ) * L := by linarith only [hll_C, hell_pos]
    have h2 : |s - s0| * L ≤ 6 * C * ell := by
      have hm := mul_le_mul_of_nonneg_right hs_sub_s0_le hL_pos.le
      rwa [div_mul_cancel₀ _ hL_pos.ne'] at hm
    exact le_of_mul_le_mul_right (h2.trans h1) hL_pos
  -- Both `T_d` and `T_r := fourSizeTarget n (phaseNat n) r` lie in `[9 / 4, 9 / 2]`:
  set T_d : ℝ := phaseTarget (phaseDelta n)
  set T_r : ℝ := fourSizeTarget n (phaseNat n) r
  have hTr_eq : T_r = T_d + (s0 - s) := by
    dsimp [T_r, T_d, s, s0]; unfold fourSizeTarget phaseTarget
    have hid := phaseRoot_target_identity hn_dom
    unfold phaseRootCenter at hid
    rw [div_div_cancel₀ hn_pos.ne'] at hid
    rw [← hq_def]; linarith only [hid]
  have hTd_in : T_d ∈ Set.Icc (9 / 4 : ℝ) (9 / 2) := by
    dsimp [T_d]; unfold phaseTarget
    have hd0 := phaseDelta_nonneg n; have hd1 := phaseDelta_lt_one n
    exact ⟨by linarith only [h2lo, hd1], by linarith only [h2hi, hd0]⟩
  have hTr_in : T_r ∈ Set.Icc (9 / 4 : ℝ) (9 / 2) := by
    rw [hTr_eq]; unfold T_d phaseTarget
    have hd0 := phaseDelta_nonneg n; have hd1 := phaseDelta_lt_one n
    obtain ⟨hs1, hs2⟩ := abs_le.mp hs_sub_3_16
    exact ⟨by linarith only [h2lo, hd1, hs2], by linarith only [h2hi, hd0, hs1]⟩
  -- Exact root equation `0 = obj_Sge1_v16 n tau r / r`:
  let F_fin : ℝ → ℝ := fun T ↦ ⨅ l : ℝ,
    (Real.log (∑ i ∈ Finset.Ico 1 (phaseNat n),
        Real.exp (l * (i : ℝ) +
          (Real.log ((phaseNat n).descFactorial i : ℝ) -
            (i : ℝ) * Real.log (phaseNat n : ℝ) -
            Real.log 2 / 2 * (i : ℝ) ^ 2))) - l * T)
  have hroot_div :
      phaseRootScalarTerm n - (s - s0) * (profileDeficitAffineB (phaseNat n) + 1 - L) +
        (Real.log s - Real.log s0) + F_fin T_r + tau = 0 := by
    have h0 : obj_Sge1_v16 n tau r / r = 0 := by rw [hobj_zero, zero_div]
    rw [← h0]; unfold obj_Sge1_v16 phaseRootScalarTerm
    have hlog_r : Real.log r = Real.log (n : ℝ) - Real.log s := by
      have hr_eq : r = (n : ℝ) / s := by dsimp [s]; field_simp [hr_pos.ne', hn_pos.ne']
      rw [hr_eq, Real.log_div hn_pos.ne' hs_pos.ne']
    have hlog_c : Real.log (phaseRootCenter n) = Real.log (n : ℝ) - Real.log s0 := by
      unfold phaseRootCenter; exact Real.log_div hn_pos.ne' hs0_pos.ne'
    have hc_div : ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ)) / phaseRootCenter n =
        s0 * (Real.log (n : ℝ) - 1) := by
      unfold phaseRootCenter; dsimp [s0]; field_simp [hn_pos.ne', hs0_pos.ne']
    have hr_div : ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ)) / r = s * (Real.log (n : ℝ) - 1) := by
      dsimp [s]; field_simp [hr_pos.ne']
    have hdt : phaseRootDeficitTarget n = (phaseNat n : ℝ) - s0 := by
      unfold phaseRootDeficitTarget phaseRootCenter; dsimp [s0]
      rw [div_div_cancel₀ hn_pos.ne']
    have hft : T_r = (phaseNat n : ℝ) - s := rfl
    change _ = (((n : ℝ) * Real.log (n : ℝ) - (n : ℝ)) + r - r * Real.log r +
        r * (profileDeficitAffineA (phaseNat n) +
          profileDeficitAffineB (phaseNat n) * T_r + F_fin T_r + tau)) / r
    have hsplit_r :
        (((n : ℝ) * Real.log (n : ℝ) - (n : ℝ)) + r - r * Real.log r +
          r * (profileDeficitAffineA (phaseNat n) +
            profileDeficitAffineB (phaseNat n) * T_r + F_fin T_r + tau)) / r =
        ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ)) / r + 1 - Real.log r +
          (profileDeficitAffineA (phaseNat n) +
            profileDeficitAffineB (phaseNat n) * T_r + F_fin T_r + tau) := by
      field_simp [hr_pos.ne']
    rw [hsplit_r, hr_div, hc_div, hlog_r, hlog_c, hdt]
    dsimp [L]; unfold logOrder
    rw [hft]; ring
  -- Bound `D_aff := (profileDeficitAffineB (phaseNat n) + 1 - L) - L` by `3 * ell`:
  set D_aff : ℝ := (profileDeficitAffineB (phaseNat n) + 1 - L) - L
  have hD_aff_le : |D_aff| ≤ 3 * ell := by
    have hp : q * (phaseNat n : ℝ) = 2 * L - 2 * ell + 2 * phaseC + q * phaseB n := by
      have h := phaseNat_cast_eq_two_phaseS_div_q_add_phaseB hn_dom
      dsimp [L, ell]; unfold phaseS at h
      field_simp [q_ne_zero] at h; linarith only [h]
    have hlog_a_bds : 0 ≤ Real.log (phaseNat n : ℝ) ∧ Real.log (phaseNat n : ℝ) ≤ ell + 2 := by
      have ha_ge1 : (1 : ℝ) ≤ (phaseNat n : ℝ) := by linarith only [hL20, hph.1]
      have hle4 : Real.log (phaseNat n : ℝ) ≤ Real.log (4 * L) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one ha_ge1) hph.2
      rw [Real.log_mul (by norm_num) hL_pos.ne'] at hle4
      have hl4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [hq_bds.2, hq_def]
      exact ⟨Real.log_nonneg ha_ge1, by dsimp [ell, logLogOrder, L]; linarith only [hle4, hl4]⟩
    have hD_eq : D_aff = -2 * ell + 2 * phaseC + q * phaseB n - q / 2 + Real.log (phaseNat n : ℝ) + 1 := by
      dsimp [D_aff]; unfold profileDeficitAffineB; linarith only [hp]
    rw [hD_eq]; unfold phaseC
    have hb0 := phaseB_pos n; have hb1 := phaseB_le_one n
    rw [abs_le]
    exact ⟨by nlinarith only [hell4, hlogq_bds.1, hlogq_bds.2, hq_bds.1, hq_bds.2, hb0, hb1, hlog_a_bds.1, hlog_a_bds.2],
      by nlinarith only [hell4, hlogq_bds.1, hlogq_bds.2, hq_bds.1, hq_bds.2, hb0, hb1, hlog_a_bds.1, hlog_a_bds.2]⟩
  -- Bound `|Real.log s - Real.log s0| ≤ 12 * C * ell ^ 2 / L`:
  have hlog_s_diff : |Real.log s - Real.log s0| ≤ 12 * C * ell ^ 2 / L := by
    have hratio_eq : s = s0 * (1 + (s - s0) / s0) := by field_simp [hs0_pos.ne']; ring
    have hrel_half : |(s - s0) / s0| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hs0_pos, div_le_iff₀ hs0_pos]
      linarith only [hs_sub_3_16, hs0_bds.1, hL20]
    have hlog_eq : Real.log s - Real.log s0 = Real.log (1 + (s - s0) / s0) := by
      conv_lhs => rw [hratio_eq]
      rw [Real.log_mul hs0_pos.ne' (by linarith only [(abs_le.mp hrel_half).1] : 0 < 1 + (s - s0) / s0).ne']
      ring
    rw [hlog_eq]
    have h1 := abs_log_one_add_le_two_abs_v16 hrel_half
    rw [abs_div, abs_of_pos hs0_pos] at h1
    have h2 : 2 * (|s - s0| / s0) ≤ 2 * (6 * C * ell / L) := by
      have hs0_ge1 : 1 ≤ s0 := by linarith only [hs0_bds.1, hL20]
      have hd : |s - s0| / s0 ≤ |s - s0| := div_le_self (abs_nonneg _) hs0_ge1
      linarith only [hd, hs_sub_s0_le]
    have hsq_ell : ell ≤ ell ^ 2 := by nlinarith only [hell4]
    have h3 : 2 * (6 * C * ell / L) ≤ 12 * C * ell ^ 2 / L := by
      rw [show 2 * (6 * C * ell / L) = 12 * C * ell / L by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_ell (by positivity)) hL_pos.le
    exact h1.trans (h2.trans h3)
  -- Assemble `|(s - s0) * L - E_tgt| ≤ K_s * ell ^ 2 / L`:
  set E_sc : ℝ := (2 / Real.log 2 - 1 / 2) * ell + kappa_st_v16 + (Real.log 2 / 2) * T_d ^ 2
  set E_tgt : ℝ := (2 / Real.log 2 - 1 / 2) * ell + Upsilon_v16 (phaseDelta n) + tau
  have hEtgt_eq : E_tgt = E_sc + dualValue Sge1 T_d + tau := by
    dsimp [E_tgt, E_sc, T_d]; unfold Upsilon_v16; ring
  have hsL_diff_eq :
      (s - s0) * L - E_tgt =
        (phaseRootScalarTerm n - E_sc) +
          (F_fin T_r - dualValue Sge1 T_r) +
          (dualValue Sge1 T_r - dualValue Sge1 T_d) -
          (s - s0) * D_aff +
          (Real.log s - Real.log s0) := by
    have hrw : profileDeficitAffineB (phaseNat n) + 1 - L = L + D_aff := by dsimp [D_aff]; ring
    rw [hrw] at hroot_div
    rw [hEtgt_eq]
    linarith only [hroot_div]
  have hFfin_err : |F_fin T_r - dualValue Sge1 T_r| ≤ C_dual * ell ^ 2 / L := by
    have hd := (h_dual_all hAlpha_le (m := 1) (by omega) hTr_in).2.2.2
    have hS_eq : ({j : ℤ | ((1 : ℕ) : ℤ) ≤ j} : Set ℤ) = Sge1 := rfl
    rw [hS_eq] at hd
    have h1 : C_dual / (phaseNat n : ℝ) ≤ C_dual / L :=
      div_le_div_of_nonneg_left hC_dual_pos.le hL_pos hph.1
    have h2 : C_dual / L ≤ C_dual * ell ^ 2 / L :=
      div_le_div_of_nonneg_right
        (le_mul_of_one_le_right hC_dual_pos.le (by nlinarith only [hell4])) hL_pos.le
    exact hd.trans (h1.trans h2)
  have hFlip_err : |dualValue Sge1 T_r - dualValue Sge1 T_d| ≤ 6 * M_lip * C * ell ^ 2 / L := by
    have hl := h_lip hTr_in hTd_in
    have hdiff : |T_r - T_d| = |s - s0| := by rw [hTr_eq, add_sub_cancel_left, abs_sub_comm]
    rw [hdiff] at hl
    have h1 := hl.trans (mul_le_mul_of_nonneg_left hs_sub_s0_le hM_lip_pos.le)
    have hsq_ell : ell ≤ ell ^ 2 := by nlinarith only [hell4]
    have h2 : M_lip * (6 * C * ell / L) ≤ 6 * M_lip * C * ell ^ 2 / L := by
      rw [show M_lip * (6 * C * ell / L) = (6 * M_lip * C) * ell / L by ring,
        show 6 * M_lip * C * ell ^ 2 / L = (6 * M_lip * C) * ell ^ 2 / L by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_ell (by positivity)) hL_pos.le
    exact h1.trans h2
  have hDprod_err : |(s - s0) * D_aff| ≤ 18 * C * ell ^ 2 / L := by
    rw [abs_mul]
    calc |s - s0| * |D_aff|
        ≤ (6 * C * ell / L) * (3 * ell) := mul_le_mul hs_sub_s0_le hD_aff_le (abs_nonneg _) (by positivity)
      _ = 18 * C * ell ^ 2 / L := by ring
  have hs_asymp : |(s - s0) - E_tgt / L| ≤ K_s * ell ^ 2 / L ^ 2 := by
    have hdiv_eq : (s - s0) - E_tgt / L = ((s - s0) * L - E_tgt) / L := by
      field_simp [hL_pos.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hL_pos]
    have hnum_le : |(s - s0) * L - E_tgt| ≤ K_s * ell ^ 2 / L := by
      rw [hsL_diff_eq]
      have ht1 := abs_add_le
        ((phaseRootScalarTerm n - E_sc) + (F_fin T_r - dualValue Sge1 T_r) +
          (dualValue Sge1 T_r - dualValue Sge1 T_d) - (s - s0) * D_aff)
        (Real.log s - Real.log s0)
      have ht2 := abs_sub
        ((phaseRootScalarTerm n - E_sc) + (F_fin T_r - dualValue Sge1 T_r) +
          (dualValue Sge1 T_r - dualValue Sge1 T_d))
        ((s - s0) * D_aff)
      have ht3 := abs_add_le
        ((phaseRootScalarTerm n - E_sc) + (F_fin T_r - dualValue Sge1 T_r))
        (dualValue Sge1 T_r - dualValue Sge1 T_d)
      have ht4 := abs_add_le (phaseRootScalarTerm n - E_sc) (F_fin T_r - dualValue Sge1 T_r)
      have hKs_expand : K_s * ell ^ 2 / L =
          K_sc * ell ^ 2 / L + C_dual * ell ^ 2 / L + 6 * M_lip * C * ell ^ 2 / L +
            36 * C * ell ^ 2 / L + 12 * C * ell ^ 2 / L := by dsimp [K_s]; ring
      have h18_36 : 18 * C * ell ^ 2 / L ≤ 36 * C * ell ^ 2 / L :=
        div_le_div_of_nonneg_right
          (by linarith only [mul_pos hC_pos (sq_pos_of_pos hell_pos)]) hL_pos.le
      linarith only [ht1, ht2, ht3, ht4, hsc_n, hFfin_err, hFlip_err, hDprod_err, hlog_s_diff,
        hKs_expand, h18_36]
    calc |(s - s0) * L - E_tgt| / L
        ≤ (K_s * ell ^ 2 / L) / L := div_le_div_of_nonneg_right hnum_le hL_pos.le
      _ = K_s * ell ^ 2 / L ^ 2 := by ring
  -- Final translation from `s - s0` to `r - n / s0`:
  have hr_sub_c_eq :
      r - (n : ℝ) / s0 - (-(q ^ 2 / 4) * E_tgt * ((n : ℝ) / L ^ 3)) =
        -(n : ℝ) * ((s - s0) * (1 / (s0 * s) - q ^ 2 / (4 * L ^ 2)) +
          (q ^ 2 / (4 * L ^ 2)) * ((s - s0) - E_tgt / L)) := by
    have hr_n : r = (n : ℝ) / s := by dsimp [s]; field_simp [hr_pos.ne', hn_pos.ne']
    conv_lhs => rw [hr_n]
    field_simp [hs_pos.ne', hs0_pos.ne', hL_pos.ne']; ring
  have hinv_prod_err : |1 / (s0 * s) - q ^ 2 / (4 * L ^ 2)| ≤ (23 / 3 : ℝ) * ell / L ^ 3 := by
    have hdiff_id : 1 / (s0 * s) - q ^ 2 / (4 * L ^ 2) =
        (4 * L ^ 2 - (q * s0) * (q * s)) / (s0 * s * 4 * L ^ 2) := by
      field_simp [hs0_pos.ne', hs_pos.ne', hL_pos.ne']
    rw [hdiff_id, abs_div, abs_of_pos (by positivity : 0 < s0 * s * 4 * L ^ 2)]
    have hqs_diff : |q * s - 2 * L| ≤ 5 * ell := by
      have hid : q * s - 2 * L = (q * s0 - 2 * L) + q * (s - s0) := by ring
      rw [hid]
      have h1 := abs_add_le (q * s0 - 2 * L) (q * (s - s0))
      rw [abs_mul, abs_of_pos hq_pos] at h1
      have h2 : q * |s - s0| ≤ 1 * (3 / 16) := mul_le_mul hq_bds.2.le hs_sub_3_16 (abs_nonneg _) zero_le_one
      linarith only [h1, hqs0_diff, h2, hell4]
    have hqs0_le : |q * s0| ≤ 3 * L := by
      rw [abs_of_pos (mul_pos hq_pos hs0_pos)]
      linarith only [(abs_le.mp hqs0_diff).2, hll_16, hL_pos]
    have hnum_id : 4 * L ^ 2 - (q * s0) * (q * s) =
        -((q * s0) * (q * s - 2 * L) + 2 * L * (q * s0 - 2 * L)) := by ring
    have hnum_le : |4 * L ^ 2 - (q * s0) * (q * s)| ≤ 23 * L * ell := by
      rw [hnum_id, abs_neg]
      have ht := abs_add_le ((q * s0) * (q * s - 2 * L)) (2 * L * (q * s0 - 2 * L))
      rw [abs_mul (q * s0), abs_mul (2 * L), abs_of_pos (mul_pos two_pos hL_pos)] at ht
      have hm1 : |q * s0| * |q * s - 2 * L| ≤ (3 * L) * (5 * ell) :=
        mul_le_mul hqs0_le hqs_diff (abs_nonneg _) (by positivity)
      have hm2 : (2 * L) * |q * s0 - 2 * L| ≤ (2 * L) * (4 * ell) :=
        mul_le_mul_of_nonneg_left hqs0_diff (by positivity)
      linarith only [ht, hm1, hm2]
    have hs_ge : (3 / 4 : ℝ) * L ≤ s := by
      have h1 : (13 / 16 : ℝ) ≤ 1 - (3 / 16) / L := by
        have : (3 / 16 : ℝ) / L ≤ 3 / 16 := div_le_self (by norm_num) (by linarith only [hL20])
        linarith only [this]
      linarith only [(abs_le.mp hs_sub_3_16).1, hs0_bds.1, hL20]
    have hden_ge : 3 * L ^ 4 ≤ s0 * s * 4 * L ^ 2 := by
      have hm : L * ((3 / 4 : ℝ) * L) ≤ s0 * s :=
        mul_le_mul hs0_bds.1 hs_ge (by positivity) hs0_pos.le
      have hm2 := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 4 * L ^ 2)
      linarith only [hm2, show L * ((3 / 4 : ℝ) * L) * (4 * L ^ 2) = 3 * L ^ 4 by ring]
    calc |4 * L ^ 2 - q * s0 * (q * s)| / (s0 * s * 4 * L ^ 2)
        ≤ (23 * L * ell) / (3 * L ^ 4) :=
          (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
      _ = (23 / 3 : ℝ) * ell / L ^ 3 := by field_simp [hL_pos.ne']
  -- Combine both pieces:
  have hgoal_rew :
      r - ((n : ℝ) / s0 - (Real.log 2) ^ 2 / 4 * E_tgt * ((n : ℝ) / L ^ 3)) =
        r - (n : ℝ) / s0 - (-(q ^ 2 / 4) * E_tgt * ((n : ℝ) / L ^ 3)) := by
    rw [← hq_def]; ring
  change |r - ((n : ℝ) / s0 - (Real.log 2) ^ 2 / 4 * E_tgt * ((n : ℝ) / L ^ 3))| ≤
    K_root * (n : ℝ) * ell ^ 2 / L ^ 4
  rw [hgoal_rew, hr_sub_c_eq, abs_mul, abs_neg, abs_of_pos hn_pos]
  have hinner_le :
      |(s - s0) * (1 / (s0 * s) - q ^ 2 / (4 * L ^ 2)) +
          (q ^ 2 / (4 * L ^ 2)) * ((s - s0) - E_tgt / L)| ≤
        K_root * ell ^ 2 / L ^ 4 := by
    have ht := abs_add_le
      ((s - s0) * (1 / (s0 * s) - q ^ 2 / (4 * L ^ 2)))
      ((q ^ 2 / (4 * L ^ 2)) * ((s - s0) - E_tgt / L))
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < q ^ 2 / (4 * L ^ 2))] at ht
    have hm1 : |s - s0| * |1 / (s0 * s) - q ^ 2 / (4 * L ^ 2)| ≤ 46 * C * ell ^ 2 / L ^ 4 := by
      calc |s - s0| * |1 / (s0 * s) - q ^ 2 / (4 * L ^ 2)|
          ≤ (6 * C * ell / L) * ((23 / 3 : ℝ) * ell / L ^ 3) :=
            mul_le_mul hs_sub_s0_le hinv_prod_err (abs_nonneg _) (by positivity)
        _ = 46 * C * ell ^ 2 / L ^ 4 := by ring
    have hm2 : (q ^ 2 / (4 * L ^ 2)) * |(s - s0) - E_tgt / L| ≤ K_s * ell ^ 2 / L ^ 4 := by
      have hq2_le : q ^ 2 / 4 ≤ 1 := by nlinarith only [hq_bds.1, hq_bds.2]
      have hq2_L : q ^ 2 / (4 * L ^ 2) ≤ 1 / L ^ 2 := by
        rw [show q ^ 2 / (4 * L ^ 2) = (q ^ 2 / 4) / L ^ 2 by ring]
        exact div_le_div_of_nonneg_right hq2_le (sq_nonneg L)
      calc (q ^ 2 / (4 * L ^ 2)) * |(s - s0) - E_tgt / L|
          ≤ (1 / L ^ 2) * (K_s * ell ^ 2 / L ^ 2) :=
            mul_le_mul hq2_L hs_asymp (abs_nonneg _) (by positivity)
        _ = K_s * ell ^ 2 / L ^ 4 := by ring
    dsimp [K_root]
    linarith only [ht, hm1, hm2, show (46 * C + K_s) * ell ^ 2 / L ^ 4 =
      46 * C * ell ^ 2 / L ^ 4 + K_s * ell ^ 2 / L ^ 4 by ring]
  calc (n : ℝ) * |(s - s0) * (1 / (s0 * s) - q ^ 2 / (4 * L ^ 2)) +
          (q ^ 2 / (4 * L ^ 2)) * ((s - s0) - E_tgt / L)|
      ≤ (n : ℝ) * (K_root * ell ^ 2 / L ^ 4) := mul_le_mul_of_nonneg_left hinner_le hn_pos.le
    _ = K_root * (n : ℝ) * ell ^ 2 / L ^ 4 := by ring

private theorem phaseRootS0_zeros_and_pos_ge_five_v16 :
    phaseRootS0 2 = 0 ∧ phaseRootS0 4 = 0 ∧ ∀ {n : ℕ}, 5 ≤ n → 0 < phaseRootS0 n := by
  have hs0_eq : ∀ {n : ℕ}, 1 < n →
      phaseRootS0 n =
        (2 / q) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) + Real.log q - q) := by
    intro n hn1
    unfold phaseRootS0
    rw [alphaZero_eq_two_phaseS_div_q_add_one hn1]
    unfold phaseS phaseC logLogOrder logOrder
    field_simp [q_ne_zero]; ring
  have h2 : phaseRootS0 2 = 0 := by
    rw [hs0_eq (by omega : 1 < 2)]; push_cast
    rw [show Real.log (2 : ℝ) = q from rfl]; ring
  have h4 : phaseRootS0 4 = 0 := by
    rw [hs0_eq (by omega : 1 < 4)]
    have hlog4 : Real.log ((4 : ℕ) : ℝ) = 2 * q := by
      rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      unfold q; norm_num
    rw [hlog4, Real.log_mul two_pos.ne' q_ne_zero, show Real.log (2 : ℝ) = q from rfl]; ring
  refine ⟨h2, h4, fun {n} hn5 ↦ ?_⟩
  have hpow : ∀ k ≥ 5, k ^ 2 < 2 ^ k := by
    refine Nat.le_induction (by norm_num) fun k hk ih ↦ ?_
    have hk2 : 2 * k + 1 < k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ < k ^ 2 + k ^ 2 := Nat.add_lt_add_left hk2 _
      _ = 2 * k ^ 2 := by ring
      _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = 2 ^ (k + 1) := by rw [pow_succ']
  have hpowR : (n : ℝ) ^ (2 : ℕ) < (2 : ℝ) ^ n := by exact_mod_cast hpow n hn5
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog_pow := Real.log_lt_log (pow_pos hn_pos 2) hpowR
  rw [Real.log_pow, Real.log_pow, show Real.log (2 : ℝ) = q from rfl] at hlog_pow
  push_cast at hlog_pow
  have hdiv_lt : Real.log (n : ℝ) / q < (n : ℝ) / 2 := by
    rw [div_lt_div_iff₀ q_pos two_pos]; linarith only [hlog_pow]
  have hlog2 := Real.log_lt_log (div_pos hL_pos q_pos) hdiv_lt
  rw [Real.log_div hL_pos.ne' q_ne_zero, Real.log_div hn_pos.ne' two_pos.ne',
    show Real.log (2 : ℝ) = q from rfl] at hlog2
  rw [hs0_eq (by omega : 1 < n)]
  exact mul_pos (div_pos two_pos q_pos) (by linarith only [hlog2])

/-- **Pillar 1 (`v16` Theorem 9.1(i)–(iii) & Appendix A.2, `0` hypotheses):**
exact rational certification of the universal Stirling–phase constant
`κ_st ∈ (260876/100000, 260877/100000)`, continuity and boundedness of `Υ(δ), Υ_*(δ)` on `[0, 1)`,
universal fourth-order `O(n (log log n)² / (log n)⁴)` asymptotic expansion of any `S_{≥ 1}`
corridor root across all `C > 0` and `τ ∈ [0, log 2]`, and explicit closed-form benchmarks
`r_*^χ(n), r_*^ζ(n)` (`n ≥ 5`, with `s₀(2) = s₀(4) = 0` and `s₀(n) > 0` for all `n ≥ 5`) yielding
remainder-free `Y_n - 1/4 = X̃_n^χ - X̃_n^ζ` (`∀ n ≥ 5`), exact centered equality
`X̃_n^• - E[X̃_n^•] = X_n^• - E[X_n^•]` (`∀ n ∈ ℕ`), and uniform
`O((log log n)² / log n)` convergence `|X̃_n^• - X_n^•| → 0`. -/
theorem explicit_fourthOrder_corridorRoot_and_benchmarks :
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
    ((260876 / 100000 : ℝ) < kappa_st ∧ kappa_st < 260877 / 100000) ∧
    ((∀ d : ℝ, Upsilon_star d = Upsilon d - 4 * Real.log 2 * Psi d) ∧
      ContinuousOn Upsilon (Set.Ico (0 : ℝ) 1) ∧
      ContinuousOn Upsilon_star (Set.Ico (0 : ℝ) 1) ∧
      ∃ B_ups : ℝ, 0 < B_ups ∧
        ∀ d ∈ Set.Ico (0 : ℝ) 1, |Upsilon d| ≤ B_ups ∧ |Upsilon_star d| ≤ B_ups) ∧
    (∀ {C : ℝ}, 0 < C →
      ∃ K_root : ℝ, 0 < K_root ∧ ∀ᶠ n : ℕ in atTop,
        ∀ tau ∈ Set.Icc (0 : ℝ) (Real.log 2),
          ∀ r ∈ Set.Ioo
              (phaseRootCenter n - C * logLogOrder n * phaseRootGapRadius n)
              (phaseRootCenter n + C * logLogOrder n * phaseRootGapRadius n),
            obj_Sge1 n tau r = 0 →
              |r - ((n : ℝ) / phaseRootS0 n -
                  (Real.log 2) ^ 2 / 4 *
                    ((2 / Real.log 2 - 1 / 2) * Real.log (Real.log (n : ℝ)) +
                      Upsilon (phaseDelta n) + tau) *
                    ((n : ℝ) / (Real.log (n : ℝ)) ^ 3))| ≤
                K_root * (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 /
                  (Real.log (n : ℝ)) ^ 4) ∧
    ((phaseRootS0 2 = 0 ∧ phaseRootS0 4 = 0 ∧ ∀ {n : ℕ}, 5 ≤ n → 0 < phaseRootS0 n) ∧
      (∀ {n : ℕ}, 5 ≤ n →
        r_star_chi n - r_star_zeta n = (1 / 4 : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3)) ∧
      (∀ {n : ℕ}, 5 ≤ n → ∀ G : LabeledGraph n,
        let Y_n : ℝ := (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
          ((chromaticNumberNat G : ℝ) - (cochromaticNumber G : ℝ))
        let tilde_X_chi : ℝ := (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
          ((chromaticNumberNat G : ℝ) - r_star_chi n)
        let tilde_X_zeta : ℝ := (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
          ((cochromaticNumber G : ℝ) - r_star_zeta n)
        Y_n - 1 / 4 = tilde_X_chi - tilde_X_zeta) ∧
      (∀ {C : ℝ}, 0 < C → ∀ (r_ch r_co : ℕ → ℝ),
        (∀ᶠ n : ℕ in atTop,
          let Ioo_n : Set ℝ := Set.Ioo
            (phaseRootCenter n - C * logLogOrder n * phaseRootGapRadius n)
            (phaseRootCenter n + C * logLogOrder n * phaseRootGapRadius n)
          r_ch n ∈ Ioo_n ∧ obj_Sge1 n 0 (r_ch n) = 0 ∧
            r_co n ∈ Ioo_n ∧ obj_Sge1 n (Real.log 2) (r_co n) = 0) →
        let X_chi : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
          (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_ch n) -
            Psi (phaseDelta n)
        let X_zeta : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
          (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_co n) -
            Psi (phaseDelta n)
        let tilde_X_chi : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
          (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_star_chi n)
        let tilde_X_zeta : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
          (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_star_zeta n)
        let meanChi : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X_chi n H ∂randomGraphMeasure n
        let meanZeta : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X_zeta n H ∂randomGraphMeasure n
        let tilde_meanChi : ℕ → ℝ := fun n ↦
          ∫ H : LabeledGraph n, tilde_X_chi n H ∂randomGraphMeasure n
        let tilde_meanZeta : ℕ → ℝ := fun n ↦
          ∫ H : LabeledGraph n, tilde_X_zeta n H ∂randomGraphMeasure n
        (∀ n : ℕ, ∀ G : LabeledGraph n,
          tilde_X_chi n G - tilde_meanChi n = X_chi n G - meanChi n ∧
            tilde_X_zeta n G - tilde_meanZeta n = X_zeta n G - meanZeta n) ∧
        (∃ K_bm : ℝ, 0 < K_bm ∧ ∀ᶠ n : ℕ in atTop, ∀ G : LabeledGraph n,
          |tilde_X_chi n G - X_chi n G| ≤
            K_bm * (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ) ∧
          |tilde_X_zeta n G - X_zeta n G| ≤
            K_bm * (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ) ∧
          |(max |tilde_X_chi n G| |tilde_X_zeta n G|) - (max |X_chi n G| |X_zeta n G|)| ≤
            K_bm * (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) ∧
        (∃ Delta_chi Delta_zeta : ℕ → ℝ,
          (∀ n : ℕ, ∀ G : LabeledGraph n,
            tilde_X_chi n G = X_chi n G + Delta_chi n ∧
              tilde_X_zeta n G = X_zeta n G + Delta_zeta n) ∧
          Tendsto Delta_chi atTop (nhds 0) ∧
          Tendsto Delta_zeta atTop (nhds 0)))) := by
  intro _ Psi kappa_st Upsilon Upsilon_star r_star_chi r_star_zeta obj_Sge1
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hk_lo, hk_hi, hUps_rel, hUps_cont, hUps_star_cont, hUps_bdd⟩ :=
    kappa_st_bounds_and_upsilon_props_v16
  refine ⟨⟨hk_lo, hk_hi⟩, ⟨hUps_rel, hUps_cont, hUps_star_cont, hUps_bdd⟩,
    fun hC ↦ corridorRoot_fourthOrder_expansion_v16 hC, ?_⟩
  -- Benchmark identities and corridor-root bridge:
  have hr_diff : ∀ {n : ℕ}, 5 ≤ n →
      r_star_chi n - r_star_zeta n = (1 / 4 : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3) := by
    intro n hn5; dsimp [r_star_zeta]; rw [if_pos hn5]; ring
  have hY_id : ∀ {n : ℕ}, 5 ≤ n → ∀ G : LabeledGraph n,
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
          ((chromaticNumberNat G : ℝ) - (cochromaticNumber G : ℝ)) - 1 / 4 =
        ((Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_star_chi n)) -
          ((Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_star_zeta n)) := by
    intro n hn5 G
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlb_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hL_pos hq_pos
    have h1 : (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (r_star_chi n - r_star_zeta n) = 1 / 4 := by
      rw [hr_diff hn5]; field_simp [hn_pos.ne', hlb_pos.ne']
    linarith only [h1, show (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
        ((chromaticNumberNat G : ℝ) - (cochromaticNumber G : ℝ)) -
        (((Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_star_chi n)) -
          ((Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_star_zeta n))) =
        (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (r_star_chi n - r_star_zeta n) by ring]
  refine ⟨phaseRootS0_zeros_and_pos_ge_five_v16, hr_diff, fun hn5 G ↦ hY_id hn5 G, ?_⟩
  intro C hC_pos r_ch r_co hr_ev X_chi X_zeta tilde_X_chi tilde_X_zeta
    meanChi meanZeta tilde_meanChi tilde_meanZeta
  let Delta_chi : ℕ → ℝ := fun n ↦
    (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (r_ch n - r_star_chi n) + Psi (phaseDelta n)
  let Delta_zeta : ℕ → ℝ := fun n ↦
    (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (r_co n - r_star_zeta n) + Psi (phaseDelta n)
  have hshift_eq : ∀ n : ℕ, ∀ G : LabeledGraph n,
      tilde_X_chi n G = X_chi n G + Delta_chi n ∧
        tilde_X_zeta n G = X_zeta n G + Delta_zeta n := fun n G ↦ by
    dsimp [tilde_X_chi, tilde_X_zeta, X_chi, X_zeta, Delta_chi, Delta_zeta]
    exact ⟨by ring, by ring⟩
  have hmean_shift : ∀ n : ℕ,
      tilde_meanChi n = meanChi n + Delta_chi n ∧
        tilde_meanZeta n = meanZeta n + Delta_zeta n := fun n ↦ by
    constructor
    · have h1 : tilde_meanChi n =
          ∫ H : LabeledGraph n, (X_chi n H + Delta_chi n) ∂randomGraphMeasure n :=
        integral_congr_ae (Eventually.of_forall fun H ↦ (hshift_eq n H).1)
      rw [h1, integral_add Integrable.of_finite (integrable_const _)]
      simp [meanChi, integral_const, probReal_univ]
    · have h2 : tilde_meanZeta n =
          ∫ H : LabeledGraph n, (X_zeta n H + Delta_zeta n) ∂randomGraphMeasure n :=
        integral_congr_ae (Eventually.of_forall fun H ↦ (hshift_eq n H).2)
      rw [h2, integral_add Integrable.of_finite (integrable_const _)]
      simp [meanZeta, integral_const, probReal_univ]
  have hcentered_id : ∀ n : ℕ, ∀ G : LabeledGraph n,
      tilde_X_chi n G - tilde_meanChi n = X_chi n G - meanChi n ∧
        tilde_X_zeta n G - tilde_meanZeta n = X_zeta n G - meanZeta n := fun n G ↦ by
    obtain ⟨hx, hz⟩ := hshift_eq n G
    obtain ⟨hmc, hmz⟩ := hmean_shift n
    exact ⟨by linarith only [hx, hmc], by linarith only [hz, hmz]⟩
  obtain ⟨K_root, hK_root_pos, hexp_ev⟩ := corridorRoot_fourthOrder_expansion_v16 hC_pos
  set K_bm : ℝ := K_root / (Real.log 2) ^ 3
  have hK_bm_pos : 0 < K_bm := div_pos hK_root_pos (pow_pos hq_pos 3)
  have hDelta_bds : ∀ᶠ n : ℕ in atTop,
      |Delta_chi n| ≤ K_bm * (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ) ∧
        |Delta_zeta n| ≤ K_bm * (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 5, hr_ev, hexp_ev] with n hn5 ⟨hch_in, hch_0, hco_in, hco_0⟩ hexp_n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hch_bd := hexp_n 0 ⟨le_rfl, hq_pos.le⟩ (r_ch n) hch_in hch_0
    have hco_bd := hexp_n (Real.log 2) ⟨hq_pos.le, le_rfl⟩ (r_co n) hco_in hco_0
    have hDelta_chi_rew :
        Delta_chi n = ((Real.log (n : ℝ)) ^ 3 / ((Real.log 2) ^ 3 * (n : ℝ))) *
          (r_ch n - ((n : ℝ) / phaseRootS0 n -
            (Real.log 2) ^ 2 / 4 *
              ((2 / Real.log 2 - 1 / 2) * Real.log (Real.log (n : ℝ)) +
                Upsilon (phaseDelta n) + 0) *
              ((n : ℝ) / (Real.log (n : ℝ)) ^ 3))) := by
      dsimp [Delta_chi, r_star_chi]; rw [if_pos hn5, Real.logb, div_pow]
      have hrel := hUps_rel (phaseDelta n)
      change Upsilon_star (phaseDelta n) = Upsilon (phaseDelta n) - 4 * Real.log 2 * Psi (phaseDelta n) at hrel
      rw [hrel]
      field_simp [hq_pos.ne', hn_pos.ne', hL_pos.ne']; ring
    have hDelta_zeta_rew :
        Delta_zeta n = ((Real.log (n : ℝ)) ^ 3 / ((Real.log 2) ^ 3 * (n : ℝ))) *
          (r_co n - ((n : ℝ) / phaseRootS0 n -
            (Real.log 2) ^ 2 / 4 *
              ((2 / Real.log 2 - 1 / 2) * Real.log (Real.log (n : ℝ)) +
                Upsilon (phaseDelta n) + Real.log 2) *
              ((n : ℝ) / (Real.log (n : ℝ)) ^ 3))) := by
      dsimp [Delta_zeta, r_star_zeta, r_star_chi]; rw [if_pos hn5, if_pos hn5, Real.logb, div_pow]
      have hrel := hUps_rel (phaseDelta n)
      change Upsilon_star (phaseDelta n) = Upsilon (phaseDelta n) - 4 * Real.log 2 * Psi (phaseDelta n) at hrel
      rw [hrel]
      field_simp [hq_pos.ne', hn_pos.ne', hL_pos.ne']; ring
    have hscale_pos : 0 < (Real.log (n : ℝ)) ^ 3 / ((Real.log 2) ^ 3 * (n : ℝ)) := by positivity
    have hsimp_rhs :
        ((Real.log (n : ℝ)) ^ 3 / ((Real.log 2) ^ 3 * (n : ℝ))) *
          (K_root * (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 / (Real.log (n : ℝ)) ^ 4) =
          K_bm * (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ) := by
      dsimp [K_bm]; field_simp [hq_pos.ne', hn_pos.ne', hL_pos.ne']
    constructor
    · rw [hDelta_chi_rew, abs_mul, abs_of_pos hscale_pos, ← hsimp_rhs]
      exact mul_le_mul_of_nonneg_left hch_bd hscale_pos.le
    · rw [hDelta_zeta_rew, abs_mul, abs_of_pos hscale_pos, ← hsimp_rhs]
      exact mul_le_mul_of_nonneg_left hco_bd hscale_pos.le
  have hrate_zero : Tendsto (fun n : ℕ ↦
      K_bm * (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) atTop (nhds 0) := by
    have ho : (fun x : ℝ ↦ (Real.log x) ^ (2 : ℝ)) =o[atTop] (fun x : ℝ ↦ x ^ (1 : ℝ)) :=
      isLittleO_log_rpow_rpow_atTop (2 : ℝ) zero_lt_one
    have h0 := ((ho.comp_tendsto tendsto_logOrder_atTop).tendsto_div_nhds_zero).const_mul K_bm
    rw [mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n _
    dsimp only [Function.comp_apply, logOrder]
    rw [Real.rpow_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hDelta_chi_zero : Tendsto Delta_chi atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate_zero
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hDelta_bds.mono fun _ h ↦ by rw [Real.norm_eq_abs]; exact h.1))
  have hDelta_zeta_zero : Tendsto Delta_zeta atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate_zero
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hDelta_bds.mono fun _ h ↦ by rw [Real.norm_eq_abs]; exact h.2))
  have hmax_abs_diff : ∀ a₁ a₂ b₁ b₂ : ℝ,
      |(max |a₁| |b₁|) - (max |a₂| |b₂|)| ≤ max |a₁ - a₂| |b₁ - b₂| := by
    intro a₁ a₂ b₁ b₂
    rw [abs_le]
    have h1 : |a₁| ≤ |a₂| + |a₁ - a₂| := by simpa using abs_add_le a₂ (a₁ - a₂)
    have h2 : |b₁| ≤ |b₂| + |b₁ - b₂| := by simpa using abs_add_le b₂ (b₁ - b₂)
    have h3 : |a₂| ≤ |a₁| + |a₁ - a₂| := by
      have := abs_add_le a₁ (a₂ - a₁); rwa [add_sub_cancel, abs_sub_comm] at this
    have h4 : |b₂| ≤ |b₁| + |b₁ - b₂| := by
      have := abs_add_le b₁ (b₂ - b₁); rwa [add_sub_cancel, abs_sub_comm] at this
    constructor
    · have hm : max |a₂| |b₂| ≤ max |a₁| |b₁| + max |a₁ - a₂| |b₁ - b₂| :=
        max_le (h3.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
          (h4.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
      linarith only [hm]
    · have hm : max |a₁| |b₁| ≤ max |a₂| |b₂| + max |a₁ - a₂| |b₁ - b₂| :=
        max_le (h1.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
          (h2.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
      linarith only [hm]
  refine ⟨hcentered_id, ⟨K_bm, hK_bm_pos, ?_⟩, ⟨Delta_chi, Delta_zeta, hshift_eq, hDelta_chi_zero, hDelta_zeta_zero⟩⟩
  filter_upwards [hDelta_bds] with n ⟨hdc, hdz⟩ G
  obtain ⟨hx, hz⟩ := hshift_eq n G
  have heq_c : tilde_X_chi n G - X_chi n G = Delta_chi n := by linarith only [hx]
  have heq_z : tilde_X_zeta n G - X_zeta n G = Delta_zeta n := by linarith only [hz]
  rw [heq_c, heq_z]
  exact ⟨hdc, hdz, (hmax_abs_diff _ _ _ _).trans (by rw [heq_c, heq_z]; exact max_le hdc hdz)⟩

/-!
## 4. Complete Unconditional `v16` Theorem 9.1 `(i)–(iii)` Synthesis
-/

private def prefixMax_v16 (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => |f 0|
  | k + 1 => max (prefixMax_v16 f k) |f (k + 1)|

private theorem measurable_prefixMax_v16 {Ω : Type*} [MeasurableSpace Ω]
    {f : ℕ → Ω → ℝ} (hf : ∀ k, Measurable (f k)) :
    ∀ K, Measurable (fun ω ↦ prefixMax_v16 (fun k ↦ f k ω) K)
  | 0 => (hf 0).abs
  | k + 1 => (measurable_prefixMax_v16 hf k).max (hf (k + 1)).abs

private theorem prefixMax_mono_v16 (f : ℕ → ℝ) : Monotone (prefixMax_v16 f) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

private theorem abs_le_prefixMax_v16 (f : ℕ → ℝ) {j K : ℕ} (hj : j ≤ K) :
    |f j| ≤ prefixMax_v16 f K := by
  induction K with
  | zero => obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; exact le_rfl
  | succ k ih =>
    rcases Nat.of_le_succ hj with hle | rfl
    · exact (ih hle).trans (le_max_left _ _)
    · exact le_max_right _ _

private theorem prefixMax_le_of_forall_v16 (f : ℕ → ℝ) {B : ℝ} :
    ∀ K : ℕ, (∀ j ≤ K, |f j| ≤ B) → prefixMax_v16 f K ≤ B
  | 0, h => h 0 le_rfl
  | k + 1, h => max_le (prefixMax_le_of_forall_v16 f k fun j hj ↦ h j (Nat.le_succ_of_le hj))
      (h (k + 1) le_rfl)

private theorem finiteGraph_mgf_pos_v16 (n : ℕ) (f : LabeledGraph n → ℝ) :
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

private theorem centered_tilde_M_c_sup_orlicz_v16.{u}
    (c_chi c_zeta : ℕ → ℝ)
    {Ω : Type u} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (G : ∀ m : ℕ, Ω → LabeledGraph m)
    (hMarg : ∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m)
    {n : ℕ} (hn12 : Real.exp 12 ≤ (n : ℝ)) :
    let X₁ : ∀ m : ℕ, LabeledGraph m → ℝ := fun m H ↦
      (Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ) * ((chromaticNumberNat H : ℝ) - c_chi m)
    let X₂ : ∀ m : ℕ, LabeledGraph m → ℝ := fun m H ↦
      (Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ) * ((cochromaticNumber H : ℝ) - c_zeta m)
    let μ₁ : ℕ → ℝ := fun m ↦ ∫ H : LabeledGraph m, X₁ m H ∂randomGraphMeasure m
    let μ₂ : ℕ → ℝ := fun m ↦ ∫ H : LabeledGraph m, X₂ m H ∂randomGraphMeasure m
    let M_c : ∀ m : ℕ, LabeledGraph m → ℝ := fun m H ↦ max |X₁ m H - μ₁ m| |X₂ m H - μ₂ m|
    let SupChi : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X₁ m.1 (G m.1 ω) - μ₁ m.1|
    let SupZeta : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X₂ m.1 (G m.1 ω) - μ₂ m.1|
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
      S_supMc.Nonempty ∧ BddBelow S_supMc ∧
      sInf S_supChi ≤ sInf S_supMc ∧
      sInf S_supZeta ≤ sInf S_supMc ∧
      sInf S_supMc ≤ 2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
  intro X₁ X₂ μ₁ μ₂ M_c SupChi SupZeta SupMc S_supChi S_supZeta S_supMc
  obtain ⟨_, _, _, _, r_ch, r_co, _, _, _, _, _, ⟨_, _, hsupMc⟩, _⟩ :=
    erdos625_individualLaws_smooth_and_joint2D_unconditional.{u, u, u, u}
  let W₁ : ∀ m : ℕ, LabeledGraph m → ℝ := fun m H ↦
    (Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ) * ((chromaticNumberNat H : ℝ) - r_ch m) -
      Psi_v16 (phaseDelta m)
  let W₂ : ∀ m : ℕ, LabeledGraph m → ℝ := fun m H ↦
    (Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ) * ((cochromaticNumber H : ℝ) - r_co m) -
      Psi_v16 (phaseDelta m)
  let ν₁ : ℕ → ℝ := fun m ↦ ∫ H : LabeledGraph m, W₁ m H ∂randomGraphMeasure m
  let ν₂ : ℕ → ℝ := fun m ↦ ∫ H : LabeledGraph m, W₂ m H ∂randomGraphMeasure m
  let M_w : ∀ m : ℕ, LabeledGraph m → ℝ := fun m H ↦ max |W₁ m H - ν₁ m| |W₂ m H - ν₂ m|
  let SupChi_w : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |W₁ m.1 (G m.1 ω) - ν₁ m.1|
  let SupZeta_w : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |W₂ m.1 (G m.1 ω) - ν₂ m.1|
  let SupMw : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, M_w m.1 (G m.1 ω)
  have hraw :
      (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ M_w m.1 (G m.1 ω))) ∧
        AEStronglyMeasurable SupMw ℙ ∧
        ({s : ℝ | 0 < s ∧ Integrable (fun ω ↦ Real.exp ((SupMw ω) ^ 2 / s ^ 2)) ℙ ∧
          (∫ ω : Ω, Real.exp ((SupMw ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}).Nonempty ∧
        BddBelow {s : ℝ | 0 < s ∧ Integrable (fun ω ↦ Real.exp ((SupMw ω) ^ 2 / s ^ 2)) ℙ ∧
          (∫ ω : Ω, Real.exp ((SupMw ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2} ∧
        sInf {s : ℝ | 0 < s ∧ Integrable (fun ω ↦ Real.exp ((SupChi_w ω) ^ 2 / s ^ 2)) ℙ ∧
          (∫ ω : Ω, Real.exp ((SupChi_w ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2} ≤
          sInf {s : ℝ | 0 < s ∧ Integrable (fun ω ↦ Real.exp ((SupMw ω) ^ 2 / s ^ 2)) ℙ ∧
            (∫ ω : Ω, Real.exp ((SupMw ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2} ∧
        sInf {s : ℝ | 0 < s ∧ Integrable (fun ω ↦ Real.exp ((SupZeta_w ω) ^ 2 / s ^ 2)) ℙ ∧
          (∫ ω : Ω, Real.exp ((SupZeta_w ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2} ≤
          sInf {s : ℝ | 0 < s ∧ Integrable (fun ω ↦ Real.exp ((SupMw ω) ^ 2 / s ^ 2)) ℙ ∧
            (∫ ω : Ω, Real.exp ((SupMw ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2} ∧
        sInf {s : ℝ | 0 < s ∧ Integrable (fun ω ↦ Real.exp ((SupMw ω) ^ 2 / s ^ 2)) ℙ ∧
          (∫ ω : Ω, Real.exp ((SupMw ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2} ≤
          2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) :=
    hsupMc ℙ G hMarg hn12
  have hc_eq : ∀ m : ℕ, ∀ H : LabeledGraph m, X₁ m H - μ₁ m = W₁ m H - ν₁ m := fun m H ↦ by
    set d₁ : ℝ := (Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ) * (r_ch m - c_chi m) + Psi_v16 (phaseDelta m)
    have hsh : ∀ H' : LabeledGraph m, X₁ m H' = W₁ m H' + d₁ := fun H' ↦ by
      dsimp [X₁, W₁, d₁]; ring
    have hint : μ₁ m = ν₁ m + d₁ := by
      have h1 : μ₁ m = ∫ H', (W₁ m H' + d₁) ∂randomGraphMeasure m :=
        integral_congr_ae (Eventually.of_forall hsh)
      rw [h1, integral_add Integrable.of_finite (integrable_const _)]
      simp [ν₁, integral_const, probReal_univ]
    rw [hsh H, hint]; ring
  have hz_eq : ∀ m : ℕ, ∀ H : LabeledGraph m, X₂ m H - μ₂ m = W₂ m H - ν₂ m := fun m H ↦ by
    set d₂ : ℝ := (Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ) * (r_co m - c_zeta m) + Psi_v16 (phaseDelta m)
    have hsh : ∀ H' : LabeledGraph m, X₂ m H' = W₂ m H' + d₂ := fun H' ↦ by
      dsimp [X₂, W₂, d₂]; ring
    have hint : μ₂ m = ν₂ m + d₂ := by
      have h1 : μ₂ m = ∫ H', (W₂ m H' + d₂) ∂randomGraphMeasure m :=
        integral_congr_ae (Eventually.of_forall hsh)
      rw [h1, integral_add Integrable.of_finite (integrable_const _)]
      simp [ν₂, integral_const, probReal_univ]
    rw [hsh H, hint]; ring
  have hMw_eq : M_c = M_w := by ext m H; dsimp [M_c, M_w]; rw [hc_eq m H, hz_eq m H]
  have hSup1 : SupChi = SupChi_w := by
    ext ω; exact iSup_congr fun m ↦ by rw [hc_eq m.1 (G m.1 ω)]
  have hSup2 : SupZeta = SupZeta_w := by
    ext ω; exact iSup_congr fun m ↦ by rw [hz_eq m.1 (G m.1 ω)]
  have hSupM : SupMc = SupMw := by
    ext ω; exact iSup_congr fun m ↦ by rw [hMw_eq]
  dsimp only [S_supChi, S_supZeta, S_supMc]
  rwa [hMw_eq, hSup1, hSup2, hSupM]

private theorem abstract_single_n_orlicz_and_moments_v16
    (X₁ X₂ : ∀ n : ℕ, LabeledGraph n → ℝ)
    (hpsi2_Mc : ∀ {n : ℕ}, 2 ≤ n →
      let μ₁ : ℝ := ∫ H : LabeledGraph n, X₁ n H ∂randomGraphMeasure n
      let μ₂ : ℝ := ∫ H : LabeledGraph n, X₂ n H ∂randomGraphMeasure n
      let M_c : LabeledGraph n → ℝ := fun G ↦ max |X₁ n G - μ₁| |X₂ n G - μ₂|
      let S_Mc : Set ℝ := {s : ℝ | 0 < s ∧
        (∫ G : LabeledGraph n, Real.exp ((M_c G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
      S_Mc.Nonempty ∧ BddBelow S_Mc ∧
        sInf S_Mc ≤ Real.sqrt 2 * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ))
    (hμ₁ : Tendsto (fun n : ℕ ↦ ∫ H : LabeledGraph n, X₁ n H ∂randomGraphMeasure n) atTop (nhds 0))
    (hμ₂ : Tendsto (fun n : ℕ ↦ ∫ H : LabeledGraph n, X₂ n H ∂randomGraphMeasure n) atTop (nhds 0)) :
    let μ₁ : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X₁ n H ∂randomGraphMeasure n
    let μ₂ : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X₂ n H ∂randomGraphMeasure n
    let M_jt : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦ max |X₁ n G| |X₂ n G|
    let S_M0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
      (∫ G : LabeledGraph n, Real.exp ((M_jt n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
    (∀ {n : ℕ}, 2 ≤ n →
      (S_M0 n).Nonempty ∧ BddBelow (S_M0 n) ∧
        sInf (S_M0 n) ≤
          Real.sqrt 2 * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
            max |μ₁ n| |μ₂ n| / Real.sqrt (Real.log 2)) ∧
    Tendsto (fun n : ℕ ↦ sInf (S_M0 n)) atTop (nhds 0) ∧
    (∀ {M : ℝ}, 0 ≤ M →
      Tendsto (fun n : ℕ ↦
          ∫ G : LabeledGraph n, Real.exp (M * (M_jt n G) ^ 2) ∂randomGraphMeasure n)
        atTop (nhds 1)) ∧
    (∀ {p : ℝ}, 1 ≤ p →
      Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, (M_jt n G) ^ p ∂randomGraphMeasure n)
        atTop (nhds 0)) := by
  intro μ₁ μ₂ M_jt S_M0
  have hpsi2_M0 : ∀ {n : ℕ}, 2 ≤ n →
      (S_M0 n).Nonempty ∧ BddBelow (S_M0 n) ∧
        sInf (S_M0 n) ≤
          Real.sqrt 2 * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
            max |μ₁ n| |μ₂ n| / Real.sqrt (Real.log 2) := by
    intro n hn2
    obtain ⟨hconst, hsubadd⟩ := orliczPsi2_const_and_add_le (randomGraphMeasure n)
    obtain ⟨hSMc_ne, _, hSMc_ub⟩ := hpsi2_Mc hn2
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
  have hpsi2_M0_zero : Tendsto (fun n : ℕ ↦ sInf (S_M0 n)) atTop (nhds 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦
        Real.sqrt 2 * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
      have ho : (fun x : ℝ ↦ (Real.log x) ^ ((3 : ℕ) : ℝ)) =o[atTop] (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) :=
        isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ) (by norm_num)
      have h0 := ((ho.comp_tendsto tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero).const_mul
        (Real.sqrt 2 / (Real.log 2) ^ 3)
      rw [mul_zero] at h0
      refine h0.congr fun n ↦ ?_
      change (Real.sqrt 2 / (Real.log 2) ^ 3) *
          ((Real.log (n : ℝ)) ^ ((3 : ℕ) : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) = _
      rw [Real.rpow_natCast, Real.logb, div_pow, ← Real.sqrt_eq_rpow]; ring
    have ht2 : Tendsto (fun n : ℕ ↦ max |μ₁ n| |μ₂ n| / Real.sqrt (Real.log 2))
        atTop (nhds 0) := by
      simpa using (hμ₁.abs.max hμ₂.abs).div_const (Real.sqrt (Real.log 2))
    have hsum := ht1.add ht2; rw [add_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (by filter_upwards [eventually_ge_atTop 2] with n hn2
          exact le_csInf (hpsi2_M0 hn2).1 fun s hs ↦ hs.1.le)
      (by filter_upwards [eventually_ge_atTop 2] with n hn2; exact (hpsi2_M0 hn2).2.2)
  have hS_M0_int : ∀ n : ℕ,
      {s : ℝ | 0 < s ∧
        Integrable (fun G : LabeledGraph n ↦ Real.exp ((M_jt n G) ^ 2 / s ^ 2))
          (randomGraphMeasure n) ∧
        (∫ G : LabeledGraph n, Real.exp ((M_jt n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} =
      S_M0 n := fun n ↦ by
    ext s; simp only [S_M0, Set.mem_setOf_eq, Integrable.of_finite, true_and]
  refine ⟨hpsi2_M0, hpsi2_M0_zero, ?_, ?_⟩
  · intro M hM
    exact (tendsto_sqExpMoment_one_of_orliczPsi2_tendsto_zero
      (Ω := fun n ↦ LabeledGraph n) (ℙ := fun n ↦ randomGraphMeasure n) (Z := M_jt)
      (fun n ↦ (Integrable.of_finite : Integrable (M_jt n) (randomGraphMeasure n)).aestronglyMeasurable)
      (by filter_upwards [eventually_ge_atTop 2] with n hn2; rw [hS_M0_int n]; exact (hpsi2_M0 hn2).1)
      (by simpa only [hS_M0_int] using hpsi2_M0_zero) hM).2
  · intro p hp
    have hraw := (tendsto_lp_zero_of_orliczPsi2_tendsto_zero
      (Ω := fun n ↦ LabeledGraph n) (ℙ := fun n ↦ randomGraphMeasure n) (Z := M_jt)
      (fun n ↦ (Integrable.of_finite : Integrable (M_jt n) (randomGraphMeasure n)).aestronglyMeasurable)
      (by filter_upwards [eventually_ge_atTop 2] with n hn2; rw [hS_M0_int n]; exact (hpsi2_M0 hn2).1)
      (by simpa only [hS_M0_int] using hpsi2_M0_zero) hp).2
    refine hraw.congr fun n ↦ integral_congr_ae (Eventually.of_forall fun G ↦ ?_)
    dsimp only; rw [abs_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))]

private theorem abstract_supJt_coupling_laws_v16.{u₄}
    (c_chi c_zeta : ℕ → ℝ)
    (M_old : ∀ n : ℕ, LabeledGraph n → ℝ)
    (delta_bm : ℕ → ℝ)
    (hdelta_zero : Tendsto delta_bm atTop (nhds 0))
    (hle_old : ∀ m : ℕ, ∀ H : LabeledGraph m,
      max |(Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ) * ((chromaticNumberNat H : ℝ) - c_chi m)|
          |(Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ) * ((cochromaticNumber H : ℝ) - c_zeta m)| ≤
        M_old m H + delta_bm m)
    (hμ₁ : Tendsto (fun m : ℕ ↦
      ∫ H : LabeledGraph m,
        ((Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ) * ((chromaticNumberNat H : ℝ) - c_chi m))
        ∂randomGraphMeasure m) atTop (nhds 0))
    (hμ₂ : Tendsto (fun m : ℕ ↦
      ∫ H : LabeledGraph m,
        ((Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ) * ((cochromaticNumber H : ℝ) - c_zeta m))
        ∂randomGraphMeasure m) atTop (nhds 0))
    {Ω : Type u₄} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (G : ∀ m : ℕ, Ω → LabeledGraph m)
    (hMarg : ∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m)
    (hBdd_old : ∀ {n : ℕ}, 2 ≤ n →
      ∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ M_old m.1 (G m.1 ω))) :
    let X₁ : ∀ m : ℕ, LabeledGraph m → ℝ := fun m H ↦
      (Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ) * ((chromaticNumberNat H : ℝ) - c_chi m)
    let X₂ : ∀ m : ℕ, LabeledGraph m → ℝ := fun m H ↦
      (Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ) * ((cochromaticNumber H : ℝ) - c_zeta m)
    let μ₁ : ℕ → ℝ := fun m ↦ ∫ H : LabeledGraph m, X₁ m H ∂randomGraphMeasure m
    let μ₂ : ℕ → ℝ := fun m ↦ ∫ H : LabeledGraph m, X₂ m H ∂randomGraphMeasure m
    let M_jt : ∀ m : ℕ, LabeledGraph m → ℝ := fun m H ↦ max |X₁ m H| |X₂ m H|
    let SupMeanJt : ℕ → ℝ :=
      fun n ↦ ⨆ m : {m : ℕ // n ≤ m}, max |μ₁ m.1| |μ₂ m.1|
    let SupJt : ℕ → Ω → ℝ := fun n ω ↦ ⨆ m : {m : ℕ // n ≤ m}, M_jt m.1 (G m.1 ω)
    let S_supJt : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
      Integrable (fun ω ↦ Real.exp ((SupJt n ω) ^ 2 / s ^ 2)) ℙ ∧
      (∫ ω : Ω, Real.exp ((SupJt n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
    (∀ {n : ℕ}, 2 ≤ n →
      BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ max |μ₁ m.1| |μ₂ m.1|) ∧
      (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ M_jt m.1 (G m.1 ω))) ∧
      AEStronglyMeasurable (SupJt n) ℙ) ∧
    (∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
      (S_supJt n).Nonempty ∧ BddBelow (S_supJt n) ∧
        sInf (S_supJt n) ≤
          2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
            SupMeanJt n / Real.sqrt (Real.log 2)) ∧
    Tendsto (fun n : ℕ ↦ sInf (S_supJt n)) atTop (nhds 0) ∧
    (∀ {M : ℝ}, 0 ≤ M →
      (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ Real.exp (M * (SupJt n ω) ^ 2)) ℙ) ∧
        Tendsto (fun n : ℕ ↦ ∫ ω : Ω, Real.exp (M * (SupJt n ω) ^ 2) ∂ℙ) atTop (nhds 1)) ∧
    (∀ {p : ℝ}, 1 ≤ p →
      (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ (SupJt n ω) ^ p) ℙ) ∧
        Tendsto (fun n : ℕ ↦ ∫ ω : Ω, (SupJt n ω) ^ p ∂ℙ) atTop (nhds 0)) := by
  intro X₁ X₂ μ₁ μ₂ M_jt SupMeanJt SupJt S_supJt
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have herr_mean_zero : Tendsto (fun m : ℕ ↦ max |μ₁ m| |μ₂ m|) atTop (nhds 0) := by
    simpa using hμ₁.abs.max hμ₂.abs
  obtain ⟨B_mean, hB_mean⟩ := herr_mean_zero.bddAbove_range
  obtain ⟨B_dbm, hB_dbm⟩ := hdelta_zero.bddAbove_range
  have hSupMeanJt_zero : Tendsto SupMeanJt atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro eps heps
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (herr_mean_zero.eventually (ge_mem_nhds (half_pos heps)))
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hnn : 0 ≤ SupMeanJt n := Real.iSup_nonneg fun _ ↦ le_trans (abs_nonneg _) (le_max_left _ _)
    have hle : SupMeanJt n ≤ eps / 2 := ciSup_le fun ⟨m, hmn⟩ ↦ hN₀ m (hn.trans hmn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith only [hle, heps]
  have hRegJt : ∀ {n : ℕ}, 2 ≤ n →
      BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ max |μ₁ m.1| |μ₂ m.1|) ∧
      (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ M_jt m.1 (G m.1 ω))) ∧
      AEStronglyMeasurable (SupJt n) ℙ ∧
      (∀ᵐ ω ∂ℙ, 0 ≤ SupJt n ω) := by
    intro n hn2
    have hBm_t : BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ max |μ₁ m.1| |μ₂ m.1|) :=
      ⟨B_mean, by rintro _ ⟨m, rfl⟩; exact hB_mean ⟨m.1, rfl⟩⟩
    have hae_b : ∀ᵐ ω ∂ℙ,
        BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ M_jt m.1 (G m.1 ω)) ∧
        0 ≤ SupJt n ω := by
      filter_upwards [hBdd_old hn2] with ω ⟨B₀, hB₀⟩
      have hb : BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ M_jt m.1 (G m.1 ω)) :=
        ⟨B₀ + B_dbm, by
          rintro _ ⟨m, rfl⟩
          exact (hle_old m.1 (G m.1 ω)).trans (add_le_add (hB₀ ⟨m, rfl⟩) (hB_dbm ⟨m.1, rfl⟩))⟩
      exact ⟨hb, (le_trans (abs_nonneg _) (le_max_left _ _)).trans (le_ciSup hb ⟨n, le_rfl⟩)⟩
    let fk : ℕ → Ω → ℝ := fun k ω ↦ M_jt (n + k) (G (n + k) ω)
    have hfk_aem : ∀ k : ℕ, AEMeasurable (fk k) ℙ := fun k ↦
      (measurable_of_finite (M_jt (n + k))).comp_aemeasurable
        (aemeasurable_of_map_eq_randomGraphMeasure (hMarg (n + k) (by omega)))
    let fk' : ℕ → Ω → ℝ := fun k ↦ (hfk_aem k).mk (fk k)
    have hfk'_meas : ∀ k : ℕ, Measurable (fk' k) := fun k ↦ (hfk_aem k).measurable_mk
    have hfk'_ae : ∀ᵐ ω ∂ℙ, ∀ k : ℕ, fk' k ω = fk k ω := ae_all_iff.mpr fun k ↦ (hfk_aem k).ae_eq_mk.symm
    let mk' : ℕ → Ω → ℝ := fun K ω ↦ prefixMax_v16 (fun k ↦ fk' k ω) K
    have hmk'_meas : ∀ K : ℕ, Measurable (mk' K) := fun K ↦ measurable_prefixMax_v16 hfk'_meas K
    have hlim : ∀ᵐ ω ∂ℙ, Tendsto (fun K ↦ mk' K ω) atTop (nhds (SupJt n ω)) := by
      filter_upwards [hae_b, hfk'_ae] with ω ⟨hBdd, _⟩ hEq
      have habs_k : ∀ k : ℕ, |fk' k ω| = fk k ω := fun k ↦ by
        rw [hEq k]; exact abs_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))
      have hle_s : ∀ K : ℕ, mk' K ω ≤ SupJt n ω := fun K ↦
        prefixMax_le_of_forall_v16 _ K fun j _ ↦ by
          rw [habs_k j]; exact le_ciSup hBdd (⟨n + j, Nat.le_add_right n j⟩ : {m : ℕ // n ≤ m})
      have hBddM : BddAbove (Set.range fun K : ℕ ↦ mk' K ω) := ⟨_, by rintro _ ⟨K, rfl⟩; exact hle_s K⟩
      have hsup_eq : SupJt n ω = ⨆ K : ℕ, mk' K ω := by
        apply le_antisymm
        · refine ciSup_le fun ⟨m, hmn⟩ ↦ ?_
          have h1 : fk (m - n) ω ≤ mk' (m - n) ω := by
            rw [← habs_k (m - n)]; exact abs_le_prefixMax_v16 (fun k ↦ fk' k ω) le_rfl
          dsimp [fk] at h1; rw [Nat.add_sub_of_le hmn] at h1
          exact h1.trans (le_ciSup hBddM (m - n))
        · exact ciSup_le hle_s
      rw [hsup_eq]; exact tendsto_atTop_ciSup (fun a b hab ↦ prefixMax_mono_v16 _ hab) hBddM
    exact ⟨hBm_t, hae_b.mono fun _ h ↦ h.1,
      aestronglyMeasurable_of_tendsto_ae atTop (fun K ↦ (hmk'_meas K).aestronglyMeasurable) hlim,
      hae_b.mono fun _ h ↦ h.2⟩
  have hpsi2_supJt : ∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
      (S_supJt n).Nonempty ∧ BddBelow (S_supJt n) ∧
        sInf (S_supJt n) ≤
          2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
            SupMeanJt n / Real.sqrt (Real.log 2) := by
    intro n hn12
    have hn2 : 2 ≤ n := by
      have hgt : (2 : ℝ) < (n : ℝ) := lt_of_lt_of_le
        (lt_trans (lt_trans (by norm_num) Real.exp_one_gt_d9) (Real.exp_lt_exp.mpr (by norm_num))) hn12
      have hlt : 2 < n := by exact_mod_cast hgt
      omega
    obtain ⟨hBm_jt, hBjt_ae, hAemJt, hnnJt_ae⟩ := hRegJt hn2
    obtain ⟨hBmc_ae, hAemMc, hSMc_ne, _, _, _, hSMc_ub⟩ :=
      centered_tilde_M_c_sup_orlicz_v16 c_chi c_zeta ℙ G hMarg hn12
    obtain ⟨hconst, hsubadd⟩ := orliczPsi2_const_and_add_le ℙ
    obtain ⟨hSm_ne, _, hSm_eq⟩ := hconst (SupMeanJt n)
    let M_c : ∀ m : ℕ, LabeledGraph m → ℝ := fun m H ↦ max |X₁ m H - μ₁ m| |X₂ m H - μ₂ m|
    let SupMc_fn : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, M_c m.1 (G m.1 ω)
    let C_fn : Ω → ℝ := fun _ ↦ SupMeanJt n
    have hSC_eq :
        {s : ℝ | 0 < s ∧ Integrable (fun ω ↦ Real.exp ((C_fn ω) ^ 2 / s ^ 2)) ℙ ∧
          (∫ ω, Real.exp ((C_fn ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2} =
        {s : ℝ | 0 < s ∧ (∫ _ : Ω, Real.exp ((SupMeanJt n) ^ 2 / s ^ 2) ∂ℙ) ≤ 2} := by
      ext s; simp only [Set.mem_setOf_eq, C_fn, integrable_const, true_and]
    obtain ⟨hSsum_ne, _, hSsum_le⟩ := hsubadd hAemMc aestronglyMeasurable_const
      hSMc_ne (by rwa [hSC_eq])
    rw [hSC_eq, hSm_eq, abs_of_nonneg
      (Real.iSup_nonneg fun _ ↦ le_trans (abs_nonneg _) (le_max_left _ _))] at hSsum_le
    have hdom_ae : ∀ᵐ ω ∂ℙ, SupJt n ω ≤ SupMc_fn ω + C_fn ω := by
      filter_upwards [hBjt_ae, hBmc_ae] with ω _ hBmc_ω
      refine ciSup_le fun m ↦ ?_
      have ht1 : |X₁ m.1 (G m.1 ω)| ≤ |X₁ m.1 (G m.1 ω) - μ₁ m.1| + |μ₁ m.1| := by
        simpa using abs_add_le (X₁ m.1 (G m.1 ω) - μ₁ m.1) (μ₁ m.1)
      have ht2 : |X₂ m.1 (G m.1 ω)| ≤ |X₂ m.1 (G m.1 ω) - μ₂ m.1| + |μ₂ m.1| := by
        simpa using abs_add_le (X₂ m.1 (G m.1 ω) - μ₂ m.1) (μ₂ m.1)
      have hle_m : M_jt m.1 (G m.1 ω) ≤ M_c m.1 (G m.1 ω) + max |μ₁ m.1| |μ₂ m.1| :=
        max_le (ht1.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
          (ht2.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
      exact hle_m.trans (add_le_add (le_ciSup hBmc_ω m) (le_ciSup hBm_jt m))
    have hsub_set :
        {s : ℝ | 0 < s ∧ Integrable (fun ω ↦ Real.exp ((SupMc_fn ω + C_fn ω) ^ 2 / s ^ 2)) ℙ ∧
          (∫ ω, Real.exp ((SupMc_fn ω + C_fn ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2} ⊆ S_supJt n := by
      rintro s ⟨hs_pos, hInt_sum, hle2_sum⟩
      have hexp_aem : AEStronglyMeasurable (fun ω ↦ Real.exp ((SupJt n ω) ^ 2 / s ^ 2)) ℙ :=
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (x ^ 2 / s ^ 2)).comp_aestronglyMeasurable hAemJt
      have hdom_exp : ∀ᵐ ω ∂ℙ,
          Real.exp ((SupJt n ω) ^ 2 / s ^ 2) ≤ Real.exp ((SupMc_fn ω + C_fn ω) ^ 2 / s ^ 2) := by
        filter_upwards [hnnJt_ae, hdom_ae] with ω hnn hle
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ hnn hle 2) (sq_nonneg s))
      have hInt0 : Integrable (fun ω ↦ Real.exp ((SupJt n ω) ^ 2 / s ^ 2)) ℙ :=
        hInt_sum.mono' hexp_aem
          (hdom_exp.mono fun _ h ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact h)
      exact ⟨hs_pos, hInt0, (integral_mono_ae hInt0 hInt_sum hdom_exp).trans hle2_sum⟩
    have hbdd0 : BddBelow (S_supJt n) := ⟨0, fun s hs ↦ hs.1.le⟩
    exact ⟨hSsum_ne.mono hsub_set, hbdd0,
      (csInf_le_csInf hbdd0 hSsum_ne hsub_set).trans (by linarith only [hSsum_le, hSMc_ub])⟩
  have hsInf_supJt_zero : Tendsto (fun n : ℕ ↦ sInf (S_supJt n)) atTop (nhds 0) := by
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
    have ht2 : Tendsto (fun n : ℕ ↦ SupMeanJt n / Real.sqrt (Real.log 2)) atTop (nhds 0) := by
      simpa using hSupMeanJt_zero.div_const (Real.sqrt (Real.log 2))
    have hsum := ht1.add ht2; rw [add_zero] at hsum
    set N12 : ℕ := Nat.ceil (Real.exp 12)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (by filter_upwards [eventually_ge_atTop N12] with n hn
          exact le_csInf (hpsi2_supJt ((Nat.le_ceil _).trans (by exact_mod_cast hn))).1 fun s hs ↦ hs.1.le)
      (by filter_upwards [eventually_ge_atTop N12] with n hn
          exact (hpsi2_supJt ((Nat.le_ceil _).trans (by exact_mod_cast hn))).2.2)
  set N12 : ℕ := max 2 (Nat.ceil (Real.exp 12))
  let Z_sup : ℕ → Ω → ℝ := fun k ↦ if N12 ≤ k then SupJt k else fun _ ↦ 0
  have hZ_aem : ∀ k : ℕ, AEStronglyMeasurable (Z_sup k) ℙ := fun k ↦ by
    dsimp [Z_sup]; split_ifs with hk
    · exact (hRegJt (le_trans (le_max_left _ _) hk)).2.2.1
    · exact aestronglyMeasurable_const
  have hZ_ne : ∀ᶠ k : ℕ in atTop,
      ({s : ℝ | 0 < s ∧ Integrable (fun ω ↦ Real.exp ((Z_sup k ω) ^ 2 / s ^ 2)) ℙ ∧
        (∫ ω, Real.exp ((Z_sup k ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}).Nonempty := by
    filter_upwards [eventually_ge_atTop N12] with k hk
    simp only [Z_sup, if_pos hk]
    exact (hpsi2_supJt ((Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hk))).1
  have hZ_psi2 : Tendsto (fun k : ℕ ↦
      sInf {s : ℝ | 0 < s ∧ Integrable (fun ω ↦ Real.exp ((Z_sup k ω) ^ 2 / s ^ 2)) ℙ ∧
        (∫ ω, Real.exp ((Z_sup k ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}) atTop (nhds 0) :=
    hsInf_supJt_zero.congr' (by filter_upwards [eventually_ge_atTop N12] with k hk; simp [Z_sup, S_supJt, hk])
  refine ⟨fun hn2 ↦ ⟨(hRegJt hn2).1, (hRegJt hn2).2.1, (hRegJt hn2).2.2.1⟩,
    hpsi2_supJt, hsInf_supJt_zero, ?_, ?_⟩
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
      exact hI.congr (by filter_upwards [(hRegJt (le_trans (le_max_left _ _) hk)).2.2.2] with ω hnn; rw [abs_of_nonneg hnn])
    · filter_upwards [eventually_ge_atTop N12] with k hk
      simp only [Z_sup, if_pos hk]
      exact integral_congr_ae (by filter_upwards [(hRegJt (le_trans (le_max_left _ _) hk)).2.2.2] with ω hnn; rw [abs_of_nonneg hnn])

private theorem abstract_compactUniform_2d_cgf_mgf_v16
    (X₁ X₂ : ∀ n : ℕ, LabeledGraph n → ℝ)
    (hcgf : ∀ {n : ℕ}, 2 ≤ n → ∀ s t : ℝ,
      let μ₁ : ℝ := ∫ H : LabeledGraph n, X₁ n H ∂randomGraphMeasure n
      let μ₂ : ℝ := ∫ H : LabeledGraph n, X₂ n H ∂randomGraphMeasure n
      0 ≤ Real.log (∫ G : LabeledGraph n,
          Real.exp (s * X₁ n G + t * X₂ n G) ∂randomGraphMeasure n) -
          (s * μ₁ + t * μ₂) ∧
        Real.log (∫ G : LabeledGraph n,
          Real.exp (s * X₁ n G + t * X₂ n G) ∂randomGraphMeasure n) -
          (s * μ₁ + t * μ₂) ≤
        (|s| + |t|) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ)))
    (hμ₁ : Tendsto (fun n : ℕ ↦ ∫ H : LabeledGraph n, X₁ n H ∂randomGraphMeasure n) atTop (nhds 0))
    (hμ₂ : Tendsto (fun n : ℕ ↦ ∫ H : LabeledGraph n, X₂ n H ∂randomGraphMeasure n) atTop (nhds 0))
    {T : ℝ} (hT : 0 ≤ T) :
    TendstoUniformlyOn
      (fun n (st : ℝ × ℝ) ↦
        Real.log (∫ G : LabeledGraph n,
          Real.exp (st.1 * X₁ n G + st.2 * X₂ n G) ∂randomGraphMeasure n))
      (fun _ ↦ 0) atTop (Set.Icc (-T) T ×ˢ Set.Icc (-T) T) ∧
    TendstoUniformlyOn
      (fun n (st : ℝ × ℝ) ↦
        ∫ G : LabeledGraph n,
          Real.exp (st.1 * X₁ n G + st.2 * X₂ n G) ∂randomGraphMeasure n)
      (fun _ ↦ 1) atTop (Set.Icc (-T) T ×ˢ Set.Icc (-T) T) ∧
    Tendsto
      (fun n : ℕ ↦ sSup ((fun st : ℝ × ℝ ↦
        |Real.log (∫ G : LabeledGraph n,
          Real.exp (st.1 * X₁ n G + st.2 * X₂ n G) ∂randomGraphMeasure n)|) ''
        (Set.Icc (-T) T ×ˢ Set.Icc (-T) T)))
      atTop (nhds 0) ∧
    Tendsto
      (fun n : ℕ ↦ sSup ((fun st : ℝ × ℝ ↦
        |(∫ G : LabeledGraph n,
          Real.exp (st.1 * X₁ n G + st.2 * X₂ n G) ∂randomGraphMeasure n) - 1|) ''
        (Set.Icc (-T) T ×ˢ Set.Icc (-T) T)))
      atTop (nhds 0) := by
  let μ₁ : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X₁ n H ∂randomGraphMeasure n
  let μ₂ : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X₂ n H ∂randomGraphMeasure n
  set K2 : Set (ℝ × ℝ) := Set.Icc (-T) T ×ˢ Set.Icc (-T) T
  have hK2_ne : K2.Nonempty := ⟨(0, 0), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hK2_comp : IsCompact K2 := isCompact_Icc.prod isCompact_Icc
  let err2d : ℕ → ℝ := fun n ↦
    T * (|μ₁ n| + |μ₂ n|) + T ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (2 * (n : ℝ))
  have herr_lim : Tendsto err2d atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ T * (|μ₁ n| + |μ₂ n|)) atTop (nhds 0) := by
      simpa using (hμ₁.abs.add hμ₂.abs).const_mul T
    have h2 : Tendsto (fun n : ℕ ↦ T ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (2 * (n : ℝ)))
        atTop (nhds 0) := by
      have ho : (fun x : ℝ ↦ (Real.log x) ^ ((6 : ℕ) : ℝ)) =o[atTop] (fun x : ℝ ↦ x ^ (1 : ℝ)) :=
        isLittleO_log_rpow_rpow_atTop ((6 : ℕ) : ℝ) zero_lt_one
      have h0 := ((ho.comp_tendsto tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero).const_mul
        (T ^ 2 / (2 * (Real.log 2) ^ 6))
      rw [mul_zero] at h0
      refine h0.congr fun n ↦ ?_
      change (T ^ 2 / (2 * (Real.log 2) ^ 6)) *
          ((Real.log (n : ℝ)) ^ ((6 : ℕ) : ℝ) / (n : ℝ) ^ (1 : ℝ)) = _
      rw [Real.rpow_natCast, Real.rpow_one, Real.logb, div_pow]; ring
    simpa using h1.add h2
  have hcgf_pt : ∀ {n : ℕ}, 2 ≤ n → ∀ st ∈ K2,
      |Real.log (∫ G : LabeledGraph n,
          Real.exp (st.1 * X₁ n G + st.2 * X₂ n G) ∂randomGraphMeasure n)| ≤
        err2d n := by
    intro n hn2 st ⟨hs, ht⟩
    have hs_abs : |st.1| ≤ T := abs_le.mpr hs
    have ht_abs : |st.2| ≤ T := abs_le.mpr ht
    have hst_sq : (|st.1| + |st.2|) ^ 2 ≤ 4 * T ^ 2 := by
      calc (|st.1| + |st.2|) ^ 2 ≤ (2 * T) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = 4 * T ^ 2 := by ring
    obtain ⟨hlo, hhi⟩ := hcgf hn2 st.1 st.2
    have hlin_abs : |st.1 * μ₁ n + st.2 * μ₂ n| ≤ T * (|μ₁ n| + |μ₂ n|) := by
      calc |st.1 * μ₁ n + st.2 * μ₂ n|
          ≤ |st.1 * μ₁ n| + |st.2 * μ₂ n| := abs_add_le _ _
        _ = |st.1| * |μ₁ n| + |st.2| * |μ₂ n| := by rw [abs_mul, abs_mul]
        _ ≤ T * |μ₁ n| + T * |μ₂ n| := add_le_add
              (mul_le_mul_of_nonneg_right hs_abs (abs_nonneg _))
              (mul_le_mul_of_nonneg_right ht_abs (abs_nonneg _))
        _ = T * (|μ₁ n| + |μ₂ n|) := by ring
    have hquad : (|st.1| + |st.2|) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ)) ≤
        T ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (2 * (n : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      calc (|st.1| + |st.2|) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ))
          ≤ (4 * T ^ 2) * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hst_sq (by positivity)) (by positivity)
        _ = T ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (2 * (n : ℝ)) := by field_simp [hn_pos.ne']; ring
    obtain ⟨hlin_lo, hlin_hi⟩ := abs_le.mp hlin_abs
    have hq_nn : 0 ≤ T ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (2 * (n : ℝ)) := by positivity
    dsimp [err2d]
    exact abs_le.mpr ⟨by linarith only [hlo, hlin_lo, hq_nn], by linarith only [hhi, hlin_hi, hquad]⟩
  have habs_exp_le : ∀ {x : ℝ}, |x| ≤ 1 → |Real.exp x - 1| ≤ Real.exp 1 * |x| := by
    intro x hx
    have hx_bds := abs_le.mp hx
    rcases le_total 0 x with hnn | hnp
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hnn)), abs_of_nonneg hnn]
      have h1 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
      rw [show Real.exp x - 1 = Real.exp x * (1 - Real.exp (-x)) by
        rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]]
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx_bds.2) hnn)
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hnp)), abs_of_nonpos hnp, neg_sub]
      have h1 : 1 - Real.exp x ≤ -x := by linarith [Real.add_one_le_exp x]
      exact h1.trans ((by linarith : -x = 1 * (-x)).le.trans
        (mul_le_mul_of_nonneg_right (Real.one_le_exp zero_le_one) (by linarith)))
  have hmgf_pt : ∀ {n : ℕ}, 2 ≤ n → err2d n ≤ 1 → ∀ st ∈ K2,
      |(∫ G : LabeledGraph n,
          Real.exp (st.1 * X₁ n G + st.2 * X₂ n G) ∂randomGraphMeasure n) - 1| ≤
        Real.exp 1 * err2d n := by
    intro n hn2 herr1 st hst
    have hc := hcgf_pt hn2 st hst
    rw [← Real.exp_log (finiteGraph_mgf_pos_v16 n _)]
    exact (habs_exp_le (hc.trans herr1)).trans
      (mul_le_mul_of_nonneg_left hc (Real.exp_pos 1).le)
  have hcont_mgf : ∀ n : ℕ, Continuous (fun st : ℝ × ℝ ↦
      ∫ G : LabeledGraph n,
        Real.exp (st.1 * X₁ n G + st.2 * X₂ n G) ∂randomGraphMeasure n) := by
    intro n
    simp_rw [integral_fintype Integrable.of_finite, smul_eq_mul]
    exact continuous_finsetSum _ fun G _ ↦ continuous_const.mul (by fun_prop)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro eps heps
    filter_upwards [eventually_ge_atTop 2, herr_lim.eventually (gt_mem_nhds heps)] with
      n hn2 herr_n st hst
    rw [Real.dist_eq, zero_sub, abs_neg]
    exact (hcgf_pt hn2 st hst).trans_lt herr_n
  · rw [Metric.tendstoUniformlyOn_iff]
    intro eps heps
    have heps' : 0 < min 1 (eps / (2 * Real.exp 1)) := lt_min zero_lt_one (by positivity)
    filter_upwards [eventually_ge_atTop 2, herr_lim.eventually (gt_mem_nhds heps')] with
      n hn2 herr_n st hst
    rw [Real.dist_eq, abs_sub_comm]
    have h1 : err2d n ≤ 1 := herr_n.le.trans (min_le_left _ _)
    have h2 : err2d n < eps / (2 * Real.exp 1) := herr_n.trans_le (min_le_right _ _)
    have hm := mul_lt_mul_of_pos_left h2 (Real.exp_pos 1)
    have hc : Real.exp 1 * (eps / (2 * Real.exp 1)) = eps / 2 := by field_simp [(Real.exp_pos 1).ne']
    exact (hmgf_pt hn2 h1 st hst).trans_lt (by linarith only [hm, hc, heps])
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_lim
      (Eventually.of_forall fun n ↦
        (abs_nonneg _).trans (le_csSup
          ((hK2_comp.image (continuous_abs.comp ((hcont_mgf n).log fun st ↦ (finiteGraph_mgf_pos_v16 n _).ne'))).bddAbove)
          ⟨(0, 0), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩))
      (by filter_upwards [eventually_ge_atTop 2] with n hn2
          exact csSup_le (hK2_ne.image _) (by rintro _ ⟨st, hst, rfl⟩; exact hcgf_pt hn2 st hst))
  · have herr_e : Tendsto (fun n : ℕ ↦ Real.exp 1 * err2d n) atTop (nhds 0) := by
      simpa using herr_lim.const_mul (Real.exp 1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_e
      (Eventually.of_forall fun n ↦
        (abs_nonneg _).trans (le_csSup
          ((hK2_comp.image (continuous_abs.comp ((hcont_mgf n).sub continuous_const))).bddAbove)
          ⟨(0, 0), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩))
      (by filter_upwards [eventually_ge_atTop 2, herr_lim.eventually (ge_mem_nhds zero_lt_one)] with
            n hn2 herr1
          exact csSup_le (hK2_ne.image _) (by rintro _ ⟨st, hst, rfl⟩; exact hmgf_pt hn2 herr1 st hst))

private theorem abstract_single_coord_part_iii_v16.{u₂, u₄}
    (X_old X : ∀ n : ℕ, LabeledGraph n → ℝ)
    (Delta : ℕ → ℝ)
    (hshift : ∀ n : ℕ, ∀ G : LabeledGraph n, X n G = X_old n G + Delta n)
    (hDelta : Tendsto Delta atTop (nhds 0))
    (hμ : Tendsto (fun n : ℕ ↦ ∫ H : LabeledGraph n, X n H ∂randomGraphMeasure n) atTop (nhds 0))
    (hpsi2_c : ∀ {n : ℕ}, 2 ≤ n →
      let μ_n : ℝ := ∫ H : LabeledGraph n, X n H ∂randomGraphMeasure n
      let S_Xc : Set ℝ := {s : ℝ | 0 < s ∧
        (∫ G : LabeledGraph n, Real.exp ((X n G - μ_n) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
      S_Xc.Nonempty ∧ BddBelow S_Xc ∧
        sInf S_Xc ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ))
    (hsup_c_u4 : ∀ {Ω : Type u₄} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
      (G : ∀ m : ℕ, Ω → LabeledGraph m),
      (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
      ∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
        let μ_fn : ℕ → ℝ := fun m ↦ ∫ H : LabeledGraph m, X m H ∂randomGraphMeasure m
        let SupXc : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X m.1 (G m.1 ω) - μ_fn m.1|
        let S_supXc : Set ℝ := {s : ℝ | 0 < s ∧
          Integrable (fun ω ↦ Real.exp ((SupXc ω) ^ 2 / s ^ 2)) ℙ ∧
          (∫ ω : Ω, Real.exp ((SupXc ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
        (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X m.1 (G m.1 ω) - μ_fn m.1|)) ∧
          AEStronglyMeasurable SupXc ℙ ∧
          S_supXc.Nonempty ∧ BddBelow S_supXc ∧
          sInf S_supXc ≤ 2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))
    (htail_old : ∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ᶠ n : ℕ in atTop,
        (randomGraphMeasure n).real {G : LabeledGraph n | eps < |X_old n G|} ≤
          2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6))
    (hunion_old : ∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ N : ℕ,
        ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
          (G : ∀ m : ℕ, Ω → LabeledGraph m),
          (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
          ∀ n ≥ N,
            ℙ.real {ω : Ω | ∃ m ≥ n, eps < |X_old m (G m ω)|} ≤
              2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) :
    let μ : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X n H ∂randomGraphMeasure n
    let S_X0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
      (∫ G : LabeledGraph n, Real.exp ((X n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
    (∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ᶠ n : ℕ in atTop,
        (randomGraphMeasure n).real {G : LabeledGraph n | eps < |X n G|} ≤
          2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
    (∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ N : ℕ,
        ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
          (G : ∀ m : ℕ, Ω → LabeledGraph m),
          (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
          ∀ n ≥ N,
            ℙ.real {ω : Ω | ∃ m ≥ n, eps < |X m (G m ω)|} ≤
              2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
    (∀ {n : ℕ}, 2 ≤ n →
      (S_X0 n).Nonempty ∧ BddBelow (S_X0 n) ∧
        sInf (S_X0 n) ≤
          Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
            |μ n| / Real.sqrt (Real.log 2)) ∧
    Tendsto (fun n : ℕ ↦ sInf (S_X0 n)) atTop (nhds 0) ∧
    (∀ {Ω : Type u₄} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
      (G : ∀ m : ℕ, Ω → LabeledGraph m),
      (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
      let SupMeanX : ℕ → ℝ := fun n ↦ ⨆ m : {m : ℕ // n ≤ m}, |μ m.1|
      let SupX0 : ℕ → Ω → ℝ := fun n ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X m.1 (G m.1 ω)|
      let S_supX0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
        Integrable (fun ω ↦ Real.exp ((SupX0 n ω) ^ 2 / s ^ 2)) ℙ ∧
        (∫ ω : Ω, Real.exp ((SupX0 n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
      (∀ {n : ℕ}, 2 ≤ n →
        BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |μ m.1|) ∧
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
      Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, Real.exp (M * (X n G) ^ 2) ∂randomGraphMeasure n)
        atTop (nhds 1)) ∧
    (∀ {p : ℝ}, 1 ≤ p →
      Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, |X n G| ^ p ∂randomGraphMeasure n)
        atTop (nhds 0)) := by
  intro μ S_X0
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hDelta_abs_zero : Tendsto (fun n : ℕ ↦ |Delta n|) atTop (nhds 0) := by simpa using hDelta.abs
  have habs_le : ∀ n : ℕ, ∀ G : LabeledGraph n, |X n G| ≤ |X_old n G| + |Delta n| := fun n G ↦ by
    rw [hshift n G]; exact abs_add_le _ _
  -- 1. Factor-`2` single-`n` tail:
  have htail : ∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ᶠ n : ℕ in atTop,
        (randomGraphMeasure n).real {G : LabeledGraph n | eps < |X n G|} ≤
          2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) := by
    intro eps ϑ heps hϑ
    set ϑ' : ℝ := (1 + ϑ) / 2
    have hϑ'_mem : ϑ' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [ϑ']; linarith [hϑ.1], by dsimp [ϑ']; linarith [hϑ.2]⟩
    set eps' : ℝ := (ϑ / ϑ') * eps
    have heps'_pos : 0 < eps' := mul_pos (div_pos hϑ.1 hϑ'_mem.1) heps
    have hgap_pos : 0 < eps - eps' := by
      have hlt : ϑ / ϑ' < 1 := (div_lt_one hϑ'_mem.1).mpr (by dsimp [ϑ']; linarith [hϑ.2])
      have hm := mul_lt_mul_of_pos_right hlt heps
      dsimp [eps']; linarith only [hm]
    filter_upwards [htail_old heps'_pos hϑ'_mem,
      hDelta_abs_zero.eventually (ge_mem_nhds hgap_pos)] with n ht_n hd_n
    have hsub : {G : LabeledGraph n | eps < |X n G|} ⊆ {G : LabeledGraph n | eps' < |X_old n G|} :=
      fun G hG ↦ by
        rw [Set.mem_setOf_eq] at hG ⊢
        have hb := habs_le n G
        linarith only [hG, hb, hd_n]
    have hexp_eq : -2 * ϑ' ^ 2 * eps' ^ 2 * (n : ℝ) = -2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) := by
      dsimp [eps']; field_simp [hϑ'_mem.1.ne']
    rw [← hexp_eq]
    exact (measureReal_mono hsub).trans ht_n
  -- 2. Factor-`2` coupling-uniform tail-union:
  have hunion : ∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ N : ℕ,
        ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
          (G : ∀ m : ℕ, Ω → LabeledGraph m),
          (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
          ∀ n ≥ N,
            ℙ.real {ω : Ω | ∃ m ≥ n, eps < |X m (G m ω)|} ≤
              2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) := by
    intro eps ϑ heps hϑ
    set ϑ' : ℝ := (1 + ϑ) / 2
    have hϑ'_mem : ϑ' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [ϑ']; linarith [hϑ.1], by dsimp [ϑ']; linarith [hϑ.2]⟩
    set eps' : ℝ := (ϑ / ϑ') * eps
    have heps'_pos : 0 < eps' := mul_pos (div_pos hϑ.1 hϑ'_mem.1) heps
    have hgap_pos : 0 < eps - eps' := by
      have hlt : ϑ / ϑ' < 1 := (div_lt_one hϑ'_mem.1).mpr (by dsimp [ϑ']; linarith [hϑ.2])
      have hm := mul_lt_mul_of_pos_right hlt heps
      dsimp [eps']; linarith only [hm]
    obtain ⟨N₁, hN₁⟩ := hunion_old heps'_pos hϑ'_mem
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hDelta_abs_zero.eventually (ge_mem_nhds hgap_pos))
    refine ⟨max N₁ N₂, ?_⟩
    intro Ω _ ℙ _ G hMarg n hn
    have hsub : {ω : Ω | ∃ m ≥ n, eps < |X m (G m ω)|} ⊆ {ω : Ω | ∃ m ≥ n, eps' < |X_old m (G m ω)|} := by
      rintro ω ⟨m, hmn, hm⟩
      refine ⟨m, hmn, ?_⟩
      have hb := habs_le m (G m ω)
      have hd := hN₂ m (le_trans (le_trans (le_max_right _ _) hn) hmn)
      linarith only [hm, hb, hd]
    have hexp_eq : -2 * ϑ' ^ 2 * eps' ^ 2 * (n : ℝ) = -2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) := by
      dsimp [eps']; field_simp [hϑ'_mem.1.ne']
    rw [← hexp_eq]
    exact (measureReal_mono hsub).trans (hN₁ ℙ G hMarg n (le_trans (le_max_left _ _) hn))
  -- 3. Single-`n` uncentered Orlicz `ψ₂` and moments:
  have hpsi2_X0 : ∀ {n : ℕ}, 2 ≤ n →
      (S_X0 n).Nonempty ∧ BddBelow (S_X0 n) ∧
        sInf (S_X0 n) ≤
          Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
            |μ n| / Real.sqrt (Real.log 2) := by
    intro n hn2
    obtain ⟨hconst, hsubadd⟩ := orliczPsi2_const_and_add_le (randomGraphMeasure n)
    obtain ⟨hSXc_ne, _, hSXc_ub⟩ := hpsi2_c hn2
    obtain ⟨hSm_ne, _, hSm_eq⟩ := hconst |μ n|
    let Xc_fn : LabeledGraph n → ℝ := fun G ↦ |X n G - μ n|
    let C_fn : LabeledGraph n → ℝ := fun _ ↦ |μ n|
    have hSXc_eq :
        {s : ℝ | 0 < s ∧ Integrable (fun G ↦ Real.exp ((Xc_fn G) ^ 2 / s ^ 2)) (randomGraphMeasure n) ∧
          (∫ G, Real.exp ((Xc_fn G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} =
        {s : ℝ | 0 < s ∧ (∫ G, Real.exp ((X n G - μ n) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} := by
      ext s; simp only [Xc_fn, sq_abs, Set.mem_setOf_eq, Integrable.of_finite, true_and]
    have hSC_eq :
        {s : ℝ | 0 < s ∧ Integrable (fun G ↦ Real.exp ((C_fn G) ^ 2 / s ^ 2)) (randomGraphMeasure n) ∧
          (∫ G, Real.exp ((C_fn G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} =
        {s : ℝ | 0 < s ∧ (∫ _ : LabeledGraph n, Real.exp (|μ n| ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} := by
      ext s; simp only [Set.mem_setOf_eq, C_fn, Integrable.of_finite, true_and]
    obtain ⟨hSsum_ne, _, hSsum_le⟩ := hsubadd
      (Integrable.of_finite : Integrable Xc_fn (randomGraphMeasure n)).aestronglyMeasurable
      aestronglyMeasurable_const (by rwa [hSXc_eq]) (by rwa [hSC_eq])
    rw [hSXc_eq, hSC_eq, hSm_eq, abs_abs] at hSsum_le
    have hsub_X0 :
        {s : ℝ | 0 < s ∧ Integrable (fun G ↦ Real.exp ((Xc_fn G + C_fn G) ^ 2 / s ^ 2))
            (randomGraphMeasure n) ∧
          (∫ G, Real.exp ((Xc_fn G + C_fn G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} ⊆ S_X0 n := by
      rintro s ⟨hs_pos, _, hle2⟩
      refine ⟨hs_pos, (integral_mono Integrable.of_finite Integrable.of_finite fun G ↦ ?_).trans hle2⟩
      dsimp only [Xc_fn, C_fn]
      have htri : |X n G| ≤ |X n G - μ n| + |μ n| := by simpa using abs_add_le (X n G - μ n) (μ n)
      have hsq : (X n G) ^ 2 ≤ (|X n G - μ n| + |μ n|) ^ 2 := by
        rw [← sq_abs (X n G)]; exact pow_le_pow_left₀ (abs_nonneg _) htri 2
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hsq (sq_nonneg s))
    have hbdd_X0 : BddBelow (S_X0 n) := ⟨0, fun s hs ↦ hs.1.le⟩
    exact ⟨hSsum_ne.mono hsub_X0, hbdd_X0,
      (csInf_le_csInf hbdd_X0 hSsum_ne hsub_X0).trans (by linarith only [hSsum_le, hSXc_ub])⟩
  have hpsi2_X0_zero : Tendsto (fun n : ℕ ↦ sInf (S_X0 n)) atTop (nhds 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦
        Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
      have ho : (fun x : ℝ ↦ (Real.log x) ^ ((3 : ℕ) : ℝ)) =o[atTop] (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) :=
        isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ) (by norm_num)
      have h0 := ((ho.comp_tendsto tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero).const_mul
        (Real.sqrt (2 / 3) / (Real.log 2) ^ 3)
      rw [mul_zero] at h0
      refine h0.congr fun n ↦ ?_
      change (Real.sqrt (2 / 3) / (Real.log 2) ^ 3) *
          ((Real.log (n : ℝ)) ^ ((3 : ℕ) : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) = _
      rw [Real.rpow_natCast, Real.logb, div_pow, ← Real.sqrt_eq_rpow]; ring
    have ht2 : Tendsto (fun n : ℕ ↦ |μ n| / Real.sqrt (Real.log 2)) atTop (nhds 0) := by
      simpa using hμ.abs.div_const (Real.sqrt (Real.log 2))
    have hsum := ht1.add ht2; rw [add_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (by filter_upwards [eventually_ge_atTop 2] with n hn2
          exact le_csInf (hpsi2_X0 hn2).1 fun s hs ↦ hs.1.le)
      (by filter_upwards [eventually_ge_atTop 2] with n hn2; exact (hpsi2_X0 hn2).2.2)
  have hS_X0_int : ∀ n : ℕ,
      {s : ℝ | 0 < s ∧
        Integrable (fun G : LabeledGraph n ↦ Real.exp ((X n G) ^ 2 / s ^ 2)) (randomGraphMeasure n) ∧
        (∫ G : LabeledGraph n, Real.exp ((X n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} =
      S_X0 n := fun n ↦ by
    ext s; simp only [S_X0, Set.mem_setOf_eq, Integrable.of_finite, true_and]
  have hsqExp_X0 : ∀ {M : ℝ}, 0 ≤ M →
      Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, Real.exp (M * (X n G) ^ 2) ∂randomGraphMeasure n)
        atTop (nhds 1) := fun hM ↦
    (tendsto_sqExpMoment_one_of_orliczPsi2_tendsto_zero
      (Ω := fun n ↦ LabeledGraph n) (ℙ := fun n ↦ randomGraphMeasure n) (Z := X)
      (fun n ↦ (Integrable.of_finite : Integrable (X n) (randomGraphMeasure n)).aestronglyMeasurable)
      (by filter_upwards [eventually_ge_atTop 2] with n hn2; rw [hS_X0_int n]; exact (hpsi2_X0 hn2).1)
      (by simpa only [hS_X0_int] using hpsi2_X0_zero) hM).2
  have hlp_X0 : ∀ {p : ℝ}, 1 ≤ p →
      Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, |X n G| ^ p ∂randomGraphMeasure n)
        atTop (nhds 0) := fun hp ↦
    (tendsto_lp_zero_of_orliczPsi2_tendsto_zero
      (Ω := fun n ↦ LabeledGraph n) (ℙ := fun n ↦ randomGraphMeasure n) (Z := X)
      (fun n ↦ (Integrable.of_finite : Integrable (X n) (randomGraphMeasure n)).aestronglyMeasurable)
      (by filter_upwards [eventually_ge_atTop 2] with n hn2; rw [hS_X0_int n]; exact (hpsi2_X0 hn2).1)
      (by simpa only [hS_X0_int] using hpsi2_X0_zero) hp).2
  -- 4. Coupling-uniform running-supremum `SupX0` (`u₄`):
  refine ⟨htail, hunion, hpsi2_X0, hpsi2_X0_zero, ?_, hsqExp_X0, hlp_X0⟩
  intro Ω _ ℙ _ G hMarg SupMeanX SupX0 S_supX0
  have herr_zero : Tendsto (fun m : ℕ ↦ |μ m|) atTop (nhds 0) := by simpa using hμ.abs
  obtain ⟨B_mean, hB_mean⟩ := herr_zero.bddAbove_range
  have hSupMean_zero : Tendsto SupMeanX atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro eps heps
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (herr_zero.eventually (ge_mem_nhds (half_pos heps)))
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hnn : 0 ≤ SupMeanX n := Real.iSup_nonneg fun _ ↦ abs_nonneg _
    have hle : SupMeanX n ≤ eps / 2 := ciSup_le fun ⟨m, hmn⟩ ↦ hN₀ m (hn.trans hmn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith only [hle, heps]
  have hRegX0 : ∀ {n : ℕ}, 2 ≤ n →
      BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |μ m.1|) ∧
      (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X m.1 (G m.1 ω)|)) ∧
      AEStronglyMeasurable (SupX0 n) ℙ ∧
      (∀ᵐ ω ∂ℙ, 0 ≤ SupX0 n ω) := by
    intro n hn2
    have hBm : BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |μ m.1|) :=
      ⟨B_mean, by rintro _ ⟨m, rfl⟩; exact hB_mean ⟨m.1, rfl⟩⟩
    set N_big : ℕ := max n (Nat.ceil (Real.exp 12))
    have hN_12 : Real.exp 12 ≤ (N_big : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right n _)
    obtain ⟨hae_bddN, _, _, _, _⟩ := hsup_c_u4 ℙ G hMarg hN_12
    have hae_bdd_c : ∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X m.1 (G m.1 ω) - μ m.1|) := by
      filter_upwards [hae_bddN] with ω ⟨BN, hBN⟩
      refine ⟨max BN (prefixMax_v16 (fun k ↦ X (n + k) (G (n + k) ω) - μ (n + k)) (N_big - n)), ?_⟩
      rintro _ ⟨⟨m, hmn⟩, rfl⟩
      by_cases hmN : m ≤ N_big
      · have h1 := abs_le_prefixMax_v16 (fun k ↦ X (n + k) (G (n + k) ω) - μ (n + k))
          (show m - n ≤ N_big - n by omega)
        rw [Nat.add_sub_of_le hmn] at h1
        exact h1.trans (le_max_right _ _)
      · exact (hBN ⟨⟨m, by omega⟩, rfl⟩).trans (le_max_left _ _)
    have hae_b : ∀ᵐ ω ∂ℙ,
        BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X m.1 (G m.1 ω)|) ∧ 0 ≤ SupX0 n ω := by
      filter_upwards [hae_bdd_c] with ω ⟨Bc, hBc⟩
      have hb : BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X m.1 (G m.1 ω)|) :=
        ⟨Bc + B_mean, by
          rintro _ ⟨m, rfl⟩
          have htri : |X m.1 (G m.1 ω)| ≤ |X m.1 (G m.1 ω) - μ m.1| + |μ m.1| := by
            simpa using abs_add_le (X m.1 (G m.1 ω) - μ m.1) (μ m.1)
          exact htri.trans (add_le_add (hBc ⟨m, rfl⟩) (hB_mean ⟨m.1, rfl⟩))⟩
      exact ⟨hb, (abs_nonneg _).trans (le_ciSup hb ⟨n, le_rfl⟩)⟩
    let fk : ℕ → Ω → ℝ := fun k ω ↦ |X (n + k) (G (n + k) ω)|
    have hfk_aem : ∀ k : ℕ, AEMeasurable (fk k) ℙ := fun k ↦
      (measurable_of_finite (fun H : LabeledGraph (n + k) ↦ |X (n + k) H|)).comp_aemeasurable
        (aemeasurable_of_map_eq_randomGraphMeasure (hMarg (n + k) (by omega)))
    let fk' : ℕ → Ω → ℝ := fun k ↦ (hfk_aem k).mk (fk k)
    have hfk'_meas : ∀ k : ℕ, Measurable (fk' k) := fun k ↦ (hfk_aem k).measurable_mk
    have hfk'_ae : ∀ᵐ ω ∂ℙ, ∀ k : ℕ, fk' k ω = fk k ω := ae_all_iff.mpr fun k ↦ (hfk_aem k).ae_eq_mk.symm
    let mk' : ℕ → Ω → ℝ := fun K ω ↦ prefixMax_v16 (fun k ↦ fk' k ω) K
    have hmk'_meas : ∀ K : ℕ, Measurable (mk' K) := fun K ↦ measurable_prefixMax_v16 hfk'_meas K
    have hlim : ∀ᵐ ω ∂ℙ, Tendsto (fun K ↦ mk' K ω) atTop (nhds (SupX0 n ω)) := by
      filter_upwards [hae_b, hfk'_ae] with ω ⟨hBdd, _⟩ hEq
      have habs_k : ∀ k : ℕ, |fk' k ω| = fk k ω := fun k ↦ by
        rw [hEq k]; exact abs_of_nonneg (abs_nonneg _)
      have hle_s : ∀ K : ℕ, mk' K ω ≤ SupX0 n ω := fun K ↦
        prefixMax_le_of_forall_v16 _ K fun j _ ↦ by
          rw [habs_k j]; exact le_ciSup hBdd (⟨n + j, Nat.le_add_right n j⟩ : {m : ℕ // n ≤ m})
      have hBddM : BddAbove (Set.range fun K : ℕ ↦ mk' K ω) := ⟨_, by rintro _ ⟨K, rfl⟩; exact hle_s K⟩
      have hsup_eq : SupX0 n ω = ⨆ K : ℕ, mk' K ω := by
        apply le_antisymm
        · refine ciSup_le fun ⟨m, hmn⟩ ↦ ?_
          have h1 : fk (m - n) ω ≤ mk' (m - n) ω := by
            rw [← habs_k (m - n)]; exact abs_le_prefixMax_v16 (fun k ↦ fk' k ω) le_rfl
          dsimp [fk] at h1; rw [Nat.add_sub_of_le hmn] at h1
          exact h1.trans (le_ciSup hBddM (m - n))
        · exact ciSup_le hle_s
      rw [hsup_eq]; exact tendsto_atTop_ciSup (fun a b hab ↦ prefixMax_mono_v16 _ hab) hBddM
    exact ⟨hBm, hae_b.mono fun _ h ↦ h.1,
      aestronglyMeasurable_of_tendsto_ae atTop (fun K ↦ (hmk'_meas K).aestronglyMeasurable) hlim,
      hae_b.mono fun _ h ↦ h.2⟩
  have hpsi2_supX0 : ∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
      (S_supX0 n).Nonempty ∧ BddBelow (S_supX0 n) ∧
        sInf (S_supX0 n) ≤
          2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
            SupMeanX n / Real.sqrt (Real.log 2) := by
    intro n hn12
    have hn2 : 2 ≤ n := by
      have hgt : (2 : ℝ) < (n : ℝ) := lt_of_lt_of_le
        (lt_trans (lt_trans (by norm_num) Real.exp_one_gt_d9) (Real.exp_lt_exp.mpr (by norm_num))) hn12
      have hlt : 2 < n := by exact_mod_cast hgt
      omega
    obtain ⟨hBm, hBx_ae, hAemX0, hnnX0_ae⟩ := hRegX0 hn2
    obtain ⟨hBxc_ae, hAemXc, hSXc_ne, _, hSXc_ub⟩ := hsup_c_u4 ℙ G hMarg hn12
    obtain ⟨hconst, hsubadd⟩ := orliczPsi2_const_and_add_le ℙ
    obtain ⟨hSm_ne, _, hSm_eq⟩ := hconst (SupMeanX n)
    let SupXc_fn : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X m.1 (G m.1 ω) - μ m.1|
    let C_fn : Ω → ℝ := fun _ ↦ SupMeanX n
    have hSC_eq :
        {s : ℝ | 0 < s ∧ Integrable (fun ω ↦ Real.exp ((C_fn ω) ^ 2 / s ^ 2)) ℙ ∧
          (∫ ω, Real.exp ((C_fn ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2} =
        {s : ℝ | 0 < s ∧ (∫ _ : Ω, Real.exp ((SupMeanX n) ^ 2 / s ^ 2) ∂ℙ) ≤ 2} := by
      ext s; simp only [Set.mem_setOf_eq, C_fn, integrable_const, true_and]
    obtain ⟨hSsum_ne, _, hSsum_le⟩ := hsubadd hAemXc aestronglyMeasurable_const
      hSXc_ne (by rwa [hSC_eq])
    rw [hSC_eq, hSm_eq, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)] at hSsum_le
    have hdom_ae : ∀ᵐ ω ∂ℙ, SupX0 n ω ≤ SupXc_fn ω + C_fn ω := by
      filter_upwards [hBx_ae, hBxc_ae] with ω _ hBxc_ω
      refine ciSup_le fun m ↦ ?_
      have ht : |X m.1 (G m.1 ω)| ≤ |X m.1 (G m.1 ω) - μ m.1| + |μ m.1| := by
        simpa using abs_add_le (X m.1 (G m.1 ω) - μ m.1) (μ m.1)
      exact ht.trans (add_le_add (le_ciSup hBxc_ω m) (le_ciSup hBm m))
    have hsub_set :
        {s : ℝ | 0 < s ∧ Integrable (fun ω ↦ Real.exp ((SupXc_fn ω + C_fn ω) ^ 2 / s ^ 2)) ℙ ∧
          (∫ ω, Real.exp ((SupXc_fn ω + C_fn ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2} ⊆ S_supX0 n := by
      rintro s ⟨hs_pos, hInt_sum, hle2_sum⟩
      have hexp_aem : AEStronglyMeasurable (fun ω ↦ Real.exp ((SupX0 n ω) ^ 2 / s ^ 2)) ℙ :=
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (x ^ 2 / s ^ 2)).comp_aestronglyMeasurable hAemX0
      have hdom_exp : ∀ᵐ ω ∂ℙ,
          Real.exp ((SupX0 n ω) ^ 2 / s ^ 2) ≤ Real.exp ((SupXc_fn ω + C_fn ω) ^ 2 / s ^ 2) := by
        filter_upwards [hnnX0_ae, hdom_ae] with ω hnn hle
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ hnn hle 2) (sq_nonneg s))
      have hInt0 : Integrable (fun ω ↦ Real.exp ((SupX0 n ω) ^ 2 / s ^ 2)) ℙ :=
        hInt_sum.mono' hexp_aem
          (hdom_exp.mono fun _ h ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact h)
      exact ⟨hs_pos, hInt0, (integral_mono_ae hInt0 hInt_sum hdom_exp).trans hle2_sum⟩
    have hbdd0 : BddBelow (S_supX0 n) := ⟨0, fun s hs ↦ hs.1.le⟩
    exact ⟨hSsum_ne.mono hsub_set, hbdd0,
      (csInf_le_csInf hbdd0 hSsum_ne hsub_set).trans (by linarith only [hSsum_le, hSXc_ub])⟩
  have hsInf_supX0_zero : Tendsto (fun n : ℕ ↦ sInf (S_supX0 n)) atTop (nhds 0) := by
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
    have ht2 : Tendsto (fun n : ℕ ↦ SupMeanX n / Real.sqrt (Real.log 2)) atTop (nhds 0) := by
      simpa using hSupMean_zero.div_const (Real.sqrt (Real.log 2))
    have hsum := ht1.add ht2; rw [add_zero] at hsum
    set N12 : ℕ := Nat.ceil (Real.exp 12)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (by filter_upwards [eventually_ge_atTop N12] with n hn
          exact le_csInf (hpsi2_supX0 ((Nat.le_ceil _).trans (by exact_mod_cast hn))).1 fun s hs ↦ hs.1.le)
      (by filter_upwards [eventually_ge_atTop N12] with n hn
          exact (hpsi2_supX0 ((Nat.le_ceil _).trans (by exact_mod_cast hn))).2.2)
  set N12 : ℕ := max 2 (Nat.ceil (Real.exp 12))
  let Z_sup : ℕ → Ω → ℝ := fun k ↦ if N12 ≤ k then SupX0 k else fun _ ↦ 0
  have hZ_aem : ∀ k : ℕ, AEStronglyMeasurable (Z_sup k) ℙ := fun k ↦ by
    dsimp [Z_sup]; split_ifs with hk
    · exact (hRegX0 (le_trans (le_max_left _ _) hk)).2.2.1
    · exact aestronglyMeasurable_const
  have hZ_ne : ∀ᶠ k : ℕ in atTop,
      ({s : ℝ | 0 < s ∧ Integrable (fun ω ↦ Real.exp ((Z_sup k ω) ^ 2 / s ^ 2)) ℙ ∧
        (∫ ω, Real.exp ((Z_sup k ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}).Nonempty := by
    filter_upwards [eventually_ge_atTop N12] with k hk
    simp only [Z_sup, if_pos hk]
    exact (hpsi2_supX0 ((Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hk))).1
  have hZ_psi2 : Tendsto (fun k : ℕ ↦
      sInf {s : ℝ | 0 < s ∧ Integrable (fun ω ↦ Real.exp ((Z_sup k ω) ^ 2 / s ^ 2)) ℙ ∧
        (∫ ω, Real.exp ((Z_sup k ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}) atTop (nhds 0) :=
    hsInf_supX0_zero.congr' (by filter_upwards [eventually_ge_atTop N12] with k hk; simp [Z_sup, S_supX0, hk])
  refine ⟨fun hn2 ↦ ⟨(hRegX0 hn2).1, (hRegX0 hn2).2.1, (hRegX0 hn2).2.2.1⟩,
    hpsi2_supX0, hsInf_supX0_zero, ?_, ?_⟩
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
      exact hI.congr (by filter_upwards [(hRegX0 (le_trans (le_max_left _ _) hk)).2.2.2] with ω hnn; rw [abs_of_nonneg hnn])
    · filter_upwards [eventually_ge_atTop N12] with k hk
      simp only [Z_sup, if_pos hk]
      exact integral_congr_ae (by filter_upwards [(hRegX0 (le_trans (le_max_left _ _) hk)).2.2.2] with ω hnn; rw [abs_of_nonneg hnn])

private noncomputable def r_star_chi_v16 (n : ℕ) : ℝ :=
  if 5 ≤ n then
    (n : ℝ) / phaseRootS0 n -
      (Real.log 2) ^ 2 / 4 *
        ((2 / Real.log 2 - 1 / 2) * Real.log (Real.log (n : ℝ)) +
          Upsilon_star_v16 (phaseDelta n)) *
        ((n : ℝ) / (Real.log (n : ℝ)) ^ 3)
  else 0

private noncomputable def r_star_zeta_v16 (n : ℕ) : ℝ :=
  if 5 ≤ n then
    r_star_chi_v16 n - (1 / 4 : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3)
  else 0

private theorem single_coord_part_ii_tilde_v16.{u₁} (c_chi c_zeta : ℕ → ℝ) :
    let X₁ : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - c_chi n)
    let X₂ : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - c_zeta n)
    let μ₁ : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X₁ n H ∂randomGraphMeasure n
    let μ₂ : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X₂ n H ∂randomGraphMeasure n
    let M_c : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦ max |X₁ n G - μ₁ n| |X₂ n G - μ₂ n|
    ((∀ {n : ℕ}, 2 ≤ n → ∀ {u_thr : ℝ}, 0 ≤ u_thr →
        (randomGraphMeasure n).real {G : LabeledGraph n | u_thr ≤ |X₁ n G - μ₁ n|} ≤
          2 * Real.exp (-2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
        (randomGraphMeasure n).real {G : LabeledGraph n | u_thr ≤ |X₂ n G - μ₂ n|} ≤
          2 * Real.exp (-2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
      (∀ {n : ℕ}, 2 ≤ n →
        let S_chi_c : Set ℝ := {s : ℝ | 0 < s ∧
          (∫ G : LabeledGraph n, Real.exp ((X₁ n G - μ₁ n) ^ 2 / s ^ 2)
            ∂randomGraphMeasure n) ≤ 2}
        let S_zeta_c : Set ℝ := {s : ℝ | 0 < s ∧
          (∫ G : LabeledGraph n, Real.exp ((X₂ n G - μ₂ n) ^ 2 / s ^ 2)
            ∂randomGraphMeasure n) ≤ 2}
        (S_chi_c.Nonempty ∧ BddBelow S_chi_c ∧
          sInf S_chi_c ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) ∧
        (S_zeta_c.Nonempty ∧ BddBelow S_zeta_c ∧
          sInf S_zeta_c ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ))) ∧
      (∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℝ}, 1 ≤ p →
        (∫ G : LabeledGraph n, |X₁ n G - μ₁ n| ^ p ∂randomGraphMeasure n) ≤
          2 * (p * (Real.logb 2 (n : ℝ)) ^ 6 / (4 * Real.exp 1 * (n : ℝ))) ^ (p / 2) ∧
        (∫ G : LabeledGraph n, |X₂ n G - μ₂ n| ^ p ∂randomGraphMeasure n) ≤
          2 * (p * (Real.logb 2 (n : ℝ)) ^ 6 / (4 * Real.exp 1 * (n : ℝ))) ^ (p / 2))) ∧
    (∀ {Ω : Type u₁} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
      (G : ∀ m : ℕ, Ω → LabeledGraph m),
      (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
      ∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
        let SupChi : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X₁ m.1 (G m.1 ω) - μ₁ m.1|
        let SupZeta : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X₂ m.1 (G m.1 ω) - μ₂ m.1|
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
          sInf S_supMc ≤
            2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) := by
  intro X₁ X₂ μ₁ μ₂ M_c
  obtain ⟨_, _, _, _, ht_c, _, hp2_c, hlp_c, hsup_c⟩ :=
    (cor81_oscillationOne_subgaussian_and_fluctuations.{u₁} c_chi (fun _ ↦ 0)).1
  obtain ⟨_, _, _, _, ht_z, _, hp2_z, hlp_z, hsup_z⟩ :=
    (cor81_oscillationOne_subgaussian_and_fluctuations.{u₁} c_zeta (fun _ ↦ 0)).2
  have h1 : ∀ {n : ℕ}, 2 ≤ n → ∀ {u_thr : ℝ}, 0 ≤ u_thr →
      (randomGraphMeasure n).real {G : LabeledGraph n | u_thr ≤ |X₁ n G - μ₁ n|} ≤
        2 * Real.exp (-2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
      (randomGraphMeasure n).real {G : LabeledGraph n | u_thr ≤ |X₂ n G - μ₂ n|} ≤
        2 * Real.exp (-2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) := by
    intro n hn2 u_thr hu
    exact ⟨by simpa only [X₁, μ₁, sub_zero] using ht_c hn2 hu,
      by simpa only [X₂, μ₂, sub_zero] using ht_z hn2 hu⟩
  have h2 : ∀ {n : ℕ}, 2 ≤ n →
      let S_chi_c : Set ℝ := {s : ℝ | 0 < s ∧
        (∫ G : LabeledGraph n, Real.exp ((X₁ n G - μ₁ n) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
      let S_zeta_c : Set ℝ := {s : ℝ | 0 < s ∧
        (∫ G : LabeledGraph n, Real.exp ((X₂ n G - μ₂ n) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
      (S_chi_c.Nonempty ∧ BddBelow S_chi_c ∧
        sInf S_chi_c ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) ∧
      (S_zeta_c.Nonempty ∧ BddBelow S_zeta_c ∧
        sInf S_zeta_c ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) := by
    intro n hn2
    exact ⟨by simpa only [X₁, μ₁, sub_zero] using (hp2_c hn2).2,
      by simpa only [X₂, μ₂, sub_zero] using (hp2_z hn2).2⟩
  have h3 : ∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℝ}, 1 ≤ p →
      (∫ G : LabeledGraph n, |X₁ n G - μ₁ n| ^ p ∂randomGraphMeasure n) ≤
        2 * (p * (Real.logb 2 (n : ℝ)) ^ 6 / (4 * Real.exp 1 * (n : ℝ))) ^ (p / 2) ∧
      (∫ G : LabeledGraph n, |X₂ n G - μ₂ n| ^ p ∂randomGraphMeasure n) ≤
        2 * (p * (Real.logb 2 (n : ℝ)) ^ 6 / (4 * Real.exp 1 * (n : ℝ))) ^ (p / 2) := by
    intro n hn2 p hp
    exact ⟨by simpa only [X₁, μ₁, sub_zero] using (hlp_c hn2 hp).2,
      by simpa only [X₂, μ₂, sub_zero] using (hlp_z hn2 hp).2⟩
  refine ⟨⟨h1, h2, h3⟩, ?_⟩
  intro Ω _ ℙ _ G hMarg n hn12 SupChi SupZeta SupMc S_supChi S_supZeta S_supMc
  obtain ⟨hBmc, hAemMc, hSMc_ne, hSMc_bdd, hle_c, hle_z, hub_Mc⟩ :=
    centered_tilde_M_c_sup_orlicz_v16.{u₁} c_chi c_zeta ℙ G hMarg hn12
  obtain ⟨_, _, hSChi_ne, hSChi_bdd, _⟩ := (hsup_c ℙ G hMarg).1 hn12
  obtain ⟨_, _, hSZeta_ne, hSZeta_bdd, _⟩ := (hsup_z ℙ G hMarg).1 hn12
  have hSChi_ne' : S_supChi.Nonempty := by simpa only [S_supChi, SupChi, X₁, μ₁, sub_zero] using hSChi_ne
  have hSChi_bdd' : BddBelow S_supChi := ⟨0, fun s hs ↦ hs.1.le⟩
  have hSZeta_ne' : S_supZeta.Nonempty := by simpa only [S_supZeta, SupZeta, X₂, μ₂, sub_zero] using hSZeta_ne
  have hSZeta_bdd' : BddBelow S_supZeta := ⟨0, fun s hs ↦ hs.1.le⟩
  exact ⟨hBmc, hAemMc, hSChi_ne', hSChi_bdd', hSZeta_ne', hSZeta_bdd',
    hSMc_ne, hSMc_bdd, hle_c, hle_z, hub_Mc⟩

private theorem single_coord_part_iii_both_v16.{u₂, u₄} :
    let tilde_X_chi : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_star_chi_v16 n)
    let tilde_X_zeta : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_star_zeta_v16 n)
    let tilde_meanChi : ℕ → ℝ := fun n ↦
      ∫ H : LabeledGraph n, tilde_X_chi n H ∂randomGraphMeasure n
    let tilde_meanZeta : ℕ → ℝ := fun n ↦
      ∫ H : LabeledGraph n, tilde_X_zeta n H ∂randomGraphMeasure n
    let S_chi0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
      (∫ G : LabeledGraph n, Real.exp ((tilde_X_chi n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
    let S_zeta0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
      (∫ G : LabeledGraph n, Real.exp ((tilde_X_zeta n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
    ((∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
        ∀ᶠ n : ℕ in atTop,
          (randomGraphMeasure n).real {G : LabeledGraph n | eps < |tilde_X_chi n G|} ≤
            2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
      (∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
        ∃ N : ℕ,
          ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
            (G : ∀ m : ℕ, Ω → LabeledGraph m),
            (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
            ∀ n ≥ N,
              ℙ.real {ω : Ω | ∃ m ≥ n, eps < |tilde_X_chi m (G m ω)|} ≤
                2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
      (∀ {n : ℕ}, 2 ≤ n →
        (S_chi0 n).Nonempty ∧ BddBelow (S_chi0 n) ∧
          sInf (S_chi0 n) ≤
            Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
              |tilde_meanChi n| / Real.sqrt (Real.log 2)) ∧
      Tendsto (fun n : ℕ ↦ sInf (S_chi0 n)) atTop (nhds 0) ∧
      (∀ {Ω : Type u₄} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
        (G : ∀ m : ℕ, Ω → LabeledGraph m),
        (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
        let SupMeanChi : ℕ → ℝ := fun n ↦ ⨆ m : {m : ℕ // n ≤ m}, |tilde_meanChi m.1|
        let SupChi0 : ℕ → Ω → ℝ := fun n ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |tilde_X_chi m.1 (G m.1 ω)|
        let S_supChi0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
          Integrable (fun ω ↦ Real.exp ((SupChi0 n ω) ^ 2 / s ^ 2)) ℙ ∧
          (∫ ω : Ω, Real.exp ((SupChi0 n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
        (∀ {n : ℕ}, 2 ≤ n →
          BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |tilde_meanChi m.1|) ∧
          (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |tilde_X_chi m.1 (G m.1 ω)|)) ∧
          AEStronglyMeasurable (SupChi0 n) ℙ) ∧
        (∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
          (S_supChi0 n).Nonempty ∧ BddBelow (S_supChi0 n) ∧
            sInf (S_supChi0 n) ≤
              2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
                SupMeanChi n / Real.sqrt (Real.log 2)) ∧
        Tendsto (fun n : ℕ ↦ sInf (S_supChi0 n)) atTop (nhds 0) ∧
        (∀ {M : ℝ}, 0 ≤ M →
          (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ Real.exp (M * (SupChi0 n ω) ^ 2)) ℙ) ∧
            Tendsto (fun n : ℕ ↦ ∫ ω : Ω, Real.exp (M * (SupChi0 n ω) ^ 2) ∂ℙ) atTop (nhds 1)) ∧
        (∀ {p : ℝ}, 1 ≤ p →
          (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ (SupChi0 n ω) ^ p) ℙ) ∧
            Tendsto (fun n : ℕ ↦ ∫ ω : Ω, (SupChi0 n ω) ^ p ∂ℙ) atTop (nhds 0))) ∧
      (∀ {M : ℝ}, 0 ≤ M →
        Tendsto (fun n : ℕ ↦
            ∫ G : LabeledGraph n, Real.exp (M * (tilde_X_chi n G) ^ 2) ∂randomGraphMeasure n)
          atTop (nhds 1)) ∧
      (∀ {p : ℝ}, 1 ≤ p →
        Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, |tilde_X_chi n G| ^ p ∂randomGraphMeasure n)
          atTop (nhds 0))) ∧
    ((∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
        ∀ᶠ n : ℕ in atTop,
          (randomGraphMeasure n).real {G : LabeledGraph n | eps < |tilde_X_zeta n G|} ≤
            2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
      (∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
        ∃ N : ℕ,
          ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
            (G : ∀ m : ℕ, Ω → LabeledGraph m),
            (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
            ∀ n ≥ N,
              ℙ.real {ω : Ω | ∃ m ≥ n, eps < |tilde_X_zeta m (G m ω)|} ≤
                2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
      (∀ {n : ℕ}, 2 ≤ n →
        (S_zeta0 n).Nonempty ∧ BddBelow (S_zeta0 n) ∧
          sInf (S_zeta0 n) ≤
            Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
              |tilde_meanZeta n| / Real.sqrt (Real.log 2)) ∧
      Tendsto (fun n : ℕ ↦ sInf (S_zeta0 n)) atTop (nhds 0) ∧
      (∀ {Ω : Type u₄} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
        (G : ∀ m : ℕ, Ω → LabeledGraph m),
        (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
        let SupMeanZeta : ℕ → ℝ := fun n ↦ ⨆ m : {m : ℕ // n ≤ m}, |tilde_meanZeta m.1|
        let SupZeta0 : ℕ → Ω → ℝ := fun n ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |tilde_X_zeta m.1 (G m.1 ω)|
        let S_supZeta0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
          Integrable (fun ω ↦ Real.exp ((SupZeta0 n ω) ^ 2 / s ^ 2)) ℙ ∧
          (∫ ω : Ω, Real.exp ((SupZeta0 n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
        (∀ {n : ℕ}, 2 ≤ n →
          BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |tilde_meanZeta m.1|) ∧
          (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |tilde_X_zeta m.1 (G m.1 ω)|)) ∧
          AEStronglyMeasurable (SupZeta0 n) ℙ) ∧
        (∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
          (S_supZeta0 n).Nonempty ∧ BddBelow (S_supZeta0 n) ∧
            sInf (S_supZeta0 n) ≤
              2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
                SupMeanZeta n / Real.sqrt (Real.log 2)) ∧
        Tendsto (fun n : ℕ ↦ sInf (S_supZeta0 n)) atTop (nhds 0) ∧
        (∀ {M : ℝ}, 0 ≤ M →
          (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ Real.exp (M * (SupZeta0 n ω) ^ 2)) ℙ) ∧
            Tendsto (fun n : ℕ ↦ ∫ ω : Ω, Real.exp (M * (SupZeta0 n ω) ^ 2) ∂ℙ) atTop (nhds 1)) ∧
        (∀ {p : ℝ}, 1 ≤ p →
          (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ (SupZeta0 n ω) ^ p) ℙ) ∧
            Tendsto (fun n : ℕ ↦ ∫ ω : Ω, (SupZeta0 n ω) ^ p ∂ℙ) atTop (nhds 0))) ∧
      (∀ {M : ℝ}, 0 ≤ M →
        Tendsto (fun n : ℕ ↦
            ∫ G : LabeledGraph n, Real.exp (M * (tilde_X_zeta n G) ^ 2) ∂randomGraphMeasure n)
          atTop (nhds 1)) ∧
      (∀ {p : ℝ}, 1 ≤ p →
        Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, |tilde_X_zeta n G| ^ p ∂randomGraphMeasure n)
          atTop (nhds 0))) := by
  intro tilde_X_chi tilde_X_zeta tilde_meanChi tilde_meanZeta S_chi0 S_zeta0
  obtain ⟨_, N_r, C_r, _, r_ch, r_co, hCr_pos, _, _, hr_ge,
    _, _, ⟨⟨htail_chi, hunion_chi, _, hmean_chi_old, _, _, _, _, _, _⟩,
      ⟨htail_zeta, hunion_zeta, _, hmean_zeta_old, _, _, _, _, _, _⟩⟩⟩ :=
    erdos625_individualLaws_unconditional.{u₄, u₂, u₄, u₄}
  obtain ⟨_, _, _, ⟨_, _, _, hbridge_all⟩⟩ := explicit_fourthOrder_corridorRoot_and_benchmarks
  have hr_ev : ∀ᶠ n : ℕ in atTop,
      let Ioo_n : Set ℝ := Set.Ioo
        (phaseRootCenter n - C_r * logLogOrder n * phaseRootGapRadius n)
        (phaseRootCenter n + C_r * logLogOrder n * phaseRootGapRadius n)
      r_ch n ∈ Ioo_n ∧ obj_Sge1_v16 n 0 (r_ch n) = 0 ∧
        r_co n ∈ Ioo_n ∧ obj_Sge1_v16 n (Real.log 2) (r_co n) = 0 := by
    filter_upwards [eventually_ge_atTop N_r] with n hn
    obtain ⟨h1, h2, _, h3, h4, _, _, _⟩ := hr_ge n hn
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨_, _, ⟨Delta_chi, Delta_zeta, hshift_raw, hDelta_chi_zero, hDelta_zeta_zero⟩⟩ :=
    hbridge_all hCr_pos r_ch r_co hr_ev
  let X_chi : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
    (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_ch n) -
      Psi_v16 (phaseDelta n)
  let X_zeta : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
    (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_co n) -
      Psi_v16 (phaseDelta n)
  have hshift_eq : ∀ n : ℕ, ∀ G : LabeledGraph n,
      tilde_X_chi n G = X_chi n G + Delta_chi n ∧
        tilde_X_zeta n G = X_zeta n G + Delta_zeta n := hshift_raw
  have hmean_chi_tilde : Tendsto tilde_meanChi atTop (nhds 0) := by
    have hs := hmean_chi_old.add hDelta_chi_zero; rw [add_zero] at hs
    refine hs.congr fun n ↦ ?_
    have h1 : tilde_meanChi n = ∫ H : LabeledGraph n, (X_chi n H + Delta_chi n) ∂randomGraphMeasure n :=
      integral_congr_ae (Eventually.of_forall fun H ↦ (hshift_eq n H).1)
    rw [h1, integral_add Integrable.of_finite (integrable_const _)]
    simp [integral_const, probReal_univ]; rfl
  have hmean_zeta_tilde : Tendsto tilde_meanZeta atTop (nhds 0) := by
    have hs := hmean_zeta_old.add hDelta_zeta_zero; rw [add_zero] at hs
    refine hs.congr fun n ↦ ?_
    have h1 : tilde_meanZeta n = ∫ H : LabeledGraph n, (X_zeta n H + Delta_zeta n) ∂randomGraphMeasure n :=
      integral_congr_ae (Eventually.of_forall fun H ↦ (hshift_eq n H).2)
    rw [h1, integral_add Integrable.of_finite (integrable_const _)]
    simp [integral_const, probReal_univ]; rfl
  obtain ⟨_, _, _, _, _, _, hp2_c, _, hsup_c⟩ :=
    (cor81_oscillationOne_subgaussian_and_fluctuations.{u₄} r_star_chi_v16 (fun _ ↦ 0)).1
  obtain ⟨_, _, _, _, _, _, hp2_z, _, hsup_z⟩ :=
    (cor81_oscillationOne_subgaussian_and_fluctuations.{u₄} r_star_zeta_v16 (fun _ ↦ 0)).2
  exact ⟨abstract_single_coord_part_iii_v16.{u₂, u₄} X_chi tilde_X_chi Delta_chi
      (fun n G ↦ (hshift_eq n G).1) hDelta_chi_zero hmean_chi_tilde
      (fun {n} hn2 ↦ by simpa only [tilde_X_chi, sub_zero] using (hp2_c hn2).2)
      (by intro Ω _ ℙ _ G hMarg n hn12; simpa only [tilde_X_chi, sub_zero] using (hsup_c ℙ G hMarg).1 hn12)
      htail_chi hunion_chi,
    abstract_single_coord_part_iii_v16.{u₂, u₄} X_zeta tilde_X_zeta Delta_zeta
      (fun n G ↦ (hshift_eq n G).2) hDelta_zeta_zero hmean_zeta_tilde
      (fun {n} hn2 ↦ by simpa only [tilde_X_zeta, sub_zero] using (hp2_z hn2).2)
      (by intro Ω _ ℙ _ G hMarg n hn12; simpa only [tilde_X_zeta, sub_zero] using (hsup_z ℙ G hMarg).1 hn12)
      htail_zeta hunion_zeta⟩

private theorem joint2D_part_ii_iii_tilde_v16.{u₂, u₃, u₄} :
    let tilde_X_chi : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_star_chi_v16 n)
    let tilde_X_zeta : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_star_zeta_v16 n)
    let tilde_meanChi : ℕ → ℝ := fun n ↦
      ∫ H : LabeledGraph n, tilde_X_chi n H ∂randomGraphMeasure n
    let tilde_meanZeta : ℕ → ℝ := fun n ↦
      ∫ H : LabeledGraph n, tilde_X_zeta n H ∂randomGraphMeasure n
    let tilde_M_c : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      max |tilde_X_chi n G - tilde_meanChi n| |tilde_X_zeta n G - tilde_meanZeta n|
    let tilde_M_jt : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      max |tilde_X_chi n G| |tilde_X_zeta n G|
    let S_M0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
      (∫ G : LabeledGraph n, Real.exp ((tilde_M_jt n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
    ((∀ {n : ℕ}, 2 ≤ n → ∀ s t : ℝ,
        0 ≤ Real.log (∫ G : LabeledGraph n,
            Real.exp (s * tilde_X_chi n G + t * tilde_X_zeta n G) ∂randomGraphMeasure n) -
            (s * tilde_meanChi n + t * tilde_meanZeta n) ∧
          Real.log (∫ G : LabeledGraph n,
            Real.exp (s * tilde_X_chi n G + t * tilde_X_zeta n G) ∂randomGraphMeasure n) -
            (s * tilde_meanChi n + t * tilde_meanZeta n) ≤
          (|s| + |t|) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ))) ∧
      (∀ {n : ℕ}, 2 ≤ n →
        let S_Mc : Set ℝ := {s : ℝ | 0 < s ∧
          (∫ G : LabeledGraph n, Real.exp ((tilde_M_c n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
        S_Mc.Nonempty ∧ BddBelow S_Mc ∧
          sInf S_Mc ≤ Real.sqrt 2 * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ))) ∧
    ((∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
        ∀ᶠ n : ℕ in atTop,
          (randomGraphMeasure n).real {G : LabeledGraph n | eps < tilde_M_jt n G} ≤
            4 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
      (∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
        ∃ N : ℕ,
          ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
            (G : ∀ m : ℕ, Ω → LabeledGraph m),
            (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
            ∀ n ≥ N,
              ℙ.real {ω : Ω | ∃ m ≥ n, eps < tilde_M_jt m (G m ω)} ≤
                4 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
      (∀ {Ω : Type u₃} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
        (G : ∀ m : ℕ, Ω → LabeledGraph m),
        (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
        ∀ᵐ ω ∂ℙ,
          Tendsto (fun n : ℕ ↦ tilde_X_chi n (G n ω)) atTop (nhds 0) ∧
          Tendsto (fun n : ℕ ↦ tilde_X_zeta n (G n ω)) atTop (nhds 0) ∧
          Tendsto (fun n : ℕ ↦ tilde_M_jt n (G n ω)) atTop (nhds 0)) ∧
      Tendsto tilde_meanChi atTop (nhds 0) ∧
      Tendsto tilde_meanZeta atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, tilde_M_jt n G ∂randomGraphMeasure n)
        atTop (nhds 0) ∧
      (∀ {n : ℕ}, 2 ≤ n →
        (S_M0 n).Nonempty ∧ BddBelow (S_M0 n) ∧
          sInf (S_M0 n) ≤
            Real.sqrt 2 * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
              max |tilde_meanChi n| |tilde_meanZeta n| / Real.sqrt (Real.log 2)) ∧
      Tendsto (fun n : ℕ ↦ sInf (S_M0 n)) atTop (nhds 0) ∧
      (∀ {Ω : Type u₄} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
        (G : ∀ m : ℕ, Ω → LabeledGraph m),
        (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
        let SupMeanJt : ℕ → ℝ :=
          fun n ↦ ⨆ m : {m : ℕ // n ≤ m}, max |tilde_meanChi m.1| |tilde_meanZeta m.1|
        let SupJt : ℕ → Ω → ℝ := fun n ω ↦ ⨆ m : {m : ℕ // n ≤ m}, tilde_M_jt m.1 (G m.1 ω)
        let S_supJt : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
          Integrable (fun ω ↦ Real.exp ((SupJt n ω) ^ 2 / s ^ 2)) ℙ ∧
          (∫ ω : Ω, Real.exp ((SupJt n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
        (∀ {n : ℕ}, 2 ≤ n →
          BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ max |tilde_meanChi m.1| |tilde_meanZeta m.1|) ∧
          (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ tilde_M_jt m.1 (G m.1 ω))) ∧
          AEStronglyMeasurable (SupJt n) ℙ) ∧
        (∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
          (S_supJt n).Nonempty ∧ BddBelow (S_supJt n) ∧
            sInf (S_supJt n) ≤
              2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
                SupMeanJt n / Real.sqrt (Real.log 2)) ∧
        Tendsto (fun n : ℕ ↦ sInf (S_supJt n)) atTop (nhds 0) ∧
        (∀ {M : ℝ}, 0 ≤ M →
          (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ Real.exp (M * (SupJt n ω) ^ 2)) ℙ) ∧
            Tendsto (fun n : ℕ ↦ ∫ ω : Ω, Real.exp (M * (SupJt n ω) ^ 2) ∂ℙ) atTop (nhds 1)) ∧
        (∀ {p : ℝ}, 1 ≤ p →
          (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ (SupJt n ω) ^ p) ℙ) ∧
            Tendsto (fun n : ℕ ↦ ∫ ω : Ω, (SupJt n ω) ^ p ∂ℙ) atTop (nhds 0))) ∧
      (∀ {M : ℝ}, 0 ≤ M →
        Tendsto (fun n : ℕ ↦
            ∫ G : LabeledGraph n, Real.exp (M * (tilde_M_jt n G) ^ 2) ∂randomGraphMeasure n)
          atTop (nhds 1)) ∧
      (∀ {p : ℝ}, 1 ≤ p →
        Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, (tilde_M_jt n G) ^ p ∂randomGraphMeasure n)
          atTop (nhds 0)) ∧
      (∀ {T : ℝ}, 0 ≤ T →
        TendstoUniformlyOn
          (fun n (st : ℝ × ℝ) ↦
            Real.log (∫ G : LabeledGraph n,
              Real.exp (st.1 * tilde_X_chi n G + st.2 * tilde_X_zeta n G) ∂randomGraphMeasure n))
          (fun _ ↦ 0) atTop (Set.Icc (-T) T ×ˢ Set.Icc (-T) T) ∧
        TendstoUniformlyOn
          (fun n (st : ℝ × ℝ) ↦
            ∫ G : LabeledGraph n,
              Real.exp (st.1 * tilde_X_chi n G + st.2 * tilde_X_zeta n G) ∂randomGraphMeasure n)
          (fun _ ↦ 1) atTop (Set.Icc (-T) T ×ˢ Set.Icc (-T) T) ∧
        Tendsto
          (fun n : ℕ ↦ sSup ((fun st : ℝ × ℝ ↦
            |Real.log (∫ G : LabeledGraph n,
              Real.exp (st.1 * tilde_X_chi n G + st.2 * tilde_X_zeta n G) ∂randomGraphMeasure n)|) ''
            (Set.Icc (-T) T ×ˢ Set.Icc (-T) T)))
          atTop (nhds 0) ∧
        Tendsto
          (fun n : ℕ ↦ sSup ((fun st : ℝ × ℝ ↦
            |(∫ G : LabeledGraph n,
              Real.exp (st.1 * tilde_X_chi n G + st.2 * tilde_X_zeta n G) ∂randomGraphMeasure n) - 1|) ''
            (Set.Icc (-T) T ×ˢ Set.Icc (-T) T)))
          atTop (nhds 0))) := by
  intro tilde_X_chi tilde_X_zeta tilde_meanChi tilde_meanZeta tilde_M_c tilde_M_jt S_M0
  obtain ⟨_, N_root, C_root, _, r_ch, r_co, hCr_pos, _, _, hr_ge,
    _, ⟨hcgf_old, hpsi2_Mc_old, _⟩,
    ⟨htail_old, hunion_old, hae_old, hmean_chi_old, hmean_zeta_old, hmean_jt_old,
      _, _, hsupJt_old, _, _, _⟩⟩ :=
    erdos625_individualLaws_smooth_and_joint2D_unconditional.{0, u₂, u₃, u₄}
  obtain ⟨_, _, _, ⟨_, _, _, hbridge_all⟩⟩ := explicit_fourthOrder_corridorRoot_and_benchmarks
  have hr_ev : ∀ᶠ n : ℕ in atTop,
      let Ioo_n : Set ℝ := Set.Ioo
        (phaseRootCenter n - C_root * logLogOrder n * phaseRootGapRadius n)
        (phaseRootCenter n + C_root * logLogOrder n * phaseRootGapRadius n)
      r_ch n ∈ Ioo_n ∧ obj_Sge1_v16 n 0 (r_ch n) = 0 ∧
        r_co n ∈ Ioo_n ∧ obj_Sge1_v16 n (Real.log 2) (r_co n) = 0 := by
    filter_upwards [eventually_ge_atTop N_root] with n hn
    obtain ⟨h1, h2, _, h3, h4, _, _, _⟩ := hr_ge n hn
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨hcentered_raw, _, ⟨Delta_chi, Delta_zeta, hshift_raw, hDelta_chi_zero, hDelta_zeta_zero⟩⟩ :=
    hbridge_all hCr_pos r_ch r_co hr_ev
  let X_chi : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
    (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_ch n) -
      Psi_v16 (phaseDelta n)
  let X_zeta : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
    (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_co n) -
      Psi_v16 (phaseDelta n)
  let meanChi : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X_chi n H ∂randomGraphMeasure n
  let meanZeta : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X_zeta n H ∂randomGraphMeasure n
  let M_jt : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦ max |X_chi n G| |X_zeta n G|
  have hcentered_eq : ∀ n : ℕ, ∀ G : LabeledGraph n,
      tilde_X_chi n G - tilde_meanChi n = X_chi n G - meanChi n ∧
        tilde_X_zeta n G - tilde_meanZeta n = X_zeta n G - meanZeta n := hcentered_raw
  have hshift_eq : ∀ n : ℕ, ∀ G : LabeledGraph n,
      tilde_X_chi n G = X_chi n G + Delta_chi n ∧
        tilde_X_zeta n G = X_zeta n G + Delta_zeta n := hshift_raw
  have hMc_eq : tilde_M_c = fun n G ↦ max |X_chi n G - meanChi n| |X_zeta n G - meanZeta n| := by
    ext n G; dsimp [tilde_M_c]; rw [(hcentered_eq n G).1, (hcentered_eq n G).2]
  have hmean_shift : ∀ n : ℕ,
      tilde_meanChi n = meanChi n + Delta_chi n ∧
        tilde_meanZeta n = meanZeta n + Delta_zeta n := fun n ↦ by
    constructor
    · have h1 : tilde_meanChi n =
          ∫ H : LabeledGraph n, (X_chi n H + Delta_chi n) ∂randomGraphMeasure n :=
        integral_congr_ae (Eventually.of_forall fun H ↦ (hshift_eq n H).1)
      rw [h1, integral_add Integrable.of_finite (integrable_const _)]
      simp [meanChi, integral_const, probReal_univ]
    · have h2 : tilde_meanZeta n =
          ∫ H : LabeledGraph n, (X_zeta n H + Delta_zeta n) ∂randomGraphMeasure n :=
        integral_congr_ae (Eventually.of_forall fun H ↦ (hshift_eq n H).2)
      rw [h2, integral_add Integrable.of_finite (integrable_const _)]
      simp [meanZeta, integral_const, probReal_univ]
  have hcgf_tilde : ∀ {n : ℕ}, 2 ≤ n → ∀ s t : ℝ,
      0 ≤ Real.log (∫ G : LabeledGraph n,
          Real.exp (s * tilde_X_chi n G + t * tilde_X_zeta n G) ∂randomGraphMeasure n) -
          (s * tilde_meanChi n + t * tilde_meanZeta n) ∧
        Real.log (∫ G : LabeledGraph n,
          Real.exp (s * tilde_X_chi n G + t * tilde_X_zeta n G) ∂randomGraphMeasure n) -
          (s * tilde_meanChi n + t * tilde_meanZeta n) ≤
        (|s| + |t|) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ)) := by
    intro n hn2 s t
    have hmgf_eq :
        (∫ G : LabeledGraph n,
            Real.exp (s * tilde_X_chi n G + t * tilde_X_zeta n G) ∂randomGraphMeasure n) =
          Real.exp (s * Delta_chi n + t * Delta_zeta n) *
            ∫ G : LabeledGraph n, Real.exp (s * X_chi n G + t * X_zeta n G) ∂randomGraphMeasure n := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun G ↦ ?_)
      dsimp only; rw [(hshift_eq n G).1, (hshift_eq n G).2, ← Real.exp_add]; congr 1; ring
    have hlog_eq :
        Real.log (∫ G : LabeledGraph n,
            Real.exp (s * tilde_X_chi n G + t * tilde_X_zeta n G) ∂randomGraphMeasure n) -
            (s * tilde_meanChi n + t * tilde_meanZeta n) =
          Real.log (∫ G : LabeledGraph n,
            Real.exp (s * X_chi n G + t * X_zeta n G) ∂randomGraphMeasure n) -
            (s * meanChi n + t * meanZeta n) := by
      rw [hmgf_eq, Real.log_mul (Real.exp_pos _).ne' (finiteGraph_mgf_pos_v16 n _).ne', Real.log_exp,
        (hmean_shift n).1, (hmean_shift n).2]; ring
    rw [hlog_eq]; exact hcgf_old hn2 s t
  have hpsi2_Mc_tilde : ∀ {n : ℕ}, 2 ≤ n →
      let S_Mc : Set ℝ := {s : ℝ | 0 < s ∧
        (∫ G : LabeledGraph n, Real.exp ((tilde_M_c n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
      S_Mc.Nonempty ∧ BddBelow S_Mc ∧
        sInf S_Mc ≤ Real.sqrt 2 * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) := by
    intro n hn2; dsimp only; simpa only [hMc_eq] using hpsi2_Mc_old hn2
  refine ⟨⟨hcgf_tilde, hpsi2_Mc_tilde⟩, ?_⟩
  let delta_bm : ℕ → ℝ := fun n ↦ max |Delta_chi n| |Delta_zeta n|
  have hdelta_bm_zero : Tendsto delta_bm atTop (nhds 0) := by
    simpa [delta_bm] using hDelta_chi_zero.abs.max hDelta_zeta_zero.abs
  have htilde_le_Mjt : ∀ n : ℕ, ∀ G : LabeledGraph n,
      tilde_M_jt n G ≤ M_jt n G + delta_bm n := fun n G ↦ by
    change max |tilde_X_chi n G| |tilde_X_zeta n G| ≤
      max |X_chi n G| |X_zeta n G| + max |Delta_chi n| |Delta_zeta n|
    rw [(hshift_eq n G).1, (hshift_eq n G).2]
    exact max_le
      ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  have htail_tilde : ∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ᶠ n : ℕ in atTop,
        (randomGraphMeasure n).real {G : LabeledGraph n | eps < tilde_M_jt n G} ≤
          4 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) := by
    intro eps ϑ heps hϑ
    set ϑ' : ℝ := (1 + ϑ) / 2
    have hϑ'_mem : ϑ' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [ϑ']; linarith [hϑ.1], by dsimp [ϑ']; linarith [hϑ.2]⟩
    set eps' : ℝ := (ϑ / ϑ') * eps
    have heps'_pos : 0 < eps' := mul_pos (div_pos hϑ.1 hϑ'_mem.1) heps
    have hgap_pos : 0 < eps - eps' := by
      have hlt : ϑ / ϑ' < 1 := (div_lt_one hϑ'_mem.1).mpr (by dsimp [ϑ']; linarith [hϑ.2])
      have hm := mul_lt_mul_of_pos_right hlt heps
      dsimp [eps']; linarith only [hm]
    filter_upwards [htail_old heps'_pos hϑ'_mem,
      hdelta_bm_zero.eventually (ge_mem_nhds hgap_pos)] with n ht_n hd_n
    have hsub : {G : LabeledGraph n | eps < tilde_M_jt n G} ⊆
        {G : LabeledGraph n | eps' < M_jt n G} := fun G hG ↦ by
      rw [Set.mem_setOf_eq] at hG ⊢; have hb := htilde_le_Mjt n G; linarith only [hG, hb, hd_n]
    have hexp_eq : -2 * ϑ' ^ 2 * eps' ^ 2 * (n : ℝ) = -2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) := by
      dsimp [eps']; field_simp [hϑ'_mem.1.ne']
    rw [← hexp_eq]; exact (measureReal_mono hsub).trans ht_n
  have hunion_tilde : ∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ N : ℕ,
        ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
          (G : ∀ m : ℕ, Ω → LabeledGraph m),
          (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
          ∀ n ≥ N,
            ℙ.real {ω : Ω | ∃ m ≥ n, eps < tilde_M_jt m (G m ω)} ≤
              4 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) := by
    intro eps ϑ heps hϑ
    set ϑ' : ℝ := (1 + ϑ) / 2
    have hϑ'_mem : ϑ' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [ϑ']; linarith [hϑ.1], by dsimp [ϑ']; linarith [hϑ.2]⟩
    set eps' : ℝ := (ϑ / ϑ') * eps
    have heps'_pos : 0 < eps' := mul_pos (div_pos hϑ.1 hϑ'_mem.1) heps
    have hgap_pos : 0 < eps - eps' := by
      have hlt : ϑ / ϑ' < 1 := (div_lt_one hϑ'_mem.1).mpr (by dsimp [ϑ']; linarith [hϑ.2])
      have hm := mul_lt_mul_of_pos_right hlt heps
      dsimp [eps']; linarith only [hm]
    obtain ⟨N₁, hN₁⟩ := hunion_old heps'_pos hϑ'_mem
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hdelta_bm_zero.eventually (ge_mem_nhds hgap_pos))
    refine ⟨max N₁ N₂, ?_⟩
    intro Ω _ ℙ _ G hMarg n hn
    have hsub : {ω : Ω | ∃ m ≥ n, eps < tilde_M_jt m (G m ω)} ⊆
        {ω : Ω | ∃ m ≥ n, eps' < M_jt m (G m ω)} := by
      rintro ω ⟨m, hmn, hm⟩; refine ⟨m, hmn, ?_⟩
      have hb := htilde_le_Mjt m (G m ω)
      have hd := hN₂ m (le_trans (le_trans (le_max_right _ _) hn) hmn)
      linarith only [hm, hb, hd]
    have hexp_eq : -2 * ϑ' ^ 2 * eps' ^ 2 * (n : ℝ) = -2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) := by
      dsimp [eps']; field_simp [hϑ'_mem.1.ne']
    rw [← hexp_eq]; exact (measureReal_mono hsub).trans (hN₁ ℙ G hMarg n (le_trans (le_max_left _ _) hn))
  have hae_tilde : ∀ {Ω : Type u₃} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
      (G : ∀ m : ℕ, Ω → LabeledGraph m),
      (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
      ∀ᵐ ω ∂ℙ,
        Tendsto (fun n : ℕ ↦ tilde_X_chi n (G n ω)) atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ tilde_X_zeta n (G n ω)) atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ tilde_M_jt n (G n ω)) atTop (nhds 0) := by
    intro Ω _ ℙ _ G hMarg
    filter_upwards [hae_old ℙ G hMarg] with ω ⟨hc0, hz0, _⟩
    have hc_t : Tendsto (fun n : ℕ ↦ tilde_X_chi n (G n ω)) atTop (nhds 0) := by
      have hs := hc0.add hDelta_chi_zero; rw [add_zero] at hs
      exact hs.congr fun n ↦ ((hshift_eq n (G n ω)).1).symm
    have hz_t : Tendsto (fun n : ℕ ↦ tilde_X_zeta n (G n ω)) atTop (nhds 0) := by
      have hs := hz0.add hDelta_zeta_zero; rw [add_zero] at hs
      exact hs.congr fun n ↦ ((hshift_eq n (G n ω)).2).symm
    exact ⟨hc_t, hz_t, by simpa [tilde_M_jt] using hc_t.abs.max hz_t.abs⟩
  have hmean_chi_tilde : Tendsto tilde_meanChi atTop (nhds 0) := by
    have hs := hmean_chi_old.add hDelta_chi_zero; rw [add_zero] at hs
    exact hs.congr fun n ↦ ((hmean_shift n).1).symm
  have hmean_zeta_tilde : Tendsto tilde_meanZeta atTop (nhds 0) := by
    have hs := hmean_zeta_old.add hDelta_zeta_zero; rw [add_zero] at hs
    exact hs.congr fun n ↦ ((hmean_shift n).2).symm
  have hmean_jt_tilde :
      Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, tilde_M_jt n G ∂randomGraphMeasure n)
        atTop (nhds 0) := by
    have hub_lim : Tendsto (fun n : ℕ ↦
        (∫ G : LabeledGraph n, M_jt n G ∂randomGraphMeasure n) + delta_bm n) atTop (nhds 0) := by
      simpa using hmean_jt_old.add hdelta_bm_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim
      (Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦ le_trans (abs_nonneg _) (le_max_left _ _))
      (Eventually.of_forall fun n ↦ ?_)
    have hint_ub : (∫ G : LabeledGraph n, (M_jt n G + delta_bm n) ∂randomGraphMeasure n) =
        (∫ G : LabeledGraph n, M_jt n G ∂randomGraphMeasure n) + delta_bm n := by
      rw [integral_add Integrable.of_finite (integrable_const _)]
      simp [integral_const, probReal_univ]
    rw [← hint_ub]
    exact integral_mono Integrable.of_finite Integrable.of_finite (htilde_le_Mjt n)
  obtain ⟨hpsi2_M0, hpsi2_M0_zero, hsqExp_M0, hlp_M0⟩ :=
    abstract_single_n_orlicz_and_moments_v16 tilde_X_chi tilde_X_zeta
      hpsi2_Mc_tilde hmean_chi_tilde hmean_zeta_tilde
  refine ⟨htail_tilde, hunion_tilde, hae_tilde, hmean_chi_tilde, hmean_zeta_tilde, hmean_jt_tilde,
    hpsi2_M0, hpsi2_M0_zero, ?_, hsqExp_M0, hlp_M0,
    fun hT ↦ abstract_compactUniform_2d_cgf_mgf_v16 tilde_X_chi tilde_X_zeta
      hcgf_tilde hmean_chi_tilde hmean_zeta_tilde hT⟩
  intro _ _ ℙ _ G hMarg
  exact abstract_supJt_coupling_laws_v16.{u₄} r_star_chi_v16 r_star_zeta_v16 M_jt delta_bm
    hdelta_bm_zero htilde_le_Mjt hmean_chi_tilde hmean_zeta_tilde ℙ G hMarg
    (fun hn2 ↦ ((hsupJt_old ℙ G hMarg).1 hn2).2.1)

/-- **Complete Unconditional `v16` Theorem 9.1 `(i)–(iii)` Synthesis (`0` hypotheses):**
unifies all `v16` phase-transition, regularity, curvature, singularity, explicit closed-form
fourth-order benchmark (`n ≥ 5`, with `s₀(2) = s₀(4) = 0` and `s₀(n) > 0` for all `n ≥ 5`),
non-asymptotic single-coordinate and joint 2D CGF / tail / Orlicz `ψ₂` / central `L^p`, and
asymptotic single-coordinate and joint 2D sub-Gaussian / almost-sure / Orlicz `ψ₂` / moment /
compact-uniform `[-T, T]²` CGF-MGF laws for `(X̃_n^χ, X̃_n^ζ, M̃_n)`. -/
theorem erdos625_explicitIndividualLaws_and_criticalCurvature_unconditional.{u₁, u₂, u₃, u₄} :
    let F_star : ℝ → ℝ := fun d ↦
      if d ≤ criticalPhaseX0 then
        cappedDualValue Sge1 (capThresholdTheta d) (phaseTarget d)
      else
        dualValue Sge1 (phaseTarget d)
    let Psi : ℝ → ℝ := fun d ↦
      (dualValue Sge1 (phaseTarget d) - F_star d) / (4 * Real.log 2)
    let g_prime : ℝ → ℝ := fun p ↦ (-p - Real.log (1 - p)) / p ^ 2
    let p1_0 : ℝ := p1Inf criticalPhaseX0
    let lam_0 : ℝ := sge1Tilt (phaseTarget criticalPhaseX0)
    let V_Sge1 : ℝ → ℝ := fun l ↦ extendedGaussianRawVariance q (l - 2 * q)
    let kappa_0 : ℝ :=
      (deriv phiInf criticalPhaseX0) ^ 2 * V_Sge1 lam_0 /
        (4 * Real.log 2 * p1_0 * (1 - p1_0) ^ 2 * (g_prime p1_0) ^ 2 *
          V_Sge1 (lam_0 - Real.log 2))
    let kappa_sing : ℝ :=
      (sge1Tilt (phaseTarget 0) - sge1Tilt (phaseTarget 0 - 1) - Real.log 2) /
          (4 * Real.log 2) +
        (1 / 4 : ℝ) * Real.log (Real.log 2 * partitionFn Sge1 (sge1Tilt (phaseTarget 0 - 1)))
    let kappa_st : ℝ :=
      3 - Real.log 2 + (1 - 2 / Real.log 2) * Real.log (Real.log 2) -
        (1 / 2 : ℝ) * Real.log (Real.pi * Real.log 2)
    let Upsilon : ℝ → ℝ := fun d ↦
      kappa_st + (Real.log 2 / 2) * (phaseTarget d) ^ 2 + dualValue Sge1 (phaseTarget d)
    let Upsilon_star : ℝ → ℝ := fun d ↦
      kappa_st + (Real.log 2 / 2) * (phaseTarget d) ^ 2 + F_star d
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
    let tilde_X_chi : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_star_chi n)
    let tilde_X_zeta : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_star_zeta n)
    let tilde_meanChi : ℕ → ℝ := fun n ↦
      ∫ H : LabeledGraph n, tilde_X_chi n H ∂randomGraphMeasure n
    let tilde_meanZeta : ℕ → ℝ := fun n ↦
      ∫ H : LabeledGraph n, tilde_X_zeta n H ∂randomGraphMeasure n
    let tilde_M_c : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      max |tilde_X_chi n G - tilde_meanChi n| |tilde_X_zeta n G - tilde_meanZeta n|
    let tilde_M_jt : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      max |tilde_X_chi n G| |tilde_X_zeta n G|
    let Y : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) *
        ((chromaticNumberNat G : ℝ) - (cochromaticNumber G : ℝ))
    -- Part (i): Complete `C¹((0,1)) ∩ C²((0,x₀)) \ C²((0,1))` regularity, critical curvature `κ₀`,
    -- zero-phase singularity `κ_sing`, `[43/10, 9]` quadratic sandwich, and explicit benchmarks:
    ((ContinuousOn F_star (Set.Ico (0 : ℝ) 1) ∧
      ContinuousOn Psi (Set.Ico (0 : ℝ) 1) ∧
      ContDiffOn ℝ 1 Psi (Set.Ioo (0 : ℝ) 1) ∧
      ContDiffOn ℝ 2 Psi (Set.Ioo (0 : ℝ) criticalPhaseX0) ∧
      ¬ ContDiffOn ℝ 2 Psi (Set.Ioo (0 : ℝ) 1) ∧
      ConvexOn ℝ (Set.Ico (0 : ℝ) 1) Psi ∧
      StrictAntiOn Psi (Set.Icc (0 : ℝ) criticalPhaseX0) ∧
      StrictConvexOn ℝ (Set.Icc (0 : ℝ) criticalPhaseX0) Psi ∧
      (73 / 10000 : ℝ) < Psi 0 ∧ Psi 0 < 731 / 100000 ∧
      Psi (1 / 80) < 16 / 10000 ∧
      HasDerivAt Psi 0 criticalPhaseX0 ∧ deriv Psi criticalPhaseX0 = 0 ∧
      (∀ d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0, (43 / 5 : ℝ) < deriv (deriv Psi) d) ∧
      (∀ d ∈ Set.Icc (0 : ℝ) criticalPhaseX0,
        (43 / 10 : ℝ) * (criticalPhaseX0 - d) ^ 2 ≤ Psi d ∧
          Psi d ≤ 9 * (criticalPhaseX0 - d) ^ 2) ∧
      (∀ d ∈ Set.Ico (0 : ℝ) criticalPhaseX0, 0 < Psi d) ∧
      (∀ d ∈ Set.Ico criticalPhaseX0 1, Psi d = 0)) ∧
     ((43 / 5 : ℝ) < kappa_0 ∧ kappa_0 < 44 / 5 ∧
      Tendsto (deriv (deriv Psi)) (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0))
        (nhds kappa_0) ∧
      Tendsto (deriv (deriv Psi)) (nhdsWithin criticalPhaseX0 (Set.Ioi criticalPhaseX0))
        (nhds 0) ∧
      Tendsto (fun d : ℝ ↦ Psi d / (criticalPhaseX0 - d) ^ 2)
        (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0)) (nhds (kappa_0 / 2)) ∧
      (22 / 25 : ℝ) < kappa_sing ∧ kappa_sing < 89 / 100 ∧
      Tendsto (fun d : ℝ ↦ deriv Psi d - (1 / 4 : ℝ) * Real.log d)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds kappa_sing) ∧
      Tendsto (fun d : ℝ ↦ deriv Psi d / Real.log (1 / d))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 4 : ℝ))) ∧
      Tendsto (fun d : ℝ ↦ (Psi 0 - Psi d) / (d * Real.log (1 / d)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 4 : ℝ))) ∧
     ((260876 / 100000 : ℝ) < kappa_st ∧ kappa_st < 260877 / 100000 ∧
      (∀ d : ℝ, Upsilon_star d = Upsilon d - 4 * Real.log 2 * Psi d) ∧
      ContinuousOn Upsilon (Set.Ico (0 : ℝ) 1) ∧
      ContinuousOn Upsilon_star (Set.Ico (0 : ℝ) 1) ∧
      (phaseRootS0 2 = 0 ∧ phaseRootS0 4 = 0 ∧ ∀ {n : ℕ}, 5 ≤ n → 0 < phaseRootS0 n) ∧
      (∀ {n : ℕ}, 5 ≤ n →
        r_star_chi n - r_star_zeta n = (1 / 4 : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3)) ∧
      (∀ {n : ℕ}, 5 ≤ n → ∀ G : LabeledGraph n,
        Y n G - 1 / 4 = tilde_X_chi n G - tilde_X_zeta n G))) ∧
    -- Part (ii): Non-asymptotic single-coordinate & joint 2D CGF, tail, Orlicz `ψ₂`, and central `L^p`:
    ((∀ {n : ℕ}, 2 ≤ n → ∀ s t : ℝ,
        0 ≤ Real.log (∫ G : LabeledGraph n,
            Real.exp (s * tilde_X_chi n G + t * tilde_X_zeta n G) ∂randomGraphMeasure n) -
            (s * tilde_meanChi n + t * tilde_meanZeta n) ∧
          Real.log (∫ G : LabeledGraph n,
            Real.exp (s * tilde_X_chi n G + t * tilde_X_zeta n G) ∂randomGraphMeasure n) -
            (s * tilde_meanChi n + t * tilde_meanZeta n) ≤
          (|s| + |t|) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ))) ∧
      ((∀ {n : ℕ}, 2 ≤ n → ∀ {u_thr : ℝ}, 0 ≤ u_thr →
          (randomGraphMeasure n).real {G : LabeledGraph n | u_thr ≤ |tilde_X_chi n G - tilde_meanChi n|} ≤
            2 * Real.exp (-2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) ∧
          (randomGraphMeasure n).real {G : LabeledGraph n | u_thr ≤ |tilde_X_zeta n G - tilde_meanZeta n|} ≤
            2 * Real.exp (-2 * u_thr ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
        (∀ {n : ℕ}, 2 ≤ n →
          let S_chi_c : Set ℝ := {s : ℝ | 0 < s ∧
            (∫ G : LabeledGraph n, Real.exp ((tilde_X_chi n G - tilde_meanChi n) ^ 2 / s ^ 2)
              ∂randomGraphMeasure n) ≤ 2}
          let S_zeta_c : Set ℝ := {s : ℝ | 0 < s ∧
            (∫ G : LabeledGraph n, Real.exp ((tilde_X_zeta n G - tilde_meanZeta n) ^ 2 / s ^ 2)
              ∂randomGraphMeasure n) ≤ 2}
          (S_chi_c.Nonempty ∧ BddBelow S_chi_c ∧
            sInf S_chi_c ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) ∧
          (S_zeta_c.Nonempty ∧ BddBelow S_zeta_c ∧
            sInf S_zeta_c ≤ Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ))) ∧
        (∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℝ}, 1 ≤ p →
          (∫ G : LabeledGraph n, |tilde_X_chi n G - tilde_meanChi n| ^ p ∂randomGraphMeasure n) ≤
            2 * (p * (Real.logb 2 (n : ℝ)) ^ 6 / (4 * Real.exp 1 * (n : ℝ))) ^ (p / 2) ∧
          (∫ G : LabeledGraph n, |tilde_X_zeta n G - tilde_meanZeta n| ^ p ∂randomGraphMeasure n) ≤
            2 * (p * (Real.logb 2 (n : ℝ)) ^ 6 / (4 * Real.exp 1 * (n : ℝ))) ^ (p / 2))) ∧
      (∀ {n : ℕ}, 2 ≤ n →
        let S_Mc : Set ℝ := {s : ℝ | 0 < s ∧
          (∫ G : LabeledGraph n, Real.exp ((tilde_M_c n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
        S_Mc.Nonempty ∧ BddBelow S_Mc ∧
          sInf S_Mc ≤ Real.sqrt 2 * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) ∧
      (∀ {Ω : Type u₁} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
        (G : ∀ m : ℕ, Ω → LabeledGraph m),
        (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
        ∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
          let SupChi : Ω → ℝ := fun ω ↦
            ⨆ m : {m : ℕ // n ≤ m}, |tilde_X_chi m.1 (G m.1 ω) - tilde_meanChi m.1|
          let SupZeta : Ω → ℝ := fun ω ↦
            ⨆ m : {m : ℕ // n ≤ m}, |tilde_X_zeta m.1 (G m.1 ω) - tilde_meanZeta m.1|
          let SupMc : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, tilde_M_c m.1 (G m.1 ω)
          let S_supChi : Set ℝ := {s : ℝ | 0 < s ∧
            Integrable (fun ω ↦ Real.exp ((SupChi ω) ^ 2 / s ^ 2)) ℙ ∧
            (∫ ω : Ω, Real.exp ((SupChi ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
          let S_supZeta : Set ℝ := {s : ℝ | 0 < s ∧
            Integrable (fun ω ↦ Real.exp ((SupZeta ω) ^ 2 / s ^ 2)) ℙ ∧
            (∫ ω : Ω, Real.exp ((SupZeta ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
          let S_supMc : Set ℝ := {s : ℝ | 0 < s ∧
            Integrable (fun ω ↦ Real.exp ((SupMc ω) ^ 2 / s ^ 2)) ℙ ∧
            (∫ ω : Ω, Real.exp ((SupMc ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
          (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ tilde_M_c m.1 (G m.1 ω))) ∧
            AEStronglyMeasurable SupMc ℙ ∧
            S_supChi.Nonempty ∧ BddBelow S_supChi ∧
            S_supZeta.Nonempty ∧ BddBelow S_supZeta ∧
            S_supMc.Nonempty ∧ BddBelow S_supMc ∧
            sInf S_supChi ≤ sInf S_supMc ∧
            sInf S_supZeta ≤ sInf S_supMc ∧
            sInf S_supMc ≤
              2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))) ∧
    -- Part (iii): Full-sequence single-coordinate & joint 2D laws for `(tilde_X_chi, tilde_X_zeta, tilde_M_jt)`:
    (let S_chi0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
        (∫ G : LabeledGraph n, Real.exp ((tilde_X_chi n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
     let S_zeta0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
        (∫ G : LabeledGraph n, Real.exp ((tilde_X_zeta n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
     let S_M0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
        (∫ G : LabeledGraph n, Real.exp ((tilde_M_jt n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
     ((∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
         ∀ᶠ n : ℕ in atTop,
           (randomGraphMeasure n).real {G : LabeledGraph n | eps < |tilde_X_chi n G|} ≤
             2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
       (∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
         ∃ N : ℕ,
           ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
             (G : ∀ m : ℕ, Ω → LabeledGraph m),
             (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
             ∀ n ≥ N,
               ℙ.real {ω : Ω | ∃ m ≥ n, eps < |tilde_X_chi m (G m ω)|} ≤
                 2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
       (∀ {n : ℕ}, 2 ≤ n →
         (S_chi0 n).Nonempty ∧ BddBelow (S_chi0 n) ∧
           sInf (S_chi0 n) ≤
             Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
               |tilde_meanChi n| / Real.sqrt (Real.log 2)) ∧
       Tendsto (fun n : ℕ ↦ sInf (S_chi0 n)) atTop (nhds 0) ∧
       (∀ {Ω : Type u₄} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
         (G : ∀ m : ℕ, Ω → LabeledGraph m),
         (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
         let SupMeanChi : ℕ → ℝ := fun n ↦ ⨆ m : {m : ℕ // n ≤ m}, |tilde_meanChi m.1|
         let SupChi0 : ℕ → Ω → ℝ := fun n ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |tilde_X_chi m.1 (G m.1 ω)|
         let S_supChi0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
           Integrable (fun ω ↦ Real.exp ((SupChi0 n ω) ^ 2 / s ^ 2)) ℙ ∧
           (∫ ω : Ω, Real.exp ((SupChi0 n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
         (∀ {n : ℕ}, 2 ≤ n →
           BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |tilde_meanChi m.1|) ∧
           (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |tilde_X_chi m.1 (G m.1 ω)|)) ∧
           AEStronglyMeasurable (SupChi0 n) ℙ) ∧
         (∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
           (S_supChi0 n).Nonempty ∧ BddBelow (S_supChi0 n) ∧
             sInf (S_supChi0 n) ≤
               2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
                 SupMeanChi n / Real.sqrt (Real.log 2)) ∧
         Tendsto (fun n : ℕ ↦ sInf (S_supChi0 n)) atTop (nhds 0) ∧
         (∀ {M : ℝ}, 0 ≤ M →
           (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ Real.exp (M * (SupChi0 n ω) ^ 2)) ℙ) ∧
             Tendsto (fun n : ℕ ↦ ∫ ω : Ω, Real.exp (M * (SupChi0 n ω) ^ 2) ∂ℙ) atTop (nhds 1)) ∧
         (∀ {p : ℝ}, 1 ≤ p →
           (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ (SupChi0 n ω) ^ p) ℙ) ∧
             Tendsto (fun n : ℕ ↦ ∫ ω : Ω, (SupChi0 n ω) ^ p ∂ℙ) atTop (nhds 0))) ∧
       (∀ {M : ℝ}, 0 ≤ M →
         Tendsto (fun n : ℕ ↦
             ∫ G : LabeledGraph n, Real.exp (M * (tilde_X_chi n G) ^ 2) ∂randomGraphMeasure n)
           atTop (nhds 1)) ∧
       (∀ {p : ℝ}, 1 ≤ p →
         Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, |tilde_X_chi n G| ^ p ∂randomGraphMeasure n)
           atTop (nhds 0))) ∧
     ((∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
         ∀ᶠ n : ℕ in atTop,
           (randomGraphMeasure n).real {G : LabeledGraph n | eps < |tilde_X_zeta n G|} ≤
             2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
       (∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
         ∃ N : ℕ,
           ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
             (G : ∀ m : ℕ, Ω → LabeledGraph m),
             (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
             ∀ n ≥ N,
               ℙ.real {ω : Ω | ∃ m ≥ n, eps < |tilde_X_zeta m (G m ω)|} ≤
                 2 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
       (∀ {n : ℕ}, 2 ≤ n →
         (S_zeta0 n).Nonempty ∧ BddBelow (S_zeta0 n) ∧
           sInf (S_zeta0 n) ≤
             Real.sqrt (2 / 3) * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
               |tilde_meanZeta n| / Real.sqrt (Real.log 2)) ∧
       Tendsto (fun n : ℕ ↦ sInf (S_zeta0 n)) atTop (nhds 0) ∧
       (∀ {Ω : Type u₄} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
         (G : ∀ m : ℕ, Ω → LabeledGraph m),
         (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
         let SupMeanZeta : ℕ → ℝ := fun n ↦ ⨆ m : {m : ℕ // n ≤ m}, |tilde_meanZeta m.1|
         let SupZeta0 : ℕ → Ω → ℝ := fun n ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |tilde_X_zeta m.1 (G m.1 ω)|
         let S_supZeta0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
           Integrable (fun ω ↦ Real.exp ((SupZeta0 n ω) ^ 2 / s ^ 2)) ℙ ∧
           (∫ ω : Ω, Real.exp ((SupZeta0 n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
         (∀ {n : ℕ}, 2 ≤ n →
           BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |tilde_meanZeta m.1|) ∧
           (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |tilde_X_zeta m.1 (G m.1 ω)|)) ∧
           AEStronglyMeasurable (SupZeta0 n) ℙ) ∧
         (∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
           (S_supZeta0 n).Nonempty ∧ BddBelow (S_supZeta0 n) ∧
             sInf (S_supZeta0 n) ≤
               2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
                 SupMeanZeta n / Real.sqrt (Real.log 2)) ∧
         Tendsto (fun n : ℕ ↦ sInf (S_supZeta0 n)) atTop (nhds 0) ∧
         (∀ {M : ℝ}, 0 ≤ M →
           (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ Real.exp (M * (SupZeta0 n ω) ^ 2)) ℙ) ∧
             Tendsto (fun n : ℕ ↦ ∫ ω : Ω, Real.exp (M * (SupZeta0 n ω) ^ 2) ∂ℙ) atTop (nhds 1)) ∧
         (∀ {p : ℝ}, 1 ≤ p →
           (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ (SupZeta0 n ω) ^ p) ℙ) ∧
             Tendsto (fun n : ℕ ↦ ∫ ω : Ω, (SupZeta0 n ω) ^ p ∂ℙ) atTop (nhds 0))) ∧
       (∀ {M : ℝ}, 0 ≤ M →
         Tendsto (fun n : ℕ ↦
             ∫ G : LabeledGraph n, Real.exp (M * (tilde_X_zeta n G) ^ 2) ∂randomGraphMeasure n)
           atTop (nhds 1)) ∧
       (∀ {p : ℝ}, 1 ≤ p →
         Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, |tilde_X_zeta n G| ^ p ∂randomGraphMeasure n)
           atTop (nhds 0))) ∧
     (∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
       ∀ᶠ n : ℕ in atTop,
         (randomGraphMeasure n).real {G : LabeledGraph n | eps < tilde_M_jt n G} ≤
           4 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
     (∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
       ∃ N : ℕ,
         ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
           (G : ∀ m : ℕ, Ω → LabeledGraph m),
           (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
           ∀ n ≥ N,
             ℙ.real {ω : Ω | ∃ m ≥ n, eps < tilde_M_jt m (G m ω)} ≤
               4 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
     (∀ {Ω : Type u₃} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
       (G : ∀ m : ℕ, Ω → LabeledGraph m),
       (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
       ∀ᵐ ω ∂ℙ,
         Tendsto (fun n : ℕ ↦ tilde_X_chi n (G n ω)) atTop (nhds 0) ∧
         Tendsto (fun n : ℕ ↦ tilde_X_zeta n (G n ω)) atTop (nhds 0) ∧
         Tendsto (fun n : ℕ ↦ tilde_M_jt n (G n ω)) atTop (nhds 0)) ∧
     Tendsto tilde_meanChi atTop (nhds 0) ∧
     Tendsto tilde_meanZeta atTop (nhds 0) ∧
     Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, tilde_M_jt n G ∂randomGraphMeasure n)
       atTop (nhds 0) ∧
     (∀ {n : ℕ}, 2 ≤ n →
       (S_M0 n).Nonempty ∧ BddBelow (S_M0 n) ∧
         sInf (S_M0 n) ≤
           Real.sqrt 2 * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
             max |tilde_meanChi n| |tilde_meanZeta n| / Real.sqrt (Real.log 2)) ∧
     Tendsto (fun n : ℕ ↦ sInf (S_M0 n)) atTop (nhds 0) ∧
     (∀ {Ω : Type u₄} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
       (G : ∀ m : ℕ, Ω → LabeledGraph m),
       (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
       let SupMeanJt : ℕ → ℝ :=
         fun n ↦ ⨆ m : {m : ℕ // n ≤ m}, max |tilde_meanChi m.1| |tilde_meanZeta m.1|
       let SupJt : ℕ → Ω → ℝ := fun n ω ↦ ⨆ m : {m : ℕ // n ≤ m}, tilde_M_jt m.1 (G m.1 ω)
       let S_supJt : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
         Integrable (fun ω ↦ Real.exp ((SupJt n ω) ^ 2 / s ^ 2)) ℙ ∧
         (∫ ω : Ω, Real.exp ((SupJt n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
       (∀ {n : ℕ}, 2 ≤ n →
         BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ max |tilde_meanChi m.1| |tilde_meanZeta m.1|) ∧
         (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ tilde_M_jt m.1 (G m.1 ω))) ∧
         AEStronglyMeasurable (SupJt n) ℙ) ∧
       (∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
         (S_supJt n).Nonempty ∧ BddBelow (S_supJt n) ∧
           sInf (S_supJt n) ≤
             2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
               SupMeanJt n / Real.sqrt (Real.log 2)) ∧
       Tendsto (fun n : ℕ ↦ sInf (S_supJt n)) atTop (nhds 0) ∧
       (∀ {M : ℝ}, 0 ≤ M →
         (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ Real.exp (M * (SupJt n ω) ^ 2)) ℙ) ∧
           Tendsto (fun n : ℕ ↦ ∫ ω : Ω, Real.exp (M * (SupJt n ω) ^ 2) ∂ℙ) atTop (nhds 1)) ∧
       (∀ {p : ℝ}, 1 ≤ p →
         (∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ (SupJt n ω) ^ p) ℙ) ∧
           Tendsto (fun n : ℕ ↦ ∫ ω : Ω, (SupJt n ω) ^ p ∂ℙ) atTop (nhds 0))) ∧
     (∀ {M : ℝ}, 0 ≤ M →
       Tendsto (fun n : ℕ ↦
           ∫ G : LabeledGraph n, Real.exp (M * (tilde_M_jt n G) ^ 2) ∂randomGraphMeasure n)
         atTop (nhds 1)) ∧
     (∀ {p : ℝ}, 1 ≤ p →
       Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, (tilde_M_jt n G) ^ p ∂randomGraphMeasure n)
         atTop (nhds 0)) ∧
     (∀ {T : ℝ}, 0 ≤ T →
       TendstoUniformlyOn
         (fun n (st : ℝ × ℝ) ↦
           Real.log (∫ G : LabeledGraph n,
             Real.exp (st.1 * tilde_X_chi n G + st.2 * tilde_X_zeta n G) ∂randomGraphMeasure n))
         (fun _ ↦ 0) atTop (Set.Icc (-T) T ×ˢ Set.Icc (-T) T) ∧
       TendstoUniformlyOn
         (fun n (st : ℝ × ℝ) ↦
           ∫ G : LabeledGraph n,
             Real.exp (st.1 * tilde_X_chi n G + st.2 * tilde_X_zeta n G) ∂randomGraphMeasure n)
         (fun _ ↦ 1) atTop (Set.Icc (-T) T ×ˢ Set.Icc (-T) T) ∧
       Tendsto
         (fun n : ℕ ↦ sSup ((fun st : ℝ × ℝ ↦
           |Real.log (∫ G : LabeledGraph n,
             Real.exp (st.1 * tilde_X_chi n G + st.2 * tilde_X_zeta n G) ∂randomGraphMeasure n)|) ''
           (Set.Icc (-T) T ×ˢ Set.Icc (-T) T)))
         atTop (nhds 0) ∧
       Tendsto
         (fun n : ℕ ↦ sSup ((fun st : ℝ × ℝ ↦
           |(∫ G : LabeledGraph n,
             Real.exp (st.1 * tilde_X_chi n G + st.2 * tilde_X_zeta n G) ∂randomGraphMeasure n) - 1|) ''
           (Set.Icc (-T) T ×ˢ Set.Icc (-T) T)))
         atTop (nhds 0))) := by
  intro F_star Psi _ _ _ _ kappa_0 kappa_sing
    kappa_st Upsilon Upsilon_star r_star_chi r_star_zeta
    tilde_X_chi tilde_X_zeta tilde_meanChi tilde_meanZeta tilde_M_c tilde_M_jt Y
  obtain ⟨hF_cont, hPsi_cont, _, hC1_01, hConv_01, hAnti_Psi, hSConv_Psi,
    _, hPsi0_lo, hPsi0_hi, _, hd_x0, hderiv_x0, _, _, hPsi_pos, hPsi_zero⟩ :=
    boundaryPenaltyPsi_c1_convex_and_quadratic_bounds.2.2.2
  obtain ⟨_, _, ⟨_, hC2_0x0, hnot_C2_01⟩, hPsi_d2_gt,
    ⟨hk0_lo, hk0_hi, htend_d2_l, htend_d2_r, htend_quad_x0, _, _⟩,
    ⟨hks_lo, hks_hi, htend_sing, htend_d1_r, htend_sec_r⟩,
    ⟨hPsi_80, hPsi_sand⟩⟩ := boundaryPenaltyPsi_c2_criticalCurvature_and_sharpBounds
  obtain ⟨⟨hkst_lo, hkst_hi⟩, ⟨hUps_rel, hUps_cont, hUps_star_cont, _⟩, _,
    ⟨hs0_pkg, hr_diff, hY_id, _⟩⟩ := explicit_fourthOrder_corridorRoot_and_benchmarks
  obtain ⟨hpart_ii_single, hpart_ii_sup⟩ :=
    single_coord_part_ii_tilde_v16.{u₁} r_star_chi r_star_zeta
  obtain ⟨⟨hcgf_tilde, hpsi2_Mc_tilde⟩, hjoint_iii⟩ :=
    joint2D_part_ii_iii_tilde_v16.{u₂, u₃, u₄}
  obtain ⟨hsingle_iii_chi, hsingle_iii_zeta⟩ :=
    single_coord_part_iii_both_v16.{u₂, u₄}
  exact ⟨⟨⟨hF_cont, hPsi_cont, hC1_01, hC2_0x0, hnot_C2_01, hConv_01, hAnti_Psi, hSConv_Psi,
      hPsi0_lo, hPsi0_hi, hPsi_80, hd_x0, hderiv_x0, hPsi_d2_gt, hPsi_sand, hPsi_pos, hPsi_zero⟩,
    ⟨hk0_lo, hk0_hi, htend_d2_l, htend_d2_r, htend_quad_x0,
      hks_lo, hks_hi, htend_sing, htend_d1_r, htend_sec_r⟩,
    ⟨hkst_lo, hkst_hi, hUps_rel, hUps_cont, hUps_star_cont, hs0_pkg, hr_diff,
      fun hn5 G ↦ hY_id hn5 G⟩⟩,
    ⟨hcgf_tilde, hpart_ii_single, hpsi2_Mc_tilde, hpart_ii_sup⟩,
    ⟨hsingle_iii_chi, hsingle_iii_zeta, hjoint_iii⟩⟩

end

end Erdos625HP
