import Erdos625HP.IndividualLawsAndMovingCorridor

/-!
# v15 Smooth Convex Boundary Penalty `Ψ(δ)`, Sharp `|a| + |b|` Oscillation (`Corollary 8.1`), and Joint 2D Individual Laws (`Theorem 9.1(i)–(iii)`)

This module formalizes all `v15` mathematical upgrades across the Abstract, Introduction,
`Lemma 5.2(i)` (`Appendix B`), `Corollary 8.1`, and `Theorem 9.1(i)–(iii)` using **zero** public
definitions (`0` public `def`/`abbrev`/`structure` declarations) and only the standard Lean kernel
foundations (`propext`, `Classical.choice`, `Quot.sound`):

1. **Corollary 8.1 — Sharp `|a| + |b|` vertex-star oscillation (`n ≥ 3`), covariance bound
   `|Cov(χ(G_n), ζ(G_n))| ≤ (n - 1) / 4`, and general `(a, b) ≠ (0, 0)` sub-Gaussian package:**
   - `sharp_linearCombination_oscillation_and_cor81` (`0` external hypotheses).

2. **Lemma 5.2(i) & Theorem 9.1(i) — `C¹((0, 1))` regularity, strict convexity (`Ψ'' > 8` on
   `(0, x₀)`), endpoint bounds (`0.00730 < Ψ(0) < 0.00731`), slope limits (`Ψ'(0⁺) = -∞`,
   `Ψ'(x₀) = 0`), and quadratic sandwich `4(x₀ - δ)² ≤ Ψ(δ) ≤ 35(x₀ - δ)²` on `[0, x₀]`:**
   - `boundaryPenaltyPsi_c1_convex_and_quadratic_bounds` (`0` external hypotheses).

3. **Theorem 9.1(i)–(iii) — Complete `v15` unconditional synthesis combining smooth convex `Ψ(δ)`,
   joint 2D CGF bounds, `M_n^∘` & `sup_{m ≥ n} M_m^∘` Orlicz `ψ₂` bounds, joint `M_n` & `S_n^jt`
   tails/moments, and compact-uniform `[-T, T]²` 2D CGF/MGF convergence:**
   - `erdos625_individualLaws_smooth_and_joint2D_unconditional` (`0` external hypotheses).
-/

namespace Erdos625HP

open Erdos625 Erdos625.FiveSizeEntropyGap FiveSizePhaseGainSharp FiveSizePhaseGainCertificate
open Filter Asymptotics MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

noncomputable section

set_option autoImplicit false

/-!
## 1. Sharp `|a| + |b|` Vertex-Star Oscillation, Covariance, and General `(a, b)` Corollary 8.1
-/

private theorem linearCombination_vertexDeletion_le
    {n : ℕ} (a b : ℝ) {G H : LabeledGraph n} {i : Fin n}
    (hGH : G.induce {v : Fin n | v ≠ i} = H.induce {v : Fin n | v ≠ i}) :
    |(a * (chromaticNumberNat G : ℝ) + b * (cochromaticNumber G : ℝ)) -
      (a * (chromaticNumberNat H : ℝ) + b * (cochromaticNumber H : ℝ))| ≤ |a| + |b| := by
  have hchi : |(chromaticNumberNat G : ℝ) - (chromaticNumberNat H : ℝ)| ≤ 1 :=
    chromaticNumberNat_hasVertexDeletionOscillation n i G H hGH
  have hzeta : |(cochromaticNumber G : ℝ) - (cochromaticNumber H : ℝ)| ≤ 1 :=
    cochromaticNumber_hasVertexDeletionOscillation n i G H hGH
  have hrw :
      (a * (chromaticNumberNat G : ℝ) + b * (cochromaticNumber G : ℝ)) -
        (a * (chromaticNumberNat H : ℝ) + b * (cochromaticNumber H : ℝ)) =
      a * ((chromaticNumberNat G : ℝ) - (chromaticNumberNat H : ℝ)) +
        b * ((cochromaticNumber G : ℝ) - (cochromaticNumber H : ℝ)) := by ring
  rw [hrw]
  calc |a * ((chromaticNumberNat G : ℝ) - (chromaticNumberNat H : ℝ)) +
          b * ((cochromaticNumber G : ℝ) - (cochromaticNumber H : ℝ))|
      ≤ |a * ((chromaticNumberNat G : ℝ) - (chromaticNumberNat H : ℝ))| +
          |b * ((cochromaticNumber G : ℝ) - (cochromaticNumber H : ℝ))| := abs_add_le _ _
    _ = |a| * |(chromaticNumberNat G : ℝ) - (chromaticNumberNat H : ℝ)| +
          |b| * |(cochromaticNumber G : ℝ) - (cochromaticNumber H : ℝ)| := by
          rw [abs_mul, abs_mul]
    _ ≤ |a| * 1 + |b| * 1 := add_le_add
          (mul_le_mul_of_nonneg_left hchi (abs_nonneg a))
          (mul_le_mul_of_nonneg_left hzeta (abs_nonneg b))
    _ = |a| + |b| := by ring

private theorem exists_vertexDeletion_sameSign_attainment
    {n : ℕ} (hn : 3 ≤ n) {a b : ℝ} (hab : 0 ≤ a * b) :
    ∃ (G H : LabeledGraph n) (i : Fin n),
      H = ⊥ ∧
      G.induce {v : Fin n | v ≠ i} = H.induce {v : Fin n | v ≠ i} ∧
      chromaticNumberNat G = 2 ∧
      cochromaticNumber G = 2 ∧
      chromaticNumberNat H = 1 ∧
      cochromaticNumber H = 1 ∧
      |(a * (chromaticNumberNat G : ℝ) + b * (cochromaticNumber G : ℝ)) -
        (a * (chromaticNumberNat H : ℝ) + b * (cochromaticNumber H : ℝ))| = |a| + |b| := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let vn : Fin n := ⟨n - 1, by omega⟩
  have hv0_ne_vn : v0 ≠ vn := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [v0, vn] at hv; omega
  have hv0_ne_v1 : v0 ≠ v1 := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [v0, v1] at hv; omega
  have hv1_ne_vn : v1 ≠ vn := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [v1, vn] at hv; omega
  let H : LabeledGraph n := ⊥
  let G : LabeledGraph n :=
    { Adj := fun u v ↦ (u = v0 ∧ v = vn) ∨ (u = vn ∧ v = v0)
      symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ hv0_ne_vn (h1.symm.trans h2))
        (fun ⟨h1, h2⟩ ↦ hv0_ne_vn (h2.symm.trans h1))⟩ }
  have hind : G.induce {v : Fin n | v ≠ vn} = H.induce {v : Fin n | v ≠ vn} := by
    ext u v
    change ((u : Fin n) = v0 ∧ (v : Fin n) = vn) ∨ ((u : Fin n) = vn ∧ (v : Fin n) = v0) ↔ False
    exact ⟨fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ v.2 h2) (fun ⟨h1, _⟩ ↦ u.2 h1), False.elim⟩
  have hchiH : chromaticNumberNat H = 1 := by
    apply le_antisymm
    · have hCol1 : H.Colorable 1 := ⟨SimpleGraph.Coloring.mk (fun _ ↦ (0 : Fin 1))
        fun {_ _} h ↦ False.elim h⟩
      unfold chromaticNumberNat
      exact ENat.toNat_le_of_le_coe hCol1.chromaticNumber_le
    · by_contra hlt
      have h0 : chromaticNumberNat H = 0 := by omega
      obtain ⟨C⟩ := h0 ▸ colorable_chromaticNumberNat H
      exact Fin.elim0 (C v0)
  have hzetaH : cochromaticNumber H = 1 := by
    apply le_antisymm
    · refine cochromaticNumber_le_of_coColorable H ⟨{
        color := fun _ ↦ (0 : Fin 1)
        kind := fun _ ↦ .independent
        valid := fun _ _ _ _ _ _ hadj ↦ hadj }⟩
    · by_contra hlt
      have h0 : cochromaticNumber H = 0 := by omega
      obtain ⟨C⟩ := h0 ▸ coColorable_cochromaticNumber H
      exact Fin.elim0 (C.color v0)
  have hchiG : chromaticNumberNat G = 2 := by
    apply le_antisymm
    · have hCol2 : G.Colorable 2 := by
        refine ⟨SimpleGraph.Coloring.mk (fun v : Fin n ↦ if v = vn then (1 : Fin 2) else 0) ?_⟩
        intro u v huv heq
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [hv0_ne_vn] at heq
        · simp [hv0_ne_vn] at heq
      unfold chromaticNumberNat
      exact ENat.toNat_le_of_le_coe hCol2.chromaticNumber_le
    · by_contra hlt
      have hle1 : chromaticNumberNat G ≤ 1 := by omega
      obtain ⟨C⟩ := colorable_chromaticNumberNat G
      have hadj : G.Adj v0 vn := Or.inl ⟨rfl, rfl⟩
      have hne_c : C v0 ≠ C vn := C.valid hadj
      have hval0 := (C v0).2
      have hvaln := (C vn).2
      exact hne_c (Fin.ext (by omega))
  have hzetaG : cochromaticNumber G = 2 := by
    apply le_antisymm
    · refine cochromaticNumber_le_of_coColorable G ⟨{
        color := fun v ↦ if v = vn then (1 : Fin 2) else 0
        kind := fun _ ↦ .independent
        valid := by
          intro c x hx y hy _ hadj
          rw [Set.mem_setOf_eq] at hx hy
          rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [hv0_ne_vn] at hx hy; omega
          · simp [hv0_ne_vn] at hx hy; omega }⟩
    · by_contra hlt
      have hle1 : cochromaticNumber G ≤ 1 := by omega
      obtain ⟨C⟩ := (coColorable_iff_cochromaticNumber_le G).mpr hle1
      cases hk0 : C.kind 0 with
      | independent =>
        have h0 : C.color v0 = 0 := Subsingleton.elim _ _
        have hn' : C.color vn = 0 := Subsingleton.elim _ _
        exact C.valid_independent hk0 h0 hn' hv0_ne_vn (Or.inl ⟨rfl, rfl⟩)
      | clique =>
        have h0 : C.color v0 = 0 := Subsingleton.elim _ _
        have h1 : C.color v1 = 0 := Subsingleton.elim _ _
        have hadj01 : G.Adj v0 v1 := C.valid_clique hk0 h0 h1 hv0_ne_v1
        rcases hadj01 with ⟨_, h1n⟩ | ⟨h0n, _⟩
        · exact hv1_ne_vn h1n
        · exact hv0_ne_vn h0n
  have hab_abs : |a + b| = |a| + |b| := by
    have hsq : |a + b| ^ 2 = (|a| + |b|) ^ 2 := by
      rw [sq_abs]
      have hab_eq : |a| * |b| = a * b := by
        rw [← abs_mul]; exact abs_of_nonneg hab
      calc (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
        _ = |a| ^ 2 + 2 * (|a| * |b|) + |b| ^ 2 := by rw [sq_abs, sq_abs, hab_eq]
        _ = (|a| + |b|) ^ 2 := by ring
    exact (pow_left_inj₀ (abs_nonneg _) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
  refine ⟨G, H, vn, rfl, hind, hchiG, hzetaG, hchiH, hzetaH, ?_⟩
  rw [hchiG, hzetaG, hchiH, hzetaH]
  push_cast
  rw [show (a * 2 + b * 2) - (a * 1 + b * 1) = a + b by ring]
  exact hab_abs

private theorem exists_vertexDeletion_oppSign_attainment
    {n : ℕ} (hn : 3 ≤ n) {a b : ℝ} (hab : a * b ≤ 0) :
    ∃ (G H : LabeledGraph n) (i : Fin n),
      G = ⊤ ∧
      G.induce {v : Fin n | v ≠ i} = H.induce {v : Fin n | v ≠ i} ∧
      chromaticNumberNat G = n ∧
      cochromaticNumber G = 1 ∧
      chromaticNumberNat H = n - 1 ∧
      cochromaticNumber H = 2 ∧
      |(a * (chromaticNumberNat G : ℝ) + b * (cochromaticNumber G : ℝ)) -
        (a * (chromaticNumberNat H : ℝ) + b * (cochromaticNumber H : ℝ))| = |a| + |b| := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let vn : Fin n := ⟨n - 1, by omega⟩
  have hv0_ne_v1 : v0 ≠ v1 := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [v0, v1] at hv; omega
  have hv0_ne_vn : v0 ≠ vn := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [v0, vn] at hv; omega
  let G : LabeledGraph n := ⊤
  let H : LabeledGraph n :=
    { Adj := fun u v ↦ u ≠ v ∧ u.1 < n - 1 ∧ v.1 < n - 1
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hind : G.induce {v : Fin n | v ≠ vn} = H.induce {v : Fin n | v ≠ vn} := by
    ext u v
    change (u : Fin n) ≠ (v : Fin n) ↔
      (u : Fin n) ≠ (v : Fin n) ∧ (u : Fin n).1 < n - 1 ∧ (v : Fin n).1 < n - 1
    have hu_ne : (u : Fin n).1 ≠ n - 1 := fun h ↦ u.2 (Fin.ext h)
    have hv_ne : (v : Fin n).1 ≠ n - 1 := fun h ↦ v.2 (Fin.ext h)
    have hu_lt : (u : Fin n).1 < n - 1 := by have := u.1.2; omega
    have hv_lt : (v : Fin n).1 < n - 1 := by have := v.1.2; omega
    exact ⟨fun h ↦ ⟨h, hu_lt, hv_lt⟩, fun h ↦ h.1⟩
  have hchiG : chromaticNumberNat G = n := by
    apply le_antisymm
    · simpa [Fintype.card_fin] using chromaticNumberNat_le_card G
    · obtain ⟨C⟩ := colorable_chromaticNumberNat G
      have hinj : Function.Injective C := fun u v huv ↦ by
        by_contra hne; exact C.valid hne huv
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective C hinj
  have hzetaG : cochromaticNumber G = 1 := by
    apply le_antisymm
    · refine cochromaticNumber_le_of_coColorable G ⟨{
        color := fun _ ↦ (0 : Fin 1)
        kind := fun _ ↦ .clique
        valid := fun _ _ _ _ _ hne ↦ hne }⟩
    · by_contra hlt
      have h0 : cochromaticNumber G = 0 := by omega
      obtain ⟨C⟩ := h0 ▸ coColorable_cochromaticNumber G
      exact Fin.elim0 (C.color v0)
  have hchiH : chromaticNumberNat H = n - 1 := by
    apply le_antisymm
    · have hCol : H.Colorable (n - 1) := by
        refine ⟨SimpleGraph.Coloring.mk
          (fun v : Fin n ↦ if h : v.1 < n - 1 then ⟨v.1, h⟩ else ⟨0, by omega⟩) ?_⟩
        intro u v ⟨hne, hu, hv⟩ heq
        rw [dif_pos hu, dif_pos hv, Fin.mk.injEq] at heq
        exact hne (Fin.ext heq)
      unfold chromaticNumberNat
      exact ENat.toNat_le_of_le_coe hCol.chromaticNumber_le
    · obtain ⟨C⟩ := colorable_chromaticNumberNat H
      let f : Fin (n - 1) → Fin (chromaticNumberNat H) := fun x ↦ C ⟨x.1, by omega⟩
      have hinj : Function.Injective f := fun x y hxy ↦ by
        by_contra hne
        have hadj : H.Adj ⟨x.1, by omega⟩ ⟨y.1, by omega⟩ :=
          ⟨fun h ↦ hne (Fin.ext ((Fin.mk.injEq _ _ _ _).mp h)), x.2, y.2⟩
        exact C.valid hadj hxy
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hinj
  have hzetaH : cochromaticNumber H = 2 := by
    apply le_antisymm
    · refine cochromaticNumber_le_of_coColorable H ⟨{
        color := fun v ↦ if v.1 < n - 1 then (0 : Fin 2) else 1
        kind := fun c ↦ if c = 0 then .clique else .independent
        valid := by
          intro c
          fin_cases c
          · dsimp
            intro x hx y hy hxy
            rw [Set.mem_setOf_eq] at hx hy
            have hx_lt : x.1 < n - 1 := by by_contra h; simp [h] at hx
            have hy_lt : y.1 < n - 1 := by by_contra h; simp [h] at hy
            exact ⟨hxy, hx_lt, hy_lt⟩
          · dsimp
            intro x hx y hy hxy
            rw [Set.mem_setOf_eq] at hx hy
            have hx_ge : ¬ x.1 < n - 1 := fun h ↦ by simp [h] at hx
            have hy_ge : ¬ y.1 < n - 1 := fun h ↦ by simp [h] at hy
            exfalso
            apply hxy
            apply Fin.ext
            have := x.2; have := y.2; omega }⟩
    · by_contra hlt
      have hle1 : cochromaticNumber H ≤ 1 := by omega
      obtain ⟨C⟩ := (coColorable_iff_cochromaticNumber_le H).mpr hle1
      cases hk0 : C.kind 0 with
      | independent =>
        have h0 : C.color v0 = 0 := Subsingleton.elim _ _
        have h1 : C.color v1 = 0 := Subsingleton.elim _ _
        exact C.valid_independent hk0 h0 h1 hv0_ne_v1 ⟨hv0_ne_v1, by dsimp [v0]; omega, by dsimp [v1]; omega⟩
      | clique =>
        have h0 : C.color v0 = 0 := Subsingleton.elim _ _
        have hn' : C.color vn = 0 := Subsingleton.elim _ _
        have hadj := C.valid_clique hk0 h0 hn' hv0_ne_vn
        exact lt_irrefl (n - 1) hadj.2.2
  have hab_abs : |a - b| = |a| + |b| := by
    have hsq : |a - b| ^ 2 = (|a| + |b|) ^ 2 := by
      rw [sq_abs]
      have hab_eq : |a| * |b| = -(a * b) := by
        rw [← abs_mul]; exact abs_of_nonpos hab
      calc (a - b) ^ 2 = a ^ 2 - 2 * (a * b) + b ^ 2 := by ring
        _ = |a| ^ 2 + 2 * (|a| * |b|) + |b| ^ 2 := by rw [sq_abs, sq_abs, hab_eq]; ring
        _ = (|a| + |b|) ^ 2 := by ring
    exact (pow_left_inj₀ (abs_nonneg _) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
  refine ⟨G, H, vn, rfl, hind, hchiG, hzetaG, hchiH, hzetaH, ?_⟩
  rw [hchiG, hzetaG, hchiH, hzetaH, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  push_cast
  rw [show (a * (n : ℝ) + b * 1) - (a * ((n : ℝ) - 1) + b * 2) = a - b by ring]
  exact hab_abs

private theorem abs_covariance_chromatic_cochromatic_le (n : ℕ) :
    let meanChi : ℝ := ∫ H : LabeledGraph n, (chromaticNumberNat H : ℝ) ∂randomGraphMeasure n
    let meanZeta : ℝ := ∫ H : LabeledGraph n, (cochromaticNumber H : ℝ) ∂randomGraphMeasure n
    |∫ G : LabeledGraph n,
        ((chromaticNumberNat G : ℝ) - meanChi) * ((cochromaticNumber G : ℝ) - meanZeta)
        ∂randomGraphMeasure n| ≤ ((n - 1 : ℕ) : ℝ) / 4 := by
  intro meanChi meanZeta
  obtain ⟨hVarZeta, hVarChi⟩ := variance_cochromatic_and_chromatic_le n
  have hpt : ∀ G : LabeledGraph n,
      |((chromaticNumberNat G : ℝ) - meanChi) * ((cochromaticNumber G : ℝ) - meanZeta)| ≤
        (((chromaticNumberNat G : ℝ) - meanChi) ^ 2 +
          ((cochromaticNumber G : ℝ) - meanZeta) ^ 2) / 2 := by
    intro G
    rw [abs_mul]
    have hsq := sq_nonneg (|(chromaticNumberNat G : ℝ) - meanChi| -
      |(cochromaticNumber G : ℝ) - meanZeta|)
    rw [sub_sq, sq_abs, sq_abs] at hsq
    linarith
  calc |∫ G : LabeledGraph n,
          ((chromaticNumberNat G : ℝ) - meanChi) * ((cochromaticNumber G : ℝ) - meanZeta)
          ∂randomGraphMeasure n|
      ≤ ∫ G : LabeledGraph n,
          |((chromaticNumberNat G : ℝ) - meanChi) * ((cochromaticNumber G : ℝ) - meanZeta)|
          ∂randomGraphMeasure n := abs_integral_le_integral_abs
    _ ≤ ∫ G : LabeledGraph n,
          ((((chromaticNumberNat G : ℝ) - meanChi) ^ 2 +
            ((cochromaticNumber G : ℝ) - meanZeta) ^ 2) / 2)
          ∂randomGraphMeasure n :=
        integral_mono Integrable.of_finite Integrable.of_finite hpt
    _ = ((∫ G : LabeledGraph n, ((chromaticNumberNat G : ℝ) - meanChi) ^ 2 ∂randomGraphMeasure n) +
          (∫ G : LabeledGraph n, ((cochromaticNumber G : ℝ) - meanZeta) ^ 2 ∂randomGraphMeasure n)) / 2 := by
        rw [integral_div, integral_add Integrable.of_finite Integrable.of_finite]
    _ ≤ (((n - 1 : ℕ) : ℝ) / 4 + ((n - 1 : ℕ) : ℝ) / 4) / 2 := by
        dsimp [meanChi, meanZeta]; linarith
    _ = ((n - 1 : ℕ) : ℝ) / 4 := by ring

private theorem fintype_sqExpMoment_le_of_subgaussian_mgf_v15
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (ℙ : Measure Ω) [IsFiniteMeasure ℙ]
    {X : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hmgf : ∀ lam : ℝ, (∫ ω : Ω, Real.exp (lam * X ω) ∂ℙ) ≤ Real.exp (σ ^ 2 * lam ^ 2 / 2))
    {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    (∫ ω : Ω, Real.exp (θ * (X ω) ^ 2 / σ ^ 2) ∂ℙ) ≤ (1 - 2 * θ) ^ (-(1 / 2 : ℝ)) := by
  have h1m2θ_pos : 0 < 1 - 2 * θ := by linarith [hθ.2]
  have hsqrt2pi_pos : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)
  set κ : ℝ := Real.sqrt (2 * θ) / σ
  have hκ_sq : σ ^ 2 * κ ^ 2 / 2 = θ := by
    dsimp [κ]; rw [div_pow, Real.sq_sqrt (by linarith [hθ.1] : 0 ≤ 2 * θ)]; field_simp [hσ.ne']
  have hint_base : ∀ m : ℝ, Integrable (fun s : ℝ ↦ Real.exp (s * m - s ^ 2 / 2)) := fun m ↦ by
    have hb : Integrable (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    exact ((hb.comp_sub_right m).const_mul (Real.exp (m ^ 2 / 2))).congr
      (Eventually.of_forall fun s ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring)
  have hlhs :
      (∫ ω : Ω, Real.exp (θ * (X ω) ^ 2 / σ ^ 2) ∂ℙ) =
        (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ s : ℝ, ∑ ω : Ω, ℙ.real {ω} * Real.exp (s * (κ * X ω) - s ^ 2 / 2) := by
    rw [integral_fintype Integrable.of_finite]
    simp_rw [smul_eq_mul, exp_quad_eq_gaussian_integral hσ hθ.1]
    have hpull :
        (∑ ω : Ω, ℙ.real {ω} *
            ((Real.sqrt (2 * Real.pi))⁻¹ *
              ∫ s : ℝ, Real.exp (s * (κ * X ω) - s ^ 2 / 2))) =
          (Real.sqrt (2 * Real.pi))⁻¹ *
            ∑ ω : Ω, ∫ s : ℝ, ℙ.real {ω} * Real.exp (s * (κ * X ω) - s ^ 2 / 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ ↦ by rw [integral_const_mul]; ring
    rw [hpull]
    congr 1
    exact (integral_finsetSum Finset.univ fun ω _ ↦ (hint_base _).const_mul (ℙ.real {ω})).symm
  have hpt : ∀ s : ℝ,
      (∑ ω : Ω, ℙ.real {ω} * Real.exp (s * (κ * X ω) - s ^ 2 / 2)) ≤
        Real.exp (-((1 - 2 * θ) / 2) * s ^ 2) := by
    intro s
    have hsp :
        (∑ ω : Ω, ℙ.real {ω} * Real.exp (s * (κ * X ω) - s ^ 2 / 2)) =
          Real.exp (-s ^ 2 / 2) * ∫ ω : Ω, Real.exp ((s * κ) * X ω) ∂ℙ := by
      rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [smul_eq_mul, show s * (κ * X ω) - s ^ 2 / 2 = -s ^ 2 / 2 + (s * κ) * X ω by ring,
        Real.exp_add]; ring
    rw [hsp]
    refine (mul_le_mul_of_nonneg_left (hmgf (s * κ)) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; congr 1
    have h1 : σ ^ 2 * (s * κ) ^ 2 / 2 = θ * s ^ 2 := by
      calc σ ^ 2 * (s * κ) ^ 2 / 2 = (σ ^ 2 * κ ^ 2 / 2) * s ^ 2 := by ring
        _ = θ * s ^ 2 := by rw [hκ_sq]
    rw [h1]; ring
  have hint_le := integral_mono
    (integrable_finsetSum Finset.univ fun ω _ ↦ (hint_base _).const_mul (ℙ.real {ω}))
    (integrable_exp_neg_mul_sq (half_pos h1m2θ_pos)) hpt
  rw [hlhs]
  refine (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hsqrt2pi_pos.le)).trans_eq ?_
  rw [integral_gaussian ((1 - 2 * θ) / 2),
    show Real.pi / ((1 - 2 * θ) / 2) = (2 * Real.pi) / (1 - 2 * θ) by field_simp [h1m2θ_pos.ne'],
    Real.sqrt_div (mul_pos two_pos Real.pi_pos).le,
    show (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi) / Real.sqrt (1 - 2 * θ)) =
      (Real.sqrt (1 - 2 * θ))⁻¹ by field_simp [hsqrt2pi_pos.ne'],
    Real.sqrt_eq_rpow, ← Real.rpow_neg h1m2θ_pos.le]

private theorem rpow_neg_one_add_le_inv_mul_diff_v15 {x η : ℝ} (hx : 1 ≤ x) (hη : 0 < η) :
    (x + 1) ^ (-η - 1) ≤ (1 / η) * (x ^ (-η) - (x + 1) ^ (-η)) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hderiv : ∀ t ∈ Set.Icc x (x + 1),
      HasDerivAt (fun u : ℝ ↦ -(1 / η) * u ^ (-η)) (t ^ (-η - 1)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hx_pos ht.1
    exact ((Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).const_mul (-(1 / η))).congr_deriv
      (by field_simp [hη.ne'])
  have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc x (x + 1))
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (by rw [interior_Icc]; exact fun t ht ↦ (hderiv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; intro t ht
        rw [(hderiv t (Ioo_subset_Icc_self ht)).deriv]
        exact Real.rpow_le_rpow_of_nonpos (lt_trans hx_pos ht.1) ht.2.le (by linarith))
    x (left_mem_Icc.mpr (by linarith)) (x + 1) (right_mem_Icc.mpr (by linarith)) (by linarith)
  simpa only [show (x + 1) ^ (-η - 1) * (x + 1 - x) = (x + 1) ^ (-η - 1) by ring,
    show -(1 / η) * (x + 1) ^ (-η) - -(1 / η) * x ^ (-η) =
      (1 / η) * (x ^ (-η) - (x + 1) ^ (-η)) by ring] using hmvt

private theorem scaledOscillation_coupling_fluctuations_v15.{u}
    (Z : ∀ n : ℕ, LabeledGraph n → ℝ) (meanZ : ℕ → ℝ) {c : ℝ} (hc_pos : 0 < c)
    (htailZ : ∀ {n : ℕ}, 2 ≤ n → ∀ {t : ℝ}, 0 ≤ t →
      (randomGraphMeasure n).real {G : LabeledGraph n | t ≤ |Z n G - meanZ n|} ≤
        2 * Real.exp (-2 * t ^ 2 / (c ^ 2 * ((n - 1 : ℕ) : ℝ))))
    {Ω : Type u} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (G : ∀ m : ℕ, Ω → LabeledGraph m)
    (hMarg : ∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) :
    (∀ {n : ℕ} {η : ℝ}, 2 ≤ n → 0 < η →
      ℙ.real {ω : Ω | ∃ m ≥ n,
          c * Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤
            |Z m (G m ω) - meanZ m|} ≤
        2 * (1 / η + 1 / (n : ℝ)) * (n : ℝ) ^ (-η)) ∧
    (∀ {eps : ℝ}, 0 < eps →
      ∀ᵐ ω ∂ℙ, ∀ᶠ n : ℕ in atTop,
        |Z n (G n ω) - meanZ n| ≤
          (1 + eps) * c * Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ))) ∧
    (∀ᵐ ω ∂ℙ,
      Filter.limsup (fun n : ℕ ↦
        ENNReal.ofReal (|Z n (G n ω) - meanZ n| /
          (c * Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ))))) atTop ≤ 1) := by
  have hfluct_union : ∀ {n : ℕ} {η : ℝ}, 2 ≤ n → 0 < η →
      ℙ.real {ω : Ω | ∃ m ≥ n,
          c * Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤
            |Z m (G m ω) - meanZ m|} ≤
        2 * (1 / η + 1 / (n : ℝ)) * (n : ℝ) ^ (-η) := by
    intro n η hn hη
    let Bad : ∀ m : ℕ, Set (LabeledGraph m) := fun m ↦
      {H | c * Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤ |Z m H - meanZ m|}
    let E_pre : ℕ → Set Ω := fun k ↦ (G (n + k)) ⁻¹' (Bad (n + k))
    let maj : ℕ → ℝ := fun k ↦ 2 * ((n + k : ℕ) : ℝ) ^ (-(1 + η))
    have hterm_le : ∀ k : ℕ, ℙ.real (E_pre k) ≤ maj k := by
      intro k
      set m : ℕ := n + k
      have hm2 : 2 ≤ m := by omega
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
      have haem := aemeasurable_of_map_eq_randomGraphMeasure (hMarg m hm2)
      have hpre_eq : ℙ.real (E_pre k) = (randomGraphMeasure m).real (Bad m) := by
        dsimp only [E_pre, m, Measure.real]
        rw [← Measure.map_apply_of_aemeasurable haem (Set.toFinite _).measurableSet, hMarg m hm2]
      rw [hpre_eq]
      set t_m : ℝ := c * Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ))
      have hrad_nn : 0 ≤ 1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ) := by positivity
      have htm_nn : 0 ≤ t_m := mul_nonneg hc_pos.le (Real.sqrt_nonneg _)
      have htail := htailZ (t := t_m) hm2 htm_nn
      have hexp_eq : -2 * t_m ^ 2 / (c ^ 2 * ((m - 1 : ℕ) : ℝ)) = -(1 + η) * Real.log (m : ℝ) := by
        dsimp [t_m]; rw [mul_pow, Real.sq_sqrt hrad_nn]; field_simp [hc_pos.ne', hm1_pos.ne']
      have hrpow_eq : Real.exp (-(1 + η) * Real.log (m : ℝ)) = (m : ℝ) ^ (-(1 + η)) := by
        rw [Real.rpow_def_of_pos hm_pos, mul_comm]
      dsimp [Bad, maj, m] at htail ⊢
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
          exact mul_le_mul_of_nonneg_left (rpow_neg_one_add_le_inv_mul_diff_v15 hx1 hη) zero_le_two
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
                have hpos_end : 0 ≤ ((n + K : ℕ) : ℝ) ^ (-η) := Real.rpow_nonneg (Nat.cast_nonneg _) _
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
          c * Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤
            |Z m (G m ω) - meanZ m|} ⊆ ⋃ k : ℕ, E_pre k := by
      rintro ω ⟨m, hmn, hm_bad⟩
      rw [Set.mem_iUnion]
      exact ⟨m - n, by dsimp [E_pre, Bad]; rwa [Nat.add_sub_of_le hmn]⟩
    have hmeas_u : ℙ {ω : Ω | ∃ m ≥ n,
        c * Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤
          |Z m (G m ω) - meanZ m|} ≤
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
        c * Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤
          |Z m (G m ω) - meanZ m|} ≤ ∑' k : ℕ, ℙ.real (E_pre k) := by
      have hnn : 0 ≤ ∑' k : ℕ, ℙ.real (E_pre k) := tsum_nonneg fun _ ↦ measureReal_nonneg
      have htr := (ENNReal.toReal_le_toReal (measure_ne_top ℙ _) ENNReal.ofReal_ne_top).mpr hmeas_u
      rwa [ENNReal.toReal_ofReal hnn] at htr
    exact hreal_u.trans ((hsum_pre.tsum_le_tsum hterm_le hsum_maj).trans htsum_maj_le)
  have hae_env : ∀ {eps : ℝ}, 0 < eps →
      ∀ᵐ ω ∂ℙ, ∀ᶠ n : ℕ in atTop,
        |Z n (G n ω) - meanZ n| ≤
          (1 + eps) * c * Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)) := by
    intro eps heps
    set η : ℝ := (1 + eps) ^ 2 - 1
    have hη_pos : 0 < η := by dsimp [η]; nlinarith
    have h1pη : 1 + η = (1 + eps) ^ 2 := by dsimp [η]; ring
    let E_bad : ℕ → Set Ω := fun m ↦
      {ω : Ω | (1 + eps) * c * Real.sqrt (1 / 2 * (m : ℝ) * Real.log (m : ℝ)) < |Z m (G m ω) - meanZ m|}
    let U_maj : ℕ → ℝ := fun n ↦ 2 * (1 / η + 1) * (n : ℝ) ^ (-η)
    have htail_le : ∀ᶠ n : ℕ in atTop, ℙ.real {ω : Ω | ∃ m ≥ n, ω ∈ E_bad m} ≤ U_maj n := by
      filter_upwards [eventually_ge_atTop 2] with n hn2
      have hsub : {ω : Ω | ∃ m ≥ n, ω ∈ E_bad m} ⊆
          {ω : Ω | ∃ m ≥ n,
            c * Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤
              |Z m (G m ω) - meanZ m|} := by
        rintro ω ⟨m, hmn, hbad⟩
        refine ⟨m, hmn, ?_⟩
        have hm2 : 2 ≤ m := le_trans hn2 hmn
        have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
        have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
        have hrad_le :
            1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ) ≤
              ((1 + eps) * Real.sqrt (1 / 2 * (m : ℝ) * Real.log (m : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), h1pη]
          have hm_le := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hm1_le (by positivity : 0 ≤ 1 / 2 * (1 + eps) ^ 2)) hlog_nn
          linarith
        have hsq_le := mul_le_mul_of_nonneg_left
          (Real.sqrt_le_iff.mpr ⟨by positivity, hrad_le⟩) hc_pos.le
        exact (hsq_le.trans_eq (by ring)).trans hbad.le
      have hn_ge1 : 1 / (n : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ n by omega)) (Nat.cast_nonneg n)
      exact (measureReal_mono hsub).trans ((hfluct_union hn2 hη_pos).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hn_ge1]) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    have hmaj_zero : Tendsto U_maj atTop (nhds 0) := by
      have ht := ((tendsto_rpow_neg_atTop hη_pos).comp tendsto_natCast_atTop_atTop).const_mul
        (2 * (1 / η + 1))
      rwa [mul_zero] at ht
    let S_bad : Set Ω := {ω : Ω | ¬ ∀ᶠ m : ℕ in atTop, ω ∉ E_bad m}
    have hS_sub : ∀ n : ℕ, S_bad ⊆ {ω : Ω | ∃ m ≥ n, ω ∈ E_bad m} := by
      intro n ω hω; rw [Set.mem_setOf_eq]; by_contra hnone; apply hω
      rw [Filter.eventually_atTop]; exact ⟨n, fun m hm hmem ↦ hnone ⟨m, hm, hmem⟩⟩
    have htoReal_zero : (ℙ S_bad).toReal = 0 := by
      apply le_antisymm _ ENNReal.toReal_nonneg
      by_contra hpos
      have heps' : 0 < (ℙ S_bad).toReal := not_le.mp hpos
      obtain ⟨n, hn_t, hn_lt⟩ := (htail_le.and (hmaj_zero.eventually (Iio_mem_nhds heps'))).exists
      have hle_S : (ℙ S_bad).toReal ≤ U_maj n := (measureReal_mono (hS_sub n)).trans hn_t
      have hlt_S : U_maj n < (ℙ S_bad).toReal := hn_lt
      linarith only [hle_S, hlt_S]
    have hae_not : ∀ᵐ ω ∂ℙ, ∀ᶠ m : ℕ in atTop, ω ∉ E_bad m := by
      rw [ae_iff]
      exact (ENNReal.toReal_eq_zero_iff _).mp htoReal_zero |>.resolve_right (measure_ne_top ℙ S_bad)
    filter_upwards [hae_not] with ω hω
    filter_upwards [hω] with n hn_not
    exact not_lt.mp hn_not
  refine ⟨hfluct_union, hae_env, ?_⟩
  have hall : ∀ᵐ ω ∂ℙ, ∀ r_idx : ℕ, ∀ᶠ n : ℕ in atTop,
      |Z n (G n ω) - meanZ n| ≤
        (1 + 1 / ((r_idx + 1 : ℕ) : ℝ)) * c * Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)) :=
    ae_all_iff.mpr fun r_idx ↦
      hae_env (div_pos one_pos (by positivity : (0 : ℝ) < ((r_idx + 1 : ℕ) : ℝ)))
  filter_upwards [hall] with ω hω
  have hle_r : ∀ r_idx : ℕ,
      Filter.limsup (fun n : ℕ ↦
        ENNReal.ofReal (|Z n (G n ω) - meanZ n| /
          (c * Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ))))) atTop ≤
        ENNReal.ofReal (1 + 1 / ((r_idx + 1 : ℕ) : ℝ)) := by
    intro r_idx
    apply Filter.limsup_le_of_le ⟨0, fun _ _ ↦ zero_le⟩
    filter_upwards [hω r_idx, eventually_ge_atTop 2] with n hn hn2
    have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hden_pos : 0 < c * Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ)) :=
      mul_pos hc_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num)
        (lt_trans zero_lt_one hn1)) (Real.log_pos hn1)))
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hden_pos).mpr (hn.trans_eq (by ring)))
  have htend : Tendsto (fun r_idx : ℕ ↦ ENNReal.ofReal (1 + 1 / ((r_idx + 1 : ℕ) : ℝ)))
      atTop (nhds 1) := by
    have hreal : Tendsto (fun r_idx : ℕ ↦ 1 + 1 / ((r_idx + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have ht0 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    rwa [ENNReal.ofReal_one] at ht0
  exact ge_of_tendsto htend (Eventually.of_forall hle_r)

/-- **Corollary 8.1 (`main.tex` lines 1090–1131, `0` external hypotheses):**
proves with **zero** hypotheses the complete `v15` linear-combination oscillation, sharpness,
covariance, sub-Gaussian concentration, Orlicz `ψ₂`, central `L^p`, and coupling-uniform
fluctuation package for `Z_n := a χ(G_n) + b ζ(G_n)` (`c := |a| + |b|`). -/
theorem sharp_linearCombination_oscillation_and_cor81.{u} :
    (∀ (n : ℕ) (a b : ℝ),
      (∀ (G H : LabeledGraph n) (i : Fin n),
        G.induce {v : Fin n | v ≠ i} = H.induce {v : Fin n | v ≠ i} →
        |(a * (chromaticNumberNat G : ℝ) + b * (cochromaticNumber G : ℝ)) -
          (a * (chromaticNumberNat H : ℝ) + b * (cochromaticNumber H : ℝ))| ≤ |a| + |b|) ∧
      HasVertexDeletionOscillation
        (fun G : LabeledGraph n ↦ a * (chromaticNumberNat G : ℝ) + b * (cochromaticNumber G : ℝ))
        (fun _ ↦ ⟨|a| + |b|, add_nonneg (abs_nonneg a) (abs_nonneg b)⟩)) ∧
    (∀ {n : ℕ}, 3 ≤ n → ∀ a b : ℝ,
      (∃ (G H : LabeledGraph n) (i : Fin n),
        G.induce {v : Fin n | v ≠ i} = H.induce {v : Fin n | v ≠ i} ∧
        |(a * (chromaticNumberNat G : ℝ) + b * (cochromaticNumber G : ℝ)) -
          (a * (chromaticNumberNat H : ℝ) + b * (cochromaticNumber H : ℝ))| = |a| + |b|) ∧
      (0 ≤ a * b →
        ∃ (G H : LabeledGraph n) (i : Fin n),
          H = ⊥ ∧
          G.induce {v : Fin n | v ≠ i} = H.induce {v : Fin n | v ≠ i} ∧
          chromaticNumberNat G = 2 ∧ cochromaticNumber G = 2 ∧
          chromaticNumberNat H = 1 ∧ cochromaticNumber H = 1 ∧
          |(a * (chromaticNumberNat G : ℝ) + b * (cochromaticNumber G : ℝ)) -
            (a * (chromaticNumberNat H : ℝ) + b * (cochromaticNumber H : ℝ))| = |a| + |b|) ∧
      (a * b ≤ 0 →
        ∃ (G H : LabeledGraph n) (i : Fin n),
          G = ⊤ ∧
          G.induce {v : Fin n | v ≠ i} = H.induce {v : Fin n | v ≠ i} ∧
          chromaticNumberNat G = n ∧ cochromaticNumber G = 1 ∧
          chromaticNumberNat H = n - 1 ∧ cochromaticNumber H = 2 ∧
          |(a * (chromaticNumberNat G : ℝ) + b * (cochromaticNumber G : ℝ)) -
            (a * (chromaticNumberNat H : ℝ) + b * (cochromaticNumber H : ℝ))| = |a| + |b|)) ∧
    (∀ n : ℕ,
      let meanChi : ℝ := ∫ H : LabeledGraph n, (chromaticNumberNat H : ℝ) ∂randomGraphMeasure n
      let meanZeta : ℝ := ∫ H : LabeledGraph n, (cochromaticNumber H : ℝ) ∂randomGraphMeasure n
      |∫ G : LabeledGraph n,
          ((chromaticNumberNat G : ℝ) - meanChi) * ((cochromaticNumber G : ℝ) - meanZeta)
          ∂randomGraphMeasure n| ≤ ((n - 1 : ℕ) : ℝ) / 4) ∧
    (∀ {a b : ℝ}, (a, b) ≠ (0, 0) →
      let c : ℝ := |a| + |b|
      let Z : ∀ n : ℕ, LabeledGraph n → ℝ := fun _ G ↦
        a * (chromaticNumberNat G : ℝ) + b * (cochromaticNumber G : ℝ)
      let meanZ : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, Z n H ∂randomGraphMeasure n
      0 < c ∧
      (∀ n : ℕ,
        (∫ G : LabeledGraph n, (Z n G - meanZ n) ^ 2 ∂randomGraphMeasure n) ≤
          c ^ 2 / 4 * ((n - 1 : ℕ) : ℝ)) ∧
      (∀ n : ℕ, ∀ lam : ℝ,
        (∫ G : LabeledGraph n, Real.exp (lam * (Z n G - meanZ n)) ∂randomGraphMeasure n) ≤
          Real.exp (c ^ 2 * ((n - 1 : ℕ) : ℝ) * lam ^ 2 / 8)) ∧
      (∀ {n : ℕ}, 2 ≤ n → ∀ {t : ℝ}, 0 ≤ t →
        (randomGraphMeasure n).real {G : LabeledGraph n | t ≤ |Z n G - meanZ n|} ≤
          2 * Real.exp (-2 * t ^ 2 / (c ^ 2 * ((n - 1 : ℕ) : ℝ)))) ∧
      (∀ {n : ℕ}, 2 ≤ n → ∀ {θ : ℝ}, θ ∈ Set.Ico (0 : ℝ) (1 / 2) →
        (∫ G : LabeledGraph n,
            Real.exp (4 * θ * (Z n G - meanZ n) ^ 2 / (c ^ 2 * ((n - 1 : ℕ) : ℝ)))
            ∂randomGraphMeasure n) ≤ (1 - 2 * θ) ^ (-(1 / 2 : ℝ))) ∧
      (∀ {n : ℕ}, 2 ≤ n →
        let S_Z : Set ℝ := {s : ℝ | 0 < s ∧
          (∫ G : LabeledGraph n, Real.exp ((Z n G - meanZ n) ^ 2 / s ^ 2)
            ∂randomGraphMeasure n) ≤ 2}
        S_Z.Nonempty ∧ BddBelow S_Z ∧
          sInf S_Z ≤ c * Real.sqrt (2 / 3 * ((n - 1 : ℕ) : ℝ))) ∧
      (∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℝ}, 1 ≤ p →
        (∫ G : LabeledGraph n, |Z n G - meanZ n| ^ p ∂randomGraphMeasure n) ≤
          2 * (c ^ 2 * p / (4 * Real.exp 1) * ((n - 1 : ℕ) : ℝ)) ^ (p / 2)) ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
        (G : ∀ m : ℕ, Ω → LabeledGraph m),
        (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
        (∀ {n : ℕ} {η : ℝ}, 2 ≤ n → 0 < η →
          ℙ.real {ω : Ω | ∃ m ≥ n,
              c * Real.sqrt (1 / 2 * (1 + η) * ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤
                |Z m (G m ω) - meanZ m|} ≤
            2 * (1 / η + 1 / (n : ℝ)) * (n : ℝ) ^ (-η)) ∧
        (∀ {eps : ℝ}, 0 < eps →
          ∀ᵐ ω ∂ℙ, ∀ᶠ n : ℕ in atTop,
            |Z n (G n ω) - meanZ n| ≤
              (1 + eps) * c * Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ))) ∧
        (∀ᵐ ω ∂ℙ,
          Filter.limsup (fun n : ℕ ↦
            ENNReal.ofReal (|Z n (G n ω) - meanZ n| /
              (c * Real.sqrt (1 / 2 * (n : ℝ) * Real.log (n : ℝ))))) atTop ≤ 1))) := by
  refine ⟨?_, ?_, abs_covariance_chromatic_cochromatic_le, ?_⟩
  · intro n a b
    exact ⟨fun G H i hGH ↦ linearCombination_vertexDeletion_le a b hGH,
      fun i G H hGH ↦ linearCombination_vertexDeletion_le a b hGH⟩
  · intro n hn a b
    refine ⟨?_, exists_vertexDeletion_sameSign_attainment hn,
      exists_vertexDeletion_oppSign_attainment hn⟩
    rcases le_total 0 (a * b) with hpos | hneg
    · obtain ⟨G, H, i, _, hind, _, _, _, _, heq⟩ :=
        exists_vertexDeletion_sameSign_attainment hn hpos
      exact ⟨G, H, i, hind, heq⟩
    · obtain ⟨G, H, i, _, hind, _, _, _, _, heq⟩ :=
        exists_vertexDeletion_oppSign_attainment hn hneg
      exact ⟨G, H, i, hind, heq⟩
  · intro a b hab c Z meanZ
    have hc_pos : 0 < c := by
      by_contra hnp
      have hc0 : |a| + |b| = 0 := le_antisymm (not_lt.mp hnp) (by positivity)
      exact hab (Prod.ext (abs_eq_zero.mp (by linarith [abs_nonneg a, abs_nonneg b]))
        (abs_eq_zero.mp (by linarith [abs_nonneg a, abs_nonneg b])))
    let A : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦ Z n G / c
    let meanA : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, A n H ∂randomGraphMeasure n
    have hOscA : ∀ n : ℕ, HasVertexDeletionOscillation (A n) (fun _ ↦ (1 : ℝ≥0)) := by
      intro n i G H hGH
      change |Z n G / c - Z n H / c| ≤ 1
      rw [← sub_div, abs_div, abs_of_pos hc_pos, div_le_one hc_pos]
      exact linearCombination_vertexDeletion_le a b hGH
    have hZ_center : ∀ n : ℕ, ∀ G : LabeledGraph n, Z n G - meanZ n = c * (A n G - meanA n) := by
      intro n G
      have hmA : meanA n = meanZ n / c := integral_div c (Z n)
      dsimp [A]; rw [hmA]; field_simp [hc_pos.ne']
    have hvarA : ∀ n : ℕ,
        (∫ G : LabeledGraph n, (A n G - meanA n) ^ 2 ∂randomGraphMeasure n) ≤
          ((n - 1 : ℕ) : ℝ) / 4 := fun n ↦ by
      simpa [meanA] using
        (randomGraph_variance_mgf_and_tails_of_const_vertexDeletionOscillation (hOscA n)).1
    have hmgfA : ∀ n : ℕ, ∀ lam : ℝ,
        (∫ G : LabeledGraph n, Real.exp (lam * (A n G - meanA n)) ∂randomGraphMeasure n) ≤
          Real.exp (((n - 1 : ℕ) : ℝ) * lam ^ 2 / 8) := fun n lam ↦ by
      simpa [meanA] using
        (randomGraph_variance_mgf_and_tails_of_const_vertexDeletionOscillation (hOscA n)).2.1 lam
    have htailA : ∀ {n : ℕ}, 2 ≤ n → ∀ {t : ℝ}, 0 ≤ t →
        (randomGraphMeasure n).real {G : LabeledGraph n | t ≤ |A n G - meanA n|} ≤
          2 * Real.exp (-2 * t ^ 2 / ((n - 1 : ℕ) : ℝ)) := by
      intro n hn t ht
      simpa [meanA] using
        ((randomGraph_variance_mgf_and_tails_of_const_vertexDeletionOscillation (hOscA n)).2.2
          hn zero_lt_one ht).2.2
    have htailZ : ∀ {n : ℕ}, 2 ≤ n → ∀ {t : ℝ}, 0 ≤ t →
        (randomGraphMeasure n).real {G : LabeledGraph n | t ≤ |Z n G - meanZ n|} ≤
          2 * Real.exp (-2 * t ^ 2 / (c ^ 2 * ((n - 1 : ℕ) : ℝ))) := by
      intro n hn t ht
      have hsub : {G : LabeledGraph n | t ≤ |Z n G - meanZ n|} =
          {G : LabeledGraph n | t / c ≤ |A n G - meanA n|} := by
        ext G; simp only [Set.mem_setOf_eq, hZ_center n G, abs_mul, abs_of_pos hc_pos,
          div_le_iff₀' hc_pos]
      rw [hsub]
      refine (htailA hn (div_nonneg ht hc_pos.le)).trans_eq ?_
      congr 2; field_simp [hc_pos.ne']
    have hsqExpZ : ∀ {n : ℕ}, 2 ≤ n → ∀ {θ : ℝ}, θ ∈ Set.Ico (0 : ℝ) (1 / 2) →
        (∫ G : LabeledGraph n,
            Real.exp (4 * θ * (Z n G - meanZ n) ^ 2 / (c ^ 2 * ((n - 1 : ℕ) : ℝ)))
            ∂randomGraphMeasure n) ≤ (1 - 2 * θ) ^ (-(1 / 2 : ℝ)) := by
      intro n hn θ hθ
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
      set σ : ℝ := Real.sqrt ((n - 1 : ℕ) : ℝ) / 2
      have hσ_pos : 0 < σ := div_pos (Real.sqrt_pos.mpr hn1_pos) two_pos
      have hσ_sq : σ ^ 2 = ((n - 1 : ℕ) : ℝ) / 4 := by
        dsimp [σ]; rw [div_pow, Real.sq_sqrt hn1_pos.le]; ring
      have hmgf' : ∀ lam : ℝ,
          (∫ G : LabeledGraph n, Real.exp (lam * (A n G - meanA n)) ∂randomGraphMeasure n) ≤
            Real.exp (σ ^ 2 * lam ^ 2 / 2) := fun lam ↦
        (hmgfA n lam).trans_eq (by congr 1; rw [hσ_sq]; ring)
      refine (le_of_eq ?_).trans
        (fintype_sqExpMoment_le_of_subgaussian_mgf_v15 (randomGraphMeasure n) hσ_pos hmgf' hθ)
      refine integral_congr_ae (Eventually.of_forall fun G ↦ ?_)
      dsimp only; congr 1; rw [hZ_center n G, hσ_sq]; field_simp [hc_pos.ne', hn1_pos.ne']
    refine ⟨hc_pos, ?_, ?_, htailZ, hsqExpZ, ?_, ?_, by
      intro Ω _ ℙ _ G hMarg
      exact scaledOscillation_coupling_fluctuations_v15 Z meanZ hc_pos htailZ ℙ G hMarg⟩
    · intro n
      have hcongr : (fun G : LabeledGraph n ↦ (Z n G - meanZ n) ^ 2) =
          fun G ↦ c ^ 2 * (A n G - meanA n) ^ 2 := by funext G; rw [hZ_center n G]; ring
      rw [hcongr, integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (hvarA n) (sq_nonneg c)).trans_eq (by ring)
    · intro n lam
      have hcongr : (fun G : LabeledGraph n ↦ Real.exp (lam * (Z n G - meanZ n))) =
          fun G ↦ Real.exp ((lam * c) * (A n G - meanA n)) := by
        funext G; rw [hZ_center n G]; congr 1; ring
      rw [hcongr]
      exact (hmgfA n (lam * c)).trans_eq (by congr 1; ring)
    · intro n hn S_Z
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
      have hsq38 := hsqExpZ hn (show (3 / 8 : ℝ) ∈ Set.Ico (0 : ℝ) (1 / 2) by constructor <;> norm_num)
      have htwo : ((1 : ℝ) - 2 * (3 / 8 : ℝ)) ^ (-(1 / 2 : ℝ)) = 2 := by
        rw [show (1 : ℝ) - 2 * (3 / 8 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
          ← Real.rpow_mul two_pos.le]; norm_num
      rw [htwo] at hsq38
      set sZ : ℝ := c * Real.sqrt (2 / 3 * ((n - 1 : ℕ) : ℝ))
      have hsZ_pos : 0 < sZ := mul_pos hc_pos (Real.sqrt_pos.mpr (by positivity))
      have hsZ_sq : sZ ^ 2 = c ^ 2 * (2 / 3 * ((n - 1 : ℕ) : ℝ)) := by
        dsimp [sZ]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hsZ_mem : sZ ∈ S_Z := by
        refine ⟨hsZ_pos, (le_of_eq ?_).trans hsq38⟩
        refine integral_congr_ae (Eventually.of_forall fun G ↦ ?_)
        dsimp only; congr 1; rw [hsZ_sq]; field_simp [hc_pos.ne', hn1_pos.ne']; ring
      have hbZ : BddBelow S_Z := ⟨0, fun s hs ↦ hs.1.le⟩
      exact ⟨⟨sZ, hsZ_mem⟩, hbZ, csInf_le hbZ hsZ_mem⟩
    · intro n hn p hp
      have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
      set σ2 : ℝ := c ^ 2 * ((n - 1 : ℕ) : ℝ) / 4
      have hσ2_pos : 0 < σ2 := by dsimp [σ2]; positivity
      set lam : ℝ := Real.sqrt (p / σ2)
      have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hp_pos hσ2_pos)
      set cp : ℝ := (p / (Real.exp 1 * lam)) ^ p
      have hcp_pos : 0 < cp := Real.rpow_pos_of_pos (by positivity) p
      have hpt : ∀ G : LabeledGraph n,
          |Z n G - meanZ n| ^ p ≤
            cp * (Real.exp (lam * (Z n G - meanZ n)) + Real.exp ((-lam) * (Z n G - meanZ n))) := by
        intro G
        have h1 := rpow_le_mul_exp_of_pos (abs_nonneg (Z n G - meanZ n)) hp_pos hlam_pos
        have hexp_abs : Real.exp (lam * |Z n G - meanZ n|) ≤
            Real.exp (lam * (Z n G - meanZ n)) + Real.exp ((-lam) * (Z n G - meanZ n)) := by
          rcases le_or_gt 0 (Z n G - meanZ n) with hnn | hneg
          · rw [abs_of_nonneg hnn]; linarith [Real.exp_pos ((-lam) * (Z n G - meanZ n))]
          · rw [abs_of_neg hneg, show lam * -(Z n G - meanZ n) = (-lam) * (Z n G - meanZ n) by ring]
            linarith [Real.exp_pos (lam * (Z n G - meanZ n))]
        exact h1.trans (mul_le_mul_of_nonneg_left hexp_abs hcp_pos.le)
      have hint := integral_mono (μ := randomGraphMeasure n) Integrable.of_finite Integrable.of_finite hpt
      rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite] at hint
      have hm1 : (∫ G : LabeledGraph n, Real.exp (lam * (Z n G - meanZ n)) ∂randomGraphMeasure n) ≤
          Real.exp (p / 2) := by
        have hcongr : (fun G : LabeledGraph n ↦ Real.exp (lam * (Z n G - meanZ n))) =
            fun G ↦ Real.exp ((lam * c) * (A n G - meanA n)) := by
          funext G; rw [hZ_center n G]; congr 1; ring
        rw [hcongr]
        refine (hmgfA n (lam * c)).trans_eq ?_
        congr 1; dsimp [lam, σ2]
        rw [mul_pow, Real.sq_sqrt (div_nonneg hp_pos.le hσ2_pos.le)]
        field_simp [hc_pos.ne', hn1_pos.ne']; ring
      have hm2 : (∫ G : LabeledGraph n, Real.exp ((-lam) * (Z n G - meanZ n)) ∂randomGraphMeasure n) ≤
          Real.exp (p / 2) := by
        have hcongr : (fun G : LabeledGraph n ↦ Real.exp ((-lam) * (Z n G - meanZ n))) =
            fun G ↦ Real.exp (((-lam) * c) * (A n G - meanA n)) := by
          funext G; rw [hZ_center n G]; congr 1; ring
        rw [hcongr]
        refine (hmgfA n ((-lam) * c)).trans_eq ?_
        congr 1; dsimp [lam, σ2]
        rw [show ((-lam) * c) ^ 2 = lam ^ 2 * c ^ 2 by ring,
          Real.sq_sqrt (div_nonneg hp_pos.le hσ2_pos.le)]
        field_simp [hc_pos.ne', hn1_pos.ne']; ring
      have hprod_eq :
          cp * (2 * Real.exp (p / 2)) =
            2 * (c ^ 2 * p / (4 * Real.exp 1) * ((n - 1 : ℕ) : ℝ)) ^ (p / 2) := by
        have hlam_sq : lam ^ 2 = p / σ2 := Real.sq_sqrt (div_nonneg hp_pos.le hσ2_pos.le)
        have hc_rw : p / (Real.exp 1 * lam) = Real.sqrt (p / (Real.exp 1) ^ 2 * σ2) := by
          have hlhs_pos : 0 < p / (Real.exp 1 * lam) := by positivity
          rw [← Real.sqrt_sq hlhs_pos.le]; congr 1
          rw [div_pow, mul_pow, hlam_sq]
          field_simp [hp_pos.ne', hσ2_pos.ne', (Real.exp_pos 1).ne']
        dsimp [cp]
        rw [hc_rw, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
          show (1 / 2 : ℝ) * p = p / 2 by ring,
          show Real.exp (p / 2) = (Real.exp 1) ^ (p / 2) by
            rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]]
        have hmul_rpow := (Real.mul_rpow (x := p / (Real.exp 1) ^ 2 * σ2) (y := Real.exp 1)
          (by positivity) (Real.exp_pos 1).le (z := p / 2)).symm
        have hbase_eq : p / (Real.exp 1) ^ 2 * σ2 * Real.exp 1 =
            c ^ 2 * p / (4 * Real.exp 1) * ((n - 1 : ℕ) : ℝ) := by
          dsimp [σ2]; field_simp [(Real.exp_pos 1).ne']
        rw [hbase_eq] at hmul_rpow
        calc (p / (Real.exp 1) ^ 2 * σ2) ^ (p / 2) * (2 * (Real.exp 1) ^ (p / 2))
            = 2 * ((p / (Real.exp 1) ^ 2 * σ2) ^ (p / 2) * (Real.exp 1) ^ (p / 2)) := by ring
          _ = 2 * (c ^ 2 * p / (4 * Real.exp 1) * ((n - 1 : ℕ) : ℝ)) ^ (p / 2) := by rw [hmul_rpow]
      exact hint.trans ((mul_le_mul_of_nonneg_left (by linarith) hcp_pos.le).trans_eq hprod_eq)

/-!
## 2. Smooth Convex Regularity and Quadratic Sandwich of `Ψ(δ)` (`Lemma 5.2(i)` & `Theorem 9.1(i)`)
-/

private def ninePartY_v15 (y : ℝ) : ℝ :=
  sevenPartY y + y ^ 8 / 268435456 + y ^ 9 / 68719476736

private def nineFirstY_v15 (y : ℝ) : ℝ :=
  sevenFirstY y + 8 * (y ^ 8 / 268435456) + 9 * (y ^ 9 / 68719476736)

private def nineMeanY_v15 (y : ℝ) : ℝ := nineFirstY_v15 y / ninePartY_v15 y

private def sge1Bound9Y_v15 (y : ℝ) : ℝ :=
  ninePartY_v15 y + 8 / 7 * (y ^ 10 / 35184372088832)

private def sge1MeanUb9Y_v15 (y : ℝ) : ℝ :=
  (nineFirstY_v15 y + 80 / 7 * (y ^ 10 / 35184372088832)) / ninePartY_v15 y

private theorem two_div_log_two_bounds_d8_v15 :
    (288539008 / 100000000 : ℝ) < 2 / Real.log 2 ∧
      2 / Real.log 2 < 288539009 / 100000000 := by
  have hq0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  constructor
  · rw [lt_div_iff₀ hq0]; linarith [Real.log_two_lt_d9]
  · rw [div_lt_iff₀ hq0]; linarith [Real.log_two_gt_d9]

private theorem shifted_weights_nine_v15 {y : ℝ} (hy : 0 < y) :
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

private theorem sge1_bounds_at_yTilt_v15 {y : ℝ} (hy : 0 < y) (hy16 : y ≤ 16) :
    let mu := yTilt y - 2 * q
    let S := y ^ 2 / 2
    ninePartY_v15 y ≤ S * extendedGaussianPartition q mu ∧
      S * extendedGaussianPartition q mu ≤ sge1Bound9Y_v15 y ∧
      nineMeanY_v15 y ≤ extendedGaussianMean q mu + 2 ∧
      extendedGaussianMean q mu + 2 ≤ sge1MeanUb9Y_v15 y := by
  intro mu S
  have hSpos : 0 < S := by dsimp [S]; positivity
  have hmu_le : mu ≤ 9 * q / 2 := by dsimp [mu]; linarith [yTilt_le_nine_q_half hy hy16, q_pos]
  obtain ⟨he, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := shifted_weights_nine_v15 hy
  have hs0 := summable_extendedGaussianNaturalTerm (lambda := mu) q_pos
  have hs1 := summable_extendedGaussianFirstMoment (lambda := mu) q_pos
  have hpart_split :
      S * extendedGaussianPartition q mu =
        ninePartY_v15 y + S * ∑' n : ℕ, extendedGaussianNaturalTerm q mu (n + 8) := by
    unfold extendedGaussianPartition
    rw [← hs0.sum_add_tsum_nat_add 8, mul_add, mul_add, Finset.mul_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    dsimp [S, mu] at he h0 h1 h2 h3 h4 h5 h6 h7 ⊢
    rw [he, h0, h1, h2, h3, h4, h5, h6, h7]; unfold ninePartY_v15 sevenPartY; ring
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
  have hP_lo : ninePartY_v15 y ≤ S * extendedGaussianPartition q mu := by
    rw [hpart_split]; linarith [mul_nonneg hSpos.le htail0_nonneg]
  have hP_hi : S * extendedGaussianPartition q mu ≤ sge1Bound9Y_v15 y := by
    rw [hpart_split]
    have hmul := mul_le_mul_of_nonneg_left htail0_ub hSpos.le
    dsimp [S, mu] at h8 hmul ⊢; unfold sge1Bound9Y_v15; linarith
  have hfirst_split :
      S * (extendedGaussianFirstNumerator q mu + 2 * extendedGaussianPartition q mu) =
        nineFirstY_v15 y +
          S * (∑' n : ℕ, ((n + 8 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8) +
            2 * ∑' n : ℕ, extendedGaussianNaturalTerm q mu (n + 8)) := by
    unfold extendedGaussianFirstNumerator extendedGaussianPartition
    rw [← hs1.sum_add_tsum_nat_add 8, ← hs0.sum_add_tsum_nat_add 8]
    have hfin1 :
        S * (-extendedGaussianExceptionalAtom q mu +
            ∑ d ∈ Finset.range 8, (d : ℝ) * extendedGaussianNaturalTerm q mu d +
            2 * (extendedGaussianExceptionalAtom q mu +
              ∑ d ∈ Finset.range 8, extendedGaussianNaturalTerm q mu d)) =
          nineFirstY_v15 y := by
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
      rw [he, h0, h1, h2, h3, h4, h5, h6, h7]; push_cast; unfold nineFirstY_v15 sevenFirstY; ring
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
  have hP9pos : 0 < ninePartY_v15 y := by
    have := sevenPartY_pos hy; unfold ninePartY_v15; positivity
  have hM9_lt_10 : nineMeanY_v15 y < 10 := by
    unfold nineMeanY_v15; rw [div_lt_iff₀ hP9pos]
    have := sevenPartY_pos hy; unfold nineFirstY_v15 sevenFirstY ninePartY_v15 sevenPartY
    nlinarith [pow_pos hy 2, pow_pos hy 3, pow_pos hy 4, pow_pos hy 5,
      pow_pos hy 6, pow_pos hy 7, pow_pos hy 8, pow_pos hy 9]
  have htail_dom :
      nineMeanY_v15 y * ∑' n : ℕ, extendedGaussianNaturalTerm q mu (n + 8) ≤
        ∑' n : ℕ, ((n + 8 + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (((summable_nat_add_iff 8).mpr hs0).mul_left _) hs_comb
    have h10 : nineMeanY_v15 y ≤ ((n + 8 + 2 : ℕ) : ℝ) := by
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
    have h9eq : nineMeanY_v15 y * ninePartY_v15 y = nineFirstY_v15 y := div_mul_cancel₀ _ hP9pos.ne'
    linarith [mul_le_mul_of_nonneg_left htail_dom hSpos.le]
  · rw [hmean2_eq, div_le_iff₀ (mul_pos hSpos hZpos), hfirst_split, htsum_comb_eq]
    unfold sge1MeanUb9Y_v15
    have hnum_ub :
        nineFirstY_v15 y + S * ∑' n : ℕ, ((n + 8 + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8) ≤
          nineFirstY_v15 y + 80 / 7 * (y ^ 10 / 35184372088832) := by
      have hmul := mul_le_mul_of_nonneg_left htail10_ub hSpos.le
      dsimp [S, mu] at h8 hmul ⊢; linarith
    have hpos_ub : 0 ≤ nineFirstY_v15 y + 80 / 7 * (y ^ 10 / 35184372088832) := by
      have := sevenPartY_pos hy; unfold nineFirstY_v15 sevenFirstY; positivity
    calc nineFirstY_v15 y + S * ∑' n : ℕ, ((n + 8 + 2 : ℕ) : ℝ) * extendedGaussianNaturalTerm q mu (n + 8)
        ≤ nineFirstY_v15 y + 80 / 7 * (y ^ 10 / 35184372088832) := hnum_ub
      _ = ((nineFirstY_v15 y + 80 / 7 * (y ^ 10 / 35184372088832)) / ninePartY_v15 y) * ninePartY_v15 y := by
          rw [div_mul_cancel₀ _ hP9pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hP_lo (div_nonneg hpos_ub hP9pos.le)

private theorem p1Inf_and_capThresholdTheta_lt_two_div_99_v15 :
    (∀ {d₁ d₂ : ℝ}, d₁ < d₂ → d₂ ≤ 291 / 10000 → p1Inf d₁ < p1Inf d₂) ∧
    (∀ d ∈ Set.Icc (0 : ℝ) criticalPhaseX0,
      p1Inf d < 2 / 99 ∧ capThresholdTheta d < 2 / 99) := by
  obtain ⟨h2lo, _⟩ := two_div_log_two_bounds_d8_v15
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
  have hp_0291 : p1Inf (291 / 10000) < 2 / 99 := by
    set y : ℝ := 10184 / 1000
    have hy : 0 < y := by dsimp [y]; norm_num
    obtain ⟨hPlb, _, _, hMub⟩ := sge1_bounds_at_yTilt_v15 hy (by dsimp [y]; norm_num)
    have hMlt : sge1MeanUb9Y_v15 y < phaseTarget (291 / 10000) := by
      have : sge1MeanUb9Y_v15 y < 1 + (288539008 / 100000000 : ℝ) - 291 / 10000 := by
        dsimp [y]; unfold sge1MeanUb9Y_v15 nineFirstY_v15 sevenFirstY ninePartY_v15 sevenPartY; norm_num
      unfold phaseTarget; linarith
    have ht0 : -1 < phaseTarget (291 / 10000) - 2 := by unfold phaseTarget; linarith
    have htilt_gt : yTilt y - 2 * q < extendedGaussianTilt q (phaseTarget (291 / 10000) - 2) := by
      apply (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp
      rw [extendedGaussianMean_extendedGaussianTilt q_pos ht0]
      exact (le_sub_iff_add_le.mpr hMub).trans_lt (sub_lt_sub_right hMlt 2)
    rw [p1Inf_eq_p1AtTilt]
    refine (strictAnti_p1AtTilt htilt_gt).trans ?_
    unfold p1AtTilt
    obtain ⟨he, -, -, -, -, -, -, -, -, -⟩ := shifted_weights_nine_v15 hy
    have hZpos := extendedGaussianPartition_pos q_pos (lambda := yTilt y - 2 * q)
    have hP9pos : 0 < ninePartY_v15 y := by dsimp [y]; unfold ninePartY_v15 sevenPartY; norm_num
    have hle_phi : extendedGaussianExceptionalAtom q (yTilt y - 2 * q) /
        extendedGaussianPartition q (yTilt y - 2 * q) ≤ y / ninePartY_v15 y := by
      rw [div_le_iff₀ hZpos, div_mul_eq_mul_div, le_div_iff₀ hP9pos]
      calc extendedGaussianExceptionalAtom q (yTilt y - 2 * q) * ninePartY_v15 y
          ≤ extendedGaussianExceptionalAtom q (yTilt y - 2 * q) *
              (y ^ 2 / 2 * extendedGaussianPartition q (yTilt y - 2 * q)) :=
              mul_le_mul_of_nonneg_left hPlb (extendedGaussianExceptionalAtom_pos q _).le
        _ = (y ^ 2 / 2 * extendedGaussianExceptionalAtom q (yTilt y - 2 * q)) *
              extendedGaussianPartition q (yTilt y - 2 * q) := by ring
        _ = y * extendedGaussianPartition q (yTilt y - 2 * q) := by rw [he]
    have hrat : y / ninePartY_v15 y < 2 / 99 := by
      dsimp [y]; unfold ninePartY_v15 sevenPartY; norm_num
    exact lt_of_le_of_lt hle_phi hrat
  refine ⟨hp_mono, fun d hd ↦ ?_⟩
  have hp_d : p1Inf d < 2 / 99 :=
    (hp_mono (lt_of_le_of_lt hd.2 hx0_hi) le_rfl).trans hp_0291
  refine ⟨hp_d, ?_⟩
  rcases eq_or_lt_of_le hd.2 with rfl | hlt_x0
  · rw [capThresholdTheta_x0_eq_p1Inf]; exact hp_d
  · exact (capThresholdTheta_lt_p1Inf_of_lt_x0 ⟨hd.1, hlt_x0⟩).trans hp_d

private theorem extendedGaussianRawVariance_mul_partitionFn_ge_v15
    (l : ℝ) (s : Finset ℕ) :
    let M : ℝ := 2 + extendedGaussianMean q (l - 2 * q)
    ((1 - M) ^ 2 * gaussWeight l 1 +
        ∑ d ∈ s, (((d : ℝ) + 2 - M) ^ 2 * gaussWeight l ((d : ℤ) + 2))) ≤
      extendedGaussianRawVariance q (l - 2 * q) * partitionFn Sge1 l := by
  intro M
  set mu : ℝ := l - 2 * q
  set m : ℝ := extendedGaussianMean q mu
  have hZpos := extendedGaussianPartition_pos q_pos (lambda := mu)
  have hs0 := summable_extendedGaussianNaturalTerm (lambda := mu) q_pos
  have hs1 := summable_extendedGaussianFirstMoment (lambda := mu) q_pos
  have hs2 := summable_extendedGaussianSecondMoment (lambda := mu) q_pos
  have hs_var : Summable (fun d : ℕ ↦ ((d : ℝ) - m) ^ 2 * extendedGaussianNaturalTerm q mu d) := by
    refine ((hs2.sub (hs1.mul_left (2 * m))).add (hs0.mul_left (m ^ 2))).congr fun d ↦ ?_
    ring
  have htsum_var :
      (-1 - m) ^ 2 * extendedGaussianExceptionalAtom q mu +
          ∑' d : ℕ, ((d : ℝ) - m) ^ 2 * extendedGaussianNaturalTerm q mu d =
        extendedGaussianRawVariance q mu * extendedGaussianPartition q mu := by
    have hfun : (fun d : ℕ ↦ ((d : ℝ) - m) ^ 2 * extendedGaussianNaturalTerm q mu d) =
        fun d : ℕ ↦ ((d : ℝ) ^ 2 * extendedGaussianNaturalTerm q mu d -
          2 * m * ((d : ℝ) * extendedGaussianNaturalTerm q mu d)) +
          m ^ 2 * extendedGaussianNaturalTerm q mu d := by funext d; ring
    rw [hfun, ((hs2.sub (hs1.mul_left (2 * m))).tsum_add (hs0.mul_left (m ^ 2))),
      hs2.tsum_sub (hs1.mul_left (2 * m)), tsum_mul_left, tsum_mul_left]
    have hmZ : m * extendedGaussianPartition q mu = extendedGaussianFirstNumerator q mu := by
      dsimp [m]; unfold extendedGaussianMean; exact div_mul_cancel₀ _ hZpos.ne'
    unfold extendedGaussianRawVariance
    change (-1 - m) ^ 2 * extendedGaussianExceptionalAtom q mu +
        ((∑' d : ℕ, (d : ℝ) ^ 2 * extendedGaussianNaturalTerm q mu d -
            2 * m * ∑' d : ℕ, (d : ℝ) * extendedGaussianNaturalTerm q mu d) +
          m ^ 2 * ∑' d : ℕ, extendedGaussianNaturalTerm q mu d) =
      (extendedGaussianSecondNumerator q mu / extendedGaussianPartition q mu - m ^ 2) *
        extendedGaussianPartition q mu
    rw [sub_mul, div_mul_cancel₀ _ hZpos.ne']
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
  have hfin_le :
      (∑ d ∈ s, ((d : ℝ) - m) ^ 2 * extendedGaussianNaturalTerm q mu d) ≤
        ∑' d : ℕ, ((d : ℝ) - m) ^ 2 * extendedGaussianNaturalTerm q mu d :=
    hs_var.sum_le_tsum s fun d _ ↦ mul_nonneg (sq_nonneg _) (extendedGaussianNaturalTerm_pos q mu d).le
  set S : ℝ := Real.exp (2 * l - 2 * q)
  have hS_pos : 0 < S := Real.exp_pos _
  have hw1 : S * extendedGaussianExceptionalAtom q mu = gaussWeight l 1 := by
    dsimp [S, mu]; unfold extendedGaussianExceptionalAtom gaussWeight q
    rw [← Real.exp_add]; push_cast; congr 1; ring
  have hwd : ∀ d : ℕ, S * extendedGaussianNaturalTerm q mu d = gaussWeight l ((d : ℤ) + 2) := by
    intro d; dsimp [S, mu]; unfold extendedGaussianNaturalTerm gaussWeight q
    rw [← Real.exp_add]; push_cast; congr 1; ring
  have hlhs_eq :
      (1 - M) ^ 2 * gaussWeight l 1 +
          ∑ d ∈ s, (((d : ℝ) + 2 - M) ^ 2 * gaussWeight l ((d : ℤ) + 2)) =
        S * ((-1 - m) ^ 2 * extendedGaussianExceptionalAtom q mu +
          ∑ d ∈ s, ((d : ℝ) - m) ^ 2 * extendedGaussianNaturalTerm q mu d) := by
    rw [mul_add, Finset.mul_sum]
    have h1 : (1 - M) ^ 2 * gaussWeight l 1 =
        S * ((-1 - m) ^ 2 * extendedGaussianExceptionalAtom q mu) := by
      rw [← hw1, show 1 - M = -1 - m by dsimp [M, m, mu]; ring]; ring
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← hwd d, show (d : ℝ) + 2 - M = (d : ℝ) - m by dsimp [M, m, mu]; ring]; ring
  rw [hlhs_eq, partitionFn_Sge1_eq_shift_extendedGaussian l]
  calc S * ((-1 - m) ^ 2 * extendedGaussianExceptionalAtom q mu +
          ∑ d ∈ s, ((d : ℝ) - m) ^ 2 * extendedGaussianNaturalTerm q mu d)
      ≤ S * ((-1 - m) ^ 2 * extendedGaussianExceptionalAtom q mu +
          ∑' d : ℕ, ((d : ℝ) - m) ^ 2 * extendedGaussianNaturalTerm q mu d) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hfin_le) hS_pos.le
    _ = S * (extendedGaussianRawVariance q mu * extendedGaussianPartition q mu) := by rw [htsum_var]
    _ = extendedGaussianRawVariance q (l - 2 * q) * (S * extendedGaussianPartition q (l - 2 * q)) := by
        dsimp [mu]; ring

private theorem gaussWeight_and_partitionFn_Sge1_mono_v15 {l₁ l₂ : ℝ} (hle : l₁ ≤ l₂) :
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
  · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi]
    exact hw i hi
  · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi]

private theorem sge1RawVariance_gt_five_quarters_v15 :
    ∀ d ∈ Set.Icc (0 : ℝ) criticalPhaseX0,
      5 / 4 < extendedGaussianRawVariance q (sge1Tilt (phaseTarget d) - 2 * q) := by
  intro d hd
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v15
  obtain ⟨⟨_, hx0_hi⟩, -, -, -⟩ := criticalPhaseX0_bounds_and_sign
  set T : ℝ := phaseTarget d
  have hT_lo : (385629008 / 100000000 : ℝ) < T := by
    unfold T phaseTarget; linarith [hd.2, hx0_hi, h2lo]
  have hT_hi : T < 388539009 / 100000000 := by
    unfold T phaseTarget; linarith [hd.1, h2hi]
  have hT_385 : (385 / 100 : ℝ) ≤ T := by linarith
  have hT_389 : T ≤ 389 / 100 := by linarith
  set y_lo : ℝ := 509 / 50
  set y_hi : ℝ := 52 / 5
  obtain ⟨_, _, _, hM_ylo⟩ := sge1_bounds_at_yTilt_v15 (y := y_lo) (by dsimp [y_lo]; norm_num)
    (by dsimp [y_lo]; norm_num)
  obtain ⟨_, hP_yhi, hM_yhi, _⟩ := sge1_bounds_at_yTilt_v15 (y := y_hi) (by dsimp [y_hi]; norm_num)
    (by dsimp [y_hi]; norm_num)
  have hylo_lt : sge1MeanUb9Y_v15 y_lo < T := by
    have : sge1MeanUb9Y_v15 y_lo < 385629008 / 100000000 := by
      dsimp [y_lo]; unfold sge1MeanUb9Y_v15 nineFirstY_v15 sevenFirstY ninePartY_v15 sevenPartY; norm_num
    linarith
  have hyhi_gt : T < nineMeanY_v15 y_hi := by
    have : (388539009 / 100000000 : ℝ) < nineMeanY_v15 y_hi := by
      dsimp [y_hi]; unfold nineMeanY_v15 nineFirstY_v15 sevenFirstY ninePartY_v15 sevenPartY; norm_num
    linarith
  set lam : ℝ := sge1Tilt T
  have hmean_lam : extendedGaussianMean q (lam - 2 * q) = T - 2 := by
    have hl : lam - 2 * q = extendedGaussianTilt q (T - 2) := by dsimp [lam]; unfold sge1Tilt; ring
    rw [hl, extendedGaussianMean_extendedGaussianTilt q_pos (by linarith : -1 < T - 2)]
  have hlam_ge : yTilt y_lo ≤ lam := by
    have hlt : yTilt y_lo - 2 * q < lam - 2 * q :=
      (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp (by linarith [hM_ylo, hylo_lt, hmean_lam])
    linarith
  have hlam_le : lam ≤ yTilt y_hi := by
    have hlt : lam - 2 * q < yTilt y_hi - 2 * q :=
      (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp (by linarith [hM_yhi, hyhi_gt, hmean_lam])
    linarith
  obtain ⟨hw_mono, _⟩ := gaussWeight_and_partitionFn_Sge1_mono_v15 hlam_ge
  obtain ⟨_, hZ_le_hi⟩ := gaussWeight_and_partitionFn_Sge1_mono_v15 hlam_le
  have hZ_yhi : partitionFn Sge1 (yTilt y_hi) ≤ sge1Bound9Y_v15 y_hi := by
    rw [partitionFn_Sge1_eq_shift_extendedGaussian]
    have hS : Real.exp (2 * yTilt y_hi - 2 * q) = y_hi ^ 2 / 2 := by
      unfold yTilt q
      rw [show 2 * (Real.log 2 / 2 + Real.log y_hi) - 2 * Real.log 2 =
        2 * Real.log y_hi - Real.log 2 by ring, Real.exp_sub,
        show (2 : ℝ) * Real.log y_hi = ((2 : ℕ) : ℝ) * Real.log y_hi by norm_num,
        Real.exp_nat_mul, Real.exp_log (by dsimp [y_hi]; norm_num), Real.exp_log two_pos]
    rw [hS]; exact hP_yhi
  have hZ_ub : partitionFn Sge1 lam ≤ sge1Bound9Y_v15 y_hi := hZ_le_hi.trans hZ_yhi
  have hU_pos : 0 < sge1Bound9Y_v15 y_hi := by
    dsimp [y_hi]; unfold sge1Bound9Y_v15 ninePartY_v15 sevenPartY; norm_num
  have hV_pos := extendedGaussianRawVariance_pos q (lam - 2 * q) q_pos
  have hvar_ge := extendedGaussianRawVariance_mul_partitionFn_ge_v15 lam (Finset.range 6)
  have hM_eq : 2 + extendedGaussianMean q (lam - 2 * q) = T := by linarith only [hmean_lam]
  dsimp only at hvar_ge
  rw [hM_eq] at hvar_ge
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hvar_ge
  have hvar_ge' :
      (1 - T) ^ 2 * gaussWeight lam 1 + (2 - T) ^ 2 * gaussWeight lam 2 +
        (3 - T) ^ 2 * gaussWeight lam 3 + (4 - T) ^ 2 * gaussWeight lam 4 +
        (5 - T) ^ 2 * gaussWeight lam 5 + (6 - T) ^ 2 * gaussWeight lam 6 +
        (7 - T) ^ 2 * gaussWeight lam 7 ≤
        extendedGaussianRawVariance q (lam - 2 * q) * partitionFn Sge1 lam := by
    refine (le_of_eq ?_).trans hvar_ge
    norm_num [add_assoc]
  obtain ⟨-, -, w1, w2, w3, w4, w5, w6, w7⟩ := weights_yTilt y_lo (by dsimp [y_lo]; norm_num)
  have hc1 : (3249 / 400 : ℝ) ≤ (1 - T) ^ 2 := by nlinarith only [hT_385, hT_389]
  have hc2 : (1369 / 400 : ℝ) ≤ (2 - T) ^ 2 := by nlinarith only [hT_385, hT_389]
  have hc3 : (289 / 400 : ℝ) ≤ (3 - T) ^ 2 := by nlinarith only [hT_385, hT_389]
  have hc4 : (121 / 10000 : ℝ) ≤ (4 - T) ^ 2 := by nlinarith only [hT_385, hT_389]
  have hc5 : (12321 / 10000 : ℝ) ≤ (5 - T) ^ 2 := by nlinarith only [hT_385, hT_389]
  have hc6 : (44521 / 10000 : ℝ) ≤ (6 - T) ^ 2 := by nlinarith only [hT_385, hT_389]
  have hc7 : (96721 / 10000 : ℝ) ≤ (7 - T) ^ 2 := by nlinarith only [hT_385, hT_389]
  have ht1 : (3249 / 400 : ℝ) * y_lo ≤ (1 - T) ^ 2 * gaussWeight lam 1 :=
    w1 ▸ mul_le_mul hc1 (hw_mono 1 (by norm_num)) (gaussWeight_pos _ _).le (sq_nonneg _)
  have ht2 : (1369 / 400 : ℝ) * (y_lo ^ 2 / 2) ≤ (2 - T) ^ 2 * gaussWeight lam 2 :=
    w2 ▸ mul_le_mul hc2 (hw_mono 2 (by norm_num)) (gaussWeight_pos _ _).le (sq_nonneg _)
  have ht3 : (289 / 400 : ℝ) * (y_lo ^ 3 / 8) ≤ (3 - T) ^ 2 * gaussWeight lam 3 :=
    w3 ▸ mul_le_mul hc3 (hw_mono 3 (by norm_num)) (gaussWeight_pos _ _).le (sq_nonneg _)
  have ht4 : (121 / 10000 : ℝ) * (y_lo ^ 4 / 64) ≤ (4 - T) ^ 2 * gaussWeight lam 4 :=
    w4 ▸ mul_le_mul hc4 (hw_mono 4 (by norm_num)) (gaussWeight_pos _ _).le (sq_nonneg _)
  have ht5 : (12321 / 10000 : ℝ) * (y_lo ^ 5 / 1024) ≤ (5 - T) ^ 2 * gaussWeight lam 5 :=
    w5 ▸ mul_le_mul hc5 (hw_mono 5 (by norm_num)) (gaussWeight_pos _ _).le (sq_nonneg _)
  have ht6 : (44521 / 10000 : ℝ) * (y_lo ^ 6 / 32768) ≤ (6 - T) ^ 2 * gaussWeight lam 6 :=
    w6 ▸ mul_le_mul hc6 (hw_mono 6 (by norm_num)) (gaussWeight_pos _ _).le (sq_nonneg _)
  have ht7 : (96721 / 10000 : ℝ) * (y_lo ^ 7 / 2097152) ≤ (7 - T) ^ 2 * gaussWeight lam 7 :=
    w7 ▸ mul_le_mul hc7 (hw_mono 7 (by norm_num)) (gaussWeight_pos _ _).le (sq_nonneg _)
  have hnum_gt :
      5 / 4 * sge1Bound9Y_v15 y_hi <
        (3249 / 400 : ℝ) * y_lo + (1369 / 400 : ℝ) * (y_lo ^ 2 / 2) +
          (289 / 400 : ℝ) * (y_lo ^ 3 / 8) + (121 / 10000 : ℝ) * (y_lo ^ 4 / 64) +
          (12321 / 10000 : ℝ) * (y_lo ^ 5 / 1024) + (44521 / 10000 : ℝ) * (y_lo ^ 6 / 32768) +
          (96721 / 10000 : ℝ) * (y_lo ^ 7 / 2097152) := by
    dsimp [y_lo, y_hi]; unfold sge1Bound9Y_v15 ninePartY_v15 sevenPartY; norm_num
  have hprod_gt : 5 / 4 * sge1Bound9Y_v15 y_hi <
      extendedGaussianRawVariance q (lam - 2 * q) * sge1Bound9Y_v15 y_hi := by
    have hrhs_le := mul_le_mul_of_nonneg_left hZ_ub hV_pos.le
    linarith only [hnum_gt, ht1, ht2, ht3, ht4, ht5, ht6, ht7, hvar_ge', hrhs_le]
  exact (mul_lt_mul_iff_left₀ hU_pos).mp hprod_gt

private theorem sge1RawVariance_cell_gt_one_third_v15 {a b ξ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hb16 : b ≤ 16)
    (hξ : ξ ∈ Set.Icc (yTilt a) (yTilt b))
    (hnum : 1 / 3 * sge1Bound9Y_v15 b < 2 * min (a ^ 2 / 2) (a ^ 4 / 64)) :
    1 / 3 < extendedGaussianRawVariance q (ξ - 2 * q) := by
  obtain ⟨hw_mono, _⟩ := gaussWeight_and_partitionFn_Sge1_mono_v15 hξ.1
  obtain ⟨_, hZ_le_b⟩ := gaussWeight_and_partitionFn_Sge1_mono_v15 hξ.2
  obtain ⟨_, hP_b, _, _⟩ := sge1_bounds_at_yTilt_v15 hb hb16
  have hZ_yb : partitionFn Sge1 (yTilt b) ≤ sge1Bound9Y_v15 b := by
    rw [partitionFn_Sge1_eq_shift_extendedGaussian]
    have hS : Real.exp (2 * yTilt b - 2 * q) = b ^ 2 / 2 := by
      unfold yTilt q
      rw [show 2 * (Real.log 2 / 2 + Real.log b) - 2 * Real.log 2 =
        2 * Real.log b - Real.log 2 by ring, Real.exp_sub,
        show (2 : ℝ) * Real.log b = ((2 : ℕ) : ℝ) * Real.log b by norm_num,
        Real.exp_nat_mul, Real.exp_log hb, Real.exp_log two_pos]
    rw [hS]; exact hP_b
  have hZ_ub : partitionFn Sge1 ξ ≤ sge1Bound9Y_v15 b := hZ_le_b.trans hZ_yb
  have hU_pos : 0 < sge1Bound9Y_v15 b := by
    have := sevenPartY_pos hb; unfold sge1Bound9Y_v15 ninePartY_v15; positivity
  have hV_pos := extendedGaussianRawVariance_pos q (ξ - 2 * q) q_pos
  set M : ℝ := 2 + extendedGaussianMean q (ξ - 2 * q)
  have hvar_ge :
      (1 - M) ^ 2 * gaussWeight ξ 1 +
          ((2 - M) ^ 2 * gaussWeight ξ 2 + (4 - M) ^ 2 * gaussWeight ξ 4) ≤
        extendedGaussianRawVariance q (ξ - 2 * q) * partitionFn Sge1 ξ := by
    have h0 := extendedGaussianRawVariance_mul_partitionFn_ge_v15 ξ ({0, 2} : Finset ℕ)
    dsimp only at h0
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 2)] at h0
    refine (le_of_eq ?_).trans h0
    dsimp [M]; norm_num
  obtain ⟨-, -, -, w2, -, w4, -, -, -⟩ := weights_yTilt a ha
  set w_min : ℝ := min (a ^ 2 / 2) (a ^ 4 / 64)
  have hw2_ge : w_min ≤ gaussWeight ξ 2 :=
    (min_le_left _ _).trans (w2 ▸ hw_mono 2 (by norm_num))
  have hw4_ge : w_min ≤ gaussWeight ξ 4 :=
    (min_le_right _ _).trans (w4 ▸ hw_mono 4 (by norm_num))
  have hsq_ge2 : 2 ≤ (2 - M) ^ 2 + (4 - M) ^ 2 := by
    have hnn := sq_nonneg (M - 3)
    linarith only [hnn]
  have hw_min_nn : 0 ≤ w_min := le_min (by positivity) (by positivity)
  have ht_pair : 2 * w_min ≤ (2 - M) ^ 2 * gaussWeight ξ 2 + (4 - M) ^ 2 * gaussWeight ξ 4 := by
    calc 2 * w_min
        ≤ ((2 - M) ^ 2 + (4 - M) ^ 2) * w_min := mul_le_mul_of_nonneg_right hsq_ge2 hw_min_nn
      _ = (2 - M) ^ 2 * w_min + (4 - M) ^ 2 * w_min := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hw2_ge (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hw4_ge (sq_nonneg _))
  have h1_nn : 0 ≤ (1 - M) ^ 2 * gaussWeight ξ 1 :=
    mul_nonneg (sq_nonneg _) (gaussWeight_pos _ _).le
  have hrhs_le := mul_le_mul_of_nonneg_left hZ_ub hV_pos.le
  have hprod_gt : 1 / 3 * sge1Bound9Y_v15 b <
      extendedGaussianRawVariance q (ξ - 2 * q) * sge1Bound9Y_v15 b :=
    calc 1 / 3 * sge1Bound9Y_v15 b
        < 2 * w_min := hnum
      _ ≤ (2 - M) ^ 2 * gaussWeight ξ 2 + (4 - M) ^ 2 * gaussWeight ξ 4 := ht_pair
      _ ≤ (1 - M) ^ 2 * gaussWeight ξ 1 +
            ((2 - M) ^ 2 * gaussWeight ξ 2 + (4 - M) ^ 2 * gaussWeight ξ 4) :=
          le_add_of_nonneg_left h1_nn
      _ ≤ extendedGaussianRawVariance q (ξ - 2 * q) * partitionFn Sge1 ξ := hvar_ge
      _ ≤ extendedGaussianRawVariance q (ξ - 2 * q) * sge1Bound9Y_v15 b := hrhs_le
  exact (mul_lt_mul_iff_left₀ hU_pos).mp hprod_gt

private theorem sge1RawVariance_gt_one_third_v15 :
    ∀ ξ : ℝ, 2 + extendedGaussianMean q (ξ - 2 * q) ∈ Set.Icc (285 / 100 : ℝ) 3 →
      1 / 3 < extendedGaussianRawVariance q (ξ - 2 * q) := by
  intro ξ hM
  obtain ⟨_, _, _, hM_47⟩ := sge1_bounds_at_yTilt_v15 (y := 47 / 10) (by norm_num) (by norm_num)
  obtain ⟨_, _, hM_28, _⟩ := sge1_bounds_at_yTilt_v15 (y := 28 / 5) (by norm_num) (by norm_num)
  have h47_lt : sge1MeanUb9Y_v15 (47 / 10) < 285 / 100 := by
    unfold sge1MeanUb9Y_v15 nineFirstY_v15 sevenFirstY ninePartY_v15 sevenPartY; norm_num
  have h28_gt : (3 : ℝ) < nineMeanY_v15 (28 / 5) := by
    unfold nineMeanY_v15 nineFirstY_v15 sevenFirstY ninePartY_v15 sevenPartY; norm_num
  have hξ_ge : yTilt (47 / 10) ≤ ξ := by
    have hlt : yTilt (47 / 10) - 2 * q < ξ - 2 * q :=
      (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp (by linarith [hM_47, h47_lt, hM.1])
    linarith
  have hξ_le : ξ ≤ yTilt (28 / 5) := by
    have hlt : ξ - 2 * q < yTilt (28 / 5) - 2 * q :=
      (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp (by linarith [hM_28, h28_gt, hM.2])
    linarith
  rcases le_total ξ (yTilt (49 / 10)) with h1 | h1
  · exact sge1RawVariance_cell_gt_one_third_v15 (by norm_num) (by norm_num) (by norm_num) ⟨hξ_ge, h1⟩
      (by unfold sge1Bound9Y_v15 ninePartY_v15 sevenPartY; norm_num)
  · rcases le_total ξ (yTilt (51 / 10)) with h2 | h2
    · exact sge1RawVariance_cell_gt_one_third_v15 (by norm_num) (by norm_num) (by norm_num) ⟨h1, h2⟩
        (by unfold sge1Bound9Y_v15 ninePartY_v15 sevenPartY; norm_num)
    · rcases le_total ξ (yTilt (107 / 20)) with h3 | h3
      · exact sge1RawVariance_cell_gt_one_third_v15 (by norm_num) (by norm_num) (by norm_num) ⟨h2, h3⟩
          (by unfold sge1Bound9Y_v15 ninePartY_v15 sevenPartY; norm_num)
      · exact sge1RawVariance_cell_gt_one_third_v15 (by norm_num) (by norm_num) (by norm_num) ⟨h3, hξ_le⟩
          (by unfold sge1Bound9Y_v15 ninePartY_v15 sevenPartY; norm_num)

private theorem log_partitionFn_Sge1_sub_ge_at_tilt_v15 {u : ℝ} (hu : 1 < u) (l : ℝ) :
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

private theorem dualValue_Sge1_bounds_of_yTilt_bracket_v15 {ya yb T : ℝ}
    (hya : 0 < ya) (hya16 : ya ≤ 16) (hyb : 0 < yb) (hyb16 : yb ≤ 16) (hyab : ya ≤ yb)
    (hm_gt1 : 1 < nineMeanY_v15 ya)
    (hT_lo : sge1MeanUb9Y_v15 ya ≤ T) (hT_hi : T ≤ nineMeanY_v15 yb) :
    Real.log (ninePartY_v15 ya) - yTilt ya * nineMeanY_v15 ya - yTilt yb * (T - nineMeanY_v15 ya) ≤
        dualValue Sge1 T ∧
      dualValue Sge1 T ≤ Real.log (sge1Bound9Y_v15 ya) - yTilt ya * T := by
  obtain ⟨hP_ya, hU_ya, hM_ya_lo, hM_ya_hi⟩ := sge1_bounds_at_yTilt_v15 hya hya16
  obtain ⟨_, _, hM_yb_lo, _⟩ := sge1_bounds_at_yTilt_v15 hyb hyb16
  set u_a : ℝ := extendedGaussianMean q (yTilt ya - 2 * q) + 2
  have hu_a_gt1 : 1 < u_a := lt_of_lt_of_le hm_gt1 hM_ya_lo
  have hT_gt1 : 1 < T := lt_of_lt_of_le hu_a_gt1 (hM_ya_hi.trans hT_lo)
  have hZ_ya_eq : partitionFn Sge1 (yTilt ya) =
      ya ^ 2 / 2 * extendedGaussianPartition q (yTilt ya - 2 * q) := by
    rw [partitionFn_Sge1_eq_shift_extendedGaussian]
    have hS : Real.exp (2 * yTilt ya - 2 * q) = ya ^ 2 / 2 := by
      unfold yTilt q
      rw [show 2 * (Real.log 2 / 2 + Real.log ya) - 2 * Real.log 2 =
        2 * Real.log ya - Real.log 2 by ring, Real.exp_sub,
        show (2 : ℝ) * Real.log ya = ((2 : ℕ) : ℝ) * Real.log ya by norm_num,
        Real.exp_nat_mul, Real.exp_log hya, Real.exp_log two_pos]
    rw [hS]
  have hP9_pos : 0 < ninePartY_v15 ya := by
    have := sevenPartY_pos hya; unfold ninePartY_v15; positivity
  have hZya_pos : 0 < partitionFn Sge1 (yTilt ya) := by
    rw [hZ_ya_eq]; exact lt_of_lt_of_le hP9_pos hP_ya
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
    have hmin_ua := log_partitionFn_Sge1_sub_ge_at_tilt_v15 hu_a_gt1 lam
    rw [htilt_ua] at hmin_ua
    have hlog_ge : Real.log (ninePartY_v15 ya) ≤ Real.log (partitionFn Sge1 (yTilt ya)) :=
      Real.log_le_log hP9_pos (hZ_ya_eq ▸ hP_ya)
    have hyTilt_le : yTilt ya ≤ yTilt yb := by
      unfold yTilt; linarith [Real.log_le_log hya hyab]
    have hT_ge_ua : 0 ≤ T - u_a := by linarith [hM_ya_hi, hT_lo]
    have hua_ge_m9 : 0 ≤ u_a - nineMeanY_v15 ya := by linarith [hM_ya_lo]
    have h1 : -lam * (T - u_a) ≥ -yTilt yb * (T - u_a) := by nlinarith
    have h2 : (yTilt yb - yTilt ya) * (u_a - nineMeanY_v15 ya) ≥ 0 :=
      mul_nonneg (by linarith) hua_ge_m9
    rw [hdual_eq]
    change _ ≤ Real.log (partitionFn Sge1 lam) - lam * T
    linarith
  · rw [hdual_eq]
    have hmin_T := log_partitionFn_Sge1_sub_ge_at_tilt_v15 hT_gt1 (yTilt ya)
    have hlog_le : Real.log (partitionFn Sge1 (yTilt ya)) ≤ Real.log (sge1Bound9Y_v15 ya) :=
      Real.log_le_log hZya_pos (hZ_ya_eq ▸ hU_ya)
    linarith

private theorem boundaryPenaltyPsi_zero_bounds_v15 :
    let Psi0 : ℝ :=
      (dualValue Sge1 (phaseTarget 0) -
        dualValue (shiftSupportOne Sge1) (phaseTarget 0)) / (4 * Real.log 2)
    (73 / 10000 : ℝ) < Psi0 ∧ Psi0 < 731 / 100000 := by
  intro Psi0
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v15
  have hqlo := Real.log_two_gt_d9
  have hqhi := Real.log_two_lt_d9
  set T0 : ℝ := phaseTarget 0
  have hT0_def : T0 = 1 + 2 / Real.log 2 := by unfold T0 phaseTarget; ring
  have hT0m1_gt1 : 1 < T0 - 1 := by linarith [hT0_def, h2lo]
  have h1_sge1 : (1 : ℤ) ∈ Sge1 := show (1 : ℤ) ≤ 1 from le_rfl
  have hshift_T0 :
      dualValue (shiftSupportOne Sge1) T0 =
        dualValue Sge1 (T0 - 1) - 2 - Real.log 2 / 2 := by
    have h := dualValue_shiftSupportOne (S := Sge1) (T := T0 - 1) ⟨1, h1_sge1⟩
      ⟨Real.log (partitionFn Sge1 (sge1Tilt (T0 - 1))) - sge1Tilt (T0 - 1) * (T0 - 1), by
        rintro _ ⟨l, rfl⟩; exact log_partitionFn_Sge1_sub_ge_at_tilt_v15 hT0m1_gt1 l⟩
    rw [show T0 - 1 + 1 = T0 by ring] at h
    rw [h, hT0_def]
    have hmul : Real.log 2 * (1 + 2 / Real.log 2) = Real.log 2 + 2 := by
      field_simp [hq_pos.ne']
    linarith
  set ya : ℝ := 25989 / 2500
  set yb : ℝ := 51979 / 5000
  set za : ℝ := 49761 / 10000
  set zb : ℝ := 49763 / 10000
  have hbr_T0 := dualValue_Sge1_bounds_of_yTilt_bracket_v15 (ya := ya) (yb := yb) (T := T0)
    (by dsimp [ya]; norm_num) (by dsimp [ya]; norm_num)
    (by dsimp [yb]; norm_num) (by dsimp [yb]; norm_num) (by dsimp [ya, yb]; norm_num)
    (by dsimp [ya]; unfold nineMeanY_v15 nineFirstY_v15 sevenFirstY ninePartY_v15 sevenPartY; norm_num)
    (by have : sge1MeanUb9Y_v15 ya < 1 + (288539008 / 100000000 : ℝ) := by
          dsimp [ya]; unfold sge1MeanUb9Y_v15 nineFirstY_v15 sevenFirstY ninePartY_v15 sevenPartY; norm_num
        linarith [hT0_def, h2lo])
    (by have : 1 + (288539009 / 100000000 : ℝ) < nineMeanY_v15 yb := by
          dsimp [yb]; unfold nineMeanY_v15 nineFirstY_v15 sevenFirstY ninePartY_v15 sevenPartY; norm_num
        linarith [hT0_def, h2hi])
  have hbr_T0m1 := dualValue_Sge1_bounds_of_yTilt_bracket_v15 (ya := za) (yb := zb) (T := T0 - 1)
    (by dsimp [za]; norm_num) (by dsimp [za]; norm_num)
    (by dsimp [zb]; norm_num) (by dsimp [zb]; norm_num) (by dsimp [za, zb]; norm_num)
    (by dsimp [za]; unfold nineMeanY_v15 nineFirstY_v15 sevenFirstY ninePartY_v15 sevenPartY; norm_num)
    (by have : sge1MeanUb9Y_v15 za < (288539008 / 100000000 : ℝ) := by
          dsimp [za]; unfold sge1MeanUb9Y_v15 nineFirstY_v15 sevenFirstY ninePartY_v15 sevenPartY; norm_num
        linarith [hT0_def, h2lo])
    (by have : (288539009 / 100000000 : ℝ) < nineMeanY_v15 zb := by
          dsimp [zb]; unfold nineMeanY_v15 nineFirstY_v15 sevenFirstY ninePartY_v15 sevenPartY; norm_num
        linarith [hT0_def, h2hi])
  have hPya_pos : 0 < ninePartY_v15 ya := by dsimp [ya]; unfold ninePartY_v15 sevenPartY; norm_num
  have hPza_pos : 0 < ninePartY_v15 za := by dsimp [za]; unfold ninePartY_v15 sevenPartY; norm_num
  have hUya_pos : 0 < sge1Bound9Y_v15 ya := by dsimp [ya]; unfold sge1Bound9Y_v15 ninePartY_v15 sevenPartY; norm_num
  have hUza_pos : 0 < sge1Bound9Y_v15 za := by dsimp [za]; unfold sge1Bound9Y_v15 ninePartY_v15 sevenPartY; norm_num
  -- 8 rational artanh (`N = 5`) certificates:
  have hlog_ratio_lb :
      3 * (0.6931471803 : ℝ) + 203978518257 / 500000000000 ≤
        Real.log (ninePartY_v15 ya) - Real.log (sge1Bound9Y_v15 za) := by
    rw [← Real.log_div hPya_pos.ne' hUza_pos.ne']
    have hc8 : 3 * (0.6931471803 : ℝ) ≤ Real.log 8 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith [hqlo]
    exact log_ge_of_artanh (m := ninePartY_v15 ya / sge1Bound9Y_v15 za) (c := 8)
      (u := 201195829 / 1000000000) (lc := 3 * (0.6931471803 : ℝ))
      (L := 203978518257 / 500000000000) (by norm_num) hc8 (by norm_num) (by norm_num)
      (by dsimp [ya, za]; unfold sge1Bound9Y_v15 ninePartY_v15 sevenPartY; norm_num) 5
      (by norm_num [Finset.sum_range_succ])
  have hlog_ratio_ub :
      Real.log (sge1Bound9Y_v15 ya) - Real.log (ninePartY_v15 za) ≤
        4 * (0.6931471808 : ℝ) - 142594631301 / 500000000000 := by
    have hc16 : -(4 * (0.6931471808 : ℝ)) ≤ Real.log (1 / 16) := by
      rw [one_div, Real.log_inv, show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith [hqhi]
    have hinv := log_ge_of_artanh (m := ninePartY_v15 za / sge1Bound9Y_v15 ya) (c := 1 / 16)
      (u := 70817979 / 500000000) (lc := -(4 * (0.6931471808 : ℝ)))
      (L := 142594631301 / 500000000000) (by norm_num) hc16 (by norm_num) (by norm_num)
      (by dsimp [ya, za]; unfold sge1Bound9Y_v15 ninePartY_v15 sevenPartY; norm_num) 5
      (by norm_num [Finset.sum_range_succ])
    rw [Real.log_div hPza_pos.ne' hUya_pos.ne'] at hinv
    linarith
  have hlog_ya_lb : 3 * (0.6931471803 : ℝ) + 8185659289 / 31250000000 ≤ Real.log ya := by
    have hc8 : 3 * (0.6931471803 : ℝ) ≤ Real.log 8 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith [hqlo]
    exact log_ge_of_artanh (m := ya) (c := 8) (u := 130226793 / 1000000000)
      (lc := 3 * (0.6931471803 : ℝ)) (L := 8185659289 / 31250000000)
      (by norm_num) hc8 (by norm_num) (by norm_num) (by dsimp [ya]; norm_num) 5
      (by norm_num [Finset.sum_range_succ])
  have hlog_ya_ub : Real.log ya ≤ 4 * (0.6931471808 : ℝ) - 107801518243 / 250000000000 := by
    have hc16 : -(4 * (0.6931471808 : ℝ)) ≤ Real.log (1 / 16) := by
      rw [one_div, Real.log_inv, show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith [hqhi]
    have hinv := log_ge_of_artanh (m := 1 / ya) (c := 1 / 16) (u := 42464653 / 200000000)
      (lc := -(4 * (0.6931471808 : ℝ))) (L := 107801518243 / 250000000000)
      (by norm_num) hc16 (by norm_num) (by norm_num) (by dsimp [ya]; norm_num) 5
      (by norm_num [Finset.sum_range_succ])
    rw [one_div, Real.log_inv] at hinv; linarith
  have hlog_yb_ub : Real.log yb ≤ 4 * (0.6931471808 : ℝ) - 215593417889 / 500000000000 := by
    have hc16 : -(4 * (0.6931471808 : ℝ)) ≤ Real.log (1 / 16) := by
      rw [one_div, Real.log_inv, show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith [hqhi]
    have hinv := log_ge_of_artanh (m := 1 / yb) (c := 1 / 16) (u := 1326963 / 6250000)
      (lc := -(4 * (0.6931471808 : ℝ))) (L := 215593417889 / 500000000000)
      (by norm_num) hc16 (by norm_num) (by norm_num) (by dsimp [yb]; norm_num) 5
      (by norm_num [Finset.sum_range_succ])
    rw [one_div, Real.log_inv] at hinv; linarith
  have hlog_za_lb : 2 * (0.6931471803 : ℝ) + 218352090227 / 1000000000000 ≤ Real.log za := by
    have hc4 : 2 * (0.6931471803 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith [hqlo]
    exact log_ge_of_artanh (m := za) (c := 4) (u := 27186083 / 250000000)
      (lc := 2 * (0.6931471803 : ℝ)) (L := 218352090227 / 1000000000000)
      (by norm_num) hc4 (by norm_num) (by norm_num) (by dsimp [za]; norm_num) 5
      (by norm_num [Finset.sum_range_succ])
  have hlog_za_ub : Real.log za ≤ 3 * (0.6931471808 : ℝ) - 59349383559 / 125000000000 := by
    have hc8 : -(3 * (0.6931471808 : ℝ)) ≤ Real.log (1 / 8) := by
      rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith [hqhi]
    have hinv := log_ge_of_artanh (m := 1 / za) (c := 1 / 8) (u := 5825903 / 25000000)
      (lc := -(3 * (0.6931471808 : ℝ))) (L := 59349383559 / 125000000000)
      (by norm_num) hc8 (by norm_num) (by norm_num) (by dsimp [za]; norm_num) 5
      (by norm_num [Finset.sum_range_succ])
    rw [one_div, Real.log_inv] at hinv; linarith
  have hlog_zb_ub : Real.log zb ≤ 3 * (0.6931471808 : ℝ) - 474754875981 / 1000000000000 := by
    have hc8 : -(3 * (0.6931471808 : ℝ)) ≤ Real.log (1 / 8) := by
      rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith [hqhi]
    have hinv := log_ge_of_artanh (m := 1 / zb) (c := 1 / 8) (u := 46603423 / 200000000)
      (lc := -(3 * (0.6931471808 : ℝ))) (L := 474754875981 / 1000000000000)
      (by norm_num) hc8 (by norm_num) (by norm_num) (by dsimp [zb]; norm_num) 5
      (by norm_num [Finset.sum_range_succ])
    rw [one_div, Real.log_inv] at hinv; linarith
  have hqT0 : Real.log 2 / 2 * (T0 - 1) = 1 := by
    rw [hT0_def]; field_simp [hq_pos.ne']; ring
  -- Cancellation identities for the `q/2` parts of `yTilt`:
  have hcancel_lb :
      (Real.log (ninePartY_v15 ya) - yTilt ya * nineMeanY_v15 ya -
          yTilt yb * (T0 - nineMeanY_v15 ya)) -
        ((Real.log (sge1Bound9Y_v15 za) - yTilt za * (T0 - 1)) - 2 - Real.log 2 / 2) =
      2 + (Real.log (ninePartY_v15 ya) - Real.log (sge1Bound9Y_v15 za)) -
        Real.log ya * nineMeanY_v15 ya - Real.log yb * (T0 - nineMeanY_v15 ya) +
        Real.log za * (T0 - 1) := by
    unfold yTilt; ring
  have hcancel_ub :
      (Real.log (sge1Bound9Y_v15 ya) - yTilt ya * T0) -
        ((Real.log (ninePartY_v15 za) - yTilt za * nineMeanY_v15 za -
            yTilt zb * ((T0 - 1) - nineMeanY_v15 za)) - 2 - Real.log 2 / 2) =
      2 + (Real.log (sge1Bound9Y_v15 ya) - Real.log (ninePartY_v15 za)) -
        Real.log ya * T0 + Real.log za * nineMeanY_v15 za +
        Real.log zb * ((T0 - 1) - nineMeanY_v15 za) := by
    unfold yTilt; ring
  have hMya_pos : 0 < nineMeanY_v15 ya := by
    dsimp [ya]; unfold nineMeanY_v15 nineFirstY_v15 sevenFirstY ninePartY_v15 sevenPartY; norm_num
  have hMza_pos : 0 < nineMeanY_v15 za := by
    dsimp [za]; unfold nineMeanY_v15 nineFirstY_v15 sevenFirstY ninePartY_v15 sevenPartY; norm_num
  have hT0_sub_Mya_pos : 0 ≤ T0 - nineMeanY_v15 ya := by
    have : nineMeanY_v15 ya ≤ 1 + (288539008 / 100000000 : ℝ) := by
      dsimp [ya]; unfold nineMeanY_v15 nineFirstY_v15 sevenFirstY ninePartY_v15 sevenPartY; norm_num
    linarith [hT0_def, h2lo]
  have hT0m1_sub_Mza_pos : 0 ≤ (T0 - 1) - nineMeanY_v15 za := by
    have : nineMeanY_v15 za ≤ (288539008 / 100000000 : ℝ) := by
      dsimp [za]; unfold nineMeanY_v15 nineFirstY_v15 sevenFirstY ninePartY_v15 sevenPartY; norm_num
    linarith [hT0_def, h2lo]
  have hlog_yb_pos : 0 < Real.log yb := Real.log_pos (by dsimp [yb]; norm_num)
  have hlog_zb_pos : 0 < Real.log zb := Real.log_pos (by dsimp [zb]; norm_num)
  dsimp [Psi0]
  change (73 / 10000 : ℝ) < (dualValue Sge1 T0 - dualValue (shiftSupportOne Sge1) T0) / (4 * Real.log 2) ∧
    (dualValue Sge1 T0 - dualValue (shiftSupportOne Sge1) T0) / (4 * Real.log 2) < 731 / 100000
  rw [hshift_T0]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    have hdiff_ge :
        2 + (Real.log (ninePartY_v15 ya) - Real.log (sge1Bound9Y_v15 za)) -
            Real.log ya * nineMeanY_v15 ya - Real.log yb * (T0 - nineMeanY_v15 ya) +
            Real.log za * (T0 - 1) ≤
          dualValue Sge1 T0 - (dualValue Sge1 (T0 - 1) - 2 - Real.log 2 / 2) := by
      linarith [hbr_T0.1, hbr_T0m1.2, hcancel_lb]
    have ht1 : Real.log ya * nineMeanY_v15 ya ≤
        (4 * (0.6931471808 : ℝ) - 107801518243 / 250000000000) * nineMeanY_v15 ya :=
      mul_le_mul_of_nonneg_right hlog_ya_ub hMya_pos.le
    have ht2 : Real.log yb * (T0 - nineMeanY_v15 ya) ≤
        (4 * (0.6931471808 : ℝ) - 215593417889 / 500000000000) *
          (1 + (288539009 / 100000000 : ℝ) - nineMeanY_v15 ya) :=
      mul_le_mul hlog_yb_ub (by linarith [hT0_def, h2hi]) hT0_sub_Mya_pos (by norm_num)
    have ht3 :
        (2 * (0.6931471803 : ℝ) + 218352090227 / 1000000000000) * (288539008 / 100000000 : ℝ) ≤
          Real.log za * (T0 - 1) :=
      mul_le_mul hlog_za_lb (by linarith [hT0_def, h2lo]) (by norm_num) (le_trans (by norm_num) hlog_za_lb)
    have hrat_lb :
        (73 / 10000 : ℝ) * (4 * (0.6931471808 : ℝ)) <
          2 + (3 * (0.6931471803 : ℝ) + 203978518257 / 500000000000) -
            (4 * (0.6931471808 : ℝ) - 107801518243 / 250000000000) * nineMeanY_v15 ya -
            (4 * (0.6931471808 : ℝ) - 215593417889 / 500000000000) *
              (1 + (288539009 / 100000000 : ℝ) - nineMeanY_v15 ya) +
            (2 * (0.6931471803 : ℝ) + 218352090227 / 1000000000000) *
              (288539008 / 100000000 : ℝ) := by
      dsimp [ya]; unfold nineMeanY_v15 nineFirstY_v15 sevenFirstY ninePartY_v15 sevenPartY; norm_num
    linarith [hqhi]
  · rw [div_lt_iff₀ (by positivity)]
    have hdiff_le :
        dualValue Sge1 T0 - (dualValue Sge1 (T0 - 1) - 2 - Real.log 2 / 2) ≤
          2 + (Real.log (sge1Bound9Y_v15 ya) - Real.log (ninePartY_v15 za)) -
            Real.log ya * T0 + Real.log za * nineMeanY_v15 za +
            Real.log zb * ((T0 - 1) - nineMeanY_v15 za) := by
      linarith [hbr_T0.2, hbr_T0m1.1, hcancel_ub]
    have ht1 :
        (3 * (0.6931471803 : ℝ) + 8185659289 / 31250000000) *
          (1 + (288539008 / 100000000 : ℝ)) ≤ Real.log ya * T0 :=
      mul_le_mul hlog_ya_lb (by linarith [hT0_def, h2lo]) (by norm_num) (le_trans (by norm_num) hlog_ya_lb)
    have ht2 : Real.log za * nineMeanY_v15 za ≤
        (3 * (0.6931471808 : ℝ) - 59349383559 / 125000000000) * nineMeanY_v15 za :=
      mul_le_mul_of_nonneg_right hlog_za_ub hMza_pos.le
    have ht3 : Real.log zb * ((T0 - 1) - nineMeanY_v15 za) ≤
        (3 * (0.6931471808 : ℝ) - 474754875981 / 1000000000000) *
          ((288539009 / 100000000 : ℝ) - nineMeanY_v15 za) :=
      mul_le_mul hlog_zb_ub (by linarith [hT0_def, h2hi]) hT0m1_sub_Mza_pos (by norm_num)
    have hrat_ub :
        2 + (4 * (0.6931471808 : ℝ) - 142594631301 / 500000000000) -
          (3 * (0.6931471803 : ℝ) + 8185659289 / 31250000000) *
            (1 + (288539008 / 100000000 : ℝ)) +
          (3 * (0.6931471808 : ℝ) - 59349383559 / 125000000000) * nineMeanY_v15 za +
          (3 * (0.6931471808 : ℝ) - 474754875981 / 1000000000000) *
            ((288539009 / 100000000 : ℝ) - nineMeanY_v15 za) <
          (731 / 100000 : ℝ) * (4 * (0.6931471803 : ℝ)) := by
      dsimp [za]; unfold nineMeanY_v15 nineFirstY_v15 sevenFirstY ninePartY_v15 sevenPartY; norm_num
    linarith [hqlo]

private theorem hasDerivAt_sge1Tilt_v15 {u : ℝ} (hu : 1 < u) :
    HasDerivAt sge1Tilt (1 / extendedGaussianRawVariance q (sge1Tilt u - 2 * q)) u := by
  set t : ℝ := u - 2
  have ht : -1 < t := by dsimp [t]; linarith
  set μ : ℝ := extendedGaussianTilt q t
  have hsge1_μ : sge1Tilt u - 2 * q = μ := by unfold sge1Tilt; dsimp [μ, t]; ring
  set V : ℝ := extendedGaussianRawVariance q μ
  have hV_pos : 0 < V := extendedGaussianRawVariance_pos q μ q_pos
  have hd_mean := hasDerivAt_extendedGaussianMean q μ q_pos
  -- Local Lipschitz continuity of `extendedGaussianTilt q` around `t`
  set A : ℝ := (t - 1) / 2
  set B : ℝ := t + 1
  have hA : -1 < A := by dsimp [A]; linarith
  have hAB : A ≤ B := by dsimp [A, B]; linarith
  obtain ⟨M_t, hMt_nn, hMt⟩ := exists_abs_extendedGaussianTilt_le_on_compact q_pos hA hAB
  obtain ⟨c_v, hcv_pos, hcv_lb⟩ :=
    exists_pos_extendedGaussianRawVariance_lower_bound_on_Icc q M_t q_pos hMt_nn
  have hsep := extendedGaussianMean_lower_separation_on_Icc q M_t c_v q_pos hcv_pos hcv_lb
  have ht_in : t ∈ Set.Ioo A B := ⟨by dsimp [A]; linarith, by dsimp [B]; linarith⟩
  have hμ_in : μ ∈ Set.Icc (-M_t) M_t := abs_le.mp (hMt t (Ioo_subset_Icc_self ht_in))
  have hcont_ext : ContinuousAt (extendedGaussianTilt q) t := by
    rw [Metric.continuousAt_iff]
    intro eps heps
    refine ⟨min (min (t - A) (B - t)) (c_v * eps),
      lt_min (lt_min (by linarith [ht_in.1]) (by linarith [ht_in.2])) (by positivity),
      fun t' ht'_dist ↦ ?_⟩
    rw [Real.dist_eq] at ht'_dist ⊢
    have ht'_in : t' ∈ Set.Icc A B := by
      have h1 := lt_of_lt_of_le ht'_dist ((min_le_left _ _).trans (min_le_left _ _))
      have h2 := lt_of_lt_of_le ht'_dist ((min_le_left _ _).trans (min_le_right _ _))
      exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩
    have hμ'_in : extendedGaussianTilt q t' ∈ Set.Icc (-M_t) M_t := abs_le.mp (hMt t' ht'_in)
    have hlo := hsep (extendedGaussianTilt q t') hμ'_in μ hμ_in
    rw [extendedGaussianMean_extendedGaussianTilt q_pos (lt_of_lt_of_le hA ht'_in.1),
      extendedGaussianMean_extendedGaussianTilt q_pos ht] at hlo
    have hlt_cv : |t' - t| < c_v * eps := lt_of_lt_of_le ht'_dist (min_le_right _ _)
    exact (mul_lt_mul_iff_right₀ hcv_pos).mp (lt_of_le_of_lt hlo hlt_cv)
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
      rw [abs_sub_comm ((μ' - μ) * V) (t' - t), abs_mul, abs_of_pos hV_pos, mul_comm] at h
      exact h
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

private theorem continuousOn_sge1Tilt_v15 : ContinuousOn sge1Tilt (Set.Ioi (1 : ℝ)) :=
  fun _ hu ↦ (hasDerivAt_sge1Tilt_v15 hu).continuousAt.continuousWithinAt

private theorem hasDerivAt_phiInfAux_and_second_v15 {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let g1 : ℝ → ℝ := fun x ↦ (-x - Real.log (1 - x)) / x ^ 2
    let g2 : ℝ → ℝ := fun x ↦ (x ^ 2 / (1 - x) + 2 * x + 2 * Real.log (1 - x)) / x ^ 3
    HasDerivAt phiInfAux (g1 p) p ∧
      1 / 2 < g1 p ∧
      g1 p < 1 / (2 * (1 - p)) ∧
      HasDerivAt g1 (g2 p) p ∧
      0 < g2 p := by
  intro g1 g2
  have hp0 : p ≠ 0 := hp.1.ne'
  have h1p : 1 - p ≠ 0 := by linarith [hp.2]
  have hd_1mp : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) p :=
    ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).congr_deriv (by ring)
  have hd_g : HasDerivAt phiInfAux (g1 p) p := by
    unfold phiInfAux
    exact ((hd_1mp.mul (hd_1mp.log h1p)).div (hasDerivAt_id p) hp0).congr_deriv
      (by dsimp [g1]; field_simp [hp0, h1p]; ring)
  -- `g1 p > 1 / 2`: `k₁(x) := -x - log(1 - x) - x²/2` has `k₁(0) = 0` and `k₁'(x) = x²/(1 - x) > 0`
  have hg1_lo : 1 / 2 < g1 p := by
    let k₁ : ℝ → ℝ := fun x ↦ -x - Real.log (1 - x) - x ^ 2 / 2
    have hdk1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt k₁ (x ^ 2 / (1 - x)) x := by
      intro x hx
      have h1x : 1 - x ≠ 0 := by linarith [hx.2]
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      exact (((hasDerivAt_id x).neg.sub (hd1.log h1x)).sub hd_sq).congr_deriv
        (by field_simp [h1x]; ring)
    have hcont1 : ContinuousOn k₁ (Set.Icc 0 p) := fun x hx ↦ by
      have h1x : 1 - x ≠ 0 := by linarith [hx.2, hp.2]
      exact (((continuousAt_id.neg).sub ((continuousAt_const.sub continuousAt_id).log h1x)).sub
        ((continuousAt_id.pow 2).div_const 2)).continuousWithinAt
    have hpos1 : 0 < k₁ p := by
      have hk0 : k₁ 0 = 0 := by simp [k₁]
      rw [← hk0]
      exact strictMonoOn_of_deriv_pos (convex_Icc 0 p) hcont1 (fun x hx ↦ by
        rw [interior_Icc] at hx
        have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 hp.2⟩
        rw [(hdk1 x hx01).deriv]
        exact div_pos (sq_pos_of_pos hx01.1) (sub_pos.mpr hx01.2))
        ⟨le_rfl, hp.1.le⟩ ⟨hp.1.le, le_rfl⟩ hp.1
    dsimp [g1]; rw [lt_div_iff₀ (sq_pos_of_pos hp.1)]; dsimp [k₁] at hpos1; linarith
  -- `g1 p < 1 / (2 * (1 - p))`: `k₂(x) := x²/(2(1-x)) + x + log(1-x)` has `k₂(0)=0`, `k₂'>0`
  have hg1_hi : g1 p < 1 / (2 * (1 - p)) := by
    let k₂ : ℝ → ℝ := fun x ↦ x ^ 2 / (2 * (1 - x)) + x + Real.log (1 - x)
    have hdk2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt k₂ (x ^ 2 / (2 * (1 - x) ^ 2)) x := by
      intro x hx
      have h1x : 1 - x ≠ 0 := by linarith [hx.2]
      have h2x : 2 * (1 - x) ≠ 0 := by linarith [hx.2]
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t)) (-2) x :=
        (hd1.const_mul 2).congr_deriv (by ring)
      have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      exact (((hd_sq.div hd2 h2x).add
        (hasDerivAt_id x)).add (hd1.log h1x)).congr_deriv (by field_simp [h1x]; ring)
    have hcont2 : ContinuousOn k₂ (Set.Icc 0 p) := fun x hx ↦ by
      have h1x : 1 - x ≠ 0 := by linarith [hx.2, hp.2]
      have h2x : 2 * (1 - x) ≠ 0 := by linarith [hx.2, hp.2]
      exact (((continuousAt_id.pow 2).div
        (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) h2x).add
        continuousAt_id |>.add ((continuousAt_const.sub continuousAt_id).log h1x)).continuousWithinAt
    have hpos2 : 0 < k₂ p := by
      have hk0 : k₂ 0 = 0 := by simp [k₂]
      rw [← hk0]
      exact strictMonoOn_of_deriv_pos (convex_Icc 0 p) hcont2 (fun x hx ↦ by
        rw [interior_Icc] at hx
        have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 hp.2⟩
        rw [(hdk2 x hx01).deriv]
        exact div_pos (sq_pos_of_pos hx01.1) (mul_pos two_pos (sq_pos_of_pos (sub_pos.mpr hx01.2))))
        ⟨le_rfl, hp.1.le⟩ ⟨hp.1.le, le_rfl⟩ hp.1
    dsimp [g1]; rw [div_lt_iff₀ (sq_pos_of_pos hp.1)]
    dsimp [k₂] at hpos2
    calc -p - Real.log (1 - p) < p ^ 2 / (2 * (1 - p)) := by linarith
      _ = 1 / (2 * (1 - p)) * p ^ 2 := by ring
  -- `HasDerivAt g1 (g2 p) p` and `0 < g2 p`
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
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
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
  exact ⟨hd_g, hg1_lo, hg1_hi, hd_g1, hg2_pos⟩

private theorem hasDerivAt_capThresholdTheta_and_second_v15 {d : ℝ}
    (hd : d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0) :
    let g1 : ℝ → ℝ := fun x ↦ (-x - Real.log (1 - x)) / x ^ 2
    let g2 : ℝ → ℝ := fun x ↦ (x ^ 2 / (1 - x) + 2 * x + 2 * Real.log (1 - x)) / x ^ 3
    let θ : ℝ := capThresholdTheta d
    let θ1_fn : ℝ → ℝ := fun x ↦ (Real.log 2 / 2) / g1 (capThresholdTheta x)
    let θ' : ℝ := θ1_fn d
    let θ'' : ℝ := -(Real.log 2 / 2) * g2 θ * θ' / (g1 θ) ^ 2
    θ ∈ Set.Ioo (0 : ℝ) (2 / 99) ∧
      HasDerivAt capThresholdTheta θ' d ∧
      Real.log 2 * (1 - θ) < θ' ∧
      1 / 2 < θ' ∧
      θ' < Real.log 2 ∧
      HasDerivAt θ1_fn θ'' d ∧
      θ'' < 0 := by
  intro g1 g2 θ θ1_fn θ' θ''
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨⟨hth_lo, _⟩, -, -⟩ := capThresholdTheta_pos_spec ⟨hd.1, hd.2.le⟩
  have hθ_pos : 0 < θ := lt_trans (mul_pos (half_pos hq_pos) hd.1) hth_lo
  have hθ_299 : θ < 2 / 99 :=
    (p1Inf_and_capThresholdTheta_lt_two_div_99_v15.2 d ⟨hd.1.le, hd.2.le⟩).2
  have hθ_ioo1 : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hθ_pos, by linarith⟩
  obtain ⟨hd_g, hg1_lo, hg1_hi, hd_g1, hg2_pos⟩ := hasDerivAt_phiInfAux_and_second_v15 hθ_ioo1
  have hg1_pos : 0 < g1 θ := lt_trans (by norm_num) hg1_lo
  have hd_θ : HasDerivAt capThresholdTheta θ' d := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    set ε₁ : ℝ := min (g1 θ / 2) (c * (g1 θ) ^ 2 / Real.log 2)
    have hε₁_pos : 0 < ε₁ := lt_min (half_pos hg1_pos) (by positivity)
    have hg_little := (hasDerivAt_iff_isLittleO.mp hd_g).bound hε₁_pos
    have hcont_th : ContinuousAt capThresholdTheta d :=
      (continuousOn_capThresholdTheta d ⟨hd.1.le, hd.2.le⟩).continuousAt (Icc_mem_nhds hd.1 hd.2)
    have hnear : ∀ᶠ d' : ℝ in nhds d,
        d' ∈ Set.Ioo (0 : ℝ) criticalPhaseX0 ∧
        ‖phiInfAux (capThresholdTheta d') - phiInfAux θ - (capThresholdTheta d' - θ) • g1 θ‖ ≤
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
    have hrev : g1 θ * |θ_d' - θ| - |(Real.log 2 / 2) * (d' - d)| ≤
        |(Real.log 2 / 2) * (d' - d) - (θ_d' - θ) * g1 θ| := by
      have h := abs_sub_abs_le_abs_sub ((θ_d' - θ) * g1 θ) ((Real.log 2 / 2) * (d' - d))
      rwa [abs_sub_comm, abs_mul, abs_of_pos hg1_pos, mul_comm] at h
    have hlip_raw : (g1 θ / 2) * |θ_d' - θ| ≤ (Real.log 2 / 2) * |d' - d| := by
      have habs_rhs : |(Real.log 2 / 2) * (d' - d)| = (Real.log 2 / 2) * |d' - d| := by
        rw [abs_mul, abs_of_pos (half_pos hq_pos)]
      have hm_e : ε₁ * |θ_d' - θ| ≤ (g1 θ / 2) * |θ_d' - θ| :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      linarith
    have hlip : |θ_d' - θ| ≤ (Real.log 2 / g1 θ) * |d' - d| := by
      rw [← le_div_iff₀' (half_pos hg1_pos)] at hlip_raw
      exact hlip_raw.trans_eq (by field_simp [hg1_pos.ne'])
    have halg : θ_d' - θ - (d' - d) * θ' =
        -((Real.log 2 / 2 * (d' - d) - (θ_d' - θ) * g1 θ) / g1 θ) := by
      have hg1_ne : g1 (capThresholdTheta d) ≠ 0 := hg1_pos.ne'
      dsimp [θ', θ1_fn, θ]; field_simp [hg1_ne]; ring
    rw [halg, abs_neg, abs_div, abs_of_pos hg1_pos, div_le_iff₀ hg1_pos]
    calc |Real.log 2 / 2 * (d' - d) - (θ_d' - θ) * g1 θ|
        ≤ ε₁ * |θ_d' - θ| := herr
      _ ≤ ε₁ * ((Real.log 2 / g1 θ) * |d' - d|) := mul_le_mul_of_nonneg_left hlip hε₁_pos.le
      _ ≤ (c * (g1 θ) ^ 2 / Real.log 2) * ((Real.log 2 / g1 θ) * |d' - d|) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = c * |d' - d| * g1 θ := by field_simp [hq_pos.ne', hg1_pos.ne']
  have h1mθ_pos : 0 < 1 - θ := by linarith
  have hlo_q : Real.log 2 * (1 - θ) < θ' := by
    dsimp [θ', θ1_fn, θ]; rw [lt_div_iff₀ hg1_pos]
    have hm := mul_lt_mul_of_pos_left hg1_hi (mul_pos hq_pos h1mθ_pos)
    rwa [show Real.log 2 * (1 - θ) * (1 / (2 * (1 - θ))) = Real.log 2 / 2 by
      field_simp [h1mθ_pos.ne']] at hm
  have hlo_half : 1 / 2 < θ' := by
    have hq_gt : (2 / 3 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    nlinarith only [hθ_299, hq_gt, hlo_q]
  have hhi_q : θ' < Real.log 2 := by
    dsimp [θ', θ1_fn, θ]; rw [div_lt_iff₀ hg1_pos]
    linarith [mul_lt_mul_of_pos_left hg1_lo hq_pos]
  have hd_g1_comp : HasDerivAt (fun x : ℝ ↦ g1 (capThresholdTheta x)) (g2 θ * θ') d := by
    have hc0 : HasDerivAt (g1 ∘ capThresholdTheta) _ d := HasDerivAt.comp d hd_g1 hd_θ
    exact show HasDerivAt (fun x : ℝ ↦ g1 (capThresholdTheta x)) _ d from hc0
  have hd_θ1 : HasDerivAt θ1_fn θ'' d := by
    have hg1_ne : g1 (capThresholdTheta d) ≠ 0 := hg1_pos.ne'
    have h0 := (hasDerivAt_const d (Real.log 2 / 2)).div hd_g1_comp hg1_ne
    exact h0.congr_deriv (by dsimp [θ'', θ', θ]; field_simp [hg1_ne]; ring)
  have hθ''_neg : θ'' < 0 := by
    dsimp [θ'']
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (half_pos hq_pos)) hg2_pos)
        (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hlo_half))
      (sq_pos_of_pos hg1_pos)
  exact ⟨⟨hθ_pos, hθ_299⟩, hd_θ, hlo_q, hlo_half, hhi_q, hd_θ1, hθ''_neg⟩

private theorem hasDerivAt_dualValue_Sge1_v15 {T : ℝ} (hT : 1 < T) :
    HasDerivAt (dualValue Sge1) (-sge1Tilt T) T := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hcont : ContinuousAt sge1Tilt T := (continuousOn_sge1Tilt_v15 T hT).continuousAt (Ioi_mem_nhds hT)
  have hnear : ∀ᶠ T' : ℝ in nhds T, 1 < T' ∧ |sge1Tilt T' - sge1Tilt T| ≤ c :=
    (eventually_gt_nhds hT).and (hcont.tendsto.eventually (Metric.closedBall_mem_nhds _ hc))
  filter_upwards [hnear] with T' ⟨hT'_gt, hlt_c⟩
  simp only [smul_eq_mul, Real.norm_eq_abs]
  rw [dualValue_Sge1_eq_at_sge1Tilt hT'_gt, dualValue_Sge1_eq_at_sge1Tilt hT]
  have h1 := log_partitionFn_Sge1_sub_ge_at_tilt_v15 hT'_gt (sge1Tilt T)
  have h2 := log_partitionFn_Sge1_sub_ge_at_tilt_v15 hT (sge1Tilt T')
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

private theorem hasDerivAt_partitionFn_Sge1_v15 (l : ℝ) :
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

private theorem partitionFn_Sge1_recurrence_v15 (l : ℝ) :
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

private theorem sge1Tilt_reduced_eq_sub_log_two_v15 {T : ℝ} (hT : 2 < T) :
    let p₁ : ℝ := gibbsProb Sge1 (sge1Tilt T) 1
    p₁ ∈ Set.Ioo (0 : ℝ) 1 ∧
      sge1Tilt ((T - 1) / (1 - p₁)) = sge1Tilt T - Real.log 2 ∧
      Real.log ((1 - p₁) / p₁) = Real.log (partitionFn Sge1 (sge1Tilt T - Real.log 2)) := by
  intro p₁
  set lam : ℝ := sge1Tilt T
  have hZ_pos : 0 < partitionFn Sge1 lam := by
    rw [partitionFn_Sge1_eq_shift_extendedGaussian]
    exact mul_pos (Real.exp_pos _) (extendedGaussianPartition_pos q_pos)
  have hZ_shift_pos : 0 < partitionFn Sge1 (lam - Real.log 2) := by
    rw [partitionFn_Sge1_eq_shift_extendedGaussian]
    exact mul_pos (Real.exp_pos _) (extendedGaussianPartition_pos q_pos)
  have hrec := partitionFn_Sge1_recurrence_v15 lam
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
  refine ⟨hp₁_mem, ?_, hlog_ratio⟩
  have h1mp₁_pos : 0 < 1 - p₁ := sub_pos.mpr hp₁_mem.2
  have hd_lhs := hasDerivAt_partitionFn_Sge1_v15 lam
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
        HasDerivAt.comp lam (hasDerivAt_partitionFn_Sge1_v15 (lam - Real.log 2)) hsh).congr_deriv
        (mul_one _)
    exact (hd1.mul (((hasDerivAt_const lam (1 : ℝ)).add hcomp).congr_deriv (zero_add _))).congr_deriv
      (by simp only [Pi.add_apply])
  rw [← funext partitionFn_Sge1_recurrence_v15] at hd_rhs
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
  unfold sge1Tilt; rw [← htilt_eq]; dsimp [lam]; unfold sge1Tilt; ring

private abbrev F_star_v15 (d : ℝ) : ℝ :=
  if d ≤ criticalPhaseX0 then
    cappedDualValue Sge1 (capThresholdTheta d) (phaseTarget d)
  else
    dualValue Sge1 (phaseTarget d)

private abbrev Psi_v15 (d : ℝ) : ℝ :=
  (dualValue Sge1 (phaseTarget d) - F_star_v15 d) / (4 * Real.log 2)

private abbrev g1_v15 (x : ℝ) : ℝ := (-x - Real.log (1 - x)) / x ^ 2

private abbrev θ1_fn_v15 (x : ℝ) : ℝ := (Real.log 2 / 2) / g1_v15 (capThresholdTheta x)

private abbrev u_fn_v15 (x : ℝ) : ℝ := (phaseTarget x - 1) / (1 - capThresholdTheta x)

private abbrev Psi1_v15 (x : ℝ) : ℝ :=
  ((sge1Tilt (phaseTarget x) - (sge1Tilt (u_fn_v15 x) + Real.log 2)) -
      θ1_fn_v15 x * (Real.log ((1 - capThresholdTheta x) / capThresholdTheta x) -
        Real.log (partitionFn Sge1 (sge1Tilt (u_fn_v15 x))))) /
    (4 * Real.log 2)

private theorem boundaryPenaltyPsi_deriv1_and_deriv2_v15 :
    (∀ d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0, HasDerivAt Psi_v15 (Psi1_v15 d) d) ∧
    (∀ d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0,
      DifferentiableAt ℝ (deriv Psi_v15) d ∧ 8 < deriv (deriv Psi_v15) d) := by
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨⟨_, hx0_hi⟩, _, _, _⟩ := criticalPhaseX0_bounds_and_sign
  obtain ⟨h2lo, _⟩ := two_div_log_two_bounds_d8_v15
  let F_star : ℝ → ℝ := fun d ↦
    if d ≤ criticalPhaseX0 then
      cappedDualValue Sge1 (capThresholdTheta d) (phaseTarget d)
    else
      dualValue Sge1 (phaseTarget d)
  let Psi : ℝ → ℝ := fun d ↦ (dualValue Sge1 (phaseTarget d) - F_star d) / (4 * Real.log 2)
  let g1 : ℝ → ℝ := fun x ↦ (-x - Real.log (1 - x)) / x ^ 2
  let θ1_fn : ℝ → ℝ := fun x ↦ (Real.log 2 / 2) / g1 (capThresholdTheta x)
  let u_fn : ℝ → ℝ := fun x ↦ (phaseTarget x - 1) / (1 - capThresholdTheta x)
  let Psi1 : ℝ → ℝ := fun x ↦
    ((sge1Tilt (phaseTarget x) - (sge1Tilt (u_fn x) + Real.log 2)) -
        θ1_fn x * (Real.log ((1 - capThresholdTheta x) / capThresholdTheta x) -
          Real.log (partitionFn Sge1 (sge1Tilt (u_fn x))))) /
      (4 * Real.log 2)
  have hPsi_deriv1_on : ∀ d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0, HasDerivAt Psi (Psi1 d) d := by
    intro d hd_int
    obtain ⟨hθ_ioo, hd_θ, _, _, _, _, _⟩ := hasDerivAt_capThresholdTheta_and_second_v15 hd_int
    set θ : ℝ := capThresholdTheta d
    set T : ℝ := phaseTarget d
    set θ' : ℝ := θ1_fn d
    have hT_gt3 : 3 < T := by unfold T phaseTarget; linarith [hd_int.2, hx0_hi, h2lo]
    have h1mθ_pos : 0 < 1 - θ := by linarith [hθ_ioo.2]
    set u : ℝ := u_fn d
    have hu_gt2 : 2 < u := by dsimp [u, u_fn]; rw [lt_div_iff₀ h1mθ_pos]; linarith [hθ_ioo.1]
    have hd_T : HasDerivAt phaseTarget (-1) d := by
      unfold phaseTarget; exact ((hasDerivAt_const d _).sub (hasDerivAt_id d)).congr_deriv (by ring)
    have hd_F1 : HasDerivAt (fun x : ℝ ↦ dualValue Sge1 (phaseTarget x)) (sge1Tilt T) d :=
      (HasDerivAt.comp d (hasDerivAt_dualValue_Sge1_v15 (by linarith : 1 < T)) hd_T).congr_deriv (by ring)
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
    have hd_u : HasDerivAt u_fn ((-1 * (1 - θ) - (T - 1) * (-θ')) / (1 - θ) ^ 2) d :=
      hd_Tm1.div hd_1mθ h1mθ_pos.ne'
    have hd_dual_u : HasDerivAt (fun x : ℝ ↦ dualValue Sge1 (u_fn x))
        ((-sge1Tilt u) * ((-1 * (1 - θ) - (T - 1) * (-θ')) / (1 - θ) ^ 2)) d :=
      show HasDerivAt ((dualValue Sge1) ∘ u_fn) _ d from
        HasDerivAt.comp d (hasDerivAt_dualValue_Sge1_v15 (by linarith only [hu_gt2] : 1 < u)) hd_u
    have hd_prod := hd_1mθ.mul hd_dual_u
    have hd_lin : HasDerivAt (fun x : ℝ ↦ Real.log 2 * (phaseTarget x - 1 / 2)) (-Real.log 2) d :=
      ((hd_T.sub (hasDerivAt_const d (1 / 2))).const_mul (Real.log 2)).congr_deriv (by ring)
    let F_smooth : ℝ → ℝ := fun x ↦
      binEntropy (capThresholdTheta x) - Real.log 2 * (phaseTarget x - 1 / 2) +
        (1 - capThresholdTheta x) * dualValue Sge1 (u_fn x)
    have hd_Fsmooth : HasDerivAt F_smooth
        ((sge1Tilt u + Real.log 2) +
          θ' * (Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 (sge1Tilt u)))) d := by
      refine ((hd_bin_comp.sub hd_lin).add hd_prod).congr_deriv ?_
      rw [dualValue_Sge1_eq_at_sge1Tilt (by linarith only [hu_gt2] : 1 < u)]
      change (θ' * Real.log ((1 - θ) / θ) - (-Real.log 2)) +
          ((-θ') * (Real.log (partitionFn Sge1 (sge1Tilt u)) - sge1Tilt u * u) +
            (1 - θ) * ((-sge1Tilt u) * ((-1 * (1 - θ) - (T - 1) * (-θ')) / (1 - θ) ^ 2))) = _
      have hTu : T - 1 = u * (1 - θ) := by
        dsimp [u, u_fn, T, θ]; exact (div_mul_cancel₀ _ h1mθ_pos.ne').symm
      rw [hTu]; field_simp [h1mθ_pos.ne']; ring
    have heq_nhds : Psi =ᶠ[nhds d]
        fun x ↦ (dualValue Sge1 (phaseTarget x) - F_smooth x) / (4 * Real.log 2) := by
      filter_upwards [Ioo_mem_nhds hd_int.1 hd_int.2] with x hx
      suffices hFs : cappedDualValue Sge1 (capThresholdTheta x) (phaseTarget x) = F_smooth x by
        dsimp only [Psi, F_star]; rw [if_pos hx.2.le, hFs]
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
          rintro _ ⟨l, rfl⟩; exact log_partitionFn_Sge1_sub_ge_at_tilt_v15 hx_u1 l⟩
      dsimp only [F_smooth, u_fn]; unfold cappedDualValue; rw [hdiff_eq, harg, hsh]
      generalize dualValue Sge1 ((phaseTarget x - 1) / (1 - capThresholdTheta x)) = DV
      generalize binEntropy (capThresholdTheta x) = BE
      generalize capThresholdTheta x = th at hx_1m_pos ⊢
      generalize phaseTarget x = Tx
      have hth_ne : 1 - th ≠ 0 := hx_1m_pos.ne'
      field_simp [hth_ne]; ring
    exact (((hd_F1.sub hd_Fsmooth).div_const (4 * Real.log 2)).congr_of_eventuallyEq
      heq_nhds).congr_deriv (by dsimp [Psi1, T, u, θ', θ]; ring)
  -- Second derivative `deriv (deriv Psi) d > 8` on `(0, x₀)`
  have hPsi_deriv2_on : ∀ d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0,
      DifferentiableAt ℝ (deriv Psi) d ∧ 8 < deriv (deriv Psi) d := by
    intro d hd_int
    obtain ⟨hθ_ioo, hd_θ, hθ'_lo_q, hθ'_lo_half, _, hd_θ1, hθ''_neg⟩ :=
      hasDerivAt_capThresholdTheta_and_second_v15 hd_int
    set θ : ℝ := capThresholdTheta d
    set T : ℝ := phaseTarget d
    set θ' : ℝ := θ1_fn d
    set θ'' : ℝ := -(Real.log 2 / 2) *
      ((θ ^ 2 / (1 - θ) + 2 * θ + 2 * Real.log (1 - θ)) / θ ^ 3) * θ' / (g1 θ) ^ 2
    have hT_gt3 : 3 < T := by unfold T phaseTarget; linarith [hd_int.2, hx0_hi, h2lo]
    have h1mθ_pos : 0 < 1 - θ := by linarith [hθ_ioo.2]
    set u : ℝ := u_fn d
    have hu_gt2 : 2 < u := by dsimp [u, u_fn]; rw [lt_div_iff₀ h1mθ_pos]; linarith [hθ_ioo.1]
    set lam : ℝ := sge1Tilt T
    set μ : ℝ := sge1Tilt u
    set V_lam : ℝ := extendedGaussianRawVariance q (lam - 2 * q)
    set V_μ : ℝ := extendedGaussianRawVariance q (μ - 2 * q)
    have hVlam_gt : 5 / 4 < V_lam := sge1RawVariance_gt_five_quarters_v15 d ⟨hd_int.1.le, hd_int.2.le⟩
    have hVlam_pos : 0 < V_lam := lt_trans (by norm_num) hVlam_gt
    have hVμ_pos : 0 < V_μ := extendedGaussianRawVariance_pos q (μ - 2 * q) q_pos
    have hd_T : HasDerivAt phaseTarget (-1) d := by
      unfold phaseTarget; exact ((hasDerivAt_const d _).sub (hasDerivAt_id d)).congr_deriv (by ring)
    have hd_lam : HasDerivAt (fun x : ℝ ↦ sge1Tilt (phaseTarget x)) (-1 / V_lam) d :=
      (show HasDerivAt (sge1Tilt ∘ phaseTarget) _ d from
        HasDerivAt.comp d (hasDerivAt_sge1Tilt_v15 (by linarith : 1 < T)) hd_T).congr_deriv
        (by dsimp [V_lam, lam, T]; ring)
    have hd_1mθ : HasDerivAt (fun x : ℝ ↦ 1 - capThresholdTheta x) (-θ') d :=
      ((hasDerivAt_const d 1).sub hd_θ).congr_deriv (by ring)
    have hd_Tm1 : HasDerivAt (fun x : ℝ ↦ phaseTarget x - 1) (-1) d :=
      (hd_T.sub (hasDerivAt_const d 1)).congr_deriv (by ring)
    set u' : ℝ := (θ' * u - 1) / (1 - θ)
    have hd_u : HasDerivAt u_fn u' d := by
      refine (hd_Tm1.div hd_1mθ h1mθ_pos.ne').congr_deriv ?_
      have h1m_ne : 1 - capThresholdTheta d ≠ 0 := h1mθ_pos.ne'
      dsimp [u', u, u_fn, T, θ]; field_simp [h1m_ne]; ring
    have hd_μ : HasDerivAt (fun x : ℝ ↦ sge1Tilt (u_fn x)) (u' / V_μ) d :=
      (show HasDerivAt (sge1Tilt ∘ u_fn) _ d from
        HasDerivAt.comp d (hasDerivAt_sge1Tilt_v15 (by linarith only [hu_gt2] : 1 < u)) hd_u).congr_deriv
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
      exact ((hasDerivAt_partitionFn_Sge1_v15 μ).log hZ_pos.ne').congr_deriv
        (by rw [hmean_μ]; field_simp [hZ_pos.ne'])
    have hd_logZ_comp :
        HasDerivAt (fun x : ℝ ↦ Real.log (partitionFn Sge1 (sge1Tilt (u_fn x))))
          (u * (u' / V_μ)) d :=
      show HasDerivAt ((fun l : ℝ ↦ Real.log (partitionFn Sge1 l)) ∘ (fun x ↦ sge1Tilt (u_fn x))) _ d from
        HasDerivAt.comp d hd_logZ_at hd_μ
    set G_gap : ℝ := Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ)
    set val2 : ℝ :=
      (θ' ^ 2 / (θ * (1 - θ)) - 1 / V_lam + (1 - θ) * u' ^ 2 / V_μ - θ'' * G_gap) /
        (4 * Real.log 2)
    have hd_Psi1 : HasDerivAt Psi1 val2 d := by
      have hd_gap := hd_log_odds.sub hd_logZ_comp
      have hd_mul := hd_θ1.mul hd_gap
      have hd_top := (hd_lam.sub (hd_μ.add (hasDerivAt_const d (Real.log 2)))).sub hd_mul
      refine (hd_top.div_const (4 * Real.log 2)).congr_deriv ?_
      have hu_rel : θ' * u - 1 = (1 - θ) * u' := by
        dsimp [u']; rw [mul_div_cancel₀ _ h1mθ_pos.ne']
      dsimp [val2, G_gap, θ'', θ', μ, u, θ]
      change ((-1 / V_lam - (u' / V_μ + 0)) -
          (θ'' * G_gap + θ1_fn d * (-θ1_fn d / (capThresholdTheta d * (1 - capThresholdTheta d)) -
            u_fn d * (u' / V_μ)))) / (4 * Real.log 2) = _
      have h2 : (-1 / V_lam - (u' / V_μ + 0)) -
          (θ'' * G_gap + θ1_fn d * (-θ1_fn d / (capThresholdTheta d * (1 - capThresholdTheta d)) -
            u_fn d * (u' / V_μ))) =
          (θ1_fn d) ^ 2 / (capThresholdTheta d * (1 - capThresholdTheta d)) - 1 / V_lam +
            (θ1_fn d * u_fn d - 1) * u' / V_μ - θ'' * G_gap := by ring
      rw [h2]
      dsimp [θ', u, θ] at hu_rel
      rw [hu_rel]
      ring
    have heq_deriv : deriv Psi =ᶠ[nhds d] Psi1 := by
      filter_upwards [Ioo_mem_nhds hd_int.1 hd_int.2] with x hx
      exact (hPsi_deriv1_on x hx).deriv
    have hd_derivPsi : HasDerivAt (deriv Psi) val2 d := hd_Psi1.congr_of_eventuallyEq heq_deriv
    refine ⟨hd_derivPsi.differentiableAt, ?_⟩
    rw [hd_derivPsi.deriv]
    -- Show `0 < G_gap` and lower bound `val2 > 8`:
    set p₁ : ℝ := gibbsProb Sge1 lam 1
    have hθ_lt_p1 : θ < p₁ := capThresholdTheta_lt_p1Inf_of_lt_x0 ⟨hd_int.1.le, hd_int.2⟩
    obtain ⟨hp1_ioo, hu_star_tilt, hlog_p1⟩ :=
      sge1Tilt_reduced_eq_sub_log_two_v15 (by linarith only [hT_gt3] : 2 < T)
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
      Real.log_le_log hZ_μ_pos (gaussWeight_and_partitionFn_Sge1_mono_v15 hμ_le_lamq).2
    have hlog_odds_gt : Real.log ((1 - p₁) / p₁) < Real.log ((1 - θ) / θ) := by
      refine Real.log_lt_log (div_pos (sub_pos.mpr hp1_ioo.2) hp1_ioo.1) ?_
      rw [div_lt_div_iff₀ hp1_ioo.1 hθ_ioo.1]; nlinarith only [hθ_lt_p1, hp1_ioo.1, hθ_ioo.1]
    change Real.log ((1 - p₁) / p₁) = Real.log (partitionFn Sge1 (lam - Real.log 2)) at hlog_p1
    have hG_pos : 0 < G_gap := by dsimp [G_gap]; linarith only [hlogZ_le, hlog_odds_gt, hlog_p1]
    have hterm_quad_nn : 0 ≤ (1 - θ) * u' ^ 2 / V_μ :=
      div_nonneg (mul_nonneg h1mθ_pos.le (sq_nonneg u')) hVμ_pos.le
    have hterm_g2_pos : 0 < -θ'' * G_gap := mul_pos (neg_pos.mpr hθ''_neg) hG_pos
    have hinv_Vlam : 1 / V_lam < 4 / 5 := by
      rw [div_lt_iff₀ hVlam_pos]; linarith only [hVlam_gt]
    have h97_lt : (97 / 2 : ℝ) < (1 - θ) / θ := by
      rw [lt_div_iff₀ hθ_ioo.1]; linarith only [hθ_ioo.2]
    have hθ'_sq : (Real.log 2 * (1 - θ)) ^ 2 < θ' ^ 2 :=
      pow_lt_pow_left₀ hθ'_lo_q (mul_nonneg hq_pos.le h1mθ_pos.le) (by norm_num)
    have hfirst_gt : (97 / 2 : ℝ) * (Real.log 2) ^ 2 < θ' ^ 2 / (θ * (1 - θ)) := by
      have hden_pos : 0 < θ * (1 - θ) := mul_pos hθ_ioo.1 h1mθ_pos
      calc (97 / 2 : ℝ) * (Real.log 2) ^ 2
          < ((1 - θ) / θ) * (Real.log 2) ^ 2 :=
            mul_lt_mul_of_pos_right h97_lt (sq_pos_of_pos hq_pos)
        _ = (Real.log 2 * (1 - θ)) ^ 2 / (θ * (1 - θ)) := by
            field_simp [hθ_ioo.1.ne', h1mθ_pos.ne']
        _ < θ' ^ 2 / (θ * (1 - θ)) := div_lt_div_of_pos_right hθ'_sq hden_pos
    have hq_quad : 32 * Real.log 2 < (97 / 2 : ℝ) * (Real.log 2) ^ 2 - 4 / 5 := by
      have hqlo := Real.log_two_gt_d9
      have hsq_lt : (0.6931471803 - 32 / 97 : ℝ) ^ 2 < (Real.log 2 - 32 / 97) ^ 2 :=
        pow_lt_pow_left₀ (by linarith only [hqlo]) (by norm_num) (by norm_num)
      have hid : (97 / 2 : ℝ) * (Real.log 2) ^ 2 - 32 * Real.log 2 - 4 / 5 =
          (97 / 2 : ℝ) * (Real.log 2 - 32 / 97) ^ 2 - (32 ^ 2 / 194 + 4 / 5) := by ring
      have hnum_pos : (0 : ℝ) < (97 / 2 : ℝ) * (0.6931471803 - 32 / 97 : ℝ) ^ 2 -
          (32 ^ 2 / 194 + 4 / 5) := by norm_num
      linarith
    dsimp [val2]
    rw [lt_div_iff₀ (by positivity)]
    linarith only [hfirst_gt, hinv_Vlam, hterm_quad_nn, hterm_g2_pos, hq_quad]
  exact ⟨hPsi_deriv1_on, hPsi_deriv2_on⟩

private theorem boundaryPenaltyPsi_deriv_limits_v15 :
    Tendsto Psi1_v15 (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0)) (nhds 0) ∧
    Tendsto (deriv Psi_v15) (nhdsWithin 0 (Set.Ioi 0)) atBot := by
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨⟨hx0_lo, hx0_hi⟩, _, _, _⟩ := criticalPhaseX0_bounds_and_sign
  obtain ⟨h2lo, _⟩ := two_div_log_two_bounds_d8_v15
  obtain ⟨hPsi_deriv1_on, _⟩ := boundaryPenaltyPsi_deriv1_and_deriv2_v15
  let Psi := Psi_v15
  let g1 : ℝ → ℝ := fun x ↦ (-x - Real.log (1 - x)) / x ^ 2
  let θ1_fn : ℝ → ℝ := fun x ↦ (Real.log 2 / 2) / g1 (capThresholdTheta x)
  let u_fn : ℝ → ℝ := fun x ↦ (phaseTarget x - 1) / (1 - capThresholdTheta x)
  let Psi1 : ℝ → ℝ := fun x ↦
    ((sge1Tilt (phaseTarget x) - (sge1Tilt (u_fn x) + Real.log 2)) -
        θ1_fn x * (Real.log ((1 - capThresholdTheta x) / capThresholdTheta x) -
          Real.log (partitionFn Sge1 (sge1Tilt (u_fn x))))) /
      (4 * Real.log 2)
  -- Left limit `Psi1 x → 0` as `x → x₀⁻`:
  have hPsi1_tendsto_x0 :
      Tendsto Psi1 (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0)) (nhds 0) := by
    have hx0_pos : 0 < criticalPhaseX0 := lt_trans (by norm_num) hx0_lo
    set θ₀ : ℝ := capThresholdTheta criticalPhaseX0
    have hθ₀_eq : θ₀ = p1Inf criticalPhaseX0 := capThresholdTheta_x0_eq_p1Inf
    obtain ⟨hθ₀_299, _⟩ :=
      p1Inf_and_capThresholdTheta_lt_two_div_99_v15.2 criticalPhaseX0 ⟨hx0_pos.le, le_rfl⟩
    rw [← hθ₀_eq] at hθ₀_299
    have hθ₀_pos : 0 < θ₀ := by
      rw [hθ₀_eq, p1Inf_eq_p1AtTilt]; exact (p1AtTilt_mem_Ioo _).1
    have h1mθ₀_pos : 0 < 1 - θ₀ := by linarith
    set T_x0 : ℝ := phaseTarget criticalPhaseX0
    have hTx0_gt3 : 3 < T_x0 := by unfold T_x0 phaseTarget; linarith [hx0_hi, h2lo]
    set u₀ : ℝ := u_fn criticalPhaseX0
    have hu₀_gt2 : 2 < u₀ := by dsimp [u₀, u_fn]; rw [lt_div_iff₀ h1mθ₀_pos]; linarith [hθ₀_pos]
    obtain ⟨_, hu₀_tilt, hlog_θ₀⟩ :=
      sge1Tilt_reduced_eq_sub_log_two_v15 (by linarith only [hTx0_gt3] : 2 < T_x0)
    have hp1_x0_def : gibbsProb Sge1 (sge1Tilt T_x0) 1 = θ₀ := hθ₀_eq.symm
    change sge1Tilt ((T_x0 - 1) / (1 - gibbsProb Sge1 (sge1Tilt T_x0) 1)) =
      sge1Tilt T_x0 - Real.log 2 at hu₀_tilt
    change Real.log ((1 - gibbsProb Sge1 (sge1Tilt T_x0) 1) / gibbsProb Sge1 (sge1Tilt T_x0) 1) =
      Real.log (partitionFn Sge1 (sge1Tilt T_x0 - Real.log 2)) at hlog_θ₀
    rw [hp1_x0_def] at hu₀_tilt hlog_θ₀
    have hu₀_def : (T_x0 - 1) / (1 - θ₀) = u₀ := rfl
    rw [hu₀_def] at hu₀_tilt
    have ht_θ : Tendsto capThresholdTheta (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0))
        (nhds θ₀) := by
      have hc := continuousOn_capThresholdTheta criticalPhaseX0 ⟨hx0_pos.le, le_rfl⟩
      refine hc.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx0_pos), self_mem_nhdsWithin] with x hx_pos hx_lt
      exact ⟨hx_pos.le, hx_lt.le⟩
    have ht_T : Tendsto phaseTarget (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0))
        (nhds T_x0) := by
      have hc : Continuous phaseTarget := by unfold phaseTarget; exact continuous_const.sub continuous_id
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht_u : Tendsto u_fn (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0)) (nhds u₀) :=
      (ht_T.sub tendsto_const_nhds).div (tendsto_const_nhds.sub ht_θ) h1mθ₀_pos.ne'
    have hTx0_gt1 : (1 : ℝ) < T_x0 := by linarith only [hTx0_gt3]
    have hu₀_gt1 : (1 : ℝ) < u₀ := by linarith only [hu₀_gt2]
    have ht_lam : Tendsto (fun x ↦ sge1Tilt (phaseTarget x))
        (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0)) (nhds (sge1Tilt T_x0)) :=
      ((continuousOn_sge1Tilt_v15 T_x0 hTx0_gt1).continuousAt
        (Ioi_mem_nhds hTx0_gt1)).tendsto.comp ht_T
    have ht_μ : Tendsto (fun x ↦ sge1Tilt (u_fn x))
        (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0)) (nhds (sge1Tilt u₀)) :=
      ((continuousOn_sge1Tilt_v15 u₀ hu₀_gt1).continuousAt
        (Ioi_mem_nhds hu₀_gt1)).tendsto.comp ht_u
    obtain ⟨_, hg1_θ₀_lo, _, hd_g1_θ₀, _⟩ :=
      hasDerivAt_phiInfAux_and_second_v15 ⟨hθ₀_pos, by linarith only [hθ₀_299]⟩
    have ht_g1 : Tendsto (fun x ↦ g1 (capThresholdTheta x))
        (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0)) (nhds (g1 θ₀)) :=
      hd_g1_θ₀.continuousAt.tendsto.comp ht_θ
    have ht_θ1 : Tendsto θ1_fn (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0))
        (nhds (θ1_fn criticalPhaseX0)) :=
      tendsto_const_nhds.div ht_g1 (lt_trans (by norm_num) hg1_θ₀_lo).ne'
    have ht_log_odds : Tendsto (fun x ↦ Real.log ((1 - capThresholdTheta x) / capThresholdTheta x))
        (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0))
        (nhds (Real.log ((1 - θ₀) / θ₀))) :=
      (Real.continuousAt_log (div_pos h1mθ₀_pos hθ₀_pos).ne').tendsto.comp
        ((tendsto_const_nhds.sub ht_θ).div ht_θ hθ₀_pos.ne')
    have hZ_u₀_pos : 0 < partitionFn Sge1 (sge1Tilt u₀) := by
      rw [partitionFn_Sge1_eq_shift_extendedGaussian]
      exact mul_pos (Real.exp_pos _) (extendedGaussianPartition_pos q_pos)
    have ht_logZ : Tendsto (fun x ↦ Real.log (partitionFn Sge1 (sge1Tilt (u_fn x))))
        (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0))
        (nhds (Real.log (partitionFn Sge1 (sge1Tilt u₀)))) :=
      (Real.continuousAt_log hZ_u₀_pos.ne').tendsto.comp
        ((hasDerivAt_partitionFn_Sge1_v15 (sge1Tilt u₀)).continuousAt.tendsto.comp ht_μ)
    have hlim_val :
        (((sge1Tilt T_x0 - (sge1Tilt u₀ + Real.log 2)) -
            θ1_fn criticalPhaseX0 *
              (Real.log ((1 - θ₀) / θ₀) - Real.log (partitionFn Sge1 (sge1Tilt u₀)))) /
          (4 * Real.log 2)) = 0 := by
      rw [hu₀_tilt, hlog_θ₀]; ring
    rw [← hlim_val]
    exact (((ht_lam.sub (ht_μ.add tendsto_const_nhds)).sub
      (ht_θ1.mul (ht_log_odds.sub ht_logZ))).div_const (4 * Real.log 2))
  -- Right limit `deriv Psi d → -∞` (`atBot`) as `d → 0⁺`:
  have hPsi_deriv_zero_right : Tendsto (deriv Psi) (nhdsWithin 0 (Set.Ioi 0)) atBot := by
    have hx0_pos : 0 < criticalPhaseX0 := lt_trans (by norm_num) hx0_lo
    have hsge1_mono : ∀ {a b : ℝ}, 1 < a → a ≤ b → sge1Tilt a ≤ sge1Tilt b := by
      intro a b ha hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hlt_ext : extendedGaussianTilt q (a - 2) < extendedGaussianTilt q (b - 2) := by
          apply (strictMono_extendedGaussianMean q q_pos).lt_iff_lt.mp
          rw [extendedGaussianMean_extendedGaussianTilt q_pos (by linarith),
            extendedGaussianMean_extendedGaussianTilt q_pos (by linarith)]
          linarith
        unfold sge1Tilt; linarith
    set u_max : ℝ := (phaseTarget 0 - 1) / (97 / 99 : ℝ)
    have humax_gt2 : 2 < u_max := by
      dsimp [u_max]; unfold phaseTarget; rw [lt_div_iff₀ (by norm_num)]; linarith [h2lo]
    set C₁ : ℝ := sge1Tilt (phaseTarget 0) - (sge1Tilt 2 + Real.log 2)
    set C₂ : ℝ := Real.log (partitionFn Sge1 (sge1Tilt u_max))
    set c₀ : ℝ := (97 / 99 : ℝ) / Real.log 2
    have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
    have hlog_atBot : Tendsto Real.log (nhdsWithin 0 (Set.Ioi 0)) atBot := by
      rw [Filter.tendsto_atBot]
      intro B
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (Real.exp_pos B)), self_mem_nhdsWithin] with
        d hd_lt hd_pos
      exact (Real.log_lt_log hd_pos hd_lt).le.trans_eq (Real.log_exp B)
    have hub_atBot : Tendsto
        (fun d : ℝ ↦ (C₁ - (1 / 2 : ℝ) * (Real.log c₀ - Real.log d - C₂)) / (4 * Real.log 2))
        (nhdsWithin 0 (Set.Ioi 0)) atBot := by
      rw [Filter.tendsto_atBot]
      intro B
      set M_req : ℝ := Real.log c₀ - C₂ - 2 * (C₁ - B * (4 * Real.log 2))
      filter_upwards [hlog_atBot.eventually (Filter.eventually_le_atBot M_req)] with d hd_log
      rw [div_le_iff₀ (by positivity)]
      have hd_le : Real.log d ≤ M_req := hd_log
      dsimp [M_req] at hd_le; linarith only [hd_le]
    refine Filter.tendsto_atBot_mono' _ ?_ hub_atBot
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds hx0_pos),
      hlog_atBot.eventually (Filter.eventually_le_atBot (Real.log c₀ - C₂))] with
      d hd_pos_mem hd_lt_mem hd_small_mem
    have hd_pos : 0 < d := hd_pos_mem
    have hd_lt : d < criticalPhaseX0 := hd_lt_mem
    have hd_small : Real.log d ≤ Real.log c₀ - C₂ := hd_small_mem
    have hd_int : d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0 := ⟨hd_pos, hd_lt⟩
    rw [(hPsi_deriv1_on d hd_int).deriv]
    obtain ⟨hθ_ioo, _, _, hθ'_half, _, _, _⟩ := hasDerivAt_capThresholdTheta_and_second_v15 hd_int
    obtain ⟨⟨_, hθ_lt_qd⟩, _, _⟩ := capThresholdTheta_pos_spec ⟨hd_pos, hd_lt.le⟩
    have hT_le_T0 : phaseTarget d ≤ phaseTarget 0 := by unfold phaseTarget; linarith only [hd_pos]
    have hT_gt3 : 3 < phaseTarget d := by unfold phaseTarget; linarith only [hd_lt, hx0_hi, h2lo]
    have hu_gt2 : 2 < u_fn d := by
      dsimp [u_fn]; rw [lt_div_iff₀ (by linarith only [hθ_ioo.2])]; linarith only [hT_gt3, hθ_ioo.1]
    have hu_le_max : u_fn d ≤ u_max := by
      dsimp [u_fn, u_max]
      exact div_le_div₀ (by linarith only [hT_gt3, hT_le_T0]) (by linarith only [hT_le_T0])
        (by norm_num) (by linarith only [hθ_ioo.2])
    have hlam_le : sge1Tilt (phaseTarget d) ≤ sge1Tilt (phaseTarget 0) :=
      hsge1_mono (by linarith only [hT_gt3]) hT_le_T0
    have hμ_ge : sge1Tilt 2 ≤ sge1Tilt (u_fn d) := hsge1_mono (by norm_num) hu_gt2.le
    have hμ_le : sge1Tilt (u_fn d) ≤ sge1Tilt u_max := hsge1_mono (by linarith only [hu_gt2]) hu_le_max
    have hZ_μ_pos : 0 < partitionFn Sge1 (sge1Tilt (u_fn d)) := by
      rw [partitionFn_Sge1_eq_shift_extendedGaussian]
      exact mul_pos (Real.exp_pos _) (extendedGaussianPartition_pos q_pos)
    have hlogZ_le : Real.log (partitionFn Sge1 (sge1Tilt (u_fn d))) ≤ C₂ :=
      Real.log_le_log hZ_μ_pos (gaussWeight_and_partitionFn_Sge1_mono_v15 hμ_le).2
    have hodds_ge : c₀ / d ≤ (1 - capThresholdTheta d) / capThresholdTheta d := by
      dsimp [c₀]; rw [div_div, div_le_div_iff₀ (mul_pos hq_pos hd_pos) hθ_ioo.1]
      nlinarith only [hθ_ioo.1, hθ_ioo.2, hθ_lt_qd]
    have hlog_odds_ge : Real.log c₀ - Real.log d ≤
        Real.log ((1 - capThresholdTheta d) / capThresholdTheta d) := by
      rw [← Real.log_div hc₀_pos.ne' hd_pos.ne']
      exact Real.log_le_log (div_pos hc₀_pos hd_pos) hodds_ge
    have hgap_ge : Real.log c₀ - Real.log d - C₂ ≤
        Real.log ((1 - capThresholdTheta d) / capThresholdTheta d) -
          Real.log (partitionFn Sge1 (sge1Tilt (u_fn d))) := by
      linarith only [hlog_odds_ge, hlogZ_le]
    have hgap_nn : 0 ≤ Real.log c₀ - Real.log d - C₂ := by linarith only [hd_small]
    have hprod_ge :
        (1 / 2 : ℝ) * (Real.log c₀ - Real.log d - C₂) ≤
          θ1_fn d * (Real.log ((1 - capThresholdTheta d) / capThresholdTheta d) -
            Real.log (partitionFn Sge1 (sge1Tilt (u_fn d)))) :=
      mul_le_mul hθ'_half.le hgap_ge hgap_nn (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hθ'_half).le
    change Psi1 d ≤ _
    dsimp only [Psi1]
    exact div_le_div_of_nonneg_right (by dsimp [C₁]; linarith only [hlam_le, hμ_ge, hprod_ge])
      (by positivity)
  exact ⟨hPsi1_tendsto_x0, hPsi_deriv_zero_right⟩

private theorem boundaryPenaltyPsi_slope_upper_v15 :
    ∀ t ∈ Set.Ico (criticalPhaseX0 / 2) criticalPhaseX0,
      -Psi1_v15 t < 25 * (criticalPhaseX0 - t) := by
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨⟨hx0_lo, hx0_hi⟩, hx0_phi, _, _⟩ := criticalPhaseX0_bounds_and_sign
  obtain ⟨h2lo, h2hi⟩ := two_div_log_two_bounds_d8_v15
  let g1 : ℝ → ℝ := fun x ↦ (-x - Real.log (1 - x)) / x ^ 2
  let θ1_fn : ℝ → ℝ := fun x ↦ (Real.log 2 / 2) / g1 (capThresholdTheta x)
  let u_fn : ℝ → ℝ := fun x ↦ (phaseTarget x - 1) / (1 - capThresholdTheta x)
  let Psi1 : ℝ → ℝ := fun x ↦
    ((sge1Tilt (phaseTarget x) - (sge1Tilt (u_fn x) + Real.log 2)) -
        θ1_fn x * (Real.log ((1 - capThresholdTheta x) / capThresholdTheta x) -
          Real.log (partitionFn Sge1 (sge1Tilt (u_fn x))))) /
      (4 * Real.log 2)
  have hPsi1_gt_neg25 : ∀ t ∈ Set.Ico (criticalPhaseX0 / 2) criticalPhaseX0,
      -Psi1 t < 25 * (criticalPhaseX0 - t) := by
    intro t ht
    have hx0_pos : 0 < criticalPhaseX0 := lt_trans (by norm_num) hx0_lo
    have ht_int : t ∈ Set.Ioo (0 : ℝ) criticalPhaseX0 := ⟨lt_of_lt_of_le (half_pos hx0_pos) ht.1, ht.2⟩
    obtain ⟨hθ_ioo, _, _, _, hθ'_lt_q, _, _⟩ := hasDerivAt_capThresholdTheta_and_second_v15 ht_int
    set θ : ℝ := capThresholdTheta t
    set T : ℝ := phaseTarget t
    set lam : ℝ := sge1Tilt T
    set p₁ : ℝ := gibbsProb Sge1 lam 1
    set u : ℝ := u_fn t
    set u_star : ℝ := (T - 1) / (1 - p₁)
    set μ : ℝ := sge1Tilt u
    have hθ_lt_p1 : θ < p₁ := capThresholdTheta_lt_p1Inf_of_lt_x0 ⟨ht_int.1.le, ht.2⟩
    have hp1_299 : p₁ < 2 / 99 := (p1Inf_and_capThresholdTheta_lt_two_div_99_v15.2 t ⟨ht_int.1.le, ht.2.le⟩).1
    have hT_gt3 : 3 < T := by unfold T phaseTarget; linarith only [ht.2, hx0_hi, h2lo]
    obtain ⟨hp1_ioo, hu_star_tilt, hlog_p1⟩ :=
      sge1Tilt_reduced_eq_sub_log_two_v15 (by linarith only [hT_gt3] : 2 < T)
    change sge1Tilt u_star = lam - Real.log 2 at hu_star_tilt
    change Real.log ((1 - p₁) / p₁) = Real.log (partitionFn Sge1 (lam - Real.log 2)) at hlog_p1
    -- `θ > 1 / 103` on `[x₀ / 2, x₀)`:
    have hθ_gt_103 : 1 / 103 < θ := by
      have hbi := (capThresholdTheta_biLipschitz_bounds ⟨ht_int.1.le, ht.2.le⟩).1
      have hqlo := Real.log_two_gt_d9
      have ht_lo : 290 / 20000 < t := by linarith only [ht.1, hx0_lo]
      have hrat : (1 / 103 : ℝ) < (40 / 41 : ℝ) * 0.6931471803 * (290 / 20000) := by norm_num
      have hm1 : (40 / 41 : ℝ) * 0.6931471803 * (290 / 20000) <
          (40 / 41 : ℝ) * Real.log 2 * t := by
        have h1 : (40 / 41 : ℝ) * 0.6931471803 < (40 / 41 : ℝ) * Real.log 2 := by linarith only [hqlo]
        nlinarith only [h1, ht_lo]
      linarith only [hrat, hm1, hbi]
    have hden_106 : 1 / 106 < θ * (1 - p₁) := by nlinarith only [hθ_gt_103, hp1_299]
    have hlog_odds_diff :
        Real.log ((1 - θ) / θ) - Real.log ((1 - p₁) / p₁) ≤ 106 * (p₁ - θ) := by
      have h1mθ_pos : 0 < 1 - θ := by linarith only [hθ_ioo.2]
      have h1mp1_pos : 0 < 1 - p₁ := by linarith only [hp1_299]
      rw [← Real.log_div (div_pos h1mθ_pos hθ_ioo.1).ne' (div_pos h1mp1_pos hp1_ioo.1).ne']
      have hquot_eq : ((1 - θ) / θ) / ((1 - p₁) / p₁) = 1 + (p₁ - θ) / (θ * (1 - p₁)) := by
        field_simp [hθ_ioo.1.ne', hp1_ioo.1.ne', h1mp1_pos.ne']; ring
      rw [hquot_eq]
      have hpos_arg : 0 < 1 + (p₁ - θ) / (θ * (1 - p₁)) := by
        have hpos_q : 0 < (p₁ - θ) / (θ * (1 - p₁)) :=
          div_pos (by linarith only [hθ_lt_p1]) (mul_pos hθ_ioo.1 h1mp1_pos)
        linarith only [hpos_q]
      calc Real.log (1 + (p₁ - θ) / (θ * (1 - p₁)))
          ≤ (1 + (p₁ - θ) / (θ * (1 - p₁))) - 1 := Real.log_le_sub_one_of_pos hpos_arg
        _ = (p₁ - θ) / (θ * (1 - p₁)) := by ring
        _ ≤ (p₁ - θ) / (1 / 106 : ℝ) :=
            div_le_div_of_nonneg_left (by linarith only [hθ_lt_p1]) (by norm_num) hden_106.le
        _ = 106 * (p₁ - θ) := by ring
    -- Mean bracket `[285/100, 3]` on `[μ, lam - q]`:
    have h1mθ_pos : 0 < 1 - θ := by linarith only [hθ_ioo.2]
    have h1mp1_pos : 0 < 1 - p₁ := by linarith only [hp1_299]
    have hu_gt_285 : 285 / 100 ≤ u := by
      dsimp [u, u_fn]; rw [le_div_iff₀ h1mθ_pos]
      have hT_lo : 3856 / 1000 ≤ T := by unfold T phaseTarget; linarith only [ht.2, hx0_hi, h2lo]
      have hθ_nn : 0 ≤ θ := hθ_ioo.1.le
      have hθ_ub : θ ≤ 2 / 99 := hθ_ioo.2.le
      linarith only [hT_lo, hθ_nn, hθ_ub]
    have hustar_lt_3 : u_star ≤ 3 := by
      dsimp [u_star]; rw [div_le_iff₀ h1mp1_pos]
      have hT_hi : T ≤ 389 / 100 := by unfold T phaseTarget; linarith only [ht_int.1, h2hi]
      have hp1_ub : p₁ ≤ 2 / 99 := hp1_299.le
      linarith only [hT_hi, hp1_ub]
    have hu_lt_ustar : u < u_star :=
      div_lt_div_of_pos_left (by linarith only [hT_gt3]) h1mp1_pos (by linarith only [hθ_lt_p1])
    have hmean_μ : 2 + extendedGaussianMean q (μ - 2 * q) = u := by
      have hl : μ - 2 * q = extendedGaussianTilt q (u - 2) := by dsimp [μ]; unfold sge1Tilt; ring
      rw [hl, extendedGaussianMean_extendedGaussianTilt q_pos (by linarith only [hu_gt_285] : -1 < u - 2)]; ring
    have hmean_lamq : 2 + extendedGaussianMean q ((lam - Real.log 2) - 2 * q) = u_star := by
      rw [← hu_star_tilt]
      have hl : sge1Tilt u_star - 2 * q = extendedGaussianTilt q (u_star - 2) := by
        unfold sge1Tilt; ring
      rw [hl, extendedGaussianMean_extendedGaussianTilt q_pos
        (by linarith only [hu_gt_285, hu_lt_ustar] : -1 < u_star - 2)]; ring
    have hμ_lt_lamq : μ < lam - Real.log 2 := by
      by_contra hge
      have hle_m : extendedGaussianMean q ((lam - Real.log 2) - 2 * q) ≤
          extendedGaussianMean q (μ - 2 * q) :=
        (strictMono_extendedGaussianMean q q_pos).monotone (by linarith only [hge])
      linarith only [hle_m, hmean_μ, hmean_lamq, hu_lt_ustar]
    have hM_in_285_3 : ∀ ξ ∈ Set.Icc μ (lam - Real.log 2),
        2 + extendedGaussianMean q (ξ - 2 * q) ∈ Set.Icc (285 / 100 : ℝ) 3 := by
      intro ξ hξ
      have hlo := (strictMono_extendedGaussianMean q q_pos).monotone (show μ - 2 * q ≤ ξ - 2 * q by linarith only [hξ.1])
      have hhi := (strictMono_extendedGaussianMean q q_pos).monotone (show ξ - 2 * q ≤ (lam - Real.log 2) - 2 * q by linarith only [hξ.2])
      exact ⟨by linarith only [hu_gt_285, hmean_μ, hlo], by linarith only [hustar_lt_3, hmean_lamq, hhi]⟩
    -- MVT on `2 + extendedGaussianMean q (ξ - 2q)`: `1/3 * (lam - q - μ) ≤ u_star - u`
    have hd_M_fn : ∀ ξ : ℝ, HasDerivAt (fun x : ℝ ↦ 2 + extendedGaussianMean q (x - 2 * q))
        (extendedGaussianRawVariance q (ξ - 2 * q)) ξ := fun ξ ↦ by
      have hsub : HasDerivAt (fun x : ℝ ↦ x - 2 * q) 1 ξ :=
        ((hasDerivAt_id ξ).sub (hasDerivAt_const ξ (2 * q))).congr_deriv (by ring)
      exact ((hasDerivAt_const ξ 2).add
        ((show HasDerivAt ((extendedGaussianMean q) ∘ (fun x : ℝ ↦ x - 2 * q)) _ ξ from
          HasDerivAt.comp ξ (hasDerivAt_extendedGaussianMean q (ξ - 2 * q) q_pos) hsub).congr_deriv
          (mul_one _))).congr_deriv (zero_add _)
    have htilt_gap_le : (1 / 3 : ℝ) * ((lam - Real.log 2) - μ) ≤ u_star - u := by
      have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc μ (lam - Real.log 2))
        (fun ξ _ ↦ (hd_M_fn ξ).continuousAt.continuousWithinAt)
        (fun ξ _ ↦ (hd_M_fn ξ).differentiableAt.differentiableWithinAt)
        (fun ξ hξ ↦ by
          rw [interior_Icc] at hξ; rw [(hd_M_fn ξ).deriv]
          exact (sge1RawVariance_gt_one_third_v15 ξ (hM_in_285_3 ξ (Ioo_subset_Icc_self hξ))).le)
        μ (left_mem_Icc.mpr hμ_lt_lamq.le) (lam - Real.log 2) (right_mem_Icc.mpr hμ_lt_lamq.le)
        hμ_lt_lamq.le
      rwa [hmean_lamq, hmean_μ] at hmvt
    -- MVT on `Real.log (partitionFn Sge1 ξ)`: `log Z(lam - q) - log Z(μ) ≤ 3 * (lam - q - μ)`
    have hd_logZ_fn : ∀ ξ : ℝ, HasDerivAt (fun x : ℝ ↦ Real.log (partitionFn Sge1 x))
        (2 + extendedGaussianMean q (ξ - 2 * q)) ξ := fun ξ ↦ by
      have hZ_pos : 0 < partitionFn Sge1 ξ := by
        rw [partitionFn_Sge1_eq_shift_extendedGaussian]
        exact mul_pos (Real.exp_pos _) (extendedGaussianPartition_pos q_pos)
      exact ((hasDerivAt_partitionFn_Sge1_v15 ξ).log hZ_pos.ne').congr_deriv
        (by field_simp [hZ_pos.ne'])
    have hlogZ_diff_le :
        Real.log (partitionFn Sge1 (lam - Real.log 2)) - Real.log (partitionFn Sge1 μ) ≤
          3 * ((lam - Real.log 2) - μ) := by
      exact Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc μ (lam - Real.log 2))
        (fun ξ _ ↦ (hd_logZ_fn ξ).continuousAt.continuousWithinAt)
        (fun ξ _ ↦ (hd_logZ_fn ξ).differentiableAt.differentiableWithinAt)
        (fun ξ hξ ↦ by
          rw [interior_Icc] at hξ; rw [(hd_logZ_fn ξ).deriv]
          exact (hM_in_285_3 ξ (Ioo_subset_Icc_self hξ)).2)
        μ (left_mem_Icc.mpr hμ_lt_lamq.le) (lam - Real.log 2) (right_mem_Icc.mpr hμ_lt_lamq.le)
        hμ_lt_lamq.le
    have hustar_sub_u : u_star - u ≤ (31 / 10 : ℝ) * (p₁ - θ) := by
      have hu_eq : u = (T - 1) / (1 - θ) := rfl
      have hid : u_star - u = ((T - 1) / ((1 - p₁) * (1 - θ))) * (p₁ - θ) := by
        rw [hu_eq]; dsimp [u_star]; field_simp [h1mp1_pos.ne', h1mθ_pos.ne']; ring
      rw [hid]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith only [hθ_lt_p1])
      rw [div_le_iff₀ (mul_pos h1mp1_pos h1mθ_pos)]
      have hTm1 : T - 1 ≤ 289 / 100 := by unfold T phaseTarget; linarith only [ht_int.1, h2hi]
      have hden_lb : (97 / 99 : ℝ) ^ 2 ≤ (1 - p₁) * (1 - θ) := by
        have hθ_ub : θ ≤ 2 / 99 := hθ_ioo.2.le
        have hp1_ub : p₁ ≤ 2 / 99 := hp1_299.le
        nlinarith only [hp1_ub, hθ_ub]
      linarith only [hTm1, hden_lb]
    have hgap_tot_le :
        Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ) ≤ 134 * (p₁ - θ) := by
      linarith only [hθ_lt_p1, hlog_odds_diff, hlog_p1, hlogZ_diff_le, htilt_gap_le, hustar_sub_u]
    -- `p₁ - θ ≤ 2 * phiInf t < q * (criticalPhaseX0 - t)`:
    have hp1_sub_θ : p₁ - θ < Real.log 2 * (criticalPhaseX0 - t) := by
      have hmvt_g : (1 / 2 : ℝ) * (p₁ - θ) ≤ phiInfAux p₁ - phiInfAux θ :=
        Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc θ p₁)
          (continuousOn_phiInfAux.mono fun x hx ↦ ⟨lt_of_lt_of_le hθ_ioo.1 hx.1, lt_of_le_of_lt hx.2 hp1_ioo.2⟩)
          (fun x hx ↦ by
            rw [interior_Icc] at hx
            exact (hasDerivAt_phiInfAux_and_second_v15 ⟨lt_trans hθ_ioo.1 hx.1, lt_trans hx.2 hp1_ioo.2⟩).1.differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            rw [interior_Icc] at hx
            obtain ⟨hd_gx, hlo_gx, _, _, _⟩ :=
              hasDerivAt_phiInfAux_and_second_v15 ⟨lt_trans hθ_ioo.1 hx.1, lt_trans hx.2 hp1_ioo.2⟩
            rw [hd_gx.deriv]; exact hlo_gx.le)
          θ (left_mem_Icc.mpr hθ_lt_p1.le) p₁ (right_mem_Icc.mpr hθ_lt_p1.le) hθ_lt_p1.le
      obtain ⟨_, _, hθ_zero⟩ := capThresholdTheta_pos_spec ⟨ht_int.1, ht.2.le⟩
      have hp1_eq_inf : p₁ = p1Inf t := rfl
      have hphi_t_eq : phiInfAux p₁ - phiInfAux θ = phiInf t := by
        rw [hp1_eq_inf]; unfold phiInf; dsimp [θ, T] at hθ_zero ⊢; linarith only [hθ_zero]
      have hp_lt_x0 : p1Inf t < p1Inf criticalPhaseX0 :=
        p1Inf_and_capThresholdTheta_lt_two_div_99_v15.1 ht.2 hx0_hi.le
      have hp_t_mem : p1Inf t ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [p1Inf_eq_p1AtTilt]; exact p1AtTilt_mem_Ioo _
      have hp_x0_mem : p1Inf criticalPhaseX0 ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [p1Inf_eq_p1AtTilt]; exact p1AtTilt_mem_Ioo _
      have hg_lt_x0 : phiInfAux (p1Inf t) < phiInfAux (p1Inf criticalPhaseX0) :=
        strictMonoOn_phiInfAux hp_t_mem hp_x0_mem hp_lt_x0
      have hphi_lt : phiInf t < Real.log 2 / 2 * (criticalPhaseX0 - t) := by
        have h1 : phiInf t = phiInfAux (p1Inf t) + (1 - Real.log 2 / 2 * t) := by
          unfold phiInf; rw [half_log_two_mul_phaseTarget_sub_one]
        have h2 : 0 = phiInfAux (p1Inf criticalPhaseX0) + (1 - Real.log 2 / 2 * criticalPhaseX0) := by
          rw [← hx0_phi]; unfold phiInf; rw [half_log_two_mul_phaseTarget_sub_one]
        linarith only [h1, h2, hg_lt_x0]
      linarith only [hmvt_g, hphi_t_eq, hphi_lt]
    have hgap_tot_nn : 0 ≤ Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ) := by
      have hlogZ_le : Real.log (partitionFn Sge1 μ) ≤ Real.log (partitionFn Sge1 (lam - Real.log 2)) :=
        Real.log_le_log
          (by rw [partitionFn_Sge1_eq_shift_extendedGaussian]; exact mul_pos (Real.exp_pos _) (extendedGaussianPartition_pos q_pos))
          (gaussWeight_and_partitionFn_Sge1_mono_v15 hμ_lt_lamq.le).2
      have hlog_gt : Real.log ((1 - p₁) / p₁) < Real.log ((1 - θ) / θ) :=
        Real.log_lt_log (div_pos h1mp1_pos hp1_ioo.1)
          ((div_lt_div_iff₀ hp1_ioo.1 hθ_ioo.1).mpr (by nlinarith only [hθ_lt_p1]))
      linarith only [hlog_p1, hlogZ_le, hlog_gt]
    have hqhi := Real.log_two_lt_d9
    have hPsi1_eq : Psi1 t =
        ((lam - (μ + Real.log 2)) -
          θ1_fn t * (Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ))) /
          (4 * Real.log 2) := rfl
    rw [hPsi1_eq, ← neg_div, div_lt_iff₀ (by positivity)]
    have h1 : -((lam - (μ + Real.log 2)) -
        θ1_fn t * (Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ))) <
        Real.log 2 * (134 * (p₁ - θ)) := by
      have hm1 : θ1_fn t * (Real.log ((1 - θ) / θ) - Real.log (partitionFn Sge1 μ)) ≤
          Real.log 2 * (134 * (p₁ - θ)) :=
        mul_le_mul hθ'_lt_q.le hgap_tot_le hgap_tot_nn hq_pos.le
      linarith only [hμ_lt_lamq, hm1]
    have h2 : Real.log 2 * (134 * (p₁ - θ)) <
        25 * (criticalPhaseX0 - t) * (4 * Real.log 2) := by
      calc Real.log 2 * (134 * (p₁ - θ))
          = (134 * Real.log 2) * (p₁ - θ) := by ring
        _ < (134 * Real.log 2) * (Real.log 2 * (criticalPhaseX0 - t)) :=
            mul_lt_mul_of_pos_left hp1_sub_θ (by positivity)
        _ < 100 * (Real.log 2 * (criticalPhaseX0 - t)) :=
            mul_lt_mul_of_pos_right (by linarith only [hqhi] : 134 * Real.log 2 < 100)
              (mul_pos hq_pos (sub_pos.mpr ht.2))
        _ = 25 * (criticalPhaseX0 - t) * (4 * Real.log 2) := by ring
    linarith only [h1, h2]
  exact hPsi1_gt_neg25

/-- **Theorem 9.1(i) & Lemma 5.2(i) smooth convex regularity and quadratic sandwich for `Ψ(δ)`
(`main.tex` lines 1218–1223, 1254–1273, 1538–1554, `0` external hypotheses):**
proves with **zero** hypotheses all `v15` quantitative and differential properties of `p_{1,∞}`,
`θ`, `V_{S_{≥ 1}}`, `𝓕_*`, and `Ψ`:
1. `p_{1,∞}(δ) < 2 / 99` and `θ(δ) < 2 / 99` on `[0, x₀]`;
2. `V_{S_{≥ 1}}(λ_{S_{≥ 1}}(T_δ)) > 5 / 4` on `[0, x₀]` and `V_{S_{≥ 1}}(ξ) > 1 / 3` whenever
   `M_{S_{≥ 1}}(ξ) ∈ [2.85, 3]`;
3. `Ψ ∈ C¹((0, 1))` (`DifferentiableOn` and `ContDiffOn ℝ 1`), convex on `[0, 1)`, strictly
   decreasing and strictly convex on `[0, x₀]` (`Ψ'' > 8` on `(0, x₀)`), positive on `[0, x₀)`
   and identically `0` on `[x₀, 1)`;
4. `0.00730 < Ψ(0) = (𝓕_{S_{≥ 1}}(T₀) - 𝓕_{S_{≥ 2}}(T₀)) / (4 log 2) < 0.00731`,
   `lim_{δ ↓ 0} Ψ'(δ) = -∞` (`atBot`), `HasDerivAt Ψ 0 x₀` (`Ψ'(x₀) = 0`), and
   `4(x₀ - δ)² ≤ Ψ(δ) ≤ 35(x₀ - δ)²` for all `δ ∈ [0, x₀]`. -/
theorem boundaryPenaltyPsi_c1_convex_and_quadratic_bounds :
    let F_star : ℝ → ℝ := fun d ↦
      if d ≤ criticalPhaseX0 then
        cappedDualValue Sge1 (capThresholdTheta d) (phaseTarget d)
      else
        dualValue Sge1 (phaseTarget d)
    let Psi : ℝ → ℝ := fun d ↦
      (dualValue Sge1 (phaseTarget d) - F_star d) / (4 * Real.log 2)
    (∀ d ∈ Set.Icc (0 : ℝ) criticalPhaseX0, p1Inf d < 2 / 99 ∧ capThresholdTheta d < 2 / 99) ∧
    (∀ d ∈ Set.Icc (0 : ℝ) criticalPhaseX0,
      5 / 4 < extendedGaussianRawVariance q (sge1Tilt (phaseTarget d) - 2 * q)) ∧
    (∀ ξ : ℝ, 2 + extendedGaussianMean q (ξ - 2 * q) ∈ Set.Icc (285 / 100 : ℝ) 3 →
      1 / 3 < extendedGaussianRawVariance q (ξ - 2 * q)) ∧
    ContinuousOn F_star (Set.Ico (0 : ℝ) 1) ∧
    ContinuousOn Psi (Set.Ico (0 : ℝ) 1) ∧
    DifferentiableOn ℝ Psi (Set.Ioo (0 : ℝ) 1) ∧
    ContDiffOn ℝ 1 Psi (Set.Ioo (0 : ℝ) 1) ∧
    ConvexOn ℝ (Set.Ico (0 : ℝ) 1) Psi ∧
    StrictAntiOn Psi (Set.Icc (0 : ℝ) criticalPhaseX0) ∧
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) criticalPhaseX0) Psi ∧
    Psi 0 =
      (dualValue Sge1 (phaseTarget 0) -
        dualValue (shiftSupportOne Sge1) (phaseTarget 0)) / (4 * Real.log 2) ∧
    (73 / 10000 : ℝ) < Psi 0 ∧ Psi 0 < 731 / 100000 ∧
    Tendsto (deriv Psi) (nhdsWithin 0 (Set.Ioi 0)) atBot ∧
    HasDerivAt Psi 0 criticalPhaseX0 ∧
    deriv Psi criticalPhaseX0 = 0 ∧
    (∀ d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0,
      DifferentiableAt ℝ (deriv Psi) d ∧ 8 < deriv (deriv Psi) d) ∧
    (∀ d ∈ Set.Icc (0 : ℝ) criticalPhaseX0,
      4 * (criticalPhaseX0 - d) ^ 2 ≤ Psi d ∧ Psi d ≤ 35 * (criticalPhaseX0 - d) ^ 2) ∧
    (∀ d ∈ Set.Ico (0 : ℝ) criticalPhaseX0, 0 < Psi d) ∧
    (∀ d ∈ Set.Ico criticalPhaseX0 1, Psi d = 0) := by
  intro F_star Psi
  obtain ⟨⟨hx0_lo, hx0_hi⟩, _, _, _⟩ := criticalPhaseX0_bounds_and_sign
  obtain ⟨hF_cont, hPsi_cont, hPsi_anti, hPsi0_eq, _, hPsi_pos_ico, hPsi_zero_ge⟩ :=
    boundaryPenaltyPsi_continuity_pos_and_strictAntiOn
  have hPsi_zero : ∀ d ∈ Set.Ico criticalPhaseX0 1, Psi d = 0 := hPsi_zero_ge
  have hPsi0_bds : (73 / 10000 : ℝ) < Psi 0 ∧ Psi 0 < 731 / 100000 := by
    have heq0 : Psi 0 =
        (dualValue Sge1 (phaseTarget 0) -
          dualValue (shiftSupportOne Sge1) (phaseTarget 0)) / (4 * Real.log 2) := hPsi0_eq
    rw [heq0]; exact boundaryPenaltyPsi_zero_bounds_v15
  let Psi1 := Psi1_v15
  have hPsi_deriv1_on : ∀ d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0, HasDerivAt Psi (Psi1 d) d :=
    boundaryPenaltyPsi_deriv1_and_deriv2_v15.1
  have hPsi_deriv2_on : ∀ d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0,
      DifferentiableAt ℝ (deriv Psi) d ∧ 8 < deriv (deriv Psi) d :=
    boundaryPenaltyPsi_deriv1_and_deriv2_v15.2
  have hPsi1_tendsto_x0 :
      Tendsto Psi1 (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0)) (nhds 0) :=
    boundaryPenaltyPsi_deriv_limits_v15.1
  have hPsi_deriv_zero_right : Tendsto (deriv Psi) (nhdsWithin 0 (Set.Ioi 0)) atBot :=
    boundaryPenaltyPsi_deriv_limits_v15.2
  have hPsi1_gt_neg25 : ∀ t ∈ Set.Ico (criticalPhaseX0 / 2) criticalPhaseX0,
      -Psi1 t < 25 * (criticalPhaseX0 - t) :=
    boundaryPenaltyPsi_slope_upper_v15
  have hPsi1_lt_neg8 : ∀ t ∈ Set.Ioo (0 : ℝ) criticalPhaseX0,
      Psi1 t + 8 * (criticalPhaseX0 - t) < 0 := by
    intro t ht
    let h1 : ℝ → ℝ := fun s ↦ if s < criticalPhaseX0 then Psi1 s + 8 * (criticalPhaseX0 - s) else 0
    have hcont_h1 : ContinuousOn h1 (Set.Icc t criticalPhaseX0) := by
      intro s hs
      by_cases hslt : s < criticalPhaseX0
      · have hs_int : s ∈ Set.Ioo (0 : ℝ) criticalPhaseX0 := ⟨lt_of_lt_of_le ht.1 hs.1, hslt⟩
        have hd_s : DifferentiableAt ℝ (fun x ↦ Psi1 x + 8 * (criticalPhaseX0 - x)) s := by
          have heq_d : deriv Psi =ᶠ[nhds s] Psi1 := by
            filter_upwards [Ioo_mem_nhds hs_int.1 hs_int.2] with x hx
            exact (hPsi_deriv1_on x hx).deriv
          exact ((hPsi_deriv2_on s hs_int).1.congr_of_eventuallyEq heq_d.symm).add
            (differentiableAt_const 8 |>.mul (differentiableAt_const _ |>.sub differentiableAt_id))
        exact hd_s.continuousAt.continuousWithinAt.congr_of_eventuallyEq
          (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hslt)] with x hx
              dsimp [h1]; rw [if_pos (show x < criticalPhaseX0 from hx)])
          (by dsimp [h1]; rw [if_pos hslt])
      · have hs_eq : s = criticalPhaseX0 := le_antisymm hs.2 (not_lt.mp hslt)
        subst hs_eq
        rw [Metric.continuousWithinAt_iff]
        intro eps heps
        have hlim0 : Tendsto (fun x ↦ Psi1 x + 8 * (criticalPhaseX0 - x))
            (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0)) (nhds 0) := by
          have hlin0 : Tendsto (fun x ↦ 8 * (criticalPhaseX0 - x))
              (nhdsWithin criticalPhaseX0 (Set.Iio criticalPhaseX0)) (nhds 0) := by
            have hc : Continuous (fun x ↦ 8 * (criticalPhaseX0 - x)) :=
              continuous_const.mul (continuous_const.sub continuous_id)
            simpa using (hc.tendsto criticalPhaseX0).mono_left nhdsWithin_le_nhds
          simpa using hPsi1_tendsto_x0.add hlin0
        obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim0 eps heps
        refine ⟨r, hr_pos, fun x hx hdist ↦ ?_⟩
        dsimp [h1]; rw [if_neg (lt_irrefl _)]
        by_cases hx_lt : x < criticalPhaseX0
        · rw [if_pos hx_lt]; exact hr hx_lt hdist
        · have hxeq : x = criticalPhaseX0 := le_antisymm hx.2 (not_lt.mp hx_lt)
          subst hxeq; rw [if_neg (lt_irrefl _), dist_self]; exact heps
    have hmono_h1 : StrictMonoOn h1 (Set.Icc t criticalPhaseX0) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc t criticalPhaseX0) hcont_h1
      intro s hs
      rw [interior_Icc] at hs
      have hs_int : s ∈ Set.Ioo (0 : ℝ) criticalPhaseX0 := ⟨lt_trans ht.1 hs.1, hs.2⟩
      obtain ⟨hdiff2, hgt8⟩ := hPsi_deriv2_on s hs_int
      have heq1 : deriv Psi =ᶠ[nhds s] Psi1 := by
        filter_upwards [Ioo_mem_nhds hs_int.1 hs_int.2] with x hx
        exact (hPsi_deriv1_on x hx).deriv
      have hd_Psi1_s : HasDerivAt Psi1 (deriv (deriv Psi) s) s :=
        hdiff2.hasDerivAt.congr_of_eventuallyEq heq1.symm
      have hd_lin_s : HasDerivAt (fun x ↦ 8 * (criticalPhaseX0 - x)) (-8) s :=
        (((hasDerivAt_const s criticalPhaseX0).sub (hasDerivAt_id s)).const_mul 8).congr_deriv (by ring)
      have hd_h1_s : HasDerivAt h1 (deriv (deriv Psi) s - 8) s :=
        (hd_Psi1_s.add hd_lin_s).congr_of_eventuallyEq (by
          filter_upwards [Iio_mem_nhds hs.2] with x hx
          dsimp [h1]; rw [if_pos (show x < criticalPhaseX0 from hx)])
      rw [hd_h1_s.deriv]; linarith only [hgt8]
    have hlt := hmono_h1 ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2
    dsimp [h1] at hlt
    rw [if_pos ht.2, if_neg (lt_irrefl _)] at hlt
    exact hlt
  have hPsi_quad_lo : ∀ d ∈ Set.Icc (0 : ℝ) criticalPhaseX0,
      4 * (criticalPhaseX0 - d) ^ 2 ≤ Psi d := by
    intro d hd
    rcases eq_or_lt_of_le hd.2 with rfl | hlt
    · rw [sub_self, zero_pow (by norm_num), mul_zero,
        hPsi_zero criticalPhaseX0 ⟨le_rfl, by linarith only [hx0_hi]⟩]
    · let g_lo : ℝ → ℝ := fun s ↦ Psi s - 4 * (criticalPhaseX0 - s) ^ 2
      have hcont_glo : ContinuousOn g_lo (Set.Icc 0 criticalPhaseX0) :=
        (hPsi_cont.mono fun x hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 (by linarith only [hx0_hi])⟩).sub
          (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn
      have hanti_glo : StrictAntiOn g_lo (Set.Icc 0 criticalPhaseX0) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc 0 criticalPhaseX0) hcont_glo
        intro s hs
        rw [interior_Icc] at hs
        have hd_quad : HasDerivAt (fun x ↦ 4 * (criticalPhaseX0 - x) ^ 2)
            (-8 * (criticalPhaseX0 - s)) s := by
          have hd_sub : HasDerivAt (fun x ↦ criticalPhaseX0 - x) (-1) s :=
            ((hasDerivAt_const s criticalPhaseX0).sub (hasDerivAt_id s)).congr_deriv (by ring)
          exact ((hd_sub.pow 2).const_mul 4).congr_deriv (by ring)
        have hd_g : HasDerivAt g_lo (Psi1 s + 8 * (criticalPhaseX0 - s)) s :=
          ((hPsi_deriv1_on s hs).sub hd_quad).congr_deriv (by ring)
        rw [hd_g.deriv]; exact hPsi1_lt_neg8 s hs
      have hgt := hanti_glo hd ⟨by linarith only [hx0_lo], le_rfl⟩ hlt
      have hg_x0 : g_lo criticalPhaseX0 = 0 := by
        dsimp [g_lo]; rw [hPsi_zero criticalPhaseX0 ⟨le_rfl, by linarith only [hx0_hi]⟩, sub_self]; ring
      rw [hg_x0] at hgt; dsimp [g_lo] at hgt; linarith only [hgt]
  have hPsi_quad_hi : ∀ d ∈ Set.Icc (0 : ℝ) criticalPhaseX0,
      Psi d ≤ 35 * (criticalPhaseX0 - d) ^ 2 := by
    intro d hd
    by_cases hd_half : criticalPhaseX0 / 2 ≤ d
    · rcases eq_or_lt_of_le hd.2 with rfl | hlt
      · rw [sub_self, zero_pow (by norm_num), mul_zero,
          hPsi_zero criticalPhaseX0 ⟨le_rfl, by linarith only [hx0_hi]⟩]
      · let g_hi : ℝ → ℝ := fun s ↦ 13 * (criticalPhaseX0 - s) ^ 2 - Psi s
        have hcont_ghi : ContinuousOn g_hi (Set.Icc (criticalPhaseX0 / 2) criticalPhaseX0) :=
          (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn.sub
            (hPsi_cont.mono fun x hx ↦ ⟨by linarith only [hx0_lo, hx.1], lt_of_le_of_lt hx.2 (by linarith only [hx0_hi])⟩)
        have hanti_ghi : StrictAntiOn g_hi (Set.Icc (criticalPhaseX0 / 2) criticalPhaseX0) := by
          apply strictAntiOn_of_deriv_neg (convex_Icc (criticalPhaseX0 / 2) criticalPhaseX0) hcont_ghi
          intro s hs
          rw [interior_Icc] at hs
          have hs_int : s ∈ Set.Ioo (0 : ℝ) criticalPhaseX0 := ⟨by linarith only [hx0_lo, hs.1], hs.2⟩
          have hd_quad : HasDerivAt (fun x ↦ 13 * (criticalPhaseX0 - x) ^ 2)
              (-26 * (criticalPhaseX0 - s)) s := by
            have hd_sub : HasDerivAt (fun x ↦ criticalPhaseX0 - x) (-1) s :=
              ((hasDerivAt_const s criticalPhaseX0).sub (hasDerivAt_id s)).congr_deriv (by ring)
            exact ((hd_sub.pow 2).const_mul 13).congr_deriv (by ring)
          have hd_g : HasDerivAt g_hi (-26 * (criticalPhaseX0 - s) - Psi1 s) s :=
            hd_quad.sub (hPsi_deriv1_on s hs_int)
          rw [hd_g.deriv]
          have h25 := hPsi1_gt_neg25 s ⟨hs.1.le, hs.2⟩
          linarith only [h25, hs.2]
        have hgt := hanti_ghi ⟨hd_half, hd.2⟩ ⟨by linarith only [hx0_lo], le_rfl⟩ hlt
        have hg_x0 : g_hi criticalPhaseX0 = 0 := by
          dsimp [g_hi]; rw [hPsi_zero criticalPhaseX0 ⟨le_rfl, by linarith only [hx0_hi]⟩, sub_self]; ring
        rw [hg_x0] at hgt; dsimp [g_hi] at hgt
        have hsq_nn : 0 ≤ (criticalPhaseX0 - d) ^ 2 := sq_nonneg _
        linarith only [hgt, hsq_nn]
    · have hd_lt_half : d < criticalPhaseX0 / 2 := not_le.mp hd_half
      have hPsi_le_0 : Psi d ≤ Psi 0 := by
        rcases eq_or_lt_of_le hd.1 with rfl | hd_pos
        · exact le_rfl
        · exact (hPsi_anti ⟨le_rfl, by linarith only [hx0_lo]⟩ hd hd_pos).le
      have hdiff_gt : 29 / 2000 < criticalPhaseX0 - d := by linarith only [hx0_lo, hd_lt_half]
      have hsq_gt : (29 / 2000 : ℝ) ^ 2 < (criticalPhaseX0 - d) ^ 2 :=
        pow_lt_pow_left₀ hdiff_gt (by norm_num) (by norm_num)
      have hrat : (731 / 100000 : ℝ) < 35 * (29 / 2000 : ℝ) ^ 2 := by norm_num
      have hPsi0_ub := hPsi0_bds.2
      linarith only [hPsi_le_0, hPsi0_ub, hrat, hsq_gt]
  -- `HasDerivAt Psi 0 criticalPhaseX0` and `C¹((0, 1))`, `StrictConvexOn`, `ConvexOn`:
  have hd_Psi_x0 : HasDerivAt Psi 0 criticalPhaseX0 := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hx0_pos : 0 < criticalPhaseX0 := lt_trans (by norm_num) hx0_lo
    have hx0_lt1 : criticalPhaseX0 < 1 := lt_trans hx0_hi (by norm_num)
    set r : ℝ := min (min criticalPhaseX0 (1 - criticalPhaseX0)) (c / 35)
    have hr_pos : 0 < r := lt_min (lt_min hx0_pos (sub_pos.mpr hx0_lt1)) (by positivity)
    filter_upwards [Metric.ball_mem_nhds criticalPhaseX0 hr_pos] with x hx_ball
    rw [Metric.mem_ball, Real.dist_eq] at hx_ball
    simp only [smul_eq_mul, mul_zero, sub_zero, Real.norm_eq_abs]
    rw [hPsi_zero criticalPhaseX0 ⟨le_rfl, hx0_lt1⟩, sub_zero]
    have hx_01 : x ∈ Set.Ioo (0 : ℝ) 1 := by
      have h1 := lt_of_lt_of_le hx_ball ((min_le_left _ _).trans (min_le_left _ _))
      have h2 := lt_of_lt_of_le hx_ball ((min_le_left _ _).trans (min_le_right _ _))
      have h1a := (abs_lt.mp h1).1
      have h2b := (abs_lt.mp h2).2
      exact ⟨by linarith only [h1a], by linarith only [h2b]⟩
    have hPsi_abs : |Psi x| ≤ 35 * |x - criticalPhaseX0| ^ 2 := by
      by_cases hx_le : x ≤ criticalPhaseX0
      · have hnn : 0 ≤ Psi x := by
          rcases eq_or_lt_of_le hx_le with rfl | hlt
          · rw [hPsi_zero _ ⟨le_rfl, hx0_lt1⟩]
          · exact (hPsi_pos_ico x ⟨hx_01.1.le, hlt⟩).le
        rw [abs_of_nonneg hnn, sq_abs, show (x - criticalPhaseX0) ^ 2 = (criticalPhaseX0 - x) ^ 2 by ring]
        exact hPsi_quad_hi x ⟨hx_01.1.le, hx_le⟩
      · rw [hPsi_zero x ⟨(not_le.mp hx_le).le, hx_01.2⟩, abs_zero]
        positivity
    have hlt_c35 : |x - criticalPhaseX0| ≤ c / 35 :=
      hx_ball.le.trans (min_le_right _ _)
    calc |Psi x| ≤ 35 * |x - criticalPhaseX0| ^ 2 := hPsi_abs
      _ = (35 * |x - criticalPhaseX0|) * |x - criticalPhaseX0| := by ring
      _ ≤ (35 * (c / 35)) * |x - criticalPhaseX0| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlt_c35 (by norm_num)) (abs_nonneg _)
      _ = c * |x - criticalPhaseX0| := by ring
  have hd_Psi_all_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt Psi (if x < criticalPhaseX0 then Psi1 x else 0) x := by
    intro x hx
    by_cases hlt : x < criticalPhaseX0
    · rw [if_pos hlt]; exact hPsi_deriv1_on x ⟨hx.1, hlt⟩
    · rw [if_neg hlt]
      rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
      · exact hd_Psi_x0
      · exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds hgt hx.2] with y hy
          exact hPsi_zero y ⟨hy.1.le, hy.2⟩)
  have hDiffOn_Ioo : DifferentiableOn ℝ Psi (Set.Ioo (0 : ℝ) 1) :=
    fun x hx ↦ (hd_Psi_all_Ioo x hx).differentiableAt.differentiableWithinAt
  have hderiv_eq_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv Psi x = if x < criticalPhaseX0 then Psi1 x else 0 :=
    fun x hx ↦ (hd_Psi_all_Ioo x hx).deriv
  have hContDeriv_Ioo : ContinuousOn (deriv Psi) (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hlt : x < criticalPhaseX0
    · exact (hPsi_deriv2_on x ⟨hx.1, hlt⟩).1.continuousAt
    · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
      · rw [Metric.continuousAt_iff, hd_Psi_x0.deriv]
        intro eps heps
        obtain ⟨r1, hr1_pos, hr1⟩ := Metric.tendsto_nhdsWithin_nhds.mp hPsi1_tendsto_x0 eps heps
        set r2 : ℝ := min (min criticalPhaseX0 (1 - criticalPhaseX0)) r1
        have hr2_pos : 0 < r2 := lt_min (lt_min (lt_trans (by norm_num) hx0_lo)
          (by linarith only [hx0_hi])) hr1_pos
        refine ⟨r2, hr2_pos, fun y hy_dist ↦ ?_⟩
        have hy_01 : y ∈ Set.Ioo (0 : ℝ) 1 := by
          rw [Real.dist_eq] at hy_dist
          have h1 := lt_of_lt_of_le hy_dist ((min_le_left _ _).trans (min_le_left _ _))
          have h2 := lt_of_lt_of_le hy_dist ((min_le_left _ _).trans (min_le_right _ _))
          have h1a := (abs_lt.mp h1).1
          have h2b := (abs_lt.mp h2).2
          exact ⟨by linarith only [h1a], by linarith only [h2b]⟩
        rw [hderiv_eq_Ioo y hy_01]
        split_ifs with hy_lt
        · exact hr1 hy_lt (lt_of_lt_of_le hy_dist (min_le_right _ _))
        · rw [dist_self]; exact heps
      · exact continuousAt_const.congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds hgt hx.2] with y hy
          rw [hderiv_eq_Ioo y ⟨lt_trans (lt_trans (by norm_num) hx0_lo) hy.1, hy.2⟩,
            if_neg (not_lt.mpr hy.1.le)])
  have hContDiff1_Ioo : ContDiffOn ℝ 1 Psi (Set.Ioo (0 : ℝ) 1) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨hDiffOn_Ioo, by simp, contDiffOn_zero.mpr hContDeriv_Ioo⟩
  have hStrictMono_deriv_Ioo : StrictMonoOn (deriv Psi) (Set.Ioo (0 : ℝ) criticalPhaseX0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 criticalPhaseX0)
      (hContDeriv_Ioo.mono fun x hx ↦ ⟨hx.1, lt_trans hx.2 (lt_trans hx0_hi (by norm_num))⟩)
    intro x hx
    rw [isOpen_Ioo.interior_eq] at hx
    exact lt_trans (by norm_num : (0 : ℝ) < 8) (hPsi_deriv2_on x hx).2
  have hStrictConvex_Icc : StrictConvexOn ℝ (Set.Icc (0 : ℝ) criticalPhaseX0) Psi :=
    StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 criticalPhaseX0)
      (hPsi_cont.mono fun x hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 (lt_trans hx0_hi (by norm_num))⟩)
      (by rwa [interior_Icc])
  have hMono_deriv_Ioo : MonotoneOn (deriv Psi) (Set.Ioo (0 : ℝ) 1) := by
    intro a ha b hb hab
    rw [hderiv_eq_Ioo a ha, hderiv_eq_Ioo b hb]
    by_cases ha_lt : a < criticalPhaseX0
    · rw [if_pos ha_lt]
      by_cases hb_lt : b < criticalPhaseX0
      · rw [if_pos hb_lt]
        have h := hStrictMono_deriv_Ioo.monotoneOn ⟨ha.1, ha_lt⟩ ⟨hb.1, hb_lt⟩ hab
        rwa [hderiv_eq_Ioo a ha, if_pos ha_lt, hderiv_eq_Ioo b hb, if_pos hb_lt] at h
      · rw [if_neg hb_lt]
        have hneg := hPsi1_lt_neg8 a ⟨ha.1, ha_lt⟩
        linarith only [hneg, ha_lt]
    · rw [if_neg ha_lt, if_neg (fun hb_lt ↦ ha_lt (lt_of_le_of_lt hab hb_lt))]
  have hConvex_Ico : ConvexOn ℝ (Set.Ico (0 : ℝ) 1) Psi :=
    MonotoneOn.convexOn_of_deriv (convex_Ico 0 1) hPsi_cont
      (by rwa [interior_Ico]) (by rwa [interior_Ico])
  exact ⟨p1Inf_and_capThresholdTheta_lt_two_div_99_v15.2,
    sge1RawVariance_gt_five_quarters_v15, sge1RawVariance_gt_one_third_v15,
    hF_cont, hPsi_cont, hDiffOn_Ioo, hContDiff1_Ioo, hConvex_Ico,
    hPsi_anti, hStrictConvex_Icc, hPsi0_eq, hPsi0_bds.1, hPsi0_bds.2,
    hPsi_deriv_zero_right, hd_Psi_x0, hd_Psi_x0.deriv,
    hPsi_deriv2_on, fun d hd ↦ ⟨hPsi_quad_lo d hd, hPsi_quad_hi d hd⟩,
    hPsi_pos_ico, hPsi_zero_ge⟩

/-!
## 3. Joint 2D Sub-Gaussian, Running-Supremum `ψ₂`, and `[-T, T]²` CGF/MGF Laws (`Theorem 9.1(i)–(iii)`)
-/

private def prefixMaxSeq_v15 (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => |f 0|
  | K + 1 => max (prefixMaxSeq_v15 f K) |f (K + 1)|

private theorem prefixMaxSeq_nonneg_v15 (f : ℕ → ℝ) (K : ℕ) : 0 ≤ prefixMaxSeq_v15 f K := by
  induction K with
  | zero => exact abs_nonneg _
  | succ K ih => exact ih.trans (le_max_left _ _)

private theorem prefixMaxSeq_mono_v15 (f : ℕ → ℝ) : Monotone (prefixMaxSeq_v15 f) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

private theorem abs_le_prefixMaxSeq_v15 (f : ℕ → ℝ) {j K : ℕ} (hj : j ≤ K) :
    |f j| ≤ prefixMaxSeq_v15 f K := by
  induction K with
  | zero =>
    rcases Nat.eq_zero_of_le_zero hj with rfl
    exact le_rfl
  | succ K ih =>
    rcases Nat.of_le_succ hj with hle | rfl
    · exact (ih hle).trans (le_max_left _ _)
    · exact le_max_right _ _

private theorem prefixMaxSeq_le_of_forall_v15 (f : ℕ → ℝ) {B : ℝ} (K : ℕ)
    (h : ∀ j ≤ K, |f j| ≤ B) : prefixMaxSeq_v15 f K ≤ B := by
  induction K with
  | zero => exact h 0 le_rfl
  | succ K ih => exact max_le (ih fun j hj ↦ h j (Nat.le_succ_of_le hj)) (h (K + 1) le_rfl)

private theorem measurable_prefixMaxSeq_v15 {Ω : Type*} [MeasurableSpace Ω]
    {f : ℕ → Ω → ℝ} (hf : ∀ k, Measurable (f k)) (K : ℕ) :
    Measurable (fun ω ↦ prefixMaxSeq_v15 (fun k ↦ f k ω) K) := by
  induction K with
  | zero => exact (hf 0).abs
  | succ K ih => exact ih.max (hf (K + 1)).abs

private theorem exp_prefixMaxSeq_le_sum_excess_v15 (f : ℕ → ℝ) (s : ℝ) (K : ℕ) :
    Real.exp ((prefixMaxSeq_v15 f K) ^ 2 / s ^ 2) ≤
      (7 / 4 : ℝ) +
        ∑ k ∈ Finset.range (K + 1), max 0 (Real.exp (|f k| ^ 2 / s ^ 2) - 7 / 4) := by
  induction K with
  | zero =>
    rw [prefixMaxSeq_v15, Nat.zero_add, Finset.range_one, Finset.sum_singleton]
    linarith [le_max_right 0 (Real.exp (|f 0| ^ 2 / s ^ 2) - 7 / 4)]
  | succ K ih =>
    rw [prefixMaxSeq_v15, Finset.sum_range_succ]
    have hexp_max :
        Real.exp ((max (prefixMaxSeq_v15 f K) |f (K + 1)|) ^ 2 / s ^ 2) =
          max (Real.exp ((prefixMaxSeq_v15 f K) ^ 2 / s ^ 2))
            (Real.exp (|f (K + 1)| ^ 2 / s ^ 2)) := by
      rcases le_total (prefixMaxSeq_v15 f K) |f (K + 1)| with hle | hle
      · rw [max_eq_right hle, max_eq_right (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (prefixMaxSeq_nonneg_v15 f K) hle 2)
            (sq_nonneg s)))]
      · rw [max_eq_left hle, max_eq_left (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hle 2) (sq_nonneg s)))]
    rw [hexp_max]
    refine max_le ?_ ?_
    · linarith [le_max_left 0 (Real.exp (|f (K + 1)| ^ 2 / s ^ 2) - 7 / 4)]
    · have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (K + 1), max 0 (Real.exp (|f k| ^ 2 / s ^ 2) - 7 / 4) :=
        Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
      linarith [le_max_right 0 (Real.exp (|f (K + 1)| ^ 2 / s ^ 2) - 7 / 4)]

private theorem joint2D_cgf_bounds_v15 (r_ch r_co c_shift : ℕ → ℝ)
    {n : ℕ} (hn2 : 2 ≤ n) (s t : ℝ) :
    let X_chi : LabeledGraph n → ℝ := fun G ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_ch n) - c_shift n
    let X_zeta : LabeledGraph n → ℝ := fun G ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_co n) - c_shift n
    let meanChi : ℝ := ∫ H : LabeledGraph n, X_chi H ∂randomGraphMeasure n
    let meanZeta : ℝ := ∫ H : LabeledGraph n, X_zeta H ∂randomGraphMeasure n
    0 ≤ Real.log (∫ G : LabeledGraph n, Real.exp (s * X_chi G + t * X_zeta G) ∂randomGraphMeasure n) -
        (s * meanChi + t * meanZeta) ∧
      Real.log (∫ G : LabeledGraph n, Real.exp (s * X_chi G + t * X_zeta G) ∂randomGraphMeasure n) -
        (s * meanChi + t * meanZeta) ≤
      (|s| + |t|) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ)) := by
  intro X_chi X_zeta meanChi meanZeta
  set c : ℝ := |s| + |t|
  rcases eq_or_lt_of_le (show 0 ≤ c by positivity) with hc0 | hc_pos
  · have hs0 : s = 0 := abs_eq_zero.mp (by dsimp [c] at hc0; linarith [abs_nonneg s, abs_nonneg t])
    have ht0 : t = 0 := abs_eq_zero.mp (by dsimp [c] at hc0; linarith [abs_nonneg s, abs_nonneg t])
    dsimp [c]; subst hs0; subst ht0; simp [integral_const, probReal_univ]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    let A : LabeledGraph n → ℝ := fun G ↦
      (s * (chromaticNumberNat G : ℝ) + t * (cochromaticNumber G : ℝ)) / c
    let meanA : ℝ := ∫ H : LabeledGraph n, A H ∂randomGraphMeasure n
    have hOscA : HasVertexDeletionOscillation A (fun _ ↦ (1 : ℝ≥0)) := by
      intro i G H hGH
      change |(s * (chromaticNumberNat G : ℝ) + t * (cochromaticNumber G : ℝ)) / c -
        (s * (chromaticNumberNat H : ℝ) + t * (cochromaticNumber H : ℝ)) / c| ≤ 1
      rw [← sub_div, abs_div, abs_of_pos hc_pos, div_le_one hc_pos]
      exact linearCombination_vertexDeletion_le s t hGH
    have hmgfA : ∀ lam : ℝ,
        (∫ G : LabeledGraph n, Real.exp (lam * (A G - meanA)) ∂randomGraphMeasure n) ≤
          Real.exp (((n - 1 : ℕ) : ℝ) * lam ^ 2 / 8) := fun lam ↦ by
      simpa [meanA] using
        (randomGraph_variance_mgf_and_tails_of_const_vertexDeletionOscillation hOscA).2.1 lam
    set sc : ℝ := (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ)
    have hlin_center : ∀ G : LabeledGraph n,
        (s * X_chi G + t * X_zeta G) - (s * meanChi + t * meanZeta) =
          (sc * c) * (A G - meanA) := by
      intro G
      have hmChi : meanChi = sc * ((∫ H : LabeledGraph n, (chromaticNumberNat H : ℝ) ∂randomGraphMeasure n) - r_ch n) - c_shift n := by
        dsimp [meanChi, X_chi, sc]
        rw [integral_sub Integrable.of_finite (integrable_const _), integral_const_mul,
          integral_sub Integrable.of_finite (integrable_const _)]
        simp [integral_const, probReal_univ]
      have hmZeta : meanZeta = sc * ((∫ H : LabeledGraph n, (cochromaticNumber H : ℝ) ∂randomGraphMeasure n) - r_co n) - c_shift n := by
        dsimp [meanZeta, X_zeta, sc]
        rw [integral_sub Integrable.of_finite (integrable_const _), integral_const_mul,
          integral_sub Integrable.of_finite (integrable_const _)]
        simp [integral_const, probReal_univ]
      have hmA : meanA = (s * (∫ H : LabeledGraph n, (chromaticNumberNat H : ℝ) ∂randomGraphMeasure n) +
          t * (∫ H : LabeledGraph n, (cochromaticNumber H : ℝ) ∂randomGraphMeasure n)) / c := by
        dsimp [meanA, A]
        rw [integral_div, integral_add Integrable.of_finite Integrable.of_finite,
          integral_const_mul, integral_const_mul]
      dsimp [X_chi, X_zeta, A, sc] at hmChi hmZeta ⊢
      rw [hmChi, hmZeta, hmA]; field_simp [hc_pos.ne', hn_pos.ne']; ring
    have hpull :
        (∫ G : LabeledGraph n, Real.exp (s * X_chi G + t * X_zeta G) ∂randomGraphMeasure n) =
          Real.exp (s * meanChi + t * meanZeta) *
            ∫ G : LabeledGraph n, Real.exp ((sc * c) * (A G - meanA)) ∂randomGraphMeasure n := by
      have hcongr : ∀ G : LabeledGraph n,
          Real.exp (s * X_chi G + t * X_zeta G) =
            Real.exp (s * meanChi + t * meanZeta) * Real.exp ((sc * c) * (A G - meanA)) := fun G ↦ by
        rw [← Real.exp_add]; congr 1; linarith [hlin_center G]
      simp_rw [hcongr]; exact integral_const_mul _ _
    have hcenter_ge1 :
        1 ≤ ∫ G : LabeledGraph n, Real.exp ((sc * c) * (A G - meanA)) ∂randomGraphMeasure n := by
      have hpt : ∀ G : LabeledGraph n,
          1 + (sc * c) * (A G - meanA) ≤ Real.exp ((sc * c) * (A G - meanA)) :=
        fun G ↦ by linarith [Real.add_one_le_exp ((sc * c) * (A G - meanA))]
      have hint := integral_mono (μ := randomGraphMeasure n) Integrable.of_finite Integrable.of_finite hpt
      have hlhs : (∫ G : LabeledGraph n, (1 + (sc * c) * (A G - meanA)) ∂randomGraphMeasure n) = 1 := by
        rw [integral_add (integrable_const _) Integrable.of_finite, integral_const_mul,
          integral_sub Integrable.of_finite (integrable_const _)]
        simp [integral_const, probReal_univ, meanA]
      linarith
    have hcenter_pos : 0 < ∫ G : LabeledGraph n, Real.exp ((sc * c) * (A G - meanA)) ∂randomGraphMeasure n :=
      lt_of_lt_of_le zero_lt_one hcenter_ge1
    rw [hpull, Real.log_mul (Real.exp_pos _).ne' hcenter_pos.ne', Real.log_exp,
      show s * meanChi + t * meanZeta +
        Real.log (∫ G, Real.exp ((sc * c) * (A G - meanA)) ∂randomGraphMeasure n) -
        (s * meanChi + t * meanZeta) =
        Real.log (∫ G, Real.exp ((sc * c) * (A G - meanA)) ∂randomGraphMeasure n) by ring]
    refine ⟨Real.log_nonneg hcenter_ge1, ?_⟩
    refine ((Real.log_le_log hcenter_pos (hmgfA (sc * c))).trans_eq (Real.log_exp _)).trans ?_
    calc ((n - 1 : ℕ) : ℝ) * (sc * c) ^ 2 / 8
        ≤ (n : ℝ) * (sc * c) ^ 2 / 8 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn1_le (sq_nonneg _)) (by norm_num)
      _ = c ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ)) := by
          dsimp [sc]; field_simp [hn_pos.ne']

private theorem joint2D_maxCenter_psi2_v15 (r_ch r_co c_shift : ℕ → ℝ)
    {n : ℕ} (hn2 : 2 ≤ n) :
    let X_chi : LabeledGraph n → ℝ := fun G ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((chromaticNumberNat G : ℝ) - r_ch n) - c_shift n
    let X_zeta : LabeledGraph n → ℝ := fun G ↦
      (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * ((cochromaticNumber G : ℝ) - r_co n) - c_shift n
    let meanChi : ℝ := ∫ H : LabeledGraph n, X_chi H ∂randomGraphMeasure n
    let meanZeta : ℝ := ∫ H : LabeledGraph n, X_zeta H ∂randomGraphMeasure n
    let M_c : LabeledGraph n → ℝ := fun G ↦ max |X_chi G - meanChi| |X_zeta G - meanZeta|
    let S_Mc : Set ℝ := {s : ℝ | 0 < s ∧
      (∫ G : LabeledGraph n, Real.exp ((M_c G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
    S_Mc.Nonempty ∧ BddBelow S_Mc ∧
      sInf S_Mc ≤ Real.sqrt 2 * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) := by
  intro X_chi X_zeta meanChi meanZeta M_c S_Mc
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn1
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hlb_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos one_lt_two hn1
  set s0 : ℝ := Real.sqrt 2 * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)
  have hs0_pos : 0 < s0 := div_pos (mul_pos (Real.sqrt_pos.mpr two_pos) (pow_pos hlb_pos 3))
    (Real.sqrt_pos.mpr hn_pos)
  have hs0_sq : s0 ^ 2 = 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (n : ℝ) := by
    dsimp [s0]; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hn_pos.le]; ring
  have hthree_halves : ((1 : ℝ) - 2 * (1 / 8 : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ 3 / 2 := by
    have hrpow_pos : 0 < ((1 : ℝ) - 2 * (1 / 8 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hsq : (((1 : ℝ) - 2 * (1 / 8 : ℝ)) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) hsq
  set σ : ℝ := Real.sqrt ((n - 1 : ℕ) : ℝ) / 2
  have hσ_pos : 0 < σ := div_pos (Real.sqrt_pos.mpr hn1_pos) two_pos
  have hσ_sq : σ ^ 2 = ((n - 1 : ℕ) : ℝ) / 4 := by
    dsimp [σ]; rw [div_pow, Real.sq_sqrt hn1_pos.le]; ring
  set sc : ℝ := (Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ)
  -- Bound `(∫ exp((X_chi - meanChi)² / s₀²)) ≤ 3 / 2` and similarly for `X_zeta`:
  have hsq_bound : ∀ (A_nat : LabeledGraph n → ℕ)
      (hOsc : HasVertexDeletionOscillation (fun G : LabeledGraph n ↦ (A_nat G : ℝ)) (fun _ ↦ (1 : ℝ≥0)))
      (r_v : ℝ),
      let X : LabeledGraph n → ℝ := fun G ↦ sc * ((A_nat G : ℝ) - r_v) - c_shift n
      let meanX : ℝ := ∫ H : LabeledGraph n, X H ∂randomGraphMeasure n
      (∫ G : LabeledGraph n, Real.exp ((X G - meanX) ^ 2 / s0 ^ 2) ∂randomGraphMeasure n) ≤ 3 / 2 := by
    intro A_nat hOsc r_v X meanX
    let meanA : ℝ := ∫ H : LabeledGraph n, (A_nat H : ℝ) ∂randomGraphMeasure n
    have hcenter : ∀ G : LabeledGraph n, X G - meanX = sc * ((A_nat G : ℝ) - meanA) := by
      intro G
      have hm : meanX = sc * (meanA - r_v) - c_shift n := by
        dsimp [meanX, X]
        rw [integral_sub Integrable.of_finite (integrable_const _), integral_const_mul,
          integral_sub Integrable.of_finite (integrable_const _)]
        simp [integral_const, probReal_univ, meanA]
      dsimp [X]; rw [hm]; ring
    have hmgf' : ∀ lam : ℝ,
        (∫ G : LabeledGraph n, Real.exp (lam * ((A_nat G : ℝ) - meanA)) ∂randomGraphMeasure n) ≤
          Real.exp (σ ^ 2 * lam ^ 2 / 2) := by
      intro lam
      have h0 : (∫ G : LabeledGraph n, Real.exp (lam * ((A_nat G : ℝ) - meanA)) ∂randomGraphMeasure n) ≤
          Real.exp (((n - 1 : ℕ) : ℝ) * lam ^ 2 / 8) := by
        simpa [meanA] using
          (randomGraph_variance_mgf_and_tails_of_const_vertexDeletionOscillation hOsc).2.1 lam
      exact h0.trans_eq (by congr 1; rw [hσ_sq]; ring)
    have h18 := fintype_sqExpMoment_le_of_subgaussian_mgf_v15 (randomGraphMeasure n) hσ_pos hmgf'
      (show (1 / 8 : ℝ) ∈ Set.Ico (0 : ℝ) (1 / 2) by constructor <;> norm_num)
    refine (integral_mono Integrable.of_finite Integrable.of_finite fun G ↦ ?_).trans
      (h18.trans hthree_halves)
    dsimp only; apply Real.exp_le_exp.mpr
    have hid : (X G - meanX) ^ 2 / s0 ^ 2 = ((A_nat G : ℝ) - meanA) ^ 2 / (2 * (n : ℝ)) := by
      rw [hcenter G, hs0_sq]; dsimp [sc]; field_simp [hn_pos.ne', hlb_pos.ne']
    have hrhs : (1 / 8 : ℝ) * ((A_nat G : ℝ) - meanA) ^ 2 / σ ^ 2 =
        ((A_nat G : ℝ) - meanA) ^ 2 / (2 * ((n - 1 : ℕ) : ℝ)) := by
      rw [hσ_sq]; field_simp [hn1_pos.ne']; ring
    rw [hid, hrhs]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hsq_chi := hsq_bound chromaticNumberNat
    (chromaticNumberNat_hasVertexDeletionOscillation n) (r_ch n)
  have hsq_zeta := hsq_bound cochromaticNumber
    (cochromaticNumber_hasVertexDeletionOscillation n) (r_co n)
  have hpt : ∀ G : LabeledGraph n,
      Real.exp ((M_c G) ^ 2 / s0 ^ 2) ≤
        Real.exp ((X_chi G - meanChi) ^ 2 / s0 ^ 2) +
          Real.exp ((X_zeta G - meanZeta) ^ 2 / s0 ^ 2) - 1 := by
    intro G
    dsimp [M_c]
    rcases le_total |X_chi G - meanChi| |X_zeta G - meanZeta| with hle | hle
    · rw [max_eq_right hle, sq_abs]
      have h1 : 1 ≤ Real.exp ((X_chi G - meanChi) ^ 2 / s0 ^ 2) :=
        Real.one_le_exp (by positivity)
      linarith
    · rw [max_eq_left hle, sq_abs]
      have h1 : 1 ≤ Real.exp ((X_zeta G - meanZeta) ^ 2 / s0 ^ 2) :=
        Real.one_le_exp (by positivity)
      linarith
  have hint_le2 : (∫ G : LabeledGraph n, Real.exp ((M_c G) ^ 2 / s0 ^ 2) ∂randomGraphMeasure n) ≤ 2 := by
    have hi := integral_mono (μ := randomGraphMeasure n) Integrable.of_finite Integrable.of_finite hpt
    rw [integral_sub (Integrable.of_finite.add Integrable.of_finite) (integrable_const 1),
      integral_add Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
      one_smul] at hi
    dsimp [X_chi, X_zeta, meanChi, meanZeta, sc] at hsq_chi hsq_zeta hi
    linarith
  have hs0_mem : s0 ∈ S_Mc := ⟨hs0_pos, hint_le2⟩
  have hbdd : BddBelow S_Mc := ⟨0, fun s hs ↦ hs.1.le⟩
  exact ⟨⟨s0, hs0_mem⟩, hbdd, csInf_le hbdd hs0_mem⟩

private theorem oscillationOne_marginal_excess_le_v15
    {n m : ℕ}
    (A_nat : LabeledGraph m → ℕ)
    (hOsc : HasVertexDeletionOscillation (fun G : LabeledGraph m ↦ (A_nat G : ℝ))
      (fun _ ↦ (1 : ℝ≥0)))
    (r_m c_m : ℝ)
    (hn12 : Real.exp 12 ≤ (n : ℝ)) (hnm : n ≤ m) :
    let X : LabeledGraph m → ℝ := fun H ↦
      (Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ) * ((A_nat H : ℝ) - r_m) - c_m
    let meanX : ℝ := ∫ H : LabeledGraph m, X H ∂randomGraphMeasure m
    let s_n : ℝ := 2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
    (∫ H : LabeledGraph m, max 0 (Real.exp ((X H - meanX) ^ 2 / s_n ^ 2) - 7 / 4)
        ∂randomGraphMeasure m) ≤
      (2 / 81 : ℝ) * (n : ℝ) / (m : ℝ) ^ 2 := by
  intro X meanX s_n
  have hexp12_gt2 : (2 : ℝ) < Real.exp 12 :=
    lt_trans (lt_trans (by norm_num) Real.exp_one_gt_d9) (Real.exp_lt_exp.mpr (by norm_num))
  have hn_gt2 : (2 : ℝ) < (n : ℝ) := lt_of_lt_of_le hexp12_gt2 hn12
  have hn_lt : 2 < n := by exact_mod_cast hn_gt2
  have hn2 : 2 ≤ n := hn_lt.le
  have hm2 : 2 ≤ m := le_trans hn2 hnm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm_cast : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hn_pos hnm_cast
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
  have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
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
  -- Monotonicity of `√x / (log x)⁶` on `[e¹², ∞)`:
  have hmono : Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 6 ≤
      Real.sqrt (m : ℝ) / (Real.log (m : ℝ)) ^ 6 := by
    have hcont : ContinuousOn (fun x : ℝ ↦ Real.sqrt x / (Real.log x) ^ 6) (Set.Ici (Real.exp 12)) := by
      refine Real.continuous_sqrt.continuousOn.div
        ((Real.continuousOn_log.mono fun x hx ↦ (lt_of_lt_of_le (Real.exp_pos 12) hx).ne').pow 6) ?_
      intro x hx
      have hl : (12 : ℝ) ≤ Real.log x := by
        have h := Real.log_le_log (Real.exp_pos 12) hx; rwa [Real.log_exp] at h
      exact pow_ne_zero 6 (by linarith)
    have hderiv : ∀ x > Real.exp 12,
        HasDerivAt (fun y : ℝ ↦ Real.sqrt y / (Real.log y) ^ 6)
          (((1 / (2 * Real.sqrt x)) * (Real.log x) ^ 6 -
              Real.sqrt x * (((6 : ℕ) * (Real.log x) ^ (6 - 1)) * x⁻¹)) /
            ((Real.log x) ^ 6) ^ 2) x := fun x hx ↦ by
      have hx_pos : 0 < x := lt_trans (Real.exp_pos 12) hx
      have hl : 12 < Real.log x := by
        have h := Real.log_lt_log (Real.exp_pos 12) hx; rwa [Real.log_exp] at h
      exact (Real.hasDerivAt_sqrt hx_pos.ne').div
        ((Real.hasDerivAt_log hx_pos.ne').pow 6) (pow_pos (by linarith) 6).ne'
    exact monotoneOn_of_deriv_nonneg (convex_Ici (Real.exp 12)) hcont
      (fun x hx ↦ by rw [interior_Ici] at hx; exact (hderiv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Ici] at hx
        have hx_pos : 0 < x := lt_trans (Real.exp_pos 12) hx
        have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
        have hl : 12 < Real.log x := by
          have h := Real.log_lt_log (Real.exp_pos 12) hx; rwa [Real.log_exp] at h
        rw [(hderiv x hx).deriv]
        have hnum : (1 / (2 * Real.sqrt x)) * (Real.log x) ^ 6 -
            Real.sqrt x * (((6 : ℕ) * (Real.log x) ^ (6 - 1)) * x⁻¹) =
            ((Real.log x) ^ 5 * (Real.log x - 12)) / (2 * Real.sqrt x) := by
          push_cast; field_simp [hsx_pos.ne', hx_pos.ne']; rw [Real.sq_sqrt hx_pos.le]; ring
        rw [hnum]
        exact div_nonneg (div_nonneg (mul_nonneg (pow_nonneg (by linarith) 5) (by linarith))
          (by positivity)) (sq_nonneg _))
      hn12 (hn12.trans hnm_cast) hnm_cast
  set a_m : ℝ := 2 * s_n ^ 2 * (m : ℝ) / (Real.logb 2 (m : ℝ)) ^ 6
  have hs_sq : s_n ^ 2 = 4 * (Real.logb 2 (n : ℝ)) ^ 6 * (Real.log (n : ℝ) / (n : ℝ)) := by
    dsimp [s_n]; rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hLn_pos.le hn_pos.le)]; ring
  have ha_eq :
      a_m = 8 * Real.log (n : ℝ) *
        (((Real.log (n : ℝ)) ^ 6 / (n : ℝ)) * ((m : ℝ) / (Real.log (m : ℝ)) ^ 6)) := by
    dsimp [a_m]; rw [hs_sq, Real.logb, Real.logb, div_pow, div_pow]
    field_simp [hn_pos.ne', hLm_pos.ne', hq_pos.ne']; ring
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
    have h1 := (mul_le_mul_of_nonneg_left hsqrt_ge1 (by positivity : 0 ≤ 8 * Real.log (n : ℝ))).trans ha_ge
    linarith
  have ha_pos : 0 < a_m := by linarith
  have hexp1 : Real.exp (-(a_m / 8)) ≤ (n : ℝ)⁻¹ := by
    have h1 := (mul_le_mul_of_nonneg_left hsqrt_ge1 (by positivity : 0 ≤ 8 * Real.log (n : ℝ))).trans ha_ge
    calc Real.exp (-(a_m / 8))
        ≤ Real.exp (-Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (n : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hn_pos]
  have hexp2 : Real.exp (-(a_m / 8)) ≤ (1 / 81 : ℝ) * (n : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
    have h1 : (a_m / 8) / 4 ≤ Real.exp ((a_m / 8) / 4) := by linarith [Real.add_one_le_exp ((a_m / 8) / 4)]
    have hpow : ((a_m / 8) / 4) ^ 4 ≤ Real.exp (a_m / 8) :=
      (pow_le_pow_left₀ (by positivity) h1 4).trans_eq
        ((Real.exp_nat_mul _ 4).symm.trans (by push_cast; congr 1; ring))
    have h256 : Real.exp (-(a_m / 8)) ≤ 256 / (a_m / 8) ^ 4 := by
      rw [le_div_iff₀ (pow_pos (by positivity) 4)]
      have hm : ((a_m / 8) / 4) ^ 4 * Real.exp (-(a_m / 8)) ≤ 1 := by
        calc ((a_m / 8) / 4) ^ 4 * Real.exp (-(a_m / 8))
            ≤ Real.exp (a_m / 8) * Real.exp (-(a_m / 8)) :=
              mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [show ((a_m / 8) / 4) ^ 4 = (a_m / 8) ^ 4 / 256 by ring] at hm
      linarith only [hm]
    have ha8_12 : 12 * Real.sqrt ((m : ℝ) / (n : ℝ)) ≤ a_m / 8 := by
      have hm := mul_le_mul_of_nonneg_right hLn12 (Real.sqrt_nonneg ((m : ℝ) / (n : ℝ)))
      linarith
    have hpow4 : 20736 * ((m : ℝ) / (n : ℝ)) ^ 2 ≤ (a_m / 8) ^ 4 := by
      have hsq_r : (Real.sqrt ((m : ℝ) / (n : ℝ))) ^ 4 = ((m : ℝ) / (n : ℝ)) ^ 2 := by
        calc (Real.sqrt ((m : ℝ) / (n : ℝ))) ^ 4
            = ((Real.sqrt ((m : ℝ) / (n : ℝ))) ^ 2) ^ 2 := by ring
          _ = ((m : ℝ) / (n : ℝ)) ^ 2 := by rw [Real.sq_sqrt (div_nonneg hm_pos.le hn_pos.le)]
      calc 20736 * ((m : ℝ) / (n : ℝ)) ^ 2
          = (12 * Real.sqrt ((m : ℝ) / (n : ℝ))) ^ 4 := by rw [mul_pow, hsq_r]; norm_num
        _ ≤ (a_m / 8) ^ 4 := pow_le_pow_left₀ (by positivity) ha8_12 4
    exact h256.trans ((div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow4).trans_eq
      (by field_simp [hn_pos.ne', hm_pos.ne']; ring))
  have hdecay : 2 * Real.exp (-a_m / 4) ≤ (2 / 81 : ℝ) * (n : ℝ) / (m : ℝ) ^ 2 := by
    rw [show Real.exp (-a_m / 4) = Real.exp (-(a_m / 8)) * Real.exp (-(a_m / 8)) by
      rw [← Real.exp_add]; exact congrArg Real.exp (by ring)]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul hexp1 hexp2 (Real.exp_pos _).le (inv_nonneg.mpr hn_pos.le)) zero_le_two).trans_eq
      (by field_simp [hn_pos.ne', hm_pos.ne'])
  -- Oscillation-`1` tail and square-exponential moment on `LabeledGraph m`:
  let meanA : ℝ := ∫ H : LabeledGraph m, (A_nat H : ℝ) ∂randomGraphMeasure m
  set sc : ℝ := (Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ)
  have hsc_pos : 0 < sc := div_pos (pow_pos hlbm_pos 3) hm_pos
  have hX_center : ∀ H : LabeledGraph m, X H - meanX = sc * ((A_nat H : ℝ) - meanA) := by
    intro H
    have hm : meanX = sc * (meanA - r_m) - c_m := by
      dsimp [meanX, X, sc]
      rw [integral_sub Integrable.of_finite (integrable_const _), integral_const_mul,
        integral_sub Integrable.of_finite (integrable_const _)]
      simp [integral_const, probReal_univ, meanA]
    dsimp [X, sc]; rw [hm]; ring
  let u_m : LabeledGraph m → ℝ := fun H ↦ Real.exp ((X H - meanX) ^ 2 / s_n ^ 2)
  have hlog74_gt_half : (1 / 2 : ℝ) < Real.log (7 / 4) := by
    have hexp_lt : Real.exp 1 < (7 / 4 : ℝ) ^ (2 : ℕ) :=
      lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog := Real.log_lt_log (Real.exp_pos 1) hexp_lt
    rw [Real.log_exp, Real.log_pow] at hlog; push_cast at hlog; linarith
  have hprob_le : (randomGraphMeasure m).real {H : LabeledGraph m | (7 / 4 : ℝ) < u_m H} ≤
      2 * Real.exp (-a_m / 2) := by
    set u_thr : ℝ := s_n * Real.sqrt (Real.log (7 / 4))
    have hu_nn : 0 ≤ u_thr := mul_nonneg hs_pos.le (Real.sqrt_nonneg _)
    have hsub : {H : LabeledGraph m | (7 / 4 : ℝ) < u_m H} ⊆
        {H : LabeledGraph m | u_thr / sc ≤ |(A_nat H : ℝ) - meanA|} := by
      intro H hH
      rw [Set.mem_setOf_eq] at hH ⊢
      have hlog_lt := Real.log_lt_log (by norm_num) hH
      dsimp [u_m] at hlog_lt; rw [Real.log_exp] at hlog_lt
      have hsq : u_thr ^ 2 ≤ |X H - meanX| ^ 2 := by
        dsimp [u_thr]
        rw [mul_pow, Real.sq_sqrt (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hlog74_gt_half).le, sq_abs]
        exact ((lt_div_iff₀' (sq_pos_of_pos hs_pos)).mp hlog_lt).le
      have hx_ge := le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (abs_nonneg _) hsq
      rw [hX_center H, abs_mul, abs_of_pos hsc_pos] at hx_ge
      rwa [div_le_iff₀' hsc_pos]
    have htailA : (randomGraphMeasure m).real
        {H : LabeledGraph m | u_thr / sc ≤ |(A_nat H : ℝ) - meanA|} ≤
        2 * Real.exp (-2 * (u_thr / sc) ^ 2 / ((m - 1 : ℕ) : ℝ)) := by
      simpa [meanA] using
        ((randomGraph_variance_mgf_and_tails_of_const_vertexDeletionOscillation hOsc).2.2
          hm2 zero_lt_one (div_nonneg hu_nn hsc_pos.le)).2.2
    refine (measureReal_mono hsub).trans (htailA.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two))
    have hden : 2 * (u_thr / sc) ^ 2 / (m : ℝ) ≤ 2 * (u_thr / sc) ^ 2 / ((m - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hm1_pos hm1_le
    have hid : 2 * (u_thr / sc) ^ 2 / (m : ℝ) = a_m * Real.log (7 / 4) := by
      have hsq74 : (Real.sqrt (Real.log (7 / 4))) ^ 2 = Real.log (7 / 4) :=
        Real.sq_sqrt (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hlog74_gt_half).le
      dsimp only [u_thr, sc, a_m]
      rw [div_pow, mul_pow, hsq74]
      field_simp [hm_pos.ne', hlbm_pos.ne']
    have ha_half : a_m / 2 ≤ a_m * Real.log (7 / 4) := by nlinarith only [ha_pos, hlog74_gt_half]
    rw [show -2 * (u_thr / sc) ^ 2 / ((m - 1 : ℕ) : ℝ) = -(2 * (u_thr / sc) ^ 2 / ((m - 1 : ℕ) : ℝ)) by ring,
      show -a_m / 2 = -(a_m / 2) by ring]
    linarith only [hden, hid, ha_half]
  have hint_sq_le : (∫ H : LabeledGraph m, (u_m H) ^ 2 ∂randomGraphMeasure m) ≤ 2 := by
    set σ : ℝ := Real.sqrt ((m - 1 : ℕ) : ℝ) / 2
    have hσ_pos : 0 < σ := div_pos (Real.sqrt_pos.mpr hm1_pos) two_pos
    have hσ_sq : σ ^ 2 = ((m - 1 : ℕ) : ℝ) / 4 := by
      dsimp [σ]; rw [div_pow, Real.sq_sqrt hm1_pos.le]; ring
    have hmgf' : ∀ lam : ℝ,
        (∫ H : LabeledGraph m, Real.exp (lam * ((A_nat H : ℝ) - meanA)) ∂randomGraphMeasure m) ≤
          Real.exp (σ ^ 2 * lam ^ 2 / 2) := by
      intro lam
      have h0 : (∫ H : LabeledGraph m, Real.exp (lam * ((A_nat H : ℝ) - meanA)) ∂randomGraphMeasure m) ≤
          Real.exp (((m - 1 : ℕ) : ℝ) * lam ^ 2 / 8) := by
        simpa [meanA] using
          (randomGraph_variance_mgf_and_tails_of_const_vertexDeletionOscillation hOsc).2.1 lam
      exact h0.trans_eq (by congr 1; rw [hσ_sq]; ring)
    have h38 := fintype_sqExpMoment_le_of_subgaussian_mgf_v15 (randomGraphMeasure m) hσ_pos hmgf'
      (show (3 / 8 : ℝ) ∈ Set.Ico (0 : ℝ) (1 / 2) by constructor <;> norm_num)
    have htwo : ((1 : ℝ) - 2 * (3 / 8 : ℝ)) ^ (-(1 / 2 : ℝ)) = 2 := by
      rw [show (1 : ℝ) - 2 * (3 / 8 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
        ← Real.rpow_mul two_pos.le]; norm_num
    rw [htwo] at h38
    refine (integral_mono Integrable.of_finite Integrable.of_finite fun H ↦ ?_).trans h38
    dsimp only [u_m]
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
    have hid : ((2 : ℕ) : ℝ) * ((X H - meanX) ^ 2 / s_n ^ 2) =
        (4 / a_m) * ((A_nat H : ℝ) - meanA) ^ 2 / (m : ℝ) := by
      push_cast; rw [hX_center H]; dsimp [a_m, sc]
      field_simp [hs_pos.ne', hm_pos.ne', hlbm_pos.ne']; ring
    have hrhs : (3 / 8 : ℝ) * ((A_nat H : ℝ) - meanA) ^ 2 / σ ^ 2 =
        (3 / 2 : ℝ) * ((A_nat H : ℝ) - meanA) ^ 2 / ((m - 1 : ℕ) : ℝ) := by
      rw [hσ_sq]; field_simp [hm1_pos.ne']; ring
    rw [hid, hrhs]
    have hcoef : 4 / a_m ≤ 3 / 2 := by rw [div_le_iff₀ ha_pos]; linarith
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)) hm_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hm1_pos hm1_le)
  -- Cauchy–Schwarz on `w H * max 0 (u_m H - 7/4)`:
  let w : LabeledGraph m → ℝ := fun H ↦ (randomGraphMeasure m).real {H}
  let ind : LabeledGraph m → ℝ := fun H ↦ if (7 / 4 : ℝ) < u_m H then 1 else 0
  have hw_nn : ∀ H, 0 ≤ w H := fun _ ↦ measureReal_nonneg
  have hmax_le : ∀ H : LabeledGraph m,
      w H * max 0 (u_m H - 7 / 4) ≤ (Real.sqrt (w H) * ind H) * (Real.sqrt (w H) * u_m H) := by
    intro H
    have h1 : (Real.sqrt (w H) * ind H) * (Real.sqrt (w H) * u_m H) = w H * (ind H * u_m H) := by
      calc (Real.sqrt (w H) * ind H) * (Real.sqrt (w H) * u_m H)
          = (Real.sqrt (w H) * Real.sqrt (w H)) * (ind H * u_m H) := by ring
        _ = w H * (ind H * u_m H) := by rw [Real.mul_self_sqrt (hw_nn H)]
    rw [h1]; apply mul_le_mul_of_nonneg_left _ (hw_nn H); dsimp [ind]
    split_ifs with hgt
    · rw [one_mul, max_eq_right (by linarith only [hgt])]; linarith
    · rw [zero_mul, max_eq_left (by linarith only [hgt])]
  have hint_lhs :
      (∫ H : LabeledGraph m, max 0 (u_m H - 7 / 4) ∂randomGraphMeasure m) =
        ∑ H : LabeledGraph m, w H * max 0 (u_m H - 7 / 4) := by
    rw [integral_fintype Integrable.of_finite]; simp_rw [smul_eq_mul, w]
  have hsum_ind :
      (∑ H : LabeledGraph m, (Real.sqrt (w H) * ind H) ^ 2) =
        (randomGraphMeasure m).real {H : LabeledGraph m | (7 / 4 : ℝ) < u_m H} := by
    let E_ind : Set (LabeledGraph m) := {H' : LabeledGraph m | (7 / 4 : ℝ) < u_m H'}
    have hpt_i : ∀ H : LabeledGraph m,
        (Real.sqrt (w H) * ind H) ^ 2 = w H * E_ind.indicator (fun _ ↦ (1 : ℝ)) H := by
      intro H; rw [mul_pow, Real.sq_sqrt (hw_nn H)]; dsimp [ind]
      by_cases hgt : (7 / 4 : ℝ) < u_m H
      · have hm_in : H ∈ E_ind := hgt; rw [if_pos hgt, Set.indicator_of_mem hm_in]; ring
      · have hm_not : H ∉ E_ind := hgt; rw [if_neg hgt, Set.indicator_of_notMem hm_not]; ring
    simp_rw [hpt_i]
    have hi : (∑ H : LabeledGraph m, w H * E_ind.indicator (fun _ ↦ (1 : ℝ)) H) =
        ∫ H : LabeledGraph m, E_ind.indicator (fun _ ↦ (1 : ℝ)) H ∂randomGraphMeasure m := by
      rw [integral_fintype Integrable.of_finite]; simp_rw [smul_eq_mul, w]
    rw [hi, integral_indicator_const _ (Set.toFinite E_ind).measurableSet, smul_eq_mul, mul_one]
  have hsum_u2 :
      (∑ H : LabeledGraph m, (Real.sqrt (w H) * u_m H) ^ 2) =
        ∫ H : LabeledGraph m, (u_m H) ^ 2 ∂randomGraphMeasure m := by
    rw [integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun H _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_nn H), smul_eq_mul]
  have hint_nn : 0 ≤ ∫ H : LabeledGraph m, max 0 (u_m H - 7 / 4) ∂randomGraphMeasure m :=
    integral_nonneg fun _ ↦ le_max_left 0 _
  have hcs_sq :
      (∫ H : LabeledGraph m, max 0 (u_m H - 7 / 4) ∂randomGraphMeasure m) ^ 2 ≤
        (2 * Real.exp (-a_m / 4)) ^ 2 := by
    have hle1 : (∫ H : LabeledGraph m, max 0 (u_m H - 7 / 4) ∂randomGraphMeasure m) ≤
        ∑ H : LabeledGraph m, (Real.sqrt (w H) * ind H) * (Real.sqrt (w H) * u_m H) := by
      rw [hint_lhs]; exact Finset.sum_le_sum fun H _ ↦ hmax_le H
    have hexp_sq : (2 * Real.exp (-a_m / 2)) * 2 = (2 * Real.exp (-a_m / 4)) ^ 2 := by
      have he : Real.exp (-a_m / 2) = Real.exp (-a_m / 4) * Real.exp (-a_m / 4) := by
        rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
      rw [he]; ring
    calc (∫ H : LabeledGraph m, max 0 (u_m H - 7 / 4) ∂randomGraphMeasure m) ^ 2
        ≤ _ := pow_le_pow_left₀ hint_nn hle1 2
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = ((randomGraphMeasure m).real {H : LabeledGraph m | (7 / 4 : ℝ) < u_m H}) *
            (∫ H : LabeledGraph m, (u_m H) ^ 2 ∂randomGraphMeasure m) := by rw [hsum_ind, hsum_u2]
      _ ≤ (2 * Real.exp (-a_m / 2)) * 2 :=
          mul_le_mul hprob_le hint_sq_le (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      _ = (2 * Real.exp (-a_m / 4)) ^ 2 := hexp_sq
  exact (le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hcs_sq).trans hdecay

private theorem sum_inv_sq_range_le_two_div_v15 {n : ℕ} (hn2 : 2 ≤ n) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), (1 / ((n + k : ℕ) : ℝ) ^ 2)) ≤ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hterm : ∀ k : ℕ,
      1 / ((n + k : ℕ) : ℝ) ^ 2 ≤ 1 / ((n + k - 1 : ℕ) : ℝ) - 1 / ((n + k : ℕ) : ℝ) := by
    intro k
    set m : ℕ := n + k
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by dsimp [m]; omega)
    have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by dsimp [m]; omega : 1 ≤ m), Nat.cast_one]
    rw [show 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) = 1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ)) by
      field_simp [hm1_pos.ne', hm_pos.ne']; rw [hm1_eq]; ring]
    refine div_le_div_of_nonneg_left zero_le_one (mul_pos hm1_pos hm_pos) ?_
    rw [hm1_eq]; nlinarith
  let g : ℕ → ℝ := fun k ↦ 1 / ((n - 1 + k : ℕ) : ℝ)
  have htel :
      (∑ k ∈ Finset.range (K + 1), (1 / ((n + k - 1 : ℕ) : ℝ) - 1 / ((n + k : ℕ) : ℝ))) =
        1 / ((n - 1 : ℕ) : ℝ) - 1 / ((n + K : ℕ) : ℝ) := by
    have hcongr : ∀ k : ℕ,
        1 / ((n + k - 1 : ℕ) : ℝ) - 1 / ((n + k : ℕ) : ℝ) = g k - g (k + 1) := fun k ↦ by
      dsimp [g]; rw [show n + k - 1 = n - 1 + k by omega, show n + k = n - 1 + (k + 1) by omega]
    simp_rw [hcongr]
    simpa only [g, Nat.add_zero, show n - 1 + (K + 1) = n + K by omega] using
      Finset.sum_range_sub' g (K + 1)
  calc (∑ k ∈ Finset.range (K + 1), (1 / ((n + k : ℕ) : ℝ) ^ 2))
      ≤ _ := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 1 / ((n - 1 : ℕ) : ℝ) - 1 / ((n + K : ℕ) : ℝ) := htel
    _ ≤ 1 / ((n - 1 : ℕ) : ℝ) := by linarith [show 0 ≤ 1 / ((n + K : ℕ) : ℝ) by positivity]
    _ ≤ 2 / (n : ℝ) := by
        rw [div_le_div_iff₀ hn1_pos hn_pos, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith

private theorem joint2D_coupling_supMaxCenter_psi2_v15.{u}
    (r_ch r_co c_shift : ℕ → ℝ)
    {Ω : Type u} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (G : ∀ m : ℕ, Ω → LabeledGraph m)
    (hMarg : ∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m)
    (hBddChi : ∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
      let X_chi : ∀ m : ℕ, LabeledGraph m → ℝ := fun m H ↦
        (Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ) * ((chromaticNumberNat H : ℝ) - r_ch m) - c_shift m
      let meanChi : ℕ → ℝ := fun m ↦ ∫ H : LabeledGraph m, X_chi m H ∂randomGraphMeasure m
      (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X_chi m.1 (G m.1 ω) - meanChi m.1|)) ∧
        AEStronglyMeasurable (fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X_chi m.1 (G m.1 ω) - meanChi m.1|) ℙ)
    (hBddZeta : ∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
      let X_zeta : ∀ m : ℕ, LabeledGraph m → ℝ := fun m H ↦
        (Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ) * ((cochromaticNumber H : ℝ) - r_co m) - c_shift m
      let meanZeta : ℕ → ℝ := fun m ↦ ∫ H : LabeledGraph m, X_zeta m H ∂randomGraphMeasure m
      (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X_zeta m.1 (G m.1 ω) - meanZeta m.1|)) ∧
        AEStronglyMeasurable (fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X_zeta m.1 (G m.1 ω) - meanZeta m.1|) ℙ)
    {n : ℕ} (hn12 : Real.exp 12 ≤ (n : ℝ)) :
    let X_chi : ∀ m : ℕ, LabeledGraph m → ℝ := fun m H ↦
      (Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ) * ((chromaticNumberNat H : ℝ) - r_ch m) - c_shift m
    let X_zeta : ∀ m : ℕ, LabeledGraph m → ℝ := fun m H ↦
      (Real.logb 2 (m : ℝ)) ^ 3 / (m : ℝ) * ((cochromaticNumber H : ℝ) - r_co m) - c_shift m
    let meanChi : ℕ → ℝ := fun m ↦ ∫ H : LabeledGraph m, X_chi m H ∂randomGraphMeasure m
    let meanZeta : ℕ → ℝ := fun m ↦ ∫ H : LabeledGraph m, X_zeta m H ∂randomGraphMeasure m
    let SupChi : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X_chi m.1 (G m.1 ω) - meanChi m.1|
    let SupZeta : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X_zeta m.1 (G m.1 ω) - meanZeta m.1|
    let SupMc : Ω → ℝ := fun ω ↦
      ⨆ m : {m : ℕ // n ≤ m}, max |X_chi m.1 (G m.1 ω) - meanChi m.1| |X_zeta m.1 (G m.1 ω) - meanZeta m.1|
    let S_supChi : Set ℝ := {s : ℝ | 0 < s ∧
      Integrable (fun ω ↦ Real.exp ((SupChi ω) ^ 2 / s ^ 2)) ℙ ∧
      (∫ ω : Ω, Real.exp ((SupChi ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
    let S_supZeta : Set ℝ := {s : ℝ | 0 < s ∧
      Integrable (fun ω ↦ Real.exp ((SupZeta ω) ^ 2 / s ^ 2)) ℙ ∧
      (∫ ω : Ω, Real.exp ((SupZeta ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
    let S_supMc : Set ℝ := {s : ℝ | 0 < s ∧
      Integrable (fun ω ↦ Real.exp ((SupMc ω) ^ 2 / s ^ 2)) ℙ ∧
      (∫ ω : Ω, Real.exp ((SupMc ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
    (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦
      max |X_chi m.1 (G m.1 ω) - meanChi m.1| |X_zeta m.1 (G m.1 ω) - meanZeta m.1|)) ∧
      AEStronglyMeasurable SupMc ℙ ∧
      S_supMc.Nonempty ∧ BddBelow S_supMc ∧
      sInf S_supChi ≤ sInf S_supMc ∧
      sInf S_supZeta ≤ sInf S_supMc ∧
      sInf S_supMc ≤ 2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
  intro X_chi X_zeta meanChi meanZeta SupChi SupZeta SupMc S_supChi S_supZeta S_supMc
  have hexp12_gt2 : (2 : ℝ) < Real.exp 12 :=
    lt_trans (lt_trans (by norm_num) Real.exp_one_gt_d9) (Real.exp_lt_exp.mpr (by norm_num))
  have hn_gt2 : (2 : ℝ) < (n : ℝ) := lt_of_lt_of_le hexp12_gt2 hn12
  have hn_lt : 2 < n := by exact_mod_cast hn_gt2
  have hn2 : 2 ≤ n := hn_lt.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hLn12 : (12 : ℝ) ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 12) hn12; rwa [Real.log_exp] at h
  have hLn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlbn_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hLn_pos hq_pos
  set s_n : ℝ := 2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
  have hs_pos : 0 < s_n :=
    mul_pos (mul_pos two_pos (pow_pos hlbn_pos 3)) (Real.sqrt_pos.mpr (div_pos hLn_pos hn_pos))
  obtain ⟨hB_chi, hAem_chi⟩ := hBddChi hn12
  obtain ⟨hB_zeta, hAem_zeta⟩ := hBddZeta hn12
  have hae_bdd_and_le : ∀ᵐ ω ∂ℙ,
      BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦
        max |X_chi m.1 (G m.1 ω) - meanChi m.1| |X_zeta m.1 (G m.1 ω) - meanZeta m.1|) ∧
      0 ≤ SupChi ω ∧ SupChi ω ≤ SupMc ω ∧
      0 ≤ SupZeta ω ∧ SupZeta ω ≤ SupMc ω := by
    filter_upwards [hB_chi, hB_zeta] with ω hBc hBz
    have ⟨B₁, hB₁⟩ := hBc
    have ⟨B₂, hB₂⟩ := hBz
    have hBm : BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦
        max |X_chi m.1 (G m.1 ω) - meanChi m.1| |X_zeta m.1 (G m.1 ω) - meanZeta m.1|) :=
      ⟨max B₁ B₂, by rintro _ ⟨m, rfl⟩; exact max_le_max (hB₁ ⟨m, rfl⟩) (hB₂ ⟨m, rfl⟩)⟩
    have hn_idx : {m : ℕ // n ≤ m} := ⟨n, le_rfl⟩
    refine ⟨hBm, (abs_nonneg _).trans (le_ciSup hBc hn_idx),
      ciSup_le fun m ↦ (le_max_left _ _).trans (le_ciSup hBm m),
      (abs_nonneg _).trans (le_ciSup hBz hn_idx),
      ciSup_le fun m ↦ (le_max_right _ _).trans (le_ciSup hBm m)⟩
  let Fseq : ℕ → Ω → ℝ := fun k ω ↦
    max |X_chi (n + k) (G (n + k) ω) - meanChi (n + k)|
        |X_zeta (n + k) (G (n + k) ω) - meanZeta (n + k)|
  have hF_aem : ∀ k : ℕ, AEMeasurable (Fseq k) ℙ := fun k ↦
    (measurable_of_finite (fun H : LabeledGraph (n + k) ↦
      max |X_chi (n + k) H - meanChi (n + k)| |X_zeta (n + k) H - meanZeta (n + k)|)).comp_aemeasurable
      (aemeasurable_of_map_eq_randomGraphMeasure (hMarg (n + k) (by omega)))
  let F' : ℕ → Ω → ℝ := fun k ↦ (hF_aem k).mk (Fseq k)
  have hF'_meas : ∀ k : ℕ, Measurable (F' k) := fun k ↦ (hF_aem k).measurable_mk
  have hF'_ae_all : ∀ᵐ ω ∂ℙ, ∀ k : ℕ, F' k ω = Fseq k ω :=
    ae_all_iff.mpr fun k ↦ (hF_aem k).ae_eq_mk.symm
  let M' : ℕ → Ω → ℝ := fun K ω ↦ prefixMaxSeq_v15 (fun k ↦ F' k ω) K
  have hM'_meas : ∀ K : ℕ, Measurable (M' K) := fun K ↦ measurable_prefixMaxSeq_v15 hF'_meas K
  have hM'_tendsto_ae : ∀ᵐ ω ∂ℙ,
      SupMc ω = (⨆ K : ℕ, M' K ω) ∧ Tendsto (fun K ↦ M' K ω) atTop (nhds (SupMc ω)) := by
    filter_upwards [hae_bdd_and_le, hF'_ae_all] with ω ⟨hBdd, _⟩ hEq
    have hF'_abs : ∀ k : ℕ, |F' k ω| = Fseq k ω := fun k ↦ by
      rw [hEq k]; exact abs_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))
    have hM'_le_sup : ∀ K : ℕ, M' K ω ≤ SupMc ω := fun K ↦
      prefixMaxSeq_le_of_forall_v15 _ K fun j _ ↦ by
        rw [hF'_abs j]; exact le_ciSup hBdd (⟨n + j, Nat.le_add_right n j⟩ : {m : ℕ // n ≤ m})
    have hBddM' : BddAbove (Set.range fun K : ℕ ↦ M' K ω) :=
      ⟨SupMc ω, by rintro _ ⟨K, rfl⟩; exact hM'_le_sup K⟩
    have hsup_eq : SupMc ω = ⨆ K : ℕ, M' K ω := by
      apply le_antisymm
      · refine ciSup_le fun ⟨m, hmn⟩ ↦ ?_
        have h1 : Fseq (m - n) ω ≤ M' (m - n) ω := by
          rw [← hF'_abs (m - n)]; exact abs_le_prefixMaxSeq_v15 (fun k ↦ F' k ω) le_rfl
        dsimp [Fseq] at h1; rw [Nat.add_sub_of_le hmn] at h1
        exact h1.trans (le_ciSup hBddM' (m - n))
      · exact ciSup_le hM'_le_sup
    exact ⟨hsup_eq, hsup_eq ▸ tendsto_atTop_ciSup (fun a b hab ↦ prefixMaxSeq_mono_v15 _ hab) hBddM'⟩
  have hSup_aem : AEStronglyMeasurable SupMc ℙ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun K ↦ (hM'_meas K).aestronglyMeasurable)
      (hM'_tendsto_ae.mono fun _ h ↦ h.2)
  let V' : ℕ → Ω → ℝ := fun K ω ↦ Real.exp ((M' K ω) ^ 2 / s_n ^ 2)
  have hV'_meas : ∀ K : ℕ, Measurable (V' K) := fun K ↦
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (x ^ 2 / s_n ^ 2)).measurable.comp (hM'_meas K)
  have hV'_lint_le : ∀ K : ℕ, (∫⁻ ω : Ω, ENNReal.ofReal (V' K ω) ∂ℙ) ≤ 2 := by
    intro K
    let exc_chi : ℕ → Ω → ℝ := fun k ω ↦
      max 0 (Real.exp ((X_chi (n + k) (G (n + k) ω) - meanChi (n + k)) ^ 2 / s_n ^ 2) - 7 / 4)
    let exc_zeta : ℕ → Ω → ℝ := fun k ω ↦
      max 0 (Real.exp ((X_zeta (n + k) (G (n + k) ω) - meanZeta (n + k)) ^ 2 / s_n ^ 2) - 7 / 4)
    have hexc_chi : ∀ k : ℕ, Integrable (exc_chi k) ℙ ∧
        (∫ ω : Ω, exc_chi k ω ∂ℙ) ≤ (2 / 81 : ℝ) * (n : ℝ) / ((n + k : ℕ) : ℝ) ^ 2 := by
      intro k
      have hm2 : 2 ≤ n + k := by omega
      have hGm := aemeasurable_of_map_eq_randomGraphMeasure (hMarg (n + k) hm2)
      let φ : LabeledGraph (n + k) → ℝ := fun H ↦
        max 0 (Real.exp ((X_chi (n + k) H - meanChi (n + k)) ^ 2 / s_n ^ 2) - 7 / 4)
      have hφ_int : Integrable φ (Measure.map (G (n + k)) ℙ) := by
        rw [hMarg (n + k) hm2]; exact Integrable.of_finite
      refine ⟨hφ_int.comp_aemeasurable hGm, ?_⟩
      change (∫ ω : Ω, φ (G (n + k) ω) ∂ℙ) ≤ _
      rw [← integral_map hGm hφ_int.aestronglyMeasurable, hMarg (n + k) hm2]
      dsimp only [φ, X_chi, meanChi, s_n]
      exact oscillationOne_marginal_excess_le_v15 chromaticNumberNat
        (chromaticNumberNat_hasVertexDeletionOscillation (n + k)) (r_ch (n + k)) (c_shift (n + k))
        hn12 (Nat.le_add_right n k)
    have hexc_zeta : ∀ k : ℕ, Integrable (exc_zeta k) ℙ ∧
        (∫ ω : Ω, exc_zeta k ω ∂ℙ) ≤ (2 / 81 : ℝ) * (n : ℝ) / ((n + k : ℕ) : ℝ) ^ 2 := by
      intro k
      have hm2 : 2 ≤ n + k := by omega
      have hGm := aemeasurable_of_map_eq_randomGraphMeasure (hMarg (n + k) hm2)
      let φ : LabeledGraph (n + k) → ℝ := fun H ↦
        max 0 (Real.exp ((X_zeta (n + k) H - meanZeta (n + k)) ^ 2 / s_n ^ 2) - 7 / 4)
      have hφ_int : Integrable φ (Measure.map (G (n + k)) ℙ) := by
        rw [hMarg (n + k) hm2]; exact Integrable.of_finite
      refine ⟨hφ_int.comp_aemeasurable hGm, ?_⟩
      change (∫ ω : Ω, φ (G (n + k) ω) ∂ℙ) ≤ _
      rw [← integral_map hGm hφ_int.aestronglyMeasurable, hMarg (n + k) hm2]
      dsimp only [φ, X_zeta, meanZeta, s_n]
      exact oscillationOne_marginal_excess_le_v15 cochromaticNumber
        (cochromaticNumber_hasVertexDeletionOscillation (n + k)) (r_co (n + k)) (c_shift (n + k))
        hn12 (Nat.le_add_right n k)
    let maj : Ω → ℝ := fun ω ↦
      (7 / 4 : ℝ) + ∑ k ∈ Finset.range (K + 1), (exc_chi k ω + exc_zeta k ω)
    have hmaj_int : Integrable maj ℙ :=
      (integrable_const (7 / 4 : ℝ)).add
        (integrable_finsetSum (Finset.range (K + 1)) fun k _ ↦ (hexc_chi k).1.add (hexc_zeta k).1)
    have hV'_le_maj : ∀ᵐ ω ∂ℙ, V' K ω ≤ maj ω := by
      filter_upwards [hF'_ae_all] with ω hEq
      have hb := exp_prefixMaxSeq_le_sum_excess_v15 (fun k ↦ F' k ω) s_n K
      have hterm_le : ∀ k ∈ Finset.range (K + 1),
          max 0 (Real.exp (|F' k ω| ^ 2 / s_n ^ 2) - 7 / 4) ≤ exc_chi k ω + exc_zeta k ω := by
        intro k _
        rw [hEq k, sq_abs]
        dsimp [Fseq, exc_chi, exc_zeta]
        rcases le_total |X_chi (n + k) (G (n + k) ω) - meanChi (n + k)|
            |X_zeta (n + k) (G (n + k) ω) - meanZeta (n + k)| with hle | hle
        · rw [max_eq_right hle, sq_abs]
          linarith [le_max_left 0
            (Real.exp ((X_chi (n + k) (G (n + k) ω) - meanChi (n + k)) ^ 2 / s_n ^ 2) - 7 / 4)]
        · rw [max_eq_left hle, sq_abs]
          linarith [le_max_left 0
            (Real.exp ((X_zeta (n + k) (G (n + k) ω) - meanZeta (n + k)) ^ 2 / s_n ^ 2) - 7 / 4)]
      dsimp [V', M', maj]
      exact hb.trans (add_le_add le_rfl (Finset.sum_le_sum hterm_le))
    have hmaj_int_le2 : (∫ ω : Ω, maj ω ∂ℙ) ≤ 2 := by
      have hint_sum : Integrable (fun ω ↦ ∑ k ∈ Finset.range (K + 1), (exc_chi k ω + exc_zeta k ω)) ℙ :=
        integrable_finsetSum (Finset.range (K + 1)) fun k _ ↦ (hexc_chi k).1.add (hexc_zeta k).1
      have hint_eq : (∫ ω : Ω, maj ω ∂ℙ) =
          (7 / 4 : ℝ) + ∑ k ∈ Finset.range (K + 1),
            ((∫ ω : Ω, exc_chi k ω ∂ℙ) + (∫ ω : Ω, exc_zeta k ω ∂ℙ)) := by
        dsimp [maj]
        rw [integral_add (integrable_const (7 / 4 : ℝ)) hint_sum,
          integral_finsetSum (Finset.range (K + 1)) (f := fun k ω ↦ exc_chi k ω + exc_zeta k ω)
            (fun k _ ↦ (hexc_chi k).1.add (hexc_zeta k).1)]
        simp only [integral_const, probReal_univ, one_smul]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_add (hexc_chi k).1 (hexc_zeta k).1
      rw [hint_eq]
      have hsum_le :
          (∑ k ∈ Finset.range (K + 1),
            ((∫ ω : Ω, exc_chi k ω ∂ℙ) + (∫ ω : Ω, exc_zeta k ω ∂ℙ))) ≤ 8 / 81 := by
        calc (∑ k ∈ Finset.range (K + 1),
              ((∫ ω : Ω, exc_chi k ω ∂ℙ) + (∫ ω : Ω, exc_zeta k ω ∂ℙ)))
            ≤ ∑ k ∈ Finset.range (K + 1), ((4 / 81 : ℝ) * (n : ℝ) / ((n + k : ℕ) : ℝ) ^ 2) :=
              Finset.sum_le_sum fun k _ ↦
                (add_le_add (hexc_chi k).2 (hexc_zeta k).2).trans_eq (by ring)
          _ = ((4 / 81 : ℝ) * (n : ℝ)) * ∑ k ∈ Finset.range (K + 1), (1 / ((n + k : ℕ) : ℝ) ^ 2) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ ((4 / 81 : ℝ) * (n : ℝ)) * (2 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_inv_sq_range_le_two_div_v15 hn2 K) (by positivity)
          _ = 8 / 81 := by field_simp [hn_pos.ne']; ring
      linarith only [hsum_le]
    have hmaj_nn : ∀ ω : Ω, 0 ≤ maj ω := fun ω ↦
      add_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
        add_nonneg (le_max_left 0 _) (le_max_left 0 _))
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
        (pow_le_pow_left₀ (prefixMaxSeq_nonneg_v15 _ a) (prefixMaxSeq_mono_v15 _ hab) 2)
        (sq_nonneg s_n)))
  have hSup_enn_ae : ∀ᵐ ω ∂ℙ,
      ENNReal.ofReal (Real.exp ((SupMc ω) ^ 2 / s_n ^ 2)) = ⨆ K : ℕ, ENNReal.ofReal (V' K ω) := by
    filter_upwards [hM'_tendsto_ae] with ω ⟨_, hM'_lim⟩
    have hc : Continuous (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (x ^ 2 / s_n ^ 2))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    exact tendsto_nhds_unique ((hc.tendsto (SupMc ω)).comp hM'_lim)
      (tendsto_atTop_iSup fun a b hab ↦ hmono_enn hab ω)
  have hlint_sup_le2 :
      (∫⁻ ω : Ω, ENNReal.ofReal (Real.exp ((SupMc ω) ^ 2 / s_n ^ 2)) ∂ℙ) ≤ 2 := by
    rw [lintegral_congr_ae hSup_enn_ae,
      lintegral_iSup (fun K ↦ (hV'_meas K).ennreal_ofReal) hmono_enn]
    exact iSup_le hV'_lint_le
  have hexp_aem : AEStronglyMeasurable (fun ω ↦ Real.exp ((SupMc ω) ^ 2 / s_n ^ 2)) ℙ :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (x ^ 2 / s_n ^ 2)).comp_aestronglyMeasurable hSup_aem
  have hexp_int : Integrable (fun ω ↦ Real.exp ((SupMc ω) ^ 2 / s_n ^ 2)) ℙ := by
    refine ⟨hexp_aem, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact lt_of_le_of_lt hlint_sup_le2 (by norm_num)
  have hint_le2 : (∫ ω : Ω, Real.exp ((SupMc ω) ^ 2 / s_n ^ 2) ∂ℙ) ≤ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hexp_aem]
    simpa using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hlint_sup_le2
  have hs_mem : s_n ∈ S_supMc := ⟨hs_pos, hexp_int, hint_le2⟩
  have hbdd_Mc : BddBelow S_supMc := ⟨0, fun s hs ↦ hs.1.le⟩
  have hbdd_Chi : BddBelow S_supChi := ⟨0, fun s hs ↦ hs.1.le⟩
  have hbdd_Zeta : BddBelow S_supZeta := ⟨0, fun s hs ↦ hs.1.le⟩
  have hsub_Chi : S_supMc ⊆ S_supChi := by
    rintro s ⟨hs_p, hInt_Mc, hle2_Mc⟩
    have hae_le : ∀ᵐ ω ∂ℙ, Real.exp ((SupChi ω) ^ 2 / s ^ 2) ≤ Real.exp ((SupMc ω) ^ 2 / s ^ 2) := by
      filter_upwards [hae_bdd_and_le] with ω ⟨_, hnn, hle, _, _⟩
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ hnn hle 2) (sq_nonneg s))
    have hae_aem : AEStronglyMeasurable (fun ω ↦ Real.exp ((SupChi ω) ^ 2 / s ^ 2)) ℙ :=
      (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (x ^ 2 / s ^ 2)).comp_aestronglyMeasurable hAem_chi
    have hInt_c : Integrable (fun ω ↦ Real.exp ((SupChi ω) ^ 2 / s ^ 2)) ℙ :=
      hInt_Mc.mono' hae_aem (hae_le.mono fun _ h ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact h)
    exact ⟨hs_p, hInt_c, (integral_mono_ae hInt_c hInt_Mc hae_le).trans hle2_Mc⟩
  have hsub_Zeta : S_supMc ⊆ S_supZeta := by
    rintro s ⟨hs_p, hInt_Mc, hle2_Mc⟩
    have hae_le : ∀ᵐ ω ∂ℙ, Real.exp ((SupZeta ω) ^ 2 / s ^ 2) ≤ Real.exp ((SupMc ω) ^ 2 / s ^ 2) := by
      filter_upwards [hae_bdd_and_le] with ω ⟨_, _, _, hnn, hle⟩
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ hnn hle 2) (sq_nonneg s))
    have hae_aem : AEStronglyMeasurable (fun ω ↦ Real.exp ((SupZeta ω) ^ 2 / s ^ 2)) ℙ :=
      (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (x ^ 2 / s ^ 2)).comp_aestronglyMeasurable hAem_zeta
    have hInt_z : Integrable (fun ω ↦ Real.exp ((SupZeta ω) ^ 2 / s ^ 2)) ℙ :=
      hInt_Mc.mono' hae_aem (hae_le.mono fun _ h ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact h)
    exact ⟨hs_p, hInt_z, (integral_mono_ae hInt_z hInt_Mc hae_le).trans hle2_Mc⟩
  exact ⟨hae_bdd_and_le.mono fun _ h ↦ h.1, hSup_aem, ⟨s_n, hs_mem⟩, hbdd_Mc,
    csInf_le_csInf hbdd_Chi ⟨s_n, hs_mem⟩ hsub_Chi,
    csInf_le_csInf hbdd_Zeta ⟨s_n, hs_mem⟩ hsub_Zeta,
    csInf_le hbdd_Mc hs_mem⟩

private theorem abs_exp_sub_one_le_exp_one_mul_v15 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1| ≤ Real.exp 1 * |x| := by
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

/-- **Unconditional `v15` Theorem 9.1 `(i)–(iii)` (`main.tex` lines 1205–1250, `0` external hypotheses):**
complete zero-hypothesis synthesis of the smooth convex boundary penalty `Ψ(δ)` (`C¹((0, 1))`,
`Ψ'' > 8` on `(0, x₀)`, `0.00730 < Ψ(0) < 0.00731`, `4(x₀ - δ)² ≤ Ψ(δ) ≤ 35(x₀ - δ)²`),
individual `X_n^χ, X_n^ζ` laws, and joint 2D `M_n^∘`, `sup_{m ≥ n} M_m^∘`, `M_n`, `S_n^jt`, and
`[-T, T]²` CGF/MGF laws across all `n : ℕ`. -/
theorem erdos625_individualLaws_smooth_and_joint2D_unconditional.{u₁, u₂, u₃, u₄} :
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
      DifferentiableOn ℝ Psi (Set.Ioo (0 : ℝ) 1) ∧
      ContDiffOn ℝ 1 Psi (Set.Ioo (0 : ℝ) 1) ∧
      ConvexOn ℝ (Set.Ico (0 : ℝ) 1) Psi ∧
      StrictAntiOn Psi (Set.Icc (0 : ℝ) criticalPhaseX0) ∧
      StrictConvexOn ℝ (Set.Icc (0 : ℝ) criticalPhaseX0) Psi ∧
      Psi 0 =
        (dualValue Sge1 (phaseTarget 0) -
          dualValue (shiftSupportOne Sge1) (phaseTarget 0)) / (4 * Real.log 2) ∧
      (73 / 10000 : ℝ) < Psi 0 ∧ Psi 0 < 731 / 100000 ∧
      Tendsto (deriv Psi) (nhdsWithin 0 (Set.Ioi 0)) atBot ∧
      HasDerivAt Psi 0 criticalPhaseX0 ∧ deriv Psi criticalPhaseX0 = 0 ∧
      (∀ d ∈ Set.Ioo (0 : ℝ) criticalPhaseX0,
        DifferentiableAt ℝ (deriv Psi) d ∧ 8 < deriv (deriv Psi) d) ∧
      (∀ d ∈ Set.Icc (0 : ℝ) criticalPhaseX0,
        4 * (criticalPhaseX0 - d) ^ 2 ≤ Psi d ∧ Psi d ≤ 35 * (criticalPhaseX0 - d) ^ 2) ∧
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
       let meanChi : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X_chi n H ∂randomGraphMeasure n
       let meanZeta : ℕ → ℝ := fun n ↦ ∫ H : LabeledGraph n, X_zeta n H ∂randomGraphMeasure n
       let M_c : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦
         max |X_chi n G - meanChi n| |X_zeta n G - meanZeta n|
       let M_jt : ∀ n : ℕ, LabeledGraph n → ℝ := fun n G ↦ max |X_chi n G| |X_zeta n G|
       ((∃ K_sep : ℝ, 0 < K_sep ∧ ∀ᶠ n : ℕ in atTop,
           |(r_ch n - r_co n) - (1 / 4 : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3)| ≤
             K_sep * (n : ℝ) * Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 4 ∧
           |(Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (r_ch n - r_co n) - 1 / 4| ≤
             K_sep * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ∧
         (∀ n : ℕ, ∀ G : LabeledGraph n,
           Y n G - 1 / 4 =
             (X_chi n G - X_zeta n G) +
               ((Real.logb 2 (n : ℝ)) ^ 3 / (n : ℝ) * (r_ch n - r_co n) - 1 / 4))) ∧
       ((∀ {n : ℕ}, 2 ≤ n → ∀ s t : ℝ,
          0 ≤ Real.log (∫ G : LabeledGraph n,
              Real.exp (s * X_chi n G + t * X_zeta n G) ∂randomGraphMeasure n) -
              (s * meanChi n + t * meanZeta n) ∧
            Real.log (∫ G : LabeledGraph n,
              Real.exp (s * X_chi n G + t * X_zeta n G) ∂randomGraphMeasure n) -
              (s * meanChi n + t * meanZeta n) ≤
            (|s| + |t|) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ))) ∧
        (∀ {n : ℕ}, 2 ≤ n →
          let S_Mc : Set ℝ := {s : ℝ | 0 < s ∧
            (∫ G : LabeledGraph n, Real.exp ((M_c n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
          S_Mc.Nonempty ∧ BddBelow S_Mc ∧
            sInf S_Mc ≤ Real.sqrt 2 * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) ∧
        (∀ {Ω : Type u₁} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
          (G : ∀ m : ℕ, Ω → LabeledGraph m),
          (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
          ∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
            let SupChi : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X_chi m.1 (G m.1 ω) - meanChi m.1|
            let SupZeta : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X_zeta m.1 (G m.1 ω) - meanZeta m.1|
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
              sInf S_supMc ≤
                2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))) ∧
       ((let S_M0 : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
           (∫ G : LabeledGraph n, Real.exp ((M_jt n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
         (∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
           ∀ᶠ n : ℕ in atTop,
             (randomGraphMeasure n).real {G : LabeledGraph n | eps < M_jt n G} ≤
               4 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
         (∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
           ∃ N : ℕ,
             ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
               (G : ∀ m : ℕ, Ω → LabeledGraph m),
               (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
               ∀ n ≥ N,
                 ℙ.real {ω : Ω | ∃ m ≥ n, eps < M_jt m (G m ω)} ≤
                   4 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6)) ∧
         (∀ {Ω : Type u₃} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
           (G : ∀ m : ℕ, Ω → LabeledGraph m),
           (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
           ∀ᵐ ω ∂ℙ,
             Tendsto (fun n : ℕ ↦ X_chi n (G n ω)) atTop (nhds 0) ∧
             Tendsto (fun n : ℕ ↦ X_zeta n (G n ω)) atTop (nhds 0) ∧
             Tendsto (fun n : ℕ ↦ M_jt n (G n ω)) atTop (nhds 0)) ∧
         Tendsto meanChi atTop (nhds 0) ∧
         Tendsto meanZeta atTop (nhds 0) ∧
         Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, M_jt n G ∂randomGraphMeasure n) atTop (nhds 0) ∧
         (∀ {n : ℕ}, 2 ≤ n →
           (S_M0 n).Nonempty ∧ BddBelow (S_M0 n) ∧
             sInf (S_M0 n) ≤
               Real.sqrt 2 * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
                 max |meanChi n| |meanZeta n| / Real.sqrt (Real.log 2)) ∧
         Tendsto (fun n : ℕ ↦ sInf (S_M0 n)) atTop (nhds 0) ∧
         (∀ {Ω : Type u₄} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
           (G : ∀ m : ℕ, Ω → LabeledGraph m),
           (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
           let SupMeanJt : ℕ → ℝ := fun n ↦ ⨆ m : {m : ℕ // n ≤ m}, max |meanChi m.1| |meanZeta m.1|
           let SupJt : ℕ → Ω → ℝ := fun n ω ↦ ⨆ m : {m : ℕ // n ≤ m}, M_jt m.1 (G m.1 ω)
           let S_supJt : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
             Integrable (fun ω ↦ Real.exp ((SupJt n ω) ^ 2 / s ^ 2)) ℙ ∧
             (∫ ω : Ω, Real.exp ((SupJt n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
           (∀ {n : ℕ}, 2 ≤ n →
             BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ max |meanChi m.1| |meanZeta m.1|) ∧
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
               Tendsto (fun n : ℕ ↦ ∫ ω : Ω, (SupJt n ω) ^ p ∂ℙ) atTop (nhds 0))) ∧
         (∀ {M : ℝ}, 0 ≤ M →
           Tendsto (fun n : ℕ ↦
               ∫ G : LabeledGraph n, Real.exp (M * (M_jt n G) ^ 2) ∂randomGraphMeasure n)
             atTop (nhds 1)) ∧
         (∀ {p : ℝ}, 1 ≤ p →
           Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, (M_jt n G) ^ p ∂randomGraphMeasure n)
             atTop (nhds 0)) ∧
         (∀ {T : ℝ}, 0 ≤ T →
           TendstoUniformlyOn
             (fun n (st : ℝ × ℝ) ↦
               Real.log (∫ G : LabeledGraph n,
                 Real.exp (st.1 * X_chi n G + st.2 * X_zeta n G) ∂randomGraphMeasure n))
             (fun _ ↦ 0) atTop (Set.Icc (-T) T ×ˢ Set.Icc (-T) T) ∧
           TendstoUniformlyOn
             (fun n (st : ℝ × ℝ) ↦
               ∫ G : LabeledGraph n,
                 Real.exp (st.1 * X_chi n G + st.2 * X_zeta n G) ∂randomGraphMeasure n)
             (fun _ ↦ 1) atTop (Set.Icc (-T) T ×ˢ Set.Icc (-T) T) ∧
           Tendsto
             (fun n : ℕ ↦ sSup ((fun st : ℝ × ℝ ↦
               |Real.log (∫ G : LabeledGraph n,
                 Real.exp (st.1 * X_chi n G + st.2 * X_zeta n G) ∂randomGraphMeasure n)|) ''
               (Set.Icc (-T) T ×ˢ Set.Icc (-T) T)))
             atTop (nhds 0) ∧
           Tendsto
             (fun n : ℕ ↦ sSup ((fun st : ℝ × ℝ ↦
               |(∫ G : LabeledGraph n,
                 Real.exp (st.1 * X_chi n G + st.2 * X_zeta n G) ∂randomGraphMeasure n) - 1|) ''
               (Set.Icc (-T) T ×ˢ Set.Icc (-T) T)))
             atTop (nhds 0))))) := by
  intro F_star Psi obj_Sge1
  obtain ⟨_, _, _, hF_cont, hPsi_cont, hDiff_Psi, hC1_Psi, hConv_Psi, hAnti_Psi, hSConv_Psi,
    hPsi0_eq, hPsi0_lo, hPsi0_hi, hPsi_d0, hd_x0, hderiv_x0, hPsi_d2, hPsi_quad,
    hPsi_pos, hPsi_zero⟩ := boundaryPenaltyPsi_c1_convex_and_quadratic_bounds
  refine ⟨⟨hF_cont, hPsi_cont, hDiff_Psi, hC1_Psi, hConv_Psi, hAnti_Psi, hSConv_Psi,
    hPsi0_eq, hPsi0_lo, hPsi0_hi, hPsi_d0, hd_x0, hderiv_x0, hPsi_d2, hPsi_quad,
    hPsi_pos, hPsi_zero⟩, ?_⟩
  obtain ⟨_, N_root, C_root, A_root, r_ch, r_co, hCr, hAr, hr_lt, hr_ge,
    hpart_i, ⟨hnon_chi, hnon_zeta⟩, ⟨hasymp_chi, hasymp_zeta⟩⟩ :=
    erdos625_individualLaws_unconditional.{u₁, u₂, u₃, u₄}
  refine ⟨N_root, C_root, A_root, r_ch, r_co, hCr, hAr, hr_lt, hr_ge, ?_⟩
  intro Y X_chi X_zeta meanChi meanZeta M_c M_jt
  obtain ⟨htail_chi, hunion_chi, hae_chi, hmean_chi_zero, _, _, hsup0_chi, _, hlp_chi, _⟩ := hasymp_chi
  obtain ⟨htail_zeta, hunion_zeta, hae_zeta, hmean_zeta_zero, _, _, hsup0_zeta, _, hlp_zeta, _⟩ := hasymp_zeta
  have hq_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Part (ii) joint 2D non-asymptotic bounds:
  have hpart_ii_joint :
      (∀ {n : ℕ}, 2 ≤ n → ∀ s t : ℝ,
        0 ≤ Real.log (∫ G : LabeledGraph n,
            Real.exp (s * X_chi n G + t * X_zeta n G) ∂randomGraphMeasure n) -
            (s * meanChi n + t * meanZeta n) ∧
          Real.log (∫ G : LabeledGraph n,
            Real.exp (s * X_chi n G + t * X_zeta n G) ∂randomGraphMeasure n) -
            (s * meanChi n + t * meanZeta n) ≤
          (|s| + |t|) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ))) ∧
      (∀ {n : ℕ}, 2 ≤ n →
        let S_Mc : Set ℝ := {s : ℝ | 0 < s ∧
          (∫ G : LabeledGraph n, Real.exp ((M_c n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2}
        S_Mc.Nonempty ∧ BddBelow S_Mc ∧
          sInf S_Mc ≤ Real.sqrt 2 * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) ∧
      (∀ {Ω : Type u₁} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
        (G : ∀ m : ℕ, Ω → LabeledGraph m),
        (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
        ∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
          let SupChi : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X_chi m.1 (G m.1 ω) - meanChi m.1|
          let SupZeta : Ω → ℝ := fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X_zeta m.1 (G m.1 ω) - meanZeta m.1|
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
            sInf S_supMc ≤
              2 * (Real.logb 2 (n : ℝ)) ^ 3 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) := by
    refine ⟨fun hn2 s t ↦ joint2D_cgf_bounds_v15 r_ch r_co (fun k ↦ Psi (phaseDelta k)) hn2 s t,
      fun hn2 ↦ joint2D_maxCenter_psi2_v15 r_ch r_co (fun k ↦ Psi (phaseDelta k)) hn2, by
      intro Ω _ ℙ _ G hMarg n hn12
      obtain ⟨_, _, _, _, hc_sup_all⟩ := hnon_chi
      obtain ⟨_, _, _, _, hz_sup_all⟩ := hnon_zeta
      exact joint2D_coupling_supMaxCenter_psi2_v15 r_ch r_co
        (fun k ↦ Psi (phaseDelta k)) ℙ G hMarg
        (fun hm12 ↦ ⟨(hc_sup_all ℙ G hMarg hm12).1, (hc_sup_all ℙ G hMarg hm12).2.1⟩)
        (fun hm12 ↦ ⟨(hz_sup_all ℙ G hMarg hm12).1, (hz_sup_all ℙ G hMarg hm12).2.1⟩)
        hn12⟩
  refine ⟨hpart_i, hpart_ii_joint, ?_⟩
  -- Part (iii) joint 2D asymptotic laws:
  intro S_M0
  -- 1. Single-`n` tail `4 * exp(...)`:
  have htail_jt : ∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ᶠ n : ℕ in atTop,
        (randomGraphMeasure n).real {G : LabeledGraph n | eps < M_jt n G} ≤
          4 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) := by
    intro eps ϑ heps hϑ
    filter_upwards [htail_chi heps hϑ, htail_zeta heps hϑ] with n hc hz
    have hsub : {G : LabeledGraph n | eps < M_jt n G} ⊆
        {G : LabeledGraph n | eps < |X_chi n G|} ∪ {G : LabeledGraph n | eps < |X_zeta n G|} := by
      intro G hG
      rw [Set.mem_setOf_eq] at hG
      exact (Set.mem_union G _ _).mpr (lt_max_iff.mp hG)
    calc (randomGraphMeasure n).real {G : LabeledGraph n | eps < M_jt n G}
        ≤ (randomGraphMeasure n).real {G | eps < |X_chi n G|} +
            (randomGraphMeasure n).real {G | eps < |X_zeta n G|} :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ _ := by linarith only [hc, hz]
  -- 2. Coupling-independent `∃ N : ℕ` tail-union `4 * exp(...)`:
  have hunion_jt : ∀ {eps ϑ : ℝ}, 0 < eps → ϑ ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ N : ℕ,
        ∀ {Ω : Type u₂} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
          (G : ∀ m : ℕ, Ω → LabeledGraph m),
          (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
          ∀ n ≥ N,
            ℙ.real {ω : Ω | ∃ m ≥ n, eps < M_jt m (G m ω)} ≤
              4 * Real.exp (-2 * ϑ ^ 2 * eps ^ 2 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 6) := by
    intro eps ϑ heps hϑ
    obtain ⟨N₁, hN₁⟩ := hunion_chi heps hϑ
    obtain ⟨N₂, hN₂⟩ := hunion_zeta heps hϑ
    refine ⟨max N₁ N₂, ?_⟩
    intro Ω _ ℙ _ G hMarg n hn
    have hsub : {ω | ∃ m ≥ n, eps < M_jt m (G m ω)} ⊆
        {ω | ∃ m ≥ n, eps < |X_chi m (G m ω)|} ∪ {ω | ∃ m ≥ n, eps < |X_zeta m (G m ω)|} := by
      rintro ω ⟨m, hmn, hm⟩
      exact (lt_max_iff.mp hm).elim (fun h ↦ Or.inl ⟨m, hmn, h⟩) (fun h ↦ Or.inr ⟨m, hmn, h⟩)
    calc ℙ.real {ω | ∃ m ≥ n, eps < M_jt m (G m ω)}
        ≤ ℙ.real {ω | ∃ m ≥ n, eps < |X_chi m (G m ω)|} +
            ℙ.real {ω | ∃ m ≥ n, eps < |X_zeta m (G m ω)|} :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ _ := by linarith [hN₁ ℙ G hMarg n (le_trans (le_max_left _ _) hn),
                    hN₂ ℙ G hMarg n (le_trans (le_max_right _ _) hn)]
  -- 3. Almost-sure convergence `(X_chi, X_zeta, M_jt) → (0, 0, 0)` and `E[M_jt] → 0`:
  have hae_jt : ∀ {Ω : Type u₃} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
      (G : ∀ m : ℕ, Ω → LabeledGraph m),
      (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
      ∀ᵐ ω ∂ℙ,
        Tendsto (fun n : ℕ ↦ X_chi n (G n ω)) atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ X_zeta n (G n ω)) atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ M_jt n (G n ω)) atTop (nhds 0) := by
    intro Ω _ ℙ _ G hMarg
    filter_upwards [hae_chi ℙ G hMarg, hae_zeta ℙ G hMarg] with ω h1 h2
    refine ⟨h1, h2, ?_⟩
    have hm := h1.abs.max h2.abs
    simpa [M_jt] using hm
  have hmean_jt_zero :
      Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, M_jt n G ∂randomGraphMeasure n) atTop (nhds 0) := by
    have hsum_zero : Tendsto (fun n : ℕ ↦
        (∫ G : LabeledGraph n, |X_chi n G| ∂randomGraphMeasure n) +
          (∫ G : LabeledGraph n, |X_zeta n G| ∂randomGraphMeasure n)) atTop (nhds 0) := by
      simpa using (hlp_chi le_rfl).add (hlp_zeta le_rfl)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
      (Eventually.of_forall fun n ↦ integral_nonneg fun G ↦ le_trans (abs_nonneg _) (le_max_left _ _))
      (Eventually.of_forall fun n ↦ ?_)
    rw [← integral_add Integrable.of_finite Integrable.of_finite]
    exact integral_mono Integrable.of_finite Integrable.of_finite fun G ↦
      max_le (by linarith [abs_nonneg (X_zeta n G)]) (by linarith [abs_nonneg (X_chi n G)])
  -- 4. Marginal `‖M_n‖_{ψ₂}` bound, `→ 0`, `E[exp(M M_n²)] → 1`, and `E[M_n^p] → 0`:
  have hpsi2_M0 : ∀ {n : ℕ}, 2 ≤ n →
      (S_M0 n).Nonempty ∧ BddBelow (S_M0 n) ∧
        sInf (S_M0 n) ≤
          Real.sqrt 2 * (Real.logb 2 (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) +
            max |meanChi n| |meanZeta n| / Real.sqrt (Real.log 2) := by
    intro n hn2
    obtain ⟨hconst, hsubadd⟩ := orliczPsi2_const_and_add_le (randomGraphMeasure n)
    obtain ⟨hSMc_ne, _, hSMc_ub⟩ :=
      joint2D_maxCenter_psi2_v15 r_ch r_co (fun k ↦ Psi (phaseDelta k)) hn2
    set μ_jt : ℝ := max |meanChi n| |meanZeta n|
    obtain ⟨hSm_ne, _, hSm_eq⟩ := hconst μ_jt
    let Mc_fn : LabeledGraph n → ℝ := M_c n
    let C_fn : LabeledGraph n → ℝ := fun _ ↦ μ_jt
    have hSMc_eq :
        {s : ℝ | 0 < s ∧ Integrable (fun G ↦ Real.exp ((Mc_fn G) ^ 2 / s ^ 2)) (randomGraphMeasure n) ∧
          (∫ G, Real.exp ((Mc_fn G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} =
        {s : ℝ | 0 < s ∧ (∫ G, Real.exp ((M_c n G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} := by
      ext s; simp only [Set.mem_setOf_eq, Mc_fn, Integrable.of_finite, true_and]
    have hSC_eq :
        {s : ℝ | 0 < s ∧ Integrable (fun G ↦ Real.exp ((C_fn G) ^ 2 / s ^ 2)) (randomGraphMeasure n) ∧
          (∫ G, Real.exp ((C_fn G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} =
        {s : ℝ | 0 < s ∧ (∫ _ : LabeledGraph n, Real.exp (μ_jt ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} := by
      ext s; simp only [Set.mem_setOf_eq, C_fn, Integrable.of_finite, true_and]
    obtain ⟨hSsum_ne, _, hSsum_le⟩ := hsubadd
      (Integrable.of_finite : Integrable Mc_fn (randomGraphMeasure n)).aestronglyMeasurable
      aestronglyMeasurable_const (by rwa [hSMc_eq]) (by rwa [hSC_eq])
    have hμ_nn : 0 ≤ μ_jt := le_trans (abs_nonneg (meanChi n)) (le_max_left _ _)
    rw [hSMc_eq, hSC_eq, hSm_eq, abs_of_nonneg hμ_nn] at hSsum_le
    have hsub_M0 :
        {s : ℝ | 0 < s ∧ Integrable (fun G ↦ Real.exp ((Mc_fn G + C_fn G) ^ 2 / s ^ 2))
            (randomGraphMeasure n) ∧
          (∫ G, Real.exp ((Mc_fn G + C_fn G) ^ 2 / s ^ 2) ∂randomGraphMeasure n) ≤ 2} ⊆ S_M0 n := by
      rintro s ⟨hs_pos, _, hle2⟩
      refine ⟨hs_pos, (integral_mono Integrable.of_finite Integrable.of_finite fun G ↦ ?_).trans hle2⟩
      dsimp only [Mc_fn, C_fn]
      have hnn : 0 ≤ M_jt n G := le_trans (abs_nonneg _) (le_max_left _ _)
      have htri1 : |X_chi n G| ≤ |X_chi n G - meanChi n| + |meanChi n| := by
        simpa using abs_add_le (X_chi n G - meanChi n) (meanChi n)
      have htri2 : |X_zeta n G| ≤ |X_zeta n G - meanZeta n| + |meanZeta n| := by
        simpa using abs_add_le (X_zeta n G - meanZeta n) (meanZeta n)
      have hle_sum : M_jt n G ≤ M_c n G + μ_jt := max_le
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
    have ht2 : Tendsto (fun n : ℕ ↦ max |meanChi n| |meanZeta n| / Real.sqrt (Real.log 2))
        atTop (nhds 0) := by
      simpa using (hmean_chi_zero.abs.max hmean_zeta_zero.abs).div_const (Real.sqrt (Real.log 2))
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
  have hsqExp_M0 : ∀ {M : ℝ}, 0 ≤ M →
      Tendsto (fun n : ℕ ↦
          ∫ G : LabeledGraph n, Real.exp (M * (M_jt n G) ^ 2) ∂randomGraphMeasure n)
        atTop (nhds 1) := fun hM ↦
    (tendsto_sqExpMoment_one_of_orliczPsi2_tendsto_zero
      (Ω := fun n ↦ LabeledGraph n) (ℙ := fun n ↦ randomGraphMeasure n) (Z := M_jt)
      (fun n ↦ (Integrable.of_finite : Integrable (M_jt n) (randomGraphMeasure n)).aestronglyMeasurable)
      (by filter_upwards [eventually_ge_atTop 2] with n hn2; rw [hS_M0_int n]; exact (hpsi2_M0 hn2).1)
      (by simpa only [hS_M0_int] using hpsi2_M0_zero) hM).2
  have hlp_M0 : ∀ {p : ℝ}, 1 ≤ p →
      Tendsto (fun n : ℕ ↦ ∫ G : LabeledGraph n, (M_jt n G) ^ p ∂randomGraphMeasure n)
        atTop (nhds 0) := by
    intro p hp
    have hraw := (tendsto_lp_zero_of_orliczPsi2_tendsto_zero
      (Ω := fun n ↦ LabeledGraph n) (ℙ := fun n ↦ randomGraphMeasure n) (Z := M_jt)
      (fun n ↦ (Integrable.of_finite : Integrable (M_jt n) (randomGraphMeasure n)).aestronglyMeasurable)
      (by filter_upwards [eventually_ge_atTop 2] with n hn2; rw [hS_M0_int n]; exact (hpsi2_M0 hn2).1)
      (by simpa only [hS_M0_int] using hpsi2_M0_zero) hp).2
    refine hraw.congr fun n ↦ integral_congr_ae (Eventually.of_forall fun G ↦ ?_)
    dsimp only; rw [abs_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))]
  -- 5. Running-supremum `SupJt` (`u₄`) Orlicz `ψ₂`, square-exponential, and `L^p`:
  have hsup_jt_coupl : ∀ {Ω : Type u₄} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
      (G : ∀ m : ℕ, Ω → LabeledGraph m),
      (∀ m : ℕ, 2 ≤ m → Measure.map (G m) ℙ = randomGraphMeasure m) →
      let SupMeanJt : ℕ → ℝ := fun n ↦ ⨆ m : {m : ℕ // n ≤ m}, max |meanChi m.1| |meanZeta m.1|
      let SupJt : ℕ → Ω → ℝ := fun n ω ↦ ⨆ m : {m : ℕ // n ≤ m}, M_jt m.1 (G m.1 ω)
      let S_supJt : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 < s ∧
        Integrable (fun ω ↦ Real.exp ((SupJt n ω) ^ 2 / s ^ 2)) ℙ ∧
        (∫ ω : Ω, Real.exp ((SupJt n ω) ^ 2 / s ^ 2) ∂ℙ) ≤ 2}
      (∀ {n : ℕ}, 2 ≤ n →
        BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ max |meanChi m.1| |meanZeta m.1|) ∧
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
    intro Ω _ ℙ _ G hMarg SupMeanJt SupJt S_supJt
    obtain ⟨hRegChi, _, _, _, _⟩ := hsup0_chi ℙ G hMarg
    obtain ⟨hRegZeta, _, _, _, _⟩ := hsup0_zeta ℙ G hMarg
    have hCenterBdd_u4 : ∀ {n : ℕ}, Real.exp 12 ≤ (n : ℝ) →
        ((∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X_chi m.1 (G m.1 ω) - meanChi m.1|)) ∧
          AEStronglyMeasurable (fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X_chi m.1 (G m.1 ω) - meanChi m.1|) ℙ) ∧
        ((∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X_zeta m.1 (G m.1 ω) - meanZeta m.1|)) ∧
          AEStronglyMeasurable (fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X_zeta m.1 (G m.1 ω) - meanZeta m.1|) ℙ) := by
      intro n hn12
      have hn2 : 2 ≤ n := by
        have hgt : (2 : ℝ) < (n : ℝ) := lt_of_lt_of_le
          (lt_trans (lt_trans (by norm_num) Real.exp_one_gt_d9) (Real.exp_lt_exp.mpr (by norm_num))) hn12
        have hlt : 2 < n := by exact_mod_cast hgt
        omega
      obtain ⟨⟨Bm1, hBm1⟩, hBx1, _⟩ := hRegChi hn2
      obtain ⟨⟨Bm2, hBm2⟩, hBx2, _⟩ := hRegZeta hn2
      have hmk : ∀ (X : ∀ m : ℕ, LabeledGraph m → ℝ) (meanX : ℕ → ℝ) (Bm : ℝ)
          (hBm : ∀ x ∈ Set.range (fun m : {m : ℕ // n ≤ m} ↦ |meanX m.1|), x ≤ Bm)
          (hBx : ∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X m.1 (G m.1 ω)|)),
          (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X m.1 (G m.1 ω) - meanX m.1|)) ∧
            AEStronglyMeasurable (fun ω ↦ ⨆ m : {m : ℕ // n ≤ m}, |X m.1 (G m.1 ω) - meanX m.1|) ℙ := by
        intro X meanX Bm hBm hBx
        have hae_b : ∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ |X m.1 (G m.1 ω) - meanX m.1|) := by
          filter_upwards [hBx] with ω ⟨Bx, hBx_ω⟩
          refine ⟨Bx + Bm, ?_⟩
          rintro _ ⟨m, rfl⟩
          exact (abs_sub _ _).trans (add_le_add (hBx_ω ⟨m, rfl⟩) (hBm _ ⟨m, rfl⟩))
        let fk : ℕ → Ω → ℝ := fun k ω ↦ |X (n + k) (G (n + k) ω) - meanX (n + k)|
        have hfk_aem : ∀ k : ℕ, AEMeasurable (fk k) ℙ := fun k ↦
          (measurable_of_finite (fun H : LabeledGraph (n + k) ↦ |X (n + k) H - meanX (n + k)|)).comp_aemeasurable
            (aemeasurable_of_map_eq_randomGraphMeasure (hMarg (n + k) (by omega)))
        let fk' : ℕ → Ω → ℝ := fun k ↦ (hfk_aem k).mk (fk k)
        have hfk'_meas : ∀ k : ℕ, Measurable (fk' k) := fun k ↦ (hfk_aem k).measurable_mk
        have hfk'_ae : ∀ᵐ ω ∂ℙ, ∀ k : ℕ, fk' k ω = fk k ω := ae_all_iff.mpr fun k ↦ (hfk_aem k).ae_eq_mk.symm
        let mk' : ℕ → Ω → ℝ := fun K ω ↦ prefixMaxSeq_v15 (fun k ↦ fk' k ω) K
        have hmk'_meas : ∀ K : ℕ, Measurable (mk' K) := fun K ↦ measurable_prefixMaxSeq_v15 hfk'_meas K
        have hlim : ∀ᵐ ω ∂ℙ, Tendsto (fun K ↦ mk' K ω) atTop
            (nhds (⨆ m : {m : ℕ // n ≤ m}, |X m.1 (G m.1 ω) - meanX m.1|)) := by
          filter_upwards [hae_b, hfk'_ae] with ω hBdd hEq
          have habs_k : ∀ k : ℕ, |fk' k ω| = fk k ω := fun k ↦ by rw [hEq k]; exact abs_of_nonneg (abs_nonneg _)
          have hle_s : ∀ K : ℕ, mk' K ω ≤ ⨆ m : {m : ℕ // n ≤ m}, |X m.1 (G m.1 ω) - meanX m.1| := fun K ↦
            prefixMaxSeq_le_of_forall_v15 _ K fun j _ ↦ by
              rw [habs_k j]; exact le_ciSup hBdd (⟨n + j, Nat.le_add_right n j⟩ : {m : ℕ // n ≤ m})
          have hBddM : BddAbove (Set.range fun K : ℕ ↦ mk' K ω) := ⟨_, by rintro _ ⟨K, rfl⟩; exact hle_s K⟩
          have hsup_eq : (⨆ m : {m : ℕ // n ≤ m}, |X m.1 (G m.1 ω) - meanX m.1|) = ⨆ K : ℕ, mk' K ω := by
            apply le_antisymm
            · refine ciSup_le fun ⟨m, hmn⟩ ↦ ?_
              have h1 : fk (m - n) ω ≤ mk' (m - n) ω := by
                rw [← habs_k (m - n)]; exact abs_le_prefixMaxSeq_v15 (fun k ↦ fk' k ω) le_rfl
              dsimp [fk] at h1; rw [Nat.add_sub_of_le hmn] at h1
              exact h1.trans (le_ciSup hBddM (m - n))
            · exact ciSup_le hle_s
          rw [hsup_eq]; exact tendsto_atTop_ciSup (fun a b hab ↦ prefixMaxSeq_mono_v15 _ hab) hBddM
        exact ⟨hae_b, aestronglyMeasurable_of_tendsto_ae atTop (fun K ↦ (hmk'_meas K).aestronglyMeasurable) hlim⟩
      exact ⟨hmk X_chi meanChi Bm1 hBm1 hBx1, hmk X_zeta meanZeta Bm2 hBm2 hBx2⟩
    have herr_jt_zero : Tendsto (fun m : ℕ ↦ max |meanChi m| |meanZeta m|) atTop (nhds 0) := by
      simpa using hmean_chi_zero.abs.max hmean_zeta_zero.abs
    have hSupMeanJt_zero : Tendsto SupMeanJt atTop (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro eps heps
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (herr_jt_zero.eventually (ge_mem_nhds (half_pos heps)))
      filter_upwards [eventually_ge_atTop N₀] with n hn
      have hnn : 0 ≤ SupMeanJt n := Real.iSup_nonneg fun _ ↦ le_trans (abs_nonneg _) (le_max_left _ _)
      have hle : SupMeanJt n ≤ eps / 2 := ciSup_le fun ⟨m, hmn⟩ ↦ hN₀ m (hn.trans hmn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith
    have hRegJt : ∀ {n : ℕ}, 2 ≤ n →
        BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ max |meanChi m.1| |meanZeta m.1|) ∧
        (∀ᵐ ω ∂ℙ, BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ M_jt m.1 (G m.1 ω))) ∧
        AEStronglyMeasurable (SupJt n) ℙ ∧
        (∀ᵐ ω ∂ℙ, 0 ≤ SupJt n ω) := by
      intro n hn2
      obtain ⟨⟨Bm1, hBm1⟩, hBx1, hAem1⟩ := hRegChi hn2
      obtain ⟨⟨Bm2, hBm2⟩, hBx2, hAem2⟩ := hRegZeta hn2
      have hBm_jt : BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ max |meanChi m.1| |meanZeta m.1|) :=
        ⟨max Bm1 Bm2, by rintro _ ⟨m, rfl⟩; exact max_le_max (hBm1 ⟨m, rfl⟩) (hBm2 ⟨m, rfl⟩)⟩
      have hae_jt_eq : ∀ᵐ ω ∂ℙ,
          BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ M_jt m.1 (G m.1 ω)) ∧
          0 ≤ SupJt n ω ∧
          SupJt n ω = max (⨆ m : {m : ℕ // n ≤ m}, |X_chi m.1 (G m.1 ω)|)
            (⨆ m : {m : ℕ // n ≤ m}, |X_zeta m.1 (G m.1 ω)|) := by
        filter_upwards [hBx1, hBx2] with ω hB1 hB2
        have ⟨B₁, hB₁⟩ := hB1
        have ⟨B₂, hB₂⟩ := hB2
        have hBjt : BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ M_jt m.1 (G m.1 ω)) :=
          ⟨max B₁ B₂, by rintro _ ⟨m, rfl⟩; exact max_le_max (hB₁ ⟨m, rfl⟩) (hB₂ ⟨m, rfl⟩)⟩
        have hnn : 0 ≤ SupJt n ω :=
          (le_trans (abs_nonneg _) (le_max_left _ _)).trans (le_ciSup hBjt ⟨n, le_rfl⟩)
        have heq : SupJt n ω = max (⨆ m : {m : ℕ // n ≤ m}, |X_chi m.1 (G m.1 ω)|)
            (⨆ m : {m : ℕ // n ≤ m}, |X_zeta m.1 (G m.1 ω)|) := by
          apply le_antisymm
          · exact ciSup_le fun m ↦ max_le_max (le_ciSup hB1 m) (le_ciSup hB2 m)
          · exact max_le
              (ciSup_le fun m ↦ (le_max_left _ _).trans (le_ciSup hBjt m))
              (ciSup_le fun m ↦ (le_max_right _ _).trans (le_ciSup hBjt m))
        exact ⟨hBjt, hnn, heq⟩
      have hAemMax : AEStronglyMeasurable
          (fun ω ↦ max (⨆ m : {m : ℕ // n ≤ m}, |X_chi m.1 (G m.1 ω)|)
            (⨆ m : {m : ℕ // n ≤ m}, |X_zeta m.1 (G m.1 ω)|)) ℙ := by
        have hsum_aem : AEStronglyMeasurable
            (fun ω ↦ (1 / 2 : ℝ) *
              ((⨆ m : {m : ℕ // n ≤ m}, |X_chi m.1 (G m.1 ω)|) +
                (⨆ m : {m : ℕ // n ≤ m}, |X_zeta m.1 (G m.1 ω)|) +
                ‖(⨆ m : {m : ℕ // n ≤ m}, |X_chi m.1 (G m.1 ω)|) -
                  (⨆ m : {m : ℕ // n ≤ m}, |X_zeta m.1 (G m.1 ω)|)‖)) ℙ :=
          ((hAem1.add hAem2).add (hAem1.sub hAem2).norm).const_mul (1 / 2 : ℝ)
        refine hsum_aem.congr (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [Real.norm_eq_abs]
        set a := ⨆ m : {m : ℕ // n ≤ m}, |X_chi m.1 (G m.1 ω)|
        set b := ⨆ m : {m : ℕ // n ≤ m}, |X_zeta m.1 (G m.1 ω)|
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab)]; ring
        · rw [max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr hba)]; ring
      have hAemJt : AEStronglyMeasurable (SupJt n) ℙ :=
        hAemMax.congr (hae_jt_eq.mono fun _ h ↦ h.2.2.symm)
      exact ⟨hBm_jt, hae_jt_eq.mono fun _ h ↦ h.1, hAemJt, hae_jt_eq.mono fun _ h ↦ h.2.1⟩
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
        joint2D_coupling_supMaxCenter_psi2_v15 r_ch r_co (fun k ↦ Psi (phaseDelta k)) ℙ G hMarg
          (fun hm12 ↦ (hCenterBdd_u4 hm12).1) (fun hm12 ↦ (hCenterBdd_u4 hm12).2) hn12
      obtain ⟨hconst, hsubadd⟩ := orliczPsi2_const_and_add_le ℙ
      obtain ⟨hSm_ne, _, hSm_eq⟩ := hconst (SupMeanJt n)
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
        have ht1 : |X_chi m.1 (G m.1 ω)| ≤ |X_chi m.1 (G m.1 ω) - meanChi m.1| + |meanChi m.1| := by
          simpa using abs_add_le (X_chi m.1 (G m.1 ω) - meanChi m.1) (meanChi m.1)
        have ht2 : |X_zeta m.1 (G m.1 ω)| ≤ |X_zeta m.1 (G m.1 ω) - meanZeta m.1| + |meanZeta m.1| := by
          simpa using abs_add_le (X_zeta m.1 (G m.1 ω) - meanZeta m.1) (meanZeta m.1)
        have hle_m : M_jt m.1 (G m.1 ω) ≤ M_c m.1 (G m.1 ω) + max |meanChi m.1| |meanZeta m.1| :=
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
  -- 6. Compact-uniform 2D CGF and MGF convergence on `[-T, T]²`:
  have hunif_2d : ∀ {T : ℝ}, 0 ≤ T →
      TendstoUniformlyOn
        (fun n (st : ℝ × ℝ) ↦
          Real.log (∫ G : LabeledGraph n,
            Real.exp (st.1 * X_chi n G + st.2 * X_zeta n G) ∂randomGraphMeasure n))
        (fun _ ↦ 0) atTop (Set.Icc (-T) T ×ˢ Set.Icc (-T) T) ∧
      TendstoUniformlyOn
        (fun n (st : ℝ × ℝ) ↦
          ∫ G : LabeledGraph n,
            Real.exp (st.1 * X_chi n G + st.2 * X_zeta n G) ∂randomGraphMeasure n)
        (fun _ ↦ 1) atTop (Set.Icc (-T) T ×ˢ Set.Icc (-T) T) ∧
      Tendsto
        (fun n : ℕ ↦ sSup ((fun st : ℝ × ℝ ↦
          |Real.log (∫ G : LabeledGraph n,
            Real.exp (st.1 * X_chi n G + st.2 * X_zeta n G) ∂randomGraphMeasure n)|) ''
          (Set.Icc (-T) T ×ˢ Set.Icc (-T) T)))
        atTop (nhds 0) ∧
      Tendsto
        (fun n : ℕ ↦ sSup ((fun st : ℝ × ℝ ↦
          |(∫ G : LabeledGraph n,
            Real.exp (st.1 * X_chi n G + st.2 * X_zeta n G) ∂randomGraphMeasure n) - 1|) ''
          (Set.Icc (-T) T ×ˢ Set.Icc (-T) T)))
        atTop (nhds 0) := by
    intro T hT
    set K2 : Set (ℝ × ℝ) := Set.Icc (-T) T ×ˢ Set.Icc (-T) T
    have hK2_ne : K2.Nonempty := ⟨(0, 0), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hK2_comp : IsCompact K2 := isCompact_Icc.prod isCompact_Icc
    let err2d : ℕ → ℝ := fun n ↦
      T * (|meanChi n| + |meanZeta n|) + T ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (2 * (n : ℝ))
    have herr_lim : Tendsto err2d atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ T * (|meanChi n| + |meanZeta n|)) atTop (nhds 0) := by
        simpa using (hmean_chi_zero.abs.add hmean_zeta_zero.abs).const_mul T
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
            Real.exp (st.1 * X_chi n G + st.2 * X_zeta n G) ∂randomGraphMeasure n)| ≤ err2d n := by
      intro n hn2 st ⟨hs, ht⟩
      have hs_abs : |st.1| ≤ T := abs_le.mpr hs
      have ht_abs : |st.2| ≤ T := abs_le.mpr ht
      have hst_sq : (|st.1| + |st.2|) ^ 2 ≤ 4 * T ^ 2 := by
        calc (|st.1| + |st.2|) ^ 2 ≤ (2 * T) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
          _ = 4 * T ^ 2 := by ring
      obtain ⟨hlo, hhi⟩ := joint2D_cgf_bounds_v15 r_ch r_co (fun k ↦ Psi (phaseDelta k)) hn2 st.1 st.2
      have hlin_abs : |st.1 * meanChi n + st.2 * meanZeta n| ≤ T * (|meanChi n| + |meanZeta n|) := by
        calc |st.1 * meanChi n + st.2 * meanZeta n|
            ≤ |st.1 * meanChi n| + |st.2 * meanZeta n| := abs_add_le _ _
          _ = |st.1| * |meanChi n| + |st.2| * |meanZeta n| := by rw [abs_mul, abs_mul]
          _ ≤ T * |meanChi n| + T * |meanZeta n| := add_le_add
                (mul_le_mul_of_nonneg_right hs_abs (abs_nonneg _))
                (mul_le_mul_of_nonneg_right ht_abs (abs_nonneg _))
          _ = T * (|meanChi n| + |meanZeta n|) := by ring
      have hquad : (|st.1| + |st.2|) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ)) ≤
          T ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (2 * (n : ℝ)) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        calc (|st.1| + |st.2|) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ))
            ≤ (4 * T ^ 2) * (Real.logb 2 (n : ℝ)) ^ 6 / (8 * (n : ℝ)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hst_sq (by positivity)) (by positivity)
          _ = T ^ 2 * (Real.logb 2 (n : ℝ)) ^ 6 / (2 * (n : ℝ)) := by field_simp [hn_pos.ne']; ring
      obtain ⟨hlin_lo, hlin_hi⟩ := abs_le.mp hlin_abs
      dsimp [err2d, X_chi, X_zeta, meanChi, meanZeta] at hlo hhi hlin_lo hlin_hi ⊢
      exact abs_le.mpr ⟨by linarith [abs_nonneg (meanChi n), abs_nonneg (meanZeta n), hT, hquad],
        by linarith⟩
    have hmgf_pos : ∀ n : ℕ, ∀ st : ℝ × ℝ,
        0 < ∫ G : LabeledGraph n, Real.exp (st.1 * X_chi n G + st.2 * X_zeta n G) ∂randomGraphMeasure n := by
      intro n st
      by_contra hnp
      have heq0 : (∫ G : LabeledGraph n, Real.exp (st.1 * X_chi n G + st.2 * X_zeta n G) ∂randomGraphMeasure n) = 0 :=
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
      linarith
    have hmgf_pt : ∀ {n : ℕ}, 2 ≤ n → err2d n ≤ 1 → ∀ st ∈ K2,
        |(∫ G : LabeledGraph n,
            Real.exp (st.1 * X_chi n G + st.2 * X_zeta n G) ∂randomGraphMeasure n) - 1| ≤
          Real.exp 1 * err2d n := by
      intro n hn2 herr1 st hst
      have hc := hcgf_pt hn2 st hst
      rw [← Real.exp_log (hmgf_pos n st)]
      exact (abs_exp_sub_one_le_exp_one_mul_v15 (hc.trans herr1)).trans
        (mul_le_mul_of_nonneg_left hc (Real.exp_pos 1).le)
    have hcont_mgf : ∀ n : ℕ, Continuous (fun st : ℝ × ℝ ↦
        ∫ G : LabeledGraph n, Real.exp (st.1 * X_chi n G + st.2 * X_zeta n G) ∂randomGraphMeasure n) := by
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
      exact (hmgf_pt hn2 h1 st hst).trans_lt (by linarith)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_lim
        (Eventually.of_forall fun n ↦
          (abs_nonneg _).trans (le_csSup
            ((hK2_comp.image (continuous_abs.comp ((hcont_mgf n).log fun st ↦ (hmgf_pos n st).ne'))).bddAbove)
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
  exact ⟨htail_jt, hunion_jt, hae_jt, hmean_chi_zero, hmean_zeta_zero, hmean_jt_zero,
    hpsi2_M0, hpsi2_M0_zero, hsup_jt_coupl, hsqExp_M0, hlp_M0, hunif_2d⟩

end

end Erdos625HP

