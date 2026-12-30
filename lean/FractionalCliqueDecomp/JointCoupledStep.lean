module

public import FractionalCliqueDecomp.JointCoupled

/-!
# Coupled Fixed-Point Existence, Row-Mass Contradiction, and Inductive Step Transfer

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module completes the upgraded coupled general-$r$ simultaneous vertex-and-edge reweighting
engine:
1. **Coupled Map & Box Invariance** (`InCoupledBox`, `coupledMap_mem_box`): maps
   `(m, y, f) ↦ (m⁺, y⁺, f⁺)` inside the compact convex box `m_i ∈ [1 - L, 1]`, `∫ (1 - m_i) ≤ z`,
   `y_i ∈ [0, 1]`, `f_{ij} = f_{ji} ∈ [0, 1]`, `f_{ii} = 0`.
2. **Exact Fixed Point** (`exists_exact_fixed_point_coupled`): retracts the standard simplex onto
   `InCoupledBox`, verifies Lipschitz continuity via `JointReweighting.lip_*`, and applies
   `exists_exact_fixed_point_simplex` to obtain an **exact** fixed point `(m*, y*, f*)`.
3. **Joint Row-Mass Contradiction** (`coupled_row_bound`): proves `H_i ≤ h` for every vertex at
   any exact fixed point, charging vertex-mass loss and quadratic degree variation simultaneously
   via the exact vertex identity, weighted Cauchy–Schwarz, pure algebraic `(T, a)` monotonicity and
   convexity, and the `CoupledCert` Bernstein slice bound.
4. **Exact Link Lifting & Cancellation** (`coupled_step_transfer`): establishes
   `CoupledCert r β d z L lam kap → P_prop (r - 1) β → P_prop r d`.
-/

@[expose] public section

namespace FractionalCliqueDecomp

open Finset BigOperators

/-! ### 1. Coupled Map Definitions and Box Invariance -/

section CoupledMap

/-- Admissible compact convex box for the coupled triple `(m, y, f)`. -/
def InCoupledBox {n : ℕ} (WG : WeightedGraph (Fin n)) (z L : ℝ)
    (m y : Fin n → ℝ) (f : Fin n → Fin n → ℝ) : Prop :=
  (∀ i, 1 - L ≤ m i ∧ m i ≤ 1) ∧
  (∑ i : Fin n, WG.μ i * (1 - m i) ≤ z) ∧
  (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
  (∀ i j, 0 ≤ f i j ∧ f i j ≤ 1) ∧
  (∀ i j, f i j = f j i) ∧
  (∀ i, f i i = 0)

/-- Dynamic link budget `h(m) = β * (N - d) - d`. -/
noncomputable def coupledHBudget {n : ℕ} (WG : WeightedGraph (Fin n)) (β d : ℝ) (m : Fin n → ℝ) : ℝ :=
  β * (jointN WG m - d) - d

/-- Dynamic vertex-budget scale `v(m) = h(m) / r`. -/
noncomputable def coupledV {n : ℕ} (WG : WeightedGraph (Fin n)) (r : ℕ) (β d : ℝ) (m : Fin n → ℝ) : ℝ :=
  coupledHBudget WG β d m / (r : ℝ)

/-- Dynamic cancellation constant `S(m) = N - 2d - 2v(m)`. -/
noncomputable def coupledS {n : ℕ} (WG : WeightedGraph (Fin n)) (r : ℕ) (β d : ℝ) (m : Fin n → ℝ) : ℝ :=
  jointN WG m - 2 * d - 2 * coupledV WG r β d m

/-- Coupled vertex potential `P_i = d - a_i' + v(m) * (1 - y_i)`. -/
noncomputable def coupledP {n : ℕ} (WG : WeightedGraph (Fin n)) (r : ℕ) (β d : ℝ)
    (m y : Fin n → ℝ) (i : Fin n) : ℝ :=
  d - jointA WG m i + coupledV WG r β d m * (1 - y i)

/-- Coupled vertex factor `t_i = √(1 + 2 P_i / S)`. -/
noncomputable def coupledT {n : ℕ} (WG : WeightedGraph (Fin n)) (r : ℕ) (β d : ℝ)
    (m y : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.sqrt (1 + 2 * coupledP WG r β d m y i / coupledS WG r β d m)

/-- Coupled update `m⁺_i = 1 / t_i`. -/
noncomputable def coupledMPlus {n : ℕ} (WG : WeightedGraph (Fin n)) (r : ℕ) (β d : ℝ)
    (m y : Fin n → ℝ) (i : Fin n) : ℝ :=
  1 / coupledT WG r β d m y i

/-- Coupled update `y⁺_i = min 1 (H_i / h(m))`. -/
noncomputable def coupledYPlus {n : ℕ} (WG : WeightedGraph (Fin n)) (β d : ℝ)
    (m : Fin n → ℝ) (f : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  min 1 (jointH WG m f i / coupledHBudget WG β d m)

/-- Coupled pair-correction update `f⁺_{ij}` (`0` on the diagonal). -/
noncomputable def coupledFPlus {n : ℕ} (WG : WeightedGraph (Fin n)) (r : ℕ) (β d : ℝ)
    (m y : Fin n → ℝ) (f : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0
  else ((r : ℝ) * jointB WG m i j +
        ((r : ℝ) / 2) * coupledS WG r β d m *
          (coupledT WG r β d m y i - coupledT WG r β d m y j) ^ 2 +
        jointR WG m f i j + jointR WG m f j i) /
       (((r : ℝ) - 2) * jointC WG m i j)

/-- Elementary bounds at any point of `InCoupledBox WG z L`. -/
lemma coupled_basic_bounds {n r : ℕ} {β d z L lam kap : ℝ}
    (hC : CoupledCert r β d z L lam kap) (WG : WeightedGraph (Fin n))
    (hdef : HasDeficitAtMost WG d) {m y : Fin n → ℝ} {f : Fin n → Fin n → ℝ}
    (hbox : InCoupledBox WG z L m y f) :
    (1 - z ≤ jointN WG m ∧ jointN WG m ≤ 1) ∧
    (∀ i, 0 ≤ jointA WG m i ∧ jointA WG m i ≤ d) ∧
    (0 < β * (1 - z - d) - d ∧ β * (1 - z - d) - d ≤ coupledHBudget WG β d m) ∧
    (coupledV WG r β d m ≤ (β * (1 - d) - d) / (r : ℝ) ∧ 0 < coupledV WG r β d m) ∧
    (0 < (1 - z - 2 * d) - 2 * (β * (1 - z - d) - d) / (r : ℝ) ∧
      (1 - z - 2 * d) - 2 * (β * (1 - z - d) - d) / (r : ℝ) ≤ coupledS WG r β d m) ∧
    (∀ i, 0 ≤ coupledP WG r β d m y i ∧ coupledP WG r β d m y i ≤ d + (β * (1 - d) - d) / (r : ℝ)) ∧
    (∀ i j, 1 - z - 2 * d + jointB WG m i j ≤ jointC WG m i j ∧ 0 < 1 - z - 2 * d) := by
  rcases hbox with ⟨hm, hzm, hy, hf, _, _⟩
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hC.hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have h1mL : 0 < 1 - L := by linarith [hC.hL1]
  have hm_nn : ∀ i, 0 ≤ m i := fun i => le_trans (le_of_lt h1mL) (hm i).1
  have hN_ge : 1 - z ≤ jointN WG m := by
    have hid : 1 - jointN WG m = ∑ i : Fin n, WG.μ i * (1 - m i) := by
      calc 1 - jointN WG m = (∑ i : Fin n, WG.μ i) - ∑ i : Fin n, WG.μ i * m i := by
            rw [WG.hμ_sum]; rfl
        _ = ∑ i : Fin n, (WG.μ i - WG.μ i * m i) := (Finset.sum_sub_distrib _ _).symm
        _ = ∑ i : Fin n, WG.μ i * (1 - m i) := Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hN_le : jointN WG m ≤ 1 := by
    calc jointN WG m = ∑ i : Fin n, WG.μ i * m i := rfl
      _ ≤ ∑ i : Fin n, WG.μ i := Finset.sum_le_sum fun i _ =>
          mul_le_of_le_one_right (le_of_lt (WG.hμ_pos i)) (hm i).2
      _ = 1 := WG.hμ_sum
  have ha_bd : ∀ i, 0 ≤ jointA WG m i ∧ jointA WG m i ≤ d := fun i => by
    constructor
    · exact Finset.sum_nonneg fun l _ =>
        mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos l)) (hm_nn l)) (by linarith [WG.hW_le_one i l])
    · calc jointA WG m i
          ≤ ∑ l : Fin n, WG.μ l * (1 - WG.W i l) := Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_right (le_of_lt (WG.hμ_pos l)) (hm l).2) (by linarith [WG.hW_le_one i l])
        _ ≤ d := hdef i
  have hh_ge : β * (1 - z - d) - d ≤ coupledHBudget WG β d m := by
    dsimp only [coupledHBudget]; nlinarith [hC.hβ0]
  have hh_le : coupledHBudget WG β d m ≤ β * (1 - d) - d := by
    dsimp only [coupledHBudget]; nlinarith [hC.hβ0]
  have hv_le : coupledV WG r β d m ≤ (β * (1 - d) - d) / (r : ℝ) :=
    div_le_div_of_nonneg_right hh_le (le_of_lt hr_pos)
  have hv_pos : 0 < coupledV WG r β d m :=
    div_pos (lt_of_lt_of_le hC.hh0 hh_ge) hr_pos
  -- Since 2 * β / r < 1 (from 2*v0 < D0 or S0 > d), S(m) = (1 - 2β/r)*N + ... increases with N!
  have h2β_lt_r : 2 * β < (r : ℝ) := by
    have hD0_le : 1 - z - 2 * d < 1 := by linarith [hC.hd, hC.hz0]
    have h1 : 2 * (β * (1 - d) - d) < (1 - z - 2 * d) * (r : ℝ) :=
      (div_lt_iff₀ hr_pos).mp (by
        have heq : 2 * ((β * (1 - d) - d) / (r : ℝ)) = 2 * (β * (1 - d) - d) / (r : ℝ) := by ring
        linarith [hC.hv0_half])
    have h1md : 0 < 1 - d := by
      have : 0 < ((r : ℝ) - 2) * (1 - z - 2 * d) := lt_trans (by linarith [hC.hd]) hC.hqD0
      have : 0 < 1 - z - 2 * d := by nlinarith
      linarith [hC.hz0, hC.hd]
    have h2 : (1 - z - 2 * d) * (r : ℝ) + 2 * d < (r : ℝ) * (1 - d) := by nlinarith [hC.hd, hC.hz0, hr4]
    nlinarith [h1, h2, h1md]
  have hS_ge : (1 - z - 2 * d) - 2 * (β * (1 - z - d) - d) / (r : ℝ) ≤ coupledS WG r β d m := by
    dsimp only [coupledS, coupledV, coupledHBudget]
    have hdiff : (jointN WG m - 2 * d - 2 * ((β * (jointN WG m - d) - d) / (r : ℝ))) -
        ((1 - z - 2 * d) - 2 * (β * (1 - z - d) - d) / (r : ℝ)) =
        (jointN WG m - (1 - z)) * (1 - 2 * β / (r : ℝ)) := by ring
    have hfac : 0 ≤ 1 - 2 * β / (r : ℝ) := by
      rw [sub_nonneg, div_le_one hr_pos]; linarith
    have hnn : 0 ≤ (jointN WG m - (1 - z)) * (1 - 2 * β / (r : ℝ)) :=
      mul_nonneg (by linarith) hfac
    linarith
  have hS0_pos : 0 < (1 - z - 2 * d) - 2 * (β * (1 - z - d) - d) / (r : ℝ) := lt_trans hC.hd hC.hS0
  have hP_bd : ∀ i, 0 ≤ coupledP WG r β d m y i ∧ coupledP WG r β d m y i ≤ d + (β * (1 - d) - d) / (r : ℝ) := fun i => by
    dsimp only [coupledP]
    have h1y : 0 ≤ 1 - y i := by linarith [(hy i).2]
    have hvy_nn : 0 ≤ coupledV WG r β d m * (1 - y i) := mul_nonneg (le_of_lt hv_pos) h1y
    have hvy_le : coupledV WG r β d m * (1 - y i) ≤ (β * (1 - d) - d) / (r : ℝ) := by
      calc coupledV WG r β d m * (1 - y i) ≤ coupledV WG r β d m * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [(hy i).1]) (le_of_lt hv_pos)
        _ = coupledV WG r β d m := mul_one _
        _ ≤ (β * (1 - d) - d) / (r : ℝ) := hv_le
    exact ⟨by linarith [(ha_bd i).2], by linarith [(ha_bd i).1]⟩
  have hD0_pos : 0 < 1 - z - 2 * d := by
    have : 0 < ((r : ℝ) - 2) * (1 - z - 2 * d) := lt_trans (by linarith [hC.hd]) hC.hqD0
    nlinarith
  have hC_ge : ∀ i j, 1 - z - 2 * d + jointB WG m i j ≤ jointC WG m i j ∧ 0 < 1 - z - 2 * d := fun i j => by
    rw [jointC_identity]
    exact ⟨by linarith [(ha_bd i).2, (ha_bd j).2], hD0_pos⟩
  exact ⟨⟨hN_ge, hN_le⟩, ha_bd, ⟨hC.hh0, hh_ge⟩, ⟨hv_le, hv_pos⟩, ⟨hS0_pos, hS_ge⟩, hP_bd, hC_ge⟩

/-- Box invariance: `(m⁺, y⁺, f⁺) ∈ InCoupledBox WG z L` whenever `(m, y, f) ∈ InCoupledBox WG z L`. -/
theorem coupledMap_mem_box {n r : ℕ} {β d z L lam kap : ℝ}
    (hC : CoupledCert r β d z L lam kap) (WG : WeightedGraph (Fin n))
    (hdef : HasDeficitAtMost WG d)
    (hexc : ∑ i : Fin n, WG.μ i * (d - ∑ j : Fin n, WG.μ j * (1 - WG.W i j)) ≤
      ((r : ℝ) - 1) * d ^ 2 / 4)
    {m y : Fin n → ℝ} {f : Fin n → Fin n → ℝ}
    (hbox : InCoupledBox WG z L m y f) :
    InCoupledBox WG z L (coupledMPlus WG r β d m y) (coupledYPlus WG β d m f)
      (coupledFPlus WG r β d m y f) := by
  have hb := coupled_basic_bounds hC WG hdef hbox
  rcases hb with ⟨⟨hN_ge, hN_le⟩, ha_bd, ⟨hh0, hh_ge⟩, ⟨hv_le, hv_pos⟩, ⟨hS0_pos, hS_ge⟩, hP_bd, hC_ge⟩
  rcases hbox with ⟨hm, hzm, hy, hf, hfsymm, hfdiag⟩
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hC.hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (r : ℝ) - 2 := by linarith
  have hS_pos : 0 < coupledS WG r β d m := lt_of_lt_of_le hS0_pos hS_ge
  have h1mL : 0 < 1 - L := by linarith [hC.hL1]
  have hm_nn : ∀ i, 0 ≤ m i := fun i => le_trans (le_of_lt h1mL) (hm i).1
  set S0 : ℝ := (1 - z - 2 * d) - 2 * (β * (1 - z - d) - d) / (r : ℝ)
  set v0 : ℝ := (β * (1 - d) - d) / (r : ℝ)
  have ht_ge1 : ∀ i, 1 ≤ coupledT WG r β d m y i := fun i => by
    dsimp only [coupledT]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hP_bd i).1) (le_of_lt hS_pos)])
  have ht_sq : ∀ i, coupledT WG r β d m y i ^ 2 = 1 + 2 * coupledP WG r β d m y i / coupledS WG r β d m := fun i =>
    Real.sq_sqrt (by linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hP_bd i).1) (le_of_lt hS_pos)])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. 1 - L ≤ m⁺ i ≤ 1
    intro i
    have hti : 0 < coupledT WG r β d m y i := lt_of_lt_of_le one_pos (ht_ge1 i)
    constructor
    · dsimp only [coupledMPlus]
      rw [le_div_iff₀ hti]
      have hsq_le : ((1 - L) * coupledT WG r β d m y i) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, ht_sq i, one_pow]
        have hfrac : 2 * coupledP WG r β d m y i / coupledS WG r β d m ≤ 2 * (d + v0) / S0 :=
          div_le_div₀ (by linarith [hC.hd, hv_pos, hv_le]) (by linarith [(hP_bd i).2]) hS0_pos hS_ge
        have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 + 2 * coupledP WG r β d m y i / coupledS WG r β d m ≤
          1 + 2 * (d + v0) / S0) (sq_nonneg (1 - L))
        exact le_trans hmul (le_of_lt hC.hboxL)
      nlinarith [mul_pos h1mL hti]
    · dsimp only [coupledMPlus]; exact (div_le_one hti).mpr (ht_ge1 i)
  · -- 2. ∑ μ_i (1 - m⁺_i) ≤ z
    have h1mm : ∀ i, 1 - coupledMPlus WG r β d m y i ≤ coupledP WG r β d m y i / S0 := fun i => by
      have hti : 1 ≤ coupledT WG r β d m y i := ht_ge1 i
      have hti_pos : 0 < coupledT WG r β d m y i := lt_of_lt_of_le one_pos hti
      dsimp only [coupledMPlus]
      have h1 : 1 - 1 / coupledT WG r β d m y i ≤ coupledP WG r β d m y i / coupledS WG r β d m := by
        have hnum : (1 - 1 / coupledT WG r β d m y i) * (coupledT WG r β d m y i * (coupledT WG r β d m y i + 1)) =
            coupledT WG r β d m y i ^ 2 - 1 := by
          have hne : coupledT WG r β d m y i ≠ 0 := ne_of_gt hti_pos
          field_simp [hne]; ring
        have hge2 : 2 ≤ coupledT WG r β d m y i * (coupledT WG r β d m y i + 1) := by nlinarith
        have hnn : 0 ≤ 1 - 1 / coupledT WG r β d m y i := by
          rw [sub_nonneg]; exact (div_le_one hti_pos).mpr hti
        have h2 : 2 * (1 - 1 / coupledT WG r β d m y i) ≤ coupledT WG r β d m y i ^ 2 - 1 := by nlinarith
        rw [ht_sq i] at h2
        have hmul2 : 2 * (coupledP WG r β d m y i / coupledS WG r β d m) =
            2 * coupledP WG r β d m y i / coupledS WG r β d m := by ring
        linarith
      exact le_trans h1 (div_le_div_of_nonneg_left (hP_bd i).1 hS0_pos hS_ge)
    have hsumP : ∑ i : Fin n, WG.μ i * coupledP WG r β d m y i ≤
        ((r : ℝ) - 1) / 4 * d ^ 2 + d * z + v0 := by
      have hsplit : ∑ i : Fin n, WG.μ i * coupledP WG r β d m y i =
          (∑ i : Fin n, WG.μ i * (d - ∑ j : Fin n, WG.μ j * (1 - WG.W i j))) +
          (∑ j : Fin n, WG.μ j * (1 - m j) * (∑ i : Fin n, WG.μ i * (1 - WG.W j i))) +
          coupledV WG r β d m * (∑ i : Fin n, WG.μ i * (1 - y i)) := by
        have hterm : ∀ i : Fin n, WG.μ i * coupledP WG r β d m y i =
            WG.μ i * (d - ∑ j : Fin n, WG.μ j * (1 - WG.W i j)) +
            (∑ j : Fin n, WG.μ i * WG.μ j * (1 - m j) * (1 - WG.W i j)) +
            coupledV WG r β d m * (WG.μ i * (1 - y i)) := fun i => by
          dsimp only [coupledP, jointA, jointNu]
          have hsub : (∑ j : Fin n, WG.μ j * (1 - WG.W i j)) - ∑ j : Fin n, WG.μ j * m j * (1 - WG.W i j) =
              ∑ j : Fin n, WG.μ j * (1 - m j) * (1 - WG.W i j) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          have hmul : WG.μ i * ∑ j : Fin n, WG.μ j * (1 - m j) * (1 - WG.W i j) =
              ∑ j : Fin n, WG.μ i * WG.μ j * (1 - m j) * (1 - WG.W i j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [← hmul, ← hsub]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1; congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [WG.hW_symm i j]; ring
      rw [hsplit]
      have hterm2 : ∑ j : Fin n, WG.μ j * (1 - m j) * (∑ i : Fin n, WG.μ i * (1 - WG.W j i)) ≤ d * z := by
        calc ∑ j : Fin n, WG.μ j * (1 - m j) * (∑ i : Fin n, WG.μ i * (1 - WG.W j i))
            ≤ ∑ j : Fin n, WG.μ j * (1 - m j) * d := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hdef j)
                (mul_nonneg (le_of_lt (WG.hμ_pos j)) (by linarith [(hm j).2]))
          _ = (∑ j : Fin n, WG.μ j * (1 - m j)) * d := (Finset.sum_mul _ _ _).symm
          _ ≤ z * d := mul_le_mul_of_nonneg_right hzm (le_of_lt hC.hd)
          _ = d * z := by ring
      have hterm3 : coupledV WG r β d m * (∑ i : Fin n, WG.μ i * (1 - y i)) ≤ v0 := by
        have hsum1y : ∑ i : Fin n, WG.μ i * (1 - y i) ≤ 1 := by
          calc ∑ i : Fin n, WG.μ i * (1 - y i) ≤ ∑ i : Fin n, WG.μ i :=
                Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (le_of_lt (WG.hμ_pos i)) (by linarith [(hy i).1])
            _ = 1 := WG.hμ_sum
        calc coupledV WG r β d m * (∑ i : Fin n, WG.μ i * (1 - y i))
            ≤ coupledV WG r β d m * 1 := mul_le_mul_of_nonneg_left hsum1y (le_of_lt hv_pos)
          _ = coupledV WG r β d m := mul_one _
          _ ≤ v0 := hv_le
      have hterm1 : ∑ i : Fin n, WG.μ i * (d - ∑ j : Fin n, WG.μ j * (1 - WG.W i j)) ≤
          ((r : ℝ) - 1) / 4 * d ^ 2 := by linarith [hexc]
      linarith
    calc ∑ i : Fin n, WG.μ i * (1 - coupledMPlus WG r β d m y i)
        ≤ ∑ i : Fin n, WG.μ i * (coupledP WG r β d m y i / S0) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (h1mm i) (le_of_lt (WG.hμ_pos i))
      _ = (∑ i : Fin n, WG.μ i * coupledP WG r β d m y i) / S0 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (((r : ℝ) - 1) / 4 * d ^ 2 + d * z + v0) / S0 := div_le_div_of_nonneg_right hsumP (le_of_lt hS0_pos)
      _ ≤ z := le_of_lt hC.hboxZ
  · -- 3. 0 ≤ y⁺ i ≤ 1
    intro i
    dsimp only [coupledYPlus]
    have hH_nn : 0 ≤ jointH WG m f i := Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos j)) (hm_nn j)) (WG.hW_nonneg i j)) (hf i j).1
    exact ⟨le_min zero_le_one (div_nonneg hH_nn (le_of_lt (lt_of_lt_of_le hh0 hh_ge))), min_le_left _ _⟩
  · -- 4. 0 ≤ f⁺ i j ≤ 1
    intro i j
    dsimp only [coupledFPlus]
    split_ifs with hij
    · exact ⟨le_refl 0, zero_le_one⟩
    · have hB_nn : 0 ≤ jointB WG m i j := Finset.sum_nonneg fun l _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos l)) (hm_nn l))
          (by linarith [WG.hW_le_one i l])) (by linarith [WG.hW_le_one j l])
      have hB_le : jointB WG m i j ≤ d := by
        calc jointB WG m i j
            ≤ jointA WG m i := Finset.sum_le_sum fun l _ =>
              mul_le_of_le_one_right (mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos l)) (hm_nn l))
                (by linarith [WG.hW_le_one i l])) (by linarith [WG.hW_nonneg j l])
          _ ≤ d := (ha_bd i).2
      have hR_nn : ∀ u v, 0 ≤ jointR WG m f u v := fun u v => Finset.sum_nonneg fun l _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos l)) (hm_nn l))
          (WG.hW_nonneg u l)) (hf u l).1) (by linarith [WG.hW_le_one v l])
      have hR_le : ∀ u v, jointR WG m f u v ≤ d := fun u v => by
        calc jointR WG m f u v
            ≤ jointA WG m v := Finset.sum_le_sum fun l _ => by
              have hwf : WG.W u l * f u l ≤ 1 := by nlinarith [WG.hW_nonneg u l, WG.hW_le_one u l, (hf u l).1, (hf u l).2]
              have hnn : 0 ≤ jointNu WG m l * (1 - WG.W v l) :=
                mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos l)) (hm_nn l)) (by linarith [WG.hW_le_one v l])
              have h1 : jointNu WG m l * WG.W u l * f u l * (1 - WG.W v l) =
                  (jointNu WG m l * (1 - WG.W v l)) * (WG.W u l * f u l) := by ring
              rw [h1]; exact mul_le_of_le_one_right hnn hwf
          _ ≤ d := (ha_bd v).2
      have hC_pos : 0 < jointC WG m i j := by linarith [(hC_ge i j).1, (hC_ge i j).2, hB_nn]
      have hC_geD : 1 - z - 2 * d ≤ jointC WG m i j := by linarith [(hC_ge i j).1, hB_nn]
      have hsq_diff : coupledS WG r β d m * (coupledT WG r β d m y i - coupledT WG r β d m y j) ^ 2 ≤
          (d + v0) ^ 2 / S0 := by
        have hsum_ge2 : 2 ≤ coupledT WG r β d m y i + coupledT WG r β d m y j := by linarith [ht_ge1 i, ht_ge1 j]
        have hdiff_id : (coupledT WG r β d m y i - coupledT WG r β d m y j) *
            (coupledT WG r β d m y i + coupledT WG r β d m y j) =
            2 * (coupledP WG r β d m y i - coupledP WG r β d m y j) / coupledS WG r β d m := by
          have : (coupledT WG r β d m y i - coupledT WG r β d m y j) *
              (coupledT WG r β d m y i + coupledT WG r β d m y j) =
              coupledT WG r β d m y i ^ 2 - coupledT WG r β d m y j ^ 2 := by ring
          rw [this, ht_sq i, ht_sq j]; ring
        have habs_le : |coupledP WG r β d m y i - coupledP WG r β d m y j| ≤ d + v0 := by
          rw [abs_le]; constructor <;> linarith [(hP_bd i).1, (hP_bd i).2, (hP_bd j).1, (hP_bd j).2]
        have hsq_eq : (coupledT WG r β d m y i - coupledT WG r β d m y j) ^ 2 *
            (coupledT WG r β d m y i + coupledT WG r β d m y j) ^ 2 =
            4 * (coupledP WG r β d m y i - coupledP WG r β d m y j) ^ 2 / coupledS WG r β d m ^ 2 := by
          have hsq1 := congr_arg (fun x => x ^ 2) hdiff_id
          rw [mul_pow, div_pow] at hsq1
          rw [hsq1]; ring
        have h4le : 4 * (coupledT WG r β d m y i - coupledT WG r β d m y j) ^ 2 ≤
            4 * (coupledP WG r β d m y i - coupledP WG r β d m y j) ^ 2 / coupledS WG r β d m ^ 2 := by
          have h4 : 4 ≤ (coupledT WG r β d m y i + coupledT WG r β d m y j) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (coupledT WG r β d m y i - coupledT WG r β d m y j)]
        have h1 : (coupledT WG r β d m y i - coupledT WG r β d m y j) ^ 2 ≤
            (coupledP WG r β d m y i - coupledP WG r β d m y j) ^ 2 / coupledS WG r β d m ^ 2 := by
          have hmul4 : 4 * ((coupledP WG r β d m y i - coupledP WG r β d m y j) ^ 2 / coupledS WG r β d m ^ 2) =
              4 * (coupledP WG r β d m y i - coupledP WG r β d m y j) ^ 2 / coupledS WG r β d m ^ 2 := by ring
          linarith
        have h2 : coupledS WG r β d m * (coupledT WG r β d m y i - coupledT WG r β d m y j) ^ 2 ≤
            (coupledP WG r β d m y i - coupledP WG r β d m y j) ^ 2 / coupledS WG r β d m := by
          have := mul_le_mul_of_nonneg_left h1 (le_of_lt hS_pos)
          have hne : coupledS WG r β d m ≠ 0 := ne_of_gt hS_pos
          have heq : coupledS WG r β d m * ((coupledP WG r β d m y i - coupledP WG r β d m y j) ^ 2 /
              coupledS WG r β d m ^ 2) =
              (coupledP WG r β d m y i - coupledP WG r β d m y j) ^ 2 / coupledS WG r β d m := by
            field_simp [hne]
          linarith
        have h3 : (coupledP WG r β d m y i - coupledP WG r β d m y j) ^ 2 ≤ (d + v0) ^ 2 := by
          rw [← sq_abs (coupledP WG r β d m y i - coupledP WG r β d m y j)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
        exact le_trans h2 (div_le_div₀ (sq_nonneg _) h3 hS0_pos hS_ge)
      constructor
      · exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (le_of_lt hr_pos) hB_nn)
            (mul_nonneg (mul_nonneg (by positivity) (le_of_lt hS_pos)) (sq_nonneg _))) (hR_nn i j)) (hR_nn j i))
          (le_of_lt (mul_pos hq_pos hC_pos))
      · rw [div_le_one (mul_pos hq_pos hC_pos)]
        have hnum : (r : ℝ) * jointB WG m i j +
            ((r : ℝ) / 2) * coupledS WG r β d m * (coupledT WG r β d m y i - coupledT WG r β d m y j) ^ 2 +
            jointR WG m f i j + jointR WG m f j i ≤
            (r : ℝ) * d + ((r : ℝ) / 2) * (d + v0) ^ 2 / S0 + 2 * d := by
          have h1 : ((r : ℝ) / 2) * coupledS WG r β d m * (coupledT WG r β d m y i - coupledT WG r β d m y j) ^ 2 ≤
              ((r : ℝ) / 2) * ((d + v0) ^ 2 / S0) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq_diff (by positivity)
          linarith [mul_le_mul_of_nonneg_left hB_le (le_of_lt hr_pos), hR_le i j, hR_le j i,
            show ((r : ℝ) / 2) * ((d + v0) ^ 2 / S0) = ((r : ℝ) / 2) * (d + v0) ^ 2 / S0 by ring]
        have hden : ((r : ℝ) - 2) * (1 - z - 2 * d) ≤ ((r : ℝ) - 2) * jointC WG m i j :=
          mul_le_mul_of_nonneg_left hC_geD (le_of_lt hq_pos)
        linarith [hC.hfcap]
  · -- 5. Symmetry of f⁺
    intro i j
    dsimp only [coupledFPlus]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      rw [ite_eq_right_iff.mpr (fun h => absurd h hij), ite_eq_right_iff.mpr (fun h => absurd h hji)]
      have hBsym : jointB WG m i j = jointB WG m j i :=
        Finset.sum_congr rfl fun l _ => by ring
      have hCsym : jointC WG m i j = jointC WG m j i :=
        Finset.sum_congr rfl fun l _ => by ring
      rw [hBsym, hCsym]; congr 1; ring
  · -- 6. Diagonal zero
    intro i; simp [coupledFPlus]

end CoupledMap

/-! ### 2. Exact Fixed Point of the Coupled Map via Retraction + `exists_exact_fixed_point_simplex` -/

section CoupledFixedPoint

set_option maxHeartbeats 1200000 in
/-- **Exact Fixed-Point Theorem for the Coupled Reweighting Map**: for any nonempty finite weighted
graph `WG` satisfying `hdef` and `hexc`, there exists an **exact** fixed point
`(m, y, f) ∈ InCoupledBox WG z L` of `(m⁺, y⁺, f⁺)`. -/
theorem exists_exact_fixed_point_coupled {n r : ℕ} (hn : 0 < n) {β d z L lam kap : ℝ}
    (hC : CoupledCert r β d z L lam kap) (WG : WeightedGraph (Fin n))
    (hdef : HasDeficitAtMost WG d)
    (hexc : ∑ i : Fin n, WG.μ i * (d - ∑ j : Fin n, WG.μ j * (1 - WG.W i j)) ≤
      ((r : ℝ) - 1) * d ^ 2 / 4) :
    ∃ (m y : Fin n → ℝ) (f : Fin n → Fin n → ℝ),
      InCoupledBox WG z L m y f ∧
      (∀ i, coupledMPlus WG r β d m y i = m i) ∧
      (∀ i, coupledYPlus WG β d m f i = y i) ∧
      (∀ i j, coupledFPlus WG r β d m y f i j = f i j) := by
  -- Dimension dim = n (for 1 - m) + n (for y) + n*n (for f)
  let dim : ℕ := n + n + n * n
  have hdim_pos : 0 < dim := by dsimp only [dim]; omega
  let M : ℝ := (dim : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr hdim_pos
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  let idxM : Fin n → Fin (dim + 1) := fun i => ⟨i.1, by omega⟩
  let idxY : Fin n → Fin (dim + 1) := fun i => ⟨n + i.1, by omega⟩
  let idxF : Fin n → Fin n → Fin (dim + 1) := fun i j =>
    ⟨n + n + (i.1 * n + j.1), by
      have hi := i.2; have hj := j.2
      have : i.1 * n + j.1 < n * n := by nlinarith
      omega⟩
  -- Retraction from InStdSimplex dim onto InCoupledBox WG z L
  let lRaw : (Fin (dim + 1) → ℝ) → Fin n → ℝ := fun x i => min L (M * x (idxM i))
  let sM : (Fin (dim + 1) → ℝ) → ℝ := fun x => max 1 ((∑ i : Fin n, WG.μ i * lRaw x i) / z)
  let mRet : (Fin (dim + 1) → ℝ) → Fin n → ℝ := fun x i => 1 - lRaw x i / sM x
  let yRet : (Fin (dim + 1) → ℝ) → Fin n → ℝ := fun x i => min 1 (M * x (idxY i))
  let fRet : (Fin (dim + 1) → ℝ) → Fin n → Fin n → ℝ := fun x i j =>
    if i = j then 0 else (min 1 (M * x (idxF i j)) + min 1 (M * x (idxF j i))) / 2
  have hRet_box : ∀ x, InStdSimplex dim x → InCoupledBox WG z L (mRet x) (yRet x) (fRet x) := by
    intro x hx
    have hl_bd : ∀ i, 0 ≤ lRaw x i ∧ lRaw x i ≤ L := fun i =>
      ⟨le_min (le_of_lt hC.hL0) (mul_nonneg (le_of_lt hM_pos) (hx.1 _)), min_le_left _ _⟩
    have hs_ge1 : 1 ≤ sM x := le_max_left _ _
    have hs_pos : 0 < sM x := lt_of_lt_of_le one_pos hs_ge1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; dsimp only [mRet]
      have h1 : 0 ≤ lRaw x i / sM x := div_nonneg (hl_bd i).1 (le_of_lt hs_pos)
      have h2 : lRaw x i / sM x ≤ L := le_trans (div_le_self (hl_bd i).1 hs_ge1) (hl_bd i).2
      exact ⟨by linarith, by linarith⟩
    · have hsum_eq : ∑ i : Fin n, WG.μ i * (1 - mRet x i) =
          (∑ i : Fin n, WG.μ i * lRaw x i) / sM x := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by dsimp only [mRet]; ring
      rw [hsum_eq, div_le_iff₀ hs_pos]
      have hs_ge2 : (∑ i : Fin n, WG.μ i * lRaw x i) / z ≤ sM x := le_max_right _ _
      have := (div_le_iff₀ hC.hz0).mp hs_ge2
      linarith
    · intro i; dsimp only [yRet]
      exact ⟨le_min zero_le_one (mul_nonneg (le_of_lt hM_pos) (hx.1 _)), min_le_left _ _⟩
    · intro i j; dsimp only [fRet]
      split_ifs
      · exact ⟨le_refl 0, zero_le_one⟩
      · have h1 : 0 ≤ min 1 (M * x (idxF i j)) := le_min zero_le_one (mul_nonneg (le_of_lt hM_pos) (hx.1 _))
        have h2 : 0 ≤ min 1 (M * x (idxF j i)) := le_min zero_le_one (mul_nonneg (le_of_lt hM_pos) (hx.1 _))
        exact ⟨by linarith, by linarith [min_le_left 1 (M * x (idxF i j)), min_le_left 1 (M * x (idxF j i))]⟩
    · intro i j; dsimp only [fRet]
      by_cases hij : i = j
      · subst hij; simp
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hij), ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hij))]
        ring
    · intro i; simp [fRet]
  -- Forward map T on Δ_dim
  let mP : (Fin (dim + 1) → ℝ) → Fin n → ℝ := fun x => coupledMPlus WG r β d (mRet x) (yRet x)
  let yP : (Fin (dim + 1) → ℝ) → Fin n → ℝ := fun x => coupledYPlus WG β d (mRet x) (fRet x)
  let fP : (Fin (dim + 1) → ℝ) → Fin n → Fin n → ℝ := fun x => coupledFPlus WG r β d (mRet x) (yRet x) (fRet x)
  let Tcoord : Fin dim → (Fin (dim + 1) → ℝ) → ℝ := fun k x =>
    if hk1 : k.1 < n then (1 - mP x ⟨k.1, hk1⟩) / M
    else if hk2 : k.1 < n + n then yP x ⟨k.1 - n, by omega⟩ / M
    else fP x ⟨(k.1 - (n + n)) / n, Nat.div_lt_of_lt_mul (by omega)⟩
              ⟨(k.1 - (n + n)) % n, Nat.mod_lt _ hn⟩ / M
  let T : (Fin (dim + 1) → ℝ) → (Fin (dim + 1) → ℝ) := fun x k =>
    if hk : k.1 < dim then Tcoord ⟨k.1, hk⟩ x
    else 1 - ∑ j : Fin dim, Tcoord j x
  have hT_maps : ∀ x, InStdSimplex dim x → InStdSimplex dim (T x) := by
    intro x hx
    have hboxP := coupledMap_mem_box hC WG hdef hexc (hRet_box x hx)
    have hTc_bd : ∀ j : Fin dim, 0 ≤ Tcoord j x ∧ Tcoord j x ≤ 1 / M := fun j => by
      dsimp only [Tcoord]
      split_ifs with h1 h2
      · have hmb := hboxP.1 ⟨j.1, h1⟩
        exact ⟨div_nonneg (by linarith) (le_of_lt hM_pos),
          div_le_div_of_nonneg_right (by linarith [hC.hL1]) (le_of_lt hM_pos)⟩
      · have hyb := hboxP.2.2.1 ⟨j.1 - n, by omega⟩
        exact ⟨div_nonneg hyb.1 (le_of_lt hM_pos), div_le_div_of_nonneg_right hyb.2 (le_of_lt hM_pos)⟩
      · have hfb := hboxP.2.2.2.1 ⟨(j.1 - (n + n)) / n, Nat.div_lt_of_lt_mul (by omega)⟩
            ⟨(j.1 - (n + n)) % n, Nat.mod_lt _ hn⟩
        exact ⟨div_nonneg hfb.1 (le_of_lt hM_pos), div_le_div_of_nonneg_right hfb.2 (le_of_lt hM_pos)⟩
    have hsum_le1 : ∑ j : Fin dim, Tcoord j x ≤ 1 := by
      calc ∑ j : Fin dim, Tcoord j x ≤ ∑ _j : Fin dim, (1 / M) := Finset.sum_le_sum fun j _ => (hTc_bd j).2
        _ = (dim : ℝ) * (1 / M) := by simp
        _ = 1 := by dsimp only [M]; field_simp [hM_ne]
    constructor
    · intro k; dsimp only [T]; split_ifs with hk
      · exact (hTc_bd ⟨k.1, hk⟩).1
      · linarith
    · rw [Fin.sum_univ_castSucc]
      have hcast : ∑ i : Fin dim, T x i.castSucc = ∑ i : Fin dim, Tcoord i x := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [T, i.2]
      have hlast : T x (Fin.last dim) = 1 - ∑ j : Fin dim, Tcoord j x := by
        simp [T]
      rw [hcast, hlast]; ring
  -- Lipschitz continuity of Tcoord (hence T) via lip_* lemmas from JointReweighting
  have hlRaw_lip : ∀ i, ∃ L1, IsLipSimplex dim (fun x => lRaw x i) L1 := fun i =>
    ⟨_, lip_min_const L (lip_const_mul M (lip_coord dim (idxM i)))⟩
  have hsM_lip : ∃ L1, IsLipSimplex dim sM L1 := by
    have hsum : ∃ L1, IsLipSimplex dim (fun x => ∑ i : Fin n, WG.μ i * lRaw x i) L1 := by
      have hterm : ∀ i : Fin n, ∃ L1, IsLipSimplex dim (fun x => WG.μ i * lRaw x i) L1 := fun i => by
        rcases hlRaw_lip i with ⟨L1, hL1⟩
        exact ⟨_, lip_const_mul (WG.μ i) hL1⟩
      choose Lfn hLfn using hterm
      exact ⟨_, lip_sum Finset.univ (fun i x => WG.μ i * lRaw x i) Lfn (fun i _ => hLfn i)⟩
    rcases hsum with ⟨L1, hL1⟩
    have hdiv : ∃ L2, IsLipSimplex dim (fun x => (∑ i : Fin n, WG.μ i * lRaw x i) / z) L2 := by
      have heq : (fun x => (∑ i : Fin n, WG.μ i * lRaw x i) / z) =
          (fun x => (1 / z) * ∑ i : Fin n, WG.μ i * lRaw x i) := funext fun x => by ring
      rw [heq]; exact ⟨_, lip_const_mul (1 / z) hL1⟩
    rcases hdiv with ⟨L2, hL2⟩
    exact ⟨L2, lip_max_const 1 hL2⟩
  have hmRet_lip : ∀ i, ∃ L1, IsLipSimplex dim (fun x => mRet x i) L1 := fun i => by
    rcases hlRaw_lip i with ⟨L1, hL1⟩
    rcases hsM_lip with ⟨L2, hL2⟩
    have hdiv := lip_div (c := 1) one_pos (le_of_lt hC.hL0) hL1 hL2
      (fun x hx => by
        have h0 : 0 ≤ lRaw x i := le_min (le_of_lt hC.hL0) (mul_nonneg (le_of_lt hM_pos) (hx.1 _))
        rw [abs_of_nonneg h0]; exact min_le_left _ _)
      (fun x _ => le_max_left _ _)
    exact ⟨_, lip_sub (lip_const dim 1) hdiv⟩
  have hyRet_lip : ∀ i, ∃ L1, IsLipSimplex dim (fun x => yRet x i) L1 := fun i =>
    ⟨_, lip_min_const 1 (lip_const_mul M (lip_coord dim (idxY i)))⟩
  have hfRet_lip : ∀ i j, ∃ L1, IsLipSimplex dim (fun x => fRet x i j) L1 := fun i j => by
    by_cases hij : i = j
    · refine ⟨0, ?_⟩
      have heq : (fun x => fRet x i j) = (fun _ => (0 : ℝ)) := funext fun x => by simp [fRet, hij]
      rw [heq]; exact lip_const dim 0
    · have heq : (fun x => fRet x i j) =
          (fun x => (1 / 2 : ℝ) * (min 1 (M * x (idxF i j)) + min 1 (M * x (idxF j i)))) :=
        funext fun x => by dsimp only [fRet]; rw [ite_eq_right_iff.mpr (fun h => absurd h hij)]; ring
      rw [heq]
      exact ⟨_, lip_const_mul (1 / 2 : ℝ) (lip_add
        (lip_min_const 1 (lip_const_mul M (lip_coord dim (idxF i j))))
        (lip_min_const 1 (lip_const_mul M (lip_coord dim (idxF j i)))))⟩
  -- Auxiliary Lipschitz bounds for jointN, jointA, jointB, jointC, jointH, jointR, coupledS, coupledP, coupledT
  choose Lm hLm using hmRet_lip
  choose Ly hLy using hyRet_lip
  have hN_lip : ∃ L1, IsLipSimplex dim (fun x => jointN WG (mRet x)) L1 :=
    ⟨_, lip_sum Finset.univ (fun i x => WG.μ i * mRet x i)
      (fun i => |WG.μ i| * Lm i) (fun i _ => lip_const_mul (WG.μ i) (hLm i))⟩
  rcases hN_lip with ⟨LN, hLN⟩
  have hA_lip : ∀ i, ∃ L1, IsLipSimplex dim (fun x => jointA WG (mRet x) i) L1 := fun i => by
    have hterm : ∀ l : Fin n, IsLipSimplex dim (fun x => WG.μ l * mRet x l * (1 - WG.W i l))
        (|WG.μ l * (1 - WG.W i l)| * Lm l) := fun l => by
      have heq : (fun x => WG.μ l * mRet x l * (1 - WG.W i l)) =
          (fun x => (WG.μ l * (1 - WG.W i l)) * mRet x l) := funext fun x => by ring
      rw [heq]; exact lip_const_mul (WG.μ l * (1 - WG.W i l)) (hLm l)
    exact ⟨_, lip_sum Finset.univ (fun l x => jointNu WG (mRet x) l * (1 - WG.W i l)) _ (fun l _ => hterm l)⟩
  have hB_lip : ∀ i j, ∃ L1, IsLipSimplex dim (fun x => jointB WG (mRet x) i j) L1 := fun i j => by
    have hterm : ∀ l : Fin n, IsLipSimplex dim (fun x => jointNu WG (mRet x) l * (1 - WG.W i l) * (1 - WG.W j l))
        (|WG.μ l * (1 - WG.W i l) * (1 - WG.W j l)| * Lm l) := fun l => by
      have heq : (fun x => jointNu WG (mRet x) l * (1 - WG.W i l) * (1 - WG.W j l)) =
          (fun x => (WG.μ l * (1 - WG.W i l) * (1 - WG.W j l)) * mRet x l) := funext fun x => by dsimp only [jointNu]; ring
      rw [heq]; exact lip_const_mul (WG.μ l * (1 - WG.W i l) * (1 - WG.W j l)) (hLm l)
    exact ⟨_, lip_sum Finset.univ (fun l x => jointNu WG (mRet x) l * (1 - WG.W i l) * (1 - WG.W j l)) _ (fun l _ => hterm l)⟩
  have hC_lip : ∀ i j, ∃ L1, IsLipSimplex dim (fun x => jointC WG (mRet x) i j) L1 := fun i j => by
    have hterm : ∀ l : Fin n, IsLipSimplex dim (fun x => jointNu WG (mRet x) l * WG.W i l * WG.W j l)
        (|WG.μ l * WG.W i l * WG.W j l| * Lm l) := fun l => by
      have heq : (fun x => jointNu WG (mRet x) l * WG.W i l * WG.W j l) =
          (fun x => (WG.μ l * WG.W i l * WG.W j l) * mRet x l) := funext fun x => by dsimp only [jointNu]; ring
      rw [heq]; exact lip_const_mul (WG.μ l * WG.W i l * WG.W j l) (hLm l)
    exact ⟨_, lip_sum Finset.univ (fun l x => jointNu WG (mRet x) l * WG.W i l * WG.W j l) _ (fun l _ => hterm l)⟩
  have hH_lip : ∀ i, ∃ L1, IsLipSimplex dim (fun x => jointH WG (mRet x) (fRet x) i) L1 := fun i => by
    have hterm : ∀ l : Fin n, ∃ L1, IsLipSimplex dim (fun x => jointNu WG (mRet x) l * WG.W i l * fRet x i l) L1 := fun l => by
      rcases hfRet_lip i l with ⟨Lf, hLf⟩
      have hmul := lip_mul (hLm l) hLf (MF := 1) (MG := 1) zero_le_one zero_le_one
        (fun x hx => by
          have hb := (hRet_box x hx).1 l
          have h0 : 0 ≤ mRet x l := by linarith [hb.1, hC.hL1]
          rw [abs_of_nonneg h0]; exact hb.2)
        (fun x hx => by
          have hb := (hRet_box x hx).2.2.2.1 i l
          rw [abs_of_nonneg hb.1]; exact hb.2)
      have heq : (fun x => jointNu WG (mRet x) l * WG.W i l * fRet x i l) =
          (fun x => (WG.μ l * WG.W i l) * (mRet x l * fRet x i l)) := funext fun x => by dsimp only [jointNu]; ring
      rw [heq]
      exact ⟨_, lip_const_mul (WG.μ l * WG.W i l) hmul⟩
    choose Lfn hLfn using hterm
    exact ⟨_, lip_sum Finset.univ (fun l x => jointNu WG (mRet x) l * WG.W i l * fRet x i l) Lfn (fun l _ => hLfn l)⟩
  have hR_lip : ∀ i j, ∃ L1, IsLipSimplex dim (fun x => jointR WG (mRet x) (fRet x) i j) L1 := fun i j => by
    have hterm : ∀ l : Fin n, ∃ L1, IsLipSimplex dim
        (fun x => jointNu WG (mRet x) l * WG.W i l * fRet x i l * (1 - WG.W j l)) L1 := fun l => by
      rcases hfRet_lip i l with ⟨Lf, hLf⟩
      have hmul := lip_mul (hLm l) hLf (MF := 1) (MG := 1) zero_le_one zero_le_one
        (fun x hx => by
          have hb := (hRet_box x hx).1 l
          rw [abs_of_nonneg (by linarith [hb.1, hC.hL1])]; exact hb.2)
        (fun x hx => by
          have hb := (hRet_box x hx).2.2.2.1 i l
          rw [abs_of_nonneg hb.1]; exact hb.2)
      have heq : (fun x => jointNu WG (mRet x) l * WG.W i l * fRet x i l * (1 - WG.W j l)) =
          (fun x => (WG.μ l * WG.W i l * (1 - WG.W j l)) * (mRet x l * fRet x i l)) :=
        funext fun x => by dsimp only [jointNu]; ring
      rw [heq]
      exact ⟨_, lip_const_mul (WG.μ l * WG.W i l * (1 - WG.W j l)) hmul⟩
    choose Lfn hLfn using hterm
    exact ⟨_, lip_sum Finset.univ (fun l x => jointNu WG (mRet x) l * WG.W i l * fRet x i l * (1 - WG.W j l)) Lfn (fun l _ => hLfn l)⟩
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hC.hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hhB_lip : ∃ L1, IsLipSimplex dim (fun x => coupledHBudget WG β d (mRet x)) L1 := by
    exact ⟨_, lip_sub (lip_const_mul β (lip_sub hLN (lip_const dim d))) (lip_const dim d)⟩
  rcases hhB_lip with ⟨LhB, hLhB⟩
  have hvB_lip : ∃ L1, IsLipSimplex dim (fun x => coupledV WG r β d (mRet x)) L1 := by
    have heq : (fun x => coupledV WG r β d (mRet x)) =
        (fun x => (1 / (r : ℝ)) * coupledHBudget WG β d (mRet x)) := funext fun x => by dsimp only [coupledV]; ring
    rw [heq]; exact ⟨_, lip_const_mul (1 / (r : ℝ)) hLhB⟩
  rcases hvB_lip with ⟨LvB, hLvB⟩
  have hS_lip : ∃ L1, IsLipSimplex dim (fun x => coupledS WG r β d (mRet x)) L1 := by
    exact ⟨_, lip_sub (lip_sub hLN (lip_const dim (2 * d))) (lip_const_mul 2 hLvB)⟩
  rcases hS_lip with ⟨LS, hLS⟩
  set S0 : ℝ := (1 - z - 2 * d) - 2 * (β * (1 - z - d) - d) / (r : ℝ)
  set v0 : ℝ := (β * (1 - d) - d) / (r : ℝ)
  have hS0_pos : 0 < S0 := lt_trans hC.hd hC.hS0
  have hv0_nn : 0 ≤ v0 := by
    have h1 : 0 < β * (1 - z - d) - d := hC.hh0
    have h2 : β * (1 - z - d) - d ≤ β * (1 - d) - d := by nlinarith [hC.hβ0, hC.hz0]
    exact div_nonneg (by linarith) (le_of_lt hr_pos)
  have hT_lip_fn : ∀ i, ∃ L1, IsLipSimplex dim (fun x => coupledT WG r β d (mRet x) (yRet x) i) L1 := fun i => by
    rcases hA_lip i with ⟨LA, hLA⟩
    have hP_lip : ∃ LP, IsLipSimplex dim (fun x => coupledP WG r β d (mRet x) (yRet x) i) LP := by
      have hmul := lip_mul hLvB (lip_sub (lip_const dim 1) (hLy i)) (MF := v0) (MG := 1) hv0_nn zero_le_one
        (fun x hx => by
          have hb := (coupled_basic_bounds hC WG hdef (hRet_box x hx)).2.2.2.1
          rw [abs_of_pos hb.2]; exact hb.1)
        (fun x hx => by
          have hb := (hRet_box x hx).2.2.1 i
          rw [abs_of_nonneg (by linarith [hb.2])]; linarith [hb.1])
      exact ⟨_, lip_add (lip_sub (lip_const dim d) hLA) hmul⟩
    rcases hP_lip with ⟨LP, hLP⟩
    have harg := lip_add (lip_const dim 1)
      (lip_div hS0_pos (MF := 2 * (d + v0)) (by linarith [hC.hd, hv0_nn]) (lip_const_mul 2 hLP) hLS
        (fun x hx => by
          have hb := (coupled_basic_bounds hC WG hdef (hRet_box x hx)).2.2.2.2.2.1 i
          rw [abs_of_nonneg (by linarith [hb.1])]; linarith [hb.2])
        (fun x hx => (coupled_basic_bounds hC WG hdef (hRet_box x hx)).2.2.2.2.1.2))
    exact ⟨_, lip_sqrt_ge_one harg (fun x hx => by
      have hb := coupled_basic_bounds hC WG hdef (hRet_box x hx)
      have hS_pos : 0 < coupledS WG r β d (mRet x) := lt_of_lt_of_le hS0_pos hb.2.2.2.2.1.2
      linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hb.2.2.2.2.2.1 i).1) (le_of_lt hS_pos)])⟩
  choose LT hLT using hT_lip_fn
  have hmP_lip : ∀ i, ∃ L1, IsLipSimplex dim (fun x => mP x i) L1 := fun i => by
    exact ⟨_, lip_inv one_pos (hLT i) (fun x hx => by
      have hb := coupled_basic_bounds hC WG hdef (hRet_box x hx)
      have hS_pos : 0 < coupledS WG r β d (mRet x) := lt_of_lt_of_le hS0_pos hb.2.2.2.2.1.2
      dsimp only [coupledT]; rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hb.2.2.2.2.2.1 i).1) (le_of_lt hS_pos)]))⟩
  have hyP_lip : ∀ i, ∃ L1, IsLipSimplex dim (fun x => yP x i) L1 := fun i => by
    rcases hH_lip i with ⟨LH, hLH⟩
    have hdiv := lip_div hC.hh0 (MF := 1) zero_le_one hLH hLhB
      (fun x hx => by
        have hbx := hRet_box x hx
        have h0 : 0 ≤ jointH WG (mRet x) (fRet x) i := Finset.sum_nonneg fun l _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos l)) (by linarith [(hbx.1 l).1, hC.hL1]))
            (WG.hW_nonneg i l)) (hbx.2.2.2.1 i l).1
        have h1 : jointH WG (mRet x) (fRet x) i ≤ 1 := by
          calc jointH WG (mRet x) (fRet x) i ≤ ∑ l : Fin n, WG.μ l := Finset.sum_le_sum fun l _ => by
                have hml : mRet x l ≤ 1 := (hbx.1 l).2
                have hwl : WG.W i l ≤ 1 := WG.hW_le_one i l
                have hfl : fRet x i l ≤ 1 := (hbx.2.2.2.1 i l).2
                have hprod : mRet x l * WG.W i l * fRet x i l ≤ 1 := by
                  have hm_nn' : 0 ≤ mRet x l := by linarith [(hbx.1 l).1, hC.hL1]
                  have hmw : mRet x l * WG.W i l ≤ 1 :=
                    le_trans (mul_le_of_le_one_left (WG.hW_nonneg i l) hml) hwl
                  exact le_trans (mul_le_of_le_one_left (hbx.2.2.2.1 i l).1 hmw) hfl
                have := mul_le_of_le_one_right (le_of_lt (WG.hμ_pos l)) hprod
                linarith [show jointNu WG (mRet x) l * WG.W i l * fRet x i l =
                  WG.μ l * (mRet x l * WG.W i l * fRet x i l) by dsimp only [jointNu]; ring]
            _ = 1 := WG.hμ_sum
        rw [abs_of_nonneg h0]; exact h1)
      (fun x hx => (coupled_basic_bounds hC WG hdef (hRet_box x hx)).2.2.1.2)
    exact ⟨_, lip_min_const 1 hdiv⟩
  have hfP_lip : ∀ i j, ∃ L1, IsLipSimplex dim (fun x => fP x i j) L1 := fun i j => by
    by_cases hij : i = j
    · refine ⟨0, ?_⟩
      have heq : (fun x => fP x i j) = (fun _ => (0 : ℝ)) := funext fun x => by simp [fP, coupledFPlus, hij]
      rw [heq]; exact lip_const dim 0
    · rcases hB_lip i j with ⟨LB, hLB⟩
      rcases hC_lip i j with ⟨LC, hLC⟩
      rcases hR_lip i j with ⟨LR1, hLR1⟩
      rcases hR_lip j i with ⟨LR2, hLR2⟩
      let Tmax : ℝ := 1 + 2 * (d + v0) / S0
      have hTmax_ge1 : 1 ≤ Tmax := by
        dsimp only [Tmax]
        have hnum_nn : 0 ≤ 2 * (d + v0) := by linarith [hC.hd, hv0_nn]
        linarith [div_nonneg hnum_nn (le_of_lt hS0_pos)]
      have ht_le_Tmax : ∀ x, InStdSimplex dim x → ∀ u, |coupledT WG r β d (mRet x) (yRet x) u| ≤ Tmax := fun x hx u => by
        have hb := coupled_basic_bounds hC WG hdef (hRet_box x hx)
        have hS_pos : 0 < coupledS WG r β d (mRet x) := lt_of_lt_of_le hS0_pos hb.2.2.2.2.1.2
        have harg_ge1 : 1 ≤ 1 + 2 * coupledP WG r β d (mRet x) (yRet x) u / coupledS WG r β d (mRet x) := by
          linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hb.2.2.2.2.2.1 u).1) (le_of_lt hS_pos)]
        have harg_le : 1 + 2 * coupledP WG r β d (mRet x) (yRet x) u / coupledS WG r β d (mRet x) ≤ Tmax := by
          dsimp only [Tmax, v0, S0]
          have hnum_nn : 0 ≤ 2 * (d + (β * (1 - d) - d) / (r : ℝ)) := by
            have := hv0_nn; dsimp only [v0] at this; linarith [hC.hd]
          have hle_p : 2 * coupledP WG r β d (mRet x) (yRet x) u ≤ 2 * (d + (β * (1 - d) - d) / (r : ℝ)) := by
            linarith [(hb.2.2.2.2.2.1 u).2]
          have := div_le_div₀ hnum_nn hle_p hS0_pos hb.2.2.2.2.1.2
          linarith
        have ht_nn : 0 ≤ coupledT WG r β d (mRet x) (yRet x) u := Real.sqrt_nonneg _
        rw [abs_of_nonneg ht_nn]
        have hsq_le : coupledT WG r β d (mRet x) (yRet x) u ^ 2 ≤ Tmax ^ 2 := by
          dsimp only [coupledT]; rw [Real.sq_sqrt (by linarith)]; nlinarith
        nlinarith
      have htdiff_lip := lip_sub (hLT i) (hLT j)
      have htdiff_sq := lip_mul htdiff_lip htdiff_lip (MF := 2 * Tmax) (MG := 2 * Tmax)
        (by linarith) (by linarith)
        (fun x hx => by
          have := abs_sub_le (coupledT WG r β d (mRet x) (yRet x) i) 0 (coupledT WG r β d (mRet x) (yRet x) j)
          simp only [sub_zero, zero_sub, abs_neg] at this
          linarith [ht_le_Tmax x hx i, ht_le_Tmax x hx j])
        (fun x hx => by
          have := abs_sub_le (coupledT WG r β d (mRet x) (yRet x) i) 0 (coupledT WG r β d (mRet x) (yRet x) j)
          simp only [sub_zero, zero_sub, abs_neg] at this
          linarith [ht_le_Tmax x hx i, ht_le_Tmax x hx j])
      have hS_sq := lip_mul hLS htdiff_sq (MF := 1) (MG := (2 * Tmax) ^ 2) zero_le_one (sq_nonneg _)
        (fun x hx => by
          have hb := coupled_basic_bounds hC WG hdef (hRet_box x hx)
          have hS_pos : 0 < coupledS WG r β d (mRet x) := lt_of_lt_of_le hS0_pos hb.2.2.2.2.1.2
          have hS_le1 : coupledS WG r β d (mRet x) ≤ 1 := by
            dsimp only [coupledS]; linarith [hb.1.2, hC.hd, hb.2.2.2.1.2]
          rw [abs_of_pos hS_pos]; exact hS_le1)
        (fun x hx => by
          rw [abs_mul]
          have h1 : |coupledT WG r β d (mRet x) (yRet x) i - coupledT WG r β d (mRet x) (yRet x) j| ≤ 2 * Tmax := by
            have := abs_sub_le (coupledT WG r β d (mRet x) (yRet x) i) 0 (coupledT WG r β d (mRet x) (yRet x) j)
            simp only [sub_zero, zero_sub, abs_neg] at this
            linarith [ht_le_Tmax x hx i, ht_le_Tmax x hx j]
          rw [sq]; exact mul_le_mul h1 h1 (abs_nonneg _) (by linarith))
      have hnum_lip : ∃ Lnum, IsLipSimplex dim (fun x =>
          (r : ℝ) * jointB WG (mRet x) i j +
          ((r : ℝ) / 2) * coupledS WG r β d (mRet x) *
            (coupledT WG r β d (mRet x) (yRet x) i - coupledT WG r β d (mRet x) (yRet x) j) ^ 2 +
          jointR WG (mRet x) (fRet x) i j + jointR WG (mRet x) (fRet x) j i) Lnum := by
        have hterm2 := lip_const_mul ((r : ℝ) / 2) hS_sq
        have hsum := lip_add (lip_add (lip_add (lip_const_mul (r : ℝ) hLB) hterm2) hLR1) hLR2
        have heq : (fun x =>
            (r : ℝ) * jointB WG (mRet x) i j +
            ((r : ℝ) / 2) * coupledS WG r β d (mRet x) *
              (coupledT WG r β d (mRet x) (yRet x) i - coupledT WG r β d (mRet x) (yRet x) j) ^ 2 +
            jointR WG (mRet x) (fRet x) i j + jointR WG (mRet x) (fRet x) j i) =
            (fun x =>
              (((r : ℝ) * jointB WG (mRet x) i j +
                ((r : ℝ) / 2) * (coupledS WG r β d (mRet x) *
                  ((coupledT WG r β d (mRet x) (yRet x) i - coupledT WG r β d (mRet x) (yRet x) j) *
                   (coupledT WG r β d (mRet x) (yRet x) i - coupledT WG r β d (mRet x) (yRet x) j)))) +
                jointR WG (mRet x) (fRet x) i j) + jointR WG (mRet x) (fRet x) j i) :=
          funext fun x => by ring
        rw [heq]; exact ⟨_, hsum⟩
      rcases hnum_lip with ⟨Lnum, hLnum⟩
      have hD0_pos : 0 < 1 - z - 2 * d := by
        have : 0 < ((r : ℝ) - 2) * (1 - z - 2 * d) := lt_trans (by linarith [hC.hd]) hC.hqD0
        nlinarith
      have hden_lip := lip_const_mul ((r : ℝ) - 2) hLC
      have hMnum : 0 ≤ (r : ℝ) * (1 + (2 * Tmax) ^ 2) + 2 := by positivity
      have hdiv := lip_div (mul_pos (by linarith : (0 : ℝ) < (r : ℝ) - 2) hD0_pos)
        (MF := (r : ℝ) * (1 + (2 * Tmax) ^ 2) + 2) hMnum hLnum hden_lip
        (fun x hx => by
          have hboxP := coupledMap_mem_box hC WG hdef hexc (hRet_box x hx)
          have hfp := hboxP.2.2.2.1 i j
          dsimp only [coupledFPlus] at hfp
          rw [ite_eq_right_iff.mpr (fun h => absurd h hij)] at hfp
          have hb := coupled_basic_bounds hC WG hdef (hRet_box x hx)
          have hB_nn : 0 ≤ jointB WG (mRet x) i j := Finset.sum_nonneg fun l _ =>
            mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos l)) (by linarith [((hRet_box x hx).1 l).1, hC.hL1]))
              (by linarith [WG.hW_le_one i l])) (by linarith [WG.hW_le_one j l])
          have hC_pos : 0 < jointC WG (mRet x) i j := by linarith [(hb.2.2.2.2.2.2 i j).1, hD0_pos, hB_nn]
          have hC_le1 : jointC WG (mRet x) i j ≤ 1 := by
            calc jointC WG (mRet x) i j ≤ jointN WG (mRet x) := Finset.sum_le_sum fun l _ => by
                  have hprod : WG.W i l * WG.W j l ≤ 1 :=
                    le_trans (mul_le_of_le_one_left (WG.hW_nonneg j l) (WG.hW_le_one i l)) (WG.hW_le_one j l)
                  have hm_nn' : 0 ≤ mRet x l := by linarith [((hRet_box x hx).1 l).1, hC.hL1]
                  have hnu_nn' : 0 ≤ jointNu WG (mRet x) l := mul_nonneg (le_of_lt (WG.hμ_pos l)) hm_nn'
                  have h1 := mul_le_of_le_one_right hnu_nn' hprod
                  linarith [show jointNu WG (mRet x) l * WG.W i l * WG.W j l =
                    jointNu WG (mRet x) l * (WG.W i l * WG.W j l) by ring]
              _ ≤ 1 := hb.1.2
          have hnum_nn : 0 ≤ (r : ℝ) * jointB WG (mRet x) i j +
              ((r : ℝ) / 2) * coupledS WG r β d (mRet x) *
                (coupledT WG r β d (mRet x) (yRet x) i - coupledT WG r β d (mRet x) (yRet x) j) ^ 2 +
              jointR WG (mRet x) (fRet x) i j + jointR WG (mRet x) (fRet x) j i :=
            (div_nonneg_iff.mp hfp.1).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr (mul_pos (by linarith) hC_pos)))
          have hnum_le : (r : ℝ) * jointB WG (mRet x) i j +
              ((r : ℝ) / 2) * coupledS WG r β d (mRet x) *
                (coupledT WG r β d (mRet x) (yRet x) i - coupledT WG r β d (mRet x) (yRet x) j) ^ 2 +
              jointR WG (mRet x) (fRet x) i j + jointR WG (mRet x) (fRet x) j i ≤
              ((r : ℝ) - 2) * jointC WG (mRet x) i j := (div_le_one (mul_pos (by linarith) hC_pos)).mp hfp.2
          rw [abs_of_nonneg hnum_nn]
          nlinarith [sq_nonneg (2 * Tmax)])
        (fun x hx => by
          have hb := coupled_basic_bounds hC WG hdef (hRet_box x hx)
          have hB_nn : 0 ≤ jointB WG (mRet x) i j := Finset.sum_nonneg fun l _ =>
            mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos l)) (by linarith [((hRet_box x hx).1 l).1, hC.hL1]))
              (by linarith [WG.hW_le_one i l])) (by linarith [WG.hW_le_one j l])
          exact mul_le_mul_of_nonneg_left (by linarith [(hb.2.2.2.2.2.2 i j).1]) (by linarith))
      have heq_fP : (fun x => fP x i j) =
          (fun x =>
            ((r : ℝ) * jointB WG (mRet x) i j +
             ((r : ℝ) / 2) * coupledS WG r β d (mRet x) *
               (coupledT WG r β d (mRet x) (yRet x) i - coupledT WG r β d (mRet x) (yRet x) j) ^ 2 +
             jointR WG (mRet x) (fRet x) i j + jointR WG (mRet x) (fRet x) j i) /
            (((r : ℝ) - 2) * jointC WG (mRet x) i j)) :=
        funext fun x => by dsimp only [fP, coupledFPlus]; rw [ite_eq_right_iff.mpr (fun h => absurd h hij)]
      rw [heq_fP]; exact ⟨_, hdiv⟩
  -- Assemble single Lipschitz constant L_all for T
  have hTc_lip : ∀ k : Fin dim, ∃ Lk, IsLipSimplex dim (Tcoord k) Lk := fun k => by
    dsimp only [Tcoord]
    by_cases hk1 : k.1 < n
    · rcases hmP_lip ⟨k.1, hk1⟩ with ⟨L1, hL1⟩
      have heq : (fun x => if h1 : k.1 < n then (1 - mP x ⟨k.1, h1⟩) / M
          else if h2 : k.1 < n + n then yP x ⟨k.1 - n, by omega⟩ / M
          else fP x ⟨(k.1 - (n + n)) / n, Nat.div_lt_of_lt_mul (by omega)⟩
                    ⟨(k.1 - (n + n)) % n, Nat.mod_lt _ hn⟩ / M) =
          (fun x => (1 / M) * (1 - mP x ⟨k.1, hk1⟩)) := funext fun x => by simp only [hk1, ↓reduceDIte]; ring
      rw [heq]; exact ⟨_, lip_const_mul (1 / M) (lip_sub (lip_const dim 1) hL1)⟩
    · by_cases hk2 : k.1 < n + n
      · rcases hyP_lip ⟨k.1 - n, by omega⟩ with ⟨L1, hL1⟩
        have heq : (fun x => if h1 : k.1 < n then (1 - mP x ⟨k.1, h1⟩) / M
            else if h2 : k.1 < n + n then yP x ⟨k.1 - n, by omega⟩ / M
            else fP x ⟨(k.1 - (n + n)) / n, Nat.div_lt_of_lt_mul (by omega)⟩
                      ⟨(k.1 - (n + n)) % n, Nat.mod_lt _ hn⟩ / M) =
            (fun x => (1 / M) * yP x ⟨k.1 - n, by omega⟩) := funext fun x => by simp only [hk1, hk2, ↓reduceDIte]; ring
        rw [heq]; exact ⟨_, lip_const_mul (1 / M) hL1⟩
      · rcases hfP_lip ⟨(k.1 - (n + n)) / n, Nat.div_lt_of_lt_mul (by omega)⟩
            ⟨(k.1 - (n + n)) % n, Nat.mod_lt _ hn⟩ with ⟨L1, hL1⟩
        have heq : (fun x => if h1 : k.1 < n then (1 - mP x ⟨k.1, h1⟩) / M
            else if h2 : k.1 < n + n then yP x ⟨k.1 - n, by omega⟩ / M
            else fP x ⟨(k.1 - (n + n)) / n, Nat.div_lt_of_lt_mul (by omega)⟩
                      ⟨(k.1 - (n + n)) % n, Nat.mod_lt _ hn⟩ / M) =
            (fun x => (1 / M) * fP x ⟨(k.1 - (n + n)) / n, Nat.div_lt_of_lt_mul (by omega)⟩
              ⟨(k.1 - (n + n)) % n, Nat.mod_lt _ hn⟩) := funext fun x => by simp only [hk1, hk2, ↓reduceDIte]; ring
        rw [heq]; exact ⟨_, lip_const_mul (1 / M) hL1⟩
  choose LTc hLTc using hTc_lip
  let Lall : ℝ := ∑ k : Fin dim, LTc k
  have hLall_nn : 0 ≤ Lall := Finset.sum_nonneg fun k _ => (hLTc k).1
  have hT_lip : ∀ x y, InStdSimplex dim x → InStdSimplex dim y →
      ∀ δ : ℝ, (∀ j, |x j - y j| ≤ δ) → ∀ i, |T x i - T y i| ≤ Lall * δ := by
    intro x y hx hy δ hδ i
    dsimp only [T]
    by_cases hi : i.1 < dim
    · simp only [hi, ↓reduceDIte]
      have hle : LTc ⟨i.1, hi⟩ ≤ Lall := Finset.single_le_sum (fun k _ => (hLTc k).1) (Finset.mem_univ _)
      exact (lip_weaken (hLTc ⟨i.1, hi⟩) hle).2 x y hx hy δ hδ
    · simp only [hi, ↓reduceDIte]
      have hsum_lip := lip_sub (lip_const dim 1) (lip_sum Finset.univ Tcoord LTc (fun k _ => hLTc k))
      simpa [zero_add] using hsum_lip.2 x y hx hy δ hδ
  -- Extract exact fixed point x* ∈ InStdSimplex dim with T x* = x*
  rcases exists_exact_fixed_point_simplex dim T Lall hLall_nn hT_maps hT_lip with ⟨xstar, hxstar, hfix⟩
  have hboxP := coupledMap_mem_box hC WG hdef hexc (hRet_box xstar hxstar)
  -- At x* = T x*, the retracted coordinates equal (mP x*, yP x*, fP x*) identically!
  have hm_eq : mRet xstar = mP xstar := by
    have hl_eq : ∀ i : Fin n, lRaw xstar i = 1 - mP xstar i := fun i => by
      dsimp only [lRaw]
      have hxval : xstar (idxM i) = (1 - mP xstar i) / M := by
        have := congr_fun hfix (idxM i)
        dsimp only [T, Tcoord, idxM] at this
        have hlt0 : i.1 < dim := by dsimp only [dim]; omega
        simp only [hlt0, i.2, ↓reduceDIte] at this
        exact this.symm
      rw [hxval, mul_div_cancel₀ _ hM_ne, min_eq_right (by linarith [(hboxP.1 i).1])]
    have hs_eq : sM xstar = 1 := by
      dsimp only [sM]
      simp_rw [hl_eq]
      exact max_eq_left ((div_le_one hC.hz0).mpr hboxP.2.1)
    funext i; dsimp only [mRet]; rw [hl_eq i, hs_eq, div_one]; ring
  have hy_eq : yRet xstar = yP xstar := by
    funext i; dsimp only [yRet]
    have hxval : xstar (idxY i) = yP xstar i / M := by
      have := congr_fun hfix (idxY i)
      dsimp only [T, Tcoord, idxY] at this
      have hlt0 : n + i.1 < dim := by dsimp only [dim]; omega
      have hlt1 : ¬ (n + i.1 < n) := by omega
      have hlt2 : n + i.1 < n + n := by omega
      simp only [hlt0, hlt1, hlt2, ↓reduceDIte] at this
      have hfin : (⟨n + i.1 - n, by omega⟩ : Fin n) = i := Fin.ext (by simp)
      rw [hfin] at this; exact this.symm
    rw [hxval, mul_div_cancel₀ _ hM_ne, min_eq_right (hboxP.2.2.1 i).2]
  have hf_eq : fRet xstar = fP xstar := by
    funext i j; dsimp only [fRet]
    by_cases hij : i = j
    · subst hij; simp [fP, coupledFPlus]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hij)]
      have hval : ∀ a b : Fin n, xstar (idxF a b) = fP xstar a b / M := fun a b => by
        have := congr_fun hfix (idxF a b)
        dsimp only [T, Tcoord, idxF] at this
        have hab : a.1 * n + b.1 < n * n := by have := a.2; have := b.2; nlinarith
        have hlt0 : n + n + (a.1 * n + b.1) < dim := by dsimp only [dim]; omega
        have hlt1 : ¬ (n + n + (a.1 * n + b.1) < n) := by omega
        have hlt2 : ¬ (n + n + (a.1 * n + b.1) < n + n) := by omega
        simp only [hlt0, hlt1, hlt2, ↓reduceDIte] at this
        have hsub : n + n + (a.1 * n + b.1) - (n + n) = a.1 * n + b.1 := by omega
        have hdiv : (n + n + (a.1 * n + b.1) - (n + n)) / n = a.1 := by
          rw [hsub, Nat.mul_comm a.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt b.2, add_zero]
        have hmod : (n + n + (a.1 * n + b.1) - (n + n)) % n = b.1 := by
          rw [hsub, Nat.mul_comm a.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
        have hfa : (⟨(n + n + (a.1 * n + b.1) - (n + n)) / n, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n) = a := Fin.ext hdiv
        have hfb : (⟨(n + n + (a.1 * n + b.1) - (n + n)) % n, Nat.mod_lt _ hn⟩ : Fin n) = b := Fin.ext hmod
        rw [hfa, hfb] at this
        dsimp only [idxF]; exact this.symm
      rw [hval i j, hval j i, mul_div_cancel₀ _ hM_ne, mul_div_cancel₀ _ hM_ne,
          min_eq_right (hboxP.2.2.2.1 i j).2, min_eq_right (hboxP.2.2.2.1 j i).2,
          hboxP.2.2.2.2.1 j i]
      ring
  refine ⟨mRet xstar, yRet xstar, fRet xstar, hRet_box xstar hxstar, ?_, ?_, ?_⟩
  · intro i; exact congr_fun hm_eq.symm i
  · intro i; exact congr_fun hy_eq.symm i
  · intro i j; exact congr_fun (congr_fun hf_eq.symm i) j

end CoupledFixedPoint

/-! ### 3. Joint Row-Mass Bound (`H_i ≤ h`) and Exact Step Transfer -/

section CoupledRowAndTransfer

/-- Pure algebraic convexity excess of `a ↦ a^2 / (A - B * a)` on `[0, d]` at `a = t * d`. -/
lemma quad_frac_convex_zero_d {A B d a : ℝ} (hd : 0 < d) (_ha0 : 0 ≤ a) (_had : a ≤ d)
    (_hA0 : 0 < A) (hAd : 0 < A - B * d) (hAa : 0 < A - B * a) :
    (a / d) * (d ^ 2 / (A - B * d)) - a ^ 2 / (A - B * a) =
      (a / d) * (1 - a / d) * d ^ 2 * A / ((A - B * d) * (A - B * a)) := by
  have hdne : d ≠ 0 := ne_of_gt hd
  have h1 : A - B * d ≠ 0 := ne_of_gt hAd
  have h2 : A - B * a ≠ 0 := ne_of_gt hAa
  have h3 : (a / d) * (d ^ 2 / (A - B * d)) = a * d / (A - B * d) := by field_simp [hdne, h1]
  have h4 : (a / d) * (1 - a / d) * d ^ 2 * A = a * d * (A - B * a) - (A - B * d) * a ^ 2 := by
    field_simp [hdne]; ring
  rw [h3, div_sub_div _ _ h1 h2, ← h4]

/-- Pointwise bound (11) on `J_j = (r/2)*S*m*(1/m - 1)^2 - lam*(P - S*(1 - m)) + lam*m*u`. -/
lemma coupled_J_pointwise {r : ℕ} {S D v u Δ m y lam : ℝ}
    (_hr : 4 ≤ r) (hS : 0 < S) (hv : 0 < v) (hlam : 0 < lam)
    (hγ : lam ≤ ((r : ℝ) - 3 * lam) / 2)
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hu : 0 ≤ u) (hΔ : 0 ≤ Δ)
    (hSD : S = D - 2 * v)
    (hP_eq : u + Δ + v * (1 - y) = S * ((1 / m) ^ 2 - 1) / 2) :
    let P := u + Δ + v * (1 - y)
    let γ := ((r : ℝ) - 3 * lam) / 2
    ((r : ℝ) / 2) * (S * m * (1 / m - 1) ^ 2) - lam * (P - S * (1 - m)) + lam * (m * u) ≤
      lam * u + (γ * (u + v + Δ) ^ 2 - lam * u * (u + v + Δ)) / (D + 2 * u + 2 * Δ) := by
  set P := u + Δ + v * (1 - y)
  set γ := ((r : ℝ) - 3 * lam) / 2
  set g := S * m * (1 / m - 1) ^ 2
  have hP_nn : 0 ≤ P := by dsimp only [P]; nlinarith
  have hmne : m ≠ 0 := ne_of_gt hm0
  have hSne : S ≠ 0 := ne_of_gt hS
  have h1 : (3 / 2 : ℝ) * g ≤ P - S * (1 - m) := by
    have hid : (P - S * (1 - m)) - (3 / 2 : ℝ) * g = S * (1 - m) ^ 2 / (2 * m ^ 2) * (1 - m) := by
      rw [hP_eq]; dsimp only [g]; field_simp; ring
    have hnn : 0 ≤ S * (1 - m) ^ 2 / (2 * m ^ 2) * (1 - m) :=
      mul_nonneg (div_nonneg (mul_nonneg (le_of_lt hS) (sq_nonneg _)) (by positivity)) (by linarith)
    linarith
  have h2 : g ≤ P ^ 2 / (S + 2 * P) := by
    have hden : 0 < S + 2 * P := by linarith
    rw [le_div_iff₀ hden]
    have hid : P ^ 2 - g * (S + 2 * P) = S ^ 2 * (1 - m) ^ 4 / (4 * m ^ 4) := by
      rw [hP_eq]; dsimp only [g]; field_simp; ring
    have hnn : 0 ≤ S ^ 2 * (1 - m) ^ 4 / (4 * m ^ 4) := by positivity
    linarith
  have h3 : m ≤ 1 - P / (S + 2 * P) := by
    have hS2P : S + 2 * P = S / m ^ 2 := by rw [hP_eq]; field_simp; ring
    have hdiff2 : (1 - P / (S + 2 * P)) - m = (1 - m) ^ 2 / 2 := by
      rw [hS2P, hP_eq]; field_simp; ring
    linarith [sq_nonneg (1 - m)]
  have hγ_nn : 0 ≤ γ := le_trans (le_of_lt hlam) hγ
  have hcomb : ((r : ℝ) / 2) * g - lam * (P - S * (1 - m)) + lam * (m * u) ≤ γ * g + lam * (m * u) := by
    dsimp only [γ]; nlinarith [hlam, h1]
  have hstepA : ((r : ℝ) / 2) * g - lam * (P - S * (1 - m)) + lam * (m * u) ≤
      lam * u + (γ * P ^ 2 - lam * u * P) / (S + 2 * P) := by
    have h4 : γ * g + lam * (m * u) ≤ γ * (P ^ 2 / (S + 2 * P)) + lam * ((1 - P / (S + 2 * P)) * u) :=
      add_le_add (mul_le_mul_of_nonneg_left h2 hγ_nn)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hu) (le_of_lt hlam))
    linarith [show γ * (P ^ 2 / (S + 2 * P)) + lam * ((1 - P / (S + 2 * P)) * u) =
      lam * u + (γ * P ^ 2 - lam * u * P) / (S + 2 * P) by ring]
  set Phi := u + v + Δ
  have hP_le_Phi : P ≤ Phi := by
    dsimp only [P, Phi]
    have : v * (1 - y) ≤ v := mul_le_of_le_one_right (le_of_lt hv) (by linarith)
    linarith
  have hP_ge_u : u ≤ P := by
    dsimp only [P]; nlinarith
  have hS2P_eq : S + 2 * Phi = D + 2 * u + 2 * Δ := by rw [hSD]; dsimp only [Phi]; ring
  have hmono : (γ * P ^ 2 - lam * u * P) / (S + 2 * P) ≤
      (γ * Phi ^ 2 - lam * u * Phi) / (S + 2 * Phi) := by
    have hd1 : 0 < S + 2 * P := by linarith
    have hd2 : 0 < S + 2 * Phi := by linarith
    rw [div_le_div_iff₀ hd1 hd2]
    have hdiff : (γ * Phi ^ 2 - lam * u * Phi) * (S + 2 * P) -
        (γ * P ^ 2 - lam * u * P) * (S + 2 * Phi) =
        (Phi - P) * (S * (γ * (Phi + P) - lam * u) + 2 * γ * Phi * P) := by ring
    have hfac : 0 ≤ S * (γ * (Phi + P) - lam * u) + 2 * γ * Phi * P := by
      have h1' : 0 ≤ γ * (Phi + P) - lam * u := by nlinarith [hγ, hlam, hP_ge_u, hP_le_Phi, hu, hP_nn]
      have hPhi_nn : 0 ≤ Phi := le_trans hP_nn hP_le_Phi
      exact add_nonneg (mul_nonneg (le_of_lt hS) h1') (by positivity)
    nlinarith
  rw [hS2P_eq] at hmono
  exact le_trans hstepA (by linarith)

set_option maxHeartbeats 600000 in
/-- Pure algebraic `(T, a)` maximization bound for §7.5 of the coupled row contradiction. -/
lemma coupled_Ta_max {r : ℕ} {β d z L lam kap N D S v a T E : ℝ}
    (hC : CoupledCert r β d z L lam kap)
    (hN_ge : 1 - z ≤ N) (hN_le : N ≤ 1)
    (hD_eq : D = N - 2 * d) (hS_eq : S = D - 2 * v)
    (hv_pos : 0 < v)
    (hS_ge : (1 - z - 2 * d) - 2 * (β * (1 - z - d) - d) / (r : ℝ) ≤ S)
    (ha_nn : 0 ≤ a) (ha_le_d : a ≤ d)
    (hT_nn : 0 ≤ T) (hT_le_ad : T ≤ a * d)
    (hE_ge : ((r : ℝ) / (((r : ℝ) - 2) * N)) * (T ^ 2 / (N - a) - d * (a * d - T)) ≤ E) :
    let q := (r : ℝ) - 2
    let K := (r : ℝ) * ((r : ℝ) - 1) / q
    let cE := ((r : ℝ) - lam) / q
    (r : ℝ) * T - K * T ^ 2 / ((N - a) * D + T) - (1 - lam / (r : ℝ)) * E +
      ((r : ℝ) / 2) * N * (d - a) ^ 2 / S ≤
      (r : ℝ) * d ^ 2 - K * d ^ 4 / ((N - d) * D + d ^ 2) - cE * d ^ 4 / (N * (N - d)) := by
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hC.hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (r : ℝ) - 2 := by linarith
  set q := (r : ℝ) - 2
  set K := (r : ℝ) * ((r : ℝ) - 1) / q
  set cE := ((r : ℝ) - lam) / q
  set N0 := 1 - z
  set D0 := N0 - 2 * d
  have hD0_pos : 0 < D0 := by
    have : 0 < q * D0 := lt_trans (by linarith [hC.hd]) hC.hqD0
    nlinarith
  have hN0_pos : 0 < N0 := by linarith [hC.hz1]
  have hN0d_pos : 0 < N0 - d := by linarith [hC.hd]
  have hNa_ge : N0 - d ≤ N - a := by linarith
  have hNa_pos : 0 < N - a := lt_of_lt_of_le hN0d_pos hNa_ge
  have hN_pos : 0 < N := lt_of_lt_of_le hN0_pos hN_ge
  have hD_ge_D0 : D0 ≤ D := by rw [hD_eq]; dsimp only [D0, N0]; linarith
  have hD_pos : 0 < D := lt_of_lt_of_le hD0_pos hD_ge_D0
  have hS0_pos : 0 < (1 - z - 2 * d) - 2 * (β * (1 - z - d) - d) / (r : ℝ) := lt_trans hC.hd hC.hS0
  have hS_pos : 0 < S := lt_of_lt_of_le hS0_pos hS_ge
  have hK_nn : 0 ≤ K := div_nonneg (mul_nonneg (le_of_lt hr_pos) (by linarith)) (le_of_lt hq_pos)
  have hcE_nn : 0 ≤ cE := div_nonneg (by linarith [hC.h2lam, hC.hlam0]) (le_of_lt hq_pos)
  have h1mlam : 0 ≤ 1 - lam / (r : ℝ) := by
    rw [sub_nonneg, div_le_one hr_pos]; linarith [hC.h2lam, hC.hlam0]
  have hE_sub : cE / N * (T ^ 2 / (N - a) - d * (a * d - T)) ≤ (1 - lam / (r : ℝ)) * E := by
    have := mul_le_mul_of_nonneg_left hE_ge h1mlam
    have hcoeff : (1 - lam / (r : ℝ)) * ((r : ℝ) / (q * N)) = cE / N := by
      dsimp only [cE, q]; field_simp [ne_of_gt hr_pos, ne_of_gt hq_pos, ne_of_gt hN_pos]
    linarith [show (1 - lam / (r : ℝ)) * (((r : ℝ) / (q * N)) * (T ^ 2 / (N - a) - d * (a * d - T))) =
      (cE / N) * (T ^ 2 / (N - a) - d * (a * d - T)) by rw [← mul_assoc, hcoeff]]
  -- Step A: T-monotonicity
  have hT_step : (r : ℝ) * T - K * T ^ 2 / ((N - a) * D + T) -
        cE / N * (T ^ 2 / (N - a) - d * (a * d - T)) ≤
      (r : ℝ) * (a * d) - K * (a * d) ^ 2 / ((N - a) * D + a * d) -
        cE / N * ((a * d) ^ 2 / (N - a)) := by
    set A0 := (N - a) * D
    have hA0_ge : (N0 - d) * D0 ≤ A0 := mul_le_mul hNa_ge hD_ge_D0 (le_of_lt hD0_pos) (le_of_lt hNa_pos)
    have hA0_pos : 0 < A0 := lt_of_lt_of_le (mul_pos hN0d_pos hD0_pos) hA0_ge
    have had_nn : 0 ≤ a * d := mul_nonneg ha_nn (le_of_lt hC.hd)
    have hK_diff : K * ((a * d) ^ 2 / (A0 + a * d) - T ^ 2 / (A0 + T)) ≤
        (a * d - T) * (2 * K * d ^ 2 / ((N0 - d) * D0)) := by
      have hid : (a * d) ^ 2 / (A0 + a * d) - T ^ 2 / (A0 + T) =
          (a * d - T) * ((A0 * (a * d + T) + a * d * T) / ((A0 + a * d) * (A0 + T))) := by
        have h1 : A0 + a * d ≠ 0 := ne_of_gt (by linarith)
        have h2 : A0 + T ≠ 0 := ne_of_gt (by linarith)
        field_simp; ring
      have hfrac : (A0 * (a * d + T) + a * d * T) / ((A0 + a * d) * (A0 + T)) ≤
          2 * d ^ 2 / ((N0 - d) * D0) := by
        have h1 : a * d + T ≤ 2 * d ^ 2 := by nlinarith [hC.hd, ha_le_d, hT_le_ad]
        have h2 : a * d * T ≤ 2 * d ^ 2 * (a * d) := by nlinarith [hC.hd, ha_nn, ha_le_d, hT_nn, hT_le_ad]
        have hnum_le : A0 * (a * d + T) + a * d * T ≤ 2 * d ^ 2 * (A0 + a * d) := by nlinarith [hA0_pos, h1, h2]
        have hden_ge : (N0 - d) * D0 * (A0 + a * d) ≤ (A0 + a * d) * (A0 + T) := by nlinarith
        have h1 : (A0 * (a * d + T) + a * d * T) / ((A0 + a * d) * (A0 + T)) ≤
            (2 * d ^ 2 * (A0 + a * d)) / ((N0 - d) * D0 * (A0 + a * d)) :=
          div_le_div₀ (by nlinarith) hnum_le (mul_pos (mul_pos hN0d_pos hD0_pos) (by linarith)) hden_ge
        have hcancel : (2 * d ^ 2 * (A0 + a * d)) / ((N0 - d) * D0 * (A0 + a * d)) =
            2 * d ^ 2 / ((N0 - d) * D0) :=
          mul_div_mul_right (2 * d ^ 2) ((N0 - d) * D0) (ne_of_gt (by linarith))
        linarith
      rw [hid]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfrac (sub_nonneg.mpr hT_le_ad)) hK_nn
      linarith [show K * ((a * d - T) * (2 * d ^ 2 / ((N0 - d) * D0))) =
        (a * d - T) * (2 * K * d ^ 2 / ((N0 - d) * D0)) by ring]
    have hcE_diff : cE / N * ((a * d) ^ 2 / (N - a) - T ^ 2 / (N - a) + d * (a * d - T)) ≤
        (a * d - T) * (cE / N0 * (2 * d ^ 2 / (N0 - d) + d)) := by
      have hid : (a * d) ^ 2 / (N - a) - T ^ 2 / (N - a) + d * (a * d - T) =
          (a * d - T) * ((a * d + T) / (N - a) + d) := by
        have h1 : N - a ≠ 0 := ne_of_gt hNa_pos
        field_simp; ring
      rw [hid]
      have h1 : cE / N ≤ cE / N0 := div_le_div_of_nonneg_left hcE_nn hN0_pos hN_ge
      have h2 : (a * d + T) / (N - a) + d ≤ 2 * d ^ 2 / (N0 - d) + d := by
        have := div_le_div₀ (by nlinarith [hC.hd]) (by nlinarith [hC.hd] : a * d + T ≤ 2 * d ^ 2) hN0d_pos hNa_ge
        linarith
      have h3 : (cE / N) * ((a * d + T) / (N - a) + d) ≤ (cE / N0) * (2 * d ^ 2 / (N0 - d) + d) :=
        mul_le_mul h1 h2 (add_nonneg (div_nonneg (by linarith) (le_of_lt hNa_pos)) (le_of_lt hC.hd))
          (div_nonneg hcE_nn (le_of_lt hN0_pos))
      have := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hT_le_ad)
      linarith
    have hslope' : 0 ≤ (a * d - T) * ((r : ℝ) - 2 * K * d ^ 2 / ((N0 - d) * D0) -
        cE / N0 * (2 * d ^ 2 / (N0 - d) + d)) :=
      mul_nonneg (sub_nonneg.mpr hT_le_ad) (le_of_lt hC.hTmono)
    have hTmono_exp : (a * d - T) * ((r : ℝ) - 2 * K * d ^ 2 / ((N0 - d) * D0) -
        cE / N0 * (2 * d ^ 2 / (N0 - d) + d)) =
        (r : ℝ) * (a * d) - (r : ℝ) * T -
        (a * d - T) * (2 * K * d ^ 2 / ((N0 - d) * D0)) -
        (a * d - T) * (cE / N0 * (2 * d ^ 2 / (N0 - d) + d)) := by ring
    have hexp_K : K * ((a * d) ^ 2 / (A0 + a * d) - T ^ 2 / (A0 + T)) =
        K * (a * d) ^ 2 / (A0 + a * d) - K * T ^ 2 / (A0 + T) := by ring
    have hexp_cE : cE / N * ((a * d) ^ 2 / (N - a) - T ^ 2 / (N - a) + d * (a * d - T)) =
        cE / N * ((a * d) ^ 2 / (N - a)) - cE / N * (T ^ 2 / (N - a) - d * (a * d - T)) := by ring
    linarith [hK_diff, hcE_diff, hslope', hTmono_exp, hexp_K, hexp_cE]
  -- Step B: a-convexity on [0, d] + endpoint comparison ψ(0) ≤ ψ(d)
  set ψ0 : ℝ := ((r : ℝ) / 2) * N * d ^ 2 / S
  set ψd : ℝ := (r : ℝ) * d ^ 2 - K * d ^ 4 / ((N - d) * D + d ^ 2) - cE * d ^ 4 / (N * (N - d))
  set ψa : ℝ := (r : ℝ) * (a * d) - K * (a * d) ^ 2 / ((N - a) * D + a * d) -
      cE / N * ((a * d) ^ 2 / (N - a)) + ((r : ℝ) / 2) * N * (d - a) ^ 2 / S
  have hψ0_le_ψd : ψ0 ≤ ψd := by
    have h1 : ψ0 ≤ ((r : ℝ) / 2) * d ^ 2 / ((1 - z - 2 * d) - 2 * (β * (1 - z - d) - d) / (r : ℝ)) := by
      dsimp only [ψ0]
      have hnum_le : ((r : ℝ) / 2) * N * d ^ 2 ≤ ((r : ℝ) / 2) * d ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hN_le) (sq_nonneg d)
      exact div_le_div₀ (by positivity) hnum_le hS0_pos hS_ge
    have h2 : (r : ℝ) * d ^ 2 - K * d ^ 4 / ((N0 - d) * D0) - cE * d ^ 4 / (N0 * (N0 - d)) ≤ ψd := by
      dsimp only [ψd]
      have hd1 : (N0 - d) * D0 ≤ (N - d) * D + d ^ 2 := by
        have := mul_le_mul (by linarith : N0 - d ≤ N - d) hD_ge_D0 (le_of_lt hD0_pos) (by linarith)
        linarith [sq_nonneg d]
      have hd2 : N0 * (N0 - d) ≤ N * (N - d) := mul_le_mul hN_ge (by linarith) (le_of_lt hN0d_pos) (le_of_lt hN_pos)
      have hK1 := div_le_div_of_nonneg_left (mul_nonneg hK_nn (pow_nonneg (le_of_lt hC.hd) 4)) (mul_pos hN0d_pos hD0_pos) hd1
      have hc1 := div_le_div_of_nonneg_left (mul_nonneg hcE_nn (pow_nonneg (le_of_lt hC.hd) 4)) (mul_pos hN0_pos hN0d_pos) hd2
      linarith
    have ha0' : ((r : ℝ) / 2) * d ^ 2 / ((1 - z - 2 * d) - 2 * (β * (1 - z - d) - d) / (r : ℝ)) <
        (r : ℝ) * d ^ 2 - K * d ^ 4 / ((N0 - d) * D0) - cE * d ^ 4 / (N0 * (N0 - d)) := hC.ha0
    linarith [h1, h2, ha0']
  have hψa_le : ψa ≤ (1 - a / d) * ψ0 + (a / d) * ψd := by
    let t : ℝ := a / d
    have ht0 : 0 ≤ t := div_nonneg ha_nn (le_of_lt hC.hd)
    have ht1 : t ≤ 1 := (div_le_one hC.hd).mpr ha_le_d
    have h1mt : 0 ≤ 1 - t := by linarith
    have hq1 : (1 - t) * (((r : ℝ) / 2) * N * d ^ 2 / S) - ((r : ℝ) / 2) * N * (d - a) ^ 2 / S =
        t * (1 - t) * d ^ 2 * (((r : ℝ) / 2) * (N / S)) := by
      have hdne : d ≠ 0 := ne_of_gt hC.hd
      have hSne : S ≠ 0 := ne_of_gt hS_pos
      dsimp only [t]; field_simp; ring
    have hND_pos : 0 < N * D := mul_pos hN_pos hD_pos
    have hAd1 : 0 < N * D - (D - d) * d := by
      have : N * D - (D - d) * d = (N - d) * D + d ^ 2 := by ring
      rw [this]; nlinarith [hN0d_pos, hD0_pos]
    have hAa1 : 0 < N * D - (D - d) * a := by
      have : N * D - (D - d) * a = (N - a) * D + a * d := by ring
      rw [this]; nlinarith [hNa_pos, hD_pos, ha_nn, hC.hd]
    have hq2 := quad_frac_convex_zero_d hC.hd ha_nn ha_le_d hND_pos hAd1 hAa1
    have hq3 := quad_frac_convex_zero_d hC.hd ha_nn ha_le_d hN_pos (by linarith : 0 < N - 1 * d) (by linarith : 0 < N - 1 * a)
    have hNS_ge1 : 1 ≤ N / S := by rw [one_le_div hS_pos]; rw [hS_eq, hD_eq]; linarith [hC.hd, hv_pos]
    have hdiff_eq : ((1 - t) * ψ0 + t * ψd) - ψa =
        t * (1 - t) * d ^ 2 * (
          ((r : ℝ) / 2) * (N / S) -
          K * d ^ 2 * (N * D) / (((N - d) * D + d ^ 2) * ((N - a) * D + a * d)) -
          cE * d ^ 2 / ((N - d) * (N - a))) := by
      have heq2 : t * (d ^ 2 / ((N - d) * D + d ^ 2)) - a ^ 2 / ((N - a) * D + a * d) =
          t * (1 - t) * d ^ 2 * (N * D) / (((N - d) * D + d ^ 2) * ((N - a) * D + a * d)) := by
        have h1' : N * D - (D - d) * d = (N - d) * D + d ^ 2 := by ring
        have h2' : N * D - (D - d) * a = (N - a) * D + a * d := by ring
        rw [h1', h2'] at hq2; exact hq2
      have heq3 : t * (d ^ 2 / (N - d)) - a ^ 2 / (N - a) =
          t * (1 - t) * d ^ 2 * N / ((N - d) * (N - a)) := by simpa using hq3
      have hlin : t * ((r : ℝ) * d ^ 2) - (r : ℝ) * (a * d) = 0 := by
        have hdne : d ≠ 0 := ne_of_gt hC.hd
        dsimp only [t]; field_simp; ring
      have hK_part : t * (K * d ^ 4 / ((N - d) * D + d ^ 2)) - K * (a * d) ^ 2 / ((N - a) * D + a * d) =
          K * d ^ 2 * (t * (d ^ 2 / ((N - d) * D + d ^ 2)) - a ^ 2 / ((N - a) * D + a * d)) := by ring
      have hcE_part : t * (cE * d ^ 4 / (N * (N - d))) - cE / N * ((a * d) ^ 2 / (N - a)) =
          (cE * d ^ 2 / N) * (t * (d ^ 2 / (N - d)) - a ^ 2 / (N - a)) := by
        have hNne : N ≠ 0 := ne_of_gt hN_pos
        have hNdne : N - d ≠ 0 := ne_of_gt (by linarith)
        have hNane : N - a ≠ 0 := ne_of_gt hNa_pos
        field_simp [hNne, hNdne, hNane]
      rw [show ((1 - t) * ψ0 + t * ψd) - ψa =
          ((1 - t) * (((r : ℝ) / 2) * N * d ^ 2 / S) - ((r : ℝ) / 2) * N * (d - a) ^ 2 / S) +
          (t * ((r : ℝ) * d ^ 2) - (r : ℝ) * (a * d)) -
          (t * (K * d ^ 4 / ((N - d) * D + d ^ 2)) - K * (a * d) ^ 2 / ((N - a) * D + a * d)) -
          (t * (cE * d ^ 4 / (N * (N - d))) - cE / N * ((a * d) ^ 2 / (N - a))) by dsimp only [ψ0, ψd, ψa]; ring]
      rw [hq1, hlin, hK_part, heq2, hcE_part, heq3]
      have hNne : N ≠ 0 := ne_of_gt hN_pos
      field_simp; ring
    rw [← sub_nonneg, hdiff_eq]
    refine mul_nonneg (mul_nonneg (mul_nonneg ht0 h1mt) (sq_nonneg d)) ?_
    have hND_le1 : N * D ≤ 1 := by
      have hD_le1 : D ≤ 1 := by rw [hD_eq]; linarith [hC.hd]
      exact le_trans (mul_le_of_le_one_left (le_of_lt hD_pos) hN_le) hD_le1
    have hN0d_le1 : N0 - d ≤ 1 := by linarith [hC.hz0, hC.hd]
    have hN0D0_le1 : (N0 - d) * D0 ≤ 1 := by
      have hD0_le1 : D0 ≤ 1 := by dsimp only [D0, N0]; linarith [hC.hz0, hC.hd]
      exact le_trans (mul_le_of_le_one_left (le_of_lt hD0_pos) hN0d_le1) hD0_le1
    have hK_bound : K * d ^ 2 * (N * D) / (((N - d) * D + d ^ 2) * ((N - a) * D + a * d)) ≤
        K * d ^ 2 / ((N0 - d) * D0) ^ 3 := by
      have hden_ge : ((N0 - d) * D0) ^ 3 ≤ ((N - d) * D + d ^ 2) * ((N - a) * D + a * d) := by
        have h1 : (N0 - d) * D0 ≤ (N - d) * D + d ^ 2 := by
          have := mul_le_mul (by linarith : N0 - d ≤ N - d) hD_ge_D0 (le_of_lt hD0_pos) (by linarith)
          linarith [sq_nonneg d]
        have h2 : (N0 - d) * D0 ≤ (N - a) * D + a * d := by
          have := mul_le_mul hNa_ge hD_ge_D0 (le_of_lt hD0_pos) (le_of_lt hNa_pos)
          linarith [mul_nonneg ha_nn (le_of_lt hC.hd)]
        have h3 : ((N0 - d) * D0) ^ 3 ≤ ((N0 - d) * D0) ^ 2 := by
          rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hN0D0_le1
        have h4 : ((N0 - d) * D0) ^ 2 ≤ ((N - d) * D + d ^ 2) * ((N - a) * D + a * d) := by
          rw [sq]; exact mul_le_mul h1 h2 (mul_nonneg (le_of_lt hN0d_pos) (le_of_lt hD0_pos)) (by linarith [h1, mul_pos hN0d_pos hD0_pos])
        exact le_trans h3 h4
      exact div_le_div₀ (mul_nonneg hK_nn (sq_nonneg d))
        (mul_le_of_le_one_right (mul_nonneg hK_nn (sq_nonneg d)) hND_le1)
        (pow_pos (mul_pos hN0d_pos hD0_pos) 3) hden_ge
    have hcE_bound : cE * d ^ 2 / ((N - d) * (N - a)) ≤ cE * d ^ 2 / (N0 - d) ^ 3 := by
      have hden_ge : (N0 - d) ^ 3 ≤ (N - d) * (N - a) := by
        have h1 : (N0 - d) ^ 3 ≤ (N0 - d) ^ 2 := by
          rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hN0d_le1
        have h2 : (N0 - d) ^ 2 ≤ (N - d) * (N - a) := by
          rw [sq]; exact mul_le_mul (by linarith) hNa_ge (le_of_lt hN0d_pos) (by linarith)
        exact le_trans h1 h2
      exact div_le_div_of_nonneg_left (mul_nonneg hcE_nn (sq_nonneg d)) (pow_pos hN0d_pos 3) hden_ge
    have hconv_pos : 0 < (r : ℝ) - 2 * K * d ^ 2 / ((N0 - d) * D0) ^ 3 - 2 * cE * d ^ 2 / (N0 - d) ^ 3 := hC.haconv
    have hNS_mul : (r : ℝ) / 2 ≤ ((r : ℝ) / 2) * (N / S) := by
      simpa using mul_le_mul_of_nonneg_left hNS_ge1 (by positivity : (0 : ℝ) ≤ (r : ℝ) / 2)
    have h2K : 2 * K * d ^ 2 / ((N0 - d) * D0) ^ 3 = 2 * (K * d ^ 2 / ((N0 - d) * D0) ^ 3) := by ring
    have h2c : 2 * cE * d ^ 2 / (N0 - d) ^ 3 = 2 * (cE * d ^ 2 / (N0 - d) ^ 3) := by ring
    linarith [hK_bound, hcE_bound, hconv_pos, hNS_mul, h2K, h2c]
  have hcomb_ψ : ψa ≤ ψd := by
    have ht0 : 0 ≤ a / d := div_nonneg ha_nn (le_of_lt hC.hd)
    have h1mt : 0 ≤ 1 - a / d := by linarith [(div_le_one hC.hd).mpr ha_le_d]
    nlinarith
  linarith

/-- Final slice contradiction lemma combining `hineq10`, `hfirst_line`, `hJ_bound`, and `CoupledCert.hslice`. -/
lemma coupled_slice_contradiction {n r : ℕ} {β d z L lam kap N Z D h v S T a E : ℝ}
    (hC : CoupledCert r β d z L lam kap) (WG : WeightedGraph (Fin n))
    (hdef : HasDeficitAtMost WG d)
    (hrec : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG.μ j * (1 - WG.W i j) < d),
      WG.μ i / (∑ j : Fin n, WG.μ j * (1 - WG.W i j)) ≤ (r : ℝ) - 1)
    {J_fn u_fn Δ_fn : Fin n → ℝ}
    (hu_eq : ∀ j, u_fn j = d - ∑ l : Fin n, WG.μ l * (1 - WG.W j l))
    (hZ0 : 0 ≤ Z) (hZz : Z ≤ z)
    (hN_eq : 1 - Z = N) (hD_eq : 1 - Z - 2 * d = D)
    (hh_eq : β * (1 - Z - d) - d = h)
    (hv_eq : (β * (1 - Z - d) - d) / (r : ℝ) = v)
    (hS_eq : (1 - Z - 2 * d) - 2 * ((β * (1 - Z - d) - d) / (r : ℝ)) = S)
    (hΔ_bd : ∀ j : Fin n, 0 ≤ Δ_fn j ∧ Δ_fn j ≤ L * (d - u_fn j))
    (hΔ_int_le : ∑ j : Fin n, WG.μ j * Δ_fn j ≤ d * Z)
    (hJ_bound : ∀ j : Fin n,
      J_fn j ≤ lam * u_fn j +
        (((r : ℝ) - 3 * lam) / 2 * (u_fn j + v + Δ_fn j) ^ 2 - lam * u_fn j * (u_fn j + v + Δ_fn j)) /
        (D + 2 * u_fn j + 2 * Δ_fn j))
    (hineq10 : h * (((r : ℝ) - 2) * D - 2 * d) ≤
      (r : ℝ) * T - ((r : ℝ) * ((r : ℝ) - 1) / ((r : ℝ) - 2)) * T ^ 2 / ((N - a) * D + T) -
      (1 - lam / (r : ℝ)) * E + ((r : ℝ) / 2) * N * (d - a) ^ 2 / S +
      (∑ j : Fin n, WG.μ j * J_fn j) + lam * (v * (1 - 2 * d) - Z * (S - d)))
    (hfirst_line : (r : ℝ) * T - ((r : ℝ) * ((r : ℝ) - 1) / ((r : ℝ) - 2)) * T ^ 2 / ((N - a) * D + T) -
      (1 - lam / (r : ℝ)) * E + ((r : ℝ) / 2) * N * (d - a) ^ 2 / S ≤
      (r : ℝ) * d ^ 2 - ((r : ℝ) * ((r : ℝ) - 1) / ((r : ℝ) - 2)) * d ^ 4 / ((N - d) * D + d ^ 2) -
      (((r : ℝ) - lam) / ((r : ℝ) - 2)) * d ^ 4 / (N * (N - d))) : False := by
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hC.hr
  rcases hC.hslice Z hZ0 hZz with ⟨A, B, hB_pos, hA_bound, hB_slice, hpt_strict⟩
  let U : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => ∑ l : Fin n, WG.μ l * (1 - WG.W j l) < d)
  have hJ_int_lt : ∑ j : Fin n, WG.μ j * J_fn j < A + ((r : ℝ) - 1) * B + kap * d * Z := by
    have hsplit : ∑ j : Fin n, WG.μ j * (J_fn j - kap * Δ_fn j - A) < ((r : ℝ) - 1) * B := by
      have hpart : ∑ j : Fin n, WG.μ j * (J_fn j - kap * Δ_fn j - A) =
          (∑ j ∈ U, WG.μ j * (J_fn j - kap * Δ_fn j - A)) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ ∑ l : Fin n, WG.μ l * (1 - WG.W j l) < d),
            WG.μ j * (J_fn j - kap * Δ_fn j - A)) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hpart]
      have hout_le0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ ∑ l : Fin n, WG.μ l * (1 - WG.W j l) < d),
          WG.μ j * (J_fn j - kap * Δ_fn j - A) ≤ 0 := by
        refine Finset.sum_nonpos fun j hj => ?_
        have hnotlt := (Finset.mem_filter.mp hj).2
        have huj0 : u_fn j = 0 := by rw [hu_eq j]; linarith [hdef j, not_lt.mp hnotlt]
        have hjb := hJ_bound j
        rw [huj0] at hjb
        simp only [mul_zero, zero_mul, zero_add, sub_zero, add_zero] at hjb
        have hΔj := hΔ_bd j
        rw [huj0, sub_zero] at hΔj
        have hAb := hA_bound (Δ_fn j) hΔj.1 hΔj.2
        rw [hD_eq, hv_eq] at hAb
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (WG.hμ_pos j)) (by linarith)
      have hin_lt : ∑ j ∈ U, WG.μ j * (J_fn j - kap * Δ_fn j - A) < ((r : ℝ) - 1) * B := by
        by_cases hU : U.Nonempty
        · have hpt : ∀ j ∈ U, WG.μ j * (J_fn j - kap * Δ_fn j - A) <
              B * (WG.μ j / (∑ l : Fin n, WG.μ l * (1 - WG.W j l))) := by
            intro j _
            have haj_pos : 0 < ∑ l : Fin n, WG.μ l * (1 - WG.W j l) := by
              calc 0 < WG.μ j := WG.hμ_pos j
                _ = WG.μ j * (1 - WG.W j j) := by rw [WG.hW_diag j]; ring
                _ ≤ ∑ l : Fin n, WG.μ l * (1 - WG.W j l) := Finset.single_le_sum
                    (f := fun l => WG.μ l * (1 - WG.W j l))
                    (fun l _ => mul_nonneg (le_of_lt (WG.hμ_pos l)) (by linarith [WG.hW_le_one j l]))
                    (Finset.mem_univ j)
            have huj_ge0 : 0 ≤ u_fn j := by rw [hu_eq j]; linarith [hdef j]
            have huj_led : u_fn j ≤ d := by rw [hu_eq j]; linarith
            have hdu : d - u_fn j = ∑ l : Fin n, WG.μ l * (1 - WG.W j l) := by rw [hu_eq j]; ring
            have hstr := hpt_strict (u_fn j) (Δ_fn j) huj_ge0 huj_led (hΔ_bd j).1 (hΔ_bd j).2
            rw [hD_eq, hv_eq] at hstr
            have hjb := hJ_bound j
            have hlt1 : (d - u_fn j) * (J_fn j - kap * Δ_fn j - A) < B := by
              have hle_j : J_fn j - kap * Δ_fn j - A ≤
                  lam * u_fn j - kap * Δ_fn j +
                    (((r : ℝ) - 3 * lam) / 2 * (u_fn j + v + Δ_fn j) ^ 2 - lam * u_fn j * (u_fn j + v + Δ_fn j)) /
                    (D + 2 * u_fn j + 2 * Δ_fn j) - A := by linarith
              have hmul := mul_le_mul_of_nonneg_left hle_j (sub_nonneg.mpr huj_led)
              exact lt_of_le_of_lt hmul hstr
            rw [hdu] at hlt1
            have hlt2 : J_fn j - kap * Δ_fn j - A < B / (∑ l : Fin n, WG.μ l * (1 - WG.W j l)) :=
              (lt_div_iff₀ haj_pos).mpr (by linarith)
            have hmul2 := mul_lt_mul_of_pos_left hlt2 (WG.hμ_pos j)
            have hrew : WG.μ j * (B / (∑ l : Fin n, WG.μ l * (1 - WG.W j l))) =
                B * (WG.μ j / (∑ l : Fin n, WG.μ l * (1 - WG.W j l))) := by ring
            linarith
          calc ∑ j ∈ U, WG.μ j * (J_fn j - kap * Δ_fn j - A)
              < ∑ j ∈ U, B * (WG.μ j / (∑ l : Fin n, WG.μ l * (1 - WG.W j l))) :=
                Finset.sum_lt_sum_of_nonempty hU hpt
            _ = B * ∑ j ∈ U, WG.μ j / (∑ l : Fin n, WG.μ l * (1 - WG.W j l)) := (Finset.mul_sum _ _ _).symm
            _ ≤ B * ((r : ℝ) - 1) := mul_le_mul_of_nonneg_left hrec (le_of_lt hB_pos)
            _ = ((r : ℝ) - 1) * B := by ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hU, Finset.sum_empty]
          exact mul_pos (by linarith) hB_pos
      linarith
    have hlin : ∑ j : Fin n, WG.μ j * (J_fn j - kap * Δ_fn j - A) =
        (∑ j : Fin n, WG.μ j * J_fn j) - kap * (∑ j : Fin n, WG.μ j * Δ_fn j) - A := by
      have h1 : ∑ j : Fin n, WG.μ j * (J_fn j - kap * Δ_fn j - A) =
          (∑ j : Fin n, WG.μ j * J_fn j) - kap * (∑ j : Fin n, WG.μ j * Δ_fn j) - A * (∑ j : Fin n, WG.μ j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1, WG.hμ_sum, mul_one]
    have hkap_bound : kap * (∑ j : Fin n, WG.μ j * Δ_fn j) ≤ kap * d * Z := by
      have := mul_le_mul_of_nonneg_left hΔ_int_le hC.hkap0
      linarith
    linarith [hsplit, hlin, hkap_bound]
  rw [hS_eq, hv_eq, hh_eq, hD_eq, hN_eq] at hB_slice
  linarith [hineq10, hfirst_line, hJ_int_lt, hB_slice]

set_option maxHeartbeats 1200000 in
/-- **Joint Row-Mass Contradiction**: at any exact fixed point `(m, y, f) ∈ InCoupledBox WG z L`,
every row satisfies `H_i ≤ h(m)` (hence the clipping `y_i = min 1 (H_i / h(m))` is inactive!). -/
theorem coupled_row_bound {n r : ℕ} (hn : 0 < n) {β d z L lam kap : ℝ}
    (hC : CoupledCert r β d z L lam kap) (WG : WeightedGraph (Fin n))
    (hdef : HasDeficitAtMost WG d)
    (hrec : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG.μ j * (1 - WG.W i j) < d),
        WG.μ i / (∑ j : Fin n, WG.μ j * (1 - WG.W i j))) ≤ (r : ℝ) - 1)
    {m y : Fin n → ℝ} {f : Fin n → Fin n → ℝ}
    (hbox : InCoupledBox WG z L m y f)
    (hfixM : ∀ i, coupledMPlus WG r β d m y i = m i)
    (hfixY : ∀ i, coupledYPlus WG β d m f i = y i)
    (hfixF : ∀ i j, coupledFPlus WG r β d m y f i j = f i j) :
    ∀ i : Fin n, jointH WG m f i ≤ coupledHBudget WG β d m := by
  -- Proof by contradiction: assume H = max_j H_j > h(m), attained at i0
  by_contra hnot
  push Not at hnot
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ (jointH WG m f) hne with ⟨i0, _, hi0_max⟩
  rcases hnot with ⟨i1, hi1⟩
  set H : ℝ := jointH WG m f i0
  set h : ℝ := coupledHBudget WG β d m
  have hH_gt : h < H := lt_of_lt_of_le hi1 (hi0_max i1 (Finset.mem_univ i1))
  have hb := coupled_basic_bounds hC WG hdef hbox
  rcases hb with ⟨⟨hN_ge, hN_le⟩, ha_bd, ⟨hh0, hh_ge⟩, ⟨hv_le, hv_pos⟩, ⟨hS0_pos, hS_ge⟩, hP_bd, hC_ge⟩
  rcases hbox with ⟨hm, hzm, hy, hf, hfsymm, hfdiag⟩
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hC.hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (r : ℝ) - 2 := by linarith
  have hh_pos : 0 < h := lt_of_lt_of_le hh0 hh_ge
  have hH_pos : 0 < H := lt_trans hh_pos hH_gt
  have h1mL : 0 < 1 - L := by linarith [hC.hL1]
  have hm_pos : ∀ i, 0 < m i := fun i => lt_of_lt_of_le h1mL (hm i).1
  have hnu_nn : ∀ i, 0 ≤ jointNu WG m i := fun i => mul_nonneg (le_of_lt (WG.hμ_pos i)) (le_of_lt (hm_pos i))
  set q : ℝ := (r : ℝ) - 2
  set K : ℝ := (r : ℝ) * ((r : ℝ) - 1) / q
  set cE : ℝ := ((r : ℝ) - lam) / q
  set γ : ℝ := ((r : ℝ) - 3 * lam) / 2
  set N : ℝ := jointN WG m
  set Z : ℝ := 1 - N
  set D : ℝ := N - 2 * d
  set v : ℝ := coupledV WG r β d m
  set S : ℝ := coupledS WG r β d m
  set a : ℝ := jointA WG m i0
  have hZ0 : 0 ≤ Z := by dsimp only [Z, N]; linarith
  have hZz : Z ≤ z := by dsimp only [Z, N]; linarith
  have hN_eq : N = 1 - Z := by dsimp only [Z]; ring
  have hD_pos : 0 < D := by linarith [hN_ge, (hC_ge i0 i0).2]
  have hS_pos : 0 < S := lt_of_lt_of_le hS0_pos hS_ge
  -- Exact fixed-point identities: t_i = 1 / m_i, P_i = S * (m_i^(-2) - 1) / 2, y_i0 = 1
  have ht_eq : ∀ i, coupledT WG r β d m y i = 1 / m i := fun i => by
    have h1 := hfixM i
    dsimp only [coupledMPlus] at h1
    have hmne : m i ≠ 0 := ne_of_gt (hm_pos i)
    have htne : coupledT WG r β d m y i ≠ 0 := by
      intro h0; rw [h0, div_zero] at h1; exact hmne h1.symm
    rw [eq_div_iff hmne]
    have := (div_eq_iff htne).mp h1
    linarith
  have hP_eq : ∀ i, coupledP WG r β d m y i = S * ((1 / m i) ^ 2 - 1) / 2 := fun i => by
    have hsq : coupledT WG r β d m y i ^ 2 = 1 + 2 * coupledP WG r β d m y i / S :=
      Real.sq_sqrt (by linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hP_bd i).1) (le_of_lt hS_pos)])
    rw [ht_eq i] at hsq
    have hSne : S ≠ 0 := ne_of_gt hS_pos
    have h1 : 2 * coupledP WG r β d m y i / S = (1 / m i) ^ 2 - 1 := by linarith
    have h2 : 2 * coupledP WG r β d m y i = ((1 / m i) ^ 2 - 1) * S := (div_eq_iff hSne).mp h1
    linarith
  have hy_i0 : y i0 = 1 := by
    rw [← hfixY i0]; dsimp only [coupledYPlus]
    exact min_eq_left ((one_le_div hh_pos).mpr (le_of_lt hH_gt))
  have hP_i0 : coupledP WG r β d m y i0 = d - a := by
    dsimp only [coupledP]; rw [hy_i0]; ring
  -- Key fixed-point lower bound: y_j ≥ H_j / H for every j
  have hy_ge_ratio : ∀ j : Fin n, jointH WG m f j / H ≤ y j := fun j => by
    rw [← hfixY j]; dsimp only [coupledYPlus]
    apply le_min
    · exact (div_le_one hH_pos).mpr (hi0_max j (Finset.mem_univ j))
    · have hHj_nn : 0 ≤ jointH WG m f j := Finset.sum_nonneg fun l _ =>
        mul_nonneg (mul_nonneg (hnu_nn l) (WG.hW_nonneg j l)) (hf j l).1
      exact div_le_div_of_nonneg_left hHj_nn hh_pos (le_of_lt hH_gt)
  -- Quantities T, U1, L1, ρ, E, G0 at the worst row i0
  let T : ℝ := ∑ j : Fin n, jointNu WG m j * WG.W i0 j * jointB WG m i0 j
  let U1 : ℝ := ∑ j : Fin n, jointNu WG m j * WG.W i0 j * jointB WG m i0 j * f i0 j
  let L1 : ℝ := ∑ j : Fin n, jointNu WG m j * WG.W i0 j * f i0 j * ((d - jointA WG m i0) + (d - jointA WG m j))
  let ρ : ℝ := (∑ x : Fin n, jointNu WG m x * (1 - WG.W i0 x) * jointH WG m f x) / H
  let E : ℝ := ∑ x : Fin n, ∑ j : Fin n, jointNu WG m x * jointNu WG m j *
    (1 - WG.W i0 x) * (1 - WG.W i0 j) * WG.W j x * f j x
  let G0 : ℝ := ∑ j : Fin n, WG.μ j * (S * m j * (1 / m j - 1) ^ 2)
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hnu_nn j) (WG.hW_nonneg i0 j))
      (Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (hnu_nn l) (by linarith [WG.hW_le_one i0 l]))
        (by linarith [WG.hW_le_one j l]))
  have hT_le_ad : T ≤ a * d := by
    have hT_eq : T = ∑ x : Fin n, jointNu WG m x * (1 - WG.W i0 x) *
        (∑ j : Fin n, jointNu WG m j * WG.W i0 j * (1 - WG.W j x)) := by
      dsimp only [T, jointB]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hT_eq]
    calc ∑ x : Fin n, jointNu WG m x * (1 - WG.W i0 x) * (∑ j : Fin n, jointNu WG m j * WG.W i0 j * (1 - WG.W j x))
        ≤ ∑ x : Fin n, jointNu WG m x * (1 - WG.W i0 x) * d := Finset.sum_le_sum fun x _ => by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hnu_nn x) (by linarith [WG.hW_le_one i0 x]))
          calc ∑ j : Fin n, jointNu WG m j * WG.W i0 j * (1 - WG.W j x)
              ≤ jointA WG m x := Finset.sum_le_sum fun j _ => by
                have h1 : jointNu WG m j * WG.W i0 j * (1 - WG.W j x) =
                    (jointNu WG m j * (1 - WG.W x j)) * WG.W i0 j := by rw [WG.hW_symm j x]; ring
                rw [h1]
                exact mul_le_of_le_one_right (mul_nonneg (hnu_nn j) (by linarith [WG.hW_le_one x j])) (WG.hW_le_one i0 j)
            _ ≤ d := (ha_bd x).2
      _ = a * d := by rw [← Finset.sum_mul]; rfl
  have hρ_le_d : ρ ≤ d := by
    dsimp only [ρ]
    rw [div_le_iff₀ hH_pos]
    calc ∑ x : Fin n, jointNu WG m x * (1 - WG.W i0 x) * jointH WG m f x
        ≤ ∑ x : Fin n, jointNu WG m x * (1 - WG.W i0 x) * H := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hi0_max x (Finset.mem_univ x))
            (mul_nonneg (hnu_nn x) (by linarith [WG.hW_le_one i0 x]))
      _ = a * H := by rw [← Finset.sum_mul]; rfl
      _ ≤ d * H := mul_le_mul_of_nonneg_right (ha_bd i0).2 (le_of_lt hH_pos)
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hnu_nn x) (hnu_nn j))
      (by linarith [WG.hW_le_one i0 x])) (by linarith [WG.hW_le_one i0 j])) (WG.hW_nonneg j x)) (hf j x).1
  -- Exact sum identities for W_{i0 j} R_{i0 j} and W_{i0 j} R_{j i0}
  have hsum_R1 : ∑ j : Fin n, jointNu WG m j * WG.W i0 j * jointR WG m f i0 j ≤ d * H - U1 := by
    have hid : ∑ j : Fin n, jointNu WG m j * WG.W i0 j * jointR WG m f i0 j =
        ∑ x : Fin n, jointNu WG m x * WG.W i0 x * f i0 x * (jointA WG m x - jointB WG m i0 x) := by
      dsimp only [jointR]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hinner : ∑ j : Fin n, jointNu WG m j * WG.W i0 j * (1 - WG.W j x) =
          jointA WG m x - jointB WG m i0 x := by
        dsimp only [jointA, jointB]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [WG.hW_symm j x]; ring
      rw [← hinner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hid]
    calc ∑ x : Fin n, jointNu WG m x * WG.W i0 x * f i0 x * (jointA WG m x - jointB WG m i0 x)
        ≤ ∑ x : Fin n, jointNu WG m x * WG.W i0 x * f i0 x * (d - jointB WG m i0 x) := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (by linarith [(ha_bd x).2])
            (mul_nonneg (mul_nonneg (hnu_nn x) (WG.hW_nonneg i0 x)) (hf i0 x).1)
      _ = d * H - U1 := by
          dsimp only [H, U1, jointH]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
  have hsum_R2 : ∑ j : Fin n, jointNu WG m j * WG.W i0 j * jointR WG m f j i0 = ρ * H - E := by
    have hρH : ρ * H = ∑ x : Fin n, jointNu WG m x * (1 - WG.W i0 x) * jointH WG m f x :=
      div_mul_cancel₀ _ (ne_of_gt hH_pos)
    rw [hρH]; dsimp only [jointR, E, jointH]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [WG.hW_symm j x, hfsymm j x]; ring
  -- Integrated squared term: ∑_j ν_j W_{i0 j} S (t_i0 - t_j)^2 ≤ N (d - a)^2 / S + G0
  have hsum_sq : ∑ j : Fin n, jointNu WG m j * WG.W i0 j *
      (S * (coupledT WG r β d m y i0 - coupledT WG r β d m y j) ^ 2) ≤
      N * (d - a) ^ 2 / S + G0 := by
    have hpt : ∀ j : Fin n, jointNu WG m j * WG.W i0 j *
        (S * (coupledT WG r β d m y i0 - coupledT WG r β d m y j) ^ 2) ≤
        jointNu WG m j * ((d - a) ^ 2 / S) + WG.μ j * (S * m j * (1 / m j - 1) ^ 2) := fun j => by
      have hti0 : 1 ≤ coupledT WG r β d m y i0 := by
        rw [ht_eq i0]; exact (one_le_div (hm_pos i0)).mpr (hm i0).2
      have htj : 1 ≤ coupledT WG r β d m y j := by
        rw [ht_eq j]; exact (one_le_div (hm_pos j)).mpr (hm j).2
      -- Since t_i0 ≥ 1 and t_j ≥ 1, (t_i0 - t_j)^2 ≤ (t_i0 - 1)^2 + (t_j - 1)^2
      have hsplit_sq : (coupledT WG r β d m y i0 - coupledT WG r β d m y j) ^ 2 ≤
          (coupledT WG r β d m y i0 - 1) ^ 2 + (coupledT WG r β d m y j - 1) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hti0) (sub_nonneg.mpr htj)]
      -- And S * (t_i0 - 1)^2 ≤ P_i0^2 / S = (d - a)^2 / S
      have hi0_sq : S * (coupledT WG r β d m y i0 - 1) ^ 2 ≤ (d - a) ^ 2 / S := by
        have hsq : coupledT WG r β d m y i0 ^ 2 - 1 = 2 * (d - a) / S := by
          rw [← hP_i0, hP_eq i0, ht_eq i0]; field_simp [ne_of_gt hS_pos]
        have h4 : 4 * (coupledT WG r β d m y i0 - 1) ^ 2 ≤ (2 * (d - a) / S) ^ 2 := by
          have h1 : (coupledT WG r β d m y i0 - 1) * (coupledT WG r β d m y i0 + 1) = 2 * (d - a) / S := by linarith
          have h2 : 4 ≤ (coupledT WG r β d m y i0 + 1) ^ 2 := by nlinarith
          have h3 := congr_arg (fun x => x ^ 2) h1
          rw [mul_pow] at h3; nlinarith [sq_nonneg (coupledT WG r β d m y i0 - 1)]
        have hle : (coupledT WG r β d m y i0 - 1) ^ 2 ≤ (d - a) ^ 2 / S ^ 2 := by
          rw [div_pow] at h4
          have h4eq : (2 * (d - a)) ^ 2 / S ^ 2 = 4 * ((d - a) ^ 2 / S ^ 2) := by ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hS_pos)
        have hne : S ≠ 0 := ne_of_gt hS_pos
        linarith [show S * ((d - a) ^ 2 / S ^ 2) = (d - a) ^ 2 / S by field_simp [hne]]
      have h1 : jointNu WG m j * WG.W i0 j * (S * (coupledT WG r β d m y i0 - coupledT WG r β d m y j) ^ 2) ≤
          jointNu WG m j * (S * (coupledT WG r β d m y i0 - 1) ^ 2 + S * (coupledT WG r β d m y j - 1) ^ 2) := by
        have hnn : 0 ≤ S * (coupledT WG r β d m y i0 - coupledT WG r β d m y j) ^ 2 := by positivity
        have hw1 : jointNu WG m j * WG.W i0 j ≤ jointNu WG m j := mul_le_of_le_one_right (hnu_nn j) (WG.hW_le_one i0 j)
        have hstep1 := mul_le_mul_of_nonneg_right hw1 hnn
        have hstep2 : S * (coupledT WG r β d m y i0 - coupledT WG r β d m y j) ^ 2 ≤
            S * (coupledT WG r β d m y i0 - 1) ^ 2 + S * (coupledT WG r β d m y j - 1) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hsplit_sq (le_of_lt hS_pos); linarith
        exact le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (hnu_nn j))
      rw [ht_eq j] at h1 ⊢
      have h2 : jointNu WG m j * (S * (1 / m j - 1) ^ 2) = WG.μ j * (S * m j * (1 / m j - 1) ^ 2) := by
        dsimp only [jointNu]; ring
      have h3 := mul_le_mul_of_nonneg_left hi0_sq (hnu_nn j)
      have hdist : jointNu WG m j * (S * (coupledT WG r β d m y i0 - 1) ^ 2 + S * (1 / m j - 1) ^ 2) =
          jointNu WG m j * (S * (coupledT WG r β d m y i0 - 1) ^ 2) + jointNu WG m j * (S * (1 / m j - 1) ^ 2) := by ring
      linarith [h1, h2, h3, hdist]
    calc ∑ j : Fin n, jointNu WG m j * WG.W i0 j * (S * (coupledT WG r β d m y i0 - coupledT WG r β d m y j) ^ 2)
        ≤ ∑ j : Fin n, (jointNu WG m j * ((d - a) ^ 2 / S) + WG.μ j * (S * m j * (1 / m j - 1) ^ 2)) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = N * (d - a) ^ 2 / S + G0 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]; dsimp only [N, G0, jointN]; ring
  -- Inequality (7): H * (q*D - d - ρ) + q*L1 + (q+1)*U1 ≤ r*T - E + (r/2)*(N*(d-a)^2/S + G0)
  have hineq7 : H * (q * D - d - ρ) + q * L1 + (q + 1) * U1 ≤
      (r : ℝ) * T - E + ((r : ℝ) / 2) * (N * (d - a) ^ 2 / S + G0) := by
    have hrow_eq : ∑ j : Fin n, jointNu WG m j * WG.W i0 j * (q * jointC WG m i0 j * f i0 j) =
        ∑ j : Fin n, jointNu WG m j * WG.W i0 j *
          ((r : ℝ) * jointB WG m i0 j +
           ((r : ℝ) / 2) * (S * (coupledT WG r β d m y i0 - coupledT WG r β d m y j) ^ 2) +
           jointR WG m f i0 j + jointR WG m f j i0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i0
      · subst hji; simp [WG.hW_diag]
      · have hf_eq := hfixF i0 j
        dsimp only [coupledFPlus] at hf_eq
        rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hji)] at hf_eq
        have hC_pos : 0 < jointC WG m i0 j := by
          have hB_nn : 0 ≤ jointB WG m i0 j := Finset.sum_nonneg fun l _ =>
            mul_nonneg (mul_nonneg (hnu_nn l) (by linarith [WG.hW_le_one i0 l])) (by linarith [WG.hW_le_one j l])
          linarith [(hC_ge i0 j).1, (hC_ge i0 j).2, hB_nn]
        have hne : q * jointC WG m i0 j ≠ 0 := ne_of_gt (mul_pos hq_pos hC_pos)
        rw [← hf_eq]
        have hmul : q * jointC WG m i0 j * (((r : ℝ) * jointB WG m i0 j +
            ((r : ℝ) / 2) * S * (coupledT WG r β d m y i0 - coupledT WG r β d m y j) ^ 2 +
            jointR WG m f i0 j + jointR WG m f j i0) / (q * jointC WG m i0 j)) =
            (r : ℝ) * jointB WG m i0 j +
            ((r : ℝ) / 2) * (S * (coupledT WG r β d m y i0 - coupledT WG r β d m y j) ^ 2) +
            jointR WG m f i0 j + jointR WG m f j i0 := by
          rw [mul_div_cancel₀ _ hne]; ring
        rw [hmul]
    have hlhs : ∑ j : Fin n, jointNu WG m j * WG.W i0 j * (q * jointC WG m i0 j * f i0 j) =
        q * D * H + q * U1 + q * L1 := by
      have hterm : ∀ j : Fin n, jointNu WG m j * WG.W i0 j * (q * jointC WG m i0 j * f i0 j) =
          q * D * (jointNu WG m j * WG.W i0 j * f i0 j) +
          q * (jointNu WG m j * WG.W i0 j * jointB WG m i0 j * f i0 j) +
          q * (jointNu WG m j * WG.W i0 j * f i0 j * ((d - jointA WG m i0) + (d - jointA WG m j))) := fun j => by
        rw [jointC_identity WG m i0 j]; dsimp only [D, N]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    have hrhs_le : ∑ j : Fin n, jointNu WG m j * WG.W i0 j *
        ((r : ℝ) * jointB WG m i0 j +
         ((r : ℝ) / 2) * (S * (coupledT WG r β d m y i0 - coupledT WG r β d m y j) ^ 2) +
         jointR WG m f i0 j + jointR WG m f j i0) ≤
        (r : ℝ) * T + ((r : ℝ) / 2) * (N * (d - a) ^ 2 / S + G0) + (d * H - U1) + (ρ * H - E) := by
      have hsplit : ∑ j : Fin n, jointNu WG m j * WG.W i0 j *
          ((r : ℝ) * jointB WG m i0 j +
           ((r : ℝ) / 2) * (S * (coupledT WG r β d m y i0 - coupledT WG r β d m y j) ^ 2) +
           jointR WG m f i0 j + jointR WG m f j i0) =
          (r : ℝ) * T + ((r : ℝ) / 2) * (∑ j : Fin n, jointNu WG m j * WG.W i0 j *
            (S * (coupledT WG r β d m y i0 - coupledT WG r β d m y j) ^ 2)) +
          (∑ j : Fin n, jointNu WG m j * WG.W i0 j * jointR WG m f i0 j) +
          (∑ j : Fin n, jointNu WG m j * WG.W i0 j * jointR WG m f j i0) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1; congr 1; congr 1
        · dsimp only [T]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit]
      have hmul_sq := mul_le_mul_of_nonneg_left hsum_sq (by positivity : (0 : ℝ) ≤ (r : ℝ) / 2)
      linarith [hsum_R1, hsum_R2]
    linarith
  -- Inequality (8): q*L1 + (q+1)*U1 ≥ K * T^2 / ((N - a)*D + T)
  have hineq8 : K * T ^ 2 / ((N - a) * D + T) ≤ q * L1 + (q + 1) * U1 := by
    have hpt : ∀ j : Fin n,
        jointNu WG m j * WG.W i0 j * (K * jointB WG m i0 j ^ 2 / (D + jointB WG m i0 j)) ≤
        jointNu WG m j * WG.W i0 j *
          (q * ((d - jointA WG m i0) + (d - jointA WG m j)) + (q + 1) * jointB WG m i0 j) * f i0 j := fun j => by
      by_cases hji : j = i0
      · subst hji; simp [WG.hW_diag]
      · have hB_nn : 0 ≤ jointB WG m i0 j := Finset.sum_nonneg fun l _ =>
          mul_nonneg (mul_nonneg (hnu_nn l) (by linarith [WG.hW_le_one i0 l])) (by linarith [WG.hW_le_one j l])
        have hB_le_d : jointB WG m i0 j ≤ d := by
          calc jointB WG m i0 j ≤ jointA WG m i0 := Finset.sum_le_sum fun l _ =>
                mul_le_of_le_one_right (mul_nonneg (hnu_nn l) (by linarith [WG.hW_le_one i0 l]))
                  (by linarith [WG.hW_nonneg j l])
            _ ≤ d := (ha_bd i0).2
        have hC_pos : 0 < jointC WG m i0 j := by linarith [(hC_ge i0 j).1, (hC_ge i0 j).2, hB_nn]
        have hf_ge : (r : ℝ) * jointB WG m i0 j / (q * jointC WG m i0 j) ≤ f i0 j := by
          rw [← hfixF i0 j]; dsimp only [coupledFPlus]
          rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hji)]
          apply div_le_div_of_nonneg_right _ (le_of_lt (mul_pos hq_pos hC_pos))
          have hR1 : 0 ≤ jointR WG m f i0 j := Finset.sum_nonneg fun l _ =>
            mul_nonneg (mul_nonneg (mul_nonneg (hnu_nn l) (WG.hW_nonneg i0 l)) (hf i0 l).1) (by linarith [WG.hW_le_one j l])
          have hR2 : 0 ≤ jointR WG m f j i0 := Finset.sum_nonneg fun l _ =>
            mul_nonneg (mul_nonneg (mul_nonneg (hnu_nn l) (WG.hW_nonneg j l)) (hf j l).1) (by linarith [WG.hW_le_one i0 l])
          have hsq_nn : 0 ≤ ((r : ℝ) / 2) * coupledS WG r β d m *
              (coupledT WG r β d m y i0 - coupledT WG r β d m y j) ^ 2 :=
            mul_nonneg (mul_nonneg (by positivity) (le_of_lt hS_pos)) (sq_nonneg _)
          linarith
        set b := jointB WG m i0 j
        set u := (d - jointA WG m i0) + (d - jointA WG m j)
        have hu_nn : 0 ≤ u := by dsimp only [u]; linarith [(ha_bd i0).2, (ha_bd j).2]
        have hC_eq : jointC WG m i0 j = D + b + u := by rw [jointC_identity]; dsimp only [D, N, b, u]; ring
        have hqD_ge_b : b ≤ q * D := by
          have : 2 * d < q * (1 - z - 2 * d) := hC.hqD0
          have : 1 - z - 2 * d ≤ D := by dsimp only [D]; linarith
          nlinarith [hC.hd]
        have hcore : K * b ^ 2 / (D + b) ≤ (q * u + (q + 1) * b) * ((r : ℝ) * b / (q * (D + b + u))) := by
          have hden1 : 0 < D + b := by linarith
          have hden2 : 0 < q * (D + b + u) := mul_pos hq_pos (by linarith)
          rw [div_le_iff₀ hden1]
          have h1 : (q * u + (q + 1) * b) * ((r : ℝ) * b / (q * (D + b + u))) * (D + b) - K * b ^ 2 =
              (r : ℝ) * b * u * (q * D - b) / (q * (D + b + u)) := by
            dsimp only [K, q]; field_simp [ne_of_gt hq_pos, ne_of_gt (by linarith : 0 < D + b + u)]; ring
          have hnn : 0 ≤ (r : ℝ) * b * u * (q * D - b) / (q * (D + b + u)) :=
            div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hr_pos) hB_nn) hu_nn) (by linarith)) (le_of_lt hden2)
          linarith
        have hcore2 : K * b ^ 2 / (D + b) ≤ (q * u + (q + 1) * b) * f i0 j := by
          rw [← hC_eq] at hcore
          exact le_trans hcore (mul_le_mul_of_nonneg_left hf_ge (by nlinarith))
        have hmul := mul_le_mul_of_nonneg_left hcore2 (mul_nonneg (hnu_nn j) (WG.hW_nonneg i0 j))
        linarith [show jointNu WG m j * WG.W i0 j * ((q * u + (q + 1) * b) * f i0 j) =
          jointNu WG m j * WG.W i0 j * (q * u + (q + 1) * b) * f i0 j by ring]
    have hsum_nuW : ∑ j : Fin n, jointNu WG m j * WG.W i0 j = N - a := by
      dsimp only [N, a, jointN, jointA]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hNa_pos : 0 < N - a := by linarith [(ha_bd i0).2, hD_pos, hC.hd]
    -- Cauchy-Schwarz: ∑ w_j * b_j^2 / (D + b_j) ≥ T^2 / ((N - a)*D + T)
    have hcs : T ^ 2 / ((N - a) * D + T) ≤
        ∑ j : Fin n, jointNu WG m j * WG.W i0 j * (jointB WG m i0 j ^ 2 / (D + jointB WG m i0 j)) := by
      have hden_pos : 0 < (N - a) * D + T := by nlinarith
      rw [div_le_iff₀ hden_pos]
      have hsum_den : (N - a) * D + T = ∑ j : Fin n, jointNu WG m j * WG.W i0 j * (D + jointB WG m i0 j) := by
        calc (N - a) * D + T
            = (∑ j : Fin n, jointNu WG m j * WG.W i0 j) * D +
              ∑ j : Fin n, jointNu WG m j * WG.W i0 j * jointB WG m i0 j := by rw [hsum_nuW]
          _ = ∑ j : Fin n, jointNu WG m j * WG.W i0 j * (D + jointB WG m i0 j) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum_den]
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun j => Real.sqrt (jointNu WG m j * WG.W i0 j * (D + jointB WG m i0 j)))
        (fun j => Real.sqrt (jointNu WG m j * WG.W i0 j * (jointB WG m i0 j ^ 2 / (D + jointB WG m i0 j))))
      have hlhs_cs : ∑ j : Fin n,
          Real.sqrt (jointNu WG m j * WG.W i0 j * (D + jointB WG m i0 j)) *
          Real.sqrt (jointNu WG m j * WG.W i0 j * (jointB WG m i0 j ^ 2 / (D + jointB WG m i0 j))) = T := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hB_nn : 0 ≤ jointB WG m i0 j := Finset.sum_nonneg fun l _ =>
          mul_nonneg (mul_nonneg (hnu_nn l) (by linarith [WG.hW_le_one i0 l])) (by linarith [WG.hW_le_one j l])
        have hDb_pos : 0 < D + jointB WG m i0 j := by linarith
        rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg (hnu_nn j) (WG.hW_nonneg i0 j)) (le_of_lt hDb_pos))]
        have hprod : jointNu WG m j * WG.W i0 j * (D + jointB WG m i0 j) *
            (jointNu WG m j * WG.W i0 j * (jointB WG m i0 j ^ 2 / (D + jointB WG m i0 j))) =
            (jointNu WG m j * WG.W i0 j * jointB WG m i0 j) ^ 2 := by
          field_simp [ne_of_gt hDb_pos]
        rw [hprod, Real.sqrt_sq (mul_nonneg (mul_nonneg (hnu_nn j) (WG.hW_nonneg i0 j)) hB_nn)]
      have hr1_cs : ∑ j : Fin n, Real.sqrt (jointNu WG m j * WG.W i0 j * (D + jointB WG m i0 j)) ^ 2 =
          ∑ j : Fin n, jointNu WG m j * WG.W i0 j * (D + jointB WG m i0 j) := by
        refine Finset.sum_congr rfl fun j _ => Real.sq_sqrt ?_
        have hB_nn : 0 ≤ jointB WG m i0 j := Finset.sum_nonneg fun l _ =>
          mul_nonneg (mul_nonneg (hnu_nn l) (by linarith [WG.hW_le_one i0 l])) (by linarith [WG.hW_le_one j l])
        exact mul_nonneg (mul_nonneg (hnu_nn j) (WG.hW_nonneg i0 j)) (by linarith)
      have hr2_cs : ∑ j : Fin n, Real.sqrt (jointNu WG m j * WG.W i0 j * (jointB WG m i0 j ^ 2 / (D + jointB WG m i0 j))) ^ 2 =
          ∑ j : Fin n, jointNu WG m j * WG.W i0 j * (jointB WG m i0 j ^ 2 / (D + jointB WG m i0 j)) := by
        refine Finset.sum_congr rfl fun j _ => Real.sq_sqrt ?_
        have hB_nn : 0 ≤ jointB WG m i0 j := Finset.sum_nonneg fun l _ =>
          mul_nonneg (mul_nonneg (hnu_nn l) (by linarith [WG.hW_le_one i0 l])) (by linarith [WG.hW_le_one j l])
        exact mul_nonneg (mul_nonneg (hnu_nn j) (WG.hW_nonneg i0 j)) (div_nonneg (sq_nonneg _) (by linarith))
      rw [hlhs_cs, hr1_cs, hr2_cs] at hCS; linarith
    calc K * T ^ 2 / ((N - a) * D + T)
        = K * (T ^ 2 / ((N - a) * D + T)) := by ring
      _ ≤ K * ∑ j : Fin n, jointNu WG m j * WG.W i0 j * (jointB WG m i0 j ^ 2 / (D + jointB WG m i0 j)) :=
          mul_le_mul_of_nonneg_left hcs (div_nonneg (mul_nonneg (le_of_lt hr_pos) (by linarith)) (le_of_lt hq_pos))
      _ = ∑ j : Fin n, jointNu WG m j * WG.W i0 j * (K * jointB WG m i0 j ^ 2 / (D + jointB WG m i0 j)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j : Fin n, jointNu WG m j * WG.W i0 j *
            (q * ((d - jointA WG m i0) + (d - jointA WG m j)) + (q + 1) * jointB WG m i0 j) * f i0 j :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = q * L1 + (q + 1) * U1 := by
          dsimp only [L1, U1]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
  -- Inequality (9): E ≥ (r / (q * N)) * (T^2 / (N - a) - d * (a * d - T))
  have hineq9 : ((r : ℝ) / (q * N)) * (T ^ 2 / (N - a) - d * (a * d - T)) ≤ E := by
    have hN_pos : 0 < N := by linarith [hD_pos, hC.hd]
    have hNa_pos : 0 < N - a := by linarith [(ha_bd i0).2, hD_pos, hC.hd]
    have hE_ge1 : ((r : ℝ) / (q * N)) *
        ∑ x : Fin n, ∑ j : Fin n, jointNu WG m x * jointNu WG m j *
          (1 - WG.W i0 x) * (1 - WG.W i0 j) * WG.W j x * jointB WG m j x ≤ E := by
      dsimp only [E]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hjx : j = x
      · subst hjx; simp [WG.hW_diag]
      · have hB_nn : 0 ≤ jointB WG m j x := Finset.sum_nonneg fun l _ =>
          mul_nonneg (mul_nonneg (hnu_nn l) (by linarith [WG.hW_le_one j l])) (by linarith [WG.hW_le_one x l])
        have hC_pos : 0 < jointC WG m j x := by linarith [(hC_ge j x).1, (hC_ge j x).2, hB_nn]
        have hC_le_N : jointC WG m j x ≤ N := by
          calc jointC WG m j x ≤ ∑ l : Fin n, jointNu WG m l := Finset.sum_le_sum fun l _ => by
                have hprod : WG.W j l * WG.W x l ≤ 1 := by
                  nlinarith [WG.hW_nonneg j l, WG.hW_le_one j l, WG.hW_nonneg x l, WG.hW_le_one x l]
                have := mul_le_of_le_one_right (hnu_nn l) hprod
                linarith [show jointNu WG m l * WG.W j l * WG.W x l = jointNu WG m l * (WG.W j l * WG.W x l) by ring]
            _ = N := rfl
        have hf_ge : (r : ℝ) * jointB WG m j x / (q * N) ≤ f j x := by
          have h1 : (r : ℝ) * jointB WG m j x / (q * jointC WG m j x) ≤ f j x := by
            rw [← hfixF j x]; dsimp only [coupledFPlus]
            rw [ite_eq_right_iff.mpr (fun h => absurd h hjx)]
            apply div_le_div_of_nonneg_right _ (le_of_lt (mul_pos hq_pos hC_pos))
            have hR1 : 0 ≤ jointR WG m f j x := Finset.sum_nonneg fun l _ =>
              mul_nonneg (mul_nonneg (mul_nonneg (hnu_nn l) (WG.hW_nonneg j l)) (hf j l).1) (by linarith [WG.hW_le_one x l])
            have hR2 : 0 ≤ jointR WG m f x j := Finset.sum_nonneg fun l _ =>
              mul_nonneg (mul_nonneg (mul_nonneg (hnu_nn l) (WG.hW_nonneg x l)) (hf x l).1) (by linarith [WG.hW_le_one j l])
            have hsq_nn : 0 ≤ ((r : ℝ) / 2) * coupledS WG r β d m *
                (coupledT WG r β d m y j - coupledT WG r β d m y x) ^ 2 :=
              mul_nonneg (mul_nonneg (by positivity) (le_of_lt hS_pos)) (sq_nonneg _)
            linarith
          exact le_trans (div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hr_pos) hB_nn)
            (mul_pos hq_pos hC_pos) (mul_le_mul_of_nonneg_left hC_le_N (le_of_lt hq_pos))) h1
        have hcoeff_nn : 0 ≤ jointNu WG m x * jointNu WG m j * (1 - WG.W i0 x) * (1 - WG.W i0 j) * WG.W j x :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hnu_nn x) (hnu_nn j))
            (by linarith [WG.hW_le_one i0 x])) (by linarith [WG.hW_le_one i0 j])) (WG.hW_nonneg j x)
        have := mul_le_mul_of_nonneg_left hf_ge hcoeff_nn
        linarith [show ((r : ℝ) / (q * N)) * (jointNu WG m x * jointNu WG m j *
            (1 - WG.W i0 x) * (1 - WG.W i0 j) * WG.W j x * jointB WG m j x) =
            (jointNu WG m x * jointNu WG m j * (1 - WG.W i0 x) * (1 - WG.W i0 j) * WG.W j x) *
            ((r : ℝ) * jointB WG m j x / (q * N)) by ring]
    -- Expand W_{jx} = 1 - M_{jx}: positive term ≥ T^2/(N - a), subtracted term ≤ d*(a*d - T)
    have hsplit_W : (∑ x : Fin n, ∑ j : Fin n, jointNu WG m x * jointNu WG m j *
          (1 - WG.W i0 x) * (1 - WG.W i0 j) * WG.W j x * jointB WG m j x) =
        (∑ y : Fin n, jointNu WG m y * jointB WG m i0 y ^ 2) -
        (∑ x : Fin n, ∑ j : Fin n, jointNu WG m x * jointNu WG m j *
          (1 - WG.W i0 x) * (1 - WG.W i0 j) * (1 - WG.W j x) * jointB WG m j x) := by
      have hpos_id : ∑ x : Fin n, ∑ j : Fin n, jointNu WG m x * jointNu WG m j *
            (1 - WG.W i0 x) * (1 - WG.W i0 j) * jointB WG m j x =
          ∑ y : Fin n, jointNu WG m y * jointB WG m i0 y ^ 2 := by
        have hstep1 : ∑ x : Fin n, ∑ j : Fin n, jointNu WG m x * jointNu WG m j *
              (1 - WG.W i0 x) * (1 - WG.W i0 j) * jointB WG m j x =
            ∑ y : Fin n, jointNu WG m y *
              (∑ x : Fin n, jointNu WG m x * (1 - WG.W i0 x) * (1 - WG.W y x)) *
              (∑ j : Fin n, jointNu WG m j * (1 - WG.W i0 j) * (1 - WG.W y j)) := by
          have hmul_prod : ∀ c (f g : Fin n → ℝ), c * (∑ x : Fin n, f x) * (∑ j : Fin n, g j) =
              ∑ x : Fin n, ∑ j : Fin n, c * f x * g j := fun c f g => by
            have h1 : c * (∑ x : Fin n, f x) = ∑ x : Fin n, c * f x := Finset.mul_sum _ _ _
            calc c * (∑ x : Fin n, f x) * (∑ j : Fin n, g j)
                = (∑ x : Fin n, c * f x) * (∑ j : Fin n, g j) := by rw [h1]
              _ = ∑ x : Fin n, (c * f x) * (∑ j : Fin n, g j) := Finset.sum_mul _ _ _
              _ = ∑ x : Fin n, ∑ j : Fin n, c * f x * g j :=
                  Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
          calc ∑ x : Fin n, ∑ j : Fin n, jointNu WG m x * jointNu WG m j *
                (1 - WG.W i0 x) * (1 - WG.W i0 j) * jointB WG m j x
              = ∑ x : Fin n, ∑ j : Fin n, ∑ y : Fin n, jointNu WG m x * jointNu WG m j *
                  (1 - WG.W i0 x) * (1 - WG.W i0 j) * (jointNu WG m y * (1 - WG.W j y) * (1 - WG.W x y)) := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
                dsimp only [jointB]; rw [Finset.mul_sum]
            _ = ∑ x : Fin n, ∑ y : Fin n, ∑ j : Fin n, jointNu WG m x * jointNu WG m j *
                  (1 - WG.W i0 x) * (1 - WG.W i0 j) * (jointNu WG m y * (1 - WG.W j y) * (1 - WG.W x y)) :=
                Finset.sum_congr rfl fun x _ => Finset.sum_comm
            _ = ∑ y : Fin n, ∑ x : Fin n, ∑ j : Fin n, jointNu WG m x * jointNu WG m j *
                  (1 - WG.W i0 x) * (1 - WG.W i0 j) * (jointNu WG m y * (1 - WG.W j y) * (1 - WG.W x y)) :=
                Finset.sum_comm
            _ = ∑ y : Fin n, jointNu WG m y *
                  (∑ x : Fin n, jointNu WG m x * (1 - WG.W i0 x) * (1 - WG.W y x)) *
                  (∑ j : Fin n, jointNu WG m j * (1 - WG.W i0 j) * (1 - WG.W y j)) := by
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [hmul_prod]
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by
                  rw [WG.hW_symm j y, WG.hW_symm x y]; ring
        rw [hstep1]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hB_eq : ∑ x : Fin n, jointNu WG m x * (1 - WG.W i0 x) * (1 - WG.W y x) = jointB WG m i0 y := rfl
        rw [hB_eq]; ring
      rw [← hpos_id, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hpos_ge : T ^ 2 / (N - a) ≤ ∑ y : Fin n, jointNu WG m y * jointB WG m i0 y ^ 2 := by
      rw [div_le_iff₀ hNa_pos]
      have hsum_nuW : ∑ j : Fin n, jointNu WG m j * WG.W i0 j = N - a := by
        dsimp only [N, a, jointN, jointA]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun j => Real.sqrt (jointNu WG m j * WG.W i0 j))
        (fun j => Real.sqrt (jointNu WG m j * WG.W i0 j) * jointB WG m i0 j)
      have hlhs : ∑ j : Fin n, Real.sqrt (jointNu WG m j * WG.W i0 j) *
          (Real.sqrt (jointNu WG m j * WG.W i0 j) * jointB WG m i0 j) = T := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (mul_nonneg (hnu_nn j) (WG.hW_nonneg i0 j))]
      have hr1 : ∑ j : Fin n, Real.sqrt (jointNu WG m j * WG.W i0 j) ^ 2 = N - a := by
        rw [← hsum_nuW]; refine Finset.sum_congr rfl fun j _ =>
          Real.sq_sqrt (mul_nonneg (hnu_nn j) (WG.hW_nonneg i0 j))
      have hr2 : ∑ j : Fin n, (Real.sqrt (jointNu WG m j * WG.W i0 j) * jointB WG m i0 j) ^ 2 ≤
          ∑ j : Fin n, jointNu WG m j * jointB WG m i0 j ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (hnu_nn j) (WG.hW_nonneg i0 j))]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hnu_nn j) (WG.hW_le_one i0 j)) (sq_nonneg _)
      rw [hlhs, hr1] at hCS; nlinarith
    have hsub_le : ∑ x : Fin n, ∑ j : Fin n, jointNu WG m x * jointNu WG m j *
          (1 - WG.W i0 x) * (1 - WG.W i0 j) * (1 - WG.W j x) * jointB WG m j x ≤
        d * (a * d - T) := by
      have hB_le_d : ∀ j x, jointB WG m j x ≤ d := fun j x => by
        calc jointB WG m j x ≤ jointA WG m j := Finset.sum_le_sum fun l _ =>
              mul_le_of_le_one_right (mul_nonneg (hnu_nn l) (by linarith [WG.hW_le_one j l]))
                (by linarith [WG.hW_nonneg x l])
          _ ≤ d := (ha_bd j).2
      have h1 : ∑ x : Fin n, ∑ j : Fin n, jointNu WG m x * jointNu WG m j *
            (1 - WG.W i0 x) * (1 - WG.W i0 j) * (1 - WG.W j x) * jointB WG m j x ≤
          d * ∑ x : Fin n, ∑ j : Fin n, jointNu WG m x * jointNu WG m j *
            (1 - WG.W i0 x) * (1 - WG.W i0 j) * (1 - WG.W j x) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
        have hnn : 0 ≤ jointNu WG m x * jointNu WG m j * (1 - WG.W i0 x) * (1 - WG.W i0 j) * (1 - WG.W j x) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hnu_nn x) (hnu_nn j))
            (by linarith [WG.hW_le_one i0 x])) (by linarith [WG.hW_le_one i0 j])) (by linarith [WG.hW_le_one j x])
        nlinarith [hB_le_d j x]
      have h2 : ∑ x : Fin n, ∑ j : Fin n, jointNu WG m x * jointNu WG m j *
            (1 - WG.W i0 x) * (1 - WG.W i0 j) * (1 - WG.W j x) ≤ a * d - T := by
        have hid : ∑ x : Fin n, ∑ j : Fin n, jointNu WG m x * jointNu WG m j *
              (1 - WG.W i0 x) * (1 - WG.W i0 j) * (1 - WG.W j x) =
            (∑ x : Fin n, jointNu WG m x * (1 - WG.W i0 x) * jointA WG m x) - T := by
          have hT_eq : T = ∑ x : Fin n, jointNu WG m x * (1 - WG.W i0 x) *
              (∑ j : Fin n, jointNu WG m j * WG.W i0 j * (1 - WG.W j x)) := by
            dsimp only [T, jointB]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring
          rw [hT_eq, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only [jointA]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by rw [WG.hW_symm j x]; ring
        rw [hid]
        have hax : ∑ x : Fin n, jointNu WG m x * (1 - WG.W i0 x) * jointA WG m x ≤ a * d := by
          calc ∑ x : Fin n, jointNu WG m x * (1 - WG.W i0 x) * jointA WG m x
              ≤ ∑ x : Fin n, jointNu WG m x * (1 - WG.W i0 x) * d := Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_left (ha_bd x).2 (mul_nonneg (hnu_nn x) (by linarith [WG.hW_le_one i0 x]))
            _ = a * d := by rw [← Finset.sum_mul]; rfl
        linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (le_of_lt hC.hd))
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (le_of_lt hr_pos) (le_of_lt (mul_pos hq_pos hN_pos)))) hE_ge1
  -- §7.4: Row-mass bound ∫ y_j ≥ 2ρ - E / H and exact vertex identity
  have hint_y : 2 * ρ - E / H ≤ ∑ j : Fin n, WG.μ j * y j := by
    have h1 : 2 * ρ * H - E ≤ ∑ j : Fin n, jointNu WG m j * jointH WG m f j := by
      have hρH : ρ * H = ∑ x : Fin n, jointNu WG m x * (1 - WG.W i0 x) * jointH WG m f x :=
        div_mul_cancel₀ _ (ne_of_gt hH_pos)
      have hid : 2 * (ρ * H) - E = ∑ x : Fin n, ∑ j : Fin n,
          jointNu WG m x * jointNu WG m j * (1 - WG.W i0 x * WG.W i0 j) * WG.W j x * f j x := by
        rw [hρH]; dsimp only [E, jointH]
        have hsym : ∑ x : Fin n, jointNu WG m x * (1 - WG.W i0 x) *
              (∑ j : Fin n, jointNu WG m j * WG.W x j * f x j) =
            ∑ x : Fin n, ∑ j : Fin n, jointNu WG m x * jointNu WG m j * (1 - WG.W i0 j) * WG.W j x * f j x := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by
            rw [WG.hW_symm j x, hfsymm j x]; ring
        have h1' : 2 * ∑ x : Fin n, jointNu WG m x * (1 - WG.W i0 x) *
              (∑ j : Fin n, jointNu WG m j * WG.W x j * f x j) =
            (∑ x : Fin n, ∑ j : Fin n, jointNu WG m x * jointNu WG m j * (1 - WG.W i0 x) * WG.W j x * f j x) +
            (∑ x : Fin n, ∑ j : Fin n, jointNu WG m x * jointNu WG m j * (1 - WG.W i0 j) * WG.W j x * f j x) := by
          have hA : ∑ x : Fin n, jointNu WG m x * (1 - WG.W i0 x) * (∑ j : Fin n, jointNu WG m j * WG.W x j * f x j) =
              ∑ x : Fin n, ∑ j : Fin n, jointNu WG m x * jointNu WG m j * (1 - WG.W i0 x) * WG.W j x * f j x := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by
              rw [WG.hW_symm x j, hfsymm x j]; ring
          linarith
        rw [h1', ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [WG.hW_symm j x, hfsymm j x]; ring
      have hrhs_eq : ∑ j : Fin n, jointNu WG m j * jointH WG m f j =
          ∑ x : Fin n, ∑ j : Fin n, jointNu WG m x * jointNu WG m j * WG.W j x * f j x := by
        dsimp only [jointH]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring
      rw [show 2 * ρ * H - E = 2 * (ρ * H) - E by ring, hid, hrhs_eq]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => ?_
      have hnn : 0 ≤ jointNu WG m x * jointNu WG m j * WG.W j x * f j x :=
        mul_nonneg (mul_nonneg (mul_nonneg (hnu_nn x) (hnu_nn j)) (WG.hW_nonneg j x)) (hf j x).1
      have hle1 : 1 - WG.W i0 x * WG.W i0 j ≤ 1 := by nlinarith [WG.hW_nonneg i0 x, WG.hW_nonneg i0 j]
      nlinarith
    have h2 : 2 * ρ - E / H ≤ ∑ j : Fin n, jointNu WG m j * (jointH WG m f j / H) := by
      have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hH_pos)
      have hdiv_lhs : (2 * ρ * H - E) / H = 2 * ρ - E / H := by
        rw [sub_div, mul_div_cancel_right₀ (2 * ρ) (ne_of_gt hH_pos)]
      have hdiv_rhs : (∑ j : Fin n, jointNu WG m j * jointH WG m f j) / H =
          ∑ j : Fin n, jointNu WG m j * (jointH WG m f j / H) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => mul_div_assoc _ _ _
      linarith [hdiv, hdiv_lhs, hdiv_rhs]
    calc 2 * ρ - E / H
        ≤ ∑ j : Fin n, jointNu WG m j * (jointH WG m f j / H) := h2
      _ ≤ ∑ j : Fin n, WG.μ j * (jointH WG m f j / H) := Finset.sum_le_sum fun j _ => by
          have hHj_nn : 0 ≤ jointH WG m f j := Finset.sum_nonneg fun l _ =>
            mul_nonneg (mul_nonneg (hnu_nn l) (WG.hW_nonneg j l)) (hf j l).1
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (le_of_lt (WG.hμ_pos j)) (hm j).2)
            (div_nonneg hHj_nn (le_of_lt hH_pos))
      _ ≤ ∑ j : Fin n, WG.μ j * y j := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hy_ge_ratio j) (le_of_lt (WG.hμ_pos j))
  -- Exact vertex identity: Z*(S - d) + ∫(P_j - S*ℓ_j) = ∫ m_j u_j + v*(1 - ∫ y_j)
  let u_fn : Fin n → ℝ := fun j => d - ∑ l : Fin n, WG.μ l * (1 - WG.W j l)
  let Δ_fn : Fin n → ℝ := fun j => ∑ l : Fin n, WG.μ l * (1 - WG.W j l) * (1 - m l)
  have hP_decomp : ∀ j : Fin n, coupledP WG r β d m y j = u_fn j + Δ_fn j + v * (1 - y j) := fun j => by
    dsimp only [coupledP, u_fn, Δ_fn, jointA, jointNu, v]
    have hsub : (∑ l : Fin n, WG.μ l * (1 - WG.W j l)) - ∑ l : Fin n, WG.μ l * m l * (1 - WG.W j l) =
        ∑ l : Fin n, WG.μ l * (1 - WG.W j l) * (1 - m l) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ => by ring
    linarith
  have hZ_eq : Z = ∑ j : Fin n, WG.μ j * (1 - m j) := by
    dsimp only [Z, N, jointN]
    calc 1 - ∑ j : Fin n, WG.μ j * m j = (∑ j : Fin n, WG.μ j) - ∑ j : Fin n, WG.μ j * m j := by rw [WG.hμ_sum]
      _ = ∑ j : Fin n, WG.μ j * (1 - m j) := by rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
  have hvtx_id : Z * (S - d) + ∑ j : Fin n, WG.μ j * (coupledP WG r β d m y j - S * (1 - m j)) =
      (∑ j : Fin n, WG.μ j * (m j * u_fn j)) + v * (1 - ∑ j : Fin n, WG.μ j * y j) := by
    have hΔ_int : ∑ j : Fin n, WG.μ j * Δ_fn j = ∑ l : Fin n, WG.μ l * (1 - m l) * (d - u_fn l) := by
      dsimp only [Δ_fn, u_fn]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      have h1 : d - (d - ∑ j : Fin n, WG.μ j * (1 - WG.W l j)) = ∑ j : Fin n, WG.μ j * (1 - WG.W l j) := by ring
      rw [h1, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [WG.hW_symm j l]; ring
    have hlhs : Z * (S - d) + ∑ j : Fin n, WG.μ j * (coupledP WG r β d m y j - S * (1 - m j)) =
        (∑ j : Fin n, WG.μ j * u_fn j) + (∑ j : Fin n, WG.μ j * Δ_fn j) +
        v * (1 - ∑ j : Fin n, WG.μ j * y j) - d * Z := by
      have hPsum : ∑ j : Fin n, WG.μ j * coupledP WG r β d m y j =
          (∑ j : Fin n, WG.μ j * u_fn j) + (∑ j : Fin n, WG.μ j * Δ_fn j) +
          v * (1 - ∑ j : Fin n, WG.μ j * y j) := by
        simp_rw [hP_decomp]
        have h1 : ∑ j : Fin n, WG.μ j * (u_fn j + Δ_fn j + v * (1 - y j)) =
            (∑ j : Fin n, WG.μ j * u_fn j) + (∑ j : Fin n, WG.μ j * Δ_fn j) +
            v * (∑ j : Fin n, WG.μ j - ∑ j : Fin n, WG.μ j * y j) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, WG.hμ_sum]
      have hSsum : ∑ j : Fin n, WG.μ j * (S * (1 - m j)) = S * Z := by
        rw [hZ_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have hsplit : ∑ j : Fin n, WG.μ j * (coupledP WG r β d m y j - S * (1 - m j)) =
          (∑ j : Fin n, WG.μ j * coupledP WG r β d m y j) - ∑ j : Fin n, WG.μ j * (S * (1 - m j)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, hPsum, hSsum]; ring
    rw [hlhs, hΔ_int, hZ_eq]
    have hcomb : (∑ j : Fin n, WG.μ j * u_fn j) + (∑ l : Fin n, WG.μ l * (1 - m l) * (d - u_fn l)) -
        d * ∑ j : Fin n, WG.μ j * (1 - m j) = ∑ j : Fin n, WG.μ j * (m j * u_fn j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  -- Combine (7), (8), (9), row-mass bound, and lam * vertex identity!
  -- Explicitly establish the two sign facts: (1) q*D - d - ρ > 0, (2) E ≥ 0 (already hE_nn)
  have hsign_lhs : 0 < q * D - d - ρ := by
    have : 2 * d < q * (1 - z - 2 * d) := hC.hqD0
    have : 1 - z - 2 * d ≤ D := by dsimp only [D]; linarith
    nlinarith [hρ_le_d, hC.hd]
  have hv_div_H : v / H < 1 / (r : ℝ) := by
    have hv_eq : v = h / (r : ℝ) := rfl
    rw [hv_eq, div_div, div_lt_div_iff₀ (mul_pos hr_pos hH_pos) hr_pos]
    nlinarith [hH_gt, hr_pos]
  -- Move H*(q*D - d - ρ) down to h*(q*D - d - ρ) using hsign_lhs, add lam * (RHS - LHS) = 0 of vertex identity!
  let J_fn : Fin n → ℝ := fun j =>
    ((r : ℝ) / 2) * (S * m j * (1 / m j - 1) ^ 2) -
    lam * (coupledP WG r β d m y j - S * (1 - m j)) + lam * (m j * u_fn j)
  have hineq10 : h * (q * D - 2 * d) ≤
      (r : ℝ) * T - K * T ^ 2 / ((N - a) * D + T) - (1 - lam / (r : ℝ)) * E +
      ((r : ℝ) / 2) * N * (d - a) ^ 2 / S +
      (∑ j : Fin n, WG.μ j * J_fn j) + lam * (v * (1 - 2 * d) - Z * (S - d)) := by
    have hH_drop : h * (q * D - d - ρ) ≤ H * (q * D - d - ρ) :=
      mul_le_mul_of_nonneg_right (le_of_lt hH_gt) (le_of_lt hsign_lhs)
    have hE_coeff : lam * (v * (E / H)) ≤ (lam / (r : ℝ)) * E := by
      have h1 : v * (E / H) = (v / H) * E := by ring
      rw [h1]
      have h2 : (v / H) * E ≤ (1 / (r : ℝ)) * E := mul_le_mul_of_nonneg_right (le_of_lt hv_div_H) hE_nn
      have := mul_le_mul_of_nonneg_left h2 (le_of_lt hC.hlam0)
      linarith [show lam * ((1 / (r : ℝ)) * E) = (lam / (r : ℝ)) * E by ring]
    have hρ_coeff : 0 ≤ h - 2 * lam * v := by
      have hv_eq : v = h / (r : ℝ) := rfl
      rw [hv_eq]
      have h1 : 2 * lam * (h / (r : ℝ)) = (2 * lam / (r : ℝ)) * h := by ring
      have h2 : 2 * lam / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr hC.h2lam
      nlinarith
    have hρ_step : (h - 2 * lam * v) * ρ ≤ (h - 2 * lam * v) * d :=
      mul_le_mul_of_nonneg_left hρ_le_d hρ_coeff
    have hJ_sum : ∑ j : Fin n, WG.μ j * J_fn j =
        ((r : ℝ) / 2) * G0 - lam * (∑ j : Fin n, WG.μ j * (coupledP WG r β d m y j - S * (1 - m j))) +
        lam * (∑ j : Fin n, WG.μ j * (m j * u_fn j)) := by
      dsimp only [J_fn, G0]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hvy_step : lam * (v * (1 - ∑ j : Fin n, WG.μ j * y j)) ≤
        lam * (v * (1 - 2 * ρ)) + (lam / (r : ℝ)) * E := by
      have h1 : 1 - ∑ j : Fin n, WG.μ j * y j ≤ 1 - 2 * ρ + E / H := by linarith [hint_y]
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (le_of_lt hv_pos)) (le_of_lt hC.hlam0)
      linarith [hE_coeff]
    have hlam0 := congr_arg (fun x => lam * x) hvtx_id
    have hexp1 : ((r : ℝ) / 2) * (N * (d - a) ^ 2 / S + G0) = ((r : ℝ) / 2) * N * (d - a) ^ 2 / S + ((r : ℝ) / 2) * G0 := by ring
    have hexp2 : lam * (Z * (S - d) + ∑ j : Fin n, WG.μ j * (coupledP WG r β d m y j - S * (1 - m j))) =
        lam * (Z * (S - d)) + lam * (∑ j : Fin n, WG.μ j * (coupledP WG r β d m y j - S * (1 - m j))) := by ring
    have hexp3 : lam * ((∑ j : Fin n, WG.μ j * (m j * u_fn j)) + v * (1 - ∑ j : Fin n, WG.μ j * y j)) =
        lam * (∑ j : Fin n, WG.μ j * (m j * u_fn j)) + lam * (v * (1 - ∑ j : Fin n, WG.μ j * y j)) := by ring
    have hexp4 : h * (q * D - 2 * d) = h * (q * D - d - ρ) + h * (ρ - d) := by ring
    have hexp5 : lam * (v * (1 - 2 * ρ)) - lam * (v * (1 - 2 * d)) = 2 * lam * v * (d - ρ) := by ring
    have hexp6 : (1 - lam / (r : ℝ)) * E = E - (lam / (r : ℝ)) * E := by ring
    have hexp7 : (h - 2 * lam * v) * ρ - (h - 2 * lam * v) * d = h * (ρ - d) + 2 * lam * v * (d - ρ) := by ring
    have hexp8 : lam * (v * (1 - 2 * d) - Z * (S - d)) = lam * (v * (1 - 2 * d)) - lam * (Z * (S - d)) := by ring
    linarith [hineq7, hineq8, hH_drop, hρ_step, hJ_sum, hvy_step, hlam0,
      hexp1, hexp2, hexp3, hexp4, hexp5, hexp6, hexp7, hexp8]
  -- Pointwise bound (11) on J_fn j via `coupled_J_pointwise`
  have hJ_bound : ∀ j : Fin n,
      J_fn j ≤ lam * u_fn j +
        (γ * (u_fn j + v + Δ_fn j) ^ 2 - lam * u_fn j * (u_fn j + v + Δ_fn j)) /
        (D + 2 * u_fn j + 2 * Δ_fn j) := fun j => by
    have hu_nn : 0 ≤ u_fn j := by dsimp only [u_fn]; linarith [hdef j]
    have hΔ_nn : 0 ≤ Δ_fn j := Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos l)) (by linarith [WG.hW_le_one j l])) (by linarith [(hm l).2])
    have hPeq := hP_decomp j
    have hres := coupled_J_pointwise hC.hr hS_pos hv_pos hC.hlam0 hC.hγ_ge (hm_pos j) (hm j).2
      (hy j).1 (hy j).2 hu_nn hΔ_nn rfl (by rw [← hPeq, hP_eq j])
    simpa only [J_fn, hPeq] using hres
  -- §7.5: Substitute (9), maximize over T ∈ [0, a*d] and a ∈ [0, d] via `coupled_Ta_max`
  have hfirst_line : (r : ℝ) * T - K * T ^ 2 / ((N - a) * D + T) - (1 - lam / (r : ℝ)) * E +
      ((r : ℝ) / 2) * N * (d - a) ^ 2 / S ≤
      (r : ℝ) * d ^ 2 - K * d ^ 4 / ((N - d) * D + d ^ 2) - cE * d ^ 4 / (N * (N - d)) :=
    coupled_Ta_max hC hN_ge hN_le rfl rfl hv_pos hS_ge
      (ha_bd i0).1 (ha_bd i0).2 hT_nn hT_le_ad hineq9
  -- Apply `coupled_slice_contradiction` at Z ∈ [0, z] to reach a strict contradiction!
  have hN_sub : 1 - Z = N := hN_eq.symm
  have hD_sub : 1 - Z - 2 * d = D := by dsimp only [D]; rw [hN_sub]
  have hh_sub : β * (1 - Z - d) - d = h := by dsimp only [h, coupledHBudget]; rw [hN_sub]
  have hv_sub : (β * (1 - Z - d) - d) / (r : ℝ) = v := by dsimp only [v, coupledV]; rw [hh_sub]
  have hS_sub : (1 - Z - 2 * d) - 2 * ((β * (1 - Z - d) - d) / (r : ℝ)) = S := by
    dsimp only [S, coupledS]; rw [hD_sub, hv_sub]
  have hΔ_bd : ∀ j : Fin n, 0 ≤ Δ_fn j ∧ Δ_fn j ≤ L * (d - u_fn j) := fun j => by
    constructor
    · exact Finset.sum_nonneg fun l _ =>
        mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos l)) (by linarith [WG.hW_le_one j l])) (by linarith [(hm l).2])
    · have h1 : d - u_fn j = ∑ l : Fin n, WG.μ l * (1 - WG.W j l) := by dsimp only [u_fn]; ring
      rw [h1, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      have hml : 1 - m l ≤ L := by linarith [(hm l).1]
      have hnn : 0 ≤ WG.μ l * (1 - WG.W j l) := mul_nonneg (le_of_lt (WG.hμ_pos l)) (by linarith [WG.hW_le_one j l])
      have hmul := mul_le_mul_of_nonneg_left hml hnn
      linarith [show L * (WG.μ l * (1 - WG.W j l)) = WG.μ l * (1 - WG.W j l) * L by ring]
  have hΔ_int_le : ∑ j : Fin n, WG.μ j * Δ_fn j ≤ d * Z := by
    have hid : ∑ j : Fin n, WG.μ j * Δ_fn j = ∑ l : Fin n, WG.μ l * (1 - m l) * (∑ j : Fin n, WG.μ j * (1 - WG.W l j)) := by
      dsimp only [Δ_fn]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by rw [WG.hW_symm j l]; ring
    rw [hid]
    calc ∑ l : Fin n, WG.μ l * (1 - m l) * (∑ j : Fin n, WG.μ j * (1 - WG.W l j))
        ≤ ∑ l : Fin n, WG.μ l * (1 - m l) * d := Finset.sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (hdef l) (mul_nonneg (le_of_lt (WG.hμ_pos l)) (by linarith [(hm l).2]))
      _ = d * Z := by rw [← Finset.sum_mul, ← hZ_eq]; ring
  exact coupled_slice_contradiction hC WG hdef hrec (fun _ => rfl) hZ0 hZz hN_sub hD_sub hh_sub hv_sub hS_sub
    hΔ_bd hΔ_int_le hJ_bound hineq10 hfirst_line

set_option maxHeartbeats 1200000 in
/-- **Upgraded Coupled Inductive Step Transfer**: if `CoupledCert r β d z L lam kap` holds and
`P_prop (r - 1) β` holds, then `P_prop r d` holds on all finite weighted graphs. -/
theorem coupled_step_transfer {r : ℕ} {β d z L lam kap : ℝ}
    (hC : CoupledCert r β d z L lam kap) (hPrev : P_prop (r - 1) β) : P_prop r d := by
  classical
  intro n WG₀ hdef₀
  by_cases hn : n = 0
  · subst hn
    exact ⟨fun _ => 0, fun _ => le_refl 0, fun _ h => absurd rfl h, fun u => Fin.elim0 u⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  -- Step 1: Peel excess cliques to obtain reciprocal slack bound and excess sum bound
  rcases exists_peeled_remainder_reciprocal (r := r) (by have := hC.hr; omega) hC.hd WG₀ hdef₀ with
    ⟨WG, _, hdef, hlift, hrec, hexc⟩
  apply hlift
  -- Step 2: Obtain exact fixed point (m, y, f) ∈ InCoupledBox WG z L
  rcases exists_exact_fixed_point_coupled hn_pos hC WG hdef hexc with
    ⟨m, y, f, hbox, hfixM, hfixY, hfixF⟩
  -- Step 3: Prove H_i ≤ h(m) for every vertex i (clipping inactive!)
  have hH_le : ∀ i : Fin n, jointH WG m f i ≤ coupledHBudget WG β d m :=
    coupled_row_bound hn_pos hC WG hdef hrec hbox hfixM hfixY hfixF
  have hb := coupled_basic_bounds hC WG hdef hbox
  rcases hb with ⟨⟨hN_ge, _⟩, ha_bd, ⟨hh0, hh_ge⟩, ⟨_, hv_pos⟩, ⟨hS0_pos, hS_ge⟩, hP_bd, hC_ge⟩
  rcases hbox with ⟨hm, _, hy, hf, hfsymm, hfdiag⟩
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hC.hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (r : ℝ) - 2 := by linarith
  have h1mL : 0 < 1 - L := by linarith [hC.hL1]
  have hm_pos : ∀ i, 0 < m i := fun i => lt_of_lt_of_le h1mL (hm i).1
  have hnu_pos : ∀ i, 0 < jointNu WG m i := fun i => mul_pos (WG.hμ_pos i) (hm_pos i)
  have hnu_nn : ∀ i, 0 ≤ jointNu WG m i := fun i => le_of_lt (hnu_pos i)
  set h : ℝ := coupledHBudget WG β d m
  set S : ℝ := coupledS WG r β d m
  have hh_pos : 0 < h := lt_of_lt_of_le hh0 hh_ge
  have hS_pos : 0 < S := lt_of_lt_of_le hS0_pos hS_ge
  -- Since H_i ≤ h, y_i = H_i / h, so P_i = d - a_i' + (h - H_i) / r EXACTLY!
  have hy_exact : ∀ i : Fin n, y i = jointH WG m f i / h := fun i => by
    rw [← hfixY i]; dsimp only [coupledYPlus]
    exact min_eq_right ((div_le_one hh_pos).mpr (hH_le i))
  have hP_exact : ∀ i : Fin n, coupledP WG r β d m y i = d - jointA WG m i + (h - jointH WG m f i) / (r : ℝ) := fun i => by
    dsimp only [coupledP, coupledV]; rw [hy_exact i]
    have hh_eq : coupledHBudget WG β d m = h := rfl
    rw [hh_eq]
    have hhne : h ≠ 0 := ne_of_gt hh_pos
    have hrne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
    field_simp
  -- Exact cancellation identity on every pair i ≠ j:
  -- m_i * m_j * [C_ij*(1 - f_ij) + (2*C_ij - H_i - H_j + R_ij + R_ji)/(r - 2)] = r * S / (r - 2)
  have hcancel : ∀ i j : Fin n, i ≠ j →
      m i * m j * (jointC WG m i j * (1 - f i j) +
        (2 * jointC WG m i j - jointH WG m f i - jointH WG m f j +
          jointR WG m f i j + jointR WG m f j i) / ((r : ℝ) - 2)) =
      (r : ℝ) * S / ((r : ℝ) - 2) := by
    intro i j hij
    have ht_eq : ∀ u, coupledT WG r β d m y u = 1 / m u := fun u => by
      have h1 := hfixM u; dsimp only [coupledMPlus] at h1
      have hmne : m u ≠ 0 := ne_of_gt (hm_pos u)
      have htne : coupledT WG r β d m y u ≠ 0 := by
        intro h0; rw [h0, div_zero] at h1; exact hmne h1.symm
      rw [eq_div_iff hmne]; linarith [(div_eq_iff htne).mp h1]
    have hsq_eq : ∀ u, S * (1 / m u) ^ 2 = jointN WG m - 2 * jointA WG m u - 2 * jointH WG m f u / (r : ℝ) := fun u => by
      have h1 : coupledT WG r β d m y u ^ 2 = 1 + 2 * coupledP WG r β d m y u / S :=
        Real.sq_sqrt (by linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hP_bd u).1) (le_of_lt hS_pos)])
      rw [ht_eq u, hP_exact u] at h1
      have hSne : S ≠ 0 := ne_of_gt hS_pos
      have h2 : S * (1 / m u) ^ 2 = S + 2 * (d - jointA WG m u + (h - jointH WG m f u) / (r : ℝ)) := by
        field_simp [hSne] at h1 ⊢; linarith
      rw [h2]; dsimp only [S, coupledS, coupledV]; ring
    have hC_pos : 0 < jointC WG m i j := by
      have hB_nn : 0 ≤ jointB WG m i j := Finset.sum_nonneg fun l _ =>
        mul_nonneg (mul_nonneg (hnu_nn l) (by linarith [WG.hW_le_one i l])) (by linarith [WG.hW_le_one j l])
      linarith [(hC_ge i j).1, (hC_ge i j).2, hB_nn]
    have hf_id : ((r : ℝ) - 2) * jointC WG m i j * f i j =
        (r : ℝ) * jointB WG m i j + ((r : ℝ) / 2) * S * (1 / m i - 1 / m j) ^ 2 +
        jointR WG m f i j + jointR WG m f j i := by
      have h1 := hfixF i j; dsimp only [coupledFPlus] at h1
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc hij), ht_eq i, ht_eq j] at h1
      rw [← h1, mul_div_cancel₀ _ (ne_of_gt (mul_pos hq_pos hC_pos))]
    have hqne : (r : ℝ) - 2 ≠ 0 := ne_of_gt hq_pos
    have hbr : jointC WG m i j * (1 - f i j) +
        (2 * jointC WG m i j - jointH WG m f i - jointH WG m f j +
          jointR WG m f i j + jointR WG m f j i) / ((r : ℝ) - 2) =
        ((r : ℝ) * jointC WG m i j - ((r : ℝ) - 2) * jointC WG m i j * f i j -
          jointH WG m f i - jointH WG m f j + jointR WG m f i j + jointR WG m f j i) / ((r : ℝ) - 2) := by
      field_simp [hqne]; ring
    rw [hbr, hf_id, jointC_identity WG m i j]
    have hinner : (r : ℝ) * (jointN WG m - jointA WG m i - jointA WG m j + jointB WG m i j) -
        ((r : ℝ) * jointB WG m i j + ((r : ℝ) / 2) * S * (1 / m i - 1 / m j) ^ 2 +
          jointR WG m f i j + jointR WG m f j i) -
        jointH WG m f i - jointH WG m f j + jointR WG m f i j + jointR WG m f j i =
        ((r : ℝ) / 2) * (S * (1 / m i) ^ 2 + S * (1 / m j) ^ 2 - S * (1 / m i - 1 / m j) ^ 2) := by
      rw [hsq_eq i, hsq_eq j]
      have hrne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
      field_simp [hrne]; ring
    rw [hinner]
    have hmi : m i ≠ 0 := ne_of_gt (hm_pos i)
    have hmj : m j ≠ 0 := ne_of_gt (hm_pos j)
    field_simp [hmi, hmj, hqne]; ring
  -- Step 4: Decompose each root link L_w via hPrev : P_prop (r - 1) β, lift, sum, and divide by r*S/(r-2)!
  have hlink_decomp : ∀ w : Fin n, ∃ lw : Finset (Fin n) → ℝ,
      (∀ Q, 0 ≤ lw Q) ∧
      (∀ Q, lw Q ≠ 0 → IsSupportClique WG.W r Q) ∧
      (∀ i j : Fin n, i ≠ j →
        ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Fin n) => i ∈ Q ∧ j ∈ Q), lw Q =
          (if i ≠ w ∧ j ≠ w then
              jointNu WG m w * jointNu WG m i * jointNu WG m j * WG.W w i * WG.W w j * WG.W i j * (1 - f i j)
           else 0) +
          (if i = w then
              (1 / ((r : ℝ) - 2)) * jointNu WG m i * jointNu WG m j * WG.W i j *
                (∑ l : Fin n, jointNu WG m l * WG.W i l * WG.W j l * (1 - f j l))
           else 0) +
          (if j = w then
              (1 / ((r : ℝ) - 2)) * jointNu WG m j * jointNu WG m i * WG.W j i *
                (∑ l : Fin n, jointNu WG m l * WG.W j l * WG.W i l * (1 - f i l))
           else 0)) := by
    intro w
    let Lw := {i : Fin n // 0 < jointNu WG m i * WG.W w i}
    let Nw : ℝ := ∑ i : Fin n, jointNu WG m i * WG.W w i
    have hNw_eq : Nw = jointN WG m - jointA WG m w := by
      dsimp only [Nw, jointN, jointA]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hNw_ge : 1 - z - d ≤ Nw := by rw [hNw_eq]; linarith [(ha_bd w).2]
    have hNw_pos : 0 < Nw := by linarith [hNw_ge, (hC_ge w w).2, hC.hd]
    have hsum_Lw : ∀ g : Fin n → ℝ,
        ∑ i : Lw, g i.1 = ∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < jointNu WG m i * WG.W w i), g i :=
      fun g => (Finset.sum_subtype _ (fun _ => by simp) g).symm
    have hNw_sub : ∑ i : Lw, jointNu WG m i.1 * WG.W w i.1 = Nw := by
      rw [hsum_Lw (fun i => jointNu WG m i * WG.W w i)]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (mul_nonneg (hnu_nn i) (WG.hW_nonneg w i))
    let WGw : WeightedGraph Lw := {
      μ := fun i => jointNu WG m i.1 * WG.W w i.1 / Nw
      W := fun i j => WG.W i.1 j.1 * (1 - f i.1 j.1)
      hμ_pos := fun i => div_pos i.2 hNw_pos
      hμ_sum := by rw [← Finset.sum_div, hNw_sub, div_self (ne_of_gt hNw_pos)]
      hW_symm := fun i j => by rw [WG.hW_symm i.1 j.1, hfsymm i.1 j.1]
      hW_diag := fun i => by simp [WG.hW_diag]
      hW_nonneg := fun i j => mul_nonneg (WG.hW_nonneg i.1 j.1) (by linarith [(hf i.1 j.1).2])
      hW_le_one := fun i j => by
        have h1 : 1 - f i.1 j.1 ≤ 1 := by linarith [(hf i.1 j.1).1]
        nlinarith [WG.hW_nonneg i.1 j.1, WG.hW_le_one i.1 j.1, (hf i.1 j.1).2]
    }
    have hdef_w : HasDeficitAtMost WGw β := by
      intro i
      have hnum : ∑ j : Lw, jointNu WG m j.1 * WG.W w j.1 * (1 - WG.W i.1 j.1 * (1 - f i.1 j.1)) ≤
          jointA WG m i.1 + jointH WG m f i.1 := by
        rw [hsum_Lw (fun j => jointNu WG m j * WG.W w j * (1 - WG.W i.1 j * (1 - f i.1 j)))]
        calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => 0 < jointNu WG m j * WG.W w j),
              jointNu WG m j * WG.W w j * (1 - WG.W i.1 j * (1 - f i.1 j))
            ≤ ∑ j : Fin n, jointNu WG m j * WG.W w j * (1 - WG.W i.1 j * (1 - f i.1 j)) :=
              Finset.sum_le_univ_sum_of_nonneg fun j =>
                mul_nonneg (mul_nonneg (hnu_nn j) (WG.hW_nonneg w j))
                  (by nlinarith [WG.hW_nonneg i.1 j, WG.hW_le_one i.1 j, (hf i.1 j).1, (hf i.1 j).2])
          _ ≤ ∑ j : Fin n, (jointNu WG m j * (1 - WG.W i.1 j) + jointNu WG m j * WG.W i.1 j * f i.1 j) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hid : 1 - WG.W i.1 j * (1 - f i.1 j) = (1 - WG.W i.1 j) + WG.W i.1 j * f i.1 j := by ring
              rw [hid]
              have hnn : 0 ≤ (1 - WG.W i.1 j) + WG.W i.1 j * f i.1 j :=
                add_nonneg (by linarith [WG.hW_le_one i.1 j]) (mul_nonneg (WG.hW_nonneg i.1 j) (hf i.1 j).1)
              have hw1 := mul_le_of_le_one_right (hnu_nn j) (WG.hW_le_one w j)
              nlinarith
          _ = jointA WG m i.1 + jointH WG m f i.1 := by rw [Finset.sum_add_distrib]; rfl
      have htot : ∑ j : Lw, WGw.μ j * (1 - WGw.W i j) =
          (∑ j : Lw, jointNu WG m j.1 * WG.W w j.1 * (1 - WG.W i.1 j.1 * (1 - f i.1 j.1))) / Nw := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by dsimp only [WGw]; ring
      rw [htot, div_le_iff₀ hNw_pos]
      have hdh : d + h = β * (jointN WG m - d) := by dsimp only [h, coupledHBudget]; ring
      have hNw_ge_Nd : jointN WG m - d ≤ Nw := by rw [hNw_eq]; linarith [(ha_bd w).2]
      calc ∑ j : Lw, jointNu WG m j.1 * WG.W w j.1 * (1 - WG.W i.1 j.1 * (1 - f i.1 j.1))
          ≤ jointA WG m i.1 + jointH WG m f i.1 := hnum
        _ ≤ d + h := add_le_add (ha_bd i.1).2 (hH_le i.1)
        _ = β * (jointN WG m - d) := hdh
        _ ≤ β * Nw := mul_le_mul_of_nonneg_left hNw_ge_Nd (le_of_lt hC.hβ0)
    rcases hasWeightedDecomp_of_P_prop hPrev hdef_w with ⟨ww, hww_nn, hww_supp, hww_cov⟩
    let lift : Finset Lw → Finset (Fin n) := fun Q' => insert w (Q'.image Subtype.val)
    have hlift_inj : Function.Injective lift := by
      intro Q₁ Q₂ hQeq
      ext x
      have hxw : x.1 ≠ w := fun h => by
        have hx2 := x.2; rw [h, WG.hW_diag, mul_zero] at hx2; exact lt_irrefl 0 hx2
      have hmem : ∀ Q' : Finset Lw, x.1 ∈ lift Q' ↔ x ∈ Q' := fun Q' => by
        simp only [lift, Finset.mem_insert, hxw, false_or, Finset.mem_image]
        exact ⟨fun ⟨y, hy, hyx⟩ => by rwa [← Subtype.ext hyx], fun hx => ⟨x, hx, rfl⟩⟩
      rw [← hmem Q₁, hQeq, hmem Q₂]
    let lw : Finset (Fin n) → ℝ := fun Q =>
      jointNu WG m w * Nw ^ 2 * ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset Lw => lift Q' = Q), ww Q'
    refine ⟨lw, ?_, ?_, ?_⟩
    · intro Q; exact mul_nonneg (mul_nonneg (hnu_nn w) (sq_nonneg Nw))
        (Finset.sum_nonneg fun Q' _ => hww_nn Q')
    · intro Q hQne
      have hne_f : (Finset.univ.filter (fun Q' : Finset Lw => lift Q' = Q)).Nonempty := by
        by_contra hempty
        dsimp only [lw] at hQne
        rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty, mul_zero] at hQne
        exact hQne rfl
      rcases hne_f with ⟨Q', hQ'mem⟩
      have hQeq : lift Q' = Q := (Finset.mem_filter.mp hQ'mem).2
      have hww0 : ww Q' ≠ 0 := by
        intro h0; apply hQne; dsimp only [lw]
        have hsub : Finset.univ.filter (fun Q'' : Finset Lw => lift Q'' = Q) = {Q'} := by
          ext Q''; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => hlift_inj (h.trans hQeq.symm), fun h => h ▸ hQeq⟩
        rw [hsub, Finset.sum_singleton, h0, mul_zero]
      have hcl' := hww_supp Q' hww0
      rw [← hQeq]
      have hw_not : w ∉ Q'.image Subtype.val := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨y, _, hyw⟩
        have hy2 := y.2; rw [hyw, WG.hW_diag, mul_zero] at hy2; exact lt_irrefl 0 hy2
      refine ⟨by rw [Finset.card_insert_of_notMem hw_not, Finset.card_image_of_injective _ Subtype.val_injective,
          hcl'.1]; have := hC.hr; omega, fun x hx y hy hxy => ?_⟩
      rcases Finset.mem_insert.mp hx with hxw | hximg <;>
        rcases Finset.mem_insert.mp hy with hyw | hyimg
      · exact absurd (hxw.trans hyw.symm) hxy
      · rw [hxw]
        rcases Finset.mem_image.mp hyimg with ⟨b, _, rfl⟩
        have hb2 := b.2
        by_contra hle; push Not at hle
        have h0 : WG.W w b.1 = 0 := le_antisymm hle (WG.hW_nonneg w b.1)
        rw [h0, mul_zero] at hb2; exact lt_irrefl 0 hb2
      · rw [hyw]
        rcases Finset.mem_image.mp hximg with ⟨a, _, rfl⟩
        have ha2 := a.2; rw [WG.hW_symm]
        by_contra hle; push Not at hle
        have h0 : WG.W w a.1 = 0 := le_antisymm hle (WG.hW_nonneg w a.1)
        rw [h0, mul_zero] at ha2; exact lt_irrefl 0 ha2
      · rcases Finset.mem_image.mp hximg with ⟨a, haQ', rfl⟩
        rcases Finset.mem_image.mp hyimg with ⟨b, hbQ', rfl⟩
        have hab : a ≠ b := fun h => hxy (congr_arg Subtype.val h)
        have hpos := hcl'.2 a haQ' b hbQ' hab
        dsimp only [WGw] at hpos
        by_contra hle; push Not at hle
        have h0 : WG.W a.1 b.1 = 0 := le_antisymm hle (WG.hW_nonneg a.1 b.1)
        rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
    · -- Coverage on every pair i ≠ j
      intro i j hij
      have hreidx : ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Fin n) => i ∈ Q ∧ j ∈ Q), lw Q =
          jointNu WG m w * Nw ^ 2 *
            ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset Lw => i ∈ lift Q' ∧ j ∈ lift Q'), ww Q' := by
        dsimp only [lw]; rw [← Finset.mul_sum]; congr 1
        simp_rw [Finset.sum_filter]
        have hpush : ∀ Q : Finset (Fin n),
            (if i ∈ Q ∧ j ∈ Q then ∑ Q' : Finset Lw, if lift Q' = Q then ww Q' else 0 else 0) =
            ∑ Q' : Finset Lw, if i ∈ Q ∧ j ∈ Q then if lift Q' = Q then ww Q' else 0 else 0 := fun Q => by
          split_ifs <;> simp
        simp_rw [hpush]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Q' _ => ?_
        have h1 : ∑ Q : Finset (Fin n), (if i ∈ Q ∧ j ∈ Q then if lift Q' = Q then ww Q' else 0 else 0) =
            if i ∈ lift Q' ∧ j ∈ lift Q' then ww Q' else 0 := by
          rw [Finset.sum_eq_single (lift Q')]
          · simp
          · intro Q _ hQ; simp [Ne.symm hQ]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact h1
      rw [hreidx]
      -- Helper for endpoint roots i = w or j = w
      have hend : ∀ u : Fin n, u ≠ w →
          jointNu WG m w * Nw ^ 2 *
            (∑ Q' ∈ Finset.univ.filter (fun Q' : Finset Lw => w ∈ lift Q' ∧ u ∈ lift Q'), ww Q') =
          (1 / ((r : ℝ) - 2)) * jointNu WG m w * jointNu WG m u * WG.W w u *
            (∑ l : Fin n, jointNu WG m l * WG.W w l * WG.W u l * (1 - f u l)) := by
        intro u huw
        by_cases huL : 0 < jointNu WG m u * WG.W w u
        · let u' : Lw := ⟨u, huL⟩
          have hfilt_eq : Finset.univ.filter (fun Q' : Finset Lw => w ∈ lift Q' ∧ u ∈ lift Q') =
              Finset.univ.filter (fun Q' : Finset Lw => u' ∈ Q') := by
            ext Q'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, lift, Finset.mem_insert,
              true_or, huw, false_or, Finset.mem_image]
            exact ⟨fun ⟨x, hx, hxu⟩ => by
              have hxe : x = u' := Subtype.ext hxu
              rwa [← hxe], fun huQ' => ⟨u', huQ', rfl⟩⟩
          rw [hfilt_eq]
          have hdeg : ((r : ℝ) - 2) * ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset Lw => u' ∈ Q'), ww Q' =
              ∑ l' : Lw, WGw.μ u' * WGw.μ l' * WGw.W u' l' := by
            have hinner : ∀ l' : Lw, WGw.μ u' * WGw.μ l' * WGw.W u' l' =
                ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset Lw => u' ∈ Q' ∧ l' ∈ Q'),
                  if l' ≠ u' then ww Q' else 0 := fun l' => by
              by_cases hlu : l' = u'
              · subst hlu; simp [WGw.hW_diag]
              · simp only [hlu, ne_eq, not_false_eq_true, ↓reduceIte]
                exact (hww_cov u' l' (Ne.symm hlu)).symm
            simp_rw [hinner, Finset.sum_filter]; rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun Q' _ => ?_
            by_cases hww0' : ww Q' = 0
            · simp [hww0']
            · by_cases huQ' : u' ∈ Q'
              · simp only [huQ', true_and, ↓reduceIte]
                have hsum_l : ∑ l' : Lw, (if l' ∈ Q' then if l' ≠ u' then ww Q' else 0 else 0) =
                    ((Q'.erase u').card : ℝ) * ww Q' := by
                  have : ∀ l' : Lw, (if l' ∈ Q' then if l' ≠ u' then ww Q' else 0 else 0) =
                      if l' ∈ Q'.erase u' then ww Q' else 0 := fun l' => by
                    by_cases h1 : l' ∈ Q' <;> by_cases h2 : l' = u' <;> simp [h1, h2]
                  simp_rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                    Finset.sum_const, nsmul_eq_mul]
                rw [hsum_l, Finset.card_erase_of_mem huQ', (hww_supp Q' hww0').1]
                have hcast : ((r - 1 - 1 : ℕ) : ℝ) = (r : ℝ) - 2 := by
                  have : r - 1 - 1 = r - 2 := by have := hC.hr; omega
                  rw [this, Nat.cast_sub (by have := hC.hr; omega)]; norm_num
                rw [hcast]
              · simp [huQ']
          have hfull : Nw ^ 2 * ∑ l' : Lw, WGw.μ u' * WGw.μ l' * WGw.W u' l' =
              jointNu WG m u * WG.W w u * ∑ l : Fin n, jointNu WG m l * WG.W w l * WG.W u l * (1 - f u l) := by
            have hNw_ne : Nw ≠ 0 := ne_of_gt hNw_pos
            have h1 : Nw ^ 2 * ∑ l' : Lw, WGw.μ u' * WGw.μ l' * WGw.W u' l' =
                jointNu WG m u * WG.W w u * ∑ l' : Lw, jointNu WG m l'.1 * WG.W w l'.1 * WG.W u l'.1 * (1 - f u l'.1) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l' _ => by dsimp only [WGw, u']; field_simp [hNw_ne]
            rw [h1]; congr 1
            rw [hsum_Lw (fun l => jointNu WG m l * WG.W w l * WG.W u l * (1 - f u l))]
            refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hl
            have h0 : jointNu WG m l * WG.W w l = 0 := le_antisymm hl (mul_nonneg (hnu_nn l) (WG.hW_nonneg w l))
            rw [h0, zero_mul, zero_mul]
          have hqne : (r : ℝ) - 2 ≠ 0 := ne_of_gt hq_pos
          have hQsum : ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset Lw => u' ∈ Q'), ww Q' =
              (1 / ((r : ℝ) - 2)) * ∑ l' : Lw, WGw.μ u' * WGw.μ l' * WGw.W u' l' := by
            rw [← hdeg]; field_simp [hqne]
          rw [hQsum]
          calc jointNu WG m w * Nw ^ 2 * ((1 / ((r : ℝ) - 2)) * ∑ l' : Lw, WGw.μ u' * WGw.μ l' * WGw.W u' l')
              = jointNu WG m w * ((1 / ((r : ℝ) - 2)) * (Nw ^ 2 * ∑ l' : Lw, WGw.μ u' * WGw.μ l' * WGw.W u' l')) := by ring
            _ = (1 / ((r : ℝ) - 2)) * jointNu WG m w * jointNu WG m u * WG.W w u *
                ∑ l : Fin n, jointNu WG m l * WG.W w l * WG.W u l * (1 - f u l) := by rw [hfull]; ring
        · have h0 : jointNu WG m u * WG.W w u = 0 :=
            le_antisymm (not_lt.mp huL) (mul_nonneg (hnu_nn u) (WG.hW_nonneg w u))
          have hempty : Finset.univ.filter (fun Q' : Finset Lw => w ∈ lift Q' ∧ u ∈ lift Q') = ∅ := by
            ext Q'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rintro ⟨_, humem⟩; dsimp only [lift] at humem
            rcases Finset.mem_insert.mp humem with h | himg
            · exact huw h
            · rcases Finset.mem_image.mp himg with ⟨y, _, hyu⟩
              have hy2 := y.2; rw [hyu] at hy2; exact huL hy2
          rw [hempty, Finset.sum_empty, mul_zero]
          have : (1 / ((r : ℝ) - 2)) * jointNu WG m w * jointNu WG m u * WG.W w u =
              (1 / ((r : ℝ) - 2)) * jointNu WG m w * (jointNu WG m u * WG.W w u) := by ring
          rw [this, h0, mul_zero, zero_mul]
      by_cases hiw : i = w
      · subst hiw
        have h1 : ¬ (i ≠ i ∧ j ≠ i) := fun h => h.1 rfl
        rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
            ite_eq_left_iff.mpr (fun h => absurd rfl h),
            ite_eq_right_iff.mpr (fun h => absurd h.symm hij), zero_add, add_zero]
        exact hend j (Ne.symm hij)
      · by_cases hjw : j = w
        · subst hjw
          have h1 : ¬ (i ≠ j ∧ j ≠ j) := fun h => h.2 rfl
          rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
              ite_eq_right_iff.mpr (fun h => absurd h hiw),
              ite_eq_left_iff.mpr (fun h => absurd rfl h), zero_add, zero_add]
          have hcomm : Finset.univ.filter (fun Q' : Finset Lw => i ∈ lift Q' ∧ j ∈ lift Q') =
              Finset.univ.filter (fun Q' : Finset Lw => j ∈ lift Q' ∧ i ∈ lift Q') := by
            ext Q'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
          rw [hcomm]; exact hend i hiw
        · -- Neither i nor j equals w
          have hcond : i ≠ w ∧ j ≠ w := ⟨hiw, hjw⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hcond h),
              ite_eq_right_iff.mpr (fun h => absurd h hiw),
              ite_eq_right_iff.mpr (fun h => absurd h hjw), add_zero, add_zero]
          by_cases hboth : 0 < jointNu WG m i * WG.W w i ∧ 0 < jointNu WG m j * WG.W w j
          · let i' : Lw := ⟨i, hboth.1⟩; let j' : Lw := ⟨j, hboth.2⟩
            have hij' : i' ≠ j' := fun h => hij (congr_arg Subtype.val h)
            have hfilt : Finset.univ.filter (fun Q' : Finset Lw => i ∈ lift Q' ∧ j ∈ lift Q') =
                Finset.univ.filter (fun Q' : Finset Lw => i' ∈ Q' ∧ j' ∈ Q') := by
              ext Q'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, lift, Finset.mem_insert,
                hiw, hjw, false_or, Finset.mem_image]
              exact ⟨fun ⟨⟨x, hx, hxi⟩, ⟨y, hy, hyj⟩⟩ =>
                ⟨by have hxe : x = i' := Subtype.ext hxi; rwa [← hxe],
                 by have hye : y = j' := Subtype.ext hyj; rwa [← hye]⟩,
                     fun ⟨hiQ', hjQ'⟩ => ⟨⟨i', hiQ', rfl⟩, ⟨j', hjQ', rfl⟩⟩⟩
            rw [hfilt, hww_cov i' j' hij']
            dsimp only [WGw, i', j']
            have hNw_ne : Nw ≠ 0 := ne_of_gt hNw_pos
            field_simp [hNw_ne]
          · have hempty : Finset.univ.filter (fun Q' : Finset Lw => i ∈ lift Q' ∧ j ∈ lift Q') = ∅ := by
              ext Q'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              rintro ⟨him, hjm⟩; dsimp only [lift] at him hjm
              rcases Finset.mem_insert.mp him with h | himg
              · exact hiw h
              · rcases Finset.mem_insert.mp hjm with h | hjmg
                · exact hjw h
                · rcases Finset.mem_image.mp himg with ⟨a, _, hai⟩
                  rcases Finset.mem_image.mp hjmg with ⟨b, _, hbj⟩
                  exact hboth ⟨by rw [← hai]; exact a.2, by rw [← hbj]; exact b.2⟩
            rw [hempty, Finset.sum_empty, mul_zero]
            have hzero : (jointNu WG m i * WG.W w i) * (jointNu WG m j * WG.W w j) = 0 := by
              rcases not_and_or.mp hboth with h1 | h2
              · have := le_antisymm (not_lt.mp h1) (mul_nonneg (hnu_nn i) (WG.hW_nonneg w i)); rw [this, zero_mul]
              · have := le_antisymm (not_lt.mp h2) (mul_nonneg (hnu_nn j) (WG.hW_nonneg w j)); rw [this, mul_zero]
            have hrearr : jointNu WG m w * jointNu WG m i * jointNu WG m j * WG.W w i * WG.W w j * WG.W i j * (1 - f i j) =
                jointNu WG m w * ((jointNu WG m i * WG.W w i) * (jointNu WG m j * WG.W w j)) * WG.W i j * (1 - f i j) := by ring
            rw [hrearr, hzero, mul_zero, zero_mul, zero_mul]
  choose lw hlw_nn hlw_supp hlw_cov using hlink_decomp
  -- Sum over all roots w and divide by Λ = r * S / (r - 2) > 0!
  let Λ : ℝ := (r : ℝ) * S / ((r : ℝ) - 2)
  have hΛ_pos : 0 < Λ := div_pos (mul_pos hr_pos hS_pos) hq_pos
  refine ⟨fun Q => (∑ w : Fin n, lw w Q) / Λ, ?_, ?_, ?_⟩
  · intro Q; exact div_nonneg (Finset.sum_nonneg fun w _ => hlw_nn w Q) (le_of_lt hΛ_pos)
  · intro Q hQne
    dsimp only at hQne
    have hsum_ne : ∑ w : Fin n, lw w Q ≠ 0 := fun h0 => hQne (by rw [h0, zero_div])
    have hex : ∃ w : Fin n, lw w Q ≠ 0 := by
      by_contra h; push Not at h; exact hsum_ne (Finset.sum_eq_zero fun w _ => h w)
    rcases hex with ⟨w, hw⟩
    exact hlw_supp w Q hw
  · intro i j hij
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [hlw_cov _ i j hij]
    -- Compute the three root sums
    have hsum1 : ∑ w : Fin n, (if i ≠ w ∧ j ≠ w then
        jointNu WG m w * jointNu WG m i * jointNu WG m j * WG.W w i * WG.W w j * WG.W i j * (1 - f i j) else 0) =
        WG.μ i * WG.μ j * WG.W i j * (m i * m j * (jointC WG m i j * (1 - f i j))) := by
      have hterm : ∀ w : Fin n, (if i ≠ w ∧ j ≠ w then
          jointNu WG m w * jointNu WG m i * jointNu WG m j * WG.W w i * WG.W w j * WG.W i j * (1 - f i j) else 0) =
          WG.μ i * WG.μ j * WG.W i j * m i * m j * (1 - f i j) * (jointNu WG m w * WG.W i w * WG.W j w) := fun w => by
        by_cases hc : i ≠ w ∧ j ≠ w
        · rw [ite_eq_left_iff.mpr (fun h => absurd hc h), WG.hW_symm w i, WG.hW_symm w j]
          dsimp only [jointNu]; ring
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]
          rcases not_and_or.mp hc with h | h
          · have hiw : i = w := not_ne_iff.mp h; subst hiw; simp [WG.hW_diag]
          · have hjw : j = w := not_ne_iff.mp h; subst hjw; simp [WG.hW_diag]
      simp_rw [hterm, ← Finset.mul_sum]; dsimp only [jointC]; ring
    have hsum2 : ∑ w : Fin n, (if i = w then
        (1 / ((r : ℝ) - 2)) * jointNu WG m i * jointNu WG m j * WG.W i j *
          (∑ l : Fin n, jointNu WG m l * WG.W i l * WG.W j l * (1 - f j l)) else 0) =
        WG.μ i * WG.μ j * WG.W i j * (m i * m j * ((jointC WG m i j - jointH WG m f j + jointR WG m f j i) / ((r : ℝ) - 2))) := by
      rw [Finset.sum_ite_eq Finset.univ i]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hinner : ∑ l : Fin n, jointNu WG m l * WG.W i l * WG.W j l * (1 - f j l) =
          jointC WG m i j - jointH WG m f j + jointR WG m f j i := by
        dsimp only [jointC, jointH, jointR]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hinner]; dsimp only [jointNu]; ring
    have hsum3 : ∑ w : Fin n, (if j = w then
        (1 / ((r : ℝ) - 2)) * jointNu WG m j * jointNu WG m i * WG.W j i *
          (∑ l : Fin n, jointNu WG m l * WG.W j l * WG.W i l * (1 - f i l)) else 0) =
        WG.μ i * WG.μ j * WG.W i j * (m i * m j * ((jointC WG m i j - jointH WG m f i + jointR WG m f i j) / ((r : ℝ) - 2))) := by
      rw [Finset.sum_ite_eq Finset.univ j]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hinner : ∑ l : Fin n, jointNu WG m l * WG.W j l * WG.W i l * (1 - f i l) =
          jointC WG m i j - jointH WG m f i + jointR WG m f i j := by
        dsimp only [jointC, jointH, jointR]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hinner, WG.hW_symm j i]; dsimp only [jointNu]; ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum1, hsum2, hsum3]
    have hcomb : WG.μ i * WG.μ j * WG.W i j * (m i * m j * (jointC WG m i j * (1 - f i j))) +
        WG.μ i * WG.μ j * WG.W i j * (m i * m j * ((jointC WG m i j - jointH WG m f j + jointR WG m f j i) / ((r : ℝ) - 2))) +
        WG.μ i * WG.μ j * WG.W i j * (m i * m j * ((jointC WG m i j - jointH WG m f i + jointR WG m f i j) / ((r : ℝ) - 2))) =
        WG.μ i * WG.μ j * WG.W i j * (m i * m j * (jointC WG m i j * (1 - f i j) +
          (2 * jointC WG m i j - jointH WG m f i - jointH WG m f j +
            jointR WG m f i j + jointR WG m f j i) / ((r : ℝ) - 2))) := by ring
    rw [hcomb, hcancel i j hij]
    dsimp only [Λ]
    exact mul_div_cancel_right₀ (WG.μ i * WG.μ j * WG.W i j) (ne_of_gt hΛ_pos)

/-- Exact rational wrapper for `coupled_step_transfer`. -/
theorem coupled_step_transfer_rat {r : ℕ} {β d z L lam kap : ℚ}
    (h : checkCoupledCertRat r β d z L lam kap = true)
    (hPrev : P_prop (r - 1) (β : ℝ)) : P_prop r (d : ℝ) :=
  coupled_step_transfer (coupledCert_of_bool h) hPrev

end CoupledRowAndTransfer

end FractionalCliqueDecomp
