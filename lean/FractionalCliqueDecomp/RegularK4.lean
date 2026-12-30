module

public import FractionalCliqueDecomp.Basic

/-!
# Section 5: Regular $K_4$ Threshold $\le 0.8599$ and Degree-Square Extension

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module formalizes the regular and degree-squared K_4 bound completely end-to-end, conditional on the explicit
hypothesis `hDP : P_prop 3 (1 / 4)` (Delcourt–Postle weighted triangle threshold, ZERO axioms!):
1. **Linear System `(6)`** (`regular_linear_system_solution`): solves
   $C_{ij} f_{ij} = G_{ij} + (R_{ij} + R_{ji}) / 2$ via monotone iteration from $0$, proving
   existence, symmetry, $2(1-q_*) B_{ij}/C_{ij} \le f_{ij} \le 2d/(D-d)$, antitonicity in $q$,
   and Lipschitz continuity in $q$.
2. **Intersection Recovery `(7)`** (`regular_row_sum_bound`): establishes the exact identities
   of §5.1, the four-cycle lower bound via Cauchy–Schwarz, and the uniform bound
   $H_i \le H_* = \frac{1629}{500} d^2$ for all $0 < d \le \frac{1401}{10000}$ via pure algebra.
3. **Row Balancing & Root-Link Assembly** (`regular_k4_weighted`): iterates
   $q_i^+ = (2 Q_i + H_* - H_i) / D$ monotonically from $0$ to a fixed point $q^* \in [0, q_*]$,
   applies `hDP : P_prop 3 (1 / 4)` to every root link, cancels all pair terms via `(6)`, and
   divides by $2 D - \int q^* - H_* > 0$.
4. **Degree-Square & Regular-Graph Theorems** (`conditional_deg_sq_k4_bound`,
   `conditional_regular_k4_bound`): proves every finite simple graph with
   $\delta(G)^2 \ge 0.8599\,n\,\overline{\deg}(G)$ (in particular every regular graph with
   $\delta(G) \ge 0.8599\,|V(G)|$) admits a fractional $K_4$-decomposition under `P_prop 3 (1 / 4)`.
-/

@[expose] public section

namespace FractionalCliqueDecomp

open Finset BigOperators Filter

/-! ### 1. Pure Algebraic Endpoint Inequalities for Section 5 -/

section RegularScalarBounds

lemma reg_qstar_lt {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1401 / 10000) :
    (1629 / 500 : ℝ) * d ^ 2 / (1 - 4 * d) < 146 / 1000 := by
  have hden : 0 < 1 - 4 * d := by linarith
  rw [div_lt_iff₀ hden]
  have hd2 : d ^ 2 ≤ (1401 / 10000 : ℝ) ^ 2 := by nlinarith
  nlinarith

lemma reg_upper_lt_one_sub_qstar {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1401 / 10000) :
    2 * d / (1 - 3 * d) < 1 - (1629 / 500 : ℝ) * d ^ 2 / (1 - 4 * d) := by
  have hq : (1629 / 500 : ℝ) * d ^ 2 / (1 - 4 * d) < 146 / 1000 := reg_qstar_lt hd0 hd
  have hden : 0 < 1 - 3 * d := by linarith
  have h1 : 2 * d / (1 - 3 * d) ≤ 2 * (1401 / 10000 : ℝ) / (1 - 3 * (1401 / 10000 : ℝ)) := by
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 1 - 3 * (1401 / 10000 : ℝ))]
    nlinarith
  linarith

lemma reg_link_deficit_le_quarter {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1401 / 10000) :
    (d + ((1629 / 500 : ℝ) * d ^ 2) / (1 - (1629 / 500 : ℝ) * d ^ 2 / (1 - 4 * d))) / (1 - d) ≤ 1 / 4 := by
  set Hstar : ℝ := (1629 / 500 : ℝ) * d ^ 2
  set qstar : ℝ := Hstar / (1 - 4 * d)
  have hq_lt : qstar < 146 / 1000 := reg_qstar_lt hd0 hd
  have h1mq_pos : 0 < 1 - qstar := by linarith
  have h1md_pos : 0 < 1 - d := by linarith
  rw [div_le_iff₀ h1md_pos]
  -- Equivalent to Hstar ≤ (1 - qstar) * (1 - 5 d) / 4
  have h1m5d : 0 < 1 - 5 * d := by linarith
  suffices hsuff : Hstar ≤ (1 - qstar) * ((1 - 5 * d) / 4) by
    have hdiv : Hstar / (1 - qstar) ≤ (1 - 5 * d) / 4 := (div_le_iff₀ h1mq_pos).mpr (by linarith)
    linarith
  -- Monotonicity in d ∈ (0, 1401/10000]: Hstar increases, (1 - qstar) decreases, (1 - 5d)/4 decreases!
  have hH_le : Hstar ≤ (1629 / 500 : ℝ) * (1401 / 10000 : ℝ) ^ 2 := by
    dsimp only [Hstar]; nlinarith
  have hq_le : qstar ≤ ((1629 / 500 : ℝ) * (1401 / 10000 : ℝ) ^ 2) / (1 - 4 * (1401 / 10000 : ℝ)) := by
    dsimp only [qstar, Hstar]
    rw [div_le_div_iff₀ (by linarith : 0 < 1 - 4 * d) (by norm_num : (0 : ℝ) < 1 - 4 * (1401 / 10000 : ℝ))]
    nlinarith
  have hprod_ge : (1 - ((1629 / 500 : ℝ) * (1401 / 10000 : ℝ) ^ 2) / (1 - 4 * (1401 / 10000 : ℝ))) *
      ((1 - 5 * (1401 / 10000 : ℝ)) / 4) ≤ (1 - qstar) * ((1 - 5 * d) / 4) := by
    have h1 : 0 ≤ 1 - ((1629 / 500 : ℝ) * (1401 / 10000 : ℝ) ^ 2) / (1 - 4 * (1401 / 10000 : ℝ)) := by norm_num
    have h2 : 0 ≤ (1 - 5 * (1401 / 10000 : ℝ)) / 4 := by norm_num
    exact mul_le_mul (by linarith) (by linarith) h2 (le_of_lt h1mq_pos)
  have hat_d0 : (1629 / 500 : ℝ) * (1401 / 10000 : ℝ) ^ 2 ≤
      (1 - ((1629 / 500 : ℝ) * (1401 / 10000 : ℝ) ^ 2) / (1 - 4 * (1401 / 10000 : ℝ))) *
      ((1 - 5 * (1401 / 10000 : ℝ)) / 4) := by norm_num
  linarith

lemma reg_scale_pos {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1401 / 10000) :
    0 < 2 * (1 - 2 * d) - (1629 / 500 : ℝ) * d ^ 2 / (1 - 4 * d) - (1629 / 500 : ℝ) * d ^ 2 := by
  have hq : (1629 / 500 : ℝ) * d ^ 2 / (1 - 4 * d) < 146 / 1000 := reg_qstar_lt hd0 hd
  have hH : (1629 / 500 : ℝ) * d ^ 2 ≤ (1629 / 500 : ℝ) * (1401 / 10000 : ℝ) ^ 2 := by nlinarith
  linarith

/-- Pure algebraic proof of the core Section 5.1 inequality `(7)` for all `0 < d ≤ 1401/10000`
and all `0 ≤ T ≤ d^2`: no derivatives required! -/
lemma reg_rhs_le_Hstar {d T : ℝ} (hd0 : 0 < d) (hd : d ≤ 1401 / 10000)
    (hT0 : 0 ≤ T) (hTd : T ≤ d ^ 2) :
    2 * T - 3 * T ^ 2 / ((1 - d) * (1 - 2 * d) + T) -
      (854 / 1000 : ℝ) / (1 - d) * (T ^ 2 / (1 - d) - d * (d ^ 2 - T)) ≤
    (1 - 3 * d) * ((1629 / 500 : ℝ) * d ^ 2) := by
  set D : ℝ := 1 - 2 * d
  set A : ℝ := (1 - d) * D
  have h1md_pos : 0 < 1 - d := by linarith
  have hD_pos : 0 < D := by dsimp only [D]; linarith
  have hA_ge : 61 / 100 ≤ A := by dsimp only [A, D]; nlinarith
  have hA_pos : 0 < A := by linarith
  -- Step 1: RHS(T) ≤ RHS(d^2) by factoring (d^2 - T) ≥ 0
  have hstep1 :
      2 * T - 3 * T ^ 2 / (A + T) - (854 / 1000 : ℝ) / (1 - d) * (T ^ 2 / (1 - d) - d * (d ^ 2 - T)) ≤
      2 * d ^ 2 - 3 * d ^ 4 / (A + d ^ 2) - (854 / 1000 : ℝ) / (1 - d) * (d ^ 4 / (1 - d)) := by
    have hdiff_id :
        (2 * d ^ 2 - 3 * d ^ 4 / (A + d ^ 2) - (854 / 1000 : ℝ) / (1 - d) * (d ^ 4 / (1 - d))) -
        (2 * T - 3 * T ^ 2 / (A + T) - (854 / 1000 : ℝ) / (1 - d) * (T ^ 2 / (1 - d) - d * (d ^ 2 - T))) =
        (d ^ 2 - T) * (2 - 3 * (A * (d ^ 2 + T) + d ^ 2 * T) / ((A + d ^ 2) * (A + T)) -
          (854 / 1000 : ℝ) / (1 - d) * ((d ^ 2 + T) / (1 - d) + d)) := by
      have hne1 : A + d ^ 2 ≠ 0 := by nlinarith
      have hne2 : A + T ≠ 0 := by linarith
      have hne3 : 1 - d ≠ 0 := ne_of_gt h1md_pos
      field_simp [hne1, hne2, hne3]; ring
    have hfac1 : 3 * (A * (d ^ 2 + T) + d ^ 2 * T) / ((A + d ^ 2) * (A + T)) ≤ 1 := by
      rw [div_le_iff₀ (by nlinarith : 0 < (A + d ^ 2) * (A + T))]
      have hd2_le : d ^ 2 ≤ (1401 / 10000 : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hfac2 : (854 / 1000 : ℝ) / (1 - d) * ((d ^ 2 + T) / (1 - d) + d) ≤ 1 := by
      have h1 : d ^ 2 + T ≤ 2 * (1401 / 10000 : ℝ) ^ 2 := by nlinarith
      have h2 : (d ^ 2 + T) / (1 - d) ≤ 2 * (1401 / 10000 : ℝ) ^ 2 / (85 / 100 : ℝ) := by
        rw [div_le_div_iff₀ h1md_pos (by norm_num : (0 : ℝ) < 85 / 100)]
        nlinarith
      have h3 : (d ^ 2 + T) / (1 - d) + d ≤ 1 / 4 := by linarith
      have h4 : (854 / 1000 : ℝ) / (1 - d) ≤ 2 := by
        rw [div_le_iff₀ h1md_pos]; linarith
      have h5 : 0 ≤ (d ^ 2 + T) / (1 - d) + d := by positivity
      nlinarith
    have hge0 : 0 ≤ (d ^ 2 - T) * (2 - 3 * (A * (d ^ 2 + T) + d ^ 2 * T) / ((A + d ^ 2) * (A + T)) -
        (854 / 1000 : ℝ) / (1 - d) * ((d ^ 2 + T) / (1 - d) + d)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  -- Step 2: At T = d^2, divide by d^2 > 0 and prove monotonicity in d ∈ (0, d₀]
  have hstep2 :
      2 * d ^ 2 - 3 * d ^ 4 / (A + d ^ 2) - (854 / 1000 : ℝ) / (1 - d) * (d ^ 4 / (1 - d)) ≤
      (1 - 3 * d) * ((1629 / 500 : ℝ) * d ^ 2) := by
    suffices hdiv : 2 - 3 * d ^ 2 / (A + d ^ 2) - (854 / 1000 : ℝ) * d ^ 2 / (1 - d) ^ 2 ≤
        (1 - 3 * d) * (1629 / 500 : ℝ) by
      have hmul := mul_le_mul_of_nonneg_right hdiv (sq_nonneg d)
      have hlhs : (2 - 3 * d ^ 2 / (A + d ^ 2) - (854 / 1000 : ℝ) * d ^ 2 / (1 - d) ^ 2) * d ^ 2 =
          2 * d ^ 2 - 3 * d ^ 4 / (A + d ^ 2) - (854 / 1000 : ℝ) / (1 - d) * (d ^ 4 / (1 - d)) := by
        have hne1 : A + d ^ 2 ≠ 0 := by nlinarith
        have hne2 : 1 - d ≠ 0 := ne_of_gt h1md_pos
        field_simp [hne1, hne2]
      linarith
    set d0 : ℝ := 1401 / 10000
    have hd_le_d0 : d ≤ d0 := hd
    set a0 : ℝ := (1 - d0) * (1 - 2 * d0) + d0 ^ 2
    have ha0_eq : a0 = 1 - 3 * d0 + 3 * d0 ^ 2 := by dsimp only [a0]; ring
    have ha_eq : A + d ^ 2 = 1 - 3 * d + 3 * d ^ 2 := by dsimp only [A, D]; ring
    have ha0_pos : 0 < a0 := by dsimp only [a0, d0]; norm_num
    have ha_ge_a0 : a0 ≤ A + d ^ 2 := by
      rw [ha0_eq, ha_eq]
      have : (1 - 3 * d + 3 * d ^ 2) - (1 - 3 * d0 + 3 * d0 ^ 2) = 3 * (d0 - d) * (1 - d - d0) := by ring
      have h1 : 0 ≤ d0 - d := by linarith
      have h2 : 0 ≤ 1 - d - d0 := by dsimp only [d0]; linarith
      nlinarith
    have ha_pos : 0 < A + d ^ 2 := lt_of_lt_of_le ha0_pos ha_ge_a0
    -- Bound each of the two decreasing differences against 3 * (1629/500) * (d0 - d)
    have hterm1 : 3 * d0 ^ 2 / a0 - 3 * d ^ 2 / (A + d ^ 2) ≤ 3 * (d0 - d) := by
      have hid : 3 * d0 ^ 2 / a0 - 3 * d ^ 2 / (A + d ^ 2) =
          3 * (d0 - d) * (d0 + d - 3 * d * d0) / (a0 * (A + d ^ 2)) := by
        have hne1 : a0 ≠ 0 := ne_of_gt ha0_pos
        have hne2 : A + d ^ 2 ≠ 0 := ne_of_gt ha_pos
        field_simp [hne1, hne2]
        rw [ha0_eq, ha_eq]; ring
      rw [hid, div_le_iff₀ (mul_pos ha0_pos ha_pos)]
      have h1 : 0 ≤ d0 - d := by linarith
      have h2 : d0 + d - 3 * d * d0 ≤ 2 * d0 := by nlinarith
      have h3 : 2 * d0 ≤ a0 * a0 := by dsimp only [a0, d0]; norm_num
      have h4 : a0 * a0 ≤ a0 * (A + d ^ 2) := mul_le_mul_of_nonneg_left ha_ge_a0 (le_of_lt ha0_pos)
      nlinarith
    have hterm2 : (854 / 1000 : ℝ) * d0 ^ 2 / (1 - d0) ^ 2 - (854 / 1000 : ℝ) * d ^ 2 / (1 - d) ^ 2 ≤
        (d0 - d) := by
      have h1md0_pos : 0 < 1 - d0 := by dsimp only [d0]; norm_num
      have hid : (854 / 1000 : ℝ) * d0 ^ 2 / (1 - d0) ^ 2 - (854 / 1000 : ℝ) * d ^ 2 / (1 - d) ^ 2 =
          (854 / 1000 : ℝ) * (d0 - d) * (d0 + d - 2 * d * d0) / ((1 - d0) ^ 2 * (1 - d) ^ 2) := by
        have hne1 : (1 - d0) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos h1md0_pos)
        have hne2 : (1 - d) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos h1md_pos)
        field_simp [hne1, hne2]; ring
      rw [hid, div_le_iff₀ (mul_pos (sq_pos_of_pos h1md0_pos) (sq_pos_of_pos h1md_pos))]
      have h1 : 0 ≤ d0 - d := by linarith
      have h2 : d0 + d - 2 * d * d0 ≤ 2 * d0 := by nlinarith
      have h3 : (1 - d0) ^ 2 ≤ (1 - d) ^ 2 := by nlinarith
      have h4 : (854 / 1000 : ℝ) * (2 * d0) ≤ (1 - d0) ^ 2 * (1 - d0) ^ 2 := by dsimp only [d0]; norm_num
      have h5 : (1 - d0) ^ 2 * (1 - d0) ^ 2 ≤ (1 - d0) ^ 2 * (1 - d) ^ 2 :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      have h6 : (854 / 1000 : ℝ) * (d0 + d - 2 * d * d0) ≤ (854 / 1000 : ℝ) * (2 * d0) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
      have h7 : (854 / 1000 : ℝ) * (d0 + d - 2 * d * d0) ≤ (1 - d0) ^ 2 * (1 - d) ^ 2 := by linarith
      have h8 := mul_le_mul_of_nonneg_left h7 h1
      linarith
    have hat_d0 : 2 - 3 * d0 ^ 2 / a0 - (854 / 1000 : ℝ) * d0 ^ 2 / (1 - d0) ^ 2 ≤
        (1 - 3 * d0) * (1629 / 500 : ℝ) := by
      dsimp only [a0, d0]; norm_num
    have hlin' : (1 - 3 * d0) * (1629 / 500 : ℝ) + 4 * (d0 - d) ≤
        (1 - 3 * d) * (1629 / 500 : ℝ) := by
      have hdiff : (1 - 3 * d) * (1629 / 500 : ℝ) -
          ((1 - 3 * d0) * (1629 / 500 : ℝ) + 4 * (d0 - d)) =
          (2887 / 500 : ℝ) * (d0 - d) := by ring
      have hnn : 0 ≤ (2887 / 500 : ℝ) * (d0 - d) := mul_nonneg (by norm_num) (by linarith)
      linarith
    linarith [hterm1, hterm2, hat_d0, hlin']
  linarith

end RegularScalarBounds

/-! ### 2. Linear System `(6)`, Intersection Recovery `(7)`, and Row Balancing -/

section RegularWeightedK4

noncomputable def regM {n : ℕ} (WG : WeightedGraph (Fin n)) (i j : Fin n) : ℝ :=
  1 - WG.W i j

noncomputable def regB {n : ℕ} (WG : WeightedGraph (Fin n)) (i j : Fin n) : ℝ :=
  ∑ x : Fin n, WG.μ x * regM WG i x * regM WG j x

noncomputable def regC {n : ℕ} (WG : WeightedGraph (Fin n)) (d : ℝ) (i j : Fin n) : ℝ :=
  (1 - 2 * d) + regB WG i j

noncomputable def regQ {n : ℕ} (WG : WeightedGraph (Fin n)) (q : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ x : Fin n, WG.μ x * regM WG i x * q x

noncomputable def regBq {n : ℕ} (WG : WeightedGraph (Fin n)) (q : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ x : Fin n, WG.μ x * regM WG i x * regM WG j x * q x

noncomputable def regG {n : ℕ} (WG : WeightedGraph (Fin n)) (q : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (2 - (q i + q j) / 2) * regB WG i j - regBq WG q i j

noncomputable def regR {n : ℕ} (WG : WeightedGraph (Fin n)) (f : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ x : Fin n, WG.μ x * WG.W i x * f i x * regM WG j x

noncomputable def regH {n : ℕ} (WG : WeightedGraph (Fin n)) (f : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, WG.μ j * WG.W i j * f i j

noncomputable def regPhi {n : ℕ} (WG : WeightedGraph (Fin n)) (d : ℝ) (q : Fin n → ℝ)
    (f : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  (regG WG q i j + (regR WG f i j + regR WG f j i) / 2) / regC WG d i j

lemma regC_eq_common_neighbors {n : ℕ} (WG : WeightedGraph (Fin n)) {d : ℝ}
    (hreg : ∀ i, ∑ j : Fin n, WG.μ j * (1 - WG.W i j) = d) (i j : Fin n) :
    ∑ x : Fin n, WG.μ x * WG.W i x * WG.W j x = regC WG d i j := by
  have hexp : ∀ x : Fin n, WG.μ x * WG.W i x * WG.W j x =
      WG.μ x - WG.μ x * (1 - WG.W i x) - WG.μ x * (1 - WG.W j x) +
      WG.μ x * (1 - WG.W i x) * (1 - WG.W j x) := fun x => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [WG.hμ_sum, hreg i, hreg j]
  dsimp only [regC, regB, regM]; ring

/-- Solves the regular linear system `(6)` for every `q ∈ [0, q_*]^n` via monotone iteration from `0`,
returning a canonical solution `f_q` with symmetry, two-sided bounds, antitonicity, and Lipschitz
continuity in `q`. -/
lemma regular_linear_system_solver {n : ℕ} (WG : WeightedGraph (Fin n)) {d : ℝ}
    (hd0 : 0 < d) (hd : d ≤ 1401 / 10000)
    (hreg : ∀ i, ∑ j : Fin n, WG.μ j * (1 - WG.W i j) = d) :
    let Hstar : ℝ := (1629 / 500 : ℝ) * d ^ 2
    let qstar : ℝ := Hstar / (1 - 4 * d)
    ∃ sol : (Fin n → ℝ) → (Fin n → Fin n → ℝ),
      (∀ q, (∀ i, 0 ≤ q i ∧ q i ≤ qstar) →
        (∀ i j, sol q i j = regPhi WG d q (sol q) i j) ∧
        (∀ i j, sol q i j = sol q j i) ∧
        (∀ i j, 2 * (1 - qstar) * regB WG i j / regC WG d i j ≤ sol q i j) ∧
        (∀ i j, regG WG q i j / regC WG d i j ≤ sol q i j) ∧
        (∀ i j, 0 ≤ sol q i j ∧ sol q i j ≤ 2 * d / (1 - 3 * d))) ∧
      (∀ q₁ q₂, (∀ i, 0 ≤ q₁ i ∧ q₁ i ≤ qstar) → (∀ i, 0 ≤ q₂ i ∧ q₂ i ≤ qstar) →
        (∀ i, q₁ i ≤ q₂ i) → ∀ i j, sol q₂ i j ≤ sol q₁ i j) ∧
      (∀ q₁ q₂ δ, (∀ i, 0 ≤ q₁ i ∧ q₁ i ≤ qstar) → (∀ i, 0 ≤ q₂ i ∧ q₂ i ≤ qstar) →
        (∀ i, |q₁ i - q₂ i| ≤ δ) → ∀ i j, |sol q₁ i j - sol q₂ i j| ≤ (2 * d / (1 - 3 * d)) * δ) := by
  intro Hstar qstar
  set D : ℝ := 1 - 2 * d
  set U : ℝ := 2 * d / (1 - 3 * d)
  have hD_pos : 0 < D := by dsimp only [D]; linarith
  have h1m3d_pos : 0 < 1 - 3 * d := by linarith
  have hqstar_lt : qstar < 146 / 1000 := reg_qstar_lt hd0 hd
  have hM_nn : ∀ i j, 0 ≤ regM WG i j := fun i j => by dsimp only [regM]; linarith [WG.hW_le_one i j]
  have hM_le1 : ∀ i j, regM WG i j ≤ 1 := fun i j => by dsimp only [regM]; linarith [WG.hW_nonneg i j]
  have hreg_M : ∀ i, ∑ j : Fin n, WG.μ j * regM WG i j = d := hreg
  have hB_nn : ∀ i j, 0 ≤ regB WG i j := fun i j =>
    Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos x)) (hM_nn i x)) (hM_nn j x)
  have hB_le : ∀ i j, regB WG i j ≤ d := fun i j => by
    calc regB WG i j ≤ ∑ x : Fin n, WG.μ x * regM WG i x :=
          Finset.sum_le_sum fun x _ =>
            mul_le_of_le_one_right (mul_nonneg (le_of_lt (WG.hμ_pos x)) (hM_nn i x)) (hM_le1 j x)
      _ = d := hreg i
  have hB_symm : ∀ i j, regB WG i j = regB WG j i := fun i j =>
    Finset.sum_congr rfl fun x _ => by ring
  have hC_ge_D : ∀ i j, D ≤ regC WG d i j := fun i j => by
    dsimp only [regC, D]; linarith [hB_nn i j]
  have hC_pos : ∀ i j, 0 < regC WG d i j := fun i j => lt_of_lt_of_le hD_pos (hC_ge_D i j)
  have hC_symm : ∀ i j, regC WG d i j = regC WG d j i := fun i j => by
    dsimp only [regC]; rw [hB_symm i j]
  -- Pointwise bounds on G
  have hG_bd : ∀ q, (∀ i, 0 ≤ q i ∧ q i ≤ qstar) → ∀ i j,
      2 * (1 - qstar) * regB WG i j ≤ regG WG q i j ∧ regG WG q i j ≤ 2 * regB WG i j := by
    intro q hq i j
    have hBq_nn : 0 ≤ regBq WG q i j := Finset.sum_nonneg fun x _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos x)) (hM_nn i x)) (hM_nn j x)) (hq x).1
    have hBq_le : regBq WG q i j ≤ qstar * regB WG i j := by
      dsimp only [regBq, regB]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h1 : 0 ≤ WG.μ x * regM WG i x * regM WG j x :=
        mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos x)) (hM_nn i x)) (hM_nn j x)
      nlinarith [(hq x).2]
    dsimp only [regG]
    constructor
    · nlinarith [(hq i).2, (hq j).2, hB_nn i j]
    · nlinarith [(hq i).1, (hq j).1, hB_nn i j]
  have hG_symm : ∀ q i j, regG WG q i j = regG WG q j i := fun q i j => by
    dsimp only [regG]
    have hBq_symm : regBq WG q i j = regBq WG q j i := Finset.sum_congr rfl fun x _ => by ring
    rw [hB_symm i j, hBq_symm]; ring
  have hG_anti : ∀ q₁ q₂, (∀ i, q₁ i ≤ q₂ i) → ∀ i j, regG WG q₂ i j ≤ regG WG q₁ i j := by
    intro q₁ q₂ hle i j
    have hBq_le : regBq WG q₁ i j ≤ regBq WG q₂ i j := Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hle x)
        (mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos x)) (hM_nn i x)) (hM_nn j x))
    dsimp only [regG]
    nlinarith [hle i, hle j, hB_nn i j]
  -- Properties of regPhi
  have hR_mono : ∀ f₁ f₂, (∀ i j, f₁ i j ≤ f₂ i j) → ∀ i j, regR WG f₁ i j ≤ regR WG f₂ i j := by
    intro f₁ f₂ hle i j
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 := mul_nonneg (le_of_lt (WG.hμ_pos x)) (WG.hW_nonneg i x)
    have h2 := hM_nn j x
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle i x) h1) h2
  have hR_le : ∀ f M, (∀ i j, f i j ≤ M) → 0 ≤ M → ∀ i j, regR WG f i j ≤ d * M := by
    intro f M hf hM0 i j
    calc regR WG f i j
        ≤ ∑ x : Fin n, WG.μ x * regM WG j x * M := Finset.sum_le_sum fun x _ => by
          have hμ := le_of_lt (WG.hμ_pos x)
          have hW1 := WG.hW_nonneg i x; have hW2 := WG.hW_le_one i x; have hMj := hM_nn j x
          have h1 : WG.μ x * WG.W i x * f i x ≤ WG.μ x * M := by
            calc WG.μ x * WG.W i x * f i x ≤ WG.μ x * WG.W i x * M :=
                  mul_le_mul_of_nonneg_left (hf i x) (mul_nonneg hμ hW1)
              _ ≤ WG.μ x * M := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hμ hW2) hM0
          calc WG.μ x * WG.W i x * f i x * regM WG j x
              ≤ (WG.μ x * M) * regM WG j x := mul_le_mul_of_nonneg_right h1 hMj
            _ = WG.μ x * regM WG j x * M := by ring
      _ = (∑ x : Fin n, WG.μ x * regM WG j x) * M := (Finset.sum_mul _ _ _).symm
      _ = d * M := by rw [hreg_M j]
  have hPhi_mono : ∀ q f₁ f₂, (∀ i j, f₁ i j ≤ f₂ i j) →
      ∀ i j, regPhi WG d q f₁ i j ≤ regPhi WG d q f₂ i j := by
    intro q f₁ f₂ hle i j
    dsimp only [regPhi]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (hC_pos i j))
    linarith [hR_mono f₁ f₂ hle i j, hR_mono f₁ f₂ hle j i]
  have hPhi_symm : ∀ q f i j, regPhi WG d q f i j = regPhi WG d q f j i := fun q f i j => by
    dsimp only [regPhi]
    rw [hG_symm q i j, hC_symm i j]; ring
  have hPhi_le_U : ∀ q, (∀ i, 0 ≤ q i ∧ q i ≤ qstar) →
      ∀ f, (∀ i j, f i j ≤ U) → ∀ i j, regPhi WG d q f i j ≤ U := by
    intro q hq f hf i j
    have hU0 : 0 ≤ U := div_nonneg (by linarith) (le_of_lt h1m3d_pos)
    have hG_le : regG WG q i j ≤ 2 * d := le_trans (hG_bd q hq i j).2 (by linarith [hB_le i j])
    have hR1 := hR_le f U hf hU0 i j
    have hR2 := hR_le f U hf hU0 j i
    dsimp only [regPhi]
    calc (regG WG q i j + (regR WG f i j + regR WG f j i) / 2) / regC WG d i j
        ≤ (2 * d + d * U) / regC WG d i j :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt (hC_pos i j))
      _ ≤ (2 * d + d * U) / D :=
          div_le_div_of_nonneg_left (by positivity) hD_pos (hC_ge_D i j)
      _ = U := by
          dsimp only [U, D]
          have hne1 : 1 - 2 * d ≠ 0 := ne_of_gt hD_pos
          have hne2 : 1 - 3 * d ≠ 0 := ne_of_gt h1m3d_pos
          rw [div_eq_div_iff hne1 hne2, add_mul, mul_assoc d, div_mul_cancel₀ _ hne2]; ring
  -- Iterate regPhi from 0: seq q k = (regPhi WG d q)^[k] 0
  let seq : (Fin n → ℝ) → ℕ → Fin n → Fin n → ℝ := fun q k => (regPhi WG d q)^[k] (fun _ _ => 0)
  have hseq_mono : ∀ q, (∀ i, 0 ≤ q i ∧ q i ≤ qstar) →
      ∀ k i j, seq q k i j ≤ seq q (k + 1) i j := by
    intro q hq k
    induction k with
    | zero =>
      intro i j
      dsimp only [seq]
      rw [Function.iterate_zero, Function.iterate_one, id_eq]
      dsimp only [regPhi]
      have hG0 : 0 ≤ regG WG q i j := le_trans (by nlinarith [hB_nn i j]) (hG_bd q hq i j).1
      have hR0 : ∀ u v, regR WG (fun _ _ => 0) u v = 0 := fun u v => by simp [regR]
      rw [hR0, hR0]
      exact div_nonneg (by linarith) (le_of_lt (hC_pos i j))
    | succ k ih =>
      intro i j
      dsimp only [seq]
      rw [Function.iterate_succ_apply' (regPhi WG d q) k, Function.iterate_succ_apply' (regPhi WG d q) (k + 1)]
      exact hPhi_mono q _ _ ih i j
  have hseq_le_U : ∀ q, (∀ i, 0 ≤ q i ∧ q i ≤ qstar) → ∀ k i j, seq q k i j ≤ U := by
    intro q hq k
    induction k with
    | zero => intro i j; exact div_nonneg (by linarith) (le_of_lt h1m3d_pos)
    | succ k ih =>
      intro i j
      dsimp only [seq]
      rw [Function.iterate_succ_apply']
      exact hPhi_le_U q hq (seq q k) ih i j
  have hseq_nn : ∀ q, (∀ i, 0 ≤ q i ∧ q i ≤ qstar) → ∀ k i j, 0 ≤ seq q k i j := by
    intro q hq k
    induction k with
    | zero => intro i j; exact le_refl 0
    | succ k ih => intro i j; exact le_trans (ih i j) (hseq_mono q hq k i j)
  -- Define canonical solution sol q i j := ⨆ k, seq q k i j
  let sol : (Fin n → ℝ) → Fin n → Fin n → ℝ := fun q i j => ⨆ k : ℕ, seq q k i j
  have hseq_tendsto : ∀ q, (∀ i, 0 ≤ q i ∧ q i ≤ qstar) →
      ∀ i j, Tendsto (fun k => seq q k i j) atTop (nhds (sol q i j)) := by
    intro q hq i j
    have hmon : Monotone (fun k => seq q k i j) := monotone_nat_of_le_succ fun k => hseq_mono q hq k i j
    have hbdd : BddAbove (Set.range (fun k => seq q k i j)) :=
      ⟨U, by rintro _ ⟨k, rfl⟩; exact hseq_le_U q hq k i j⟩
    exact tendsto_atTop_ciSup hmon hbdd
  have hsol_fix : ∀ q, (∀ i, 0 ≤ q i ∧ q i ≤ qstar) →
      ∀ i j, sol q i j = regPhi WG d q (sol q) i j := by
    intro q hq i j
    have h1 : Tendsto (fun k => seq q (k + 1) i j) atTop (nhds (sol q i j)) :=
      (hseq_tendsto q hq i j).comp (tendsto_add_atTop_nat 1)
    have hR_lim : ∀ u v, Tendsto (fun k => regR WG (seq q k) u v) atTop (nhds (regR WG (sol q) u v)) := by
      intro u v
      dsimp only [regR]
      have hsum_lim : ∀ (s : Finset (Fin n)),
          Tendsto (fun k => ∑ x ∈ s, WG.μ x * WG.W u x * seq q k u x * regM WG v x) atTop
            (nhds (∑ x ∈ s, WG.μ x * WG.W u x * sol q u x * regM WG v x)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (((hseq_tendsto q hq u a).const_mul (WG.μ a * WG.W u a)).mul_const (regM WG v a)).add ih
      exact hsum_lim Finset.univ
    have h2 : Tendsto (fun k => regPhi WG d q (seq q k) i j) atTop (nhds (regPhi WG d q (sol q) i j)) := by
      dsimp only [regPhi]
      exact (tendsto_const_nhds.add (((hR_lim i j).add (hR_lim j i)).div_const 2)).div_const _
    have hEq : (fun k => seq q (k + 1) i j) = (fun k => regPhi WG d q (seq q k) i j) := by
      funext k
      change (regPhi WG d q)^[k + 1] (fun _ _ => 0) i j = regPhi WG d q ((regPhi WG d q)^[k] (fun _ _ => 0)) i j
      rw [Function.iterate_succ_apply']
    rw [hEq] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨sol, ?_, ?_, ?_⟩
  · intro q hq
    have hfix := hsol_fix q hq
    have hnn : ∀ i j, 0 ≤ sol q i j := fun i j =>
      le_ciSup_of_le ⟨U, by rintro _ ⟨k, rfl⟩; exact hseq_le_U q hq k i j⟩ 0 (le_refl 0)
    have hleU : ∀ i j, sol q i j ≤ U := fun i j =>
      ciSup_le fun k => hseq_le_U q hq k i j
    have hRnn : ∀ u v, 0 ≤ regR WG (sol q) u v := fun u v =>
      Finset.sum_nonneg fun x _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos x)) (WG.hW_nonneg u x)) (hnn u x)) (hM_nn v x)
    refine ⟨hfix, ?_, ?_, ?_, fun i j => ⟨hnn i j, hleU i j⟩⟩
    · intro i j; rw [hfix i j, hfix j i, hPhi_symm]
    · intro i j
      rw [hfix i j]; dsimp only [regPhi]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt (hC_pos i j))
      linarith [(hG_bd q hq i j).1, hRnn i j, hRnn j i]
    · intro i j
      rw [hfix i j]; dsimp only [regPhi]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt (hC_pos i j))
      linarith [hRnn i j, hRnn j i]
  · -- Antitonicity: q₁ ≤ q₂ → sol q₂ ≤ sol q₁
    intro q₁ q₂ hq₁ hq₂ hle i j
    have hseq_anti : ∀ k u v, seq q₂ k u v ≤ seq q₁ k u v := by
      intro k
      induction k with
      | zero => intro u v; exact le_refl 0
      | succ k ih =>
        intro u v
        have hstep : regPhi WG d q₂ (seq q₂ k) u v ≤ regPhi WG d q₁ (seq q₁ k) u v := by
          dsimp only [regPhi]
          refine div_le_div_of_nonneg_right ?_ (le_of_lt (hC_pos u v))
          linarith [hG_anti q₁ q₂ hle u v, hR_mono _ _ ih u v, hR_mono _ _ ih v u]
        simpa only [seq, Function.iterate_succ_apply'] using hstep
    exact ciSup_le fun k =>
      le_trans (hseq_anti k i j)
        (le_ciSup ⟨U, by rintro _ ⟨m, rfl⟩; exact hseq_le_U q₁ hq₁ m i j⟩ k)
  · -- Lipschitz continuity in q
    intro q₁ q₂ δ hq₁ hq₂ hδ
    by_cases hn0 : n = 0
    · intro i; exact Fin.elim0 (hn0 ▸ i)
    have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
      ⟨(⟨0, Nat.pos_of_ne_zero hn0⟩, ⟨0, Nat.pos_of_ne_zero hn0⟩), Finset.mem_univ _⟩
    let M : ℝ := Finset.univ.sup' hne (fun p : Fin n × Fin n => |sol q₁ p.1 p.2 - sol q₂ p.1 p.2|)
    have hM_ge : ∀ i j, |sol q₁ i j - sol q₂ i j| ≤ M := fun i j =>
      Finset.le_sup' (fun p : Fin n × Fin n => |sol q₁ p.1 p.2 - sol q₂ p.1 p.2|) (Finset.mem_univ (i, j))
    have hM_ge0 : 0 ≤ M := le_trans (abs_nonneg _) (hM_ge ⟨0, Nat.pos_of_ne_zero hn0⟩ ⟨0, Nat.pos_of_ne_zero hn0⟩)
    have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hδ ⟨0, Nat.pos_of_ne_zero hn0⟩)
    have hM_le : M ≤ (2 * d * δ + d * M) / D := by
      refine Finset.sup'_le _ _ fun ⟨i, j⟩ _ => ?_
      rw [hsol_fix q₁ hq₁ i j, hsol_fix q₂ hq₂ i j]
      dsimp only [regPhi]
      rw [← sub_div, abs_div, abs_of_pos (hC_pos i j)]
      have hG_diff : |regG WG q₁ i j - regG WG q₂ i j| ≤ 2 * d * δ := by
        have hBq_diff : regBq WG q₁ i j - regBq WG q₂ i j =
            ∑ x : Fin n, WG.μ x * regM WG i x * regM WG j x * (q₁ x - q₂ x) := by
          dsimp only [regBq]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
        have h1 : regG WG q₁ i j - regG WG q₂ i j =
            ((q₂ i - q₁ i) / 2 + (q₂ j - q₁ j) / 2) * regB WG i j -
            ∑ x : Fin n, WG.μ x * regM WG i x * regM WG j x * (q₁ x - q₂ x) := by
          rw [← hBq_diff]; dsimp only [regG]; ring
        rw [h1]
        have ht1 : |((q₂ i - q₁ i) / 2 + (q₂ j - q₁ j) / 2) * regB WG i j| ≤ δ * regB WG i j := by
          rw [abs_mul, abs_of_nonneg (hB_nn i j)]
          have hsum : |(q₂ i - q₁ i) / 2 + (q₂ j - q₁ j) / 2| ≤ δ := by
            calc |(q₂ i - q₁ i) / 2 + (q₂ j - q₁ j) / 2|
                ≤ |(q₂ i - q₁ i) / 2| + |(q₂ j - q₁ j) / 2| := abs_add_le _ _
              _ = |q₁ i - q₂ i| / 2 + |q₁ j - q₂ j| / 2 := by
                  rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm (q₂ i), abs_sub_comm (q₂ j)]
              _ ≤ δ / 2 + δ / 2 := by linarith [hδ i, hδ j]
              _ = δ := by ring
          exact mul_le_mul_of_nonneg_right hsum (hB_nn i j)
        have ht2 : |∑ x : Fin n, WG.μ x * regM WG i x * regM WG j x * (q₁ x - q₂ x)| ≤ δ * regB WG i j := by
          calc |∑ x : Fin n, WG.μ x * regM WG i x * regM WG j x * (q₁ x - q₂ x)|
              ≤ ∑ x : Fin n, |WG.μ x * regM WG i x * regM WG j x * (q₁ x - q₂ x)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ x : Fin n, WG.μ x * regM WG i x * regM WG j x * δ := Finset.sum_le_sum fun x _ => by
                have hnn : 0 ≤ WG.μ x * regM WG i x * regM WG j x :=
                  mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos x)) (hM_nn i x)) (hM_nn j x)
                rw [abs_mul, abs_of_nonneg hnn]
                exact mul_le_mul_of_nonneg_left (hδ x) hnn
            _ = regB WG i j * δ := (Finset.sum_mul _ _ _).symm
            _ = δ * regB WG i j := mul_comm _ _
        have htri := abs_sub (((q₂ i - q₁ i) / 2 + (q₂ j - q₁ j) / 2) * regB WG i j)
          (∑ x : Fin n, WG.μ x * regM WG i x * regM WG j x * (q₁ x - q₂ x))
        have hBd : 2 * δ * regB WG i j ≤ 2 * d * δ := by nlinarith [hB_le i j]
        linarith
      have hR_diff : ∀ u v, |regR WG (sol q₁) u v - regR WG (sol q₂) u v| ≤ d * M := by
        intro u v
        dsimp only [regR]
        rw [← Finset.sum_sub_distrib]
        calc |∑ x : Fin n, (WG.μ x * WG.W u x * sol q₁ u x * regM WG v x -
              WG.μ x * WG.W u x * sol q₂ u x * regM WG v x)|
            ≤ ∑ x : Fin n, |WG.μ x * WG.W u x * sol q₁ u x * regM WG v x -
              WG.μ x * WG.W u x * sol q₂ u x * regM WG v x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x : Fin n, WG.μ x * regM WG v x * M := Finset.sum_le_sum fun x _ => by
              have hfac : WG.μ x * WG.W u x * sol q₁ u x * regM WG v x -
                  WG.μ x * WG.W u x * sol q₂ u x * regM WG v x =
                  (WG.μ x * WG.W u x * regM WG v x) * (sol q₁ u x - sol q₂ u x) := by ring
              rw [hfac, abs_mul]
              have hnn : 0 ≤ WG.μ x * WG.W u x * regM WG v x :=
                mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos x)) (WG.hW_nonneg u x)) (hM_nn v x)
              rw [abs_of_nonneg hnn]
              calc WG.μ x * WG.W u x * regM WG v x * |sol q₁ u x - sol q₂ u x|
                  ≤ WG.μ x * WG.W u x * regM WG v x * M := mul_le_mul_of_nonneg_left (hM_ge u x) hnn
                _ ≤ WG.μ x * regM WG v x * M := by
                    have h1 := mul_le_of_le_one_right (le_of_lt (WG.hμ_pos x)) (WG.hW_le_one u x)
                    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (hM_nn v x)) hM_ge0
          _ = (∑ x : Fin n, WG.μ x * regM WG v x) * M := (Finset.sum_mul _ _ _).symm
          _ = d * M := by rw [hreg_M v]
      have hnum_le : |regG WG q₁ i j + (regR WG (sol q₁) i j + regR WG (sol q₁) j i) / 2 -
          (regG WG q₂ i j + (regR WG (sol q₂) i j + regR WG (sol q₂) j i) / 2)| ≤ 2 * d * δ + d * M := by
        have hre : regG WG q₁ i j + (regR WG (sol q₁) i j + regR WG (sol q₁) j i) / 2 -
            (regG WG q₂ i j + (regR WG (sol q₂) i j + regR WG (sol q₂) j i) / 2) =
            (regG WG q₁ i j - regG WG q₂ i j) +
            ((regR WG (sol q₁) i j - regR WG (sol q₂) i j) / 2 +
             (regR WG (sol q₁) j i - regR WG (sol q₂) j i) / 2) := by ring
        rw [hre]
        have ht1 := abs_add_le (regG WG q₁ i j - regG WG q₂ i j)
          ((regR WG (sol q₁) i j - regR WG (sol q₂) i j) / 2 +
           (regR WG (sol q₁) j i - regR WG (sol q₂) j i) / 2)
        have ht2 := abs_add_le ((regR WG (sol q₁) i j - regR WG (sol q₂) i j) / 2)
          ((regR WG (sol q₁) j i - regR WG (sol q₂) j i) / 2)
        rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht2
        linarith [hG_diff, hR_diff i j, hR_diff j i]
      calc |regG WG q₁ i j + (regR WG (sol q₁) i j + regR WG (sol q₁) j i) / 2 -
            (regG WG q₂ i j + (regR WG (sol q₂) i j + regR WG (sol q₂) j i) / 2)| / regC WG d i j
          ≤ (2 * d * δ + d * M) / regC WG d i j :=
            div_le_div_of_nonneg_right hnum_le (le_of_lt (hC_pos i j))
        _ ≤ (2 * d * δ + d * M) / D :=
            div_le_div_of_nonneg_left (by positivity) hD_pos (hC_ge_D i j)
    have hM_bound : M ≤ (2 * d / (1 - 3 * d)) * δ := by
      have h1 := (le_div_iff₀ hD_pos).mp hM_le
      have h2 : (1 - 3 * d) * M ≤ 2 * d * δ := by dsimp only [D] at h1; linarith
      have h3 : M ≤ (2 * d * δ) / (1 - 3 * d) := (le_div_iff₀ h1m3d_pos).mpr (by linarith)
      linarith [show (2 * d * δ) / (1 - 3 * d) = (2 * d / (1 - 3 * d)) * δ by ring]
    intro i j
    exact le_trans (hM_ge i j) hM_bound

/-- Section 5.1 uniform row bound: for any solution `f` of `(6)` at `q ∈ [0, q_*]^n`,
every row sum satisfies `regH WG f i ≤ (1629/500) * d^2`. -/
lemma regular_row_sum_bound {n : ℕ} (WG : WeightedGraph (Fin n)) {d : ℝ}
    (hd0 : 0 < d) (hd : d ≤ 1401 / 10000)
    (hreg : ∀ i, ∑ j : Fin n, WG.μ j * (1 - WG.W i j) = d)
    (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ (1629 / 500 : ℝ) * d ^ 2 / (1 - 4 * d))
    (f : Fin n → Fin n → ℝ)
    (hfix : ∀ i j, f i j = regPhi WG d q f i j)
    (hsymm : ∀ i j, f i j = f j i)
    (hlo1 : ∀ i j, 2 * (1 - (1629 / 500 : ℝ) * d ^ 2 / (1 - 4 * d)) * regB WG i j / regC WG d i j ≤ f i j)
    (hlo2 : ∀ i j, regG WG q i j / regC WG d i j ≤ f i j)
    (_hf0 : ∀ i j, 0 ≤ f i j) :
    ∀ i : Fin n, regH WG f i ≤ (1629 / 500 : ℝ) * d ^ 2 := by
  by_cases hn0 : n = 0
  · intro i; exact Fin.elim0 (hn0 ▸ i)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ (regH WG f) hne with ⟨i₀, _, hi₀_max⟩
  suffices hmax : regH WG f i₀ ≤ (1629 / 500 : ℝ) * d ^ 2 by
    intro i; exact le_trans (hi₀_max i (Finset.mem_univ i)) hmax
  set D : ℝ := 1 - 2 * d
  set H : ℝ := regH WG f i₀
  set T : ℝ := ∑ j : Fin n, WG.μ j * WG.W i₀ j * regB WG i₀ j
  set U : ℝ := ∑ j : Fin n, WG.μ j * WG.W i₀ j * regB WG i₀ j * f i₀ j
  set E : ℝ := ∑ x : Fin n, ∑ j : Fin n,
    WG.μ x * WG.μ j * regM WG i₀ x * regM WG i₀ j * WG.W j x * f j x
  have h1md_pos : 0 < 1 - d := by linarith
  have hD_pos : 0 < D := by dsimp only [D]; linarith
  have h1m3d_pos : 0 < 1 - 3 * d := by linarith
  have hM_nn : ∀ i j, 0 ≤ regM WG i j := fun i j => by dsimp only [regM]; linarith [WG.hW_le_one i j]
  have hM_le1 : ∀ i j, regM WG i j ≤ 1 := fun i j => by dsimp only [regM]; linarith [WG.hW_nonneg i j]
  have hreg_M : ∀ i, ∑ j : Fin n, WG.μ j * regM WG i j = d := hreg
  have hB_nn : ∀ i j, 0 ≤ regB WG i j := fun i j =>
    Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos x)) (hM_nn i x)) (hM_nn j x)
  have hB_le : ∀ i j, regB WG i j ≤ d := fun i j => by
    calc regB WG i j ≤ ∑ x : Fin n, WG.μ x * regM WG i x :=
          Finset.sum_le_sum fun x _ =>
            mul_le_of_le_one_right (mul_nonneg (le_of_lt (WG.hμ_pos x)) (hM_nn i x)) (hM_le1 j x)
      _ = d := hreg_M i
  have hC_pos : ∀ i j, 0 < regC WG d i j := fun i j => by dsimp only [regC]; linarith [hB_nn i j]
  have hC_le : ∀ i j, regC WG d i j ≤ 1 - d := fun i j => by dsimp only [regC]; linarith [hB_le i j]
  have hW_sum : ∑ j : Fin n, WG.μ j * WG.W i₀ j = 1 - d := by
    have : ∑ j : Fin n, WG.μ j * WG.W i₀ j + ∑ j : Fin n, WG.μ j * (1 - WG.W i₀ j) = 1 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ j : Fin n, (WG.μ j * WG.W i₀ j + WG.μ j * (1 - WG.W i₀ j))
          = ∑ j : Fin n, WG.μ j := Finset.sum_congr rfl fun j _ => by ring
        _ = 1 := WG.hμ_sum
    linarith [hreg i₀]
  have hB_sum_d2 : ∑ j : Fin n, WG.μ j * regB WG i₀ j = d ^ 2 := by
    dsimp only [regB]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ x : Fin n, ∑ j : Fin n, WG.μ j * (WG.μ x * regM WG i₀ x * regM WG j x)
        = ∑ x : Fin n, WG.μ x * regM WG i₀ x * ∑ j : Fin n, WG.μ j * (1 - WG.W x j) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by dsimp only [regM]; rw [WG.hW_symm j x]; ring
      _ = ∑ x : Fin n, WG.μ x * regM WG i₀ x * d := by simp_rw [hreg]
      _ = (∑ x : Fin n, WG.μ x * regM WG i₀ x) * d := (Finset.sum_mul _ _ _).symm
      _ = d ^ 2 := by rw [hreg_M i₀]; ring
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos j)) (WG.hW_nonneg i₀ j)) (hB_nn i₀ j)
  have hT_le_d2 : T ≤ d ^ 2 := by
    rw [← hB_sum_d2]
    refine Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (le_of_lt (WG.hμ_pos j)) (WG.hW_le_one i₀ j)) (hB_nn i₀ j)
  -- Exact identity 1: ∑_j μ_j W_{i₀ j} C_{i₀ j} f_{i₀ j} = D * H + U
  have hLHS_id : ∑ j : Fin n, WG.μ j * WG.W i₀ j * (regC WG d i₀ j * f i₀ j) = D * H + U := by
    dsimp only [regC, D, H, U, regH]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Exact identity 2: ∑_j μ_j W_{i₀ j} R_{i₀ j} = d * H - U
  have hR1_id : ∑ j : Fin n, WG.μ j * WG.W i₀ j * regR WG f i₀ j = d * H - U := by
    dsimp only [regR]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ x : Fin n, ∑ j : Fin n, WG.μ j * WG.W i₀ j * (WG.μ x * WG.W i₀ x * f i₀ x * regM WG j x) =
        WG.μ x * WG.W i₀ x * f i₀ x * (d - regB WG i₀ x) := by
      intro x
      have hfactor : ∀ j : Fin n, WG.μ j * WG.W i₀ j * (WG.μ x * WG.W i₀ x * f i₀ x * regM WG j x) =
          (WG.μ x * WG.W i₀ x * f i₀ x) * (WG.μ j * (1 - regM WG i₀ j) * regM WG x j) := fun j => by
        dsimp only [regM]; rw [WG.hW_symm j x]; ring
      simp_rw [hfactor, ← Finset.mul_sum]
      congr 1
      have hsub : ∑ j : Fin n, WG.μ j * (1 - regM WG i₀ j) * regM WG x j =
          (∑ j : Fin n, WG.μ j * regM WG x j) - (∑ j : Fin n, WG.μ j * regM WG i₀ j * regM WG x j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsub, hreg_M x]; rfl
    simp_rw [hinner]
    dsimp only [H, U, regH]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  -- Exact identity 3: ∑_j μ_j W_{i₀ j} R_{j i₀} = ∑_x μ_x M_{i₀ x} H_x - E
  have hR2_id : ∑ j : Fin n, WG.μ j * WG.W i₀ j * regR WG f j i₀ =
      (∑ x : Fin n, WG.μ x * regM WG i₀ x * regH WG f x) - E := by
    dsimp only [regR]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    dsimp only [E, regH]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by
      dsimp only [regM]; rw [WG.hW_symm j x, hsymm j x]; ring
  have hR2_le : ∑ j : Fin n, WG.μ j * WG.W i₀ j * regR WG f j i₀ ≤ d * H - E := by
    rw [hR2_id]
    have hsum_le : ∑ x : Fin n, WG.μ x * regM WG i₀ x * regH WG f x ≤ d * H := by
      calc ∑ x : Fin n, WG.μ x * regM WG i₀ x * regH WG f x
          ≤ ∑ x : Fin n, WG.μ x * regM WG i₀ x * H :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hi₀_max x (Finset.mem_univ x))
                (mul_nonneg (le_of_lt (WG.hμ_pos x)) (hM_nn i₀ x))
        _ = (∑ x : Fin n, WG.μ x * regM WG i₀ x) * H := (Finset.sum_mul _ _ _).symm
        _ = d * H := by rw [hreg_M i₀]
    linarith
  -- Multiply (6) by μ_j W_{i₀ j} and sum over j: (1 - 3d) * H ≤ ∑ W (G - 3/2 B f) - E / 2
  have hmain_eq : D * H + U =
      (∑ j : Fin n, WG.μ j * WG.W i₀ j * regG WG q i₀ j) +
      ((∑ j : Fin n, WG.μ j * WG.W i₀ j * regR WG f i₀ j) +
       (∑ j : Fin n, WG.μ j * WG.W i₀ j * regR WG f j i₀)) / 2 := by
    rw [← hLHS_id]
    have hpt : ∀ j : Fin n, WG.μ j * WG.W i₀ j * (regC WG d i₀ j * f i₀ j) =
        WG.μ j * WG.W i₀ j * regG WG q i₀ j +
        (WG.μ j * WG.W i₀ j * regR WG f i₀ j + WG.μ j * WG.W i₀ j * regR WG f j i₀) / 2 := by
      intro j
      have hf := hfix i₀ j
      dsimp only [regPhi] at hf
      have hCf : regC WG d i₀ j * f i₀ j = regG WG q i₀ j + (regR WG f i₀ j + regR WG f j i₀) / 2 := by
        rw [hf, mul_div_cancel₀ _ (ne_of_gt (hC_pos i₀ j))]
      rw [hCf]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
  have hmain_ineq : (1 - 3 * d) * H ≤
      (∑ j : Fin n, WG.μ j * WG.W i₀ j * (regG WG q i₀ j - (3 / 2 : ℝ) * regB WG i₀ j * f i₀ j)) - E / 2 := by
    have hsplit : ∑ j : Fin n, WG.μ j * WG.W i₀ j * (regG WG q i₀ j - (3 / 2 : ℝ) * regB WG i₀ j * f i₀ j) =
        (∑ j : Fin n, WG.μ j * WG.W i₀ j * regG WG q i₀ j) - (3 / 2 : ℝ) * U := by
      dsimp only [U]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    dsimp only [D] at hmain_eq
    linarith [hmain_eq, hR1_id, hR2_le, hsplit]
  -- Bound first integral by 2 T - 3 T^2 / ((1 - d) D + T) using G ≤ 2 B and Cauchy-Schwarz
  have hInt1 : ∑ j : Fin n, WG.μ j * WG.W i₀ j * (regG WG q i₀ j - (3 / 2 : ℝ) * regB WG i₀ j * f i₀ j) ≤
      2 * T - 3 * T ^ 2 / ((1 - d) * D + T) := by
    have hpt : ∀ j : Fin n,
        WG.μ j * WG.W i₀ j * (regG WG q i₀ j - (3 / 2 : ℝ) * regB WG i₀ j * f i₀ j) ≤
        WG.μ j * WG.W i₀ j * (2 * regB WG i₀ j - 3 * (regB WG i₀ j) ^ 2 / regC WG d i₀ j) := by
      intro j
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (le_of_lt (WG.hμ_pos j)) (WG.hW_nonneg i₀ j))
      have hG_le : regG WG q i₀ j ≤ 2 * regB WG i₀ j := by
        dsimp only [regG]
        have hBq0 : 0 ≤ regBq WG q i₀ j := Finset.sum_nonneg fun x _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos x)) (hM_nn i₀ x)) (hM_nn j x)) (hq x).1
        nlinarith [(hq i₀).1, (hq j).1, hB_nn i₀ j]
      have hcoef : 0 ≤ 1 - (3 / 2 : ℝ) * regB WG i₀ j / regC WG d i₀ j := by
        have h1 : (3 / 2 : ℝ) * regB WG i₀ j ≤ regC WG d i₀ j := by
          dsimp only [regC]; linarith [hB_le i₀ j]
        have := (div_le_one (hC_pos i₀ j)).mpr h1
        linarith
      have hstep1 : regG WG q i₀ j - (3 / 2 : ℝ) * regB WG i₀ j * f i₀ j ≤
          regG WG q i₀ j * (1 - (3 / 2 : ℝ) * regB WG i₀ j / regC WG d i₀ j) := by
        have h1 := mul_le_mul_of_nonneg_left (hlo2 i₀ j) (by linarith [hB_nn i₀ j] : 0 ≤ (3 / 2 : ℝ) * regB WG i₀ j)
        have h2 : (3 / 2 : ℝ) * regB WG i₀ j * (regG WG q i₀ j / regC WG d i₀ j) =
            regG WG q i₀ j * ((3 / 2 : ℝ) * regB WG i₀ j / regC WG d i₀ j) := by ring
        linarith
      have hstep2 : regG WG q i₀ j * (1 - (3 / 2 : ℝ) * regB WG i₀ j / regC WG d i₀ j) ≤
          2 * regB WG i₀ j * (1 - (3 / 2 : ℝ) * regB WG i₀ j / regC WG d i₀ j) :=
        mul_le_mul_of_nonneg_right hG_le hcoef
      have hring : 2 * regB WG i₀ j * (1 - (3 / 2 : ℝ) * regB WG i₀ j / regC WG d i₀ j) =
          2 * regB WG i₀ j - 3 * (regB WG i₀ j) ^ 2 / regC WG d i₀ j := by ring
      linarith
    -- Cauchy-Schwarz: T^2 ≤ (∑ w_j B^2 / C) * (∑ w_j C) = (∑ w_j B^2 / C) * ((1 - d) D + T)
    have hCS : T ^ 2 ≤
        (∑ j : Fin n, WG.μ j * WG.W i₀ j * ((regB WG i₀ j) ^ 2 / regC WG d i₀ j)) *
        ((1 - d) * D + T) := by
      have hraw := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun j => Real.sqrt (WG.μ j * WG.W i₀ j) * regB WG i₀ j / Real.sqrt (regC WG d i₀ j))
        (fun j => Real.sqrt (WG.μ j * WG.W i₀ j) * Real.sqrt (regC WG d i₀ j))
      have hL : ∑ j : Fin n,
          (Real.sqrt (WG.μ j * WG.W i₀ j) * regB WG i₀ j / Real.sqrt (regC WG d i₀ j)) *
          (Real.sqrt (WG.μ j * WG.W i₀ j) * Real.sqrt (regC WG d i₀ j)) = T := by
        dsimp only [T]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hμW : 0 ≤ WG.μ j * WG.W i₀ j := mul_nonneg (le_of_lt (WG.hμ_pos j)) (WG.hW_nonneg i₀ j)
        have hsqC : Real.sqrt (regC WG d i₀ j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hC_pos i₀ j))
        calc Real.sqrt (WG.μ j * WG.W i₀ j) * regB WG i₀ j / Real.sqrt (regC WG d i₀ j) *
              (Real.sqrt (WG.μ j * WG.W i₀ j) * Real.sqrt (regC WG d i₀ j))
            = (Real.sqrt (WG.μ j * WG.W i₀ j) * Real.sqrt (WG.μ j * WG.W i₀ j)) * regB WG i₀ j *
              (Real.sqrt (regC WG d i₀ j) / Real.sqrt (regC WG d i₀ j)) := by ring
          _ = WG.μ j * WG.W i₀ j * regB WG i₀ j := by
              rw [Real.mul_self_sqrt hμW, div_self hsqC, mul_one]
      have hR1 : ∑ j : Fin n,
          (Real.sqrt (WG.μ j * WG.W i₀ j) * regB WG i₀ j / Real.sqrt (regC WG d i₀ j)) ^ 2 =
          ∑ j : Fin n, WG.μ j * WG.W i₀ j * ((regB WG i₀ j) ^ 2 / regC WG d i₀ j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hμW : 0 ≤ WG.μ j * WG.W i₀ j := mul_nonneg (le_of_lt (WG.hμ_pos j)) (WG.hW_nonneg i₀ j)
        rw [div_pow, mul_pow, Real.sq_sqrt hμW, Real.sq_sqrt (le_of_lt (hC_pos i₀ j))]; ring
      have hR2 : ∑ j : Fin n,
          (Real.sqrt (WG.μ j * WG.W i₀ j) * Real.sqrt (regC WG d i₀ j)) ^ 2 =
          (1 - d) * D + T := by
        have hterm : ∀ j : Fin n, (Real.sqrt (WG.μ j * WG.W i₀ j) * Real.sqrt (regC WG d i₀ j)) ^ 2 =
            WG.μ j * WG.W i₀ j * D + WG.μ j * WG.W i₀ j * regB WG i₀ j := fun j => by
          have hμW : 0 ≤ WG.μ j * WG.W i₀ j := mul_nonneg (le_of_lt (WG.hμ_pos j)) (WG.hW_nonneg i₀ j)
          rw [mul_pow, Real.sq_sqrt hμW, Real.sq_sqrt (le_of_lt (hC_pos i₀ j))]
          dsimp only [regC, D]; ring
        rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, ← Finset.sum_mul, hW_sum]
      rw [hL, hR1, hR2] at hraw; exact hraw
    have hden_pos : 0 < (1 - d) * D + T := by nlinarith
    have hdiv_ge : T ^ 2 / ((1 - d) * D + T) ≤
        ∑ j : Fin n, WG.μ j * WG.W i₀ j * ((regB WG i₀ j) ^ 2 / regC WG d i₀ j) :=
      (div_le_iff₀ hden_pos).mpr hCS
    calc ∑ j : Fin n, WG.μ j * WG.W i₀ j * (regG WG q i₀ j - (3 / 2 : ℝ) * regB WG i₀ j * f i₀ j)
        ≤ ∑ j : Fin n, WG.μ j * WG.W i₀ j * (2 * regB WG i₀ j - 3 * (regB WG i₀ j) ^ 2 / regC WG d i₀ j) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = 2 * T - 3 * ∑ j : Fin n, WG.μ j * WG.W i₀ j * ((regB WG i₀ j) ^ 2 / regC WG d i₀ j) := by
          dsimp only [T]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 2 * T - 3 * T ^ 2 / ((1 - d) * D + T) := by
          have : 3 * (T ^ 2 / ((1 - d) * D + T)) = 3 * T ^ 2 / ((1 - d) * D + T) := by ring
          linarith
  -- Lower bound E / 2 ≥ (854/1000) / (1 - d) * (T^2 / (1 - d) - d * (d^2 - T))
  have hE_ge : (854 / 1000 : ℝ) / (1 - d) * (T ^ 2 / (1 - d) - d * (d ^ 2 - T)) ≤ E / 2 := by
    have hq_lt : (1629 / 500 : ℝ) * d ^ 2 / (1 - 4 * d) < 146 / 1000 := reg_qstar_lt hd0 hd
    have hf_lo : ∀ j x, 2 * (854 / 1000 : ℝ) / (1 - d) * regB WG j x ≤ f j x := by
      intro j x
      calc 2 * (854 / 1000 : ℝ) / (1 - d) * regB WG j x
          = (2 * (854 / 1000 : ℝ) * regB WG j x) / (1 - d) := by ring
        _ ≤ (2 * (1 - (1629 / 500 : ℝ) * d ^ 2 / (1 - 4 * d)) * regB WG j x) / (1 - d) :=
            div_le_div_of_nonneg_right (by nlinarith [hB_nn j x]) (le_of_lt h1md_pos)
        _ ≤ (2 * (1 - (1629 / 500 : ℝ) * d ^ 2 / (1 - 4 * d)) * regB WG j x) / regC WG d j x :=
            div_le_div_of_nonneg_left (by nlinarith [hB_nn j x]) (hC_pos j x) (hC_le j x)
        _ ≤ f j x := hlo1 j x
    have hE_step1 : (854 / 1000 : ℝ) / (1 - d) *
        (∑ x : Fin n, ∑ j : Fin n, WG.μ x * WG.μ j * regM WG i₀ x * regM WG i₀ j * WG.W j x * regB WG j x) ≤
        E / 2 := by
      have hmul : (2 * (854 / 1000 : ℝ) / (1 - d)) *
          (∑ x : Fin n, ∑ j : Fin n, WG.μ x * WG.μ j * regM WG i₀ x * regM WG i₀ j * WG.W j x * regB WG j x) ≤ E := by
        dsimp only [E]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hnn : 0 ≤ WG.μ x * WG.μ j * regM WG i₀ x * regM WG i₀ j * WG.W j x :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos x)) (le_of_lt (WG.hμ_pos j)))
            (hM_nn i₀ x)) (hM_nn i₀ j)) (WG.hW_nonneg j x)
        have := mul_le_mul_of_nonneg_left (hf_lo j x) hnn
        linarith
      have hhalf : (854 / 1000 : ℝ) / (1 - d) *
          (∑ x : Fin n, ∑ j : Fin n, WG.μ x * WG.μ j * regM WG i₀ x * regM WG i₀ j * WG.W j x * regB WG j x) =
          (2 * (854 / 1000 : ℝ) / (1 - d) *
            (∑ x : Fin n, ∑ j : Fin n, WG.μ x * WG.μ j * regM WG i₀ x * regM WG i₀ j * WG.W j x * regB WG j x)) / 2 := by
        ring
      linarith
    -- Expand W_{jx} = 1 - M_{jx}: four-cycle term minus triangle term
    have h4cyc : T ^ 2 / (1 - d) ≤
        ∑ x : Fin n, ∑ j : Fin n, WG.μ x * WG.μ j * regM WG i₀ x * regM WG i₀ j * regB WG j x := by
      have hid : ∑ x : Fin n, ∑ j : Fin n, WG.μ x * WG.μ j * regM WG i₀ x * regM WG i₀ j * regB WG j x =
          ∑ y : Fin n, WG.μ y * (regB WG i₀ y) ^ 2 := by
        dsimp only [regB]
        calc ∑ x : Fin n, ∑ j : Fin n, WG.μ x * WG.μ j * regM WG i₀ x * regM WG i₀ j *
              ∑ y : Fin n, WG.μ y * regM WG j y * regM WG x y
            = ∑ x : Fin n, ∑ j : Fin n, ∑ y : Fin n,
                WG.μ y * (WG.μ x * regM WG i₀ x * regM WG y x) * (WG.μ j * regM WG i₀ j * regM WG y j) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by
                dsimp only [regM]; rw [WG.hW_symm j y, WG.hW_symm x y]; ring
          _ = ∑ y : Fin n, ∑ x : Fin n, ∑ j : Fin n,
                WG.μ y * (WG.μ x * regM WG i₀ x * regM WG y x) * (WG.μ j * regM WG i₀ j * regM WG y j) := by
              trans (∑ x : Fin n, ∑ y : Fin n, ∑ j : Fin n,
                WG.μ y * (WG.μ x * regM WG i₀ x * regM WG y x) * (WG.μ j * regM WG i₀ j * regM WG y j))
              · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
              · exact Finset.sum_comm
          _ = ∑ y : Fin n, WG.μ y * (∑ x : Fin n, WG.μ x * regM WG i₀ x * regM WG y x) ^ 2 := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
      rw [hid]
      have hCS_4 : T ^ 2 ≤ (1 - d) * ∑ y : Fin n, WG.μ y * (regB WG i₀ y) ^ 2 := by
        have hraw := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun y => Real.sqrt (WG.μ y * WG.W i₀ y))
          (fun y => Real.sqrt (WG.μ y * WG.W i₀ y) * regB WG i₀ y)
        have hL : ∑ y : Fin n, Real.sqrt (WG.μ y * WG.W i₀ y) *
            (Real.sqrt (WG.μ y * WG.W i₀ y) * regB WG i₀ y) = T := by
          dsimp only [T]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hnn : 0 ≤ WG.μ y * WG.W i₀ y := mul_nonneg (le_of_lt (WG.hμ_pos y)) (WG.hW_nonneg i₀ y)
          rw [← mul_assoc, Real.mul_self_sqrt hnn]
        have hR1 : ∑ y : Fin n, (Real.sqrt (WG.μ y * WG.W i₀ y)) ^ 2 = 1 - d := by
          rw [← hW_sum]
          refine Finset.sum_congr rfl fun y _ =>
            Real.sq_sqrt (mul_nonneg (le_of_lt (WG.hμ_pos y)) (WG.hW_nonneg i₀ y))
        have hR2 : ∑ y : Fin n, (Real.sqrt (WG.μ y * WG.W i₀ y) * regB WG i₀ y) ^ 2 ≤
            ∑ y : Fin n, WG.μ y * (regB WG i₀ y) ^ 2 := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hnn : 0 ≤ WG.μ y * WG.W i₀ y := mul_nonneg (le_of_lt (WG.hμ_pos y)) (WG.hW_nonneg i₀ y)
          rw [mul_pow, Real.sq_sqrt hnn]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (le_of_lt (WG.hμ_pos y)) (WG.hW_le_one i₀ y)) (sq_nonneg _)
        rw [hL, hR1] at hraw
        exact le_trans hraw (mul_le_mul_of_nonneg_left hR2 (le_of_lt h1md_pos))
      exact (div_le_iff₀ h1md_pos).mpr (by linarith)
    have htri : ∑ x : Fin n, ∑ j : Fin n, WG.μ x * WG.μ j * regM WG i₀ x * regM WG i₀ j * regM WG j x * regB WG j x ≤
        d * (d ^ 2 - T) := by
      calc ∑ x : Fin n, ∑ j : Fin n, WG.μ x * WG.μ j * regM WG i₀ x * regM WG i₀ j * regM WG j x * regB WG j x
          ≤ ∑ x : Fin n, ∑ j : Fin n, WG.μ x * WG.μ j * regM WG i₀ x * regM WG i₀ j * regM WG j x * d :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hB_le j x)
                (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos x)) (le_of_lt (WG.hμ_pos j)))
                  (hM_nn i₀ x)) (hM_nn i₀ j)) (hM_nn j x))
        _ = d * ∑ j : Fin n, WG.μ j * regM WG i₀ j * regB WG i₀ j := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [regB]; rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
        _ = d * (d ^ 2 - T) := by
            congr 1
            have : ∑ j : Fin n, WG.μ j * regM WG i₀ j * regB WG i₀ j + T = ∑ j : Fin n, WG.μ j * regB WG i₀ j := by
              dsimp only [T]; rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by dsimp only [regM]; ring
            linarith [hB_sum_d2]
    have hsplitW :
        ∑ x : Fin n, ∑ j : Fin n, WG.μ x * WG.μ j * regM WG i₀ x * regM WG i₀ j * WG.W j x * regB WG j x =
        (∑ x : Fin n, ∑ j : Fin n, WG.μ x * WG.μ j * regM WG i₀ x * regM WG i₀ j * regB WG j x) -
        (∑ x : Fin n, ∑ j : Fin n, WG.μ x * WG.μ j * regM WG i₀ x * regM WG i₀ j * regM WG j x * regB WG j x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [regM]; ring
    have hfac_pos : 0 ≤ (854 / 1000 : ℝ) / (1 - d) := by positivity
    have hdiff_ge : T ^ 2 / (1 - d) - d * (d ^ 2 - T) ≤
        ∑ x : Fin n, ∑ j : Fin n, WG.μ x * WG.μ j * regM WG i₀ x * regM WG i₀ j * WG.W j x * regB WG j x := by
      rw [hsplitW]; linarith [h4cyc, htri]
    have hcomb := mul_le_mul_of_nonneg_left hdiff_ge hfac_pos
    exact le_trans hcomb hE_step1
  -- Combine with pure algebraic bound `reg_rhs_le_Hstar`!
  have hfinal := reg_rhs_le_Hstar hd0 hd hT_nn hT_le_d2
  have h1m3H : (1 - 3 * d) * H ≤ (1 - 3 * d) * ((1629 / 500 : ℝ) * d ^ 2) := by
    dsimp only [D] at hInt1; linarith [hmain_ineq, hInt1, hE_ge, hfinal]
  exact le_of_mul_le_mul_left h1m3H h1m3d_pos

/-- **Section 5 Regular Weighted $K_4$ Theorem**: assuming `hDP : P_prop 3 (1 / 4)` explicitly
(ZERO axioms!), every finite weighted graph with constant row deficit `d ≤ 1401 / 10000` admits a
weighted fractional $K_4$-decomposition. -/
theorem regular_k4_weighted {n : ℕ} (WG : WeightedGraph (Fin n)) {d : ℝ}
    (hd : d ≤ 1401 / 10000)
    (hreg : ∀ i, ∑ j : Fin n, WG.μ j * (1 - WG.W i j) = d)
    (hDP : P_prop 3 (1 / 4)) :
    HasWeightedDecomp WG 4 := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨fun _ => 0, fun _ => le_refl 0, fun _ h => absurd rfl h, fun u => Fin.elim0 u⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  -- Automatically 0 < d since W_{00} = 0 and μ_0 > 0
  have hd0 : 0 < d := by
    have h0 := hreg ⟨0, hn_pos⟩
    have hle : WG.μ ⟨0, hn_pos⟩ * (1 - WG.W ⟨0, hn_pos⟩ ⟨0, hn_pos⟩) ≤
        ∑ j : Fin n, WG.μ j * (1 - WG.W ⟨0, hn_pos⟩ j) :=
      Finset.single_le_sum (f := fun j => WG.μ j * (1 - WG.W ⟨0, hn_pos⟩ j))
        (fun j _ => mul_nonneg (le_of_lt (WG.hμ_pos j)) (by linarith [WG.hW_le_one ⟨0, hn_pos⟩ j]))
        (Finset.mem_univ (⟨0, hn_pos⟩ : Fin n))
    rw [WG.hW_diag, sub_zero, mul_one] at hle
    linarith [WG.hμ_pos ⟨0, hn_pos⟩]
  set D : ℝ := 1 - 2 * d
  set Hstar : ℝ := (1629 / 500 : ℝ) * d ^ 2
  set qstar : ℝ := Hstar / (1 - 4 * d)
  have hD_pos : 0 < D := by dsimp only [D]; linarith
  have h1md_pos : 0 < 1 - d := by linarith
  have h1m4d_pos : 0 < 1 - 4 * d := by linarith
  have hHstar_nn : 0 ≤ Hstar := by dsimp only [Hstar]; positivity
  have hqstar_nn : 0 ≤ qstar := div_nonneg hHstar_nn (le_of_lt h1m4d_pos)
  have hqstar_lt : qstar < 146 / 1000 := reg_qstar_lt hd0 hd
  have hM_nn : ∀ i j, 0 ≤ regM WG i j := fun i j => by dsimp only [regM]; linarith [WG.hW_le_one i j]
  have hreg_M : ∀ i, ∑ j : Fin n, WG.μ j * regM WG i j = d := hreg
  -- Step 1: Obtain canonical solver `sol` for linear system `(6)`
  rcases regular_linear_system_solver WG hd0 hd hreg with ⟨sol, hsol_prop, hsol_anti, hsol_lip⟩
  -- Step 2: Row balancing map Ψ q i = (2 Q_i + H_* - H_i(sol q)) / D
  let Psi : (Fin n → ℝ) → (Fin n → ℝ) := fun q i =>
    (2 * regQ WG q i + Hstar - regH WG (sol q) i) / D
  have hPsi_maps : ∀ q, (∀ i, 0 ≤ q i ∧ q i ≤ qstar) → ∀ i, 0 ≤ Psi q i ∧ Psi q i ≤ qstar := by
    intro q hq i
    rcases hsol_prop q hq with ⟨hfix, hsymm, hlo1, hlo2, hbd⟩
    have hH_le : regH WG (sol q) i ≤ Hstar :=
      regular_row_sum_bound WG hd0 hd hreg q hq (sol q) hfix hsymm hlo1 hlo2 (fun u v => (hbd u v).1) i
    have hH_nn : 0 ≤ regH WG (sol q) i := Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos j)) (WG.hW_nonneg i j)) (hbd i j).1
    have hQ_nn : 0 ≤ regQ WG q i := Finset.sum_nonneg fun x _ =>
      mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos x)) (hM_nn i x)) (hq x).1
    have hQ_le : regQ WG q i ≤ d * qstar := by
      calc regQ WG q i ≤ ∑ x : Fin n, WG.μ x * regM WG i x * qstar :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hq x).2 (mul_nonneg (le_of_lt (WG.hμ_pos x)) (hM_nn i x))
        _ = d * qstar := by rw [← Finset.sum_mul, hreg_M i]
    dsimp only [Psi]
    constructor
    · exact div_nonneg (by linarith) (le_of_lt hD_pos)
    · rw [div_le_iff₀ hD_pos]
      have hid : 2 * d * qstar + Hstar = qstar * D := by
        have hne : 1 - 4 * d ≠ 0 := ne_of_gt h1m4d_pos
        dsimp only [qstar, D]
        rw [div_mul_eq_mul_div, eq_div_iff hne]
        calc (2 * d * (Hstar / (1 - 4 * d)) + Hstar) * (1 - 4 * d)
            = 2 * d * (Hstar / (1 - 4 * d) * (1 - 4 * d)) + Hstar * (1 - 4 * d) := by ring
          _ = 2 * d * Hstar + Hstar * (1 - 4 * d) := by rw [div_mul_cancel₀ _ hne]
          _ = Hstar * (1 - 2 * d) := by ring
      linarith
  have hPsi_mono : ∀ q₁ q₂, (∀ i, 0 ≤ q₁ i ∧ q₁ i ≤ qstar) → (∀ i, 0 ≤ q₂ i ∧ q₂ i ≤ qstar) →
      (∀ i, q₁ i ≤ q₂ i) → ∀ i, Psi q₁ i ≤ Psi q₂ i := by
    intro q₁ q₂ hq₁ hq₂ hle i
    dsimp only [Psi]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hD_pos)
    have hQ_le : regQ WG q₁ i ≤ regQ WG q₂ i := Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hle x) (mul_nonneg (le_of_lt (WG.hμ_pos x)) (hM_nn i x))
    have hH_anti : regH WG (sol q₂) i ≤ regH WG (sol q₁) i := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hsol_anti q₁ q₂ hq₁ hq₂ hle i j)
        (mul_nonneg (le_of_lt (WG.hμ_pos j)) (WG.hW_nonneg i j))
    linarith
  -- Iterate Ψ from 0 monotonically to fixed point q^* ∈ [0, q_*]^n
  let qseq : ℕ → Fin n → ℝ := fun k => Psi^[k] (fun _ => 0)
  have hqseq_bd : ∀ k i, 0 ≤ qseq k i ∧ qseq k i ≤ qstar := by
    intro k
    induction k with
    | zero => intro i; exact ⟨le_refl 0, hqstar_nn⟩
    | succ k ih =>
      intro i
      simpa only [qseq, Function.iterate_succ_apply'] using hPsi_maps (qseq k) ih i
  have hqseq_mono : ∀ k i, qseq k i ≤ qseq (k + 1) i := by
    intro k
    induction k with
    | zero => intro i; exact (hqseq_bd 1 i).1
    | succ k ih =>
      intro i
      have := hPsi_mono (qseq k) (qseq (k + 1)) (hqseq_bd k) (hqseq_bd (k + 1)) ih i
      simpa only [qseq, Function.iterate_succ_apply'] using this
  let q : Fin n → ℝ := fun i => ⨆ k : ℕ, qseq k i
  have hq_bd : ∀ i, 0 ≤ q i ∧ q i ≤ qstar := fun i =>
    ⟨le_ciSup_of_le ⟨qstar, by rintro _ ⟨k, rfl⟩; exact (hqseq_bd k i).2⟩ 0 (le_refl 0),
     ciSup_le fun k => (hqseq_bd k i).2⟩
  have hq_tendsto : ∀ i, Tendsto (fun k => qseq k i) atTop (nhds (q i)) := fun i =>
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k => hqseq_mono k i)
      ⟨qstar, by rintro _ ⟨k, rfl⟩; exact (hqseq_bd k i).2⟩
  -- Continuity of Ψ gives q = Ψ q!
  have hq_fix : ∀ i, q i = Psi q i := by
    intro i
    have h1 : Tendsto (fun k => qseq (k + 1) i) atTop (nhds (q i)) :=
      (hq_tendsto i).comp (tendsto_add_atTop_nat 1)
    -- Show Psi (qseq k) i → Psi q i via Lipschitz bound on sol
    have h2 : Tendsto (fun k => Psi (qseq k) i) atTop (nhds (Psi q i)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let K : ℝ := (2 * d + 2 * d / (1 - 3 * d)) / D + 1
      have hK_pos : 0 < K := by
        have h1m3d : 0 < 1 - 3 * d := by linarith
        dsimp only [K]; positivity
      have hN_each : ∀ u : Fin n, ∃ N : ℕ, ∀ k ≥ N, |qseq k u - q u| < ε / K := fun u => by
        have ht := Metric.tendsto_atTop.mp (hq_tendsto u) (ε / K) (div_pos hε hK_pos)
        rcases ht with ⟨N, hN⟩
        exact ⟨N, fun k hk => by simpa [Real.dist_eq] using hN k hk⟩
      choose N_fn hN_fn using hN_each
      refine ⟨Finset.univ.sup N_fn, fun k hk => ?_⟩
      let δ : ℝ := ε / K
      have hδ_all : ∀ u, |qseq k u - q u| ≤ δ := fun u =>
        le_of_lt (hN_fn u k (le_trans (Finset.le_sup (Finset.mem_univ u)) hk))
      have hQ_diff : |regQ WG (qseq k) i - regQ WG q i| ≤ d * δ := by
        dsimp only [regQ]
        rw [← Finset.sum_sub_distrib]
        calc |∑ x : Fin n, (WG.μ x * regM WG i x * qseq k x - WG.μ x * regM WG i x * q x)|
            ≤ ∑ x : Fin n, |WG.μ x * regM WG i x * qseq k x - WG.μ x * regM WG i x * q x| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x : Fin n, WG.μ x * regM WG i x * δ := Finset.sum_le_sum fun x _ => by
              have hnn := mul_nonneg (le_of_lt (WG.hμ_pos x)) (hM_nn i x)
              rw [show WG.μ x * regM WG i x * qseq k x - WG.μ x * regM WG i x * q x =
                  (WG.μ x * regM WG i x) * (qseq k x - q x) by ring, abs_mul, abs_of_nonneg hnn]
              exact mul_le_mul_of_nonneg_left (hδ_all x) hnn
          _ = d * δ := by rw [← Finset.sum_mul, hreg_M i]
      have hH_diff : |regH WG (sol (qseq k)) i - regH WG (sol q) i| ≤ (2 * d / (1 - 3 * d)) * δ := by
        have hsol_d := hsol_lip (qseq k) q δ (hqseq_bd k) hq_bd hδ_all
        dsimp only [regH]
        rw [← Finset.sum_sub_distrib]
        calc |∑ j : Fin n, (WG.μ j * WG.W i j * sol (qseq k) i j - WG.μ j * WG.W i j * sol q i j)|
            ≤ ∑ j : Fin n, |WG.μ j * WG.W i j * sol (qseq k) i j - WG.μ j * WG.W i j * sol q i j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin n, WG.μ j * ((2 * d / (1 - 3 * d)) * δ) := Finset.sum_le_sum fun j _ => by
              have hnn := mul_nonneg (le_of_lt (WG.hμ_pos j)) (WG.hW_nonneg i j)
              rw [show WG.μ j * WG.W i j * sol (qseq k) i j - WG.μ j * WG.W i j * sol q i j =
                  (WG.μ j * WG.W i j) * (sol (qseq k) i j - sol q i j) by ring, abs_mul, abs_of_nonneg hnn]
              have hLip_nn : 0 ≤ (2 * d / (1 - 3 * d)) * δ := by
                have h1m3d : 0 < 1 - 3 * d := by linarith
                have hδ0 : 0 ≤ δ := le_of_lt (div_pos hε hK_pos)
                positivity
              exact le_trans (mul_le_mul_of_nonneg_left (hsol_d i j) hnn)
                (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (le_of_lt (WG.hμ_pos j)) (WG.hW_le_one i j)) hLip_nn)
          _ = (2 * d / (1 - 3 * d)) * δ := by rw [← Finset.sum_mul, WG.hμ_sum, one_mul]
      rw [Real.dist_eq]
      dsimp only [Psi]
      rw [← sub_div, abs_div, abs_of_pos hD_pos]
      have hnum : |2 * regQ WG (qseq k) i + Hstar - regH WG (sol (qseq k)) i -
          (2 * regQ WG q i + Hstar - regH WG (sol q) i)| ≤ (2 * d + 2 * d / (1 - 3 * d)) * δ := by
        have hre : 2 * regQ WG (qseq k) i + Hstar - regH WG (sol (qseq k)) i -
            (2 * regQ WG q i + Hstar - regH WG (sol q) i) =
            2 * (regQ WG (qseq k) i - regQ WG q i) - (regH WG (sol (qseq k)) i - regH WG (sol q) i) := by ring
        rw [hre]
        have htri := abs_sub (2 * (regQ WG (qseq k) i - regQ WG q i))
          (regH WG (sol (qseq k)) i - regH WG (sol q) i)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
        linarith
      calc |2 * regQ WG (qseq k) i + Hstar - regH WG (sol (qseq k)) i -
            (2 * regQ WG q i + Hstar - regH WG (sol q) i)| / D
          ≤ ((2 * d + 2 * d / (1 - 3 * d)) * δ) / D := div_le_div_of_nonneg_right hnum (le_of_lt hD_pos)
        _ = ((2 * d + 2 * d / (1 - 3 * d)) / D) * (ε / K) := by ring
        _ < K * (ε / K) := by
            have hlt : (2 * d + 2 * d / (1 - 3 * d)) / D < K := by dsimp only [K]; linarith
            exact mul_lt_mul_of_pos_right hlt (div_pos hε hK_pos)
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hK_pos)
    have hEq : (fun k => qseq (k + 1) i) = (fun k => Psi (qseq k) i) := funext fun k => by
      dsimp only [qseq]; rw [Function.iterate_succ_apply']
    rw [hEq] at h1
    exact tendsto_nhds_unique h1 h2
  -- Step 3: Set f = sol q, λ_i = 1 - q_i, apply hDP : P_prop 3 (1/4) to every root link w
  let f : Fin n → Fin n → ℝ := sol q
  rcases hsol_prop q hq_bd with ⟨hf_fix, hf_symm, hf_lo1, hf_lo2, hf_bd⟩
  have hH_le : ∀ i, regH WG f i ≤ Hstar :=
    regular_row_sum_bound WG hd0 hd hreg q hq_bd f hf_fix hf_symm hf_lo1 hf_lo2 (fun u v => (hf_bd u v).1)
  let lam : Fin n → ℝ := fun i => 1 - q i
  have hlam_ge : ∀ i, 1 - qstar ≤ lam i := fun i => by dsimp only [lam]; linarith [(hq_bd i).2]
  have hlam_pos : ∀ i, 0 < lam i := fun i => by linarith [hlam_ge i, hqstar_lt]
  have hf_le_lam : ∀ i j w, f i j ≤ lam w := fun i j w => by
    have h1 := (hf_bd i j).2
    have h2 := reg_upper_lt_one_sub_qstar hd0 hd
    have h3 := hlam_ge w
    dsimp only [qstar, Hstar] at h3; linarith
  -- Root link decomposition for every w : Fin n
  have hlink_ex : ∀ w : Fin n, ∃ gw : Finset (Fin n) → ℝ,
      (∀ Q, 0 ≤ gw Q) ∧
      (∀ Q, gw Q ≠ 0 → IsSupportClique WG.W 4 Q) ∧
      (∀ i j : Fin n, i ≠ j →
        ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Fin n) => i ∈ Q ∧ j ∈ Q), gw Q =
        WG.μ w *
          ((if i ≠ w ∧ j ≠ w then
              WG.μ i * WG.μ j * WG.W w i * WG.W w j * WG.W i j * (lam w - f i j)
            else 0) +
           (if i = w then
              (1 / 2 : ℝ) * WG.μ j * WG.W w j *
                ∑ x : Fin n, WG.μ x * WG.W w x * WG.W j x * (lam w - f j x)
            else 0) +
           (if j = w then
              (1 / 2 : ℝ) * WG.μ i * WG.W w i *
                ∑ x : Fin n, WG.μ x * WG.W w x * WG.W i x * (lam w - f i x)
            else 0))) := by
    intro w
    let Lw := { i : Fin n // 0 < WG.μ i * WG.W w i }
    have hsum_Lw : ∀ φ : Fin n → ℝ, ∑ i : Lw, φ i.1 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < WG.μ i * WG.W w i), φ i :=
      fun φ => (Finset.sum_subtype (Finset.univ.filter (fun i : Fin n => 0 < WG.μ i * WG.W w i))
        (fun _ => by simp) φ).symm
    have hNw_eq : ∑ i : Fin n, WG.μ i * WG.W w i = 1 - d := by
      have : ∑ i : Fin n, WG.μ i * WG.W w i + ∑ i : Fin n, WG.μ i * (1 - WG.W w i) = 1 := by
        rw [← Finset.sum_add_distrib]
        calc ∑ i : Fin n, (WG.μ i * WG.W w i + WG.μ i * (1 - WG.W w i))
            = ∑ i : Fin n, WG.μ i := Finset.sum_congr rfl fun i _ => by ring
          _ = 1 := WG.hμ_sum
      linarith [hreg w]
    have hsum_sub : ∑ i : Lw, WG.μ i.1 * WG.W w i.1 = 1 - d := by
      rw [hsum_Lw (fun i => WG.μ i * WG.W w i), ← hNw_eq]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (mul_nonneg (le_of_lt (WG.hμ_pos i)) (WG.hW_nonneg w i))
    let WGw : WeightedGraph Lw := {
      μ := fun i => (WG.μ i.1 * WG.W w i.1) / (1 - d)
      W := fun i j => WG.W i.1 j.1 * (1 - f i.1 j.1 / lam w)
      hμ_pos := fun i => div_pos i.2 h1md_pos
      hμ_sum := by rw [← Finset.sum_div, hsum_sub, div_self (ne_of_gt h1md_pos)]
      hW_symm := fun i j => by dsimp only [f]; rw [WG.hW_symm i.1 j.1, hf_symm i.1 j.1]
      hW_diag := fun i => by rw [WG.hW_diag i.1, zero_mul]
      hW_nonneg := fun i j => mul_nonneg (WG.hW_nonneg i.1 j.1)
        (by have := (div_le_one (hlam_pos w)).mpr (hf_le_lam i.1 j.1 w); linarith)
      hW_le_one := fun i j => by
        have h1 : 0 ≤ 1 - f i.1 j.1 / lam w := by
          have := (div_le_one (hlam_pos w)).mpr (hf_le_lam i.1 j.1 w); linarith
        have h2 : 1 - f i.1 j.1 / lam w ≤ 1 := by
          have := div_nonneg (hf_bd i.1 j.1).1 (le_of_lt (hlam_pos w)); linarith
        exact le_trans (mul_le_of_le_one_right (WG.hW_nonneg i.1 j.1) h2) (WG.hW_le_one i.1 j.1)
    }
    have hdef_w : HasDeficitAtMost WGw (1 / 4) := by
      intro i
      have h1 : ∑ j : Lw, WGw.μ j * (1 - WGw.W i j) ≤ (d + Hstar / (1 - qstar)) / (1 - d) := by
        have hrew : ∑ j : Lw, WGw.μ j * (1 - WGw.W i j) =
            (∑ j : Lw, (WG.μ j.1 * WG.W w j.1) * (1 - WG.W i.1 j.1 * (1 - f i.1 j.1 / lam w))) / (1 - d) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by dsimp only [WGw]; ring
        rw [hrew]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt h1md_pos)
        rw [hsum_Lw (fun j => (WG.μ j * WG.W w j) * (1 - WG.W i.1 j * (1 - f i.1 j / lam w)))]
        calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => 0 < WG.μ j * WG.W w j),
                (WG.μ j * WG.W w j) * (1 - WG.W i.1 j * (1 - f i.1 j / lam w))
            ≤ ∑ j : Fin n, (WG.μ j * WG.W w j) * (1 - WG.W i.1 j * (1 - f i.1 j / lam w)) :=
              Finset.sum_le_univ_sum_of_nonneg fun j => by
                have h1 := mul_nonneg (le_of_lt (WG.hμ_pos j)) (WG.hW_nonneg w j)
                have h2 : 0 ≤ 1 - f i.1 j / lam w := by
                  have := (div_le_one (hlam_pos w)).mpr (hf_le_lam i.1 j w); linarith
                have h3 : 1 - f i.1 j / lam w ≤ 1 := by
                  have := div_nonneg (hf_bd i.1 j).1 (le_of_lt (hlam_pos w)); linarith
                have h4 : WG.W i.1 j * (1 - f i.1 j / lam w) ≤ 1 :=
                  le_trans (mul_le_of_le_one_right (WG.hW_nonneg i.1 j) h3) (WG.hW_le_one i.1 j)
                exact mul_nonneg h1 (by linarith)
          _ ≤ ∑ j : Fin n, WG.μ j * ((1 - WG.W i.1 j) + WG.W i.1 j * (f i.1 j / lam w)) :=
              Finset.sum_le_sum fun j _ => by
                have hEq : 1 - WG.W i.1 j * (1 - f i.1 j / lam w) =
                    (1 - WG.W i.1 j) + WG.W i.1 j * (f i.1 j / lam w) := by ring
                rw [hEq]
                have hnn : 0 ≤ (1 - WG.W i.1 j) + WG.W i.1 j * (f i.1 j / lam w) :=
                  add_nonneg (by linarith [WG.hW_le_one i.1 j])
                    (mul_nonneg (WG.hW_nonneg i.1 j) (div_nonneg (hf_bd i.1 j).1 (le_of_lt (hlam_pos w))))
                exact mul_le_mul_of_nonneg_right
                  (mul_le_of_le_one_right (le_of_lt (WG.hμ_pos j)) (WG.hW_le_one w j)) hnn
          _ = d + regH WG f i.1 / lam w := by
              have hsplit : ∑ j : Fin n, WG.μ j * ((1 - WG.W i.1 j) + WG.W i.1 j * (f i.1 j / lam w)) =
                  (∑ j : Fin n, WG.μ j * (1 - WG.W i.1 j)) +
                  (∑ j : Fin n, WG.μ j * WG.W i.1 j * f i.1 j) / lam w := by
                rw [Finset.sum_div, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => by ring
              rw [hsplit, hreg i.1]; rfl
          _ ≤ d + Hstar / (1 - qstar) := by
              have hstep : regH WG f i.1 / lam w ≤ Hstar / (1 - qstar) := by
                calc regH WG f i.1 / lam w ≤ Hstar / lam w :=
                      div_le_div_of_nonneg_right (hH_le i.1) (le_of_lt (hlam_pos w))
                  _ ≤ Hstar / (1 - qstar) :=
                      div_le_div_of_nonneg_left hHstar_nn (by linarith : 0 < 1 - qstar) (hlam_ge w)
              linarith
      exact le_trans h1 (reg_link_deficit_le_quarter hd0 hd)
    -- Apply hDP : P_prop 3 (1/4) to WGw
    rcases hasWeightedDecomp_of_P_prop hDP hdef_w with ⟨ww, hww0, hww_supp, hww_cov⟩
    let lift : Finset Lw → Finset (Fin n) := fun Q' => insert w (Q'.image Subtype.val)
    have hlift_not_mem : ∀ Q' : Finset Lw, w ∉ Q'.image Subtype.val := fun Q' hm => by
      rcases Finset.mem_image.mp hm with ⟨x, _, hxw⟩
      have hx := x.2; rw [hxw, WG.hW_diag, mul_zero] at hx; exact lt_irrefl 0 hx
    let gw : Finset (Fin n) → ℝ := fun Q =>
      ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset Lw => lift Q' = Q),
        WG.μ w * lam w * (1 - d) ^ 2 * ww Q'
    refine ⟨gw, ?_, ?_, ?_⟩
    · intro Q
      exact Finset.sum_nonneg fun Q' _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos w)) (le_of_lt (hlam_pos w)))
          (sq_nonneg _)) (hww0 Q')
    · intro Q hne
      rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨Q', hQ'm, htne⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ'm
      have hww_ne : ww Q' ≠ 0 := fun h => htne (by simp [h])
      have hcl' := hww_supp Q' hww_ne
      rw [← hQ'm]
      refine ⟨?_, ?_⟩
      · dsimp only [lift]
        rw [Finset.card_insert_of_notMem (hlift_not_mem Q'),
            Finset.card_image_of_injective _ Subtype.val_injective, hcl'.1]
      · intro u hu v hv huv
        dsimp only [lift] at hu hv
        rw [Finset.mem_insert] at hu hv
        rcases hu with rfl | hu' <;> rcases hv with rfl | hv'
        · exact absurd rfl huv
        · rcases Finset.mem_image.mp hv' with ⟨y, _, rfl⟩
          have hy := y.2
          by_contra h0; have : WG.W u y.1 = 0 := le_antisymm (not_lt.mp h0) (WG.hW_nonneg u y.1)
          rw [this, mul_zero] at hy; exact lt_irrefl 0 hy
        · rcases Finset.mem_image.mp hu' with ⟨x, _, rfl⟩
          have hx := x.2; rw [WG.hW_symm x.1 v]
          by_contra h0; have : WG.W v x.1 = 0 := le_antisymm (not_lt.mp h0) (WG.hW_nonneg v x.1)
          rw [this, mul_zero] at hx; exact lt_irrefl 0 hx
        · rcases Finset.mem_image.mp hu' with ⟨x, hxQ', rfl⟩
          rcases Finset.mem_image.mp hv' with ⟨y, hyQ', rfl⟩
          have hpos := hcl'.2 x hxQ' y hyQ' (fun h => huv (congr_arg Subtype.val h))
          dsimp only [WGw] at hpos
          by_contra h0; have : WG.W x.1 y.1 = 0 := le_antisymm (not_lt.mp h0) (WG.hW_nonneg x.1 y.1)
          rw [this, zero_mul] at hpos; exact lt_irrefl 0 hpos
    · intro i j hij
      have hsum_g :
          ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Fin n) => i ∈ Q ∧ j ∈ Q), gw Q =
          WG.μ w * lam w * (1 - d) ^ 2 *
            ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset Lw => i ∈ lift Q' ∧ j ∈ lift Q'), ww Q' := by
        dsimp only [gw]
        rw [← Finset.sum_biUnion]
        · rw [← Finset.mul_sum]; congr 1
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext Q'
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, h, heq⟩ => heq ▸ h, fun h => ⟨lift Q', h, rfl⟩⟩
        · intro Q₁ _ Q₂ _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]; intro Q' h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
      rw [hsum_g]
      have h1md_ne : 1 - d ≠ 0 := ne_of_gt h1md_pos
      have hlam_ne : lam w ≠ 0 := ne_of_gt (hlam_pos w)
      -- Helper for a single vertex v' ∈ Lw: ∑_{v' ∈ Q'} ww Q' = (1/2) ∑_{x' ∈ Lw} μ_{v'} μ_{x'} W_{v' x'}
      have hdeg_link : ∀ v' : Lw,
          lam w * (1 - d) ^ 2 * ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset Lw => v' ∈ Q'), ww Q' =
          (1 / 2 : ℝ) * WG.μ v'.1 * WG.W w v'.1 *
            ∑ x : Fin n, WG.μ x * WG.W w x * WG.W v'.1 x * (lam w - f v'.1 x) := by
        intro v'
        have h2sum : (2 : ℝ) * ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset Lw => v' ∈ Q'), ww Q' =
            ∑ x' : Lw, WGw.μ v' * WGw.μ x' * WGw.W v' x' := by
          have hinner : ∀ x' : Lw, WGw.μ v' * WGw.μ x' * WGw.W v' x' =
              ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset Lw => v' ∈ Q' ∧ x' ∈ Q'),
                if x' ≠ v' then ww Q' else 0 := fun x' => by
            by_cases hx : x' = v'
            · subst hx; simp [WGw.hW_diag]
            · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte]
              exact (hww_cov v' x' (Ne.symm hx)).symm
          simp_rw [hinner, Finset.sum_filter]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun Q' _ => ?_
          by_cases h0 : ww Q' = 0
          · simp [h0]
          · by_cases hv' : v' ∈ Q'
            · simp only [hv', true_and, ↓reduceIte]
              have hcard : Q'.card = 3 := (hww_supp Q' h0).1
              have hsumx : ∑ x' : Lw, (if x' ∈ Q' then if x' ≠ v' then ww Q' else 0 else 0) =
                  ((Q'.erase v').card : ℝ) * ww Q' := by
                have : ∀ x' : Lw, (if x' ∈ Q' then if x' ≠ v' then ww Q' else 0 else 0) =
                    if x' ∈ Q'.erase v' then ww Q' else 0 := fun x' => by
                  by_cases h1 : x' ∈ Q' <;> by_cases h2 : x' = v' <;> simp [h1, h2]
                simp_rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                  Finset.sum_const, nsmul_eq_mul]
              rw [hsumx, Finset.card_erase_of_mem hv', hcard]; norm_num
            · simp [hv']
        have hsub_eq : lam w * (1 - d) ^ 2 * ∑ x' : Lw, WGw.μ v' * WGw.μ x' * WGw.W v' x' =
            WG.μ v'.1 * WG.W w v'.1 * ∑ x : Fin n, WG.μ x * WG.W w x * WG.W v'.1 x * (lam w - f v'.1 x) := by
          have h1 : lam w * (1 - d) ^ 2 * ∑ x' : Lw, WGw.μ v' * WGw.μ x' * WGw.W v' x' =
              WG.μ v'.1 * WG.W w v'.1 *
                ∑ x' : Lw, WG.μ x'.1 * WG.W w x'.1 * WG.W v'.1 x'.1 * (lam w - f v'.1 x'.1) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x' _ => ?_
            dsimp only [WGw]; field_simp [h1md_ne, hlam_ne]
          rw [h1]; congr 1
          rw [hsum_Lw (fun x => WG.μ x * WG.W w x * WG.W v'.1 x * (lam w - f v'.1 x))]
          refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
          have h0 : WG.μ x * WG.W w x = 0 := le_antisymm hx (mul_nonneg (le_of_lt (WG.hμ_pos x)) (WG.hW_nonneg w x))
          rw [h0, zero_mul, zero_mul]
        calc lam w * (1 - d) ^ 2 * ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset Lw => v' ∈ Q'), ww Q'
            = (1 / 2 : ℝ) * (lam w * (1 - d) ^ 2 *
                ((2 : ℝ) * ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset Lw => v' ∈ Q'), ww Q')) := by ring
          _ = (1 / 2 : ℝ) * (lam w * (1 - d) ^ 2 * ∑ x' : Lw, WGw.μ v' * WGw.μ x' * WGw.W v' x') := by rw [h2sum]
          _ = (1 / 2 : ℝ) * WG.μ v'.1 * WG.W w v'.1 *
                ∑ x : Fin n, WG.μ x * WG.W w x * WG.W v'.1 x * (lam w - f v'.1 x) := by rw [hsub_eq]; ring
      by_cases hiw : i = w
      · subst hiw
        have hjw : j ≠ i := hij.symm
        have h1 : ¬ (i ≠ i ∧ j ≠ i) := fun h => h.1 rfl
        rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
            ite_eq_left_iff.mpr (fun h => absurd rfl h),
            ite_eq_right_iff.mpr (fun h => absurd h hjw), zero_add, add_zero]
        by_cases hjL : 0 < WG.μ j * WG.W i j
        · let j' : Lw := ⟨j, hjL⟩
          have hfilt : Finset.univ.filter (fun Q' : Finset Lw => i ∈ lift Q' ∧ j ∈ lift Q') =
              Finset.univ.filter (fun Q' : Finset Lw => j' ∈ Q') := by
            ext Q'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, lift, Finset.mem_insert,
              true_or, hjw, false_or, Finset.mem_image]
            exact ⟨fun ⟨x, hxQ', hxj⟩ => by have hx : x = j' := Subtype.ext hxj; rwa [← hx], fun h => ⟨j', h, rfl⟩⟩
          rw [hfilt, mul_assoc (WG.μ i), mul_assoc (WG.μ i), hdeg_link j']
        · have h0 : WG.μ j * WG.W i j = 0 :=
            le_antisymm (not_lt.mp hjL) (mul_nonneg (le_of_lt (WG.hμ_pos j)) (WG.hW_nonneg i j))
          have hempty : Finset.univ.filter (fun Q' : Finset Lw => i ∈ lift Q' ∧ j ∈ lift Q') = ∅ := by
            ext Q'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rintro ⟨_, hm⟩; dsimp only [lift] at hm; rw [Finset.mem_insert] at hm
            rcases hm with hji | himg
            · exact hjw hji
            · rcases Finset.mem_image.mp himg with ⟨y, _, hyj⟩
              have hy := y.2; rw [hyj] at hy; exact hjL hy
          rw [hempty, Finset.sum_empty, mul_zero]
          rw [show (1 / 2 : ℝ) * WG.μ j * WG.W i j = (1 / 2 : ℝ) * (WG.μ j * WG.W i j) by ring, h0]
          ring
      · by_cases hjw : j = w
        · subst hjw
          have h1 : ¬ (i ≠ j ∧ j ≠ j) := fun h => h.2 rfl
          rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
              ite_eq_right_iff.mpr (fun h => absurd h hiw),
              ite_eq_left_iff.mpr (fun h => absurd rfl h), zero_add, zero_add]
          by_cases hiL : 0 < WG.μ i * WG.W j i
          · let i' : Lw := ⟨i, hiL⟩
            have hfilt : Finset.univ.filter (fun Q' : Finset Lw => i ∈ lift Q' ∧ j ∈ lift Q') =
                Finset.univ.filter (fun Q' : Finset Lw => i' ∈ Q') := by
              ext Q'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, lift, Finset.mem_insert,
                true_or, hiw, false_or, and_true, Finset.mem_image]
              exact ⟨fun ⟨x, hxQ', hxi⟩ => by have hx : x = i' := Subtype.ext hxi; rwa [← hx], fun h => ⟨i', h, rfl⟩⟩
            rw [hfilt, mul_assoc (WG.μ j), mul_assoc (WG.μ j), hdeg_link i']
          · have h0 : WG.μ i * WG.W j i = 0 :=
              le_antisymm (not_lt.mp hiL) (mul_nonneg (le_of_lt (WG.hμ_pos i)) (WG.hW_nonneg j i))
            have hempty : Finset.univ.filter (fun Q' : Finset Lw => i ∈ lift Q' ∧ j ∈ lift Q') = ∅ := by
              ext Q'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              rintro ⟨hm, _⟩; dsimp only [lift] at hm; rw [Finset.mem_insert] at hm
              rcases hm with hij' | himg
              · exact hiw hij'
              · rcases Finset.mem_image.mp himg with ⟨x, _, hxi⟩
                have hx := x.2; rw [hxi] at hx; exact hiL hx
            rw [hempty, Finset.sum_empty, mul_zero]
            rw [show (1 / 2 : ℝ) * WG.μ i * WG.W j i = (1 / 2 : ℝ) * (WG.μ i * WG.W j i) by ring, h0]
            ring
        · have hboth : i ≠ w ∧ j ≠ w := ⟨hiw, hjw⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hboth h),
              ite_eq_right_iff.mpr (fun h => absurd h hiw),
              ite_eq_right_iff.mpr (fun h => absurd h hjw), add_zero, add_zero]
          by_cases hL : 0 < WG.μ i * WG.W w i ∧ 0 < WG.μ j * WG.W w j
          · let i' : Lw := ⟨i, hL.1⟩; let j' : Lw := ⟨j, hL.2⟩
            have hfilt : Finset.univ.filter (fun Q' : Finset Lw => i ∈ lift Q' ∧ j ∈ lift Q') =
                Finset.univ.filter (fun Q' : Finset Lw => i' ∈ Q' ∧ j' ∈ Q') := by
              ext Q'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, lift, Finset.mem_insert,
                hiw, hjw, false_or, Finset.mem_image]
              exact ⟨fun ⟨⟨x, hx, hxi⟩, ⟨y, hy, hyj⟩⟩ => by
                       have hx' : x = i' := Subtype.ext hxi
                       have hy' : y = j' := Subtype.ext hyj
                       exact ⟨hx' ▸ hx, hy' ▸ hy⟩,
                     fun ⟨hiQ, hjQ⟩ => ⟨⟨i', hiQ, rfl⟩, ⟨j', hjQ, rfl⟩⟩⟩
            rw [hfilt, hww_cov i' j' (fun h => hij (congr_arg Subtype.val h))]
            dsimp only [WGw, i', j']
            field_simp [h1md_ne, hlam_ne]
          · have hempty : Finset.univ.filter (fun Q' : Finset Lw => i ∈ lift Q' ∧ j ∈ lift Q') = ∅ := by
              ext Q'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              rintro ⟨hiQ, hjQ⟩; dsimp only [lift] at hiQ hjQ; rw [Finset.mem_insert] at hiQ hjQ
              rcases hiQ with h1 | himg1
              · exact hiw h1
              · rcases hjQ with h2 | himg2
                · exact hjw h2
                · rcases Finset.mem_image.mp himg1 with ⟨x, _, hxi⟩
                  rcases Finset.mem_image.mp himg2 with ⟨y, _, hyj⟩
                  have hx := x.2; have hy := y.2; rw [hxi] at hx; rw [hyj] at hy; exact hL ⟨hx, hy⟩
            rw [hempty, Finset.sum_empty, mul_zero]
            have hprod0 : (WG.μ i * WG.W w i) * (WG.μ j * WG.W w j) = 0 := by
              rcases not_and_or.mp hL with h1 | h2
              · rw [le_antisymm (not_lt.mp h1) (mul_nonneg (le_of_lt (WG.hμ_pos i)) (WG.hW_nonneg w i)), zero_mul]
              · rw [le_antisymm (not_lt.mp h2) (mul_nonneg (le_of_lt (WG.hμ_pos j)) (WG.hW_nonneg w j)), mul_zero]
            rw [show WG.μ i * WG.μ j * WG.W w i * WG.W w j * WG.W i j * (lam w - f i j) =
                ((WG.μ i * WG.W w i) * (WG.μ j * WG.W w j)) * (WG.W i j * (lam w - f i j)) by ring, hprod0]
            ring
  choose gw hgw0 hgw_supp hgw_cov using hlink_ex
  -- Step 4: Sum over all roots w and divide by exact constant S_tot = 2 D - ∫ q - H_* > 0!
  let qbar : ℝ := ∑ w : Fin n, WG.μ w * q w
  have hqbar_le : qbar ≤ qstar := by
    calc qbar ≤ ∑ w : Fin n, WG.μ w * qstar :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hq_bd w).2 (le_of_lt (WG.hμ_pos w))
      _ = qstar := by rw [← Finset.sum_mul, WG.hμ_sum, one_mul]
  let Stot : ℝ := 2 * D - qbar - Hstar
  have hStot_pos : 0 < Stot := by
    have h1 := reg_scale_pos hd0 hd
    dsimp only [Stot, D, Hstar] at *; dsimp only [qstar, Hstar] at hqbar_le; linarith
  refine ⟨fun Q => (∑ w : Fin n, gw w Q) / Stot, ?_, ?_, ?_⟩
  · intro Q
    exact div_nonneg (Finset.sum_nonneg fun w _ => hgw0 w Q) (le_of_lt hStot_pos)
  · intro Q hne
    have hsum_ne : ∑ w : Fin n, gw w Q ≠ 0 := fun h => hne (by simp [h])
    rcases Finset.exists_ne_zero_of_sum_ne_zero hsum_ne with ⟨w, _, hwne⟩
    exact hgw_supp w Q hwne
  · intro i j hij
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [hgw_cov _ i j hij, mul_add, Finset.sum_add_distrib]
    -- Term 1: ∑_w μ_w μ_i μ_j W_{wi} W_{wj} W_{ij} (1 - q_w - f_{ij})
    have ht1 :
        ∑ w : Fin n, WG.μ w * (if i ≠ w ∧ j ≠ w then
          WG.μ i * WG.μ j * WG.W w i * WG.W w j * WG.W i j * (lam w - f i j) else 0) =
        WG.μ i * WG.μ j * WG.W i j *
          (regC WG d i j - qbar + regQ WG q i + regQ WG q j - regBq WG q i j - regC WG d i j * f i j) := by
      have hdrop : ∀ w : Fin n,
          WG.μ w * (if i ≠ w ∧ j ≠ w then
            WG.μ i * WG.μ j * WG.W w i * WG.W w j * WG.W i j * (lam w - f i j) else 0) =
          WG.μ i * WG.μ j * WG.W i j * (WG.μ w * WG.W i w * WG.W j w * (lam w - f i j)) := fun w => by
        by_cases hc : i ≠ w ∧ j ≠ w
        · rw [ite_eq_left_iff.mpr (fun h => absurd hc h), WG.hW_symm w i, WG.hW_symm w j]; ring
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hc), mul_zero]
          rcases not_and_or.mp hc with hiw | hjw
          · have : i = w := not_not.mp hiw; subst this; simp [WG.hW_diag]
          · have : j = w := not_not.mp hjw; subst this; simp [WG.hW_diag]
      simp_rw [hdrop, ← Finset.mul_sum]
      congr 1
      have hexp : ∑ w : Fin n, WG.μ w * WG.W i w * WG.W j w * (lam w - f i j) =
          (∑ w : Fin n, WG.μ w * WG.W i w * WG.W j w) * (1 - f i j) -
          ∑ w : Fin n, WG.μ w * (1 - regM WG i w) * (1 - regM WG j w) * q w := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w _ => by dsimp only [lam, regM]; ring
      rw [hexp, regC_eq_common_neighbors WG hreg i j]
      have hqexp : ∑ w : Fin n, WG.μ w * (1 - regM WG i w) * (1 - regM WG j w) * q w =
          qbar - regQ WG q i - regQ WG q j + regBq WG q i j := by
        dsimp only [qbar, regQ, regBq]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => by ring
      rw [hqexp]; ring
    -- Term 2 (w = i) and Term 3 (w = j)
    have hrow_id : ∀ u v : Fin n,
        ∑ x : Fin n, WG.μ x * WG.W u x * WG.W v x * (lam u - f v x) =
        lam u * regC WG d u v - regH WG f v + regR WG f v u := by
      intro u v
      have h1 : ∑ x : Fin n, WG.μ x * WG.W u x * WG.W v x * (lam u - f v x) =
          lam u * (∑ x : Fin n, WG.μ x * WG.W u x * WG.W v x) -
          ∑ x : Fin n, WG.μ x * WG.W v x * f v x * (1 - regM WG u x) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by dsimp only [regM]; ring
      rw [h1, regC_eq_common_neighbors WG hreg u v]
      have h2 : ∑ x : Fin n, WG.μ x * WG.W v x * f v x * (1 - regM WG u x) =
          regH WG f v - regR WG f v u := by
        dsimp only [regH, regR]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [h2]; ring
    have ht2 :
        ∑ w : Fin n, WG.μ w * (if i = w then (1 / 2 : ℝ) * WG.μ j * WG.W w j *
          ∑ x : Fin n, WG.μ x * WG.W w x * WG.W j x * (lam w - f j x) else 0) =
        WG.μ i * WG.μ j * WG.W i j * ((1 / 2 : ℝ) * (lam i * regC WG d i j - regH WG f j + regR WG f j i)) := by
      have hsingle : ∀ w : Fin n,
          WG.μ w * (if i = w then (1 / 2 : ℝ) * WG.μ j * WG.W w j *
            ∑ x : Fin n, WG.μ x * WG.W w x * WG.W j x * (lam w - f j x) else 0) =
          if w = i then WG.μ i * ((1 / 2 : ℝ) * WG.μ j * WG.W i j *
            ∑ x : Fin n, WG.μ x * WG.W i x * WG.W j x * (lam i - f j x)) else 0 := fun w => by
        by_cases hwi : w = i
        · subst hwi; simp
        · have : i ≠ w := Ne.symm hwi; simp [this, hwi]
      simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hrow_id i j]; ring
    have ht3 :
        ∑ w : Fin n, WG.μ w * (if j = w then (1 / 2 : ℝ) * WG.μ i * WG.W w i *
          ∑ x : Fin n, WG.μ x * WG.W w x * WG.W i x * (lam w - f i x) else 0) =
        WG.μ i * WG.μ j * WG.W i j * ((1 / 2 : ℝ) * (lam j * regC WG d i j - regH WG f i + regR WG f i j)) := by
      have hsingle : ∀ w : Fin n,
          WG.μ w * (if j = w then (1 / 2 : ℝ) * WG.μ i * WG.W w i *
            ∑ x : Fin n, WG.μ x * WG.W w x * WG.W i x * (lam w - f i x) else 0) =
          if w = j then WG.μ j * ((1 / 2 : ℝ) * WG.μ i * WG.W j i *
            ∑ x : Fin n, WG.μ x * WG.W j x * WG.W i x * (lam j - f i x)) else 0 := fun w => by
        by_cases hwj : w = j
        · subst hwj; simp
        · have : j ≠ w := Ne.symm hwj; simp [this, hwj]
      simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hCsym : regC WG d j i = regC WG d i j := by
        dsimp only [regC, regB]; congr 1; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hrow_id j i, hCsym, WG.hW_symm j i]; ring
    rw [ht1, ht2, ht3]
    -- Exact cancellation via (6) and fixed point q = Ψ q!
    have hCf : regC WG d i j * f i j = regG WG q i j + (regR WG f i j + regR WG f j i) / 2 := by
      have hf := hf_fix i j; dsimp only [regPhi] at hf
      have hC_pos : 0 < regC WG d i j := by
        dsimp only [regC]; have hB0 : 0 ≤ regB WG i j := Finset.sum_nonneg fun x _ =>
          mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos x)) (hM_nn i x)) (hM_nn j x)
        linarith
      dsimp only [f]
      rw [hf, mul_div_cancel₀ _ (ne_of_gt hC_pos)]
    have hqi : D * q i = 2 * regQ WG q i + Hstar - regH WG f i := by
      have h := hq_fix i; dsimp only [Psi] at h
      rw [h, mul_div_cancel₀ _ (ne_of_gt hD_pos)]
    have hqj : D * q j = 2 * regQ WG q j + Hstar - regH WG f j := by
      have h := hq_fix j; dsimp only [Psi] at h
      rw [h, mul_div_cancel₀ _ (ne_of_gt hD_pos)]
    have hcancel :
        (regC WG d i j - qbar + regQ WG q i + regQ WG q j - regBq WG q i j - regC WG d i j * f i j) +
        (1 / 2 : ℝ) * (lam i * regC WG d i j - regH WG f j + regR WG f j i) +
        (1 / 2 : ℝ) * (lam j * regC WG d i j - regH WG f i + regR WG f i j) = Stot := by
      rw [hCf]
      dsimp only [regG, regC, lam, Stot, D] at hqi hqj ⊢
      linarith
    have hnum_eq :
        WG.μ i * WG.μ j * WG.W i j *
          (regC WG d i j - qbar + regQ WG q i + regQ WG q j - regBq WG q i j - regC WG d i j * f i j) +
        WG.μ i * WG.μ j * WG.W i j *
          ((1 / 2 : ℝ) * (lam i * regC WG d i j - regH WG f j + regR WG f j i)) +
        WG.μ i * WG.μ j * WG.W i j *
          ((1 / 2 : ℝ) * (lam j * regC WG d i j - regH WG f i + regR WG f i j)) =
        WG.μ i * WG.μ j * WG.W i j * Stot := by
      rw [← hcancel]; ring
    rw [hnum_eq, mul_div_cancel_right₀ _ (ne_of_gt hStot_pos)]

end RegularWeightedK4

/-! ### 3. Unweighted Degree-Square and Regular Graph $K_4$ Theorems -/

section RegularUnweightedK4

/-- **Conditional Degree-Square $K_4$ Theorem (§5.2)**: assuming `P_prop 3 (1 / 4)` (Delcourt–Postle),
every finite simple graph `G` with minimum degree $\delta > 0$ satisfying
$\delta^2 \ge 0.8599 \cdot \sum_v \deg(v) = 0.8599\,|V(G)|\,\overline{\deg}(G)$ admits a
fractional $K_4$-decomposition. -/
theorem conditional_deg_sq_k4_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hDP : P_prop 3 (1 / 4))
    (δ : ℝ) (hδ_pos : 0 < δ)
    (hmin : ∀ v : V, δ ≤ (G.degree v : ℝ))
    (hsq : (8599 / 10000 : ℝ) * (∑ v : V, (G.degree v : ℝ)) ≤ δ ^ 2) :
    HasFractionalCliqueDecomp G 4 := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let n : ℕ := Fintype.card V
  by_cases hn0 : n = 0
  · refine ⟨fun _ => 0, fun _ => le_refl 0, fun _ h => absurd rfl h, fun u _ _ => ?_⟩
    exact Fin.elim0 (hn0 ▸ e u)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  let S : ℝ := ∑ v : V, (G.degree v : ℝ)
  have hS_pos : 0 < S := by
    have h0 := hmin (e.symm ⟨0, hn_pos⟩)
    have hle : (G.degree (e.symm ⟨0, hn_pos⟩) : ℝ) ≤ S :=
      Finset.single_le_sum (f := fun v => (G.degree v : ℝ)) (fun v _ => Nat.cast_nonneg _) (Finset.mem_univ _)
    linarith
  have hdeg_pos : ∀ i : Fin n, 0 < (G.degree (e.symm i) : ℝ) := fun i =>
    lt_of_lt_of_le hδ_pos (hmin (e.symm i))
  let WG : WeightedGraph (Fin n) := {
    μ := fun i => (G.degree (e.symm i) : ℝ) / S
    W := fun i j =>
      if G.Adj (e.symm i) (e.symm j) then
        δ ^ 2 / ((G.degree (e.symm i) : ℝ) * (G.degree (e.symm j) : ℝ))
      else 0
    hμ_pos := fun i => div_pos (hdeg_pos i) hS_pos
    hμ_sum := by
      rw [← Finset.sum_div]
      have hsum : ∑ i : Fin n, (G.degree (e.symm i) : ℝ) = S :=
        Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [hsum, div_self (ne_of_gt hS_pos)]
    hW_symm := fun i j => by
      by_cases hadj : G.Adj (e.symm i) (e.symm j)
      · have hadj' : G.Adj (e.symm j) (e.symm i) := (G.adj_comm _ _).mp hadj
        simp only [hadj, hadj', ↓reduceIte]; ring
      · have hadj' : ¬ G.Adj (e.symm j) (e.symm i) := fun h => hadj ((G.adj_comm _ _).mp h)
        simp only [hadj, hadj', ↓reduceIte]
    hW_diag := fun i => by simp
    hW_nonneg := fun i j => by
      split_ifs
      · exact div_nonneg (sq_nonneg δ) (mul_nonneg (le_of_lt (hdeg_pos i)) (le_of_lt (hdeg_pos j)))
      · exact le_refl 0
    hW_le_one := fun i j => by
      split_ifs
      · rw [div_le_one (mul_pos (hdeg_pos i) (hdeg_pos j))]
        have hi := hmin (e.symm i); have hj := hmin (e.symm j)
        rw [sq]; exact mul_le_mul hi hj (le_of_lt hδ_pos) (le_of_lt (hdeg_pos i))
      · norm_num
  }
  have hrow_const : ∀ i : Fin n, ∑ j : Fin n, WG.μ j * (1 - WG.W i j) = 1 - δ ^ 2 / S := by
    intro i
    have hsumW : ∑ j : Fin n, WG.μ j * WG.W i j = δ ^ 2 / S := by
      have hterm : ∀ j : Fin n, WG.μ j * WG.W i j =
          if G.Adj (e.symm i) (e.symm j) then δ ^ 2 / (S * (G.degree (e.symm i) : ℝ)) else 0 := fun j => by
        dsimp only [WG]
        split_ifs
        · have hd1 := ne_of_gt (hdeg_pos i); have hd2 := ne_of_gt (hdeg_pos j); have hSne := ne_of_gt hS_pos
          field_simp [hd1, hd2, hSne]
        · ring
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun j : Fin n => G.Adj (e.symm i) (e.symm j))).card =
          G.degree (e.symm i) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun j _ => e.symm j) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact (SimpleGraph.mem_neighborFinset G _ _).mpr hj
        · intro a _ b _ h; exact e.symm.injective h
        · intro v hv
          refine ⟨e v, ?_, e.symm_apply_apply v⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.symm_apply_apply]
          exact (SimpleGraph.mem_neighborFinset G _ _).mp hv
      rw [hcard]
      have hd1 := ne_of_gt (hdeg_pos i); have hSne := ne_of_gt hS_pos
      field_simp [hd1, hSne]
    have hsplit : ∑ j : Fin n, WG.μ j * (1 - WG.W i j) =
        (∑ j : Fin n, WG.μ j) - ∑ j : Fin n, WG.μ j * WG.W i j := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, WG.hμ_sum, hsumW]
  have hd_le : 1 - δ ^ 2 / S ≤ 1401 / 10000 := by
    have : 8599 / 10000 ≤ δ ^ 2 / S := (le_div_iff₀ hS_pos).mpr hsq
    linarith
  rcases regular_k4_weighted WG hd_le hrow_const hDP with ⟨w, hw0, hw_supp, hw_cov⟩
  let c : ℝ := δ ^ 2 / S ^ 2
  have hc_pos : 0 < c := div_pos (sq_pos_of_pos hδ_pos) (sq_pos_of_pos hS_pos)
  refine ⟨fun Q => w (Q.image e) / c, fun Q => div_nonneg (hw0 _) (le_of_lt hc_pos), ?_, ?_⟩
  · intro Q hne
    have hwne : w (Q.image e) ≠ 0 := fun h => hne (by simp [h])
    have hcl := hw_supp (Q.image e) hwne
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      have hpos := hcl.2 (e u) (Finset.mem_image_of_mem e hu) (e v) (Finset.mem_image_of_mem e hv)
        (fun h => huv (e.injective h))
      dsimp only [WG] at hpos
      rw [e.symm_apply_apply, e.symm_apply_apply] at hpos
      by_contra hnadj
      simp only [hnadj, ↓reduceIte] at hpos
      exact lt_irrefl 0 hpos
    · rw [← Finset.card_image_of_injective Q e.injective]; exact hcl.1
  · intro u v huv
    have hbij : ∑ Q ∈ Finset.univ.filter (fun Q : Finset V => u ∈ Q ∧ v ∈ Q), w (Q.image e) / c =
        (∑ Q' ∈ Finset.univ.filter (fun Q' : Finset (Fin n) => e u ∈ Q' ∧ e v ∈ Q'), w Q') / c := by
      rw [← Finset.sum_div]
      congr 1
      refine Finset.sum_bij (fun Q _ => Q.image e) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro Q hQ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
        exact ⟨Finset.mem_image_of_mem e hQ.1, Finset.mem_image_of_mem e hQ.2⟩
      · intro Q₁ _ Q₂ _ h
        ext x
        have hx := Finset.ext_iff.mp h (e x)
        simpa only [Finset.mem_image, e.injective.eq_iff, exists_eq_right] using hx
      · intro Q' hQ'
        refine ⟨Q'.image e.symm, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ' ⊢
          exact ⟨Finset.mem_image.mpr ⟨e u, hQ'.1, e.symm_apply_apply u⟩,
                 Finset.mem_image.mpr ⟨e v, hQ'.2, e.symm_apply_apply v⟩⟩
        · ext i
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨x, ⟨j, hjQ', rfl⟩, rfl⟩; simpa using hjQ'
          · intro hiQ'; exact ⟨e.symm i, ⟨i, hiQ', rfl⟩, e.apply_symm_apply i⟩
    rw [hbij, hw_cov (e u) (e v) (fun h => G.ne_of_adj huv (e.injective h))]
    dsimp only [WG, c]
    rw [e.symm_apply_apply, e.symm_apply_apply]
    simp only [huv, ↓reduceIte]
    have hd1 := ne_of_gt (lt_of_lt_of_le hδ_pos (hmin u))
    have hd2 := ne_of_gt (lt_of_lt_of_le hδ_pos (hmin v))
    have hSne := ne_of_gt hS_pos
    have hδne := ne_of_gt hδ_pos
    field_simp [hd1, hd2, hSne, hδne]

/-- **Conditional Regular $K_4 \le 0.8599$ Theorem (Theorem A, regular host)**: assuming
`hDP : P_prop 3 (1 / 4)` explicitly (ZERO axioms!), every finite $k$-regular simple graph with
$k \ge 0.8599\,|V(G)|$ admits a fractional $K_4$-decomposition. -/
theorem conditional_regular_k4_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hDP : P_prop 3 (1 / 4))
    (k : ℕ) (hreg : ∀ v : V, G.degree v = k)
    (hmin : (8599 / 10000 : ℝ) * (Fintype.card V : ℝ) ≤ (k : ℝ)) :
    HasFractionalCliqueDecomp G 4 := by
  by_cases hV0 : Fintype.card V = 0
  · refine ⟨fun _ => 0, fun _ => le_refl 0, fun _ h => absurd rfl h, fun u _ _ => ?_⟩
    exact False.elim ((Fintype.card_eq_zero_iff.mp hV0).false u)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV0)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  refine conditional_deg_sq_k4_bound G hDP (k : ℝ) hk_pos (fun v => by rw [hreg v]) ?_
  have hsum : ∑ v : V, (G.degree v : ℝ) = (Fintype.card V : ℝ) * (k : ℝ) := by
    simp only [hreg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum, sq]
  nlinarith

end RegularUnweightedK4

end FractionalCliqueDecomp
