module

public import FractionalCliqueDecomp.Basic

/-!
# Self-Contained Triangle Base $P_3(43/200)$ via 34-Leaf Bivariate Bernstein Positivity

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module provides a completely self-contained end-to-end proof over Mathlib's `SimpleGraph`
that every finite simple graph with minimum degree at least $(1 - 43/200) n = 0.785\,n$ admits
a fractional $K_3$-decomposition (`unweighted_triangle_base_43_200`), and hence by weighted
transfer `P_prop 3 (43 / 200)` (`self_contained_triangle_base`).

The proof uses the finite Farkas alternative, triangle-freeness of the negative-price subgraph,
discharging multipliers $1/(2 d_i^-) + 1/(2 d_j^-)$ on two-negative triangles and
$1/(2 \max(d_i^-, d_j^-))$ on one-negative triangles, and an exact 34-leaf depth-5 bivariate
Bernstein positivity certificate over $\mathbb{Z}$ (scaled by $6 \cdot 6400^5$) verified in the
Lean kernel with zero `native_decide`.
-/

@[expose] public section

namespace FractionalCliqueDecomp

open Finset BigOperators

/-! ### 1. Exact 34-Leaf Bivariate Bernstein Positivity Certificate for `triPoly` -/

section BernsteinCert

/-- Cleared bidegree-$(3, 2)$ polynomial for twice the negative-edge margin minus $2$ at
$b = 43/200$, multiplied by $200 x y (1 - x) (1 - y)$. -/
def triPoly (x y : ℝ) : ℝ :=
  200 * x ^ 3 * y - 200 * x ^ 3 - 1000 * x ^ 2 * y ^ 2 + 600 * x ^ 2 * y + 243 * x ^ 2 +
  1000 * x * y ^ 2 - 800 * x * y - 43 * x - 157 * y ^ 2 + 157 * y

/-- Degree-3 Bernstein basis polynomials on $[0, 1]$. -/
def B3 (i : Fin 4) (u : ℝ) : ℝ :=
  match i with
  | ⟨0, _⟩ => (1 - u) ^ 3
  | ⟨1, _⟩ => 3 * u * (1 - u) ^ 2
  | ⟨2, _⟩ => 3 * u ^ 2 * (1 - u)
  | ⟨3, _⟩ => u ^ 3

/-- Degree-2 Bernstein basis polynomials on $[0, 1]$. -/
def B2 (j : Fin 3) (v : ℝ) : ℝ :=
  match j with
  | ⟨0, _⟩ => (1 - v) ^ 2
  | ⟨1, _⟩ => 2 * v * (1 - v)
  | ⟨2, _⟩ => v ^ 2

lemma B3_nonneg (i : Fin 4) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ B3 i u := by
  fin_cases i <;> simp only [B3] <;> nlinarith [sq_nonneg u, sq_nonneg (1 - u)]

lemma B2_nonneg (j : Fin 3) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : 0 ≤ B2 j v := by
  fin_cases j <;> simp only [B2] <;> nlinarith [sq_nonneg v, sq_nonneg (1 - v)]

/-- Exact integer-scaled Bernstein expansion of `6 * 6400^5 * triPoly` on the box
`[X0/6400, X1/6400] × [Y0/6400, Y1/6400]`. Each entry `triBernsteinInt X0 X1 Y0 Y1 i j` is an
exact integer in `ℤ`, making kernel positivity checks instantaneous. -/
def mono3Int (X0 X1 : ℤ) (i : Fin 4) (deg : Fin 4) : ℤ :=
  let S : ℤ := 6400
  match deg, i with
  | ⟨0, _⟩, _ => 3 * S ^ 3
  | ⟨1, _⟩, ⟨0, _⟩ => 3 * X0 * S ^ 2
  | ⟨1, _⟩, ⟨1, _⟩ => (2 * X0 + X1) * S ^ 2
  | ⟨1, _⟩, ⟨2, _⟩ => (X0 + 2 * X1) * S ^ 2
  | ⟨1, _⟩, ⟨3, _⟩ => 3 * X1 * S ^ 2
  | ⟨2, _⟩, ⟨0, _⟩ => 3 * X0 ^ 2 * S
  | ⟨2, _⟩, ⟨1, _⟩ => (X0 ^ 2 + 2 * X0 * X1) * S
  | ⟨2, _⟩, ⟨2, _⟩ => (2 * X0 * X1 + X1 ^ 2) * S
  | ⟨2, _⟩, ⟨3, _⟩ => 3 * X1 ^ 2 * S
  | ⟨3, _⟩, ⟨0, _⟩ => 3 * X0 ^ 3
  | ⟨3, _⟩, ⟨1, _⟩ => 3 * X0 ^ 2 * X1
  | ⟨3, _⟩, ⟨2, _⟩ => 3 * X0 * X1 ^ 2
  | ⟨3, _⟩, ⟨3, _⟩ => 3 * X1 ^ 3

def mono2Int (Y0 Y1 : ℤ) (j : Fin 3) (deg : Fin 3) : ℤ :=
  let S : ℤ := 6400
  match deg, j with
  | ⟨0, _⟩, _ => 2 * S ^ 2
  | ⟨1, _⟩, ⟨0, _⟩ => 2 * Y0 * S
  | ⟨1, _⟩, ⟨1, _⟩ => (Y0 + Y1) * S
  | ⟨1, _⟩, ⟨2, _⟩ => 2 * Y1 * S
  | ⟨2, _⟩, ⟨0, _⟩ => 2 * Y0 ^ 2
  | ⟨2, _⟩, ⟨1, _⟩ => 2 * Y0 * Y1
  | ⟨2, _⟩, ⟨2, _⟩ => 2 * Y1 ^ 2

def triBernsteinInt (X0 X1 Y0 Y1 : ℤ) (i : Fin 4) (j : Fin 3) : ℤ :=
  200 * mono3Int X0 X1 i 3 * mono2Int Y0 Y1 j 1 -
  200 * mono3Int X0 X1 i 3 * mono2Int Y0 Y1 j 0 -
  1000 * mono3Int X0 X1 i 2 * mono2Int Y0 Y1 j 2 +
  600 * mono3Int X0 X1 i 2 * mono2Int Y0 Y1 j 1 +
  243 * mono3Int X0 X1 i 2 * mono2Int Y0 Y1 j 0 +
  1000 * mono3Int X0 X1 i 1 * mono2Int Y0 Y1 j 2 -
  800 * mono3Int X0 X1 i 1 * mono2Int Y0 Y1 j 1 -
  43 * mono3Int X0 X1 i 1 * mono2Int Y0 Y1 j 0 -
  157 * mono3Int X0 X1 i 0 * mono2Int Y0 Y1 j 2 +
  157 * mono3Int X0 X1 i 0 * mono2Int Y0 Y1 j 1

/-- Exact symbolic Bernstein expansion identity: holds for all `X0, X1, Y0, Y1, u, v`. -/
lemma triPoly_bernstein_eq (X0 X1 Y0 Y1 : ℤ) (u v : ℝ) :
    6 * (6400 : ℝ) ^ 5 *
      triPoly (((1 - u) * (X0 : ℝ) + u * (X1 : ℝ)) / 6400)
              (((1 - v) * (Y0 : ℝ) + v * (Y1 : ℝ)) / 6400) =
    ∑ i : Fin 4, ∑ j : Fin 3, (triBernsteinInt X0 X1 Y0 Y1 i j : ℝ) * B3 i u * B2 j v := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, triPoly, triBernsteinInt, mono3Int, mono2Int,
    B3, B2]
  push_cast
  ring

/-- Quadtree describing the exact 34-leaf subdivision of `[43/200, 157/200] × [43/200, 1/2]`. -/
inductive QT where
  | leaf : QT
  | split : QT → QT → QT → QT → QT

/-- Exact integer positivity checker on a quadtree (with exact even-sum midpoint checks). -/
def checkLeaf (X0 X1 Y0 Y1 : ℤ) : Bool :=
  (List.finRange 4).all fun i =>
    (List.finRange 3).all fun j =>
      decide (0 < triBernsteinInt X0 X1 Y0 Y1 i j)

def checkQT : QT → ℤ → ℤ → ℤ → ℤ → Bool
  | QT.leaf, X0, X1, Y0, Y1 => checkLeaf X0 X1 Y0 Y1
  | QT.split t00 t01 t10 t11, X0, X1, Y0, Y1 =>
    let Xm := (X0 + X1) / 2
    let Ym := (Y0 + Y1) / 2
    decide (2 * Xm = X0 + X1) && decide (2 * Ym = Y0 + Y1) &&
    checkQT t00 X0 Xm Y0 Ym &&
    checkQT t01 X0 Xm Ym Y1 &&
    checkQT t10 Xm X1 Y0 Ym &&
    checkQT t11 Xm X1 Ym Y1

def triQuadTree : QT :=
  QT.split
    (QT.split
      QT.leaf
      QT.leaf
      (QT.split
        QT.leaf
        (QT.split QT.leaf QT.leaf QT.leaf QT.leaf)
        QT.leaf
        QT.leaf)
      (QT.split
        (QT.split
          QT.leaf
          (QT.split QT.leaf QT.leaf QT.leaf QT.leaf)
          QT.leaf
          QT.leaf)
        (QT.split
          (QT.split QT.leaf QT.leaf QT.leaf QT.leaf)
          QT.leaf
          QT.leaf
          QT.leaf)
        QT.leaf
        QT.leaf))
    (QT.split
      QT.leaf
      QT.leaf
      (QT.split QT.leaf QT.leaf QT.leaf QT.leaf)
      QT.leaf)
    QT.leaf
    QT.leaf

lemma triQuadTree_verified : checkQT triQuadTree 1376 5024 1376 3200 = true := by
  decide

lemma triPoly_nonneg_of_checkLeaf {X0 X1 Y0 Y1 : ℤ} (hX : X0 < X1) (hY : Y0 < Y1)
    (hchk : checkLeaf X0 X1 Y0 Y1 = true)
    {x y : ℝ} (hx0 : (X0 : ℝ) / 6400 ≤ x) (hx1 : x ≤ (X1 : ℝ) / 6400)
    (hy0 : (Y0 : ℝ) / 6400 ≤ y) (hy1 : y ≤ (Y1 : ℝ) / 6400) :
    0 ≤ triPoly x y := by
  have hXpos : (0 : ℝ) < (X1 : ℝ) - (X0 : ℝ) := by
    have : (X0 : ℝ) < (X1 : ℝ) := by exact_mod_cast hX
    linarith
  have hYpos : (0 : ℝ) < (Y1 : ℝ) - (Y0 : ℝ) := by
    have : (Y0 : ℝ) < (Y1 : ℝ) := by exact_mod_cast hY
    linarith
  let u : ℝ := (6400 * x - (X0 : ℝ)) / ((X1 : ℝ) - (X0 : ℝ))
  let v : ℝ := (6400 * y - (Y0 : ℝ)) / ((Y1 : ℝ) - (Y0 : ℝ))
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (le_of_lt hXpos)
  have hu1 : u ≤ 1 := (div_le_one hXpos).mpr (by linarith)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (le_of_lt hYpos)
  have hv1 : v ≤ 1 := (div_le_one hYpos).mpr (by linarith)
  have hx_eq : ((1 - u) * (X0 : ℝ) + u * (X1 : ℝ)) / 6400 = x := by
    dsimp only [u]; field_simp [ne_of_gt hXpos]; ring
  have hy_eq : ((1 - v) * (Y0 : ℝ) + v * (Y1 : ℝ)) / 6400 = y := by
    dsimp only [v]; field_simp [ne_of_gt hYpos]; ring
  have hcoeff : ∀ (i : Fin 4) (j : Fin 3), (0 : ℝ) ≤ (triBernsteinInt X0 X1 Y0 Y1 i j : ℝ) := by
    intro i j
    simp only [checkLeaf, List.all_eq_true, decide_eq_true_eq] at hchk
    have hpos : 0 < triBernsteinInt X0 X1 Y0 Y1 i j :=
      hchk i (List.mem_finRange i) j (List.mem_finRange j)
    exact_mod_cast le_of_lt hpos
  have hsum : 0 ≤ 6 * (6400 : ℝ) ^ 5 * triPoly x y := by
    rw [← hx_eq, ← hy_eq, triPoly_bernstein_eq]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (mul_nonneg (hcoeff i j) (B3_nonneg i hu0 hu1)) (B2_nonneg j hv0 hv1)
  nlinarith

lemma triPoly_nonneg_of_checkQT : ∀ (t : QT) (X0 X1 Y0 Y1 : ℤ),
    X0 < X1 → Y0 < Y1 → checkQT t X0 X1 Y0 Y1 = true →
    ∀ {x y : ℝ}, (X0 : ℝ) / 6400 ≤ x → x ≤ (X1 : ℝ) / 6400 →
      (Y0 : ℝ) / 6400 ≤ y → y ≤ (Y1 : ℝ) / 6400 → 0 ≤ triPoly x y
  | QT.leaf, X0, X1, Y0, Y1, hX, hY, hchk, _, _, hx0, hx1, hy0, hy1 =>
      triPoly_nonneg_of_checkLeaf hX hY hchk hx0 hx1 hy0 hy1
  | QT.split t00 t01 t10 t11, X0, X1, Y0, Y1, hX, hY, hchk, x, y, hx0, hx1, hy0, hy1 => by
      simp only [checkQT, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨hXm, hYm⟩, h00⟩, h01⟩, h10⟩, h11⟩
      set Xm : ℤ := (X0 + X1) / 2
      set Ym : ℤ := (Y0 + Y1) / 2
      have hX0m : X0 < Xm := by omega
      have hXm1 : Xm < X1 := by omega
      have hY0m : Y0 < Ym := by omega
      have hYm1 : Ym < Y1 := by omega
      rcases le_total x ((Xm : ℝ) / 6400) with hxL | hxR <;>
      rcases le_total y ((Ym : ℝ) / 6400) with hyL | hyR
      · exact triPoly_nonneg_of_checkQT t00 X0 Xm Y0 Ym hX0m hY0m h00 hx0 hxL hy0 hyL
      · exact triPoly_nonneg_of_checkQT t01 X0 Xm Ym Y1 hX0m hYm1 h01 hx0 hxL hyR hy1
      · exact triPoly_nonneg_of_checkQT t10 Xm X1 Y0 Ym hXm1 hY0m h10 hxR hx1 hy0 hyL
      · exact triPoly_nonneg_of_checkQT t11 Xm X1 Ym Y1 hXm1 hYm1 h11 hxR hx1 hyR hy1

/-- Exact positivity of `triPoly` on `[43/200, 157/200] × [43/200, 1/2]`. -/
theorem triPoly_nonneg_on_domain {x y : ℝ}
    (hx0 : (43 : ℝ) / 200 ≤ x) (hx1 : x ≤ (157 : ℝ) / 200)
    (hy0 : (43 : ℝ) / 200 ≤ y) (hy1 : y ≤ (1 : ℝ) / 2) :
    0 ≤ triPoly x y := by
  have h := triPoly_nonneg_of_checkQT triQuadTree 1376 5024 1376 3200
    (by omega) (by omega) triQuadTree_verified (x := x) (y := y)
  apply h <;> norm_num <;> linarith

/-- The analytic negative-edge margin inequality at $b = 43/200$: for $0 < y \le x$ with
$x + y \le 1$, twice the negative-edge coefficient is at least $2$. -/
theorem triangle_margin_ge_two {x y : ℝ} (hy_pos : 0 < y) (hyx : y ≤ x) (hsum : x + y ≤ 1) :
    2 ≤ (1 - 2 * ((43 : ℝ) / 200)) / x +
        max (x - (43 : ℝ) / 200) 0 * (1 / y - 1 / x + 1 / (1 - x)) +
        max (y - (43 : ℝ) / 200) 0 / (1 - y) := by
  set b : ℝ := 43 / 200
  have hx_pos : 0 < x := lt_of_lt_of_le hy_pos hyx
  have hx_lt1 : x < 1 := by linarith
  have hy_le_half : y ≤ 1 / 2 := by linarith
  have h1mx : 0 < 1 - x := by linarith
  have h1my : 0 < 1 - y := by linarith
  have hcoeff_nonneg : 0 ≤ 1 / y - 1 / x + 1 / (1 - x) := by
    have h1 : 1 / x ≤ 1 / y := one_div_le_one_div_of_le hy_pos hyx
    have h2 : 0 ≤ 1 / (1 - x) := by positivity
    linarith
  by_cases hxb : x < b
  · have h1 : 2 ≤ (1 - 2 * b) / x := by
      rw [le_div_iff₀ hx_pos]; dsimp only [b] at hxb ⊢; linarith
    have h2 : 0 ≤ max (x - b) 0 * (1 / y - 1 / x + 1 / (1 - x)) :=
      mul_nonneg (le_max_right _ _) hcoeff_nonneg
    have h3 : 0 ≤ max (y - b) 0 / (1 - y) := div_nonneg (le_max_right _ _) (le_of_lt h1my)
    linarith
  · push Not at hxb
    have hxb_eq : max (x - b) 0 = x - b := max_eq_left (by linarith)
    rw [hxb_eq]
    -- Clip y up to y' = max y b ∈ [b, 1/2]; this only decreases the expression
    let y' : ℝ := max y b
    have hy'_ge_b : b ≤ y' := le_max_right _ _
    have hy'_pos : 0 < y' := by dsimp only [b] at hy'_ge_b; linarith
    have hy'_le_half : y' ≤ 1 / 2 := max_le hy_le_half (by dsimp only [b]; norm_num)
    have h1my' : 0 < 1 - y' := by linarith
    have hclip :
        (1 - 2 * b) / x + (x - b) * (1 / y' - 1 / x + 1 / (1 - x)) + (y' - b) / (1 - y') ≤
        (1 - 2 * b) / x + (x - b) * (1 / y - 1 / x + 1 / (1 - x)) + max (y - b) 0 / (1 - y) := by
      by_cases hyb : y < b
      · have hy'_eq : y' = b := max_eq_right (le_of_lt hyb)
        have hmaxy : max (y - b) 0 = 0 := max_eq_right (by linarith)
        rw [hy'_eq, hmaxy]
        have hinv : 1 / b ≤ 1 / y := one_div_le_one_div_of_le hy_pos (le_of_lt hyb)
        have hmul : (x - b) * (1 / b - 1 / x + 1 / (1 - x)) ≤
            (x - b) * (1 / y - 1 / x + 1 / (1 - x)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        simp only [sub_self, zero_div, add_zero]
        linarith
      · push Not at hyb
        have hy'_eq : y' = y := max_eq_left hyb
        have hmaxy : max (y - b) 0 = y - b := max_eq_left (by linarith)
        rw [hy'_eq, hmaxy]
    suffices hclipped : 2 ≤ (1 - 2 * b) / x + (x - b) * (1 / y' - 1 / x + 1 / (1 - x)) +
        (y' - b) / (1 - y') by
      linarith
    by_cases hx1b : x ≤ 1 - b
    · -- Main domain [b, 1 - b] × [b, 1/2]: reduce to triPoly x y' ≥ 0
      have hx1b' : x ≤ (157 : ℝ) / 200 := by dsimp only [b] at hx1b; linarith
      have hpoly : 0 ≤ triPoly x y' := triPoly_nonneg_on_domain hxb hx1b' hy'_ge_b hy'_le_half
      have hdenom : 0 < 200 * x * y' * (1 - x) * (1 - y') := by positivity
      have halg :
          ((1 - 2 * b) / x + (x - b) * (1 / y' - 1 / x + 1 / (1 - x)) + (y' - b) / (1 - y') - 2) *
          (200 * x * y' * (1 - x) * (1 - y')) = triPoly x y' := by
        dsimp only [b, triPoly]
        field_simp [ne_of_gt hx_pos, ne_of_gt hy'_pos, ne_of_gt h1mx, ne_of_gt h1my']
        ring
      have hdiff_nn : 0 ≤ (1 - 2 * b) / x + (x - b) * (1 / y' - 1 / x + 1 / (1 - x)) +
          (y' - b) / (1 - y') - 2 := by
        by_contra hlt
        push Not at hlt
        have hneg : ((1 - 2 * b) / x + (x - b) * (1 / y' - 1 / x + 1 / (1 - x)) +
            (y' - b) / (1 - y') - 2) * (200 * x * y' * (1 - x) * (1 - y')) < 0 :=
          mul_neg_of_neg_of_pos hlt hdenom
        linarith
      linarith
    · -- High-x regime: x > 1 - b implies y ≤ 1 - x < b so y' = b, and (x - b)/b > 2 directly
      push Not at hx1b
      have hy_lt_b : y < b := by linarith
      have hy'_eq : y' = b := max_eq_right (le_of_lt hy_lt_b)
      rw [hy'_eq, sub_self, zero_div, add_zero]
      have hre : (1 - 2 * b) / x + (x - b) * (1 / b - 1 / x + 1 / (1 - x)) =
          (1 - b - x) / x + (x - b) / b + (x - b) / (1 - x) := by
        have hbne : b ≠ 0 := by dsimp only [b]; norm_num
        field_simp [ne_of_gt hx_pos, ne_of_gt h1mx, hbne]
        ring
      rw [hre]
      have hterm1 : -1 < (1 - b - x) / x := by
        rw [lt_div_iff₀ hx_pos]; dsimp only [b] at hx1b ⊢; linarith
      have hterm2 : 2 < (x - b) / b := by
        rw [lt_div_iff₀ (by dsimp only [b]; norm_num)]; dsimp only [b] at hx1b ⊢; linarith
      have hterm3 : 1 < (x - b) / (1 - x) := by
        rw [lt_div_iff₀ h1mx]; dsimp only [b] at hx1b ⊢; linarith
      linarith

end BernsteinCert

/-! ### 2. Self-Contained Unweighted & Weighted Proof of $P_3(43/200)$ -/

section TriangleProof

/-- Self-contained unweighted triangle decomposition theorem: every finite simple graph with
minimum degree at least $(1 - 43/200) n = 0.785 n$ admits a fractional $K_3$-decomposition. -/
theorem unweighted_triangle_base_43_200 : UnweightedThreshold 3 (43 / 200) := by
  intro n G _ hdeg
  by_cases hn : n = 0
  · subst hn
    exact ⟨fun _ => 0, fun _ => le_refl 0, fun _ h => absurd rfl h, fun u => Fin.elim0 u⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rcases exists_unweightedDecomp_or_farkas G (by norm_num : 2 ≤ 3) with
    hdec | ⟨p, hp_symm, hp_diag, hp_cl, hp_neg⟩
  · exact hdec
  · exfalso
    -- Every triangle {u, v, z} of G has nonnegative price sum p u v + p v z + p z u ≥ 0
    have htri_nn : ∀ u v z : Fin n, G.Adj u v → G.Adj v z → G.Adj z u →
        0 ≤ p u v + p v z + p z u := by
      intro u v z huv hvz hzu
      have hne_uv : u ≠ v := G.ne_of_adj huv
      have hne_vz : v ≠ z := G.ne_of_adj hvz
      have hne_zu : z ≠ u := G.ne_of_adj hzu
      have hcl : G.IsNClique 3 ({u, v, z} : Finset (Fin n)) := by
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          all_goals first
            | exact absurd rfl hab
            | exact huv
            | exact (G.adj_comm _ _).mp huv
            | exact hvz
            | exact (G.adj_comm _ _).mp hvz
            | exact hzu
            | exact (G.adj_comm _ _).mp hzu
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hne_vz]
          · simp [hne_uv, hne_zu.symm]
      have hsum := hp_cl {u, v, z} hcl
      have hexp : ∑ a ∈ ({u, v, z} : Finset (Fin n)), ∑ b ∈ ({u, v, z} : Finset (Fin n)), p a b =
          2 * (p u v + p v z + p z u) := by
        have hu_nm : u ∉ ({v, z} : Finset (Fin n)) := by simp [hne_uv, hne_zu.symm]
        have hv_nm : v ∉ ({z} : Finset (Fin n)) := by simp [hne_vz]
        simp only [Finset.sum_insert hu_nm, Finset.sum_insert hv_nm, Finset.sum_singleton]
        rw [hp_diag u, hp_diag v, hp_diag z, hp_symm v u, hp_symm z v, hp_symm u z]
        ring
      linarith
    -- Negative and nonnegative edge predicates
    let _ : DecidableRel (fun u v : Fin n => G.Adj u v ∧ p u v < 0) :=
      fun _ _ => Classical.propDecidable _
    let _ : DecidableRel (fun u v : Fin n => G.Adj u v ∧ 0 ≤ p u v) :=
      fun _ _ => Classical.propDecidable _
    let Neg : Fin n → Fin n → Prop := fun u v => G.Adj u v ∧ p u v < 0
    let Pos : Fin n → Fin n → Prop := fun u v => G.Adj u v ∧ 0 ≤ p u v
    have hNeg_symm : ∀ u v, Neg u v ↔ Neg v u := fun u v => by
      simp only [Neg, hp_symm u v, G.adj_comm]
    have hPos_symm : ∀ u v, Pos u v ↔ Pos v u := fun u v => by
      simp only [Pos, hp_symm u v, G.adj_comm]
    have hNeg_tf : ∀ u v z : Fin n, ¬ (Neg u v ∧ Neg v z ∧ Neg z u) := by
      rintro u v z ⟨h1, h2, h3⟩
      have hge := htri_nn u v z h1.1 h2.1 h3.1
      linarith [h1.2, h2.2, h3.2]
    let dNeg : Fin n → ℕ := fun u => (Finset.univ.filter (fun v => Neg u v)).card
    -- Symmetric discharging multiplier on ordered triples (u, v, z)
    let mult : Fin n → Fin n → Fin n → ℝ := fun u v z =>
      if Neg u v ∧ Neg u z ∧ Pos v z then 1 / (2 * (dNeg v : ℝ)) + 1 / (2 * (dNeg z : ℝ))
      else if Neg v u ∧ Neg v z ∧ Pos u z then 1 / (2 * (dNeg u : ℝ)) + 1 / (2 * (dNeg z : ℝ))
      else if Neg z u ∧ Neg z v ∧ Pos u v then 1 / (2 * (dNeg u : ℝ)) + 1 / (2 * (dNeg v : ℝ))
      else if Neg u v ∧ Pos u z ∧ Pos v z then 1 / (2 * max (dNeg u : ℝ) (dNeg v : ℝ))
      else if Neg u z ∧ Pos u v ∧ Pos v z then 1 / (2 * max (dNeg u : ℝ) (dNeg z : ℝ))
      else if Neg v z ∧ Pos u v ∧ Pos u z then 1 / (2 * max (dNeg v : ℝ) (dNeg z : ℝ))
      else 0
    have hmult_nn : ∀ u v z, 0 ≤ mult u v z := by
      intro u v z
      dsimp only [mult]
      split_ifs <;> positivity
    have hmult_tri : ∀ u v z, mult u v z ≠ 0 → G.Adj u v ∧ G.Adj v z ∧ G.Adj z u := by
      intro u v z hne
      dsimp only [mult] at hne
      split_ifs at hne with h1 h2 h3 h4 h5 h6
      · exact ⟨h1.1.1, h1.2.2.1, (G.adj_comm _ _).mp h1.2.1.1⟩
      · exact ⟨(G.adj_comm _ _).mp h2.1.1, h2.2.1.1, (G.adj_comm _ _).mp h2.2.2.1⟩
      · exact ⟨h3.2.2.1, (G.adj_comm _ _).mp h3.2.1.1, h3.1.1⟩
      · exact ⟨h4.1.1, h4.2.2.1, (G.adj_comm _ _).mp h4.2.1.1⟩
      · exact ⟨h5.2.1.1, h5.2.2.1, (G.adj_comm _ _).mp h5.1.1⟩
      · exact ⟨h6.2.1.1, h6.1.1, (G.adj_comm _ _).mp h6.2.2.1⟩
      · exact absurd rfl hne
    -- Symmetry of mult under cyclic permutation and transposition
    have hmult_swap12 : ∀ u v z, mult u v z = mult v u z := by
      intro u v z
      -- Check by splitting on the 3 edge signs
      by_cases hG : G.Adj u v ∧ G.Adj v z ∧ G.Adj z u
      · have hG' : G.Adj v u ∧ G.Adj u z ∧ G.Adj z v :=
          ⟨(G.adj_comm _ _).mp hG.1, (G.adj_comm _ _).mp hG.2.2, (G.adj_comm _ _).mp hG.2.1⟩
        have hN_uv : Neg u v ↔ Neg v u := hNeg_symm u v
        have hP_uv : Pos u v ↔ Pos v u := hPos_symm u v
        have hN_uz : Neg u z ↔ Neg z u := hNeg_symm u z
        have hP_uz : Pos u z ↔ Pos z u := hPos_symm u z
        have hN_vz : Neg v z ↔ Neg z v := hNeg_symm v z
        have hP_vz : Pos v z ↔ Pos z v := hPos_symm v z
        rcases lt_or_ge (p u v) 0 with huv | huv <;>
        rcases lt_or_ge (p u z) 0 with huz | huz <;>
        rcases lt_or_ge (p v z) 0 with hvz | hvz
        · exfalso
          exact hNeg_tf u v z ⟨⟨hG.1, huv⟩, ⟨hG.2.1, hvz⟩, ⟨hG.2.2, by rw [hp_symm z u]; exact huz⟩⟩
        all_goals
          dsimp only [mult]
          simp [Neg, Pos, hG.1, hG.2.1, hG.2.2, hG'.1, hG'.2.1, hG'.2.2,
            hp_symm v u, hp_symm z u, hp_symm z v, huv, huz, hvz,
            not_lt.mpr, not_le.mpr, max_comm, add_comm]
      · have h0L : mult u v z = 0 := by
          by_contra hne; exact hG (hmult_tri u v z hne)
        have h0R : mult v u z = 0 := by
          by_contra hne
          have ht := hmult_tri v u z hne
          exact hG ⟨(G.adj_comm _ _).mp ht.1, (G.adj_comm _ _).mp ht.2.2, (G.adj_comm _ _).mp ht.2.1⟩
        rw [h0L, h0R]
    have hmult_cyc : ∀ u v z, mult u v z = mult v z u := by
      intro u v z
      by_cases hG : G.Adj u v ∧ G.Adj v z ∧ G.Adj z u
      · have hG' : G.Adj v u ∧ G.Adj u z ∧ G.Adj z v :=
          ⟨(G.adj_comm _ _).mp hG.1, (G.adj_comm _ _).mp hG.2.2, (G.adj_comm _ _).mp hG.2.1⟩
        rcases lt_or_ge (p u v) 0 with huv | huv <;>
        rcases lt_or_ge (p u z) 0 with huz | huz <;>
        rcases lt_or_ge (p v z) 0 with hvz | hvz
        · exfalso
          exact hNeg_tf u v z ⟨⟨hG.1, huv⟩, ⟨hG.2.1, hvz⟩, ⟨hG.2.2, by rw [hp_symm z u]; exact huz⟩⟩
        all_goals
          dsimp only [mult]
          simp [Neg, Pos, hG.1, hG.2.1, hG.2.2, hG'.1, hG'.2.1, hG'.2.2,
            hp_symm v u, hp_symm z u, hp_symm z v, huv, huz, hvz,
            not_lt.mpr, not_le.mpr, max_comm, add_comm]
      · have h0L : mult u v z = 0 := by
          by_contra hne; exact hG (hmult_tri u v z hne)
        have h0R : mult v z u = 0 := by
          by_contra hne
          have ht := hmult_tri v z u hne
          exact hG ⟨ht.2.2, ht.1, ht.2.1⟩
        rw [h0L, h0R]
    -- Triple sum is nonnegative
    have htriple_nn : 0 ≤ ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
        mult u v z * (p u v + p v z + p z u) := by
      refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun z _ => ?_
      by_cases hm : mult u v z = 0
      · simp [hm]
      · have ht := hmult_tri u v z hm
        exact mul_nonneg (hmult_nn u v z) (htri_nn u v z ht.1 ht.2.1 ht.2.2)
    -- Rewrite triple sum as 3 * ∑ u, ∑ v, C(u, v) * p u v
    let C : Fin n → Fin n → ℝ := fun u v => ∑ z : Fin n, mult u v z
    have htriple_eq : ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
        mult u v z * (p u v + p v z + p z u) =
        3 * ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then C u v * p u v else 0) := by
      have hterm1 : ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, mult u v z * p u v =
          ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then C u v * p u v else 0) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_mul]
        by_cases huv : G.Adj u v
        · simp [C, huv]
        · simp only [huv, ↓reduceIte]
          have h0 : ∑ z : Fin n, mult u v z = 0 :=
            Finset.sum_eq_zero fun z _ => by_contra fun hm => huv (hmult_tri u v z hm).1
          rw [h0, zero_mul]
      have hterm2 : ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, mult u v z * p v z =
          ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, mult u v z * p u v := by
        calc ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, mult u v z * p v z
            = ∑ v : Fin n, ∑ u : Fin n, ∑ z : Fin n, mult u v z * p v z := Finset.sum_comm
          _ = ∑ v : Fin n, ∑ z : Fin n, ∑ u : Fin n, mult u v z * p v z :=
              Finset.sum_congr rfl fun v _ => Finset.sum_comm
          _ = ∑ v : Fin n, ∑ z : Fin n, ∑ u : Fin n, mult v z u * p v z := by
              refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ =>
                Finset.sum_congr rfl fun u _ => by rw [hmult_cyc]
      have hterm3 : ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, mult u v z * p z u =
          ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, mult u v z * p u v := by
        calc ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, mult u v z * p z u
            = ∑ u : Fin n, ∑ z : Fin n, ∑ v : Fin n, mult u v z * p z u :=
              Finset.sum_congr rfl fun u _ => Finset.sum_comm
          _ = ∑ z : Fin n, ∑ u : Fin n, ∑ v : Fin n, mult u v z * p z u := Finset.sum_comm
          _ = ∑ z : Fin n, ∑ u : Fin n, ∑ v : Fin n, mult z u v * p z u := by
              refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ =>
                Finset.sum_congr rfl fun v _ => by
                  rw [hmult_cyc z u v, hmult_cyc u v z]
      have hsplit : ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
            mult u v z * (p u v + p v z + p z u) =
          (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, mult u v z * p u v) +
          (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, mult u v z * p v z) +
          (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, mult u v z * p z u) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hsplit, hterm2, hterm3, hterm1]
      ring
    -- Upper bound on nonnegative edges: C u v ≤ 1
    have hC_pos : ∀ u v : Fin n, Pos u v → C u v ≤ 1 := by
      intro u v hPos_uv
      have hpt : ∀ z : Fin n, mult u v z ≤
          (if Neg u z then 1 / (2 * (dNeg u : ℝ)) else 0) +
          (if Neg v z then 1 / (2 * (dNeg v : ℝ)) else 0) := by
        intro z
        have hnotNeg_uv : ¬ Neg u v := fun h => not_lt_of_ge hPos_uv.2 h.2
        have hnotNeg_vu : ¬ Neg v u := fun h => hnotNeg_uv ((hNeg_symm u v).mpr h)
        have hmult_red : mult u v z =
            if Neg z u ∧ Neg z v ∧ Pos u v then 1 / (2 * (dNeg u : ℝ)) + 1 / (2 * (dNeg v : ℝ))
            else if Neg u z ∧ Pos u v ∧ Pos v z then 1 / (2 * max (dNeg u : ℝ) (dNeg z : ℝ))
            else if Neg v z ∧ Pos u v ∧ Pos u z then 1 / (2 * max (dNeg v : ℝ) (dNeg z : ℝ))
            else 0 := by
          dsimp only [mult]
          have ha : ¬ (Neg u v ∧ Neg u z ∧ Pos v z) := fun h => hnotNeg_uv h.1
          have hb : ¬ (Neg v u ∧ Neg v z ∧ Pos u z) := fun h => hnotNeg_vu h.1
          have hc : ¬ (Neg u v ∧ Pos u z ∧ Pos v z) := fun h => hnotNeg_uv h.1
          simp only [ha, hb, hc, ↓reduceIte]
        rw [hmult_red]
        by_cases h3 : Neg z u ∧ Neg z v ∧ Pos u v
        · have hNuz : Neg u z := (hNeg_symm u z).mpr h3.1
          have hNvz : Neg v z := (hNeg_symm v z).mpr h3.2.1
          rw [ite_eq_left_iff.mpr (fun h => absurd h3 h),
              ite_eq_left_iff.mpr (fun h => absurd hNuz h),
              ite_eq_left_iff.mpr (fun h => absurd hNvz h)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h3)]
          by_cases h5 : Neg u z ∧ Pos u v ∧ Pos v z
          · have hNuz : Neg u z := h5.1
            have hnotNvz : ¬ Neg v z := fun h => not_lt_of_ge h5.2.2.2 h.2
            rw [ite_eq_left_iff.mpr (fun h => absurd h5 h),
                ite_eq_left_iff.mpr (fun h => absurd hNuz h),
                ite_eq_right_iff.mpr (fun h => absurd h hnotNvz), add_zero]
            have hd_pos : (0 : ℝ) < (dNeg u : ℝ) := by
              have : 0 < dNeg u := Finset.card_pos.mpr ⟨z, by simp [hNuz]⟩
              exact Nat.cast_pos.mpr this
            exact one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
          · rw [ite_eq_right_iff.mpr (fun h => absurd h h5)]
            by_cases h6 : Neg v z ∧ Pos u v ∧ Pos u z
            · have hNvz : Neg v z := h6.1
              have hnotNuz : ¬ Neg u z := fun h => not_lt_of_ge h6.2.2.2 h.2
              rw [ite_eq_left_iff.mpr (fun h => absurd h6 h),
                  ite_eq_right_iff.mpr (fun h => absurd h hnotNuz),
                  ite_eq_left_iff.mpr (fun h => absurd hNvz h), zero_add]
              have hd_pos : (0 : ℝ) < (dNeg v : ℝ) := by
                have : 0 < dNeg v := Finset.card_pos.mpr ⟨z, by simp [hNvz]⟩
                exact Nat.cast_pos.mpr this
              exact one_div_le_one_div_of_le (by positivity)
                (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
            · rw [ite_eq_right_iff.mpr (fun h => absurd h h6)]
              apply add_nonneg <;> split_ifs <;> positivity
      have hsum_half : ∀ a : Fin n,
          ∑ z : Fin n, (if Neg a z then 1 / (2 * (dNeg a : ℝ)) else 0) ≤ 1 / 2 := by
        intro a
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        change (dNeg a : ℝ) * (1 / (2 * (dNeg a : ℝ))) ≤ 1 / 2
        by_cases hd0 : dNeg a = 0
        · simp [hd0]
        · have hdne : (dNeg a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
          have : (dNeg a : ℝ) * (1 / (2 * (dNeg a : ℝ))) = 1 / 2 := by field_simp [hdne]
          linarith
      calc C u v = ∑ z : Fin n, mult u v z := rfl
        _ ≤ ∑ z : Fin n, ((if Neg u z then 1 / (2 * (dNeg u : ℝ)) else 0) +
              (if Neg v z then 1 / (2 * (dNeg v : ℝ)) else 0)) :=
            Finset.sum_le_sum fun z _ => hpt z
        _ = (∑ z : Fin n, (if Neg u z then 1 / (2 * (dNeg u : ℝ)) else 0)) +
            (∑ z : Fin n, (if Neg v z then 1 / (2 * (dNeg v : ℝ)) else 0)) :=
            Finset.sum_add_distrib
        _ ≤ 1 / 2 + 1 / 2 := add_le_add (hsum_half u) (hsum_half v)
        _ = 1 := by norm_num
    -- Lower bound on negative edges: C u v ≥ 1 (using triangle_margin_ge_two)
    have hC_neg_ordered : ∀ u v : Fin n, Neg u v → dNeg v ≤ dNeg u → 1 ≤ C u v := by
      intro u v hNeg_uv hdv_le_du
      have hdu_pos_nat : 0 < dNeg u := Finset.card_pos.mpr ⟨v, by simp [hNeg_uv]⟩
      have hdv_pos_nat : 0 < dNeg v := Finset.card_pos.mpr ⟨u, by simp [(hNeg_symm u v).mp hNeg_uv]⟩
      have hdu_pos : (0 : ℝ) < (dNeg u : ℝ) := Nat.cast_pos.mpr hdu_pos_nat
      have hdv_pos : (0 : ℝ) < (dNeg v : ℝ) := Nat.cast_pos.mpr hdv_pos_nat
      -- Disjointness of N^-(u) and N^-(v) by triangle-freeness of Neg
      let Nu : Finset (Fin n) := Finset.univ.filter (fun z => Neg u z)
      let Nv : Finset (Fin n) := Finset.univ.filter (fun z => Neg v z)
      have hdisj_N : Disjoint Nu Nv := by
        rw [Finset.disjoint_left]
        intro z hzu hzv
        simp only [Nu, Nv, Finset.mem_filter, Finset.mem_univ, true_and] at hzu hzv
        exact hNeg_tf u v z ⟨hNeg_uv, hzv, (hNeg_symm u z).mp hzu⟩
      have hcard_sum : dNeg u + dNeg v ≤ n := by
        have h1 : (Nu ∪ Nv).card = dNeg u + dNeg v := Finset.card_union_of_disjoint hdisj_N
        have h2 : (Nu ∪ Nv).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        simpa using le_trans (le_of_eq h1.symm) h2
      -- Any z ∈ N^-(u) has dNeg z ≤ n - dNeg u (since N^-(z) is disjoint from N^-(u))
      have hdNeg_disj : ∀ a z : Fin n, Neg a z → dNeg z + dNeg a ≤ n := by
        intro a z hNaz
        let Na := Finset.univ.filter (fun w => Neg a w)
        let Nz := Finset.univ.filter (fun w => Neg z w)
        have hdisj : Disjoint Nz Na := by
          rw [Finset.disjoint_left]
          intro w hwz hwa
          simp only [Na, Nz, Finset.mem_filter, Finset.mem_univ, true_and] at hwz hwa
          exact hNeg_tf a z w ⟨hNaz, hwz, (hNeg_symm a w).mp hwa⟩
        have h1 : (Nz ∪ Na).card = dNeg z + dNeg a := Finset.card_union_of_disjoint hdisj
        have h2 : (Nz ∪ Na).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        simpa using le_trans (le_of_eq h1.symm) h2
      let b : ℝ := 43 / 200
      let x : ℝ := (dNeg u : ℝ) / (n : ℝ)
      let y : ℝ := (dNeg v : ℝ) / (n : ℝ)
      have hy_pos : 0 < y := div_pos hdv_pos hn_pos
      have hyx : y ≤ x := div_le_div_of_nonneg_right (by exact_mod_cast hdv_le_du) (le_of_lt hn_pos)
      have hxy_le1 : x + y ≤ 1 := by
        have h1 : (dNeg u : ℝ) + (dNeg v : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard_sum
        dsimp only [x, y]
        rw [← add_div, div_le_one hn_pos]
        exact h1
      -- Common neighborhood CN = N_G(u) ∩ N_G(v), and its two disjoint negative extensions
      let CN : Finset (Fin n) := Finset.univ.filter (fun z => G.Adj u z ∧ G.Adj v z)
      let Au : Finset (Fin n) := Finset.univ.filter (fun z => Neg u z ∧ G.Adj v z)
      let Av : Finset (Fin n) := Finset.univ.filter (fun z => Neg v z ∧ G.Adj u z)
      have hAu_sub : Au ⊆ CN := fun z hz => by
        simp only [Au, CN, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact ⟨hz.1.1, hz.2⟩
      have hAv_sub : Av ⊆ CN := fun z hz => by
        simp only [Av, CN, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact ⟨hz.2, hz.1.1⟩
      have hdisj_A : Disjoint Au Av := by
        rw [Finset.disjoint_left]
        intro z h1 h2
        simp only [Au, Av, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hNeg_tf u v z ⟨hNeg_uv, h2.1, (hNeg_symm u z).mp h1.1⟩
      -- Lower bounds on |CN|, |Au|, |Av|
      have hCN_card : (1 - 2 * b) * (n : ℝ) ≤ (CN.card : ℝ) := by
        let Gu := G.neighborFinset u
        let Gv := G.neighborFinset v
        have hCN_eq : CN = Gu ∩ Gv := by
          ext z
          simp only [CN, Gu, Gv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
            SimpleGraph.mem_neighborFinset]
        have hunion : (Gu ∪ Gv).card ≤ n := by
          simpa using Finset.card_le_card (Finset.subset_univ (Gu ∪ Gv))
        have hinc := Finset.card_union_add_card_inter Gu Gv
        have h1 : (Gu.card : ℝ) + (Gv.card : ℝ) ≤ (n : ℝ) + (CN.card : ℝ) := by
          rw [hCN_eq]
          have : Gu.card + Gv.card ≤ n + (Gu ∩ Gv).card := by omega
          exact_mod_cast this
        have hdu_G : (1 - b) * (n : ℝ) ≤ (Gu.card : ℝ) := hdeg u
        have hdv_G : (1 - b) * (n : ℝ) ≤ (Gv.card : ℝ) := hdeg v
        linarith
      have hAu_card : max (x - b) 0 * (n : ℝ) ≤ (Au.card : ℝ) := by
        have hnn : (0 : ℝ) ≤ (Au.card : ℝ) := Nat.cast_nonneg _
        have hxb_card : (x - b) * (n : ℝ) ≤ (Au.card : ℝ) := by
          let Gv := G.neighborFinset v
          have hAu_eq : Au = Nu ∩ Gv := by
            ext z
            simp only [Au, Nu, Gv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
              SimpleGraph.mem_neighborFinset]
          have hunion : (Nu ∪ Gv).card ≤ n := by
            simpa using Finset.card_le_card (Finset.subset_univ (Nu ∪ Gv))
          have hinc := Finset.card_union_add_card_inter Nu Gv
          have h1 : (Nu.card : ℝ) + (Gv.card : ℝ) ≤ (n : ℝ) + (Au.card : ℝ) := by
            rw [hAu_eq]
            have : Nu.card + Gv.card ≤ n + (Nu ∩ Gv).card := by omega
            exact_mod_cast this
          have hdv_G : (1 - b) * (n : ℝ) ≤ (Gv.card : ℝ) := hdeg v
          have hNu_eq : (Nu.card : ℝ) = x * (n : ℝ) := by
            dsimp only [x, dNeg, Nu]; field_simp [ne_of_gt hn_pos]
          linarith
        rcases le_total (x - b) 0 with hle | hge
        · rw [max_eq_right hle, zero_mul]; exact hnn
        · rw [max_eq_left hge]; exact hxb_card
      have hAv_card : max (y - b) 0 * (n : ℝ) ≤ (Av.card : ℝ) := by
        have hnn : (0 : ℝ) ≤ (Av.card : ℝ) := Nat.cast_nonneg _
        have hyb_card : (y - b) * (n : ℝ) ≤ (Av.card : ℝ) := by
          let Gu := G.neighborFinset u
          have hAv_eq : Av = Nv ∩ Gu := by
            ext z
            simp only [Av, Nv, Gu, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
              SimpleGraph.mem_neighborFinset]
          have hunion : (Nv ∪ Gu).card ≤ n := by
            simpa using Finset.card_le_card (Finset.subset_univ (Nv ∪ Gu))
          have hinc := Finset.card_union_add_card_inter Nv Gu
          have h1 : (Nv.card : ℝ) + (Gu.card : ℝ) ≤ (n : ℝ) + (Av.card : ℝ) := by
            rw [hAv_eq]
            have : Nv.card + Gu.card ≤ n + (Nv ∩ Gu).card := by omega
            exact_mod_cast this
          have hdu_G : (1 - b) * (n : ℝ) ≤ (Gu.card : ℝ) := hdeg u
          have hNv_eq : (Nv.card : ℝ) = y * (n : ℝ) := by
            dsimp only [y, dNeg, Nv]; field_simp [ne_of_gt hn_pos]
          linarith
        rcases le_total (y - b) 0 with hle | hge
        · rw [max_eq_right hle, zero_mul]; exact hnn
        · rw [max_eq_left hge]; exact hyb_card
      -- Pointwise lower bound on mult u v z for z ∈ CN
      have hpt_CN : ∀ z ∈ CN,
          1 / (2 * (dNeg u : ℝ)) +
          (if z ∈ Au then 1 / (2 * (dNeg v : ℝ)) - 1 / (2 * (dNeg u : ℝ)) +
            1 / (2 * ((1 - x) * (n : ℝ))) else 0) +
          (if z ∈ Av then 1 / (2 * ((1 - y) * (n : ℝ))) else 0) ≤ mult u v z := by
        intro z hz
        simp only [CN, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        have hNeg_vu : Neg v u := (hNeg_symm u v).mp hNeg_uv
        have hnotPos_uv : ¬ Pos u v := fun h => not_lt_of_ge h.2 hNeg_uv.2
        have hmax_uv : max (dNeg u : ℝ) (dNeg v : ℝ) = (dNeg u : ℝ) :=
          max_eq_left (by exact_mod_cast hdv_le_du)
        by_cases hzu : Neg u z
        · have hzAu : z ∈ Au := by simp [Au, hzu, hz.2]
          have hnotNvz : ¬ Neg v z := fun h => hNeg_tf u v z ⟨hNeg_uv, h, (hNeg_symm u z).mp hzu⟩
          have hzAv : z ∉ Av := fun h => by
            simp only [Av, Finset.mem_filter, Finset.mem_univ, true_and] at h
            exact hnotNvz h.1
          have hPos_vz : Pos v z := ⟨hz.2, by
            by_contra hlt; push Not at hlt; exact hnotNvz ⟨hz.2, hlt⟩⟩
          have hmult_eq : mult u v z = 1 / (2 * (dNeg v : ℝ)) + 1 / (2 * (dNeg z : ℝ)) := by
            dsimp only [mult]
            simp only [hNeg_uv, hzu, hPos_vz, and_self, ↓reduceIte]
          have hdz_pos : (0 : ℝ) < (dNeg z : ℝ) :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, by simp [(hNeg_symm u z).mp hzu]⟩)
          have hdz_le : (dNeg z : ℝ) ≤ (1 - x) * (n : ℝ) := by
            have h1 : (dNeg z : ℝ) + (dNeg u : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast hdNeg_disj u z hzu
            have h2 : x * (n : ℝ) = (dNeg u : ℝ) := by
              dsimp only [x]; field_simp [ne_of_gt hn_pos]
            linarith
          have hinv_z : 1 / (2 * ((1 - x) * (n : ℝ))) ≤ 1 / (2 * (dNeg z : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          simp only [hzAu, hzAv, ↓reduceIte, add_zero, hmult_eq]
          linarith
        · have hzAu : z ∉ Au := fun h => by
            simp only [Au, Finset.mem_filter, Finset.mem_univ, true_and] at h
            exact hzu h.1
          have hPos_uz : Pos u z := ⟨hz.1, by
            by_contra hlt; push Not at hlt; exact hzu ⟨hz.1, hlt⟩⟩
          by_cases hzv : Neg v z
          · have hzAv : z ∈ Av := by simp [Av, hzv, hz.1]
            have hmult_eq : mult u v z = 1 / (2 * (dNeg u : ℝ)) + 1 / (2 * (dNeg z : ℝ)) := by
              dsimp only [mult]
              have h1 : ¬ (Neg u v ∧ Neg u z ∧ Pos v z) := fun h => hzu h.2.1
              simp only [h1, hNeg_vu, hzv, hPos_uz, and_self, ↓reduceIte]
            have hdz_pos : (0 : ℝ) < (dNeg z : ℝ) :=
              Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, by simp [(hNeg_symm v z).mp hzv]⟩)
            have hdz_le : (dNeg z : ℝ) ≤ (1 - y) * (n : ℝ) := by
              have h1 : (dNeg z : ℝ) + (dNeg v : ℝ) ≤ (n : ℝ) := by
                exact_mod_cast hdNeg_disj v z hzv
              have h2 : y * (n : ℝ) = (dNeg v : ℝ) := by
                dsimp only [y]; field_simp [ne_of_gt hn_pos]
              linarith
            have hinv_z : 1 / (2 * ((1 - y) * (n : ℝ))) ≤ 1 / (2 * (dNeg z : ℝ)) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
            simp only [hzAu, hzAv, ↓reduceIte, add_zero, hmult_eq]
            linarith
          · have hzAv : z ∉ Av := fun h => by
              simp only [Av, Finset.mem_filter, Finset.mem_univ, true_and] at h
              exact hzv h.1
            have hPos_vz : Pos v z := ⟨hz.2, by
              by_contra hlt; push Not at hlt; exact hzv ⟨hz.2, hlt⟩⟩
            have hmult_eq : mult u v z = 1 / (2 * (dNeg u : ℝ)) := by
              dsimp only [mult]
              have h1 : ¬ (Neg u v ∧ Neg u z ∧ Pos v z) := fun h => hzu h.2.1
              have h2 : ¬ (Neg v u ∧ Neg v z ∧ Pos u z) := fun h => hzv h.2.1
              have h3 : ¬ (Neg z u ∧ Neg z v ∧ Pos u v) := fun h => hnotPos_uv h.2.2
              have h4 : Neg u v ∧ Pos u z ∧ Pos v z := ⟨hNeg_uv, hPos_uz, hPos_vz⟩
              rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
                  ite_eq_right_iff.mpr (fun h => absurd h h2),
                  ite_eq_right_iff.mpr (fun h => absurd h h3),
                  ite_eq_left_iff.mpr (fun h => absurd h4 h), hmax_uv]
            simp [hzAu, hzAv, hmult_eq]
      -- Sum pointwise lower bound over CN
      have hsum_CN :
          (CN.card : ℝ) / (2 * (dNeg u : ℝ)) +
          (Au.card : ℝ) * (1 / (2 * (dNeg v : ℝ)) - 1 / (2 * (dNeg u : ℝ)) +
            1 / (2 * ((1 - x) * (n : ℝ)))) +
          (Av.card : ℝ) * (1 / (2 * ((1 - y) * (n : ℝ)))) ≤ C u v := by
        have hle1 : ∑ z ∈ CN, mult u v z ≤ C u v :=
          Finset.sum_le_univ_sum_of_nonneg (fun z => hmult_nn u v z)
        have hle2 := Finset.sum_le_sum hpt_CN
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hle2
        have hs1 : ∑ _z ∈ CN, (1 / (2 * (dNeg u : ℝ))) = (CN.card : ℝ) / (2 * (dNeg u : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        have hs2 : ∑ z ∈ CN, (if z ∈ Au then 1 / (2 * (dNeg v : ℝ)) - 1 / (2 * (dNeg u : ℝ)) +
              1 / (2 * ((1 - x) * (n : ℝ))) else 0) =
            (Au.card : ℝ) * (1 / (2 * (dNeg v : ℝ)) - 1 / (2 * (dNeg u : ℝ)) +
              1 / (2 * ((1 - x) * (n : ℝ)))) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAu_sub,
              Finset.sum_const, nsmul_eq_mul]
        have hs3 : ∑ z ∈ CN, (if z ∈ Av then 1 / (2 * ((1 - y) * (n : ℝ))) else 0) =
            (Av.card : ℝ) * (1 / (2 * ((1 - y) * (n : ℝ)))) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAv_sub,
              Finset.sum_const, nsmul_eq_mul]
        rw [hs1, hs2, hs3] at hle2
        linarith
      -- Substitute cardinality lower bounds and rescale by 2
      have h1mx : 0 < 1 - x := by linarith
      have h1my : 0 < 1 - y := by linarith
      have hcoeff_Au : 0 ≤ 1 / (2 * (dNeg v : ℝ)) - 1 / (2 * (dNeg u : ℝ)) +
          1 / (2 * ((1 - x) * (n : ℝ))) := by
        have h1 : 1 / (2 * (dNeg u : ℝ)) ≤ 1 / (2 * (dNeg v : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith [show (dNeg v : ℝ) ≤ (dNeg u : ℝ) by exact_mod_cast hdv_le_du])
        have h2 : 0 ≤ 1 / (2 * ((1 - x) * (n : ℝ))) := by positivity
        linarith
      have hcoeff_Av : 0 ≤ 1 / (2 * ((1 - y) * (n : ℝ))) := by positivity
      have h2C :
          (1 - 2 * b) / x + max (x - b) 0 * (1 / y - 1 / x + 1 / (1 - x)) +
            max (y - b) 0 / (1 - y) ≤ 2 * C u v := by
        have hstep1 :
            ((1 - 2 * b) * (n : ℝ)) / (2 * (dNeg u : ℝ)) +
            (max (x - b) 0 * (n : ℝ)) * (1 / (2 * (dNeg v : ℝ)) - 1 / (2 * (dNeg u : ℝ)) +
              1 / (2 * ((1 - x) * (n : ℝ)))) +
            (max (y - b) 0 * (n : ℝ)) * (1 / (2 * ((1 - y) * (n : ℝ)))) ≤ C u v := by
          have ht1 : ((1 - 2 * b) * (n : ℝ)) / (2 * (dNeg u : ℝ)) ≤
              (CN.card : ℝ) / (2 * (dNeg u : ℝ)) :=
            div_le_div_of_nonneg_right hCN_card (by positivity)
          have ht2 := mul_le_mul_of_nonneg_right hAu_card hcoeff_Au
          have ht3 := mul_le_mul_of_nonneg_right hAv_card hcoeff_Av
          linarith
        have hident :
            2 * (((1 - 2 * b) * (n : ℝ)) / (2 * (dNeg u : ℝ)) +
            (max (x - b) 0 * (n : ℝ)) * (1 / (2 * (dNeg v : ℝ)) - 1 / (2 * (dNeg u : ℝ)) +
              1 / (2 * ((1 - x) * (n : ℝ)))) +
            (max (y - b) 0 * (n : ℝ)) * (1 / (2 * ((1 - y) * (n : ℝ))))) =
            (1 - 2 * b) / x + max (x - b) 0 * (1 / y - 1 / x + 1 / (1 - x)) +
              max (y - b) 0 / (1 - y) := by
          have hdu_eq : (dNeg u : ℝ) = x * (n : ℝ) := by dsimp only [x]; field_simp [ne_of_gt hn_pos]
          have hdv_eq : (dNeg v : ℝ) = y * (n : ℝ) := by dsimp only [y]; field_simp [ne_of_gt hn_pos]
          rw [hdu_eq, hdv_eq]
          have hx_pos : 0 < x := lt_of_lt_of_le hy_pos hyx
          field_simp [ne_of_gt hn_pos, ne_of_gt hx_pos, ne_of_gt hy_pos, ne_of_gt h1mx, ne_of_gt h1my]
        linarith
      have hmarg := triangle_margin_ge_two hy_pos hyx hxy_le1
      linarith
    have hC_neg : ∀ u v : Fin n, Neg u v → 1 ≤ C u v := by
      intro u v hNeg_uv
      rcases le_total (dNeg v) (dNeg u) with hle | hge
      · exact hC_neg_ordered u v hNeg_uv hle
      · have hC_sym : C u v = C v u := Finset.sum_congr rfl fun z _ => hmult_swap12 u v z
        rw [hC_sym]
        exact hC_neg_ordered v u ((hNeg_symm u v).mp hNeg_uv) hge
    -- Combine C_+ ≤ 1 and C_- ≥ 1 to contradict hp_neg
    have hfinal : ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then C u v * p u v else 0) ≤
        ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then p u v else 0) := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      by_cases huv : G.Adj u v
      · simp only [huv, ↓reduceIte]
        rcases lt_or_ge (p u v) 0 with hlt | hge
        · have hC1 : 1 ≤ C u v := hC_neg u v ⟨huv, hlt⟩
          nlinarith
        · have hC1 : C u v ≤ 1 := hC_pos u v ⟨huv, hge⟩
          nlinarith
      · simp [huv]
    linarith

/-- Self-contained weighted triangle base $P_3(43/200)$ for all real finite weighted graphs. -/
theorem self_contained_triangle_base : P_prop 3 (43 / 200) :=
  P_prop_of_unweighted (by norm_num) (by norm_num) (by norm_num) unweighted_triangle_base_43_200

end TriangleProof

end FractionalCliqueDecomp
