module

public import FractionalCliqueDecomp.Basic
public import FractionalCliqueDecomp.TriangleBase
public import FractionalCliqueDecomp.JointReweighting
public import FractionalCliqueDecomp.RegularK4
public import FractionalCliqueDecomp.Obstructions

/-!
# Main Theorems of the manuscript: Exact 42-Row Tables, Infinite Tails, Asymptotic $c_0$, and Flagship Bounds

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module assembles ALL flagship theorems of the manuscript completely end-to-end with ZERO custom
axioms, ZERO `sorry`, and ZERO `native_decide`:
1. **Self-Contained Branch** (zero external hypotheses):
   - `self_contained_k4_bound`: $\delta_{K_4}^* \le 0.879521$ (`P_prop 4 (120479 / 1000000)`).
   - `self_contained_delta_kr_bound`: for EVERY $r \ge 4$ and EVERY finite simple graph $G$ with
     $\delta(G) \ge (1 - 0.4157 / r) |V(G)|$, `HasFractionalCliqueDecomp G r`.
   - `self_contained_shifted_tail_bound`: for EVERY $r \ge 5000$, $\delta(G) \ge (1 - 0.46 / (r + 600)) |V(G)|$
     implies `HasFractionalCliqueDecomp G r`.
   - `asymptotic_c0_bound`: for EVERY $0 < c < c_0 = \frac{\sqrt{352} - 16}{6}$, there exist $r_0, L$
     such that $\delta(G) \ge (1 - c / (r + L)) |V(G)|$ implies `HasFractionalCliqueDecomp G r` for all
     $r \ge r_0$.
2. **Conditional Delcourt–Postle Branch** (takes `hDP : P_prop 3 (1 / 4)` as an **EXPLICIT** hypothesis,
   ZERO axioms!):
   - `conditional_k4_bound`: $\delta_{K_4}^* \le 0.871726$ (`P_prop 4 (128274 / 1000000)`).
   - `conditional_delta_kr_bound`: for EVERY $r \ge 4$ and EVERY finite simple graph $G$ with
     $\delta(G) \ge (1 - 0.4228 / r) |V(G)|$, `HasFractionalCliqueDecomp G r`.
   - `conditional_delcourt_postle_bounds`: packages `0.871726`, `1 - 0.4228 / r`, and regular `0.8599`
     under a single explicit hypothesis `hDP : UnweightedThreshold 3 (1 / 4)`.
3. **Obstructions & Three-Part Exactness** (re-exported from `Obstructions.lean`):
   - `theorem_c_lower_bound`, `k5_explicit_witness_08404`, `k5_lower_bound_beats_dhlp`,
     and `three_part_exact_threshold` ($6 - 3\sqrt{3}$).
-/

@[expose] public section

namespace FractionalCliqueDecomp

/-! ### 1. Exact Rational Step Transfer & Uniform Infinite Tail Certificate -/

section CertificateEngine

/-- Rational step certificate predicate in `ℚ`, cast seamlessly to `StepCert` over `ℝ`. -/
def StepCertRat (r : ℕ) (b d z h : ℚ) : Prop :=
  4 ≤ r ∧ 0 < d ∧ 0 < z ∧ z < 1 ∧ 0 < h ∧ h < 1 ∧
  0 < (1 - z - 2 * d) - 2 * h / (r : ℚ) ∧
  ((r : ℚ) - 1) * d ^ 2 / 4 + d * z + h / (r : ℚ) ≤
    z * ((1 - z - 2 * d) - 2 * h / (r : ℚ)) ∧
  ((r : ℚ) * d ^ 2 / ((1 - z - 2 * d) + d ^ 2) +
   ((r : ℚ) * ((h / (r : ℚ)) ^ 2 + (d + h / (r : ℚ)) *
      (((r : ℚ) - 1) * d ^ 2 / 4 + d * z + h / (r : ℚ))) /
      (2 * ((1 - z - 2 * d) - 2 * h / (r : ℚ))) + 2 * d * h) /
   (1 - z - 2 * d)) / ((r : ℚ) - 2) ≤ h ∧
  ((r : ℚ) * ((d + h / (r : ℚ)) ^ 2 + (d + h / (r : ℚ)) *
      (((r : ℚ) - 1) * d ^ 2 / 4 + d * z + h / (r : ℚ))) /
      (2 * ((1 - z - 2 * d) - 2 * h / (r : ℚ))) + 2 * d * h) /
  (((r : ℚ) - 2) * (1 - z - d)) ≤ h ∧
  ((r : ℚ) * (d + (d + h / (r : ℚ)) ^ 2 / (2 * ((1 - z - 2 * d) - 2 * h / (r : ℚ)))) + 2 * h) /
  (((r : ℚ) - 2) * (1 - z - 2 * d)) ≤ 1 ∧
  (d + h) / (1 - z - d) ≤ b

lemma stepCert_of_rat {r : ℕ} {b d z h : ℚ} (hR : StepCertRat r b d z h) :
    StepCert r (b : ℝ) (d : ℝ) (z : ℝ) (h : ℝ) := by
  rcases hR with ⟨hr, hd, hz0, hz1, hh0, hh1, hs, hJ, hrow_d, hrow_0, hcap, hlink⟩
  exact {
    hr := hr
    hd := by exact_mod_cast hd
    hz0 := by exact_mod_cast hz0
    hz1 := by exact_mod_cast hz1
    hh0 := by exact_mod_cast hh0
    hh1 := by exact_mod_cast hh1
    hs_pos := by exact_mod_cast hs
    hJ := by exact_mod_cast hJ
    hrow_d := by exact_mod_cast hrow_d
    hrow_0 := by exact_mod_cast hrow_0
    hcap := by exact_mod_cast hcap
    hlink := by exact_mod_cast hlink
  }

lemma step_transfer_rat {r : ℕ} {b d z h : ℚ} (hR : StepCertRat r b d z h)
    (hPrev : P_prop (r - 1) (b : ℝ)) : P_prop r (d : ℝ) :=
  step_transfer (stepCert_of_rat hR) hPrev

/-- Scalar tail certificate ensuring `StepCert r (c/(r-1+L)) (c/(r+L)) (Z/(r+L)) (B/(r+L)^2)`
uniformly for ALL `r ≥ 4` with `1 / r ≤ t` and ALL shifts `L : ℕ`! -/
structure TailCert (c Z B t : ℝ) : Prop where
  hc0 : 0 < c
  hc1 : c < 1
  hZ0 : 0 < Z
  hZ1 : Z < 1
  hB0 : 0 < B
  hB1 : B < 1
  ht0 : 0 < t
  ht1 : t < 1 / 2
  hD0 : 0 < 1 - (Z + 2 * c) * t
  hs0 : 0 < (1 - (Z + 2 * c) * t) - 2 * B * t ^ 3
  hJ0 : c ^ 2 / 4 + c * Z * t + B * t ^ 2 ≤ Z * ((1 - (Z + 2 * c) * t) - 2 * B * t ^ 3)
  hrow_d0 :
      c ^ 2 + (B ^ 2 * t ^ 3 + (c + B * t ^ 2) * (c ^ 2 / 4 + c * Z * t + B * t ^ 2)) /
        (2 * ((1 - (Z + 2 * c) * t) - 2 * B * t ^ 3)) + 2 * c * B * t ^ 2 ≤
      B * (1 - 2 * t) * (1 - (Z + 2 * c) * t)
  hrow_00 :
      ((c + B * t ^ 2) ^ 2 + (c + B * t ^ 2) * (c ^ 2 / 4 + c * Z * t + B * t ^ 2)) /
        (2 * ((1 - (Z + 2 * c) * t) - 2 * B * t ^ 3)) + 2 * c * B * t ^ 2 ≤
      B * (1 - 2 * t) * (1 - (Z + 2 * c) * t)
  hcap0 :
      c * t + (c * t + B * t ^ 3) ^ 2 / (2 * ((1 - (Z + 2 * c) * t) - 2 * B * t ^ 3)) + 2 * B * t ^ 3 ≤
      (1 - 2 * t) * (1 - (Z + 2 * c) * t)
  hlink0 : B ≤ c * (1 - Z - c)

set_option maxHeartbeats 400000 in
/-- Uniform verification that `TailCert c Z B t` implies `StepCert` at every `r ≥ 4` with `1 / r ≤ t`
and every nonnegative shift `L : ℕ`. -/
theorem stepCert_of_tailCert {c Z B t : ℝ} (hT : TailCert c Z B t)
    {r L : ℕ} (hr : 4 ≤ r) (hrt : 1 / (r : ℝ) ≤ t) :
    StepCert r (c / (((r - 1 : ℕ) : ℝ) + (L : ℝ))) (c / ((r : ℝ) + (L : ℝ)))
      (Z / ((r : ℝ) + (L : ℝ))) (B / ((r : ℝ) + (L : ℝ)) ^ 2) := by
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hrL_pos : (0 : ℝ) < (r : ℝ) + (L : ℝ) := by linarith
  set x : ℝ := 1 / ((r : ℝ) + (L : ℝ))
  have hx_pos : 0 < x := div_pos one_pos hrL_pos
  have hx_le_inv_r : x ≤ 1 / (r : ℝ) := one_div_le_one_div_of_le hr_pos (by linarith)
  have hx_le_t : x ≤ t := le_trans hx_le_inv_r hrt
  have hx_lt_half : x < 1 / 2 := lt_of_le_of_lt hx_le_t hT.ht1
  have hrx_le1 : (r : ℝ) * x ≤ 1 := by
    dsimp only [x]; rw [mul_one_div, div_le_one hrL_pos]; linarith
  have hr1x_le1 : ((r : ℝ) - 1) * x ≤ 1 := by linarith [hrx_le1, hx_pos]
  have hx_div_r : x / (r : ℝ) ≤ t ^ 2 := by
    have h1 : x * (1 / (r : ℝ)) ≤ t * t := mul_le_mul hx_le_t hrt (by positivity) (le_of_lt hT.ht0)
    linarith [show x / (r : ℝ) = x * (1 / (r : ℝ)) by ring, show t ^ 2 = t * t by ring]
  have hx2_div_r : x ^ 2 / (r : ℝ) ≤ t ^ 3 := by
    have h1 : x ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (le_of_lt hx_pos) hx_le_t 2
    have h2 : x ^ 2 * (1 / (r : ℝ)) ≤ t ^ 2 * t := mul_le_mul h1 hrt (by positivity) (sq_nonneg t)
    linarith [show x ^ 2 / (r : ℝ) = x ^ 2 * (1 / (r : ℝ)) by ring, show t ^ 3 = t ^ 2 * t by ring]
  have hx2_div_r2 : x ^ 2 / (r : ℝ) ^ 2 ≤ t ^ 3 := by
    have h1 : x ^ 2 / (r : ℝ) ^ 2 = (x ^ 2 / (r : ℝ)) * (1 / (r : ℝ)) := by ring
    have h2 : 1 / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
    have h3 : 0 ≤ x ^ 2 / (r : ℝ) := by positivity
    have := mul_le_of_le_one_right h3 h2
    linarith
  set d : ℝ := c * x
  set z : ℝ := Z * x
  set h : ℝ := B * x ^ 2
  have hd_eq : c / ((r : ℝ) + (L : ℝ)) = d := by dsimp only [d, x]; ring
  have hz_eq : Z / ((r : ℝ) + (L : ℝ)) = z := by dsimp only [z, x]; ring
  have hh_eq : B / ((r : ℝ) + (L : ℝ)) ^ 2 = h := by
    dsimp only [h, x]; rw [div_pow, one_pow]; ring
  have hb_eq : c / (((r - 1 : ℕ) : ℝ) + (L : ℝ)) = c * x / (1 - x) := by
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ r)]; norm_num
    rw [hcast]
    have hne1 : (r : ℝ) - 1 + (L : ℝ) ≠ 0 := by linarith
    have hne2 : (r : ℝ) + (L : ℝ) ≠ 0 := ne_of_gt hrL_pos
    have hden : 1 - x = ((r : ℝ) - 1 + (L : ℝ)) / ((r : ℝ) + (L : ℝ)) := by
      dsimp only [x]; field_simp [hne2]; ring
    rw [hden]; dsimp only [x]; field_simp [hne1, hne2]
  rw [hd_eq, hz_eq, hh_eq, hb_eq]
  set D0 : ℝ := 1 - (Z + 2 * c) * t
  set s0 : ℝ := D0 - 2 * B * t ^ 3
  set J0 : ℝ := c ^ 2 / 4 + c * Z * t + B * t ^ 2
  set V0 : ℝ := B ^ 2 * t ^ 3 + (c + B * t ^ 2) * J0
  have hD_ge : D0 ≤ 1 - z - 2 * d := by
    dsimp only [D0, z, d]
    have h1 : (Z + 2 * c) * x ≤ (Z + 2 * c) * t :=
      mul_le_mul_of_nonneg_left hx_le_t (by linarith [hT.hZ0, hT.hc0])
    linarith
  have hD_pos : 0 < 1 - z - 2 * d := lt_of_lt_of_le hT.hD0 hD_ge
  have hE_ge : D0 ≤ 1 - z - d := by dsimp only [d]; linarith [hD_ge, mul_pos hT.hc0 hx_pos]
  have hE_pos : 0 < 1 - z - d := lt_of_lt_of_le hT.hD0 hE_ge
  have hs_ge : s0 ≤ (1 - z - 2 * d) - 2 * h / (r : ℝ) := by
    dsimp only [s0, h]
    have h1 : 2 * (B * x ^ 2) / (r : ℝ) ≤ 2 * B * t ^ 3 := by
      have : 2 * (B * x ^ 2) / (r : ℝ) = 2 * B * (x ^ 2 / (r : ℝ)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hx2_div_r (by linarith [hT.hB0])
    linarith
  have hs_pos : 0 < (1 - z - 2 * d) - 2 * h / (r : ℝ) := lt_of_lt_of_le hT.hs0 hs_ge
  set s := (1 - z - 2 * d) - 2 * h / (r : ℝ)
  set D := 1 - z - 2 * d
  set E := 1 - z - d
  set A := d + h / (r : ℝ)
  set J := ((r : ℝ) - 1) * d ^ 2 / 4 + d * z + h / (r : ℝ)
  have hJ_le : J ≤ J0 * x := by
    dsimp only [J, J0, d, z, h]
    have h1 : ((r : ℝ) - 1) * (c * x) ^ 2 / 4 ≤ (c ^ 2 / 4) * x := by
      have hid : ((r : ℝ) - 1) * (c * x) ^ 2 / 4 = (((r : ℝ) - 1) * x) * ((c ^ 2 / 4) * x) := by ring
      rw [hid]; exact mul_le_of_le_one_left (by have := hT.hc0; positivity) hr1x_le1
    have h2 : c * x * (Z * x) ≤ (c * Z * t) * x := by
      have hid : c * x * (Z * x) = (c * Z * x) * x := by ring
      rw [hid]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_le_t (by have := hT.hc0; have := hT.hZ0; positivity)) (le_of_lt hx_pos)
    have h3 : B * x ^ 2 / (r : ℝ) ≤ (B * t ^ 2) * x := by
      have hid : B * x ^ 2 / (r : ℝ) = (B * (x / (r : ℝ))) * x := by ring
      rw [hid]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_div_r (le_of_lt hT.hB0)) (le_of_lt hx_pos)
    linarith
  have hA_le : A ≤ (c + B * t ^ 2) * x := by
    dsimp only [A, d, h]
    have h1 : B * x ^ 2 / (r : ℝ) ≤ (B * t ^ 2) * x := by
      have hid : B * x ^ 2 / (r : ℝ) = (B * (x / (r : ℝ))) * x := by ring
      rw [hid]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_div_r (le_of_lt hT.hB0)) (le_of_lt hx_pos)
    linarith
  have hA_nn : 0 ≤ A := by dsimp only [A, d, h]; have := hT.hc0; have := hT.hB0; positivity
  have hJ_nn : 0 ≤ J := by
    have hr1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith
    have hc0 := hT.hc0; have hZ0 := hT.hZ0; have hB0 := hT.hB0
    dsimp only [J, d, z, h]; positivity
  have hJ0_nn : 0 ≤ J0 := by dsimp only [J0]; have := hT.hc0; have := hT.hZ0; have := hT.hB0; have := hT.ht0; positivity
  have hV_le : (h / (r : ℝ)) ^ 2 + A * J ≤ V0 * x ^ 2 := by
    have ht1 : (h / (r : ℝ)) ^ 2 ≤ (B ^ 2 * t ^ 3) * x ^ 2 := by
      dsimp only [h]
      have hid : (B * x ^ 2 / (r : ℝ)) ^ 2 = (B ^ 2 * (x ^ 2 / (r : ℝ) ^ 2)) * x ^ 2 := by ring
      rw [hid]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2_div_r2 (sq_nonneg B)) (sq_nonneg x)
    have ht2 : A * J ≤ ((c + B * t ^ 2) * J0) * x ^ 2 := by
      have := mul_le_mul hA_le hJ_le hJ_nn (by have := hT.hc0; have := hT.hB0; have := hT.ht0; positivity)
      linarith [show ((c + B * t ^ 2) * x) * (J0 * x) = ((c + B * t ^ 2) * J0) * x ^ 2 by ring]
    dsimp only [V0]; linarith
  have hk_ge : (r : ℝ) * (1 - 2 * t) ≤ (r : ℝ) - 2 := by
    have : 2 ≤ 2 * t * (r : ℝ) := by
      have := (div_le_iff₀ hr_pos).mp hrt; linarith
    linarith
  have h1m2t_pos : 0 < 1 - 2 * t := by linarith [hT.ht1]
  have h2dh_le : 2 * d * h ≤ (r : ℝ) * x ^ 2 * (2 * c * B * t ^ 2) := by
    dsimp only [d, h]
    have hid : 2 * (c * x) * (B * x ^ 2) = (r : ℝ) * x ^ 2 * (2 * c * B * (x / (r : ℝ))) := by
      field_simp [ne_of_gt hr_pos]
    rw [hid]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hx_div_r (by have := hT.hc0; have := hT.hB0; positivity))
      (by positivity)
  refine {
    hr := hr
    hd := mul_pos hT.hc0 hx_pos
    hz0 := mul_pos hT.hZ0 hx_pos
    hz1 := by dsimp only [z]; nlinarith [hT.hZ1, hx_lt_half]
    hh0 := mul_pos hT.hB0 (sq_pos_of_pos hx_pos)
    hh1 := by
      dsimp only [h]
      have hx2 : x ^ 2 < 1 := by nlinarith
      have h1 : B * x ^ 2 ≤ B * 1 := mul_le_mul_of_nonneg_left (le_of_lt hx2) (le_of_lt hT.hB0)
      linarith [hT.hB1]
    hs_pos := hs_pos
    hJ := by
      calc J ≤ J0 * x := hJ_le
        _ ≤ (Z * s0) * x := mul_le_mul_of_nonneg_right hT.hJ0 (le_of_lt hx_pos)
        _ = z * s0 := by dsimp only [z]; ring
        _ ≤ z * s := mul_le_mul_of_nonneg_left hs_ge (le_of_lt (mul_pos hT.hZ0 hx_pos))
    hrow_d := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < (r : ℝ) - 2)]
      have ht1 : (r : ℝ) * d ^ 2 / (D + d ^ 2) ≤ (r : ℝ) * x ^ 2 * c ^ 2 / D0 := by
        have hnum : (r : ℝ) * d ^ 2 = (r : ℝ) * x ^ 2 * c ^ 2 := by dsimp only [d]; ring
        rw [hnum]
        exact div_le_div_of_nonneg_left (by positivity) hT.hD0 (by linarith [sq_nonneg d])
      have ht2 : ((r : ℝ) * ((h / (r : ℝ)) ^ 2 + A * J) / (2 * s) + 2 * d * h) / D ≤
          ((r : ℝ) * x ^ 2 * (V0 / (2 * s0) + 2 * c * B * t ^ 2)) / D0 := by
        have hnum_le : (r : ℝ) * ((h / (r : ℝ)) ^ 2 + A * J) / (2 * s) + 2 * d * h ≤
            (r : ℝ) * x ^ 2 * (V0 / (2 * s0) + 2 * c * B * t ^ 2) := by
          have h1 : (r : ℝ) * ((h / (r : ℝ)) ^ 2 + A * J) / (2 * s) ≤
              (r : ℝ) * (V0 * x ^ 2) / (2 * s0) := by
            calc (r : ℝ) * ((h / (r : ℝ)) ^ 2 + A * J) / (2 * s)
                ≤ (r : ℝ) * (V0 * x ^ 2) / (2 * s) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV_le (le_of_lt hr_pos)) (by linarith)
              _ ≤ (r : ℝ) * (V0 * x ^ 2) / (2 * s0) :=
                  div_le_div_of_nonneg_left (by have := hT.hc0; have := hT.hB0; have := hT.ht0; dsimp only [V0]; positivity)
                    (by linarith [hT.hs0]) (by linarith)
          linarith [h1, h2dh_le, show (r : ℝ) * (V0 * x ^ 2) / (2 * s0) + (r : ℝ) * x ^ 2 * (2 * c * B * t ^ 2) =
              (r : ℝ) * x ^ 2 * (V0 / (2 * s0) + 2 * c * B * t ^ 2) by ring]
        calc ((r : ℝ) * ((h / (r : ℝ)) ^ 2 + A * J) / (2 * s) + 2 * d * h) / D
            ≤ ((r : ℝ) * x ^ 2 * (V0 / (2 * s0) + 2 * c * B * t ^ 2)) / D :=
              div_le_div_of_nonneg_right hnum_le (le_of_lt hD_pos)
          _ ≤ ((r : ℝ) * x ^ 2 * (V0 / (2 * s0) + 2 * c * B * t ^ 2)) / D0 :=
              div_le_div_of_nonneg_left
                (by have := hT.hc0; have := hT.hB0; have := hT.ht0; have := hT.hs0; dsimp only [V0]; positivity)
                hT.hD0 hD_ge
      have hcomb : (r : ℝ) * x ^ 2 * c ^ 2 / D0 +
          (r : ℝ) * x ^ 2 * (V0 / (2 * s0) + 2 * c * B * t ^ 2) / D0 ≤
          ((r : ℝ) - 2) * h := by
        have hfac : (r : ℝ) * x ^ 2 * c ^ 2 / D0 +
            (r : ℝ) * x ^ 2 * (V0 / (2 * s0) + 2 * c * B * t ^ 2) / D0 =
            (r : ℝ) * x ^ 2 * ((c ^ 2 + V0 / (2 * s0) + 2 * c * B * t ^ 2) / D0) := by ring
        rw [hfac]
        have hle_B : (c ^ 2 + V0 / (2 * s0) + 2 * c * B * t ^ 2) / D0 ≤ B * (1 - 2 * t) :=
          (div_le_iff₀ hT.hD0).mpr hT.hrow_d0
        calc (r : ℝ) * x ^ 2 * ((c ^ 2 + V0 / (2 * s0) + 2 * c * B * t ^ 2) / D0)
            ≤ (r : ℝ) * x ^ 2 * (B * (1 - 2 * t)) := mul_le_mul_of_nonneg_left hle_B (by positivity)
          _ = ((r : ℝ) * (1 - 2 * t)) * (B * x ^ 2) := by ring
          _ ≤ ((r : ℝ) - 2) * h := mul_le_mul_of_nonneg_right hk_ge (by have := hT.hB0; positivity)
      linarith [ht1, ht2, hcomb]
    hrow_0 := by
      rw [div_le_iff₀ (mul_pos (by linarith : (0 : ℝ) < (r : ℝ) - 2) hE_pos)]
      have hA2_le : A ^ 2 + A * J ≤ ((c + B * t ^ 2) ^ 2 + (c + B * t ^ 2) * J0) * x ^ 2 := by
        have h1 : A ^ 2 ≤ ((c + B * t ^ 2) * x) ^ 2 := pow_le_pow_left₀ hA_nn hA_le 2
        have h2 : A * J ≤ ((c + B * t ^ 2) * x) * (J0 * x) :=
          mul_le_mul hA_le hJ_le hJ_nn (by have := hT.hc0; have := hT.hB0; have := hT.ht0; positivity)
        linarith [show ((c + B * t ^ 2) * x) ^ 2 + ((c + B * t ^ 2) * x) * (J0 * x) =
            ((c + B * t ^ 2) ^ 2 + (c + B * t ^ 2) * J0) * x ^ 2 by ring]
      have hnum_le : (r : ℝ) * (A ^ 2 + A * J) / (2 * s) + 2 * d * h ≤
          (r : ℝ) * x ^ 2 * (((c + B * t ^ 2) ^ 2 + (c + B * t ^ 2) * J0) / (2 * s0) + 2 * c * B * t ^ 2) := by
        have h1 : (r : ℝ) * (A ^ 2 + A * J) / (2 * s) ≤
            (r : ℝ) * (((c + B * t ^ 2) ^ 2 + (c + B * t ^ 2) * J0) * x ^ 2) / (2 * s0) := by
          calc (r : ℝ) * (A ^ 2 + A * J) / (2 * s)
              ≤ (r : ℝ) * (((c + B * t ^ 2) ^ 2 + (c + B * t ^ 2) * J0) * x ^ 2) / (2 * s) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA2_le (le_of_lt hr_pos)) (by linarith)
            _ ≤ (r : ℝ) * (((c + B * t ^ 2) ^ 2 + (c + B * t ^ 2) * J0) * x ^ 2) / (2 * s0) :=
                div_le_div_of_nonneg_left
                  (by have := hT.hc0; have := hT.hB0; have := hT.ht0; positivity)
                  (by linarith [hT.hs0]) (by linarith)
        linarith [h1, h2dh_le,
          show (r : ℝ) * (((c + B * t ^ 2) ^ 2 + (c + B * t ^ 2) * J0) * x ^ 2) / (2 * s0) +
              (r : ℝ) * x ^ 2 * (2 * c * B * t ^ 2) =
              (r : ℝ) * x ^ 2 * (((c + B * t ^ 2) ^ 2 + (c + B * t ^ 2) * J0) / (2 * s0) + 2 * c * B * t ^ 2) by ring]
      calc (r : ℝ) * (A ^ 2 + A * J) / (2 * s) + 2 * d * h
          ≤ (r : ℝ) * x ^ 2 * (((c + B * t ^ 2) ^ 2 + (c + B * t ^ 2) * J0) / (2 * s0) + 2 * c * B * t ^ 2) := hnum_le
        _ ≤ (r : ℝ) * x ^ 2 * (B * (1 - 2 * t) * D0) :=
            mul_le_mul_of_nonneg_left hT.hrow_00 (by positivity)
        _ = (B * x ^ 2) * (((r : ℝ) * (1 - 2 * t)) * D0) := by ring
        _ ≤ h * (((r : ℝ) - 2) * E) := by
            have hprod : ((r : ℝ) * (1 - 2 * t)) * D0 ≤ ((r : ℝ) - 2) * E :=
              mul_le_mul hk_ge hE_ge (le_of_lt hT.hD0) (by linarith)
            exact mul_le_mul_of_nonneg_left hprod (by have := hT.hB0; positivity)
    hcap := by
      rw [div_le_one (mul_pos (by linarith : (0 : ℝ) < (r : ℝ) - 2) hD_pos)]
      have hA_t : A ≤ c * t + B * t ^ 3 := by
        calc A ≤ (c + B * t ^ 2) * x := hA_le
          _ ≤ (c + B * t ^ 2) * t := mul_le_mul_of_nonneg_left hx_le_t (by have := hT.hc0; have := hT.hB0; have := hT.ht0; positivity)
          _ = c * t + B * t ^ 3 := by ring
      have hLHS : (r : ℝ) * (d + A ^ 2 / (2 * s)) + 2 * h ≤
          (r : ℝ) * (c * t + (c * t + B * t ^ 3) ^ 2 / (2 * s0) + 2 * B * t ^ 3) := by
        have hd_t : d ≤ c * t := mul_le_mul_of_nonneg_left hx_le_t (le_of_lt hT.hc0)
        have hA2_s : A ^ 2 / (2 * s) ≤ (c * t + B * t ^ 3) ^ 2 / (2 * s0) := by
          calc A ^ 2 / (2 * s) ≤ (c * t + B * t ^ 3) ^ 2 / (2 * s) :=
                div_le_div_of_nonneg_right (pow_le_pow_left₀ hA_nn hA_t 2) (by linarith)
            _ ≤ (c * t + B * t ^ 3) ^ 2 / (2 * s0) :=
                div_le_div_of_nonneg_left (sq_nonneg _) (by linarith [hT.hs0]) (by linarith)
        have h2h : 2 * h ≤ (r : ℝ) * (2 * B * t ^ 3) := by
          dsimp only [h]
          have hid : 2 * (B * x ^ 2) = (r : ℝ) * (2 * B * (x ^ 2 / (r : ℝ))) := by field_simp [ne_of_gt hr_pos]
          rw [hid]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx2_div_r (by linarith [hT.hB0])) (le_of_lt hr_pos)
        have hsum : d + A ^ 2 / (2 * s) ≤ c * t + (c * t + B * t ^ 3) ^ 2 / (2 * s0) := add_le_add hd_t hA2_s
        have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt hr_pos)
        linarith
      have hRHS : (r : ℝ) * ((1 - 2 * t) * D0) ≤ ((r : ℝ) - 2) * D := by
        calc (r : ℝ) * ((1 - 2 * t) * D0) = ((r : ℝ) * (1 - 2 * t)) * D0 := by ring
          _ ≤ ((r : ℝ) - 2) * D := mul_le_mul hk_ge hD_ge (le_of_lt hT.hD0) (by linarith)
      have hmid := mul_le_mul_of_nonneg_left hT.hcap0 (le_of_lt hr_pos)
      linarith
    hlink := by
      rw [div_le_div_iff₀ hE_pos (by linarith : 0 < 1 - x)]
      dsimp only [d, z, h, E]
      have hdiff : c * x * (1 - Z * x - c * x) - (c * x + B * x ^ 2) * (1 - x) =
          x ^ 2 * (c * (1 - Z - c) - B + B * x) := by ring
      have hge0 : 0 ≤ x ^ 2 * (c * (1 - Z - c) - B + B * x) :=
        mul_nonneg (sq_nonneg x) (by linarith [hT.hlink0, mul_pos hT.hB0 hx_pos])
      linarith
  }

/-- Induction along a verified infinite tail `TailCert c Z B t` starting at `r₀` with shift `L`. -/
theorem tail_induction {c Z B t : ℝ} (hT : TailCert c Z B t)
    {r₀ L : ℕ} (hr₀ : 3 ≤ r₀) (ht : 1 / ((r₀ : ℝ) + 1) ≤ t)
    (hbase : P_prop r₀ (c / ((r₀ : ℝ) + (L : ℝ)))) :
    ∀ r : ℕ, r₀ ≤ r → P_prop r (c / ((r : ℝ) + (L : ℝ))) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    have hk4 : 4 ≤ k + 1 := by omega
    have hkt : 1 / ((k + 1 : ℕ) : ℝ) ≤ t := by
      have h1 : ((r₀ : ℝ) + 1) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r₀ + 1 ≤ k + 1)
      exact le_trans (one_div_le_one_div_of_le (by positivity) h1) ht
    have hstep := stepCert_of_tailCert hT (L := L) hk4 hkt
    have hprev : P_prop (k + 1 - 1) (c / (((k + 1 - 1 : ℕ) : ℝ) + (L : ℝ))) := by
      simpa using ih
    exact step_transfer hstep hprev

end CertificateEngine

/-! ### 2. Self-Contained Branch: 21 Rows ($r = 4..24$), Tail ($r \ge 25$), Shifted Tail ($r \ge 5000$), and $c_0$ -/

section SelfContainedBranch

private lemma sc_row_4  : P_prop 4  ((120479 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b := 43/200)          (d := 120479/1000000) (z := 4541005/100000000) (h := 5885007/100000000) (by unfold StepCertRat; norm_num) (by simpa using self_contained_triangle_base)
private lemma sc_row_5  : P_prop 5  (( 88701 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b := 120479/1000000)  (d :=  88701/1000000) (z := 1646813/100000000) (h := 1910496/100000000) (by unfold StepCertRat; norm_num) sc_row_4
private lemma sc_row_6  : P_prop 6  (( 71373 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  88701/1000000)  (d :=  71373/1000000) (z := 1042103/100000000) (h := 1007084/100000000) (by unfold StepCertRat; norm_num) sc_row_5
private lemma sc_row_7  : P_prop 7  (( 60169 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  71373/1000000)  (d :=  60169/1000000) (z :=  782550/100000000) (h :=  634926/100000000) (by unfold StepCertRat; norm_num) sc_row_6
private lemma sc_row_8  : P_prop 8  (( 52225 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  60169/1000000)  (d :=  52225/1000000) (z :=  637083/100000000) (h :=  441615/100000000) (by unfold StepCertRat; norm_num) sc_row_7
private lemma sc_row_9  : P_prop 9  (( 46254 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  52225/1000000)  (d :=  46254/1000000) (z :=  542902/100000000) (h :=  327051/100000000) (by unfold StepCertRat; norm_num) sc_row_8
private lemma sc_row_10 : P_prop 10 (( 41579 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  46254/1000000)  (d :=  41579/1000000) (z :=  476193/100000000) (h :=  253024/100000000) (by unfold StepCertRat; norm_num) sc_row_9
private lemma sc_row_11 : P_prop 11 (( 37807 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  41579/1000000)  (d :=  37807/1000000) (z :=  426012/100000000) (h :=  202170/100000000) (by unfold StepCertRat; norm_num) sc_row_10
private lemma sc_row_12 : P_prop 12 (( 34692 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  37807/1000000)  (d :=  34692/1000000) (z :=  386611/100000000) (h :=  165597/100000000) (by unfold StepCertRat; norm_num) sc_row_11
private lemma sc_row_13 : P_prop 13 (( 32071 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  34692/1000000)  (d :=  32071/1000000) (z :=  354663/100000000) (h :=  138337/100000000) (by unfold StepCertRat; norm_num) sc_row_12
private lemma sc_row_14 : P_prop 14 (( 29833 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  32071/1000000)  (d :=  29833/1000000) (z :=  328142/100000000) (h :=  117440/100000000) (by unfold StepCertRat; norm_num) sc_row_13
private lemma sc_row_15 : P_prop 15 (( 27897 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  29833/1000000)  (d :=  27897/1000000) (z :=  305679/100000000) (h :=  101035/100000000) (by unfold StepCertRat; norm_num) sc_row_14
private lemma sc_row_16 : P_prop 16 (( 26205 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  27897/1000000)  (d :=  26205/1000000) (z :=  286373/100000000) (h :=   87909/100000000) (by unfold StepCertRat; norm_num) sc_row_15
private lemma sc_row_17 : P_prop 17 (( 24713 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  26205/1000000)  (d :=  24713/1000000) (z :=  269574/100000000) (h :=   77235/100000000) (by unfold StepCertRat; norm_num) sc_row_16
private lemma sc_row_18 : P_prop 18 (( 23386 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  24713/1000000)  (d :=  23386/1000000) (z :=  254780/100000000) (h :=   68424/100000000) (by unfold StepCertRat; norm_num) sc_row_17
private lemma sc_row_19 : P_prop 19 (( 22198 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  23386/1000000)  (d :=  22198/1000000) (z :=  241644/100000000) (h :=   61064/100000000) (by unfold StepCertRat; norm_num) sc_row_18
private lemma sc_row_20 : P_prop 20 (( 21128 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  22198/1000000)  (d :=  21128/1000000) (z :=  229892/100000000) (h :=   54851/100000000) (by unfold StepCertRat; norm_num) sc_row_19
private lemma sc_row_21 : P_prop 21 (( 20159 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  21128/1000000)  (d :=  20159/1000000) (z :=  219307/100000000) (h :=   49556/100000000) (by unfold StepCertRat; norm_num) sc_row_20
private lemma sc_row_22 : P_prop 22 (( 19277 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  20159/1000000)  (d :=  19277/1000000) (z :=  209714/100000000) (h :=   45003/100000000) (by unfold StepCertRat; norm_num) sc_row_21
private lemma sc_row_23 : P_prop 23 (( 18470 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  19277/1000000)  (d :=  18470/1000000) (z :=  200959/100000000) (h :=   41056/100000000) (by unfold StepCertRat; norm_num) sc_row_22
private lemma sc_row_24 : P_prop 24 (( 17729 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  18470/1000000)  (d :=  17729/1000000) (z :=  192940/100000000) (h :=   37613/100000000) (by unfold StepCertRat; norm_num) sc_row_23

private lemma sc_tail_cert : TailCert (4157 / 10000) (1 / 20) (11 / 50) (1 / 25) := by
  constructor <;> norm_num

private lemma sc_shifted_tail_cert : TailCert (46 / 100) (53 / 1000) (22397 / 100000) (1 / 5000) := by
  constructor <;> norm_num

/-- **Self-Contained Weighted Uniform Theorem**: for EVERY `r ≥ 4`, `P_prop r (0.4157 / r)` holds
with zero external assumptions! -/
theorem self_contained_P_prop_all_r {r : ℕ} (hr : 4 ≤ r) :
    P_prop r ((4157 / 10000 : ℝ) / (r : ℝ)) := by
  by_cases h24 : r ≤ 24
  · interval_cases r
    · exact P_prop_mono (by push_cast; norm_num) sc_row_4
    · exact P_prop_mono (by push_cast; norm_num) sc_row_5
    · exact P_prop_mono (by push_cast; norm_num) sc_row_6
    · exact P_prop_mono (by push_cast; norm_num) sc_row_7
    · exact P_prop_mono (by push_cast; norm_num) sc_row_8
    · exact P_prop_mono (by push_cast; norm_num) sc_row_9
    · exact P_prop_mono (by push_cast; norm_num) sc_row_10
    · exact P_prop_mono (by push_cast; norm_num) sc_row_11
    · exact P_prop_mono (by push_cast; norm_num) sc_row_12
    · exact P_prop_mono (by push_cast; norm_num) sc_row_13
    · exact P_prop_mono (by push_cast; norm_num) sc_row_14
    · exact P_prop_mono (by push_cast; norm_num) sc_row_15
    · exact P_prop_mono (by push_cast; norm_num) sc_row_16
    · exact P_prop_mono (by push_cast; norm_num) sc_row_17
    · exact P_prop_mono (by push_cast; norm_num) sc_row_18
    · exact P_prop_mono (by push_cast; norm_num) sc_row_19
    · exact P_prop_mono (by push_cast; norm_num) sc_row_20
    · exact P_prop_mono (by push_cast; norm_num) sc_row_21
    · exact P_prop_mono (by push_cast; norm_num) sc_row_22
    · exact P_prop_mono (by push_cast; norm_num) sc_row_23
    · exact P_prop_mono (by push_cast; norm_num) sc_row_24
  · have h24_base : P_prop 24 ((4157 / 10000 : ℝ) / ((24 : ℕ) + (0 : ℕ) : ℝ)) :=
      P_prop_mono (by push_cast; norm_num) sc_row_24
    have htail := tail_induction sc_tail_cert (r₀ := 24) (L := 0) (by omega) (by norm_num) h24_base r (by omega)
    simpa using htail

/-- **Self-Contained $K_4$ Threshold $\le 0.879521$**: every finite simple graph $G$ with
$\delta(G) \ge 0.879521\,|V(G)|$ admits a fractional $K_4$-decomposition (zero external assumptions). -/
theorem self_contained_k4_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, (879521 / 1000000 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G 4 := by
  refine hasFractionalCliqueDecomp_of_P_prop G (d := 120479 / 1000000) (by simpa using sc_row_4) ?_
  intro v; have := hmin v; linarith

/-- **Self-Contained Uniform $K_r$ Theorem (Theorem B, self-contained)**: for EVERY $r \ge 4$ and
EVERY finite simple graph $G$ with $\delta(G) \ge (1 - 0.4157 / r)|V(G)|$, $G$ admits a fractional
$K_r$-decomposition (zero external assumptions!). -/
theorem self_contained_delta_kr_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 4 ≤ r)
    (hmin : ∀ v : V, (1 - (4157 / 10000 : ℝ) / (r : ℝ)) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G r :=
  hasFractionalCliqueDecomp_of_P_prop G (self_contained_P_prop_all_r hr) hmin

/-- **Self-Contained Shifted Tail Theorem ($r \ge 5000$)**: for EVERY $r \ge 5000$ and EVERY finite
simple graph $G$ with $\delta(G) \ge (1 - 0.46 / (r + 600))|V(G)|$, $G$ admits a fractional
$K_r$-decomposition. -/
theorem self_contained_shifted_tail_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 5000 ≤ r)
    (hmin : ∀ v : V, (1 - (46 / 100 : ℝ) / ((r : ℝ) + 600)) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G r := by
  have hbase_4999 : P_prop 4999 ((46 / 100 : ℝ) / ((4999 : ℕ) + (600 : ℕ) : ℝ)) :=
    P_prop_mono (by norm_num) (self_contained_P_prop_all_r (r := 4999) (by omega))
  have hP := tail_induction sc_shifted_tail_cert (r₀ := 4999) (L := 600) (by omega) (by norm_num)
    hbase_4999 r (by omega)
  refine hasFractionalCliqueDecomp_of_P_prop G (d := (46 / 100 : ℝ) / ((r : ℝ) + 600)) ?_ hmin
  simpa using hP

/-- The asymptotic leading deficit constant $c_0 = \frac{\sqrt{352} - 16}{6} \approx 0.460277$. -/
noncomputable def c0_const : ℝ := (Real.sqrt 352 - 16) / 6

lemma c0_const_eq : 2 * c0_const + (3 / 8 : ℝ) * c0_const ^ 2 = 1 := by
  dsimp only [c0_const]
  have hsq : Real.sqrt 352 ^ 2 = 352 := Real.sq_sqrt (by norm_num)
  have h1 : 2 * ((Real.sqrt 352 - 16) / 6) + (3 / 8 : ℝ) * ((Real.sqrt 352 - 16) / 6) ^ 2 =
      Real.sqrt 352 ^ 2 / 96 - 256 / 96 := by ring
  rw [h1, hsq]; norm_num

lemma c0_const_bounds : (460277 / 1000000 : ℝ) < c0_const ∧ c0_const < 460278 / 1000000 := by
  have hsq : Real.sqrt 352 ^ 2 = 352 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 352 := Real.sqrt_nonneg 352
  dsimp only [c0_const]
  constructor <;> nlinarith

set_option maxHeartbeats 400000 in
/-- **Asymptotic Leading Constant Theorem (Theorem B, asymptotic)**: for EVERY `0 < c < c_0 = (√352 - 16)/6`,
there exist `r₀ ≥ 4` and `L : ℕ` such that for ALL `r ≥ r₀`, every finite simple graph $G$ with
$\delta(G) \ge (1 - c / (r + L)) |V(G)|$ admits a fractional $K_r$-decomposition! -/
theorem asymptotic_c0_bound {c : ℝ} (hc0 : 0 < c) (hcc : c < c0_const) :
    ∃ r₀ L : ℕ, 4 ≤ r₀ ∧ ∀ (r : ℕ), r₀ ≤ r →
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v : V, (1 - c / ((r : ℝ) + (L : ℝ))) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) →
        HasFractionalCliqueDecomp G r := by
  -- From 2 c + (3/8) c^2 < 1, choose explicit strict parameters Z, B and small t > 0!
  have hc_lt1 : c < 1 := lt_trans hcc (lt_trans c0_const_bounds.2 (by norm_num))
  have hgap : 0 < 1 - 2 * c - (3 / 8 : ℝ) * c ^ 2 := by
    have h1 := c0_const_eq
    have h2 : 0 < c0_const := lt_trans (by norm_num) c0_const_bounds.1
    nlinarith
  let δ : ℝ := (1 - 2 * c - (3 / 8 : ℝ) * c ^ 2) / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let Z : ℝ := c ^ 2 / 4 + δ * c
  let B : ℝ := c ^ 2 + c ^ 3 / 8 + δ * c
  have hZ0 : 0 < Z := by dsimp only [Z]; positivity
  have hB0 : 0 < B := by dsimp only [B]; positivity
  have hZ1 : Z < 1 := by
    dsimp only [Z, δ]; nlinarith
  have hB1 : B < 1 := by
    dsimp only [B, δ]; nlinarith
  have hlink_strict : B < c * (1 - Z - c) := by
    dsimp only [B, Z, δ]
    have hid : c * (1 - (c ^ 2 / 4 + (1 - 2 * c - 3 / 8 * c ^ 2) / 4 * c) - c) -
        (c ^ 2 + c ^ 3 / 8 + (1 - 2 * c - 3 / 8 * c ^ 2) / 4 * c) =
        c * (1 - 2 * c - 3 / 8 * c ^ 2) * (3 - c) / 4 := by ring
    have h3c : 0 < 3 - c := by linarith
    have : 0 < c * (1 - 2 * c - 3 / 8 * c ^ 2) * (3 - c) / 4 := by positivity
    linarith
  -- Choose t' > 0 small enough that all TailCert inequalities hold cleanly!
  let t' : ℝ := min (1 / 1000) (δ * c / 40)
  have ht'0 : 0 < t' := lt_min (by norm_num) (by positivity)
  have ht'_le1 : t' ≤ 1 / 1000 := min_le_left _ _
  have ht'_leδ : t' ≤ δ * c / 40 := min_le_right _ _
  have ht'2_le : t' ^ 2 ≤ t' / 1000 := by
    have : t' * t' ≤ t' * (1 / 1000) := mul_le_mul_of_nonneg_left ht'_le1 (le_of_lt ht'0)
    linarith [sq t']
  have ht'3_le : t' ^ 3 ≤ t' / 1000000 := by
    have : t' ^ 2 * t' ≤ (t' / 1000) * (1 / 1000) := mul_le_mul ht'2_le ht'_le1 (le_of_lt ht'0) (by positivity)
    linarith [show t' ^ 3 = t' ^ 2 * t' by ring]
  set D0 := 1 - (Z + 2 * c) * t'
  set s0 := D0 - 2 * B * t' ^ 3
  set J0 := c ^ 2 / 4 + c * Z * t' + B * t' ^ 2
  set V0 := B ^ 2 * t' ^ 3 + (c + B * t' ^ 2) * J0
  have hD0'_ge : 1 - 3 * t' ≤ D0 := by
    dsimp only [D0]
    have : (Z + 2 * c) * t' ≤ 3 * t' := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt ht'0)
    linarith
  have hD0'_pos : 0 < D0 := by linarith
  have hs0'_ge : 1 - 4 * t' ≤ s0 := by
    dsimp only [s0]
    have h2B : 2 * B * t' ^ 3 ≤ t' := by
      have : 2 * B * t' ^ 3 ≤ 2 * 1 * (t' / 1000000) :=
        mul_le_mul (by linarith) ht'3_le (by positivity) (by norm_num)
      linarith
    linarith
  have hs0'_pos : 0 < s0 := by linarith
  have hcZ_le1 : c * Z ≤ 1 := by
    have := mul_le_mul (le_of_lt hc_lt1) (le_of_lt hZ1) (le_of_lt hZ0) (by norm_num); linarith
  have hBt2_le : B * t' ^ 2 ≤ t' / 1000 := by
    have := mul_le_mul (le_of_lt hB1) ht'2_le (sq_nonneg t') (by norm_num); linarith
  have hJ0_le : J0 ≤ c ^ 2 / 4 + 2 * t' := by
    dsimp only [J0]
    have h1 : c * Z * t' ≤ t' := mul_le_of_le_one_left (le_of_lt ht'0) hcZ_le1
    linarith
  have hJ0_nn : 0 ≤ J0 := by dsimp only [J0]; positivity
  have hRHS_ge : B * (1 - 9 * t') ≤ B * (1 - 2 * t') * D0 := by
    have h1 : 1 - 9 * t' ≤ (1 - 2 * t') * (1 - 3 * t') := by
      have : (1 - 2 * t') * (1 - 3 * t') - (1 - 9 * t') = t' * (4 + 6 * t') := by ring
      have : 0 ≤ t' * (4 + 6 * t') := mul_nonneg (le_of_lt ht'0) (by linarith)
      linarith
    have h2 : (1 - 2 * t') * (1 - 3 * t') ≤ (1 - 2 * t') * D0 :=
      mul_le_mul_of_nonneg_left hD0'_ge (by linarith)
    have h3 : B * (1 - 9 * t') ≤ B * ((1 - 2 * t') * D0) :=
      mul_le_mul_of_nonneg_left (le_trans h1 h2) (le_of_lt hB0)
    linarith [mul_assoc B (1 - 2 * t') D0]
  have h2cB_le : 2 * c * B * t' ^ 2 ≤ 2 * t' := by
    have h1 : 2 * c * B ≤ 2 := by
      have := mul_le_mul (le_of_lt hc_lt1) (le_of_lt hB1) (le_of_lt hB0) (by norm_num); linarith
    have := mul_le_mul h1 ht'2_le (sq_nonneg t') (by norm_num); linarith
  have hT_cert : TailCert c Z B t' := {
    hc0 := hc0
    hc1 := hc_lt1
    hZ0 := hZ0
    hZ1 := hZ1
    hB0 := hB0
    hB1 := hB1
    ht0 := ht'0
    ht1 := by linarith
    hD0 := hD0'_pos
    hs0 := hs0'_pos
    hJ0 := by
      have h2 : Z * (1 - 4 * t') ≤ Z * s0 := mul_le_mul_of_nonneg_left hs0'_ge (le_of_lt hZ0)
      have h3 : Z * (4 * t') ≤ 4 * t' := mul_le_of_le_one_left (by linarith) (le_of_lt hZ1)
      have hZ_eq : Z = c ^ 2 / 4 + δ * c := rfl
      linarith [hJ0_le, h2, h3, show Z * (1 - 4 * t') = Z - Z * (4 * t') by ring]
    hrow_d0 := by
      have hV0_le : V0 ≤ c ^ 3 / 4 + 4 * t' := by
        dsimp only [V0]
        have hB2_le1 : B ^ 2 ≤ 1 := by
          have := mul_le_mul (le_of_lt hB1) (le_of_lt hB1) (le_of_lt hB0) (by norm_num)
          linarith [sq B]
        have h1 : B ^ 2 * t' ^ 3 ≤ t' := by
          have := mul_le_mul hB2_le1 ht'3_le (by positivity) (by norm_num); linarith
        have h2 : (c + B * t' ^ 2) * J0 ≤ c ^ 3 / 4 + 3 * t' := by
          have hprod : (c + B * t' ^ 2) * J0 ≤ (c + t' / 1000) * (c ^ 2 / 4 + 2 * t') :=
            mul_le_mul (by linarith) hJ0_le hJ0_nn (by linarith)
          have hdiff : (c + t' / 1000) * (c ^ 2 / 4 + 2 * t') - (c ^ 3 / 4 + 3 * t') =
              t' * (2 * c - 3 + c ^ 2 / 4000 + t' / 500) := by ring
          have hc2_le1 : c ^ 2 ≤ 1 := by
            have := mul_le_mul (le_of_lt hc_lt1) (le_of_lt hc_lt1) (le_of_lt hc0) (by norm_num)
            linarith [sq c]
          have hneg : t' * (2 * c - 3 + c ^ 2 / 4000 + t' / 500) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht'0) (by linarith)
          linarith
        linarith
      have hV0_div : V0 / (2 * s0) ≤ (c ^ 3 / 4 + 4 * t') / (2 * (1 - 4 * t')) :=
        div_le_div₀ (by positivity) hV0_le (by linarith) (by linarith)
      have hneed : c ^ 2 + (c ^ 3 / 4 + 4 * t') / (2 * (1 - 4 * t')) + 2 * t' ≤ B * (1 - 9 * t') := by
        have hden : 0 < 2 * (1 - 4 * t') := by linarith
        suffices hclear : c ^ 3 / 4 + 4 * t' ≤ (B * (1 - 9 * t') - c ^ 2 - 2 * t') * (2 * (1 - 4 * t')) by
          have := (div_le_iff₀ hden).mpr hclear; linarith
        have hB_eq : B = c ^ 2 + c ^ 3 / 8 + δ * c := rfl
        have hlin_lo : c ^ 3 / 8 + δ * c - 11 * t' ≤ B * (1 - 9 * t') - c ^ 2 - 2 * t' := by
          have h9B : 9 * B * t' ≤ 9 * t' := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt ht'0)
          linarith [show B * (1 - 9 * t') = B - 9 * B * t' by ring]
        have hmul_lo : (c ^ 3 / 8 + δ * c - 11 * t') * (2 * (1 - 4 * t')) ≤
            (B * (1 - 9 * t') - c ^ 2 - 2 * t') * (2 * (1 - 4 * t')) :=
          mul_le_mul_of_nonneg_right hlin_lo (le_of_lt hden)
        have hexp : (c ^ 3 / 8 + δ * c - 11 * t') * (2 * (1 - 4 * t')) - (c ^ 3 / 4 + 4 * t') =
            2 * δ * c - t' * (26 + c ^ 3 + 8 * δ * c - 88 * t') := by ring
        have hc3_le1 : c ^ 3 ≤ 1 := by
          have hc2 : c ^ 2 ≤ 1 := by
            have := mul_le_mul (le_of_lt hc_lt1) (le_of_lt hc_lt1) (le_of_lt hc0) (by norm_num)
            linarith [sq c]
          have := mul_le_mul hc2 (le_of_lt hc_lt1) (le_of_lt hc0) (by norm_num)
          linarith [show c ^ 3 = c ^ 2 * c by ring]
        have hδc_le1 : δ * c ≤ 1 := by
          have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; linarith [sq_nonneg c]
          have := mul_le_mul hδ_le1 (le_of_lt hc_lt1) (le_of_lt hc0) (by norm_num); linarith
        have hbr : t' * (26 + c ^ 3 + 8 * δ * c - 88 * t') ≤ 35 * t' := by
          have := mul_le_mul_of_nonneg_left (by linarith : 26 + c ^ 3 + 8 * δ * c - 88 * t' ≤ 35) (le_of_lt ht'0)
          linarith
        linarith
      linarith
    hrow_00 := by
      have hnum_le : (c + B * t' ^ 2) ^ 2 + (c + B * t' ^ 2) * J0 ≤ c ^ 2 + c ^ 3 / 4 + 6 * t' := by
        have hsq_le : (c + B * t' ^ 2) ^ 2 ≤ c ^ 2 + 3 * t' := by
          have h1 : (c + B * t' ^ 2) ^ 2 ≤ (c + t' / 1000) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
          have h2 : (c + t' / 1000) ^ 2 - (c ^ 2 + 3 * t') = t' * (c / 500 + t' / 1000000 - 3) := by ring
          have h3 : t' * (c / 500 + t' / 1000000 - 3) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht'0) (by linarith)
          linarith
        have h2 : (c + B * t' ^ 2) * J0 ≤ c ^ 3 / 4 + 3 * t' := by
          have hprod : (c + B * t' ^ 2) * J0 ≤ (c + t' / 1000) * (c ^ 2 / 4 + 2 * t') :=
            mul_le_mul (by linarith) hJ0_le hJ0_nn (by linarith)
          have hdiff : (c + t' / 1000) * (c ^ 2 / 4 + 2 * t') - (c ^ 3 / 4 + 3 * t') =
              t' * (2 * c - 3 + c ^ 2 / 4000 + t' / 500) := by ring
          have hc2_le1 : c ^ 2 ≤ 1 := by
            have := mul_le_mul (le_of_lt hc_lt1) (le_of_lt hc_lt1) (le_of_lt hc0) (by norm_num)
            linarith [sq c]
          have hneg : t' * (2 * c - 3 + c ^ 2 / 4000 + t' / 500) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht'0) (by linarith)
          linarith
        linarith
      have hdiv_le : ((c + B * t' ^ 2) ^ 2 + (c + B * t' ^ 2) * J0) / (2 * s0) ≤
          (c ^ 2 + c ^ 3 / 4 + 6 * t') / (2 * (1 - 4 * t')) :=
        div_le_div₀ (by positivity) hnum_le (by linarith) (by linarith)
      have hneed : (c ^ 2 + c ^ 3 / 4 + 6 * t') / (2 * (1 - 4 * t')) + 2 * t' ≤ B * (1 - 9 * t') := by
        have hden : 0 < 2 * (1 - 4 * t') := by linarith
        suffices hclear : c ^ 2 + c ^ 3 / 4 + 6 * t' ≤ (B * (1 - 9 * t') - 2 * t') * (2 * (1 - 4 * t')) by
          have := (div_le_iff₀ hden).mpr hclear; linarith
        have hB_eq : B = c ^ 2 + c ^ 3 / 8 + δ * c := rfl
        have hlin_lo : c ^ 2 + c ^ 3 / 8 + δ * c - 11 * t' ≤ B * (1 - 9 * t') - 2 * t' := by
          have h9B : 9 * B * t' ≤ 9 * t' := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt ht'0)
          linarith [show B * (1 - 9 * t') = B - 9 * B * t' by ring]
        have hmul_lo : (c ^ 2 + c ^ 3 / 8 + δ * c - 11 * t') * (2 * (1 - 4 * t')) ≤
            (B * (1 - 9 * t') - 2 * t') * (2 * (1 - 4 * t')) :=
          mul_le_mul_of_nonneg_right hlin_lo (le_of_lt hden)
        have hexp : (c ^ 2 + c ^ 3 / 8 + δ * c - 11 * t') * (2 * (1 - 4 * t')) - (c ^ 2 + c ^ 3 / 4 + 6 * t') =
            c ^ 2 + 2 * δ * c - t' * (28 + 8 * c ^ 2 + c ^ 3 + 8 * δ * c - 88 * t') := by ring
        have hc2_le1 : c ^ 2 ≤ 1 := by
          have := mul_le_mul (le_of_lt hc_lt1) (le_of_lt hc_lt1) (le_of_lt hc0) (by norm_num)
          linarith [sq c]
        have hc3_le1 : c ^ 3 ≤ 1 := by
          have := mul_le_mul hc2_le1 (le_of_lt hc_lt1) (le_of_lt hc0) (by norm_num)
          linarith [show c ^ 3 = c ^ 2 * c by ring]
        have hδc_le1 : δ * c ≤ 1 := by
          have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; linarith [sq_nonneg c]
          have := mul_le_mul hδ_le1 (le_of_lt hc_lt1) (le_of_lt hc0) (by norm_num); linarith
        have hbr : t' * (28 + 8 * c ^ 2 + c ^ 3 + 8 * δ * c - 88 * t') ≤ 45 * t' := by
          have := mul_le_mul_of_nonneg_left (by linarith : 28 + 8 * c ^ 2 + c ^ 3 + 8 * δ * c - 88 * t' ≤ 45) (le_of_lt ht'0)
          linarith
        have hsq_nn : 0 ≤ c ^ 2 := sq_nonneg c
        linarith
      linarith
    hcap0 := by
      have h1 : (c * t' + B * t' ^ 3) ^ 2 / (2 * s0) ≤ t' := by
        rw [div_le_iff₀ (by linarith : 0 < 2 * s0)]
        have hct : c * t' + B * t' ^ 3 ≤ 2 * t' := by
          have h1a : c * t' ≤ t' := mul_le_of_le_one_left (le_of_lt ht'0) (le_of_lt hc_lt1)
          have h1b : B * t' ^ 3 ≤ t' := by
            have := mul_le_mul (le_of_lt hB1) ht'3_le (by positivity) (by norm_num); linarith
          linarith
        have hsq : (c * t' + B * t' ^ 3) ^ 2 ≤ (2 * t') ^ 2 :=
          pow_le_pow_left₀ (by positivity) hct 2
        have h4t : (2 * t') ^ 2 ≤ t' := by linarith [ht'2_le, show (2 * t') ^ 2 = 4 * t' ^ 2 by ring]
        have hs_ge : 1 ≤ 2 * s0 := by linarith
        have : t' * 1 ≤ t' * (2 * s0) := mul_le_mul_of_nonneg_left hs_ge (le_of_lt ht'0)
        linarith
      have h2 : c * t' + 2 * B * t' ^ 3 ≤ 2 * t' := by
        have h2a : c * t' ≤ t' := mul_le_of_le_one_left (le_of_lt ht'0) (le_of_lt hc_lt1)
        have h2b : 2 * B * t' ^ 3 ≤ t' := by
          have := mul_le_mul (by linarith : 2 * B ≤ 2) ht'3_le (by positivity) (by norm_num); linarith
        linarith
      have h3 : (1 - 2 * t') * D0 ≥ 1 - 5 * t' := by
        have h3a : (1 - 2 * t') * (1 - 3 * t') ≤ (1 - 2 * t') * D0 :=
          mul_le_mul_of_nonneg_left hD0'_ge (by linarith)
        have h3b : (1 - 2 * t') * (1 - 3 * t') = 1 - 5 * t' + 6 * t' ^ 2 := by ring
        linarith [sq_nonneg t']
      linarith
    hlink0 := le_of_lt hlink_strict
  }
  -- Choose r₀ ≥ max 4 ⌈1/t'⌉ and L large enough that c / (r₀ + L) ≤ 0.4157 / r₀!
  obtain ⟨r₀_raw, hr₀_raw⟩ := exists_nat_gt (1 / t')
  let r₀ : ℕ := max 4 r₀_raw
  have hr₀4 : 4 ≤ r₀ := le_max_left _ _
  have hrt' : 1 / ((r₀ : ℝ) + 1) ≤ t' := by
    have h1 : 1 / t' < (r₀ : ℝ) := lt_of_lt_of_le hr₀_raw (by exact_mod_cast le_max_right 4 r₀_raw)
    have h2 : 1 < t' * ((r₀ : ℝ) + 1) := by
      have := (div_lt_iff₀ ht'0).mp h1; nlinarith
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (r₀ : ℝ) + 1)).mpr (by linarith)
  obtain ⟨L, hL⟩ := exists_nat_gt (c * (r₀ : ℝ) / (4157 / 10000 : ℝ))
  refine ⟨r₀, L, hr₀4, fun r hr {V} _ _ G _ hmin => ?_⟩
  have hbase : P_prop r₀ (c / ((r₀ : ℝ) + (L : ℝ))) := by
    refine P_prop_mono ?_ (self_contained_P_prop_all_r hr₀4)
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (r₀ : ℝ) + (L : ℝ)) (by positivity : (0 : ℝ) < (r₀ : ℝ))]
    have h1 := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 4157 / 10000)).mp hL
    have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast (by omega : 0 < r₀)
    nlinarith
  have hP := tail_induction hT_cert (r₀ := r₀) (L := L) (by omega) hrt' hbase r hr
  exact hasFractionalCliqueDecomp_of_P_prop G hP hmin

end SelfContainedBranch

/-! ### 3. Conditional Delcourt–Postle Branch (Explicit Hypothesis `P_prop 3 (1 / 4)`, ZERO Axioms!) -/

section ConditionalDelcourtPostleBranch

private lemma dp_row_4  (hDP : P_prop 3 (1 / 4)) : P_prop 4  ((128274 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b := 1/4)             (d := 128274/1000000) (z := 5987204/100000000) (h := 7468361/100000000) (by unfold StepCertRat; norm_num) (by simpa using hDP)
private lemma dp_row_5  (hDP : P_prop 3 (1 / 4)) : P_prop 5  (( 92669 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b := 128274/1000000)  (d :=  92669/1000000) (z := 1849902/100000000) (h := 2134238/100000000) (by unfold StepCertRat; norm_num) (dp_row_4 hDP)
private lemma dp_row_6  (hDP : P_prop 3 (1 / 4)) : P_prop 6  (( 73860 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  92669/1000000)  (d :=  73860/1000000) (z := 1131437/100000000) (h := 1091416/100000000) (by unfold StepCertRat; norm_num) (dp_row_5 hDP)
private lemma dp_row_7  (hDP : P_prop 3 (1 / 4)) : P_prop 7  (( 61898 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  73860/1000000)  (d :=  61898/1000000) (z :=  835095/100000000) (h :=  677099/100000000) (by unfold StepCertRat; norm_num) (dp_row_6 hDP)
private lemma dp_row_8  (hDP : P_prop 3 (1 / 4)) : P_prop 8  (( 53507 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  61898/1000000)  (d :=  53507/1000000) (z :=  672555/100000000) (h :=  466111/100000000) (by unfold StepCertRat; norm_num) (dp_row_7 hDP)
private lemma dp_row_9  (hDP : P_prop 3 (1 / 4)) : P_prop 9  (( 47246 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  53507/1000000)  (d :=  47246/1000000) (z :=  568800/100000000) (h :=  342665/100000000) (by unfold StepCertRat; norm_num) (dp_row_8 hDP)
private lemma dp_row_10 (hDP : P_prop 3 (1 / 4)) : P_prop 10 (( 42372 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  47246/1000000)  (d :=  42372/1000000) (z :=  496114/100000000) (h :=  263651/100000000) (by unfold StepCertRat; norm_num) (dp_row_9 hDP)
private lemma dp_row_11 (hDP : P_prop 3 (1 / 4)) : P_prop 11 (( 38456 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  42372/1000000)  (d :=  38456/1000000) (z :=  441885/100000000) (h :=  209750/100000000) (by unfold StepCertRat; norm_num) (dp_row_10 hDP)
private lemma dp_row_12 (hDP : P_prop 3 (1 / 4)) : P_prop 12 (( 35234 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  38456/1000000)  (d :=  35234/1000000) (z :=  399614/100000000) (h :=  171212/100000000) (by unfold StepCertRat; norm_num) (dp_row_11 hDP)
private lemma dp_row_13 (hDP : P_prop 3 (1 / 4)) : P_prop 13 (( 32531 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  35234/1000000)  (d :=  32531/1000000) (z :=  365542/100000000) (h :=  142622/100000000) (by unfold StepCertRat; norm_num) (dp_row_12 hDP)
private lemma dp_row_14 (hDP : P_prop 3 (1 / 4)) : P_prop 14 (( 30228 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  32531/1000000)  (d :=  30228/1000000) (z :=  337382/100000000) (h :=  120783/100000000) (by unfold StepCertRat; norm_num) (dp_row_13 hDP)
private lemma dp_row_15 (hDP : P_prop 3 (1 / 4)) : P_prop 15 (( 28241 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  30228/1000000)  (d :=  28241/1000000) (z :=  313659/100000000) (h :=  103704/100000000) (by unfold StepCertRat; norm_num) (dp_row_14 hDP)
private lemma dp_row_16 (hDP : P_prop 3 (1 / 4)) : P_prop 16 (( 26507 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  28241/1000000)  (d :=  26507/1000000) (z :=  293332/100000000) (h :=   90073/100000000) (by unfold StepCertRat; norm_num) (dp_row_15 hDP)
private lemma dp_row_17 (hDP : P_prop 3 (1 / 4)) : P_prop 17 (( 24980 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  26507/1000000)  (d :=  24980/1000000) (z :=  275695/100000000) (h :=   79012/100000000) (by unfold StepCertRat; norm_num) (dp_row_16 hDP)
private lemma dp_row_18 (hDP : P_prop 3 (1 / 4)) : P_prop 18 (( 23624 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  24980/1000000)  (d :=  23624/1000000) (z :=  260213/100000000) (h :=   69904/100000000) (by unfold StepCertRat; norm_num) (dp_row_17 hDP)
private lemma dp_row_19 (hDP : P_prop 3 (1 / 4)) : P_prop 19 (( 22412 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  23624/1000000)  (d :=  22412/1000000) (z :=  246512/100000000) (h :=   62313/100000000) (by unfold StepCertRat; norm_num) (dp_row_18 hDP)
private lemma dp_row_20 (hDP : P_prop 3 (1 / 4)) : P_prop 20 (( 21321 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  22412/1000000)  (d :=  21321/1000000) (z :=  234271/100000000) (h :=   55912/100000000) (by unfold StepCertRat; norm_num) (dp_row_19 hDP)
private lemma dp_row_21 (hDP : P_prop 3 (1 / 4)) : P_prop 21 (( 20334 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  21321/1000000)  (d :=  20334/1000000) (z :=  223268/100000000) (h :=   50465/100000000) (by unfold StepCertRat; norm_num) (dp_row_20 hDP)
private lemma dp_row_22 (hDP : P_prop 3 (1 / 4)) : P_prop 22 (( 19436 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  20334/1000000)  (d :=  19436/1000000) (z :=  213306/100000000) (h :=   45787/100000000) (by unfold StepCertRat; norm_num) (dp_row_21 hDP)
private lemma dp_row_23 (hDP : P_prop 3 (1 / 4)) : P_prop 23 (( 18616 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  19436/1000000)  (d :=  18616/1000000) (z :=  204252/100000000) (h :=   41740/100000000) (by unfold StepCertRat; norm_num) (dp_row_22 hDP)
private lemma dp_row_24 (hDP : P_prop 3 (1 / 4)) : P_prop 24 (( 17863 / 1000000 : ℚ) : ℝ) := step_transfer_rat (b :=  18616/1000000)  (d :=  17863/1000000) (z :=  195959/100000000) (h :=   38212/100000000) (by unfold StepCertRat; norm_num) (dp_row_23 hDP)

private lemma dp_tail_cert : TailCert (4228 / 10000) (1 / 20) (11 / 50) (1 / 25) := by
  constructor <;> norm_num

/-- **Conditional Weighted Uniform Theorem**: assuming `hDP : P_prop 3 (1 / 4)` explicitly,
`P_prop r (0.4228 / r)` holds for EVERY `r ≥ 4`. -/
theorem conditional_P_prop_all_r (hDP : P_prop 3 (1 / 4)) {r : ℕ} (hr : 4 ≤ r) :
    P_prop r ((4228 / 10000 : ℝ) / (r : ℝ)) := by
  by_cases h24 : r ≤ 24
  · interval_cases r
    · exact P_prop_mono (by push_cast; norm_num) (dp_row_4 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (dp_row_5 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (dp_row_6 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (dp_row_7 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (dp_row_8 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (dp_row_9 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (dp_row_10 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (dp_row_11 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (dp_row_12 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (dp_row_13 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (dp_row_14 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (dp_row_15 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (dp_row_16 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (dp_row_17 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (dp_row_18 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (dp_row_19 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (dp_row_20 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (dp_row_21 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (dp_row_22 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (dp_row_23 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (dp_row_24 hDP)
  · have h24_base : P_prop 24 ((4228 / 10000 : ℝ) / ((24 : ℕ) + (0 : ℕ) : ℝ)) :=
      P_prop_mono (by push_cast; norm_num) (dp_row_24 hDP)
    have htail := tail_induction dp_tail_cert (r₀ := 24) (L := 0) (by omega) (by norm_num) h24_base r (by omega)
    simpa using htail

/-- **Conditional $K_4$ Threshold $\le 0.871726$ (Theorem A)**: assuming `UnweightedThreshold 3 (1 / 4)`
(Delcourt–Postle `arXiv:2606.11178`, explicit hypothesis, ZERO axioms!), every finite simple graph
$G$ with $\delta(G) \ge 0.871726\,|V(G)|$ admits a fractional $K_4$-decomposition. -/
theorem conditional_k4_bound (hDP : UnweightedThreshold 3 (1 / 4))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, (871726 / 1000000 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G 4 := by
  have hP3 : P_prop 3 (1 / 4) := P_prop_of_unweighted (by omega) (by norm_num) (by norm_num) hDP
  refine hasFractionalCliqueDecomp_of_P_prop G (d := 128274 / 1000000) (by simpa using dp_row_4 hP3) ?_
  intro v; have := hmin v; linarith

/-- **Conditional Uniform $K_r$ Theorem (Theorem B)**: assuming `UnweightedThreshold 3 (1 / 4)`
explicitly (ZERO axioms!), for EVERY $r \ge 4$ and EVERY finite simple graph $G$ with
$\delta(G) \ge (1 - 0.4228 / r)|V(G)|$, $G$ admits a fractional $K_r$-decomposition. -/
theorem conditional_delta_kr_bound (hDP : UnweightedThreshold 3 (1 / 4))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hr : 4 ≤ r)
    (hmin : ∀ v : V, (1 - (4228 / 10000 : ℝ) / (r : ℝ)) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G r := by
  have hP3 : P_prop 3 (1 / 4) := P_prop_of_unweighted (by omega) (by norm_num) (by norm_num) hDP
  exact hasFractionalCliqueDecomp_of_P_prop G (conditional_P_prop_all_r hP3 hr) hmin

/-- **Conditional Regular $K_4$ Threshold $\le 0.8599$ (Theorem A, regular hosts)** from the
unweighted triangle hypothesis `UnweightedThreshold 3 (1 / 4)`. -/
theorem conditional_regular_k4_bound_unweighted (hDP : UnweightedThreshold 3 (1 / 4))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hreg : ∀ v : V, G.degree v = k)
    (hmin : (8599 / 10000 : ℝ) * (Fintype.card V : ℝ) ≤ (k : ℝ)) :
    HasFractionalCliqueDecomp G 4 := by
  have hP3 : P_prop 3 (1 / 4) := P_prop_of_unweighted (by omega) (by norm_num) (by norm_num) hDP
  exact conditional_regular_k4_bound G hP3 k hreg hmin

/-- **Conditional $\delta^2 \ge 0.8599\,n\,\overline{\deg}$ $K_4$ Bound (Theorem A, Section 5.5)**
from the unweighted triangle hypothesis `UnweightedThreshold 3 (1 / 4)`. -/
theorem conditional_deg_sq_k4_bound_unweighted (hDP : UnweightedThreshold 3 (1 / 4))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℝ) (hδ_pos : 0 < δ)
    (hmin : ∀ v : V, δ ≤ (G.degree v : ℝ))
    (hsq : (8599 / 10000 : ℝ) * (∑ u : V, (G.degree u : ℝ)) ≤ δ ^ 2) :
    HasFractionalCliqueDecomp G 4 := by
  have hP3 : P_prop 3 (1 / 4) := P_prop_of_unweighted (by omega) (by norm_num) (by norm_num) hDP
  exact conditional_deg_sq_k4_bound G hP3 δ hδ_pos hmin hsq

/-- **Packaged Conditional Delcourt–Postle Flagship Theorem (Theorems A & B)**: under the single
explicit unweighted triangle hypothesis `UnweightedThreshold 3 (1 / 4)` (ZERO axioms!), proves:
1. $\delta_{K_4}^* \le 0.871726$ for all finite simple graphs;
2. $\delta_{K_r}^* \le 1 - 0.4228 / r$ for all $r \ge 4$ and all finite simple graphs;
3. Regular $K_4$ threshold $\le 0.8599$ for all finite regular simple graphs. -/
theorem conditional_delcourt_postle_bounds (hDP : UnweightedThreshold 3 (1 / 4)) :
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v : V, (871726 / 1000000 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) →
      HasFractionalCliqueDecomp G 4) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {r : ℕ} (_ : 4 ≤ r),
      (∀ v : V, (1 - (4228 / 10000 : ℝ) / (r : ℝ)) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) →
      HasFractionalCliqueDecomp G r) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (k : ℕ), (∀ v : V, G.degree v = k) →
      (8599 / 10000 : ℝ) * (Fintype.card V : ℝ) ≤ (k : ℝ) →
      HasFractionalCliqueDecomp G 4) := by
  have hP3 : P_prop 3 (1 / 4) := P_prop_of_unweighted (by omega) (by norm_num) (by norm_num) hDP
  exact ⟨fun {_} _ _ G _ hmin => conditional_k4_bound hDP G hmin,
         fun {_} _ _ G _ {_} hr hmin => conditional_delta_kr_bound hDP G hr hmin,
         fun {_} _ _ G _ k hreg hmin => conditional_regular_k4_bound G hP3 k hreg hmin⟩

end ConditionalDelcourtPostleBranch

end FractionalCliqueDecomp
