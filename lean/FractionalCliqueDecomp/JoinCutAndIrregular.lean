module

public import FractionalCliqueDecomp.Basic
public import FractionalCliqueDecomp.Obstructions

/-!
# Theorems 1 & 3: Complete-Join Cut Exclusion and Exact Irregular Three-Part $K_4$ Threshold

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module formalizes end-to-end over Mathlib's native `SimpleGraph`:
1. **Theorem 1** (`complete_join_no_constant_neg_cross_separator`, conditional ONLY on
   `UnweightedThreshold 3 (1 / 4)` with ZERO axioms):
   - Derives the Delcourt--Postle Remark 3.18 fractional triangle packing inequality
     (`fractional_triangle_packing_of_dp`) directly from `UnweightedThreshold 3 (1 / 4)`.
   - Proves the exact cut identity `(1)` over $\mathbb{R}$ (`exact_k4_cut_identity`) at
     $d_* = 3\sqrt{3} - 5$.
   - Proves that on ANY complete join `twoGraphJoin H₁ H₂` of two nonempty finite simple graphs
     with $\delta(G) \ge (6 - 3\sqrt{3})|V(G)|$, no Farkas separator can be constant and strictly
     negative across the cut (with arbitrary real internal edge prices).
2. **Theorem 3** (`three_part_irregular_sufficiency`, `three_part_irregular_exact_threshold`,
   completely self-contained, ZERO external hypotheses):
   - Proves positivity of all 480 $\times$ 2 degree-4 simplex Bernstein coefficients on the enlarged
     rational box $d = 613/3125 = 0.19616 > d_*$ directly in the Lean 4 kernel (`decide`, ZERO
     `native_decide`) via exact homogenized degree-4 integer polynomial arithmetic (`HPoly4`).
   - Constructs an explicit nonnegative fractional $K_4$-decomposition on `threePartJoin H₁ H₂ H₃`
     for ANY three nonempty finite triangle-free graphs (with NO regularity or symmetry assumptions)
     whenever $\delta(G) \ge (6 - 3\sqrt{3})|V(G)|$, establishing the exact threshold $6 - 3\sqrt{3}$.
-/

@[expose] public section

namespace FractionalCliqueDecomp

open Finset BigOperators

/-! ### 1. Exact Constants and Cut Algebra at $\theta = 6 - 3\sqrt{3}$ -/

section CutAlgebra

/-- The optimal deficit constant $d_* = 3\sqrt{3} - 5 \approx 0.19615242$. -/
noncomputable def dStarK4 : ℝ := 3 * Real.sqrt 3 - 5

lemma dStarK4_eq : dStarK4 ^ 2 + 10 * dStarK4 - 2 = 0 := by
  dsimp only [dStarK4]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [hsq]

lemma dStarK4_pos : 0 < dStarK4 := by
  dsimp only [dStarK4]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

lemma dStarK4_lt_613_3125 : dStarK4 < 613 / 3125 := by
  dsimp only [dStarK4]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

lemma one_sub_dStarK4 : 1 - dStarK4 = 6 - 3 * Real.sqrt 3 := by
  dsimp only [dStarK4]; ring

/-- Exact cut identity `(1)` at $d_* = 3\sqrt{3} - 5$:
`3 * bX + bY - c = 3*(bX - x*(x-d_*)/2) + (bY - y*(y-d_*)/2) + (x*y - c) + 3*(x - (2+d_*)/6)^2`. -/
lemma exact_k4_cut_identity (x bX bY c : ℝ) :
    let y := 1 - x
    3 * bX + bY - c =
      3 * (bX - x * (x - dStarK4) / 2) + (bY - y * (y - dStarK4) / 2) + (x * y - c) +
        3 * (x - (2 + dStarK4) / 6) ^ 2 := by
  have hq := dStarK4_eq
  nlinarith

/-- Exact packing remainder identity for Theorem 1:
`x*(x - d_*)/2 - d_* * (1 - x) + (1 - x)^2 / 4 = (3/4) * (x - (1 - d_*)/3)^2`. -/
lemma exact_k4_packing_remainder (x : ℝ) :
    x * (x - dStarK4) / 2 - dStarK4 * (1 - x) + (1 - x) ^ 2 / 4 =
      (3 / 4 : ℝ) * (x - (1 - dStarK4) / 3) ^ 2 := by
  have hq := dStarK4_eq
  nlinarith

/-- General complete join of two simple graphs `H₁` on `V₁` and `H₂` on `V₂`. -/
def twoGraphJoin {V₁ V₂ : Type*} (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) :
    SimpleGraph (V₁ ⊕ V₂) where
  Adj u v := match u, v with
    | Sum.inl a, Sum.inl b => H₁.Adj a b
    | Sum.inr a, Sum.inr b => H₂.Adj a b
    | _, _ => True
  symm := ⟨fun u v h => match u, v with
    | Sum.inl _, Sum.inl _ => (H₁.adj_comm _ _).mp h
    | Sum.inl _, Sum.inr _ => trivial
    | Sum.inr _, Sum.inl _ => trivial
    | Sum.inr _, Sum.inr _ => (H₂.adj_comm _ _).mp h⟩
  loopless := ⟨fun u h => match u with
    | Sum.inl a => H₁.loopless.irrefl a h
    | Sum.inr a => H₂.loopless.irrefl a h⟩

instance instDecidableRelTwoGraphJoin {V₁ V₂ : Type*}
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [d₁ : DecidableRel H₁.Adj] [d₂ : DecidableRel H₂.Adj] :
    DecidableRel (twoGraphJoin H₁ H₂).Adj :=
  fun u v => match u, v with
    | Sum.inl a, Sum.inl b => d₁ a b
    | Sum.inl _, Sum.inr _ => isTrue trivial
    | Sum.inr _, Sum.inl _ => isTrue trivial
    | Sum.inr a, Sum.inr b => d₂ a b

lemma twoGraphJoin_degree_inl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (a : V₁) :
    (twoGraphJoin H₁ H₂).degree (Sum.inl a) = H₁.degree a + Fintype.card V₂ := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hfilt : (twoGraphJoin H₁ H₂).neighborFinset (Sum.inl a) =
      (H₁.neighborFinset a).image Sum.inl ∪ (Finset.univ : Finset V₂).image Sum.inr := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    rcases x with b | b <;> simp [twoGraphJoin, SimpleGraph.mem_neighborFinset]
  rw [hfilt, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ]
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm

lemma twoGraphJoin_degree_inr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (b : V₂) :
    (twoGraphJoin H₁ H₂).degree (Sum.inr b) = H₂.degree b + Fintype.card V₁ := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hfilt : (twoGraphJoin H₁ H₂).neighborFinset (Sum.inr b) =
      (Finset.univ : Finset V₁).image Sum.inl ∪ (H₂.neighborFinset b).image Sum.inr := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    rcases x with a | a <;> simp [twoGraphJoin, SimpleGraph.mem_neighborFinset]
  rw [hfilt, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, add_comm]
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm

end CutAlgebra

/-! ### 2. Theorem 1: Delcourt--Postle Packing Lemma and Complete-Join Cut Exclusion -/

section Theorem1CutExclusion

/-- **Fractional Triangle Packing Lemma (DP Remark 3.18 derived directly from `UnweightedThreshold 3 (1/4)`)**:
for any nonempty finite simple graph `H` on `V` (`m = |V|`) with minimum degree `≥ c * m` (`c ≤ 3/4`)
and any `ε > 0`, there exists a fractional $K_3$-packing `w` of `H` (nonnegative, supported on
3-cliques of `H`, covering every edge of `H` with load `≤ 1`) whose total mass satisfies
`3 * ∑ Q, w Q ≥ e(H) - (3/4 - c) * m^2 - ε`, where `2 * e(H) = ∑ v, H.degree v`. -/
theorem fractional_triangle_packing_of_dp (hDP : UnweightedThreshold 3 (1 / 4))
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hm : 0 < Fintype.card V) {c : ℝ} (hc_le : c ≤ 3 / 4)
    (hmin : ∀ v : V, c * (Fintype.card V : ℝ) ≤ (H.degree v : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Finset V → ℝ,
      (∀ Q, 0 ≤ w Q) ∧
      (∀ Q, w Q ≠ 0 → H.IsNClique 3 Q) ∧
      (∀ u v : V, H.Adj u v →
        ∑ Q ∈ Finset.univ.filter (fun Q : Finset V => u ∈ Q ∧ v ∈ Q), w Q ≤ 1) ∧
      (∑ v : V, (H.degree v : ℝ)) / 2 - (3 / 4 - c) * (Fintype.card V : ℝ) ^ 2 - ε ≤
        3 * ∑ Q : Finset V, w Q := by
  classical
  have hP3 : P_prop 3 (1 / 4) := P_prop_of_unweighted (by omega) (by norm_num) (by norm_num) hDP
  set m : ℕ := Fintype.card V
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  -- Choose blowup factor K large enough that 1/(K*m) < 1/4 and m^2 / (K*m) ≤ ε
  obtain ⟨K0, hK0⟩ := exists_nat_gt (max (5 : ℝ) ((m : ℝ) / ε))
  let K : ℕ := max 5 K0
  have hK_pos : 0 < K := by omega
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hKm_ge5 : (5 : ℝ) ≤ (K : ℝ) * (m : ℝ) := by
    have hK5 : (5 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (le_max_left 5 K0)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hinv_lt : 1 / ((K : ℝ) * (m : ℝ)) < 1 / 4 := by
    rw [div_lt_div_iff₀ (mul_pos hKR hmR) (by norm_num)]; linarith
  have hinv_le_eps : (m : ℝ) / (K : ℝ) ≤ ε := by
    have h1 : (m : ℝ) / ε < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _)
      (lt_of_lt_of_le hK0 (by exact_mod_cast (le_max_right 5 K0)))
    have h2 := (div_lt_iff₀ hε).mp h1
    exact (div_le_iff₀ hKR).mpr (by linarith)
  have h1mc_pos : 0 < 1 - c := by linarith
  set θ : ℝ := (1 / 4 - 1 / ((K : ℝ) * (m : ℝ))) / (1 - c)
  have hθ_pos : 0 < θ := div_pos (by linarith) h1mc_pos
  have hθ_le1 : θ ≤ 1 := by
    have hinv_pos : 0 < 1 / ((K : ℝ) * (m : ℝ)) := div_pos one_pos (mul_pos hKR hmR)
    dsimp only [θ]; rw [div_le_one h1mc_pos]; linarith
  -- Build the K-blowup weighted graph WG on V × Fin K
  let WG : WeightedGraph (V × Fin K) := {
    μ := fun _ => 1 / ((K : ℝ) * (m : ℝ))
    W := fun p q =>
      if p = q then 0
      else if H.Adj p.1 q.1 then 1
      else 1 - θ
    hμ_pos := fun _ => div_pos one_pos (mul_pos hKR hmR)
    hμ_sum := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      change ((m * K : ℕ) : ℝ) * (1 / ((K : ℝ) * (m : ℝ))) = 1
      push_cast; field_simp [ne_of_gt hKR, ne_of_gt hmR]
    hW_symm := fun p q => by
      by_cases hpq : p = q
      · subst hpq; simp
      · have hqp : q ≠ p := Ne.symm hpq
        simp only [hpq, hqp, ↓reduceIte, H.adj_comm p.1 q.1]
    hW_diag := fun p => by simp
    hW_nonneg := fun p q => by split_ifs <;> linarith
    hW_le_one := fun p q => by split_ifs <;> linarith
  }
  have hdef : HasDeficitAtMost WG (1 / 4) := by
    intro p
    -- Compute deficit at p: 1/(K*m) + θ * (m - H.degree p.1 - 1/K) / m
    have hsum : ∑ q : V × Fin K, WG.μ q * (1 - WG.W p q) =
        1 / ((K : ℝ) * (m : ℝ)) +
        θ * (1 - (H.degree p.1 : ℝ) / (m : ℝ) - 1 / ((K : ℝ) * (m : ℝ))) := by
      have hterm : ∀ q : V × Fin K, WG.μ q * (1 - WG.W p q) =
          (if q = p then (1 - θ) / ((K : ℝ) * (m : ℝ)) else 0) +
          (if H.Adj p.1 q.1 then 0 else θ / ((K : ℝ) * (m : ℝ))) := fun q => by
        dsimp only [WG]
        by_cases hqp : q = p
        · subst hqp
          have hno : ¬ H.Adj q.1 q.1 := H.loopless.irrefl q.1
          simp only [↓reduceIte, hno]; ring
        · have hpq : p ≠ q := Ne.symm hqp
          by_cases hadj : H.Adj p.1 q.1
          · simp only [hpq, hqp, hadj, ↓reduceIte]; ring
          · simp only [hpq, hqp, hadj, ↓reduceIte]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : ∑ q : V × Fin K, (if q = p then (1 - θ) / ((K : ℝ) * (m : ℝ)) else 0) =
          (1 - θ) / ((K : ℝ) * (m : ℝ)) := by simp
      have h2 : ∑ q : V × Fin K, (if H.Adj p.1 q.1 then (0 : ℝ) else θ / ((K : ℝ) * (m : ℝ))) =
          θ * (1 - (H.degree p.1 : ℝ) / (m : ℝ)) := by
        rw [Fintype.sum_prod_type]
        have hinner : ∀ u : V, ∑ _ : Fin K, (if H.Adj p.1 u then (0 : ℝ) else θ / ((K : ℝ) * (m : ℝ))) =
            if H.Adj p.1 u then 0 else θ / (m : ℝ) := fun u => by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          by_cases hadj : H.Adj p.1 u
          · simp [hadj]
          · simp only [hadj, ↓reduceIte]; field_simp [ne_of_gt hKR, ne_of_gt hmR]
        simp_rw [hinner]
        have hsplit : ∑ u : V, (if H.Adj p.1 u then (0 : ℝ) else θ / (m : ℝ)) =
            (∑ _ : V, θ / (m : ℝ)) - ∑ u : V, (if H.Adj p.1 u then θ / (m : ℝ) else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
        rw [hsplit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_filter]
        have hfilt : (Finset.univ.filter (fun u : V => H.Adj p.1 u)).card = H.degree p.1 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
        rw [Finset.sum_const, hfilt, nsmul_eq_mul]
        have hcardV : (Fintype.card V : ℝ) = (m : ℝ) := rfl
        rw [hcardV]
        field_simp [ne_of_gt hmR]
      rw [h1, h2]; ring
    rw [hsum]
    have hdeg_ge : c ≤ (H.degree p.1 : ℝ) / (m : ℝ) := (le_div_iff₀ hmR).mpr (hmin p.1)
    have hbr : 1 - (H.degree p.1 : ℝ) / (m : ℝ) - 1 / ((K : ℝ) * (m : ℝ)) ≤ 1 - c := by
      have : 0 < 1 / ((K : ℝ) * (m : ℝ)) := div_pos one_pos (mul_pos hKR hmR)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbr (le_of_lt hθ_pos)
    have hθ_eq : θ * (1 - c) = 1 / 4 - 1 / ((K : ℝ) * (m : ℝ)) :=
      div_mul_cancel₀ _ (ne_of_gt h1mc_pos)
    linarith
  rcases hasWeightedDecomp_of_P_prop hP3 hdef with ⟨ww, hww_nn, hww_supp, hww_cov⟩
  -- Project H-triangles of ww down to H!
  let isHTri : Finset (V × Fin K) → Prop := fun Q =>
    H.IsNClique 3 (Q.image Prod.fst)
  let w : Finset V → ℝ := fun T =>
    if H.IsNClique 3 T then
      (m : ℝ) ^ 2 * ∑ Q ∈ Finset.univ.filter (fun Q : Finset (V × Fin K) => Q.image Prod.fst = T), ww Q
    else 0
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro T; dsimp only [w]; split_ifs
    · exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun Q _ => hww_nn Q)
    · exact le_refl 0
  · intro T hTne; dsimp only [w] at hTne
    by_contra hnot; simp only [hnot, ↓reduceIte] at hTne; exact hTne rfl
  · -- Edge coverage ≤ 1 on every edge (u, v) of H
    intro u v huv
    have hne : u ≠ v := H.ne_of_adj huv
    have hlhs : ∑ T ∈ Finset.univ.filter (fun T : Finset V => u ∈ T ∧ v ∈ T), w T ≤
        (m : ℝ) ^ 2 * ∑ Q ∈ Finset.univ.filter (fun Q : Finset (V × Fin K) =>
          u ∈ Q.image Prod.fst ∧ v ∈ Q.image Prod.fst), ww Q := by
      calc ∑ T ∈ Finset.univ.filter (fun T : Finset V => u ∈ T ∧ v ∈ T), w T
          ≤ ∑ T ∈ Finset.univ.filter (fun T : Finset V => u ∈ T ∧ v ∈ T),
              (m : ℝ) ^ 2 * ∑ Q ∈ Finset.univ.filter (fun Q : Finset (V × Fin K) => Q.image Prod.fst = T), ww Q := by
            refine Finset.sum_le_sum fun T _ => ?_
            dsimp only [w]; split_ifs
            · exact le_refl _
            · exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun Q _ => hww_nn Q)
        _ = (m : ℝ) ^ 2 * ∑ T ∈ Finset.univ.filter (fun T : Finset V => u ∈ T ∧ v ∈ T),
              ∑ Q ∈ Finset.univ.filter (fun Q : Finset (V × Fin K) => Q.image Prod.fst = T), ww Q :=
            (Finset.mul_sum _ _ _).symm
        _ = (m : ℝ) ^ 2 * ∑ Q ∈ Finset.univ.filter (fun Q : Finset (V × Fin K) =>
              u ∈ Q.image Prod.fst ∧ v ∈ Q.image Prod.fst), ww Q := by
            congr 1
            simp_rw [Finset.sum_filter]
            have hpush : ∑ T : Finset V, (if u ∈ T ∧ v ∈ T then
                  ∑ Q : Finset (V × Fin K), (if Q.image Prod.fst = T then ww Q else 0) else 0) =
                ∑ T : Finset V, ∑ Q : Finset (V × Fin K),
                  (if u ∈ T ∧ v ∈ T then (if Q.image Prod.fst = T then ww Q else 0) else 0) :=
              Finset.sum_congr rfl fun T _ => by split_ifs <;> simp
            rw [hpush, Finset.sum_comm]
            refine Finset.sum_congr rfl fun Q _ => ?_
            rw [Finset.sum_eq_single (Q.image Prod.fst)]
            · simp
            · intro T _ hT; simp [Ne.symm hT]
            · intro h; exact absurd (Finset.mem_univ _) h
    -- Every Q with u ∈ Q.image fst and v ∈ Q.image fst contains some (u, a) and (v, b)
    have hcov_uv : ∑ Q ∈ Finset.univ.filter (fun Q : Finset (V × Fin K) =>
          u ∈ Q.image Prod.fst ∧ v ∈ Q.image Prod.fst), ww Q ≤
        ∑ a : Fin K, ∑ b : Fin K,
          ∑ Q ∈ Finset.univ.filter (fun Q : Finset (V × Fin K) => (u, a) ∈ Q ∧ (v, b) ∈ Q), ww Q := by
      simp_rw [Finset.sum_filter]
      have hswap : ∑ a : Fin K, ∑ b : Fin K, ∑ Q : Finset (V × Fin K),
            (if (u, a) ∈ Q ∧ (v, b) ∈ Q then ww Q else 0) =
          ∑ Q : Finset (V × Fin K), ∑ a : Fin K, ∑ b : Fin K,
            (if (u, a) ∈ Q ∧ (v, b) ∈ Q then ww Q else 0) := by
        calc ∑ a : Fin K, ∑ b : Fin K, ∑ Q : Finset (V × Fin K),
                (if (u, a) ∈ Q ∧ (v, b) ∈ Q then ww Q else 0)
            = ∑ a : Fin K, ∑ Q : Finset (V × Fin K), ∑ b : Fin K,
                (if (u, a) ∈ Q ∧ (v, b) ∈ Q then ww Q else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ Q : Finset (V × Fin K), ∑ a : Fin K, ∑ b : Fin K,
                (if (u, a) ∈ Q ∧ (v, b) ∈ Q then ww Q else 0) := Finset.sum_comm
      rw [hswap]
      refine Finset.sum_le_sum fun Q _ => ?_
      by_cases hmem : u ∈ Q.image Prod.fst ∧ v ∈ Q.image Prod.fst
      · rcases Finset.mem_image.mp hmem.1 with ⟨⟨u', a0⟩, ha0, hu'⟩
        rcases Finset.mem_image.mp hmem.2 with ⟨⟨v', b0⟩, hb0, hv'⟩
        dsimp only at hu' hv'
        rw [hu'] at ha0; rw [hv'] at hb0
        simp only [hmem.1, hmem.2, and_self, ↓reduceIte]
        calc ww Q = (if (u, a0) ∈ Q ∧ (v, b0) ∈ Q then ww Q else 0) := by simp [ha0, hb0]
          _ ≤ ∑ b : Fin K, (if (u, a0) ∈ Q ∧ (v, b) ∈ Q then ww Q else 0) :=
              Finset.single_le_sum (f := fun b => if (u, a0) ∈ Q ∧ (v, b) ∈ Q then ww Q else 0)
                (fun b _ => by split_ifs <;> [exact hww_nn Q; exact le_refl 0])
                (Finset.mem_univ b0)
          _ ≤ ∑ a : Fin K, ∑ b : Fin K, (if (u, a) ∈ Q ∧ (v, b) ∈ Q then ww Q else 0) :=
              Finset.single_le_sum (f := fun a => ∑ b : Fin K, if (u, a) ∈ Q ∧ (v, b) ∈ Q then ww Q else 0)
                (fun a _ => Finset.sum_nonneg fun b _ => by
                  split_ifs <;> [exact hww_nn Q; exact le_refl 0]) (Finset.mem_univ a0)
      · simp only [hmem, ↓reduceIte]
        exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
          split_ifs <;> [exact hww_nn Q; exact le_refl 0]
    have hrhs_eq : (m : ℝ) ^ 2 * ∑ a : Fin K, ∑ b : Fin K,
        ∑ Q ∈ Finset.univ.filter (fun Q : Finset (V × Fin K) => (u, a) ∈ Q ∧ (v, b) ∈ Q), ww Q = 1 := by
      have hterm : ∀ a b : Fin K,
          ∑ Q ∈ Finset.univ.filter (fun Q : Finset (V × Fin K) => (u, a) ∈ Q ∧ (v, b) ∈ Q), ww Q =
          1 / ((K : ℝ) * (m : ℝ)) ^ 2 := fun a b => by
        have hne_pair : (u, a) ≠ (v, b) := fun h => hne (congr_arg Prod.fst h)
        have hnot : ¬ ((u, a) = (v, b)) := hne_pair
        rw [hww_cov (u, a) (v, b) hne_pair]
        dsimp only [WG]; simp only [hnot, huv, ↓reduceIte]; ring
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hKR, ne_of_gt hmR]
    calc ∑ T ∈ Finset.univ.filter (fun T : Finset V => u ∈ T ∧ v ∈ T), w T
        ≤ (m : ℝ) ^ 2 * ∑ Q ∈ Finset.univ.filter (fun Q : Finset (V × Fin K) =>
            u ∈ Q.image Prod.fst ∧ v ∈ Q.image Prod.fst), ww Q := hlhs
      _ ≤ (m : ℝ) ^ 2 * ∑ a : Fin K, ∑ b : Fin K,
            ∑ Q ∈ Finset.univ.filter (fun Q : Finset (V × Fin K) => (u, a) ∈ Q ∧ (v, b) ∈ Q), ww Q :=
          mul_le_mul_of_nonneg_left hcov_uv (sq_nonneg _)
      _ = 1 := hrhs_eq
  · -- Packing mass lower bound: 3 * ∑ T, w T ≥ e(H) - (3/4 - c)*m^2 - ε
    -- Ordered pair sum identity: for every 3-element Q,
    -- (# ordered H-pairs in Q) - 2 * (# ordered distinct non-H-pairs in Q) ≤ if isHTri Q then 6 else 0!
    have hpt_Q : ∀ Q : Finset (V × Fin K), ww Q ≠ 0 →
        (∑ p ∈ Q, ∑ q ∈ Q, if p ≠ q ∧ H.Adj p.1 q.1 then (1 : ℝ) else 0) -
        2 * (∑ p ∈ Q, ∑ q ∈ Q, if p ≠ q ∧ ¬ H.Adj p.1 q.1 then (1 : ℝ) else 0) ≤
        if isHTri Q then 6 else 0 := by
      intro Q hQne
      have hcard : Q.card = 3 := (hww_supp Q hQne).1
      -- Total ordered distinct pairs in Q is 3 * 2 = 6
      have htot : (∑ p ∈ Q, ∑ q ∈ Q, if p ≠ q ∧ H.Adj p.1 q.1 then (1 : ℝ) else 0) +
          (∑ p ∈ Q, ∑ q ∈ Q, if p ≠ q ∧ ¬ H.Adj p.1 q.1 then (1 : ℝ) else 0) = 6 := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ p ∈ Q, (∑ q ∈ Q, if p ≠ q ∧ H.Adj p.1 q.1 then (1 : ℝ) else 0) +
            (∑ q ∈ Q, if p ≠ q ∧ ¬ H.Adj p.1 q.1 then (1 : ℝ) else 0) = 2 := by
          intro p hp
          rw [← Finset.sum_add_distrib]
          have h2 : ∀ q ∈ Q, (if p ≠ q ∧ H.Adj p.1 q.1 then (1 : ℝ) else 0) +
              (if p ≠ q ∧ ¬ H.Adj p.1 q.1 then (1 : ℝ) else 0) = if p ≠ q then 1 else 0 := fun q _ => by
            by_cases h1 : p ≠ q <;> by_cases h2 : H.Adj p.1 q.1 <;> simp [h1, h2]
          rw [Finset.sum_congr rfl h2]
          have hfilt : Q.filter (fun q => p ≠ q) = Q.erase p := by
            ext q; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨hq, hne⟩ => ⟨hne.symm, hq⟩, fun ⟨hne, hq⟩ => ⟨hq, hne.symm⟩⟩
          rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one,
              Finset.card_erase_of_mem hp, hcard]; norm_num
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hcard]; norm_num
      by_cases htri : isHTri Q
      · simp only [htri, ↓reduceIte]
        have hnn : 0 ≤ ∑ p ∈ Q, ∑ q ∈ Q, if p ≠ q ∧ ¬ H.Adj p.1 q.1 then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        linarith
      · simp only [htri, ↓reduceIte]
        -- Since ¬ isHTri Q, some distinct p0, q0 ∈ Q have ¬ H.Adj p0.1 q0.1!
        have hex : ∃ p0 ∈ Q, ∃ q0 ∈ Q, p0 ≠ q0 ∧ ¬ H.Adj p0.1 q0.1 := by
          by_contra hall; push Not at hall
          apply htri
          have hinj : Set.InjOn Prod.fst (Q : Set (V × Fin K)) := by
            intro p hp q hq hpq
            by_contra hne
            have hadj := hall p hp q hq hne
            rw [hpq] at hadj; exact H.loopless.irrefl q.1 hadj
          refine ⟨?_, by rw [Finset.card_image_of_injOn hinj, hcard]⟩
          intro u hu v hv huv
          rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
          rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
          exact hall p hp q hq (fun h => huv (congr_arg Prod.fst h))
        rcases hex with ⟨p0, hp0, q0, hq0, hne0, hno0⟩
        -- Both (p0, q0) and (q0, p0) contribute 1 to the non-H-pair sum, so non-H sum ≥ 2!
        have hnon_ge2 : (2 : ℝ) ≤ ∑ p ∈ Q, ∑ q ∈ Q, if p ≠ q ∧ ¬ H.Adj p.1 q.1 then (1 : ℝ) else 0 := by
          have hno0' : ¬ H.Adj q0.1 p0.1 := fun h => hno0 ((H.adj_comm _ _).mp h)
          have hpair : ({p0, q0} : Finset (V × Fin K)) ⊆ Q := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          calc (2 : ℝ) = (1 : ℝ) + 1 := by norm_num
            _ ≤ (∑ q ∈ Q, if p0 ≠ q ∧ ¬ H.Adj p0.1 q.1 then (1 : ℝ) else 0) +
                (∑ q ∈ Q, if q0 ≠ q ∧ ¬ H.Adj q0.1 q.1 then (1 : ℝ) else 0) := by
                have h1 : (1 : ℝ) ≤ ∑ q ∈ Q, if p0 ≠ q ∧ ¬ H.Adj p0.1 q.1 then (1 : ℝ) else 0 := by
                  calc (1 : ℝ) = (if p0 ≠ q0 ∧ ¬ H.Adj p0.1 q0.1 then (1 : ℝ) else 0) := by simp [hne0, hno0]
                    _ ≤ ∑ q ∈ Q, (if p0 ≠ q ∧ ¬ H.Adj p0.1 q.1 then (1 : ℝ) else 0) :=
                        Finset.single_le_sum (f := fun q => if p0 ≠ q ∧ ¬ H.Adj p0.1 q.1 then (1 : ℝ) else 0)
                          (fun _ _ => by split_ifs <;> norm_num) hq0
                have h2 : (1 : ℝ) ≤ ∑ q ∈ Q, if q0 ≠ q ∧ ¬ H.Adj q0.1 q.1 then (1 : ℝ) else 0 := by
                  calc (1 : ℝ) = (if q0 ≠ p0 ∧ ¬ H.Adj q0.1 p0.1 then (1 : ℝ) else 0) := by simp [hne0.symm, hno0']
                    _ ≤ ∑ q ∈ Q, (if q0 ≠ q ∧ ¬ H.Adj q0.1 q.1 then (1 : ℝ) else 0) :=
                        Finset.single_le_sum (f := fun q => if q0 ≠ q ∧ ¬ H.Adj q0.1 q.1 then (1 : ℝ) else 0)
                          (fun _ _ => by split_ifs <;> norm_num) hp0
                linarith
            _ = ∑ p ∈ ({p0, q0} : Finset (V × Fin K)), ∑ q ∈ Q, if p ≠ q ∧ ¬ H.Adj p.1 q.1 then (1 : ℝ) else 0 := by
                rw [Finset.sum_pair hne0]
            _ ≤ ∑ p ∈ Q, ∑ q ∈ Q, if p ≠ q ∧ ¬ H.Adj p.1 q.1 then (1 : ℝ) else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg hpair fun _ _ _ =>
                  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        linarith
    -- Multiply hpt_Q by ww Q and sum over all Q!
    have hsum_all :
        (∑ Q : Finset (V × Fin K), ww Q * ∑ p ∈ Q, ∑ q ∈ Q, if p ≠ q ∧ H.Adj p.1 q.1 then (1 : ℝ) else 0) -
        2 * (∑ Q : Finset (V × Fin K), ww Q * ∑ p ∈ Q, ∑ q ∈ Q, if p ≠ q ∧ ¬ H.Adj p.1 q.1 then (1 : ℝ) else 0) ≤
        6 * ∑ Q : Finset (V × Fin K), if isHTri Q then ww Q else 0 := by
      have h1 : 6 * ∑ Q : Finset (V × Fin K), (if isHTri Q then ww Q else 0) =
          ∑ Q : Finset (V × Fin K), ww Q * (if isHTri Q then 6 else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Q _ => by split_ifs <;> ring
      rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun Q _ => ?_
      by_cases hQ0 : ww Q = 0
      · simp [hQ0]
      · have hle := mul_le_mul_of_nonneg_left (hpt_Q Q hQ0) (hww_nn Q)
        linarith [show ww Q * ((∑ p ∈ Q, ∑ q ∈ Q, if p ≠ q ∧ H.Adj p.1 q.1 then (1 : ℝ) else 0) -
            2 * ∑ p ∈ Q, ∑ q ∈ Q, if p ≠ q ∧ ¬ H.Adj p.1 q.1 then (1 : ℝ) else 0) =
          ww Q * (∑ p ∈ Q, ∑ q ∈ Q, if p ≠ q ∧ H.Adj p.1 q.1 then (1 : ℝ) else 0) -
          2 * (ww Q * ∑ p ∈ Q, ∑ q ∈ Q, if p ≠ q ∧ ¬ H.Adj p.1 q.1 then (1 : ℝ) else 0) by ring]
    -- Helper: double sum over (p, q) with predicate P(p, q)
    have hpair_eval : ∀ (P : V × Fin K → V × Fin K → Prop) [DecidableRel P],
        (∑ Q : Finset (V × Fin K), ww Q * ∑ p ∈ Q, ∑ q ∈ Q, if p ≠ q ∧ P p q then (1 : ℝ) else 0) =
        ∑ p : V × Fin K, ∑ q : V × Fin K, if p ≠ q ∧ P p q then WG.μ p * WG.μ q * WG.W p q else 0 := by
      intro P _
      have hcov' : ∀ p q : V × Fin K, (if p ≠ q ∧ P p q then WG.μ p * WG.μ q * WG.W p q else 0) =
          ∑ Q : Finset (V × Fin K), if p ∈ Q ∧ q ∈ Q ∧ p ≠ q ∧ P p q then ww Q else 0 := fun p q => by
        by_cases h : p ≠ q ∧ P p q
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), ← hww_cov p q h.1, Finset.sum_filter]
          refine Finset.sum_congr rfl fun Q _ => ?_
          by_cases hp : p ∈ Q <;> by_cases hq : q ∈ Q <;> simp [hp, hq, h.1, h.2]
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
          symm; refine Finset.sum_eq_zero fun Q _ => ?_
          split_ifs with h2
          · exact absurd ⟨h2.2.2.1, h2.2.2.2⟩ h
          · rfl
      simp_rw [hcov']
      rw [Finset.sum_comm]
      have hswap2 : ∑ p : V × Fin K, ∑ Q : Finset (V × Fin K), ∑ q : V × Fin K,
            (if p ∈ Q ∧ q ∈ Q ∧ p ≠ q ∧ P p q then ww Q else 0) =
          ∑ Q : Finset (V × Fin K), ∑ p : V × Fin K, ∑ q : V × Fin K,
            (if p ∈ Q ∧ q ∈ Q ∧ p ≠ q ∧ P p q then ww Q else 0) := Finset.sum_comm
      symm
      calc ∑ q : V × Fin K, ∑ p : V × Fin K, ∑ Q : Finset (V × Fin K),
              (if p ∈ Q ∧ q ∈ Q ∧ p ≠ q ∧ P p q then ww Q else 0)
          = ∑ p : V × Fin K, ∑ q : V × Fin K, ∑ Q : Finset (V × Fin K),
              (if p ∈ Q ∧ q ∈ Q ∧ p ≠ q ∧ P p q then ww Q else 0) := Finset.sum_comm
        _ = ∑ p : V × Fin K, ∑ Q : Finset (V × Fin K), ∑ q : V × Fin K,
              (if p ∈ Q ∧ q ∈ Q ∧ p ≠ q ∧ P p q then ww Q else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ Q : Finset (V × Fin K), ∑ p : V × Fin K, ∑ q : V × Fin K,
              (if p ∈ Q ∧ q ∈ Q ∧ p ≠ q ∧ P p q then ww Q else 0) := hswap2
        _ = ∑ Q : Finset (V × Fin K), ww Q * ∑ p ∈ Q, ∑ q ∈ Q, if p ≠ q ∧ P p q then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun Q _ => ?_
            rw [Finset.mul_sum]
            trans (∑ p ∈ Q, ∑ q ∈ Q, if p ≠ q ∧ P p q then ww Q else 0)
            · have hf1 : Finset.univ.filter (fun p => p ∈ Q) = Q := by ext p; simp
              trans (∑ p : V × Fin K, if p ∈ Q then ∑ q ∈ Q, if p ≠ q ∧ P p q then ww Q else 0 else 0)
              · refine Finset.sum_congr rfl fun p _ => ?_
                by_cases hp : p ∈ Q
                · simp only [hp, true_and, ↓reduceIte]
                  trans (∑ q : V × Fin K, if q ∈ Q then (if p ≠ q ∧ P p q then ww Q else 0) else 0)
                  · refine Finset.sum_congr rfl fun q _ => by by_cases hq : q ∈ Q <;> simp [hq]
                  · rw [← Finset.sum_filter, hf1]
                · simp [hp]
              · rw [← Finset.sum_filter, hf1]
            · refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
    have hH_sum : (∑ Q : Finset (V × Fin K), ww Q * ∑ p ∈ Q, ∑ q ∈ Q, if p ≠ q ∧ H.Adj p.1 q.1 then (1 : ℝ) else 0) =
        (∑ v : V, (H.degree v : ℝ)) / (m : ℝ) ^ 2 := by
      rw [hpair_eval (fun p q => H.Adj p.1 q.1)]
      have hterm : ∀ p q : V × Fin K, (if p ≠ q ∧ H.Adj p.1 q.1 then WG.μ p * WG.μ q * WG.W p q else 0) =
          if H.Adj p.1 q.1 then 1 / ((K : ℝ) * (m : ℝ)) ^ 2 else 0 := fun p q => by
        by_cases hadj : H.Adj p.1 q.1
        · have hne : p ≠ q := fun h => H.loopless.irrefl p.1 (by rwa [← h] at hadj)
          dsimp only [WG]
          rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hne, hadj⟩ h),
              ite_eq_right_iff.mpr (fun h => absurd h hne),
              ite_eq_left_iff.mpr (fun h => absurd hadj h),
              ite_eq_left_iff.mpr (fun h => absurd hadj h)]
          ring
        · simp [hadj]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have h1 : ∀ u : V, ∑ _ : Fin K, ∑ v : V, ∑ _ : Fin K,
            (if H.Adj u v then 1 / ((K : ℝ) * (m : ℝ)) ^ 2 else (0 : ℝ)) =
          (H.degree u : ℝ) / (m : ℝ) ^ 2 := fun u => by
        have h2 : ∀ v : V, ∑ _ : Fin K, (if H.Adj u v then 1 / ((K : ℝ) * (m : ℝ)) ^ 2 else (0 : ℝ)) =
            if H.Adj u v then (K : ℝ) / ((K : ℝ) * (m : ℝ)) ^ 2 else 0 := fun v => by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          by_cases hadj : H.Adj u v <;> simp [hadj]; ring
        simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_filter]
        have hfilt : (Finset.univ.filter (fun v : V => H.Adj u v)).card = H.degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
        rw [Finset.sum_const, hfilt, nsmul_eq_mul]
        field_simp [ne_of_gt hKR, ne_of_gt hmR]
      simp_rw [h1, ← Finset.sum_div]
    have hnonH_sum : (∑ Q : Finset (V × Fin K), ww Q * ∑ p ∈ Q, ∑ q ∈ Q, if p ≠ q ∧ ¬ H.Adj p.1 q.1 then (1 : ℝ) else 0) ≤
        (1 - θ) * (1 - (∑ v : V, (H.degree v : ℝ)) / (m : ℝ) ^ 2) := by
      rw [hpair_eval (fun p q => ¬ H.Adj p.1 q.1)]
      have hterm : ∀ p q : V × Fin K, (if p ≠ q ∧ ¬ H.Adj p.1 q.1 then WG.μ p * WG.μ q * WG.W p q else 0) ≤
          if ¬ H.Adj p.1 q.1 then (1 - θ) / ((K : ℝ) * (m : ℝ)) ^ 2 else 0 := fun p q => by
        dsimp only [WG]
        by_cases hne : p ≠ q <;> by_cases hadj : H.Adj p.1 q.1
        · simp [hne, hadj]
        · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hne, hadj⟩ h),
              ite_eq_right_iff.mpr (fun h => absurd h hne),
              ite_eq_right_iff.mpr (fun h => absurd h hadj),
              ite_eq_left_iff.mpr (fun h => absurd hadj h)]
          exact le_of_eq (by ring)
        · simp [hne, hadj]
        · simp only [hne, hadj, not_false_eq_true, false_and, ↓reduceIte]
          exact div_nonneg (by linarith) (sq_nonneg _)
      calc ∑ p : V × Fin K, ∑ q : V × Fin K, (if p ≠ q ∧ ¬ H.Adj p.1 q.1 then WG.μ p * WG.μ q * WG.W p q else 0)
          ≤ ∑ p : V × Fin K, ∑ q : V × Fin K, (if ¬ H.Adj p.1 q.1 then (1 - θ) / ((K : ℝ) * (m : ℝ)) ^ 2 else 0) :=
            Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hterm p q
        _ = (1 - θ) * (1 - (∑ v : V, (H.degree v : ℝ)) / (m : ℝ) ^ 2) := by
            rw [Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type]
            have h1 : ∀ u : V, ∑ _ : Fin K, ∑ v : V, ∑ _ : Fin K,
                  (if ¬ H.Adj u v then (1 - θ) / ((K : ℝ) * (m : ℝ)) ^ 2 else (0 : ℝ)) =
                (1 - θ) * ((m : ℝ) - (H.degree u : ℝ)) / (m : ℝ) ^ 2 := fun u => by
              have h2 : ∀ v : V, ∑ _ : Fin K, (if ¬ H.Adj u v then (1 - θ) / ((K : ℝ) * (m : ℝ)) ^ 2 else (0 : ℝ)) =
                  if ¬ H.Adj u v then (K : ℝ) * (1 - θ) / ((K : ℝ) * (m : ℝ)) ^ 2 else 0 := fun v => by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                by_cases hadj : H.Adj u v <;> simp [hadj]; ring
              simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hsplit : ∑ v : V, (if ¬ H.Adj u v then (K : ℝ) * (1 - θ) / ((K : ℝ) * (m : ℝ)) ^ 2 else 0) =
                  (∑ _ : V, (K : ℝ) * (1 - θ) / ((K : ℝ) * (m : ℝ)) ^ 2) -
                  ∑ v : V, (if H.Adj u v then (K : ℝ) * (1 - θ) / ((K : ℝ) * (m : ℝ)) ^ 2 else 0) := by
                rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ => by by_cases hadj : H.Adj u v <;> simp [hadj]
              rw [hsplit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_filter]
              have hfilt : (Finset.univ.filter (fun v : V => H.Adj u v)).card = H.degree u := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
              rw [Finset.sum_const, hfilt, nsmul_eq_mul]
              have hcardV : (Fintype.card V : ℝ) = (m : ℝ) := rfl
              rw [hcardV]
              field_simp [ne_of_gt hKR, ne_of_gt hmR]
            simp_rw [h1, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hcardV : (Fintype.card V : ℝ) = (m : ℝ) := rfl
            rw [hcardV]
            field_simp [ne_of_gt hmR]
    have hW_sum : ∑ T : Finset V, w T = (m : ℝ) ^ 2 * ∑ Q : Finset (V × Fin K), if isHTri Q then ww Q else 0 := by
      dsimp only [w]
      trans (∑ T : Finset V, (m : ℝ) ^ 2 *
          ∑ Q ∈ Finset.univ.filter (fun Q : Finset (V × Fin K) => Q.image Prod.fst = T ∧ isHTri Q), ww Q)
      · refine Finset.sum_congr rfl fun T _ => ?_
        by_cases hcl : H.IsNClique 3 T
        · simp only [hcl, ↓reduceIte]
          congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext Q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isHTri]
          exact ⟨fun h => ⟨h, by rwa [h]⟩, fun h => h.1⟩
        · simp only [hcl, ↓reduceIte]
          symm; rw [mul_eq_zero]; right
          refine Finset.sum_eq_zero fun Q hQ => ?_
          rcases (Finset.mem_filter.mp hQ).2 with ⟨himg, htri⟩
          dsimp only [isHTri] at htri
          rw [himg] at htri; exact absurd htri hcl
      · rw [← Finset.mul_sum]; congr 1
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [Finset.sum_eq_single (Q.image Prod.fst)]
        · simp
        · intro T _ hT; simp [Ne.symm hT]
        · intro h; exact absurd (Finset.mem_univ _) h
    -- Combine hsum_all, hH_sum, hnonH_sum, hW_sum!
    have hdeg_avg : c ≤ (∑ v : V, (H.degree v : ℝ)) / (m : ℝ) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hmR)]
      calc c * (m : ℝ) ^ 2 = ∑ _ : V, c * (m : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ ∑ v : V, (H.degree v : ℝ) := Finset.sum_le_sum fun v _ => hmin v
    have h1mθ_eq : (1 - θ) * (1 - c) = 3 / 4 - c + 1 / ((K : ℝ) * (m : ℝ)) := by
      dsimp only [θ]; field_simp [ne_of_gt h1mc_pos]; ring
    have hnonH_bd : (1 - θ) * (1 - (∑ v : V, (H.degree v : ℝ)) / (m : ℝ) ^ 2) ≤
        3 / 4 - c + 1 / ((K : ℝ) * (m : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left (by linarith : 1 - (∑ v : V, (H.degree v : ℝ)) / (m : ℝ) ^ 2 ≤ 1 - c)
        (by linarith : 0 ≤ 1 - θ)
      linarith [h1mθ_eq]
    have h6w : (∑ v : V, (H.degree v : ℝ)) / (m : ℝ) ^ 2 - 2 * (3 / 4 - c + 1 / ((K : ℝ) * (m : ℝ))) ≤
        6 * ∑ Q : Finset (V × Fin K), if isHTri Q then ww Q else 0 := by linarith
    have hmul_m2 := mul_le_mul_of_nonneg_left h6w (sq_nonneg (m : ℝ))
    have hLHS_eq : (m : ℝ) ^ 2 * ((∑ v : V, (H.degree v : ℝ)) / (m : ℝ) ^ 2 - 2 * (3 / 4 - c + 1 / ((K : ℝ) * (m : ℝ)))) =
        (∑ v : V, (H.degree v : ℝ)) - 2 * (3 / 4 - c) * (m : ℝ) ^ 2 - 2 * ((m : ℝ) / (K : ℝ)) := by
      field_simp [ne_of_gt hmR, ne_of_gt hKR]; ring
    have hRHS_eq : (m : ℝ) ^ 2 * (6 * ∑ Q : Finset (V × Fin K), if isHTri Q then ww Q else 0) =
        6 * ∑ T : Finset V, w T := by rw [hW_sum]; ring
    linarith

/-- Reusable side-packing inequality for Theorem 1: on a side `HA` with 3+1 condition and minimum
internal weight `≥ 1 - t` (`t > 0`), the internal pairing plus `(3 + t) * 2 n^2 bOther` beats
`2 n^2 (1 - xA) xA`. -/
private lemma side_pack_bound (hDP : UnweightedThreshold 3 (1 / 4))
    {A : Type*} [Fintype A] [DecidableEq A]
    (HA : SimpleGraph A) [DecidableRel HA.Adj] (hA : 0 < Fintype.card A)
    {n : ℝ} (hn_pos : 0 < n)
    (wA : A → A → ℝ)
    (h31A : ∀ T : Finset A, HA.IsNClique 3 T → 6 ≤ ∑ u ∈ T, ∑ v ∈ T, if u ≠ v then wA u v else 0)
    (xA : ℝ) (hxA : xA = (Fintype.card A : ℝ) / n)
    (hdegA : ∀ a : A, (xA - dStarK4) * n ≤ (HA.degree a : ℝ))
    (t : ℝ) (ht0 : 0 < t)
    (hlowA : ∀ u v : A, HA.Adj u v → 1 - t ≤ wA u v)
    (bOther bA : ℝ) (hbO_nn : 0 ≤ bOther) (hbA_eq : bA = (∑ a : A, (HA.degree a : ℝ)) / (2 * n ^ 2))
    (hbO_ge : (1 - xA) * ((1 - xA) - dStarK4) / 2 ≤ bOther)
    (hcutA : 0 ≤ 3 * bOther + bA - (1 - xA) * xA) :
    0 ≤ (3 + t) * (2 * n ^ 2 * bOther) + (∑ u : A, ∑ v : A, if HA.Adj u v then wA u v else 0) -
        2 * n ^ 2 * (1 - xA) * xA := by
  classical
  set mA : ℝ := (Fintype.card A : ℝ)
  have hmA_pos : 0 < mA := Nat.cast_pos.mpr hA
  have hxA_pos : 0 < xA := by rw [hxA]; exact div_pos hmA_pos hn_pos
  have hEA_eq : ∑ a : A, (HA.degree a : ℝ) = 2 * n ^ 2 * bA := by
    rw [hbA_eq]; field_simp [ne_of_gt hn_pos]
  have hWA_pack : ∀ (wp : Finset A → ℝ),
      (∀ T, 0 ≤ wp T) → (∀ T, wp T ≠ 0 → HA.IsNClique 3 T) →
      (∀ u v : A, HA.Adj u v → ∑ T ∈ Finset.univ.filter (fun T : Finset A => u ∈ T ∧ v ∈ T), wp T ≤ 1) →
      (1 - t) * (2 * n ^ 2 * bA) + 6 * t * (∑ T : Finset A, wp T) ≤
        ∑ u : A, ∑ v : A, if HA.Adj u v then wA u v else 0 := by
    intro wp hwp0 hwp_supp hwp_cov
    have hdiff : ∑ u : A, ∑ v : A, (if HA.Adj u v then wA u v - (1 - t) else 0) =
        (∑ u : A, ∑ v : A, if HA.Adj u v then wA u v else 0) - (1 - t) * (2 * n ^ 2 * bA) := by
      rw [← hEA_eq]
      have hdeg_sum : (1 - t) * ∑ a : A, (HA.degree a : ℝ) =
          ∑ u : A, ∑ v : A, if HA.Adj u v then 1 - t else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
        have hf : Finset.univ.filter (fun v : A => HA.Adj u v) = HA.neighborFinset u := by
          ext v; simp [SimpleGraph.mem_neighborFinset]
        rw [hf, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hdeg_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    have hge : 6 * t * (∑ T : Finset A, wp T) ≤
        ∑ u : A, ∑ v : A, (if HA.Adj u v then wA u v - (1 - t) else 0) := by
      calc 6 * t * (∑ T : Finset A, wp T)
          = ∑ T : Finset A, wp T * (6 * t) := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by ring
        _ ≤ ∑ T : Finset A, wp T * (∑ u ∈ T, ∑ v ∈ T, if u ≠ v then wA u v - (1 - t) else 0) := by
            refine Finset.sum_le_sum fun T _ => ?_
            by_cases hT0 : wp T = 0
            · simp [hT0]
            · have hcl := hwp_supp T hT0
              have hsub : ∑ u ∈ T, ∑ v ∈ T, (if u ≠ v then wA u v - (1 - t) else 0) =
                  (∑ u ∈ T, ∑ v ∈ T, if u ≠ v then wA u v else 0) - 6 * (1 - t) := by
                have h6 : ∑ u ∈ T, ∑ v ∈ T, (if u ≠ v then (1 - t) else 0) = 6 * (1 - t) := by
                  have h1 : ∀ u ∈ T, ∑ v ∈ T, (if u ≠ v then (1 - t) else 0) = 2 * (1 - t) := fun u hu => by
                    have hf : T.filter (fun v => u ≠ v) = T.erase u := by
                      ext v; simp only [Finset.mem_filter, Finset.mem_erase]
                      exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
                    rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul,
                        Finset.card_erase_of_mem hu, hcl.2]; norm_num
                  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hcl.2]; ring
                rw [← h6, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
              rw [hsub]
              exact mul_le_mul_of_nonneg_left (by linarith [h31A T hcl]) (hwp0 T)
        _ = ∑ u : A, ∑ v : A,
              (if HA.Adj u v then (∑ T ∈ Finset.univ.filter (fun T : Finset A => u ∈ T ∧ v ∈ T), wp T) * (wA u v - (1 - t)) else 0) := by
            have hterm : ∀ u v : A,
                (if HA.Adj u v then (∑ T ∈ Finset.univ.filter (fun T : Finset A => u ∈ T ∧ v ∈ T), wp T) * (wA u v - (1 - t)) else 0) =
                ∑ T : Finset A, if u ∈ T ∧ v ∈ T ∧ u ≠ v then wp T * (wA u v - (1 - t)) else 0 := fun u v => by
              by_cases huv : HA.Adj u v
              · have hne : u ≠ v := HA.ne_of_adj huv
                simp only [huv, ↓reduceIte, Finset.sum_mul, Finset.sum_filter]
                exact Finset.sum_congr rfl fun T _ => by by_cases h : u ∈ T ∧ v ∈ T <;> simp [h, hne]
              · simp only [huv, ↓reduceIte]; symm
                refine Finset.sum_eq_zero fun T _ => ?_
                split_ifs with h
                · by_cases hT0 : wp T = 0
                  · simp [hT0]
                  · exact absurd ((hwp_supp T hT0).1 h.1 h.2.1 h.2.2) huv
                · rfl
            simp_rw [hterm]
            rw [Finset.sum_comm]
            have hswap : ∑ u : A, ∑ T : Finset A, ∑ v : A, (if u ∈ T ∧ v ∈ T ∧ u ≠ v then wp T * (wA u v - (1 - t)) else 0) =
                ∑ T : Finset A, ∑ u : A, ∑ v : A, (if u ∈ T ∧ v ∈ T ∧ u ≠ v then wp T * (wA u v - (1 - t)) else 0) :=
              Finset.sum_comm
            symm
            calc ∑ v : A, ∑ u : A, ∑ T : Finset A, (if u ∈ T ∧ v ∈ T ∧ u ≠ v then wp T * (wA u v - (1 - t)) else 0)
                = ∑ u : A, ∑ v : A, ∑ T : Finset A, (if u ∈ T ∧ v ∈ T ∧ u ≠ v then wp T * (wA u v - (1 - t)) else 0) := Finset.sum_comm
              _ = ∑ u : A, ∑ T : Finset A, ∑ v : A, (if u ∈ T ∧ v ∈ T ∧ u ≠ v then wp T * (wA u v - (1 - t)) else 0) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ T : Finset A, ∑ u : A, ∑ v : A, (if u ∈ T ∧ v ∈ T ∧ u ≠ v then wp T * (wA u v - (1 - t)) else 0) := hswap
              _ = ∑ T : Finset A, wp T * ∑ u ∈ T, ∑ v ∈ T, if u ≠ v then wA u v - (1 - t) else 0 := by
                  refine Finset.sum_congr rfl fun T _ => ?_
                  rw [Finset.mul_sum]
                  trans (∑ u ∈ T, ∑ v ∈ T, if u ≠ v then wp T * (wA u v - (1 - t)) else 0)
                  · have hf : Finset.univ.filter (fun u => u ∈ T) = T := by ext u; simp
                    trans (∑ u : A, if u ∈ T then ∑ v ∈ T, if u ≠ v then wp T * (wA u v - (1 - t)) else 0 else 0)
                    · refine Finset.sum_congr rfl fun u _ => ?_
                      by_cases hu : u ∈ T
                      · simp only [hu, true_and, ↓reduceIte]
                        trans (∑ v : A, if v ∈ T then (if u ≠ v then wp T * (wA u v - (1 - t)) else 0) else 0)
                        · refine Finset.sum_congr rfl fun v _ => by by_cases hv : v ∈ T <;> simp [hv]
                        · rw [← Finset.sum_filter, hf]
                      · simp [hu]
                    · rw [← Finset.sum_filter, hf]
                  · refine Finset.sum_congr rfl fun u _ => ?_
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        _ ≤ ∑ u : A, ∑ v : A, (if HA.Adj u v then wA u v - (1 - t) else 0) := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
            by_cases huv : HA.Adj u v
            · simp only [huv, ↓reduceIte]
              have hnn : 0 ≤ wA u v - (1 - t) := by linarith [hlowA u v huv]
              exact mul_le_of_le_one_left hnn (hwp_cov u v huv)
            · simp [huv]
    linarith
  by_cases h4d : 4 * dStarK4 ≤ xA
  · have hminA : ∀ a : A, (1 - (1 / 4 : ℝ)) * (Fintype.card A : ℝ) ≤ (HA.degree a : ℝ) := fun a => by
      have h1 := hdegA a
      have hmA_eq : (Fintype.card A : ℝ) = xA * n := by rw [hxA]; exact (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
      rw [hmA_eq]; nlinarith
    rcases hasFractionalCliqueDecomp_of_unweightedThreshold HA hDP hminA with ⟨wp, hwp0, hwp_supp, hwp_cov⟩
    have h3L : ∑ T : Finset A, wp T = n ^ 2 * bA / 3 := by
      have hsum3 : 6 * ∑ T : Finset A, wp T = ∑ u : A, (HA.degree u : ℝ) := by
        have h1 : ∀ u : A, (HA.degree u : ℝ) = ∑ v : A, if HA.Adj u v then (1 : ℝ) else 0 := fun u => by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext v; simp [SimpleGraph.mem_neighborFinset]
        simp_rw [h1]
        have hcov' : ∀ u v : A, (if HA.Adj u v then (1 : ℝ) else 0) =
            ∑ T : Finset A, if u ∈ T ∧ v ∈ T ∧ u ≠ v then wp T else 0 := fun u v => by
          by_cases huv : HA.Adj u v
          · have hne : u ≠ v := HA.ne_of_adj huv
            simp only [huv, ↓reduceIte]; rw [← hwp_cov u v huv, Finset.sum_filter]
            refine Finset.sum_congr rfl fun T _ => ?_
            by_cases h : u ∈ T ∧ v ∈ T <;> simp [h, hne]
          · simp only [huv, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun T _ => ?_
            split_ifs with h
            · by_cases hT0 : wp T = 0; · exact hT0
              · exact absurd ((hwp_supp T hT0).1 h.1 h.2.1 h.2.2) huv
            · rfl
        simp_rw [hcov']
        symm
        calc ∑ u : A, ∑ v : A, ∑ T : Finset A, (if u ∈ T ∧ v ∈ T ∧ u ≠ v then wp T else 0)
            = ∑ u : A, ∑ T : Finset A, ∑ v : A, (if u ∈ T ∧ v ∈ T ∧ u ≠ v then wp T else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ T : Finset A, ∑ u : A, ∑ v : A, (if u ∈ T ∧ v ∈ T ∧ u ≠ v then wp T else 0) := Finset.sum_comm
          _ = 6 * ∑ T : Finset A, wp T := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => ?_
              by_cases hT0 : wp T = 0
              · simp [hT0]
              · have hcl := hwp_supp T hT0
                have hinner : ∀ u : A, (∑ v : A, if u ∈ T ∧ v ∈ T ∧ u ≠ v then wp T else 0) =
                    if u ∈ T then 2 * wp T else 0 := fun u => by
                  by_cases hu : u ∈ T
                  · simp only [hu, true_and, ↓reduceIte]
                    have hf : Finset.univ.filter (fun v => v ∈ T ∧ u ≠ v) = T.erase u := by
                      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                      exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
                    rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul,
                        Finset.card_erase_of_mem hu, hcl.2]; norm_num
                  · simp [hu]
                simp_rw [hinner, ← Finset.sum_filter]
                have hf : Finset.univ.filter (fun u => u ∈ T) = T := by ext u; simp
                rw [hf, Finset.sum_const, nsmul_eq_mul, hcl.2]; ring
      linarith [hEA_eq, hsum3]
    have hWA := hWA_pack wp hwp0 hwp_supp (fun u v huv => le_of_eq (hwp_cov u v huv))
    rw [h3L] at hWA
    have h2n2 : 0 < 2 * n ^ 2 := by positivity
    have h1' : 0 ≤ (2 * n ^ 2) * (3 * bOther + bA - (1 - xA) * xA) := mul_nonneg (le_of_lt h2n2) hcutA
    have h2' : 0 ≤ (2 * n ^ 2) * (t * bOther) := mul_nonneg (le_of_lt h2n2) (mul_nonneg (le_of_lt ht0) hbO_nn)
    have hident : (3 + t) * (2 * n ^ 2 * bOther) + ((1 - t) * (2 * n ^ 2 * bA) + 6 * t * (n ^ 2 * bA / 3)) -
        2 * n ^ 2 * (1 - xA) * xA =
        (2 * n ^ 2) * (3 * bOther + bA - (1 - xA) * xA) + (2 * n ^ 2) * (t * bOther) := by ring
    linarith [hWA, h1', h2', hident]
  · by_cases h2d : 2 * dStarK4 ≤ xA
    · by_contra hneg; push Not at hneg
      let lhs := (3 + t) * (2 * n ^ 2 * bOther) +
          (∑ u : A, ∑ v : A, if HA.Adj u v then wA u v else 0) - 2 * n ^ 2 * (1 - xA) * xA
      have hlhs_neg : lhs < 0 := hneg
      let ε : ℝ := (-lhs) / (4 * t)
      have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
      let cA : ℝ := 1 - dStarK4 / xA
      have hcA_le : cA ≤ 3 / 4 := by
        dsimp only [cA]; have : 1 / 4 ≤ dStarK4 / xA := (div_le_div_iff₀ (by norm_num) hxA_pos).mpr (by linarith)
        linarith
      have hminA : ∀ a : A, cA * (Fintype.card A : ℝ) ≤ (HA.degree a : ℝ) := fun a => by
        have h1 := hdegA a
        have hmA_eq : (Fintype.card A : ℝ) = xA * n := by rw [hxA]; exact (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
        rw [hmA_eq]; dsimp only [cA]
        have hrew : (1 - dStarK4 / xA) * (xA * n) = (xA - dStarK4) * n := by field_simp [ne_of_gt hxA_pos]
        linarith
      rcases fractional_triangle_packing_of_dp hDP HA hA hcA_le hminA hε_pos with
        ⟨wp, hwp0, hwp_supp, hwp_cov, hwp_mass⟩
      have hWA := hWA_pack wp hwp0 hwp_supp hwp_cov
      have hrem := exact_k4_packing_remainder (1 - xA)
      have h1m1 : 1 - (1 - xA) = xA := by ring
      rw [h1m1] at hrem
      have hpack_scaled : 6 * (∑ T : Finset A, wp T) ≥
          2 * n ^ 2 * (bA - (3 / 4 - cA) * xA ^ 2) - 2 * ε := by
        have hmA_eq : (Fintype.card A : ℝ) = xA * n := by rw [hxA]; exact (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
        rw [hEA_eq, hmA_eq] at hwp_mass
        linarith [show (3 / 4 - cA) * (xA * n) ^ 2 = n ^ 2 * ((3 / 4 - cA) * xA ^ 2) by ring]
      have hcA_term : (3 / 4 - cA) * xA ^ 2 = dStarK4 * xA - xA ^ 2 / 4 := by
        dsimp only [cA]; field_simp [ne_of_gt hxA_pos]; ring
      have hpack2 : 0 ≤ bOther - bA + (bA - (3 / 4 - cA) * xA ^ 2) := by
        rw [hcA_term]
        nlinarith [hbO_ge, hrem, sq_nonneg ((1 - xA) - (1 - dStarK4) / 3)]
      have hcomb : -2 * t * ε ≤ lhs := by
        dsimp only [lhs]
        have h2n2 : 0 < 2 * n ^ 2 := by positivity
        have h1' : 0 ≤ (2 * n ^ 2) * (3 * bOther + bA - (1 - xA) * xA) := mul_nonneg (le_of_lt h2n2) hcutA
        have h2' : 0 ≤ (2 * n ^ 2) * (t * (bOther - bA + (bA - (3 / 4 - cA) * xA ^ 2))) :=
          mul_nonneg (le_of_lt h2n2) (mul_nonneg (le_of_lt ht0) hpack2)
        have h3' : t * (2 * n ^ 2 * (bA - (3 / 4 - cA) * xA ^ 2) - 2 * ε) ≤ t * (6 * ∑ T : Finset A, wp T) :=
          mul_le_mul_of_nonneg_left hpack_scaled (le_of_lt ht0)
        linarith [hWA, h1', h2', h3']
      have h2tε : 2 * t * ε = (-lhs) / 2 := by dsimp only [ε]; field_simp [ne_of_gt ht0]; ring
      linarith
    · have hWA := hWA_pack (fun _ => 0) (fun _ => le_refl 0) (fun _ h => absurd rfl h) (fun _ _ _ => by simp)
      simp only [Finset.sum_const_zero, mul_zero, add_zero] at hWA
      have hbA_le : bA ≤ xA ^ 2 / 2 := by
        rw [hbA_eq, div_le_iff₀ (by positivity)]
        have hsum_deg : ∑ a : A, (HA.degree a : ℝ) ≤ mA ^ 2 := by
          calc ∑ a : A, (HA.degree a : ℝ) ≤ ∑ _ : A, mA := Finset.sum_le_sum fun a _ => by
                have h1 : HA.degree a ≤ Fintype.card A := by
                  rw [← SimpleGraph.card_neighborFinset_eq_degree]
                  exact Finset.card_le_univ _
                dsimp only [mA]; exact_mod_cast h1
            _ = mA ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        have hmA_eq : mA = xA * n := by rw [hxA]; dsimp only [mA]; exact (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
        rw [hmA_eq] at hsum_deg; nlinarith
      have hbO_gt_bA : bA ≤ bOther := by
        have h1 : xA ^ 2 / 2 ≤ (1 - xA) * ((1 - xA) - dStarK4) / 2 := by
          have := dStarK4_lt_613_3125; have := dStarK4_pos; nlinarith
        linarith
      have h2n2 : 0 < 2 * n ^ 2 := by positivity
      have h1' : 0 ≤ (2 * n ^ 2) * (3 * bOther + bA - (1 - xA) * xA) := mul_nonneg (le_of_lt h2n2) hcutA
      have h2' : 0 ≤ (2 * n ^ 2) * (t * (bOther - bA)) :=
        mul_nonneg (le_of_lt h2n2) (mul_nonneg (le_of_lt ht0) (by linarith))
      linarith [hWA, h1', h2']

set_option maxHeartbeats 800000 in
/-- **Theorem 1 (Complete-Join Cut Exclusion, conditional ONLY on `UnweightedThreshold 3 (1/4)`)**:
on ANY complete join `G = twoGraphJoin H₁ H₂` of two nonempty finite simple graphs with
$\delta(G) \ge (6 - 3\sqrt{3})|V(G)|$, NO Farkas separator can be constant and strictly negative
across the cut (internal edge prices on `H₁` and `H₂` can be arbitrary real numbers). -/
theorem complete_join_no_constant_neg_cross_separator (hDP : UnweightedThreshold 3 (1 / 4))
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (h1 : 0 < Fintype.card V₁) (h2 : 0 < Fintype.card V₂)
    (hmin : ∀ v : V₁ ⊕ V₂, (6 - 3 * Real.sqrt 3) * (Fintype.card (V₁ ⊕ V₂) : ℝ) ≤
      ((twoGraphJoin H₁ H₂).degree v : ℝ))
    (p : (V₁ ⊕ V₂) → (V₁ ⊕ V₂) → ℝ)
    (hp_symm : ∀ u v, p u v = p v u)
    (γ : ℝ) (hγ : γ < 0)
    (hp_cross : ∀ (a : V₁) (b : V₂), p (Sum.inl a) (Sum.inr b) = γ)
    (hp_k4 : ∀ Q : Finset (V₁ ⊕ V₂), (twoGraphJoin H₁ H₂).IsNClique 4 Q →
      0 ≤ ∑ u ∈ Q, ∑ v ∈ Q, if u ≠ v then p u v else 0) :
    0 ≤ ∑ u : V₁ ⊕ V₂, ∑ v : V₁ ⊕ V₂, if (twoGraphJoin H₁ H₂).Adj u v then p u v else 0 := by
  classical
  -- Rescale prices by -1/γ > 0 so cross prices equal -1!
  let s : ℝ := -1 / γ
  have hs_pos : 0 < s := div_pos_of_neg_of_neg (by norm_num) hγ
  let w : (V₁ ⊕ V₂) → (V₁ ⊕ V₂) → ℝ := fun u v => s * p u v
  have hw_symm : ∀ u v, w u v = w v u := fun u v => by dsimp only [w]; rw [hp_symm]
  have hw_cross : ∀ (a : V₁) (b : V₂), w (Sum.inl a) (Sum.inr b) = -1 := fun a b => by
    dsimp only [w, s]; rw [hp_cross a b]; field_simp [ne_of_lt hγ]
  have hw_cross' : ∀ (b : V₂) (a : V₁), w (Sum.inr b) (Sum.inl a) = -1 := fun b a => by
    rw [hw_symm, hw_cross]
  have hw_k4 : ∀ Q : Finset (V₁ ⊕ V₂), (twoGraphJoin H₁ H₂).IsNClique 4 Q →
      0 ≤ ∑ u ∈ Q, ∑ v ∈ Q, if u ≠ v then w u v else 0 := fun Q hQ => by
    have h1' : ∑ u ∈ Q, ∑ v ∈ Q, (if u ≠ v then w u v else 0) =
        s * ∑ u ∈ Q, ∑ v ∈ Q, (if u ≠ v then p u v else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by dsimp only [w]; split_ifs <;> ring
    rw [h1']; exact mul_nonneg (le_of_lt hs_pos) (hp_k4 Q hQ)
  -- It suffices to prove 0 ≤ ∑ u, ∑ v, if G.Adj u v then w u v else 0!
  suffices hgoal : 0 ≤ ∑ u : V₁ ⊕ V₂, ∑ v : V₁ ⊕ V₂, if (twoGraphJoin H₁ H₂).Adj u v then w u v else 0 by
    have hsc : ∑ u : V₁ ⊕ V₂, ∑ v : V₁ ⊕ V₂, (if (twoGraphJoin H₁ H₂).Adj u v then w u v else 0) =
        s * ∑ u : V₁ ⊕ V₂, ∑ v : V₁ ⊕ V₂, (if (twoGraphJoin H₁ H₂).Adj u v then p u v else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by dsimp only [w]; split_ifs <;> ring
    rw [hsc] at hgoal
    exact nonneg_of_mul_nonneg_right hgoal hs_pos
  -- Normalized sizes and edge sums
  set n : ℝ := (Fintype.card (V₁ ⊕ V₂) : ℝ)
  set x : ℝ := (Fintype.card V₁ : ℝ) / n
  set y : ℝ := (Fintype.card V₂ : ℝ) / n
  have hn_pos : 0 < n := by
    dsimp only [n]; rw [Fintype.card_sum]; push_cast
    have h1' : (0 : ℝ) < Fintype.card V₁ := Nat.cast_pos.mpr h1
    have h2' : (0 : ℝ) < Fintype.card V₂ := Nat.cast_pos.mpr h2
    linarith
  have hx_pos : 0 < x := div_pos (Nat.cast_pos.mpr h1) hn_pos
  have hy_pos : 0 < y := div_pos (Nat.cast_pos.mpr h2) hn_pos
  have hxy : x + y = 1 := by
    dsimp only [x, y, n]; rw [← add_div, Fintype.card_sum]; push_cast
    have hsum_pos : (0 : ℝ) < (Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) := by
      have h1' : (0 : ℝ) < Fintype.card V₁ := Nat.cast_pos.mpr h1
      have h2' : (0 : ℝ) < Fintype.card V₂ := Nat.cast_pos.mpr h2
      linarith
    exact div_self (ne_of_gt hsum_pos)
  set W₁ : ℝ := ∑ a : V₁, ∑ b : V₁, if H₁.Adj a b then w (Sum.inl a) (Sum.inl b) else 0
  set W₂ : ℝ := ∑ a : V₂, ∑ b : V₂, if H₂.Adj a b then w (Sum.inr a) (Sum.inr b) else 0
  set E₁ : ℝ := ∑ a : V₁, (H₁.degree a : ℝ)
  set E₂ : ℝ := ∑ b : V₂, (H₂.degree b : ℝ)
  set bX : ℝ := E₁ / (2 * n ^ 2)
  set bY : ℝ := E₂ / (2 * n ^ 2)
  -- Express total pairing as W₁ + W₂ - 2 * |V₁| * |V₂| = W₁ + W₂ - 2 * n^2 * x * y
  have htot_eq : (∑ u : V₁ ⊕ V₂, ∑ v : V₁ ⊕ V₂, if (twoGraphJoin H₁ H₂).Adj u v then w u v else 0) =
      W₁ + W₂ - 2 * n ^ 2 * x * y := by
    rw [Fintype.sum_sum_type]
    simp_rw [Fintype.sum_sum_type]
    have hc1 : ∑ a : V₁, ∑ b : V₂, (if (twoGraphJoin H₁ H₂).Adj (Sum.inl a) (Sum.inr b) then w (Sum.inl a) (Sum.inr b) else 0) =
        -(n ^ 2 * x * y) := by
      have hterm : ∀ a b, (if (twoGraphJoin H₁ H₂).Adj (Sum.inl a) (Sum.inr b) then w (Sum.inl a) (Sum.inr b) else 0) = -1 :=
        fun a b => by simp only [twoGraphJoin, ↓reduceIte, hw_cross a b]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [x, y]; field_simp [ne_of_gt hn_pos]
    have hc2 : ∑ b : V₂, ∑ a : V₁, (if (twoGraphJoin H₁ H₂).Adj (Sum.inr b) (Sum.inl a) then w (Sum.inr b) (Sum.inl a) else 0) =
        -(n ^ 2 * x * y) := by
      have hterm : ∀ b a, (if (twoGraphJoin H₁ H₂).Adj (Sum.inr b) (Sum.inl a) then w (Sum.inr b) (Sum.inl a) else 0) = -1 :=
        fun b a => by simp only [twoGraphJoin, ↓reduceIte, hw_cross' b a]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [x, y]; field_simp [ne_of_gt hn_pos]
    have h1_eq : ∑ a : V₁, ∑ b : V₁, (if (twoGraphJoin H₁ H₂).Adj (Sum.inl a) (Sum.inl b) then w (Sum.inl a) (Sum.inl b) else 0) = W₁ := rfl
    have h2_eq : ∑ a : V₂, ∑ b : V₂, (if (twoGraphJoin H₁ H₂).Adj (Sum.inr a) (Sum.inr b) then w (Sum.inr a) (Sum.inr b) else 0) = W₂ := rfl
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1_eq, h2_eq, hc1, hc2]; ring
  rw [htot_eq]
  -- Degree lower bounds on H₁ and H₂
  have hdeg1 : ∀ a : V₁, (x - dStarK4) * n ≤ (H₁.degree a : ℝ) := fun a => by
    have h := hmin (Sum.inl a)
    rw [twoGraphJoin_degree_inl, Nat.cast_add, ← one_sub_dStarK4] at h
    have hy_eq : (Fintype.card V₂ : ℝ) = y * n := by dsimp only [y]; field_simp [ne_of_gt hn_pos]
    linarith [show (1 - dStarK4) * n = (x - dStarK4) * n + y * n by nlinarith [hxy]]
  have hdeg2 : ∀ b : V₂, (y - dStarK4) * n ≤ (H₂.degree b : ℝ) := fun b => by
    have h := hmin (Sum.inr b)
    rw [twoGraphJoin_degree_inr, Nat.cast_add, ← one_sub_dStarK4] at h
    have hx_eq : (Fintype.card V₁ : ℝ) = x * n := by dsimp only [x]; field_simp [ne_of_gt hn_pos]
    linarith [show (1 - dStarK4) * n = (y - dStarK4) * n + x * n by nlinarith [hxy]]
  have hbX_ge : x * (x - dStarK4) / 2 ≤ bX := by
    dsimp only [bX, E₁]
    rw [le_div_iff₀ (by positivity)]
    calc x * (x - dStarK4) / 2 * (2 * n ^ 2) = (Fintype.card V₁ : ℝ) * ((x - dStarK4) * n) := by
          dsimp only [x]; field_simp [ne_of_gt hn_pos]
      _ = ∑ _ : V₁, (x - dStarK4) * n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ a : V₁, (H₁.degree a : ℝ) := Finset.sum_le_sum fun a _ => hdeg1 a
  have hbY_ge : y * (y - dStarK4) / 2 ≤ bY := by
    dsimp only [bY, E₂]
    rw [le_div_iff₀ (by positivity)]
    calc y * (y - dStarK4) / 2 * (2 * n ^ 2) = (Fintype.card V₂ : ℝ) * ((y - dStarK4) * n) := by
          dsimp only [y]; field_simp [ne_of_gt hn_pos]
      _ = ∑ _ : V₂, (y - dStarK4) * n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ b : V₂, (H₂.degree b : ℝ) := Finset.sum_le_sum fun b _ => hdeg2 b
  have hcut1 : 0 ≤ 3 * bX + bY - x * y := by
    have hid := exact_k4_cut_identity x bX bY (x * y)
    have hy_eq : 1 - x = y := by linarith
    rw [hy_eq] at hid
    nlinarith [sq_nonneg (x - (2 + dStarK4) / 6)]
  have hcut2 : 0 ≤ 3 * bY + bX - x * y := by
    have hid := exact_k4_cut_identity y bY bX (y * x)
    have hx_eq : 1 - y = x := by linarith
    rw [hx_eq] at hid
    nlinarith [sq_nonneg (y - (2 + dStarK4) / 6)]
  -- 2+2 clique condition: for every edge (a1, a2) in H₁ and (b1, b2) in H₂, w(a1,a2) + w(b1,b2) ≥ 4!
  have h22 : ∀ (a1 a2 : V₁) (b1 b2 : V₂), H₁.Adj a1 a2 → H₂.Adj b1 b2 →
      4 ≤ w (Sum.inl a1) (Sum.inl a2) + w (Sum.inr b1) (Sum.inr b2) := by
    intro a1 a2 b1 b2 ha hb
    have hna : a1 ≠ a2 := H₁.ne_of_adj ha
    have hnb : b1 ≠ b2 := H₂.ne_of_adj hb
    let Q : Finset (V₁ ⊕ V₂) := {Sum.inl a1, Sum.inl a2, Sum.inr b1, Sum.inr b2}
    have hQcard : Q.card = 4 := by
      dsimp only [Q]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hnb]
      · simp
      · simp [hna]
    have hQcl : (twoGraphJoin H₁ H₂).IsNClique 4 Q := by
      refine ⟨?_, hQcard⟩
      intro u hu v hv huv
      simp only [Q, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl huv
      all_goals try exact trivial
      · exact ha
      · exact ha.symm
      · exact hb
      · exact hb.symm
    have hsum := hw_k4 Q hQcl
    -- Expand sum over the 4 elements of Q: 2*w(a1,a2) + 2*w(b1,b2) - 8 ≥ 0
    have hexp : ∑ u ∈ Q, ∑ v ∈ Q, (if u ≠ v then w u v else 0) =
        2 * (w (Sum.inl a1) (Sum.inl a2) + w (Sum.inr b1) (Sum.inr b2) - 4) := by
      dsimp only [Q]
      have hn1 : Sum.inl a1 ∉ ({Sum.inl a2, Sum.inr b1, Sum.inr b2} : Finset (V₁ ⊕ V₂)) := by simp [hna]
      have hn2 : Sum.inl a2 ∉ ({Sum.inr b1, Sum.inr b2} : Finset (V₁ ⊕ V₂)) := by simp
      have hn3 : Sum.inr b1 ∉ ({Sum.inr b2} : Finset (V₁ ⊕ V₂)) := by simp [hnb]
      simp only [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3, Finset.sum_singleton]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq,
        hna, hna.symm, hnb, hnb.symm, not_false_eq_true, reduceCtorEq, hw_cross, hw_cross',
        hw_symm (Sum.inl a2) (Sum.inl a1), hw_symm (Sum.inr b2) (Sum.inr b1)]
      ring
    rw [hexp] at hsum; linarith
  -- 3+1 clique condition: every triangle in H₂ has sum of its 3 edge weights ≥ 3 (and similarly for H₁)!
  have h31_2 : ∀ T : Finset V₂, H₂.IsNClique 3 T →
      6 ≤ ∑ a ∈ T, ∑ b ∈ T, if a ≠ b then w (Sum.inr a) (Sum.inr b) else 0 := by
    intro T hT
    rcases Fintype.card_pos_iff.mp h1 with ⟨a0⟩
    let Q : Finset (V₁ ⊕ V₂) := insert (Sum.inl a0) (T.image Sum.inr)
    have ha0_not : Sum.inl a0 ∉ T.image Sum.inr := by simp
    have hQcl : (twoGraphJoin H₁ H₂).IsNClique 4 Q := by
      refine ⟨?_, by rw [Finset.card_insert_of_notMem ha0_not, Finset.card_image_of_injective _ Sum.inr_injective, hT.2]⟩
      intro u hu v hv huv
      simp only [Q, Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hu hv
      rcases hu with rfl | ⟨x, hx, rfl⟩ <;> rcases hv with rfl | ⟨y, hy, rfl⟩
      · exact absurd rfl huv
      · exact trivial
      · exact trivial
      · exact hT.1 hx hy (fun h => huv (congr_arg Sum.inr h))
    have hsum := hw_k4 Q hQcl
    dsimp only [Q] at hsum
    rw [Finset.sum_insert ha0_not] at hsum
    have hrow0 : ∑ v ∈ insert (Sum.inl a0) (T.image Sum.inr),
        (if Sum.inl a0 ≠ v then w (Sum.inl a0) v else 0) = -3 := by
      rw [Finset.sum_insert ha0_not, Finset.sum_image (fun _ _ _ _ h => Sum.inr_injective h)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, reduceCtorEq, not_false_eq_true, hw_cross,
        Finset.sum_const, hT.2, nsmul_eq_mul]; norm_num
    have hrest : ∑ u ∈ T.image Sum.inr, ∑ v ∈ insert (Sum.inl a0) (T.image Sum.inr),
        (if u ≠ v then w u v else 0) =
        -3 + ∑ a ∈ T, ∑ b ∈ T, if a ≠ b then w (Sum.inr a) (Sum.inr b) else 0 := by
      rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr_injective h)]
      have hterm : ∀ a ∈ T, ∑ v ∈ insert (Sum.inl a0) (T.image Sum.inr),
          (if Sum.inr a ≠ v then w (Sum.inr a) v else 0) =
          -1 + ∑ b ∈ T, if a ≠ b then w (Sum.inr a) (Sum.inr b) else 0 := fun a _ => by
        rw [Finset.sum_insert ha0_not, Finset.sum_image (fun _ _ _ _ h => Sum.inr_injective h)]
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, hw_cross', Sum.inr.injEq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, hT.2, nsmul_eq_mul]
      norm_num
    rw [hrow0, hrest] at hsum; linarith
  have h31_1 : ∀ T : Finset V₁, H₁.IsNClique 3 T →
      6 ≤ ∑ a ∈ T, ∑ b ∈ T, if a ≠ b then w (Sum.inl a) (Sum.inl b) else 0 := by
    intro T hT
    rcases Fintype.card_pos_iff.mp h2 with ⟨b0⟩
    let Q : Finset (V₁ ⊕ V₂) := insert (Sum.inr b0) (T.image Sum.inl)
    have hb0_not : Sum.inr b0 ∉ T.image Sum.inl := by simp
    have hQcl : (twoGraphJoin H₁ H₂).IsNClique 4 Q := by
      refine ⟨?_, by rw [Finset.card_insert_of_notMem hb0_not, Finset.card_image_of_injective _ Sum.inl_injective, hT.2]⟩
      intro u hu v hv huv
      simp only [Q, Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hu hv
      rcases hu with rfl | ⟨x, hx, rfl⟩ <;> rcases hv with rfl | ⟨y, hy, rfl⟩
      · exact absurd rfl huv
      · exact trivial
      · exact trivial
      · exact hT.1 hx hy (fun h => huv (congr_arg Sum.inl h))
    have hsum := hw_k4 Q hQcl
    dsimp only [Q] at hsum
    rw [Finset.sum_insert hb0_not] at hsum
    have hrow0 : ∑ v ∈ insert (Sum.inr b0) (T.image Sum.inl),
        (if Sum.inr b0 ≠ v then w (Sum.inr b0) v else 0) = -3 := by
      rw [Finset.sum_insert hb0_not, Finset.sum_image (fun _ _ _ _ h => Sum.inl_injective h)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, reduceCtorEq, not_false_eq_true, hw_cross',
        Finset.sum_const, hT.2, nsmul_eq_mul]; norm_num
    have hrest : ∑ u ∈ T.image Sum.inl, ∑ v ∈ insert (Sum.inr b0) (T.image Sum.inl),
        (if u ≠ v then w u v else 0) =
        -3 + ∑ a ∈ T, ∑ b ∈ T, if a ≠ b then w (Sum.inl a) (Sum.inl b) else 0 := by
      rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl_injective h)]
      have hterm : ∀ a ∈ T, ∑ v ∈ insert (Sum.inr b0) (T.image Sum.inl),
          (if Sum.inl a ≠ v then w (Sum.inl a) v else 0) =
          -1 + ∑ b ∈ T, if a ≠ b then w (Sum.inl a) (Sum.inl b) else 0 := fun a _ => by
        rw [Finset.sum_insert hb0_not, Finset.sum_image (fun _ _ _ _ h => Sum.inl_injective h)]
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, hw_cross, Sum.inl.injEq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, hT.2, nsmul_eq_mul]
      norm_num
    rw [hrow0, hrest] at hsum; linarith
  -- Now finish Theorem 1 by cases on whether H₁ and H₂ have edges!
  let edges1 := (Finset.univ : Finset (V₁ × V₁)).filter (fun p => H₁.Adj p.1 p.2)
  let edges2 := (Finset.univ : Finset (V₂ × V₂)).filter (fun p => H₂.Adj p.1 p.2)
  by_cases he1 : edges1.Nonempty
  · by_cases he2 : edges2.Nonempty
    · -- Both sides have edges: let p0 = min w on H₁, q0 = min w on H₂; p0 + q0 ≥ 4!
      rcases Finset.exists_min_image edges1 (fun p => w (Sum.inl p.1) (Sum.inl p.2)) he1 with ⟨e1, he1m, hp0_min⟩
      rcases Finset.exists_min_image edges2 (fun p => w (Sum.inr p.1) (Sum.inr p.2)) he2 with ⟨e2, he2m, hq0_min⟩
      set p0 := w (Sum.inl e1.1) (Sum.inl e1.2)
      set q0 := w (Sum.inr e2.1) (Sum.inr e2.2)
      have hp0_le : ∀ a1 a2 : V₁, H₁.Adj a1 a2 → p0 ≤ w (Sum.inl a1) (Sum.inl a2) := fun a1 a2 hadj =>
        hp0_min (a1, a2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
      have hq0_le : ∀ b1 b2 : V₂, H₂.Adj b1 b2 → q0 ≤ w (Sum.inr b1) (Sum.inr b2) := fun b1 b2 hadj =>
        hq0_min (b1, b2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
      have hpq4 : 4 ≤ p0 + q0 :=
        h22 e1.1 e1.2 e2.1 e2.2 (Finset.mem_filter.mp he1m).2 (Finset.mem_filter.mp he2m).2
      have hW1_ge : p0 * (2 * n ^ 2 * bX) ≤ W₁ := by
        have hE1_eq : 2 * n ^ 2 * bX = ∑ a : V₁, (H₁.degree a : ℝ) := by
          dsimp only [bX, E₁]; field_simp [ne_of_gt hn_pos]
        rw [hE1_eq]
        have hsum_deg : p0 * ∑ a : V₁, (H₁.degree a : ℝ) =
            ∑ a : V₁, ∑ b : V₁, if H₁.Adj a b then p0 else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
          have hf : Finset.univ.filter (fun b : V₁ => H₁.Adj a b) = H₁.neighborFinset a := by
            ext b; simp [SimpleGraph.mem_neighborFinset]
          rw [hf, Finset.sum_const, nsmul_eq_mul]; ring
        rw [hsum_deg]
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        by_cases hadj : H₁.Adj a b
        · simp only [hadj, ↓reduceIte]; exact hp0_le a b hadj
        · simp [hadj]
      have hW2_ge : q0 * (2 * n ^ 2 * bY) ≤ W₂ := by
        have hE2_eq : 2 * n ^ 2 * bY = ∑ b : V₂, (H₂.degree b : ℝ) := by
          dsimp only [bY, E₂]; field_simp [ne_of_gt hn_pos]
        rw [hE2_eq]
        have hsum_deg : q0 * ∑ a : V₂, (H₂.degree a : ℝ) =
            ∑ a : V₂, ∑ b : V₂, if H₂.Adj a b then q0 else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
          have hf : Finset.univ.filter (fun b : V₂ => H₂.Adj a b) = H₂.neighborFinset a := by
            ext b; simp [SimpleGraph.mem_neighborFinset]
          rw [hf, Finset.sum_const, nsmul_eq_mul]; ring
        rw [hsum_deg]
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        by_cases hadj : H₂.Adj a b
        · simp only [hadj, ↓reduceIte]; exact hq0_le a b hadj
        · simp [hadj]
      have hbX_nn : 0 ≤ bX := div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
      have hbY_nn : 0 ≤ bY := div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
      by_cases hp1 : 1 ≤ p0
      · by_cases hq1 : 1 ≤ q0
        · -- Both p0 ≥ 1 and q0 ≥ 1: convex combination of (3, 1) and (1, 3)!
          let α : ℝ := min 1 ((p0 - 1) / 2)
          have hα0 : 0 ≤ α := le_min zero_le_one (by linarith)
          have hα1 : α ≤ 1 := min_le_left _ _
          have hp_ge : 1 + 2 * α ≤ p0 := by
            have : α ≤ (p0 - 1) / 2 := min_le_right _ _
            linarith
          have hq_ge : 3 - 2 * α ≤ q0 := by
            by_cases hle : (p0 - 1) / 2 ≤ 1
            · have : α = (p0 - 1) / 2 := min_eq_right hle; linarith
            · have : α = 1 := min_eq_left (le_of_not_ge hle); linarith
          have hcomb : 0 ≤ (1 + 2 * α) * bX + (3 - 2 * α) * bY - x * y := by
            have hid : (1 + 2 * α) * bX + (3 - 2 * α) * bY - x * y =
                α * (3 * bX + bY - x * y) + (1 - α) * (3 * bY + bX - x * y) := by ring
            rw [hid]; nlinarith
          have h2n2 : 0 < 2 * n ^ 2 := by positivity
          have h1' : 0 ≤ (2 * n ^ 2) * ((1 + 2 * α) * bX + (3 - 2 * α) * bY - x * y) :=
            mul_nonneg (le_of_lt h2n2) hcomb
          have h2' : (1 + 2 * α) * (2 * n ^ 2 * bX) ≤ p0 * (2 * n ^ 2 * bX) :=
            mul_le_mul_of_nonneg_right hp_ge (mul_nonneg (le_of_lt h2n2) hbX_nn)
          have h3' : (3 - 2 * α) * (2 * n ^ 2 * bY) ≤ q0 * (2 * n ^ 2 * bY) :=
            mul_le_mul_of_nonneg_right hq_ge (mul_nonneg (le_of_lt h2n2) hbY_nn)
          linarith [hW1_ge, hW2_ge, h1', h2', h3']
        · -- q0 < 1, p0 ≥ 3 + t where t = 1 - q0 > 0: apply side_pack_bound to H₂!
          push Not at hq1
          let t : ℝ := 1 - q0
          have ht0 : 0 < t := by dsimp only [t]; linarith
          have hres := side_pack_bound hDP H₂ h2 hn_pos (fun a b => w (Sum.inr a) (Sum.inr b)) h31_2 y rfl hdeg2 t ht0
            (fun u v huv => by dsimp only [t]; linarith [hq0_le u v huv]) bX bY hbX_nn rfl
            (by rw [show 1 - y = x by linarith]; exact hbX_ge)
            (by rw [show 1 - y = x by linarith]; exact hcut1)
          rw [show 1 - y = x by linarith] at hres
          have hp_ge : 3 + t ≤ p0 := by dsimp only [t]; linarith
          have h2n2 : 0 < 2 * n ^ 2 := by positivity
          have hp_mul : (3 + t) * (2 * n ^ 2 * bX) ≤ p0 * (2 * n ^ 2 * bX) :=
            mul_le_mul_of_nonneg_right hp_ge (mul_nonneg (le_of_lt h2n2) hbX_nn)
          linarith [hW1_ge, hres, hp_mul]
      · -- p0 < 1, q0 ≥ 3 + t where t = 1 - p0 > 0: apply side_pack_bound to H₁!
        push Not at hp1
        let t : ℝ := 1 - p0
        have ht0 : 0 < t := by dsimp only [t]; linarith
        have hres := side_pack_bound hDP H₁ h1 hn_pos (fun a b => w (Sum.inl a) (Sum.inl b)) h31_1 x rfl hdeg1 t ht0
          (fun u v huv => by dsimp only [t]; linarith [hp0_le u v huv]) bY bX hbY_nn rfl
          (by rw [show 1 - x = y by linarith]; exact hbY_ge)
          (by rw [show 1 - x = y by linarith]; linarith [hcut2])
        rw [show 1 - x = y by linarith] at hres
        have hq_ge : 3 + t ≤ q0 := by dsimp only [t]; linarith
        have h2n2 : 0 < 2 * n ^ 2 := by positivity
        have hq_mul : (3 + t) * (2 * n ^ 2 * bY) ≤ q0 * (2 * n ^ 2 * bY) :=
          mul_le_mul_of_nonneg_right hq_ge (mul_nonneg (le_of_lt h2n2) hbY_nn)
        linarith [hW2_ge, hres, hq_mul]
    · -- H₂ is independent (no edges): y ≤ dStarK4, x ≥ 1 - dStarK4 ≥ 4*dStarK4, so H₁ has K_3-decomp!
      have hno2 : ∀ a b : V₂, ¬ H₂.Adj a b := fun a b hadj =>
        he2 ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
      have hW2_0 : W₂ = 0 := Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by simp [hno2 a b]
      have hbY_0 : bY = 0 := by
        dsimp only [bY, E₂]
        have h0 : ∑ b : V₂, (H₂.degree b : ℝ) = 0 := Finset.sum_eq_zero fun b _ => by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have : H₂.neighborFinset b = ∅ := by ext c; simp [SimpleGraph.mem_neighborFinset, hno2 b c]
          simp [this]
        rw [h0, zero_div]
      have hy_le : y ≤ dStarK4 := by
        rcases Fintype.card_pos_iff.mp h2 with ⟨b0⟩
        have hd := hdeg2 b0
        have h0 : H₂.degree b0 = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have : H₂.neighborFinset b0 = ∅ := by ext c; simp [SimpleGraph.mem_neighborFinset, hno2 b0 c]
          simp [this]
        rw [h0] at hd; push_cast at hd; nlinarith [hn_pos]
      have hx_ge : 4 * dStarK4 ≤ x := by have := dStarK4_lt_613_3125; linarith
      have hmin1 : ∀ a : V₁, (1 - (1 / 4 : ℝ)) * (Fintype.card V₁ : ℝ) ≤ (H₁.degree a : ℝ) := fun a => by
        have h := hdeg1 a
        have hm1_eq : (Fintype.card V₁ : ℝ) = x * n := by dsimp only [x]; exact (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
        rw [hm1_eq]; nlinarith
      rcases hasFractionalCliqueDecomp_of_unweightedThreshold H₁ hDP hmin1 with ⟨wp, hwp0, hwp_supp, hwp_cov⟩
      -- W₁ = ∑_T wp T * (∑_{u ≠ v ∈ T} w u v) ≥ 6 * ∑_T wp T = 2 * n^2 * bX ≥ 2 * n^2 * x * y!
      have hW1_ge : 2 * n ^ 2 * bX ≤ W₁ := by
        have hE1_eq : 2 * n ^ 2 * bX = ∑ a : V₁, (H₁.degree a : ℝ) := by
          dsimp only [bX, E₁]; field_simp [ne_of_gt hn_pos]
        rw [hE1_eq]
        have hcov' : ∀ a b : V₁, (if H₁.Adj a b then w (Sum.inl a) (Sum.inl b) else 0) =
            ∑ T : Finset V₁, if a ∈ T ∧ b ∈ T ∧ a ≠ b then wp T * w (Sum.inl a) (Sum.inl b) else 0 := fun a b => by
          by_cases hab : H₁.Adj a b
          · have hne : a ≠ b := H₁.ne_of_adj hab
            simp only [hab, ↓reduceIte]
            have h1 := hwp_cov a b hab
            conv_lhs => rw [← one_mul (w (Sum.inl a) (Sum.inl b)), ← h1, Finset.sum_mul, Finset.sum_filter]
            exact Finset.sum_congr rfl fun T _ => by simp [hne]
          · simp only [hab, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun T _ => ?_
            split_ifs with h
            · by_cases hT0 : wp T = 0; · simp [hT0]
              · exact absurd ((hwp_supp T hT0).1 h.1 h.2.1 h.2.2) hab
            · rfl
        have hW1_eq : W₁ = ∑ T : Finset V₁, wp T * ∑ a ∈ T, ∑ b ∈ T, if a ≠ b then w (Sum.inl a) (Sum.inl b) else 0 := by
          dsimp only [W₁]; simp_rw [hcov']
          calc ∑ a : V₁, ∑ b : V₁, ∑ T : Finset V₁, (if a ∈ T ∧ b ∈ T ∧ a ≠ b then wp T * w (Sum.inl a) (Sum.inl b) else 0)
              = ∑ a : V₁, ∑ T : Finset V₁, ∑ b : V₁, (if a ∈ T ∧ b ∈ T ∧ a ≠ b then wp T * w (Sum.inl a) (Sum.inl b) else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ T : Finset V₁, ∑ a : V₁, ∑ b : V₁, (if a ∈ T ∧ b ∈ T ∧ a ≠ b then wp T * w (Sum.inl a) (Sum.inl b) else 0) :=
                Finset.sum_comm
            _ = ∑ T : Finset V₁, wp T * ∑ a ∈ T, ∑ b ∈ T, if a ≠ b then w (Sum.inl a) (Sum.inl b) else 0 := by
                refine Finset.sum_congr rfl fun T _ => ?_
                rw [Finset.mul_sum]
                trans (∑ a ∈ T, ∑ b ∈ T, if a ≠ b then wp T * w (Sum.inl a) (Sum.inl b) else 0)
                · have hf : Finset.univ.filter (fun a => a ∈ T) = T := by ext a; simp
                  trans (∑ a : V₁, if a ∈ T then ∑ b ∈ T, if a ≠ b then wp T * w (Sum.inl a) (Sum.inl b) else 0 else 0)
                  · refine Finset.sum_congr rfl fun a _ => ?_
                    by_cases ha : a ∈ T
                    · simp only [ha, true_and, ↓reduceIte]
                      trans (∑ b : V₁, if b ∈ T then (if a ≠ b then wp T * w (Sum.inl a) (Sum.inl b) else 0) else 0)
                      · refine Finset.sum_congr rfl fun b _ => by by_cases hb : b ∈ T <;> simp [hb]
                      · rw [← Finset.sum_filter, hf]
                    · simp [ha]
                  · rw [← Finset.sum_filter, hf]
                · refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
        have hE1_eq' : ∑ a : V₁, (H₁.degree a : ℝ) = ∑ T : Finset V₁, wp T * 6 := by
          have h1 : ∀ a : V₁, (H₁.degree a : ℝ) = ∑ b : V₁, if H₁.Adj a b then (1 : ℝ) else 0 := fun a => by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext b; simp [SimpleGraph.mem_neighborFinset]
          simp_rw [h1]
          have hcov1 : ∀ a b : V₁, (if H₁.Adj a b then (1 : ℝ) else 0) =
              ∑ T : Finset V₁, if a ∈ T ∧ b ∈ T ∧ a ≠ b then wp T else 0 := fun a b => by
            by_cases hab : H₁.Adj a b
            · have hne : a ≠ b := H₁.ne_of_adj hab
              simp only [hab, ↓reduceIte]; rw [← hwp_cov a b hab, Finset.sum_filter]
              exact Finset.sum_congr rfl fun T _ => by simp [hne]
            · simp only [hab, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun T _ => ?_
              split_ifs with h
              · by_cases hT0 : wp T = 0; · exact hT0
                · exact absurd ((hwp_supp T hT0).1 h.1 h.2.1 h.2.2) hab
              · rfl
          simp_rw [hcov1]
          calc ∑ a : V₁, ∑ b : V₁, ∑ T : Finset V₁, (if a ∈ T ∧ b ∈ T ∧ a ≠ b then wp T else 0)
              = ∑ a : V₁, ∑ T : Finset V₁, ∑ b : V₁, (if a ∈ T ∧ b ∈ T ∧ a ≠ b then wp T else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ T : Finset V₁, ∑ a : V₁, ∑ b : V₁, (if a ∈ T ∧ b ∈ T ∧ a ≠ b then wp T else 0) := Finset.sum_comm
            _ = ∑ T : Finset V₁, wp T * 6 := by
                refine Finset.sum_congr rfl fun T _ => ?_
                by_cases hT0 : wp T = 0; · simp [hT0]
                · have hcl := hwp_supp T hT0
                  have hin : ∀ a : V₁, (∑ b : V₁, if a ∈ T ∧ b ∈ T ∧ a ≠ b then wp T else 0) =
                      if a ∈ T then 2 * wp T else 0 := fun a => by
                    by_cases ha : a ∈ T
                    · simp only [ha, true_and, ↓reduceIte]
                      have hf : Finset.univ.filter (fun b => b ∈ T ∧ a ≠ b) = T.erase a := by
                        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                        exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
                      rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul,
                          Finset.card_erase_of_mem ha, hcl.2]; norm_num
                    · simp [ha]
                  simp_rw [hin, ← Finset.sum_filter]
                  have hf : Finset.univ.filter (fun a => a ∈ T) = T := by ext a; simp
                  rw [hf, Finset.sum_const, nsmul_eq_mul, hcl.2]; ring
        rw [hW1_eq, hE1_eq']
        refine Finset.sum_le_sum fun T _ => ?_
        by_cases hT0 : wp T = 0; · simp [hT0]
        · exact mul_le_mul_of_nonneg_left (h31_1 T (hwp_supp T hT0)) (hwp0 T)
      rw [hW2_0, add_zero]
      rw [hbY_0] at hcut2
      nlinarith [hW1_ge, hcut2, sq_pos_of_pos hn_pos]
  · -- H₁ is independent: exact symmetric case!
    have hno1 : ∀ a b : V₁, ¬ H₁.Adj a b := fun a b hadj =>
      he1 ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
    have hW1_0 : W₁ = 0 := Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by simp [hno1 a b]
    have hbX_0 : bX = 0 := by
      dsimp only [bX, E₁]
      have h0 : ∑ a : V₁, (H₁.degree a : ℝ) = 0 := Finset.sum_eq_zero fun a _ => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have : H₁.neighborFinset a = ∅ := by ext c; simp [SimpleGraph.mem_neighborFinset, hno1 a c]
        simp [this]
      rw [h0, zero_div]
    have hx_le : x ≤ dStarK4 := by
      rcases Fintype.card_pos_iff.mp h1 with ⟨a0⟩
      have hd := hdeg1 a0
      have h0 : H₁.degree a0 = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have : H₁.neighborFinset a0 = ∅ := by ext c; simp [SimpleGraph.mem_neighborFinset, hno1 a0 c]
        simp [this]
      rw [h0] at hd; push_cast at hd; nlinarith [hn_pos]
    have hy_ge : 4 * dStarK4 ≤ y := by have := dStarK4_lt_613_3125; linarith
    have hmin2 : ∀ b : V₂, (1 - (1 / 4 : ℝ)) * (Fintype.card V₂ : ℝ) ≤ (H₂.degree b : ℝ) := fun b => by
      have h := hdeg2 b
      have hm2_eq : (Fintype.card V₂ : ℝ) = y * n := by dsimp only [y]; exact (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
      rw [hm2_eq]; nlinarith
    rcases hasFractionalCliqueDecomp_of_unweightedThreshold H₂ hDP hmin2 with ⟨wp, hwp0, hwp_supp, hwp_cov⟩
    have hW2_ge : 2 * n ^ 2 * bY ≤ W₂ := by
      have hE2_eq : 2 * n ^ 2 * bY = ∑ b : V₂, (H₂.degree b : ℝ) := by
        dsimp only [bY, E₂]; field_simp [ne_of_gt hn_pos]
      rw [hE2_eq]
      have hcov' : ∀ a b : V₂, (if H₂.Adj a b then w (Sum.inr a) (Sum.inr b) else 0) =
          ∑ T : Finset V₂, if a ∈ T ∧ b ∈ T ∧ a ≠ b then wp T * w (Sum.inr a) (Sum.inr b) else 0 := fun a b => by
        by_cases hab : H₂.Adj a b
        · have hne : a ≠ b := H₂.ne_of_adj hab
          simp only [hab, ↓reduceIte]
          have h1 := hwp_cov a b hab
          conv_lhs => rw [← one_mul (w (Sum.inr a) (Sum.inr b)), ← h1, Finset.sum_mul, Finset.sum_filter]
          exact Finset.sum_congr rfl fun T _ => by simp [hne]
        · simp only [hab, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun T _ => ?_
          split_ifs with h
          · by_cases hT0 : wp T = 0; · simp [hT0]
            · exact absurd ((hwp_supp T hT0).1 h.1 h.2.1 h.2.2) hab
          · rfl
      have hW2_eq : W₂ = ∑ T : Finset V₂, wp T * ∑ a ∈ T, ∑ b ∈ T, if a ≠ b then w (Sum.inr a) (Sum.inr b) else 0 := by
        dsimp only [W₂]; simp_rw [hcov']
        calc ∑ a : V₂, ∑ b : V₂, ∑ T : Finset V₂, (if a ∈ T ∧ b ∈ T ∧ a ≠ b then wp T * w (Sum.inr a) (Sum.inr b) else 0)
            = ∑ a : V₂, ∑ T : Finset V₂, ∑ b : V₂, (if a ∈ T ∧ b ∈ T ∧ a ≠ b then wp T * w (Sum.inr a) (Sum.inr b) else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ T : Finset V₂, ∑ a : V₂, ∑ b : V₂, (if a ∈ T ∧ b ∈ T ∧ a ≠ b then wp T * w (Sum.inr a) (Sum.inr b) else 0) :=
              Finset.sum_comm
          _ = ∑ T : Finset V₂, wp T * ∑ a ∈ T, ∑ b ∈ T, if a ≠ b then w (Sum.inr a) (Sum.inr b) else 0 := by
              refine Finset.sum_congr rfl fun T _ => ?_
              rw [Finset.mul_sum]
              trans (∑ a ∈ T, ∑ b ∈ T, if a ≠ b then wp T * w (Sum.inr a) (Sum.inr b) else 0)
              · have hf : Finset.univ.filter (fun a => a ∈ T) = T := by ext a; simp
                trans (∑ a : V₂, if a ∈ T then ∑ b ∈ T, if a ≠ b then wp T * w (Sum.inr a) (Sum.inr b) else 0 else 0)
                · refine Finset.sum_congr rfl fun a _ => ?_
                  by_cases ha : a ∈ T
                  · simp only [ha, true_and, ↓reduceIte]
                    trans (∑ b : V₂, if b ∈ T then (if a ≠ b then wp T * w (Sum.inr a) (Sum.inr b) else 0) else 0)
                    · refine Finset.sum_congr rfl fun b _ => by by_cases hb : b ∈ T <;> simp [hb]
                    · rw [← Finset.sum_filter, hf]
                  · simp [ha]
                · rw [← Finset.sum_filter, hf]
              · refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      have hE2_eq' : ∑ a : V₂, (H₂.degree a : ℝ) = ∑ T : Finset V₂, wp T * 6 := by
        have h1 : ∀ a : V₂, (H₂.degree a : ℝ) = ∑ b : V₂, if H₂.Adj a b then (1 : ℝ) else 0 := fun a => by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext b; simp [SimpleGraph.mem_neighborFinset]
        simp_rw [h1]
        have hcov1 : ∀ a b : V₂, (if H₂.Adj a b then (1 : ℝ) else 0) =
            ∑ T : Finset V₂, if a ∈ T ∧ b ∈ T ∧ a ≠ b then wp T else 0 := fun a b => by
          by_cases hab : H₂.Adj a b
          · have hne : a ≠ b := H₂.ne_of_adj hab
            simp only [hab, ↓reduceIte]; rw [← hwp_cov a b hab, Finset.sum_filter]
            exact Finset.sum_congr rfl fun T _ => by simp [hne]
          · simp only [hab, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun T _ => ?_
            split_ifs with h
            · by_cases hT0 : wp T = 0; · exact hT0
              · exact absurd ((hwp_supp T hT0).1 h.1 h.2.1 h.2.2) hab
            · rfl
        simp_rw [hcov1]
        calc ∑ a : V₂, ∑ b : V₂, ∑ T : Finset V₂, (if a ∈ T ∧ b ∈ T ∧ a ≠ b then wp T else 0)
            = ∑ a : V₂, ∑ T : Finset V₂, ∑ b : V₂, (if a ∈ T ∧ b ∈ T ∧ a ≠ b then wp T else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ T : Finset V₂, ∑ a : V₂, ∑ b : V₂, (if a ∈ T ∧ b ∈ T ∧ a ≠ b then wp T else 0) := Finset.sum_comm
          _ = ∑ T : Finset V₂, wp T * 6 := by
              refine Finset.sum_congr rfl fun T _ => ?_
              by_cases hT0 : wp T = 0; · simp [hT0]
              · have hcl := hwp_supp T hT0
                have hin : ∀ a : V₂, (∑ b : V₂, if a ∈ T ∧ b ∈ T ∧ a ≠ b then wp T else 0) =
                    if a ∈ T then 2 * wp T else 0 := fun a => by
                  by_cases ha : a ∈ T
                  · simp only [ha, true_and, ↓reduceIte]
                    have hf : Finset.univ.filter (fun b => b ∈ T ∧ a ≠ b) = T.erase a := by
                      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                      exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
                    rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul,
                        Finset.card_erase_of_mem ha, hcl.2]; norm_num
                  · simp [ha]
                simp_rw [hin, ← Finset.sum_filter]
                have hf : Finset.univ.filter (fun a => a ∈ T) = T := by ext a; simp
                rw [hf, Finset.sum_const, nsmul_eq_mul, hcl.2]; ring
      rw [hW2_eq, hE2_eq']
      refine Finset.sum_le_sum fun T _ => ?_
      by_cases hT0 : wp T = 0; · simp [hT0]
      · exact mul_le_mul_of_nonneg_left (h31_2 T (hwp_supp T hT0)) (hwp0 T)
    rw [hW1_0, zero_add]
    rw [hbX_0] at hcut1
    nlinarith [hW2_ge, hcut1, sq_pos_of_pos hn_pos]

end Theorem1CutExclusion

/-! ### 3. Theorem 3: Exact Irregular Three-Part $K_4$ Threshold (Homogenized Degree-4 Simplex Certificate) -/

section Theorem3IrregularThreePart

/-- Mantel's edge bound for ANY (possibly irregular!) finite triangle-free graph `H`:
`2 * ∑ v, H.degree v ≤ |V|^2`. -/
lemma triangleFree_sum_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (htf : H.CliqueFree 3) :
    2 * (∑ v : V, (H.degree v : ℝ)) ≤ (Fintype.card V : ℝ) ^ 2 := by
  -- For every edge u ~ v, deg(u) + deg(v) ≤ |V| because N(u) ∩ N(v) = ∅!
  have hedge : ∀ u v : V, H.Adj u v → (H.degree u : ℝ) + (H.degree v : ℝ) ≤ (Fintype.card V : ℝ) := by
    intro u v huv
    have hdisj : Disjoint (H.neighborFinset u) (H.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro w hwu hwv
      have h1 : H.Adj u w := (SimpleGraph.mem_neighborFinset H u w).mp hwu
      have h2 : H.Adj v w := (SimpleGraph.mem_neighborFinset H v w).mp hwv
      have hne_uv : u ≠ v := H.ne_of_adj huv
      have hne_uw : u ≠ w := H.ne_of_adj h1
      have hne_vw : v ≠ w := H.ne_of_adj h2
      refine htf {u, v, w} ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        all_goals try exact absurd rfl hab
        · exact huv
        · exact h1
        · exact huv.symm
        · exact h2
        · exact h1.symm
        · exact h2.symm
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne_vw]
        · simp [hne_uv, hne_uw]
    have hle : (H.neighborFinset u).card + (H.neighborFinset v).card ≤ Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle
    exact_mod_cast hle
  -- Sum over all ordered adjacent pairs: 2 * ∑ deg(u)^2 ≤ (∑ deg(u)) * |V|
  have hsum2 : 2 * ∑ u : V, (H.degree u : ℝ) ^ 2 ≤ (∑ u : V, (H.degree u : ℝ)) * (Fintype.card V : ℝ) := by
    have hlhs : 2 * ∑ u : V, (H.degree u : ℝ) ^ 2 =
        ∑ u : V, ∑ v : V, if H.Adj u v then (H.degree u : ℝ) + (H.degree v : ℝ) else 0 := by
      have hsplit : ∑ u : V, ∑ v : V, (if H.Adj u v then (H.degree u : ℝ) + (H.degree v : ℝ) else 0) =
          (∑ u : V, ∑ v : V, if H.Adj u v then (H.degree u : ℝ) else 0) +
          (∑ u : V, ∑ v : V, if H.Adj u v then (H.degree v : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      have hA : ∑ u : V, ∑ v : V, (if H.Adj u v then (H.degree u : ℝ) else 0) = ∑ u : V, (H.degree u : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter]
        have hf : Finset.univ.filter (fun v : V => H.Adj u v) = H.neighborFinset u := by
          ext v; simp [SimpleGraph.mem_neighborFinset]
        rw [hf, Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, sq]
      have hB : ∑ u : V, ∑ v : V, (if H.Adj u v then (H.degree v : ℝ) else 0) = ∑ v : V, (H.degree v : ℝ) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hsym : ∀ u : V, (if H.Adj u v then (H.degree v : ℝ) else 0) = if H.Adj v u then (H.degree v : ℝ) else 0 :=
          fun u => by
            by_cases h : H.Adj u v
            · have h' : H.Adj v u := (H.adj_comm u v).mp h; simp [h, h']
            · have h' : ¬ H.Adj v u := fun x => h ((H.adj_comm v u).mp x); simp [h, h']
        simp_rw [hsym, ← Finset.sum_filter]
        have hf : Finset.univ.filter (fun u : V => H.Adj v u) = H.neighborFinset v := by
          ext u; simp [SimpleGraph.mem_neighborFinset]
        rw [hf, Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, sq]
      rw [hsplit, hA, hB]; ring
    have hrhs : (∑ u : V, (H.degree u : ℝ)) * (Fintype.card V : ℝ) =
        ∑ u : V, ∑ v : V, if H.Adj u v then (Fintype.card V : ℝ) else 0 := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun v : V => H.Adj u v) = H.neighborFinset u := by
        ext v; simp [SimpleGraph.mem_neighborFinset]
      rw [hf, Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    rw [hlhs, hrhs]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    by_cases huv : H.Adj u v
    · simp only [huv, ↓reduceIte]; exact hedge u v huv
    · simp [huv]
  -- Cauchy-Schwarz: (∑ deg(u))^2 ≤ |V| * ∑ deg(u)^2
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun _ => (1 : ℝ)) (fun u => (H.degree u : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hCS
  have hS_nn : 0 ≤ ∑ u : V, (H.degree u : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  by_cases hS0 : ∑ u : V, (H.degree u : ℝ) = 0
  · rw [hS0, mul_zero]; exact sq_nonneg _
  · have hS_pos : 0 < ∑ u : V, (H.degree u : ℝ) := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    nlinarith

/-- Degree-sum bound `deg(v) ≤ |V| - min_deg` for every vertex `v` in a triangle-free graph `H`
having positive minimum degree. -/
lemma triangleFree_degree_le_of_min {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (htf : H.CliqueFree 3)
    {c : ℝ} (hc_pos : 0 < c) (hmin : ∀ v : V, c ≤ (H.degree v : ℝ)) (v : V) :
    (H.degree v : ℝ) ≤ (Fintype.card V : ℝ) - c := by
  have hpos : 0 < H.degree v := by
    have : (0 : ℝ) < (H.degree v : ℝ) := lt_of_lt_of_le hc_pos (hmin v)
    exact_mod_cast this
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hpos
  rcases Finset.card_pos.mp hpos with ⟨w, hw⟩
  have hvw : H.Adj v w := (SimpleGraph.mem_neighborFinset H v w).mp hw
  have hdisj : Disjoint (H.neighborFinset v) (H.neighborFinset w) := by
    rw [Finset.disjoint_left]; intro z hzv hzw
    have h1 : H.Adj v z := (SimpleGraph.mem_neighborFinset H v z).mp hzv
    have h2 : H.Adj w z := (SimpleGraph.mem_neighborFinset H w z).mp hzw
    refine htf {v, w, z} ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      all_goals try exact absurd rfl hab
      · exact hvw
      · exact h1
      · exact hvw.symm
      · exact h2
      · exact h1.symm
      · exact h2.symm
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [H.ne_of_adj h2]
      · simp [H.ne_of_adj hvw, H.ne_of_adj h1]
  have hle : (H.neighborFinset v).card + (H.neighborFinset w).card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
  rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle
  have hleR : (H.degree v : ℝ) + (H.degree w : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hle
  linarith [hmin w]

/-! #### Exact Flat Integer Degree-4 Homogenized Simplex Polynomial Engine (Zero Matrix Inversion!) -/

/-- Homogeneous degree-1 polynomial in `(h1, h2, h3)` over `ℤ`: `c10*h1 + c01*h2 + c00*h3`. -/
structure Poly1 where
  c10 : Int
  c01 : Int
  c00 : Int

/-- Homogeneous degree-2 polynomial in `(h1, h2, h3)` over `ℤ`. -/
structure Poly2 where
  c20 : Int
  c11 : Int
  c02 : Int
  c10 : Int
  c01 : Int
  c00 : Int

/-- Homogeneous degree-3 polynomial in `(h1, h2, h3)` over `ℤ`. -/
structure Poly3 where
  c30 : Int
  c21 : Int
  c12 : Int
  c03 : Int
  c20 : Int
  c11 : Int
  c02 : Int
  c10 : Int
  c01 : Int
  c00 : Int

/-- Homogeneous degree-4 polynomial in `(h1, h2, h3)` over `ℤ` (15 Bernstein-sign coefficients). -/
structure Poly4 where
  c40 : Int
  c31 : Int
  c22 : Int
  c13 : Int
  c04 : Int
  c30 : Int
  c21 : Int
  c12 : Int
  c03 : Int
  c20 : Int
  c11 : Int
  c02 : Int
  c10 : Int
  c01 : Int
  c00 : Int

def evalP1 (p : Poly1) (h1 h2 h3 : ℝ) : ℝ :=
  (p.c10 : ℝ) * h1 + (p.c01 : ℝ) * h2 + (p.c00 : ℝ) * h3

def evalP2 (p : Poly2) (h1 h2 h3 : ℝ) : ℝ :=
  (p.c20 : ℝ) * h1 ^ 2 + (p.c11 : ℝ) * h1 * h2 + (p.c02 : ℝ) * h2 ^ 2 +
  (p.c10 : ℝ) * h1 * h3 + (p.c01 : ℝ) * h2 * h3 + (p.c00 : ℝ) * h3 ^ 2

def evalP3 (p : Poly3) (h1 h2 h3 : ℝ) : ℝ :=
  (p.c30 : ℝ) * h1 ^ 3 + (p.c21 : ℝ) * h1 ^ 2 * h2 + (p.c12 : ℝ) * h1 * h2 ^ 2 + (p.c03 : ℝ) * h2 ^ 3 +
  (p.c20 : ℝ) * h1 ^ 2 * h3 + (p.c11 : ℝ) * h1 * h2 * h3 + (p.c02 : ℝ) * h2 ^ 2 * h3 +
  (p.c10 : ℝ) * h1 * h3 ^ 2 + (p.c01 : ℝ) * h2 * h3 ^ 2 + (p.c00 : ℝ) * h3 ^ 3

def evalP4 (p : Poly4) (h1 h2 h3 : ℝ) : ℝ :=
  (p.c40 : ℝ) * h1 ^ 4 + (p.c31 : ℝ) * h1 ^ 3 * h2 + (p.c22 : ℝ) * h1 ^ 2 * h2 ^ 2 +
  (p.c13 : ℝ) * h1 * h2 ^ 3 + (p.c04 : ℝ) * h2 ^ 4 +
  (p.c30 : ℝ) * h1 ^ 3 * h3 + (p.c21 : ℝ) * h1 ^ 2 * h2 * h3 + (p.c12 : ℝ) * h1 * h2 ^ 2 * h3 +
  (p.c03 : ℝ) * h2 ^ 3 * h3 +
  (p.c20 : ℝ) * h1 ^ 2 * h3 ^ 2 + (p.c11 : ℝ) * h1 * h2 * h3 ^ 2 + (p.c02 : ℝ) * h2 ^ 2 * h3 ^ 2 +
  (p.c10 : ℝ) * h1 * h3 ^ 3 + (p.c01 : ℝ) * h2 * h3 ^ 3 + (p.c00 : ℝ) * h3 ^ 4

def p1Const (c : Int) : Poly1 := ⟨c, c, c⟩
def p1Add (p q : Poly1) : Poly1 := ⟨p.c10 + q.c10, p.c01 + q.c01, p.c00 + q.c00⟩
def p1Sub (p q : Poly1) : Poly1 := ⟨p.c10 - q.c10, p.c01 - q.c01, p.c00 - q.c00⟩
def p1Scale (s : Int) (p : Poly1) : Poly1 := ⟨s * p.c10, s * p.c01, s * p.c00⟩

def p2Add (p q : Poly2) : Poly2 :=
  ⟨p.c20 + q.c20, p.c11 + q.c11, p.c02 + q.c02, p.c10 + q.c10, p.c01 + q.c01, p.c00 + q.c00⟩
def p2Sub (p q : Poly2) : Poly2 :=
  ⟨p.c20 - q.c20, p.c11 - q.c11, p.c02 - q.c02, p.c10 - q.c10, p.c01 - q.c01, p.c00 - q.c00⟩
def p2Scale (s : Int) (p : Poly2) : Poly2 :=
  ⟨s * p.c20, s * p.c11, s * p.c02, s * p.c10, s * p.c01, s * p.c00⟩

def p3Sub (p q : Poly3) : Poly3 :=
  ⟨p.c30 - q.c30, p.c21 - q.c21, p.c12 - q.c12, p.c03 - q.c03,
   p.c20 - q.c20, p.c11 - q.c11, p.c02 - q.c02,
   p.c10 - q.c10, p.c01 - q.c01, p.c00 - q.c00⟩
def p3Scale (s : Int) (p : Poly3) : Poly3 :=
  ⟨s * p.c30, s * p.c21, s * p.c12, s * p.c03,
   s * p.c20, s * p.c11, s * p.c02,
   s * p.c10, s * p.c01, s * p.c00⟩

def p4Sub (p q : Poly4) : Poly4 :=
  ⟨p.c40 - q.c40, p.c31 - q.c31, p.c22 - q.c22, p.c13 - q.c13, p.c04 - q.c04,
   p.c30 - q.c30, p.c21 - q.c21, p.c12 - q.c12, p.c03 - q.c03,
   p.c20 - q.c20, p.c11 - q.c11, p.c02 - q.c02,
   p.c10 - q.c10, p.c01 - q.c01, p.c00 - q.c00⟩
def p4Scale (s : Int) (p : Poly4) : Poly4 :=
  ⟨s * p.c40, s * p.c31, s * p.c22, s * p.c13, s * p.c04,
   s * p.c30, s * p.c21, s * p.c12, s * p.c03,
   s * p.c20, s * p.c11, s * p.c02,
   s * p.c10, s * p.c01, s * p.c00⟩

def p1Mul1 (p q : Poly1) : Poly2 :=
  ⟨p.c10 * q.c10,
   p.c10 * q.c01 + p.c01 * q.c10,
   p.c01 * q.c01,
   p.c10 * q.c00 + p.c00 * q.c10,
   p.c01 * q.c00 + p.c00 * q.c01,
   p.c00 * q.c00⟩

def p2Mul1 (p : Poly2) (q : Poly1) : Poly3 :=
  ⟨p.c20 * q.c10,
   p.c20 * q.c01 + p.c11 * q.c10,
   p.c11 * q.c01 + p.c02 * q.c10,
   p.c02 * q.c01,
   p.c20 * q.c00 + p.c10 * q.c10,
   p.c11 * q.c00 + p.c10 * q.c01 + p.c01 * q.c10,
   p.c02 * q.c00 + p.c01 * q.c01,
   p.c10 * q.c00 + p.c00 * q.c10,
   p.c01 * q.c00 + p.c00 * q.c01,
   p.c00 * q.c00⟩

def p3Mul1 (p : Poly3) (q : Poly1) : Poly4 :=
  ⟨p.c30 * q.c10,
   p.c30 * q.c01 + p.c21 * q.c10,
   p.c21 * q.c01 + p.c12 * q.c10,
   p.c12 * q.c01 + p.c03 * q.c10,
   p.c03 * q.c01,
   p.c30 * q.c00 + p.c20 * q.c10,
   p.c21 * q.c00 + p.c20 * q.c01 + p.c11 * q.c10,
   p.c12 * q.c00 + p.c11 * q.c01 + p.c02 * q.c10,
   p.c03 * q.c00 + p.c02 * q.c01,
   p.c20 * q.c00 + p.c10 * q.c10,
   p.c11 * q.c00 + p.c10 * q.c01 + p.c01 * q.c10,
   p.c02 * q.c00 + p.c01 * q.c01,
   p.c10 * q.c00 + p.c00 * q.c10,
   p.c01 * q.c00 + p.c00 * q.c01,
   p.c00 * q.c00⟩

def p2Mul2 (p q : Poly2) : Poly4 :=
  ⟨p.c20 * q.c20,
   p.c20 * q.c11 + p.c11 * q.c20,
   p.c20 * q.c02 + p.c11 * q.c11 + p.c02 * q.c20,
   p.c11 * q.c02 + p.c02 * q.c11,
   p.c02 * q.c02,
   p.c20 * q.c10 + p.c10 * q.c20,
   p.c20 * q.c01 + p.c11 * q.c10 + p.c10 * q.c11 + p.c01 * q.c20,
   p.c11 * q.c01 + p.c02 * q.c10 + p.c10 * q.c02 + p.c01 * q.c11,
   p.c02 * q.c01 + p.c01 * q.c02,
   p.c20 * q.c00 + p.c10 * q.c10 + p.c00 * q.c20,
   p.c11 * q.c00 + p.c10 * q.c01 + p.c01 * q.c10 + p.c00 * q.c11,
   p.c02 * q.c00 + p.c01 * q.c01 + p.c00 * q.c02,
   p.c10 * q.c00 + p.c00 * q.c10,
   p.c01 * q.c00 + p.c00 * q.c01,
   p.c00 * q.c00⟩

lemma evalP1_const (c : Int) {h1 h2 h3 : ℝ} (hsum : h1 + h2 + h3 = 1) :
    evalP1 (p1Const c) h1 h2 h3 = (c : ℝ) := by
  dsimp only [evalP1, p1Const]
  calc (c : ℝ) * h1 + (c : ℝ) * h2 + (c : ℝ) * h3 = (c : ℝ) * (h1 + h2 + h3) := by ring
    _ = (c : ℝ) := by rw [hsum, mul_one]

lemma evalP1_add (p q : Poly1) (h1 h2 h3 : ℝ) :
    evalP1 (p1Add p q) h1 h2 h3 = evalP1 p h1 h2 h3 + evalP1 q h1 h2 h3 := by
  dsimp only [evalP1, p1Add]; push_cast; ring

lemma evalP1_sub (p q : Poly1) (h1 h2 h3 : ℝ) :
    evalP1 (p1Sub p q) h1 h2 h3 = evalP1 p h1 h2 h3 - evalP1 q h1 h2 h3 := by
  dsimp only [evalP1, p1Sub]; push_cast; ring

lemma evalP1_scale (s : Int) (p : Poly1) (h1 h2 h3 : ℝ) :
    evalP1 (p1Scale s p) h1 h2 h3 = (s : ℝ) * evalP1 p h1 h2 h3 := by
  dsimp only [evalP1, p1Scale]; push_cast; ring

lemma evalP2_add (p q : Poly2) (h1 h2 h3 : ℝ) :
    evalP2 (p2Add p q) h1 h2 h3 = evalP2 p h1 h2 h3 + evalP2 q h1 h2 h3 := by
  dsimp only [evalP2, p2Add]; push_cast; ring

lemma evalP2_sub (p q : Poly2) (h1 h2 h3 : ℝ) :
    evalP2 (p2Sub p q) h1 h2 h3 = evalP2 p h1 h2 h3 - evalP2 q h1 h2 h3 := by
  dsimp only [evalP2, p2Sub]; push_cast; ring

lemma evalP2_scale (s : Int) (p : Poly2) (h1 h2 h3 : ℝ) :
    evalP2 (p2Scale s p) h1 h2 h3 = (s : ℝ) * evalP2 p h1 h2 h3 := by
  dsimp only [evalP2, p2Scale]; push_cast; ring

lemma evalP3_sub (p q : Poly3) (h1 h2 h3 : ℝ) :
    evalP3 (p3Sub p q) h1 h2 h3 = evalP3 p h1 h2 h3 - evalP3 q h1 h2 h3 := by
  dsimp only [evalP3, p3Sub]; push_cast; ring

lemma evalP3_scale (s : Int) (p : Poly3) (h1 h2 h3 : ℝ) :
    evalP3 (p3Scale s p) h1 h2 h3 = (s : ℝ) * evalP3 p h1 h2 h3 := by
  dsimp only [evalP3, p3Scale]; push_cast; ring

lemma evalP4_sub (p q : Poly4) (h1 h2 h3 : ℝ) :
    evalP4 (p4Sub p q) h1 h2 h3 = evalP4 p h1 h2 h3 - evalP4 q h1 h2 h3 := by
  dsimp only [evalP4, p4Sub]; push_cast; ring

lemma evalP4_scale (s : Int) (p : Poly4) (h1 h2 h3 : ℝ) :
    evalP4 (p4Scale s p) h1 h2 h3 = (s : ℝ) * evalP4 p h1 h2 h3 := by
  dsimp only [evalP4, p4Scale]; push_cast; ring

lemma evalP1_mul1 (p q : Poly1) (h1 h2 h3 : ℝ) :
    evalP2 (p1Mul1 p q) h1 h2 h3 = evalP1 p h1 h2 h3 * evalP1 q h1 h2 h3 := by
  dsimp only [evalP2, evalP1, p1Mul1]; push_cast; ring

lemma evalP2_mul1 (p : Poly2) (q : Poly1) (h1 h2 h3 : ℝ) :
    evalP3 (p2Mul1 p q) h1 h2 h3 = evalP2 p h1 h2 h3 * evalP1 q h1 h2 h3 := by
  dsimp only [evalP3, evalP2, evalP1, p2Mul1]; push_cast; ring

lemma evalP3_mul1 (p : Poly3) (q : Poly1) (h1 h2 h3 : ℝ) :
    evalP4 (p3Mul1 p q) h1 h2 h3 = evalP3 p h1 h2 h3 * evalP1 q h1 h2 h3 := by
  dsimp only [evalP4, evalP3, evalP1, p3Mul1]; push_cast; ring

lemma evalP2_mul2 (p q : Poly2) (h1 h2 h3 : ℝ) :
    evalP4 (p2Mul2 p q) h1 h2 h3 = evalP2 p h1 h2 h3 * evalP2 q h1 h2 h3 := by
  dsimp only [evalP4, evalP2, p2Mul2]; push_cast; ring

def p4AllPos (p : Poly4) : Bool :=
  0 < p.c40 && 0 < p.c31 && 0 < p.c22 && 0 < p.c13 && 0 < p.c04 &&
  0 < p.c30 && 0 < p.c21 && 0 < p.c12 && 0 < p.c03 &&
  0 < p.c20 && 0 < p.c11 && 0 < p.c02 &&
  0 < p.c10 && 0 < p.c01 && 0 < p.c00

lemma evalP4_pos_of_allPos (p : Poly4) (hall : p4AllPos p = true)
    {h1 h2 h3 : ℝ} (h1_nn : 0 ≤ h1) (h2_nn : 0 ≤ h2) (h3_nn : 0 ≤ h3) (hsum : h1 + h2 + h3 = 1) :
    0 < evalP4 p h1 h2 h3 := by
  dsimp only [p4AllPos] at hall
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  rcases hall with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h40, h31⟩, h22⟩, h13⟩, h04⟩, h30⟩, h21⟩, h12⟩, h03⟩, h20⟩, h11⟩, h02⟩, h10⟩, h01⟩, h00⟩
  have h40R : (0 : ℝ) < p.c40 := by exact_mod_cast h40
  have h31R : (0 : ℝ) < p.c31 := by exact_mod_cast h31
  have h22R : (0 : ℝ) < p.c22 := by exact_mod_cast h22
  have h13R : (0 : ℝ) < p.c13 := by exact_mod_cast h13
  have h04R : (0 : ℝ) < p.c04 := by exact_mod_cast h04
  have h30R : (0 : ℝ) < p.c30 := by exact_mod_cast h30
  have h21R : (0 : ℝ) < p.c21 := by exact_mod_cast h21
  have h12R : (0 : ℝ) < p.c12 := by exact_mod_cast h12
  have h03R : (0 : ℝ) < p.c03 := by exact_mod_cast h03
  have h20R : (0 : ℝ) < p.c20 := by exact_mod_cast h20
  have h11R : (0 : ℝ) < p.c11 := by exact_mod_cast h11
  have h02R : (0 : ℝ) < p.c02 := by exact_mod_cast h02
  have h10R : (0 : ℝ) < p.c10 := by exact_mod_cast h10
  have h01R : (0 : ℝ) < p.c01 := by exact_mod_cast h01
  have h00R : (0 : ℝ) < p.c00 := by exact_mod_cast h00
  dsimp only [evalP4]
  have hrest_nn : 0 ≤ (p.c31 : ℝ) * h1 ^ 3 * h2 + (p.c22 : ℝ) * h1 ^ 2 * h2 ^ 2 +
      (p.c13 : ℝ) * h1 * h2 ^ 3 +
      (p.c30 : ℝ) * h1 ^ 3 * h3 + (p.c21 : ℝ) * h1 ^ 2 * h2 * h3 + (p.c12 : ℝ) * h1 * h2 ^ 2 * h3 +
      (p.c03 : ℝ) * h2 ^ 3 * h3 +
      (p.c20 : ℝ) * h1 ^ 2 * h3 ^ 2 + (p.c11 : ℝ) * h1 * h2 * h3 ^ 2 + (p.c02 : ℝ) * h2 ^ 2 * h3 ^ 2 +
      (p.c10 : ℝ) * h1 * h3 ^ 3 + (p.c01 : ℝ) * h2 * h3 ^ 3 := by positivity
  by_cases h1p : 0 < h1
  · have : 0 < (p.c40 : ℝ) * h1 ^ 4 := by positivity
    have : 0 ≤ (p.c04 : ℝ) * h2 ^ 4 + (p.c00 : ℝ) * h3 ^ 4 := by positivity
    linarith
  · by_cases h2p : 0 < h2
    · have : 0 < (p.c04 : ℝ) * h2 ^ 4 := by positivity
      have : 0 ≤ (p.c40 : ℝ) * h1 ^ 4 + (p.c00 : ℝ) * h3 ^ 4 := by positivity
      linarith
    · have h3p : 0 < h3 := by linarith
      have : 0 < (p.c00 : ℝ) * h3 ^ 4 := by positivity
      have : 0 ≤ (p.c40 : ℝ) * h1 ^ 4 + (p.c04 : ℝ) * h2 ^ 4 := by positivity
      linarith

/-- Scaled integer degree-4 homogenized polynomials `(U4, W4)` for corner `(b1, b2, b3, b4, b5)`
at $d = 613/3125 > d_*$:
`U4 = 24 * 3125^3 * U` (lifted by `h1 + h2 + h3`) and `W4 = 48 * 3125^4 * W`. -/
def irregCornerPolys (b1 b2 b3 b4 b5 : Bool) : Poly4 × Poly4 :=
  let X : Poly1 := ⟨673, 1226, 1226⟩
  let Y : Poly1 := ⟨1226, 673, 1226⟩
  let Z : Poly1 := ⟨1226, 1226, 673⟩
  let D1 : Poly1 := p1Const 613
  let N1 : Poly1 := p1Const 3125
  let edgePoly (bit : Bool) (t : Poly1) : Poly2 :=
    if bit then p1Mul1 t t else p2Scale 2 (p1Mul1 t (p1Sub t D1))
  let degPoly (bit : Bool) (t : Poly1) : Poly1 :=
    if bit then D1 else p1Sub t D1
  let B := edgePoly b1 X
  let C := edgePoly b2 Y
  let E := edgePoly b3 Z
  let R := degPoly b4 X
  let S := degPoly b5 Y
  let T := p2Add (p2Add (p2Add B C) E)
    (p2Scale 4 (p2Add (p2Add (p1Mul1 X Y) (p1Mul1 X Z)) (p1Mul1 Y Z)))
  let I := p2Add T (p2Scale 2 (p2Sub B (p2Scale 4 (p1Mul1 X (p1Sub N1 X)))))
  let J := p2Add T (p2Scale 2 (p2Sub C (p2Scale 4 (p1Mul1 Y (p1Sub N1 Y)))))
  let K := p2Add T (p2Scale 2 (p2Sub E (p2Scale 4 (p1Mul1 Z (p1Sub N1 Z)))))
  let U := p3Sub (p2Mul1 (p2Scale 2 B) (p1Sub (p1Scale 3 Y) (p1Add (p1Sub N1 X) R)))
    (p2Mul1 (p2Sub K J) R)
  let V := p3Sub (p2Mul1 (p2Scale 2 C) (p1Sub (p1Scale 3 X) (p1Add (p1Sub N1 Y) S)))
    (p2Mul1 (p2Sub K I) S)
  let U4 := p3Mul1 U (p1Const 1)
  let W4 := p4Sub (p4Sub (p4Sub (p4Scale 3 (p2Mul2 B C))
    (p4Scale 2 (p2Mul2 (p1Mul1 R S) K))) (p4Scale 2 (p3Mul1 V R))) (p4Scale 2 (p3Mul1 U S))
  (U4, W4)

def checkAllIrregCorners : Bool :=
  ([false, true] : List Bool).all fun b1 =>
  ([false, true] : List Bool).all fun b2 =>
  ([false, true] : List Bool).all fun b3 =>
  ([false, true] : List Bool).all fun b4 =>
  ([false, true] : List Bool).all fun b5 =>
    let p := irregCornerPolys b1 b2 b3 b4 b5
    p4AllPos p.1 && p4AllPos p.2

/-- Exact kernel verification of all 32 corners × 2 degree-4 simplex polynomials (480 × 2
Bernstein-sign coefficients strictly positive at $d = 613/3125 > d_*$). -/
lemma irreg_corners_verified : checkAllIrregCorners = true := by decide +kernel

/-- Evaluation soundness of `irregCornerPolys`: for any simplex point `(h1, h2, h3)` and any corner
choice `(b1, b2, b3, b4, b5)`, both `U > 0` and `W > 0`. -/
lemma irreg_corner_pos (b1 b2 b3 b4 b5 : Bool)
    {h1 h2 h3 : ℝ} (h1_nn : 0 ≤ h1) (h2_nn : 0 ≤ h2) (h3_nn : 0 ≤ h3) (hsum : h1 + h2 + h3 = 1) :
    let d : ℝ := (613 / 3125 : ℝ)
    let x := 2 * d - (6 * d - 1) * h1
    let y := 2 * d - (6 * d - 1) * h2
    let z := 2 * d - (6 * d - 1) * h3
    let b := if b1 then x ^ 2 / 4 else x * (x - d) / 2
    let c := if b2 then y ^ 2 / 4 else y * (y - d) / 2
    let e := if b3 then z ^ 2 / 4 else z * (z - d) / 2
    let rv := if b4 then d else x - d
    let sv := if b5 then d else y - d
    let T := (b + c + e + x * y + x * z + y * z) / 6
    let I := T + (b - x * (1 - x)) / 3
    let J := T + (c - y * (1 - y)) / 3
    let K := T + (e - z * (1 - z)) / 3
    let U := b * (y - (1 - x + rv) / 3) - rv * (K - J)
    let V := c * (x - (1 - y + sv) / 3) - sv * (K - I)
    let W := b * c - rv * sv * K - rv * V - sv * U
    0 < U ∧ 0 < W := by
  have hall := irreg_corners_verified
  dsimp only [checkAllIrregCorners] at hall
  have hmem : ∀ b : Bool, b ∈ ([false, true] : List Bool) := fun b => by cases b <;> simp
  simp only [List.all_eq_true, Bool.and_eq_true] at hall
  have hok := hall b1 (hmem b1) b2 (hmem b2) b3 (hmem b3) b4 (hmem b4) b5 (hmem b5)
  have hUpos := evalP4_pos_of_allPos (irregCornerPolys b1 b2 b3 b4 b5).1 hok.1 h1_nn h2_nn h3_nn hsum
  have hWpos := evalP4_pos_of_allPos (irregCornerPolys b1 b2 b3 b4 b5).2 hok.2 h1_nn h2_nn h3_nn hsum
  dsimp only [irregCornerPolys] at hUpos hWpos
  set d : ℝ := 613 / 3125
  set x := 2 * d - (6 * d - 1) * h1
  set y := 2 * d - (6 * d - 1) * h2
  set z := 2 * d - (6 * d - 1) * h3
  have hX : evalP1 ⟨673, 1226, 1226⟩ h1 h2 h3 = 3125 * x := by
    dsimp only [evalP1, x, d]; push_cast; nlinarith
  have hY : evalP1 ⟨1226, 673, 1226⟩ h1 h2 h3 = 3125 * y := by
    dsimp only [evalP1, y, d]; push_cast; nlinarith
  have hZ : evalP1 ⟨1226, 1226, 673⟩ h1 h2 h3 = 3125 * z := by
    dsimp only [evalP1, z, d]; push_cast; nlinarith
  have hev_edge : ∀ (bit : Bool) (t : Poly1) (v : ℝ), evalP1 t h1 h2 h3 = 3125 * v →
      evalP2 (if bit then p1Mul1 t t else p2Scale 2 (p1Mul1 t (p1Sub t (p1Const 613)))) h1 h2 h3 =
      4 * 3125 ^ 2 * (if bit then v ^ 2 / 4 else v * (v - d) / 2) := fun bit t v ht => by
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, evalP2_scale, evalP1_mul1, evalP1_sub,
        evalP1_const _ hsum, ht]
      dsimp only [d]; push_cast; ring
    · simp only [↓reduceIte, evalP1_mul1, ht]; ring
  have hev_deg : ∀ (bit : Bool) (t : Poly1) (v : ℝ), evalP1 t h1 h2 h3 = 3125 * v →
      evalP1 (if bit then p1Const 613 else p1Sub t (p1Const 613)) h1 h2 h3 =
      3125 * (if bit then d else v - d) := fun bit t v ht => by
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, evalP1_sub, evalP1_const _ hsum, ht]
      dsimp only [d]; push_cast; ring
    · simp only [↓reduceIte, evalP1_const _ hsum]
      dsimp only [d]; push_cast; ring
  simp only [evalP4_sub, evalP4_scale, evalP3_mul1, evalP2_mul2, evalP3_sub, evalP2_mul1,
    evalP2_add, evalP2_sub, evalP2_scale, evalP1_mul1, evalP1_add, evalP1_sub, evalP1_scale,
    evalP1_const _ hsum, hev_edge _ _ x hX, hev_edge _ _ y hY, hev_edge _ _ z hZ,
    hev_deg _ _ x hX, hev_deg _ _ y hY, hX, hY, hZ] at hUpos hWpos
  push_cast at hUpos hWpos
  set b := if b1 then x ^ 2 / 4 else x * (x - d) / 2
  set c := if b2 then y ^ 2 / 4 else y * (y - d) / 2
  set e := if b3 then z ^ 2 / 4 else z * (z - d) / 2
  set rv := if b4 then d else x - d
  set sv := if b5 then d else y - d
  set T := (b + c + e + x * y + x * z + y * z) / 6
  set I := T + (b - x * (1 - x)) / 3
  set J := T + (c - y * (1 - y)) / 3
  set K := T + (e - z * (1 - z)) / 3
  set U := b * (y - (1 - x + rv) / 3) - rv * (K - J)
  set V := c * (x - (1 - y + sv) / 3) - sv * (K - I)
  set W := b * c - rv * sv * K - rv * V - sv * U
  have hUeq : (24 * 3125 ^ 3 : ℝ) * U =
      (2 * (4 * 3125 ^ 2 * b) * (3 * (3125 * y) - (3125 - 3125 * x + 3125 * rv)) -
       (4 * 3125 ^ 2 * b + 4 * 3125 ^ 2 * c + 4 * 3125 ^ 2 * e +
          4 * (3125 * x * (3125 * y) + 3125 * x * (3125 * z) + 3125 * y * (3125 * z)) +
          2 * (4 * 3125 ^ 2 * e - 4 * (3125 * z * (3125 - 3125 * z))) -
        (4 * 3125 ^ 2 * b + 4 * 3125 ^ 2 * c + 4 * 3125 ^ 2 * e +
          4 * (3125 * x * (3125 * y) + 3125 * x * (3125 * z) + 3125 * y * (3125 * z)) +
          2 * (4 * 3125 ^ 2 * c - 4 * (3125 * y * (3125 - 3125 * y))))) * (3125 * rv)) * 1 := by
    dsimp only [U, K, J, T]; ring
  have hWeq : (48 * 3125 ^ 4 : ℝ) * W =
      3 * (4 * 3125 ^ 2 * b * (4 * 3125 ^ 2 * c)) -
      2 * (3125 * rv * (3125 * sv) *
        (4 * 3125 ^ 2 * b + 4 * 3125 ^ 2 * c + 4 * 3125 ^ 2 * e +
         4 * (3125 * x * (3125 * y) + 3125 * x * (3125 * z) + 3125 * y * (3125 * z)) +
         2 * (4 * 3125 ^ 2 * e - 4 * (3125 * z * (3125 - 3125 * z))))) -
      2 * ((2 * (4 * 3125 ^ 2 * c) * (3 * (3125 * x) - (3125 - 3125 * y + 3125 * sv)) -
        (4 * 3125 ^ 2 * b + 4 * 3125 ^ 2 * c + 4 * 3125 ^ 2 * e +
         4 * (3125 * x * (3125 * y) + 3125 * x * (3125 * z) + 3125 * y * (3125 * z)) +
         2 * (4 * 3125 ^ 2 * e - 4 * (3125 * z * (3125 - 3125 * z))) -
        (4 * 3125 ^ 2 * b + 4 * 3125 ^ 2 * c + 4 * 3125 ^ 2 * e +
         4 * (3125 * x * (3125 * y) + 3125 * x * (3125 * z) + 3125 * y * (3125 * z)) +
         2 * (4 * 3125 ^ 2 * b - 4 * (3125 * x * (3125 - 3125 * x))))) * (3125 * sv)) * (3125 * rv)) -
      2 * ((2 * (4 * 3125 ^ 2 * b) * (3 * (3125 * y) - (3125 - 3125 * x + 3125 * rv)) -
        (4 * 3125 ^ 2 * b + 4 * 3125 ^ 2 * c + 4 * 3125 ^ 2 * e +
         4 * (3125 * x * (3125 * y) + 3125 * x * (3125 * z) + 3125 * y * (3125 * z)) +
         2 * (4 * 3125 ^ 2 * e - 4 * (3125 * z * (3125 - 3125 * z))) -
        (4 * 3125 ^ 2 * b + 4 * 3125 ^ 2 * c + 4 * 3125 ^ 2 * e +
         4 * (3125 * x * (3125 * y) + 3125 * x * (3125 * z) + 3125 * y * (3125 * z)) +
         2 * (4 * 3125 ^ 2 * c - 4 * (3125 * y * (3125 - 3125 * y))))) * (3125 * rv)) * (3125 * sv)) := by
    dsimp only [W, V, U, K, J, I, T]; ring
  rw [← hUeq] at hUpos
  rw [← hWeq] at hWpos
  exact ⟨pos_of_mul_pos_right hUpos (by positivity), pos_of_mul_pos_right hWpos (by positivity)⟩

/-- Multi-affine interpolation on the entire 5-dimensional box `[b_lo, b_hi] × ... × [s_lo, s_hi]`:
for any `(x, y, z)` with `x + y + z = 1`, `x, y, z ≤ 2*d` ($d = 613/3125$), and any
`(b, c, e, rv, sv)` in the box, `U > 0` and `W > 0`! -/
lemma irreg_box_pos {x y z b c e rv sv : ℝ}
    (hsum : x + y + z = 1)
    (hx : x ≤ 2 * (613 / 3125 : ℝ)) (hy : y ≤ 2 * (613 / 3125 : ℝ)) (hz : z ≤ 2 * (613 / 3125 : ℝ))
    (hb_lo : x * (x - 613 / 3125) / 2 ≤ b) (hb_hi : b ≤ x ^ 2 / 4)
    (hc_lo : y * (y - 613 / 3125) / 2 ≤ c) (hc_hi : c ≤ y ^ 2 / 4)
    (he_lo : z * (z - 613 / 3125) / 2 ≤ e) (he_hi : e ≤ z ^ 2 / 4)
    (hr_lo : x - 613 / 3125 ≤ rv) (hr_hi : rv ≤ 613 / 3125)
    (hs_lo : y - 613 / 3125 ≤ sv) (hs_hi : sv ≤ 613 / 3125) :
    let T := (b + c + e + x * y + x * z + y * z) / 6
    let I := T + (b - x * (1 - x)) / 3
    let J := T + (c - y * (1 - y)) / 3
    let K := T + (e - z * (1 - z)) / 3
    let U := b * (y - (1 - x + rv) / 3) - rv * (K - J)
    let V := c * (x - (1 - y + sv) / 3) - sv * (K - I)
    let W := b * c - rv * sv * K - rv * V - sv * U
    0 < U ∧ 0 < W := by
  set d : ℝ := 613 / 3125
  have h6d : 0 < 6 * d - 1 := by dsimp only [d]; norm_num
  set h1 := (2 * d - x) / (6 * d - 1)
  set h2 := (2 * d - y) / (6 * d - 1)
  set h3 := (2 * d - z) / (6 * d - 1)
  have hh1 : 0 ≤ h1 := div_nonneg (by linarith) (le_of_lt h6d)
  have hh2 : 0 ≤ h2 := div_nonneg (by linarith) (le_of_lt h6d)
  have hh3 : 0 ≤ h3 := div_nonneg (by linarith) (le_of_lt h6d)
  have hhsum : h1 + h2 + h3 = 1 := by
    dsimp only [h1, h2, h3]
    rw [← add_div, ← add_div, show (2 * d - x) + (2 * d - y) + (2 * d - z) = 6 * d - 1 by linarith,
      div_self (ne_of_gt h6d)]
  have hx_eq : x = 2 * d - (6 * d - 1) * h1 := by dsimp only [h1]; field_simp [ne_of_gt h6d]; ring
  have hy_eq : y = 2 * d - (6 * d - 1) * h2 := by dsimp only [h2]; field_simp [ne_of_gt h6d]; ring
  have hz_eq : z = 2 * d - (6 * d - 1) * h3 := by dsimp only [h3]; field_simp [ne_of_gt h6d]; ring
  -- Direct convex-combination lemma for any affine function f(s) = p + q * s!
  have hlin_pos : ∀ {p q u v t : ℝ}, u ≤ t → t ≤ v → 0 < p + q * u → 0 < p + q * v → 0 < p + q * t := by
    intro p q u v t hut htv hu hv
    by_cases hq : 0 ≤ q
    · nlinarith
    · nlinarith
  -- Step-by-step multiaffine lift over (b, c, e, rv, sv) from the 32 corners!
  let Ufn (b' c' e' r' s' : ℝ) : ℝ :=
    let T' := (b' + c' + e' + x * y + x * z + y * z) / 6
    let J' := T' + (c' - y * (1 - y)) / 3
    let K' := T' + (e' - z * (1 - z)) / 3
    b' * (y - (1 - x + r') / 3) - r' * (K' - J')
  let Wfn (b' c' e' r' s' : ℝ) : ℝ :=
    let T' := (b' + c' + e' + x * y + x * z + y * z) / 6
    let I' := T' + (b' - x * (1 - x)) / 3
    let J' := T' + (c' - y * (1 - y)) / 3
    let K' := T' + (e' - z * (1 - z)) / 3
    let U' := b' * (y - (1 - x + r') / 3) - r' * (K' - J')
    let V' := c' * (x - (1 - y + s') / 3) - s' * (K' - I')
    b' * c' - r' * s' * K' - r' * V' - s' * U'
  have hcorner : ∀ b1 b2 b3 b4 b5 : Bool,
      let b' := if b1 then x ^ 2 / 4 else x * (x - d) / 2
      let c' := if b2 then y ^ 2 / 4 else y * (y - d) / 2
      let e' := if b3 then z ^ 2 / 4 else z * (z - d) / 2
      let r' := if b4 then d else x - d
      let s' := if b5 then d else y - d
      0 < Ufn b' c' e' r' s' ∧ 0 < Wfn b' c' e' r' s' := fun b1 b2 b3 b4 b5 => by
    have h := irreg_corner_pos b1 b2 b3 b4 b5 hh1 hh2 hh3 hhsum
    dsimp only [Ufn, Wfn]; rw [hx_eq, hy_eq, hz_eq]; exact h
  -- Note Ufn and Wfn are affine in each of the 5 variables b', c', e', r', s' individually!
  have hlift5 : ∀ b1 b2 b3 b4 : Bool,
      let b' := if b1 then x ^ 2 / 4 else x * (x - d) / 2
      let c' := if b2 then y ^ 2 / 4 else y * (y - d) / 2
      let e' := if b3 then z ^ 2 / 4 else z * (z - d) / 2
      let r' := if b4 then d else x - d
      0 < Ufn b' c' e' r' sv ∧ 0 < Wfn b' c' e' r' sv := fun b1 b2 b3 b4 => by
    have h0 := hcorner b1 b2 b3 b4 false
    have h1' := hcorner b1 b2 b3 b4 true
    simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1'
    refine ⟨h0.1, ?_⟩
    set b' := if b1 then x ^ 2 / 4 else x * (x - d) / 2
    set c' := if b2 then y ^ 2 / 4 else y * (y - d) / 2
    set e' := if b3 then z ^ 2 / 4 else z * (z - d) / 2
    set r' := if b4 then d else x - d
    have haffW : ∃ p q : ℝ, ∀ s' : ℝ, Wfn b' c' e' r' s' = p + q * s' :=
      ⟨Wfn b' c' e' r' 0, Wfn b' c' e' r' 1 - Wfn b' c' e' r' 0, fun s' => by dsimp only [Wfn]; ring⟩
    rcases haffW with ⟨p, q, hpq⟩
    rw [hpq sv]; exact hlin_pos hs_lo hs_hi (hpq _ ▸ h0.2) (hpq _ ▸ h1'.2)
  have hlift4 : ∀ b1 b2 b3 : Bool,
      let b' := if b1 then x ^ 2 / 4 else x * (x - d) / 2
      let c' := if b2 then y ^ 2 / 4 else y * (y - d) / 2
      let e' := if b3 then z ^ 2 / 4 else z * (z - d) / 2
      0 < Ufn b' c' e' rv sv ∧ 0 < Wfn b' c' e' rv sv := fun b1 b2 b3 => by
    have h0 := hlift5 b1 b2 b3 false
    have h1' := hlift5 b1 b2 b3 true
    simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1'
    set b' := if b1 then x ^ 2 / 4 else x * (x - d) / 2
    set c' := if b2 then y ^ 2 / 4 else y * (y - d) / 2
    set e' := if b3 then z ^ 2 / 4 else z * (z - d) / 2
    constructor
    · have haffU : ∃ p q : ℝ, ∀ r' : ℝ, Ufn b' c' e' r' sv = p + q * r' :=
        ⟨Ufn b' c' e' 0 sv, Ufn b' c' e' 1 sv - Ufn b' c' e' 0 sv, fun r' => by dsimp only [Ufn]; ring⟩
      rcases haffU with ⟨p, q, hpq⟩
      rw [hpq rv]; exact hlin_pos hr_lo hr_hi (hpq _ ▸ h0.1) (hpq _ ▸ h1'.1)
    · have haffW : ∃ p q : ℝ, ∀ r' : ℝ, Wfn b' c' e' r' sv = p + q * r' :=
        ⟨Wfn b' c' e' 0 sv, Wfn b' c' e' 1 sv - Wfn b' c' e' 0 sv, fun r' => by dsimp only [Wfn]; ring⟩
      rcases haffW with ⟨p, q, hpq⟩
      rw [hpq rv]; exact hlin_pos hr_lo hr_hi (hpq _ ▸ h0.2) (hpq _ ▸ h1'.2)
  have hlift3 : ∀ b1 b2 : Bool,
      let b' := if b1 then x ^ 2 / 4 else x * (x - d) / 2
      let c' := if b2 then y ^ 2 / 4 else y * (y - d) / 2
      0 < Ufn b' c' e rv sv ∧ 0 < Wfn b' c' e rv sv := fun b1 b2 => by
    have h0 := hlift4 b1 b2 false
    have h1' := hlift4 b1 b2 true
    simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1'
    set b' := if b1 then x ^ 2 / 4 else x * (x - d) / 2
    set c' := if b2 then y ^ 2 / 4 else y * (y - d) / 2
    constructor
    · have haffU : ∃ p q : ℝ, ∀ e' : ℝ, Ufn b' c' e' rv sv = p + q * e' :=
        ⟨Ufn b' c' 0 rv sv, Ufn b' c' 1 rv sv - Ufn b' c' 0 rv sv, fun e' => by dsimp only [Ufn]; ring⟩
      rcases haffU with ⟨p, q, hpq⟩
      rw [hpq e]; exact hlin_pos he_lo he_hi (hpq _ ▸ h0.1) (hpq _ ▸ h1'.1)
    · have haffW : ∃ p q : ℝ, ∀ e' : ℝ, Wfn b' c' e' rv sv = p + q * e' :=
        ⟨Wfn b' c' 0 rv sv, Wfn b' c' 1 rv sv - Wfn b' c' 0 rv sv, fun e' => by dsimp only [Wfn]; ring⟩
      rcases haffW with ⟨p, q, hpq⟩
      rw [hpq e]; exact hlin_pos he_lo he_hi (hpq _ ▸ h0.2) (hpq _ ▸ h1'.2)
  have hlift2 : ∀ b1 : Bool,
      let b' := if b1 then x ^ 2 / 4 else x * (x - d) / 2
      0 < Ufn b' c e rv sv ∧ 0 < Wfn b' c e rv sv := fun b1 => by
    have h0 := hlift3 b1 false
    have h1' := hlift3 b1 true
    simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1'
    set b' := if b1 then x ^ 2 / 4 else x * (x - d) / 2
    constructor
    · have haffU : ∃ p q : ℝ, ∀ c' : ℝ, Ufn b' c' e rv sv = p + q * c' :=
        ⟨Ufn b' 0 e rv sv, Ufn b' 1 e rv sv - Ufn b' 0 e rv sv, fun c' => by dsimp only [Ufn]; ring⟩
      rcases haffU with ⟨p, q, hpq⟩
      rw [hpq c]; exact hlin_pos hc_lo hc_hi (hpq _ ▸ h0.1) (hpq _ ▸ h1'.1)
    · have haffW : ∃ p q : ℝ, ∀ c' : ℝ, Wfn b' c' e rv sv = p + q * c' :=
        ⟨Wfn b' 0 e rv sv, Wfn b' 1 e rv sv - Wfn b' 0 e rv sv, fun c' => by dsimp only [Wfn]; ring⟩
      rcases haffW with ⟨p, q, hpq⟩
      rw [hpq c]; exact hlin_pos hc_lo hc_hi (hpq _ ▸ h0.2) (hpq _ ▸ h1'.2)
  have h0 := hlift2 false
  have h1' := hlift2 true
  simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1'
  constructor
  · have haffU : ∃ p q : ℝ, ∀ b' : ℝ, Ufn b' c e rv sv = p + q * b' :=
      ⟨Ufn 0 c e rv sv, Ufn 1 c e rv sv - Ufn 0 c e rv sv, fun b' => by dsimp only [Ufn]; ring⟩
    rcases haffU with ⟨p, q, hpq⟩
    change 0 < Ufn b c e rv sv
    rw [hpq b]; exact hlin_pos hb_lo hb_hi (hpq _ ▸ h0.1) (hpq _ ▸ h1'.1)
  · have haffW : ∃ p q : ℝ, ∀ b' : ℝ, Wfn b' c e rv sv = p + q * b' :=
      ⟨Wfn 0 c e rv sv, Wfn 1 c e rv sv - Wfn 0 c e rv sv, fun b' => by dsimp only [Wfn]; ring⟩
    rcases haffW with ⟨p, q, hpq⟩
    change 0 < Wfn b c e rv sv
    rw [hpq b]; exact hlin_pos hb_lo hb_hi (hpq _ ▸ h0.2) (hpq _ ▸ h1'.2)

private lemma irreg_Z_pos {x y z b c e rv sv : ℝ}
    (hsum : x + y + z = 1) (hx_pos : 0 < x) (hy_pos : 0 < y) (hz_pos : 0 < z)
    (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hx_le : x ≤ 2 * dStarK4) (hy_le : y ≤ 2 * dStarK4) (hz_le : z ≤ 2 * dStarK4)
    (hb_lo : x * (x - dStarK4) / 2 ≤ b) (hb_hi : b ≤ x ^ 2 / 4)
    (hc_lo : y * (y - dStarK4) / 2 ≤ c) (hc_hi : c ≤ y ^ 2 / 4)
    (he_lo : z * (z - dStarK4) / 2 ≤ e) (he_hi : e ≤ z ^ 2 / 4)
    (hr_lo : x - dStarK4 ≤ rv) (hr_hi : rv ≤ dStarK4)
    (hs_lo : y - dStarK4 ≤ sv) (hs_hi : sv ≤ dStarK4) :
    let T := (b + c + e + x * y + x * z + y * z) / 6
    let P1 := T + (b - x * (1 - x)) / 3
    let P2 := T + (c - y * (1 - y)) / 3
    let P3 := T + (e - z * (1 - z)) / 3
    let X21 := y - (1 - x + rv) / 3 - (P3 - P2) * (rv / b)
    let X12 := x - (1 - y + sv) / 3 - (P3 - P1) * (sv / c)
    0 < 1 - P3 * (rv / b) * (sv / c) - (rv / b) * X12 - (sv / c) * X21 := by
  have hd_lt : dStarK4 < 613 / 3125 := dStarK4_lt_613_3125
  have h := irreg_box_pos (x := x) (y := y) (z := z) (b := b) (c := c) (e := e) (rv := rv) (sv := sv)
    hsum (by linarith) (by linarith) (by linarith)
    (by nlinarith) hb_hi (by nlinarith) hc_hi (by nlinarith) he_hi
    (by linarith) (by linarith) (by linarith) (by linarith)
  dsimp only at h ⊢
  set T := (b + c + e + x * y + x * z + y * z) / 6
  set P1 := T + (b - x * (1 - x)) / 3
  set P2 := T + (c - y * (1 - y)) / 3
  set P3 := T + (e - z * (1 - z)) / 3
  set X21 := y - (1 - x + rv) / 3 - (P3 - P2) * (rv / b)
  set X12 := x - (1 - y + sv) / 3 - (P3 - P1) * (sv / c)
  have hW_eq : b * c * (1 - P3 * (rv / b) * (sv / c) - (rv / b) * X12 - (sv / c) * X21) =
      b * c - rv * sv * P3 -
      rv * (c * (x - (1 - y + sv) / 3) - sv * (P3 - P1)) -
      sv * (b * (y - (1 - x + rv) / 3) - rv * (P3 - P2)) := by
    dsimp only [X12, X21]; field_simp [ne_of_gt hb_pos, ne_of_gt hc_pos]
  have hWpos : 0 < b * c * (1 - P3 * (rv / b) * (sv / c) - (rv / b) * X12 - (sv / c) * X21) := by
    rw [hW_eq]; exact h.2
  exact pos_of_mul_pos_right hWpos (le_of_lt (mul_pos hb_pos hc_pos))

private lemma sum_filter_collapse {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    (u v : V) (c : ℝ) (P : α → Prop) [DecidablePred P] (mk : α → Finset V) (val : α → ℝ) :
    ∑ Q ∈ Finset.univ.filter (fun Q : Finset V => u ∈ Q ∧ v ∈ Q),
      (c * ∑ t : α, if P t ∧ mk t = Q then val t else 0) =
    c * ∑ t : α, if P t ∧ u ∈ mk t ∧ v ∈ mk t then val t else 0 := by
  classical
  rw [← Finset.mul_sum]; congr 1
  rw [Finset.sum_filter]
  have hpush : ∀ Q : Finset V,
      (if u ∈ Q ∧ v ∈ Q then ∑ t : α, if P t ∧ mk t = Q then val t else 0 else 0) =
      ∑ t : α, if u ∈ Q ∧ v ∈ Q then if P t ∧ mk t = Q then val t else 0 else 0 := fun Q => by
    split_ifs <;> simp
  simp_rw [hpush]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single (mk t)]
  · by_cases h1 : P t <;> by_cases h2 : u ∈ mk t ∧ v ∈ mk t <;> simp [h1, h2]
  · intro Q _ hQ; simp [Ne.symm hQ]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_prod_ind {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (f : α → ℝ) (g : β → ℝ) :
    (∑ a : α, ∑ b : β, if P a ∧ Q b then f a * g b else 0) =
    (∑ a : α, if P a then f a else 0) * (∑ b : β, if Q b then g b else 0) := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by
    by_cases h1 : P a <;> by_cases h2 : Q b <;> simp [h1, h2]

private lemma sum_adj_pair_count {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj] (u v : α) (huv : H.Adj u v) :
    ∑ x1 : α, ∑ x2 : α, (if H.Adj x1 x2 ∧ (u = x1 ∨ u = x2) ∧ (v = x1 ∨ v = x2) then (1 : ℝ) else 0) = 2 := by
  have hne : u ≠ v := H.ne_of_adj huv
  have h1 : ∀ x1 x2 : α, (if H.Adj x1 x2 ∧ (u = x1 ∨ u = x2) ∧ (v = x1 ∨ v = x2) then (1 : ℝ) else 0) =
      (if x1 = u ∧ x2 = v then 1 else 0) + (if x1 = v ∧ x2 = u then 1 else 0) := fun x1 x2 => by
    by_cases h1 : x1 = u
    · subst h1
      by_cases h2 : x2 = v
      · subst h2; simp [huv, hne, hne.symm]
      · have hnot : ¬ (H.Adj x1 x2 ∧ (x1 = x1 ∨ x1 = x2) ∧ (v = x1 ∨ v = x2)) := fun h => by
          rcases h.2.2 with hv | hv
          · exact hne hv.symm
          · exact h2 hv.symm
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]; simp [h2, hne]
    · by_cases h3 : x1 = v
      · subst h3
        by_cases h4 : x2 = u
        · subst h4; simp [huv.symm, hne, hne.symm]
        · have hnot : ¬ (H.Adj x1 x2 ∧ (u = x1 ∨ u = x2) ∧ (x1 = x1 ∨ x1 = x2)) := fun h => by
            rcases h.2.1 with hu | hu
            · exact hne hu
            · exact h4 hu.symm
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]; simp [h4, hne.symm]
      · have hnot : ¬ (H.Adj x1 x2 ∧ (u = x1 ∨ u = x2) ∧ (v = x1 ∨ v = x2)) := fun h => by
          rcases h.2.1 with hu | hu
          · exact h1 hu.symm
          · rcases h.2.2 with hv | hv
            · exact h3 hv.symm
            · exact hne (hu.trans hv.symm)
        simp [hnot, h1, h3]
  simp_rw [h1, Finset.sum_add_distrib]
  have hA : ∑ x1 : α, ∑ x2 : α, (if x1 = u ∧ x2 = v then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hB : ∑ x1 : α, ∑ x2 : α, (if x1 = v ∧ x2 = u then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hA, hB]; norm_num

set_option maxHeartbeats 2400000 in
/-- **Theorem 3 (Irregular Three-Part Sufficiency, Self-Contained)**: for ANY three nonempty finite
triangle-free graphs `H₁, H₂, H₃` (with NO regularity or symmetry assumptions whatsoever!), if
`δ(threePartJoin H₁ H₂ H₃) ≥ (6 - 3√3) |V₁ ⊕ V₂ ⊕ V₃|`, then `threePartJoin H₁ H₂ H₃` admits a
fractional $K_4$-decomposition! -/
theorem three_part_irregular_sufficiency {V₁ V₂ V₃ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype V₃]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (H₃ : SimpleGraph V₃)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] [DecidableRel H₃.Adj]
    (h1 : 0 < Fintype.card V₁) (h2 : 0 < Fintype.card V₂) (h3 : 0 < Fintype.card V₃)
    (htf₁ : H₁.CliqueFree 3) (htf₂ : H₂.CliqueFree 3) (htf₃ : H₃.CliqueFree 3)
    (hmin : ∀ v : V₁ ⊕ V₂ ⊕ V₃, (6 - 3 * Real.sqrt 3) * (Fintype.card (V₁ ⊕ V₂ ⊕ V₃) : ℝ) ≤
      ((threePartJoin H₁ H₂ H₃).degree v : ℝ)) :
    HasFractionalCliqueDecomp (threePartJoin H₁ H₂ H₃) 4 := by
  classical
  let G := threePartJoin H₁ H₂ H₃
  rcases threePartJoin_degrees H₁ H₂ H₃ with ⟨hdeg1, hdeg2, hdeg3⟩
  set n : ℝ := (Fintype.card (V₁ ⊕ V₂ ⊕ V₃) : ℝ)
  set n1 : ℝ := (Fintype.card V₁ : ℝ)
  set n2 : ℝ := (Fintype.card V₂ : ℝ)
  set n3 : ℝ := (Fintype.card V₃ : ℝ)
  have hn1_pos : 0 < n1 := Nat.cast_pos.mpr h1
  have hn2_pos : 0 < n2 := Nat.cast_pos.mpr h2
  have hn3_pos : 0 < n3 := Nat.cast_pos.mpr h3
  have hn_eq : n = n1 + n2 + n3 := by
    dsimp only [n, n1, n2, n3]; simp only [Fintype.card_sum, Nat.cast_add]; ring
  have hn_pos : 0 < n := by linarith
  set x1 : ℝ := n1 / n
  set x2 : ℝ := n2 / n
  set x3 : ℝ := n3 / n
  have hx1_pos : 0 < x1 := div_pos hn1_pos hn_pos
  have hx2_pos : 0 < x2 := div_pos hn2_pos hn_pos
  have hx3_pos : 0 < x3 := div_pos hn3_pos hn_pos
  have hxsum : x1 + x2 + x3 = 1 := by
    dsimp only [x1, x2, x3]; rw [← add_div, ← add_div, ← hn_eq, div_self (ne_of_gt hn_pos)]
  set r1 : V₁ → ℝ := fun v => (H₁.degree v : ℝ) / n
  set r2 : V₂ → ℝ := fun v => (H₂.degree v : ℝ) / n
  set r3 : V₃ → ℝ := fun v => (H₃.degree v : ℝ) / n
  set b1 : ℝ := (∑ v : V₁, (H₁.degree v : ℝ)) / (2 * n ^ 2)
  set b2 : ℝ := (∑ v : V₂, (H₂.degree v : ℝ)) / (2 * n ^ 2)
  set b3 : ℝ := (∑ v : V₃, (H₃.degree v : ℝ)) / (2 * n ^ 2)
  -- Internal degree lower bounds r_k(v) ≥ x_k - d_*
  have hr1_lo : ∀ v : V₁, x1 - dStarK4 ≤ r1 v := fun v => by
    have h := hmin (Sum.inl v)
    rw [hdeg1 v, Nat.cast_add, Nat.cast_add, ← one_sub_dStarK4] at h
    dsimp only [r1, x1]; rw [le_div_iff₀ hn_pos]
    have h1' : n1 = x1 * n := by dsimp only [x1]; field_simp [ne_of_gt hn_pos]
    linarith [hn_eq, h1', show (1 - dStarK4) * n = (x1 - dStarK4) * n + n2 + n3 by nlinarith [hn_eq, h1']]
  have hr2_lo : ∀ v : V₂, x2 - dStarK4 ≤ r2 v := fun v => by
    have h := hmin (Sum.inr (Sum.inl v))
    rw [hdeg2 v, Nat.cast_add, Nat.cast_add, ← one_sub_dStarK4] at h
    dsimp only [r2, x2]; rw [le_div_iff₀ hn_pos]
    have h2' : n2 = x2 * n := by dsimp only [x2]; field_simp [ne_of_gt hn_pos]
    linarith [hn_eq, h2', show (1 - dStarK4) * n = (x2 - dStarK4) * n + n1 + n3 by nlinarith [hn_eq, h2']]
  have hr3_lo : ∀ v : V₃, x3 - dStarK4 ≤ r3 v := fun v => by
    have h := hmin (Sum.inr (Sum.inr v))
    rw [hdeg3 v, Nat.cast_add, Nat.cast_add, ← one_sub_dStarK4] at h
    dsimp only [r3, x3]; rw [le_div_iff₀ hn_pos]
    have h3' : n3 = x3 * n := by dsimp only [x3]; field_simp [ne_of_gt hn_pos]
    linarith [hn_eq, h3', show (1 - dStarK4) * n = (x3 - dStarK4) * n + n1 + n2 by nlinarith [hn_eq, h3']]
  -- Mantel upper bounds b_k ≤ x_k^2 / 4 and lower bounds b_k ≥ x_k*(x_k - d_*)/2
  have hb1_hi : b1 ≤ x1 ^ 2 / 4 := by
    have hM := triangleFree_sum_degree_le H₁ htf₁
    dsimp only [b1, x1, n1]; rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hb2_hi : b2 ≤ x2 ^ 2 / 4 := by
    have hM := triangleFree_sum_degree_le H₂ htf₂
    dsimp only [b2, x2, n2]; rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hb3_hi : b3 ≤ x3 ^ 2 / 4 := by
    have hM := triangleFree_sum_degree_le H₃ htf₃
    dsimp only [b3, x3, n3]; rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hb1_lo : x1 * (x1 - dStarK4) / 2 ≤ b1 := by
    dsimp only [b1]; rw [le_div_iff₀ (by positivity)]
    calc x1 * (x1 - dStarK4) / 2 * (2 * n ^ 2) = n1 * ((x1 - dStarK4) * n) := by
          dsimp only [x1]; field_simp [ne_of_gt hn_pos]
      _ = ∑ _ : V₁, (x1 - dStarK4) * n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ v : V₁, (H₁.degree v : ℝ) := Finset.sum_le_sum fun v _ => by
          have := hr1_lo v; dsimp only [r1] at this; exact (le_div_iff₀ hn_pos).mp this
  have hb2_lo : x2 * (x2 - dStarK4) / 2 ≤ b2 := by
    dsimp only [b2]; rw [le_div_iff₀ (by positivity)]
    calc x2 * (x2 - dStarK4) / 2 * (2 * n ^ 2) = n2 * ((x2 - dStarK4) * n) := by
          dsimp only [x2]; field_simp [ne_of_gt hn_pos]
      _ = ∑ _ : V₂, (x2 - dStarK4) * n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ v : V₂, (H₂.degree v : ℝ) := Finset.sum_le_sum fun v _ => by
          have := hr2_lo v; dsimp only [r2] at this; exact (le_div_iff₀ hn_pos).mp this
  have hb3_lo : x3 * (x3 - dStarK4) / 2 ≤ b3 := by
    dsimp only [b3]; rw [le_div_iff₀ (by positivity)]
    calc x3 * (x3 - dStarK4) / 2 * (2 * n ^ 2) = n3 * ((x3 - dStarK4) * n) := by
          dsimp only [x3]; field_simp [ne_of_gt hn_pos]
      _ = ∑ _ : V₃, (x3 - dStarK4) * n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ v : V₃, (H₃.degree v : ℝ) := Finset.sum_le_sum fun v _ => by
          have := hr3_lo v; dsimp only [r3] at this; exact (le_div_iff₀ hn_pos).mp this
  -- Part size bounds: x_k ≤ 2*d_* and x_k ≥ 1 - 4*d_* > d_*!
  have hx1_le : x1 ≤ 2 * dStarK4 := by nlinarith [hb1_lo, hb1_hi, hx1_pos]
  have hx2_le : x2 ≤ 2 * dStarK4 := by nlinarith [hb2_lo, hb2_hi, hx2_pos]
  have hx3_le : x3 ≤ 2 * dStarK4 := by nlinarith [hb3_lo, hb3_hi, hx3_pos]
  have h5d_lt1 : 5 * dStarK4 < 1 := by have := dStarK4_lt_613_3125; linarith
  have hx1_gt_d : dStarK4 < x1 := by linarith
  have hx2_gt_d : dStarK4 < x2 := by linarith
  have hx3_gt_d : dStarK4 < x3 := by linarith
  have hb1_pos : 0 < b1 := by nlinarith [hb1_lo, hx1_pos, hx1_gt_d]
  have hb2_pos : 0 < b2 := by nlinarith [hb2_lo, hx2_pos, hx2_gt_d]
  have hb3_pos : 0 < b3 := by nlinarith [hb3_lo, hx3_pos, hx3_gt_d]
  -- Upper bounds on individual internal degrees: r_k(v) ≤ d_*!
  have hr1_hi : ∀ v : V₁, r1 v ≤ dStarK4 := fun v => by
    have hle := triangleFree_degree_le_of_min H₁ htf₁ (c := (x1 - dStarK4) * n)
      (mul_pos (by linarith) hn_pos) (fun u => (le_div_iff₀ hn_pos).mp (hr1_lo u)) v
    dsimp only [r1]; rw [div_le_iff₀ hn_pos]
    have h1' : (Fintype.card V₁ : ℝ) = x1 * n := by dsimp only [x1, n1]; field_simp [ne_of_gt hn_pos]
    linarith
  have hr2_hi : ∀ v : V₂, r2 v ≤ dStarK4 := fun v => by
    have hle := triangleFree_degree_le_of_min H₂ htf₂ (c := (x2 - dStarK4) * n)
      (mul_pos (by linarith) hn_pos) (fun u => (le_div_iff₀ hn_pos).mp (hr2_lo u)) v
    dsimp only [r2]; rw [div_le_iff₀ hn_pos]
    have h2' : (Fintype.card V₂ : ℝ) = x2 * n := by dsimp only [x2, n2]; field_simp [ne_of_gt hn_pos]
    linarith
  have hr3_hi : ∀ v : V₃, r3 v ≤ dStarK4 := fun v => by
    have hle := triangleFree_degree_le_of_min H₃ htf₃ (c := (x3 - dStarK4) * n)
      (mul_pos (by linarith) hn_pos) (fun u => (le_div_iff₀ hn_pos).mp (hr3_lo u)) v
    dsimp only [r3]; rw [div_le_iff₀ hn_pos]
    have h3' : (Fintype.card V₃ : ℝ) = x3 * n := by dsimp only [x3, n3]; field_simp [ne_of_gt hn_pos]
    linarith
  -- Define T, P_1, P_2, P_3, Y_1, Y_2, Y_3, τ, X_{ji}, Z_k!
  set T : ℝ := (b1 + b2 + b3 + x1 * x2 + x1 * x3 + x2 * x3) / 6
  set P1 : ℝ := T + (b1 - x1 * (1 - x1)) / 3
  set P2 : ℝ := T + (b2 - x2 * (1 - x2)) / 3
  set P3 : ℝ := T + (b3 - x3 * (1 - x3)) / 3
  set Y1 : ℝ := b1 - P2 - P3
  set Y2 : ℝ := b2 - P1 - P3
  set Y3 : ℝ := b3 - P1 - P2
  -- P_1, P_2, P_3 ≥ 0 directly from exact cut identity `(1)`!
  have hP1_nn : 0 ≤ P1 := by
    have hid := exact_k4_cut_identity x1 b1 (b2 + b3 + x2 * x3) (x1 * (1 - x1))
    have h6P1 : 6 * P1 = 3 * b1 + (b2 + b3 + x2 * x3) - x1 * (1 - x1) := by dsimp only [P1, T]; nlinarith [hxsum]
    have h23 : (1 - x1) * (1 - x1 - dStarK4) / 2 ≤ b2 + b3 + x2 * x3 := by
      have h1mx1 : 1 - x1 = x2 + x3 := by linarith
      rw [h1mx1]; nlinarith [hb2_lo, hb3_lo, hx2_pos, hx3_pos]
    nlinarith [hid, h6P1, hb1_lo, h23, sq_nonneg (x1 - (2 + dStarK4) / 6)]
  have hP2_nn : 0 ≤ P2 := by
    have hid := exact_k4_cut_identity x2 b2 (b1 + b3 + x1 * x3) (x2 * (1 - x2))
    have h6P2 : 6 * P2 = 3 * b2 + (b1 + b3 + x1 * x3) - x2 * (1 - x2) := by dsimp only [P2, T]; nlinarith [hxsum]
    have h13 : (1 - x2) * (1 - x2 - dStarK4) / 2 ≤ b1 + b3 + x1 * x3 := by
      have h1mx2 : 1 - x2 = x1 + x3 := by linarith
      rw [h1mx2]; nlinarith [hb1_lo, hb3_lo, hx1_pos, hx3_pos]
    nlinarith [hid, h6P2, hb2_lo, h13, sq_nonneg (x2 - (2 + dStarK4) / 6)]
  have hP3_nn : 0 ≤ P3 := by
    have hid := exact_k4_cut_identity x3 b3 (b1 + b2 + x1 * x2) (x3 * (1 - x3))
    have h6P3 : 6 * P3 = 3 * b3 + (b1 + b2 + x1 * x2) - x3 * (1 - x3) := by dsimp only [P3, T]; nlinarith [hxsum]
    have h12 : (1 - x3) * (1 - x3 - dStarK4) / 2 ≤ b1 + b2 + x1 * x2 := by
      have h1mx3 : 1 - x3 = x1 + x2 := by linarith
      rw [h1mx3]; nlinarith [hb1_lo, hb2_lo, hx1_pos, hx2_pos]
    nlinarith [hid, h6P3, hb3_lo, h12, sq_nonneg (x3 - (2 + dStarK4) / 6)]
  -- Degree-adjusted singleton densities X_{ji} and joint densities Z_k!
  let τ1 : V₁ → ℝ := fun v => r1 v / b1
  let τ2 : V₂ → ℝ := fun v => r2 v / b2
  let τ3 : V₃ → ℝ := fun v => r3 v / b3
  let X21 : V₁ → ℝ := fun v => x2 - (1 - x1 + r1 v) / 3 - (P3 - P2) * τ1 v
  let X31 : V₁ → ℝ := fun v => x3 - (1 - x1 + r1 v) / 3 - (P2 - P3) * τ1 v
  let X12 : V₂ → ℝ := fun v => x1 - (1 - x2 + r2 v) / 3 - (P3 - P1) * τ2 v
  let X32 : V₂ → ℝ := fun v => x3 - (1 - x2 + r2 v) / 3 - (P1 - P3) * τ2 v
  let X13 : V₃ → ℝ := fun v => x1 - (1 - x3 + r3 v) / 3 - (P2 - P1) * τ3 v
  let X23 : V₃ → ℝ := fun v => x2 - (1 - x3 + r3 v) / 3 - (P1 - P2) * τ3 v
  let Z3 : V₁ → V₂ → ℝ := fun v w => 1 - P3 * τ1 v * τ2 w - τ1 v * X12 w - τ2 w * X21 v
  let Z2 : V₁ → V₃ → ℝ := fun v w => 1 - P2 * τ1 v * τ3 w - τ1 v * X13 w - τ3 w * X31 v
  let Z1 : V₂ → V₃ → ℝ := fun v w => 1 - P1 * τ2 v * τ3 w - τ2 v * X23 w - τ3 w * X32 v
  -- Positivity of Z3, Z2, Z1 from our kernel-verified `irreg_Z_pos`!
  have hZ3_pos : ∀ (v : V₁) (w : V₂), 0 < Z3 v w := fun v w =>
    irreg_Z_pos hxsum hx1_pos hx2_pos hx3_pos hb1_pos hb2_pos hx1_le hx2_le hx3_le
      hb1_lo hb1_hi hb2_lo hb2_hi hb3_lo hb3_hi (hr1_lo v) (hr1_hi v) (hr2_lo w) (hr2_hi w)
  have hZ2_pos : ∀ (v : V₁) (w : V₃), 0 < Z2 v w := fun v w => by
    have h := irreg_Z_pos (x := x1) (y := x3) (z := x2) (b := b1) (c := b3) (e := b2)
      (rv := r1 v) (sv := r3 w) (by linarith) hx1_pos hx3_pos hx2_pos hb1_pos hb3_pos
      hx1_le hx3_le hx2_le hb1_lo hb1_hi hb3_lo hb3_hi hb2_lo hb2_hi
      (hr1_lo v) (hr1_hi v) (hr3_lo w) (hr3_hi w)
    have hT_eq : (b1 + b3 + b2 + x1 * x3 + x1 * x2 + x3 * x2) / 6 = T := by dsimp only [T]; ring
    dsimp only at h
    rw [hT_eq] at h
    exact h
  have hZ1_pos : ∀ (v : V₂) (w : V₃), 0 < Z1 v w := fun v w => by
    have h := irreg_Z_pos (x := x2) (y := x3) (z := x1) (b := b2) (c := b3) (e := b1)
      (rv := r2 v) (sv := r3 w) (by linarith) hx2_pos hx3_pos hx1_pos hb2_pos hb3_pos
      hx2_le hx3_le hx1_le hb2_lo hb2_hi hb3_lo hb3_hi hb1_lo hb1_hi
      (hr2_lo v) (hr2_hi v) (hr3_lo w) (hr3_hi w)
    have hT_eq : (b2 + b3 + b1 + x2 * x3 + x2 * x1 + x3 * x1) / 6 = T := by dsimp only [T]; ring
    dsimp only at h
    rw [hT_eq] at h
    exact h
  -- Exact sum identities for r_k, τ_k, X_{ji}, and Z_k!
  have hsum_r1 : ∑ v : V₁, r1 v = 2 * n * b1 := by
    dsimp only [r1, b1]; rw [← Finset.sum_div]; field_simp [ne_of_gt hn_pos]
  have hsum_r2 : ∑ v : V₂, r2 v = 2 * n * b2 := by
    dsimp only [r2, b2]; rw [← Finset.sum_div]; field_simp [ne_of_gt hn_pos]
  have hsum_r3 : ∑ v : V₃, r3 v = 2 * n * b3 := by
    dsimp only [r3, b3]; rw [← Finset.sum_div]; field_simp [ne_of_gt hn_pos]
  have hsum_τ1 : ∑ v : V₁, τ1 v = 2 * n := by
    dsimp only [τ1]; rw [← Finset.sum_div, hsum_r1]; field_simp [ne_of_gt hb1_pos]
  have hsum_τ2 : ∑ v : V₂, τ2 v = 2 * n := by
    dsimp only [τ2]; rw [← Finset.sum_div, hsum_r2]; field_simp [ne_of_gt hb2_pos]
  have hsum_τ3 : ∑ v : V₃, τ3 v = 2 * n := by
    dsimp only [τ3]; rw [← Finset.sum_div, hsum_r3]; field_simp [ne_of_gt hb3_pos]
  have hx3_eq : x3 = 1 - x1 - x2 := by linarith [hxsum]
  have hsum_X21 : ∑ v : V₁, X21 v = n * Y2 := by
    dsimp only [X21]
    have h1' : ∑ v : V₁, (x2 - (1 - x1 + r1 v) / 3 - (P3 - P2) * τ1 v) =
        n1 * x2 - (n1 * (1 - x1) + ∑ v : V₁, r1 v) / 3 - (P3 - P2) * ∑ v : V₁, τ1 v := by
      simp only [sub_eq_add_neg, div_eq_mul_inv, add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [n1]; ring
    rw [h1', hsum_r1, hsum_τ1]
    have hn1_eq : n1 = x1 * n := by dsimp only [x1]; exact (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
    rw [hn1_eq]; dsimp only [Y2, P1, P2, P3, T]; rw [hx3_eq]; ring
  have hsum_X31 : ∑ v : V₁, X31 v = n * Y3 := by
    dsimp only [X31]
    have h1' : ∑ v : V₁, (x3 - (1 - x1 + r1 v) / 3 - (P2 - P3) * τ1 v) =
        n1 * x3 - (n1 * (1 - x1) + ∑ v : V₁, r1 v) / 3 - (P2 - P3) * ∑ v : V₁, τ1 v := by
      simp only [sub_eq_add_neg, div_eq_mul_inv, add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [n1]; ring
    rw [h1', hsum_r1, hsum_τ1]
    have hn1_eq : n1 = x1 * n := by dsimp only [x1]; exact (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
    rw [hn1_eq]; dsimp only [Y3, P1, P2, P3, T]; rw [hx3_eq]; ring
  have hsum_X12 : ∑ v : V₂, X12 v = n * Y1 := by
    dsimp only [X12]
    have h1' : ∑ v : V₂, (x1 - (1 - x2 + r2 v) / 3 - (P3 - P1) * τ2 v) =
        n2 * x1 - (n2 * (1 - x2) + ∑ v : V₂, r2 v) / 3 - (P3 - P1) * ∑ v : V₂, τ2 v := by
      simp only [sub_eq_add_neg, div_eq_mul_inv, add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [n2]; ring
    rw [h1', hsum_r2, hsum_τ2]
    have hn2_eq : n2 = x2 * n := by dsimp only [x2]; exact (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
    rw [hn2_eq]; dsimp only [Y1, P1, P2, P3, T]; rw [hx3_eq]; ring
  have hsum_X32 : ∑ v : V₂, X32 v = n * Y3 := by
    dsimp only [X32]
    have h1' : ∑ v : V₂, (x3 - (1 - x2 + r2 v) / 3 - (P1 - P3) * τ2 v) =
        n2 * x3 - (n2 * (1 - x2) + ∑ v : V₂, r2 v) / 3 - (P1 - P3) * ∑ v : V₂, τ2 v := by
      simp only [sub_eq_add_neg, div_eq_mul_inv, add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [n2]; ring
    rw [h1', hsum_r2, hsum_τ2]
    have hn2_eq : n2 = x2 * n := by dsimp only [x2]; exact (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
    rw [hn2_eq]; dsimp only [Y3, P1, P2, P3, T]; rw [hx3_eq]; ring
  have hsum_X13 : ∑ v : V₃, X13 v = n * Y1 := by
    dsimp only [X13]
    have h1' : ∑ v : V₃, (x1 - (1 - x3 + r3 v) / 3 - (P2 - P1) * τ3 v) =
        n3 * x1 - (n3 * (1 - x3) + ∑ v : V₃, r3 v) / 3 - (P2 - P1) * ∑ v : V₃, τ3 v := by
      simp only [sub_eq_add_neg, div_eq_mul_inv, add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [n3]; ring
    rw [h1', hsum_r3, hsum_τ3]
    have hn3_eq : n3 = x3 * n := by dsimp only [x3]; exact (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
    rw [hn3_eq]; dsimp only [Y1, P1, P2, P3, T]; rw [hx3_eq]; ring
  have hsum_X23 : ∑ v : V₃, X23 v = n * Y2 := by
    dsimp only [X23]
    have h1' : ∑ v : V₃, (x2 - (1 - x3 + r3 v) / 3 - (P1 - P2) * τ3 v) =
        n3 * x2 - (n3 * (1 - x3) + ∑ v : V₃, r3 v) / 3 - (P1 - P2) * ∑ v : V₃, τ3 v := by
      simp only [sub_eq_add_neg, div_eq_mul_inv, add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [n3]; ring
    rw [h1', hsum_r3, hsum_τ3]
    have hn3_eq : n3 = x3 * n := by dsimp only [x3]; exact (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
    rw [hn3_eq]; dsimp only [Y2, P1, P2, P3, T]; rw [hx3_eq]; ring
  -- Exact marginals of Z3, Z2, Z1!
  have hmarg_Z3_w : ∀ v : V₁, ∑ w : V₂, Z3 v w = n * X31 v := fun v => by
    dsimp only [Z3]
    have h1' : ∑ w : V₂, (1 - P3 * τ1 v * τ2 w - τ1 v * X12 w - τ2 w * X21 v) =
        n2 - P3 * τ1 v * (∑ w : V₂, τ2 w) - τ1 v * (∑ w : V₂, X12 w) - (∑ w : V₂, τ2 w) * X21 v := by
      simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      dsimp only [n2]
    rw [h1', hsum_τ2, hsum_X12]
    have hn2_eq : n2 = x2 * n := by dsimp only [x2]; exact (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
    have hsum_X : X21 v + X31 v = (1 - x1 - 2 * r1 v) / 3 := by dsimp only [X21, X31]; linarith [hxsum]
    have hX21_eq : X21 v = x2 - (1 - x1 - 2 * r1 v) / 3 - (2 * P3 + Y1) * τ1 v := by
      dsimp only [X21, Y1, τ1]; field_simp [ne_of_gt hb1_pos]; ring
    rw [hn2_eq]; linear_combination -n * hsum_X - n * hX21_eq
  have hmarg_Z3_v : ∀ w : V₂, ∑ v : V₁, Z3 v w = n * X32 w := fun w => by
    dsimp only [Z3]
    have h1' : ∑ v : V₁, (1 - P3 * τ1 v * τ2 w - τ1 v * X12 w - τ2 w * X21 v) =
        n1 - P3 * (∑ v : V₁, τ1 v) * τ2 w - (∑ v : V₁, τ1 v) * X12 w - τ2 w * (∑ v : V₁, X21 v) := by
      simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      have ha : ∑ v : V₁, P3 * τ1 v * τ2 w = P3 * (∑ v : V₁, τ1 v) * τ2 w := by
        rw [Finset.mul_sum, Finset.sum_mul]
      have hb : ∑ v : V₁, τ1 v * X12 w = (∑ v : V₁, τ1 v) * X12 w := (Finset.sum_mul _ _ _).symm
      have hc : ∑ v : V₁, τ2 w * X21 v = τ2 w * ∑ v : V₁, X21 v := (Finset.mul_sum _ _ _).symm
      rw [ha, hb, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [h1', hsum_τ1, hsum_X21]
    have hn1_eq : n1 = x1 * n := by dsimp only [x1]; exact (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
    have hsum_X : X12 w + X32 w = (1 - x2 - 2 * r2 w) / 3 := by dsimp only [X12, X32]; linarith [hxsum]
    have hX12_eq : X12 w = x1 - (1 - x2 - 2 * r2 w) / 3 - (2 * P3 + Y2) * τ2 w := by
      dsimp only [X12, Y2, τ2]; field_simp [ne_of_gt hb2_pos]; ring
    rw [hn1_eq]; linear_combination -n * hsum_X - n * hX12_eq
  have hmarg_Z2_w : ∀ v : V₁, ∑ w : V₃, Z2 v w = n * X21 v := fun v => by
    dsimp only [Z2]
    have h1' : ∑ w : V₃, (1 - P2 * τ1 v * τ3 w - τ1 v * X13 w - τ3 w * X31 v) =
        n3 - P2 * τ1 v * (∑ w : V₃, τ3 w) - τ1 v * (∑ w : V₃, X13 w) - (∑ w : V₃, τ3 w) * X31 v := by
      simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; dsimp only [n3]
    rw [h1', hsum_τ3, hsum_X13]
    have hn3_eq : n3 = x3 * n := by dsimp only [x3]; exact (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
    have hsum_X : X21 v + X31 v = (1 - x1 - 2 * r1 v) / 3 := by dsimp only [X21, X31]; linarith [hxsum]
    have hX31_eq : X31 v = x3 - (1 - x1 - 2 * r1 v) / 3 - (2 * P2 + Y1) * τ1 v := by
      dsimp only [X31, Y1, τ1]; field_simp [ne_of_gt hb1_pos]; ring
    rw [hn3_eq]; linear_combination -n * hsum_X - n * hX31_eq
  have hmarg_Z2_v : ∀ w : V₃, ∑ v : V₁, Z2 v w = n * X23 w := fun w => by
    dsimp only [Z2]
    have h1' : ∑ v : V₁, (1 - P2 * τ1 v * τ3 w - τ1 v * X13 w - τ3 w * X31 v) =
        n1 - P2 * (∑ v : V₁, τ1 v) * τ3 w - (∑ v : V₁, τ1 v) * X13 w - τ3 w * (∑ v : V₁, X31 v) := by
      simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      have ha : ∑ v : V₁, P2 * τ1 v * τ3 w = P2 * (∑ v : V₁, τ1 v) * τ3 w := by rw [Finset.mul_sum, Finset.sum_mul]
      have hb : ∑ v : V₁, τ1 v * X13 w = (∑ v : V₁, τ1 v) * X13 w := (Finset.sum_mul _ _ _).symm
      have hc : ∑ v : V₁, τ3 w * X31 v = τ3 w * ∑ v : V₁, X31 v := (Finset.mul_sum _ _ _).symm
      rw [ha, hb, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [h1', hsum_τ1, hsum_X31]
    have hn1_eq : n1 = x1 * n := by dsimp only [x1]; exact (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
    have hsum_X : X13 w + X23 w = (1 - x3 - 2 * r3 w) / 3 := by dsimp only [X13, X23]; linarith [hxsum]
    have hX13_eq : X13 w = x1 - (1 - x3 - 2 * r3 w) / 3 - (2 * P2 + Y3) * τ3 w := by
      dsimp only [X13, Y3, τ3]; field_simp [ne_of_gt hb3_pos]; ring
    rw [hn1_eq]; linear_combination -n * hsum_X - n * hX13_eq
  have hmarg_Z1_w : ∀ v : V₂, ∑ w : V₃, Z1 v w = n * X12 v := fun v => by
    dsimp only [Z1]
    have h1' : ∑ w : V₃, (1 - P1 * τ2 v * τ3 w - τ2 v * X23 w - τ3 w * X32 v) =
        n3 - P1 * τ2 v * (∑ w : V₃, τ3 w) - τ2 v * (∑ w : V₃, X23 w) - (∑ w : V₃, τ3 w) * X32 v := by
      simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; dsimp only [n3]
    rw [h1', hsum_τ3, hsum_X23]
    have hn3_eq : n3 = x3 * n := by dsimp only [x3]; exact (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
    have hsum_X : X12 v + X32 v = (1 - x2 - 2 * r2 v) / 3 := by dsimp only [X12, X32]; linarith [hxsum]
    have hX32_eq : X32 v = x3 - (1 - x2 - 2 * r2 v) / 3 - (2 * P1 + Y2) * τ2 v := by
      dsimp only [X32, Y2, τ2]; field_simp [ne_of_gt hb2_pos]; ring
    rw [hn3_eq]; linear_combination -n * hsum_X - n * hX32_eq
  have hmarg_Z1_v : ∀ w : V₃, ∑ v : V₂, Z1 v w = n * X13 w := fun w => by
    dsimp only [Z1]
    have h1' : ∑ v : V₂, (1 - P1 * τ2 v * τ3 w - τ2 v * X23 w - τ3 w * X32 v) =
        n2 - P1 * (∑ v : V₂, τ2 v) * τ3 w - (∑ v : V₂, τ2 v) * X23 w - τ3 w * (∑ v : V₂, X32 v) := by
      simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      have ha : ∑ v : V₂, P1 * τ2 v * τ3 w = P1 * (∑ v : V₂, τ2 v) * τ3 w := by rw [Finset.mul_sum, Finset.sum_mul]
      have hb : ∑ v : V₂, τ2 v * X23 w = (∑ v : V₂, τ2 v) * X23 w := (Finset.sum_mul _ _ _).symm
      have hc : ∑ v : V₂, τ3 w * X32 v = τ3 w * ∑ v : V₂, X32 v := (Finset.mul_sum _ _ _).symm
      rw [ha, hb, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [h1', hsum_τ2, hsum_X32]
    have hn2_eq : n2 = x2 * n := by dsimp only [x2]; exact (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
    have hsum_X : X13 w + X23 w = (1 - x3 - 2 * r3 w) / 3 := by dsimp only [X13, X23]; linarith [hxsum]
    have hX23_eq : X23 w = x2 - (1 - x3 - 2 * r3 w) / 3 - (2 * P1 + Y3) * τ3 w := by
      dsimp only [X23, Y3, τ3]; field_simp [ne_of_gt hb3_pos]; ring
    rw [hn2_eq]; linear_combination -n * hsum_X - n * hX23_eq
  have htot_Z3 : ∑ v : V₁, ∑ w : V₂, Z3 v w = n ^ 2 * Y3 := by
    simp_rw [hmarg_Z3_w, ← Finset.mul_sum, hsum_X31]; ring
  have htot_Z2 : ∑ v : V₁, ∑ w : V₃, Z2 v w = n ^ 2 * Y2 := by
    simp_rw [hmarg_Z2_w, ← Finset.mul_sum, hsum_X21]; ring
  have htot_Z1 : ∑ v : V₂, ∑ w : V₃, Z1 v w = n ^ 2 * Y1 := by
    simp_rw [hmarg_Z1_w, ← Finset.mul_sum, hsum_X12]; ring
  -- Construct the explicit 6-type fractional K_4-decomposition by summing over all 6 clique families!
  let emb1 : V₁ → V₁ ⊕ V₂ ⊕ V₃ := Sum.inl
  let emb2 : V₂ → V₁ ⊕ V₂ ⊕ V₃ := fun v => Sum.inr (Sum.inl v)
  let emb3 : V₃ → V₁ ⊕ V₂ ⊕ V₃ := fun v => Sum.inr (Sum.inr v)
  -- For clean double-sum counting, sum over ordered pairs and divide by 2 per doubled piece!
  let wP3 : Finset (V₁ ⊕ V₂ ⊕ V₃) → ℝ := fun Q =>
    (P3 / (4 * b1 * b2 * n ^ 2)) *
      ∑ a1 : V₁, ∑ a2 : V₁, ∑ c1 : V₂, ∑ c2 : V₂,
        if H₁.Adj a1 a2 ∧ H₂.Adj c1 c2 ∧ ({emb1 a1, emb1 a2, emb2 c1, emb2 c2} : Finset _) = Q then (1 : ℝ) else 0
  let wP2 : Finset (V₁ ⊕ V₂ ⊕ V₃) → ℝ := fun Q =>
    (P2 / (4 * b1 * b3 * n ^ 2)) *
      ∑ a1 : V₁, ∑ a2 : V₁, ∑ e1 : V₃, ∑ e2 : V₃,
        if H₁.Adj a1 a2 ∧ H₃.Adj e1 e2 ∧ ({emb1 a1, emb1 a2, emb3 e1, emb3 e2} : Finset _) = Q then (1 : ℝ) else 0
  let wP1 : Finset (V₁ ⊕ V₂ ⊕ V₃) → ℝ := fun Q =>
    (P1 / (4 * b2 * b3 * n ^ 2)) *
      ∑ c1 : V₂, ∑ c2 : V₂, ∑ e1 : V₃, ∑ e2 : V₃,
        if H₂.Adj c1 c2 ∧ H₃.Adj e1 e2 ∧ ({emb2 c1, emb2 c2, emb3 e1, emb3 e2} : Finset _) = Q then (1 : ℝ) else 0
  let wY3 : Finset (V₁ ⊕ V₂ ⊕ V₃) → ℝ := fun Q =>
    (1 / (2 * b3 * n ^ 2)) *
      ∑ v : V₁, ∑ w : V₂, ∑ e1 : V₃, ∑ e2 : V₃,
        if H₃.Adj e1 e2 ∧ ({emb1 v, emb2 w, emb3 e1, emb3 e2} : Finset _) = Q then Z3 v w else 0
  let wY2 : Finset (V₁ ⊕ V₂ ⊕ V₃) → ℝ := fun Q =>
    (1 / (2 * b2 * n ^ 2)) *
      ∑ v : V₁, ∑ c1 : V₂, ∑ c2 : V₂, ∑ w : V₃,
        if H₂.Adj c1 c2 ∧ ({emb1 v, emb2 c1, emb2 c2, emb3 w} : Finset _) = Q then Z2 v w else 0
  let wY1 : Finset (V₁ ⊕ V₂ ⊕ V₃) → ℝ := fun Q =>
    (1 / (2 * b1 * n ^ 2)) *
      ∑ a1 : V₁, ∑ a2 : V₁, ∑ v : V₂, ∑ w : V₃,
        if H₁.Adj a1 a2 ∧ ({emb1 a1, emb1 a2, emb2 v, emb3 w} : Finset _) = Q then Z1 v w else 0
  let wAll : Finset (V₁ ⊕ V₂ ⊕ V₃) → ℝ := fun Q => wP3 Q + wP2 Q + wP1 Q + wY3 Q + wY2 Q + wY1 Q
  -- Helper: each of the 6 clique constructors produces a 4-clique of G
  have hcl_P3 : ∀ a1 a2 c1 c2, H₁.Adj a1 a2 → H₂.Adj c1 c2 →
      G.IsNClique 4 ({emb1 a1, emb1 a2, emb2 c1, emb2 c2} : Finset _) := fun a1 a2 c1 c2 ha hc => by
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl huv
      all_goals try exact trivial
      · exact ha
      · exact ha.symm
      · exact hc
      · exact hc.symm
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [emb2, H₂.ne_of_adj hc]
      · simp [emb1, emb2]
      · simp [emb1, emb2, H₁.ne_of_adj ha]
  have hcl_P2 : ∀ a1 a2 e1 e2, H₁.Adj a1 a2 → H₃.Adj e1 e2 →
      G.IsNClique 4 ({emb1 a1, emb1 a2, emb3 e1, emb3 e2} : Finset _) := fun a1 a2 e1 e2 ha he => by
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl huv
      all_goals try exact trivial
      · exact ha
      · exact ha.symm
      · exact he
      · exact he.symm
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [emb3, H₃.ne_of_adj he]
      · simp [emb1, emb3]
      · simp [emb1, emb3, H₁.ne_of_adj ha]
  have hcl_P1 : ∀ c1 c2 e1 e2, H₂.Adj c1 c2 → H₃.Adj e1 e2 →
      G.IsNClique 4 ({emb2 c1, emb2 c2, emb3 e1, emb3 e2} : Finset _) := fun c1 c2 e1 e2 hc he => by
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl huv
      all_goals try exact trivial
      · exact hc
      · exact hc.symm
      · exact he
      · exact he.symm
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [emb3, H₃.ne_of_adj he]
      · simp [emb2, emb3]
      · simp [emb2, emb3, H₂.ne_of_adj hc]
  have hcl_Y3 : ∀ v w e1 e2, H₃.Adj e1 e2 →
      G.IsNClique 4 ({emb1 v, emb2 w, emb3 e1, emb3 e2} : Finset _) := fun v w e1 e2 he => by
    refine ⟨?_, ?_⟩
    · intro u hu v' hv huv
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl huv
      all_goals try exact trivial
      · exact he
      · exact he.symm
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [emb3, H₃.ne_of_adj he]
      · simp [emb2, emb3]
      · simp [emb1, emb2, emb3]
  have hcl_Y2 : ∀ v c1 c2 w, H₂.Adj c1 c2 →
      G.IsNClique 4 ({emb1 v, emb2 c1, emb2 c2, emb3 w} : Finset _) := fun v c1 c2 w hc => by
    refine ⟨?_, ?_⟩
    · intro u hu v' hv huv
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl huv
      all_goals try exact trivial
      · exact hc
      · exact hc.symm
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [emb2, emb3]
      · simp [emb2, emb3, H₂.ne_of_adj hc]
      · simp [emb1, emb2, emb3]
  have hcl_Y1 : ∀ a1 a2 v w, H₁.Adj a1 a2 →
      G.IsNClique 4 ({emb1 a1, emb1 a2, emb2 v, emb3 w} : Finset _) := fun a1 a2 v w ha => by
    refine ⟨?_, ?_⟩
    · intro u hu v' hv huv
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl huv
      all_goals try exact trivial
      · exact ha
      · exact ha.symm
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [emb2, emb3]
      · simp [emb1, emb2, emb3]
      · simp [emb1, emb2, emb3, H₁.ne_of_adj ha]
  -- Nonnegativity of all 6 component weights
  have hwP3_nn : ∀ Q, 0 ≤ wP3 Q := fun Q => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have hwP2_nn : ∀ Q, 0 ≤ wP2 Q := fun Q => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have hwP1_nn : ∀ Q, 0 ≤ wP1 Q := fun Q => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have hwY3_nn : ∀ Q, 0 ≤ wY3 Q := fun Q => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact le_of_lt (hZ3_pos v w); exact le_refl 0])
  have hwY2_nn : ∀ Q, 0 ≤ wY2 Q := fun Q => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun w _ => by split_ifs <;> [exact le_of_lt (hZ2_pos v w); exact le_refl 0])
  have hwY1_nn : ∀ Q, 0 ≤ wY1 Q := fun Q => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun v _ =>
      Finset.sum_nonneg fun w _ => by split_ifs <;> [exact le_of_lt (hZ1_pos v w); exact le_refl 0])
  -- Helper for sums over ordered edges of H_k
  have hsum_E1 : ∑ a1 : V₁, ∑ a2 : V₁, (if H₁.Adj a1 a2 then (1 : ℝ) else 0) = 2 * n ^ 2 * b1 := by
    have h1' : ∀ a1 : V₁, ∑ a2 : V₁, (if H₁.Adj a1 a2 then (1 : ℝ) else 0) = (H₁.degree a1 : ℝ) := fun a1 => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext a2; simp [SimpleGraph.mem_neighborFinset]
    simp_rw [h1']; dsimp only [b1]; field_simp [ne_of_gt hn_pos]
  have hsum_E2 : ∑ c1 : V₂, ∑ c2 : V₂, (if H₂.Adj c1 c2 then (1 : ℝ) else 0) = 2 * n ^ 2 * b2 := by
    have h1' : ∀ c1 : V₂, ∑ c2 : V₂, (if H₂.Adj c1 c2 then (1 : ℝ) else 0) = (H₂.degree c1 : ℝ) := fun c1 => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext c2; simp [SimpleGraph.mem_neighborFinset]
    simp_rw [h1']; dsimp only [b2]; field_simp [ne_of_gt hn_pos]
  have hsum_E3 : ∑ e1 : V₃, ∑ e2 : V₃, (if H₃.Adj e1 e2 then (1 : ℝ) else 0) = 2 * n ^ 2 * b3 := by
    have h1' : ∀ e1 : V₃, ∑ e2 : V₃, (if H₃.Adj e1 e2 then (1 : ℝ) else 0) = (H₃.degree e1 : ℝ) := fun e1 => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext e2; simp [SimpleGraph.mem_neighborFinset]
    simp_rw [h1']; dsimp only [b3]; field_simp [ne_of_gt hn_pos]
  have hsum_deg1 : ∀ a : V₁, ∑ a1 : V₁, ∑ a2 : V₁, (if H₁.Adj a1 a2 ∧ (a = a1 ∨ a = a2) then (1 : ℝ) else 0) = 2 * n * r1 a := by
    intro a
    have hsplit : ∀ a1 a2 : V₁, (if H₁.Adj a1 a2 ∧ (a = a1 ∨ a = a2) then (1 : ℝ) else 0) =
        (if H₁.Adj a1 a2 ∧ a = a1 then 1 else 0) + (if H₁.Adj a1 a2 ∧ a = a2 then 1 else 0) := fun a1 a2 => by
      by_cases hadj : H₁.Adj a1 a2
      · have hne : a1 ≠ a2 := H₁.ne_of_adj hadj
        by_cases h1 : a = a1
        · subst h1; simp [hadj, hne]
        · by_cases h2 : a = a2
          · subst h2; simp [hadj, h1]
          · simp [hadj, h1, h2]
      · simp [hadj]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hA : ∑ a1 : V₁, ∑ a2 : V₁, (if H₁.Adj a1 a2 ∧ a = a1 then (1 : ℝ) else 0) = (H₁.degree a : ℝ) := by
      rw [Finset.sum_eq_single a]
      · rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
        simp only [and_true, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext a2; simp [SimpleGraph.mem_neighborFinset]
      · intro a1 _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hB : ∑ a1 : V₁, ∑ a2 : V₁, (if H₁.Adj a1 a2 ∧ a = a2 then (1 : ℝ) else 0) = (H₁.degree a : ℝ) := by
      rw [Finset.sum_comm, Finset.sum_eq_single a]
      · rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
        simp only [and_true, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext a1; simp [SimpleGraph.mem_neighborFinset, H₁.adj_comm]
      · intro a2 _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hA, hB]; dsimp only [r1]; field_simp [ne_of_gt hn_pos]; ring
  have hsum_deg2 : ∀ c : V₂, ∑ c1 : V₂, ∑ c2 : V₂, (if H₂.Adj c1 c2 ∧ (c = c1 ∨ c = c2) then (1 : ℝ) else 0) = 2 * n * r2 c := by
    intro c
    have hsplit : ∀ c1 c2 : V₂, (if H₂.Adj c1 c2 ∧ (c = c1 ∨ c = c2) then (1 : ℝ) else 0) =
        (if H₂.Adj c1 c2 ∧ c = c1 then 1 else 0) + (if H₂.Adj c1 c2 ∧ c = c2 then 1 else 0) := fun c1 c2 => by
      by_cases hadj : H₂.Adj c1 c2
      · have hne : c1 ≠ c2 := H₂.ne_of_adj hadj
        by_cases h1 : c = c1
        · subst h1; simp [hadj, hne]
        · by_cases h2 : c = c2
          · subst h2; simp [hadj, h1]
          · simp [hadj, h1, h2]
      · simp [hadj]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hA : ∑ c1 : V₂, ∑ c2 : V₂, (if H₂.Adj c1 c2 ∧ c = c1 then (1 : ℝ) else 0) = (H₂.degree c : ℝ) := by
      rw [Finset.sum_eq_single c]
      · rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
        simp only [and_true, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext c2; simp [SimpleGraph.mem_neighborFinset]
      · intro c1 _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hB : ∑ c1 : V₂, ∑ c2 : V₂, (if H₂.Adj c1 c2 ∧ c = c2 then (1 : ℝ) else 0) = (H₂.degree c : ℝ) := by
      rw [Finset.sum_comm, Finset.sum_eq_single c]
      · rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
        simp only [and_true, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext c1; simp [SimpleGraph.mem_neighborFinset, H₂.adj_comm]
      · intro c2 _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hA, hB]; dsimp only [r2]; field_simp [ne_of_gt hn_pos]; ring
  have hsum_deg3 : ∀ e : V₃, ∑ e1 : V₃, ∑ e2 : V₃, (if H₃.Adj e1 e2 ∧ (e = e1 ∨ e = e2) then (1 : ℝ) else 0) = 2 * n * r3 e := by
    intro e
    have hsplit : ∀ e1 e2 : V₃, (if H₃.Adj e1 e2 ∧ (e = e1 ∨ e = e2) then (1 : ℝ) else 0) =
        (if H₃.Adj e1 e2 ∧ e = e1 then 1 else 0) + (if H₃.Adj e1 e2 ∧ e = e2 then 1 else 0) := fun e1 e2 => by
      by_cases hadj : H₃.Adj e1 e2
      · have hne : e1 ≠ e2 := H₃.ne_of_adj hadj
        by_cases h1 : e = e1
        · subst h1; simp [hadj, hne]
        · by_cases h2 : e = e2
          · subst h2; simp [hadj, h1]
          · simp [hadj, h1, h2]
      · simp [hadj]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hA : ∑ e1 : V₃, ∑ e2 : V₃, (if H₃.Adj e1 e2 ∧ e = e1 then (1 : ℝ) else 0) = (H₃.degree e : ℝ) := by
      rw [Finset.sum_eq_single e]
      · rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
        simp only [and_true, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext e2; simp [SimpleGraph.mem_neighborFinset]
      · intro e1 _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hB : ∑ e1 : V₃, ∑ e2 : V₃, (if H₃.Adj e1 e2 ∧ e = e2 then (1 : ℝ) else 0) = (H₃.degree e : ℝ) := by
      rw [Finset.sum_comm, Finset.sum_eq_single e]
      · rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
        simp only [and_true, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext e1; simp [SimpleGraph.mem_neighborFinset, H₃.adj_comm]
      · intro e2 _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hA, hB]; dsimp only [r3]; field_simp [ne_of_gt hn_pos]; ring
  refine ⟨wAll, ?_, ?_, ?_⟩
  · intro Q; dsimp only [wAll]
    linarith [hwP3_nn Q, hwP2_nn Q, hwP1_nn Q, hwY3_nn Q, hwY2_nn Q, hwY1_nn Q]
  · intro Q hQne
    have hor : wP3 Q ≠ 0 ∨ wP2 Q ≠ 0 ∨ wP1 Q ≠ 0 ∨ wY3 Q ≠ 0 ∨ wY2 Q ≠ 0 ∨ wY1 Q ≠ 0 := by
      by_contra hall; push Not at hall
      exact hQne (by dsimp only [wAll]; linarith)
    rcases hor with h | h | h | h | h | h
    · have hex : ∃ a1 a2 c1 c2, H₁.Adj a1 a2 ∧ H₂.Adj c1 c2 ∧ ({emb1 a1, emb1 a2, emb2 c1, emb2 c2} : Finset _) = Q := by
        by_contra hno; push Not at hno; apply h; dsimp only [wP3]
        have h0 : ∑ a1 : V₁, ∑ a2 : V₁, ∑ c1 : V₂, ∑ c2 : V₂,
            (if H₁.Adj a1 a2 ∧ H₂.Adj c1 c2 ∧ ({emb1 a1, emb1 a2, emb2 c1, emb2 c2} : Finset _) = Q then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun c1 _ =>
            Finset.sum_eq_zero fun c2 _ => by
              split_ifs with hc
              · exact absurd hc.2.2 (hno a1 a2 c1 c2 hc.1 hc.2.1)
              · rfl
        rw [h0, mul_zero]
      rcases hex with ⟨a1, a2, c1, c2, ha, hc, rfl⟩; exact hcl_P3 a1 a2 c1 c2 ha hc
    · have hex : ∃ a1 a2 e1 e2, H₁.Adj a1 a2 ∧ H₃.Adj e1 e2 ∧ ({emb1 a1, emb1 a2, emb3 e1, emb3 e2} : Finset _) = Q := by
        by_contra hno; push Not at hno; apply h; dsimp only [wP2]
        have h0 : ∑ a1 : V₁, ∑ a2 : V₁, ∑ e1 : V₃, ∑ e2 : V₃,
            (if H₁.Adj a1 a2 ∧ H₃.Adj e1 e2 ∧ ({emb1 a1, emb1 a2, emb3 e1, emb3 e2} : Finset _) = Q then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun e1 _ =>
            Finset.sum_eq_zero fun e2 _ => by
              split_ifs with hc
              · exact absurd hc.2.2 (hno a1 a2 e1 e2 hc.1 hc.2.1)
              · rfl
        rw [h0, mul_zero]
      rcases hex with ⟨a1, a2, e1, e2, ha, he, rfl⟩; exact hcl_P2 a1 a2 e1 e2 ha he
    · have hex : ∃ c1 c2 e1 e2, H₂.Adj c1 c2 ∧ H₃.Adj e1 e2 ∧ ({emb2 c1, emb2 c2, emb3 e1, emb3 e2} : Finset _) = Q := by
        by_contra hno; push Not at hno; apply h; dsimp only [wP1]
        have h0 : ∑ c1 : V₂, ∑ c2 : V₂, ∑ e1 : V₃, ∑ e2 : V₃,
            (if H₂.Adj c1 c2 ∧ H₃.Adj e1 e2 ∧ ({emb2 c1, emb2 c2, emb3 e1, emb3 e2} : Finset _) = Q then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun c1 _ => Finset.sum_eq_zero fun c2 _ => Finset.sum_eq_zero fun e1 _ =>
            Finset.sum_eq_zero fun e2 _ => by
              split_ifs with hc
              · exact absurd hc.2.2 (hno c1 c2 e1 e2 hc.1 hc.2.1)
              · rfl
        rw [h0, mul_zero]
      rcases hex with ⟨c1, c2, e1, e2, hc, he, rfl⟩; exact hcl_P1 c1 c2 e1 e2 hc he
    · have hex : ∃ v w e1 e2, H₃.Adj e1 e2 ∧ ({emb1 v, emb2 w, emb3 e1, emb3 e2} : Finset _) = Q := by
        by_contra hno; push Not at hno; apply h; dsimp only [wY3]
        have h0 : ∑ v : V₁, ∑ w : V₂, ∑ e1 : V₃, ∑ e2 : V₃,
            (if H₃.Adj e1 e2 ∧ ({emb1 v, emb2 w, emb3 e1, emb3 e2} : Finset _) = Q then Z3 v w else 0) = 0 :=
          Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun e1 _ =>
            Finset.sum_eq_zero fun e2 _ => by
              split_ifs with hc
              · exact absurd hc.2 (hno v w e1 e2 hc.1)
              · rfl
        rw [h0, mul_zero]
      rcases hex with ⟨v, w, e1, e2, he, rfl⟩; exact hcl_Y3 v w e1 e2 he
    · have hex : ∃ v c1 c2 w, H₂.Adj c1 c2 ∧ ({emb1 v, emb2 c1, emb2 c2, emb3 w} : Finset _) = Q := by
        by_contra hno; push Not at hno; apply h; dsimp only [wY2]
        have h0 : ∑ v : V₁, ∑ c1 : V₂, ∑ c2 : V₂, ∑ w : V₃,
            (if H₂.Adj c1 c2 ∧ ({emb1 v, emb2 c1, emb2 c2, emb3 w} : Finset _) = Q then Z2 v w else 0) = 0 :=
          Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun c1 _ => Finset.sum_eq_zero fun c2 _ =>
            Finset.sum_eq_zero fun w _ => by
              split_ifs with hc
              · exact absurd hc.2 (hno v c1 c2 w hc.1)
              · rfl
        rw [h0, mul_zero]
      rcases hex with ⟨v, c1, c2, w, hc, rfl⟩; exact hcl_Y2 v c1 c2 w hc
    · have hex : ∃ a1 a2 v w, H₁.Adj a1 a2 ∧ ({emb1 a1, emb1 a2, emb2 v, emb3 w} : Finset _) = Q := by
        by_contra hno; push Not at hno; apply h; dsimp only [wY1]
        have h0 : ∑ a1 : V₁, ∑ a2 : V₁, ∑ v : V₂, ∑ w : V₃,
            (if H₁.Adj a1 a2 ∧ ({emb1 a1, emb1 a2, emb2 v, emb3 w} : Finset _) = Q then Z1 v w else 0) = 0 :=
          Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun v _ =>
            Finset.sum_eq_zero fun w _ => by
              split_ifs with hc
              · exact absurd hc.2 (hno a1 a2 v w hc.1)
              · rfl
        rw [h0, mul_zero]
      rcases hex with ⟨a1, a2, v, w, ha, rfl⟩; exact hcl_Y1 a1 a2 v w ha
  · -- Exact edge coverage = 1 on ALL 9 edge types (3 internal + 6 directed cross)!
    intro u v huv
    -- Helper to collapse each of the 6 families over `{Q | u ∈ Q ∧ v ∈ Q}`
    have hcP3 : ∑ Q ∈ Finset.univ.filter (fun Q => u ∈ Q ∧ v ∈ Q), wP3 Q =
        (P3 / (4 * b1 * b2 * n ^ 2)) * ∑ a1 : V₁, ∑ a2 : V₁, ∑ c1 : V₂, ∑ c2 : V₂,
          if H₁.Adj a1 a2 ∧ H₂.Adj c1 c2 ∧ u ∈ ({emb1 a1, emb1 a2, emb2 c1, emb2 c2} : Finset _) ∧
            v ∈ ({emb1 a1, emb1 a2, emb2 c1, emb2 c2} : Finset _) then (1 : ℝ) else 0 := by
      have h := sum_filter_collapse (α := (V₁ × V₁) × (V₂ × V₂)) u v (P3 / (4 * b1 * b2 * n ^ 2))
        (fun t => H₁.Adj t.1.1 t.1.2 ∧ H₂.Adj t.2.1 t.2.2)
        (fun t => {emb1 t.1.1, emb1 t.1.2, emb2 t.2.1, emb2 t.2.2}) (fun _ => 1)
      simpa only [wP3, Fintype.sum_prod_type, and_assoc] using h
    have hcP2 : ∑ Q ∈ Finset.univ.filter (fun Q => u ∈ Q ∧ v ∈ Q), wP2 Q =
        (P2 / (4 * b1 * b3 * n ^ 2)) * ∑ a1 : V₁, ∑ a2 : V₁, ∑ e1 : V₃, ∑ e2 : V₃,
          if H₁.Adj a1 a2 ∧ H₃.Adj e1 e2 ∧ u ∈ ({emb1 a1, emb1 a2, emb3 e1, emb3 e2} : Finset _) ∧
            v ∈ ({emb1 a1, emb1 a2, emb3 e1, emb3 e2} : Finset _) then (1 : ℝ) else 0 := by
      have h := sum_filter_collapse (α := (V₁ × V₁) × (V₃ × V₃)) u v (P2 / (4 * b1 * b3 * n ^ 2))
        (fun t => H₁.Adj t.1.1 t.1.2 ∧ H₃.Adj t.2.1 t.2.2)
        (fun t => {emb1 t.1.1, emb1 t.1.2, emb3 t.2.1, emb3 t.2.2}) (fun _ => 1)
      simpa only [wP2, Fintype.sum_prod_type, and_assoc] using h
    have hcP1 : ∑ Q ∈ Finset.univ.filter (fun Q => u ∈ Q ∧ v ∈ Q), wP1 Q =
        (P1 / (4 * b2 * b3 * n ^ 2)) * ∑ c1 : V₂, ∑ c2 : V₂, ∑ e1 : V₃, ∑ e2 : V₃,
          if H₂.Adj c1 c2 ∧ H₃.Adj e1 e2 ∧ u ∈ ({emb2 c1, emb2 c2, emb3 e1, emb3 e2} : Finset _) ∧
            v ∈ ({emb2 c1, emb2 c2, emb3 e1, emb3 e2} : Finset _) then (1 : ℝ) else 0 := by
      have h := sum_filter_collapse (α := (V₂ × V₂) × (V₃ × V₃)) u v (P1 / (4 * b2 * b3 * n ^ 2))
        (fun t => H₂.Adj t.1.1 t.1.2 ∧ H₃.Adj t.2.1 t.2.2)
        (fun t => {emb2 t.1.1, emb2 t.1.2, emb3 t.2.1, emb3 t.2.2}) (fun _ => 1)
      simpa only [wP1, Fintype.sum_prod_type, and_assoc] using h
    have hcY3 : ∑ Q ∈ Finset.univ.filter (fun Q => u ∈ Q ∧ v ∈ Q), wY3 Q =
        (1 / (2 * b3 * n ^ 2)) * ∑ a : V₁, ∑ c : V₂, ∑ e1 : V₃, ∑ e2 : V₃,
          if H₃.Adj e1 e2 ∧ u ∈ ({emb1 a, emb2 c, emb3 e1, emb3 e2} : Finset _) ∧
            v ∈ ({emb1 a, emb2 c, emb3 e1, emb3 e2} : Finset _) then Z3 a c else 0 := by
      have h := sum_filter_collapse (α := (V₁ × V₂) × (V₃ × V₃)) u v (1 / (2 * b3 * n ^ 2))
        (fun t => H₃.Adj t.2.1 t.2.2)
        (fun t => {emb1 t.1.1, emb2 t.1.2, emb3 t.2.1, emb3 t.2.2}) (fun t => Z3 t.1.1 t.1.2)
      simpa only [wY3, Fintype.sum_prod_type, and_assoc] using h
    have hcY2 : ∑ Q ∈ Finset.univ.filter (fun Q => u ∈ Q ∧ v ∈ Q), wY2 Q =
        (1 / (2 * b2 * n ^ 2)) * ∑ a : V₁, ∑ c1 : V₂, ∑ c2 : V₂, ∑ e : V₃,
          if H₂.Adj c1 c2 ∧ u ∈ ({emb1 a, emb2 c1, emb2 c2, emb3 e} : Finset _) ∧
            v ∈ ({emb1 a, emb2 c1, emb2 c2, emb3 e} : Finset _) then Z2 a e else 0 := by
      have h := sum_filter_collapse (α := (V₁ × V₂) × (V₂ × V₃)) u v (1 / (2 * b2 * n ^ 2))
        (fun t => H₂.Adj t.1.2 t.2.1)
        (fun t => {emb1 t.1.1, emb2 t.1.2, emb2 t.2.1, emb3 t.2.2}) (fun t => Z2 t.1.1 t.2.2)
      simpa only [wY2, Fintype.sum_prod_type, and_assoc] using h
    have hcY1 : ∑ Q ∈ Finset.univ.filter (fun Q => u ∈ Q ∧ v ∈ Q), wY1 Q =
        (1 / (2 * b1 * n ^ 2)) * ∑ a1 : V₁, ∑ a2 : V₁, ∑ c : V₂, ∑ e : V₃,
          if H₁.Adj a1 a2 ∧ u ∈ ({emb1 a1, emb1 a2, emb2 c, emb3 e} : Finset _) ∧
            v ∈ ({emb1 a1, emb1 a2, emb2 c, emb3 e} : Finset _) then Z1 c e else 0 := by
      have h := sum_filter_collapse (α := (V₁ × V₁) × (V₂ × V₃)) u v (1 / (2 * b1 * n ^ 2))
        (fun t => H₁.Adj t.1.1 t.1.2)
        (fun t => {emb1 t.1.1, emb1 t.1.2, emb2 t.2.1, emb3 t.2.2}) (fun t => Z1 t.2.1 t.2.2)
      simpa only [wY1, Fintype.sum_prod_type, and_assoc] using h
    have hsum6 : ∑ Q ∈ Finset.univ.filter (fun Q => u ∈ Q ∧ v ∈ Q), wAll Q =
        (∑ Q ∈ Finset.univ.filter (fun Q => u ∈ Q ∧ v ∈ Q), wP3 Q) +
        (∑ Q ∈ Finset.univ.filter (fun Q => u ∈ Q ∧ v ∈ Q), wP2 Q) +
        (∑ Q ∈ Finset.univ.filter (fun Q => u ∈ Q ∧ v ∈ Q), wP1 Q) +
        (∑ Q ∈ Finset.univ.filter (fun Q => u ∈ Q ∧ v ∈ Q), wY3 Q) +
        (∑ Q ∈ Finset.univ.filter (fun Q => u ∈ Q ∧ v ∈ Q), wY2 Q) +
        (∑ Q ∈ Finset.univ.filter (fun Q => u ∈ Q ∧ v ∈ Q), wY1 Q) := by
      dsimp only [wAll]; simp_rw [Finset.sum_add_distrib]
    -- Symmetry in (u, v) reduces 9 cases to 6!
    have hsymm_uv : ∀ u' v' : V₁ ⊕ V₂ ⊕ V₃,
        ∑ Q ∈ Finset.univ.filter (fun Q => u' ∈ Q ∧ v' ∈ Q), wAll Q =
        ∑ Q ∈ Finset.univ.filter (fun Q => v' ∈ Q ∧ u' ∈ Q), wAll Q := fun u' v' => by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext Q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    -- First prove the 3 cross-edge cases cleanly as local lemmas so symmetry handles the 3 reverses!
    have hcov_12 : ∀ (a : V₁) (c' : V₂),
        ∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb2 c' ∈ Q), wAll Q = 1 := fun a c' => by
      have hsum6' : ∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb2 c' ∈ Q), wAll Q =
          (∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb2 c' ∈ Q), wP3 Q) +
          (∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb2 c' ∈ Q), wP2 Q) +
          (∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb2 c' ∈ Q), wP1 Q) +
          (∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb2 c' ∈ Q), wY3 Q) +
          (∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb2 c' ∈ Q), wY2 Q) +
          (∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb2 c' ∈ Q), wY1 Q) := by
        dsimp only [wAll]; simp_rw [Finset.sum_add_distrib]
      rw [hsum6']
      have cP3 : ∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb2 c' ∈ Q), wP3 Q =
          (P3 / (4 * b1 * b2 * n ^ 2)) * (4 * n ^ 2 * r1 a * r2 c') := by
        have h := sum_filter_collapse (α := (V₁ × V₁) × (V₂ × V₂)) (emb1 a) (emb2 c') (P3 / (4 * b1 * b2 * n ^ 2))
          (fun t => H₁.Adj t.1.1 t.1.2 ∧ H₂.Adj t.2.1 t.2.2)
          (fun t => {emb1 t.1.1, emb1 t.1.2, emb2 t.2.1, emb2 t.2.2}) (fun _ => 1)
        simp only [Fintype.sum_prod_type, and_assoc] at h; dsimp only [wP3]; rw [h]; congr 1
        have h1 := sum_prod_ind (α := V₁ × V₁) (β := V₂ × V₂)
          (fun p => H₁.Adj p.1 p.2 ∧ (a = p.1 ∨ a = p.2))
          (fun q => H₂.Adj q.1 q.2 ∧ (c' = q.1 ∨ c' = q.2)) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
        simp only [Fintype.sum_prod_type, mul_one] at h1
        rw [hsum_deg1 a, hsum_deg2 c'] at h1
        convert h1 using 1
        · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
            Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb2, Sum.inl.injEq, Sum.inr.injEq,
            reduceCtorEq, false_or, or_false]
          congr 1; exact propext (by tauto)
        · ring
      have cP2 : ∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb2 c' ∈ Q), wP2 Q = 0 := by
        have h := sum_filter_collapse (α := (V₁ × V₁) × (V₃ × V₃)) (emb1 a) (emb2 c') (P2 / (4 * b1 * b3 * n ^ 2))
          (fun t => H₁.Adj t.1.1 t.1.2 ∧ H₃.Adj t.2.1 t.2.2)
          (fun t => {emb1 t.1.1, emb1 t.1.2, emb3 t.2.1, emb3 t.2.2}) (fun _ => 1)
        simp only [Fintype.sum_prod_type, and_assoc] at h; dsimp only [wP2]; rw [h]
        have h0 : ∑ a1 : V₁, ∑ a2 : V₁, ∑ e1 : V₃, ∑ e2 : V₃,
            (if H₁.Adj a1 a2 ∧ H₃.Adj e1 e2 ∧ emb1 a ∈ ({emb1 a1, emb1 a2, emb3 e1, emb3 e2} : Finset _) ∧
              emb2 c' ∈ ({emb1 a1, emb1 a2, emb3 e1, emb3 e2} : Finset _) then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [emb1, emb2, emb3]
        rw [h0, mul_zero]
      have cP1 : ∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb2 c' ∈ Q), wP1 Q = 0 := by
        have h := sum_filter_collapse (α := (V₂ × V₂) × (V₃ × V₃)) (emb1 a) (emb2 c') (P1 / (4 * b2 * b3 * n ^ 2))
          (fun t => H₂.Adj t.1.1 t.1.2 ∧ H₃.Adj t.2.1 t.2.2)
          (fun t => {emb2 t.1.1, emb2 t.1.2, emb3 t.2.1, emb3 t.2.2}) (fun _ => 1)
        simp only [Fintype.sum_prod_type, and_assoc] at h; dsimp only [wP1]; rw [h]
        have h0 : ∑ c1 : V₂, ∑ c2 : V₂, ∑ e1 : V₃, ∑ e2 : V₃,
            (if H₂.Adj c1 c2 ∧ H₃.Adj e1 e2 ∧ emb1 a ∈ ({emb2 c1, emb2 c2, emb3 e1, emb3 e2} : Finset _) ∧
              emb2 c' ∈ ({emb2 c1, emb2 c2, emb3 e1, emb3 e2} : Finset _) then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [emb1, emb2, emb3]
        rw [h0, mul_zero]
      have cY3 : ∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb2 c' ∈ Q), wY3 Q =
          (1 / (2 * b3 * n ^ 2)) * (2 * n ^ 2 * b3 * Z3 a c') := by
        have h := sum_filter_collapse (α := (V₁ × V₂) × (V₃ × V₃)) (emb1 a) (emb2 c') (1 / (2 * b3 * n ^ 2))
          (fun t => H₃.Adj t.2.1 t.2.2)
          (fun t => {emb1 t.1.1, emb2 t.1.2, emb3 t.2.1, emb3 t.2.2}) (fun t => Z3 t.1.1 t.1.2)
        simp only [Fintype.sum_prod_type] at h; dsimp only [wY3]; rw [h]; congr 1
        have h1 := sum_prod_ind (α := V₁ × V₂) (β := V₃ × V₃)
          (fun p => a = p.1 ∧ c' = p.2) (fun q => H₃.Adj q.1 q.2) (fun p => Z3 p.1 p.2) (fun _ => (1 : ℝ))
        simp only [Fintype.sum_prod_type, mul_one] at h1
        rw [hsum_E3] at h1
        have hsing : ∑ x : V₁, ∑ y : V₂, (if a = x ∧ c' = y then Z3 x y else 0) = Z3 a c' := by
          rw [Finset.sum_eq_single a]; · simp
          · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsing] at h1
        convert h1 using 1
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb2, emb3, Sum.inl.injEq, Sum.inr.injEq,
            reduceCtorEq, false_or, or_false]
          congr 1; exact propext (by tauto)
        · ring
      have cY2 : ∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb2 c' ∈ Q), wY2 Q =
          (1 / (2 * b2 * n ^ 2)) * (2 * n ^ 2 * r2 c' * X21 a) := by
        have h := sum_filter_collapse (α := (V₁ × V₂) × (V₂ × V₃)) (emb1 a) (emb2 c') (1 / (2 * b2 * n ^ 2))
          (fun t => H₂.Adj t.1.2 t.2.1)
          (fun t => {emb1 t.1.1, emb2 t.1.2, emb2 t.2.1, emb3 t.2.2}) (fun t => Z2 t.1.1 t.2.2)
        simp only [Fintype.sum_prod_type] at h; dsimp only [wY2]; rw [h]; congr 1
        have h1 := sum_prod_ind (α := V₁ × V₃) (β := V₂ × V₂)
          (fun p => a = p.1) (fun q => H₂.Adj q.1 q.2 ∧ (c' = q.1 ∨ c' = q.2)) (fun p => Z2 p.1 p.2) (fun _ => (1 : ℝ))
        simp only [Fintype.sum_prod_type, mul_one] at h1
        rw [hsum_deg2 c'] at h1
        have hsing : ∑ x : V₁, ∑ e : V₃, (if a = x then Z2 x e else 0) = n * X21 a := by
          rw [Finset.sum_eq_single a]; · simp only [↓reduceIte]; exact hmarg_Z2_w a
          · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsing] at h1
        have hreord : (∑ x : V₁, ∑ c1 : V₂, ∑ c2 : V₂, ∑ e : V₃,
            if H₂.Adj c1 c2 ∧ emb1 a ∈ ({emb1 x, emb2 c1, emb2 c2, emb3 e} : Finset _) ∧
              emb2 c' ∈ ({emb1 x, emb2 c1, emb2 c2, emb3 e} : Finset _) then Z2 x e else 0) =
          ∑ x : V₁, ∑ e : V₃, ∑ c1 : V₂, ∑ c2 : V₂,
            if a = x ∧ H₂.Adj c1 c2 ∧ (c' = c1 ∨ c' = c2) then Z2 x e else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          calc ∑ c1 : V₂, ∑ c2 : V₂, ∑ e : V₃, _
              = ∑ c1 : V₂, ∑ e : V₃, ∑ c2 : V₂, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ e : V₃, ∑ c1 : V₂, ∑ c2 : V₂, _ := Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
                simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb2, emb3, Sum.inl.injEq, Sum.inr.injEq,
                  reduceCtorEq, false_or, or_false]
                congr 1; exact propext (by tauto)
        rw [hreord, h1]; ring
      have cY1 : ∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb2 c' ∈ Q), wY1 Q =
          (1 / (2 * b1 * n ^ 2)) * (2 * n ^ 2 * r1 a * X12 c') := by
        have h := sum_filter_collapse (α := (V₁ × V₁) × (V₂ × V₃)) (emb1 a) (emb2 c') (1 / (2 * b1 * n ^ 2))
          (fun t => H₁.Adj t.1.1 t.1.2)
          (fun t => {emb1 t.1.1, emb1 t.1.2, emb2 t.2.1, emb3 t.2.2}) (fun t => Z1 t.2.1 t.2.2)
        simp only [Fintype.sum_prod_type] at h; dsimp only [wY1]; rw [h]; congr 1
        have h1 := sum_prod_ind (α := V₁ × V₁) (β := V₂ × V₃)
          (fun p => H₁.Adj p.1 p.2 ∧ (a = p.1 ∨ a = p.2)) (fun q => c' = q.1) (fun _ => (1 : ℝ)) (fun q => Z1 q.1 q.2)
        simp only [Fintype.sum_prod_type, one_mul] at h1
        rw [hsum_deg1 a] at h1
        have hsing : ∑ y : V₂, ∑ e : V₃, (if c' = y then Z1 y e else 0) = n * X12 c' := by
          rw [Finset.sum_eq_single c']; · simp only [↓reduceIte]; exact hmarg_Z1_w c'
          · intro y _ hy; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsing] at h1
        convert h1 using 1
        · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
            Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun e _ => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb2, emb3, Sum.inl.injEq, Sum.inr.injEq,
            reduceCtorEq, false_or, or_false]
          congr 1; exact propext (by tauto)
        · ring
      rw [cP3, cP2, cP1, cY3, cY2, cY1]
      dsimp only [Z3, τ1, τ2]; field_simp [ne_of_gt hb1_pos, ne_of_gt hb2_pos, ne_of_gt hb3_pos, ne_of_gt hn_pos]; ring
    have hcov_13 : ∀ (a : V₁) (e' : V₃),
        ∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb3 e' ∈ Q), wAll Q = 1 := fun a e' => by
      have hsum6' : ∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb3 e' ∈ Q), wAll Q =
          (∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb3 e' ∈ Q), wP3 Q) +
          (∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb3 e' ∈ Q), wP2 Q) +
          (∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb3 e' ∈ Q), wP1 Q) +
          (∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb3 e' ∈ Q), wY3 Q) +
          (∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb3 e' ∈ Q), wY2 Q) +
          (∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb3 e' ∈ Q), wY1 Q) := by
        dsimp only [wAll]; simp_rw [Finset.sum_add_distrib]
      rw [hsum6']
      have cP3 : ∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb3 e' ∈ Q), wP3 Q = 0 := by
        have h := sum_filter_collapse (α := (V₁ × V₁) × (V₂ × V₂)) (emb1 a) (emb3 e') (P3 / (4 * b1 * b2 * n ^ 2))
          (fun t => H₁.Adj t.1.1 t.1.2 ∧ H₂.Adj t.2.1 t.2.2)
          (fun t => {emb1 t.1.1, emb1 t.1.2, emb2 t.2.1, emb2 t.2.2}) (fun _ => 1)
        simp only [Fintype.sum_prod_type, and_assoc] at h; dsimp only [wP3]; rw [h]
        have h0 : ∑ a1 : V₁, ∑ a2 : V₁, ∑ c1 : V₂, ∑ c2 : V₂,
            (if H₁.Adj a1 a2 ∧ H₂.Adj c1 c2 ∧ emb1 a ∈ ({emb1 a1, emb1 a2, emb2 c1, emb2 c2} : Finset _) ∧
              emb3 e' ∈ ({emb1 a1, emb1 a2, emb2 c1, emb2 c2} : Finset _) then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [emb1, emb2, emb3]
        rw [h0, mul_zero]
      have cP2 : ∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb3 e' ∈ Q), wP2 Q =
          (P2 / (4 * b1 * b3 * n ^ 2)) * (4 * n ^ 2 * r1 a * r3 e') := by
        have h := sum_filter_collapse (α := (V₁ × V₁) × (V₃ × V₃)) (emb1 a) (emb3 e') (P2 / (4 * b1 * b3 * n ^ 2))
          (fun t => H₁.Adj t.1.1 t.1.2 ∧ H₃.Adj t.2.1 t.2.2)
          (fun t => {emb1 t.1.1, emb1 t.1.2, emb3 t.2.1, emb3 t.2.2}) (fun _ => 1)
        simp only [Fintype.sum_prod_type, and_assoc] at h; dsimp only [wP2]; rw [h]; congr 1
        have h1 := sum_prod_ind (α := V₁ × V₁) (β := V₃ × V₃)
          (fun p => H₁.Adj p.1 p.2 ∧ (a = p.1 ∨ a = p.2))
          (fun q => H₃.Adj q.1 q.2 ∧ (e' = q.1 ∨ e' = q.2)) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
        simp only [Fintype.sum_prod_type, mul_one] at h1
        rw [hsum_deg1 a, hsum_deg3 e'] at h1
        convert h1 using 1
        · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
            Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb3, Sum.inl.injEq, Sum.inr.injEq,
            reduceCtorEq, false_or, or_false]
          congr 1; exact propext (by tauto)
        · ring
      have cP1 : ∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb3 e' ∈ Q), wP1 Q = 0 := by
        have h := sum_filter_collapse (α := (V₂ × V₂) × (V₃ × V₃)) (emb1 a) (emb3 e') (P1 / (4 * b2 * b3 * n ^ 2))
          (fun t => H₂.Adj t.1.1 t.1.2 ∧ H₃.Adj t.2.1 t.2.2)
          (fun t => {emb2 t.1.1, emb2 t.1.2, emb3 t.2.1, emb3 t.2.2}) (fun _ => 1)
        simp only [Fintype.sum_prod_type, and_assoc] at h; dsimp only [wP1]; rw [h]
        have h0 : ∑ c1 : V₂, ∑ c2 : V₂, ∑ e1 : V₃, ∑ e2 : V₃,
            (if H₂.Adj c1 c2 ∧ H₃.Adj e1 e2 ∧ emb1 a ∈ ({emb2 c1, emb2 c2, emb3 e1, emb3 e2} : Finset _) ∧
              emb3 e' ∈ ({emb2 c1, emb2 c2, emb3 e1, emb3 e2} : Finset _) then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [emb1, emb2, emb3]
        rw [h0, mul_zero]
      have cY3 : ∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb3 e' ∈ Q), wY3 Q =
          (1 / (2 * b3 * n ^ 2)) * (2 * n ^ 2 * r3 e' * X31 a) := by
        have h := sum_filter_collapse (α := (V₁ × V₂) × (V₃ × V₃)) (emb1 a) (emb3 e') (1 / (2 * b3 * n ^ 2))
          (fun t => H₃.Adj t.2.1 t.2.2)
          (fun t => {emb1 t.1.1, emb2 t.1.2, emb3 t.2.1, emb3 t.2.2}) (fun t => Z3 t.1.1 t.1.2)
        simp only [Fintype.sum_prod_type] at h; dsimp only [wY3]; rw [h]; congr 1
        have h1 := sum_prod_ind (α := V₁ × V₂) (β := V₃ × V₃)
          (fun p => a = p.1) (fun q => H₃.Adj q.1 q.2 ∧ (e' = q.1 ∨ e' = q.2)) (fun p => Z3 p.1 p.2) (fun _ => (1 : ℝ))
        simp only [Fintype.sum_prod_type, mul_one] at h1
        rw [hsum_deg3 e'] at h1
        have hsing : ∑ x : V₁, ∑ y : V₂, (if a = x then Z3 x y else 0) = n * X31 a := by
          rw [Finset.sum_eq_single a]; · simp only [↓reduceIte]; exact hmarg_Z3_w a
          · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsing] at h1
        convert h1 using 1
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb2, emb3, Sum.inl.injEq, Sum.inr.injEq,
            reduceCtorEq, false_or, or_false]
          congr 1; exact propext (by tauto)
        · ring
      have cY2 : ∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb3 e' ∈ Q), wY2 Q =
          (1 / (2 * b2 * n ^ 2)) * (2 * n ^ 2 * b2 * Z2 a e') := by
        have h := sum_filter_collapse (α := (V₁ × V₂) × (V₂ × V₃)) (emb1 a) (emb3 e') (1 / (2 * b2 * n ^ 2))
          (fun t => H₂.Adj t.1.2 t.2.1)
          (fun t => {emb1 t.1.1, emb2 t.1.2, emb2 t.2.1, emb3 t.2.2}) (fun t => Z2 t.1.1 t.2.2)
        simp only [Fintype.sum_prod_type] at h; dsimp only [wY2]; rw [h]; congr 1
        have h1 := sum_prod_ind (α := V₁ × V₃) (β := V₂ × V₂)
          (fun p => a = p.1 ∧ e' = p.2) (fun q => H₂.Adj q.1 q.2) (fun p => Z2 p.1 p.2) (fun _ => (1 : ℝ))
        simp only [Fintype.sum_prod_type, mul_one] at h1
        rw [hsum_E2] at h1
        have hsing : ∑ x : V₁, ∑ z : V₃, (if a = x ∧ e' = z then Z2 x z else 0) = Z2 a e' := by
          rw [Finset.sum_eq_single a]; · simp
          · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsing] at h1
        have hreord : (∑ x : V₁, ∑ c1 : V₂, ∑ c2 : V₂, ∑ z : V₃,
            if H₂.Adj c1 c2 ∧ emb1 a ∈ ({emb1 x, emb2 c1, emb2 c2, emb3 z} : Finset _) ∧
              emb3 e' ∈ ({emb1 x, emb2 c1, emb2 c2, emb3 z} : Finset _) then Z2 x z else 0) =
          ∑ x : V₁, ∑ z : V₃, ∑ c1 : V₂, ∑ c2 : V₂,
            if (a = x ∧ e' = z) ∧ H₂.Adj c1 c2 then Z2 x z else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          calc ∑ c1 : V₂, ∑ c2 : V₂, ∑ z : V₃, _
              = ∑ c1 : V₂, ∑ z : V₃, ∑ c2 : V₂, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ z : V₃, ∑ c1 : V₂, ∑ c2 : V₂, _ := Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
                simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb2, emb3, Sum.inl.injEq, Sum.inr.injEq,
                  reduceCtorEq, false_or, or_false]
                congr 1; exact propext (by tauto)
        rw [hreord, h1]; ring
      have cY1 : ∑ Q ∈ Finset.univ.filter (fun Q => emb1 a ∈ Q ∧ emb3 e' ∈ Q), wY1 Q =
          (1 / (2 * b1 * n ^ 2)) * (2 * n ^ 2 * r1 a * X13 e') := by
        have h := sum_filter_collapse (α := (V₁ × V₁) × (V₂ × V₃)) (emb1 a) (emb3 e') (1 / (2 * b1 * n ^ 2))
          (fun t => H₁.Adj t.1.1 t.1.2)
          (fun t => {emb1 t.1.1, emb1 t.1.2, emb2 t.2.1, emb3 t.2.2}) (fun t => Z1 t.2.1 t.2.2)
        simp only [Fintype.sum_prod_type] at h; dsimp only [wY1]; rw [h]; congr 1
        have h1 := sum_prod_ind (α := V₁ × V₁) (β := V₂ × V₃)
          (fun p => H₁.Adj p.1 p.2 ∧ (a = p.1 ∨ a = p.2)) (fun q => e' = q.2) (fun _ => (1 : ℝ)) (fun q => Z1 q.1 q.2)
        simp only [Fintype.sum_prod_type, one_mul] at h1
        rw [hsum_deg1 a] at h1
        have hsing : ∑ y : V₂, ∑ z : V₃, (if e' = z then Z1 y z else 0) = n * X13 e' := by
          rw [Finset.sum_comm, Finset.sum_eq_single e']; · simp only [↓reduceIte]; exact hmarg_Z1_v e'
          · intro z _ hz; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hz]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsing] at h1
        convert h1 using 1
        · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
            Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb2, emb3, Sum.inl.injEq, Sum.inr.injEq,
            reduceCtorEq, false_or, or_false]
          congr 1; exact propext (by tauto)
        · ring
      rw [cP3, cP2, cP1, cY3, cY2, cY1]
      dsimp only [Z2, τ1, τ3]; field_simp [ne_of_gt hb1_pos, ne_of_gt hb2_pos, ne_of_gt hb3_pos, ne_of_gt hn_pos]; ring
    have hcov_23 : ∀ (c : V₂) (e' : V₃),
        ∑ Q ∈ Finset.univ.filter (fun Q => emb2 c ∈ Q ∧ emb3 e' ∈ Q), wAll Q = 1 := fun c e' => by
      have hsum6' : ∑ Q ∈ Finset.univ.filter (fun Q => emb2 c ∈ Q ∧ emb3 e' ∈ Q), wAll Q =
          (∑ Q ∈ Finset.univ.filter (fun Q => emb2 c ∈ Q ∧ emb3 e' ∈ Q), wP3 Q) +
          (∑ Q ∈ Finset.univ.filter (fun Q => emb2 c ∈ Q ∧ emb3 e' ∈ Q), wP2 Q) +
          (∑ Q ∈ Finset.univ.filter (fun Q => emb2 c ∈ Q ∧ emb3 e' ∈ Q), wP1 Q) +
          (∑ Q ∈ Finset.univ.filter (fun Q => emb2 c ∈ Q ∧ emb3 e' ∈ Q), wY3 Q) +
          (∑ Q ∈ Finset.univ.filter (fun Q => emb2 c ∈ Q ∧ emb3 e' ∈ Q), wY2 Q) +
          (∑ Q ∈ Finset.univ.filter (fun Q => emb2 c ∈ Q ∧ emb3 e' ∈ Q), wY1 Q) := by
        dsimp only [wAll]; simp_rw [Finset.sum_add_distrib]
      rw [hsum6']
      have cP3 : ∑ Q ∈ Finset.univ.filter (fun Q => emb2 c ∈ Q ∧ emb3 e' ∈ Q), wP3 Q = 0 := by
        have h := sum_filter_collapse (α := (V₁ × V₁) × (V₂ × V₂)) (emb2 c) (emb3 e') (P3 / (4 * b1 * b2 * n ^ 2))
          (fun t => H₁.Adj t.1.1 t.1.2 ∧ H₂.Adj t.2.1 t.2.2)
          (fun t => {emb1 t.1.1, emb1 t.1.2, emb2 t.2.1, emb2 t.2.2}) (fun _ => 1)
        simp only [Fintype.sum_prod_type, and_assoc] at h; dsimp only [wP3]; rw [h]
        have h0 : ∑ a1 : V₁, ∑ a2 : V₁, ∑ c1 : V₂, ∑ c2 : V₂,
            (if H₁.Adj a1 a2 ∧ H₂.Adj c1 c2 ∧ emb2 c ∈ ({emb1 a1, emb1 a2, emb2 c1, emb2 c2} : Finset _) ∧
              emb3 e' ∈ ({emb1 a1, emb1 a2, emb2 c1, emb2 c2} : Finset _) then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [emb1, emb2, emb3]
        rw [h0, mul_zero]
      have cP2 : ∑ Q ∈ Finset.univ.filter (fun Q => emb2 c ∈ Q ∧ emb3 e' ∈ Q), wP2 Q = 0 := by
        have h := sum_filter_collapse (α := (V₁ × V₁) × (V₃ × V₃)) (emb2 c) (emb3 e') (P2 / (4 * b1 * b3 * n ^ 2))
          (fun t => H₁.Adj t.1.1 t.1.2 ∧ H₃.Adj t.2.1 t.2.2)
          (fun t => {emb1 t.1.1, emb1 t.1.2, emb3 t.2.1, emb3 t.2.2}) (fun _ => 1)
        simp only [Fintype.sum_prod_type, and_assoc] at h; dsimp only [wP2]; rw [h]
        have h0 : ∑ a1 : V₁, ∑ a2 : V₁, ∑ e1 : V₃, ∑ e2 : V₃,
            (if H₁.Adj a1 a2 ∧ H₃.Adj e1 e2 ∧ emb2 c ∈ ({emb1 a1, emb1 a2, emb3 e1, emb3 e2} : Finset _) ∧
              emb3 e' ∈ ({emb1 a1, emb1 a2, emb3 e1, emb3 e2} : Finset _) then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [emb1, emb2, emb3]
        rw [h0, mul_zero]
      have cP1 : ∑ Q ∈ Finset.univ.filter (fun Q => emb2 c ∈ Q ∧ emb3 e' ∈ Q), wP1 Q =
          (P1 / (4 * b2 * b3 * n ^ 2)) * (4 * n ^ 2 * r2 c * r3 e') := by
        have h := sum_filter_collapse (α := (V₂ × V₂) × (V₃ × V₃)) (emb2 c) (emb3 e') (P1 / (4 * b2 * b3 * n ^ 2))
          (fun t => H₂.Adj t.1.1 t.1.2 ∧ H₃.Adj t.2.1 t.2.2)
          (fun t => {emb2 t.1.1, emb2 t.1.2, emb3 t.2.1, emb3 t.2.2}) (fun _ => 1)
        simp only [Fintype.sum_prod_type, and_assoc] at h; dsimp only [wP1]; rw [h]; congr 1
        have h1 := sum_prod_ind (α := V₂ × V₂) (β := V₃ × V₃)
          (fun p => H₂.Adj p.1 p.2 ∧ (c = p.1 ∨ c = p.2))
          (fun q => H₃.Adj q.1 q.2 ∧ (e' = q.1 ∨ e' = q.2)) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
        simp only [Fintype.sum_prod_type, mul_one] at h1
        rw [hsum_deg2 c, hsum_deg3 e'] at h1
        convert h1 using 1
        · refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ =>
            Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, emb2, emb3, Sum.inl.injEq, Sum.inr.injEq,
            reduceCtorEq, false_or, or_false]
          congr 1; exact propext (by tauto)
        · ring
      have cY3 : ∑ Q ∈ Finset.univ.filter (fun Q => emb2 c ∈ Q ∧ emb3 e' ∈ Q), wY3 Q =
          (1 / (2 * b3 * n ^ 2)) * (2 * n ^ 2 * r3 e' * X32 c) := by
        have h := sum_filter_collapse (α := (V₁ × V₂) × (V₃ × V₃)) (emb2 c) (emb3 e') (1 / (2 * b3 * n ^ 2))
          (fun t => H₃.Adj t.2.1 t.2.2)
          (fun t => {emb1 t.1.1, emb2 t.1.2, emb3 t.2.1, emb3 t.2.2}) (fun t => Z3 t.1.1 t.1.2)
        simp only [Fintype.sum_prod_type] at h; dsimp only [wY3]; rw [h]; congr 1
        have h1 := sum_prod_ind (α := V₁ × V₂) (β := V₃ × V₃)
          (fun p => c = p.2) (fun q => H₃.Adj q.1 q.2 ∧ (e' = q.1 ∨ e' = q.2)) (fun p => Z3 p.1 p.2) (fun _ => (1 : ℝ))
        simp only [Fintype.sum_prod_type, mul_one] at h1
        rw [hsum_deg3 e'] at h1
        have hsing : ∑ x : V₁, ∑ y : V₂, (if c = y then Z3 x y else 0) = n * X32 c := by
          rw [Finset.sum_comm, Finset.sum_eq_single c]; · simp only [↓reduceIte]; exact hmarg_Z3_v c
          · intro y _ hy; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsing] at h1
        convert h1 using 1
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb2, emb3, Sum.inl.injEq, Sum.inr.injEq,
            reduceCtorEq, false_or, or_false]
          congr 1; exact propext (by tauto)
        · ring
      have cY2 : ∑ Q ∈ Finset.univ.filter (fun Q => emb2 c ∈ Q ∧ emb3 e' ∈ Q), wY2 Q =
          (1 / (2 * b2 * n ^ 2)) * (2 * n ^ 2 * r2 c * X23 e') := by
        have h := sum_filter_collapse (α := (V₁ × V₂) × (V₂ × V₃)) (emb2 c) (emb3 e') (1 / (2 * b2 * n ^ 2))
          (fun t => H₂.Adj t.1.2 t.2.1)
          (fun t => {emb1 t.1.1, emb2 t.1.2, emb2 t.2.1, emb3 t.2.2}) (fun t => Z2 t.1.1 t.2.2)
        simp only [Fintype.sum_prod_type] at h; dsimp only [wY2]; rw [h]; congr 1
        have h1 := sum_prod_ind (α := V₁ × V₃) (β := V₂ × V₂)
          (fun p => e' = p.2) (fun q => H₂.Adj q.1 q.2 ∧ (c = q.1 ∨ c = q.2)) (fun p => Z2 p.1 p.2) (fun _ => (1 : ℝ))
        simp only [Fintype.sum_prod_type, mul_one] at h1
        rw [hsum_deg2 c] at h1
        have hsing : ∑ x : V₁, ∑ z : V₃, (if e' = z then Z2 x z else 0) = n * X23 e' := by
          rw [Finset.sum_comm, Finset.sum_eq_single e']; · simp only [↓reduceIte]; exact hmarg_Z2_v e'
          · intro z _ hz; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hz]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsing] at h1
        have hreord : (∑ x : V₁, ∑ c1 : V₂, ∑ c2 : V₂, ∑ z : V₃,
            if H₂.Adj c1 c2 ∧ emb2 c ∈ ({emb1 x, emb2 c1, emb2 c2, emb3 z} : Finset _) ∧
              emb3 e' ∈ ({emb1 x, emb2 c1, emb2 c2, emb3 z} : Finset _) then Z2 x z else 0) =
          ∑ x : V₁, ∑ z : V₃, ∑ c1 : V₂, ∑ c2 : V₂,
            if e' = z ∧ H₂.Adj c1 c2 ∧ (c = c1 ∨ c = c2) then Z2 x z else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          calc ∑ c1 : V₂, ∑ c2 : V₂, ∑ z : V₃, _
              = ∑ c1 : V₂, ∑ z : V₃, ∑ c2 : V₂, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ z : V₃, ∑ c1 : V₂, ∑ c2 : V₂, _ := Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
                simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb2, emb3, Sum.inl.injEq, Sum.inr.injEq,
                  reduceCtorEq, false_or, or_false]
                congr 1; exact propext (by tauto)
        rw [hreord, h1]; ring
      have cY1 : ∑ Q ∈ Finset.univ.filter (fun Q => emb2 c ∈ Q ∧ emb3 e' ∈ Q), wY1 Q =
          (1 / (2 * b1 * n ^ 2)) * (2 * n ^ 2 * b1 * Z1 c e') := by
        have h := sum_filter_collapse (α := (V₁ × V₁) × (V₂ × V₃)) (emb2 c) (emb3 e') (1 / (2 * b1 * n ^ 2))
          (fun t => H₁.Adj t.1.1 t.1.2)
          (fun t => {emb1 t.1.1, emb1 t.1.2, emb2 t.2.1, emb3 t.2.2}) (fun t => Z1 t.2.1 t.2.2)
        simp only [Fintype.sum_prod_type] at h; dsimp only [wY1]; rw [h]; congr 1
        have h1 := sum_prod_ind (α := V₁ × V₁) (β := V₂ × V₃)
          (fun p => H₁.Adj p.1 p.2) (fun q => c = q.1 ∧ e' = q.2) (fun _ => (1 : ℝ)) (fun q => Z1 q.1 q.2)
        simp only [Fintype.sum_prod_type, one_mul] at h1
        rw [hsum_E1] at h1
        have hsing : ∑ y : V₂, ∑ z : V₃, (if c = y ∧ e' = z then Z1 y z else 0) = Z1 c e' := by
          rw [Finset.sum_eq_single c]; · simp
          · intro y _ hy; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsing] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
          Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb2, emb3, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, false_or, or_false]
      rw [cP3, cP2, cP1, cY3, cY2, cY1]
      dsimp only [Z1, τ2, τ3]; field_simp [ne_of_gt hb1_pos, ne_of_gt hb2_pos, ne_of_gt hb3_pos, ne_of_gt hn_pos]; ring
    -- Case analysis on (u, v) using hcov_12, hcov_13, hcov_23 and symmetry!
    rcases u with a | (c | e) <;> rcases v with a' | (c' | e')
    · -- Case (V₁, V₁): internal edge of H₁ → load = (P3 + P2 + Y1) / b1 = 1!
      have hadj : H₁.Adj a a' := huv
      have hne : a ≠ a' := H₁.ne_of_adj hadj
      rw [hsum6, hcP3, hcP2, hcP1, hcY3, hcY2, hcY1]
      have hP3_val : ∑ a1 : V₁, ∑ a2 : V₁, ∑ c1 : V₂, ∑ c2 : V₂,
          (if H₁.Adj a1 a2 ∧ H₂.Adj c1 c2 ∧
            emb1 a ∈ ({emb1 a1, emb1 a2, emb2 c1, emb2 c2} : Finset _) ∧
            emb1 a' ∈ ({emb1 a1, emb1 a2, emb2 c1, emb2 c2} : Finset _) then (1 : ℝ) else 0) = 4 * n ^ 2 * b2 := by
        have h1 := sum_prod_ind (α := V₁ × V₁) (β := V₂ × V₂)
          (fun p => H₁.Adj p.1 p.2 ∧ (a = p.1 ∨ a = p.2) ∧ (a' = p.1 ∨ a' = p.2))
          (fun q => H₂.Adj q.1 q.2) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
        simp only [Fintype.sum_prod_type, mul_one] at h1
        rw [sum_adj_pair_count H₁ a a' hadj, hsum_E2] at h1
        convert h1 using 1
        · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
            Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb2, Sum.inl.injEq, reduceCtorEq, or_false]
          congr 1; exact propext (by tauto)
        · ring
      have hP2_val : ∑ a1 : V₁, ∑ a2 : V₁, ∑ e1 : V₃, ∑ e2 : V₃,
          (if H₁.Adj a1 a2 ∧ H₃.Adj e1 e2 ∧
            emb1 a ∈ ({emb1 a1, emb1 a2, emb3 e1, emb3 e2} : Finset _) ∧
            emb1 a' ∈ ({emb1 a1, emb1 a2, emb3 e1, emb3 e2} : Finset _) then (1 : ℝ) else 0) = 4 * n ^ 2 * b3 := by
        have h1 := sum_prod_ind (α := V₁ × V₁) (β := V₃ × V₃)
          (fun p => H₁.Adj p.1 p.2 ∧ (a = p.1 ∨ a = p.2) ∧ (a' = p.1 ∨ a' = p.2))
          (fun q => H₃.Adj q.1 q.2) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
        simp only [Fintype.sum_prod_type, mul_one] at h1
        rw [sum_adj_pair_count H₁ a a' hadj, hsum_E3] at h1
        convert h1 using 1
        · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
            Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb3, Sum.inl.injEq, reduceCtorEq, or_false]
          congr 1; exact propext (by tauto)
        · ring
      have hP1_val : ∑ c1 : V₂, ∑ c2 : V₂, ∑ e1 : V₃, ∑ e2 : V₃,
          (if H₂.Adj c1 c2 ∧ H₃.Adj e1 e2 ∧
            emb1 a ∈ ({emb2 c1, emb2 c2, emb3 e1, emb3 e2} : Finset _) ∧
            emb1 a' ∈ ({emb2 c1, emb2 c2, emb3 e1, emb3 e2} : Finset _) then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [emb1, emb2, emb3]
      have hY3_val : ∑ x : V₁, ∑ c : V₂, ∑ e1 : V₃, ∑ e2 : V₃,
          (if H₃.Adj e1 e2 ∧
            emb1 a ∈ ({emb1 x, emb2 c, emb3 e1, emb3 e2} : Finset _) ∧
            emb1 a' ∈ ({emb1 x, emb2 c, emb3 e1, emb3 e2} : Finset _) then Z3 x c else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by
            simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb2, emb3, Sum.inl.injEq, reduceCtorEq, or_false]
            split_ifs with hc
            · exact absurd (hc.2.1.trans hc.2.2.symm) hne
            · rfl
      have hY2_val : ∑ x : V₁, ∑ c1 : V₂, ∑ c2 : V₂, ∑ e : V₃,
          (if H₂.Adj c1 c2 ∧
            emb1 a ∈ ({emb1 x, emb2 c1, emb2 c2, emb3 e} : Finset _) ∧
            emb1 a' ∈ ({emb1 x, emb2 c1, emb2 c2, emb3 e} : Finset _) then Z2 x e else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by
            simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb2, emb3, Sum.inl.injEq, reduceCtorEq, or_false]
            split_ifs with hc
            · exact absurd (hc.2.1.trans hc.2.2.symm) hne
            · rfl
      have hY1_val : ∑ a1 : V₁, ∑ a2 : V₁, ∑ c : V₂, ∑ e : V₃,
          (if H₁.Adj a1 a2 ∧
            emb1 a ∈ ({emb1 a1, emb1 a2, emb2 c, emb3 e} : Finset _) ∧
            emb1 a' ∈ ({emb1 a1, emb1 a2, emb2 c, emb3 e} : Finset _) then Z1 c e else 0) = 2 * n ^ 2 * Y1 := by
        have h1 := sum_prod_ind (α := V₁ × V₁) (β := V₂ × V₃)
          (fun p => H₁.Adj p.1 p.2 ∧ (a = p.1 ∨ a = p.2) ∧ (a' = p.1 ∨ a' = p.2))
          (fun _ => True) (fun _ => (1 : ℝ)) (fun q => Z1 q.1 q.2)
        simp only [Fintype.sum_prod_type, one_mul, ↓reduceIte, and_true] at h1
        rw [sum_adj_pair_count H₁ a a' hadj, htot_Z1] at h1
        have hgoal : (2 : ℝ) * (n ^ 2 * Y1) = 2 * n ^ 2 * Y1 := by ring
        rw [← hgoal, ← h1]
        refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb2, emb3, Sum.inl.injEq, reduceCtorEq, or_false]
      rw [hP3_val, hP2_val, hP1_val, hY3_val, hY2_val, hY1_val]
      dsimp only [Y1]; field_simp [ne_of_gt hb1_pos, ne_of_gt hb2_pos, ne_of_gt hb3_pos, ne_of_gt hn_pos]; ring
    · exact hcov_12 a c'
    · exact hcov_13 a e'
    · rw [hsymm_uv]; exact hcov_12 a' c
    · -- Case (V₂, V₂): internal edge of H₂ → load = (P3 + P1 + Y2) / b2 = 1!
      have hadj : H₂.Adj c c' := huv
      have hne : c ≠ c' := H₂.ne_of_adj hadj
      rw [hsum6, hcP3, hcP2, hcP1, hcY3, hcY2, hcY1]
      have hP3_val : ∑ a1 : V₁, ∑ a2 : V₁, ∑ c1 : V₂, ∑ c2 : V₂,
          (if H₁.Adj a1 a2 ∧ H₂.Adj c1 c2 ∧
            emb2 c ∈ ({emb1 a1, emb1 a2, emb2 c1, emb2 c2} : Finset _) ∧
            emb2 c' ∈ ({emb1 a1, emb1 a2, emb2 c1, emb2 c2} : Finset _) then (1 : ℝ) else 0) = 4 * n ^ 2 * b1 := by
        have h1 := sum_prod_ind (α := V₁ × V₁) (β := V₂ × V₂)
          (fun p => H₁.Adj p.1 p.2)
          (fun q => H₂.Adj q.1 q.2 ∧ (c = q.1 ∨ c = q.2) ∧ (c' = q.1 ∨ c' = q.2)) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
        simp only [Fintype.sum_prod_type, mul_one] at h1
        rw [hsum_E1, sum_adj_pair_count H₂ c c' hadj] at h1
        have hgoal : (2 * n ^ 2 * b1) * 2 = 4 * n ^ 2 * b1 := by ring
        rw [← hgoal, ← h1]
        refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
          Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb2, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, false_or]
      have hP2_val : ∑ a1 : V₁, ∑ a2 : V₁, ∑ e1 : V₃, ∑ e2 : V₃,
          (if H₁.Adj a1 a2 ∧ H₃.Adj e1 e2 ∧
            emb2 c ∈ ({emb1 a1, emb1 a2, emb3 e1, emb3 e2} : Finset _) ∧
            emb2 c' ∈ ({emb1 a1, emb1 a2, emb3 e1, emb3 e2} : Finset _) then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [emb1, emb2, emb3]
      have hP1_val : ∑ c1 : V₂, ∑ c2 : V₂, ∑ e1 : V₃, ∑ e2 : V₃,
          (if H₂.Adj c1 c2 ∧ H₃.Adj e1 e2 ∧
            emb2 c ∈ ({emb2 c1, emb2 c2, emb3 e1, emb3 e2} : Finset _) ∧
            emb2 c' ∈ ({emb2 c1, emb2 c2, emb3 e1, emb3 e2} : Finset _) then (1 : ℝ) else 0) = 4 * n ^ 2 * b3 := by
        have h1 := sum_prod_ind (α := V₂ × V₂) (β := V₃ × V₃)
          (fun p => H₂.Adj p.1 p.2 ∧ (c = p.1 ∨ c = p.2) ∧ (c' = p.1 ∨ c' = p.2))
          (fun q => H₃.Adj q.1 q.2) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
        simp only [Fintype.sum_prod_type, mul_one] at h1
        rw [sum_adj_pair_count H₂ c c' hadj, hsum_E3] at h1
        have hgoal : (2 : ℝ) * (2 * n ^ 2 * b3) = 4 * n ^ 2 * b3 := by ring
        rw [← hgoal, ← h1]
        refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ =>
          Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, emb2, emb3, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, or_false]
        congr 1; exact propext (by tauto)
      have hY3_val : ∑ x : V₁, ∑ y : V₂, ∑ e1 : V₃, ∑ e2 : V₃,
          (if H₃.Adj e1 e2 ∧
            emb2 c ∈ ({emb1 x, emb2 y, emb3 e1, emb3 e2} : Finset _) ∧
            emb2 c' ∈ ({emb1 x, emb2 y, emb3 e1, emb3 e2} : Finset _) then Z3 x y else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by
            simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb2, emb3, Sum.inl.injEq, Sum.inr.injEq,
              reduceCtorEq, false_or, or_false]
            split_ifs with hc
            · exact absurd (hc.2.1.trans hc.2.2.symm) hne
            · rfl
      have hY2_val : ∑ x : V₁, ∑ c1 : V₂, ∑ c2 : V₂, ∑ z : V₃,
          (if H₂.Adj c1 c2 ∧
            emb2 c ∈ ({emb1 x, emb2 c1, emb2 c2, emb3 z} : Finset _) ∧
            emb2 c' ∈ ({emb1 x, emb2 c1, emb2 c2, emb3 z} : Finset _) then Z2 x z else 0) = 2 * n ^ 2 * Y2 := by
        have h1 := sum_prod_ind (α := V₁ × V₃) (β := V₂ × V₂)
          (fun _ => True)
          (fun q => H₂.Adj q.1 q.2 ∧ (c = q.1 ∨ c = q.2) ∧ (c' = q.1 ∨ c' = q.2))
          (fun p => Z2 p.1 p.2) (fun _ => (1 : ℝ))
        simp only [Fintype.sum_prod_type, mul_one, ↓reduceIte, true_and] at h1
        rw [htot_Z2, sum_adj_pair_count H₂ c c' hadj] at h1
        have hreord : (∑ x : V₁, ∑ c1 : V₂, ∑ c2 : V₂, ∑ z : V₃,
            if H₂.Adj c1 c2 ∧ emb2 c ∈ ({emb1 x, emb2 c1, emb2 c2, emb3 z} : Finset _) ∧
              emb2 c' ∈ ({emb1 x, emb2 c1, emb2 c2, emb3 z} : Finset _) then Z2 x z else 0) =
          ∑ x : V₁, ∑ z : V₃, ∑ c1 : V₂, ∑ c2 : V₂,
            if H₂.Adj c1 c2 ∧ (c = c1 ∨ c = c2) ∧ (c' = c1 ∨ c' = c2) then Z2 x z else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          calc ∑ c1 : V₂, ∑ c2 : V₂, ∑ z : V₃, _
              = ∑ c1 : V₂, ∑ z : V₃, ∑ c2 : V₂, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ z : V₃, ∑ c1 : V₂, ∑ c2 : V₂, _ := Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
                simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb2, emb3, Sum.inl.injEq, Sum.inr.injEq,
                  reduceCtorEq, false_or, or_false]
        rw [hreord, h1]; ring
      have hY1_val : ∑ a1 : V₁, ∑ a2 : V₁, ∑ y : V₂, ∑ z : V₃,
          (if H₁.Adj a1 a2 ∧
            emb2 c ∈ ({emb1 a1, emb1 a2, emb2 y, emb3 z} : Finset _) ∧
            emb2 c' ∈ ({emb1 a1, emb1 a2, emb2 y, emb3 z} : Finset _) then Z1 y z else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun y _ =>
          Finset.sum_eq_zero fun _ _ => by
            simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb2, emb3, Sum.inl.injEq, Sum.inr.injEq,
              reduceCtorEq, false_or, or_false]
            split_ifs with hc
            · exact absurd (hc.2.1.trans hc.2.2.symm) hne
            · rfl
      rw [hP3_val, hP2_val, hP1_val, hY3_val, hY2_val, hY1_val]
      dsimp only [Y2]; field_simp [ne_of_gt hb1_pos, ne_of_gt hb2_pos, ne_of_gt hb3_pos, ne_of_gt hn_pos]; ring
    · exact hcov_23 c e'
    · rw [hsymm_uv]; exact hcov_13 a' e
    · rw [hsymm_uv]; exact hcov_23 c' e
    · -- Case (V₃, V₃): internal edge of H₃ → load = (P2 + P1 + Y3) / b3 = 1!
      have hadj : H₃.Adj e e' := huv
      have hne : e ≠ e' := H₃.ne_of_adj hadj
      rw [hsum6, hcP3, hcP2, hcP1, hcY3, hcY2, hcY1]
      have hP3_val : ∑ a1 : V₁, ∑ a2 : V₁, ∑ c1 : V₂, ∑ c2 : V₂,
          (if H₁.Adj a1 a2 ∧ H₂.Adj c1 c2 ∧
            emb3 e ∈ ({emb1 a1, emb1 a2, emb2 c1, emb2 c2} : Finset _) ∧
            emb3 e' ∈ ({emb1 a1, emb1 a2, emb2 c1, emb2 c2} : Finset _) then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [emb1, emb2, emb3]
      have hP2_val : ∑ a1 : V₁, ∑ a2 : V₁, ∑ e1 : V₃, ∑ e2 : V₃,
          (if H₁.Adj a1 a2 ∧ H₃.Adj e1 e2 ∧
            emb3 e ∈ ({emb1 a1, emb1 a2, emb3 e1, emb3 e2} : Finset _) ∧
            emb3 e' ∈ ({emb1 a1, emb1 a2, emb3 e1, emb3 e2} : Finset _) then (1 : ℝ) else 0) = 4 * n ^ 2 * b1 := by
        have h1 := sum_prod_ind (α := V₁ × V₁) (β := V₃ × V₃)
          (fun p => H₁.Adj p.1 p.2)
          (fun q => H₃.Adj q.1 q.2 ∧ (e = q.1 ∨ e = q.2) ∧ (e' = q.1 ∨ e' = q.2)) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
        simp only [Fintype.sum_prod_type, mul_one] at h1
        rw [hsum_E1, sum_adj_pair_count H₃ e e' hadj] at h1
        have hgoal : (2 * n ^ 2 * b1) * 2 = 4 * n ^ 2 * b1 := by ring
        rw [← hgoal, ← h1]
        refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
          Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb3, Sum.inr.injEq, reduceCtorEq, false_or]
      have hP1_val : ∑ c1 : V₂, ∑ c2 : V₂, ∑ e1 : V₃, ∑ e2 : V₃,
          (if H₂.Adj c1 c2 ∧ H₃.Adj e1 e2 ∧
            emb3 e ∈ ({emb2 c1, emb2 c2, emb3 e1, emb3 e2} : Finset _) ∧
            emb3 e' ∈ ({emb2 c1, emb2 c2, emb3 e1, emb3 e2} : Finset _) then (1 : ℝ) else 0) = 4 * n ^ 2 * b2 := by
        have h1 := sum_prod_ind (α := V₂ × V₂) (β := V₃ × V₃)
          (fun p => H₂.Adj p.1 p.2)
          (fun q => H₃.Adj q.1 q.2 ∧ (e = q.1 ∨ e = q.2) ∧ (e' = q.1 ∨ e' = q.2)) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
        simp only [Fintype.sum_prod_type, mul_one] at h1
        rw [hsum_E2, sum_adj_pair_count H₃ e e' hadj] at h1
        have hgoal : (2 * n ^ 2 * b2) * 2 = 4 * n ^ 2 * b2 := by ring
        rw [← hgoal, ← h1]
        refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ =>
          Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, emb2, emb3, Sum.inr.injEq, reduceCtorEq, false_or]
      have hY3_val : ∑ x : V₁, ∑ y : V₂, ∑ e1 : V₃, ∑ e2 : V₃,
          (if H₃.Adj e1 e2 ∧
            emb3 e ∈ ({emb1 x, emb2 y, emb3 e1, emb3 e2} : Finset _) ∧
            emb3 e' ∈ ({emb1 x, emb2 y, emb3 e1, emb3 e2} : Finset _) then Z3 x y else 0) = 2 * n ^ 2 * Y3 := by
        have h1 := sum_prod_ind (α := V₁ × V₂) (β := V₃ × V₃)
          (fun _ => True)
          (fun q => H₃.Adj q.1 q.2 ∧ (e = q.1 ∨ e = q.2) ∧ (e' = q.1 ∨ e' = q.2))
          (fun p => Z3 p.1 p.2) (fun _ => (1 : ℝ))
        simp only [Fintype.sum_prod_type, mul_one, ↓reduceIte, true_and] at h1
        rw [htot_Z3, sum_adj_pair_count H₃ e e' hadj] at h1
        have hgoal : (n ^ 2 * Y3) * 2 = 2 * n ^ 2 * Y3 := by ring
        rw [← hgoal, ← h1]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb2, emb3, Sum.inr.injEq, reduceCtorEq, false_or]
      have hY2_val : ∑ x : V₁, ∑ c1 : V₂, ∑ c2 : V₂, ∑ z : V₃,
          (if H₂.Adj c1 c2 ∧
            emb3 e ∈ ({emb1 x, emb2 c1, emb2 c2, emb3 z} : Finset _) ∧
            emb3 e' ∈ ({emb1 x, emb2 c1, emb2 c2, emb3 z} : Finset _) then Z2 x z else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun z _ => by
            simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb2, emb3, Sum.inr.injEq, reduceCtorEq, false_or]
            split_ifs with hc
            · exact absurd (hc.2.1.trans hc.2.2.symm) hne
            · rfl
      have hY1_val : ∑ a1 : V₁, ∑ a2 : V₁, ∑ y : V₂, ∑ z : V₃,
          (if H₁.Adj a1 a2 ∧
            emb3 e ∈ ({emb1 a1, emb1 a2, emb2 y, emb3 z} : Finset _) ∧
            emb3 e' ∈ ({emb1 a1, emb1 a2, emb2 y, emb3 z} : Finset _) then Z1 y z else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun z _ => by
            simp only [Finset.mem_insert, Finset.mem_singleton, emb1, emb2, emb3, Sum.inr.injEq, reduceCtorEq, false_or]
            split_ifs with hc
            · exact absurd (hc.2.1.trans hc.2.2.symm) hne
            · rfl
      rw [hP3_val, hP2_val, hP1_val, hY3_val, hY2_val, hY1_val]
      dsimp only [Y3]; field_simp [ne_of_gt hb1_pos, ne_of_gt hb2_pos, ne_of_gt hb3_pos, ne_of_gt hn_pos]; ring

/-- **Theorem 3 (Exact Irregular Three-Part $K_4$ Threshold, Self-Contained)**: on complete joins of
three nonempty arbitrary (possibly irregular) triangle-free graphs, the exact fractional
$K_4$-decomposition threshold is $6 - 3\sqrt{3}$. -/
theorem three_part_irregular_exact_threshold :
    (∀ {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
        [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
        (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (H₃ : SimpleGraph V₃)
        [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] [DecidableRel H₃.Adj]
        (_ : 0 < Fintype.card V₁) (_ : 0 < Fintype.card V₂) (_ : 0 < Fintype.card V₃),
        H₁.CliqueFree 3 → H₂.CliqueFree 3 → H₃.CliqueFree 3 →
        (∀ v, (6 - 3 * Real.sqrt 3) * (Fintype.card (V₁ ⊕ V₂ ⊕ V₃) : ℝ) ≤
          ((threePartJoin H₁ H₂ H₃).degree v : ℝ)) →
        HasFractionalCliqueDecomp (threePartJoin H₁ H₂ H₃) 4) ∧
    (∀ ε > 0, ∃ (m₁₂ m₃ d₁₂ d₃ : ℕ), 0 < m₁₂ ∧ 0 < m₃ ∧ d₁₂ ≤ m₁₂ ∧ d₃ ≤ m₃ ∧
      (∀ v, (6 - 3 * Real.sqrt 3 - ε) *
          (Fintype.card ((Fin m₁₂ ⊕ Fin m₁₂) ⊕ (Fin m₁₂ ⊕ Fin m₁₂) ⊕ (Fin m₃ ⊕ Fin m₃)) : ℝ) ≤
        ((threePartJoin (bipCircGraph m₁₂ d₁₂) (bipCircGraph m₁₂ d₁₂) (bipCircGraph m₃ d₃)).degree v : ℝ)) ∧
      ¬ HasFractionalCliqueDecomp
        (threePartJoin (bipCircGraph m₁₂ d₁₂) (bipCircGraph m₁₂ d₁₂) (bipCircGraph m₃ d₃)) 4) :=
  ⟨fun H₁ H₂ H₃ _ _ _ h1 h2 h3 htf₁ htf₂ htf₃ hmin =>
    three_part_irregular_sufficiency H₁ H₂ H₃ h1 h2 h3 htf₁ htf₂ htf₃ hmin,
   three_part_necessity⟩

end Theorem3IrregularThreePart

end FractionalCliqueDecomp

