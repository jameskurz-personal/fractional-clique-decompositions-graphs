module

public import FractionalCliqueDecomp.Basic
public import FractionalCliqueDecomp.Sperner
public import FractionalCliqueDecomp.JointReweighting
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Coupled Simultaneous Vertex-and-Edge Reweighting Engine for General $K_r$

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module formalizes the upgraded coupled simultaneous vertex-and-edge reweighting engine for
general clique sizes $r \ge 4$:
1. **Deterministic Weighted Caro–Wei / Reciprocal Slack Bound** (`reciprocal_slack_bound`,
   `exists_peeled_remainder_reciprocal`): on any support-$K_r$-free positive-slack set $U$,
   $\sum_{i \in U} \mu_i / (d - u_i) \le r - 1$ (and hence $\int u_i \le (r - 1) d^2 / 4$).
2. **Exact Brouwer Fixed Point on the Standard Simplex** (`exists_exact_fixed_point_simplex`):
   derived from the deterministic Sperner approximate fixed-point theorem in `Sperner.lean` via
   sequential compactness of the closed finite-dimensional simplex.
3. **Coupled Map $(m, y, f) \mapsto (m^+, y^+, f^+)$ and Exact Fixed Point**
   (`coupledMap_mem_box`, `exists_exact_fixed_point_coupled`): solves for vertex weights $m_i$,
   clipped row budgets $y_i = \min(1, H_i / h)$, and pair corrections $f_{ij}$ simultaneously.
4. **Joint Row-Mass Contradiction via Quadratic-$Z$ and Cubic-$t$ Bernstein Certificates**
   (`coupled_row_bound`, `coupled_step_transfer`): charges vertex mass loss and quadratic degree
   variation together via the exact vertex identity, yielding $\delta_{K_4}^* \le 0.863500$
   (DP-conditional), $\delta_{K_4}^* \le 0.873960$ (self-contained), $\delta_{K_5}^* \le 0.901917$,
   and uniform bounds $1 - 0.436/r$ (DP-conditional) and $1 - 0.428/r$ (self-contained) for all
   $r \ge 4$.
-/

@[expose] public section

namespace FractionalCliqueDecomp

open Finset BigOperators

/-! ### 1. Deterministic Weighted Caro–Wei / Reciprocal Slack Bound -/

section ReciprocalSlack

/-- Deterministic weighted Caro–Wei bound: if `U` contains no support `r`-clique of a symmetric
loopless nonnegative matrix `W`, then the sum of `μ i / w_i(U)` (where `w_i(U)` is the total mass
of `U`-nonneighbors of `i`, including `i` itself) is at most `r - 1`. -/
theorem reciprocal_slack_bound {n : ℕ} (W : Fin n → Fin n → ℝ)
    (hW_symm : ∀ i j, W i j = W j i) (hW_diag : ∀ i, W i i = 0)
    (μ : Fin n → ℝ) (hμ_pos : ∀ i, 0 < μ i) :
    ∀ (r : ℕ) (U : Finset (Fin n)), 1 ≤ r →
      (∀ Q ⊆ U, ¬ IsSupportClique W r Q) →
      ∑ i ∈ U, μ i / (∑ j ∈ U.filter (fun j => W i j ≤ 0), μ j) ≤ (r : ℝ) - 1 := by
  intro r
  induction r with
  | zero => intro _ h; omega
  | succ k ih =>
    intro U _ hno
    cases k with
    | zero =>
      -- r = 1: U must be empty since any singleton is a support 1-clique
      have hU_empty : U = ∅ := by
        by_contra hne
        rcases Finset.ne_empty_iff_nonempty.mp hne with ⟨v, hv⟩
        apply hno {v} (Finset.singleton_subset_iff.mpr hv)
        refine ⟨by simp, fun x hx y hy hxy => ?_⟩
        simp only [Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hxy
      subst hU_empty; simp
    | succ m =>
      -- r = m + 2 ≥ 2
      by_cases hU : U.Nonempty
      · -- Pick v ∈ U minimizing non-neighborhood mass w(u) = ∑_{j ∈ U, W u j ≤ 0} μ j
        let w : Fin n → ℝ := fun u => ∑ j ∈ U.filter (fun j => W u j ≤ 0), μ j
        have hw_pos : ∀ u ∈ U, 0 < w u := by
          intro u hu
          have hu_mem : u ∈ U.filter (fun j => W u j ≤ 0) :=
            Finset.mem_filter.mpr ⟨hu, by rw [hW_diag u]⟩
          exact lt_of_lt_of_le (hμ_pos u)
            (Finset.single_le_sum (fun j _ => le_of_lt (hμ_pos j)) hu_mem)
        rcases Finset.exists_min_image U w hU with ⟨v, hvU, hv_min⟩
        let S : Finset (Fin n) := U.filter (fun j => W v j ≤ 0)
        let U' : Finset (Fin n) := U.filter (fun j => ¬ W v j ≤ 0)
        have hsplit : ∑ i ∈ U, μ i / w i = (∑ i ∈ S, μ i / w i) + ∑ i ∈ U', μ i / w i :=
          (Finset.sum_filter_add_sum_filter_not U (fun j => W v j ≤ 0) (fun i => μ i / w i)).symm
        -- Sum over S is ≤ (∑_{i ∈ S} μ i) / w v = w v / w v = 1
        have hS_le : ∑ i ∈ S, μ i / w i ≤ 1 := by
          have h1 : ∑ i ∈ S, μ i / w i ≤ ∑ i ∈ S, μ i / w v := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hiU : i ∈ U := (Finset.mem_filter.mp hi).1
            exact div_le_div_of_nonneg_left (le_of_lt (hμ_pos i)) (hw_pos v hvU) (hv_min i hiU)
          have h2 : ∑ i ∈ S, μ i / w v = (∑ i ∈ S, μ i) / w v := (Finset.sum_div S μ (w v)).symm
          have h3 : (∑ i ∈ S, μ i) / w v = 1 := div_self (ne_of_gt (hw_pos v hvU))
          linarith
        -- U' contains no support (m + 1)-clique (else adding v gives a support (m + 2)-clique in U)
        have hno' : ∀ Q ⊆ U', ¬ IsSupportClique W (m + 1) Q := by
          intro Q hQU' hQ
          have hv_notQ : v ∉ Q := by
            intro hvQ
            have := (Finset.mem_filter.mp (hQU' hvQ)).2
            exact this (by rw [hW_diag v])
          apply hno (insert v Q)
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxQ
            · exact hvU
            · exact (Finset.mem_filter.mp (hQU' hxQ)).1
          · refine ⟨by rw [Finset.card_insert_of_notMem hv_notQ, hQ.1], fun x hx y hy hxy => ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxQ <;>
              rcases Finset.mem_insert.mp hy with rfl | hyQ
            · exact absurd rfl hxy
            · exact not_le.mp (Finset.mem_filter.mp (hQU' hyQ)).2
            · rw [hW_symm]; exact not_le.mp (Finset.mem_filter.mp (hQU' hxQ)).2
            · exact hQ.2 x hxQ y hyQ hxy
        -- On U', w'(i) ≤ w(i), so μ i / w(i) ≤ μ i / w'(i)
        have hU'_le : ∑ i ∈ U', μ i / w i ≤
            ∑ i ∈ U', μ i / (∑ j ∈ U'.filter (fun j => W i j ≤ 0), μ j) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hsub : U'.filter (fun j => W i j ≤ 0) ⊆ U.filter (fun j => W i j ≤ 0) :=
            Finset.filter_subset_filter _ (Finset.filter_subset _ U)
          have hi_mem : i ∈ U'.filter (fun j => W i j ≤ 0) :=
            Finset.mem_filter.mpr ⟨hi, by rw [hW_diag i]⟩
          have hw'_pos : 0 < ∑ j ∈ U'.filter (fun j => W i j ≤ 0), μ j :=
            lt_of_lt_of_le (hμ_pos i)
              (Finset.single_le_sum (fun j _ => le_of_lt (hμ_pos j)) hi_mem)
          exact div_le_div_of_nonneg_left (le_of_lt (hμ_pos i)) hw'_pos
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => le_of_lt (hμ_pos j))
        have hih := ih U' (by omega) hno'
        have hcast : ((m + 2 : ℕ) : ℝ) - 1 = 1 + (((m + 1 : ℕ) : ℝ) - 1) := by push_cast; ring
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hU]; simp; linarith

/-- Excess removal yielding a peeled remainder `WG'` whose positive-slack set `U = {i | a_i < d}`
is support-`K_r`-free, hence satisfies BOTH the reciprocal slack bound
`∑_{i ∈ U} μ_i / a_i ≤ r - 1` and the integrated excess bound `∑_i μ_i (d - a_i) ≤ (r - 1) d^2 / 4`. -/
theorem exists_peeled_remainder_reciprocal {n r : ℕ} (hr : 2 ≤ r) {d : ℝ} (hd : 0 < d)
    (WG : WeightedGraph (Fin n)) (hdef : HasDeficitAtMost WG d) :
    ∃ WG' : WeightedGraph (Fin n),
      WG'.μ = WG.μ ∧
      HasDeficitAtMost WG' d ∧
      (HasWeightedDecomp WG' r → HasWeightedDecomp WG r) ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG'.μ j * (1 - WG'.W i j) < d),
        WG'.μ i / (∑ j : Fin n, WG'.μ j * (1 - WG'.W i j))) ≤ (r : ℝ) - 1 ∧
      ∑ i : Fin n, WG'.μ i * (d - ∑ j : Fin n, WG'.μ j * (1 - WG'.W i j)) ≤
        ((r : ℝ) - 1) * d ^ 2 / 4 := by
  classical
  -- First obtain a remainder whose positive-slack set U is support-K_r-free
  suffices hfree : ∀ (M : ℕ) (W : Fin n → Fin n → ℝ)
      (hW_symm : ∀ i j, W i j = W j i) (hW_diag : ∀ i, W i i = 0)
      (hW_nn : ∀ i j, 0 ≤ W i j) (hW_le1 : ∀ i j, W i j ≤ 1),
      (∀ i, ∑ j : Fin n, WG.μ j * (1 - W i j) ≤ d) →
      (Finset.univ.filter (fun p : Fin n × Fin n => 0 < W p.1 p.2)).card +
      (Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG.μ j * (1 - W i j) < d)).card ≤ M →
      ∃ WG' : WeightedGraph (Fin n),
        WG'.μ = WG.μ ∧
        HasDeficitAtMost WG' d ∧
        (HasWeightedDecomp WG' r →
          HasWeightedDecomp ⟨WG.μ, W, WG.hμ_pos, WG.hμ_sum, hW_symm, hW_diag, hW_nn, hW_le1⟩ r) ∧
        (∀ Q ⊆ Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG'.μ j * (1 - WG'.W i j) < d),
          ¬ IsSupportClique WG'.W r Q) by
    have hM : (Finset.univ.filter (fun p : Fin n × Fin n => 0 < WG.W p.1 p.2)).card +
        (Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG.μ j * (1 - WG.W i j) < d)).card ≤
        n * n + n := by
      have h1 : (Finset.univ.filter (fun p : Fin n × Fin n => 0 < WG.W p.1 p.2)).card ≤ n * n :=
        le_trans (Finset.card_le_univ _) (by simp [Fintype.card_prod])
      have h2 : (Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG.μ j * (1 - WG.W i j) < d)).card ≤ n :=
        le_trans (Finset.card_le_univ _) (by simp)
      omega
    rcases hfree (n * n + n) WG.W WG.hW_symm WG.hW_diag WG.hW_nonneg WG.hW_le_one hdef hM with
      ⟨WG', hμ, hdef', hlift, hno⟩
    let U := Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG'.μ j * (1 - WG'.W i j) < d)
    have hrec : ∑ i ∈ U, WG'.μ i / (∑ j : Fin n, WG'.μ j * (1 - WG'.W i j)) ≤ (r : ℝ) - 1 := by
      have h1 := reciprocal_slack_bound WG'.W WG'.hW_symm WG'.hW_diag WG'.μ WG'.hμ_pos r U (by omega) hno
      refine le_trans (Finset.sum_le_sum fun i hi => ?_) h1
      have hi_mem : i ∈ U.filter (fun j => WG'.W i j ≤ 0) :=
        Finset.mem_filter.mpr ⟨hi, by rw [WG'.hW_diag i]⟩
      have hden_pos : 0 < ∑ j ∈ U.filter (fun j => WG'.W i j ≤ 0), WG'.μ j :=
        lt_of_lt_of_le (WG'.hμ_pos i)
          (Finset.single_le_sum (fun j _ => le_of_lt (WG'.hμ_pos j)) hi_mem)
      have hden_le : ∑ j ∈ U.filter (fun j => WG'.W i j ≤ 0), WG'.μ j ≤
          ∑ j : Fin n, WG'.μ j * (1 - WG'.W i j) := by
        calc ∑ j ∈ U.filter (fun j => WG'.W i j ≤ 0), WG'.μ j
            = ∑ j ∈ U.filter (fun j => WG'.W i j ≤ 0), WG'.μ j * (1 - WG'.W i j) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hle0 := (Finset.mem_filter.mp hj).2
              have h0 : WG'.W i j = 0 := le_antisymm hle0 (WG'.hW_nonneg i j)
              rw [h0]; ring
          _ ≤ ∑ j : Fin n, WG'.μ j * (1 - WG'.W i j) :=
              Finset.sum_le_univ_sum_of_nonneg fun j =>
                mul_nonneg (le_of_lt (WG'.hμ_pos j)) (by linarith [WG'.hW_le_one i j])
      exact div_le_div_of_nonneg_left (le_of_lt (WG'.hμ_pos i)) hden_pos hden_le
    have hexc : ∑ i : Fin n, WG'.μ i * (d - ∑ j : Fin n, WG'.μ j * (1 - WG'.W i j)) ≤
        ((r : ℝ) - 1) * d ^ 2 / 4 := by
      have hsplit : ∑ i : Fin n, WG'.μ i * (d - ∑ j : Fin n, WG'.μ j * (1 - WG'.W i j)) =
          ∑ i ∈ U, WG'.μ i * (d - ∑ j : Fin n, WG'.μ j * (1 - WG'.W i j)) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ U) fun i _ hiU => ?_
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiU
        have heq : ∑ j : Fin n, WG'.μ j * (1 - WG'.W i j) = d := le_antisymm (hdef' i) hiU
        rw [heq, sub_self, mul_zero]
      rw [hsplit]
      have hpt : ∀ i ∈ U, WG'.μ i * (d - ∑ j : Fin n, WG'.μ j * (1 - WG'.W i j)) ≤
          (d ^ 2 / 4) * (WG'.μ i / (∑ j : Fin n, WG'.μ j * (1 - WG'.W i j))) := by
        intro i _
        set a := ∑ j : Fin n, WG'.μ j * (1 - WG'.W i j)
        have ha_pos : 0 < a := by
          calc 0 < WG'.μ i := WG'.hμ_pos i
            _ = WG'.μ i * (1 - WG'.W i i) := by rw [WG'.hW_diag i]; ring
            _ ≤ a := Finset.single_le_sum (f := fun j => WG'.μ j * (1 - WG'.W i j))
                (fun j _ => mul_nonneg (le_of_lt (WG'.hμ_pos j)) (by linarith [WG'.hW_le_one i j]))
                (Finset.mem_univ i)
        have hsq : a * (d - a) ≤ d ^ 2 / 4 := by nlinarith [sq_nonneg (a - d / 2)]
        have h1 : WG'.μ i * (a * (d - a)) ≤ WG'.μ i * (d ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left hsq (le_of_lt (WG'.hμ_pos i))
        have h2 : WG'.μ i * (d - a) ≤ (WG'.μ i * (d ^ 2 / 4)) / a :=
          (le_div_iff₀ ha_pos).mpr (by linarith)
        have h3 : (WG'.μ i * (d ^ 2 / 4)) / a = (d ^ 2 / 4) * (WG'.μ i / a) := by ring
        linarith
      calc ∑ i ∈ U, WG'.μ i * (d - ∑ j : Fin n, WG'.μ j * (1 - WG'.W i j))
          ≤ ∑ i ∈ U, (d ^ 2 / 4) * (WG'.μ i / (∑ j : Fin n, WG'.μ j * (1 - WG'.W i j))) :=
            Finset.sum_le_sum hpt
        _ = (d ^ 2 / 4) * ∑ i ∈ U, WG'.μ i / (∑ j : Fin n, WG'.μ j * (1 - WG'.W i j)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (d ^ 2 / 4) * ((r : ℝ) - 1) := mul_le_mul_of_nonneg_left hrec (by positivity)
        _ = ((r : ℝ) - 1) * d ^ 2 / 4 := by ring
    exact ⟨WG', hμ, hdef', hlift, hrec, hexc⟩
  -- Induction on measure M = |supp(W)| + |U|
  intro M
  induction M with
  | zero =>
    intro W hW_symm hW_diag hW_nn hW_le1 hdefW hM0
    let WGcur : WeightedGraph (Fin n) := ⟨WG.μ, W, WG.hμ_pos, WG.hμ_sum, hW_symm, hW_diag, hW_nn, hW_le1⟩
    refine ⟨WGcur, rfl, hdefW, id, fun Q hQsub hQ => ?_⟩
    have hU0 : (Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG.μ j * (1 - W i j) < d)).card = 0 := by omega
    dsimp only [WGcur] at hQsub
    have hle := Finset.card_le_card hQsub
    have := hQ.1; omega
  | succ M ih =>
    intro W hW_symm hW_diag hW_nn hW_le1 hdefW hMle
    let WGcur : WeightedGraph (Fin n) := ⟨WG.μ, W, WG.hμ_pos, WG.hμ_sum, hW_symm, hW_diag, hW_nn, hW_le1⟩
    let U := Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG.μ j * (1 - W i j) < d)
    by_cases hex : ∃ Q ⊆ U, IsSupportClique W r Q
    · rcases hex with ⟨Q, hQU, hQcl⟩
      have hQne : Q.Nonempty := Finset.card_pos.mp (by rw [hQcl.1]; omega)
      let pairsQ := (Q ×ˢ Q).filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
      have hpQ_ne : pairsQ.Nonempty := by
        have h1 : 1 < Q.card := by rw [hQcl.1]; omega
        rcases Finset.one_lt_card.mp h1 with ⟨x, hx, y, hy, hxy⟩
        exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩⟩
      let edgeVal : Fin n × Fin n → ℝ := fun p => WG.μ p.1 * WG.μ p.2 * W p.1 p.2
      let slackVal : Fin n → ℝ := fun i => WG.μ i * (d - ∑ j : Fin n, WG.μ j * (1 - W i j)) / ((r : ℝ) - 1)
      rcases Finset.exists_min_image pairsQ edgeVal hpQ_ne with ⟨p0, hp0, hp0_min⟩
      rcases Finset.exists_min_image Q slackVal hQne with ⟨i0, hi0, hi0_min⟩
      let γ : ℝ := min (edgeVal p0) (slackVal i0)
      have hγ_pos : 0 < γ := by
        apply lt_min
        · rcases Finset.mem_filter.mp hp0 with ⟨hp0_prod, hp0_ne⟩
          rcases Finset.mem_product.mp hp0_prod with ⟨hp1, hp2⟩
          exact mul_pos (mul_pos (WG.hμ_pos p0.1) (WG.hμ_pos p0.2)) (hQcl.2 p0.1 hp1 p0.2 hp2 hp0_ne)
        · have hi0U := hQU hi0
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hi0U
          have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            linarith
          exact div_pos (mul_pos (WG.hμ_pos i0) (by linarith)) hr1
      let W' : Fin n → Fin n → ℝ := fun i j =>
        if i ∈ Q ∧ j ∈ Q ∧ i ≠ j then W i j - γ / (WG.μ i * WG.μ j) else W i j
      have hW'_symm : ∀ i j, W' i j = W' j i := fun i j => by
        dsimp only [W']
        split_ifs with h1 h2 h2
        · rw [hW_symm i j, mul_comm (WG.μ i) (WG.μ j)]
        · exact absurd ⟨h1.2.1, h1.1, h1.2.2.symm⟩ h2
        · exact absurd ⟨h2.2.1, h2.1, h2.2.2.symm⟩ h1
        · exact hW_symm i j
      have hW'_diag : ∀ i, W' i i = 0 := fun i => by simp [W', hW_diag i]
      have hW'_le_W : ∀ i j, W' i j ≤ W i j := fun i j => by
        dsimp only [W']
        split_ifs
        · have : 0 < γ / (WG.μ i * WG.μ j) := div_pos hγ_pos (mul_pos (WG.hμ_pos i) (WG.hμ_pos j))
          linarith
        · exact le_refl _
      have hW'_le1 : ∀ i j, W' i j ≤ 1 := fun i j => le_trans (hW'_le_W i j) (hW_le1 i j)
      have hW'_nn : ∀ i j, 0 ≤ W' i j := fun i j => by
        dsimp only [W']
        split_ifs with h
        · have hmem : (i, j) ∈ pairsQ := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2⟩
          have hle : γ ≤ WG.μ i * WG.μ j * W i j := le_trans (min_le_left _ _) (hp0_min (i, j) hmem)
          have hdiv : γ / (WG.μ i * WG.μ j) ≤ W i j :=
            (div_le_iff₀ (mul_pos (WG.hμ_pos i) (WG.hμ_pos j))).mpr (by linarith)
          linarith
        · exact hW_nn i j
      have hdef_shift : ∀ i : Fin n,
          ∑ j : Fin n, WG.μ j * (1 - W' i j) =
            (∑ j : Fin n, WG.μ j * (1 - W i j)) + if i ∈ Q then ((r : ℝ) - 1) * γ / WG.μ i else 0 := by
        intro i
        by_cases hi : i ∈ Q
        · simp only [hi, ↓reduceIte]
          have hdiff : ∑ j : Fin n, (WG.μ j * (1 - W' i j) - WG.μ j * (1 - W i j)) =
              ((r : ℝ) - 1) * γ / WG.μ i := by
            have hterm : ∀ j : Fin n,
                WG.μ j * (1 - W' i j) - WG.μ j * (1 - W i j) =
                  if j ∈ Q.erase i then γ / WG.μ i else 0 := fun j => by
              dsimp only [W']
              by_cases hj : j ∈ Q.erase i
              · rcases Finset.mem_erase.mp hj with ⟨hji, hjQ⟩
                have hcond : i ∈ Q ∧ j ∈ Q ∧ i ≠ j := ⟨hi, hjQ, hji.symm⟩
                rw [ite_eq_left_iff.mpr (fun h => absurd hcond h),
                    ite_eq_left_iff.mpr (fun h => absurd hj h)]
                have hμj : WG.μ j ≠ 0 := ne_of_gt (WG.hμ_pos j)
                have hμi : WG.μ i ≠ 0 := ne_of_gt (WG.hμ_pos i)
                field_simp [hμi, hμj]; ring
              · have hcond : ¬ (i ∈ Q ∧ j ∈ Q ∧ i ≠ j) := by
                  rintro ⟨_, hjQ, hij⟩
                  exact hj (Finset.mem_erase.mpr ⟨hij.symm, hjQ⟩)
                rw [ite_eq_right_iff.mpr (fun h => absurd h hcond),
                    ite_eq_right_iff.mpr (fun h => absurd h hj)]; ring
            simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi, hQcl.1]
            rw [Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; ring
          rw [Finset.sum_sub_distrib] at hdiff; linarith
        · simp only [hi, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          have : W' i j = W i j := by simp [W', hi]
          rw [this]
      have hdefW' : ∀ i, ∑ j : Fin n, WG.μ j * (1 - W' i j) ≤ d := fun i => by
        rw [hdef_shift i]
        split_ifs with hi
        · have hle : γ ≤ slackVal i := le_trans (min_le_right _ _) (hi0_min i hi)
          have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            linarith
          have h1 : ((r : ℝ) - 1) * γ ≤ WG.μ i * (d - ∑ j : Fin n, WG.μ j * (1 - W i j)) := by
            have := (le_div_iff₀ hr1).mp hle; linarith
          have h2 : ((r : ℝ) - 1) * γ / WG.μ i ≤ d - ∑ j : Fin n, WG.μ j * (1 - W i j) :=
            (div_le_iff₀ (WG.hμ_pos i)).mpr (by linarith)
          linarith
        · linarith [hdefW i]
      -- Measure strictly decreases
      have hsupp_sub : Finset.univ.filter (fun p : Fin n × Fin n => 0 < W' p.1 p.2) ⊆
          Finset.univ.filter (fun p : Fin n × Fin n => 0 < W p.1 p.2) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact lt_of_lt_of_le hp (hW'_le_W p.1 p.2)
      have hU_sub : Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG.μ j * (1 - W' i j) < d) ⊆
          Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG.μ j * (1 - W i j) < d) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [hdef_shift i] at hi
        split_ifs at hi with hiQ
        · have : 0 < ((r : ℝ) - 1) * γ / WG.μ i := by
            have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            exact div_pos (mul_pos (by linarith) hγ_pos) (WG.hμ_pos i)
          linarith
        · linarith
      have hM_drop : (Finset.univ.filter (fun p : Fin n × Fin n => 0 < W' p.1 p.2)).card +
          (Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG.μ j * (1 - W' i j) < d)).card ≤ M := by
        have hle1 := Finset.card_le_card hsupp_sub
        have hle2 := Finset.card_le_card hU_sub
        by_cases hcase : edgeVal p0 ≤ slackVal i0
        · have hγ_eq : γ = edgeVal p0 := min_eq_left hcase
          have hp0_old : p0 ∈ Finset.univ.filter (fun p : Fin n × Fin n => 0 < W p.1 p.2) := by
            rcases Finset.mem_filter.mp hp0 with ⟨hp0_prod, hp0_ne⟩
            rcases Finset.mem_product.mp hp0_prod with ⟨hp1, hp2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQcl.2 p0.1 hp1 p0.2 hp2 hp0_ne⟩
          have hp0_new : p0 ∉ Finset.univ.filter (fun p : Fin n × Fin n => 0 < W' p.1 p.2) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
            rcases Finset.mem_filter.mp hp0 with ⟨hp0_prod, hp0_ne⟩
            rcases Finset.mem_product.mp hp0_prod with ⟨hp1, hp2⟩
            have hcond : p0.1 ∈ Q ∧ p0.2 ∈ Q ∧ p0.1 ≠ p0.2 := ⟨hp1, hp2, hp0_ne⟩
            dsimp only [W']
            rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), hγ_eq]
            dsimp only [edgeVal]
            have hμne : WG.μ p0.1 * WG.μ p0.2 ≠ 0 := ne_of_gt (mul_pos (WG.hμ_pos p0.1) (WG.hμ_pos p0.2))
            have hdiv : WG.μ p0.1 * WG.μ p0.2 * W p0.1 p0.2 / (WG.μ p0.1 * WG.μ p0.2) = W p0.1 p0.2 :=
              mul_div_cancel_left₀ (W p0.1 p0.2) hμne
            linarith
          have hlt1 : (Finset.univ.filter (fun p : Fin n × Fin n => 0 < W' p.1 p.2)).card <
              (Finset.univ.filter (fun p : Fin n × Fin n => 0 < W p.1 p.2)).card :=
            Finset.card_lt_card ⟨hsupp_sub, fun h => hp0_new (h hp0_old)⟩
          omega
        · have hγ_eq : γ = slackVal i0 := min_eq_right (le_of_not_ge hcase)
          have hi0_old : i0 ∈ Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG.μ j * (1 - W i j) < d) :=
            hQU hi0
          have hi0_new : i0 ∉ Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG.μ j * (1 - W' i j) < d) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
            rw [hdef_shift i0]; simp only [hi0, ↓reduceIte, hγ_eq]
            dsimp only [slackVal]
            have hr1 : (r : ℝ) - 1 ≠ 0 := by
              have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
              linarith
            have hμi : WG.μ i0 ≠ 0 := ne_of_gt (WG.hμ_pos i0)
            have : ((r : ℝ) - 1) * (WG.μ i0 * (d - ∑ j : Fin n, WG.μ j * (1 - W i0 j)) / ((r : ℝ) - 1)) /
                WG.μ i0 = d - ∑ j : Fin n, WG.μ j * (1 - W i0 j) := by
              field_simp [hr1, hμi]
            linarith
          have hlt2 : (Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG.μ j * (1 - W' i j) < d)).card <
              (Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG.μ j * (1 - W i j) < d)).card :=
            Finset.card_lt_card ⟨hU_sub, fun h => hi0_new (h hi0_old)⟩
          omega
      rcases ih W' hW'_symm hW'_diag hW'_nn hW'_le1 hdefW' hM_drop with ⟨WG', hμ', hdef', hlift', hno'⟩
      refine ⟨WG', hμ', hdef', fun hdec => ?_, hno'⟩
      rcases hlift' hdec with ⟨w', hw'_nn, hw'_supp, hw'_cov⟩
      -- Restore weight γ on clique Q
      refine ⟨fun S => w' S + if S = Q then γ else 0, ?_, ?_, ?_⟩
      · intro S; dsimp only; split_ifs <;> linarith [hw'_nn S]
      · intro S hSne
        dsimp only at hSne
        by_cases hSQ : S = Q
        · subst hSQ; exact hQcl
        · simp only [hSQ, ↓reduceIte, add_zero] at hSne
          have hcl' := hw'_supp S hSne
          exact ⟨hcl'.1, fun x hx y hy hxy => lt_of_lt_of_le (hcl'.2 x hx y hy hxy) (hW'_le_W x y)⟩
      · intro i j hij
        dsimp only
        rw [Finset.sum_add_distrib, hw'_cov i j hij]
        have hadd : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ j ∈ S),
            (if S = Q then γ else 0) = if i ∈ Q ∧ j ∈ Q then γ else 0 := by
          rw [Finset.sum_ite_eq']
          by_cases h : i ∈ Q ∧ j ∈ Q
          · simp [h]
          · simp [h]
        rw [hadd]
        dsimp only [W']
        by_cases h : i ∈ Q ∧ j ∈ Q
        · have hcond : i ∈ Q ∧ j ∈ Q ∧ i ≠ j := ⟨h.1, h.2, hij⟩
          rw [ite_eq_left_iff.mpr (fun hc => absurd hcond hc),
              ite_eq_left_iff.mpr (fun hc => absurd h hc)]
          have hμne : WG.μ i * WG.μ j ≠ 0 := ne_of_gt (mul_pos (WG.hμ_pos i) (WG.hμ_pos j))
          have hmul : WG.μ i * WG.μ j * (W i j - γ / (WG.μ i * WG.μ j)) =
              WG.μ i * WG.μ j * W i j - γ := by
            rw [mul_sub, mul_div_cancel₀ _ hμne]
          linarith
        · have hcond : ¬ (i ∈ Q ∧ j ∈ Q ∧ i ≠ j) := fun hc => h ⟨hc.1, hc.2.1⟩
          rw [ite_eq_right_iff.mpr (fun hc => absurd hc hcond),
              ite_eq_right_iff.mpr (fun hc => absurd hc h)]; ring
    · -- No support r-clique inside U
      push Not at hex
      exact ⟨WGcur, rfl, hdefW, id, hex⟩

end ReciprocalSlack

/-! ### 2. Exact Brouwer Fixed Point on the Standard Simplex via Sperner + Compactness -/

section ExactBrouwer

/-- **Exact Brouwer Fixed-Point Theorem** on the standard `d`-simplex for any globally Lipschitz
self-map `T`, derived directly from the deterministic Sperner approximate fixed-point theorem
(`simplex_approx_fixed_point`) and sequential compactness of `InStdSimplex d`. -/
theorem exists_exact_fixed_point_simplex (d : ℕ)
    (T : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (L : ℝ) (hL : 0 ≤ L)
    (hT_maps : ∀ x, InStdSimplex d x → InStdSimplex d (T x))
    (hT_lip : ∀ x y, InStdSimplex d x → InStdSimplex d y → ∀ δ : ℝ,
      (∀ i, |x i - y i| ≤ δ) → ∀ i, |T x i - T y i| ≤ L * δ) :
    ∃ x : Fin (d + 1) → ℝ, InStdSimplex d x ∧ T x = x := by
  -- Extract a sequence x_k ∈ InStdSimplex d with |T (x_k) i - x_k i| ≤ 1 / (k + 1)
  have hseq : ∀ k : ℕ, ∃ x : Fin (d + 1) → ℝ,
      InStdSimplex d x ∧ ∀ i, |T x i - x i| ≤ 1 / ((k : ℝ) + 1) := fun k =>
    simplex_approx_fixed_point d hL (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) T hT_maps hT_lip
  choose x hx_in hx_close using hseq
  -- The simplex S = {y | InStdSimplex d y} is closed and bounded in [0, 1]^(d+1), hence compact!
  let S : Set (Fin (d + 1) → ℝ) := {y | InStdSimplex d y}
  have hS_sub : S ⊆ Set.pi Set.univ (fun _ : Fin (d + 1) => Set.Icc (0 : ℝ) 1) := by
    intro y hy i _
    refine ⟨hy.1 i, ?_⟩
    calc y i ≤ ∑ j : Fin (d + 1), y j :=
          Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)
      _ = 1 := hy.2
  have hS_closed : IsClosed S := by
    have h1 : S = (⋂ i : Fin (d + 1), {y : Fin (d + 1) → ℝ | 0 ≤ y i}) ∩
        {y : Fin (d + 1) → ℝ | ∑ i : Fin (d + 1), y i = 1} := by
      ext y; simp [S, InStdSimplex]
    rw [h1]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
      (isClosed_eq (by fun_prop) continuous_const)
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  rcases hS_compact.tendsto_subseq (fun k => hx_in k) with ⟨x_star, hx_star, φ, hφ_mono, hφ_lim⟩
  refine ⟨x_star, hx_star, funext fun i => ?_⟩
  -- For every ε > 0, |T x_star i - x_star i| ≤ ε, hence T x_star i = x_star i
  have hzero : |T x_star i - x_star i| = 0 := by
    by_contra hne
    have hpos : 0 < |T x_star i - x_star i| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    let ε := |T x_star i - x_star i| / 3
    have hε : 0 < ε := by positivity
    -- Coordinatewise convergence of x (φ k) → x_star
    have hcoord : ∀ j : Fin (d + 1),
        ∃ N_j : ℕ, ∀ k ≥ N_j, |x (φ k) j - x_star j| < ε / (1 + L) := by
      intro j
      have hlim_j : Filter.Tendsto (fun k => x (φ k) j) Filter.atTop (nhds (x_star j)) :=
        (continuous_apply j).continuousAt.tendsto.comp hφ_lim
      rcases Metric.tendsto_atTop.mp hlim_j (ε / (1 + L)) (div_pos hε (by linarith)) with ⟨N_j, hNj⟩
      exact ⟨N_j, fun k hk => by simpa [Real.dist_eq] using hNj k hk⟩
    choose N_fn hN_fn using hcoord
    let N1 : ℕ := Finset.univ.sup N_fn
    obtain ⟨N2, hN2⟩ := exists_nat_gt (1 / ε)
    let k := max N1 N2
    have hdiff_all : ∀ j : Fin (d + 1), |x (φ k) j - x_star j| ≤ ε / (1 + L) := fun j =>
      le_of_lt (hN_fn j k (le_trans (Finset.le_sup (Finset.mem_univ j)) (le_max_left _ _)))
    have hTdiff : |T (x (φ k)) i - T x_star i| ≤ L * (ε / (1 + L)) :=
      hT_lip (x (φ k)) x_star (hx_in (φ k)) hx_star (ε / (1 + L)) hdiff_all i
    have hxdiff : |x (φ k) i - x_star i| ≤ ε / (1 + L) := hdiff_all i
    have hclose : |T (x (φ k)) i - x (φ k) i| ≤ ε := by
      have h1 := hx_close (φ k) i
      have hk_ge : (N2 : ℝ) ≤ (φ k : ℝ) := by
        have hmono_id : k ≤ φ k := hφ_mono.id_le k
        exact_mod_cast le_trans (le_max_right N1 N2) hmono_id
      have h2 : 1 / ((φ k : ℝ) + 1) ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).mp hN2
        nlinarith
      exact le_trans h1 h2
    have htri : |T x_star i - x_star i| ≤
        |T x_star i - T (x (φ k)) i| + |T (x (φ k)) i - x (φ k) i| + |x (φ k) i - x_star i| := by
      have h1 := abs_sub_le (T x_star i) (T (x (φ k)) i) (x_star i)
      have h2 := abs_sub_le (T (x (φ k)) i) (x (φ k) i) (x_star i)
      linarith
    have hsym : |T x_star i - T (x (φ k)) i| = |T (x (φ k)) i - T x_star i| := abs_sub_comm _ _
    have hsum_le : L * (ε / (1 + L)) + ε / (1 + L) = ε := by
      have hne1 : 1 + L ≠ 0 := by linarith
      field_simp [hne1]; ring
    have hε_eq : ε = |T x_star i - x_star i| / 3 := rfl
    linarith
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

end ExactBrouwer

/-! ### 3. Coupled Certificate Structure and Pointwise Quadratic-$Z$ + Cubic-$t$ Bernstein Checker -/

section CoupledCertificate

/-- Exact scalar + pointwise Bernstein certificate for the upgraded coupled reweighting step
`P_prop (r - 1) β → P_prop r d`. -/
structure CoupledCert (r : ℕ) (β d z L lam kap : ℝ) : Prop where
  hr : 4 ≤ r
  hd : 0 < d
  hz0 : 0 < z
  hz1 : z < 1
  hL0 : 0 < L
  hL1 : L < 1
  hβ0 : 0 < β
  hlam0 : 0 < lam
  hkap0 : 0 ≤ kap
  hh0 : 0 < β * (1 - z - d) - d
  hS0 : d < (1 - z - 2 * d) - 2 * (β * (1 - z - d) - d) / (r : ℝ)
  hγ_ge : lam ≤ ((r : ℝ) - 3 * lam) / 2
  h2lam : 2 * lam ≤ (r : ℝ)
  hqD0 : 2 * d < ((r : ℝ) - 2) * (1 - z - 2 * d)
  hv0_half : 2 * ((β * (1 - d) - d) / (r : ℝ)) < 1 - z - 2 * d
  hboxZ : (((r : ℝ) - 1) / 4 * d ^ 2 + d * z + (β * (1 - d) - d) / (r : ℝ)) /
      ((1 - z - 2 * d) - 2 * (β * (1 - z - d) - d) / (r : ℝ)) < z
  hboxL : (1 - L) ^ 2 * (1 + 2 * (d + (β * (1 - d) - d) / (r : ℝ)) /
      ((1 - z - 2 * d) - 2 * (β * (1 - z - d) - d) / (r : ℝ))) < 1
  hfcap : (r : ℝ) * d + ((r : ℝ) / 2) * (d + (β * (1 - d) - d) / (r : ℝ)) ^ 2 /
      ((1 - z - 2 * d) - 2 * (β * (1 - z - d) - d) / (r : ℝ)) <
      ((r : ℝ) - 2) * (1 - z - 2 * d) - 2 * d
  hTmono : 0 < (r : ℝ) - 2 * ((r : ℝ) * ((r : ℝ) - 1) / ((r : ℝ) - 2)) * d ^ 2 /
        ((1 - z - d) * (1 - z - 2 * d)) -
      (((r : ℝ) - lam) / ((r : ℝ) - 2)) / (1 - z) * (2 * d ^ 2 / (1 - z - d) + d)
  haconv : 0 < (r : ℝ) - 2 * ((r : ℝ) * ((r : ℝ) - 1) / ((r : ℝ) - 2)) * d ^ 2 /
        ((1 - z - d) * (1 - z - 2 * d)) ^ 3 -
      2 * (((r : ℝ) - lam) / ((r : ℝ) - 2)) * d ^ 2 / (1 - z - d) ^ 3
  ha0 : ((r : ℝ) / 2) * d ^ 2 / ((1 - z - 2 * d) - 2 * (β * (1 - z - d) - d) / (r : ℝ)) <
      (r : ℝ) * d ^ 2 -
      ((r : ℝ) * ((r : ℝ) - 1) / ((r : ℝ) - 2)) * d ^ 4 / ((1 - z - d) * (1 - z - 2 * d)) -
      (((r : ℝ) - lam) / ((r : ℝ) - 2)) * d ^ 4 / ((1 - z) * (1 - z - d))
  hslice : ∀ Z : ℝ, 0 ≤ Z → Z ≤ z →
    let N := 1 - Z
    let D := N - 2 * d
    let h := β * (N - d) - d
    let v := h / (r : ℝ)
    let S := D - 2 * v
    let q := (r : ℝ) - 2
    let K := (r : ℝ) * ((r : ℝ) - 1) / q
    let cE := ((r : ℝ) - lam) / q
    let γ := ((r : ℝ) - 3 * lam) / 2
    ∃ A B : ℝ, 0 < B ∧
      (∀ w : ℝ, 0 ≤ w → w ≤ L * d → γ * (v + w) ^ 2 / (D + 2 * w) - kap * w ≤ A) ∧
      ((r : ℝ) - 1) * B ≤ h * (q * D - 2 * d) -
        ((r : ℝ) * d ^ 2 - K * d ^ 4 / ((N - d) * D + d ^ 2) - cE * d ^ 4 / (N * (N - d))) -
        kap * d * Z - lam * (v * (1 - 2 * d) - Z * (S - d)) - A ∧
      (∀ u w : ℝ, 0 ≤ u → u ≤ d → 0 ≤ w → w ≤ L * (d - u) →
        (d - u) * (lam * u - kap * w +
          (γ * (u + v + w) ^ 2 - lam * u * (u + v + w)) / (D + 2 * u + 2 * w) - A) < B)

/-- Exact cubic Bernstein interpolation identity on `[t0, t1]`. -/
lemma cubic_bernstein_pos {a0 a1 a2 a3 t0 t1 : ℝ} (ht : t0 ≤ t1)
    (h0 : 0 < a0 + a1 * t0 + a2 * t0 ^ 2 + a3 * t0 ^ 3)
    (h3 : 0 < a0 + a1 * t1 + a2 * t1 ^ 2 + a3 * t1 ^ 3)
    (hc1 : 0 < 2 * (27 * (a0 + a1 * (t0 + (t1 - t0) / 3) + a2 * (t0 + (t1 - t0) / 3) ^ 2 +
            a3 * (t0 + (t1 - t0) / 3) ^ 3) -
          8 * (a0 + a1 * t0 + a2 * t0 ^ 2 + a3 * t0 ^ 3) -
          (a0 + a1 * t1 + a2 * t1 ^ 2 + a3 * t1 ^ 3)) -
        (27 * (a0 + a1 * (t0 + 2 * (t1 - t0) / 3) + a2 * (t0 + 2 * (t1 - t0) / 3) ^ 2 +
            a3 * (t0 + 2 * (t1 - t0) / 3) ^ 3) -
          (a0 + a1 * t0 + a2 * t0 ^ 2 + a3 * t0 ^ 3) -
          8 * (a0 + a1 * t1 + a2 * t1 ^ 2 + a3 * t1 ^ 3)))
    (hc2 : 0 < 2 * (27 * (a0 + a1 * (t0 + 2 * (t1 - t0) / 3) + a2 * (t0 + 2 * (t1 - t0) / 3) ^ 2 +
            a3 * (t0 + 2 * (t1 - t0) / 3) ^ 3) -
          (a0 + a1 * t0 + a2 * t0 ^ 2 + a3 * t0 ^ 3) -
          8 * (a0 + a1 * t1 + a2 * t1 ^ 2 + a3 * t1 ^ 3)) -
        (27 * (a0 + a1 * (t0 + (t1 - t0) / 3) + a2 * (t0 + (t1 - t0) / 3) ^ 2 +
            a3 * (t0 + (t1 - t0) / 3) ^ 3) -
          8 * (a0 + a1 * t0 + a2 * t0 ^ 2 + a3 * t0 ^ 3) -
          (a0 + a1 * t1 + a2 * t1 ^ 2 + a3 * t1 ^ 3))) :
    ∀ t : ℝ, t0 ≤ t → t ≤ t1 → 0 < a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 := by
  intro t ht0 ht1
  by_cases heq : t0 = t1
  · have : t = t0 := le_antisymm (by linarith) ht0
    subst this; exact h0
  have hdt : 0 < t1 - t0 := lt_of_le_of_ne (sub_nonneg.mpr ht) (fun h => heq (sub_eq_zero.mp h.symm).symm)
  let s : ℝ := (t - t0) / (t1 - t0)
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht0) (le_of_lt hdt)
  have hs1 : s ≤ 1 := (div_le_one hdt).mpr (by linarith)
  have ht_eq : t = (1 - s) * t0 + s * t1 := by dsimp only [s]; field_simp [ne_of_gt hdt]; ring
  set y0 := a0 + a1 * t0 + a2 * t0 ^ 2 + a3 * t0 ^ 3
  set y1 := a0 + a1 * (t0 + (t1 - t0) / 3) + a2 * (t0 + (t1 - t0) / 3) ^ 2 + a3 * (t0 + (t1 - t0) / 3) ^ 3
  set y2 := a0 + a1 * (t0 + 2 * (t1 - t0) / 3) + a2 * (t0 + 2 * (t1 - t0) / 3) ^ 2 + a3 * (t0 + 2 * (t1 - t0) / 3) ^ 3
  set y3 := a0 + a1 * t1 + a2 * t1 ^ 2 + a3 * t1 ^ 3
  set c1 := (2 * (27 * y1 - 8 * y0 - y3) - (27 * y2 - y0 - 8 * y3)) / 18
  set c2 := (2 * (27 * y2 - y0 - 8 * y3) - (27 * y1 - 8 * y0 - y3)) / 18
  have hc1_pos : 0 < c1 := div_pos hc1 (by norm_num)
  have hc2_pos : 0 < c2 := div_pos hc2 (by norm_num)
  have hid : a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 =
      (1 - s) ^ 3 * y0 + 3 * s * (1 - s) ^ 2 * c1 + 3 * s ^ 2 * (1 - s) * c2 + s ^ 3 * y3 := by
    rw [ht_eq]; dsimp only [y0, y1, y2, y3, c1, c2]; ring
  rw [hid]
  have hmin : 0 < min (min y0 y3) (min c1 c2) := lt_min (lt_min h0 h3) (lt_min hc1_pos hc2_pos)
  set m := min (min y0 y3) (min c1 c2)
  have hm0 : m ≤ y0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hm3 : m ≤ y3 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hm1 : m ≤ c1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm2 : m ≤ c2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hsum : (1 - s) ^ 3 + 3 * s * (1 - s) ^ 2 + 3 * s ^ 2 * (1 - s) + s ^ 3 = 1 := by ring
  have h1m : 0 ≤ 1 - s := by linarith
  have hb0 : 0 ≤ (1 - s) ^ 3 := by positivity
  have hb1 : 0 ≤ 3 * s * (1 - s) ^ 2 := by positivity
  have hb2 : 0 ≤ 3 * s ^ 2 * (1 - s) := by positivity
  have hb3 : 0 ≤ s ^ 3 := by positivity
  nlinarith

/-- Exact quadratic Bernstein lower bound on `[lo, hi]`. -/
lemma quad_bernstein_ge {a0 a1 a2 lo hi M : ℝ} (hlo : lo ≤ hi)
    (h0 : M ≤ a0 + a1 * lo + a2 * lo ^ 2)
    (h1 : M ≤ a0 + a1 * hi + a2 * hi ^ 2)
    (hm : M ≤ 2 * (a0 + a1 * ((lo + hi) / 2) + a2 * ((lo + hi) / 2) ^ 2) -
        ((a0 + a1 * lo + a2 * lo ^ 2) + (a0 + a1 * hi + a2 * hi ^ 2)) / 2) :
    ∀ x : ℝ, lo ≤ x → x ≤ hi → M ≤ a0 + a1 * x + a2 * x ^ 2 := by
  intro x hx0 hx1
  by_cases heq : lo = hi
  · have : x = lo := le_antisymm (by linarith) hx0
    subst this; exact h0
  have hdx : 0 < hi - lo := lt_of_le_of_ne (sub_nonneg.mpr hlo) (fun h => heq (sub_eq_zero.mp h.symm).symm)
  let s : ℝ := (x - lo) / (hi - lo)
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hx0) (le_of_lt hdx)
  have hs1 : s ≤ 1 := (div_le_one hdx).mpr (by linarith)
  have hx_eq : x = (1 - s) * lo + s * hi := by dsimp only [s]; field_simp [ne_of_gt hdx]; ring
  set q0 := a0 + a1 * lo + a2 * lo ^ 2
  set q1 := a0 + a1 * hi + a2 * hi ^ 2
  set qm := 2 * (a0 + a1 * ((lo + hi) / 2) + a2 * ((lo + hi) / 2) ^ 2) - (q0 + q1) / 2
  have hid : a0 + a1 * x + a2 * x ^ 2 = (1 - s) ^ 2 * q0 + 2 * s * (1 - s) * qm + s ^ 2 * q1 := by
    rw [hx_eq]; dsimp only [q0, q1, qm]; ring
  rw [hid]
  have hsum : (1 - s) ^ 2 + 2 * s * (1 - s) + s ^ 2 = 1 := by ring
  have h1m : 0 ≤ 1 - s := by linarith
  have hb0 : 0 ≤ (1 - s) ^ 2 := by positivity
  have hb1 : 0 ≤ 2 * s * (1 - s) := by positivity
  have hb2 : 0 ≤ s ^ 2 := by positivity
  nlinarith

/-- Rational quadratic `Q(Z)` used in the coupled slice checker. -/
def qPolyRat (r : ℕ) (β d lam kap Z : ℚ) : ℚ :=
  let q := (r : ℚ) - 2
  let D := 1 - Z - 2 * d
  let h := β * (1 - Z - d) - d
  let v := h / (r : ℚ)
  let S := D - 2 * v
  h * (q * D - 2 * d) - kap * d * Z - lam * (v * (1 - 2 * d) - Z * (S - d))

/-- Rational cubic polynomial `p(t)` for endpoint `e ∈ {false, true}` on a slice `(D, v, A, B)`. -/
def slicePolyRat (d L lam kap γ D v A B : ℚ) (isUpper : Bool) (t : ℚ) : ℚ :=
  let u := t * d
  let w := if isUpper then L * (d - u) else 0
  let P := u + v + w
  let den := D + 2 * u + 2 * w
  B * den - (d - u) * ((lam * u - kap * w - A) * den + γ * P * P - lam * u * P)

/-- Direct Bernstein positivity test (no subdivision) on `[t0, t1]` in `ℚ`. -/
def checkCubicDirect (d L lam kap γ D v A B : ℚ) (isUpper : Bool) (t0 t1 : ℚ) : Bool :=
  let dt := (t1 - t0) / 3
  let y0 := slicePolyRat d L lam kap γ D v A B isUpper t0
  let y1 := slicePolyRat d L lam kap γ D v A B isUpper (t0 + dt)
  let y2 := slicePolyRat d L lam kap γ D v A B isUpper (t0 + 2 * dt)
  let y3 := slicePolyRat d L lam kap γ D v A B isUpper t1
  let x1 := 27 * y1 - 8 * y0 - y3
  let x2 := 27 * y2 - y0 - 8 * y3
  decide (0 < y0) && decide (0 < 2 * x1 - x2) && decide (0 < 2 * x2 - x1) && decide (0 < y3)

/-- Recursive cubic Bernstein positivity test in `ℚ` on `[t0, t1]` with depth budget `fuel`. -/
def checkCubicRat (d L lam kap γ D v A B : ℚ) (isUpper : Bool) : ℕ → ℚ → ℚ → Bool
  | fuel, t0, t1 =>
    if checkCubicDirect d L lam kap γ D v A B isUpper t0 t1 then
      true
    else
      match fuel with
      | 0 => false
      | fuel' + 1 =>
        let tm := (t0 + t1) / 2
        checkCubicRat d L lam kap γ D v A B isUpper fuel' t0 tm &&
        checkCubicRat d L lam kap γ D v A B isUpper fuel' tm t1

/-- Direct single-slice quadratic-$Z$ + cubic-$t$ Bernstein test on `[lo, hi]` in `ℚ`. -/
def checkSliceDirect (r : ℕ) (β d L lam kap lo hi : ℚ) : Bool :=
  let q := (r : ℚ) - 2
  let K := (r : ℚ) * ((r : ℚ) - 1) / q
  let cE := ((r : ℚ) - lam) / q
  let γ := ((r : ℚ) - 3 * lam) / 2
  let n := 1 - lo
  let D := 1 - hi - 2 * d
  let v := (β * (n - d) - d) / (r : ℚ)
  let q0 := qPolyRat r β d lam kap lo
  let q1 := qPolyRat r β d lam kap hi
  let qm := 2 * qPolyRat r β d lam kap ((lo + hi) / 2) - (q0 + q1) / 2
  let qLo := min (min q0 q1) qm
  let a0 := γ * v * v / D
  let a1 := γ * (v + L * d) ^ 2 / (D + 2 * L * d) - kap * L * d
  let A := max a0 a1
  let fVal := (r : ℚ) * d * d - K * d ^ 4 / ((n - d) * (n - 2 * d) + d * d) - cE * d ^ 4 / (n * (n - d))
  let B := (qLo - fVal - A) / ((r : ℚ) - 1)
  decide (0 < B) &&
  checkCubicRat d L lam kap γ D v A B false 5 0 1 &&
  checkCubicRat d L lam kap γ D v A B true 5 0 1

/-- Recursive quadratic-$Z$ + cubic-$t$ Bernstein slice checker in `ℚ` on `[lo, hi]`. -/
def checkSliceRat (r : ℕ) (β d L lam kap : ℚ) : ℕ → ℚ → ℚ → Bool
  | fuel, lo, hi =>
    if checkSliceDirect r β d L lam kap lo hi then
      true
    else
      match fuel with
      | 0 => false
      | fuel' + 1 =>
        let mid := (lo + hi) / 2
        checkSliceRat r β d L lam kap fuel' lo mid &&
        checkSliceRat r β d L lam kap fuel' mid hi

/-- Complete computable `Bool` verifier for a `CoupledCert` row over `ℚ`. -/
def checkCoupledCertRat (r : ℕ) (β d z L lam kap : ℚ) : Bool :=
  let q := (r : ℚ) - 2
  let K := (r : ℚ) * ((r : ℚ) - 1) / q
  let cE := ((r : ℚ) - lam) / q
  let γq := ((r : ℚ) - 3 * lam) / 2
  let N0 := 1 - z
  let D0 := N0 - 2 * d
  let h0 := β * (N0 - d) - d
  let S0 := D0 - 2 * h0 / (r : ℚ)
  let v0 := (β * (1 - d) - d) / (r : ℚ)
  decide (4 ≤ r) && decide (0 < d) && decide (0 < z) && decide (z < 1) &&
  decide (0 < L) && decide (L < 1) && decide (0 < β) && decide (0 < lam) && decide (0 ≤ kap) &&
  decide (0 < h0) && decide (d < S0) && decide (lam ≤ γq) && decide (2 * lam ≤ (r : ℚ)) &&
  decide (2 * d < q * D0) && decide (2 * v0 < D0) &&
  decide ((((r : ℚ) - 1) / 4 * d ^ 2 + d * z + v0) / S0 < z) &&
  decide ((1 - L) ^ 2 * (1 + 2 * (d + v0) / S0) < 1) &&
  decide ((r : ℚ) * d + ((r : ℚ) / 2) * (d + v0) ^ 2 / S0 < q * D0 - 2 * d) &&
  decide (0 < (r : ℚ) - 2 * K * d ^ 2 / ((N0 - d) * D0) - cE / N0 * (2 * d ^ 2 / (N0 - d) + d)) &&
  decide (0 < (r : ℚ) - 2 * K * d ^ 2 / ((N0 - d) * D0) ^ 3 - 2 * cE * d ^ 2 / (N0 - d) ^ 3) &&
  decide (((r : ℚ) / 2) * d ^ 2 / S0 < (r : ℚ) * d ^ 2 - K * d ^ 4 / ((N0 - d) * D0) - cE * d ^ 4 / (N0 * (N0 - d))) &&
  checkSliceRat r β d L lam kap 4 0 z

/-- Soundness of direct cubic Bernstein test `checkCubicDirect`. -/
lemma slicePoly_pos_of_checkCubicDirect (d L lam kap γ D v A B : ℚ) (isUpper : Bool)
    (t0 t1 : ℚ) (ht : t0 ≤ t1)
    (hchk : checkCubicDirect d L lam kap γ D v A B isUpper t0 t1 = true) :
    ∀ t : ℝ, (t0 : ℝ) ≤ t → t ≤ (t1 : ℝ) →
      0 < (B : ℝ) * ((D : ℝ) + 2 * (t * (d : ℝ)) + 2 * (if isUpper then (L : ℝ) * ((d : ℝ) - t * (d : ℝ)) else 0)) -
        ((d : ℝ) - t * (d : ℝ)) * ((((lam : ℝ) * (t * (d : ℝ)) -
          (kap : ℝ) * (if isUpper then (L : ℝ) * ((d : ℝ) - t * (d : ℝ)) else 0) - (A : ℝ)) *
          ((D : ℝ) + 2 * (t * (d : ℝ)) + 2 * (if isUpper then (L : ℝ) * ((d : ℝ) - t * (d : ℝ)) else 0))) +
          (γ : ℝ) * (t * (d : ℝ) + (v : ℝ) + (if isUpper then (L : ℝ) * ((d : ℝ) - t * (d : ℝ)) else 0)) *
            (t * (d : ℝ) + (v : ℝ) + (if isUpper then (L : ℝ) * ((d : ℝ) - t * (d : ℝ)) else 0)) -
          (lam : ℝ) * (t * (d : ℝ)) * (t * (d : ℝ) + (v : ℝ) + (if isUpper then (L : ℝ) * ((d : ℝ) - t * (d : ℝ)) else 0))) := by
  intro t ht0 ht1
  simp only [checkCubicDirect, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hy0, hx1⟩, hx2⟩, hy3⟩
  set dR : ℝ := (d : ℝ); set LR : ℝ := (L : ℝ); set lR : ℝ := (lam : ℝ)
  set kR : ℝ := (kap : ℝ); set gR : ℝ := (γ : ℝ); set DR : ℝ := (D : ℝ)
  set vR : ℝ := (v : ℝ); set AR : ℝ := (A : ℝ); set BR : ℝ := (B : ℝ)
  let eR : ℝ := if isUpper then LR else 0
  let a0 : ℝ := BR * (DR + 2 * eR * dR) -
    dR * ((-kR * eR * dR - AR) * (DR + 2 * eR * dR) + gR * (vR + eR * dR) ^ 2)
  let a1 : ℝ := BR * (2 * dR * (1 - eR)) -
    dR * ((lR * dR + kR * eR * dR) * (DR + 2 * eR * dR) +
          (-kR * eR * dR - AR) * (2 * dR * (1 - eR)) +
          2 * gR * (vR + eR * dR) * (dR * (1 - eR)) - lR * dR * (vR + eR * dR)) +
    dR * ((-kR * eR * dR - AR) * (DR + 2 * eR * dR) + gR * (vR + eR * dR) ^ 2)
  let a2 : ℝ := -dR * ((lR * dR + kR * eR * dR) * (2 * dR * (1 - eR)) +
          gR * (dR * (1 - eR)) ^ 2 - lR * dR * (dR * (1 - eR))) +
    dR * ((lR * dR + kR * eR * dR) * (DR + 2 * eR * dR) +
          (-kR * eR * dR - AR) * (2 * dR * (1 - eR)) +
          2 * gR * (vR + eR * dR) * (dR * (1 - eR)) - lR * dR * (vR + eR * dR))
  let a3 : ℝ := dR * ((lR * dR + kR * eR * dR) * (2 * dR * (1 - eR)) +
          gR * (dR * (1 - eR)) ^ 2 - lR * dR * (dR * (1 - eR)))
  have hpoly_eq : ∀ s : ℝ,
      BR * (DR + 2 * (s * dR) + 2 * (if isUpper then LR * (dR - s * dR) else 0)) -
      (dR - s * dR) * (((lR * (s * dR) - kR * (if isUpper then LR * (dR - s * dR) else 0) - AR) *
        (DR + 2 * (s * dR) + 2 * (if isUpper then LR * (dR - s * dR) else 0))) +
        gR * (s * dR + vR + (if isUpper then LR * (dR - s * dR) else 0)) *
          (s * dR + vR + (if isUpper then LR * (dR - s * dR) else 0)) -
        lR * (s * dR) * (s * dR + vR + (if isUpper then LR * (dR - s * dR) else 0))) =
      a0 + a1 * s + a2 * s ^ 2 + a3 * s ^ 3 := fun s => by
    cases isUpper <;> simp only [eR, a0, a1, a2, a3, Bool.false_eq_true, ↓reduceIte] <;> ring
  have hrat_eq : ∀ q : ℚ, (slicePolyRat d L lam kap γ D v A B isUpper q : ℝ) =
      a0 + a1 * (q : ℝ) + a2 * (q : ℝ) ^ 2 + a3 * (q : ℝ) ^ 3 := fun q => by
    rw [← hpoly_eq (q : ℝ)]
    cases isUpper <;> simp [slicePolyRat, dR, LR, lR, kR, gR, DR, vR, AR, BR]
  have h0' : 0 < a0 + a1 * (t0 : ℝ) + a2 * (t0 : ℝ) ^ 2 + a3 * (t0 : ℝ) ^ 3 := by
    rw [← hrat_eq t0]; exact_mod_cast hy0
  have h3' : 0 < a0 + a1 * (t1 : ℝ) + a2 * (t1 : ℝ) ^ 2 + a3 * (t1 : ℝ) ^ 3 := by
    rw [← hrat_eq t1]; exact_mod_cast hy3
  have h1q : ((t0 + (t1 - t0) / 3 : ℚ) : ℝ) = (t0 : ℝ) + ((t1 : ℝ) - (t0 : ℝ)) / 3 := by push_cast; ring
  have h2q : ((t0 + 2 * ((t1 - t0) / 3) : ℚ) : ℝ) = (t0 : ℝ) + 2 * ((t1 : ℝ) - (t0 : ℝ)) / 3 := by push_cast; ring
  have hc1' : 0 < 2 * (27 * (a0 + a1 * ((t0 : ℝ) + ((t1 : ℝ) - (t0 : ℝ)) / 3) +
          a2 * ((t0 : ℝ) + ((t1 : ℝ) - (t0 : ℝ)) / 3) ^ 2 +
          a3 * ((t0 : ℝ) + ((t1 : ℝ) - (t0 : ℝ)) / 3) ^ 3) -
        8 * (a0 + a1 * (t0 : ℝ) + a2 * (t0 : ℝ) ^ 2 + a3 * (t0 : ℝ) ^ 3) -
        (a0 + a1 * (t1 : ℝ) + a2 * (t1 : ℝ) ^ 2 + a3 * (t1 : ℝ) ^ 3)) -
      (27 * (a0 + a1 * ((t0 : ℝ) + 2 * ((t1 : ℝ) - (t0 : ℝ)) / 3) +
          a2 * ((t0 : ℝ) + 2 * ((t1 : ℝ) - (t0 : ℝ)) / 3) ^ 2 +
          a3 * ((t0 : ℝ) + 2 * ((t1 : ℝ) - (t0 : ℝ)) / 3) ^ 3) -
        (a0 + a1 * (t0 : ℝ) + a2 * (t0 : ℝ) ^ 2 + a3 * (t0 : ℝ) ^ 3) -
        8 * (a0 + a1 * (t1 : ℝ) + a2 * (t1 : ℝ) ^ 2 + a3 * (t1 : ℝ) ^ 3)) := by
    rw [← h1q, ← h2q, ← hrat_eq t0, ← hrat_eq t1,
        ← hrat_eq (t0 + (t1 - t0) / 3), ← hrat_eq (t0 + 2 * ((t1 - t0) / 3))]
    exact_mod_cast hx1
  have hc2' : 0 < 2 * (27 * (a0 + a1 * ((t0 : ℝ) + 2 * ((t1 : ℝ) - (t0 : ℝ)) / 3) +
          a2 * ((t0 : ℝ) + 2 * ((t1 : ℝ) - (t0 : ℝ)) / 3) ^ 2 +
          a3 * ((t0 : ℝ) + 2 * ((t1 : ℝ) - (t0 : ℝ)) / 3) ^ 3) -
        (a0 + a1 * (t0 : ℝ) + a2 * (t0 : ℝ) ^ 2 + a3 * (t0 : ℝ) ^ 3) -
        8 * (a0 + a1 * (t1 : ℝ) + a2 * (t1 : ℝ) ^ 2 + a3 * (t1 : ℝ) ^ 3)) -
      (27 * (a0 + a1 * ((t0 : ℝ) + ((t1 : ℝ) - (t0 : ℝ)) / 3) +
          a2 * ((t0 : ℝ) + ((t1 : ℝ) - (t0 : ℝ)) / 3) ^ 2 +
          a3 * ((t0 : ℝ) + ((t1 : ℝ) - (t0 : ℝ)) / 3) ^ 3) -
        8 * (a0 + a1 * (t0 : ℝ) + a2 * (t0 : ℝ) ^ 2 + a3 * (t0 : ℝ) ^ 3) -
        (a0 + a1 * (t1 : ℝ) + a2 * (t1 : ℝ) ^ 2 + a3 * (t1 : ℝ) ^ 3)) := by
    rw [← h1q, ← h2q, ← hrat_eq t0, ← hrat_eq t1,
        ← hrat_eq (t0 + (t1 - t0) / 3), ← hrat_eq (t0 + 2 * ((t1 - t0) / 3))]
    exact_mod_cast hx2
  rw [hpoly_eq t]
  exact cubic_bernstein_pos (by exact_mod_cast ht) h0' h3' hc1' hc2' t ht0 ht1

/-- Soundness of `checkCubicRat`: if `checkCubicRat ... = true`, then the real slice polynomial
is strictly positive on `[t0, t1]`. -/
lemma slicePoly_pos_of_checkCubicRat (d L lam kap γ D v A B : ℚ) (isUpper : Bool) :
    ∀ (fuel : ℕ) (t0 t1 : ℚ), t0 ≤ t1 →
      checkCubicRat d L lam kap γ D v A B isUpper fuel t0 t1 = true →
      ∀ t : ℝ, (t0 : ℝ) ≤ t → t ≤ (t1 : ℝ) →
        0 < (B : ℝ) * ((D : ℝ) + 2 * (t * (d : ℝ)) + 2 * (if isUpper then (L : ℝ) * ((d : ℝ) - t * (d : ℝ)) else 0)) -
          ((d : ℝ) - t * (d : ℝ)) * ((((lam : ℝ) * (t * (d : ℝ)) -
            (kap : ℝ) * (if isUpper then (L : ℝ) * ((d : ℝ) - t * (d : ℝ)) else 0) - (A : ℝ)) *
            ((D : ℝ) + 2 * (t * (d : ℝ)) + 2 * (if isUpper then (L : ℝ) * ((d : ℝ) - t * (d : ℝ)) else 0))) +
            (γ : ℝ) * (t * (d : ℝ) + (v : ℝ) + (if isUpper then (L : ℝ) * ((d : ℝ) - t * (d : ℝ)) else 0)) *
              (t * (d : ℝ) + (v : ℝ) + (if isUpper then (L : ℝ) * ((d : ℝ) - t * (d : ℝ)) else 0)) -
            (lam : ℝ) * (t * (d : ℝ)) * (t * (d : ℝ) + (v : ℝ) + (if isUpper then (L : ℝ) * ((d : ℝ) - t * (d : ℝ)) else 0))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t0 t1 ht hchk
    unfold checkCubicRat at hchk
    split_ifs at hchk with hdir
    exact slicePoly_pos_of_checkCubicDirect d L lam kap γ D v A B isUpper t0 t1 ht hdir
  | succ fuel' ih =>
    intro t0 t1 ht hchk t ht0 ht1
    unfold checkCubicRat at hchk
    split_ifs at hchk with hdir
    · exact slicePoly_pos_of_checkCubicDirect d L lam kap γ D v A B isUpper t0 t1 ht hdir t ht0 ht1
    · rw [Bool.and_eq_true] at hchk
      let tm : ℚ := (t0 + t1) / 2
      by_cases hle : t ≤ (tm : ℝ)
      · exact ih t0 tm (by dsimp only [tm]; linarith) hchk.1 t ht0 hle
      · exact ih tm t1 (by dsimp only [tm]; linarith) hchk.2 t (le_of_not_ge hle) ht1

/-- Convexity of `w ↦ (γ * (u + v + w)^2 - lam * u * (u + v + w)) / (D + 2*u + 2*w) - kap * w`
on `[0, Wmax]` whenever `0 < D`, `2 * v < D`, `0 ≤ u`, `0 ≤ lam ≤ γ`. -/
lemma slice_j_convex_w {γ lam kap D v u Wmax w : ℝ}
    (hD : 0 < D) (hv : 2 * v < D) (hu : 0 ≤ u) (hlam : 0 ≤ lam) (hγ : lam ≤ γ)
    (hw0 : 0 ≤ w) (hw1 : w ≤ Wmax) :
    (γ * (u + v + w) ^ 2 - lam * u * (u + v + w)) / (D + 2 * u + 2 * w) - kap * w ≤
      max ((γ * (u + v) ^ 2 - lam * u * (u + v)) / (D + 2 * u))
          ((γ * (u + v + Wmax) ^ 2 - lam * u * (u + v + Wmax)) / (D + 2 * u + 2 * Wmax) - kap * Wmax) := by
  by_cases hW0 : Wmax = 0
  · have hwz : w = 0 := le_antisymm (by linarith) hw0
    subst hwz; simp
  have hWpos : 0 < Wmax := lt_of_le_of_ne (le_trans hw0 hw1) (Ne.symm hW0)
  let s : ℝ := w / Wmax
  have hs0 : 0 ≤ s := div_nonneg hw0 (le_of_lt hWpos)
  have hs1 : s ≤ 1 := (div_le_one hWpos).mpr hw1
  have hw_eq : w = s * Wmax := by dsimp only [s]; field_simp [ne_of_gt hWpos]
  let y0 : ℝ := D + 2 * u
  let y1 : ℝ := D + 2 * u + 2 * Wmax
  let y : ℝ := D + 2 * u + 2 * w
  have hy0 : 0 < y0 := by dsimp only [y0]; linarith
  have hy1 : 0 < y1 := by dsimp only [y1]; linarith
  have hy : 0 < y := by dsimp only [y]; linarith
  have hy_eq : y = (1 - s) * y0 + s * y1 := by dsimp only [y, y0, y1]; rw [hw_eq]; ring
  let c1 : ℝ := v - D / 2
  have hc1_neg : c1 < 0 := by dsimp only [c1]; linarith
  have hγ_nn : 0 ≤ γ := le_trans hlam hγ
  have hnum_nn : 0 ≤ c1 * (γ * c1 - lam * u) := by
    have h1 : γ * c1 - lam * u ≤ 0 := by nlinarith
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt hc1_neg) h1
  -- Decompose f(x) = (γ/4)*y(x) + const + c1*(γ*c1 - lam*u)/y(x) - kap*x
  have hdecomp : ∀ x : ℝ, 0 < D + 2 * u + 2 * x →
      (γ * (u + v + x) ^ 2 - lam * u * (u + v + x)) / (D + 2 * u + 2 * x) - kap * x =
      (γ / 4) * (D + 2 * u + 2 * x) + (γ * c1 - lam * u / 2) +
      c1 * (γ * c1 - lam * u) / (D + 2 * u + 2 * x) - kap * x := fun x hx => by
    have hne : D + 2 * u + 2 * x ≠ 0 := ne_of_gt hx
    apply mul_left_cancel₀ hne
    have h1 : (D + 2 * u + 2 * x) * ((γ * (u + v + x) ^ 2 - lam * u * (u + v + x)) / (D + 2 * u + 2 * x) - kap * x) =
        γ * (u + v + x) ^ 2 - lam * u * (u + v + x) - (D + 2 * u + 2 * x) * (kap * x) := by
      rw [mul_sub, mul_div_cancel₀ _ hne]
    have h2 : (D + 2 * u + 2 * x) * ((γ / 4) * (D + 2 * u + 2 * x) + (γ * c1 - lam * u / 2) +
        c1 * (γ * c1 - lam * u) / (D + 2 * u + 2 * x) - kap * x) =
        (D + 2 * u + 2 * x) * ((γ / 4) * (D + 2 * u + 2 * x) + (γ * c1 - lam * u / 2)) +
        c1 * (γ * c1 - lam * u) - (D + 2 * u + 2 * x) * (kap * x) := by
      rw [mul_sub, mul_add, mul_div_cancel₀ _ hne]
    rw [h1, h2]; dsimp only [c1]; ring
  have hinv_conv : 1 / y ≤ (1 - s) * (1 / y0) + s * (1 / y1) := by
    have hdiff : (1 - s) * (1 / y0) + s * (1 / y1) - 1 / y =
        s * (1 - s) * (y1 - y0) ^ 2 / (y0 * y1 * y) := by
      have hne0 : y0 ≠ 0 := ne_of_gt hy0
      have hne1 : y1 ≠ 0 := ne_of_gt hy1
      have hney : y ≠ 0 := ne_of_gt hy
      field_simp
      rw [hy_eq]; ring
    have hnn : 0 ≤ s * (1 - s) * (y1 - y0) ^ 2 / (y0 * y1 * y) := by
      have h1m : 0 ≤ 1 - s := by linarith
      positivity
    linarith
  have hconv : (γ * (u + v + w) ^ 2 - lam * u * (u + v + w)) / y - kap * w ≤
      (1 - s) * ((γ * (u + v) ^ 2 - lam * u * (u + v)) / y0) +
      s * ((γ * (u + v + Wmax) ^ 2 - lam * u * (u + v + Wmax)) / y1 - kap * Wmax) := by
    have h0 := hdecomp 0 (by simpa [y0] using hy0)
    have h1 := hdecomp Wmax (by simpa [y1] using hy1)
    have hw_d := hdecomp w (by simpa [y] using hy)
    simp only [add_zero, mul_zero, sub_zero] at h0
    have hscaled : c1 * (γ * c1 - lam * u) / y ≤
        (1 - s) * (c1 * (γ * c1 - lam * u) / y0) + s * (c1 * (γ * c1 - lam * u) / y1) := by
      have := mul_le_mul_of_nonneg_left hinv_conv hnum_nn
      linarith [show c1 * (γ * c1 - lam * u) * (1 / y) = c1 * (γ * c1 - lam * u) / y by ring,
                show c1 * (γ * c1 - lam * u) * ((1 - s) * (1 / y0) + s * (1 / y1)) =
                  (1 - s) * (c1 * (γ * c1 - lam * u) / y0) + s * (c1 * (γ * c1 - lam * u) / y1) by ring]
    dsimp only [y, y0, y1] at hy_eq hscaled ⊢
    rw [hw_d, h0, h1]
    have hlin : (γ / 4) * (D + 2 * u + 2 * w) + (γ * c1 - lam * u / 2) - kap * w =
        (1 - s) * ((γ / 4) * (D + 2 * u) + (γ * c1 - lam * u / 2)) +
        s * ((γ / 4) * (D + 2 * u + 2 * Wmax) + (γ * c1 - lam * u / 2) - kap * Wmax) := by
      rw [hw_eq]; ring
    linarith
  have h1m : 0 ≤ 1 - s := by linarith
  have hmax_l := le_max_left ((γ * (u + v) ^ 2 - lam * u * (u + v)) / y0)
    ((γ * (u + v + Wmax) ^ 2 - lam * u * (u + v + Wmax)) / y1 - kap * Wmax)
  have hmax_r := le_max_right ((γ * (u + v) ^ 2 - lam * u * (u + v)) / y0)
    ((γ * (u + v + Wmax) ^ 2 - lam * u * (u + v + Wmax)) / y1 - kap * Wmax)
  calc (γ * (u + v + w) ^ 2 - lam * u * (u + v + w)) / y - kap * w
      ≤ (1 - s) * ((γ * (u + v) ^ 2 - lam * u * (u + v)) / y0) +
        s * ((γ * (u + v + Wmax) ^ 2 - lam * u * (u + v + Wmax)) / y1 - kap * Wmax) := hconv
    _ ≤ (1 - s) * max _ _ + s * max _ _ :=
        add_le_add (mul_le_mul_of_nonneg_left hmax_l h1m) (mul_le_mul_of_nonneg_left hmax_r hs0)
    _ = max _ _ := by ring

set_option maxHeartbeats 600000 in
/-- Soundness of direct single-slice test `checkSliceDirect`. -/
lemma slice_sound_of_checkSliceDirect (r : ℕ) (β d z L lam kap : ℚ)
    (hr : 4 ≤ r) (hd : 0 < d) (hL0 : 0 < L) (hβ0 : 0 < β) (hlam0 : 0 < lam)
    (hγ : lam ≤ ((r : ℚ) - 3 * lam) / 2)
    (hh0 : 0 < β * (1 - z - d) - d)
    (hD0 : 0 < 1 - z - 2 * d)
    (hv0 : 2 * ((β * (1 - d) - d) / (r : ℚ)) < 1 - z - 2 * d)
    (lo hi : ℚ) (hlo0 : 0 ≤ lo) (hlo_hi : lo ≤ hi) (hhi_z : hi ≤ z)
    (hchk : checkSliceDirect r β d L lam kap lo hi = true) :
    ∀ Z : ℝ, (lo : ℝ) ≤ Z → Z ≤ (hi : ℝ) →
      let N := 1 - Z
      let D := N - 2 * (d : ℝ)
      let h := (β : ℝ) * (N - (d : ℝ)) - (d : ℝ)
      let v := h / (r : ℝ)
      let S := D - 2 * v
      let q := (r : ℝ) - 2
      let K := (r : ℝ) * ((r : ℝ) - 1) / q
      let cE := ((r : ℝ) - (lam : ℝ)) / q
      let γ := ((r : ℝ) - 3 * (lam : ℝ)) / 2
      ∃ A B : ℝ, 0 < B ∧
        (∀ w : ℝ, 0 ≤ w → w ≤ (L : ℝ) * (d : ℝ) → γ * (v + w) ^ 2 / (D + 2 * w) - (kap : ℝ) * w ≤ A) ∧
        ((r : ℝ) - 1) * B ≤ h * (q * D - 2 * (d : ℝ)) -
          ((r : ℝ) * (d : ℝ) ^ 2 - K * (d : ℝ) ^ 4 / ((N - (d : ℝ)) * D + (d : ℝ) ^ 2) -
            cE * (d : ℝ) ^ 4 / (N * (N - (d : ℝ)))) -
          (kap : ℝ) * (d : ℝ) * Z - (lam : ℝ) * (v * (1 - 2 * (d : ℝ)) - Z * (S - (d : ℝ))) - A ∧
        (∀ u w : ℝ, 0 ≤ u → u ≤ (d : ℝ) → 0 ≤ w → w ≤ (L : ℝ) * ((d : ℝ) - u) →
          ((d : ℝ) - u) * ((lam : ℝ) * u - (kap : ℝ) * w +
            (γ * (u + v + w) ^ 2 - (lam : ℝ) * u * (u + v + w)) / (D + 2 * u + 2 * w) - A) < B) := by
  intro Z hZlo hZhi
  simp only [checkSliceDirect, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hB_pos_q, hcub0⟩, hcub1⟩
  set q : ℚ := (r : ℚ) - 2
  set K : ℚ := (r : ℚ) * ((r : ℚ) - 1) / q
  set cE : ℚ := ((r : ℚ) - lam) / q
  set γq : ℚ := ((r : ℚ) - 3 * lam) / 2
  set nq : ℚ := 1 - lo
  set Dq : ℚ := 1 - hi - 2 * d
  set vq : ℚ := (β * (nq - d) - d) / (r : ℚ)
  set q0 : ℚ := qPolyRat r β d lam kap lo
  set q1 : ℚ := qPolyRat r β d lam kap hi
  set qm : ℚ := 2 * qPolyRat r β d lam kap ((lo + hi) / 2) - (q0 + q1) / 2
  set qLo : ℚ := min (min q0 q1) qm
  set Aq : ℚ := max (γq * vq * vq / Dq) (γq * (vq + L * d) ^ 2 / (Dq + 2 * L * d) - kap * L * d)
  set fVal : ℚ := (r : ℚ) * d * d - K * d ^ 4 / ((nq - d) * (nq - 2 * d) + d * d) - cE * d ^ 4 / (nq * (nq - d))
  set Bq : ℚ := (qLo - fVal - Aq) / ((r : ℚ) - 1)
  have hr4R : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL0
  have hβR : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ0
  have hlamR : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam0
  have hγR : (lam : ℝ) ≤ ((r : ℝ) - 3 * (lam : ℝ)) / 2 := by exact_mod_cast hγ
  have hDq_pos : (0 : ℝ) < (Dq : ℝ) := by
    have h1 : (0 : ℝ) < 1 - (z : ℝ) - 2 * (d : ℝ) := by exact_mod_cast hD0
    have h2 : (hi : ℝ) ≤ (z : ℝ) := by exact_mod_cast hhi_z
    have h3 : (Dq : ℝ) = 1 - (hi : ℝ) - 2 * (d : ℝ) := by dsimp only [Dq]; push_cast; ring
    linarith
  have hvq_half : 2 * (vq : ℝ) < (Dq : ℝ) := by
    have h1 : 2 * (((β : ℝ) * (1 - (d : ℝ)) - (d : ℝ)) / (r : ℝ)) < 1 - (z : ℝ) - 2 * (d : ℝ) := by
      exact_mod_cast hv0
    have h2 : (0 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo0
    have h3 : (hi : ℝ) ≤ (z : ℝ) := by exact_mod_cast hhi_z
    have h4 : (vq : ℝ) = ((β : ℝ) * (1 - (lo : ℝ) - (d : ℝ)) - (d : ℝ)) / (r : ℝ) := by
      dsimp only [vq, nq]; push_cast; ring
    have h5 : (Dq : ℝ) = 1 - (hi : ℝ) - 2 * (d : ℝ) := by dsimp only [Dq]; push_cast; ring
    have h6 : (vq : ℝ) ≤ ((β : ℝ) * (1 - (d : ℝ)) - (d : ℝ)) / (r : ℝ) := by
      rw [h4]; apply div_le_div_of_nonneg_right _ (by linarith); nlinarith
    linarith
  have hv_le_vq : ((β : ℝ) * (1 - Z - (d : ℝ)) - (d : ℝ)) / (r : ℝ) ≤ (vq : ℝ) := by
    have h4 : (vq : ℝ) = ((β : ℝ) * (1 - (lo : ℝ) - (d : ℝ)) - (d : ℝ)) / (r : ℝ) := by
      dsimp only [vq, nq]; push_cast; ring
    rw [h4]; apply div_le_div_of_nonneg_right _ (by linarith); nlinarith
  have hv_nn : 0 ≤ ((β : ℝ) * (1 - Z - (d : ℝ)) - (d : ℝ)) / (r : ℝ) := by
    have h1 : (0 : ℝ) < (β : ℝ) * (1 - (z : ℝ) - (d : ℝ)) - (d : ℝ) := by exact_mod_cast hh0
    have h2 : (hi : ℝ) ≤ (z : ℝ) := by exact_mod_cast hhi_z
    apply div_nonneg _ (by linarith); nlinarith
  have hDq_le_D : (Dq : ℝ) ≤ 1 - Z - 2 * (d : ℝ) := by
    have h5 : (Dq : ℝ) = 1 - (hi : ℝ) - 2 * (d : ℝ) := by dsimp only [Dq]; push_cast; ring
    linarith
  refine ⟨(Aq : ℝ), (Bq : ℝ), by exact_mod_cast hB_pos_q, ?_, ?_, ?_⟩
  · -- 1. Bound for u = 0, w ∈ [0, L*d]
    intro w hw0 hw1
    set vR := ((β : ℝ) * (1 - Z - (d : ℝ)) - (d : ℝ)) / (r : ℝ)
    set DR := 1 - Z - 2 * (d : ℝ)
    have hmono : ((r : ℝ) - 3 * (lam : ℝ)) / 2 * (vR + w) ^ 2 / (DR + 2 * w) - (kap : ℝ) * w ≤
        ((r : ℝ) - 3 * (lam : ℝ)) / 2 * ((vq : ℝ) + w) ^ 2 / ((Dq : ℝ) + 2 * w) - (kap : ℝ) * w := by
      have hsq : (vR + w) ^ 2 ≤ ((vq : ℝ) + w) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h1 : ((r : ℝ) - 3 * (lam : ℝ)) / 2 * (vR + w) ^ 2 / (DR + 2 * w) ≤
          ((r : ℝ) - 3 * (lam : ℝ)) / 2 * ((vq : ℝ) + w) ^ 2 / ((Dq : ℝ) + 2 * w) :=
        div_le_div₀ (mul_nonneg (by linarith) (sq_nonneg _)) (mul_le_mul_of_nonneg_left hsq (by linarith)) (by linarith) (by linarith)
      linarith
    have hconv := slice_j_convex_w (γ := ((r : ℝ) - 3 * (lam : ℝ)) / 2) (lam := (lam : ℝ))
      (kap := (kap : ℝ)) (D := (Dq : ℝ)) (v := (vq : ℝ)) (u := 0) (Wmax := (L : ℝ) * (d : ℝ))
      hDq_pos hvq_half (le_refl 0) (le_of_lt hlamR) hγR hw0 hw1
    simp only [zero_add, mul_zero, zero_mul, sub_zero, add_zero] at hconv
    have hAq_eq : (Aq : ℝ) = max (((r : ℝ) - 3 * (lam : ℝ)) / 2 * (vq : ℝ) ^ 2 / (Dq : ℝ))
        (((r : ℝ) - 3 * (lam : ℝ)) / 2 * ((vq : ℝ) + (L : ℝ) * (d : ℝ)) ^ 2 /
          ((Dq : ℝ) + 2 * ((L : ℝ) * (d : ℝ))) - (kap : ℝ) * ((L : ℝ) * (d : ℝ))) := by
      dsimp only [Aq, γq]; push_cast; ring_nf
    rw [hAq_eq]; exact le_trans hmono hconv
  · -- 2. Bound for (r - 1) * B ≤ Q(Z) - f(N) - A
    have hQ_ge : (qLo : ℝ) ≤
        ((β : ℝ) * (1 - Z - (d : ℝ)) - (d : ℝ)) * (((r : ℝ) - 2) * (1 - Z - 2 * (d : ℝ)) - 2 * (d : ℝ)) -
        (kap : ℝ) * (d : ℝ) * Z -
        (lam : ℝ) * (((β : ℝ) * (1 - Z - (d : ℝ)) - (d : ℝ)) / (r : ℝ) * (1 - 2 * (d : ℝ)) -
          Z * ((1 - Z - 2 * (d : ℝ)) - 2 * (((β : ℝ) * (1 - Z - (d : ℝ)) - (d : ℝ)) / (r : ℝ)) - (d : ℝ))) := by
      -- Write Q(x) as a0 + a1*x + a2*x^2
      let qr : ℝ := (r : ℝ) - 2
      let bR : ℝ := (β : ℝ); let dR : ℝ := (d : ℝ); let lR : ℝ := (lam : ℝ)
      let kR : ℝ := (kap : ℝ); let rR : ℝ := (r : ℝ)
      let c0 : ℝ := (bR * (1 - dR) - dR) * (qr * (1 - 2 * dR) - 2 * dR) -
        lR * ((bR * (1 - dR) - dR) / rR * (1 - 2 * dR))
      let c1 : ℝ := -bR * (qr * (1 - 2 * dR) - 2 * dR) - (bR * (1 - dR) - dR) * qr -
        kR * dR + lR * (bR / rR * (1 - 2 * dR) + (1 - 3 * dR - 2 * (bR * (1 - dR) - dR) / rR))
      let c2 : ℝ := bR * qr + lR * (2 * bR / rR - 1)
      have hQ_id : ∀ x : ℝ,
          (bR * (1 - x - dR) - dR) * (qr * (1 - x - 2 * dR) - 2 * dR) - kR * dR * x -
          lR * ((bR * (1 - x - dR) - dR) / rR * (1 - 2 * dR) -
            x * ((1 - x - 2 * dR) - 2 * ((bR * (1 - x - dR) - dR) / rR) - dR)) =
          c0 + c1 * x + c2 * x ^ 2 := fun x => by
        dsimp only [c0, c1, c2]; ring
      have hQ_rat : ∀ t : ℚ, (qPolyRat r β d lam kap t : ℝ) = c0 + c1 * (t : ℝ) + c2 * (t : ℝ) ^ 2 := fun t => by
        rw [← hQ_id (t : ℝ)]
        simp only [qPolyRat, qr, bR, dR, lR, kR, rR]; push_cast; ring
      have hmid_cast : (((lo + hi) / 2 : ℚ) : ℝ) = ((lo : ℝ) + (hi : ℝ)) / 2 := by push_cast; ring
      have hq0_le : (qLo : ℝ) ≤ c0 + c1 * (lo : ℝ) + c2 * (lo : ℝ) ^ 2 := by
        rw [← hQ_rat lo]; exact_mod_cast le_trans (min_le_left _ _) (min_le_left _ _)
      have hq1_le : (qLo : ℝ) ≤ c0 + c1 * (hi : ℝ) + c2 * (hi : ℝ) ^ 2 := by
        rw [← hQ_rat hi]; exact_mod_cast le_trans (min_le_left _ _) (min_le_right _ _)
      have hqm_le : (qLo : ℝ) ≤ 2 * (c0 + c1 * (((lo : ℝ) + (hi : ℝ)) / 2) +
          c2 * (((lo : ℝ) + (hi : ℝ)) / 2) ^ 2) -
          ((c0 + c1 * (lo : ℝ) + c2 * (lo : ℝ) ^ 2) + (c0 + c1 * (hi : ℝ) + c2 * (hi : ℝ) ^ 2)) / 2 := by
        rw [← hmid_cast, ← hQ_rat ((lo + hi) / 2), ← hQ_rat lo, ← hQ_rat hi]
        exact_mod_cast min_le_right (min q0 q1) qm
      rw [hQ_id Z]
      exact quad_bernstein_ge (by exact_mod_cast hlo_hi) hq0_le hq1_le hqm_le Z hZlo hZhi
    -- Monotonicity of f(N) ≤ fVal (since N = 1 - Z ≤ 1 - lo = nq)
    have hf_le : (r : ℝ) * (d : ℝ) ^ 2 -
        ((r : ℝ) * ((r : ℝ) - 1) / ((r : ℝ) - 2)) * (d : ℝ) ^ 4 /
          ((1 - Z - (d : ℝ)) * (1 - Z - 2 * (d : ℝ)) + (d : ℝ) ^ 2) -
        (((r : ℝ) - (lam : ℝ)) / ((r : ℝ) - 2)) * (d : ℝ) ^ 4 / ((1 - Z) * (1 - Z - (d : ℝ))) ≤
        (fVal : ℝ) := by
      have hN_le : 1 - Z ≤ (nq : ℝ) := by dsimp only [nq]; push_cast; linarith
      have hN_gt2d : 2 * (d : ℝ) < 1 - Z := by linarith
      have hK_nn : 0 ≤ (r : ℝ) * ((r : ℝ) - 1) / ((r : ℝ) - 2) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have hcE_nn : 0 ≤ ((r : ℝ) - (lam : ℝ)) / ((r : ℝ) - 2) := by
        have : 2 * (lam : ℝ) ≤ (r : ℝ) := by linarith
        apply div_nonneg (by linarith) (by linarith)
      have hden1 : (1 - Z - (d : ℝ)) * (1 - Z - 2 * (d : ℝ)) + (d : ℝ) ^ 2 ≤
          ((nq : ℝ) - (d : ℝ)) * ((nq : ℝ) - 2 * (d : ℝ)) + (d : ℝ) ^ 2 := by nlinarith
      have hden2 : (1 - Z) * (1 - Z - (d : ℝ)) ≤ (nq : ℝ) * ((nq : ℝ) - (d : ℝ)) := by nlinarith
      have h1 : ((r : ℝ) * ((r : ℝ) - 1) / ((r : ℝ) - 2)) * (d : ℝ) ^ 4 /
            (((nq : ℝ) - (d : ℝ)) * ((nq : ℝ) - 2 * (d : ℝ)) + (d : ℝ) ^ 2) ≤
          ((r : ℝ) * ((r : ℝ) - 1) / ((r : ℝ) - 2)) * (d : ℝ) ^ 4 /
            ((1 - Z - (d : ℝ)) * (1 - Z - 2 * (d : ℝ)) + (d : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by nlinarith) hden1
      have h2 : (((r : ℝ) - (lam : ℝ)) / ((r : ℝ) - 2)) * (d : ℝ) ^ 4 / ((nq : ℝ) * ((nq : ℝ) - (d : ℝ))) ≤
          (((r : ℝ) - (lam : ℝ)) / ((r : ℝ) - 2)) * (d : ℝ) ^ 4 / ((1 - Z) * (1 - Z - (d : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) (by nlinarith) hden2
      have hfVal_eq : (fVal : ℝ) = (r : ℝ) * (d : ℝ) ^ 2 -
          ((r : ℝ) * ((r : ℝ) - 1) / ((r : ℝ) - 2)) * (d : ℝ) ^ 4 /
            (((nq : ℝ) - (d : ℝ)) * ((nq : ℝ) - 2 * (d : ℝ)) + (d : ℝ) ^ 2) -
          (((r : ℝ) - (lam : ℝ)) / ((r : ℝ) - 2)) * (d : ℝ) ^ 4 / ((nq : ℝ) * ((nq : ℝ) - (d : ℝ))) := by
        dsimp only [fVal, K, cE, q]; push_cast; ring
      linarith
    have hBq_eq : ((r : ℝ) - 1) * (Bq : ℝ) = (qLo : ℝ) - (fVal : ℝ) - (Aq : ℝ) := by
      dsimp only [Bq]; push_cast
      have hne : (r : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hne]
    linarith
  · -- 3. Bound for u ∈ [0, d], w ∈ [0, L*(d - u)]
    intro u w hu0 hud hw0 hw1
    set vR := ((β : ℝ) * (1 - Z - (d : ℝ)) - (d : ℝ)) / (r : ℝ)
    set DR := 1 - Z - 2 * (d : ℝ)
    set γR := ((r : ℝ) - 3 * (lam : ℝ)) / 2
    -- Step 3a: replace vR by vq and DR by Dq (only increases j(u, w))
    have hstep1 : (γR * (u + vR + w) ^ 2 - (lam : ℝ) * u * (u + vR + w)) / (DR + 2 * u + 2 * w) ≤
        (γR * (u + (vq : ℝ) + w) ^ 2 - (lam : ℝ) * u * (u + (vq : ℝ) + w)) / ((Dq : ℝ) + 2 * u + 2 * w) := by
      have hnum_le : γR * (u + vR + w) ^ 2 - (lam : ℝ) * u * (u + vR + w) ≤
          γR * (u + (vq : ℝ) + w) ^ 2 - (lam : ℝ) * u * (u + (vq : ℝ) + w) := by
        have hdiff : (γR * (u + (vq : ℝ) + w) ^ 2 - (lam : ℝ) * u * (u + (vq : ℝ) + w)) -
            (γR * (u + vR + w) ^ 2 - (lam : ℝ) * u * (u + vR + w)) =
            ((vq : ℝ) - vR) * (γR * (2 * u + (vq : ℝ) + vR + 2 * w) - (lam : ℝ) * u) := by ring
        have hfac1 : 0 ≤ (vq : ℝ) - vR := by linarith
        have hfac2 : 0 ≤ γR * (2 * u + (vq : ℝ) + vR + 2 * w) - (lam : ℝ) * u := by nlinarith
        nlinarith
      have hnum_nn : 0 ≤ γR * (u + (vq : ℝ) + w) ^ 2 - (lam : ℝ) * u * (u + (vq : ℝ) + w) := by
        have : γR * (u + (vq : ℝ) + w) ^ 2 - (lam : ℝ) * u * (u + (vq : ℝ) + w) =
            (u + (vq : ℝ) + w) * ((γR - (lam : ℝ)) * u + γR * ((vq : ℝ) + w)) := by ring
        rw [this]; exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) hu0) (mul_nonneg (by linarith) (by linarith)))
      exact div_le_div₀ hnum_nn hnum_le (by linarith) (by linarith)
    -- Step 3b: convexity in w reduces to endpoints w = 0 and w = L * (d - u)
    have hconv := slice_j_convex_w (γ := γR) (lam := (lam : ℝ)) (kap := (kap : ℝ))
      (D := (Dq : ℝ)) (v := (vq : ℝ)) (u := u) (Wmax := (L : ℝ) * ((d : ℝ) - u))
      hDq_pos hvq_half hu0 (le_of_lt hlamR) hγR hw0 hw1
    -- Step 3c: apply checkCubicRat at t = u / d ∈ [0, 1] for both endpoints
    let t : ℝ := u / (d : ℝ)
    have ht0 : (0 : ℝ) ≤ t := div_nonneg hu0 (le_of_lt hdR)
    have ht1 : t ≤ (1 : ℝ) := (div_le_one hdR).mpr hud
    have hu_eq : t * (d : ℝ) = u := div_mul_cancel₀ u (ne_of_gt hdR)
    have hcub0' := slicePoly_pos_of_checkCubicRat d L lam kap γq Dq vq Aq Bq false 5 0 1 (by norm_num) hcub0 t (by simpa using ht0) (by simpa using ht1)
    have hcub1' := slicePoly_pos_of_checkCubicRat d L lam kap γq Dq vq Aq Bq true 5 0 1 (by norm_num) hcub1 t (by simpa using ht0) (by simpa using ht1)
    simp only [Bool.false_eq_true, ↓reduceIte, hu_eq, add_zero, mul_zero, sub_zero] at hcub0'
    simp only [↓reduceIte, hu_eq] at hcub1'
    have hγq_eq : (γq : ℝ) = γR := by dsimp only [γq, γR]; push_cast; ring
    rw [hγq_eq] at hcub0' hcub1'
    have hlt0 : ((d : ℝ) - u) * ((lam : ℝ) * u +
        (γR * (u + (vq : ℝ)) ^ 2 - (lam : ℝ) * u * (u + (vq : ℝ))) / ((Dq : ℝ) + 2 * u) - (Aq : ℝ)) < (Bq : ℝ) := by
      have hden : 0 < (Dq : ℝ) + 2 * u := by linarith
      have hclear : ((d : ℝ) - u) * (((lam : ℝ) * u - (Aq : ℝ)) * ((Dq : ℝ) + 2 * u) +
          (γR * (u + (vq : ℝ)) ^ 2 - (lam : ℝ) * u * (u + (vq : ℝ)))) < (Bq : ℝ) * ((Dq : ℝ) + 2 * u) := by
        linarith [hcub0']
      have := (div_lt_iff₀ hden).mpr hclear
      have heq : ((d : ℝ) - u) * (((lam : ℝ) * u - (Aq : ℝ)) * ((Dq : ℝ) + 2 * u) +
          (γR * (u + (vq : ℝ)) ^ 2 - (lam : ℝ) * u * (u + (vq : ℝ)))) / ((Dq : ℝ) + 2 * u) =
          ((d : ℝ) - u) * ((lam : ℝ) * u +
          (γR * (u + (vq : ℝ)) ^ 2 - (lam : ℝ) * u * (u + (vq : ℝ))) / ((Dq : ℝ) + 2 * u) - (Aq : ℝ)) := by
        field_simp [ne_of_gt hden]; ring
      linarith
    have hlt1 : ((d : ℝ) - u) * ((lam : ℝ) * u - (kap : ℝ) * ((L : ℝ) * ((d : ℝ) - u)) +
        (γR * (u + (vq : ℝ) + (L : ℝ) * ((d : ℝ) - u)) ^ 2 -
          (lam : ℝ) * u * (u + (vq : ℝ) + (L : ℝ) * ((d : ℝ) - u))) /
        ((Dq : ℝ) + 2 * u + 2 * ((L : ℝ) * ((d : ℝ) - u))) - (Aq : ℝ)) < (Bq : ℝ) := by
      have hden : 0 < (Dq : ℝ) + 2 * u + 2 * ((L : ℝ) * ((d : ℝ) - u)) := by
        have : 0 ≤ (L : ℝ) * ((d : ℝ) - u) := mul_nonneg (le_of_lt hLR) (by linarith)
        linarith
      have hclear : ((d : ℝ) - u) * (((lam : ℝ) * u - (kap : ℝ) * ((L : ℝ) * ((d : ℝ) - u)) - (Aq : ℝ)) *
          ((Dq : ℝ) + 2 * u + 2 * ((L : ℝ) * ((d : ℝ) - u))) +
          (γR * (u + (vq : ℝ) + (L : ℝ) * ((d : ℝ) - u)) ^ 2 -
            (lam : ℝ) * u * (u + (vq : ℝ) + (L : ℝ) * ((d : ℝ) - u)))) <
          (Bq : ℝ) * ((Dq : ℝ) + 2 * u + 2 * ((L : ℝ) * ((d : ℝ) - u))) := by
        linarith [hcub1']
      have := (div_lt_iff₀ hden).mpr hclear
      have heq : ((d : ℝ) - u) * (((lam : ℝ) * u - (kap : ℝ) * ((L : ℝ) * ((d : ℝ) - u)) - (Aq : ℝ)) *
          ((Dq : ℝ) + 2 * u + 2 * ((L : ℝ) * ((d : ℝ) - u))) +
          (γR * (u + (vq : ℝ) + (L : ℝ) * ((d : ℝ) - u)) ^ 2 -
            (lam : ℝ) * u * (u + (vq : ℝ) + (L : ℝ) * ((d : ℝ) - u)))) /
          ((Dq : ℝ) + 2 * u + 2 * ((L : ℝ) * ((d : ℝ) - u))) =
          ((d : ℝ) - u) * ((lam : ℝ) * u - (kap : ℝ) * ((L : ℝ) * ((d : ℝ) - u)) +
          (γR * (u + (vq : ℝ) + (L : ℝ) * ((d : ℝ) - u)) ^ 2 -
            (lam : ℝ) * u * (u + (vq : ℝ) + (L : ℝ) * ((d : ℝ) - u))) /
          ((Dq : ℝ) + 2 * u + 2 * ((L : ℝ) * ((d : ℝ) - u))) - (Aq : ℝ)) := by
        field_simp [ne_of_gt hden]; ring
      linarith
    have hdu : 0 ≤ (d : ℝ) - u := by linarith
    have hmid : ((d : ℝ) - u) * ((lam : ℝ) * u - (kap : ℝ) * w +
        (γR * (u + vR + w) ^ 2 - (lam : ℝ) * u * (u + vR + w)) / (DR + 2 * u + 2 * w) - (Aq : ℝ)) ≤
        ((d : ℝ) - u) * ((lam : ℝ) * u + max
          ((γR * (u + (vq : ℝ)) ^ 2 - (lam : ℝ) * u * (u + (vq : ℝ))) / ((Dq : ℝ) + 2 * u))
          ((γR * (u + (vq : ℝ) + (L : ℝ) * ((d : ℝ) - u)) ^ 2 -
            (lam : ℝ) * u * (u + (vq : ℝ) + (L : ℝ) * ((d : ℝ) - u))) /
            ((Dq : ℝ) + 2 * u + 2 * ((L : ℝ) * ((d : ℝ) - u))) - (kap : ℝ) * ((L : ℝ) * ((d : ℝ) - u))) - (Aq : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hdu; linarith
    rcases le_total
      ((γR * (u + (vq : ℝ)) ^ 2 - (lam : ℝ) * u * (u + (vq : ℝ))) / ((Dq : ℝ) + 2 * u))
      ((γR * (u + (vq : ℝ) + (L : ℝ) * ((d : ℝ) - u)) ^ 2 -
        (lam : ℝ) * u * (u + (vq : ℝ) + (L : ℝ) * ((d : ℝ) - u))) /
        ((Dq : ℝ) + 2 * u + 2 * ((L : ℝ) * ((d : ℝ) - u))) - (kap : ℝ) * ((L : ℝ) * ((d : ℝ) - u))) with hle | hle
    · rw [max_eq_right hle] at hmid; linarith
    · rw [max_eq_left hle] at hmid; linarith

/-- Soundness of recursive `checkSliceRat`. -/
lemma slice_sound_of_checkSliceRat (r : ℕ) (β d z L lam kap : ℚ)
  (hr : 4 ≤ r) (hd : 0 < d) (hL0 : 0 < L) (hβ0 : 0 < β) (hlam0 : 0 < lam)
  (hγ : lam ≤ ((r : ℚ) - 3 * lam) / 2)
  (hh0 : 0 < β * (1 - z - d) - d)
  (hD0 : 0 < 1 - z - 2 * d)
  (hv0 : 2 * ((β * (1 - d) - d) / (r : ℚ)) < 1 - z - 2 * d) :
  ∀ (fuel : ℕ) (lo hi : ℚ), 0 ≤ lo → lo ≤ hi → hi ≤ z →
    checkSliceRat r β d L lam kap fuel lo hi = true →
    ∀ Z : ℝ, (lo : ℝ) ≤ Z → Z ≤ (hi : ℝ) →
      let N := 1 - Z
      let D := N - 2 * (d : ℝ)
      let h := (β : ℝ) * (N - (d : ℝ)) - (d : ℝ)
        let v := h / (r : ℝ)
        let S := D - 2 * v
        let q := (r : ℝ) - 2
        let K := (r : ℝ) * ((r : ℝ) - 1) / q
        let cE := ((r : ℝ) - (lam : ℝ)) / q
        let γ := ((r : ℝ) - 3 * (lam : ℝ)) / 2
        ∃ A B : ℝ, 0 < B ∧
          (∀ w : ℝ, 0 ≤ w → w ≤ (L : ℝ) * (d : ℝ) → γ * (v + w) ^ 2 / (D + 2 * w) - (kap : ℝ) * w ≤ A) ∧
          ((r : ℝ) - 1) * B ≤ h * (q * D - 2 * (d : ℝ)) -
            ((r : ℝ) * (d : ℝ) ^ 2 - K * (d : ℝ) ^ 4 / ((N - (d : ℝ)) * D + (d : ℝ) ^ 2) -
              cE * (d : ℝ) ^ 4 / (N * (N - (d : ℝ)))) -
            (kap : ℝ) * (d : ℝ) * Z - (lam : ℝ) * (v * (1 - 2 * (d : ℝ)) - Z * (S - (d : ℝ))) - A ∧
          (∀ u w : ℝ, 0 ≤ u → u ≤ (d : ℝ) → 0 ≤ w → w ≤ (L : ℝ) * ((d : ℝ) - u) →
            ((d : ℝ) - u) * ((lam : ℝ) * u - (kap : ℝ) * w +
              (γ * (u + v + w) ^ 2 - (lam : ℝ) * u * (u + v + w)) / (D + 2 * u + 2 * w) - A) < B) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hlo0 hlo_hi hhi_z hchk
    unfold checkSliceRat at hchk
    split_ifs at hchk with hdir
    exact slice_sound_of_checkSliceDirect r β d z L lam kap hr hd hL0 hβ0 hlam0 hγ hh0 hD0 hv0
      lo hi hlo0 hlo_hi hhi_z hdir
  | succ fuel' ih =>
    intro lo hi hlo0 hlo_hi hhi_z hchk Z hZlo hZhi
    unfold checkSliceRat at hchk
    split_ifs at hchk with hdir
    · exact slice_sound_of_checkSliceDirect r β d z L lam kap hr hd hL0 hβ0 hlam0 hγ hh0 hD0 hv0
        lo hi hlo0 hlo_hi hhi_z hdir Z hZlo hZhi
    · rw [Bool.and_eq_true] at hchk
      let mid : ℚ := (lo + hi) / 2
      by_cases hle : Z ≤ (mid : ℝ)
      · exact ih lo mid hlo0 (by dsimp only [mid]; linarith) (by dsimp only [mid]; linarith) hchk.1 Z hZlo hle
      · exact ih mid hi (by dsimp only [mid]; linarith) (by dsimp only [mid]; linarith) hhi_z hchk.2 Z (le_of_not_ge hle) hZhi

/-- Soundness of `checkCoupledCertRat`: a single `decide` call proves `CoupledCert`. -/
theorem coupledCert_of_bool {r : ℕ} {β d z L lam kap : ℚ}
    (h : checkCoupledCertRat r β d z L lam kap = true) :
    CoupledCert r (β : ℝ) (d : ℝ) (z : ℝ) (L : ℝ) (lam : ℝ) (kap : ℝ) := by
  simp only [checkCoupledCertRat, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, hd⟩, hz0⟩, hz1⟩, hL0⟩, hL1⟩, hβ0⟩, hlam0⟩, hkap0⟩,
    hh0⟩, hS0⟩, hγ⟩, h2lam⟩, hqD0⟩, hv0⟩, hboxZ⟩, hboxL⟩, hfcap⟩, hTmono⟩, haconv⟩, ha0⟩, hslice⟩
  have hD0_q : 0 < 1 - z - 2 * d := by
    have hq_pos : (0 : ℚ) < (r : ℚ) - 2 := by
      have : (4 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
      linarith
    nlinarith
  exact {
    hr := hr
    hd := by exact_mod_cast hd
    hz0 := by exact_mod_cast hz0
    hz1 := by exact_mod_cast hz1
    hL0 := by exact_mod_cast hL0
    hL1 := by exact_mod_cast hL1
    hβ0 := by exact_mod_cast hβ0
    hlam0 := by exact_mod_cast hlam0
    hkap0 := by exact_mod_cast hkap0
    hh0 := by exact_mod_cast hh0
    hS0 := by exact_mod_cast hS0
    hγ_ge := by exact_mod_cast hγ
    h2lam := by exact_mod_cast h2lam
    hqD0 := by exact_mod_cast hqD0
    hv0_half := by exact_mod_cast hv0
    hboxZ := by exact_mod_cast hboxZ
    hboxL := by exact_mod_cast hboxL
    hfcap := by
      have := (Rat.cast_lt (K := ℝ)).mpr hfcap
      push_cast at this; exact this
    hTmono := by
      have := (Rat.cast_lt (K := ℝ)).mpr hTmono
      push_cast at this; exact this
    haconv := by
      have := (Rat.cast_lt (K := ℝ)).mpr haconv
      push_cast at this; exact this
    ha0 := by
      have := (Rat.cast_lt (K := ℝ)).mpr ha0
      push_cast at this; exact this
    hslice := fun Z hZ0 hZz =>
      slice_sound_of_checkSliceRat r β d z L lam kap hr hd hL0 hβ0 hlam0 hγ hh0 hD0_q hv0 4 0 z
        (le_refl 0) (le_of_lt hz0) (le_refl z) hslice Z (by simpa using hZ0) hZz
  }

end CoupledCertificate

end FractionalCliqueDecomp
