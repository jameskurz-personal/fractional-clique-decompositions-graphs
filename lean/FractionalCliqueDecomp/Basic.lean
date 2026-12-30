module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Tactic

/-!
# Foundations: Fractional Clique Decompositions, Weighted Formulation, Farkas Alternative, and Unweighted-to-Weighted Transfer

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module establishes the finite graph-theoretic foundations over Mathlib's native
`SimpleGraph`:
1. Unweighted fractional $K_r$-decompositions (`HasFractionalCliqueDecomp G r`) and equivalence
   transport across arbitrary finite vertex types.
2. Finite weighted graphs (`WeightedGraph V`), support $r$-cliques (`IsSupportClique`),
   weighted fractional $K_r$-decompositions (`HasWeightedDecomp`), row deficits
   (`HasDeficitAtMost`), and the threshold predicate `P_prop r d`.
3. The finite Farkas alternative (`exists_weightedDecomp_or_farkas` and
   `exists_unweightedDecomp_or_farkas`) proved via pointed-cone closedness and the geometric
   Hahn–Banach separation theorem.
4. The exact unweighted-to-weighted transfer (`P_prop_of_unweighted`) via symmetric residue
   blowups for rational data, rational approximation for strict slack, and the $\eta$-mass
   adjoined vertex reduction covering exact equality.
-/

@[expose] public section

namespace FractionalCliqueDecomp

open Finset BigOperators

/-! ### 1. Native `SimpleGraph` Fractional $K_r$-Decompositions -/

section Unweighted

/-- A finite simple graph `G` admits a fractional $K_r$-decomposition if there exist nonnegative
weights on $r$-cliques of `G` such that every edge of `G` receives total weight `1`. -/
def HasFractionalCliqueDecomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ w : Finset V → ℝ,
    (∀ Q, 0 ≤ w Q) ∧
    (∀ Q, w Q ≠ 0 → G.IsNClique r Q) ∧
    (∀ u v : V, G.Adj u v →
      ∑ Q ∈ Finset.univ.filter (fun Q : Finset V => u ∈ Q ∧ v ∈ Q), w Q = 1)

/-- Transport of `HasFractionalCliqueDecomp` along a graph isomorphism `e : V ≃ V'`. -/
theorem hasFractionalCliqueDecomp_of_equiv {V V' : Type*} [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V'] {G : SimpleGraph V} {G' : SimpleGraph V'} {r : ℕ}
    (e : V ≃ V') (hadj : ∀ u v, G.Adj u v ↔ G'.Adj (e u) (e v))
    (h : HasFractionalCliqueDecomp G r) : HasFractionalCliqueDecomp G' r := by
  rcases h with ⟨w, hw0, hsupp, hcov⟩
  refine ⟨fun Q' => w (Q'.map e.symm.toEmbedding), ?_, ?_, ?_⟩
  · intro Q'; exact hw0 _
  · intro Q' hne
    have hcl := hsupp _ hne
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      have hx' : e.symm x ∈ Q'.map e.symm.toEmbedding := Finset.mem_map_of_mem _ hx
      have hy' : e.symm y ∈ Q'.map e.symm.toEmbedding := Finset.mem_map_of_mem _ hy
      have hne' : e.symm x ≠ e.symm y := fun h => hxy (e.symm.injective h)
      have hadj' := hcl.1 hx' hy' hne'
      rw [hadj] at hadj'
      simpa using hadj'
    · simpa [Finset.card_map] using hcl.2
  · intro u' v' huv'
    have huv : G.Adj (e.symm u') (e.symm v') := by
      rw [hadj]; simpa using huv'
    have hsum := hcov (e.symm u') (e.symm v') huv
    rw [← hsum]
    refine Finset.sum_bij (fun Q' _ => Q'.map e.symm.toEmbedding) ?_ ?_ ?_ ?_
    · intro Q' hQ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ' ⊢
      exact ⟨Finset.mem_map_of_mem _ hQ'.1, Finset.mem_map_of_mem _ hQ'.2⟩
    · intro Q₁ _ Q₂ _ heq
      ext x
      have := Finset.ext_iff.mp heq (e.symm x)
      simpa using this
    · intro Q hQ
      refine ⟨Q.map e.toEmbedding, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
        exact ⟨by simpa using Finset.mem_map_of_mem e.toEmbedding hQ.1,
               by simpa using Finset.mem_map_of_mem e.toEmbedding hQ.2⟩
      · ext x
        simp
    · intro Q' _; rfl

/-- Unweighted minimum-degree threshold predicate for fractional $K_r$-decompositions. -/
def UnweightedThreshold (r : ℕ) (b : ℝ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v : Fin n, (1 - b) * (n : ℝ) ≤ (G.degree v : ℝ)) →
    HasFractionalCliqueDecomp G r

/-- Lift an `UnweightedThreshold` from `Fin n` to any finite type `V` in any universe. -/
theorem hasFractionalCliqueDecomp_of_unweightedThreshold {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} {b : ℝ}
    (hT : UnweightedThreshold r b)
    (hdeg : ∀ v : V, (1 - b) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G r := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := {
    Adj := fun u v => G.Adj (e.symm u) (e.symm v)
    symm := ⟨fun _ _ h => (G.adj_comm _ _).mp h⟩
    loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩
  }
  let _ : DecidableRel G'.Adj := fun u v => inferInstanceAs (Decidable (G.Adj (e.symm u) (e.symm v)))
  have hdeg' : ∀ u : Fin (Fintype.card V), (1 - b) * (Fintype.card V : ℝ) ≤ (G'.degree u : ℝ) := by
    intro u
    have hcard : G'.degree u = G.degree (e.symm u) := by
      simp only [SimpleGraph.degree, SimpleGraph.neighborFinset]
      refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
      · intro x hx
        simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hx ⊢
        exact hx
      · intro x _ y _ hxy; exact e.symm.injective hxy
      · intro y hy
        refine ⟨e y, ?_, by simp⟩
        simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hy ⊢
        simpa [G'] using hy
    rw [hcard]
    exact hdeg (e.symm u)
  have hdec' := hT (Fintype.card V) G' hdeg'
  exact hasFractionalCliqueDecomp_of_equiv e.symm (fun u v => by simp [G']) hdec'

end Unweighted

/-! ### 2. Finite Weighted Graphs and `P_prop r d` -/

section Weighted

/-- A finite weighted graph with strictly positive vertex masses summing to `1` and symmetric
zero-diagonal edge weights in `[0, 1]`. -/
structure WeightedGraph (V : Type*) [Fintype V] where
  μ : V → ℝ
  W : V → V → ℝ
  hμ_pos : ∀ i, 0 < μ i
  hμ_sum : ∑ i, μ i = 1
  hW_symm : ∀ i j, W i j = W j i
  hW_diag : ∀ i, W i i = 0
  hW_nonneg : ∀ i j, 0 ≤ W i j
  hW_le_one : ∀ i j, W i j ≤ 1

/-- A subset `Q` is a support $r$-clique of `W` if `|Q| = r` and `W u v > 0` for all distinct
`u, v ∈ Q`. -/
def IsSupportClique {V : Type*} (W : V → V → ℝ) (r : ℕ) (Q : Finset V) : Prop :=
  Q.card = r ∧ ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → 0 < W u v

/-- A weighted graph admits a weighted fractional $K_r$-decomposition if the demands
`μ u * μ v * W u v` are a nonnegative combination of incidence vectors of support $r$-cliques. -/
def HasWeightedDecomp {V : Type*} [Fintype V] [DecidableEq V]
    (WG : WeightedGraph V) (r : ℕ) : Prop :=
  ∃ w : Finset V → ℝ,
    (∀ Q, 0 ≤ w Q) ∧
    (∀ Q, w Q ≠ 0 → IsSupportClique WG.W r Q) ∧
    (∀ u v : V, u ≠ v →
      ∑ Q ∈ Finset.univ.filter (fun Q : Finset V => u ∈ Q ∧ v ∈ Q), w Q =
        WG.μ u * WG.μ v * WG.W u v)

/-- Every vertex has weighted missing degree at most `d`. -/
def HasDeficitAtMost {V : Type*} [Fintype V] (WG : WeightedGraph V) (d : ℝ) : Prop :=
  ∀ i : V, ∑ j : V, WG.μ j * (1 - WG.W i j) ≤ d

/-- `P_prop r d` asserts that every finite weighted graph with deficit at most `d` admits a
weighted fractional $K_r$-decomposition. -/
def P_prop (r : ℕ) (d : ℝ) : Prop :=
  ∀ (n : ℕ) (WG : WeightedGraph (Fin n)), HasDeficitAtMost WG d → HasWeightedDecomp WG r

theorem P_prop_mono {r : ℕ} {d₁ d₂ : ℝ} (h : d₁ ≤ d₂) (hP : P_prop r d₂) : P_prop r d₁ :=
  fun n WG hdef => hP n WG (fun i => le_trans (hdef i) h)

/-- Transport `WeightedGraph` and `HasWeightedDecomp` along a bijection `e : V ≃ V'`. -/
def WeightedGraph.mapEquiv {V V' : Type*} [Fintype V] [Fintype V']
    (WG : WeightedGraph V) (e : V ≃ V') : WeightedGraph V' where
  μ i' := WG.μ (e.symm i')
  W i' j' := WG.W (e.symm i') (e.symm j')
  hμ_pos i' := WG.hμ_pos _
  hμ_sum := by
    rw [← WG.hμ_sum]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  hW_symm i' j' := WG.hW_symm _ _
  hW_diag i' := WG.hW_diag _
  hW_nonneg i' j' := WG.hW_nonneg _ _
  hW_le_one i' j' := WG.hW_le_one _ _

theorem hasWeightedDecomp_of_equiv {V V' : Type*} [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V'] {WG : WeightedGraph V} {r : ℕ}
    (e : V ≃ V') (h : HasWeightedDecomp (WG.mapEquiv e) r) : HasWeightedDecomp WG r := by
  rcases h with ⟨w, hw0, hsupp, hcov⟩
  refine ⟨fun Q => w (Q.map e.toEmbedding), ?_, ?_, ?_⟩
  · intro Q; exact hw0 _
  · intro Q hne
    have hcl := hsupp _ hne
    refine ⟨by simpa [Finset.card_map] using hcl.1, ?_⟩
    intro u hu v hv huv
    have hu' : e u ∈ Q.map e.toEmbedding := Finset.mem_map_of_mem _ hu
    have hv' : e v ∈ Q.map e.toEmbedding := Finset.mem_map_of_mem _ hv
    have hne' : e u ≠ e v := fun h => huv (e.injective h)
    simpa [WeightedGraph.mapEquiv] using hcl.2 (e u) hu' (e v) hv' hne'
  · intro u v huv
    have hne' : e u ≠ e v := fun h => huv (e.injective h)
    have hsum := hcov (e u) (e v) hne'
    simp only [WeightedGraph.mapEquiv, Equiv.symm_apply_apply] at hsum
    rw [← hsum]
    refine Finset.sum_bij (fun Q _ => Q.map e.toEmbedding) ?_ ?_ ?_ ?_
    · intro Q hQ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
      exact ⟨Finset.mem_map_of_mem _ hQ.1, Finset.mem_map_of_mem _ hQ.2⟩
    · intro Q₁ _ Q₂ _ heq
      ext x
      have := Finset.ext_iff.mp heq (e x)
      simpa using this
    · intro Q' hQ'
      refine ⟨Q'.map e.symm.toEmbedding, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ' ⊢
        exact ⟨by simpa using Finset.mem_map_of_mem e.symm.toEmbedding hQ'.1,
               by simpa using Finset.mem_map_of_mem e.symm.toEmbedding hQ'.2⟩
      · ext x; simp
    · intro Q _; rfl

/-- Apply `P_prop r d` to any finite type `V` (in any universe). -/
theorem hasWeightedDecomp_of_P_prop {V : Type*} [Fintype V] [DecidableEq V]
    {WG : WeightedGraph V} {r : ℕ} {d : ℝ} (hP : P_prop r d) (hdef : HasDeficitAtMost WG d) :
    HasWeightedDecomp WG r := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hdef' : HasDeficitAtMost (WG.mapEquiv e) d := by
    intro i'
    have hsum : ∑ j' : Fin (Fintype.card V),
        (WG.mapEquiv e).μ j' * (1 - (WG.mapEquiv e).W i' j') =
        ∑ j : V, WG.μ j * (1 - WG.W (e.symm i') j) :=
      Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    rw [hsum]
    exact hdef (e.symm i')
  exact hasWeightedDecomp_of_equiv e (hP (Fintype.card V) (WG.mapEquiv e) hdef')

/-- Every unweighted simple graph with minimum degree at least `(1 - d) |V|` admits a fractional
$K_r$-decomposition whenever `P_prop r d` holds. -/
theorem hasFractionalCliqueDecomp_of_P_prop {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} {d : ℝ}
    (hP : P_prop r d)
    (hdeg : ∀ v : V, (1 - d) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G r := by
  by_cases hcard : Fintype.card V = 0
  · refine ⟨fun _ => 0, fun _ => le_refl 0, fun _ h => absurd rfl h, fun u _ _ => ?_⟩
    exact absurd (Fintype.card_pos_iff.mpr ⟨u⟩) (by omega)
  · have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    let WG : WeightedGraph V := {
      μ := fun _ => 1 / (Fintype.card V : ℝ)
      W := fun u v => if G.Adj u v then 1 else 0
      hμ_pos := fun _ => by positivity
      hμ_sum := by
        simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt hn_pos]
      hW_symm := fun u v => by
        by_cases h : G.Adj u v
        · simp [h, (G.adj_comm u v).mp h]
        · have h' : ¬ G.Adj v u := fun hba => h ((G.adj_comm v u).mp hba)
          simp [h, h']
      hW_diag := fun u => by simp
      hW_nonneg := fun u v => by split_ifs <;> norm_num
      hW_le_one := fun u v => by split_ifs <;> norm_num
    }
    have hdef : HasDeficitAtMost WG d := by
      intro i
      have h1 : ∑ j : V, WG.μ j * (1 - WG.W i j) =
          1 - (G.degree i : ℝ) / (Fintype.card V : ℝ) := by
        have hsumW : ∑ j : V, WG.W i j = (G.degree i : ℝ) := by
          simp only [WG, SimpleGraph.degree, SimpleGraph.neighborFinset]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2
          ext j
          simp
        calc ∑ j : V, WG.μ j * (1 - WG.W i j)
            = (1 / (Fintype.card V : ℝ)) * ∑ j : V, (1 - WG.W i j) := by
              rw [Finset.mul_sum]
          _ = (1 / (Fintype.card V : ℝ)) * ((Fintype.card V : ℝ) - (G.degree i : ℝ)) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hsumW]
          _ = 1 - (G.degree i : ℝ) / (Fintype.card V : ℝ) := by
              field_simp [ne_of_gt hn_pos]
      rw [h1]
      have hd := hdeg i
      rw [sub_le_iff_le_add]
      have : (1 - d) ≤ (G.degree i : ℝ) / (Fintype.card V : ℝ) := by
        rw [le_div_iff₀ hn_pos]; exact hd
      linarith
    rcases hasWeightedDecomp_of_P_prop hP hdef with ⟨w, hw0, hsupp, hcov⟩
    refine ⟨fun Q => ((Fintype.card V : ℝ) ^ 2) * w Q, ?_, ?_, ?_⟩
    · intro Q; exact mul_nonneg (sq_nonneg _) (hw0 Q)
    · intro Q hne
      have hwne : w Q ≠ 0 := fun h => hne (by simp [h])
      have hcl := hsupp Q hwne
      refine ⟨?_, hcl.1⟩
      intro u hu v hv huv
      have hpos := hcl.2 u hu v hv huv
      simp only [WG] at hpos
      by_contra hna
      simp [hna] at hpos
    · intro u v huv
      have hne : u ≠ v := G.ne_of_adj huv
      have hsum := hcov u v hne
      rw [← Finset.mul_sum, hsum]
      simp only [WG, huv, ↓reduceIte, mul_one]
      field_simp [ne_of_gt hn_pos]

end Weighted

/-! ### 3. Finite Farkas Alternative -/

section Farkas

/-- Weighted Farkas duality direction: a separating symmetric price vector rules out any
weighted fractional $K_r$-decomposition. -/
theorem farkas_not_hasWeightedDecomp {V : Type*} [Fintype V] [DecidableEq V]
    {WG : WeightedGraph V} {r : ℕ}
    (p : V → V → ℝ) (hp_diag : ∀ u, p u u = 0)
    (hp_cl : ∀ Q : Finset V, IsSupportClique WG.W r Q → 0 ≤ ∑ u ∈ Q, ∑ v ∈ Q, p u v)
    (hp_neg : ∑ u : V, ∑ v : V, WG.μ u * WG.μ v * WG.W u v * p u v < 0) :
    ¬ HasWeightedDecomp WG r := by
  rintro ⟨w, hw0, hsupp, hcov⟩
  have h1 : 0 ≤ ∑ Q : Finset V, w Q * (∑ u ∈ Q, ∑ v ∈ Q, p u v) := by
    refine Finset.sum_nonneg fun Q _ => ?_
    by_cases hQ : w Q = 0
    · simp [hQ]
    · exact mul_nonneg (hw0 Q) (hp_cl Q (hsupp Q hQ))
  have h2 : ∑ Q : Finset V, w Q * (∑ u ∈ Q, ∑ v ∈ Q, p u v) =
      ∑ u : V, ∑ v : V, WG.μ u * WG.μ v * WG.W u v * p u v := by
    have hexp : ∀ Q : Finset V,
        w Q * (∑ u ∈ Q, ∑ v ∈ Q, p u v) =
        ∑ u : V, ∑ v : V, (if u ∈ Q ∧ v ∈ Q then w Q * p u v else 0) := by
      intro Q
      rw [Finset.mul_sum]
      trans (∑ u : V, if u ∈ Q then ∑ v ∈ Q, w Q * p u v else 0)
      · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
      · refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u ∈ Q
        · simp only [hu, ↓reduceIte, true_and]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        · simp [hu]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : u = v
    · subst huv; simp [hp_diag]
    · have hsum := hcov u v huv
      rw [← hsum, Finset.sum_mul, Finset.sum_filter]
  linarith

/-- Unweighted Farkas duality direction. -/
theorem farkas_not_hasFractionalCliqueDecomp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (p : V → V → ℝ) (hp_diag : ∀ u, p u u = 0)
    (hp_cl : ∀ Q : Finset V, G.IsNClique r Q → 0 ≤ ∑ u ∈ Q, ∑ v ∈ Q, p u v)
    (hp_neg : ∑ u : V, ∑ v : V, (if G.Adj u v then p u v else 0) < 0) :
    ¬ HasFractionalCliqueDecomp G r := by
  rintro ⟨w, hw0, hsupp, hcov⟩
  have h1 : 0 ≤ ∑ Q : Finset V, w Q * (∑ u ∈ Q, ∑ v ∈ Q, p u v) := by
    refine Finset.sum_nonneg fun Q _ => ?_
    by_cases hQ : w Q = 0
    · simp [hQ]
    · exact mul_nonneg (hw0 Q) (hp_cl Q (hsupp Q hQ))
  have h2 : ∑ Q : Finset V, w Q * (∑ u ∈ Q, ∑ v ∈ Q, p u v) =
      ∑ u : V, ∑ v : V, (if G.Adj u v then p u v else 0) := by
    have hexp : ∀ Q : Finset V,
        w Q * (∑ u ∈ Q, ∑ v ∈ Q, p u v) =
        ∑ u : V, ∑ v : V, (if u ∈ Q ∧ v ∈ Q then w Q * p u v else 0) := by
      intro Q
      rw [Finset.mul_sum]
      trans (∑ u : V, if u ∈ Q then ∑ v ∈ Q, w Q * p u v else 0)
      · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
      · refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u ∈ Q
        · simp only [hu, ↓reduceIte, true_and]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        · simp [hu]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]
      have hsum := hcov u v hadj
      rw [← Finset.sum_filter, ← Finset.sum_mul, hsum, one_mul]
    · simp only [hadj, ↓reduceIte]
      by_cases huv : u = v
      · subst huv; simp [hp_diag]
      · refine Finset.sum_eq_zero fun Q _ => ?_
        split_ifs with hQ
        · by_cases hw : w Q = 0
          · simp [hw]
          · exact absurd ((hsupp Q hw).1 hQ.1 hQ.2 huv) hadj
        · rfl
  linarith

/-- Incidence vector of a subset `Q` on ordered distinct pairs in `V × V`. -/
def cliqueVec {V : Type*} [DecidableEq V] (Q : Finset V) : (V × V) → ℝ :=
  fun e => if e.1 ∈ Q ∧ e.2 ∈ Q ∧ e.1 ≠ e.2 then 1 else 0

lemma sum_cliqueVec {V : Type*} [Fintype V] [DecidableEq V] (Q : Finset V) :
    ∑ e : V × V, cliqueVec Q e = (Q.card : ℝ) * ((Q.card : ℝ) - 1) := by
  have h1 : ∑ e : V × V, cliqueVec Q e =
      ∑ u ∈ Q, ∑ v ∈ Q, (if u ≠ v then (1 : ℝ) else 0) := by
    rw [Fintype.sum_prod_type]
    trans (∑ u : V, if u ∈ Q then ∑ v ∈ Q, (if u ≠ v then (1 : ℝ) else 0) else 0)
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u ∈ Q
      · simp only [hu, ↓reduceIte, cliqueVec, true_and]
        trans (∑ v : V, if v ∈ Q then (if u ≠ v then (1 : ℝ) else 0) else 0)
        · refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp_all
        · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      · simp [cliqueVec, hu]
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [h1]
  have h2 : ∀ u ∈ Q, ∑ v ∈ Q, (if u ≠ v then (1 : ℝ) else 0) = (Q.card : ℝ) - 1 := by
    intro u hu
    have hsplit : ∑ v ∈ Q, (if u ≠ v then (1 : ℝ) else 0) +
        ∑ v ∈ Q, (if u = v then (1 : ℝ) else 0) = ∑ _v ∈ Q, (1 : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp_all
    have heq : ∑ v ∈ Q, (if u = v then (1 : ℝ) else 0) = 1 := by
      simp [hu]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsplit
    linarith
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]

/-- General finite conic Farkas alternative for a finite family of clique incidence vectors
with `r ≥ 2`. -/
theorem exists_conic_decomp_or_farkas {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r)
    (P : Finset V → Prop) (hP_card : ∀ Q, P Q → Q.card = r)
    (b : V → V → ℝ) (hb_symm : ∀ u v, b u v = b v u) (hb_diag : ∀ u, b u u = 0) :
    (∃ w : Finset V → ℝ,
      (∀ Q, 0 ≤ w Q) ∧
      (∀ Q, w Q ≠ 0 → P Q) ∧
      (∀ u v : V, u ≠ v →
        ∑ Q ∈ Finset.univ.filter (fun Q : Finset V => u ∈ Q ∧ v ∈ Q), w Q = b u v)) ∨
    (∃ p : V → V → ℝ,
      (∀ u v, p u v = p v u) ∧
      (∀ u, p u u = 0) ∧
      (∀ Q, P Q → 0 ≤ ∑ u ∈ Q, ∑ v ∈ Q, p u v) ∧
      ∑ u : V, ∑ v : V, b u v * p u v < 0) := by
  classical
  let bvec : (V × V) → ℝ := fun e => b e.1 e.2
  let C : Set ((V × V) → ℝ) :=
    { y | ∃ c : Finset V → ℝ,
      (∀ Q, 0 ≤ c Q) ∧ (∀ Q, c Q ≠ 0 → P Q) ∧ y = ∑ Q : Finset V, c Q • cliqueVec Q }
  by_cases hb : bvec ∈ C
  · left
    rcases hb with ⟨c, hc0, hcsupp, hceq⟩
    refine ⟨c, hc0, hcsupp, ?_⟩
    intro u v huv
    have hev := congr_fun hceq (u, v)
    simp only [bvec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cliqueVec] at hev
    rw [hev, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Q _ => by
      by_cases hQ : u ∈ Q ∧ v ∈ Q
      · simp [hQ, huv]
      · have hQ' : ¬ (u ∈ Q ∧ v ∈ Q ∧ u ≠ v) := fun h => hQ ⟨h.1, h.2.1⟩
        simp [hQ, hQ']
  · right
    have hC_conv : Convex ℝ C := by
      rintro y₁ ⟨c₁, h10, h1s, rfl⟩ y₂ ⟨c₂, h20, h2s, rfl⟩ a₁ a₂ ha₁ ha₂ _
      refine ⟨fun Q => a₁ * c₁ Q + a₂ * c₂ Q, ?_, ?_, ?_⟩
      · intro Q; exact add_nonneg (mul_nonneg ha₁ (h10 Q)) (mul_nonneg ha₂ (h20 Q))
      · intro Q hne
        by_contra hnot
        have hc1 : c₁ Q = 0 := by_contra fun h => hnot (h1s Q h)
        have hc2 : c₂ Q = 0 := by_contra fun h => hnot (h2s Q h)
        exact hne (by simp [hc1, hc2])
      · simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [add_smul, mul_smul, mul_smul]
    have hC_closed : IsClosed C := by
      rw [← isSeqClosed_iff_isClosed]
      intro y y₀ hy hy_lim
      have hy' : ∀ k, ∃ c : Finset V → ℝ,
          (∀ Q, 0 ≤ c Q) ∧ (∀ Q, c Q ≠ 0 → P Q) ∧ y k = ∑ Q : Finset V, c Q • cliqueVec Q := hy
      choose c hc0 hcs hceq using hy'
      have hr_pos : (0 : ℝ) < (r : ℝ) * ((r : ℝ) - 1) := by
        have h2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        nlinarith
      have hsum_eq : ∀ k : ℕ, ∑ Q : Finset V, c k Q =
          (∑ e : V × V, y k e) / ((r : ℝ) * ((r : ℝ) - 1)) := by
        intro k
        have h1 : ∑ e : V × V, y k e =
            ∑ Q : Finset V, c k Q * ((r : ℝ) * ((r : ℝ) - 1)) := by
          rw [hceq k]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun Q _ => ?_
          rw [← Finset.mul_sum, sum_cliqueVec]
          by_cases hck : c k Q = 0
          · simp [hck]
          · rw [hP_card Q (hcs k Q hck)]
        rw [h1, ← Finset.sum_mul, mul_div_cancel_right₀ _ (ne_of_gt hr_pos)]
      have hlim_sum : Filter.Tendsto (fun k => ∑ e : V × V, y k e) Filter.atTop
          (nhds (∑ e : V × V, y₀ e)) := by
        have hcont_sum : Continuous (fun z : (V × V) → ℝ => ∑ e : V × V, z e) := by fun_prop
        exact hcont_sum.continuousAt.tendsto.comp hy_lim
      have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ∑ e : V × V, y k e ≤ M := by
        rcases hlim_sum.isBoundedUnder_le with ⟨M, hM⟩
        rw [Filter.eventually_map, Filter.eventually_atTop] at hM
        rcases hM with ⟨N, hN⟩
        let M' := max 0 (max M ((Finset.range (N + 1)).sup' ⟨0, by simp⟩
          (fun k => ∑ e : V × V, y k e)))
        refine ⟨M', le_max_left _ _, fun k => ?_⟩
        by_cases hk : k ≥ N
        · exact le_trans (hN k hk) (le_trans (le_max_left _ _) (le_max_right _ _))
        · have hk' : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
          exact le_trans (Finset.le_sup' (fun k => ∑ e : V × V, y k e) hk')
            (le_trans (le_max_right _ _) (le_max_right _ _))
      rcases hbdd with ⟨M, hM0, hM⟩
      let B := M / ((r : ℝ) * ((r : ℝ) - 1))
      have hB0 : 0 ≤ B := div_nonneg hM0 (le_of_lt hr_pos)
      let K : Set (Finset V → ℝ) := Set.pi Set.univ (fun _ => Set.Icc 0 B)
      have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
      have hc_mem : ∀ k, c k ∈ K := by
        intro k Q _
        refine ⟨hc0 k Q, ?_⟩
        have hle : c k Q ≤ ∑ Q' : Finset V, c k Q' :=
          Finset.single_le_sum (fun Q' _ => hc0 k Q') (Finset.mem_univ Q)
        rw [hsum_eq k] at hle
        exact le_trans hle (div_le_div_of_nonneg_right (hM k) (le_of_lt hr_pos))
      rcases hK_compact.tendsto_subseq hc_mem with ⟨c₀, hc₀K, φ, hφ_mono, hcφ_lim⟩
      have hsupp₀ : ∀ Q, c₀ Q ≠ 0 → P Q := by
        intro Q hne
        by_contra hnot
        have hzero : ∀ k, c (φ k) Q = 0 := fun k => by_contra fun h => hnot (hcs (φ k) Q h)
        have hlimQ : Filter.Tendsto (fun k => c (φ k) Q) Filter.atTop (nhds (c₀ Q)) :=
          (continuous_apply Q).continuousAt.tendsto.comp hcφ_lim
        have hlim0 : Filter.Tendsto (fun k => c (φ k) Q) Filter.atTop (nhds 0) := by
          simp_rw [hzero]; exact tendsto_const_nhds
        exact hne (tendsto_nhds_unique hlimQ hlim0)
      have hcont : Continuous (fun d : Finset V → ℝ => ∑ Q : Finset V, d Q • cliqueVec Q) := by
        fun_prop
      have hyφ_lim1 : Filter.Tendsto (fun k => y (φ k)) Filter.atTop
          (nhds (∑ Q : Finset V, c₀ Q • cliqueVec Q)) := by
        have : (fun k => y (φ k)) = (fun k => ∑ Q : Finset V, c (φ k) Q • cliqueVec Q) := by
          funext k; exact hceq (φ k)
        rw [this]
        exact hcont.continuousAt.tendsto.comp hcφ_lim
      have hyφ_lim2 : Filter.Tendsto (fun k => y (φ k)) Filter.atTop (nhds y₀) :=
        hy_lim.comp hφ_mono.tendsto_atTop
      exact ⟨c₀, fun Q => (hc₀K Q (Set.mem_univ Q)).1, hsupp₀,
        tendsto_nhds_unique hyφ_lim2 hyφ_lim1⟩
    rcases geometric_hahn_banach_point_closed hC_conv hC_closed hb with ⟨f, s, hfb, hfC⟩
    have h0C : (0 : (V × V) → ℝ) ∈ C :=
      ⟨0, fun _ => le_refl 0, fun _ h => absurd rfl h, by simp⟩
    have hs_neg : s < 0 := by
      have := hfC 0 h0C
      simpa using this
    have hfb_neg : f bvec < 0 := lt_trans hfb hs_neg
    have hf_nonneg : ∀ y ∈ C, 0 ≤ f y := by
      intro y hy
      by_contra hneg
      push Not at hneg
      let t : ℝ := (|s| + 1) / (- f y)
      have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
      have htyC : t • y ∈ C := by
        rcases hy with ⟨c, hc0, hcs, rfl⟩
        refine ⟨fun Q => t * c Q, fun Q => mul_nonneg (le_of_lt ht_pos) (hc0 Q), ?_, ?_⟩
        · intro Q hne
          exact hcs Q (fun h => hne (by simp [h]))
        · rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun Q _ => by rw [mul_smul]
      have hst := hfC (t • y) htyC
      rw [map_smul, smul_eq_mul] at hst
      have hval : t * f y = -(|s| + 1) := by
        dsimp only [t]
        rw [div_mul_eq_mul_div, div_eq_iff (by linarith : -f y ≠ 0)]
        ring
      have habs : -|s| ≤ s := neg_abs_le s
      linarith
    let p₀ : V → V → ℝ := fun u v => f (Pi.single (u, v) 1)
    let p : V → V → ℝ := fun u v => if u = v then 0 else (p₀ u v + p₀ v u) / 2
    have hf_repr : ∀ y : (V × V) → ℝ,
        (∀ u v, y (u, v) = y (v, u)) → (∀ u, y (u, u) = 0) →
        f y = ∑ u : V, ∑ v : V, y (u, v) * p u v := by
      intro y hys hyd
      have hy_exp : y = ∑ e : V × V, y e • Pi.single e (1 : ℝ) := by
        ext e
        simp [Finset.sum_apply, Pi.single_apply]
      have hf1 : f y = ∑ u : V, ∑ v : V, y (u, v) * p₀ u v := by
        conv_lhs => rw [hy_exp]
        rw [map_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [map_smul, smul_eq_mul]
      have hf2 : f y = ∑ u : V, ∑ v : V, y (u, v) * p₀ v u := by
        rw [hf1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [hys u v]
      have havg : f y = ∑ u : V, ∑ v : V, y (u, v) * ((p₀ u v + p₀ v u) / 2) := by
        have hadd : f y + f y = ∑ u : V, ∑ v : V, y (u, v) * (p₀ u v + p₀ v u) := by
          conv_lhs => arg 1; rw [hf1]
          conv_lhs => arg 2; rw [hf2]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => by ring
        calc f y = (f y + f y) / 2 := by ring
          _ = (∑ u : V, ∑ v : V, y (u, v) * (p₀ u v + p₀ v u)) / 2 := by rw [hadd]
          _ = ∑ u : V, ∑ v : V, y (u, v) * ((p₀ u v + p₀ v u) / 2) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun v _ => by ring
      rw [havg]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : u = v
      · subst huv; simp [p, hyd]
      · simp [p, huv]
    refine ⟨p, ?_, ?_, ?_, ?_⟩
    · intro u v
      by_cases huv : u = v
      · subst huv; simp [p]
      · have hvu : v ≠ u := Ne.symm huv
        simp only [p, huv, hvu, ↓reduceIte]
        ring
    · intro u; simp [p]
    · intro Q hPQ
      have hQmem : cliqueVec Q ∈ C := by
        refine ⟨fun Q' => if Q' = Q then 1 else 0, ?_, ?_, ?_⟩
        · intro Q'; dsimp; split_ifs <;> norm_num
        · intro Q' hne
          have hEQ : Q' = Q := by_contra fun h => hne (by simp [h])
          subst hEQ; exact hPQ
        · simp
      have hge := hf_nonneg (cliqueVec Q) hQmem
      have hrp := hf_repr (cliqueVec Q)
        (fun u v => by
          simp only [cliqueVec]
          by_cases h1 : u ∈ Q ∧ v ∈ Q ∧ u ≠ v
          · have h2 : v ∈ Q ∧ u ∈ Q ∧ v ≠ u := ⟨h1.2.1, h1.1, Ne.symm h1.2.2⟩
            simp [h1, h2]
          · have h2 : ¬ (v ∈ Q ∧ u ∈ Q ∧ v ≠ u) := fun h => h1 ⟨h.2.1, h.1, Ne.symm h.2.2⟩
            simp [h1, h2])
        (fun u => by simp [cliqueVec])
      rw [hrp] at hge
      have hsum_eq : ∑ u : V, ∑ v : V, cliqueVec Q (u, v) * p u v =
          ∑ u ∈ Q, ∑ v ∈ Q, p u v := by
        trans (∑ u : V, if u ∈ Q then ∑ v ∈ Q, p u v else 0)
        · refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : u ∈ Q
          · simp only [hu, ↓reduceIte, cliqueVec, true_and]
            trans (∑ v : V, if v ∈ Q then p u v else 0)
            · refine Finset.sum_congr rfl fun v _ => ?_
              by_cases hv : v ∈ Q
              · by_cases huv : u = v
                · subst huv; simp [p]
                · simp [hv, huv]
              · simp [hv]
            · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          · simp [cliqueVec, hu]
        · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      linarith
    · rw [hf_repr bvec hb_symm hb_diag] at hfb_neg
      exact hfb_neg

/-- Finite Farkas alternative for weighted graphs (`r ≥ 2`). -/
theorem exists_weightedDecomp_or_farkas {V : Type*} [Fintype V] [DecidableEq V]
    (WG : WeightedGraph V) {r : ℕ} (hr : 2 ≤ r) :
    HasWeightedDecomp WG r ∨
    ∃ p : V → V → ℝ,
      (∀ u v, p u v = p v u) ∧
      (∀ u, p u u = 0) ∧
      (∀ Q : Finset V, IsSupportClique WG.W r Q → 0 ≤ ∑ u ∈ Q, ∑ v ∈ Q, p u v) ∧
      ∑ u : V, ∑ v : V, WG.μ u * WG.μ v * WG.W u v * p u v < 0 :=
  exists_conic_decomp_or_farkas hr (IsSupportClique WG.W r) (fun _ h => h.1)
    (fun u v => WG.μ u * WG.μ v * WG.W u v)
    (fun u v => by rw [WG.hW_symm u v]; ring)
    (fun u => by rw [WG.hW_diag u, mul_zero])

/-- Finite Farkas alternative for unweighted simple graphs (`r ≥ 2`). -/
theorem exists_unweightedDecomp_or_farkas {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) :
    HasFractionalCliqueDecomp G r ∨
    ∃ p : V → V → ℝ,
      (∀ u v, p u v = p v u) ∧
      (∀ u, p u u = 0) ∧
      (∀ Q : Finset V, G.IsNClique r Q → 0 ≤ ∑ u ∈ Q, ∑ v ∈ Q, p u v) ∧
      ∑ u : V, ∑ v : V, (if G.Adj u v then p u v else 0) < 0 := by
  have h := exists_conic_decomp_or_farkas hr (G.IsNClique r) (fun _ h => h.2)
    (fun u v => if G.Adj u v then (1 : ℝ) else 0)
    (fun u v => by
      by_cases hadj : G.Adj u v
      · simp [hadj, (G.adj_comm u v).mp hadj]
      · have h' : ¬ G.Adj v u := fun hba => hadj ((G.adj_comm v u).mp hba)
        simp [hadj, h'])
    (fun u => by simp)
  rcases h with ⟨w, hw0, hsupp, hcov⟩ | ⟨p, hps, hpd, hpcl, hpneg⟩
  · left
    refine ⟨w, hw0, hsupp, fun u v hadj => ?_⟩
    have := hcov u v (G.ne_of_adj hadj)
    simpa [hadj] using this
  · right
    refine ⟨p, hps, hpd, hpcl, ?_⟩
    convert hpneg using 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp

end Farkas

/-! ### 4. Exact Unweighted-to-Weighted Transfer (`P_prop_of_unweighted`) -/

section Transfer

/-- In `Fin (B * p)`, for any shift `x` and `a ≤ B`, exactly `p * a` elements `y` satisfy
`(x + y) % B < a`. -/
lemma card_fin_mul_mod_lt (B p a x : ℕ) (hB : 0 < B) (ha : a ≤ B) :
    (Finset.univ.filter (fun y : Fin (B * p) => (x + y.1) % B < a)).card = p * a := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hsplit : (Finset.univ.filter (fun y : Fin (B * (p + 1)) => (x + y.1) % B < a)).card =
        (Finset.univ.filter (fun y : Fin (B * p) => (x + y.1) % B < a)).card +
        (Finset.univ.filter (fun z : Fin B => (x + z.1) % B < a)).card := by
      let S := Finset.univ.filter (fun y : Fin (B * (p + 1)) => (x + y.1) % B < a)
      let S₁ := S.filter (fun y => y.1 < B * p)
      let S₂ := S.filter (fun y => ¬ y.1 < B * p)
      have hcard_S : S.card = S₁.card + S₂.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext y; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; tauto
        · rw [Finset.disjoint_left]; intro y h1 h2
          simp only [S₁, S₂, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      have h1 : S₁.card = (Finset.univ.filter (fun y : Fin (B * p) => (x + y.1) % B < a)).card := by
        refine Finset.card_bij (fun y hy => ⟨y.1, (Finset.mem_filter.mp hy).2⟩) ?_ ?_ ?_
        · intro y hy
          simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          exact hy.1
        · intro y₁ _ y₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
        · intro u hu
          have hlt : u.1 < B * (p + 1) := by have := u.2; nlinarith
          refine ⟨⟨u.1, hlt⟩, ?_, rfl⟩
          simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact ⟨hu, u.2⟩
      have h2 : S₂.card = (Finset.univ.filter (fun z : Fin B => (x + z.1) % B < a)).card := by
        refine Finset.card_bij
          (fun y hy => ⟨y.1 - B * p, by
            have hlt := y.2
            have hge : B * p ≤ y.1 := not_lt.mp (Finset.mem_filter.mp hy).2
            have hmul : B * (p + 1) = B * p + B := by ring
            omega⟩) ?_ ?_ ?_
        · intro y hy
          simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          have hge : B * p ≤ y.1 := not_lt.mp hy.2
          have hmod : (x + (y.1 - B * p)) % B = (x + y.1) % B := by
            have hcalc : x + y.1 = (x + (y.1 - B * p)) + B * p := by omega
            rw [hcalc, Nat.add_mul_mod_self_left]
          rw [hmod]; exact hy.1
        · intro y₁ hy₁ y₂ hy₂ heq
          have hge₁ : B * p ≤ y₁.1 := not_lt.mp (Finset.mem_filter.mp hy₁).2
          have hge₂ : B * p ≤ y₂.1 := not_lt.mp (Finset.mem_filter.mp hy₂).2
          have hval : y₁.1 - B * p = y₂.1 - B * p := congr_arg Fin.val heq
          exact Fin.ext (by omega)
        · intro z hz
          have hlt : B * p + z.1 < B * (p + 1) := by
            have hzlt := z.2
            have hmul : B * (p + 1) = B * p + B := by ring
            linarith
          refine ⟨⟨B * p + z.1, hlt⟩, ?_, ?_⟩
          · simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            refine ⟨?_, by omega⟩
            have hcalc : x + (B * p + z.1) = (x + z.1) + B * p := by ring
            rw [hcalc, Nat.add_mul_mod_self_left]; exact hz
          · apply Fin.ext
            show (B * p + z.1) - B * p = z.1
            omega
      rw [← h1, ← h2]
      exact hcard_S
    have hblock : (Finset.univ.filter (fun z : Fin B => (x + z.1) % B < a)).card = a := by
      let f : Fin B → Fin B := fun z => ⟨(x + z.1) % B, Nat.mod_lt _ hB⟩
      have hf_bij : Function.Bijective f := by
        refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, rfl⟩
        intro z₁ z₂ hfz
        have hmod : (x + z₁.1) % B = (x + z₂.1) % B := congr_arg Fin.val hfz
        have h1 : (z₁.1 + x) % B = (z₂.1 + x) % B := by simpa [Nat.add_comm] using hmod
        have h2 : ((z₁.1 + x) + (B - x % B)) % B = ((z₂.1 + x) + (B - x % B)) % B := by
          rw [Nat.add_mod, h1, ← Nat.add_mod]
        have hsub : ∀ z : Fin B, ((z.1 + x) + (B - x % B)) % B = z.1 := by
          intro z
          have hxle : x % B ≤ B := le_of_lt (Nat.mod_lt x hB)
          have hcalc : (z.1 + x) + (B - x % B) = z.1 + B * (x / B + 1) := by
            have hdiv := Nat.div_add_mod x B
            have hmul : B * (x / B + 1) = B * (x / B) + B := by ring
            omega
          rw [hcalc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z.2]
        rw [hsub z₁, hsub z₂] at h2
        exact Fin.ext h2
      have hcard_img :
          (Finset.univ.filter (fun z : Fin B => (f z).1 < a)).card =
          (Finset.univ.filter (fun w : Fin B => w.1 < a)).card := by
        refine Finset.card_bij (fun z _ => f z) ?_ ?_ ?_
        · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz
        · intro z₁ _ z₂ _ h; exact hf_bij.1 h
        · intro w hw
          rcases hf_bij.2 w with ⟨z, rfl⟩
          exact ⟨z, by simpa using hw, rfl⟩
      rw [show (Finset.univ.filter (fun z : Fin B => (x + z.1) % B < a)) =
              (Finset.univ.filter (fun z : Fin B => (f z).1 < a)) from rfl, hcard_img]
      have hfin : (Finset.univ.filter (fun w : Fin B => w.1 < a)).card = (Finset.range a).card := by
        refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
        · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact Finset.mem_range.mpr hw
        · intro w₁ _ w₂ _ h; exact Fin.ext h
        · intro k hk
          have hk' : k < a := Finset.mem_range.mp hk
          exact ⟨⟨k, lt_of_lt_of_le hk' ha⟩, by simp [hk'], rfl⟩
      rw [hfin, Finset.card_range]
    rw [hsplit, ih, hblock]
    ring

/-- Symmetric residue blowup: if `WG` has rational masses `p_i / L` and rational weights
`a_{ij} / B`, an unweighted threshold theorem gives a weighted fractional $K_r$-decomposition. -/
theorem hasWeightedDecomp_of_rational_blowup {n r : ℕ} {b : ℝ}
    (hT : UnweightedThreshold r b)
    (WG : WeightedGraph (Fin n)) (hdef : HasDeficitAtMost WG b)
    (L B : ℕ) (hL : 0 < L) (hB : 0 < B)
    (p : Fin n → ℕ) (_hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = L)
    (hμ : ∀ i, WG.μ i = (p i : ℝ) / (L : ℝ))
    (a : Fin n → Fin n → ℕ) (ha_symm : ∀ i j, a i j = a j i)
    (ha_diag : ∀ i, a i i = 0) (ha_le : ∀ i j, a i j ≤ B)
    (hW : ∀ i j, WG.W i j = (a i j : ℝ) / (B : ℝ)) :
    HasWeightedDecomp WG r := by
  let V := Σ i : Fin n, Fin (B * p i)
  let G : SimpleGraph V := {
    Adj := fun u v => u.1 ≠ v.1 ∧ (u.2.1 + v.2.1) % B < a u.1 v.1
    symm := ⟨fun u v ⟨hne, hlt⟩ =>
      ⟨hne.symm, by rw [Nat.add_comm, ha_symm v.1 u.1]; exact hlt⟩⟩
    loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩
  }
  let _ : DecidableRel G.Adj := fun u v =>
    inferInstanceAs (Decidable (u.1 ≠ v.1 ∧ (u.2.1 + v.2.1) % B < a u.1 v.1))
  have hcardV : Fintype.card V = B * L := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← Finset.mul_sum, hp_sum]
  have hdegG : ∀ u : V, (G.degree u : ℝ) = ∑ j : Fin n, (p j : ℝ) * (a u.1 j : ℝ) := by
    intro u
    have hdeg_nat : G.degree u = ∑ j : Fin n, p j * a u.1 j := by
      simp only [SimpleGraph.degree, SimpleGraph.neighborFinset]
      have hfilt : (G.neighborSet u).toFinset =
          Finset.univ.sigma (fun j : Fin n =>
            Finset.univ.filter (fun y : Fin (B * p j) =>
              u.1 ≠ j ∧ (u.2.1 + y.1) % B < a u.1 j)) := by
        ext ⟨j, y⟩
        rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet, Finset.mem_sigma]
        simp [G]
      rw [hfilt, Finset.card_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : u.1 = j
      · subst hij; simp [ha_diag]
      · simp only [hij, ne_eq, not_false_eq_true, true_and]
        exact card_fin_mul_mod_lt B (p j) (a u.1 j) u.2.1 hB (ha_le u.1 j)
    rw [hdeg_nat]
    push_cast
    rfl
  have hdeg_bound : ∀ u : V, (1 - b) * (Fintype.card V : ℝ) ≤ (G.degree u : ℝ) := by
    intro u
    rw [hcardV, hdegG u]
    have hdi := hdef u.1
    have hsum1 : ∑ j : Fin n, WG.μ j * (1 - WG.W u.1 j) =
        1 - (∑ j : Fin n, (p j : ℝ) * (a u.1 j : ℝ)) / ((B : ℝ) * (L : ℝ)) := by
      have hBL : (0 : ℝ) < (B : ℝ) * (L : ℝ) := by positivity
      calc ∑ j : Fin n, WG.μ j * (1 - WG.W u.1 j)
          = ∑ j : Fin n, WG.μ j - ∑ j : Fin n, WG.μ j * WG.W u.1 j := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = 1 - ∑ j : Fin n, ((p j : ℝ) / (L : ℝ)) * ((a u.1 j : ℝ) / (B : ℝ)) := by
            rw [WG.hμ_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => by rw [hμ j, hW u.1 j]
        _ = 1 - (∑ j : Fin n, (p j : ℝ) * (a u.1 j : ℝ)) / ((B : ℝ) * (L : ℝ)) := by
            congr 1
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum1] at hdi
    have hBL : (0 : ℝ) < (B : ℝ) * (L : ℝ) := by positivity
    have hdiv : 1 - b ≤ (∑ j : Fin n, (p j : ℝ) * (a u.1 j : ℝ)) / ((B : ℝ) * (L : ℝ)) := by
      linarith
    have hmul := (le_div_iff₀ hBL).mp hdiv
    simpa [Nat.cast_mul] using hmul
  rcases hasFractionalCliqueDecomp_of_unweightedThreshold G hT hdeg_bound with ⟨wG, hwG0, hsuppG, hcovG⟩
  have hBL_pos : (0 : ℝ) < (B : ℝ) * (L : ℝ) := by positivity
  let proj : Finset V → Finset (Fin n) := fun Q' => Q'.image Sigma.fst
  refine ⟨fun Q => (∑ Q' ∈ Finset.univ.filter (fun Q' : Finset V => proj Q' = Q), wG Q') /
      (((B : ℝ) * (L : ℝ)) ^ 2), ?_, ?_, ?_⟩
  · intro Q
    exact div_nonneg (Finset.sum_nonneg fun Q' _ => hwG0 Q') (sq_nonneg _)
  · intro Q hne
    have hsum_ne : ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset V => proj Q' = Q), wG Q' ≠ 0 :=
      fun h => hne (by simp [h])
    rcases Finset.exists_ne_zero_of_sum_ne_zero hsum_ne with ⟨Q', hQ'mem, hwGne⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ'mem
    have hclG := hsuppG Q' hwGne
    have hinj : Set.InjOn Sigma.fst (Q' : Set V) := by
      intro x hx y hy hxy
      by_contra hne'
      have hadj := hclG.1 hx hy hne'
      exact hadj.1 hxy
    refine ⟨?_, ?_⟩
    · rw [← hQ'mem]; dsimp only [proj]; rw [Finset.card_image_of_injOn hinj, hclG.2]
    · intro i hi j hj hij
      rw [← hQ'mem] at hi hj
      dsimp only [proj] at hi hj
      rcases Finset.mem_image.mp hi with ⟨x, hxQ', rfl⟩
      rcases Finset.mem_image.mp hj with ⟨y, hyQ', rfl⟩
      have hxyne : x ≠ y := fun h => hij (congr_arg Sigma.fst h)
      have hadj := hclG.1 hxQ' hyQ' hxyne
      rw [hW]
      have ha_pos : 0 < a x.1 y.1 := lt_of_le_of_lt (Nat.zero_le _) hadj.2
      exact div_pos (Nat.cast_pos.mpr ha_pos) (Nat.cast_pos.mpr hB)
  · intro i j hij
    -- Sum of projected weights over Q containing i and j equals (1 / (B*L)^2) times
    -- sum of wG Q' over cliques Q' meeting fibers i and j, which equals #edges(i, j) / (B*L)^2.
    have hsum_proj :
        ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Fin n) => i ∈ Q ∧ j ∈ Q),
          ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset V => proj Q' = Q), wG Q' =
        ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset V => i ∈ proj Q' ∧ j ∈ proj Q'), wG Q' := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext Q'
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨Q, ⟨hiQ, hjQ⟩, rfl⟩; exact ⟨hiQ, hjQ⟩
        · rintro ⟨hiQ, hjQ⟩; exact ⟨proj Q', ⟨hiQ, hjQ⟩, rfl⟩
      · intro Q₁ _ Q₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro Q' h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    have hsum_edges :
        ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset V => i ∈ proj Q' ∧ j ∈ proj Q'), wG Q' =
        ∑ x : Fin (B * p i), ∑ y : Fin (B * p j),
          if G.Adj ⟨i, x⟩ ⟨j, y⟩ then (1 : ℝ) else 0 := by
      have hinner : ∀ x : Fin (B * p i), ∀ y : Fin (B * p j),
          (if G.Adj ⟨i, x⟩ ⟨j, y⟩ then (1 : ℝ) else 0) =
          ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset V => (⟨i, x⟩ : V) ∈ Q' ∧ (⟨j, y⟩ : V) ∈ Q'),
            wG Q' := by
        intro x y
        by_cases hadj : G.Adj ⟨i, x⟩ ⟨j, y⟩
        · simp only [hadj, ↓reduceIte]; exact (hcovG ⟨i, x⟩ ⟨j, y⟩ hadj).symm
        · simp only [hadj, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun Q' hQ' => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ'
          by_contra hwne
          have hne_xy : (⟨i, x⟩ : V) ≠ ⟨j, y⟩ := fun h => hij (congr_arg Sigma.fst h)
          exact hadj ((hsuppG Q' hwne).1 hQ'.1 hQ'.2 hne_xy)
      simp_rw [hinner]
      -- Swap sum over (x, y) and Q'
      have hswap :
          ∑ x : Fin (B * p i), ∑ y : Fin (B * p j),
            ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset V => (⟨i, x⟩ : V) ∈ Q' ∧ (⟨j, y⟩ : V) ∈ Q'),
              wG Q' =
          ∑ Q' : Finset V,
            ∑ x : Fin (B * p i), ∑ y : Fin (B * p j),
              (if (⟨i, x⟩ : V) ∈ Q' ∧ (⟨j, y⟩ : V) ∈ Q' then wG Q' else 0) := by
        simp_rw [Finset.sum_filter]
        calc ∑ x : Fin (B * p i), ∑ y : Fin (B * p j), ∑ Q' : Finset V,
                (if (⟨i, x⟩ : V) ∈ Q' ∧ (⟨j, y⟩ : V) ∈ Q' then wG Q' else 0)
            = ∑ x : Fin (B * p i), ∑ Q' : Finset V, ∑ y : Fin (B * p j),
                (if (⟨i, x⟩ : V) ∈ Q' ∧ (⟨j, y⟩ : V) ∈ Q' then wG Q' else 0) :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ Q' : Finset V, ∑ x : Fin (B * p i), ∑ y : Fin (B * p j),
                (if (⟨i, x⟩ : V) ∈ Q' ∧ (⟨j, y⟩ : V) ∈ Q' then wG Q' else 0) := Finset.sum_comm
      rw [hswap]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun Q' _ => ?_
      by_cases hw0 : wG Q' = 0
      · simp [hw0]
      · have hclG := hsuppG Q' hw0
        have huniq : ∀ k : Fin n, ∀ a₁ a₂ : Fin (B * p k),
            (⟨k, a₁⟩ : V) ∈ Q' → (⟨k, a₂⟩ : V) ∈ Q' → a₁ = a₂ := by
          intro k a₁ a₂ h1 h2
          by_contra hne
          have hne' : (⟨k, a₁⟩ : V) ≠ ⟨k, a₂⟩ := fun h => hne (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
          exact (hclG.1 h1 h2 hne').1 rfl
        by_cases hmem : i ∈ proj Q' ∧ j ∈ proj Q'
        · simp only [hmem]
          rcases Finset.mem_image.mp hmem.1 with ⟨⟨i', x₀⟩, hx₀, hi'⟩
          dsimp only at hi'; subst i'
          rcases Finset.mem_image.mp hmem.2 with ⟨⟨j', y₀⟩, hy₀, hj'⟩
          dsimp only at hj'; subst j'
          symm
          rw [Finset.sum_eq_single x₀]
          · rw [Finset.sum_eq_single y₀]
            · simp [hx₀, hy₀]
            · intro y _ hyne
              have hnot : ¬ ((⟨j, y⟩ : V) ∈ Q') := fun h => hyne (huniq j y y₀ h hy₀)
              simp [hnot]
            · intro hy; exact absurd (Finset.mem_univ y₀) hy
          · intro x _ hxne
            refine Finset.sum_eq_zero fun y _ => ?_
            have hnot : ¬ ((⟨i, x⟩ : V) ∈ Q') := fun h => hxne (huniq i x x₀ h hx₀)
            simp [hnot]
          · intro hx; exact absurd (Finset.mem_univ x₀) hx
        · simp only [hmem, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
          split_ifs with hxy
          · exfalso
            exact hmem ⟨Finset.mem_image.mpr ⟨⟨i, x⟩, hxy.1, rfl⟩,
                        Finset.mem_image.mpr ⟨⟨j, y⟩, hxy.2, rfl⟩⟩
          · rfl
    have hcount_edges :
        ∑ x : Fin (B * p i), ∑ y : Fin (B * p j),
          (if G.Adj ⟨i, x⟩ ⟨j, y⟩ then (1 : ℝ) else 0) =
        ((B : ℝ) * (p i : ℝ)) * ((p j : ℝ) * (a i j : ℝ)) := by
      have hrow : ∀ x : Fin (B * p i),
          ∑ y : Fin (B * p j), (if G.Adj ⟨i, x⟩ ⟨j, y⟩ then (1 : ℝ) else 0) =
          (p j : ℝ) * (a i j : ℝ) := by
        intro x
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hfilt : Finset.univ.filter (fun y : Fin (B * p j) => G.Adj ⟨i, x⟩ ⟨j, y⟩) =
            Finset.univ.filter (fun y : Fin (B * p j) => (x.1 + y.1) % B < a i j) := by
          ext y; simp [G, hij]
        rw [hfilt, card_fin_mul_mod_lt B (p j) (a i j) x.1 hB (ha_le i j)]
        push_cast; rfl
      simp_rw [hrow]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [← Finset.sum_div, hsum_proj, hsum_edges, hcount_edges, hμ i, hμ j, hW i j]
    have hBne : (B : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hB)
    have hLne : (L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hL)
    field_simp [hBne, hLne]

/-- Every positive real number can be approximated arbitrarily closely by a positive rational,
and a real in `(0, 1]` by a rational in `(0, 1]`. -/
lemma exists_rat_approx_pos {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    ∃ q : ℚ, (0 : ℝ) < (q : ℝ) ∧ |(q : ℝ) - x| < ε := by
  have hlo : max (0 : ℝ) (x - ε) < x + ε := by
    rw [max_lt_iff]; exact ⟨by linarith, by linarith⟩
  rcases exists_rat_btwn hlo with ⟨q, hq1, hq2⟩
  refine ⟨q, lt_of_le_of_lt (le_max_left _ _) hq1, ?_⟩
  rw [abs_lt]
  have : x - ε < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
  constructor <;> linarith

lemma exists_rat_approx_Ioc {x ε : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hε : 0 < ε) :
    ∃ q : ℚ, (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ |(q : ℝ) - x| < ε := by
  by_cases hxeq : x = 1
  · subst hxeq
    exact ⟨1, by norm_num, by norm_num, by simpa using hε⟩
  · have hxlt : x < 1 := lt_of_le_of_ne hx1 hxeq
    have hlo : max (0 : ℝ) (x - ε) < min (1 : ℝ) (x + ε) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rcases exists_rat_btwn hlo with ⟨q, hq1, hq2⟩
    refine ⟨q, lt_of_le_of_lt (le_max_left _ _) hq1,
      le_of_lt (lt_of_lt_of_le hq2 (min_le_left _ _)), ?_⟩
    rw [abs_lt]
    have h1 : x - ε < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
    have h2 : (q : ℝ) < x + ε := lt_of_lt_of_le hq2 (min_le_right _ _)
    constructor <;> linarith

/-- Strict-slack real transfer: if an unweighted threshold theorem holds at `b`, then every
finite weighted graph with STRICT deficit `< b` admits a weighted fractional $K_r$-decomposition. -/
theorem hasWeightedDecomp_of_unweighted_strict {n r : ℕ} {b : ℝ} (hr : 2 ≤ r)
    (hT : UnweightedThreshold r b)
    (WG : WeightedGraph (Fin n))
    (hstrict : ∀ i : Fin n, ∑ j : Fin n, WG.μ j * (1 - WG.W i j) < b) :
    HasWeightedDecomp WG r := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨fun _ => 0, fun _ => le_refl 0, fun _ h => absurd rfl h, fun u => Fin.elim0 u⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  by_contra hno
  rcases exists_weightedDecomp_or_farkas WG hr with hdec | ⟨p, hp_symm, hp_diag, hp_cl, hp_neg⟩
  · exact hno hdec
  -- Slack on deficit and on Farkas pairing
  have hdef_gap : ∃ γ : ℝ, 0 < γ ∧ ∀ i : Fin n, ∑ j : Fin n, WG.μ j * (1 - WG.W i j) + γ ≤ b := by
    let S := Finset.univ.image (fun i : Fin n => b - ∑ j : Fin n, WG.μ j * (1 - WG.W i j))
    have hSne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hn_pos⟩)⟩
    refine ⟨S.min' hSne, ?_, ?_⟩
    · rw [Finset.lt_min'_iff]
      rintro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      linarith [hstrict i]
    · intro i
      have hle : S.min' hSne ≤ b - ∑ j : Fin n, WG.μ j * (1 - WG.W i j) :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      linarith
  rcases hdef_gap with ⟨γ, hγ_pos, hγ⟩
  let Pmax : ℝ := 1 + ∑ u : Fin n, ∑ v : Fin n, |p u v|
  have hPmax_pos : 0 < Pmax := by
    have : 0 ≤ ∑ u : Fin n, ∑ v : Fin n, |p u v| :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => abs_nonneg _
    linarith
  let gapF : ℝ := -(∑ u : Fin n, ∑ v : Fin n, WG.μ u * WG.μ v * WG.W u v * p u v)
  have hgapF_pos : 0 < gapF := by linarith
  -- Choose ε > 0 small enough for both deficit slack and Farkas sign preservation
  let ε : ℝ := min (1 / (4 * (n : ℝ)))
    (min (γ / (4 * (n : ℝ) + 4)) (gapF / (12 * Pmax * ((n : ℝ) + 1))))
  have hε_pos : 0 < ε := by
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    apply lt_min
    · positivity
    · apply lt_min <;> positivity
  -- Approximate μ_i by positive rationals q_i, then normalize
  have hq_ex : ∀ i : Fin n, ∃ q : ℚ, (0 : ℝ) < (q : ℝ) ∧ |(q : ℝ) - WG.μ i| < ε :=
    fun i => exists_rat_approx_pos (WG.hμ_pos i) hε_pos
  choose q hq_pos hq_approx using hq_ex
  let Qsum : ℚ := ∑ i : Fin n, q i
  have hQsum_diff : |(Qsum : ℝ) - 1| ≤ (n : ℝ) * ε := by
    have : (Qsum : ℝ) - 1 = ∑ i : Fin n, ((q i : ℝ) - WG.μ i) := by
      simp only [Qsum, Rat.cast_sum, ← WG.hμ_sum, Finset.sum_sub_distrib]
    rw [this]
    calc |∑ i : Fin n, ((q i : ℝ) - WG.μ i)|
        ≤ ∑ i : Fin n, |(q i : ℝ) - WG.μ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ε := Finset.sum_le_sum fun i _ => le_of_lt (hq_approx i)
      _ = (n : ℝ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]
  have hQsum_ge : (3 : ℝ) / 4 ≤ (Qsum : ℝ) := by
    have h1 : (n : ℝ) * ε ≤ 1 / 4 := by
      have hε1 : ε ≤ 1 / (4 * (n : ℝ)) := min_le_left _ _
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      calc (n : ℝ) * ε ≤ (n : ℝ) * (1 / (4 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hε1 (le_of_lt hnR)
        _ = 1 / 4 := by field_simp [ne_of_gt hnR]
    have h2 := (abs_le.mp hQsum_diff).1
    linarith
  have hQsum_pos : (0 : ℝ) < (Qsum : ℝ) := by linarith
  let μq : Fin n → ℚ := fun i => q i / Qsum
  have hμq_pos : ∀ i, (0 : ℝ) < (μq i : ℝ) := fun i => by
    simp only [μq, Rat.cast_div]; exact div_pos (hq_pos i) hQsum_pos
  have hμq_sum : ∑ i : Fin n, (μq i : ℝ) = 1 := by
    simp only [μq, Rat.cast_div, ← Finset.sum_div]
    have : ∑ i : Fin n, (q i : ℝ) = (Qsum : ℝ) := by simp [Qsum]
    rw [this, div_self (ne_of_gt hQsum_pos)]
  have hμq_diff : ∀ i : Fin n, |(μq i : ℝ) - WG.μ i| ≤ 2 * ε * (1 + (n : ℝ)) := by
    intro i
    have hμle1 : WG.μ i ≤ 1 := by
      rw [← WG.hμ_sum]
      exact Finset.single_le_sum (fun j _ => le_of_lt (WG.hμ_pos j)) (Finset.mem_univ i)
    have hcalc : (μq i : ℝ) - WG.μ i =
        (((q i : ℝ) - WG.μ i) + WG.μ i * (1 - (Qsum : ℝ))) / (Qsum : ℝ) := by
      simp only [μq, Rat.cast_div]
      field_simp [ne_of_gt hQsum_pos]
      ring
    rw [hcalc, abs_div, abs_of_pos hQsum_pos]
    have hnum : |((q i : ℝ) - WG.μ i) + WG.μ i * (1 - (Qsum : ℝ))| ≤ ε + (n : ℝ) * ε := by
      calc |((q i : ℝ) - WG.μ i) + WG.μ i * (1 - (Qsum : ℝ))|
          ≤ |(q i : ℝ) - WG.μ i| + |WG.μ i * (1 - (Qsum : ℝ))| := abs_add_le _ _
        _ = |(q i : ℝ) - WG.μ i| + WG.μ i * |(Qsum : ℝ) - 1| := by
            rw [abs_mul, abs_of_pos (WG.hμ_pos i), abs_sub_comm 1 (Qsum : ℝ)]
        _ ≤ ε + 1 * ((n : ℝ) * ε) := by
            have h1 : |(q i : ℝ) - WG.μ i| ≤ ε := le_of_lt (hq_approx i)
            have h2 : WG.μ i * |(Qsum : ℝ) - 1| ≤ 1 * ((n : ℝ) * ε) :=
              mul_le_mul hμle1 hQsum_diff (abs_nonneg _) (by norm_num)
            linarith
        _ = ε + (n : ℝ) * ε := by ring
    have hdiv : (ε + (n : ℝ) * ε) / (Qsum : ℝ) ≤ (ε + (n : ℝ) * ε) / (3 / 4) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hQsum_ge
    have : (ε + (n : ℝ) * ε) / (3 / 4) ≤ 2 * ε * (1 + (n : ℝ)) := by
      have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    exact le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hQsum_pos)) (le_trans hdiv this)
  -- Approximate W_{ij} symmetrically by rationals in [0, 1], preserving zeros
  have hWq_ex : ∀ i j : Fin n, ∃ r₀ : ℚ,
      0 ≤ (r₀ : ℝ) ∧ (r₀ : ℝ) ≤ 1 ∧ (WG.W i j = 0 → r₀ = 0) ∧
      (0 < WG.W i j → 0 < (r₀ : ℝ)) ∧ |(r₀ : ℝ) - WG.W i j| < ε := by
    intro i j
    by_cases h0 : WG.W i j = 0
    · exact ⟨0, by norm_num, by norm_num, fun _ => rfl, fun h => by linarith, by simpa [h0] using hε_pos⟩
    · have hpos : 0 < WG.W i j := lt_of_le_of_ne (WG.hW_nonneg i j) (Ne.symm h0)
      rcases exists_rat_approx_Ioc hpos (WG.hW_le_one i j) hε_pos with ⟨r₀, hr0, hr1, hrap⟩
      exact ⟨r₀, le_of_lt hr0, hr1, fun h => absurd h h0, fun _ => hr0, hrap⟩
  choose Wq₀ hWq0_nonneg hWq0_le1 hWq0_zero hWq0_pos hWq0_approx using hWq_ex
  let Wq : Fin n → Fin n → ℚ := fun i j => if i ≤ j then Wq₀ i j else Wq₀ j i
  have hWq_symm : ∀ i j, Wq i j = Wq j i := by
    intro i j
    by_cases hlt : i < j
    · simp [Wq, le_of_lt hlt, not_le.mpr hlt]
    · by_cases heq : i = j
      · subst heq; rfl
      · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        simp [Wq, le_of_lt hgt, not_le.mpr hgt]
  have hWq_diag : ∀ i, Wq i i = 0 := fun i => by
    simp only [Wq, le_refl, ↓reduceIte]
    exact hWq0_zero i i (WG.hW_diag i)
  have hWq_nonneg : ∀ i j, 0 ≤ (Wq i j : ℝ) := fun i j => by
    simp only [Wq]; split_ifs
    · exact hWq0_nonneg i j
    · exact hWq0_nonneg j i
  have hWq_le1 : ∀ i j, (Wq i j : ℝ) ≤ 1 := fun i j => by
    simp only [Wq]; split_ifs
    · exact hWq0_le1 i j
    · exact hWq0_le1 j i
  have hWq_approx : ∀ i j, |(Wq i j : ℝ) - WG.W i j| < ε := fun i j => by
    simp only [Wq]; split_ifs
    · exact hWq0_approx i j
    · rw [WG.hW_symm i j]; exact hWq0_approx j i
  have hWq_supp : ∀ i j, 0 < (Wq i j : ℝ) → 0 < WG.W i j := fun i j hpos => by
    by_contra hnot
    have h0 : WG.W i j = 0 := le_antisymm (not_lt.mp hnot) (WG.hW_nonneg i j)
    have hq0 : Wq i j = 0 := by
      simp only [Wq]; split_ifs
      · exact hWq0_zero i j h0
      · exact hWq0_zero j i (by rw [WG.hW_symm j i]; exact h0)
    simp [hq0] at hpos
  let WGq : WeightedGraph (Fin n) := {
    μ := fun i => (μq i : ℝ)
    W := fun i j => (Wq i j : ℝ)
    hμ_pos := hμq_pos
    hμ_sum := hμq_sum
    hW_symm := fun i j => by rw [hWq_symm i j]
    hW_diag := fun i => by simp [hWq_diag i]
    hW_nonneg := hWq_nonneg
    hW_le_one := hWq_le1
  }
  -- Deficit of WGq is at most b
  have hdef_q : HasDeficitAtMost WGq b := by
    intro i
    have hdiff :
        ∑ j : Fin n, WGq.μ j * (1 - WGq.W i j) - ∑ j : Fin n, WG.μ j * (1 - WG.W i j) ≤ γ := by
      have hsub : ∑ j : Fin n, WGq.μ j * (1 - WGq.W i j) -
            ∑ j : Fin n, WG.μ j * (1 - WG.W i j) =
          ∑ j : Fin n, ((WGq.μ j - WG.μ j) * (1 - WGq.W i j) +
            WG.μ j * (WG.W i j - WGq.W i j)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsub]
      have hterm1' : ∑ j : Fin n, |WGq.μ j - WG.μ j| ≤ 3 * (n : ℝ) * ε := by
        have hsum_q : ∑ j : Fin n, |(q j : ℝ) - WG.μ j| ≤ (n : ℝ) * ε :=
          le_trans (Finset.sum_le_sum fun j _ => le_of_lt (hq_approx j))
            (by simp [Finset.sum_const, nsmul_eq_mul])
        have hstep : ∀ j : Fin n, |WGq.μ j - WG.μ j| ≤
            (|(q j : ℝ) - WG.μ j| + WG.μ j * |(Qsum : ℝ) - 1|) / (Qsum : ℝ) := by
          intro j
          have hcalc : WGq.μ j - WG.μ j =
              (((q j : ℝ) - WG.μ j) + WG.μ j * (1 - (Qsum : ℝ))) / (Qsum : ℝ) := by
            simp only [WGq, μq, Rat.cast_div]
            field_simp [ne_of_gt hQsum_pos]; ring
          rw [hcalc, abs_div, abs_of_pos hQsum_pos]
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hQsum_pos)
          calc |((q j : ℝ) - WG.μ j) + WG.μ j * (1 - (Qsum : ℝ))|
              ≤ |(q j : ℝ) - WG.μ j| + |WG.μ j * (1 - (Qsum : ℝ))| := abs_add_le _ _
            _ = |(q j : ℝ) - WG.μ j| + WG.μ j * |(Qsum : ℝ) - 1| := by
                rw [abs_mul, abs_of_pos (WG.hμ_pos j), abs_sub_comm 1 (Qsum : ℝ)]
        calc ∑ j : Fin n, |WGq.μ j - WG.μ j|
            ≤ ∑ j : Fin n, (|(q j : ℝ) - WG.μ j| + WG.μ j * |(Qsum : ℝ) - 1|) / (Qsum : ℝ) :=
              Finset.sum_le_sum fun j _ => hstep j
          _ = ((∑ j : Fin n, |(q j : ℝ) - WG.μ j|) +
              (∑ j : Fin n, WG.μ j) * |(Qsum : ℝ) - 1|) / (Qsum : ℝ) := by
              rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_mul]
          _ ≤ ((n : ℝ) * ε + 1 * ((n : ℝ) * ε)) / (3 / 4) := by
              rw [WG.hμ_sum]
              have hnum : (∑ j : Fin n, |(q j : ℝ) - WG.μ j|) + 1 * |(Qsum : ℝ) - 1| ≤
                  (n : ℝ) * ε + 1 * ((n : ℝ) * ε) := by linarith
              calc ((∑ j : Fin n, |(q j : ℝ) - WG.μ j|) + 1 * |(Qsum : ℝ) - 1|) / (Qsum : ℝ)
                  ≤ ((n : ℝ) * ε + 1 * ((n : ℝ) * ε)) / (Qsum : ℝ) :=
                    div_le_div_of_nonneg_right hnum (le_of_lt hQsum_pos)
                _ ≤ ((n : ℝ) * ε + 1 * ((n : ℝ) * ε)) / (3 / 4) :=
                    div_le_div_of_nonneg_left (by positivity) (by norm_num) hQsum_ge
          _ ≤ 3 * (n : ℝ) * ε := by
              have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
              nlinarith
      have hbd : ∑ j : Fin n, ((WGq.μ j - WG.μ j) * (1 - WGq.W i j) +
            WG.μ j * (WG.W i j - WGq.W i j)) ≤ 3 * (n : ℝ) * ε + ε := by
        calc ∑ j : Fin n, ((WGq.μ j - WG.μ j) * (1 - WGq.W i j) +
              WG.μ j * (WG.W i j - WGq.W i j))
            ≤ ∑ j : Fin n, (|WGq.μ j - WG.μ j| * 1 + WG.μ j * ε) := by
              refine Finset.sum_le_sum fun j _ => add_le_add ?_ ?_
              · have h1 : 0 ≤ 1 - WGq.W i j := by linarith [WGq.hW_le_one i j]
                have h2 : 1 - WGq.W i j ≤ 1 := by linarith [WGq.hW_nonneg i j]
                calc (WGq.μ j - WG.μ j) * (1 - WGq.W i j)
                    ≤ |WGq.μ j - WG.μ j| * (1 - WGq.W i j) :=
                      mul_le_mul_of_nonneg_right (le_abs_self _) h1
                  _ ≤ |WGq.μ j - WG.μ j| * 1 :=
                      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
              · have h1 : WG.W i j - WGq.W i j ≤ ε := by
                  have := (abs_lt.mp (hWq_approx i j)).1; linarith
                exact mul_le_mul_of_nonneg_left h1 (le_of_lt (WG.hμ_pos j))
          _ = (∑ j : Fin n, |WGq.μ j - WG.μ j|) + (∑ j : Fin n, WG.μ j) * ε := by
              rw [Finset.sum_add_distrib, Finset.sum_mul]
              simp
          _ ≤ 3 * (n : ℝ) * ε + ε := by rw [WG.hμ_sum, one_mul]; linarith
      have hε2 : ε ≤ γ / (4 * (n : ℝ) + 4) := le_trans (min_le_right _ _) (min_le_left _ _)
      have h4pos : (0 : ℝ) < 4 * (n : ℝ) + 4 := by positivity
      have hγ_le : (4 * (n : ℝ) + 4) * ε ≤ γ := by
        have := (le_div_iff₀ h4pos).mp hε2; linarith
      have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    linarith [hγ i]
  -- Farkas pairing of WGq with p is still strictly negative
  have hneg_q : ∑ u : Fin n, ∑ v : Fin n, WGq.μ u * WGq.μ v * WGq.W u v * p u v < 0 := by
    have hdiff_F : ∀ u v : Fin n,
        |WGq.μ u * WGq.μ v * WGq.W u v - WG.μ u * WG.μ v * WG.W u v| ≤
        6 * ((n : ℝ) + 1) * ε := by
      intro u v
      have hμu_le1 : WG.μ u ≤ 1 := by
        rw [← WG.hμ_sum]
        exact Finset.single_le_sum (fun j _ => le_of_lt (WG.hμ_pos j)) (Finset.mem_univ u)
      have hμqv_le1 : WGq.μ v ≤ 1 := by
        rw [← WGq.hμ_sum]
        exact Finset.single_le_sum (fun j _ => le_of_lt (WGq.hμ_pos j)) (Finset.mem_univ v)
      have hμqu_le1 : WGq.μ u ≤ 1 := by
        rw [← WGq.hμ_sum]
        exact Finset.single_le_sum (fun j _ => le_of_lt (WGq.hμ_pos j)) (Finset.mem_univ u)
      have htel : WGq.μ u * WGq.μ v * WGq.W u v - WG.μ u * WG.μ v * WG.W u v =
          (WGq.μ u - WG.μ u) * WGq.μ v * WGq.W u v +
          WG.μ u * (WGq.μ v - WG.μ v) * WGq.W u v +
          WG.μ u * WG.μ v * (WGq.W u v - WG.W u v) := by ring
      rw [htel]
      have h1 : |(WGq.μ u - WG.μ u) * WGq.μ v * WGq.W u v| ≤ 2 * ε * (1 + (n : ℝ)) := by
        rw [abs_mul, abs_mul, abs_of_pos (WGq.hμ_pos v), abs_of_nonneg (WGq.hW_nonneg u v)]
        have hstep1 : |WGq.μ u - WG.μ u| * WGq.μ v ≤ |WGq.μ u - WG.μ u| * 1 :=
          mul_le_mul_of_nonneg_left hμqv_le1 (abs_nonneg _)
        have hstep2 : |WGq.μ u - WG.μ u| * WGq.μ v * WGq.W u v ≤ |WGq.μ u - WG.μ u| * 1 * 1 :=
          mul_le_mul hstep1 (WGq.hW_le_one u v) (WGq.hW_nonneg u v) (by positivity)
        have hdiff_u := hμq_diff u
        dsimp only [WGq] at hstep2 ⊢
        linarith
      have h2 : |WG.μ u * (WGq.μ v - WG.μ v) * WGq.W u v| ≤ 2 * ε * (1 + (n : ℝ)) := by
        rw [abs_mul, abs_mul, abs_of_pos (WG.hμ_pos u), abs_of_nonneg (WGq.hW_nonneg u v)]
        have hstep1 : WG.μ u * |WGq.μ v - WG.μ v| ≤ 1 * |WGq.μ v - WG.μ v| :=
          mul_le_mul_of_nonneg_right hμu_le1 (abs_nonneg _)
        have hstep2 : WG.μ u * |WGq.μ v - WG.μ v| * WGq.W u v ≤ 1 * |WGq.μ v - WG.μ v| * 1 :=
          mul_le_mul hstep1 (WGq.hW_le_one u v) (WGq.hW_nonneg u v) (by positivity)
        have hdiff_v := hμq_diff v
        dsimp only [WGq] at hstep2 ⊢
        linarith
      have h3 : |WG.μ u * WG.μ v * (WGq.W u v - WG.W u v)| ≤ ε := by
        have hμv_le1 : WG.μ v ≤ 1 := by
          rw [← WG.hμ_sum]
          exact Finset.single_le_sum (fun j _ => le_of_lt (WG.hμ_pos j)) (Finset.mem_univ v)
        rw [abs_mul, abs_mul, abs_of_pos (WG.hμ_pos u), abs_of_pos (WG.hμ_pos v)]
        have hstep1 : WG.μ u * WG.μ v ≤ 1 * 1 :=
          mul_le_mul hμu_le1 hμv_le1 (le_of_lt (WG.hμ_pos v)) (by norm_num)
        have hstep2 : WG.μ u * WG.μ v * |WGq.W u v - WG.W u v| ≤ 1 * 1 * ε :=
          mul_le_mul hstep1 (le_of_lt (hWq_approx u v)) (abs_nonneg _) (by norm_num)
        linarith
      have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have htri1 := abs_add_le
        ((WGq.μ u - WG.μ u) * WGq.μ v * WGq.W u v + WG.μ u * (WGq.μ v - WG.μ v) * WGq.W u v)
        (WG.μ u * WG.μ v * (WGq.W u v - WG.W u v))
      have htri2 := abs_add_le
        ((WGq.μ u - WG.μ u) * WGq.μ v * WGq.W u v)
        (WG.μ u * (WGq.μ v - WG.μ v) * WGq.W u v)
      nlinarith
    have htotal :
        ∑ u : Fin n, ∑ v : Fin n, WGq.μ u * WGq.μ v * WGq.W u v * p u v -
        ∑ u : Fin n, ∑ v : Fin n, WG.μ u * WG.μ v * WG.W u v * p u v ≤ gapF / 2 := by
      have hsub :
          ∑ u : Fin n, ∑ v : Fin n, WGq.μ u * WGq.μ v * WGq.W u v * p u v -
          ∑ u : Fin n, ∑ v : Fin n, WG.μ u * WG.μ v * WG.W u v * p u v =
          ∑ u : Fin n, ∑ v : Fin n,
            (WGq.μ u * WGq.μ v * WGq.W u v - WG.μ u * WG.μ v * WG.W u v) * p u v := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [hsub]
      calc ∑ u : Fin n, ∑ v : Fin n,
            (WGq.μ u * WGq.μ v * WGq.W u v - WG.μ u * WG.μ v * WG.W u v) * p u v
          ≤ ∑ u : Fin n, ∑ v : Fin n, (6 * ((n : ℝ) + 1) * ε) * |p u v| := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
            calc (WGq.μ u * WGq.μ v * WGq.W u v - WG.μ u * WG.μ v * WG.W u v) * p u v
                ≤ |(WGq.μ u * WGq.μ v * WGq.W u v - WG.μ u * WG.μ v * WG.W u v) * p u v| :=
                  le_abs_self _
              _ = |WGq.μ u * WGq.μ v * WGq.W u v - WG.μ u * WG.μ v * WG.W u v| * |p u v| :=
                  abs_mul _ _
              _ ≤ (6 * ((n : ℝ) + 1) * ε) * |p u v| :=
                  mul_le_mul_of_nonneg_right (hdiff_F u v) (abs_nonneg _)
        _ = (6 * ((n : ℝ) + 1) * ε) * (∑ u : Fin n, ∑ v : Fin n, |p u v|) := by
            simp_rw [← Finset.mul_sum]
        _ ≤ (6 * ((n : ℝ) + 1) * ε) * Pmax := by
            have hP : ∑ u : Fin n, ∑ v : Fin n, |p u v| ≤ Pmax := by dsimp [Pmax]; linarith
            exact mul_le_mul_of_nonneg_left hP (by positivity)
        _ ≤ gapF / 2 := by
            have hε3 : ε ≤ gapF / (12 * Pmax * ((n : ℝ) + 1)) :=
              le_trans (min_le_right _ _) (min_le_right _ _)
            have hdpos : (0 : ℝ) < 12 * Pmax * ((n : ℝ) + 1) := by positivity
            have hmul := (le_div_iff₀ hdpos).mp hε3
            linarith
    dsimp only [gapF] at htotal
    linarith
  -- Clear denominators of μq and Wq to invoke `hasWeightedDecomp_of_rational_blowup`
  let L : ℕ := ∏ i : Fin n, (μq i).den
  have hL_pos : 0 < L := Finset.prod_pos fun i _ => (μq i).pos
  let p_nat : Fin n → ℕ := fun i => (μq i).num.toNat * (L / (μq i).den)
  have hμq_pos_rat : ∀ i, 0 < μq i := fun i => by exact_mod_cast hμq_pos i
  have hμq_num_pos : ∀ i, 0 < (μq i).num := fun i => Rat.num_pos.mpr (hμq_pos_rat i)
  have hp_nat_pos : ∀ i, 0 < p_nat i := fun i => by
    have hdiv : (μq i).den ∣ L := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hq_pos' : 0 < L / (μq i).den := Nat.div_pos (Nat.le_of_dvd hL_pos hdiv) (μq i).pos
    exact Nat.mul_pos (Int.pos_iff_toNat_pos.mp (hμq_num_pos i)) hq_pos'
  have hμ_eq : ∀ i, WGq.μ i = (p_nat i : ℝ) / (L : ℝ) := by
    intro i
    have hdiv : (μq i).den ∣ L := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hmulL : (L / (μq i).den) * (μq i).den = L := Nat.div_mul_cancel hdiv
    have hnum_eq : ((μq i).num.toNat : ℤ) = (μq i).num := Int.toNat_of_nonneg (le_of_lt (hμq_num_pos i))
    have hnum_R : ((μq i).num.toNat : ℝ) = ((μq i).num : ℝ) := by exact_mod_cast hnum_eq
    have hden_ne : ((μq i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (μq i).pos)
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hL_pos)
    have hmulL_R : ((L / (μq i).den : ℕ) : ℝ) * ((μq i).den : ℝ) = (L : ℝ) := by
      exact_mod_cast hmulL
    simp only [WGq, p_nat, Nat.cast_mul, hnum_R, Rat.cast_def]
    field_simp [hden_ne, hL_ne]
    nlinarith
  have hp_nat_sum : ∑ i : Fin n, p_nat i = L := by
    have hR : (∑ i : Fin n, (p_nat i : ℝ)) = (L : ℝ) := by
      have h1 : (∑ i : Fin n, (p_nat i : ℝ)) / (L : ℝ) = 1 := by
        rw [Finset.sum_div]
        simpa [← hμ_eq] using WGq.hμ_sum
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hL_pos)
      exact (div_eq_one_iff_eq hL_ne).mp h1
    exact_mod_cast hR
  let B : ℕ := ∏ e : Fin n × Fin n, (Wq e.1 e.2).den
  have hB_pos : 0 < B := Finset.prod_pos fun e _ => (Wq e.1 e.2).pos
  let a_nat : Fin n → Fin n → ℕ := fun i j => (Wq i j).num.toNat * (B / (Wq i j).den)
  have hWq_nn_rat : ∀ i j, 0 ≤ Wq i j := fun i j => by exact_mod_cast hWq_nonneg i j
  have hWq_num_nn : ∀ i j, 0 ≤ (Wq i j).num := fun i j => Rat.num_nonneg.mpr (hWq_nn_rat i j)
  have hW_eq : ∀ i j, WGq.W i j = (a_nat i j : ℝ) / (B : ℝ) := by
    intro i j
    have hdiv : (Wq i j).den ∣ B := Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))
    have hmulB : (B / (Wq i j).den) * (Wq i j).den = B := Nat.div_mul_cancel hdiv
    have hnum_eq : ((Wq i j).num.toNat : ℤ) = (Wq i j).num := Int.toNat_of_nonneg (hWq_num_nn i j)
    have hnum_R : ((Wq i j).num.toNat : ℝ) = ((Wq i j).num : ℝ) := by exact_mod_cast hnum_eq
    have hden_ne : ((Wq i j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Wq i j).pos)
    have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hB_pos)
    have hmulB_R : ((B / (Wq i j).den : ℕ) : ℝ) * ((Wq i j).den : ℝ) = (B : ℝ) := by
      exact_mod_cast hmulB
    simp only [WGq, a_nat, Nat.cast_mul, hnum_R, Rat.cast_def]
    field_simp [hden_ne, hB_ne]
    nlinarith
  have ha_le : ∀ i j, a_nat i j ≤ B := by
    intro i j
    have h1 : (a_nat i j : ℝ) / (B : ℝ) ≤ 1 := by rw [← hW_eq i j]; exact WGq.hW_le_one i j
    have h2 : (a_nat i j : ℝ) ≤ (B : ℝ) := (div_le_one (Nat.cast_pos.mpr hB_pos)).mp h1
    exact_mod_cast h2
  have hdec_q : HasWeightedDecomp WGq r :=
    hasWeightedDecomp_of_rational_blowup hT WGq hdef_q L B hL_pos hB_pos
      p_nat hp_nat_pos hp_nat_sum hμ_eq a_nat
      (fun i j => by simp only [a_nat, hWq_symm i j])
      (fun i => by simp [a_nat, hWq_diag i])
      ha_le hW_eq
  have hp_cl_q : ∀ Q : Finset (Fin n), IsSupportClique WGq.W r Q → 0 ≤ ∑ u ∈ Q, ∑ v ∈ Q, p u v :=
    fun Q hQ => hp_cl Q ⟨hQ.1, fun u hu v hv huv => hWq_supp u v (hQ.2 u hu v hv huv)⟩
  exact farkas_not_hasWeightedDecomp p hp_diag hp_cl_q hneg_q hdec_q

/-- Exact unweighted-to-weighted transfer (covering equality): for `r ≥ 3` and `0 < b < 1`,
an unweighted minimum-degree threshold `1 - b` implies `P_prop r b` on all real weighted graphs. -/
theorem P_prop_of_unweighted {r : ℕ} {b : ℝ} (hr : 3 ≤ r) (hb0 : 0 < b) (hb1 : b < 1)
    (hT : UnweightedThreshold r b) : P_prop r b := by
  intro n WG hdef
  by_cases hn : n = 0
  · subst hn
    exact ⟨fun _ => 0, fun _ => le_refl 0, fun _ h => absurd rfl h, fun u => Fin.elim0 u⟩
  by_contra hno
  rcases exists_weightedDecomp_or_farkas WG (by omega : 2 ≤ r) with hdec | ⟨p, hp_symm, hp_diag, hp_cl, hp_neg⟩
  · exact hno hdec
  -- Adjoin a new vertex of mass η ∈ (0, b) connected with weight 1 to all old vertices
  let M : ℝ := 1 + ∑ u : Fin n, ∑ v : Fin n, |p u v|
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ u : Fin n, ∑ v : Fin n, |p u v| :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => abs_nonneg _
    linarith
  let K : ℝ := (r : ℝ) * M
  have hK_pos : 0 < K := by
    have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    exact mul_pos hrR hM_pos
  let S₀ : ℝ := ∑ u : Fin n, ∑ v : Fin n, WG.μ u * WG.μ v * WG.W u v * p u v
  have hS₀_neg : S₀ < 0 := hp_neg
  -- Choose η > 0 small enough so (1 - η)^2 * S₀ + 2 * η * (1 - η) * K < 0 and η < b
  let η : ℝ := min (b / 2) (min (1 / 2) ((-S₀) / (8 * K)))
  have hη_pos : 0 < η := by
    apply lt_min (by linarith)
    apply lt_min (by norm_num)
    exact div_pos (by linarith) (by positivity)
  have hη_lt_b : η < b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hη_le_half : η ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h1mη_pos : 0 < 1 - η := by linarith
  -- Build the extended weighted graph on Option (Fin n) ≃ Fin (n + 1)
  let WG' : WeightedGraph (Option (Fin n)) := {
    μ := fun o => match o with
      | none => η
      | some i => (1 - η) * WG.μ i
    W := fun o₁ o₂ => match o₁, o₂ with
      | none, none => 0
      | none, some _ => 1
      | some _, none => 1
      | some i, some j => WG.W i j
    hμ_pos := fun o => by
      cases o with
      | none => exact hη_pos
      | some i => exact mul_pos h1mη_pos (WG.hμ_pos i)
    hμ_sum := by
      rw [Fintype.sum_option, ← Finset.mul_sum, WG.hμ_sum]
      ring
    hW_symm := fun o₁ o₂ => by
      cases o₁ <;> cases o₂ <;> simp [WG.hW_symm]
    hW_diag := fun o => by
      cases o <;> simp [WG.hW_diag]
    hW_nonneg := fun o₁ o₂ => by
      cases o₁ <;> cases o₂ <;> simp [WG.hW_nonneg]
    hW_le_one := fun o₁ o₂ => by
      cases o₁ <;> cases o₂ <;> simp [WG.hW_le_one]
  }
  have hstrict' : ∀ o : Option (Fin n), ∑ o' : Option (Fin n), WG'.μ o' * (1 - WG'.W o o') < b := by
    intro o
    cases o with
    | none =>
      rw [Fintype.sum_option]
      simp [WG', hη_lt_b]
    | some i =>
      rw [Fintype.sum_option]
      simp only [WG', sub_self, mul_zero, zero_add]
      have : ∑ j : Fin n, (1 - η) * WG.μ j * (1 - WG.W i j) =
          (1 - η) * ∑ j : Fin n, WG.μ j * (1 - WG.W i j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      have h1 : (1 - η) * ∑ j : Fin n, WG.μ j * (1 - WG.W i j) ≤ (1 - η) * b :=
        mul_le_mul_of_nonneg_left (hdef i) (le_of_lt h1mη_pos)
      nlinarith
  -- Transfer WG' to Fin (n + 1) to apply `hasWeightedDecomp_of_unweighted_strict`
  let e : Option (Fin n) ≃ Fin (n + 1) := Fintype.equivFin (Option (Fin n)) |>.trans
    (finCongr (by simp))
  have hstrict_fin : ∀ i : Fin (n + 1),
      ∑ j : Fin (n + 1), (WG'.mapEquiv e).μ j * (1 - (WG'.mapEquiv e).W i j) < b := by
    intro i
    have hsum := Fintype.sum_equiv e.symm
      (fun j => (WG'.mapEquiv e).μ j * (1 - (WG'.mapEquiv e).W i j))
      (fun o => WG'.μ o * (1 - WG'.W (e.symm i) o))
      (fun _ => rfl)
    rw [hsum]
    exact hstrict' (e.symm i)
  have hdec' : HasWeightedDecomp WG' r :=
    hasWeightedDecomp_of_equiv e (hasWeightedDecomp_of_unweighted_strict (by omega) hT _ hstrict_fin)
  -- Extend Farkas witness p to p' with weight K on all cross edges to `none`
  let p' : Option (Fin n) → Option (Fin n) → ℝ := fun o₁ o₂ => match o₁, o₂ with
    | none, none => 0
    | none, some _ => K
    | some _, none => K
    | some i, some j => p i j
  have hp'_diag : ∀ o, p' o o = 0 := fun o => by cases o <;> simp [p', hp_diag]
  have hp'_cl : ∀ Q : Finset (Option (Fin n)), IsSupportClique WG'.W r Q →
      0 ≤ ∑ o₁ ∈ Q, ∑ o₂ ∈ Q, p' o₁ o₂ := by
    intro Q hQ
    by_cases hnone : none ∈ Q
    · let Q₀ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => some i ∈ Q)
      have hQ_eq : Q = insert none (Q₀.image some) := by
        ext o
        cases o with
        | none => simp [hnone]
        | some i => simp [Q₀]
      have hcardQ₀ : Q₀.card = r - 1 := by
        have h1 : Q.card = Q₀.card + 1 := by
          rw [hQ_eq, Finset.card_insert_of_notMem (by simp),
              Finset.card_image_of_injective _ (Option.some_injective (Fin n))]
        have hQcard : Q.card = r := hQ.1
        omega
      have hsumQ : ∑ o₁ ∈ Q, ∑ o₂ ∈ Q, p' o₁ o₂ =
          2 * (Q₀.card : ℝ) * K + ∑ u ∈ Q₀, ∑ v ∈ Q₀, p u v := by
        rw [hQ_eq, Finset.sum_insert (by simp)]
        have hrow_none : ∑ o₂ ∈ insert none (Q₀.image some), p' none o₂ = (Q₀.card : ℝ) * K := by
          rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
          simp [p', Finset.sum_const, nsmul_eq_mul]
        rw [hrow_none, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
        have hrow_some : ∀ u ∈ Q₀, ∑ o₂ ∈ insert none (Q₀.image some), p' (some u) o₂ =
            K + ∑ v ∈ Q₀, p u v := by
          intro u _
          rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
        rw [Finset.sum_congr rfl hrow_some, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hsumQ]
      have habs : |∑ u ∈ Q₀, ∑ v ∈ Q₀, p u v| ≤ M := by
        calc |∑ u ∈ Q₀, ∑ v ∈ Q₀, p u v|
            ≤ ∑ u ∈ Q₀, |∑ v ∈ Q₀, p u v| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ u ∈ Q₀, ∑ v ∈ Q₀, |p u v| :=
              Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ u : Fin n, ∑ v : Fin n, |p u v| :=
              Finset.sum_le_univ_sum_of_nonneg (fun u => Finset.sum_nonneg fun v _ => abs_nonneg _)
                |>.trans' (Finset.sum_le_sum fun u _ =>
                  Finset.sum_le_univ_sum_of_nonneg fun v => abs_nonneg _)
          _ ≤ M := by dsimp [M]; linarith
      have hge1 : (2 : ℝ) ≤ (Q₀.card : ℝ) := by
        rw [hcardQ₀]; exact_mod_cast (by omega : 2 ≤ r - 1)
      have hrge : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hlow : -M ≤ ∑ u ∈ Q₀, ∑ v ∈ Q₀, p u v := (abs_le.mp habs).1
      dsimp only [K]
      nlinarith
    · let Q₀ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => some i ∈ Q)
      have hQ_eq : Q = Q₀.image some := by
        ext o
        cases o with
        | none => simp [hnone]
        | some i => simp [Q₀]
      have hcl₀ : IsSupportClique WG.W r Q₀ := by
        refine ⟨?_, ?_⟩
        · have := hQ.1
          rw [hQ_eq, Finset.card_image_of_injective _ (Option.some_injective (Fin n))] at this
          exact this
        · intro u hu v hv huv
          have hu' : some u ∈ Q := by rw [hQ_eq]; exact Finset.mem_image_of_mem _ hu
          have hv' : some v ∈ Q := by rw [hQ_eq]; exact Finset.mem_image_of_mem _ hv
          exact hQ.2 (some u) hu' (some v) hv' (fun h => huv (Option.some.inj h))
      have hsumQ : ∑ o₁ ∈ Q, ∑ o₂ ∈ Q, p' o₁ o₂ = ∑ u ∈ Q₀, ∑ v ∈ Q₀, p u v := by
        rw [hQ_eq, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
      rw [hsumQ]
      exact hp_cl Q₀ hcl₀
  have hp'_neg : ∑ o₁ : Option (Fin n), ∑ o₂ : Option (Fin n),
      WG'.μ o₁ * WG'.μ o₂ * WG'.W o₁ o₂ * p' o₁ o₂ < 0 := by
    have hcalc : ∑ o₁ : Option (Fin n), ∑ o₂ : Option (Fin n),
        WG'.μ o₁ * WG'.μ o₂ * WG'.W o₁ o₂ * p' o₁ o₂ =
        (1 - η) ^ 2 * S₀ + 2 * η * (1 - η) * K := by
      rw [Fintype.sum_option]
      simp_rw [Fintype.sum_option]
      simp only [WG', p', mul_zero, mul_one, zero_add]
      have h1 : ∑ j : Fin n, η * ((1 - η) * WG.μ j) * K = η * (1 - η) * K := by
        calc ∑ j : Fin n, η * ((1 - η) * WG.μ j) * K
            = (η * (1 - η) * K) * ∑ j : Fin n, WG.μ j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = η * (1 - η) * K := by rw [WG.hμ_sum, mul_one]
      have h2 : ∑ i : Fin n, (((1 - η) * WG.μ i) * η * K +
            ∑ j : Fin n, (1 - η) * WG.μ i * ((1 - η) * WG.μ j) * WG.W i j * p i j) =
          η * (1 - η) * K + (1 - η) ^ 2 * S₀ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · calc ∑ i : Fin n, (1 - η) * WG.μ i * η * K
              = (η * (1 - η) * K) * ∑ i : Fin n, WG.μ i := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
            _ = η * (1 - η) * K := by rw [WG.hμ_sum, mul_one]
        · dsimp only [S₀]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2]; ring
    rw [hcalc]
    have hη_bound : η ≤ (-S₀) / (8 * K) := le_trans (min_le_right _ _) (min_le_right _ _)
    have h8K : 0 < 8 * K := by positivity
    have hηK : 8 * K * η ≤ -S₀ := by
      have := (le_div_iff₀ h8K).mp hη_bound
      linarith
    have h1mη_ge : (1 : ℝ) / 2 ≤ 1 - η := by linarith
    have hterm : (1 - η) * S₀ + 2 * η * K < 0 := by nlinarith
    have : (1 - η) ^ 2 * S₀ + 2 * η * (1 - η) * K = (1 - η) * ((1 - η) * S₀ + 2 * η * K) := by ring
    rw [this]
    exact mul_neg_of_pos_of_neg h1mη_pos hterm
  exact farkas_not_hasWeightedDecomp p' hp'_diag hp'_cl hp'_neg hdec'

end Transfer

end FractionalCliqueDecomp
