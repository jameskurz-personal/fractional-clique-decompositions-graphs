module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import FractionalCliqueDecomp

/-!
# Palomar Solution: Fractional Clique Decompositions via Coupled Vertex-and-Edge Reweighting

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Pure term-mode Palomar solution discharging all 31 flagship theorems of `PalomarChallenge.lean`
verbatim with zero `sorry`, zero tactic blocks, zero `private` declarations, and zero `native_decide`.
-/

@[expose] public section

namespace PalomarFractionalCliqueDecomp

open Finset BigOperators

/-- A finite simple graph `G` admits a fractional $K_r$-decomposition if there exist nonnegative
weights on $r$-cliques of `G` such that every edge of `G` receives total weight `1`. -/
def HasFractionalCliqueDecomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ w : Finset V → ℝ,
    (∀ Q, 0 ≤ w Q) ∧
    (∀ Q, w Q ≠ 0 → G.IsNClique r Q) ∧
    (∀ u v : V, G.Adj u v →
      ∑ Q ∈ Finset.univ.filter (fun Q : Finset V => u ∈ Q ∧ v ∈ Q), w Q = 1)

/-- Unweighted minimum-degree threshold predicate for fractional $K_r$-decompositions. -/
def UnweightedThreshold (r : ℕ) (b : ℝ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v : Fin n, (1 - b) * (n : ℝ) ≤ (G.degree v : ℝ)) →
    HasFractionalCliqueDecomp G r

/-- The asymptotic leading deficit constant $c_0 = \frac{\sqrt{352} - 16}{6} \approx 0.460277$. -/
noncomputable def c0_const : ℝ := (Real.sqrt 352 - 16) / 6

/-- The discriminant polynomial $F_r(d) = r(r-1)^2 d^2 + 4(r-2)(1-d)(rd - 1)$ of Theorem C. -/
noncomputable def F_poly (r : ℕ) (d : ℝ) : ℝ :=
  (r : ℝ) * ((r : ℝ) - 1) ^ 2 * d ^ 2 + 4 * ((r : ℝ) - 2) * (1 - d) * ((r : ℝ) * d - 1)

/-- Regular bipartite circulant graph on `Fin m ⊕ Fin m` of degree `d` (`d ≤ m`). -/
def bipCircGraph (m d : ℕ) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj u v := match u, v with
    | Sum.inl a, Sum.inr b => (b.1 + m - a.1) % m < d
    | Sum.inr b, Sum.inl a => (b.1 + m - a.1) % m < d
    | _, _ => False
  symm := ⟨fun u v h => match u, v with
    | Sum.inl _, Sum.inl _ => h
    | Sum.inl _, Sum.inr _ => h
    | Sum.inr _, Sum.inl _ => h
    | Sum.inr _, Sum.inr _ => h⟩
  loopless := ⟨fun u h => match u with
    | Sum.inl _ => h
    | Sum.inr _ => h⟩

instance instDecidableRelBipCirc (m d : ℕ) : DecidableRel (bipCircGraph m d).Adj :=
  fun u v => match u, v with
    | Sum.inl _, Sum.inl _ => isFalse id
    | Sum.inl a, Sum.inr b => Nat.decLt ((b.1 + m - a.1) % m) d
    | Sum.inr b, Sum.inl a => Nat.decLt ((b.1 + m - a.1) % m) d
    | Sum.inr _, Sum.inr _ => isFalse id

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

/-- Complete join of three graphs `H₁, H₂, H₃` on `V₁ ⊕ (V₂ ⊕ V₃)`. -/
def threePartJoin {V₁ V₂ V₃ : Type*} (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (H₃ : SimpleGraph V₃) :
    SimpleGraph (V₁ ⊕ V₂ ⊕ V₃) where
  Adj u v := match u, v with
    | Sum.inl a, Sum.inl b => H₁.Adj a b
    | Sum.inr (Sum.inl a), Sum.inr (Sum.inl b) => H₂.Adj a b
    | Sum.inr (Sum.inr a), Sum.inr (Sum.inr b) => H₃.Adj a b
    | _, _ => True
  symm := ⟨fun u v h => match u, v with
    | Sum.inl _, Sum.inl _ => (H₁.adj_comm _ _).mp h
    | Sum.inl _, Sum.inr (Sum.inl _) => trivial
    | Sum.inl _, Sum.inr (Sum.inr _) => trivial
    | Sum.inr (Sum.inl _), Sum.inl _ => trivial
    | Sum.inr (Sum.inr _), Sum.inl _ => trivial
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => (H₂.adj_comm _ _).mp h
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => trivial
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => trivial
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => (H₃.adj_comm _ _).mp h⟩
  loopless := ⟨fun u h => match u with
    | Sum.inl a => H₁.loopless.irrefl a h
    | Sum.inr (Sum.inl a) => H₂.loopless.irrefl a h
    | Sum.inr (Sum.inr a) => H₃.loopless.irrefl a h⟩

instance instDecidableRelThreePartJoin {V₁ V₂ V₃ : Type*}
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (H₃ : SimpleGraph V₃)
    [d₁ : DecidableRel H₁.Adj] [d₂ : DecidableRel H₂.Adj] [d₃ : DecidableRel H₃.Adj] :
    DecidableRel (threePartJoin H₁ H₂ H₃).Adj :=
  fun u v => match u, v with
    | Sum.inl a, Sum.inl b => d₁ a b
    | Sum.inl _, Sum.inr _ => isTrue trivial
    | Sum.inr (Sum.inl _), Sum.inl _ => isTrue trivial
    | Sum.inr (Sum.inr _), Sum.inl _ => isTrue trivial
    | Sum.inr (Sum.inl a), Sum.inr (Sum.inl b) => d₂ a b
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => isTrue trivial
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => isTrue trivial
    | Sum.inr (Sum.inr a), Sum.inr (Sum.inr b) => d₃ a b

/-- Complete join of an arbitrary finite family of simple graphs `H : ∀ i : ι, SimpleGraph (V i)`
on the disjoint union `Σ i : ι, V i`. -/
def multiPartJoin {ι : Type*} {V : ι → Type*} (H : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (Σ i, V i) where
  Adj u v := ∀ (h : u.1 = v.1), (H u.1).Adj u.2 (h.symm ▸ v.2)
  symm := ⟨fun ⟨i, a⟩ ⟨j, b⟩ huv h =>
    @Eq.rec ι i (fun x hx => ∀ (b : V x), (∀ h0 : i = x, (H i).Adj a (h0.symm ▸ b)) → (H x).Adj b (hx ▸ a))
      (fun b hab => (H i).symm.symm a b (hab rfl)) j h.symm b huv⟩
  loopless := ⟨fun ⟨i, a⟩ hu => (H i).loopless.irrefl a (hu rfl)⟩

instance multiPartJoinDecidableRel {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    (H : ∀ i, SimpleGraph (V i)) [dH : ∀ i, DecidableRel (H i).Adj] :
    DecidableRel (multiPartJoin H).Adj := fun u v =>
  if h : u.1 = v.1 then
    match dH u.1 u.2 (h.symm ▸ v.2) with
    | isTrue hp => isTrue (fun _ => hp)
    | isFalse hn => isFalse (fun hf => hn (hf h))
  else
    isTrue (fun hf => absurd hf h)

/-- The five Flag-SDP margin constants $(\varepsilon_1, \dots, \varepsilon_5) = (0.030, 0.060, 0.032, 0.080, 0.017)$. -/
noncomputable def flagEps (k : ℕ) : ℝ :=
  match k with
  | 1 => 3 / 100
  | 2 => 3 / 50
  | 3 => 4 / 125
  | 4 => 2 / 25
  | 5 => 17 / 1000
  | _ => 0

/-- 1. Self-contained unweighted fractional triangle decomposition threshold $\delta_{K_3}^* \le 0.785 = 1 - 43/200$. -/
theorem unweighted_triangle_base_43_200 : UnweightedThreshold 3 (43 / 200) :=
  FractionalCliqueDecomp.unweighted_triangle_base_43_200

/-- 2. Baseline self-contained fractional $K_4$-decomposition threshold $\delta_{K_4}^* \le 0.879521$. -/
theorem self_contained_k4_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, (879521 / 1000000 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G 4 :=
  FractionalCliqueDecomp.self_contained_k4_bound G hmin

/-- 3. Baseline self-contained uniform fractional $K_r$-decomposition threshold $\delta_{K_r}^* \le 1 - 0.4157 / r$ for all $r \ge 4$. -/
theorem self_contained_delta_kr_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 4 ≤ r)
    (hmin : ∀ v : V, (1 - (4157 / 10000 : ℝ) / (r : ℝ)) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G r :=
  FractionalCliqueDecomp.self_contained_delta_kr_bound G hr hmin

/-- 4. Self-contained shifted tail bound $\delta_{K_r}^* \le 1 - 0.46 / (r + 600)$ for all $r \ge 5000$. -/
theorem self_contained_shifted_tail_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 5000 ≤ r)
    (hmin : ∀ v : V, (1 - (46 / 100 : ℝ) / ((r : ℝ) + 600)) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G r :=
  FractionalCliqueDecomp.self_contained_shifted_tail_bound G hr hmin

/-- 5. Defining quadratic equation $2 c_0 + \frac{3}{8} c_0^2 = 1$ for $c_0 = (\sqrt{352} - 16)/6$. -/
theorem c0_const_eq : 2 * c0_const + (3 / 8 : ℝ) * c0_const ^ 2 = 1 :=
  FractionalCliqueDecomp.c0_const_eq

/-- 6. Numerical enclosure $0.460277 < c_0 < 0.460278$. -/
theorem c0_const_bounds : (460277 / 1000000 : ℝ) < c0_const ∧ c0_const < 460278 / 1000000 :=
  FractionalCliqueDecomp.c0_const_bounds

/-- 7. Asymptotic leading constant theorem: for every $0 < c < c_0 = (\sqrt{352}-16)/6$, there exist
$r_0 \ge 4$ and $L \in \mathbb{N}$ such that $\delta(G) \ge (1 - c/(r+L))|V(G)|$ forces a fractional
$K_r$-decomposition for all $r \ge r_0$. -/
theorem asymptotic_c0_bound {c : ℝ} (hc0 : 0 < c) (hcc : c < c0_const) :
    ∃ r₀ L : ℕ, 4 ≤ r₀ ∧ ∀ (r : ℕ), r₀ ≤ r →
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v : V, (1 - c / ((r : ℝ) + (L : ℝ))) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) →
        HasFractionalCliqueDecomp G r :=
  FractionalCliqueDecomp.asymptotic_c0_bound hc0 hcc

/-- 8. Baseline conditional $K_4$ bound $\delta_{K_4}^* \le 0.871726$ under explicit hypothesis `UnweightedThreshold 3 (1/4)`. -/
theorem conditional_k4_bound (hDP : UnweightedThreshold 3 (1 / 4))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, (871726 / 1000000 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G 4 :=
  FractionalCliqueDecomp.conditional_k4_bound hDP G hmin

/-- 9. Baseline conditional uniform $K_r$ bound $\delta_{K_r}^* \le 1 - 0.4228 / r$ for all $r \ge 4$ under explicit hypothesis `UnweightedThreshold 3 (1/4)`. -/
theorem conditional_delta_kr_bound (hDP : UnweightedThreshold 3 (1 / 4))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hr : 4 ≤ r)
    (hmin : ∀ v : V, (1 - (4228 / 10000 : ℝ) / (r : ℝ)) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G r :=
  FractionalCliqueDecomp.conditional_delta_kr_bound hDP G hr hmin

/-- 10. Conditional regular $K_4$ bound $\le 0.8599$ under explicit hypothesis `UnweightedThreshold 3 (1/4)`. -/
theorem conditional_regular_k4_bound_unweighted (hDP : UnweightedThreshold 3 (1 / 4))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hreg : ∀ v : V, G.degree v = k)
    (hmin : (8599 / 10000 : ℝ) * (Fintype.card V : ℝ) ≤ (k : ℝ)) :
    HasFractionalCliqueDecomp G 4 :=
  FractionalCliqueDecomp.conditional_regular_k4_bound_unweighted hDP G k hreg hmin

/-- 11. Conditional $\delta^2 \ge 0.8599\,n\,\overline{\deg}$ bound for $K_4$ under explicit hypothesis `UnweightedThreshold 3 (1/4)`. -/
theorem conditional_deg_sq_k4_bound_unweighted (hDP : UnweightedThreshold 3 (1 / 4))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℝ) (hδ_pos : 0 < δ)
    (hmin : ∀ v : V, δ ≤ (G.degree v : ℝ))
    (hsq : (8599 / 10000 : ℝ) * (∑ u : V, (G.degree u : ℝ)) ≤ δ ^ 2) :
    HasFractionalCliqueDecomp G 4 :=
  FractionalCliqueDecomp.conditional_deg_sq_k4_bound_unweighted hDP G δ hδ_pos hmin hsq

/-- 12. Baseline packaged conditional Delcourt–Postle bounds (`0.871726`, `1 - 0.4228 / r`, and regular `0.8599`). -/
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
      HasFractionalCliqueDecomp G 4) :=
  FractionalCliqueDecomp.conditional_delcourt_postle_bounds hDP

/-- 13. Theorem C regular lower-bound construction for all $r \ge 4$ and rational $0 < d < 1/r$ with $F_r(d) > 0$. -/
theorem theorem_c_lower_bound {r : ℕ} (hr : 4 ≤ r) (d : ℚ)
    (hd0 : (0 : ℚ) < d) (hd1 : d < 1 / (r : ℚ)) (hF : 0 < F_poly r (d : ℝ)) :
    ∃ (N : ℕ) (_ : 0 < N) (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
      (∀ v : Fin N, (G.degree v : ℝ) = (1 - (d : ℝ)) * (N : ℝ)) ∧
      ¬ HasFractionalCliqueDecomp G r :=
  FractionalCliqueDecomp.theorem_c_lower_bound hr d hd0 hd1 hF

/-- 14. Concrete $20,000$-vertex $16,808$-regular graph ($\delta / n = 0.8404 > 21/25$) admitting no fractional $K_5$-decomposition. -/
theorem k5_explicit_witness_08404 :
    ∃ (G : SimpleGraph (Fin 20000)) (_ : DecidableRel G.Adj),
      (∀ v : Fin 20000, G.degree v = 16808) ∧
      ¬ HasFractionalCliqueDecomp G 5 :=
  FractionalCliqueDecomp.k5_explicit_witness_08404

/-- 15. Sharper $K_5$ lower bound $(14 - 4\sqrt{6})/5 \approx 0.840408 > 21/25 = 0.84$ beating the prior DHLP bound. -/
theorem k5_lower_bound_beats_dhlp :
    ((21 : ℝ) / 25 < (14 - 4 * Real.sqrt 6) / 5) ∧
    (∀ ε > 0, ∃ (N : ℕ) (_ : 0 < N) (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
      (∀ v : Fin N, ((14 - 4 * Real.sqrt 6) / 5 - ε) * (N : ℝ) ≤ (G.degree v : ℝ)) ∧
      ¬ HasFractionalCliqueDecomp G 5) :=
  FractionalCliqueDecomp.k5_lower_bound_beats_dhlp

/-- 16. Exact three-part $K_4$ threshold $6 - 3\sqrt{3}$ on complete joins of three nonempty regular triangle-free graphs. -/
theorem three_part_exact_threshold :
    (∀ {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
        [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
        (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (H₃ : SimpleGraph V₃)
        [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] [DecidableRel H₃.Adj]
        (_ : 0 < Fintype.card V₁) (_ : 0 < Fintype.card V₂) (_ : 0 < Fintype.card V₃)
        (k₁ k₂ k₃ : ℕ),
        (∀ v, H₁.degree v = k₁) → (∀ v, H₂.degree v = k₂) → (∀ v, H₃.degree v = k₃) →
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
  FractionalCliqueDecomp.three_part_exact_threshold

/-- 17. Upgraded self-contained $K_4$ threshold $\delta_{K_4}^* \le 0.873960$ (coupled linear-system engine). -/
theorem upgraded_self_contained_k4_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, (873960 / 1000000 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G 4 :=
  FractionalCliqueDecomp.upgraded_self_contained_k4_bound G hmin

/-- 18. Upgraded self-contained $K_5$ threshold $\delta_{K_5}^* \le 0.907331$ (coupled linear-system engine). -/
theorem upgraded_self_contained_k5_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, (907331 / 1000000 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G 5 :=
  FractionalCliqueDecomp.upgraded_self_contained_k5_bound G hmin

/-- 19. Upgraded self-contained uniform $K_r$ threshold $\delta_{K_r}^* \le 1 - 0.428 / r$ for all $r \ge 4$. -/
theorem upgraded_self_contained_delta_kr_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 4 ≤ r)
    (hmin : ∀ v : V, (1 - (428 / 1000 : ℝ) / (r : ℝ)) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G r :=
  FractionalCliqueDecomp.upgraded_self_contained_delta_kr_bound G hr hmin

/-- 20. Upgraded conditional $K_4$ threshold $\delta_{K_4}^* \le 0.863500$ under explicit hypothesis `UnweightedThreshold 3 (1/4)`. -/
theorem upgraded_conditional_k4_bound (hDP : UnweightedThreshold 3 (1 / 4))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, (863500 / 1000000 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G 4 :=
  FractionalCliqueDecomp.upgraded_conditional_k4_bound hDP G hmin

/-- 21. Upgraded conditional $K_5$ threshold $\delta_{K_5}^* \le 0.901917$ under explicit hypothesis `UnweightedThreshold 3 (1/4)`. -/
theorem upgraded_conditional_k5_bound (hDP : UnweightedThreshold 3 (1 / 4))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, (901917 / 1000000 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G 5 :=
  FractionalCliqueDecomp.upgraded_conditional_k5_bound hDP G hmin

/-- 22. Upgraded conditional uniform $K_r$ threshold $\delta_{K_r}^* \le 1 - 0.436 / r$ for all $r \ge 4$ under explicit hypothesis `UnweightedThreshold 3 (1/4)`. -/
theorem upgraded_conditional_delta_kr_bound (hDP : UnweightedThreshold 3 (1 / 4))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hr : 4 ≤ r)
    (hmin : ∀ v : V, (1 - (436 / 1000 : ℝ) / (r : ℝ)) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G r :=
  FractionalCliqueDecomp.upgraded_conditional_delta_kr_bound hDP G hr hmin

/-- 23. Upgraded packaged conditional Delcourt–Postle flagship bounds (`0.863500`, `0.901917`, `1 - 0.436 / r`, and regular `0.8599`). -/
theorem upgraded_conditional_delcourt_postle_bounds (hDP : UnweightedThreshold 3 (1 / 4)) :
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v : V, (863500 / 1000000 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) →
      HasFractionalCliqueDecomp G 4) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v : V, (901917 / 1000000 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) →
      HasFractionalCliqueDecomp G 5) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {r : ℕ} (_ : 4 ≤ r),
      (∀ v : V, (1 - (436 / 1000 : ℝ) / (r : ℝ)) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) →
      HasFractionalCliqueDecomp G r) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (k : ℕ), (∀ v : V, G.degree v = k) →
      (8599 / 10000 : ℝ) * (Fintype.card V : ℝ) ≤ (k : ℝ) →
      HasFractionalCliqueDecomp G 4) :=
  FractionalCliqueDecomp.upgraded_conditional_delcourt_postle_bounds hDP

/-- 24. Fractional triangle packing lemma (Delcourt–Postle Remark 3.18 derived directly from `UnweightedThreshold 3 (1/4)`). -/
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
        3 * ∑ Q : Finset V, w Q :=
  FractionalCliqueDecomp.fractional_triangle_packing_of_dp hDP H hm hc_le hmin hε

/-- 25. Complete-join cut exclusion at $\theta = 6 - 3\sqrt{3}$ under explicit hypothesis `UnweightedThreshold 3 (1/4)`. -/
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
    0 ≤ ∑ u : V₁ ⊕ V₂, ∑ v : V₁ ⊕ V₂, if (twoGraphJoin H₁ H₂).Adj u v then p u v else 0 :=
  FractionalCliqueDecomp.complete_join_no_constant_neg_cross_separator hDP H₁ H₂ h1 h2 hmin p hp_symm γ hγ hp_cross hp_k4

/-- 26. Arbitrary regular multi-part join $K_4$ sufficiency at exact threshold $\theta = 6 - 3\sqrt{3}$ (self-contained). -/
theorem arbitrary_regular_join_k4_threshold {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (H i).Adj]
    (hι : Nonempty ι) (hVpos : ∀ i, 0 < Fintype.card (V i))
    (d : ι → Nat) (hreg : ∀ i (v : V i), (H i).degree v = d i)
    (hd_half : ∀ i, 2 * d i ≤ Fintype.card (V i))
    (hmin : ∀ v : Σ i, V i,
      (6 - 3 * Real.sqrt 3) * (Fintype.card (Σ i, V i) : ℝ) ≤
        ((multiPartJoin H).degree v : ℝ)) :
    HasFractionalCliqueDecomp (multiPartJoin H) 4 :=
  FractionalCliqueDecomp.arbitrary_regular_join_k4_threshold H hι hVpos d hreg hd_half hmin

/-- 27. Arbitrary regular triangle-free multi-part join $K_4$ sufficiency at $\theta = 6 - 3\sqrt{3}$ (self-contained). -/
theorem arbitrary_regular_triangleFree_join_k4_threshold {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (H i).Adj]
    (hι : Nonempty ι) (hVpos : ∀ i, 0 < Fintype.card (V i))
    (d : ι → Nat) (hreg : ∀ i (v : V i), (H i).degree v = d i)
    (htf : ∀ i, (H i).CliqueFree 3)
    (hmin : ∀ v : Σ i, V i,
      (6 - 3 * Real.sqrt 3) * (Fintype.card (Σ i, V i) : ℝ) ≤
        ((multiPartJoin H).degree v : ℝ)) :
    HasFractionalCliqueDecomp (multiPartJoin H) 4 :=
  FractionalCliqueDecomp.arbitrary_regular_triangleFree_join_k4_threshold H hι hVpos d hreg htf hmin

/-- 28. Exact irregular three-part triangle-free join $K_4$ threshold $\theta = 6 - 3\sqrt{3}$ (self-contained). -/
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
  FractionalCliqueDecomp.three_part_irregular_exact_threshold

/-- 29. Five-vertex integer Flag-SDP red-edge inequality at $\delta(G) \ge 0.8038 |V(G)|$ (self-contained). -/
theorem flag_red_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (hmin : ∀ v : V, (8038 / 10000 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ))
    (F : V → V → Prop) [DecidableRel F]
    (hF_symm : ∀ u v, F u v ↔ F v u)
    (hF_sub : ∀ u v, F u v → G.Adj u v)
    (k : Nat) (hk1 : 1 ≤ k) (hk5 : k ≤ 5)
    (hFk : ∀ Q : Finset V, G.IsNClique 4 Q →
      (∑ u ∈ Q, ∑ v ∈ Q, if u ≠ v ∧ F u v then (1 : Nat) else 0) ≤ 2 * k) :
    flagEps k ≤
      (k : ℝ) * ((∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) ^ 2) -
      6 * ((∑ u : V, ∑ v : V, if F u v then (1 : ℝ) else 0) / (Fintype.card V : ℝ) ^ 2) :=
  FractionalCliqueDecomp.flag_red_edge_bound G hn hmin F hF_symm hF_sub k hk1 hk5 hFk

/-- 30. Bounded-ratio ($(A/a)(B/b) \le 1.02$) Farkas obstruction at $\delta(G) \ge 0.8038 |V(G)|$ (self-contained). -/
theorem bounded_ratio_farkas_obstruction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (hmin : ∀ v : V, (8038 / 10000 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ))
    (p : V → V → ℝ) (hp_symm : ∀ u v, p u v = p v u)
    (hp_k4 : ∀ Q : Finset V, G.IsNClique 4 Q → 0 ≤ ∑ u ∈ Q, ∑ v ∈ Q, if u ≠ v then p u v else 0)
    {a A b B : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hratio : (A / a) * (B / b) ≤ 51 / 50)
    (hbounds : ∀ u v : V, G.Adj u v → (-A ≤ p u v ∧ p u v ≤ -a) ∨ (b ≤ p u v ∧ p u v ≤ B)) :
    0 ≤ ∑ u : V, ∑ v : V, if G.Adj u v then p u v else 0 :=
  FractionalCliqueDecomp.bounded_ratio_farkas_obstruction G hn hmin p hp_symm hp_k4 ha hb hratio hbounds

/-- 31. Two-price Farkas obstruction at $\delta(G) \ge 0.8038 |V(G)|$ (self-contained). -/
theorem two_price_farkas_obstruction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (hmin : ∀ v : V, (8038 / 10000 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ))
    (p : V → V → ℝ) (hp_symm : ∀ u v, p u v = p v u)
    (hp_k4 : ∀ Q : Finset V, G.IsNClique 4 Q → 0 ≤ ∑ u ∈ Q, ∑ v ∈ Q, if u ≠ v then p u v else 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (htwo : ∀ u v : V, G.Adj u v → p u v = -a ∨ p u v = b) :
    0 ≤ ∑ u : V, ∑ v : V, if G.Adj u v then p u v else 0 :=
  FractionalCliqueDecomp.two_price_farkas_obstruction G hn hmin p hp_symm hp_k4 ha hb htwo

end PalomarFractionalCliqueDecomp

end
