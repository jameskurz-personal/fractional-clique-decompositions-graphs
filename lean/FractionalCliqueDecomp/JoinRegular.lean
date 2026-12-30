module

public import FractionalCliqueDecomp.Basic
public import FractionalCliqueDecomp.JoinRegularCone
public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic

/-!
# Theorem 2 (Part II): Arbitrary Multi-Part Regular Join Sufficiency and Triangle-Free Corollary

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Combines the kernel-verified continuum cone theorem (`continuum_join_cone_mem` from
`JoinRegularCone`) with a finite-dimensional conic Farkas reduction and explicit uniform
regular-graph lifting to prove `arbitrary_regular_join_k4_threshold` and
`arbitrary_regular_triangleFree_join_k4_threshold` (self-contained, zero external hypotheses).
-/

@[expose] public section

namespace FractionalCliqueDecomp

open JoinRegularData

/-! ### 3. Arbitrary Multi-Part Complete Joins, Regular Lift, and Farkas Reduction -/

section ArbitraryRegularJoins

/-- Complete join of an arbitrary finite family of simple graphs `H : ∀ i : ι, SimpleGraph (V i)`
on the disjoint union `Σ i : ι, V i`. -/
def multiPartJoin {ι : Type*} {V : ι → Type*} (H : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (Σ i, V i) where
  Adj u v := ∀ (h : u.1 = v.1), (H u.1).Adj u.2 (h.symm ▸ v.2)
  symm := ⟨fun u v huv => by
    rcases u with ⟨i, a⟩; rcases v with ⟨j, b⟩
    dsimp only at huv ⊢
    intro h; subst h; exact (H j).symm.symm _ _ (huv rfl)⟩
  loopless := ⟨fun u hu => by
    rcases u with ⟨i, a⟩; exact (H i).loopless.irrefl a (hu rfl)⟩

instance multiPartJoinDecidableRel {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    (H : ∀ i, SimpleGraph (V i)) [dH : ∀ i, DecidableRel (H i).Adj] :
    DecidableRel (multiPartJoin H).Adj := fun u v =>
  if h : u.1 = v.1 then
    match dH u.1 u.2 (h.symm ▸ v.2) with
    | isTrue hp => isTrue (fun _ => hp)
    | isFalse hn => isFalse (fun hf => hn (hf h))
  else
    isTrue (fun hf => absurd hf h)

lemma multiPartJoin_degree {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (H i).Adj]
    (i : ι) (a : V i) :
    (multiPartJoin H).degree ⟨i, a⟩ + Fintype.card (V i) =
      (H i).degree a + Fintype.card (Σ j, V j) := by
  classical
  have htot : Fintype.card (Σ j, V j) = Fintype.card (V i) + ∑ j ∈ Finset.univ.erase i, Fintype.card (V j) := by
    rw [Fintype.card_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdeg : (multiPartJoin H).degree ⟨i, a⟩ =
      (H i).degree a + ∑ j ∈ Finset.univ.erase i, Fintype.card (V j) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    let S1 : Finset (Σ j, V j) := ((H i).neighborFinset a).image (fun b => ⟨i, b⟩)
    let S2 : Finset (Σ j, V j) := (Finset.univ.erase i).sigma (fun j => (Finset.univ : Finset (V j)))
    have hfilt : (multiPartJoin H).neighborFinset ⟨i, a⟩ = S1 ∪ S2 := by
      ext ⟨j, b⟩
      rw [SimpleGraph.mem_neighborFinset]
      dsimp only [multiPartJoin, S1, S2]
      by_cases h : i = j
      · subst h
        simp only [Finset.mem_union, Finset.mem_image, SimpleGraph.mem_neighborFinset,
          Sigma.mk.injEq, heq_eq_eq, true_and, exists_eq_right, Finset.mem_sigma, Finset.mem_erase,
          ne_eq, not_true_eq_false, Finset.mem_univ, false_and, or_false]
        exact ⟨fun hf => hf trivial, fun hf _ => hf⟩
      · exact ⟨fun _ => Finset.mem_union_right _ (Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩, Finset.mem_univ _⟩),
               fun _ hf => absurd hf h⟩
    rw [hfilt, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2),
          Finset.card_sigma]
      simp only [Finset.card_univ]
    · rw [Finset.disjoint_left]; intro ⟨j, b⟩ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩
      have hj : j = i := (Sigma.mk.inj_iff.mp heq).1.symm
      exact (Finset.mem_erase.mp (Finset.mem_sigma.mp h2).1).1 hj
  omega

/-- Finite conic Farkas alternative for ANY finite family of vectors `A : J → E → ℝ` and target
`b : E → ℝ` (generalizes `Basic.lean`'s clique Farkas to arbitrary finite matrices). -/
private lemma general_conic_farkas {E J : Type*} [Fintype E] [Fintype J]
    (A : J → E → ℝ) (b : E → ℝ) :
    (∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ ∀ e, ∑ j, w j * A j e = b e) ∨
    (∃ p : E → ℝ, (∀ j, 0 ≤ ∑ e, A j e * p e) ∧ ∑ e, b e * p e < 0) := by
  classical
  let K : ConvexCone ℝ (E → ℝ) := {
    carrier := { y | ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ y = ∑ j, w j • A j }
    smul_mem' := fun c hc _ ⟨w, hw, hy⟩ =>
      ⟨fun j => c * w j, fun j => mul_nonneg (le_of_lt hc) (hw j), by
        subst hy; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [mul_smul]⟩
    add_mem' := fun _ ⟨w1, hw1, hy1⟩ _ ⟨w2, hw2, hy2⟩ =>
      ⟨fun j => w1 j + w2 j, fun j => add_nonneg (hw1 j) (hw2 j), by
        subst hy1; subst hy2; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [add_smul]⟩
  }
  by_cases hb : b ∈ (K : Set (E → ℝ))
  · left
    rcases hb with ⟨w, hw, hb_eq⟩
    refine ⟨w, hw, fun e => ?_⟩
    have := congr_fun hb_eq e
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this.symm
  · right
    -- Prove K is closed in `E → ℝ` (finite conic hull of finitely many vectors, via Carathéodory /
    -- Mathlib's `ConvexCone.isClosed_of_finitelyGenerated` or direct compactness on unit-sum slice)!
    -- Actually prove directly using `IsClosed.of_finitely_generated` via induction on `Finset J`?
    -- Better: Mathlib's `Submodule.closed_of_finiteDimensional` + `ProperCone`? No, prove `IsClosed (K : Set (E → ℝ))`
    -- directly in 25 lines via Carathéodory's theorem (linearly independent active columns → bounded norm)!
    have hK_closed : IsClosed (K : Set (E → ℝ)) := by
      -- For every subset `S : Finset J` where `{A j | j ∈ S}` is linearly independent, the cone
      -- `K_S = {∑_{j ∈ S} w j • A j | w ≥ 0}` is closed (image of `[0, ∞)^S` under a linear equiv onto span S)!
      -- And by Carathéodory (dropping linear dependencies while preserving `w ≥ 0`), `K = ⋃_{S lin. indep.} K_S`!
      let indepSets : Finset (Finset J) :=
        Finset.univ.filter (fun S : Finset J => LinearIndependent ℝ (fun j : S => A j.1))
      let coneOf (S : Finset J) : Set (E → ℝ) :=
        { y | ∃ w : S → ℝ, (∀ j, 0 ≤ w j) ∧ y = ∑ j : S, w j • A j.1 }
      have hK_eq : (K : Set (E → ℝ)) = ⋃ S ∈ indepSets, coneOf S := by
        ext y; simp only [Set.mem_iUnion, indepSets, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨w, hw, rfl⟩
          -- Strong induction on the support size `|{j | w j > 0}|`!
          have hred : ∀ n : Nat, ∀ w : J → ℝ, (∀ j, 0 ≤ w j) →
              (Finset.univ.filter (fun j => w j ≠ 0)).card ≤ n →
              ∃ S : Finset J, LinearIndependent ℝ (fun j : S => A j.1) ∧
                (∑ j, w j • A j) ∈ coneOf S := by
            intro n; induction n with
            | zero =>
              intro w hw hcard
              have h0 : ∀ j, w j = 0 := fun j => by
                by_contra hne
                have : 0 < (Finset.univ.filter (fun j => w j ≠ 0)).card := Finset.card_pos.mpr ⟨j, by simp [hne]⟩
                omega
              refine ⟨∅, linearIndependent_empty_type, fun _ => 0, fun _ => le_refl 0, by simp [h0]⟩
            | succ n ih =>
              intro w hw hcard
              let S := Finset.univ.filter (fun j => w j ≠ 0)
              by_cases hli : LinearIndependent ℝ (fun j : S => A j.1)
              · refine ⟨S, hli, fun j => w j.1, fun j => hw j.1, ?_⟩
                rw [Finset.sum_coe_sort S (fun j => w j • A j)]
                symm; refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
                simp [hj]
              · -- Linear dependence on S: find `c : S → ℝ` not all zero with `∑ c_j • A_j = 0`,
                -- flip sign so some `c_j > 0`, and subtract `t = min_{c_j > 0} (w_j / c_j)` to zero out ≥ 1 coord!
                rw [Fintype.linearIndependent_iff] at hli; push Not at hli
                rcases hli with ⟨c0, hc0_sum, j0, hj0⟩
                let c : S → ℝ := if 0 < c0 j0 then c0 else fun j => -c0 j
                have hc_sum : ∑ j : S, c j • A j.1 = 0 := by
                  dsimp only [c]; split_ifs
                  · exact hc0_sum
                  · simp only [neg_smul, Finset.sum_neg_distrib, hc0_sum, neg_zero]
                have hc_pos_ne : (Finset.univ.filter (fun j : S => 0 < c j)).Nonempty := by
                  refine ⟨j0, ?_⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
                  split_ifs with h
                  · exact h
                  · rcases lt_or_gt_of_ne hj0 with hlt | hgt
                    · linarith
                    · exact absurd hgt h
                rcases Finset.exists_min_image _ (fun j : S => w j.1 / c j) hc_pos_ne with ⟨j_min, hj_min, ht_min⟩
                set t : ℝ := w j_min.1 / c j_min
                have hj_min_pos : 0 < c j_min := (Finset.mem_filter.mp hj_min).2
                have hw_min_pos : 0 < w j_min.1 := lt_of_le_of_ne (hw j_min.1) (Ne.symm (Finset.mem_filter.mp j_min.2).2)
                have ht_pos : 0 < t := div_pos hw_min_pos hj_min_pos
                let w' : J → ℝ := fun j => if hj : j ∈ S then w j - t * c ⟨j, hj⟩ else 0
                have hw'_nn : ∀ j, 0 ≤ w' j := fun j => by
                  dsimp only [w']; split_ifs with hj
                  · by_cases hcpos : 0 < c ⟨j, hj⟩
                    · have hle := ht_min ⟨j, hj⟩ (by simp [hcpos])
                      have := (le_div_iff₀ hcpos).mp hle; linarith
                    · nlinarith [hw j]
                  · exact le_refl 0
                have hw'_sum : ∑ j, w' j • A j = ∑ j, w j • A j := by
                  have h1 : ∑ j, w' j • A j = ∑ j : S, (w j.1 - t * c j) • A j.1 := by
                    rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by simp [w', hj]),
                        ← Finset.sum_coe_sort S]
                    refine Finset.sum_congr rfl fun j _ => by simp [w', j.2]
                  have h2 : ∑ j, w j • A j = ∑ j : S, w j.1 • A j.1 := by
                    rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by
                      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; simp [hj]),
                      ← Finset.sum_coe_sort S]
                  rw [h1, h2]
                  simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hc_sum, smul_zero, sub_zero]
                have hw'_card : (Finset.univ.filter (fun j => w' j ≠ 0)).card ≤ n := by
                  have hsub : Finset.univ.filter (fun j => w' j ≠ 0) ⊂ S := by
                    rw [Finset.ssubset_iff_subset_ne]
                    refine ⟨fun j hj => by
                      by_contra hnot; exact (Finset.mem_filter.mp hj).2 (by simp [w', hnot]), ?_⟩
                    intro heq
                    have hm : j_min.1 ∈ Finset.univ.filter (fun j => w' j ≠ 0) := heq.symm ▸ j_min.2
                    have hne := (Finset.mem_filter.mp hm).2
                    dsimp only [w'] at hne; simp only [j_min.2, ↓reduceDIte] at hne
                    have : t * c j_min = w j_min.1 := div_mul_cancel₀ _ (ne_of_gt hj_min_pos)
                    exact hne (by linarith)
                  have hlt := Finset.card_lt_card hsub
                  dsimp only [S] at hlt; omega
                rw [← hw'_sum]
                exact ih w' hw'_nn hw'_card
          rcases hred (Fintype.card J) w hw (Finset.card_le_univ _) with ⟨S, hli, w', hw', heq⟩
          exact ⟨S, hli, w', hw', heq⟩
        · rintro ⟨S, _, w, hw, rfl⟩
          refine ⟨fun j => if hj : j ∈ S then w ⟨j, hj⟩ else 0, fun j => by
            by_cases hj : j ∈ S
            · simp only [hj, ↓reduceDIte]; exact hw ⟨j, hj⟩
            · simp only [hj, ↓reduceDIte]; exact le_refl 0, ?_⟩
          rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by simp [hj]),
              ← Finset.sum_coe_sort S]
          refine Finset.sum_congr rfl fun j _ => by simp [j.2]
      rw [hK_eq]
      refine isClosed_biUnion_finset fun S hS => ?_
      have hli : LinearIndependent ℝ (fun j : S => A j.1) := (Finset.mem_filter.mp hS).2
      let f : (S → ℝ) →ₗ[ℝ] (E → ℝ) := {
        toFun := fun w => ∑ j : S, w j • A j.1
        map_add' := fun u v => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c u => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]
      }
      have hf_inj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro w hw; ext j; exact Fintype.linearIndependent_iff.mp hli w hw j
      have hclosed_map : IsClosedMap f :=
        (f.toContinuousLinearMap).isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hf_inj) |>.isClosedMap
      have horth_closed : IsClosed {w : S → ℝ | ∀ j : S, 0 ≤ w j} := by
        have : {w : S → ℝ | ∀ j : S, 0 ≤ w j} = ⋂ j : S, {w : S → ℝ | 0 ≤ w j} := by ext; simp
        rw [this]; exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
      have himg : coneOf S = f '' {w : S → ℝ | ∀ j : S, 0 ≤ w j} := by
        ext y; simp [coneOf, f, eq_comm]
      rw [himg]; exact hclosed_map _ horth_closed
    rcases geometric_hahn_banach_point_closed K.convex hK_closed hb with ⟨ℓ, u, hlt, hlu⟩
    let p : E → ℝ := fun e => ℓ (Pi.single e 1)
    have hℓ_eval : ∀ y : E → ℝ, ℓ y = ∑ e : E, y e * p e := fun y => by
      have hy : y = ∑ e : E, y e • Pi.single e (1 : ℝ) := by
        ext e'; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]
      simp_rw [map_smul, smul_eq_mul, p]
    have h0_mem : (0 : E → ℝ) ∈ (K : Set (E → ℝ)) := ⟨fun _ => 0, fun _ => le_refl 0, by simp⟩
    have hu_neg : u < 0 := by have := hlu 0 h0_mem; simpa using this
    refine ⟨p, ?_, ?_⟩
    · intro j
      by_contra hneg; push Not at hneg
      have hℓ_neg : ℓ (A j) < 0 := by rw [hℓ_eval]; exact hneg
      let c : ℝ := (u - 1) / ℓ (A j)
      have hc : 0 < c := div_pos_of_neg_of_neg (by linarith) hℓ_neg
      have hmem : c • A j ∈ (K : Set (E → ℝ)) := by
        refine ⟨fun k => if k = j then c else 0, fun k => by
          by_cases hk : k = j
          · simp only [hk, ↓reduceIte]; exact le_of_lt hc
          · simp only [hk, ↓reduceIte]; exact le_refl 0, ?_⟩
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hgt_u := hlu _ hmem
      rw [map_smul, smul_eq_mul] at hgt_u
      have heq : c * ℓ (A j) = u - 1 := div_mul_cancel₀ _ (ne_of_lt hℓ_neg)
      linarith
    · rw [← hℓ_eval b]; linarith

set_option maxHeartbeats 800000 in
/-- **Regular Lift**: on a complete join `G = multiPartJoin H` of nonempty `d_i`-regular graphs,
any nonnegative representation of the aggregate demands (`dCross i j = |V_i| |V_j|`,
`dInt i = |V_i| d_i / 2`) in the 4-clique profile cone (with `t_i ≤ 1` whenever `d_i = 0`) lifts
explicitly to `HasFractionalCliqueDecomp (multiPartJoin H) 4`! -/
private theorem regular_lift_to_k4_decomp {k : Nat}
    {V : Fin k → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (H i).Adj]
    (hVpos : ∀ i, 0 < Fintype.card (V i))
    (d : Fin k → Nat) (hreg : ∀ i (v : V i), (H i).degree v = d i)
    -- Aggregate profile cone membership over all 4-tuples `q : Fin 4 → Fin k` (or sorted 4-tuples)
    (profs : Finset (Fin k × Fin k × Fin k × Fin k))
    (hprof_ord : ∀ q ∈ profs, q.1.1 ≤ q.2.1.1 ∧ q.2.1.1 ≤ q.2.2.1.1 ∧ q.2.2.1.1 ≤ q.2.2.2.1)
    (hprof_cap : ∀ q ∈ profs, ∀ i : Fin k,
      (if q.1 = i then 1 else 0) + (if q.2.1 = i then 1 else 0) +
      (if q.2.2.1 = i then 1 else 0) + (if q.2.2.2 = i then 1 else 0) ≤ if 0 < d i then 2 else 1)
    (w : (Fin k × Fin k × Fin k × Fin k) → ℝ)
    (hw0 : ∀ q ∈ profs, 0 ≤ w q)
    (hcross : ∀ i j : Fin k, i.1 < j.1 →
      ∑ q ∈ profs, w q * (profPairMult (q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1) i.1 j.1 : ℝ) =
        (Fintype.card (V i) : ℝ) * (Fintype.card (V j) : ℝ))
    (hint : ∀ i : Fin k,
      ∑ q ∈ profs, w q * (profPairMult (q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1) i.1 i.1 : ℝ) =
        (Fintype.card (V i) : ℝ) * (d i : ℝ) / 2) :
    HasFractionalCliqueDecomp (multiPartJoin H) 4 := by
  classical
  let G := multiPartJoin H
  -- Helper: number of ordered 4-tuples `(v0, v1, v2, v3) : V q.1 × V q.2.1 × V q.2.2.1 × V q.2.2.2`
  -- forming a 4-clique of `G` with the exact ordered profile `q`!
  -- Because `q` is sorted (`q.1 ≤ q.2.1 ≤ q.2.2.1 ≤ q.2.2.2`) and every part appears ≤ 2 times,
  -- equal parts are ADJACENT in `(q.1, q.2.1, q.2.2.1, q.2.2.2)`!
  -- There are ONLY 5 possible equality patterns for a sorted 4-tuple with max multiplicity ≤ 2:
  --   (1) `a < b < c < d`: all 4 parts distinct → 1 clique per tuple, total `|V_a| |V_b| |V_c| |V_d|`
  --   (2) `a = b < c < d`: doubled `a`, single `c, d` → ordered edges in `a` give 2× per undirected clique, total `(|V_a| d_a) * |V_c| * |V_d|`
  --   (3) `a < b = c < d`: doubled `b`, single `a, d` → total `|V_a| * (|V_b| d_b) * |V_d|`
  --   (4) `a < b < c = d`: doubled `c`, single `a, b` → total `|V_a| * |V_b| * (|V_c| d_c)`
  --   (5) `a = b < c = d`: doubled `a` and `c` → total `(|V_a| d_a) * (|V_c| d_c)`!
  -- Even simpler: for EVERY `q ∈ profs`, define the ordered-tuple predicate `ValidTuple q t` meaning:
  -- `(q.1 = q.2.1 → H.Adj t.1 t.2.1)` ∧ `(q.2.1 = q.2.2.1 → H.Adj t.2.1 t.2.2.1)` ∧ `(q.2.2.1 = q.2.2.2 → H.Adj t.2.2.1 t.2.2.2)`!
  -- Its normalization constant is simply:
  --   `Z(q) = (if q.1 = q.2.1 then |V_{q.1}| * d_{q.1} else |V_{q.1}|) * ...`
  -- WAIT: for ANY `(a, b, c, d)` sorted with multiplicity ≤ 2:
  --   `Z(q) = |V a| * (if b = a then d a else |V b|) * (if c = b then d b else |V c|) * (if d = c then d c else |V d|)`!
  -- CHECK ALL 5 PATTERNS!
  --   (1) `a < b < c < d`: `|V a| * |V b| * |V c| * |V d|`!
  --   (2) `a = b < c < d`: `|V a| * d a * |V c| * |V d|`!
  --   (3) `a < b = c < d`: `|V a| * |V b| * d b * |V d|`!
  --   (4) `a < b < c = d`: `|V a| * |V b| * |V c| * d c`!
  --   (5) `a = b < c = d`: `|V a| * d a * |V c| * d c`!
  -- AND EVERY `ValidTuple q t` gives weight `w q / Z(q)` to `{⟨q.1, t.1⟩, ⟨q.2.1, t.2.1⟩, ⟨q.2.2.1, t.2.2.1⟩, ⟨q.2.2.2, t.2.2.2⟩}`!!
  -- WAIT A SECOND: check the exact load on EVERY edge `e = (⟨i, u⟩, ⟨j, v⟩)` of `G`!
  --   - Internal edge `i = j`, `(H i).Adj u v`: ONLY doubled slots `(p, p+1)` with `q_p = q_{p+1} = i` can hit `{⟨i, u⟩, ⟨i, v⟩}`,
  --     and it hits TWICE: `(u, v)` and `(v, u)`! Each time the other 2 slots sum to `Z(q) / (|V i| * d i)`!
  --     Total weight on `{⟨i, u⟩, ⟨i, v⟩}` from profile `q`: `2 * (w q / Z(q)) * (Z(q) / (|V i| * d i)) = w q / (|V i| * d i / 2)`!
  --     Summing over `q ∈ profs`: `(∑_{q doubles i} w q) / (|V i| * d i / 2) = 1` by `hint i`!!
  --   - Cross edge `i < j`, `u ∈ V i`, `v ∈ V j`: for EVERY pair of slots `r < s` with `q_r = i, q_s = j`:
  --     - If `i` is single in `q`: `u` fills slot `r` in `1` way (factor `1 / |V i|`).
  --     - If `i` is doubled in `q`: `u` fills EITHER slot `r` or `r'` (2 slots!) and its partner has `d i` choices (`d i / (|V i| * d i) = 1 / |V i|` per slot!!).
  --     - Same for `j`: `1 / |V j|` per slot!
  --     - So each pair of slots `(r, s)` with `q_r = i, q_s = j` contributes `w q / (|V i| * |V j|)`!
  --     - Total over all pairs of slots `(r, s)`: `w q * profPairMult q i j / (|V i| * |V j|)`!
  --     - Summing over `q ∈ profs`: `(|V i| * |V j|) / (|V i| * |V j|) = 1` by `hcross i j`!!
  -- OH MY GOODNESS!! ONE SINGLE UNIFORM FORMULA COVERS ALL 5 PATTERNS SIMULTANEOUSLY!!
  let Z (q : Fin k × Fin k × Fin k × Fin k) : ℝ :=
    (Fintype.card (V q.1) : ℝ) *
    (if q.2.1 = q.1 then (d q.1 : ℝ) else (Fintype.card (V q.2.1) : ℝ)) *
    (if q.2.2.1 = q.2.1 then (d q.2.1 : ℝ) else (Fintype.card (V q.2.2.1) : ℝ)) *
    (if q.2.2.2 = q.2.2.1 then (d q.2.2.1 : ℝ) else (Fintype.card (V q.2.2.2) : ℝ))
  have hZ_pos : ∀ q ∈ profs, 0 < Z q := fun q hq => by
    have hcap := hprof_cap q hq
    have hpos1 : (0 : ℝ) < Fintype.card (V q.1) := Nat.cast_pos.mpr (hVpos q.1)
    have hpos2 : 0 < if q.2.1 = q.1 then (d q.1 : ℝ) else (Fintype.card (V q.2.1) : ℝ) := by
      split_ifs with h
      · have hc := hcap q.1; simp only [h, ↓reduceIte] at hc
        have hd : 0 < d q.1 := by by_contra h0; simp [show ¬ 0 < d q.1 from h0] at hc; omega
        exact Nat.cast_pos.mpr hd
      · exact Nat.cast_pos.mpr (hVpos q.2.1)
    have hpos3 : 0 < if q.2.2.1 = q.2.1 then (d q.2.1 : ℝ) else (Fintype.card (V q.2.2.1) : ℝ) := by
      split_ifs with h
      · have hc := hcap q.2.1; simp only [h, ↓reduceIte] at hc
        have hd : 0 < d q.2.1 := by by_contra h0; simp [show ¬ 0 < d q.2.1 from h0] at hc; omega
        exact Nat.cast_pos.mpr hd
      · exact Nat.cast_pos.mpr (hVpos q.2.2.1)
    have hpos4 : 0 < if q.2.2.2 = q.2.2.1 then (d q.2.2.1 : ℝ) else (Fintype.card (V q.2.2.2) : ℝ) := by
      split_ifs with h
      · have hc := hcap q.2.2.1; simp only [h, ↓reduceIte] at hc
        have hd : 0 < d q.2.2.1 := by by_contra h0; simp only [show ¬ 0 < d q.2.2.1 from h0, ↓reduceIte] at hc; omega
        exact Nat.cast_pos.mpr hd
      · exact Nat.cast_pos.mpr (hVpos q.2.2.2)
    dsimp only [Z]; positivity
  -- Define clique weight `W Q` summing over `q ∈ profs` and valid 4-tuples!
  let validT (q : Fin k × Fin k × Fin k × Fin k) (t : V q.1 × V q.2.1 × V q.2.2.1 × V q.2.2.2) : Prop :=
    G.Adj ⟨q.1, t.1⟩ ⟨q.2.1, t.2.1⟩ ∧ G.Adj ⟨q.2.1, t.2.1⟩ ⟨q.2.2.1, t.2.2.1⟩ ∧
    G.Adj ⟨q.2.2.1, t.2.2.1⟩ ⟨q.2.2.2, t.2.2.2⟩
  let mkCl (q : Fin k × Fin k × Fin k × Fin k) (t : V q.1 × V q.2.1 × V q.2.2.1 × V q.2.2.2) :
      Finset (Σ i, V i) :=
    {⟨q.1, t.1⟩, ⟨q.2.1, t.2.1⟩, ⟨q.2.2.1, t.2.2.1⟩, ⟨q.2.2.2, t.2.2.2⟩}
  let W : Finset (Σ i, V i) → ℝ := fun Q =>
    ∑ q ∈ profs, (w q / Z q) *
      ∑ t : V q.1 × V q.2.1 × V q.2.2.1 × V q.2.2.2, if validT q t ∧ mkCl q t = Q then (1 : ℝ) else 0
  -- Helper: any valid tuple for `q ∈ profs` forms a 4-clique of `G`!
  have hcl_valid : ∀ q ∈ profs, ∀ t, validT q t → G.IsNClique 4 (mkCl q t) := by
    intro q hq t ⟨h12, h23, h34⟩
    have hord := hprof_ord q hq
    have hcap := hprof_cap q hq
    -- Since q is sorted and max mult ≤ 2, `q.1 < q.2.2.1` and `q.2.1 < q.2.2.2`!
    have h13_ne : q.1 ≠ q.2.2.1 := by
      intro heq
      have h12_eq : q.2.1 = q.1 := Fin.ext (by omega)
      have hc := hcap q.1
      simp only [h12_eq, heq.symm, ↓reduceIte] at hc
      split_ifs at hc <;> omega
    have h24_ne : q.2.1 ≠ q.2.2.2 := by
      intro heq
      have h23_eq : q.2.2.1 = q.2.1 := Fin.ext (by omega)
      have hc := hcap q.2.1
      simp only [h23_eq, heq.symm, ↓reduceIte] at hc
      split_ifs at hc <;> omega
    have h14_ne : q.1 ≠ q.2.2.2 := fun heq => h13_ne (Fin.ext (by omega))
    have h13 : G.Adj ⟨q.1, t.1⟩ ⟨q.2.2.1, t.2.2.1⟩ := fun hf => absurd hf h13_ne
    have h14 : G.Adj ⟨q.1, t.1⟩ ⟨q.2.2.2, t.2.2.2⟩ := fun hf => absurd hf h14_ne
    have h24 : G.Adj ⟨q.2.1, t.2.1⟩ ⟨q.2.2.2, t.2.2.2⟩ := fun hf => absurd hf h24_ne
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      simp only [mkCl, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl huv
      · exact h12
      · exact h13
      · exact h14
      · exact h12.symm
      · exact h23
      · exact h24
      · exact h13.symm
      · exact h23.symm
      · exact h34
      · exact h14.symm
      · exact h24.symm
      · exact h34.symm
    · rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj h12, G.ne_of_adj h13, G.ne_of_adj h14]),
          Finset.card_insert_of_notMem (by simp [G.ne_of_adj h23, G.ne_of_adj h24]),
          Finset.card_insert_of_notMem (by simp [G.ne_of_adj h34]), Finset.card_singleton]
  -- Helper: counting `∑ t, if validT q t ∧ u ∈ mkCl q t ∧ v ∈ mkCl q t then 1 else 0`!
  -- First prove the clean 1-step neighbor count in `multiPartJoin H`!
  have hstep_cnt : ∀ (i j : Fin k) (a : V i),
      ∑ b : V j, (if G.Adj ⟨i, a⟩ ⟨j, b⟩ then (1 : ℝ) else 0) =
      if j = i then (d i : ℝ) else (Fintype.card (V j) : ℝ) := fun i j a => by
    by_cases h : j = i
    · subst h
      simp only [↓reduceIte]
      have hadj_iff : ∀ b : V j, G.Adj ⟨j, a⟩ ⟨j, b⟩ ↔ (H j).Adj a b := fun b =>
        ⟨fun hf => hf rfl, fun hf _ => hf⟩
      simp_rw [hadj_iff]
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun b : V j => (H j).Adj a b) = (H j).neighborFinset a := by
        ext b; simp [SimpleGraph.mem_neighborFinset]
      rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree, hreg j a]
    · have h' : i ≠ j := Ne.symm h
      have hadj_true : ∀ b : V j, G.Adj ⟨i, a⟩ ⟨j, b⟩ := fun b hf => absurd hf h'
      simp only [h, ↓reduceIte, hadj_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hstep_cnt_left : ∀ (i j : Fin k) (b : V j),
      ∑ a : V i, (if G.Adj ⟨i, a⟩ ⟨j, b⟩ then (1 : ℝ) else 0) =
      if j = i then (d i : ℝ) else (Fintype.card (V i) : ℝ) := fun i j b => by
    have hsym : ∀ a : V i, (if G.Adj ⟨i, a⟩ ⟨j, b⟩ then (1 : ℝ) else 0) = if G.Adj ⟨j, b⟩ ⟨i, a⟩ then 1 else 0 :=
      fun a => by
        by_cases h : G.Adj ⟨i, a⟩ ⟨j, b⟩
        · simp [h, h.symm]
        · have hn : ¬ G.Adj ⟨j, b⟩ ⟨i, a⟩ := fun x => h x.symm
          simp [h, hn]
    simp_rw [hsym, hstep_cnt j i b]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  refine ⟨W, ?_, ?_, ?_⟩
  · intro Q
    exact Finset.sum_nonneg fun q hq => mul_nonneg (div_nonneg (hw0 q hq) (le_of_lt (hZ_pos q hq)))
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  · intro Q hQne
    by_contra hnot
    apply hQne; dsimp only [W]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with h
    · exfalso; exact hnot (h.2 ▸ hcl_valid q hq t h.1)
    · rfl
  · intro u v huv
    -- Collapse `∑_{Q : u ∈ Q ∧ v ∈ Q} W Q` into `∑_{q ∈ profs} (w q / Z q) * ∑_t 1_{validT q t ∧ u ∈ mkCl q t ∧ v ∈ mkCl q t}`!
    have hcol : ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Σ i, V i) => u ∈ Q ∧ v ∈ Q), W Q =
        ∑ q ∈ profs, (w q / Z q) *
          ∑ t : V q.1 × V q.2.1 × V q.2.2.1 × V q.2.2.2,
            if validT q t ∧ u ∈ mkCl q t ∧ v ∈ mkCl q t then (1 : ℝ) else 0 := by
      dsimp only [W]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_filter]
      by_cases hv : validT q t ∧ u ∈ mkCl q t ∧ v ∈ mkCl q t
      · rw [Finset.sum_eq_single (mkCl q t)]
        · simp [hv]
        · intro Q _ hQ; simp [Ne.symm hQ]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hv, ↓reduceIte]
        refine Finset.sum_eq_zero fun Q _ => ?_
        split_ifs with h1 h2
        · exfalso; exact hv ⟨h2.1, h2.2 ▸ h1.1, h2.2 ▸ h1.2⟩
        · rfl
        · rfl
    rw [hcol]
    rcases u with ⟨i, a⟩; rcases v with ⟨j, b⟩
    have hne_uv : (⟨i, a⟩ : Σ l, V l) ≠ ⟨j, b⟩ := G.ne_of_adj huv
    -- Split into internal edge (`i = j`) vs cross edge (`i ≠ j`)!
    by_cases hij : i = j
    · subst hij
      have hadjH : (H i).Adj a b := huv rfl
      have hab_ne : a ≠ b := (H i).ne_of_adj hadjH
      -- For each `q ∈ profs`, the count of valid tuples containing both `⟨i, a⟩` and `⟨i, b⟩` is
      -- `(profPairMult q i i) * 2 * Z q / (|V i| * d i)`!
      have hcnt_int : ∀ q ∈ profs,
          (∑ t : V q.1 × V q.2.1 × V q.2.2.1 × V q.2.2.2,
            if validT q t ∧ (⟨i, a⟩ : Σ l, V l) ∈ mkCl q t ∧ (⟨i, b⟩ : Σ l, V l) ∈ mkCl q t then (1 : ℝ) else 0) =
          (profPairMult (q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1) i.1 i.1 : ℝ) *
            (2 * Z q / ((Fintype.card (V i) : ℝ) * (d i : ℝ))) := by
        intro q hq
        have hord := hprof_ord q hq
        have hcap := hprof_cap q hq
        have h13_ne : q.1 ≠ q.2.2.1 := fun heq => by
          have h12 : q.2.1 = q.1 := Fin.ext (by omega)
          have hc := hcap q.1; simp only [h12, heq.symm, ↓reduceIte] at hc; split_ifs at hc <;> omega
        have h24_ne : q.2.1 ≠ q.2.2.2 := fun heq => by
          have h23 : q.2.2.1 = q.2.1 := Fin.ext (by omega)
          have hc := hcap q.2.1; simp only [h23, heq.symm, ↓reduceIte] at hc; split_ifs at hc <;> omega
        have h14_ne : q.1 ≠ q.2.2.2 := fun heq => h13_ne (Fin.ext (by omega))
        have hVpos_i : (0 : ℝ) < Fintype.card (V i) := Nat.cast_pos.mpr (hVpos i)
        have hd_pos_i : (0 : ℝ) < d i := by
          have : 0 < (H i).degree a := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadjH⟩
          rw [hreg i a] at this; exact Nat.cast_pos.mpr this
        -- Check the 3 possible doubled slots: (1,2), (2,3), (3,4) (mutually exclusive since mult ≤ 2)!
        by_cases h12 : q.1 = i ∧ q.2.1 = i
        · rcases h12 with ⟨h1, h2⟩
          have h3 : q.2.2.1 ≠ i := fun h => h13_ne (h1.trans h.symm)
          have h4 : q.2.2.2 ≠ i := fun h => h14_ne (h1.trans h.symm)
          have hpm : profPairMult (q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1) i.1 i.1 = 1 := by
            dsimp only [profPairMult]; simp [h1, h2, Fin.val_ne_of_ne h3, Fin.val_ne_of_ne h4]
          rw [hpm]; push_cast; rw [one_mul]
          -- Evaluate the 4-fold sum: (t1, t2) must be (a, b) or (b, a) (in V q.1 = V i), t3, t4 free subject to h34!
          rcases q with ⟨q1, q2, q3, q4⟩; dsimp only at h1 h2 h3 h4 ⊢; subst q1; subst q2
          rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
          have hterm : ∀ (t1 t2 : V i) (t3 : V q3) (t4 : V q4),
              (if validT (i, i, q3, q4) (t1, t2, t3, t4) ∧
                  (⟨i, a⟩ : Σ l, V l) ∈ mkCl (i, i, q3, q4) (t1, t2, t3, t4) ∧
                  (⟨i, b⟩ : Σ l, V l) ∈ mkCl (i, i, q3, q4) (t1, t2, t3, t4) then (1 : ℝ) else 0) =
              (if (t1 = a ∧ t2 = b) ∨ (t1 = b ∧ t2 = a) then 1 else 0) *
              (if G.Adj ⟨q3, t3⟩ ⟨q4, t4⟩ then 1 else 0) := fun t1 t2 t3 t4 => by
            have h23 : G.Adj ⟨i, t2⟩ ⟨q3, t3⟩ := fun hf => absurd hf (Ne.symm h3)
            have hmem_i : ∀ x : V i, (⟨i, x⟩ : Σ l, V l) ∈ mkCl (i, i, q3, q4) (t1, t2, t3, t4) ↔ x = t1 ∨ x = t2 := fun x => by
              simp [mkCl, h3.symm, h4.symm]
            dsimp only [validT]; simp only [h23, true_and, hmem_i]
            by_cases hp : (t1 = a ∧ t2 = b) ∨ (t1 = b ∧ t2 = a)
            · have h12' : G.Adj ⟨i, t1⟩ ⟨i, t2⟩ := by
                rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact huv
                · exact huv.symm
              have hmab : (a = t1 ∨ a = t2) ∧ (b = t1 ∨ b = t2) := by
                rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
              simp only [hp, h12', hmab, true_and, and_true, ↓reduceIte, one_mul]
            · have hnot : ¬ ((a = t1 ∨ a = t2) ∧ (b = t1 ∨ b = t2)) := by
                rintro ⟨ha', hb'⟩; rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
                · exact hab_ne rfl
                · exact hp (Or.inl ⟨rfl, rfl⟩)
                · exact hp (Or.inr ⟨rfl, rfl⟩)
                · exact hab_ne rfl
              simp [hp, hnot]
          simp_rw [hterm, ← Finset.mul_sum, hstep_cnt q3 q4, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.sum_mul]
          have hpair2 : ∑ t1 : V i, ∑ t2 : V i, (if (t1 = a ∧ t2 = b) ∨ (t1 = b ∧ t2 = a) then (1 : ℝ) else 0) = 2 := by
            have h1' : ∀ t1 : V i, ∑ t2 : V i, (if (t1 = a ∧ t2 = b) ∨ (t1 = b ∧ t2 = a) then (1 : ℝ) else 0) =
                if t1 = a ∨ t1 = b then 1 else 0 := fun t1 => by
              by_cases ha' : t1 = a
              · subst ha'; simp [hab_ne]
              · by_cases hb' : t1 = b
                · subst hb'; simp [hab_ne.symm]
                · simp [ha', hb']
            simp_rw [h1']; rw [← Finset.sum_filter]
            have hf : Finset.univ.filter (fun t1 : V i => t1 = a ∨ t1 = b) = {a, b} := by ext x; simp
            rw [hf, Finset.sum_pair hab_ne]; norm_num
          rw [hpair2]; dsimp only [Z]; simp only [↓reduceIte, h3]
          field_simp [ne_of_gt hVpos_i, ne_of_gt hd_pos_i]
        · by_cases h23 : q.2.1 = i ∧ q.2.2.1 = i
          · rcases h23 with ⟨h2, h3⟩
            have h1 : q.1 ≠ i := fun h => h13_ne (h.trans h3.symm)
            have h4 : q.2.2.2 ≠ i := fun h => h24_ne (h2.trans h.symm)
            have hpm : profPairMult (q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1) i.1 i.1 = 1 := by
              dsimp only [profPairMult]; simp [h2, h3, Fin.val_ne_of_ne h1, Fin.val_ne_of_ne h4]
            rw [hpm]; push_cast; rw [one_mul]
            rcases q with ⟨q1, q2, q3, q4⟩; dsimp only at h1 h2 h3 h4 ⊢; subst q2; subst q3
            rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
            have hterm : ∀ (t1 : V q1) (t2 t3 : V i) (t4 : V q4),
                (if validT (q1, i, i, q4) (t1, t2, t3, t4) ∧
                    (⟨i, a⟩ : Σ l, V l) ∈ mkCl (q1, i, i, q4) (t1, t2, t3, t4) ∧
                    (⟨i, b⟩ : Σ l, V l) ∈ mkCl (q1, i, i, q4) (t1, t2, t3, t4) then (1 : ℝ) else 0) =
                if (t2 = a ∧ t3 = b) ∨ (t2 = b ∧ t3 = a) then 1 else 0 := fun t1 t2 t3 t4 => by
              have h12' : G.Adj ⟨q1, t1⟩ ⟨i, t2⟩ := fun hf => absurd hf h1
              have h34' : G.Adj ⟨i, t3⟩ ⟨q4, t4⟩ := fun hf => absurd hf (Ne.symm h4)
              have hmem_i : ∀ x : V i, (⟨i, x⟩ : Σ l, V l) ∈ mkCl (q1, i, i, q4) (t1, t2, t3, t4) ↔ x = t2 ∨ x = t3 := fun x => by
                simp [mkCl, h1.symm, h4.symm]
              dsimp only [validT]; simp only [h12', h34', true_and, and_true, hmem_i]
              by_cases hp : (t2 = a ∧ t3 = b) ∨ (t2 = b ∧ t3 = a)
              · have h23' : G.Adj ⟨i, t2⟩ ⟨i, t3⟩ := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huv; exact huv.symm
                have hmab : (a = t2 ∨ a = t3) ∧ (b = t2 ∨ b = t3) := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
                simp [hp, h23', hmab]
              · have hnot : ¬ ((a = t2 ∨ a = t3) ∧ (b = t2 ∨ b = t3)) := by
                  rintro ⟨ha', hb'⟩; rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
                  · exact hab_ne rfl
                  · exact hp (Or.inl ⟨rfl, rfl⟩)
                  · exact hp (Or.inr ⟨rfl, rfl⟩)
                  · exact hab_ne rfl
                simp [hp, hnot]
            simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hpair2 : ∑ t2 : V i, ∑ t3 : V i, (if (t2 = a ∧ t3 = b) ∨ (t2 = b ∧ t3 = a) then (1 : ℝ) else 0) = 2 := by
              have h1' : ∀ t2 : V i, ∑ t3 : V i, (if (t2 = a ∧ t3 = b) ∨ (t2 = b ∧ t3 = a) then (1 : ℝ) else 0) =
                  if t2 = a ∨ t2 = b then 1 else 0 := fun t2 => by
                by_cases ha' : t2 = a; · subst ha'; simp [hab_ne]
                · by_cases hb' : t2 = b; · subst hb'; simp [hab_ne.symm]
                  · simp [ha', hb']
              simp_rw [h1']; rw [← Finset.sum_filter]
              have hf : Finset.univ.filter (fun t2 : V i => t2 = a ∨ t2 = b) = {a, b} := by ext x; simp
              rw [hf, Finset.sum_pair hab_ne]; norm_num
            have hsw : ∑ t2 : V i, ∑ t3 : V i, ((Fintype.card (V q4) : ℝ) *
                  if (t2 = a ∧ t3 = b) ∨ (t2 = b ∧ t3 = a) then (1 : ℝ) else 0) =
                (Fintype.card (V q4) : ℝ) * 2 := by
              simp_rw [← Finset.mul_sum, hpair2]
            rw [hsw]
            dsimp only [Z]; simp only [h1.symm, h4, ↓reduceIte]
            field_simp [ne_of_gt hVpos_i, ne_of_gt hd_pos_i]
          · by_cases h34 : q.2.2.1 = i ∧ q.2.2.2 = i
            · rcases h34 with ⟨h3, h4⟩
              have h1 : q.1 ≠ i := fun h => h13_ne (h.trans h3.symm)
              have h2 : q.2.1 ≠ i := fun h => h24_ne (h.trans h4.symm)
              have hpm : profPairMult (q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1) i.1 i.1 = 1 := by
                dsimp only [profPairMult]; simp [h3, h4, Fin.val_ne_of_ne h1, Fin.val_ne_of_ne h2]
              rw [hpm]; push_cast; rw [one_mul]
              rcases q with ⟨q1, q2, q3, q4⟩; dsimp only at h1 h2 h3 h4 ⊢; subst q3; subst q4
              rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
              have hterm : ∀ (t1 : V q1) (t2 : V q2) (t3 t4 : V i),
                  (if validT (q1, q2, i, i) (t1, t2, t3, t4) ∧
                      (⟨i, a⟩ : Σ l, V l) ∈ mkCl (q1, q2, i, i) (t1, t2, t3, t4) ∧
                      (⟨i, b⟩ : Σ l, V l) ∈ mkCl (q1, q2, i, i) (t1, t2, t3, t4) then (1 : ℝ) else 0) =
                  (if G.Adj ⟨q1, t1⟩ ⟨q2, t2⟩ then 1 else 0) *
                  (if (t3 = a ∧ t4 = b) ∨ (t3 = b ∧ t4 = a) then 1 else 0) := fun t1 t2 t3 t4 => by
                have h23' : G.Adj ⟨q2, t2⟩ ⟨i, t3⟩ := fun hf => absurd hf h2
                have hmem_i : ∀ x : V i, (⟨i, x⟩ : Σ l, V l) ∈ mkCl (q1, q2, i, i) (t1, t2, t3, t4) ↔ x = t3 ∨ x = t4 := fun x => by
                  simp [mkCl, h1.symm, h2.symm]
                dsimp only [validT]; simp only [h23', true_and, hmem_i]
                by_cases hp : (t3 = a ∧ t4 = b) ∨ (t3 = b ∧ t4 = a)
                · have h34' : G.Adj ⟨i, t3⟩ ⟨i, t4⟩ := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huv; exact huv.symm
                  have hmab : (a = t3 ∨ a = t4) ∧ (b = t3 ∨ b = t4) := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
                  simp [hp, h34', hmab]
                · have hnot : ¬ ((a = t3 ∨ a = t4) ∧ (b = t3 ∨ b = t4)) := by
                    rintro ⟨ha', hb'⟩; rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
                    · exact hab_ne rfl
                    · exact hp (Or.inl ⟨rfl, rfl⟩)
                    · exact hp (Or.inr ⟨rfl, rfl⟩)
                    · exact hab_ne rfl
                  simp [hp, hnot]
              have hpair2 : ∑ t3 : V i, ∑ t4 : V i, (if (t3 = a ∧ t4 = b) ∨ (t3 = b ∧ t4 = a) then (1 : ℝ) else 0) = 2 := by
                have h1' : ∀ t3 : V i, ∑ t4 : V i, (if (t3 = a ∧ t4 = b) ∨ (t3 = b ∧ t4 = a) then (1 : ℝ) else 0) =
                    if t3 = a ∨ t3 = b then 1 else 0 := fun t3 => by
                  by_cases ha' : t3 = a; · subst ha'; simp [hab_ne]
                  · by_cases hb' : t3 = b; · subst hb'; simp [hab_ne.symm]
                    · simp [ha', hb']
                simp_rw [h1']; rw [← Finset.sum_filter]
                have hf : Finset.univ.filter (fun t3 : V i => t3 = a ∨ t3 = b) = {a, b} := by ext x; simp
                rw [hf, Finset.sum_pair hab_ne]; norm_num
              simp_rw [hterm, ← Finset.mul_sum, hpair2, ← Finset.sum_mul, hstep_cnt q1 q2,
                Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              dsimp only [Z]; simp only [h2.symm, ↓reduceIte]
              field_simp [ne_of_gt hVpos_i, ne_of_gt hd_pos_i]
            · -- None of the adjacent slots double `i`, so `i` appears at most once in `q` → cannot contain both `a` and `b`!
              have hpm : profPairMult (q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1) i.1 i.1 = 0 := by
                dsimp only [profPairMult]
                have hno : ∀ x y : Fin k, x.1 ≤ y.1 → ¬ (x = i ∧ y = i) → (x.1 == i.1 && y.1 == i.1) = false := fun x y _ h => by
                  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                  by_contra hnot; push Not at hnot; exact h ⟨Fin.ext hnot.1, Fin.ext hnot.2⟩
                have h13' : ¬ (q.1 = i ∧ q.2.2.1 = i) := fun h => h13_ne (h.1.trans h.2.symm)
                have h14' : ¬ (q.1 = i ∧ q.2.2.2 = i) := fun h => h14_ne (h.1.trans h.2.symm)
                have h24' : ¬ (q.2.1 = i ∧ q.2.2.2 = i) := fun h => h24_ne (h.1.trans h.2.symm)
                simp [hno q.1 q.2.1 hord.1 h12, hno q.1 q.2.2.1 (le_trans hord.1 hord.2.1) h13',
                  hno q.1 q.2.2.2 (le_trans (le_trans hord.1 hord.2.1) hord.2.2) h14',
                  hno q.2.1 q.2.2.1 hord.2.1 h23, hno q.2.1 q.2.2.2 (le_trans hord.2.1 hord.2.2) h24',
                  hno q.2.2.1 q.2.2.2 hord.2.2 h34]
              rw [hpm]; push_cast; rw [zero_mul]
              refine Finset.sum_eq_zero fun t _ => ?_
              split_ifs with h
              · exfalso
                rcases h with ⟨_, ha_m, hb_m⟩
                simp only [mkCl, Finset.mem_insert, Finset.mem_singleton] at ha_m hb_m
                rcases ha_m with h1 | h1 | h1 | h1 <;> rcases hb_m with h2 | h2 | h2 | h2
                · exact hab_ne (eq_of_heq (Sigma.mk.inj_iff.mp (h1.trans h2.symm)).2)
                · exact h12 ⟨(Sigma.mk.inj_iff.mp h1).1.symm, (Sigma.mk.inj_iff.mp h2).1.symm⟩
                · exact h13_ne (((Sigma.mk.inj_iff.mp h1).1.symm).trans (Sigma.mk.inj_iff.mp h2).1)
                · exact h14_ne (((Sigma.mk.inj_iff.mp h1).1.symm).trans (Sigma.mk.inj_iff.mp h2).1)
                · exact h12 ⟨(Sigma.mk.inj_iff.mp h2).1.symm, (Sigma.mk.inj_iff.mp h1).1.symm⟩
                · exact hab_ne (eq_of_heq (Sigma.mk.inj_iff.mp (h1.trans h2.symm)).2)
                · exact h23 ⟨(Sigma.mk.inj_iff.mp h1).1.symm, (Sigma.mk.inj_iff.mp h2).1.symm⟩
                · exact h24_ne (((Sigma.mk.inj_iff.mp h1).1.symm).trans (Sigma.mk.inj_iff.mp h2).1)
                · exact h13_ne (((Sigma.mk.inj_iff.mp h2).1.symm).trans (Sigma.mk.inj_iff.mp h1).1)
                · exact h23 ⟨(Sigma.mk.inj_iff.mp h2).1.symm, (Sigma.mk.inj_iff.mp h1).1.symm⟩
                · exact hab_ne (eq_of_heq (Sigma.mk.inj_iff.mp (h1.trans h2.symm)).2)
                · exact h34 ⟨(Sigma.mk.inj_iff.mp h1).1.symm, (Sigma.mk.inj_iff.mp h2).1.symm⟩
                · exact h14_ne (((Sigma.mk.inj_iff.mp h2).1.symm).trans (Sigma.mk.inj_iff.mp h1).1)
                · exact h24_ne (((Sigma.mk.inj_iff.mp h2).1.symm).trans (Sigma.mk.inj_iff.mp h1).1)
                · exact h34 ⟨(Sigma.mk.inj_iff.mp h2).1.symm, (Sigma.mk.inj_iff.mp h1).1.symm⟩
                · exact hab_ne (eq_of_heq (Sigma.mk.inj_iff.mp (h1.trans h2.symm)).2)
              · rfl
      have hrew : ∀ q ∈ profs,
          (w q / Z q) * (∑ t : V q.1 × V q.2.1 × V q.2.2.1 × V q.2.2.2,
            if validT q t ∧ (⟨i, a⟩ : Σ l, V l) ∈ mkCl q t ∧ (⟨i, b⟩ : Σ l, V l) ∈ mkCl q t then (1 : ℝ) else 0) =
          w q * (profPairMult (q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1) i.1 i.1 : ℝ) /
            ((Fintype.card (V i) : ℝ) * (d i : ℝ) / 2) := fun q hq => by
        rw [hcnt_int q hq]
        have hZ_ne : Z q ≠ 0 := ne_of_gt (hZ_pos q hq)
        have hVi_ne : (Fintype.card (V i) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hVpos i))
        have hd_ne : (d i : ℝ) ≠ 0 := by
          have : 0 < (H i).degree a := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadjH⟩
          rw [hreg i a] at this; exact ne_of_gt (Nat.cast_pos.mpr this)
        field_simp [hZ_ne, hVi_ne, hd_ne]
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_div, hint i]
      have hpos : (0 : ℝ) < (Fintype.card (V i) : ℝ) * (d i : ℝ) / 2 := by
        have h1 : (0 : ℝ) < Fintype.card (V i) := Nat.cast_pos.mpr (hVpos i)
        have h2 : 0 < (H i).degree a := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadjH⟩
        rw [hreg i a] at h2
        have h2R : (0 : ℝ) < d i := Nat.cast_pos.mpr h2
        positivity
      exact div_self (ne_of_gt hpos)
    · -- Cross edge `i ≠ j`! WLOG assume `i.1 < j.1` (by symmetry of `u ∈ Q ∧ v ∈ Q`)!
      have hcnt_cross : ∀ (i0 j0 : Fin k), i0.1 < j0.1 → ∀ (a0 : V i0) (b0 : V j0) (q : Fin k × Fin k × Fin k × Fin k),
          q ∈ profs →
          (∑ t : V q.1 × V q.2.1 × V q.2.2.1 × V q.2.2.2,
            if validT q t ∧ (⟨i0, a0⟩ : Σ l, V l) ∈ mkCl q t ∧ (⟨j0, b0⟩ : Σ l, V l) ∈ mkCl q t then (1 : ℝ) else 0) =
          (profPairMult (q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1) i0.1 j0.1 : ℝ) *
            (Z q / ((Fintype.card (V i0) : ℝ) * (Fintype.card (V j0) : ℝ))) := by
        intro i0 j0 hlt a0 b0 q hq
        have hord := hprof_ord q hq
        have hcap := hprof_cap q hq
        have hne_ij : i0 ≠ j0 := fun h => Nat.ne_of_lt hlt (congr_arg Fin.val h)
        -- Key observation: for every vertex `⟨x, v⟩` and every tuple `t` with `validT q t`,
        -- `⟨x, v⟩ ∈ mkCl q t` iff `v` matches a slot `r` with `q_r = x` (and slots with the same `q_r` have
        -- DISTINCT vertices because `validT` requires `G.Adj` between adjacent equal-part slots)!
        -- Therefore `1_{⟨i0, a0⟩ ∈ mkCl q t}` equals `∑_{r : q_r = i0} 1_{t_r = a0}`, and
        -- `1_{⟨j0, b0⟩ ∈ mkCl q t}` equals `∑_{s : q_s = j0} 1_{t_s = b0}`!
        -- And because `i0 < j0` and `q` is sorted, EVERY `(r, s)` with `q_r = i0, q_s = j0` has `r < s`,
        -- and fixing `t_r = a0` and `t_s = b0` leaves a sum over the remaining 2 slots equal to `Z q / (|V i0| * |V j0|)`!!
        have h13_ne : q.1 ≠ q.2.2.1 := fun heq => by
          have h12 : q.2.1 = q.1 := Fin.ext (by omega)
          have hc := hcap q.1; simp only [h12, heq.symm, ↓reduceIte] at hc; split_ifs at hc <;> omega
        have h24_ne : q.2.1 ≠ q.2.2.2 := fun heq => by
          have h23 : q.2.2.1 = q.2.1 := Fin.ext (by omega)
          have hc := hcap q.2.1; simp only [h23, heq.symm, ↓reduceIte] at hc; split_ifs at hc <;> omega
        have h14_ne : q.1 ≠ q.2.2.2 := fun heq => h13_ne (Fin.ext (by omega))
        have hVi0 : (0 : ℝ) < Fintype.card (V i0) := Nat.cast_pos.mpr (hVpos i0)
        have hVj0 : (0 : ℝ) < Fintype.card (V j0) := Nat.cast_pos.mpr (hVpos j0)
        -- Write the indicator `1_{⟨i0,a0⟩ ∈ mkCl q t ∧ ⟨j0,b0⟩ ∈ mkCl q t}` as a sum over the 6 slot pairs `(r < s)`!
        have hind_eq : ∀ t : V q.1 × V q.2.1 × V q.2.2.1 × V q.2.2.2, validT q t →
            (if (⟨i0, a0⟩ : Σ l, V l) ∈ mkCl q t ∧ (⟨j0, b0⟩ : Σ l, V l) ∈ mkCl q t then (1 : ℝ) else 0) =
            (if (⟨q.1, t.1⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨q.2.1, t.2.1⟩ : Σ l, V l) = ⟨j0, b0⟩ then 1 else 0) +
            (if (⟨q.1, t.1⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨q.2.2.1, t.2.2.1⟩ : Σ l, V l) = ⟨j0, b0⟩ then 1 else 0) +
            (if (⟨q.1, t.1⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨q.2.2.2, t.2.2.2⟩ : Σ l, V l) = ⟨j0, b0⟩ then 1 else 0) +
            (if (⟨q.2.1, t.2.1⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨q.2.2.1, t.2.2.1⟩ : Σ l, V l) = ⟨j0, b0⟩ then 1 else 0) +
            (if (⟨q.2.1, t.2.1⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨q.2.2.2, t.2.2.2⟩ : Σ l, V l) = ⟨j0, b0⟩ then 1 else 0) +
            (if (⟨q.2.2.1, t.2.2.1⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨q.2.2.2, t.2.2.2⟩ : Σ l, V l) = ⟨j0, b0⟩ then 1 else 0) := by
          intro t ht
          have hcl := hcl_valid q hq t ht
          -- The 4 vertices `v1, v2, v3, v4` of `t` are pairwise distinct!
          have hd12 : (⟨q.1, t.1⟩ : Σ l, V l) ≠ ⟨q.2.1, t.2.1⟩ := G.ne_of_adj ht.1
          have hd23 : (⟨q.2.1, t.2.1⟩ : Σ l, V l) ≠ ⟨q.2.2.1, t.2.2.1⟩ := G.ne_of_adj ht.2.1
          have hd34 : (⟨q.2.2.1, t.2.2.1⟩ : Σ l, V l) ≠ ⟨q.2.2.2, t.2.2.2⟩ := G.ne_of_adj ht.2.2
          have hd13 : (⟨q.1, t.1⟩ : Σ l, V l) ≠ ⟨q.2.2.1, t.2.2.1⟩ := fun h => h13_ne (Sigma.mk.inj_iff.mp h).1
          have hd14 : (⟨q.1, t.1⟩ : Σ l, V l) ≠ ⟨q.2.2.2, t.2.2.2⟩ := fun h => h14_ne (Sigma.mk.inj_iff.mp h).1
          have hd24 : (⟨q.2.1, t.2.1⟩ : Σ l, V l) ≠ ⟨q.2.2.2, t.2.2.2⟩ := fun h => h24_ne (Sigma.mk.inj_iff.mp h).1
          -- Moreover, if `v_r = ⟨i0, a0⟩` and `v_s = ⟨j0, b0⟩`, then `q_r = i0 < j0 = q_s` forces `r < s`!
          have hlt_ord : ∀ (x y : Fin k), x.1 ≤ y.1 → ¬ (x = j0 ∧ y = i0) := fun x y hxy ⟨hx, hy⟩ => by
            subst hx; subst hy; omega
          have hind4 : ∀ (z : Σ l, V l),
              (if z ∈ mkCl q t then (1 : ℝ) else 0) =
              (if (⟨q.1, t.1⟩ : Σ l, V l) = z then 1 else 0) +
              (if (⟨q.2.1, t.2.1⟩ : Σ l, V l) = z then 1 else 0) +
              (if (⟨q.2.2.1, t.2.2.1⟩ : Σ l, V l) = z then 1 else 0) +
              (if (⟨q.2.2.2, t.2.2.2⟩ : Σ l, V l) = z then 1 else 0) := fun z => by
            simp only [mkCl, Finset.mem_insert, Finset.mem_singleton]
            by_cases e1 : (⟨q.1, t.1⟩ : Σ l, V l) = z
            · rw [← e1]; simp [hd12.symm, hd13.symm, hd14.symm]
            · by_cases e2 : (⟨q.2.1, t.2.1⟩ : Σ l, V l) = z
              · rw [← e2]; simp [hd12, hd23.symm, hd24.symm]
              · by_cases e3 : (⟨q.2.2.1, t.2.2.1⟩ : Σ l, V l) = z
                · rw [← e3]; simp [hd13, hd23, hd34.symm]
                · by_cases e4 : (⟨q.2.2.2, t.2.2.2⟩ : Σ l, V l) = z
                  · rw [← e4]; simp [hd14, hd24, hd34]
                  · simp [e1, e2, e3, e4, Ne.symm e1, Ne.symm e2, Ne.symm e3, Ne.symm e4]
          have hmul_ind : ∀ P Q : Prop, [Decidable P] → [Decidable Q] →
              (if P ∧ Q then (1 : ℝ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := fun P Q _ _ => by
            by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
          have h0_eq : ∀ (x : Fin k) (v : V x),
              (if (⟨x, v⟩ : Σ l, V l) = ⟨i0, a0⟩ then (1 : ℝ) else 0) *
              (if (⟨x, v⟩ : Σ l, V l) = ⟨j0, b0⟩ then (1 : ℝ) else 0) = 0 := fun x v => by
            split_ifs with h1 h2
            · exfalso; exact hne_ij (Sigma.mk.inj_iff.mp (h1.symm.trans h2)).1
            · ring
            · ring
            · ring
          have h0_rev : ∀ (x y : Fin k) (vx : V x) (vy : V y), x.1 ≤ y.1 →
              (if (⟨y, vy⟩ : Σ l, V l) = ⟨i0, a0⟩ then (1 : ℝ) else 0) *
              (if (⟨x, vx⟩ : Σ l, V l) = ⟨j0, b0⟩ then (1 : ℝ) else 0) = 0 := fun x y vx vy hxy => by
            split_ifs with h1 h2
            · exfalso; exact hlt_ord x y hxy ⟨(Sigma.mk.inj_iff.mp h2).1, (Sigma.mk.inj_iff.mp h1).1⟩
            · ring
            · ring
            · ring
          rw [hmul_ind, hind4 ⟨i0, a0⟩, hind4 ⟨j0, b0⟩]
          simp only [hmul_ind]
          have r1 := h0_eq q.1 t.1; have r2 := h0_eq q.2.1 t.2.1
          have r3 := h0_eq q.2.2.1 t.2.2.1; have r4 := h0_eq q.2.2.2 t.2.2.2
          have r21 := h0_rev q.1 q.2.1 t.1 t.2.1 hord.1
          have r31 := h0_rev q.1 q.2.2.1 t.1 t.2.2.1 (le_trans hord.1 hord.2.1)
          have r41 := h0_rev q.1 q.2.2.2 t.1 t.2.2.2 (le_trans (le_trans hord.1 hord.2.1) hord.2.2)
          have r32 := h0_rev q.2.1 q.2.2.1 t.2.1 t.2.2.1 hord.2.1
          have r42 := h0_rev q.2.1 q.2.2.2 t.2.1 t.2.2.2 (le_trans hord.2.1 hord.2.2)
          have r43 := h0_rev q.2.2.1 q.2.2.2 t.2.2.1 t.2.2.2 hord.2.2
          linear_combination r1 + r2 + r3 + r4 + r21 + r31 + r41 + r32 + r42 + r43
        -- Now evaluate each of the 6 slot-pair sums cleanly!
        have hsum_split : (∑ t : V q.1 × V q.2.1 × V q.2.2.1 × V q.2.2.2,
            if validT q t ∧ (⟨i0, a0⟩ : Σ l, V l) ∈ mkCl q t ∧ (⟨j0, b0⟩ : Σ l, V l) ∈ mkCl q t then (1 : ℝ) else 0) =
            (∑ t : V q.1 × V q.2.1 × V q.2.2.1 × V q.2.2.2, if validT q t ∧ (⟨q.1, t.1⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨q.2.1, t.2.1⟩ : Σ l, V l) = ⟨j0, b0⟩ then (1 : ℝ) else 0) +
            (∑ t : V q.1 × V q.2.1 × V q.2.2.1 × V q.2.2.2, if validT q t ∧ (⟨q.1, t.1⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨q.2.2.1, t.2.2.1⟩ : Σ l, V l) = ⟨j0, b0⟩ then (1 : ℝ) else 0) +
            (∑ t : V q.1 × V q.2.1 × V q.2.2.1 × V q.2.2.2, if validT q t ∧ (⟨q.1, t.1⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨q.2.2.2, t.2.2.2⟩ : Σ l, V l) = ⟨j0, b0⟩ then (1 : ℝ) else 0) +
            (∑ t : V q.1 × V q.2.1 × V q.2.2.1 × V q.2.2.2, if validT q t ∧ (⟨q.2.1, t.2.1⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨q.2.2.1, t.2.2.1⟩ : Σ l, V l) = ⟨j0, b0⟩ then (1 : ℝ) else 0) +
            (∑ t : V q.1 × V q.2.1 × V q.2.2.1 × V q.2.2.2, if validT q t ∧ (⟨q.2.1, t.2.1⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨q.2.2.2, t.2.2.2⟩ : Σ l, V l) = ⟨j0, b0⟩ then (1 : ℝ) else 0) +
            (∑ t : V q.1 × V q.2.1 × V q.2.2.1 × V q.2.2.2, if validT q t ∧ (⟨q.2.2.1, t.2.2.1⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨q.2.2.2, t.2.2.2⟩ : Σ l, V l) = ⟨j0, b0⟩ then (1 : ℝ) else 0) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : validT q t
          · have := hind_eq t ht; simp only [ht, true_and] at this ⊢; exact this
          · simp [ht]
        rw [hsum_split]
        rcases q with ⟨q1, q2, q3, q4⟩
        dsimp only [profPairMult, Z] at hord hcap h13_ne h24_ne h14_ne ⊢
        -- Evaluate each of the 6 slot pairs! Each equals `(if q_r = i0 ∧ q_s = j0 then 1 else 0) * Z / (|V i0| * |V j0|)`!
        have hev12 : (∑ t : V q1 × V q2 × V q3 × V q4,
            if validT (q1, q2, q3, q4) t ∧ (⟨q1, t.1⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨q2, t.2.1⟩ : Σ l, V l) = ⟨j0, b0⟩ then (1 : ℝ) else 0) =
            (if q1.1 == i0.1 && q2.1 == j0.1 then (1 : ℝ) else 0) *
              ((Fintype.card (V q1) : ℝ) * (if q2 = q1 then (d q1 : ℝ) else (Fintype.card (V q2) : ℝ)) *
               (if q3 = q2 then (d q2 : ℝ) else (Fintype.card (V q3) : ℝ)) *
               (if q4 = q3 then (d q3 : ℝ) else (Fintype.card (V q4) : ℝ)) / ((Fintype.card (V i0) : ℝ) * (Fintype.card (V j0) : ℝ))) := by
          by_cases h : q1 = i0 ∧ q2 = j0
          · rcases h with ⟨hq1, hq2⟩; subst q1; subst q2
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, one_mul, hne_ij.symm]
            rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
            have h12' : G.Adj ⟨i0, a0⟩ ⟨j0, b0⟩ := fun hf => absurd hf hne_ij
            have ht_rew : ∀ (t1 : V i0) (t2 : V j0) (t3 : V q3) (t4 : V q4),
                (if validT (i0, j0, q3, q4) (t1, t2, t3, t4) ∧
                    (⟨i0, t1⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨j0, t2⟩ : Σ l, V l) = ⟨j0, b0⟩ then (1 : ℝ) else 0) =
                (if t1 = a0 ∧ t2 = b0 then 1 else 0) *
                ((if G.Adj ⟨j0, b0⟩ ⟨q3, t3⟩ then 1 else 0) * (if G.Adj ⟨q3, t3⟩ ⟨q4, t4⟩ then 1 else 0)) := fun t1 t2 t3 t4 => by
              by_cases h1 : t1 = a0 <;> by_cases h2 : t2 = b0
              · subst t1; subst t2; dsimp only [validT]; simp only [h12', true_and, ↓reduceIte, one_mul]
                by_cases ha : G.Adj ⟨j0, b0⟩ ⟨q3, t3⟩ <;> by_cases hb : G.Adj ⟨q3, t3⟩ ⟨q4, t4⟩ <;> simp [ha, hb]
              · simp [h1, h2]
              · simp [h1, h2]
              · simp [h1, h2]
            simp_rw [ht_rew, ← Finset.mul_sum, hstep_cnt q3 q4, ← Finset.sum_mul, hstep_cnt j0 q3 b0]
            have h1 : ∑ t1 : V i0, ∑ t2 : V j0, (if t1 = a0 ∧ t2 = b0 then (1 : ℝ) else 0) = 1 := by
              rw [Finset.sum_eq_single a0]
              · simp
              · intro x _ hx; simp [hx]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [h1, one_mul]; field_simp [ne_of_gt hVi0, ne_of_gt hVj0]
          · have hf : (q1.1 == i0.1 && q2.1 == j0.1) = false := by
              simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; by_contra hnot; push Not at hnot
              exact h ⟨Fin.ext hnot.1, Fin.ext hnot.2⟩
            simp only [hf, Bool.false_eq_true, ↓reduceIte, zero_mul]
            refine Finset.sum_eq_zero fun t _ => ?_; split_ifs with h1
            · exact absurd ⟨(Sigma.mk.inj_iff.mp h1.2.1).1, (Sigma.mk.inj_iff.mp h1.2.2).1⟩ h
            · rfl
        have hev13 : (∑ t : V q1 × V q2 × V q3 × V q4,
            if validT (q1, q2, q3, q4) t ∧ (⟨q1, t.1⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨q3, t.2.2.1⟩ : Σ l, V l) = ⟨j0, b0⟩ then (1 : ℝ) else 0) =
            (if q1.1 == i0.1 && q3.1 == j0.1 then (1 : ℝ) else 0) *
              ((Fintype.card (V q1) : ℝ) * (if q2 = q1 then (d q1 : ℝ) else (Fintype.card (V q2) : ℝ)) *
               (if q3 = q2 then (d q2 : ℝ) else (Fintype.card (V q3) : ℝ)) *
               (if q4 = q3 then (d q3 : ℝ) else (Fintype.card (V q4) : ℝ)) / ((Fintype.card (V i0) : ℝ) * (Fintype.card (V j0) : ℝ))) := by
          by_cases h : q1 = i0 ∧ q3 = j0
          · rcases h with ⟨hq1, hq3⟩; subst q1; subst q3
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, one_mul]
            rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
            have ht_rew : ∀ (t1 : V i0) (t2 : V q2) (t3 : V j0) (t4 : V q4),
                (if validT (i0, q2, j0, q4) (t1, t2, t3, t4) ∧
                    (⟨i0, t1⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨j0, t3⟩ : Σ l, V l) = ⟨j0, b0⟩ then (1 : ℝ) else 0) =
                (if t1 = a0 then 1 else 0) * ((if t3 = b0 then 1 else 0) *
                  ((if G.Adj ⟨i0, a0⟩ ⟨q2, t2⟩ then 1 else 0) * (if G.Adj ⟨q2, t2⟩ ⟨j0, b0⟩ then 1 else 0) *
                   (if G.Adj ⟨j0, b0⟩ ⟨q4, t4⟩ then 1 else 0))) := fun t1 t2 t3 t4 => by
              by_cases h1 : t1 = a0 <;> by_cases h3 : t3 = b0
              · subst t1; subst t3; dsimp only [validT]; simp only [↓reduceIte, one_mul]
                by_cases ha : G.Adj ⟨i0, a0⟩ ⟨q2, t2⟩ <;> by_cases hb : G.Adj ⟨q2, t2⟩ ⟨j0, b0⟩ <;>
                by_cases hc : G.Adj ⟨j0, b0⟩ ⟨q4, t4⟩ <;> simp [ha, hb, hc]
              · simp [h1, h3]
              · simp [h1, h3]
              · simp [h1, h3]
            simp_rw [ht_rew, ← Finset.mul_sum, hstep_cnt j0 q4 b0]
            have hsum_t3 : ∀ t2 : V q2, ∑ t3 : V j0, (if t3 = b0 then (1 : ℝ) else 0) *
                ((if G.Adj ⟨i0, a0⟩ ⟨q2, t2⟩ then 1 else 0) * (if G.Adj ⟨q2, t2⟩ ⟨j0, b0⟩ then 1 else 0) *
                 (if q4 = j0 then (d j0 : ℝ) else (Fintype.card (V q4) : ℝ))) =
                (if G.Adj ⟨i0, a0⟩ ⟨q2, t2⟩ then 1 else 0) * (if G.Adj ⟨q2, t2⟩ ⟨j0, b0⟩ then 1 else 0) *
                 (if q4 = j0 then (d j0 : ℝ) else (Fintype.card (V q4) : ℝ)) := fun t2 => by
              rw [Finset.sum_eq_single b0]
              · simp
              · intro x _ hx; simp [hx]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [hsum_t3]
            have hsum_t1 : ∀ C : ℝ, ∑ t1 : V i0, (if t1 = a0 then (1 : ℝ) else 0) * C = C := fun C => by
              rw [Finset.sum_eq_single a0]
              · simp
              · intro x _ hx; simp [hx]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsum_t1, ← Finset.sum_mul]
            -- Either q2 = i0 (so q2 ≠ j0), or q2 = j0 (so q2 ≠ i0), or q2 ≠ i0 ∧ q2 ≠ j0!
            have hmid : ∑ t2 : V q2, (if G.Adj ⟨i0, a0⟩ ⟨q2, t2⟩ then (1 : ℝ) else 0) * (if G.Adj ⟨q2, t2⟩ ⟨j0, b0⟩ then 1 else 0) =
                (if q2 = i0 then (d i0 : ℝ) else (Fintype.card (V q2) : ℝ)) *
                (if j0 = q2 then (d q2 : ℝ) else (Fintype.card (V j0) : ℝ)) / (Fintype.card (V j0) : ℝ) := by
              by_cases h2i : q2 = i0
              · subst q2
                have hadj2 : ∀ t2 : V i0, G.Adj ⟨i0, t2⟩ ⟨j0, b0⟩ := fun _ hf => absurd hf hne_ij
                simp_rw [hadj2, ite_true, mul_one, hstep_cnt i0 i0 a0, ite_true, hne_ij.symm, ite_false]
                field_simp [ne_of_gt hVj0]
              · by_cases h2j : q2 = j0
                · subst q2
                  have hadj1 : ∀ t2 : V j0, G.Adj ⟨i0, a0⟩ ⟨j0, t2⟩ := fun _ hf => absurd hf hne_ij
                  simp_rw [hadj1, ite_true, one_mul, hstep_cnt_left j0 j0 b0, ite_true, hne_ij.symm, ite_false]
                  field_simp [ne_of_gt hVj0]
                · have hadj1 : ∀ t2 : V q2, G.Adj ⟨i0, a0⟩ ⟨q2, t2⟩ := fun _ hf => absurd hf (Ne.symm h2i)
                  have hadj2 : ∀ t2 : V q2, G.Adj ⟨q2, t2⟩ ⟨j0, b0⟩ := fun _ hf => absurd hf h2j
                  simp_rw [hadj1, hadj2, ite_true, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                    h2i, Ne.symm h2j, ite_false]
                  field_simp [ne_of_gt hVj0]
            rw [hmid]; field_simp [ne_of_gt hVi0, ne_of_gt hVj0]
          · have hf : (q1.1 == i0.1 && q3.1 == j0.1) = false := by
              simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; by_contra hnot; push Not at hnot
              exact h ⟨Fin.ext hnot.1, Fin.ext hnot.2⟩
            simp only [hf, Bool.false_eq_true, ↓reduceIte, zero_mul]
            refine Finset.sum_eq_zero fun t _ => ?_; split_ifs with h1
            · exact absurd ⟨(Sigma.mk.inj_iff.mp h1.2.1).1, (Sigma.mk.inj_iff.mp h1.2.2).1⟩ h
            · rfl
        have hev14 : (∑ t : V q1 × V q2 × V q3 × V q4,
            if validT (q1, q2, q3, q4) t ∧ (⟨q1, t.1⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨q4, t.2.2.2⟩ : Σ l, V l) = ⟨j0, b0⟩ then (1 : ℝ) else 0) =
            (if q1.1 == i0.1 && q4.1 == j0.1 then (1 : ℝ) else 0) *
              ((Fintype.card (V q1) : ℝ) * (if q2 = q1 then (d q1 : ℝ) else (Fintype.card (V q2) : ℝ)) *
               (if q3 = q2 then (d q2 : ℝ) else (Fintype.card (V q3) : ℝ)) *
               (if q4 = q3 then (d q3 : ℝ) else (Fintype.card (V q4) : ℝ)) / ((Fintype.card (V i0) : ℝ) * (Fintype.card (V j0) : ℝ))) := by
          by_cases h : q1 = i0 ∧ q4 = j0
          · rcases h with ⟨hq1, hq4⟩; subst q1; subst q4
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, one_mul]
            rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
            have ht_rew : ∀ (t1 : V i0) (t2 : V q2) (t3 : V q3) (t4 : V j0),
                (if validT (i0, q2, q3, j0) (t1, t2, t3, t4) ∧
                    (⟨i0, t1⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨j0, t4⟩ : Σ l, V l) = ⟨j0, b0⟩ then (1 : ℝ) else 0) =
                (if t1 = a0 then 1 else 0) *
                  ((if G.Adj ⟨i0, a0⟩ ⟨q2, t2⟩ then 1 else 0) *
                   ((if G.Adj ⟨q2, t2⟩ ⟨q3, t3⟩ then 1 else 0) *
                    ((if G.Adj ⟨q3, t3⟩ ⟨j0, b0⟩ then 1 else 0) * (if t4 = b0 then 1 else 0)))) := fun t1 t2 t3 t4 => by
              by_cases h1 : t1 = a0 <;> by_cases h4 : t4 = b0
              · subst t1; subst t4; dsimp only [validT]; simp only [↓reduceIte, one_mul, mul_one]
                by_cases ha : G.Adj ⟨i0, a0⟩ ⟨q2, t2⟩ <;> by_cases hb : G.Adj ⟨q2, t2⟩ ⟨q3, t3⟩ <;>
                by_cases hc : G.Adj ⟨q3, t3⟩ ⟨j0, b0⟩ <;> simp [ha, hb, hc]
              · simp [h1, h4]
              · simp [h1, h4]
              · simp [h1, h4]
            simp_rw [ht_rew, ← Finset.mul_sum]
            have hsum_t4 : ∑ t4 : V j0, (if t4 = b0 then (1 : ℝ) else 0) = 1 := by simp
            simp_rw [hsum_t4, mul_one]
            have hsum_t1 : ∀ C : ℝ, ∑ t1 : V i0, (if t1 = a0 then (1 : ℝ) else 0) * C = C := fun C => by
              rw [Finset.sum_eq_single a0]
              · simp
              · intro x _ hx; simp [hx]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsum_t1]
            -- Evaluate `∑ t2, 1_{Adj a0 t2} * ∑ t3, 1_{Adj t2 t3} * 1_{Adj t3 b0}`!
            -- Note `q2 = q3` is impossible if `q2 = i0` (since `h13_ne`) and impossible if `q3 = j0` (since `h24_ne`)!
            have hinner3 : ∀ t2 : V q2, ∑ t3 : V q3, (if G.Adj ⟨q2, t2⟩ ⟨q3, t3⟩ then (1 : ℝ) else 0) *
                (if G.Adj ⟨q3, t3⟩ ⟨j0, b0⟩ then 1 else 0) =
                (if q3 = q2 then (d q2 : ℝ) else (Fintype.card (V q3) : ℝ)) *
                (if j0 = q3 then (d q3 : ℝ) else (Fintype.card (V j0) : ℝ)) / (Fintype.card (V j0) : ℝ) := fun t2 => by
              by_cases h3j : q3 = j0
              · subst q3
                have h23 : q2 ≠ j0 := h24_ne
                have hadj23 : ∀ t3 : V j0, G.Adj ⟨q2, t2⟩ ⟨j0, t3⟩ := fun _ hf => absurd hf h23
                simp_rw [hadj23, ite_true, one_mul, hstep_cnt_left j0 j0 b0, ite_true, Ne.symm h23, ite_false]
                field_simp [ne_of_gt hVj0]
              · have hadj34 : ∀ t3 : V q3, G.Adj ⟨q3, t3⟩ ⟨j0, b0⟩ := fun _ hf => absurd hf h3j
                simp_rw [hadj34, ite_true, mul_one, hstep_cnt q2 q3 t2, Ne.symm h3j, ite_false]
                field_simp [ne_of_gt hVj0]
            simp_rw [hinner3, ← Finset.sum_mul, hstep_cnt i0 q2 a0]
            field_simp [ne_of_gt hVi0, ne_of_gt hVj0]
          · have hf : (q1.1 == i0.1 && q4.1 == j0.1) = false := by
              simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; by_contra hnot; push Not at hnot
              exact h ⟨Fin.ext hnot.1, Fin.ext hnot.2⟩
            simp only [hf, Bool.false_eq_true, ↓reduceIte, zero_mul]
            refine Finset.sum_eq_zero fun t _ => ?_; split_ifs with h1
            · exact absurd ⟨(Sigma.mk.inj_iff.mp h1.2.1).1, (Sigma.mk.inj_iff.mp h1.2.2).1⟩ h
            · rfl
        have hev23 : (∑ t : V q1 × V q2 × V q3 × V q4,
            if validT (q1, q2, q3, q4) t ∧ (⟨q2, t.2.1⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨q3, t.2.2.1⟩ : Σ l, V l) = ⟨j0, b0⟩ then (1 : ℝ) else 0) =
            (if q2.1 == i0.1 && q3.1 == j0.1 then (1 : ℝ) else 0) *
              ((Fintype.card (V q1) : ℝ) * (if q2 = q1 then (d q1 : ℝ) else (Fintype.card (V q2) : ℝ)) *
               (if q3 = q2 then (d q2 : ℝ) else (Fintype.card (V q3) : ℝ)) *
               (if q4 = q3 then (d q3 : ℝ) else (Fintype.card (V q4) : ℝ)) / ((Fintype.card (V i0) : ℝ) * (Fintype.card (V j0) : ℝ))) := by
          by_cases h : q2 = i0 ∧ q3 = j0
          · rcases h with ⟨hq2, hq3⟩; subst q2; subst q3
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, one_mul, hne_ij.symm]
            rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
            have h23' : G.Adj ⟨i0, a0⟩ ⟨j0, b0⟩ := fun hf => absurd hf hne_ij
            have ht_rew : ∀ (t1 : V q1) (t2 : V i0) (t3 : V j0) (t4 : V q4),
                (if validT (q1, i0, j0, q4) (t1, t2, t3, t4) ∧
                    (⟨i0, t2⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨j0, t3⟩ : Σ l, V l) = ⟨j0, b0⟩ then (1 : ℝ) else 0) =
                (if G.Adj ⟨q1, t1⟩ ⟨i0, a0⟩ then 1 else 0) *
                ((if t2 = a0 then 1 else 0) * ((if t3 = b0 then 1 else 0) * (if G.Adj ⟨j0, b0⟩ ⟨q4, t4⟩ then 1 else 0))) := fun t1 t2 t3 t4 => by
              by_cases h2 : t2 = a0 <;> by_cases h3 : t3 = b0
              · subst t2; subst t3; dsimp only [validT]; simp only [h23', true_and, ↓reduceIte, one_mul]
                by_cases ha : G.Adj ⟨q1, t1⟩ ⟨i0, a0⟩ <;> by_cases hb : G.Adj ⟨j0, b0⟩ ⟨q4, t4⟩ <;> simp [ha, hb]
              · simp [h2, h3]
              · simp [h2, h3]
              · simp [h2, h3]
            simp_rw [ht_rew, ← Finset.mul_sum, hstep_cnt j0 q4 b0]
            have h3 : ∑ t3 : V j0, (if t3 = b0 then (1 : ℝ) else 0) * (if q4 = j0 then (d j0 : ℝ) else (Fintype.card (V q4) : ℝ)) =
                if q4 = j0 then (d j0 : ℝ) else (Fintype.card (V q4) : ℝ) := by
              rw [Finset.sum_eq_single b0]
              · simp
              · intro x _ hx; simp [hx]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [h3]
            have h2 : ∑ t2 : V i0, (if t2 = a0 then (1 : ℝ) else 0) * (if q4 = j0 then (d j0 : ℝ) else (Fintype.card (V q4) : ℝ)) =
                if q4 = j0 then (d j0 : ℝ) else (Fintype.card (V q4) : ℝ) := by
              rw [Finset.sum_eq_single a0]
              · simp
              · intro x _ hx; simp [hx]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [h2, ← Finset.sum_mul, hstep_cnt_left q1 i0 a0]
            by_cases h1i : i0 = q1
            · subst h1i; simp only [↓reduceIte]; field_simp [ne_of_gt hVi0, ne_of_gt hVj0]
            · simp only [h1i, ↓reduceIte]; field_simp [ne_of_gt hVi0, ne_of_gt hVj0]
          · have hf : (q2.1 == i0.1 && q3.1 == j0.1) = false := by
              simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; by_contra hnot; push Not at hnot
              exact h ⟨Fin.ext hnot.1, Fin.ext hnot.2⟩
            simp only [hf, Bool.false_eq_true, ↓reduceIte, zero_mul]
            refine Finset.sum_eq_zero fun t _ => ?_; split_ifs with h1
            · exact absurd ⟨(Sigma.mk.inj_iff.mp h1.2.1).1, (Sigma.mk.inj_iff.mp h1.2.2).1⟩ h
            · rfl
        have hev24 : (∑ t : V q1 × V q2 × V q3 × V q4,
            if validT (q1, q2, q3, q4) t ∧ (⟨q2, t.2.1⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨q4, t.2.2.2⟩ : Σ l, V l) = ⟨j0, b0⟩ then (1 : ℝ) else 0) =
            (if q2.1 == i0.1 && q4.1 == j0.1 then (1 : ℝ) else 0) *
              ((Fintype.card (V q1) : ℝ) * (if q2 = q1 then (d q1 : ℝ) else (Fintype.card (V q2) : ℝ)) *
               (if q3 = q2 then (d q2 : ℝ) else (Fintype.card (V q3) : ℝ)) *
               (if q4 = q3 then (d q3 : ℝ) else (Fintype.card (V q4) : ℝ)) / ((Fintype.card (V i0) : ℝ) * (Fintype.card (V j0) : ℝ))) := by
          by_cases h : q2 = i0 ∧ q4 = j0
          · rcases h with ⟨hq2, hq4⟩; subst q2; subst q4
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, one_mul]
            rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
            have ht_rew : ∀ (t1 : V q1) (t2 : V i0) (t3 : V q3) (t4 : V j0),
                (if validT (q1, i0, q3, j0) (t1, t2, t3, t4) ∧
                    (⟨i0, t2⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨j0, t4⟩ : Σ l, V l) = ⟨j0, b0⟩ then (1 : ℝ) else 0) =
                (if G.Adj ⟨q1, t1⟩ ⟨i0, a0⟩ then 1 else 0) *
                ((if t2 = a0 then 1 else 0) *
                  ((if G.Adj ⟨i0, a0⟩ ⟨q3, t3⟩ then 1 else 0) * (if G.Adj ⟨q3, t3⟩ ⟨j0, b0⟩ then 1 else 0) *
                   (if t4 = b0 then 1 else 0))) := fun t1 t2 t3 t4 => by
              by_cases h2 : t2 = a0 <;> by_cases h4 : t4 = b0
              · subst t2; subst t4; dsimp only [validT]; simp only [↓reduceIte, one_mul, mul_one]
                by_cases ha : G.Adj ⟨q1, t1⟩ ⟨i0, a0⟩ <;> by_cases hb : G.Adj ⟨i0, a0⟩ ⟨q3, t3⟩ <;>
                by_cases hc : G.Adj ⟨q3, t3⟩ ⟨j0, b0⟩ <;> simp [ha, hb, hc]
              · simp [h2, h4]
              · simp [h2, h4]
              · simp [h2, h4]
            simp_rw [ht_rew, ← Finset.mul_sum]
            have h4 : ∑ t4 : V j0, (if t4 = b0 then (1 : ℝ) else 0) = 1 := by simp
            simp_rw [h4, mul_one]
            have h2 : ∀ C : ℝ, ∑ t2 : V i0, (if t2 = a0 then (1 : ℝ) else 0) * C = C := fun C => by
              rw [Finset.sum_eq_single a0]
              · simp
              · intro x _ hx; simp [hx]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [h2, ← Finset.sum_mul, hstep_cnt_left q1 i0 a0]
            have hmid : ∑ t3 : V q3, (if G.Adj ⟨i0, a0⟩ ⟨q3, t3⟩ then (1 : ℝ) else 0) * (if G.Adj ⟨q3, t3⟩ ⟨j0, b0⟩ then 1 else 0) =
                (if q3 = i0 then (d i0 : ℝ) else (Fintype.card (V q3) : ℝ)) *
                (if j0 = q3 then (d q3 : ℝ) else (Fintype.card (V j0) : ℝ)) / (Fintype.card (V j0) : ℝ) := by
              by_cases h3i : q3 = i0
              · subst q3
                have hadj2 : ∀ t3 : V i0, G.Adj ⟨i0, t3⟩ ⟨j0, b0⟩ := fun _ hf => absurd hf hne_ij
                simp_rw [hadj2, ite_true, mul_one, hstep_cnt i0 i0 a0, ite_true, hne_ij.symm, ite_false]
                field_simp [ne_of_gt hVj0]
              · by_cases h3j : q3 = j0
                · subst q3
                  have hadj1 : ∀ t3 : V j0, G.Adj ⟨i0, a0⟩ ⟨j0, t3⟩ := fun _ hf => absurd hf hne_ij
                  simp_rw [hadj1, ite_true, one_mul, hstep_cnt_left j0 j0 b0, ite_true, hne_ij.symm, ite_false]
                  field_simp [ne_of_gt hVj0]
                · have hadj1 : ∀ t3 : V q3, G.Adj ⟨i0, a0⟩ ⟨q3, t3⟩ := fun _ hf => absurd hf (Ne.symm h3i)
                  have hadj2 : ∀ t3 : V q3, G.Adj ⟨q3, t3⟩ ⟨j0, b0⟩ := fun _ hf => absurd hf h3j
                  simp_rw [hadj1, hadj2, ite_true, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                    h3i, Ne.symm h3j, ite_false]
                  field_simp [ne_of_gt hVj0]
            rw [hmid]
            by_cases h1i : i0 = q1
            · subst h1i; simp only [↓reduceIte]; field_simp [ne_of_gt hVi0, ne_of_gt hVj0]
            · simp only [h1i, ↓reduceIte]; field_simp [ne_of_gt hVi0, ne_of_gt hVj0]
          · have hf : (q2.1 == i0.1 && q4.1 == j0.1) = false := by
              simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; by_contra hnot; push Not at hnot
              exact h ⟨Fin.ext hnot.1, Fin.ext hnot.2⟩
            simp only [hf, Bool.false_eq_true, ↓reduceIte, zero_mul]
            refine Finset.sum_eq_zero fun t _ => ?_; split_ifs with h1
            · exact absurd ⟨(Sigma.mk.inj_iff.mp h1.2.1).1, (Sigma.mk.inj_iff.mp h1.2.2).1⟩ h
            · rfl
        have hev34 : (∑ t : V q1 × V q2 × V q3 × V q4,
            if validT (q1, q2, q3, q4) t ∧ (⟨q3, t.2.2.1⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨q4, t.2.2.2⟩ : Σ l, V l) = ⟨j0, b0⟩ then (1 : ℝ) else 0) =
            (if q3.1 == i0.1 && q4.1 == j0.1 then (1 : ℝ) else 0) *
              ((Fintype.card (V q1) : ℝ) * (if q2 = q1 then (d q1 : ℝ) else (Fintype.card (V q2) : ℝ)) *
               (if q3 = q2 then (d q2 : ℝ) else (Fintype.card (V q3) : ℝ)) *
               (if q4 = q3 then (d q3 : ℝ) else (Fintype.card (V q4) : ℝ)) / ((Fintype.card (V i0) : ℝ) * (Fintype.card (V j0) : ℝ))) := by
          by_cases h : q3 = i0 ∧ q4 = j0
          · rcases h with ⟨hq3, hq4⟩; subst q3; subst q4
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, one_mul, hne_ij.symm]
            rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
            have h34' : G.Adj ⟨i0, a0⟩ ⟨j0, b0⟩ := fun hf => absurd hf hne_ij
            have ht_rew : ∀ (t1 : V q1) (t2 : V q2) (t3 : V i0) (t4 : V j0),
                (if validT (q1, q2, i0, j0) (t1, t2, t3, t4) ∧
                    (⟨i0, t3⟩ : Σ l, V l) = ⟨i0, a0⟩ ∧ (⟨j0, t4⟩ : Σ l, V l) = ⟨j0, b0⟩ then (1 : ℝ) else 0) =
                (if G.Adj ⟨q1, t1⟩ ⟨q2, t2⟩ then 1 else 0) * (if G.Adj ⟨q2, t2⟩ ⟨i0, a0⟩ then 1 else 0) *
                ((if t3 = a0 then 1 else 0) * (if t4 = b0 then 1 else 0)) := fun t1 t2 t3 t4 => by
              by_cases h3 : t3 = a0 <;> by_cases h4 : t4 = b0
              · subst t3; subst t4; dsimp only [validT]; simp only [h34', and_true, ↓reduceIte, mul_one]
                by_cases ha : G.Adj ⟨q1, t1⟩ ⟨q2, t2⟩ <;> by_cases hb : G.Adj ⟨q2, t2⟩ ⟨i0, a0⟩ <;> simp [ha, hb]
              · simp [h3, h4]
              · simp [h3, h4]
              · simp [h3, h4]
            simp_rw [ht_rew, ← Finset.mul_sum]
            have h34_sum : ∑ t3 : V i0, (if t3 = a0 then (1 : ℝ) else 0) * ∑ t4 : V j0, (if t4 = b0 then (1 : ℝ) else 0) = 1 := by
              simp
            simp_rw [h34_sum, mul_one]
            rw [Finset.sum_comm]
            have h12_sum : ∑ t2 : V q2, ∑ t1 : V q1,
                  (if G.Adj ⟨q1, t1⟩ ⟨q2, t2⟩ then (1 : ℝ) else 0) * (if G.Adj ⟨q2, t2⟩ ⟨i0, a0⟩ then 1 else 0) =
                (Fintype.card (V q1) : ℝ) * (if q2 = q1 then (d q1 : ℝ) else (Fintype.card (V q2) : ℝ)) *
                (if i0 = q2 then (d q2 : ℝ) else (Fintype.card (V i0) : ℝ)) / (Fintype.card (V i0) : ℝ) := by
              simp_rw [← Finset.sum_mul, hstep_cnt_left q1 q2, ← Finset.mul_sum, hstep_cnt_left q2 i0 a0]
              by_cases h21 : q2 = q1 <;> by_cases hi2 : i0 = q2
              · subst h21; subst hi2; exact absurd rfl h13_ne
              · subst h21; simp only [↓reduceIte, hi2]; field_simp [ne_of_gt hVi0]
              · subst hi2; simp only [h21, ↓reduceIte]; field_simp [ne_of_gt hVi0]
              · simp only [h21, hi2, ↓reduceIte]; field_simp [ne_of_gt hVi0]
            rw [h12_sum]; field_simp [ne_of_gt hVi0, ne_of_gt hVj0]
          · have hf : (q3.1 == i0.1 && q4.1 == j0.1) = false := by
              simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; by_contra hnot; push Not at hnot
              exact h ⟨Fin.ext hnot.1, Fin.ext hnot.2⟩
            simp only [hf, Bool.false_eq_true, ↓reduceIte, zero_mul]
            refine Finset.sum_eq_zero fun t _ => ?_; split_ifs with h1
            · exact absurd ⟨(Sigma.mk.inj_iff.mp h1.2.1).1, (Sigma.mk.inj_iff.mp h1.2.2).1⟩ h
            · rfl
        rw [hev12, hev13, hev14, hev23, hev24, hev34]
        push_cast; ring
      by_cases hlt : i.1 < j.1
      · have hrew : ∀ q ∈ profs,
            (w q / Z q) * (∑ t : V q.1 × V q.2.1 × V q.2.2.1 × V q.2.2.2,
              if validT q t ∧ (⟨i, a⟩ : Σ l, V l) ∈ mkCl q t ∧ (⟨j, b⟩ : Σ l, V l) ∈ mkCl q t then (1 : ℝ) else 0) =
            w q * (profPairMult (q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1) i.1 j.1 : ℝ) /
              ((Fintype.card (V i) : ℝ) * (Fintype.card (V j) : ℝ)) := fun q hq => by
          rw [hcnt_cross i j hlt a b q hq]
          have hZ_ne : Z q ≠ 0 := ne_of_gt (hZ_pos q hq)
          have hVi : (Fintype.card (V i) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hVpos i))
          have hVj : (Fintype.card (V j) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hVpos j))
          field_simp [hZ_ne, hVi, hVj]
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_div, hcross i j hlt]
        exact div_self (ne_of_gt (mul_pos (Nat.cast_pos.mpr (hVpos i)) (Nat.cast_pos.mpr (hVpos j))))
      · have hgt : j.1 < i.1 := by have : i.1 ≠ j.1 := Fin.val_ne_of_ne hij; omega
        have hrew : ∀ q ∈ profs,
            (w q / Z q) * (∑ t : V q.1 × V q.2.1 × V q.2.2.1 × V q.2.2.2,
              if validT q t ∧ (⟨i, a⟩ : Σ l, V l) ∈ mkCl q t ∧ (⟨j, b⟩ : Σ l, V l) ∈ mkCl q t then (1 : ℝ) else 0) =
            w q * (profPairMult (q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1) j.1 i.1 : ℝ) /
              ((Fintype.card (V j) : ℝ) * (Fintype.card (V i) : ℝ)) := fun q hq => by
          have hsw : (∑ t : V q.1 × V q.2.1 × V q.2.2.1 × V q.2.2.2,
              if validT q t ∧ (⟨i, a⟩ : Σ l, V l) ∈ mkCl q t ∧ (⟨j, b⟩ : Σ l, V l) ∈ mkCl q t then (1 : ℝ) else 0) =
              ∑ t : V q.1 × V q.2.1 × V q.2.2.1 × V q.2.2.2,
              if validT q t ∧ (⟨j, b⟩ : Σ l, V l) ∈ mkCl q t ∧ (⟨i, a⟩ : Σ l, V l) ∈ mkCl q t then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun _ _ => by
              congr 1; exact propext ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩
          rw [hsw, hcnt_cross j i hgt b a q hq]
          have hZ_ne : Z q ≠ 0 := ne_of_gt (hZ_pos q hq)
          have hVi : (Fintype.card (V i) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hVpos i))
          have hVj : (Fintype.card (V j) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hVpos j))
          field_simp [hZ_ne, hVi, hVj]
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_div, hcross j i hgt]
        exact div_self (ne_of_gt (mul_pos (Nat.cast_pos.mpr (hVpos j)) (Nat.cast_pos.mpr (hVpos i))))

set_option maxHeartbeats 4000000 in
/-- **Farkas Reduction from Arbitrary Regular Join Aggregate Demand to $m \in \{2, 3, 4, 5\}$**:
given ANY `k` rescaled part sizes `x : Fin k → ℝ` (`0 ≤ x i ≤ 2`, `∑ x i = R = 1/d_*`) and
internal demands `b : Fin k → ℝ` with `max 0 (x i * (x i - 1) / 2) ≤ b i ≤ (x i)^2 / 4`,
the demand `(x_i x_j, b_i)` lies in the nonnegative span of allowed 4-clique profiles (where part `i`
can be doubled only when `b i > 0` or `x i > 1`)! -/
private theorem aggregate_regular_join_in_cone {k : Nat}
    (x b : Fin k → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx2 : ∀ i, x i ≤ 2)
    (hxsum : ∑ i, x i = (5 + 3 * Real.sqrt 3) / 2)
    (hb_lo0 : ∀ i, 0 ≤ b i)
    (hb_lo1 : ∀ i, x i * (x i - 1) / 2 ≤ b i)
    (hb_hi : ∀ i, b i ≤ x i ^ 2 / 4)
    (canDouble : Fin k → Bool)
    (hcd : ∀ i, b i > 0 → canDouble i = true) :
    let profs : Finset (Fin k × Fin k × Fin k × Fin k) :=
      Finset.univ.filter fun q =>
        q.1.1 ≤ q.2.1.1 ∧ q.2.1.1 ≤ q.2.2.1.1 ∧ q.2.2.1.1 ≤ q.2.2.2.1 ∧
        ∀ i : Fin k,
          (if q.1 = i then 1 else 0) + (if q.2.1 = i then 1 else 0) +
          (if q.2.2.1 = i then 1 else 0) + (if q.2.2.2 = i then 1 else 0) ≤ if canDouble i then 2 else 1
    ∃ w : (Fin k × Fin k × Fin k × Fin k) → ℝ,
      (∀ q ∈ profs, 0 ≤ w q) ∧
      (∀ i j : Fin k, i.1 < j.1 →
        ∑ q ∈ profs, w q * (profPairMult (q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1) i.1 j.1 : ℝ) = x i * x j) ∧
      (∀ i : Fin k,
        ∑ q ∈ profs, w q * (profPairMult (q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1) i.1 i.1 : ℝ) = b i) := by
  classical
  intro profs
  -- Apply `general_conic_farkas` on `E = {p : Fin k × Fin k // p.1.1 ≤ p.2.1}` and `J = profs`!
  let E := { p : Fin k × Fin k // p.1.1 ≤ p.2.1 }
  let A : profs → E → ℝ := fun q e =>
    (profPairMult (q.1.1.1, q.1.2.1.1, q.1.2.2.1.1, q.1.2.2.2.1) e.1.1.1 e.1.2.1 : ℝ)
  let dem : E → ℝ := fun e => if e.1.1 = e.1.2 then b e.1.1 else x e.1.1 * x e.1.2
  rcases general_conic_farkas A dem with ⟨w, hw0, hweq⟩ | ⟨p_sep, hp_cl, hp_neg⟩
  · -- Feasible!
    refine ⟨fun q => if hq : q ∈ profs then w ⟨q, hq⟩ else 0,
      fun q hq => by simp only [hq, ↓reduceDIte]; exact hw0 ⟨q, hq⟩, ?_, ?_⟩
    · intro i j hij
      have h1 := hweq ⟨(i, j), le_of_lt hij⟩
      dsimp only [A, dem] at h1
      have hne : i ≠ j := fun h => Nat.ne_of_lt hij (congr_arg Fin.val h)
      simp only [hne, ↓reduceIte] at h1
      rw [← h1, ← Finset.sum_attach profs]
      refine Finset.sum_congr rfl fun q _ => by simp [q.2]
    · intro i
      have h1 := hweq ⟨(i, i), le_refl _⟩
      dsimp only [A, dem] at h1
      simp only [↓reduceIte] at h1
      rw [← h1, ← Finset.sum_attach profs]
      refine Finset.sum_congr rfl fun q _ => by simp [q.2]
  · -- Contradiction from strictly separating dual `p_sep`!
    exfalso
    -- Extend `p_sep` symmetrically to `W : Fin k → Fin k → ℝ`!
    let W : Fin k → Fin k → ℝ := fun i j =>
      if h : i.1 ≤ j.1 then p_sep ⟨(i, j), h⟩ else p_sep ⟨(j, i), Nat.le_of_not_ge h⟩
    have hW_symm : ∀ i j, W i j = W j i := fun i j => by
      dsimp only [W]
      by_cases h1 : i.1 ≤ j.1
      · by_cases h2 : j.1 ≤ i.1
        · have heq : i = j := Fin.ext (le_antisymm h1 h2); subst heq; simp
        · simp [h1, h2]
      · have h2 : j.1 ≤ i.1 := by omega
        simp [h1, h2]
    -- Translate `hp_cl`: for ANY 4-tuple `(a, b, c, d)` in `Fin k` respecting `canDouble`,
    -- `W a b + W a c + W a d + W b c + W b d + W c d ≥ 0`!
    have hW_cl : ∀ (a b c d : Fin k),
        (∀ i : Fin k,
          (if a = i then 1 else 0) + (if b = i then 1 else 0) +
          (if c = i then 1 else 0) + (if d = i then 1 else 0) ≤ if canDouble i then 2 else 1) →
        0 ≤ W a b + W a c + W a d + W b c + W b d + W c d := by
      intro a b c d hcap
      -- Sort `[a, b, c, d]` by `.1` into `q ∈ profs` and apply `hp_cl`!
      let L := ([a, b, c, d] : List (Fin k)).mergeSort (fun u v => decide (u.1 ≤ v.1))
      have hpermL : L.Perm [a, b, c, d] := List.mergeSort_perm _ _
      have hlenL : L.length = 4 := by rw [hpermL.length_eq]; rfl
      have hsortedB : L.Pairwise (fun u v => decide (u.1 ≤ v.1) = true) :=
        List.pairwise_mergeSort (le := fun u v : Fin k => decide (u.1 ≤ v.1))
          (fun _ _ _ h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
          (fun _ _ => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
      have hsorted : L.Pairwise (fun u v => u.1 ≤ v.1) :=
        hsortedB.imp (fun h => decide_eq_true_eq.mp h)
      rcases List.length_eq_four.mp hlenL with ⟨u0, u1, u2, u3, hLeq⟩
      rw [hLeq] at hpermL hsorted
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true] at hsorted
      rcases hsorted with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23, _⟩
      have hcnt_eq : ∀ i : Fin k,
          (if u0 = i then 1 else 0) + (if u1 = i then 1 else 0) +
          (if u2 = i then 1 else 0) + (if u3 = i then 1 else 0) =
          (if a = i then 1 else 0) + (if b = i then 1 else 0) +
          (if c = i then 1 else 0) + (if d = i then 1 else 0) := fun i => by
        have hc := hpermL.count_eq i
        simp only [List.count_cons, List.count_nil, beq_iff_eq] at hc ⊢; omega
      have hq_mem : (u0, u1, u2, u3) ∈ profs := by
        simp only [profs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨h01, h12, h23, fun i => by rw [hcnt_eq i]; exact hcap i⟩
      have hcl := hp_cl ⟨(u0, u1, u2, u3), hq_mem⟩
      -- Sum over `e : E` of `profPairMult (u0,u1,u2,u3) e.1 e.2 * p_sep e` equals `W u0 u1 + ... + W u2 u3`!
      have hsum_u : ∑ e : E, A ⟨(u0, u1, u2, u3), hq_mem⟩ e * p_sep e =
          W u0 u1 + W u0 u2 + W u0 u3 + W u1 u2 + W u1 u3 + W u2 u3 := by
        dsimp only [A, profPairMult]
        have h6 : ∀ e : E,
            (((if u0.1 == e.1.1.1 && u1.1 == e.1.2.1 then 1 else 0) +
              (if u0.1 == e.1.1.1 && u2.1 == e.1.2.1 then 1 else 0) +
              (if u0.1 == e.1.1.1 && u3.1 == e.1.2.1 then 1 else 0) +
              (if u1.1 == e.1.1.1 && u2.1 == e.1.2.1 then 1 else 0) +
              (if u1.1 == e.1.1.1 && u3.1 == e.1.2.1 then 1 else 0) +
              (if u2.1 == e.1.1.1 && u3.1 == e.1.2.1 then 1 else 0) : Nat) : ℝ) * p_sep e =
            (if e.1 = (u0, u1) then p_sep e else 0) + (if e.1 = (u0, u2) then p_sep e else 0) +
            (if e.1 = (u0, u3) then p_sep e else 0) + (if e.1 = (u1, u2) then p_sep e else 0) +
            (if e.1 = (u1, u3) then p_sep e else 0) + (if e.1 = (u2, u3) then p_sep e else 0) := fun e => by
          have heq : ∀ x y : Fin k, (x.1 == e.1.1.1 && y.1 == e.1.2.1) = true ↔ e.1 = (x, y) := fun x y => by
            simp only [Bool.and_eq_true, beq_iff_eq, Prod.ext_iff, Fin.ext_iff]; tauto
          have hterm : ∀ x y : Fin k,
              (if (x.1 == e.1.1.1 && y.1 == e.1.2.1) = true then (1 : ℝ) else 0) * p_sep e =
              if e.1 = (x, y) then p_sep e else 0 := fun x y => by
            by_cases h : e.1 = (x, y)
            · simp [h]
            · have hb : (x.1 == e.1.1.1 && y.1 == e.1.2.1) = false := Bool.eq_false_iff.mpr fun ht => h ((heq x y).mp ht)
              simp [h, hb]
          push_cast
          simp only [add_mul, hterm]
        simp_rw [h6, Finset.sum_add_distrib]
        have hpick : ∀ (x y : Fin k) (hxy : x.1 ≤ y.1),
            (∑ e : E, if e.1 = (x, y) then p_sep e else 0) = W x y := fun x y hxy => by
          rw [Finset.sum_eq_single (⟨(x, y), hxy⟩ : E)]
          · simp only [↓reduceIte, W, hxy, ↓reduceDIte]
          · intro e _ he; have : e.1 ≠ (x, y) := fun h => he (Subtype.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hpick u0 u1 h01, hpick u0 u2 h02, hpick u0 u3 h03,
            hpick u1 u2 h12, hpick u1 u3 h13, hpick u2 u3 h23]
      -- And `W u0 u1 + ... + W u2 u3 = W a b + ... + W c d` because `[u0, u1, u2, u3] ~ [a, b, c, d]` and `W` is symmetric!
      have hpair_perm : ∀ (L1 L2 : List (Fin k)), L1.Perm L2 →
          ∀ (p1 p2 p3 p4 q1 q2 q3 q4 : Fin k), L1 = [p1, p2, p3, p4] → L2 = [q1, q2, q3, q4] →
          W p1 p2 + W p1 p3 + W p1 p4 + W p2 p3 + W p2 p4 + W p3 p4 =
          W q1 q2 + W q1 q3 + W q1 q4 + W q2 q3 + W q2 q4 + W q3 q4 := by
        intro L1 L2 hp p1 p2 p3 p4 q1 q2 q3 q4 h1 h2
        -- Sum over all ordered pairs `(i, j)` in `L` minus diagonal `∑_{i ∈ L} W i i` equals `2 * sum of 6 pairs`!
        have h2x : ∀ (x1 x2 x3 x4 : Fin k),
            2 * (W x1 x2 + W x1 x3 + W x1 x4 + W x2 x3 + W x2 x4 + W x3 x4) =
            (([x1, x2, x3, x4].map fun u => ([x1, x2, x3, x4].map fun v => W u v).sum).sum) -
            ([x1, x2, x3, x4].map fun u => W u u).sum := fun x1 x2 x3 x4 => by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            hW_symm x2 x1, hW_symm x3 x1, hW_symm x4 x1, hW_symm x3 x2, hW_symm x4 x2, hW_symm x4 x3]
          ring
        have hdiag : (L1.map fun u => W u u).sum = (L2.map fun u => W u u).sum := (hp.map _).sum_eq
        have houter : (L1.map fun u => (L1.map fun v => W u v).sum).sum =
            (L2.map fun u => (L2.map fun v => W u v).sum).sum := by
          have hinner : ∀ u, (L1.map fun v => W u v).sum = (L2.map fun v => W u v).sum := fun u => (hp.map _).sum_eq
          simp_rw [hinner]; exact (hp.map _).sum_eq
        rw [h1, h2] at hdiag houter
        linarith [h2x p1 p2 p3 p4, h2x q1 q2 q3 q4]
      rw [hsum_u] at hcl
      have heqW := hpair_perm [u0, u1, u2, u3] [a, b, c, d] hpermL u0 u1 u2 u3 a b c d rfl rfl
      linarith
    -- Express `hp_neg` in terms of `W`: `∑_{i < j} x i * x j * W i j + ∑ i, b i * W i i < 0`!
    have hneg_W : (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then x i * x j * W i j else 0) +
        ∑ i : Fin k, b i * W i i < 0 := by
      have hsumE : ∑ e : E, dem e * p_sep e =
          (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then x i * x j * W i j else 0) +
          ∑ i : Fin k, b i * W i i := by
        let E1 := (Finset.univ : Finset E).filter (fun e => e.1.1 = e.1.2)
        let E2 := (Finset.univ : Finset E).filter (fun e => e.1.1 ≠ e.1.2)
        have hpart : ∑ e : E, dem e * p_sep e = (∑ e ∈ E2, dem e * p_sep e) + ∑ e ∈ E1, dem e * p_sep e := by
          rw [add_comm, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : E => e.1.1 = e.1.2)]
        rw [hpart]; congr 1
        · rw [Finset.sum_filter, ← Fintype.sum_prod_type (f := fun p : Fin k × Fin k => if p.1.1 < p.2.1 then x p.1 * x p.2 * W p.1 p.2 else 0)]
          have hbij : ∑ p : Fin k × Fin k, (if p.1.1 < p.2.1 then x p.1 * x p.2 * W p.1 p.2 else 0) =
              ∑ e : E, if e.1.1 ≠ e.1.2 then dem e * p_sep e else 0 := by
            symm
            rw [← Finset.sum_filter, ← Finset.sum_filter]
            refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
            · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
              have hle := e.2; have hne := Fin.val_ne_of_ne he; omega
            · intro e1 _ e2 _ h; exact Subtype.ext h
            · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              refine ⟨⟨p, le_of_lt hp⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h => Nat.ne_of_lt hp (congr_arg Fin.val h)
            · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
              dsimp only [dem, W]; simp [he, e.2]
          exact hbij.symm
        · refine Finset.sum_bij (fun e _ => e.1.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro e1 h1 e2 h2 heq
            have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
            exact Subtype.ext (Prod.ext heq (h1'.symm.trans (heq.trans h2')))
          · intro i _; exact ⟨⟨(i, i), le_refl _⟩, by simp [E1], rfl⟩
          · rintro ⟨⟨e1, e2⟩, he_le⟩ he
            have h1 : e1 = e2 := (Finset.mem_filter.mp he).2
            subst h1; dsimp only [dem, W]; simp
      rwa [← hsumE]
    -- Step 1 (Endpoint Convexity): replace each `b i` by `b' i = x i ^ 2 / 4` if `canDouble i ∧ W i i < 0`,
    -- else `max 0 (x i * (x i - 1) / 2)`!
    let isUpper (i : Fin k) : Bool := canDouble i && decide (W i i < 0)
    let b' : Fin k → ℝ := fun i => if isUpper i then x i ^ 2 / 4 else max 0 (x i * (x i - 1) / 2)
    have hneg_b' : (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then x i * x j * W i j else 0) +
        ∑ i : Fin k, b' i * W i i < 0 := by
      have hle : ∑ i : Fin k, b' i * W i i ≤ ∑ i : Fin k, b i * W i i := by
        refine Finset.sum_le_sum fun i _ => ?_
        dsimp only [b', isUpper]
        by_cases hcd_i : canDouble i = true
        · by_cases hW : W i i < 0
          · simp only [hcd_i, hW, decide_true, Bool.and_self, ↓reduceIte]; nlinarith [hb_hi i]
          · simp only [hcd_i, hW, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            have hge : max 0 (x i * (x i - 1) / 2) ≤ b i := max_le (hb_lo0 i) (hb_lo1 i)
            nlinarith
        · have hcf : canDouble i = false := Bool.eq_false_iff.mpr hcd_i
          simp only [hcf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have hb0 : b i = 0 := by
            have hle0 : b i ≤ 0 := by
              by_contra hgt; push Not at hgt
              exact hcd_i (hcd i hgt)
            linarith [hb_lo0 i]
          have hmax0 : max 0 (x i * (x i - 1) / 2) = 0 := max_eq_left (by linarith [hb_lo1 i])
          rw [hb0, hmax0]
      linarith
    -- Step 2 (Split Upper-Endpoint Parts & Collect Independent Parts):
    let D := { i : Fin k // !isUpper i ∧ 1 < x i }
    let U' := { i : Fin k // isUpper i = true ∧ 0 < x i }
    let L := { i : Fin k // !isUpper i ∧ x i ≤ 1 }
    let Ind' := (U' ⊕ U') ⊕ L
    let orig' : (D ⊕ Ind') → Fin k := fun s =>
      match s with
      | Sum.inl ⟨i, _⟩ => i
      | Sum.inr (Sum.inl (Sum.inl ⟨i, _⟩)) => i
      | Sum.inr (Sum.inl (Sum.inr ⟨i, _⟩)) => i
      | Sum.inr (Sum.inr ⟨i, _⟩) => i
    let W2 : (D ⊕ Ind') → (D ⊕ Ind') → ℝ := fun u v => W (orig' u) (orig' v)
    have hW2_symm : ∀ u v, W2 u v = W2 v u := fun u v => hW_symm (orig' u) (orig' v)
    have hcd_D : ∀ a : D, canDouble a.1 = true := fun ⟨i, _, hgt1⟩ =>
      hcd i (by have := hb_lo1 i; nlinarith)
    have hcd_U : ∀ a : U', canDouble a.1 = true := fun ⟨i, hup, _⟩ => by
      dsimp only [isUpper] at hup; simp only [Bool.and_eq_true] at hup; exact hup.1
    -- Every allowed 4-tuple on `D ⊕ Ind'` (doubling only in `D`, at most once in `Ind'`) maps via `orig'`
    -- to an allowed 4-tuple on `Fin k`, so its `W2`-sum is ≥ 0!
    have hW2_cl : ∀ (a b c d : D ⊕ Ind'),
        (∀ u : D, (if a = Sum.inl u then 1 else 0) + (if b = Sum.inl u then 1 else 0) +
          (if c = Sum.inl u then 1 else 0) + (if d = Sum.inl u then 1 else 0) ≤ 2) →
        (∀ j : Ind', (if a = Sum.inr j then 1 else 0) + (if b = Sum.inr j then 1 else 0) +
          (if c = Sum.inr j then 1 else 0) + (if d = Sum.inr j then 1 else 0) ≤ 1) →
        0 ≤ W2 a b + W2 a c + W2 a d + W2 b c + W2 b d + W2 c d := by
      intro a b c d hcapD hcapI
      apply hW_cl (orig' a) (orig' b) (orig' c) (orig' d)
      intro i
      by_cases hup : isUpper i = true
      · by_cases hxp : 0 < x i
        · let u1 : D ⊕ Ind' := Sum.inr (Sum.inl (Sum.inl ⟨i, hup, hxp⟩))
          let u2 : D ⊕ Ind' := Sum.inr (Sum.inl (Sum.inr ⟨i, hup, hxp⟩))
          have hfib : ∀ s : D ⊕ Ind', orig' s = i → s = u1 ∨ s = u2 := by
            rintro (⟨j, hj, _⟩ | ((⟨j, _, _⟩ | ⟨j, _, _⟩) | ⟨j, hj, _⟩)) h
            · dsimp only [orig'] at h; subst h; simp [hup] at hj
            · dsimp only [orig'] at h; subst h; left; rfl
            · dsimp only [orig'] at h; subst h; right; rfl
            · dsimp only [orig'] at h; subst h; simp [hup] at hj
          have hle1 : ∀ s : D ⊕ Ind', (if orig' s = i then (1 : Nat) else 0) ≤
              (if s = u1 then 1 else 0) + (if s = u2 then 1 else 0) := fun s => by
            by_cases h : orig' s = i
            · rcases hfib s h with rfl | rfl <;> simp [h]
            · simp [h]
          have hcd_i : canDouble i = true := hcd_U ⟨i, hup, hxp⟩
          have hc1 := hcapI (Sum.inl (Sum.inl ⟨i, hup, hxp⟩))
          have hc2 := hcapI (Sum.inl (Sum.inr ⟨i, hup, hxp⟩))
          have ha := hle1 a; have hb := hle1 b; have hc := hle1 c; have hd := hle1 d
          dsimp only [u1, u2] at ha hb hc hd
          simp only [hcd_i, ↓reduceIte]; omega
        · have hno : ∀ s : D ⊕ Ind', orig' s ≠ i := by
            rintro (⟨j, hj, _⟩ | ((⟨j, _, hjp⟩ | ⟨j, _, hjp⟩) | ⟨j, hj, _⟩)) h
            · dsimp only [orig'] at h; subst h; simp [hup] at hj
            · dsimp only [orig'] at h; subst h; exact hxp hjp
            · dsimp only [orig'] at h; subst h; exact hxp hjp
            · dsimp only [orig'] at h; subst h; simp [hup] at hj
          simp [hno a, hno b, hno c, hno d]
      · have hnot : (!isUpper i) = true := by simp [Bool.eq_false_iff.mpr hup]
        by_cases hgt : 1 < x i
        · let u0 : D ⊕ Ind' := Sum.inl ⟨i, hnot, hgt⟩
          have hfib : ∀ s : D ⊕ Ind', orig' s = i → s = u0 := by
            rintro (⟨j, _, _⟩ | ((⟨j, hj, _⟩ | ⟨j, hj, _⟩) | ⟨j, _, hjle⟩)) h
            · dsimp only [orig'] at h; subst h; rfl
            · dsimp only [orig'] at h; subst h; exact absurd hj hup
            · dsimp only [orig'] at h; subst h; exact absurd hj hup
            · dsimp only [orig'] at h; subst h; linarith
          have hle1 : ∀ s : D ⊕ Ind', (if orig' s = i then (1 : Nat) else 0) ≤ if s = u0 then 1 else 0 := fun s => by
            by_cases h : orig' s = i
            · simp only [hfib s h, ↓reduceIte]; split_ifs <;> omega
            · simp [h]
          have hcd_i : canDouble i = true := hcd_D ⟨i, hnot, hgt⟩
          have hc0 := hcapD ⟨i, hnot, hgt⟩
          have ha := hle1 a; have hb := hle1 b; have hc := hle1 c; have hd := hle1 d
          dsimp only [u0] at ha hb hc hd
          simp only [hcd_i, ↓reduceIte]; omega
        · have hle : x i ≤ 1 := le_of_not_gt hgt
          let u0 : D ⊕ Ind' := Sum.inr (Sum.inr ⟨i, hnot, hle⟩)
          have hfib : ∀ s : D ⊕ Ind', orig' s = i → s = u0 := by
            rintro (⟨j, _, hjgt⟩ | ((⟨j, hj, _⟩ | ⟨j, hj, _⟩) | ⟨j, _, _⟩)) h
            · dsimp only [orig'] at h; subst h; linarith
            · dsimp only [orig'] at h; subst h; exact absurd hj hup
            · dsimp only [orig'] at h; subst h; exact absurd hj hup
            · dsimp only [orig'] at h; subst h; rfl
          have hle1 : ∀ s : D ⊕ Ind', (if orig' s = i then (1 : Nat) else 0) ≤ if s = u0 then 1 else 0 := fun s => by
            by_cases h : orig' s = i
            · simp only [hfib s h, ↓reduceIte]; split_ifs <;> omega
            · simp [h]
          have hc0 := hcapI (Sum.inr ⟨i, hnot, hle⟩)
          have ha := hle1 a; have hb := hle1 b; have hc := hle1 c; have hd := hle1 d
          dsimp only [u0] at ha hb hc hd
          have hcap_ge : 1 ≤ if canDouble i then 2 else 1 := by split_ifs <;> omega
          omega
    -- Initial independent coordinates `z0 : Ind' → ℝ`
    let z0 : Ind' → ℝ := fun j =>
      match j with
      | Sum.inl (Sum.inl ⟨i, _⟩) => x i / 2
      | Sum.inl (Sum.inr ⟨i, _⟩) => x i / 2
      | Sum.inr ⟨i, _⟩ => x i
    have hz0_bounds : ∀ j : Ind', 0 ≤ z0 j ∧ z0 j ≤ 1 := by
      rintro ((⟨i, _, _⟩ | ⟨i, _, _⟩) | ⟨i, _, hle⟩)
      · dsimp only [z0]; exact ⟨by linarith [hx0 i], by linarith [hx2 i]⟩
      · dsimp only [z0]; exact ⟨by linarith [hx0 i], by linarith [hx2 i]⟩
      · exact ⟨hx0 i, hle⟩
    let wgt0 : (D ⊕ Ind') → ℝ := fun s => match s with | Sum.inl a => x a.1 | Sum.inr j => z0 j
    -- Fiber sum of `wgt0` over `orig' s = i` equals `x i`!
    have hfib_sum : ∀ i : Fin k, ∑ s : D ⊕ Ind', (if orig' s = i then wgt0 s else 0) = x i := by
      intro i
      by_cases hup : isUpper i = true
      · by_cases hxp : 0 < x i
        · let u1 : D ⊕ Ind' := Sum.inr (Sum.inl (Sum.inl ⟨i, hup, hxp⟩))
          let u2 : D ⊕ Ind' := Sum.inr (Sum.inl (Sum.inr ⟨i, hup, hxp⟩))
          have hne12 : u1 ≠ u2 := fun h => by dsimp only [u1, u2] at h; cases h
          have hsupp : ∀ s : D ⊕ Ind', s ∉ ({u1, u2} : Finset (D ⊕ Ind')) → (if orig' s = i then wgt0 s else 0) = 0 := by
            intro s hs
            split_ifs with h
            · exfalso; apply hs; simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases s with ⟨j, hj, _⟩ | ((⟨j, _, _⟩ | ⟨j, _, _⟩) | ⟨j, hj, _⟩)
              · dsimp only [orig'] at h; subst h; simp [hup] at hj
              · dsimp only [orig'] at h; subst h; left; rfl
              · dsimp only [orig'] at h; subst h; right; rfl
              · dsimp only [orig'] at h; subst h; simp [hup] at hj
            · rfl
          rw [← Finset.sum_subset (Finset.subset_univ {u1, u2}) (fun s _ hs => hsupp s hs),
              Finset.sum_pair hne12]
          simp [u1, u2, orig', wgt0, z0]
        · have hx0' : x i = 0 := le_antisymm (le_of_not_gt hxp) (hx0 i)
          rw [hx0']
          refine Finset.sum_eq_zero fun s _ => ?_
          split_ifs with h
          · rcases s with ⟨j, hj, _⟩ | ((⟨j, _, hjp⟩ | ⟨j, _, hjp⟩) | ⟨j, hj, _⟩)
            · dsimp only [orig'] at h; subst h; simp [hup] at hj
            · dsimp only [orig'] at h; subst h; linarith
            · dsimp only [orig'] at h; subst h; linarith
            · dsimp only [orig'] at h; subst h; simp [hup] at hj
          · rfl
      · have hnot : (!isUpper i) = true := by simp [Bool.eq_false_iff.mpr hup]
        by_cases hgt : 1 < x i
        · rw [Finset.sum_eq_single (Sum.inl ⟨i, hnot, hgt⟩ : D ⊕ Ind')]
          · simp [orig', wgt0]
          · intro s _ hs; split_ifs with h
            · exfalso; apply hs
              rcases s with ⟨j, _, _⟩ | ((⟨j, hj, _⟩ | ⟨j, hj, _⟩) | ⟨j, _, hjle⟩)
              · dsimp only [orig'] at h; subst h; rfl
              · dsimp only [orig'] at h; subst h; exact absurd hj hup
              · dsimp only [orig'] at h; subst h; exact absurd hj hup
              · dsimp only [orig'] at h; subst h; linarith
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hle : x i ≤ 1 := le_of_not_gt hgt
          rw [Finset.sum_eq_single (Sum.inr (Sum.inr ⟨i, hnot, hle⟩) : D ⊕ Ind')]
          · simp [orig', wgt0, z0]
          · intro s _ hs; split_ifs with h
            · exfalso; apply hs
              rcases s with ⟨j, _, hjgt⟩ | ((⟨j, hj, _⟩ | ⟨j, hj, _⟩) | ⟨j, _, _⟩)
              · dsimp only [orig'] at h; subst h; linarith
              · dsimp only [orig'] at h; subst h; exact absurd hj hup
              · dsimp only [orig'] at h; subst h; exact absurd hj hup
              · dsimp only [orig'] at h; subst h; rfl
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
    let Z_tot : ℝ := ∑ j : Ind', z0 j
    have hsum_tot : (∑ a : D, x a.1) + Z_tot = (5 + 3 * Real.sqrt 3) / 2 := by
      have h1 : (∑ a : D, x a.1) + Z_tot = ∑ s : D ⊕ Ind', wgt0 s := by
        rw [Fintype.sum_sum_type]
      rw [h1, ← hxsum]
      trans (∑ i : Fin k, ∑ s : D ⊕ Ind', if orig' s = i then wgt0 s else 0)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_eq_single (orig' s)]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      · exact Finset.sum_congr rfl fun i _ => hfib_sum i
    -- Quadratic functional on `z : Ind' → ℝ` and fixed doubled-part contribution `baseD`
    let baseD : ℝ :=
      (1 / 2) * (∑ a1 : D, ∑ a2 : D, if a1 ≠ a2 then x a1.1 * x a2.1 * W2 (Sum.inl a1) (Sum.inl a2) else 0) +
      ∑ a : D, (x a.1 * (x a.1 - 1) / 2) * W2 (Sum.inl a) (Sum.inl a)
    let F : (Ind' → ℝ) → ℝ := fun z =>
      (1 / 2) * (∑ j1 : Ind', ∑ j2 : Ind', if j1 ≠ j2 then z j1 * z j2 * W2 (Sum.inr j1) (Sum.inr j2) else 0) +
      ∑ a : D, ∑ j : Ind', x a.1 * z j * W2 (Sum.inl a) (Sum.inr j)
    have hF_z0_eq : baseD + F z0 =
        (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then x i * x j * W i j else 0) +
        ∑ i : Fin k, b' i * W i i := by
      -- First: `baseD + F z0 = (1/2) * ∑_{s1 ≠ s2} wgt0 s1 * wgt0 s2 * W2 s1 s2 + ∑_{a : D} (x a*(x a - 1)/2) * W a a`!
      have htot_split : baseD + F z0 =
          (1 / 2) * (∑ s1 : D ⊕ Ind', ∑ s2 : D ⊕ Ind', if s1 ≠ s2 then wgt0 s1 * wgt0 s2 * W2 s1 s2 else 0) +
          ∑ a : D, (x a.1 * (x a.1 - 1) / 2) * W a.1 a.1 := by
        have hsum4 : ∑ s1 : D ⊕ Ind', ∑ s2 : D ⊕ Ind', (if s1 ≠ s2 then wgt0 s1 * wgt0 s2 * W2 s1 s2 else 0) =
            (∑ a1 : D, ∑ a2 : D, if a1 ≠ a2 then x a1.1 * x a2.1 * W2 (Sum.inl a1) (Sum.inl a2) else 0) +
            (∑ a : D, ∑ j : Ind', x a.1 * z0 j * W2 (Sum.inl a) (Sum.inr j)) +
            (∑ j : Ind', ∑ a : D, z0 j * x a.1 * W2 (Sum.inr j) (Sum.inl a)) +
            (∑ j1 : Ind', ∑ j2 : Ind', if j1 ≠ j2 then z0 j1 * z0 j2 * W2 (Sum.inr j1) (Sum.inr j2) else 0) := by
          rw [Fintype.sum_sum_type]; simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
          simp only [wgt0, Sum.inl.injEq, Sum.inr.injEq, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
          ring
        have hsym_cross : ∑ j : Ind', ∑ a : D, z0 j * x a.1 * W2 (Sum.inr j) (Sum.inl a) =
            ∑ a : D, ∑ j : Ind', x a.1 * z0 j * W2 (Sum.inl a) (Sum.inr j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hW2_symm (Sum.inr j) (Sum.inl a)]; ring
        rw [hsum4, hsym_cross]
        dsimp only [baseD, F, W2, orig']; ring
      -- Second: group `(s1, s2)` by `(orig' s1, orig' s2)`!
      have hgroup : ∑ s1 : D ⊕ Ind', ∑ s2 : D ⊕ Ind', (if s1 ≠ s2 then wgt0 s1 * wgt0 s2 * W2 s1 s2 else 0) =
          (∑ i : Fin k, ∑ j : Fin k, if i ≠ j then x i * x j * W i j else 0) +
          ∑ i : Fin k, if isUpper i then (x i ^ 2 / 2) * W i i else 0 := by
        have hpart : ∑ s1 : D ⊕ Ind', ∑ s2 : D ⊕ Ind', (if s1 ≠ s2 then wgt0 s1 * wgt0 s2 * W2 s1 s2 else 0) =
            (∑ s1 : D ⊕ Ind', ∑ s2 : D ⊕ Ind', if orig' s1 ≠ orig' s2 then wgt0 s1 * wgt0 s2 * W2 s1 s2 else 0) +
            (∑ s1 : D ⊕ Ind', ∑ s2 : D ⊕ Ind', if s1 ≠ s2 ∧ orig' s1 = orig' s2 then wgt0 s1 * wgt0 s2 * W2 s1 s2 else 0) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun s2 _ => ?_
          by_cases h1 : s1 = s2
          · subst h1; simp
          · by_cases h2 : orig' s1 = orig' s2 <;> simp [h1, h2]
        rw [hpart]; congr 1
        · trans (∑ i : Fin k, ∑ j : Fin k, if i ≠ j then
              (∑ s1 : D ⊕ Ind', if orig' s1 = i then wgt0 s1 else 0) *
              (∑ s2 : D ⊕ Ind', if orig' s2 = j then wgt0 s2 else 0) * W i j else 0)
          · have hexp : ∀ i j : Fin k, (if i ≠ j then
                (∑ s1 : D ⊕ Ind', if orig' s1 = i then wgt0 s1 else 0) *
                (∑ s2 : D ⊕ Ind', if orig' s2 = j then wgt0 s2 else 0) * W i j else 0) =
                ∑ s1 : D ⊕ Ind', ∑ s2 : D ⊕ Ind',
                  if orig' s1 = i ∧ orig' s2 = j ∧ i ≠ j then wgt0 s1 * wgt0 s2 * W2 s1 s2 else 0 := fun i j => by
              by_cases hij : i = j
              · simp [hij]
              · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, and_true]
                rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun s1 _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun s2 _ => ?_
                by_cases h1 : orig' s1 = i <;> by_cases h2 : orig' s2 = j <;>
                  simp [h1, h2, W2]
            simp_rw [hexp]
            have hsw : ∑ i : Fin k, ∑ j : Fin k, ∑ s1 : D ⊕ Ind', ∑ s2 : D ⊕ Ind',
                  (if orig' s1 = i ∧ orig' s2 = j ∧ i ≠ j then wgt0 s1 * wgt0 s2 * W2 s1 s2 else 0) =
                ∑ s1 : D ⊕ Ind', ∑ s2 : D ⊕ Ind', ∑ i : Fin k, ∑ j : Fin k,
                  (if orig' s1 = i ∧ orig' s2 = j ∧ i ≠ j then wgt0 s1 * wgt0 s2 * W2 s1 s2 else 0) := by
              calc ∑ i : Fin k, ∑ j : Fin k, ∑ s1 : D ⊕ Ind', ∑ s2 : D ⊕ Ind', _
                  = ∑ i : Fin k, ∑ s1 : D ⊕ Ind', ∑ j : Fin k, ∑ s2 : D ⊕ Ind', _ :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ s1 : D ⊕ Ind', ∑ i : Fin k, ∑ j : Fin k, ∑ s2 : D ⊕ Ind', _ := Finset.sum_comm
                _ = ∑ s1 : D ⊕ Ind', ∑ i : Fin k, ∑ s2 : D ⊕ Ind', ∑ j : Fin k, _ :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ s1 : D ⊕ Ind', ∑ s2 : D ⊕ Ind', ∑ i : Fin k, ∑ j : Fin k, _ :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            rw [hsw]; symm
            refine Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun s2 _ => ?_
            rw [Finset.sum_eq_single (orig' s1)]
            · rw [Finset.sum_eq_single (orig' s2)]
              · simp
              · intro j _ hj; simp [Ne.symm hj]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro i _ hi; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hi]
            · intro h; exact absurd (Finset.mem_univ _) h
          · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [hfib_sum]
        · trans (∑ i : Fin k, ∑ s1 : D ⊕ Ind', ∑ s2 : D ⊕ Ind',
              if s1 ≠ s2 ∧ orig' s1 = i ∧ orig' s2 = i then wgt0 s1 * wgt0 s2 * W i i else 0)
          · trans (∑ s1 : D ⊕ Ind', ∑ s2 : D ⊕ Ind', ∑ i : Fin k,
                if s1 ≠ s2 ∧ orig' s1 = i ∧ orig' s2 = i then wgt0 s1 * wgt0 s2 * W i i else 0)
            · refine Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun s2 _ => ?_
              rw [Finset.sum_eq_single (orig' s1)]
              · by_cases h1 : s1 = s2
                · simp [h1]
                · by_cases h2 : orig' s1 = orig' s2
                  · simp [h1, h2, W2]
                  · simp [h1, h2, Ne.symm h2]
              · intro i _ hi; simp [Ne.symm hi]
              · intro h; exact absurd (Finset.mem_univ _) h
            · calc ∑ s1 : D ⊕ Ind', ∑ s2 : D ⊕ Ind', ∑ i : Fin k, _
                  = ∑ s1 : D ⊕ Ind', ∑ i : Fin k, ∑ s2 : D ⊕ Ind', _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ i : Fin k, ∑ s1 : D ⊕ Ind', ∑ s2 : D ⊕ Ind', _ := Finset.sum_comm
          · refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hup : isUpper i = true
            · simp only [hup, ↓reduceIte]
              by_cases hxp : 0 < x i
              · let u1 : D ⊕ Ind' := Sum.inr (Sum.inl (Sum.inl ⟨i, hup, hxp⟩))
                let u2 : D ⊕ Ind' := Sum.inr (Sum.inl (Sum.inr ⟨i, hup, hxp⟩))
                have hne12 : u1 ≠ u2 := fun h => by dsimp only [u1, u2] at h; cases h
                have hfib : ∀ s : D ⊕ Ind', orig' s = i → s = u1 ∨ s = u2 := by
                  rintro (⟨j, hj, _⟩ | ((⟨j, _, _⟩ | ⟨j, _, _⟩) | ⟨j, hj, _⟩)) h
                  · dsimp only [orig'] at h; subst h; simp [hup] at hj
                  · dsimp only [orig'] at h; subst h; left; rfl
                  · dsimp only [orig'] at h; subst h; right; rfl
                  · dsimp only [orig'] at h; subst h; simp [hup] at hj
                have hsupp1 : ∀ s1 : D ⊕ Ind', s1 ∉ ({u1, u2} : Finset _) →
                    ∑ s2 : D ⊕ Ind', (if s1 ≠ s2 ∧ orig' s1 = i ∧ orig' s2 = i then wgt0 s1 * wgt0 s2 * W i i else 0) = 0 := by
                  intro s1 hs1; refine Finset.sum_eq_zero fun s2 _ => ?_
                  split_ifs with h
                  · exfalso; apply hs1; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hfib s1 h.2.1
                  · rfl
                rw [← Finset.sum_subset (Finset.subset_univ {u1, u2}) (fun s1 _ hs1 => hsupp1 s1 hs1),
                    Finset.sum_pair hne12]
                have hrow1 : ∑ s2 : D ⊕ Ind', (if u1 ≠ s2 ∧ orig' u1 = i ∧ orig' s2 = i then wgt0 u1 * wgt0 s2 * W i i else 0) =
                    (x i / 2) * (x i / 2) * W i i := by
                  rw [Finset.sum_eq_single u2]
                  · simp [hne12, u1, u2, orig', wgt0, z0]
                  · intro s2 _ hs2; split_ifs with h
                    · exfalso; rcases hfib s2 h.2.2 with rfl | rfl
                      · exact h.1 rfl
                      · exact hs2 rfl
                    · rfl
                  · intro h; exact absurd (Finset.mem_univ _) h
                have hrow2 : ∑ s2 : D ⊕ Ind', (if u2 ≠ s2 ∧ orig' u2 = i ∧ orig' s2 = i then wgt0 u2 * wgt0 s2 * W i i else 0) =
                    (x i / 2) * (x i / 2) * W i i := by
                  rw [Finset.sum_eq_single u1]
                  · simp [hne12.symm, u1, u2, orig', wgt0, z0]
                  · intro s2 _ hs2; split_ifs with h
                    · exfalso; rcases hfib s2 h.2.2 with rfl | rfl
                      · exact hs2 rfl
                      · exact h.1 rfl
                    · rfl
                  · intro h; exact absurd (Finset.mem_univ _) h
                rw [hrow1, hrow2]; ring
              · have hx0' : x i = 0 := le_antisymm (le_of_not_gt hxp) (hx0 i)
                rw [hx0']; simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_mul]
                refine Finset.sum_eq_zero fun s1 _ => Finset.sum_eq_zero fun s2 _ => ?_
                split_ifs with h
                · rcases s1 with ⟨j, hj, _⟩ | ((⟨j, _, hjp⟩ | ⟨j, _, hjp⟩) | ⟨j, hj, _⟩)
                  · dsimp only [orig'] at h; rw [h.2.1] at hj; simp [hup] at hj
                  · dsimp only [orig'] at h; rw [h.2.1] at hjp; linarith
                  · dsimp only [orig'] at h; rw [h.2.1] at hjp; linarith
                  · dsimp only [orig'] at h; rw [h.2.1] at hj; simp [hup] at hj
                · rfl
            · simp only [Bool.eq_false_iff.mpr hup, Bool.false_eq_true, ↓reduceIte]
              refine Finset.sum_eq_zero fun s1 _ => Finset.sum_eq_zero fun s2 _ => ?_
              split_ifs with h
              · exfalso; apply h.1
                rcases s1 with ⟨j1, _, hj1⟩ | ((⟨j1, hj1, _⟩ | ⟨j1, hj1, _⟩) | ⟨j1, _, hj1⟩) <;>
                rcases s2 with ⟨j2, _, hj2⟩ | ((⟨j2, hj2, _⟩ | ⟨j2, hj2, _⟩) | ⟨j2, _, hj2⟩) <;>
                dsimp only [orig'] at h
                all_goals (try (rw [h.2.1] at hj1; exact absurd hj1 hup))
                all_goals (try (rw [h.2.2] at hj2; exact absurd hj2 hup))
                all_goals (try (rw [h.2.1] at hj1; rw [h.2.2] at hj2; linarith))
                all_goals (have : j1 = j2 := h.2.1.trans h.2.2.symm; subst this; rfl)
              · rfl
      -- Third: `(1/2) * ∑_{i ≠ j} x i * x j * W i j = ∑_{i < j} x i * x j * W i j`!
      have hhalf_lt : (1 / 2 : ℝ) * (∑ i : Fin k, ∑ j : Fin k, if i ≠ j then x i * x j * W i j else 0) =
          ∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then x i * x j * W i j else 0 := by
        have h2 : ∑ i : Fin k, ∑ j : Fin k, (if i ≠ j then x i * x j * W i j else 0) =
            (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then x i * x j * W i j else 0) +
            (∑ i : Fin k, ∑ j : Fin k, if j.1 < i.1 then x i * x j * W i j else 0) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases h1 : i.1 < j.1
          · have hne : i ≠ j := fun h => Nat.ne_of_lt h1 (congr_arg Fin.val h)
            have h2 : ¬ j.1 < i.1 := by omega
            simp [hne, h1, h2]
          · by_cases h2 : j.1 < i.1
            · have hne : i ≠ j := fun h => Nat.ne_of_lt h2 (congr_arg Fin.val h.symm)
              simp [hne, h1, h2]
            · have heq : i = j := Fin.ext (by omega)
              subst heq
              simp only [ne_eq, not_true_eq_false, lt_irrefl, ↓reduceIte, add_zero]
        have hsw : ∑ i : Fin k, ∑ j : Fin k, (if j.1 < i.1 then x i * x j * W i j else 0) =
            ∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 then x i * x j * W i j else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hW_symm j i]; split_ifs <;> ring
        rw [h2, hsw]; ring
      -- Fourth: combine `D` sum + `isUpper` sum into `∑ i, b' i * W i i`!
      have hb'_eq : (1 / 2) * (∑ i : Fin k, if isUpper i then (x i ^ 2 / 2) * W i i else 0) +
          ∑ a : D, (x a.1 * (x a.1 - 1) / 2) * W a.1 a.1 = ∑ i : Fin k, b' i * W i i := by
        have hD_sum : ∑ a : D, (x a.1 * (x a.1 - 1) / 2) * W a.1 a.1 =
            ∑ i : Fin k, if !isUpper i ∧ 1 < x i then (x i * (x i - 1) / 2) * W i i else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun a _ => a.1) (fun a _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact a.2)
            (fun a1 _ a2 _ h => Subtype.ext h) (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hD_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [b']
        by_cases hup : isUpper i = true
        · simp only [hup, Bool.not_true, Bool.false_eq_true, false_and, ↓reduceIte]; ring
        · have hupf : isUpper i = false := Bool.eq_false_iff.mpr hup
          by_cases hgt : 1 < x i
          · simp only [hupf, Bool.false_eq_true, Bool.not_false, hgt, true_and, ↓reduceIte, mul_zero, zero_add]
            rw [max_eq_right (by nlinarith : (0 : ℝ) ≤ x i * (x i - 1) / 2)]
          · simp only [hupf, Bool.false_eq_true, Bool.not_false, hgt, and_false, ↓reduceIte, mul_zero, add_zero]
            have hle : x i ≤ 1 := le_of_not_gt hgt
            rw [max_eq_left (by nlinarith [hx0 i] : x i * (x i - 1) / 2 ≤ 0), zero_mul]
      rw [htot_split, hgroup, mul_add, hhalf_lt, add_assoc, hb'_eq]
    -- Step 3 (Compact Minimization on `S_z`):
    have hcont_sum : ∀ {α : Type} [DecidableEq α] (s : Finset α) (g : α → (Ind' → ℝ) → ℝ),
        (∀ a ∈ s, Continuous (g a)) → Continuous (fun z => ∑ a ∈ s, g a z) := fun s g hg => by
      induction s using Finset.induction with
      | empty => simp [continuous_const]
      | @insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hg a (Finset.mem_insert_self _ _)).add (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))
    let S_z : Set (Ind' → ℝ) := { z | (∀ j, 0 ≤ z j ∧ z j ≤ 1) ∧ ∑ j : Ind', z j = Z_tot }
    have hz0_mem : z0 ∈ S_z := ⟨hz0_bounds, rfl⟩
    have hS_comp : IsCompact S_z := by
      have hbox : IsCompact (Set.univ.pi fun _ : Ind' => Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      have hcl : IsClosed { z : Ind' → ℝ | ∑ j : Ind', z j = Z_tot } :=
        isClosed_eq (hcont_sum Finset.univ (fun j z => z j) fun j _ => continuous_apply j) continuous_const
      convert hbox.inter_right hcl using 1
      ext z; simp [S_z, Set.mem_Icc, Pi.le_def, forall_and]
    have hF_cont : Continuous F := by
      dsimp only [F]
      refine Continuous.add (continuous_const.mul (hcont_sum Finset.univ _ fun j1 _ =>
        hcont_sum Finset.univ _ fun j2 _ => ?_))
        (hcont_sum Finset.univ (fun a z => ∑ j : Ind', x a.1 * z j * W2 (Sum.inl a) (Sum.inr j)) fun a _ =>
          hcont_sum Finset.univ (fun j z => x a.1 * z j * W2 (Sum.inl a) (Sum.inr j)) fun j _ =>
            ((continuous_const.mul (continuous_apply j)).mul continuous_const))
      by_cases h : j1 ≠ j2
      · simp_rw [eq_true h, ite_true]
        exact ((continuous_apply j1).mul (continuous_apply j2)).mul continuous_const
      · simp_rw [eq_false h, ite_false]; exact continuous_const
    rcases hS_comp.exists_isMinOn ⟨z0, hz0_mem⟩ hF_cont.continuousOn with ⟨z_min, hz_min_mem, hz_min_le⟩
    -- Minimize the number of strictly interior coordinates among all global minimizers!
    let intCnt (z : Ind' → ℝ) : Nat :=
      (Finset.univ.filter fun j : Ind' => 0 < z j ∧ z j < 1).card
    have hex_min : ∃ c : Nat, ∃ z ∈ S_z, F z = F z_min ∧ intCnt z = c :=
      ⟨intCnt z_min, z_min, hz_min_mem, rfl, rfl⟩
    let c_opt : Nat := Nat.find hex_min
    rcases Nat.find_spec hex_min with ⟨zS, hzS_mem, hzS_val, hzS_cnt⟩
    have hzS_min : ∀ z ∈ S_z, F zS ≤ F z := fun z hz => by rw [hzS_val]; exact hz_min_le hz
    -- Key Property: for any two distinct interior coordinates `j1 ≠ j2`, `W2 (inr j1) (inr j2) < 0`!
    have hneg_int : ∀ j1 j2 : Ind', j1 ≠ j2 →
        0 < zS j1 → zS j1 < 1 → 0 < zS j2 → zS j2 < 1 →
        W2 (Sum.inr j1) (Sum.inr j2) < 0 := by
      intro j1 j2 hne hj1_lo hj1_hi hj2_lo hj2_hi
      by_contra hge; push Not at hge
      -- Perturb `(zS j1, zS j2) ↦ (zS j1 + t, zS j2 - t)` and compute `F (zPert t) - F zS`!
      let zPert (t : ℝ) : Ind' → ℝ := fun j => if j = j1 then zS j + t else if j = j2 then zS j - t else zS j
      let Llin : ℝ :=
        (∑ j : Ind', if j ≠ j1 ∧ j ≠ j2 then zS j * (W2 (Sum.inr j1) (Sum.inr j) - W2 (Sum.inr j2) (Sum.inr j)) else 0) +
        (zS j2 - zS j1) * W2 (Sum.inr j1) (Sum.inr j2) +
        ∑ a : D, x a.1 * (W2 (Sum.inl a) (Sum.inr j1) - W2 (Sum.inl a) (Sum.inr j2))
      have hF_diff : ∀ t : ℝ, F (zPert t) = F zS + Llin * t - W2 (Sum.inr j1) (Sum.inr j2) * t ^ 2 := fun t => by
        dsimp only [F, Llin]
        have hcross_diff : (∑ a : D, ∑ j : Ind', x a.1 * zPert t j * W2 (Sum.inl a) (Sum.inr j)) -
            (∑ a : D, ∑ j : Ind', x a.1 * zS j * W2 (Sum.inl a) (Sum.inr j)) =
            (∑ a : D, x a.1 * (W2 (Sum.inl a) (Sum.inr j1) - W2 (Sum.inl a) (Sum.inr j2))) * t := by
          rw [← Finset.sum_sub_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ j : Ind', x a.1 * zPert t j * W2 (Sum.inl a) (Sum.inr j) -
              x a.1 * zS j * W2 (Sum.inl a) (Sum.inr j) =
              (if j = j1 then x a.1 * W2 (Sum.inl a) (Sum.inr j1) * t else 0) +
              (if j = j2 then -(x a.1 * W2 (Sum.inl a) (Sum.inr j2) * t) else 0) := fun j => by
            dsimp only [zPert]
            by_cases h1 : j = j1
            · subst h1; simp [hne]; ring
            · by_cases h2 : j = j2
              · subst h2; simp [h1]; ring
              · simp [h1, h2]
          simp_rw [hterm, Finset.sum_add_distrib]; simp; ring
        have hquad_diff : (∑ u : Ind', ∑ v : Ind', if u ≠ v then zPert t u * zPert t v * W2 (Sum.inr u) (Sum.inr v) else 0) -
            (∑ u : Ind', ∑ v : Ind', if u ≠ v then zS u * zS v * W2 (Sum.inr u) (Sum.inr v) else 0) =
            2 * ((∑ j : Ind', if j ≠ j1 ∧ j ≠ j2 then zS j * (W2 (Sum.inr j1) (Sum.inr j) - W2 (Sum.inr j2) (Sum.inr j)) else 0) +
                 (zS j2 - zS j1) * W2 (Sum.inr j1) (Sum.inr j2)) * t -
            2 * W2 (Sum.inr j1) (Sum.inr j2) * t ^ 2 := by
          let δ : Ind' → ℝ := fun j => if j = j1 then t else if j = j2 then -t else 0
          have hzP : ∀ j, zPert t j = zS j + δ j := fun j => by
            dsimp only [zPert, δ]; split_ifs <;> ring
          simp_rw [hzP, ← Finset.sum_sub_distrib]
          have hsplit : ∀ u v : Ind',
              (if u ≠ v then (zS u + δ u) * (zS v + δ v) * W2 (Sum.inr u) (Sum.inr v) else 0) -
              (if u ≠ v then zS u * zS v * W2 (Sum.inr u) (Sum.inr v) else 0) =
              (if u ≠ v then δ u * zS v * W2 (Sum.inr u) (Sum.inr v) else 0) +
              (if u ≠ v then zS u * δ v * W2 (Sum.inr u) (Sum.inr v) else 0) +
              (if u ≠ v then δ u * δ v * W2 (Sum.inr u) (Sum.inr v) else 0) := fun u v => by
            split_ifs <;> ring
          simp_rw [hsplit, Finset.sum_add_distrib]
          have hsym12 : (∑ u : Ind', ∑ v : Ind', if u ≠ v then zS u * δ v * W2 (Sum.inr u) (Sum.inr v) else 0) =
              ∑ u : Ind', ∑ v : Ind', if u ≠ v then δ u * zS v * W2 (Sum.inr u) (Sum.inr v) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            by_cases h : u = v
            · subst h; simp
            · have h' : v ≠ u := Ne.symm h
              simp only [h, h', ne_eq, not_false_eq_true, ↓reduceIte, hW2_symm (Sum.inr v) (Sum.inr u)]; ring
          have hlin1 : (∑ u : Ind', ∑ v : Ind', if u ≠ v then δ u * zS v * W2 (Sum.inr u) (Sum.inr v) else 0) =
              ((∑ j : Ind', if j ≠ j1 ∧ j ≠ j2 then zS j * (W2 (Sum.inr j1) (Sum.inr j) - W2 (Sum.inr j2) (Sum.inr j)) else 0) +
               (zS j2 - zS j1) * W2 (Sum.inr j1) (Sum.inr j2)) * t := by
            have hsupp : ∀ u : Ind', u ∉ ({j1, j2} : Finset Ind') →
                (∑ v : Ind', if u ≠ v then δ u * zS v * W2 (Sum.inr u) (Sum.inr v) else 0) = 0 := fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
              exact Finset.sum_eq_zero fun v _ => by simp [δ, hu.1, hu.2]
            rw [← Finset.sum_subset (Finset.subset_univ {j1, j2}) (fun u _ hu => hsupp u hu),
                Finset.sum_pair hne]
            have h1 : (∑ v : Ind', if j1 ≠ v then δ j1 * zS v * W2 (Sum.inr j1) (Sum.inr v) else 0) =
                (∑ j : Ind', if j ≠ j1 ∧ j ≠ j2 then zS j * W2 (Sum.inr j1) (Sum.inr j) * t else 0) +
                zS j2 * W2 (Sum.inr j1) (Sum.inr j2) * t := by
              have ha := (Finset.add_sum_erase Finset.univ (fun v : Ind' =>
                if j1 ≠ v then δ j1 * zS v * W2 (Sum.inr j1) (Sum.inr v) else 0) (Finset.mem_univ j2)).symm
              rw [ha, add_comm]; congr 1
              · have hf : Finset.univ.filter (fun j : Ind' => j ≠ j1 ∧ j ≠ j2) = (Finset.univ.erase j2).filter (fun j => j1 ≠ j) := by
                  ext j; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, ne_eq]; tauto
                symm; rw [← Finset.sum_filter, hf, Finset.sum_filter]
                refine Finset.sum_congr rfl fun v _ => by (split_ifs <;> simp [δ]); ring
              · simp [hne, δ]; ring
            have h2 : (∑ v : Ind', if j2 ≠ v then δ j2 * zS v * W2 (Sum.inr j2) (Sum.inr v) else 0) =
                (∑ j : Ind', if j ≠ j1 ∧ j ≠ j2 then -(zS j * W2 (Sum.inr j2) (Sum.inr j) * t) else 0) -
                zS j1 * W2 (Sum.inr j1) (Sum.inr j2) * t := by
              have ha := (Finset.add_sum_erase Finset.univ (fun v : Ind' =>
                if j2 ≠ v then δ j2 * zS v * W2 (Sum.inr j2) (Sum.inr v) else 0) (Finset.mem_univ j1)).symm
              rw [ha, add_comm]
              have hterm1 : (if j2 ≠ j1 then δ j2 * zS j1 * W2 (Sum.inr j2) (Sum.inr j1) else 0) =
                  -(zS j1 * W2 (Sum.inr j1) (Sum.inr j2) * t) := by
                simp only [hne.symm, ne_eq, not_false_eq_true, ↓reduceIte, δ, hW2_symm (Sum.inr j2) (Sum.inr j1)]; ring
              rw [hterm1, ← sub_eq_add_neg]; congr 1
              have hf : Finset.univ.filter (fun j : Ind' => j ≠ j1 ∧ j ≠ j2) = (Finset.univ.erase j1).filter (fun j => j2 ≠ j) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, ne_eq]; tauto
              symm; rw [← Finset.sum_filter, hf, Finset.sum_filter]
              refine Finset.sum_congr rfl fun v _ => by (split_ifs <;> simp [δ, hne.symm]); ring
            rw [h1, h2]
            have hcomb : (∑ j : Ind', if j ≠ j1 ∧ j ≠ j2 then zS j * W2 (Sum.inr j1) (Sum.inr j) * t else 0) +
                (∑ j : Ind', if j ≠ j1 ∧ j ≠ j2 then -(zS j * W2 (Sum.inr j2) (Sum.inr j) * t) else 0) =
                (∑ j : Ind', if j ≠ j1 ∧ j ≠ j2 then zS j * (W2 (Sum.inr j1) (Sum.inr j) - W2 (Sum.inr j2) (Sum.inr j)) else 0) * t := by
              rw [← Finset.sum_add_distrib, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
            linarith
          have hdd : (∑ u : Ind', ∑ v : Ind', if u ≠ v then δ u * δ v * W2 (Sum.inr u) (Sum.inr v) else 0) =
              -(2 * W2 (Sum.inr j1) (Sum.inr j2) * t ^ 2) := by
            have hsupp : ∀ u : Ind', u ∉ ({j1, j2} : Finset Ind') →
                (∑ v : Ind', if u ≠ v then δ u * δ v * W2 (Sum.inr u) (Sum.inr v) else 0) = 0 := fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
              exact Finset.sum_eq_zero fun v _ => by simp [δ, hu.1, hu.2]
            rw [← Finset.sum_subset (Finset.subset_univ {j1, j2}) (fun u _ hu => hsupp u hu),
                Finset.sum_pair hne]
            have r1 : (∑ v : Ind', if j1 ≠ v then δ j1 * δ v * W2 (Sum.inr j1) (Sum.inr v) else 0) =
                -(W2 (Sum.inr j1) (Sum.inr j2) * t ^ 2) := by
              rw [Finset.sum_eq_single j2]
              · simp [hne, hne.symm, δ]; ring
              · intro v _ hv; by_cases hv1 : v = j1 <;> simp [hv, hv1, δ]
              · intro h; exact absurd (Finset.mem_univ _) h
            have r2 : (∑ v : Ind', if j2 ≠ v then δ j2 * δ v * W2 (Sum.inr j2) (Sum.inr v) else 0) =
                -(W2 (Sum.inr j1) (Sum.inr j2) * t ^ 2) := by
              rw [Finset.sum_eq_single j1]
              · simp [hne.symm, δ, hW2_symm (Sum.inr j2) (Sum.inr j1)]; ring
              · intro v _ hv; by_cases hv2 : v = j2 <;> simp [hv, hv2, δ]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [r1, r2]; ring
          rw [hsym12, hlin1, hdd]; ring
        linarith
      -- Choose direction `t0` so `Llin * t0 ≤ 0` and `zPert t0` hits a boundary at `j1` or `j2`!
      let tp : ℝ := min (1 - zS j1) (zS j2)
      let tn : ℝ := min (zS j1) (1 - zS j2)
      have htp_pos : 0 < tp := lt_min (by linarith) hj2_lo
      have htn_pos : 0 < tn := lt_min hj1_lo (by linarith)
      let t0 : ℝ := if Llin ≤ 0 then tp else -tn
      have ht0_mem : zPert t0 ∈ S_z := by
        refine ⟨fun j => ?_, ?_⟩
        · dsimp only [zPert, t0]
          by_cases hL : Llin ≤ 0
          · simp only [hL, ↓reduceIte]
            by_cases h1 : j = j1
            · subst j; simp only [↓reduceIte]
              exact ⟨by linarith, by have : tp ≤ 1 - zS j1 := min_le_left _ _; linarith⟩
            · by_cases h2 : j = j2
              · subst j; simp only [h1, ↓reduceIte]
                exact ⟨by have : tp ≤ zS j2 := min_le_right _ _; linarith, by linarith⟩
              · simp only [h1, h2, ↓reduceIte]; exact hzS_mem.1 j
          · simp only [hL, ↓reduceIte]
            by_cases h1 : j = j1
            · subst j; simp only [↓reduceIte]
              exact ⟨by have : tn ≤ zS j1 := min_le_left _ _; linarith, by linarith⟩
            · by_cases h2 : j = j2
              · subst j; simp only [h1, ↓reduceIte]
                exact ⟨by linarith, by have : tn ≤ 1 - zS j2 := min_le_right _ _; linarith⟩
              · simp only [h1, h2, ↓reduceIte]; exact hzS_mem.1 j
        · have hd : ∑ j : Ind', (zPert t0 j - zS j) = 0 := by
            have hterm : ∀ j : Ind', zPert t0 j - zS j = (if j = j1 then t0 else 0) + (if j = j2 then -t0 else 0) := fun j => by
              dsimp only [zPert]; by_cases h1 : j = j1
              · subst h1; simp [hne]
              · by_cases h2 : j = j2
                · subst h2; simp [h1]
                · simp [h1, h2]
            simp_rw [hterm, Finset.sum_add_distrib]; simp
          rw [Finset.sum_sub_distrib] at hd; linarith [hzS_mem.2]
      have ht0_F : F (zPert t0) = F z_min := by
        have hle1 : F (zPert t0) ≤ F zS := by
          rw [hF_diff t0]
          have hlin_le : Llin * t0 ≤ 0 := by
            dsimp only [t0]; split_ifs with hL <;> nlinarith
          have hsq_nn : 0 ≤ W2 (Sum.inr j1) (Sum.inr j2) * t0 ^ 2 := mul_nonneg hge (sq_nonneg _)
          linarith
        have hge1 : F zS ≤ F (zPert t0) := hzS_min _ ht0_mem
        linarith [hzS_val]
      have ht0_cnt : intCnt (zPert t0) < c_opt := by
        dsimp only [c_opt]; rw [← hzS_cnt]
        have hsub : (Finset.univ.filter fun j : Ind' => 0 < zPert t0 j ∧ zPert t0 j < 1) ⊂
            (Finset.univ.filter fun j : Ind' => 0 < zS j ∧ zS j < 1) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            by_cases h1 : j = j1; · subst h1; exact ⟨hj1_lo, hj1_hi⟩
            · by_cases h2 : j = j2; · subst h2; exact ⟨hj2_lo, hj2_hi⟩
              · dsimp only [zPert] at hj; simp only [h1, h2, ↓reduceIte] at hj; exact hj
          · intro heq
            have hj1_in : j1 ∈ Finset.univ.filter fun j : Ind' => 0 < zPert t0 j ∧ zPert t0 j < 1 :=
              heq.symm ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1_lo, hj1_hi⟩)
            have hj2_in : j2 ∈ Finset.univ.filter fun j : Ind' => 0 < zPert t0 j ∧ zPert t0 j < 1 :=
              heq.symm ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2_lo, hj2_hi⟩)
            have h1p := (Finset.mem_filter.mp hj1_in).2
            have h2p := (Finset.mem_filter.mp hj2_in).2
            dsimp only [zPert, t0] at h1p h2p
            simp only [↓reduceIte, hne.symm] at h1p h2p
            split_ifs at h1p h2p
            · rcases min_cases (1 - zS j1) (zS j2) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> linarith
            · rcases min_cases (zS j1) (1 - zS j2) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> linarith
        exact Finset.card_lt_card hsub
      exact Nat.find_min hex_min ht0_cnt ⟨zPert t0, ht0_mem, ht0_F, rfl⟩
    -- Consequence: at most 3 strictly interior coordinates!
    have hint_le3 : intCnt zS ≤ 3 := by
      by_contra hgt; push Not at hgt
      let S_int := Finset.univ.filter fun j : Ind' => 0 < zS j ∧ zS j < 1
      have hc4 : 4 ≤ S_int.card := hgt
      rcases Finset.card_pos.mp (by omega : 0 < S_int.card) with ⟨j1, hj1⟩
      rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hj1]; omega : 0 < (S_int.erase j1).card) with ⟨j2, hj2⟩
      have hj2' := Finset.mem_erase.mp hj2
      rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hj2, Finset.card_erase_of_mem hj1]; omega :
          0 < ((S_int.erase j1).erase j2).card) with ⟨j3, hj3⟩
      have hj3' := Finset.mem_erase.mp hj3; have hj3'' := Finset.mem_erase.mp hj3'.2
      rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hj3, Finset.card_erase_of_mem hj2,
          Finset.card_erase_of_mem hj1]; omega : 0 < (((S_int.erase j1).erase j2).erase j3).card) with ⟨j4, hj4⟩
      have hj4' := Finset.mem_erase.mp hj4; have hj4'' := Finset.mem_erase.mp hj4'.2; have hj4''' := Finset.mem_erase.mp hj4''.2
      have h1 := (Finset.mem_filter.mp hj1).2; have h2 := (Finset.mem_filter.mp hj2'.2).2
      have h3 := (Finset.mem_filter.mp hj3''.2).2; have h4 := (Finset.mem_filter.mp hj4'''.2).2
      have h12 := hneg_int j1 j2 hj2'.1.symm h1.1 h1.2 h2.1 h2.2
      have h13 := hneg_int j1 j3 hj3''.1.symm h1.1 h1.2 h3.1 h3.2
      have h14 := hneg_int j1 j4 hj4'''.1.symm h1.1 h1.2 h4.1 h4.2
      have h23 := hneg_int j2 j3 hj3'.1.symm h2.1 h2.2 h3.1 h3.2
      have h24 := hneg_int j2 j4 hj4''.1.symm h2.1 h2.2 h4.1 h4.2
      have h34 := hneg_int j3 j4 hj4'.1.symm h3.1 h3.2 h4.1 h4.2
      have hcl := hW2_cl (Sum.inr j1) (Sum.inr j2) (Sum.inr j3) (Sum.inr j4)
        (fun u => by simp)
        (fun j => by
          by_cases a1 : j1 = j <;> by_cases a2 : j2 = j <;> by_cases a3 : j3 = j <;> by_cases a4 : j4 = j <;>
          simp [a1, a2, a3, a4] <;>
          first | exact absurd (by subst_vars; rfl) hj2'.1
                | exact absurd (by subst_vars; rfl) hj3'.1 | exact absurd (by subst_vars; rfl) hj3''.1
                | exact absurd (by subst_vars; rfl) hj4'.1 | exact absurd (by subst_vars; rfl) hj4''.1
                | exact absurd (by subst_vars; rfl) hj4'''.1)
      linarith
    -- Step 4 (Assemble into `m` doubled parts + `3` independent parts and apply `continuum_join_cone_mem`!):
    let Ones := { j : Ind' // zS j = 1 }
    let IntSet := { j : Ind' // 0 < zS j ∧ zS j < 1 }
    let m : Nat := Fintype.card D + Fintype.card Ones
    let eM : Fin m ≃ D ⊕ Ones := (Fintype.equivFinOfCardEq (by simp [m])).symm
    let eInt : Fin (Fintype.card IntSet) ≃ IntSet := (Fintype.equivFin IntSet).symm
    have hcard_int : Fintype.card IntSet ≤ 3 := by
      have : Fintype.card IntSet = intCnt zS := Fintype.card_subtype _
      omega
    -- Map each coordinate `i : Fin (m + 3)` to `Option (D ⊕ Ind')` (`none` for zero-padded slots!)
    let srcOf : Fin (m + 3) → Option (D ⊕ Ind') := fun i =>
      if h : i.1 < m then
        match eM ⟨i.1, h⟩ with
        | Sum.inl a => some (Sum.inl a)
        | Sum.inr j => some (Sum.inr j.1)
      else if h2 : i.1 - m < Fintype.card IntSet then
        some (Sum.inr (eInt ⟨i.1 - m, h2⟩).1)
      else none
    -- Coordinates `y : Fin (m + 3) → ℝ`
    let y : Fin (m + 3) → ℝ := fun i =>
      if h : i.1 < m then
        match eM ⟨i.1, h⟩ with
        | Sum.inl a => x a.1 - 1
        | Sum.inr _ => 0
      else if h2 : i.1 - m < Fintype.card IntSet then
        zS (eInt ⟨i.1 - m, h2⟩).1
      else 0
    have hy0 : ∀ i, 0 ≤ y i := fun i => by
      dsimp only [y]; split_ifs with h h2
      · cases hM : eM ⟨i.1, h⟩ with
        | inl a => linarith [a.2.2]
        | inr j => exact le_refl 0
      · exact le_of_lt (eInt ⟨i.1 - m, h2⟩).2.1
      · exact le_refl 0
    have hy1 : ∀ i, y i ≤ 1 := fun i => by
      dsimp only [y]; split_ifs with h h2
      · cases hM : eM ⟨i.1, h⟩ with
        | inl a => linarith [hx2 a.1]
        | inr j => norm_num
      · exact le_of_lt (eInt ⟨i.1 - m, h2⟩).2.2
      · norm_num
    -- Evaluate `xOfY m y i` explicitly on all 3 slot types!
    have hxOfY_eq : ∀ i : Fin (m + 3), xOfY m y i =
        match srcOf i with
        | some (Sum.inl a) => x a.1
        | some (Sum.inr j) => zS j
        | none => 0 := fun i => by
      dsimp only [xOfY, srcOf, y]
      by_cases h : i.1 < m
      · simp only [h, ↓reduceIte, ↓reduceDIte]
        cases hM : eM ⟨i.1, h⟩ with
        | inl a => ring
        | inr j => simp [j.2]
      · simp only [h, ↓reduceIte, ↓reduceDIte]
        by_cases h2 : i.1 - m < Fintype.card IntSet <;> simp [h2]
    -- Show `∑ i, xOfY m y i = (5 + 3 * √3) / 2`!
    have hsum_xOfY : ∑ i : Fin (m + 3), xOfY m y i = (5 + 3 * Real.sqrt 3) / 2 := by
      have hsplit : ∑ i : Fin (m + 3), xOfY m y i =
          (∑ i : Fin m, xOfY m y ⟨i.1, by omega⟩) + ∑ r : Fin 3, xOfY m y ⟨m + r.1, by omega⟩ := by
        rw [Fin.sum_univ_add]; rfl
      rw [hsplit]
      have h1 : ∑ i : Fin m, xOfY m y ⟨i.1, by omega⟩ = (∑ a : D, x a.1) + ∑ j : Ones, zS j.1 := by
        have hrew : ∀ i : Fin m, xOfY m y ⟨i.1, by omega⟩ =
            match eM i with | Sum.inl a => x a.1 | Sum.inr j => zS j.1 := fun i => by
          rw [hxOfY_eq]; dsimp only [srcOf]; simp only [i.2, ↓reduceDIte]
          cases eM i <;> rfl
        simp_rw [hrew]
        trans (∑ s : D ⊕ Ones, match s with | Sum.inl a => x a.1 | Sum.inr j => zS j.1)
        · exact Fintype.sum_equiv eM _ _ (fun _ => rfl)
        · exact Fintype.sum_sum_type _
      have h2' : ∑ r : Fin 3, xOfY m y ⟨m + r.1, by omega⟩ = ∑ j : IntSet, zS j.1 := by
        have hrew : ∀ r : Fin 3, xOfY m y ⟨m + r.1, by omega⟩ =
            if h2 : r.1 < Fintype.card IntSet then zS (eInt ⟨r.1, h2⟩).1 else 0 := fun r => by
          rw [hxOfY_eq]; dsimp only [srcOf]
          have hge : ¬ (m + r.1 < m) := by omega
          simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]
          by_cases h2 : r.1 < Fintype.card IntSet <;> simp [h2]
        simp_rw [hrew]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun r : Fin 3 => r.1 < Fintype.card IntSet))
          (fun r _ hr => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; simp [hr])]
        symm
        rw [← Fintype.sum_equiv eInt (fun k => zS (eInt k).1) (fun j => zS j.1) (fun _ => rfl)]
        refine Finset.sum_bij (fun k _ => (⟨k.1, by omega⟩ : Fin 3))
          (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun r hr => ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun k _ => by simp [k.2])
      have hzS_part : (∑ j : Ones, zS j.1) + ∑ j : IntSet, zS j.1 = Z_tot := by
        rw [← hzS_mem.2]
        have h1' : ∑ j : Ones, zS j.1 = ∑ j ∈ Finset.univ.filter (fun j : Ind' => zS j = 1), zS j := by
          refine Finset.sum_bij (fun j _ => j.1) (fun j _ => by simp [j.2])
            (fun a _ b _ h => Subtype.ext h) (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        have h2'' : ∑ j : IntSet, zS j.1 = ∑ j ∈ Finset.univ.filter (fun j : Ind' => 0 < zS j ∧ zS j < 1), zS j := by
          refine Finset.sum_bij (fun j _ => j.1) (fun j _ => by simp [j.2])
            (fun a _ b _ h => Subtype.ext h) (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [h1', h2'', ← Finset.sum_union]
        · refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
          have hb := hzS_mem.1 j
          by_contra hne0
          have hpos : 0 < zS j := lt_of_le_of_ne hb.1 (Ne.symm hne0)
          have hlt1 : zS j < 1 := lt_of_le_of_ne hb.2 hj.1
          exact hj.2 ⟨hpos, hlt1⟩
        · rw [Finset.disjoint_left]; intro j h1j h2j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1j h2j; linarith
      rw [h1, h2', add_assoc, hzS_part, hsum_tot]
    have hysum : ∑ i : Fin (m + 3), y i = ((5 : ℝ) / 2 - (m : ℝ)) + (3 : ℝ) / 2 * Real.sqrt 3 := by
      have hx_y : ∑ i : Fin (m + 3), xOfY m y i = (m : ℝ) + ∑ i : Fin (m + 3), y i := by
        dsimp only [xOfY]
        rw [Finset.sum_add_distrib]
        have hf : (Finset.univ.filter fun i : Fin (m + 3) => i.1 < m).card = m := by
          calc (Finset.univ.filter fun i : Fin (m + 3) => i.1 < m).card
              = (Finset.univ : Finset (Fin m)).card := by
                refine Finset.card_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin m)) ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
                · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩
            _ = m := by simp
        have hones : (∑ i : Fin (m + 3), if i.1 < m then (1 : ℝ) else 0) = (m : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hf
        rw [hones, add_comm]
      linarith
    -- Deduce `2 ≤ m` and `m ≤ 5` from `∑ xOfY = (5 + 3√3)/2 ≈ 5.098`!
    have hsqrt3_lo : (1.73 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.73)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt3_hi : Real.sqrt 3 < (1.74 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.74)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hm5 : m ≤ 5 := by
      have hge : (m : ℝ) ≤ ∑ i : Fin (m + 3), xOfY m y i := by
        have hy_nn : 0 ≤ ∑ i : Fin (m + 3), y i := Finset.sum_nonneg fun i _ => hy0 i
        linarith
      have : (m : ℝ) < 6 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hm2 : 2 ≤ m := by
      have hle : ∑ i : Fin (m + 3), y i ≤ (m : ℝ) + 3 := by
        calc ∑ i : Fin (m + 3), y i ≤ ∑ _ : Fin (m + 3), (1 : ℝ) := Finset.sum_le_sum fun i _ => hy1 i
          _ = (m : ℝ) + 3 := by simp
      have : (1 : ℝ) < (m : ℝ) := by linarith
      have : 1 < m := by exact_mod_cast this
      omega
    -- Apply our kernel-verified Continuum Theorem `continuum_join_cone_mem`!
    rcases continuum_join_cone_mem m hm2 hm5 y hy0 hy1 hysum with ⟨wt, hwt_nn, hwt_cross, hwt_int⟩
    -- Define dual prices `W3` on `Fin (m + 3)` pulling back `W2` through `srcOf` (`0` on padding slots)!
    let W3 : Fin (m + 3) → Fin (m + 3) → ℝ := fun i j =>
      match srcOf i, srcOf j with
      | some u, some v => W2 u v
      | _, _ => 0
    have hW3_symm : ∀ i j, W3 i j = W3 j i := fun i j => by
      dsimp only [W3]; generalize srcOf i = oi; generalize srcOf j = oj
      cases oi <;> cases oj
      · rfl
      · rfl
      · rfl
      · exact hW2_symm _ _
    -- Every profile `p` with `wt p > 0` has nonnegative `W3`-sum!
    have hprof_nn : ∀ p : Fin (profilesList m).length, 0 < wt p →
        let q := (profilesList m)[p]
        0 ≤ (∑ i : Fin (m + 3), ∑ j : Fin (m + 3), if i.1 < j.1 then (profPairMult q i.1 j.1 : ℝ) * W3 i j else 0) +
            ∑ i : Fin m, (profPairMult q i.1 i.1 : ℝ) * W3 ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ := by
      intro p hwtp
      set q := (profilesList m)[p]
      -- Extract `q` properties from `profilesList m`!
      have hq_mem : q ∈ profilesList m := List.getElem_mem p.2
      dsimp only [profilesList] at hq_mem
      simp only [List.mem_flatMap, List.mem_range] at hq_mem
      rcases hq_mem with ⟨a0, ha0, b0, hb0, hrest⟩
      split_ifs at hrest with hab0; swap; · simp at hrest
      simp only [List.mem_flatMap, List.mem_range] at hrest
      rcases hrest with ⟨c0, hc0, hrest⟩
      split_ifs at hrest with hbc0; swap; · simp at hrest
      simp only [List.mem_flatMap, List.mem_range] at hrest
      rcases hrest with ⟨d0, hd0, hrest⟩
      have ⟨hcd0, hcap_q, hq_eq⟩ : c0 ≤ d0 ∧
          (∀ i < m + 3, ((if a0 == i then 1 else 0) + (if b0 == i then 1 else 0) +
            (if c0 == i then 1 else 0) + (if d0 == i then 1 else 0)) ≤ if i < m then 2 else 1) ∧
          (a0, b0, c0, d0) = q := by
        split_ifs at hrest with h1 h2
        · simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h2
          exact ⟨h1, h2, (List.mem_singleton.mp hrest).symm⟩
        · simp at hrest
        · simp at hrest
      clear hrest
      -- Every vertex in `q` has `srcOf ≠ none` (else `xOfY = 0` forces `profPairMult = 0` on all pairs involving it!)
      have hsrc_some : ∀ i : Fin (m + 3), (a0 = i.1 ∨ b0 = i.1 ∨ c0 = i.1 ∨ d0 = i.1) → srcOf i ≠ none := by
        intro i hi hnone
        have hx0_i : xOfY m y i = 0 := by rw [hxOfY_eq, hnone]
        -- Pick another vertex `j ≠ i` in `q` (since `i ≥ m` has multiplicity ≤ 1 in `q`, the other 3 vertices differ from `i`!)
        have hi_ge : m ≤ i.1 := by
          by_contra hlt
          have hlt' : i.1 < m := Nat.lt_of_not_le hlt
          dsimp only [srcOf] at hnone
          simp only [hlt', ↓reduceDIte] at hnone
          cases hM : eM ⟨i.1, hlt'⟩ <;> rw [hM] at hnone <;> simp at hnone
        have hcnt_le1 := hcap_q i.1 i.2
        have hnotm : ¬ (i.1 < m) := by omega
        simp only [hnotm, ↓reduceIte, beq_iff_eq] at hcnt_le1
        have hex_j : ∃ j : Fin (m + 3), j ≠ i ∧ (a0 = j.1 ∨ b0 = j.1 ∨ c0 = j.1 ∨ d0 = j.1) := by
          by_cases ha : a0 = i.1
          · refine ⟨⟨b0, hb0⟩, fun h => ?_, Or.inr (Or.inl rfl)⟩
            have hb : b0 = i.1 := congr_arg Fin.val h
            simp only [ha, hb, ↓reduceIte] at hcnt_le1
            omega
          · exact ⟨⟨a0, ha0⟩, fun h => ha (congr_arg Fin.val h), Or.inl rfl⟩
        rcases hex_j with ⟨j, hji, hj⟩
        have hmult_pos : 0 < (profPairMult q (min i.1 j.1) (max i.1 j.1) : ℝ) := by
          rw [← hq_eq]; dsimp only [profPairMult]
          have hne_ij : i.1 ≠ j.1 := Fin.val_ne_of_ne hji.symm
          have hnat : 0 < (if a0 == min i.1 j.1 && b0 == max i.1 j.1 then 1 else 0) +
              (if a0 == min i.1 j.1 && c0 == max i.1 j.1 then 1 else 0) +
              (if a0 == min i.1 j.1 && d0 == max i.1 j.1 then 1 else 0) +
              (if b0 == min i.1 j.1 && c0 == max i.1 j.1 then 1 else 0) +
              (if b0 == min i.1 j.1 && d0 == max i.1 j.1 then 1 else 0) +
              (if c0 == min i.1 j.1 && d0 == max i.1 j.1 then 1 else 0) := by
            rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with h | h | h | h <;>
            simp [h, min_def, max_def] at hne_ij ⊢ <;> split_ifs <;> omega
          exact_mod_cast hnat
        have hsum0 : ∑ k : Fin (profilesList m).length,
            wt k * (profPairMult (profilesList m)[k] (min i.1 j.1) (max i.1 j.1) : ℝ) = 0 := by
          by_cases hlt : i.1 < j.1
          · have h1 := hwt_cross i j hlt
            simp only [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt), hx0_i, zero_mul] at h1 ⊢
            exact h1
          · have hgt : j.1 < i.1 := by have := Fin.val_ne_of_ne hji; omega
            have h1 := hwt_cross j i hgt
            simp only [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt), hx0_i, mul_zero] at h1 ⊢
            exact h1
        have hge : wt p * (profPairMult q (min i.1 j.1) (max i.1 j.1) : ℝ) ≤ 0 := by
          rw [← hsum0]
          exact Finset.single_le_sum (f := fun k => wt k * (profPairMult (profilesList m)[k] (min i.1 j.1) (max i.1 j.1) : ℝ))
            (fun k _ => mul_nonneg (hwt_nn k) (Nat.cast_nonneg _)) (Finset.mem_univ p)
        nlinarith
      -- Also for every `i : Fin m` mapped to `Ones` (`y i = 0`), `profPairMult q i i = 0`, so `i` appears ≤ 1 time in `q`!
      have hones_le1 : ∀ i : Fin m, (∃ j : Ones, eM i = Sum.inr j) →
          (if a0 = i.1 then 1 else 0) + (if b0 = i.1 then 1 else 0) +
          (if c0 = i.1 then 1 else 0) + (if d0 = i.1 then 1 else 0) ≤ 1 := by
        intro i ⟨j, hj⟩
        have hy0_i : y ⟨i.1, by omega⟩ = 0 := by dsimp only [y]; simp [i.2, hj]
        have hsum0 : ∑ k : Fin (profilesList m).length, wt k * (profPairMult (profilesList m)[k] i.1 i.1 : ℝ) = 0 := by
          have h1 := hwt_int i; dsimp only at h1; rw [hy0_i] at h1; linarith
        have hle0 : wt p * (profPairMult q i.1 i.1 : ℝ) ≤ 0 := by
          rw [← hsum0]
          exact Finset.single_le_sum (f := fun k => wt k * (profPairMult (profilesList m)[k] i.1 i.1 : ℝ))
            (fun k _ => mul_nonneg (hwt_nn k) (Nat.cast_nonneg _)) (Finset.mem_univ p)
        have hm0 : profPairMult q i.1 i.1 = 0 := by
          have : (profPairMult q i.1 i.1 : ℝ) = 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) (profPairMult q i.1 i.1)]
          exact_mod_cast this
        rw [← hq_eq] at hm0; dsimp only [profPairMult] at hm0
        by_cases h1 : a0 = i.1 <;> by_cases h2 : b0 = i.1 <;> by_cases h3 : c0 = i.1 <;> by_cases h4 : d0 = i.1 <;>
          simp [h1, h2, h3, h4] at hm0 ⊢
      -- Lift the 4 vertices `(a0, b0, c0, d0)` via `srcOf` into `D ⊕ Ind'` and apply `hW2_cl`!
      rcases Option.ne_none_iff_exists'.mp (hsrc_some ⟨a0, ha0⟩ (Or.inl rfl)) with ⟨sa, hsa⟩
      rcases Option.ne_none_iff_exists'.mp (hsrc_some ⟨b0, hb0⟩ (Or.inr (Or.inl rfl))) with ⟨sb, hsb⟩
      rcases Option.ne_none_iff_exists'.mp (hsrc_some ⟨c0, hc0⟩ (Or.inr (Or.inr (Or.inl rfl)))) with ⟨sc, hsc⟩
      rcases Option.ne_none_iff_exists'.mp (hsrc_some ⟨d0, hd0⟩ (Or.inr (Or.inr (Or.inr rfl)))) with ⟨sd, hsd⟩
      have hsrc_inj : ∀ i1 i2 : Fin (m + 3), ∀ u : D ⊕ Ind', srcOf i1 = some u → srcOf i2 = some u → i1 = i2 := by
        intro i1 i2 u h1 h2
        dsimp only [srcOf] at h1 h2
        by_cases hm1 : i1.1 < m <;> by_cases hm2 : i2.1 < m
        · simp only [hm1, hm2, ↓reduceDIte] at h1 h2
          cases hM1 : eM ⟨i1.1, hm1⟩ <;> cases hM2 : eM ⟨i2.1, hm2⟩ <;> rw [hM1] at h1 <;> rw [hM2] at h2 <;> dsimp only at h1 h2
          · have h12 := Sum.inl.inj (Option.some.inj (h1.trans h2.symm))
            subst h12; exact Fin.ext (congr_arg (fun t : Fin m => t.1) (eM.injective (hM1.trans hM2.symm)))
          · cases Option.some.inj (h1.trans h2.symm)
          · cases Option.some.inj (h1.trans h2.symm)
          · have h12 := Subtype.ext (Sum.inr.inj (Option.some.inj (h1.trans h2.symm)))
            subst h12; exact Fin.ext (congr_arg (fun t : Fin m => t.1) (eM.injective (hM1.trans hM2.symm)))
        · simp only [hm1, hm2, ↓reduceDIte] at h1 h2
          by_cases hi2 : i2.1 - m < Fintype.card IntSet
          · simp only [hi2, ↓reduceDIte] at h2
            cases hM1 : eM ⟨i1.1, hm1⟩ <;> rw [hM1] at h1 <;> dsimp only at h1
            · cases Option.some.inj (h1.trans h2.symm)
            · rename_i o
              have hj := Sum.inr.inj (Option.some.inj (h1.trans h2.symm))
              have hlt := (eInt ⟨i2.1 - m, hi2⟩).2.2
              rw [← hj] at hlt; linarith [o.2]
          · simp only [hi2, ↓reduceDIte] at h2; cases h2
        · simp only [hm1, hm2, ↓reduceDIte] at h1 h2
          by_cases hi1 : i1.1 - m < Fintype.card IntSet
          · simp only [hi1, ↓reduceDIte] at h1
            cases hM2 : eM ⟨i2.1, hm2⟩ <;> rw [hM2] at h2 <;> dsimp only at h2
            · cases Option.some.inj (h2.trans h1.symm)
            · rename_i o
              have hj := Sum.inr.inj (Option.some.inj (h2.trans h1.symm))
              have hlt := (eInt ⟨i1.1 - m, hi1⟩).2.2
              rw [← hj] at hlt; linarith [o.2]
          · simp only [hi1, ↓reduceDIte] at h1; cases h1
        · simp only [hm1, hm2, ↓reduceDIte] at h1 h2
          by_cases hi1 : i1.1 - m < Fintype.card IntSet <;> by_cases hi2 : i2.1 - m < Fintype.card IntSet <;>
            simp only [hi1, hi2, ↓reduceDIte] at h1 h2
          · have h12 := Subtype.ext (Sum.inr.inj (Option.some.inj (h1.trans h2.symm)))
            have hval : i1.1 - m = i2.1 - m := congr_arg Fin.val (eInt.injective h12)
            exact Fin.ext (by omega)
          · cases h2
          · cases h1
          · cases h1
      have hcl_W2 : 0 ≤ W2 sa sb + W2 sa sc + W2 sa sd + W2 sb sc + W2 sb sd + W2 sc sd := by
        apply hW2_cl sa sb sc sd
        · intro u
          -- Find the unique `i < m` with `srcOf i = some (Sum.inl u)`
          let i0 : Fin (m + 3) := ⟨(eM.symm (Sum.inl u)).1, by omega⟩
          have hi0 : srcOf i0 = some (Sum.inl u) := by dsimp only [srcOf, i0]; simp
          have hle : ∀ (v0 : Fin (m + 3)) (sv : D ⊕ Ind'), srcOf v0 = some sv →
              (if sv = Sum.inl u then (1 : Nat) else 0) ≤ if v0.1 = i0.1 then 1 else 0 := fun v0 sv hsv => by
            by_cases h : sv = Sum.inl u
            · subst h; rw [hsrc_inj v0 i0 _ hsv hi0]; simp
            · simp [h]
          have hc := hcap_q i0.1 i0.2
          have hm0 : i0.1 < m := (eM.symm (Sum.inl u)).2
          simp only [hm0, ↓reduceIte, beq_iff_eq] at hc
          have ha := hle ⟨a0, ha0⟩ sa hsa; have hb := hle ⟨b0, hb0⟩ sb hsb
          have hc' := hle ⟨c0, hc0⟩ sc hsc; have hd := hle ⟨d0, hd0⟩ sd hsd
          dsimp only at ha hb hc' hd
          omega
        · intro j
          by_cases h1 : zS j = 1
          · let i0 : Fin m := eM.symm (Sum.inr ⟨j, h1⟩)
            have hi0 : srcOf ⟨i0.1, by omega⟩ = some (Sum.inr j) := by dsimp only [srcOf, i0]; simp
            have hle : ∀ (v0 : Fin (m + 3)) (sv : D ⊕ Ind'), srcOf v0 = some sv →
                (if sv = Sum.inr j then (1 : Nat) else 0) ≤ if v0.1 = i0.1 then 1 else 0 := fun v0 sv hsv => by
              by_cases h : sv = Sum.inr j
              · subst h; rw [hsrc_inj v0 ⟨i0.1, by omega⟩ _ hsv hi0]; simp
              · simp [h]
            have hc := hones_le1 i0 ⟨⟨j, h1⟩, by simp [i0]⟩
            have ha := hle ⟨a0, ha0⟩ sa hsa; have hb := hle ⟨b0, hb0⟩ sb hsb
            have hc' := hle ⟨c0, hc0⟩ sc hsc; have hd := hle ⟨d0, hd0⟩ sd hsd
            dsimp only at ha hb hc' hd
            omega
          · by_cases h2 : 0 < zS j ∧ zS j < 1
            · let k0 : Fin (Fintype.card IntSet) := eInt.symm ⟨j, h2⟩
              let i0 : Fin (m + 3) := ⟨m + k0.1, by omega⟩
              have hi0 : srcOf i0 = some (Sum.inr j) := by
                dsimp only [srcOf, i0]
                have hge : ¬ (m + k0.1 < m) := by omega
                have hlt : m + k0.1 - m < Fintype.card IntSet := by omega
                simp only [hge, hlt, ↓reduceDIte]
                have hfin : (⟨m + k0.1 - m, hlt⟩ : Fin (Fintype.card IntSet)) = k0 := Fin.ext (Nat.add_sub_cancel_left m k0.1)
                rw [hfin]; dsimp only [k0]; rw [Equiv.apply_symm_apply]
              have hle : ∀ (v0 : Fin (m + 3)) (sv : D ⊕ Ind'), srcOf v0 = some sv →
                  (if sv = Sum.inr j then (1 : Nat) else 0) ≤ if v0.1 = i0.1 then 1 else 0 := fun v0 sv hsv => by
                by_cases h : sv = Sum.inr j
                · subst h; rw [hsrc_inj v0 i0 _ hsv hi0]; simp
                · simp [h]
              have hc := hcap_q i0.1 i0.2
              have hnotm : ¬ (i0.1 < m) := by dsimp only [i0]; omega
              simp only [hnotm, ↓reduceIte, beq_iff_eq] at hc
              have ha := hle ⟨a0, ha0⟩ sa hsa; have hb := hle ⟨b0, hb0⟩ sb hsb
              have hc' := hle ⟨c0, hc0⟩ sc hsc; have hd := hle ⟨d0, hd0⟩ sd hsd
              dsimp only at ha hb hc' hd
              omega
            · -- `zS j = 0`, so `j` is NOT in the image of `srcOf`!
              have hno : ∀ v0 : Fin (m + 3), srcOf v0 ≠ some (Sum.inr j) := fun v0 hv => by
                dsimp only [srcOf] at hv; split_ifs at hv with hm1 hi1
                · cases hM : eM ⟨v0.1, hm1⟩ <;> rw [hM] at hv <;> simp only [Option.some.injEq, Sum.inr.injEq, reduceCtorEq] at hv
                  rename_i o; rw [← hv] at h1; exact h1 o.2
                · simp only [Option.some.injEq, Sum.inr.injEq] at hv
                  rw [← hv] at h2; exact h2 (eInt ⟨v0.1 - m, hi1⟩).2
              have ha : sa ≠ Sum.inr j := fun h => hno ⟨a0, ha0⟩ (hsa.trans (congr_arg some h))
              have hb : sb ≠ Sum.inr j := fun h => hno ⟨b0, hb0⟩ (hsb.trans (congr_arg some h))
              have hc' : sc ≠ Sum.inr j := fun h => hno ⟨c0, hc0⟩ (hsc.trans (congr_arg some h))
              have hd : sd ≠ Sum.inr j := fun h => hno ⟨d0, hd0⟩ (hsd.trans (congr_arg some h))
              simp [ha, hb, hc', hd]
      -- Connect `W2 sa sb + ... + W2 sc sd` to the `profPairMult` sum over `i < j` and `i = j < m`!
      have heq_sum : (∑ i : Fin (m + 3), ∑ j : Fin (m + 3), if i.1 < j.1 then (profPairMult q i.1 j.1 : ℝ) * W3 i j else 0) +
          ∑ i : Fin m, (profPairMult q i.1 i.1 : ℝ) * W3 ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ =
          W2 sa sb + W2 sa sc + W2 sa sd + W2 sb sc + W2 sb sd + W2 sc sd := by
        rw [← hq_eq]
        have hpair_ev : ∀ (x0 y0 : Fin (m + 3)) (sx sy : D ⊕ Ind'),
            x0.1 ≤ y0.1 → srcOf x0 = some sx → srcOf y0 = some sy → (x0 = y0 → x0.1 < m) →
            (∑ i : Fin (m + 3), ∑ j : Fin (m + 3), if i.1 < j.1 then
              (if x0.1 == i.1 && y0.1 == j.1 then (1 : ℝ) else 0) * W3 i j else 0) +
            (∑ i : Fin m, (if x0.1 == i.1 && y0.1 == i.1 then (1 : ℝ) else 0) * W3 ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) =
            W2 sx sy := by
          intro x0 y0 sx sy hle hx0s hy0s hdiag
          by_cases hlt : x0.1 < y0.1
          · have h2 : ∑ i : Fin m, (if x0.1 == i.1 && y0.1 == i.1 then (1 : ℝ) else 0) * W3 ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ = 0 :=
              Finset.sum_eq_zero fun i _ => by
                have hf : (x0.1 == i.1 && y0.1 == i.1) = false := by
                  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
                simp [hf]
            rw [h2, add_zero, Finset.sum_eq_single x0]
            · rw [Finset.sum_eq_single y0]
              · simp [hlt, W3, hx0s, hy0s]
              · intro j _ hj; have : y0.1 ≠ j.1 := fun h => hj (Fin.ext h.symm)
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by
                have : x0.1 ≠ i.1 := fun h => hi (Fin.ext h.symm); simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have heq : x0 = y0 := Fin.ext (by omega)
            subst heq
            have h1 : ∑ i : Fin (m + 3), ∑ j : Fin (m + 3),
                (if i.1 < j.1 then (if x0.1 == i.1 && x0.1 == j.1 then (1 : ℝ) else 0) * W3 i j else 0) = 0 :=
              Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
                split_ifs with h1' h2'
                · simp only [Bool.and_eq_true, beq_iff_eq] at h2'; omega
                · ring
                · rfl
            rw [h1, zero_add, Finset.sum_eq_single (⟨x0.1, hdiag rfl⟩ : Fin m)]
            · have hsy : sy = sx := Option.some.inj (hy0s.symm.trans hx0s)
              subst hsy; simp [W3, hx0s]
            · intro i _ hi; have : x0.1 ≠ i.1 := fun h => hi (Fin.ext h.symm); simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
        have hdiag_lt : ∀ (u0 : Fin (m + 3)),
            (if a0 = u0.1 then 1 else 0) + (if b0 = u0.1 then 1 else 0) +
            (if c0 = u0.1 then 1 else 0) + (if d0 = u0.1 then 1 else 0) ≥ 2 → u0.1 < m := fun u0 hge => by
          have hc := hcap_q u0.1 u0.2; by_contra hnot; simp only [hnot, ↓reduceIte, beq_iff_eq] at hc; omega
        dsimp only [profPairMult]; push_cast
        simp_rw [add_mul, Finset.sum_add_distrib]
        have hsplit6 : ∀ (f1 f2 f3 f4 f5 f6 : Fin (m + 3) → Fin (m + 3) → ℝ),
            (∑ i : Fin (m + 3), ∑ j : Fin (m + 3), if i.1 < j.1 then f1 i j + f2 i j + f3 i j + f4 i j + f5 i j + f6 i j else 0) =
            (∑ i, ∑ j, if i.1 < j.1 then f1 i j else 0) + (∑ i, ∑ j, if i.1 < j.1 then f2 i j else 0) +
            (∑ i, ∑ j, if i.1 < j.1 then f3 i j else 0) + (∑ i, ∑ j, if i.1 < j.1 then f4 i j else 0) +
            (∑ i, ∑ j, if i.1 < j.1 then f5 i j else 0) + (∑ i, ∑ j, if i.1 < j.1 then f6 i j else 0) := by
          intro f1 f2 f3 f4 f5 f6
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [hsplit6]
        have p12 := hpair_ev ⟨a0, ha0⟩ ⟨b0, hb0⟩ sa sb hab0 hsa hsb
          (fun h => hdiag_lt ⟨a0, ha0⟩ (by have : a0 = b0 := congr_arg Fin.val h; rw [← this]; simp only [↓reduceIte]; omega))
        have p13 := hpair_ev ⟨a0, ha0⟩ ⟨c0, hc0⟩ sa sc (le_trans hab0 hbc0) hsa hsc
          (fun h => hdiag_lt ⟨a0, ha0⟩ (by have : a0 = c0 := congr_arg Fin.val h; rw [← this]; simp only [↓reduceIte]; omega))
        have p14 := hpair_ev ⟨a0, ha0⟩ ⟨d0, hd0⟩ sa sd (le_trans (le_trans hab0 hbc0) hcd0) hsa hsd
          (fun h => hdiag_lt ⟨a0, ha0⟩ (by have : a0 = d0 := congr_arg Fin.val h; rw [← this]; simp only [↓reduceIte]; omega))
        have p23 := hpair_ev ⟨b0, hb0⟩ ⟨c0, hc0⟩ sb sc hbc0 hsb hsc
          (fun h => hdiag_lt ⟨b0, hb0⟩ (by have : b0 = c0 := congr_arg Fin.val h; rw [← this]; simp only [↓reduceIte]; omega))
        have p24 := hpair_ev ⟨b0, hb0⟩ ⟨d0, hd0⟩ sb sd (le_trans hbc0 hcd0) hsb hsd
          (fun h => hdiag_lt ⟨b0, hb0⟩ (by have : b0 = d0 := congr_arg Fin.val h; rw [← this]; simp only [↓reduceIte]; omega))
        have p34 := hpair_ev ⟨c0, hc0⟩ ⟨d0, hd0⟩ sc sd hcd0 hsc hsd
          (fun h => hdiag_lt ⟨c0, hc0⟩ (by have : c0 = d0 := congr_arg Fin.val h; rw [← this]; simp only [↓reduceIte]; omega))
        linarith
      linarith
    -- Multiply `hprof_nn` by `wt p ≥ 0` and sum over `p` to get `0 ≤ baseD + F zS`!
    have hcone_nn : 0 ≤ (∑ i : Fin (m + 3), ∑ j : Fin (m + 3), if i.1 < j.1 then xOfY m y i * xOfY m y j * W3 i j else 0) +
        ∑ i : Fin m, (xOfY m y ⟨i.1, by omega⟩ * y ⟨i.1, by omega⟩ / 2) * W3 ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ := by
      have htot_nn : 0 ≤ ∑ p : Fin (profilesList m).length, wt p *
          ((∑ i : Fin (m + 3), ∑ j : Fin (m + 3), if i.1 < j.1 then (profPairMult (profilesList m)[p] i.1 j.1 : ℝ) * W3 i j else 0) +
           ∑ i : Fin m, (profPairMult (profilesList m)[p] i.1 i.1 : ℝ) * W3 ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) := by
        refine Finset.sum_nonneg fun p _ => ?_
        by_cases h0 : wt p = 0
        · rw [h0, zero_mul]
        · exact mul_nonneg (hwt_nn p) (hprof_nn p (lt_of_le_of_ne (hwt_nn p) (Ne.symm h0)))
      have heq_wt : ∑ p : Fin (profilesList m).length, wt p *
          ((∑ i : Fin (m + 3), ∑ j : Fin (m + 3), if i.1 < j.1 then (profPairMult (profilesList m)[p] i.1 j.1 : ℝ) * W3 i j else 0) +
           ∑ i : Fin m, (profPairMult (profilesList m)[p] i.1 i.1 : ℝ) * W3 ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) =
          (∑ i : Fin (m + 3), ∑ j : Fin (m + 3), if i.1 < j.1 then xOfY m y i * xOfY m y j * W3 i j else 0) +
          ∑ i : Fin m, (xOfY m y ⟨i.1, by omega⟩ * y ⟨i.1, by omega⟩ / 2) * W3 ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        refine congrArg₂ (· + ·) ?_ ?_
        · have h1 : ∀ p : Fin (profilesList m).length,
              wt p * ∑ i : Fin (m + 3), ∑ j : Fin (m + 3), (if i.1 < j.1 then (profPairMult (profilesList m)[p] i.1 j.1 : ℝ) * W3 i j else 0) =
              ∑ i : Fin (m + 3), ∑ j : Fin (m + 3), if i.1 < j.1 then wt p * (profPairMult (profilesList m)[p] i.1 j.1 : ℝ) * W3 i j else 0 := fun p => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hlt : i.1 < j.1
          · simp only [hlt, ↓reduceIte, ← Finset.sum_mul, hwt_cross i j hlt]
          · simp only [hlt, ↓reduceIte, Finset.sum_const_zero]
        · simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : ∑ p : Fin (profilesList m).length, wt p * ((profPairMult (profilesList m)[p] i.1 i.1 : ℝ) * W3 ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) =
              (∑ p : Fin (profilesList m).length, wt p * (profPairMult (profilesList m)[p] i.1 i.1 : ℝ)) * W3 ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [h1, hwt_int i]
      linarith
    -- Finally show the RHS of `hcone_nn` equals `baseD + F zS`!
    have hcone_eq_zS : (∑ i : Fin (m + 3), ∑ j : Fin (m + 3), if i.1 < j.1 then xOfY m y i * xOfY m y j * W3 i j else 0) +
        ∑ i : Fin m, (xOfY m y ⟨i.1, by omega⟩ * y ⟨i.1, by omega⟩ / 2) * W3 ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ =
        baseD + F zS := by
      -- Part A: `(∑ i < j, xOfY i * xOfY j * W3 i j) = (1/2) * ∑_{i ≠ j} xOfY i * xOfY j * W3 i j`!
      have hhalf : (∑ i : Fin (m + 3), ∑ j : Fin (m + 3), if i.1 < j.1 then xOfY m y i * xOfY m y j * W3 i j else 0) =
          (1 / 2) * ∑ i : Fin (m + 3), ∑ j : Fin (m + 3), if i ≠ j then xOfY m y i * xOfY m y j * W3 i j else 0 := by
        have h2 : ∑ i : Fin (m + 3), ∑ j : Fin (m + 3), (if i ≠ j then xOfY m y i * xOfY m y j * W3 i j else 0) =
            (∑ i : Fin (m + 3), ∑ j : Fin (m + 3), if i.1 < j.1 then xOfY m y i * xOfY m y j * W3 i j else 0) +
            (∑ i : Fin (m + 3), ∑ j : Fin (m + 3), if j.1 < i.1 then xOfY m y i * xOfY m y j * W3 i j else 0) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases h1 : i.1 < j.1
          · have hne : i ≠ j := fun h => Nat.ne_of_lt h1 (congr_arg Fin.val h)
            have h2 : ¬ j.1 < i.1 := by omega
            simp [hne, h1, h2]
          · by_cases h2 : j.1 < i.1
            · have hne : i ≠ j := fun h => Nat.ne_of_lt h2 (congr_arg Fin.val h.symm)
              simp [hne, h1, h2]
            · have heq : i = j := Fin.ext (by omega)
              subst heq
              simp only [ne_eq, not_true_eq_false, lt_irrefl, ↓reduceIte, add_zero]
        have hsw : ∑ i : Fin (m + 3), ∑ j : Fin (m + 3), (if j.1 < i.1 then xOfY m y i * xOfY m y j * W3 i j else 0) =
            ∑ i : Fin (m + 3), ∑ j : Fin (m + 3), if i.1 < j.1 then xOfY m y i * xOfY m y j * W3 i j else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hW3_symm j i]; split_ifs <;> ring
        rw [h2, hsw]; ring
      -- Part B: diagonal sum equals `∑ a : D, (x a * (x a - 1) / 2) * W2 (inl a) (inl a)`!
      have hdiag_eq : ∑ i : Fin m, (xOfY m y ⟨i.1, by omega⟩ * y ⟨i.1, by omega⟩ / 2) * W3 ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ =
          ∑ a : D, (x a.1 * (x a.1 - 1) / 2) * W2 (Sum.inl a) (Sum.inl a) := by
        have hrew : ∀ i : Fin m, (xOfY m y ⟨i.1, by omega⟩ * y ⟨i.1, by omega⟩ / 2) * W3 ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ =
            match eM i with | Sum.inl a => (x a.1 * (x a.1 - 1) / 2) * W2 (Sum.inl a) (Sum.inl a) | Sum.inr _ => 0 := fun i => by
          rw [hxOfY_eq]; dsimp only [W3, srcOf, y]; simp only [i.2, ↓reduceDIte]
          cases eM i <;> simp only [mul_zero, zero_div, zero_mul]
        simp_rw [hrew]
        trans (∑ s : D ⊕ Ones, match s with | Sum.inl a => (x a.1 * (x a.1 - 1) / 2) * W2 (Sum.inl a) (Sum.inl a) | Sum.inr _ => 0)
        · exact Fintype.sum_equiv eM _ _ (fun _ => rfl)
        · rw [Fintype.sum_sum_type, Finset.sum_const_zero, add_zero]
      -- Part C: non-diagonal double sum over `Fin (m + 3)` equals double sum over `D ⊕ Ind'` with `wgtS`!
      let wgtS : (D ⊕ Ind') → ℝ := fun s => match s with | Sum.inl a => x a.1 | Sum.inr j => zS j
      have hpair_eq : ∑ i : Fin (m + 3), ∑ j : Fin (m + 3), (if i ≠ j then xOfY m y i * xOfY m y j * W3 i j else 0) =
          ∑ u : D ⊕ Ind', ∑ v : D ⊕ Ind', if u ≠ v then wgtS u * wgtS v * W2 u v else 0 := by
        -- Build explicit bijection between `{i : Fin (m + 3) // srcOf i ≠ none}` and `{u : D ⊕ Ind' // ∃ i, srcOf i = some u}`!
        have hsrc_inj : ∀ i1 i2 : Fin (m + 3), ∀ u : D ⊕ Ind', srcOf i1 = some u → srcOf i2 = some u → i1 = i2 := by
          intro i1 i2 u h1 h2
          dsimp only [srcOf] at h1 h2
          by_cases hm1 : i1.1 < m <;> by_cases hm2 : i2.1 < m
          · simp only [hm1, hm2, ↓reduceDIte] at h1 h2
            cases hM1 : eM ⟨i1.1, hm1⟩ <;> cases hM2 : eM ⟨i2.1, hm2⟩ <;> rw [hM1] at h1 <;> rw [hM2] at h2 <;> dsimp only at h1 h2
            · have h12 := Sum.inl.inj (Option.some.inj (h1.trans h2.symm))
              subst h12; exact Fin.ext (congr_arg (fun t : Fin m => t.1) (eM.injective (hM1.trans hM2.symm)))
            · cases Option.some.inj (h1.trans h2.symm)
            · cases Option.some.inj (h1.trans h2.symm)
            · have h12 := Subtype.ext (Sum.inr.inj (Option.some.inj (h1.trans h2.symm)))
              subst h12; exact Fin.ext (congr_arg (fun t : Fin m => t.1) (eM.injective (hM1.trans hM2.symm)))
          · simp only [hm1, hm2, ↓reduceDIte] at h1 h2
            by_cases hi2 : i2.1 - m < Fintype.card IntSet
            · simp only [hi2, ↓reduceDIte] at h2
              cases hM1 : eM ⟨i1.1, hm1⟩ <;> rw [hM1] at h1 <;> dsimp only at h1
              · cases Option.some.inj (h1.trans h2.symm)
              · rename_i o
                have hj := Sum.inr.inj (Option.some.inj (h1.trans h2.symm))
                have hlt := (eInt ⟨i2.1 - m, hi2⟩).2.2
                rw [← hj] at hlt; linarith [o.2]
            · simp only [hi2, ↓reduceDIte] at h2; cases h2
          · simp only [hm1, hm2, ↓reduceDIte] at h1 h2
            by_cases hi1 : i1.1 - m < Fintype.card IntSet
            · simp only [hi1, ↓reduceDIte] at h1
              cases hM2 : eM ⟨i2.1, hm2⟩ <;> rw [hM2] at h2 <;> dsimp only at h2
              · cases Option.some.inj (h2.trans h1.symm)
              · rename_i o
                have hj := Sum.inr.inj (Option.some.inj (h2.trans h1.symm))
                have hlt := (eInt ⟨i1.1 - m, hi1⟩).2.2
                rw [← hj] at hlt; linarith [o.2]
            · simp only [hi1, ↓reduceDIte] at h1; cases h1
          · simp only [hm1, hm2, ↓reduceDIte] at h1 h2
            by_cases hi1 : i1.1 - m < Fintype.card IntSet <;> by_cases hi2 : i2.1 - m < Fintype.card IntSet <;>
              simp only [hi1, hi2, ↓reduceDIte] at h1 h2
            · have h12 := Subtype.ext (Sum.inr.inj (Option.some.inj (h1.trans h2.symm)))
              have hval : i1.1 - m = i2.1 - m := congr_arg Fin.val (eInt.injective h12)
              exact Fin.ext (by omega)
            · cases h2
            · cases h1
            · cases h1
        have hzero_out : ∀ u : D ⊕ Ind', (∀ i : Fin (m + 3), srcOf i ≠ some u) → wgtS u = 0 := by
          intro u hno
          rcases u with a | j
          · exfalso; exact hno ⟨(eM.symm (Sum.inl a)).1, by omega⟩ (by
              dsimp only [srcOf]; simp only [Fin.isLt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply])
          · dsimp only [wgtS]
            have hb := hzS_mem.1 j
            by_contra hne0
            have hpos : 0 < zS j := lt_of_le_of_ne hb.1 (Ne.symm hne0)
            by_cases h1 : zS j = 1
            · exact hno ⟨(eM.symm (Sum.inr ⟨j, h1⟩)).1, by omega⟩ (by
                dsimp only [srcOf]; simp only [Fin.isLt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply])
            · have hlt1 : zS j < 1 := lt_of_le_of_ne hb.2 h1
              let k0 := eInt.symm ⟨j, hpos, hlt1⟩
              exact hno ⟨m + k0.1, by omega⟩ (by
                dsimp only [srcOf]
                have hge : ¬ (m + k0.1 < m) := by omega
                have hlt : m + k0.1 - m < Fintype.card IntSet := by omega
                simp only [hge, hlt, ↓reduceDIte]
                have hfin : (⟨m + k0.1 - m, hlt⟩ : Fin (Fintype.card IntSet)) = k0 := Fin.ext (Nat.add_sub_cancel_left m k0.1)
                rw [hfin]; dsimp only [k0]; rw [Equiv.apply_symm_apply])
        -- Collapse each `u, v` sum by inserting `srcOf i = some u` and `srcOf j = some v`!
        trans (∑ u : D ⊕ Ind', ∑ v : D ⊕ Ind', ∑ i : Fin (m + 3), ∑ j : Fin (m + 3),
            if srcOf i = some u ∧ srcOf j = some v ∧ i ≠ j then xOfY m y i * xOfY m y j * W3 i j else 0)
        · trans (∑ i : Fin (m + 3), ∑ j : Fin (m + 3), ∑ u : D ⊕ Ind', ∑ v : D ⊕ Ind',
              if srcOf i = some u ∧ srcOf j = some v ∧ i ≠ j then xOfY m y i * xOfY m y j * W3 i j else 0)
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            cases hi : srcOf i with
            | none =>
              have hx0_i : xOfY m y i = 0 := by rw [hxOfY_eq, hi]
              simp only [hx0_i, zero_mul, ite_self, Finset.sum_const_zero]
            | some u0 =>
              cases hj : srcOf j with
              | none =>
                have hx0_j : xOfY m y j = 0 := by rw [hxOfY_eq, hj]
                simp only [hx0_j, mul_zero, zero_mul, ite_self, Finset.sum_const_zero]
              | some v0 =>
                rw [Finset.sum_eq_single u0]
                · rw [Finset.sum_eq_single v0]
                  · simp only [true_and]
                  · intro v _ hv; simp only [Option.some.injEq, Ne.symm hv, false_and, and_false, ↓reduceIte]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro u _ hu; exact Finset.sum_eq_zero fun _ _ => by
                    simp only [Option.some.injEq, Ne.symm hu, false_and, ↓reduceIte]
                · intro h; exact absurd (Finset.mem_univ _) h
          · calc ∑ i : Fin (m + 3), ∑ j : Fin (m + 3), ∑ u : D ⊕ Ind', ∑ v : D ⊕ Ind', _
                = ∑ i : Fin (m + 3), ∑ u : D ⊕ Ind', ∑ j : Fin (m + 3), ∑ v : D ⊕ Ind', _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ u : D ⊕ Ind', ∑ i : Fin (m + 3), ∑ j : Fin (m + 3), ∑ v : D ⊕ Ind', _ := Finset.sum_comm
              _ = ∑ u : D ⊕ Ind', ∑ i : Fin (m + 3), ∑ v : D ⊕ Ind', ∑ j : Fin (m + 3), _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ u : D ⊕ Ind', ∑ v : D ⊕ Ind', ∑ i : Fin (m + 3), ∑ j : Fin (m + 3), _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          by_cases hu : ∃ i0, srcOf i0 = some u
          · rcases hu with ⟨i0, hi0⟩
            by_cases hv : ∃ j0, srcOf j0 = some v
            · rcases hv with ⟨j0, hj0⟩
              rw [Finset.sum_eq_single i0]
              · rw [Finset.sum_eq_single j0]
                · have hne_iff : i0 ≠ j0 ↔ u ≠ v :=
                    ⟨fun h heq => h (hsrc_inj i0 j0 u hi0 (heq ▸ hj0)), fun h heq => h (Option.some.inj (hi0.symm.trans (heq ▸ hj0)))⟩
                  have hxi : xOfY m y i0 = wgtS u := by rw [hxOfY_eq, hi0]; cases u <;> rfl
                  have hxj : xOfY m y j0 = wgtS v := by rw [hxOfY_eq, hj0]; cases v <;> rfl
                  have hW : W3 i0 j0 = W2 u v := by dsimp only [W3]; rw [hi0, hj0]
                  simp only [hi0, hj0, true_and, hne_iff, hxi, hxj, hW]
                · intro j _ hj; split_ifs with h
                  · exact absurd (hsrc_inj j j0 v h.2.1 hj0) hj
                  · rfl
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by
                  split_ifs with h
                  · exact absurd (hsrc_inj i i0 u h.1 hi0) hi
                  · rfl
              · intro h; exact absurd (Finset.mem_univ _) h
            · push Not at hv
              have hv0 : wgtS v = 0 := hzero_out v hv
              simp only [hv0, mul_zero, zero_mul, ite_self]
              exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [hv j]
          · push Not at hu
            have hu0 : wgtS u = 0 := hzero_out u hu
            simp only [hu0, zero_mul, ite_self]
            exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp only [hu i, false_and, ↓reduceIte]
      -- Expand `∑_{u ≠ v} wgtS u * wgtS v * W2 u v` into `baseD + F zS`!
      have hexpS : (1 / 2) * (∑ u : D ⊕ Ind', ∑ v : D ⊕ Ind', if u ≠ v then wgtS u * wgtS v * W2 u v else 0) +
          ∑ a : D, (x a.1 * (x a.1 - 1) / 2) * W2 (Sum.inl a) (Sum.inl a) = baseD + F zS := by
        have hsum4 : ∑ u : D ⊕ Ind', ∑ v : D ⊕ Ind', (if u ≠ v then wgtS u * wgtS v * W2 u v else 0) =
            (∑ a1 : D, ∑ a2 : D, if a1 ≠ a2 then x a1.1 * x a2.1 * W2 (Sum.inl a1) (Sum.inl a2) else 0) +
            (∑ a : D, ∑ j : Ind', x a.1 * zS j * W2 (Sum.inl a) (Sum.inr j)) +
            (∑ j : Ind', ∑ a : D, zS j * x a.1 * W2 (Sum.inr j) (Sum.inl a)) +
            (∑ j1 : Ind', ∑ j2 : Ind', if j1 ≠ j2 then zS j1 * zS j2 * W2 (Sum.inr j1) (Sum.inr j2) else 0) := by
          rw [Fintype.sum_sum_type]; simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
          simp only [wgtS, Sum.inl.injEq, Sum.inr.injEq, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
          ring
        have hsym_cross : ∑ j : Ind', ∑ a : D, zS j * x a.1 * W2 (Sum.inr j) (Sum.inl a) =
            ∑ a : D, ∑ j : Ind', x a.1 * zS j * W2 (Sum.inl a) (Sum.inr j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hW2_symm (Sum.inr j) (Sum.inl a)]; ring
        rw [hsum4, hsym_cross]; dsimp only [baseD, F]; ring
      rw [hhalf, hpair_eq, hdiag_eq, hexpS]
    -- Contradiction: `0 ≤ baseD + F zS ≤ baseD + F z0 < 0`!
    have hFzS_le : F zS ≤ F z0 := hzS_min z0 hz0_mem
    have h0_le_zS : 0 ≤ baseD + F zS := hcone_eq_zS ▸ hcone_nn
    have h0_le_z0 : 0 ≤ baseD + F z0 := le_trans h0_le_zS (add_le_add (le_refl baseD) hFzS_le)
    rw [hF_z0_eq] at h0_le_z0
    exact not_lt_of_ge h0_le_z0 hneg_b'

/-- **Theorem 2 (Arbitrary Regular Multi-Part Join Sufficiency, Self-Contained)**: for ANY finite
nonempty family of nonempty regular simple graphs `H i` (`i : ι`) each with internal degree
`d i ≤ |V i| / 2`, if the complete join `multiPartJoin H` has minimum degree at least
`(6 - 3√3) |V(G)|`, then `multiPartJoin H` admits a fractional $K_4$-decomposition! -/
theorem arbitrary_regular_join_k4_threshold {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (H i).Adj]
    (hι : Nonempty ι) (hVpos : ∀ i, 0 < Fintype.card (V i))
    (d : ι → Nat) (hreg : ∀ i (v : V i), (H i).degree v = d i)
    (hd_half : ∀ i, 2 * d i ≤ Fintype.card (V i))
    (hmin : ∀ v : Σ i, V i,
      (6 - 3 * Real.sqrt 3) * (Fintype.card (Σ i, V i) : ℝ) ≤
        ((multiPartJoin H).degree v : ℝ)) :
    HasFractionalCliqueDecomp (multiPartJoin H) 4 := by
  classical
  -- Reindex `ι ≃ Fin k` so we can directly invoke `aggregate_regular_join_in_cone` and `regular_lift_to_k4_decomp`!
  let k : Nat := Fintype.card ι
  let eι : Fin k ≃ ι := (Fintype.equivFin ι).symm
  let V' : Fin k → Type _ := fun i => V (eι i)
  let H' : ∀ i : Fin k, SimpleGraph (V' i) := fun i => H (eι i)
  let d' : Fin k → Nat := fun i => d (eι i)
  let G' := multiPartJoin H'
  let eqV : (Σ i : Fin k, V' i) ≃ (Σ i : ι, V i) := {
    toFun := fun p => ⟨eι p.1, p.2⟩
    invFun := fun p => ⟨eι.symm p.1, cast (congrArg V (eι.apply_symm_apply p.1).symm) p.2⟩
    left_inv := fun ⟨i, a⟩ => by
      refine Sigma.ext (eι.symm_apply_apply i) ?_
      exact cast_heq _ _
    right_inv := fun ⟨j, b⟩ => by
      refine Sigma.ext (eι.apply_symm_apply j) ?_
      exact cast_heq _ _
  }
  have hiso : G' ≃g multiPartJoin H := {
    toEquiv := eqV
    map_rel_iff' := by
      rintro ⟨i, a⟩ ⟨j, b⟩
      change (∀ h : eι i = eι j, (H (eι i)).Adj a (h.symm ▸ b)) ↔ (∀ h : i = j, (H (eι i)).Adj a (h.symm ▸ b))
      by_cases h : i = j
      · subst h; exact ⟨fun hf _ => hf rfl, fun hf _ => hf rfl⟩
      · have h' : eι i ≠ eι j := fun heq => h (eι.injective heq)
        exact ⟨fun _ hf => absurd hf h, fun _ hf => absurd hf h'⟩
  }
  -- Total vertices `N > 0`
  let N : ℝ := (Fintype.card (Σ i : Fin k, V' i) : ℝ)
  have hk_pos : 0 < k := Fintype.card_pos_iff.mpr hι
  have hN_pos : 0 < N := by
    dsimp only [N]; rw [Fintype.card_sigma]
    have hpos : 0 < ∑ i : Fin k, Fintype.card (V' i) :=
      Finset.sum_pos (fun i _ => hVpos (eι i)) ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
    exact_mod_cast hpos
  have hN_eq : N = ∑ i : Fin k, (Fintype.card (V' i) : ℝ) := by
    dsimp only [N]; rw [Fintype.card_sigma]; push_cast; rfl
  -- Rescale by `d_* * N` where `d_* = 3√3 - 5` and `R = 1 / d_* = (5 + 3√3) / 2`!
  let dStar : ℝ := 3 * Real.sqrt 3 - 5
  let R : ℝ := (5 + 3 * Real.sqrt 3) / 2
  have hdStar_pos : 0 < dStar := by
    dsimp only [dStar]
    have h1 : (5 : ℝ) < 3 * Real.sqrt 3 := by
      have : (25 : ℝ) < (3 * Real.sqrt 3) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    linarith
  have hdStar_R : dStar * R = 1 := by
    dsimp only [dStar, R]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hR_pos : 0 < R := by nlinarith
  let x : Fin k → ℝ := fun i => (Fintype.card (V' i) : ℝ) / (dStar * N)
  let b : Fin k → ℝ := fun i => (Fintype.card (V' i) : ℝ) * (d' i : ℝ) / (2 * (dStar * N) ^ 2)
  have hS_pos : 0 < dStar * N := mul_pos hdStar_pos hN_pos
  have hx0 : ∀ i, 0 ≤ x i := fun i => by dsimp only [x]; positivity
  have hxsum : ∑ i : Fin k, x i = (5 + 3 * Real.sqrt 3) / 2 := by
    dsimp only [x]; rw [← Finset.sum_div, ← hN_eq]
    dsimp only [R] at hdStar_R
    field_simp [ne_of_gt hdStar_pos, ne_of_gt hN_pos]; linarith [hdStar_R]
  -- Translate minimum degree of `multiPartJoin H` to `x i * (x i - 1) / 2 ≤ b i` and `x i ≤ 2`!
  have hdeg_ge : ∀ i : Fin k, (Fintype.card (V' i) : ℝ) - dStar * N ≤ (d' i : ℝ) := by
    intro i
    rcases Fintype.card_pos_iff.mp (hVpos (eι i)) with ⟨v0⟩
    have hm := hmin ⟨eι i, v0⟩
    have hdeg := multiPartJoin_degree H (eι i) v0
    have hcard_eq : Fintype.card (Σ j : ι, V j) = Fintype.card (Σ j : Fin k, V' j) :=
      Fintype.card_congr eqV.symm
    rw [hreg (eι i) v0, hcard_eq] at hdeg
    have hdegR : ((multiPartJoin H).degree ⟨eι i, v0⟩ : ℝ) + (Fintype.card (V' i) : ℝ) = (d' i : ℝ) + N := by
      dsimp only [V', d', N]; exact_mod_cast hdeg
    rw [hcard_eq] at hm
    dsimp only [dStar]; linarith
  have hx2 : ∀ i, x i ≤ 2 := fun i => by
    have h1 := hdeg_ge i
    have h2 : (2 : ℝ) * (d' i : ℝ) ≤ (Fintype.card (V' i) : ℝ) := by exact_mod_cast hd_half (eι i)
    dsimp only [x]; rw [div_le_iff₀ hS_pos]; linarith
  have hb_lo0 : ∀ i, 0 ≤ b i := fun i => by dsimp only [b]; positivity
  have hb_lo1 : ∀ i, x i * (x i - 1) / 2 ≤ b i := fun i => by
    have h1 := hdeg_ge i
    dsimp only [x, b]
    have hmul : (Fintype.card (V' i) : ℝ) * ((Fintype.card (V' i) : ℝ) - dStar * N) ≤
        (Fintype.card (V' i) : ℝ) * (d' i : ℝ) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h2pos : 0 < 2 * (dStar * N) ^ 2 := by positivity
    rw [show (Fintype.card (V' i) : ℝ) / (dStar * N) * ((Fintype.card (V' i) : ℝ) / (dStar * N) - 1) / 2 =
        (Fintype.card (V' i) : ℝ) * ((Fintype.card (V' i) : ℝ) - dStar * N) / (2 * (dStar * N) ^ 2) by
          field_simp [ne_of_gt hS_pos]]
    exact (div_le_div_iff_of_pos_right h2pos).mpr hmul
  have hb_hi : ∀ i, b i ≤ x i ^ 2 / 4 := fun i => by
    have h2 : (2 : ℝ) * (d' i : ℝ) ≤ (Fintype.card (V' i) : ℝ) := by exact_mod_cast hd_half (eι i)
    dsimp only [x, b]
    have hmul : 2 * ((Fintype.card (V' i) : ℝ) * (d' i : ℝ)) ≤ (Fintype.card (V' i) : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (V' i))]
    have h4pos : 0 < 4 * (dStar * N) ^ 2 := by positivity
    rw [show ((Fintype.card (V' i) : ℝ) / (dStar * N)) ^ 2 / 4 =
        (Fintype.card (V' i) : ℝ) ^ 2 / (4 * (dStar * N) ^ 2) by field_simp [ne_of_gt hS_pos]]
    rw [show (Fintype.card (V' i) : ℝ) * (d' i : ℝ) / (2 * (dStar * N) ^ 2) =
        2 * ((Fintype.card (V' i) : ℝ) * (d' i : ℝ)) / (4 * (dStar * N) ^ 2) by field_simp [ne_of_gt hS_pos]; ring]
    exact (div_le_div_iff_of_pos_right h4pos).mpr hmul
  let canDouble : Fin k → Bool := fun i => decide (0 < d' i)
  have hcd : ∀ i, b i > 0 → canDouble i = true := fun i hbpos => by
    dsimp only [canDouble, b] at hbpos ⊢
    rw [decide_eq_true_eq]
    by_contra h0; have hd0 : d' i = 0 := by omega
    rw [hd0] at hbpos; norm_num at hbpos
  -- Invoke the Farkas reduction `aggregate_regular_join_in_cone`!
  rcases aggregate_regular_join_in_cone x b hx0 hx2 hxsum hb_lo0 hb_lo1 hb_hi canDouble hcd with
    ⟨w, hw0, hw_cross, hw_int⟩
  -- Rescale `w` back by `(dStar * N) ^ 2` and lift via `regular_lift_to_k4_decomp`!
  let profs : Finset (Fin k × Fin k × Fin k × Fin k) :=
    Finset.univ.filter fun q =>
      q.1.1 ≤ q.2.1.1 ∧ q.2.1.1 ≤ q.2.2.1.1 ∧ q.2.2.1.1 ≤ q.2.2.2.1 ∧
      ∀ i : Fin k,
        (if q.1 = i then 1 else 0) + (if q.2.1 = i then 1 else 0) +
        (if q.2.2.1 = i then 1 else 0) + (if q.2.2.2 = i then 1 else 0) ≤ if canDouble i then 2 else 1
  have hG'_decomp : HasFractionalCliqueDecomp G' 4 := by
    refine regular_lift_to_k4_decomp H' (fun i => hVpos (eι i)) d' (fun i v => hreg (eι i) v) profs
      (fun q hq => by
        have h := (Finset.mem_filter.mp hq).2; exact ⟨h.1, h.2.1, h.2.2.1⟩)
      (fun q hq i => by
        have h := (Finset.mem_filter.mp hq).2.2.2.2 i
        dsimp only [canDouble] at h; simpa using h)
      (fun q => (dStar * N) ^ 2 * w q)
      (fun q hq => mul_nonneg (sq_nonneg _) (hw0 q hq))
      ?_ ?_
    · intro i j hij
      have h1 := hw_cross i j hij
      have hrew : ∑ q ∈ profs, ((dStar * N) ^ 2 * w q) * (profPairMult (q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1) i.1 j.1 : ℝ) =
          (dStar * N) ^ 2 * ∑ q ∈ profs, w q * (profPairMult (q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1) i.1 j.1 : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew, h1]; dsimp only [x]; field_simp [ne_of_gt hS_pos]
    · intro i
      have h1 := hw_int i
      have hrew : ∑ q ∈ profs, ((dStar * N) ^ 2 * w q) * (profPairMult (q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1) i.1 i.1 : ℝ) =
          (dStar * N) ^ 2 * ∑ q ∈ profs, w q * (profPairMult (q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1) i.1 i.1 : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew, h1]; dsimp only [b]; field_simp [ne_of_gt hS_pos]
  -- Push the fractional $K_4$-decomposition along the graph isomorphism `hiso : G' ≃g multiPartJoin H`!
  exact hasFractionalCliqueDecomp_of_equiv hiso.toEquiv (fun u v => (hiso.map_rel_iff' (a := u) (b := v)).symm) hG'_decomp

/-- **Corollary (Arbitrary Regular Triangle-Free Joins, Self-Contained)**: any complete join of
arbitrarily many nonempty regular triangle-free graphs with $\delta(G) \ge (6 - 3\sqrt{3}) |V(G)|$
admits a fractional $K_4$-decomposition. -/
theorem arbitrary_regular_triangleFree_join_k4_threshold {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (H i).Adj]
    (hι : Nonempty ι) (hVpos : ∀ i, 0 < Fintype.card (V i))
    (d : ι → Nat) (hreg : ∀ i (v : V i), (H i).degree v = d i)
    (htf : ∀ i, (H i).CliqueFree 3)
    (hmin : ∀ v : Σ i, V i,
      (6 - 3 * Real.sqrt 3) * (Fintype.card (Σ i, V i) : ℝ) ≤
        ((multiPartJoin H).degree v : ℝ)) :
    HasFractionalCliqueDecomp (multiPartJoin H) 4 := by
  refine arbitrary_regular_join_k4_threshold H hι hVpos d hreg ?_ hmin
  intro i
  -- In a regular triangle-free graph `H i` of degree `d i`, either `d i = 0` or there is an edge
  -- `(u, v)` whose disjoint neighborhoods satisfy `d i + d i ≤ |V i|`!
  by_cases hd0 : d i = 0
  · omega
  · rcases Fintype.card_pos_iff.mp (hVpos i) with ⟨u⟩
    have hdeg_pos : 0 < ((H i).neighborFinset u).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg i u]; omega
    rcases Finset.card_pos.mp hdeg_pos with ⟨v, hv⟩
    have huv : (H i).Adj u v := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
    have hdisj : Disjoint ((H i).neighborFinset u) ((H i).neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro w hwu hwv
      have huw : (H i).Adj u w := (SimpleGraph.mem_neighborFinset _ _ _).mp hwu
      have hvw : (H i).Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp hwv
      refine htf i {u, v, w} ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        all_goals first | exact absurd rfl hab | exact huv | exact huv.symm
                        | exact huw | exact huw.symm | exact hvw | exact hvw.symm
      · rw [Finset.card_insert_of_notMem (by simp [(H i).ne_of_adj huv, (H i).ne_of_adj huw]),
            Finset.card_insert_of_notMem (by simp [(H i).ne_of_adj hvw]), Finset.card_singleton]
    have hle := Finset.card_le_univ ((H i).neighborFinset u ∪ (H i).neighborFinset v)
    rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree, hreg i u, hreg i v] at hle
    omega

end ArbitraryRegularJoins

end FractionalCliqueDecomp
