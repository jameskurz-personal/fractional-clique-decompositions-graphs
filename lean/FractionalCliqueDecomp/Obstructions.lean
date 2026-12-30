module

public import FractionalCliqueDecomp.Basic

/-!
# Sections 6–7: Theorem C Lower Bounds, $K_5$ Improvement, and Exact Three-Part Threshold $6 - 3\sqrt{3}$

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module formalizes the occupancy obstructions and regular three-part join threshold completely end-to-end:
1. **§6 Occupancy Inequality `(8)`** (`set_occupancy_obstruction`): for any finite simple graph `G`
   admitting a fractional $K_r$-decomposition, any subset `X`, and any integer `k`,
   the quadratic occupancy pairing `2(I - k L + C(k+1, 2) T)` is nonnegative.
2. **§6 Theorem C Lower Bound** (`circulantGraph`, `twoPartJoin`, `theorem_c_lower_bound`,
   `k5_explicit_witness_08404`, `k5_lower_bound_beats_dhlp`): constructs exact regular two-part
   complete joins of even-degree circulants realizing every rational `d ∈ (d_r, 1/r)` where
   `F_r(d) > 0`, yielding the explicit `20,000`-vertex $K_5$ counterexample at `0.8404 > 21/25`
   and the limiting threshold `(14 - 4√6)/5`.
3. **§7 Exact Three-Part $K_4$ Threshold $6 - 3\sqrt{3}$** (`bipCircGraph`, `threePartJoin`,
   `three_part_sufficiency`, `three_part_necessity`, `three_part_exact_threshold`): proves
   that on complete joins of three nonempty regular triangle-free graphs, a fractional
   $K_4$-decomposition exists whenever $\delta(G) \ge (6 - 3\sqrt{3})|V(G)|$, and fails for
   arbitrarily close regular triangle-free three-part joins below $6 - 3\sqrt{3}$.
-/

@[expose] public section

namespace FractionalCliqueDecomp

open Finset BigOperators

/-! ### 1. Section 6: Occupancy Obstruction `(8)`, Regular Circulants, and Theorem C -/

section OccupancyObstruction

/-- The discriminant polynomial $F_r(d) = r(r-1)^2 d^2 + 4(r-2)(1-d)(rd - 1)$ of Theorem C. -/
noncomputable def F_poly (r : ℕ) (d : ℝ) : ℝ :=
  (r : ℝ) * ((r : ℝ) - 1) ^ 2 * d ^ 2 + 4 * ((r : ℝ) - 2) * (1 - d) * ((r : ℝ) * d - 1)

/-- Section 6 Inequality `(8)`: if `G` admits a fractional $K_r$-decomposition, then for every
vertex subset `X` and integer `k`, the occupancy pairing
`∑_{u,v ∈ X} 1_{u~v} - (2k/(r-1)) ∑_{u ∈ X} deg(u) + (k(k+1)/(r(r-1))) ∑_u deg(u)` is `≥ 0`. -/
theorem set_occupancy_obstruction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hdec : HasFractionalCliqueDecomp G r) (X : Finset V) (k : ℕ) :
    0 ≤ (∑ u ∈ X, ∑ v ∈ X, if G.Adj u v then (1 : ℝ) else 0) -
        (2 * (k : ℝ) / ((r : ℝ) - 1)) * (∑ u ∈ X, (G.degree u : ℝ)) +
        ((k : ℝ) * ((k : ℝ) + 1) / ((r : ℝ) * ((r : ℝ) - 1))) * (∑ u : V, (G.degree u : ℝ)) := by
  classical
  rcases hdec with ⟨w, hw0, hw_supp, hw_cov⟩
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_ne : (r : ℝ) ≠ 0 := by linarith
  have hr1_ne : (r : ℝ) - 1 ≠ 0 := by linarith
  -- Sum of w Q * (t - k) * (t - k - 1) ≥ 0 over all Finsets Q, where t = (Q ∩ X).card
  have hnonneg : 0 ≤ ∑ Q : Finset V, w Q * (((Q ∩ X).card : ℝ) - (k : ℝ)) *
      (((Q ∩ X).card : ℝ) - (k : ℝ) - 1) := by
    refine Finset.sum_nonneg fun Q _ => ?_
    have hprod : 0 ≤ (((Q ∩ X).card : ℝ) - (k : ℝ)) * (((Q ∩ X).card : ℝ) - (k : ℝ) - 1) := by
      rcases le_or_gt (Q ∩ X).card k with hle | hgt
      · have h1 : ((Q ∩ X).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
        nlinarith
      · have h1 : (k : ℝ) + 1 ≤ ((Q ∩ X).card : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
        nlinarith
    have hrew : w Q * (((Q ∩ X).card : ℝ) - (k : ℝ)) * (((Q ∩ X).card : ℝ) - (k : ℝ) - 1) =
        w Q * ((((Q ∩ X).card : ℝ) - (k : ℝ)) * (((Q ∩ X).card : ℝ) - (k : ℝ) - 1)) := by ring
    rw [hrew]; exact mul_nonneg (hw0 Q) hprod
  -- Helper: double sum over u ∈ A, v ∈ B of 1_{u ~ v} equals ∑_Q w Q * |{(u,v) ∈ (Q∩A)×(Q∩B) | u ≠ v}|
  have hedge_sum : ∀ A B : Finset V,
      (∑ u ∈ A, ∑ v ∈ B, if G.Adj u v then (1 : ℝ) else 0) =
      ∑ Q : Finset V, w Q * (∑ u ∈ Q ∩ A, ∑ v ∈ Q ∩ B, if u ≠ v then (1 : ℝ) else 0) := by
    intro A B
    have hpt : ∀ u v : V, (if G.Adj u v then (1 : ℝ) else 0) =
        ∑ Q : Finset V, if u ∈ Q ∧ v ∈ Q ∧ u ≠ v then w Q else 0 := by
      intro u v
      by_cases huv : G.Adj u v
      · have hne : u ≠ v := G.ne_of_adj huv
        simp only [huv, ↓reduceIte]
        rw [← hw_cov u v huv, Finset.sum_filter]
        refine Finset.sum_congr rfl fun Q _ => by simp [hne]
      · simp only [huv, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun Q _ => ?_
        split_ifs with h
        · by_contra hwne
          exact huv ((hw_supp Q hwne).1 h.1 h.2.1 h.2.2)
        · rfl
    simp_rw [hpt]
    rw [Finset.sum_comm]
    have hswap2 : ∑ u ∈ A, ∑ Q : Finset V, ∑ v ∈ B, (if u ∈ Q ∧ v ∈ Q ∧ u ≠ v then w Q else 0) =
        ∑ Q : Finset V, ∑ u ∈ A, ∑ v ∈ B, (if u ∈ Q ∧ v ∈ Q ∧ u ≠ v then w Q else 0) :=
      Finset.sum_comm
    calc ∑ v ∈ B, ∑ u ∈ A, ∑ Q : Finset V, (if u ∈ Q ∧ v ∈ Q ∧ u ≠ v then w Q else 0)
        = ∑ u ∈ A, ∑ v ∈ B, ∑ Q : Finset V, (if u ∈ Q ∧ v ∈ Q ∧ u ≠ v then w Q else 0) := Finset.sum_comm
      _ = ∑ u ∈ A, ∑ Q : Finset V, ∑ v ∈ B, (if u ∈ Q ∧ v ∈ Q ∧ u ≠ v then w Q else 0) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ Q : Finset V, ∑ u ∈ A, ∑ v ∈ B, (if u ∈ Q ∧ v ∈ Q ∧ u ≠ v then w Q else 0) := hswap2
      _ = ∑ Q : Finset V, w Q * (∑ u ∈ Q ∩ A, ∑ v ∈ Q ∩ B, if u ≠ v then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun Q _ => ?_
          rw [Finset.mul_sum]
          have h1 : ∑ u ∈ A, ∑ v ∈ B, (if u ∈ Q ∧ v ∈ Q ∧ u ≠ v then w Q else 0) =
              ∑ u ∈ Q ∩ A, ∑ v ∈ Q ∩ B, (if u ≠ v then w Q else 0) := by
            trans (∑ u ∈ A, if u ∈ Q then ∑ v ∈ Q ∩ B, (if u ≠ v then w Q else 0) else 0)
            · refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hu : u ∈ Q
              · simp only [hu, true_and, ↓reduceIte]
                trans (∑ v ∈ B, if v ∈ Q then (if u ≠ v then w Q else 0) else 0)
                · refine Finset.sum_congr rfl fun v _ => by by_cases hv : v ∈ Q <;> simp [hv]
                · rw [← Finset.sum_filter]
                  refine Finset.sum_congr (by ext v; simp [Finset.mem_inter, and_comm]) (fun _ _ => rfl)
              · simp [hu]
            · rw [← Finset.sum_filter]
              refine Finset.sum_congr (by ext u; simp [Finset.mem_inter, and_comm]) (fun _ _ => rfl)
          rw [h1]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  -- Evaluate the three sums
  have hdeg_eq : ∀ u : V, (G.degree u : ℝ) = ∑ v : V, if G.Adj u v then (1 : ℝ) else 0 := fun u => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext v; simp [SimpleGraph.mem_neighborFinset]
  have hS_XX : (∑ u ∈ X, ∑ v ∈ X, if G.Adj u v then (1 : ℝ) else 0) =
      ∑ Q : Finset V, w Q * (((Q ∩ X).card : ℝ) * (((Q ∩ X).card : ℝ) - 1)) := by
    rw [hedge_sum X X]
    refine Finset.sum_congr rfl fun Q _ => ?_
    congr 1
    have hinner : ∀ u ∈ Q ∩ X, ∑ v ∈ Q ∩ X, (if u ≠ v then (1 : ℝ) else 0) = ((Q ∩ X).card : ℝ) - 1 := by
      intro u hu
      have hfilt : (Q ∩ X).filter (fun v => u ≠ v) = (Q ∩ X).erase u := by
        ext v; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hu]
      have hpos : 1 ≤ (Q ∩ X).card := Finset.card_pos.mpr ⟨u, hu⟩
      rw [Nat.cast_sub hpos]; norm_num
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have hS_XV : (∑ u ∈ X, (G.degree u : ℝ)) =
      ∑ Q : Finset V, w Q * (((Q ∩ X).card : ℝ) * ((r : ℝ) - 1)) := by
    simp_rw [hdeg_eq]
    rw [hedge_sum X Finset.univ]
    refine Finset.sum_congr rfl fun Q _ => ?_
    by_cases h0 : w Q = 0
    · simp [h0]
    · have hcard : Q.card = r := (hw_supp Q h0).2
      congr 1
      have hinner : ∀ u ∈ Q ∩ X, ∑ v ∈ Q ∩ Finset.univ, (if u ≠ v then (1 : ℝ) else 0) = (r : ℝ) - 1 := by
        intro u hu
        have huQ : u ∈ Q := (Finset.mem_inter.mp hu).1
        rw [Finset.inter_univ]
        have hfilt : Q.filter (fun v => u ≠ v) = Q.erase u := by
          ext v; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
        rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one,
            Finset.card_erase_of_mem huQ, hcard, Nat.cast_sub (by omega : 1 ≤ r)]; norm_num
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have hS_VV : (∑ u : V, (G.degree u : ℝ)) =
      ∑ Q : Finset V, w Q * ((r : ℝ) * ((r : ℝ) - 1)) := by
    simp_rw [hdeg_eq]
    rw [hedge_sum Finset.univ Finset.univ]
    refine Finset.sum_congr rfl fun Q _ => ?_
    by_cases h0 : w Q = 0
    · simp [h0]
    · have hcard : Q.card = r := (hw_supp Q h0).2
      congr 1
      rw [Finset.inter_univ]
      have hinner : ∀ u ∈ Q, ∑ v ∈ Q, (if u ≠ v then (1 : ℝ) else 0) = (r : ℝ) - 1 := by
        intro u hu
        have hfilt : Q.filter (fun v => u ≠ v) = Q.erase u := by
          ext v; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
        rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one,
            Finset.card_erase_of_mem hu, hcard, Nat.cast_sub (by omega : 1 ≤ r)]; norm_num
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hS_XX, hS_XV, hS_VV]
  have hcomb :
      (∑ Q : Finset V, w Q * (((Q ∩ X).card : ℝ) * (((Q ∩ X).card : ℝ) - 1))) -
      (2 * (k : ℝ) / ((r : ℝ) - 1)) * (∑ Q : Finset V, w Q * (((Q ∩ X).card : ℝ) * ((r : ℝ) - 1))) +
      ((k : ℝ) * ((k : ℝ) + 1) / ((r : ℝ) * ((r : ℝ) - 1))) * (∑ Q : Finset V, w Q * ((r : ℝ) * ((r : ℝ) - 1))) =
      ∑ Q : Finset V, w Q * (((Q ∩ X).card : ℝ) - (k : ℝ)) * (((Q ∩ X).card : ℝ) - (k : ℝ) - 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Q _ => ?_
    field_simp [hr_ne, hr1_ne]; ring
  rw [hcomb]; exact hnonneg

/-- Even-degree regular circulant graph on `Fin m` where `u` is adjacent to `u ± 1, ..., u ± k (mod m)`. -/
def circulantGraph (m k : ℕ) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ ((v.1 + m - u.1) % m ≤ k ∨ (u.1 + m - v.1) % m ≤ k)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance (m k : ℕ) : DecidableRel (circulantGraph m k).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((v.1 + m - u.1) % m ≤ k ∨ (u.1 + m - v.1) % m ≤ k)))

lemma circulantGraph_degree {m k : ℕ} (hmk : 2 * k < m) (u : Fin m) :
    (circulantGraph m k).degree u = 2 * k := by
  have hm : 0 < m := by omega
  let fPos : Fin k → Fin m := fun j => ⟨(u.1 + j.1 + 1) % m, Nat.mod_lt _ hm⟩
  let fNeg : Fin k → Fin m := fun j => ⟨(u.1 + m - (j.1 + 1)) % m, Nat.mod_lt _ hm⟩
  let SPos : Finset (Fin m) := Finset.univ.image fPos
  let SNeg : Finset (Fin m) := Finset.univ.image fNeg
  have hfPos_mod : ∀ j : Fin k, ((fPos j).1 + m - u.1) % m = j.1 + 1 := by
    intro j
    dsimp only [fPos]
    have h1 : ((u.1 + j.1 + 1) % m + m - u.1) % m = (j.1 + 1) % m := by
      have hu := u.2; have hj := j.2
      by_cases hwrap : u.1 + j.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hwrap]
        have : u.1 + j.1 + 1 + m - u.1 = m + (j.1 + 1) := by omega
        rw [this, Nat.add_mod_left]
      · have hlt : u.1 + j.1 + 1 - m < m := by omega
        have hmod : (u.1 + j.1 + 1) % m = u.1 + j.1 + 1 - m := by
          have := Nat.mod_eq_sub_mod (by omega : m ≤ u.1 + j.1 + 1)
          rw [this, Nat.mod_eq_of_lt hlt]
        rw [hmod]
        have : u.1 + j.1 + 1 - m + m - u.1 = j.1 + 1 := by omega
        rw [this]
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  have hfNeg_mod : ∀ j : Fin k, (u.1 + m - (fNeg j).1) % m = j.1 + 1 := by
    intro j
    dsimp only [fNeg]
    have hu := u.2; have hj := j.2
    have h1 : (u.1 + m - (u.1 + m - (j.1 + 1)) % m) % m = (j.1 + 1) % m := by
      by_cases hge : j.1 + 1 ≤ u.1
      · have hmod : (u.1 + m - (j.1 + 1)) % m = u.1 - (j.1 + 1) := by
          have : u.1 + m - (j.1 + 1) = (u.1 - (j.1 + 1)) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : u.1 + m - (u.1 - (j.1 + 1)) = m + (j.1 + 1) := by omega
        rw [this, Nat.add_mod_left]
      · have hlt : u.1 + m - (j.1 + 1) < m := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have : u.1 + m - (u.1 + m - (j.1 + 1)) = j.1 + 1 := by omega
        rw [this]
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  have hsum_mod : ∀ v : Fin m, v ≠ u → ((v.1 + m - u.1) % m) + ((u.1 + m - v.1) % m) = m := by
    intro v hvu
    have hv := v.2; have hu := u.2
    have hne : v.1 ≠ u.1 := fun h => hvu (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (v.1 + m - u.1) % m = v.1 + m - u.1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (u.1 + m - v.1) % m = u.1 - v.1 := by
        have : u.1 + m - v.1 = (u.1 - v.1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]; omega
    · have h1 : (v.1 + m - u.1) % m = v.1 - u.1 := by
        have : v.1 + m - u.1 = (v.1 - u.1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (u.1 + m - v.1) % m = u.1 + m - v.1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]; omega
  have hfPos_inj : Function.Injective fPos := fun a b h => by
    have h1 := hfPos_mod a; have h2 := hfPos_mod b
    rw [h] at h1; exact Fin.ext (by omega)
  have hfNeg_inj : Function.Injective fNeg := fun a b h => by
    have h1 := hfNeg_mod a; have h2 := hfNeg_mod b
    rw [h] at h1; exact Fin.ext (by omega)
  have hdisj : Disjoint SPos SNeg := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨b, _, heq⟩
    have h1 := hfPos_mod a
    have h2 := hfNeg_mod b
    rw [heq] at h2
    have hne : fPos a ≠ u := by
      intro h0
      have := hfPos_mod a
      rw [h0] at this
      have hzero : (u.1 + m - u.1) % m = 0 := by
        have : u.1 + m - u.1 = m := by omega
        rw [this, Nat.mod_self]
      omega
    have hsum := hsum_mod (fPos a) hne
    have ha := a.2; have hb := b.2
    omega
  have hneigh : (circulantGraph m k).neighborFinset u = SPos ∪ SNeg := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    simp only [circulantGraph, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, SPos, SNeg]
    constructor
    · rintro ⟨huv, h1 | h2⟩
      · have hpos : 1 ≤ (v.1 + m - u.1) % m := by
          by_contra h0
          have hz : (v.1 + m - u.1) % m = 0 := by omega
          have hsum := hsum_mod v huv.symm
          have hlt := Nat.mod_lt (u.1 + m - v.1) hm
          omega
        left
        refine ⟨⟨(v.1 + m - u.1) % m - 1, by omega⟩, Fin.ext ?_⟩
        dsimp only [fPos]
        have hu := u.2; have hv := v.2
        have hne : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hm1 : (v.1 + m - u.1) % m = v.1 - u.1 := by
            have : v.1 + m - u.1 = (v.1 - u.1) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm1]
          have : u.1 + (v.1 - u.1 - 1) + 1 = v.1 := by omega
          rw [this, Nat.mod_eq_of_lt hv]
        · have hm1 : (v.1 + m - u.1) % m = v.1 + m - u.1 := Nat.mod_eq_of_lt (by omega)
          rw [hm1]
          have : u.1 + (v.1 + m - u.1 - 1) + 1 = v.1 + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
      · have hpos : 1 ≤ (u.1 + m - v.1) % m := by
          by_contra h0
          have hz : (u.1 + m - v.1) % m = 0 := by omega
          have hsum := hsum_mod v huv.symm
          have hlt := Nat.mod_lt (v.1 + m - u.1) hm
          omega
        right
        refine ⟨⟨(u.1 + m - v.1) % m - 1, by omega⟩, Fin.ext ?_⟩
        dsimp only [fNeg]
        have hu := u.2; have hv := v.2
        have hne : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hm1 : (u.1 + m - v.1) % m = u.1 + m - v.1 := Nat.mod_eq_of_lt (by omega)
          rw [hm1]
          have : u.1 + m - (u.1 + m - v.1 - 1 + 1) = v.1 := by omega
          rw [this, Nat.mod_eq_of_lt hv]
        · have hm1 : (u.1 + m - v.1) % m = u.1 - v.1 := by
            have : u.1 + m - v.1 = (u.1 - v.1) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm1]
          have : u.1 + m - (u.1 - v.1 - 1 + 1) = v.1 + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · refine ⟨?_, Or.inl (by rw [hfPos_mod j]; omega)⟩
        intro h0
        have := hfPos_mod j; rw [← h0] at this
        have hzero : (u.1 + m - u.1) % m = 0 := by
          have : u.1 + m - u.1 = m := by omega
          rw [this, Nat.mod_self]
        omega
      · refine ⟨?_, Or.inr (by rw [hfNeg_mod j]; omega)⟩
        intro h0
        have := hfNeg_mod j; rw [← h0] at this
        have hzero : (u.1 + m - u.1) % m = 0 := by
          have : u.1 + m - u.1 = m := by omega
          rw [this, Nat.mod_self]
        omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hneigh, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hfPos_inj, Finset.card_image_of_injective _ hfNeg_inj,
      Finset.card_univ, Fintype.card_fin]
  omega

/-- Complete join of two circulant graphs on `Fin m₁ ⊕ Fin m₂`. -/
def twoPartJoin (m₁ k₁ m₂ k₂ : ℕ) : SimpleGraph (Fin m₁ ⊕ Fin m₂) where
  Adj u v := match u, v with
    | Sum.inl a, Sum.inl b => (circulantGraph m₁ k₁).Adj a b
    | Sum.inr a, Sum.inr b => (circulantGraph m₂ k₂).Adj a b
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> first | exact trivial | exact ((circulantGraph _ _).adj_comm _ _).mp h⟩
  loopless := ⟨fun u h => by cases u <;> exact (circulantGraph _ _).loopless.irrefl _ h⟩

instance (m₁ k₁ m₂ k₂ : ℕ) : DecidableRel (twoPartJoin m₁ k₁ m₂ k₂).Adj := fun u v => by
  cases u <;> cases v <;> dsimp only [twoPartJoin] <;> infer_instance

lemma twoPartJoin_degree_inl {m₁ k₁ m₂ k₂ : ℕ} (h1 : 2 * k₁ < m₁) (u : Fin m₁) :
    (twoPartJoin m₁ k₁ m₂ k₂).degree (Sum.inl u) = 2 * k₁ + m₂ := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hEq : (twoPartJoin m₁ k₁ m₂ k₂).neighborFinset (Sum.inl u) =
      ((circulantGraph m₁ k₁).neighborFinset u).image Sum.inl ∪ Finset.univ.image Sum.inr := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v with
    | inl b =>
      simp only [twoPartJoin, Finset.mem_union, Finset.mem_image, Sum.inl.injEq, exists_eq_right,
        reduceCtorEq, and_false, exists_false, or_false, SimpleGraph.mem_neighborFinset]
    | inr b =>
      simp [twoPartJoin]
  have hdisj : Disjoint (((circulantGraph m₁ k₁).neighborFinset u).image Sum.inl)
      ((Finset.univ : Finset (Fin m₂)).image Sum.inr) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  rw [hEq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective,
      SimpleGraph.card_neighborFinset_eq_degree, circulantGraph_degree h1 u,
      Finset.card_univ, Fintype.card_fin]

lemma twoPartJoin_degree_inr {m₁ k₁ m₂ k₂ : ℕ} (h2 : 2 * k₂ < m₂) (u : Fin m₂) :
    (twoPartJoin m₁ k₁ m₂ k₂).degree (Sum.inr u) = 2 * k₂ + m₁ := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hEq : (twoPartJoin m₁ k₁ m₂ k₂).neighborFinset (Sum.inr u) =
      Finset.univ.image Sum.inl ∪ ((circulantGraph m₂ k₂).neighborFinset u).image Sum.inr := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v with
    | inl b =>
      simp [twoPartJoin]
    | inr b =>
      simp only [twoPartJoin, Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false,
        exists_false, Sum.inr.injEq, exists_eq_right, false_or, SimpleGraph.mem_neighborFinset]
  have hdisj : Disjoint ((Finset.univ : Finset (Fin m₁)).image Sum.inl)
      (((circulantGraph m₂ k₂).neighborFinset u).image Sum.inr) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  rw [hEq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective,
      SimpleGraph.card_neighborFinset_eq_degree, circulantGraph_degree h2 u,
      Finset.card_univ, Fintype.card_fin]
  omega

/-- Concrete non-decomposability test on `twoPartJoin m₁ k₁ m₂ k₂` via occupancy obstruction `k = 1`. -/
lemma twoPartJoin_not_decomp {r m₁ k₁ m₂ k₂ : ℕ} (hr : 4 ≤ r)
    (h1 : 2 * k₁ < m₁) (h2 : 2 * k₂ < m₂)
    (hneg : (m₁ : ℝ) * (2 * (k₁ : ℝ)) -
      (2 / ((r : ℝ) - 1)) * ((m₁ : ℝ) * (2 * (k₁ : ℝ) + (m₂ : ℝ))) +
      (2 / ((r : ℝ) * ((r : ℝ) - 1))) *
        ((m₁ : ℝ) * (2 * (k₁ : ℝ) + (m₂ : ℝ)) + (m₂ : ℝ) * (2 * (k₂ : ℝ) + (m₁ : ℝ))) < 0) :
    ¬ HasFractionalCliqueDecomp (twoPartJoin m₁ k₁ m₂ k₂) r := by
  intro hdec
  let X : Finset (Fin m₁ ⊕ Fin m₂) := Finset.univ.image Sum.inl
  have hobs := set_occupancy_obstruction (twoPartJoin m₁ k₁ m₂ k₂) (by omega : 2 ≤ r) hdec X 1
  have hXX : (∑ u ∈ X, ∑ v ∈ X, if (twoPartJoin m₁ k₁ m₂ k₂).Adj u v then (1 : ℝ) else 0) =
      (m₁ : ℝ) * (2 * (k₁ : ℝ)) := by
    dsimp only [X]
    rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl_injective h)]
    have hinner : ∀ a : Fin m₁,
        (∑ v ∈ Finset.univ.image Sum.inl, if (twoPartJoin m₁ k₁ m₂ k₂).Adj (Sum.inl a) v then (1 : ℝ) else 0) =
        2 * (k₁ : ℝ) := by
      intro a
      rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl_injective h)]
      have hcard : (∑ b : Fin m₁, if (circulantGraph m₁ k₁).Adj a b then (1 : ℝ) else 0) =
          ((circulantGraph m₁ k₁).degree a : ℝ) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext b; simp [SimpleGraph.mem_neighborFinset]
      change (∑ b : Fin m₁, if (circulantGraph m₁ k₁).Adj a b then (1 : ℝ) else 0) = _
      rw [hcard, circulantGraph_degree h1 a]; push_cast; ring
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hXdeg : ∑ u ∈ X, ((twoPartJoin m₁ k₁ m₂ k₂).degree u : ℝ) =
      (m₁ : ℝ) * (2 * (k₁ : ℝ) + (m₂ : ℝ)) := by
    dsimp only [X]
    rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl_injective h)]
    have hpt : ∀ a : Fin m₁, ((twoPartJoin m₁ k₁ m₂ k₂).degree (Sum.inl a) : ℝ) = 2 * (k₁ : ℝ) + (m₂ : ℝ) :=
      fun a => by rw [twoPartJoin_degree_inl h1 a]; push_cast; ring
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hVdeg : ∑ u : Fin m₁ ⊕ Fin m₂, ((twoPartJoin m₁ k₁ m₂ k₂).degree u : ℝ) =
      (m₁ : ℝ) * (2 * (k₁ : ℝ) + (m₂ : ℝ)) + (m₂ : ℝ) * (2 * (k₂ : ℝ) + (m₁ : ℝ)) := by
    rw [Fintype.sum_sum_type]
    have hL : ∀ a : Fin m₁, ((twoPartJoin m₁ k₁ m₂ k₂).degree (Sum.inl a) : ℝ) = 2 * (k₁ : ℝ) + (m₂ : ℝ) :=
      fun a => by rw [twoPartJoin_degree_inl h1 a]; push_cast; ring
    have hR : ∀ b : Fin m₂, ((twoPartJoin m₁ k₁ m₂ k₂).degree (Sum.inr b) : ℝ) = 2 * (k₂ : ℝ) + (m₁ : ℝ) :=
      fun b => by rw [twoPartJoin_degree_inr h2 b]; push_cast; ring
    simp_rw [hL, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hXX, hXdeg, hVdeg] at hobs
  push_cast at hobs
  linarith

/-- **Theorem C (Rational Construction, §6)**: for every `r ≥ 4` and every rational `d : ℚ` with
`0 < d`, `d < 1 / r`, and `0 < F_poly r (d : ℝ)`, there exists a nonempty finite regular simple
graph `G` on `Fin N` with exact degree `(1 - d) * N` that admits NO fractional $K_r$-decomposition. -/
theorem theorem_c_lower_bound {r : ℕ} (hr : 4 ≤ r) (d : ℚ)
    (hd0 : (0 : ℚ) < d) (hd1 : d < 1 / (r : ℚ)) (hF : 0 < F_poly r (d : ℝ)) :
    ∃ (N : ℕ) (_ : 0 < N) (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
      (∀ v : Fin N, (G.degree v : ℝ) = (1 - (d : ℝ)) * (N : ℝ)) ∧
      ¬ HasFractionalCliqueDecomp G r := by
  -- Optimal rational fraction x = d / 2 + (1 - d) / (r - 1)
  let x : ℚ := d / 2 + (1 - d) / ((r : ℚ) - 1)
  have hrQ : (4 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have hr1Q : (0 : ℚ) < (r : ℚ) - 1 := by linarith
  have hx_gt_d : d < x := by
    dsimp only [x]
    have h1 : (1 - d) / ((r : ℚ) - 1) > (1 - 1 / (r : ℚ)) / ((r : ℚ) - 1) :=
      div_lt_div_of_pos_right (by linarith) hr1Q
    have h2 : (1 - 1 / (r : ℚ)) / ((r : ℚ) - 1) = 1 / (r : ℚ) := by
      have hrne : (r : ℚ) ≠ 0 := by linarith
      have hr1ne : (r : ℚ) - 1 ≠ 0 := ne_of_gt hr1Q
      field_simp [hrne, hr1ne]
    linarith
  have h1mx_gt_d : d < 1 - x := by
    dsimp only [x]
    have h1 : (1 - d) / ((r : ℚ) - 1) ≤ 1 / 3 := by
      rw [div_le_iff₀ hr1Q]; nlinarith
    have h2 : d < 1 / 4 := lt_of_lt_of_le hd1 (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
    linarith
  -- Clear denominators with M = 2 * d.den * x.den so all 4 quantities are even integers
  let M : ℕ := 2 * d.den * x.den
  have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos (by norm_num) d.pos) x.pos
  have hMR_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM_pos
  have hx_mul_int : ∃ a : ℕ, (a : ℚ) = x * (M : ℚ) := by
    have hx_pos : (0 : ℚ) < x := lt_trans hd0 hx_gt_d
    have hnum_pos : 0 < x.num := Rat.num_pos.mpr hx_pos
    refine ⟨x.num.toNat * (2 * d.den), ?_⟩
    have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt x.pos)
    calc ((x.num.toNat * (2 * d.den) : ℕ) : ℚ)
        = (x.num : ℚ) * (2 * (d.den : ℚ)) := by
          rw [Nat.cast_mul, ← Int.cast_natCast x.num.toNat, Int.toNat_of_nonneg (le_of_lt hnum_pos)]; push_cast; ring
      _ = ((x.num : ℚ) / (x.den : ℚ)) * ((2 * (d.den : ℚ) * (x.den : ℚ))) := by field_simp [hden_ne]
      _ = x * (M : ℚ) := by rw [Rat.num_div_den x]; dsimp only [M]; push_cast; ring
  have hd_mul_int : ∃ b : ℕ, (b : ℚ) = d * (M : ℚ) := by
    have hnum_pos : 0 < d.num := Rat.num_pos.mpr hd0
    refine ⟨d.num.toNat * (2 * x.den), ?_⟩
    have hden_ne : (d.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt d.pos)
    calc ((d.num.toNat * (2 * x.den) : ℕ) : ℚ)
        = (d.num : ℚ) * (2 * (x.den : ℚ)) := by
          rw [Nat.cast_mul, ← Int.cast_natCast d.num.toNat, Int.toNat_of_nonneg (le_of_lt hnum_pos)]; push_cast; ring
      _ = ((d.num : ℚ) / (d.den : ℚ)) * ((2 * (d.den : ℚ) * (x.den : ℚ))) := by field_simp [hden_ne]
      _ = d * (M : ℚ) := by rw [Rat.num_div_den d]; dsimp only [M]; push_cast; ring
  rcases hx_mul_int with ⟨a, ha⟩
  rcases hd_mul_int with ⟨b, hb⟩
  -- Double to N = 2 * M so m₁ = 2 a, m₂ = 2(M - a), k₁ = a - b, k₂ = (M - a) - b!
  have hb_pos : 0 < b := by
    have : (0 : ℚ) < (b : ℚ) := by rw [hb]; exact mul_pos hd0 hMR_pos
    exact_mod_cast this
  have hb_lt_a : b < a := by
    have : (b : ℚ) < (a : ℚ) := by rw [ha, hb]; exact mul_lt_mul_of_pos_right hx_gt_d hMR_pos
    exact_mod_cast this
  have hab_lt_M : a + b < M := by
    have : (a : ℚ) + (b : ℚ) < (M : ℚ) := by
      rw [ha, hb]
      have : x * (M : ℚ) + d * (M : ℚ) = (x + d) * (M : ℚ) := by ring
      rw [this]; exact (mul_lt_iff_lt_one_left hMR_pos).mpr (by linarith)
    exact_mod_cast this
  let m₁ : ℕ := 2 * a
  let m₂ : ℕ := 2 * (M - a)
  let k₁ : ℕ := a - b
  let k₂ : ℕ := M - a - b
  have hk₁ : 2 * k₁ < m₁ := by dsimp only [m₁, k₁]; omega
  have hk₂ : 2 * k₂ < m₂ := by dsimp only [m₂, k₂]; omega
  let N : ℕ := m₁ + m₂
  have hN_eq : N = 2 * M := by dsimp only [N, m₁, m₂]; omega
  have hN_pos : 0 < N := by rw [hN_eq]; exact Nat.mul_pos (by norm_num) hM_pos
  let e : Fin m₁ ⊕ Fin m₂ ≃ Fin N := finSumFinEquiv
  let G : SimpleGraph (Fin N) := (twoPartJoin m₁ k₁ m₂ k₂).map e.toEmbedding
  let _ : DecidableRel G.Adj := fun u v =>
    decidable_of_iff ((twoPartJoin m₁ k₁ m₂ k₂).Adj (e.symm u) (e.symm v)) (by
      simp only [G, SimpleGraph.map_adj]
      constructor
      · intro h; exact ⟨e.symm u, e.symm v, h, e.apply_symm_apply u, e.apply_symm_apply v⟩
      · rintro ⟨a', b', hab, ha', hb'⟩
        have h1 : a' = e.symm u := e.injective (by simpa using ha')
        have h2 : b' = e.symm v := e.injective (by simpa using hb')
        rwa [← h1, ← h2])
  have hiso : (twoPartJoin m₁ k₁ m₂ k₂) ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v; simp only [G, SimpleGraph.map_adj]
        constructor
        · rintro ⟨a', b', hab, ha', hb'⟩
          rwa [← e.injective ha', ← e.injective hb']
        · intro h; exact ⟨u, v, h, rfl, rfl⟩ }
  -- Casts to ℝ
  have haR : (a : ℝ) = (x : ℝ) * (M : ℝ) := by exact_mod_cast ha
  have hbR : (b : ℝ) = (d : ℝ) * (M : ℝ) := by exact_mod_cast hb
  have hm₁R : (m₁ : ℝ) = (x : ℝ) * (N : ℝ) := by
    have : (m₁ : ℝ) = 2 * (a : ℝ) := by dsimp only [m₁]; push_cast; ring
    have hNR : (N : ℝ) = 2 * (M : ℝ) := by rw [hN_eq]; push_cast; ring
    rw [this, haR, hNR]; ring
  have hm₂R : (m₂ : ℝ) = (1 - (x : ℝ)) * (N : ℝ) := by
    have : (m₁ : ℝ) + (m₂ : ℝ) = (N : ℝ) := by dsimp only [N]; push_cast; ring
    linarith [hm₁R]
  have hk₁R : 2 * (k₁ : ℝ) = ((x : ℝ) - (d : ℝ)) * (N : ℝ) := by
    have : (k₁ : ℝ) = (a : ℝ) - (b : ℝ) := by dsimp only [k₁]; rw [Nat.cast_sub (le_of_lt hb_lt_a)]
    have hNR : (N : ℝ) = 2 * (M : ℝ) := by rw [hN_eq]; push_cast; ring
    rw [this, haR, hbR, hNR]; ring
  have hk₂R : 2 * (k₂ : ℝ) = (1 - (x : ℝ) - (d : ℝ)) * (N : ℝ) := by
    have : (k₂ : ℝ) = (M : ℝ) - (a : ℝ) - (b : ℝ) := by
      dsimp only [k₂]; rw [Nat.cast_sub (by omega : b ≤ M - a), Nat.cast_sub (by omega : a ≤ M)]
    have hNR : (N : ℝ) = 2 * (M : ℝ) := by rw [hN_eq]; push_cast; ring
    rw [this, haR, hbR, hNR]; ring
  refine ⟨N, hN_pos, G, inferInstance, ?_, ?_⟩
  · intro v
    have hdeg_iso : G.degree v = (twoPartJoin m₁ k₁ m₂ k₂).degree (hiso.symm v) := by
      have h := hiso.degree_eq (hiso.symm v)
      rw [hiso.apply_symm_apply v] at h; exact h
    rw [hdeg_iso]
    cases hiso.symm v with
    | inl u =>
      rw [twoPartJoin_degree_inl hk₁ u]; push_cast; linarith [hk₁R, hm₂R]
    | inr u =>
      rw [twoPartJoin_degree_inr hk₂ u]; push_cast; linarith [hk₂R, hm₁R]
  · intro hdecG
    have hdecJ : HasFractionalCliqueDecomp (twoPartJoin m₁ k₁ m₂ k₂) r :=
      hasFractionalCliqueDecomp_of_equiv hiso.symm.toEquiv (fun u v => (hiso.symm.map_rel_iff (a := u) (b := v)).symm) hdecG
    refine twoPartJoin_not_decomp hr hk₁ hk₂ ?_ hdecJ
    have hxR : (x : ℝ) = (d : ℝ) / 2 + (1 - (d : ℝ)) / ((r : ℝ) - 1) := by
      dsimp only [x]; push_cast; ring
    have hrR : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr_ne : (r : ℝ) ≠ 0 := by linarith
    have hr1_ne : (r : ℝ) - 1 ≠ 0 := by linarith
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hid :
        (m₁ : ℝ) * (2 * (k₁ : ℝ)) -
        (2 / ((r : ℝ) - 1)) * ((m₁ : ℝ) * (2 * (k₁ : ℝ) + (m₂ : ℝ))) +
        (2 / ((r : ℝ) * ((r : ℝ) - 1))) *
          ((m₁ : ℝ) * (2 * (k₁ : ℝ) + (m₂ : ℝ)) + (m₂ : ℝ) * (2 * (k₂ : ℝ) + (m₁ : ℝ))) =
        -((N : ℝ) ^ 2 * F_poly r (d : ℝ) / (4 * (r : ℝ) * ((r : ℝ) - 1) ^ 2)) := by
      rw [hm₁R, hm₂R, hk₁R, hk₂R, hxR]
      dsimp only [F_poly]
      field_simp [hr_ne, hr1_ne]; ring
    rw [hid]
    have hpos : 0 < (N : ℝ) ^ 2 * F_poly r (d : ℝ) / (4 * (r : ℝ) * ((r : ℝ) - 1) ^ 2) := by
      have : (0 : ℝ) < (r : ℝ) := by linarith
      have : (0 : ℝ) < ((r : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
      positivity
    linarith

/-- Concrete $20,000$-vertex $16,808$-regular graph (`δ / n = 0.8404 > 21/25 = 0.84`) with NO
fractional $K_5$-decomposition, strictly beating the prior DHLP $K_5$ lower bound `21/25`! -/
theorem k5_explicit_witness_08404 :
    ∃ (G : SimpleGraph (Fin 20000)) (_ : DecidableRel G.Adj),
      (∀ v : Fin 20000, G.degree v = 16808) ∧
      ¬ HasFractionalCliqueDecomp G 5 := by
  let e : Fin 5798 ⊕ Fin 14202 ≃ Fin 20000 := finSumFinEquiv
  let G : SimpleGraph (Fin 20000) := (twoPartJoin 5798 1303 14202 5505).map e.toEmbedding
  let _ : DecidableRel G.Adj := fun u v =>
    decidable_of_iff ((twoPartJoin 5798 1303 14202 5505).Adj (e.symm u) (e.symm v)) (by
      simp only [G, SimpleGraph.map_adj]
      constructor
      · intro h; exact ⟨e.symm u, e.symm v, h, e.apply_symm_apply u, e.apply_symm_apply v⟩
      · rintro ⟨a', b', hab, ha', hb'⟩
        rwa [← e.injective (by simpa using ha' : e a' = e (e.symm u)),
             ← e.injective (by simpa using hb' : e b' = e (e.symm v))])
  have hiso : twoPartJoin 5798 1303 14202 5505 ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v; simp only [G, SimpleGraph.map_adj]
        exact ⟨fun ⟨_, _, hab, ha', hb'⟩ => by rwa [← e.injective ha', ← e.injective hb'],
               fun h => ⟨u, v, h, rfl, rfl⟩⟩ }
  refine ⟨G, inferInstance, ?_, ?_⟩
  · intro v
    have hdeg_iso : G.degree v = (twoPartJoin 5798 1303 14202 5505).degree (hiso.symm v) := by
      have h := hiso.degree_eq (hiso.symm v)
      rw [hiso.apply_symm_apply v] at h; exact h
    rw [hdeg_iso]
    cases hiso.symm v with
    | inl u => rw [twoPartJoin_degree_inl (by omega) u]
    | inr u => rw [twoPartJoin_degree_inr (by omega) u]
  · intro hdecG
    refine twoPartJoin_not_decomp (r := 5) (m₁ := 5798) (k₁ := 1303) (m₂ := 14202) (k₂ := 5505)
      (by omega) (by omega) (by omega) ?_
      (hasFractionalCliqueDecomp_of_equiv hiso.symm.toEquiv (fun u v => (hiso.symm.map_rel_iff (a := u) (b := v)).symm) hdecG)
    norm_num

/-- **Sharper $K_5$ Lower Bound (`(14 - 4√6)/5 ≈ 0.840408 > 21/25 = 0.84`)**: for every `ε > 0`,
there exists a finite regular simple graph `G` with degree fraction `≥ (14 - 4√6)/5 - ε` that
admits NO fractional $K_5$-decomposition. -/
theorem k5_lower_bound_beats_dhlp :
    ((21 : ℝ) / 25 < (14 - 4 * Real.sqrt 6) / 5) ∧
    (∀ ε > 0, ∃ (N : ℕ) (_ : 0 < N) (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
      (∀ v : Fin N, ((14 - 4 * Real.sqrt 6) / 5 - ε) * (N : ℝ) ≤ (G.degree v : ℝ)) ∧
      ¬ HasFractionalCliqueDecomp G 5) := by
  constructor
  · have hsq : (4 * Real.sqrt 6) ^ 2 < (49 / 5 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
    have hlt : 4 * Real.sqrt 6 < 49 / 5 := by nlinarith [Real.sqrt_nonneg 6]
    linarith
  · intro ε hε
    let d5 : ℝ := (4 * Real.sqrt 6 - 9) / 5
    have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hsqrt6_gt : (24 / 10 : ℝ) < Real.sqrt 6 := by nlinarith [Real.sqrt_nonneg 6]
    have hsqrt6_lt : Real.sqrt 6 < 245 / 100 := by nlinarith [Real.sqrt_nonneg 6]
    have hd5_lt : d5 < 1 / 5 := by dsimp only [d5]; linarith
    have hd5_pos : 0 < d5 := by dsimp only [d5]; linarith
    have hhi : d5 < min (d5 + ε) (1 / 5) := lt_min (by linarith) hd5_lt
    rcases exists_rat_btwn hhi with ⟨q, hq_gt, hq_lt⟩
    have hq_pos : (0 : ℚ) < q := by exact_mod_cast (lt_trans hd5_pos hq_gt)
    have hq_lt5 : q < 1 / (5 : ℚ) := by
      refine Rat.cast_lt (K := ℝ) |>.mp ?_
      push_cast; exact lt_of_lt_of_le hq_lt (min_le_right _ _)
    have hF_pos : 0 < F_poly 5 (q : ℝ) := by
      have hF5 : ∀ t : ℝ, F_poly 5 t = 20 * (t - d5) * (t + (9 + 4 * Real.sqrt 6) / 5) := fun t => by
        dsimp only [F_poly, d5]
        have : (20 : ℝ) * (t - (4 * Real.sqrt 6 - 9) / 5) * (t + (9 + 4 * Real.sqrt 6) / 5) =
            20 * t ^ 2 + 72 * t + 324 / 5 - 64 / 5 * Real.sqrt 6 ^ 2 := by ring
        rw [this, hsq6]; norm_num; ring
      rw [hF5 (q : ℝ)]
      have h1 : 0 < (q : ℝ) - d5 := by linarith
      have h2 : 0 < (q : ℝ) + (9 + 4 * Real.sqrt 6) / 5 := by linarith [Real.sqrt_nonneg 6]
      positivity
    rcases theorem_c_lower_bound (r := 5) (by omega) q hq_pos hq_lt5 hF_pos with
      ⟨N, hN, G, inst, hreg, hndec⟩
    refine ⟨N, hN, G, inst, fun v => ?_, hndec⟩
    rw [hreg v]
    have hq_le : (q : ℝ) < d5 + ε := lt_of_lt_of_le hq_lt (min_le_left _ _)
    have h1md : (14 - 4 * Real.sqrt 6) / 5 - ε ≤ 1 - (q : ℝ) := by dsimp only [d5] at hq_le; linarith
    exact mul_le_mul_of_nonneg_right h1md (Nat.cast_nonneg N)

end OccupancyObstruction

/-! ### 2. Section 7: Exact Three-Part $K_4$ Threshold $6 - 3\sqrt{3}$ -/

section ThreePartExact

/-- Regular bipartite circulant graph on `Fin m ⊕ Fin m` of degree `d` (`d ≤ m`):
always triangle-free (bipartite) and `d`-regular on `2 * m` vertices! -/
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

lemma bipCircGraph_triangleFree (m d : ℕ) : (bipCircGraph m d).CliqueFree 3 := by
  intro s hs
  have hcard : s.card = 3 := hs.2
  have h1 : 1 < s.card := by omega
  rcases Finset.one_lt_card.mp h1 with ⟨u, hu, v, hv, huv⟩
  have h2 : (s.erase u).erase v |>.Nonempty := by
    have : ((s.erase u).erase v).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
          Finset.card_erase_of_mem hu, hcard]
    exact Finset.card_pos.mp (by omega)
  rcases h2 with ⟨w, hw⟩
  have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
  have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
  have hws : w ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
  have h_uv := hs.1 hu hv huv
  have h_uw := hs.1 hu hws hwu.symm
  have h_vw := hs.1 hv hws hwv.symm
  cases u <;> cases v <;> cases w <;> simp [bipCircGraph] at h_uv h_uw h_vw

lemma bipCircGraph_degree {m d : ℕ} (hdm : d ≤ m) (u : Fin m ⊕ Fin m) :
    (bipCircGraph m d).degree u = d := by
  by_cases hm0 : m = 0
  · subst hm0; cases u with | inl a => exact Fin.elim0 a | inr a => exact Fin.elim0 a
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases u with
  | inl a =>
    let f : Fin d → Fin m ⊕ Fin m := fun j => Sum.inr ⟨(a.1 + j.1) % m, Nat.mod_lt _ hm⟩
    have hf_mod : ∀ j : Fin d, ((a.1 + j.1) % m + m - a.1) % m = j.1 := by
      intro j
      have ha := a.2; have hj := j.2
      by_cases hw : a.1 + j.1 < m
      · rw [Nat.mod_eq_of_lt hw]
        have : a.1 + j.1 + m - a.1 = m + j.1 := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · have hmod : (a.1 + j.1) % m = a.1 + j.1 - m := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : a.1 + j.1 - m + m - a.1 = j.1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    have hEq : (bipCircGraph m d).neighborFinset (Sum.inl a) = Finset.univ.image f := by
      ext v
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      cases v with
      | inl _ => simp [bipCircGraph, f]
      | inr b =>
        simp only [bipCircGraph, f, Sum.inr.injEq]
        constructor
        · intro hlt
          refine ⟨⟨(b.1 + m - a.1) % m, hlt⟩, Fin.ext ?_⟩
          dsimp only
          have ha := a.2; have hb := b.2
          by_cases hba : a.1 ≤ b.1
          · have hm1 : (b.1 + m - a.1) % m = b.1 - a.1 := by
              have : b.1 + m - a.1 = (b.1 - a.1) + m := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm1]; have : a.1 + (b.1 - a.1) = b.1 := by omega
            rw [this, Nat.mod_eq_of_lt hb]
          · have hm1 : (b.1 + m - a.1) % m = b.1 + m - a.1 := Nat.mod_eq_of_lt (by omega)
            rw [hm1]; have : a.1 + (b.1 + m - a.1) = b.1 + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
        · rintro ⟨j, rfl⟩; rw [hf_mod j]; exact j.2
    have hfinj : Function.Injective f := fun j₁ j₂ h => by
      have hv : (a.1 + j₁.1) % m = (a.1 + j₂.1) % m := congr_arg Fin.val (Sum.inr.inj h)
      have h1 := hf_mod j₁; have h2 := hf_mod j₂; rw [hv] at h1; exact Fin.ext (by omega)
    rw [hEq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  | inr b =>
    let f : Fin d → Fin m ⊕ Fin m := fun j => Sum.inl ⟨(b.1 + m - j.1) % m, Nat.mod_lt _ hm⟩
    have hf_mod : ∀ j : Fin d, (b.1 + m - (b.1 + m - j.1) % m) % m = j.1 := by
      intro j
      have hb := b.2; have hj := j.2
      by_cases hjb : j.1 ≤ b.1
      · have hmod : (b.1 + m - j.1) % m = b.1 - j.1 := by
          have : b.1 + m - j.1 = (b.1 - j.1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : b.1 + m - (b.1 - j.1) = m + j.1 := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega : b.1 + m - j.1 < m)]
        have : b.1 + m - (b.1 + m - j.1) = j.1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    have hEq : (bipCircGraph m d).neighborFinset (Sum.inr b) = Finset.univ.image f := by
      ext v
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      cases v with
      | inr _ => simp [bipCircGraph, f]
      | inl a =>
        simp only [bipCircGraph, f, Sum.inl.injEq]
        constructor
        · intro hlt
          refine ⟨⟨(b.1 + m - a.1) % m, hlt⟩, Fin.ext ?_⟩
          dsimp only
          have ha := a.2; have hb := b.2
          by_cases hab : a.1 ≤ b.1
          · have hm1 : (b.1 + m - a.1) % m = b.1 - a.1 := by
              have : b.1 + m - a.1 = (b.1 - a.1) + m := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm1]; have : b.1 + m - (b.1 - a.1) = a.1 + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
          · have hm1 : (b.1 + m - a.1) % m = b.1 + m - a.1 := Nat.mod_eq_of_lt (by omega)
            rw [hm1]; have : b.1 + m - (b.1 + m - a.1) = a.1 := by omega
            rw [this, Nat.mod_eq_of_lt ha]
        · rintro ⟨j, rfl⟩; rw [hf_mod j]; exact j.2
    have hfinj : Function.Injective f := fun j₁ j₂ h => by
      have hv : (b.1 + m - j₁.1) % m = (b.1 + m - j₂.1) % m := congr_arg Fin.val (Sum.inl.inj h)
      have h1 := hf_mod j₁; have h2 := hf_mod j₂; rw [hv] at h1; exact Fin.ext (by omega)
    rw [hEq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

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

private lemma degree_eq_sum_ite_nat {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (u : α) :
    G.degree u = ∑ v : α, if G.Adj u v then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]

lemma threePartJoin_degrees {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (H₃ : SimpleGraph V₃)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] [DecidableRel H₃.Adj] :
    (∀ a : V₁, (threePartJoin H₁ H₂ H₃).degree (Sum.inl a) = H₁.degree a + Fintype.card V₂ + Fintype.card V₃) ∧
    (∀ a : V₂, (threePartJoin H₁ H₂ H₃).degree (Sum.inr (Sum.inl a)) = H₂.degree a + Fintype.card V₁ + Fintype.card V₃) ∧
    (∀ a : V₃, (threePartJoin H₁ H₂ H₃).degree (Sum.inr (Sum.inr a)) = H₃.degree a + Fintype.card V₁ + Fintype.card V₂) := by
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_⟩
  · rw [degree_eq_sum_ite_nat, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [threePartJoin, ↓reduceIte, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      ← degree_eq_sum_ite_nat]
    omega
  · rw [degree_eq_sum_ite_nat, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [threePartJoin, ↓reduceIte, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      ← degree_eq_sum_ite_nat]
    omega
  · rw [degree_eq_sum_ite_nat, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [threePartJoin, ↓reduceIte, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      ← degree_eq_sum_ite_nat]
    omega

/-- Any `k`-regular triangle-free graph on a nonempty `V` satisfies `2 * k ≤ |V|`. -/
lemma regular_triangleFree_two_mul_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ}
    (hVpos : 0 < Fintype.card V)
    (hreg : ∀ v : V, H.degree v = k) (htf : H.CliqueFree 3) :
    2 * k ≤ Fintype.card V := by
  by_cases hk : k = 0
  · subst hk; omega
  rcases Fintype.card_pos_iff.mp hVpos with ⟨u⟩
  have hdu : 0 < (H.neighborFinset u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u]; omega
  rcases Finset.card_pos.mp hdu with ⟨v, hv⟩
  have huv : H.Adj u v := (SimpleGraph.mem_neighborFinset H u v).mp hv
  have hdisj : Disjoint (H.neighborFinset u) (H.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hwu hwv
    have huw : H.Adj u w := (SimpleGraph.mem_neighborFinset H u w).mp hwu
    have hvw : H.Adj v w := (SimpleGraph.mem_neighborFinset H v w).mp hwv
    have hne1 : u ≠ v := H.ne_of_adj huv
    have hne2 : u ≠ w := H.ne_of_adj huw
    have hne3 : v ≠ w := H.ne_of_adj hvw
    have hcl : H.IsNClique 3 {u, v, w} := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact huv
        · exact huw
        · exact (H.adj_comm _ _).mp huv
        · exact absurd rfl hab
        · exact hvw
        · exact (H.adj_comm _ _).mp huw
        · exact (H.adj_comm _ _).mp hvw
        · exact absurd rfl hab
      · rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
            Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
    exact htf {u, v, w} hcl
  have hcard : (H.neighborFinset u ∪ H.neighborFinset v).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree, hreg u, hreg v] at hcard
  omega

private lemma hcl_card_le1 {α : Type*} (H : SimpleGraph α) (S : Finset α) (hle : S.card ≤ 1) :
    H.IsClique (S : Set α) := by
  intro u hu v hv huv
  have hgt : 1 < S.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv⟩
  omega

open Classical in
private lemma hcount_edges_through {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (k : ℕ) (hreg : ∀ v : α, H.degree v = k) (u : α) :
    (Finset.univ.filter (fun S : Finset α => H.IsNClique 2 S ∧ u ∈ S)).card = k := by
  rw [← hreg u, ← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij (fun v _ => ({u, v} : Finset α)) ?_ ?_ ?_
  · intro v hv
    have huv : H.Adj u v := (SimpleGraph.mem_neighborFinset H u v).mp hv
    have hne : u ≠ v := H.ne_of_adj huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨?_, ?_⟩, by simp⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact huv
      · exact (H.adj_comm _ _).mp huv
      · exact absurd rfl hab
    · rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
  · intro v₁ hv₁ v₂ hv₂ heq
    have hne1 : u ≠ v₁ := H.ne_of_adj ((SimpleGraph.mem_neighborFinset H u v₁).mp hv₁)
    have hv1_in : v₁ ∈ ({u, v₂} : Finset α) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1_in
    rcases hv1_in with h | h
    · exact absurd h.symm hne1
    · exact h
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rcases hS with ⟨hcl, huS⟩
    have herase_card : (S.erase u).card = 1 := by
      rw [Finset.card_erase_of_mem huS, hcl.2]
    rcases Finset.card_eq_one.mp herase_card with ⟨v, hv_eq⟩
    have hv_mem : v ∈ S.erase u := by rw [hv_eq]; simp
    have hvu : v ≠ u := (Finset.mem_erase.mp hv_mem).1
    have hvS : v ∈ S := (Finset.mem_erase.mp hv_mem).2
    refine ⟨v, (SimpleGraph.mem_neighborFinset H u v).mpr (hcl.1 huS hvS hvu.symm), ?_⟩
    ext x
    by_cases hxu : x = u
    · subst hxu; simp [huS]
    · have : x ∈ S ↔ x ∈ S.erase u := by simp [Finset.mem_erase, hxu]
      rw [this, hv_eq]; simp [hxu]

open Classical in
private lemma hcount_edges {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (k : ℕ) (hreg : ∀ v : α, H.degree v = k) :
    ((Finset.univ.filter (fun S : Finset α => H.IsNClique 2 S)).card : ℝ) =
    (Fintype.card α : ℝ) * (k : ℝ) / 2 := by
  have h2 : 2 * (Finset.univ.filter (fun S : Finset α => H.IsNClique 2 S)).card =
      Fintype.card α * k := by
    have hL : ∑ S ∈ Finset.univ.filter (fun S : Finset α => H.IsNClique 2 S), S.card =
        2 * (Finset.univ.filter (fun S : Finset α => H.IsNClique 2 S)).card := by
      calc ∑ S ∈ Finset.univ.filter (fun S : Finset α => H.IsNClique 2 S), S.card
          = ∑ _S ∈ Finset.univ.filter (fun S : Finset α => H.IsNClique 2 S), 2 :=
            Finset.sum_congr rfl fun S hS => (Finset.mem_filter.mp hS).2.2
        _ = (Finset.univ.filter (fun S : Finset α => H.IsNClique 2 S)).card * 2 := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * _ := mul_comm _ _
    rw [← hL]
    have h1 : ∀ S : Finset α, S.card = ∑ u : α, if u ∈ S then 1 else 0 := fun S => by
      rw [← Finset.sum_filter]; simp
    simp_rw [h1, Finset.sum_filter]
    have hpush : ∀ S : Finset α, (if H.IsNClique 2 S then ∑ u : α, if u ∈ S then 1 else 0 else 0) =
        ∑ u : α, if H.IsNClique 2 S then if u ∈ S then 1 else 0 else 0 := fun S => by
      split_ifs <;> simp
    simp_rw [hpush]
    rw [Finset.sum_comm]
    calc ∑ u : α, ∑ S : Finset α, (if H.IsNClique 2 S then if u ∈ S then 1 else 0 else 0)
        = ∑ u : α, (Finset.univ.filter (fun S : Finset α => H.IsNClique 2 S ∧ u ∈ S)).card := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hite : ∀ S : Finset α, (if H.IsNClique 2 S then if u ∈ S then 1 else 0 else 0) =
              if H.IsNClique 2 S ∧ u ∈ S then 1 else 0 := fun S => by
            by_cases a : H.IsNClique 2 S <;> by_cases b : u ∈ S <;> simp [a, b]
          simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ _u : α, k := Finset.sum_congr rfl fun u _ => hcount_edges_through H k hreg u
      _ = Fintype.card α * k := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have h2R : (2 : ℝ) * ((Finset.univ.filter (fun S : Finset α => H.IsNClique 2 S)).card : ℝ) =
      (Fintype.card α : ℝ) * (k : ℝ) := by exact_mod_cast h2
  linarith

open Classical in
private lemma hcount_edges_pair {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj] {u v : α} (huv : H.Adj u v) :
    (Finset.univ.filter (fun S : Finset α => H.IsNClique 2 S ∧ u ∈ S ∧ v ∈ S)).card = 1 := by
  have hne : u ≠ v := H.ne_of_adj huv
  have hEq : Finset.univ.filter (fun S : Finset α => H.IsNClique 2 S ∧ u ∈ S ∧ v ∈ S) = {{u, v}} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hcl, huS, hvS⟩
      have hsub : ({u, v} : Finset α) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcard : ({u, v} : Finset α).card = S.card := by
        rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton, hcl.2]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    · rintro rfl
      refine ⟨⟨?_, ?_⟩, by simp, by simp⟩
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact huv
        · exact (H.adj_comm _ _).mp huv
        · exact absurd rfl hab
      · rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
  rw [hEq, Finset.card_singleton]

open Classical in
private lemma hcount_empty {α : Type*} [Fintype α] [DecidableEq α] :
    (Finset.univ.filter (fun S : Finset α => S.card = 0)).card = 1 := by
  have hEq : Finset.univ.filter (fun S : Finset α => S.card = 0) = {∅} := by
    ext S; simp [Finset.card_eq_zero]
  rw [hEq, Finset.card_singleton]

open Classical in
private lemma hcount_singletons {α : Type*} [Fintype α] [DecidableEq α] :
    (Finset.univ.filter (fun S : Finset α => S.card = 1)).card = Fintype.card α := by
  symm
  refine Finset.card_bij (fun a _ => ({a} : Finset α)) ?_ ?_ ?_
  · intro a _; simp
  · intro a _ b _ h; exact Finset.singleton_injective h
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rcases Finset.card_eq_one.mp hS with ⟨a, rfl⟩
    exact ⟨a, Finset.mem_univ a, rfl⟩

open Classical in
private lemma hcount_singleton_through {α : Type*} [Fintype α] [DecidableEq α] (u : α) :
    (Finset.univ.filter (fun S : Finset α => S.card = 1 ∧ u ∈ S)).card = 1 := by
  have hEq : Finset.univ.filter (fun S : Finset α => S.card = 1 ∧ u ∈ S) = {{u}} := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, hu⟩
      rcases Finset.card_eq_one.mp hc with ⟨a, rfl⟩
      rw [Finset.mem_singleton] at hu; rw [hu]
    · rintro rfl; simp
  rw [hEq, Finset.card_singleton]

open Classical in
private lemma hzero_card {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    (Finset.univ.filter (fun S : Finset α => S.card = 0 ∧ a ∈ S)).card = 0 := by
  rw [Finset.card_eq_zero]; ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro ⟨hc, ha⟩; rw [Finset.card_eq_zero.mp hc] at ha; exact Finset.notMem_empty a ha

open Classical in
private lemma hzero_pair {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (hab : a ≠ b) :
    (Finset.univ.filter (fun S : Finset α => S.card ≤ 1 ∧ a ∈ S ∧ b ∈ S)).card = 0 := by
  rw [Finset.card_eq_zero]; ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro ⟨hc, ha, hb⟩; have := Finset.one_lt_card.mpr ⟨_, ha, _, hb, hab⟩; omega

set_option maxHeartbeats 600000 in
private lemma three_part_profile_decomp {V₁ V₂ V₃ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype V₃] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (H₃ : SimpleGraph V₃)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] [DecidableRel H₃.Adj]
    (h1ne : 0 < Fintype.card V₁) (h2ne : 0 < Fintype.card V₂) (h3ne : 0 < Fintype.card V₃)
    (k₁ k₂ k₃ : ℕ)
    (hr₁ : ∀ v, H₁.degree v = k₁) (hr₂ : ∀ v, H₂.degree v = k₂) (hr₃ : ∀ v, H₃.degree v = k₃)
    (hk₁_pos : 0 < (k₁ : ℝ)) (hk₂_pos : 0 < (k₂ : ℝ)) (hk₃_pos : 0 < (k₃ : ℝ))
    (P₁ P₂ P₃ Y₁ Y₂ Y₃ : ℝ)
    (hP₁_nn : 0 ≤ P₁) (hP₂_nn : 0 ≤ P₂) (hP₃_nn : 0 ≤ P₃)
    (hY₁_nn : 0 ≤ Y₁) (hY₂_nn : 0 ≤ Y₂) (hY₃_nn : 0 ≤ Y₃)
    (hid_b₁ : P₂ + P₃ + Y₁ = (Fintype.card V₁ : ℝ) * (k₁ : ℝ) / (2 * ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) + (Fintype.card V₃ : ℝ)) ^ 2))
    (hid_b₂ : P₁ + P₃ + Y₂ = (Fintype.card V₂ : ℝ) * (k₂ : ℝ) / (2 * ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) + (Fintype.card V₃ : ℝ)) ^ 2))
    (hid_b₃ : P₁ + P₂ + Y₃ = (Fintype.card V₃ : ℝ) * (k₃ : ℝ) / (2 * ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) + (Fintype.card V₃ : ℝ)) ^ 2))
    (hid_x₁₂ : 4 * P₃ + 2 * Y₁ + 2 * Y₂ + Y₃ = ((Fintype.card V₁ : ℝ) / ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) + (Fintype.card V₃ : ℝ))) * ((Fintype.card V₂ : ℝ) / ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) + (Fintype.card V₃ : ℝ))))
    (hid_x₁₃ : 4 * P₂ + 2 * Y₁ + Y₂ + 2 * Y₃ = ((Fintype.card V₁ : ℝ) / ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) + (Fintype.card V₃ : ℝ))) * ((Fintype.card V₃ : ℝ) / ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) + (Fintype.card V₃ : ℝ))))
    (hid_x₂₃ : 4 * P₁ + Y₁ + 2 * Y₂ + 2 * Y₃ = ((Fintype.card V₂ : ℝ) / ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) + (Fintype.card V₃ : ℝ))) * ((Fintype.card V₃ : ℝ) / ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) + (Fintype.card V₃ : ℝ)))) :
    HasFractionalCliqueDecomp (threePartJoin H₁ H₂ H₃) 4 := by
  classical
  set n₁ : ℝ := (Fintype.card V₁ : ℝ)
  set n₂ : ℝ := (Fintype.card V₂ : ℝ)
  set n₃ : ℝ := (Fintype.card V₃ : ℝ)
  set n : ℝ := n₁ + n₂ + n₃
  have hn₁_pos : 0 < n₁ := Nat.cast_pos.mpr h1ne
  have hn₂_pos : 0 < n₂ := Nat.cast_pos.mpr h2ne
  have hn₃_pos : 0 < n₃ := Nat.cast_pos.mpr h3ne
  have hn_pos : 0 < n := by dsimp only [n]; linarith
  set x₁ : ℝ := n₁ / n
  set x₂ : ℝ := n₂ / n
  set x₃ : ℝ := n₃ / n
  set b₁ : ℝ := n₁ * (k₁ : ℝ) / (2 * n ^ 2)
  set b₂ : ℝ := n₂ * (k₂ : ℝ) / (2 * n ^ 2)
  set b₃ : ℝ := n₃ * (k₃ : ℝ) / (2 * n ^ 2)
  set e₁ : ℝ := n₁ * (k₁ : ℝ) / 2
  set e₂ : ℝ := n₂ * (k₂ : ℝ) / 2
  set e₃ : ℝ := n₃ * (k₃ : ℝ) / 2
  have he₁_pos : 0 < e₁ := by dsimp only [e₁]; positivity
  have he₂_pos : 0 < e₂ := by dsimp only [e₂]; positivity
  have he₃_pos : 0 < e₃ := by dsimp only [e₃]; positivity
  -- Bijection (Finset V₁ × Finset V₂ × Finset V₃) ≃ Finset (V₁ ⊕ V₂ ⊕ V₃)
  let G := threePartJoin H₁ H₂ H₃
  let part1 (Q : Finset (V₁ ⊕ V₂ ⊕ V₃)) : Finset V₁ := Finset.univ.filter (fun a => Sum.inl a ∈ Q)
  let part2 (Q : Finset (V₁ ⊕ V₂ ⊕ V₃)) : Finset V₂ := Finset.univ.filter (fun a => Sum.inr (Sum.inl a) ∈ Q)
  let part3 (Q : Finset (V₁ ⊕ V₂ ⊕ V₃)) : Finset V₃ := Finset.univ.filter (fun a => Sum.inr (Sum.inr a) ∈ Q)
  let pack3 (p : Finset V₁ × Finset V₂ × Finset V₃) : Finset (V₁ ⊕ V₂ ⊕ V₃) :=
    p.1.image Sum.inl ∪ p.2.1.image (fun x => Sum.inr (Sum.inl x)) ∪ p.2.2.image (fun x => Sum.inr (Sum.inr x))
  let unpack3 (Q : Finset (V₁ ⊕ V₂ ⊕ V₃)) : Finset V₁ × Finset V₂ × Finset V₃ := (part1 Q, part2 Q, part3 Q)
  have hpack_inv1 : ∀ p, unpack3 (pack3 p) = p := by
    rintro ⟨S₁, S₂, S₃⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext a; simp [unpack3, part1, pack3]
    · ext a; simp [unpack3, part2, pack3]
    · ext a; simp [unpack3, part3, pack3]
  have hpack_inv2 : ∀ Q, pack3 (unpack3 Q) = Q := by
    intro Q; ext v
    rcases v with a | (a | a) <;> simp [pack3, unpack3, part1, part2, part3]
  let eqv3 : (Finset V₁ × Finset V₂ × Finset V₃) ≃ Finset (V₁ ⊕ V₂ ⊕ V₃) :=
    { toFun := pack3, invFun := unpack3, left_inv := hpack_inv1, right_inv := hpack_inv2 }
  -- Helper: any triple (S₁, S₂, S₃) of cliques (size 0, 1, or 2-clique) with sum of sizes = 4 gives a 4-clique in G
  have hisNClique_pack : ∀ (S₁ : Finset V₁) (S₂ : Finset V₂) (S₃ : Finset V₃),
      H₁.IsClique (S₁ : Set V₁) → H₂.IsClique (S₂ : Set V₂) → H₃.IsClique (S₃ : Set V₃) →
      S₁.card + S₂.card + S₃.card = 4 → G.IsNClique 4 (pack3 (S₁, S₂, S₃)) := by
    intro S₁ S₂ S₃ hc₁ hc₂ hc₃ hsum
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.mem_coe, pack3, Finset.mem_union, Finset.mem_image] at hu hv
      rcases hu with (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩ <;>
        rcases hv with (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩
      · exact hc₁ ha hb (fun h => huv (by rw [h]))
      · exact trivial
      · exact trivial
      · exact trivial
      · exact hc₂ ha hb (fun h => huv (by rw [h]))
      · exact trivial
      · exact trivial
      · exact trivial
      · exact hc₃ ha hb (fun h => huv (by rw [h]))
    · have hd12 : Disjoint (S₁.image (Sum.inl : V₁ → V₁ ⊕ V₂ ⊕ V₃))
          (S₂.image (fun x : V₂ => (Sum.inr (Sum.inl x) : V₁ ⊕ V₂ ⊕ V₃))) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
      have hd123 : Disjoint (S₁.image (Sum.inl : V₁ → V₁ ⊕ V₂ ⊕ V₃) ∪
            S₂.image (fun x : V₂ => (Sum.inr (Sum.inl x) : V₁ ⊕ V₂ ⊕ V₃)))
          (S₃.image (fun x : V₃ => (Sum.inr (Sum.inr x) : V₁ ⊕ V₂ ⊕ V₃))) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
        rcases Finset.mem_union.mp h1 with h1a | h1b
        · rcases Finset.mem_image.mp h1a with ⟨_, _, h⟩; cases h
        · rcases Finset.mem_image.mp h1b with ⟨_, _, h⟩; cases h
      dsimp only [pack3]
      rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)),
          Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)), hsum]
  -- Define the 6 nonnegative profile weight functions on Finset (V₁ ⊕ V₂ ⊕ V₃)
  let cP₁ : ℝ := P₁ * n ^ 2 / (e₂ * e₃)
  let cP₂ : ℝ := P₂ * n ^ 2 / (e₁ * e₃)
  let cP₃ : ℝ := P₃ * n ^ 2 / (e₁ * e₂)
  let cY₁ : ℝ := Y₁ * n ^ 2 / (e₁ * n₂ * n₃)
  let cY₂ : ℝ := Y₂ * n ^ 2 / (n₁ * e₂ * n₃)
  let cY₃ : ℝ := Y₃ * n ^ 2 / (n₁ * n₂ * e₃)
  let wP₁ (Q : Finset (V₁ ⊕ V₂ ⊕ V₃)) : ℝ :=
    if (part1 Q).card = 0 ∧ H₂.IsNClique 2 (part2 Q) ∧ H₃.IsNClique 2 (part3 Q) then cP₁ else 0
  let wP₂ (Q : Finset (V₁ ⊕ V₂ ⊕ V₃)) : ℝ :=
    if H₁.IsNClique 2 (part1 Q) ∧ (part2 Q).card = 0 ∧ H₃.IsNClique 2 (part3 Q) then cP₂ else 0
  let wP₃ (Q : Finset (V₁ ⊕ V₂ ⊕ V₃)) : ℝ :=
    if H₁.IsNClique 2 (part1 Q) ∧ H₂.IsNClique 2 (part2 Q) ∧ (part3 Q).card = 0 then cP₃ else 0
  let wY₁ (Q : Finset (V₁ ⊕ V₂ ⊕ V₃)) : ℝ :=
    if H₁.IsNClique 2 (part1 Q) ∧ (part2 Q).card = 1 ∧ (part3 Q).card = 1 then cY₁ else 0
  let wY₂ (Q : Finset (V₁ ⊕ V₂ ⊕ V₃)) : ℝ :=
    if (part1 Q).card = 1 ∧ H₂.IsNClique 2 (part2 Q) ∧ (part3 Q).card = 1 then cY₂ else 0
  let wY₃ (Q : Finset (V₁ ⊕ V₂ ⊕ V₃)) : ℝ :=
    if (part1 Q).card = 1 ∧ (part2 Q).card = 1 ∧ H₃.IsNClique 2 (part3 Q) then cY₃ else 0
  let w (Q : Finset (V₁ ⊕ V₂ ⊕ V₃)) : ℝ := wP₁ Q + wP₂ Q + wP₃ Q + wY₁ Q + wY₂ Q + wY₃ Q
  have hcP₁ : 0 ≤ cP₁ := div_nonneg (mul_nonneg hP₁_nn (sq_nonneg _)) (le_of_lt (mul_pos he₂_pos he₃_pos))
  have hcP₂ : 0 ≤ cP₂ := div_nonneg (mul_nonneg hP₂_nn (sq_nonneg _)) (le_of_lt (mul_pos he₁_pos he₃_pos))
  have hcP₃ : 0 ≤ cP₃ := div_nonneg (mul_nonneg hP₃_nn (sq_nonneg _)) (le_of_lt (mul_pos he₁_pos he₂_pos))
  have hcY₁ : 0 ≤ cY₁ := div_nonneg (mul_nonneg hY₁_nn (sq_nonneg _)) (le_of_lt (mul_pos (mul_pos he₁_pos hn₂_pos) hn₃_pos))
  have hcY₂ : 0 ≤ cY₂ := div_nonneg (mul_nonneg hY₂_nn (sq_nonneg _)) (le_of_lt (mul_pos (mul_pos hn₁_pos he₂_pos) hn₃_pos))
  have hcY₃ : 0 ≤ cY₃ := div_nonneg (mul_nonneg hY₃_nn (sq_nonneg _)) (le_of_lt (mul_pos (mul_pos hn₁_pos hn₂_pos) he₃_pos))
  -- Helper: sum of a product-factored indicator over Finset (V₁ ⊕ V₂ ⊕ V₃)
  have hsum_prod3 : ∀ (p₁ : Finset V₁ → Prop) (p₂ : Finset V₂ → Prop) (p₃ : Finset V₃ → Prop)
      [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p₃] (c : ℝ),
      (∑ Q : Finset (V₁ ⊕ V₂ ⊕ V₃), if p₁ (part1 Q) ∧ p₂ (part2 Q) ∧ p₃ (part3 Q) then c else 0) =
      ((Finset.univ.filter p₁).card : ℝ) * ((Finset.univ.filter p₂).card : ℝ) *
        ((Finset.univ.filter p₃).card : ℝ) * c := by
    intro p₁ p₂ p₃ _ _ _ c
    rw [← Fintype.sum_equiv eqv3
      (fun t => if p₁ t.1 ∧ p₂ t.2.1 ∧ p₃ t.2.2 then c else 0)
      (fun Q => if p₁ (part1 Q) ∧ p₂ (part2 Q) ∧ p₃ (part3 Q) then c else 0)
      (fun ⟨S₁, S₂, S₃⟩ => by
        have h := hpack_inv1 (S₁, S₂, S₃)
        have h1 : part1 (pack3 (S₁, S₂, S₃)) = S₁ := congr_arg Prod.fst h
        have h2 : part2 (pack3 (S₁, S₂, S₃)) = S₂ := congr_arg (fun x => x.2.1) h
        have h3 : part3 (pack3 (S₁, S₂, S₃)) = S₃ := congr_arg (fun x => x.2.2) h
        simp only [eqv3, Equiv.coe_fn_mk, h1, h2, h3])]
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl (fun S₁ _ => Fintype.sum_prod_type _)]
    have hsplit : ∀ S₁ : Finset V₁,
        (∑ S₂ : Finset V₂, ∑ S₃ : Finset V₃, if p₁ S₁ ∧ p₂ S₂ ∧ p₃ S₃ then c else 0) =
        (if p₁ S₁ then (1 : ℝ) else 0) *
          (((Finset.univ.filter p₂).card : ℝ) * ((Finset.univ.filter p₃).card : ℝ) * c) := by
      intro S₁
      by_cases h1 : p₁ S₁
      · simp only [h1, true_and, ↓reduceIte, one_mul]
        have h2 : ∀ S₂ : Finset V₂, (∑ S₃ : Finset V₃, if p₂ S₂ ∧ p₃ S₃ then c else 0) =
            (if p₂ S₂ then (1 : ℝ) else 0) * (((Finset.univ.filter p₃).card : ℝ) * c) := by
          intro S₂
          by_cases h2' : p₂ S₂
          · simp only [h2', true_and, ↓reduceIte, one_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          · simp [h2']
        simp_rw [h2, ← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, mul_assoc]
      · simp [h1]
    simp_rw [hsplit, ← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, mul_assoc]
  -- Assemble HasFractionalCliqueDecomp G 4!
  refine ⟨w, ?_, ?_, ?_⟩
  · intro Q
    have h1 : 0 ≤ wP₁ Q := by dsimp only [wP₁]; split_ifs <;> linarith
    have h2 : 0 ≤ wP₂ Q := by dsimp only [wP₂]; split_ifs <;> linarith
    have h3 : 0 ≤ wP₃ Q := by dsimp only [wP₃]; split_ifs <;> linarith
    have h4 : 0 ≤ wY₁ Q := by dsimp only [wY₁]; split_ifs <;> linarith
    have h5 : 0 ≤ wY₂ Q := by dsimp only [wY₂]; split_ifs <;> linarith
    have h6 : 0 ≤ wY₃ Q := by dsimp only [wY₃]; split_ifs <;> linarith
    dsimp only [w]; linarith
  · intro Q hne
    have hpackQ : Q = pack3 (part1 Q, part2 Q, part3 Q) := (hpack_inv2 Q).symm
    rw [hpackQ]
    by_cases h1 : (part1 Q).card = 0 ∧ H₂.IsNClique 2 (part2 Q) ∧ H₃.IsNClique 2 (part3 Q)
    · exact hisNClique_pack _ _ _ (hcl_card_le1 H₁ (part1 Q) (by omega)) h1.2.1.1 h1.2.2.1 (by rw [h1.1, h1.2.1.2, h1.2.2.2])
    by_cases h2 : H₁.IsNClique 2 (part1 Q) ∧ (part2 Q).card = 0 ∧ H₃.IsNClique 2 (part3 Q)
    · exact hisNClique_pack _ _ _ h2.1.1 (hcl_card_le1 H₂ (part2 Q) (by omega)) h2.2.2.1 (by rw [h2.1.2, h2.2.1, h2.2.2.2])
    by_cases h3 : H₁.IsNClique 2 (part1 Q) ∧ H₂.IsNClique 2 (part2 Q) ∧ (part3 Q).card = 0
    · exact hisNClique_pack _ _ _ h3.1.1 h3.2.1.1 (hcl_card_le1 H₃ (part3 Q) (by omega)) (by rw [h3.1.2, h3.2.1.2, h3.2.2])
    by_cases h4 : H₁.IsNClique 2 (part1 Q) ∧ (part2 Q).card = 1 ∧ (part3 Q).card = 1
    · exact hisNClique_pack _ _ _ h4.1.1 (hcl_card_le1 H₂ (part2 Q) (by omega)) (hcl_card_le1 H₃ (part3 Q) (by omega))
        (by rw [h4.1.2, h4.2.1, h4.2.2])
    by_cases h5 : (part1 Q).card = 1 ∧ H₂.IsNClique 2 (part2 Q) ∧ (part3 Q).card = 1
    · exact hisNClique_pack _ _ _ (hcl_card_le1 H₁ (part1 Q) (by omega)) h5.2.1.1 (hcl_card_le1 H₃ (part3 Q) (by omega))
        (by rw [h5.1, h5.2.1.2, h5.2.2])
    by_cases h6 : (part1 Q).card = 1 ∧ (part2 Q).card = 1 ∧ H₃.IsNClique 2 (part3 Q)
    · exact hisNClique_pack _ _ _ (hcl_card_le1 H₁ (part1 Q) (by omega)) (hcl_card_le1 H₂ (part2 Q) (by omega)) h6.2.2.1
        (by rw [h6.1, h6.2.1, h6.2.2.2])
    exfalso; apply hne
    have z1 : wP₁ Q = 0 := by dsimp only [wP₁]; exact ite_eq_right_iff.mpr fun h => absurd h h1
    have z2 : wP₂ Q = 0 := by dsimp only [wP₂]; exact ite_eq_right_iff.mpr fun h => absurd h h2
    have z3 : wP₃ Q = 0 := by dsimp only [wP₃]; exact ite_eq_right_iff.mpr fun h => absurd h h3
    have z4 : wY₁ Q = 0 := by dsimp only [wY₁]; exact ite_eq_right_iff.mpr fun h => absurd h h4
    have z5 : wY₂ Q = 0 := by dsimp only [wY₂]; exact ite_eq_right_iff.mpr fun h => absurd h h5
    have z6 : wY₃ Q = 0 := by dsimp only [wY₃]; exact ite_eq_right_iff.mpr fun h => absurd h h6
    dsimp only [w]; linarith
  · intro u v huv
    rw [Finset.sum_filter]
    have hsplit_w :
        (∑ Q : Finset (V₁ ⊕ V₂ ⊕ V₃), if u ∈ Q ∧ v ∈ Q then w Q else 0) =
        (∑ Q, if u ∈ Q ∧ v ∈ Q then wP₁ Q else 0) + (∑ Q, if u ∈ Q ∧ v ∈ Q then wP₂ Q else 0) +
        (∑ Q, if u ∈ Q ∧ v ∈ Q then wP₃ Q else 0) + (∑ Q, if u ∈ Q ∧ v ∈ Q then wY₁ Q else 0) +
        (∑ Q, if u ∈ Q ∧ v ∈ Q then wY₂ Q else 0) + (∑ Q, if u ∈ Q ∧ v ∈ Q then wY₃ Q else 0) := by
      simp_rw [w, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun Q _ => by split_ifs <;> ring
    rw [hsplit_w]
    have he₁_eq : ((Finset.univ.filter (fun S : Finset V₁ => H₁.IsNClique 2 S)).card : ℝ) = e₁ :=
      hcount_edges H₁ k₁ hr₁
    have he₂_eq : ((Finset.univ.filter (fun S : Finset V₂ => H₂.IsNClique 2 S)).card : ℝ) = e₂ :=
      hcount_edges H₂ k₂ hr₂
    have he₃_eq : ((Finset.univ.filter (fun S : Finset V₃ => H₃.IsNClique 2 S)).card : ℝ) = e₃ :=
      hcount_edges H₃ k₃ hr₃
    have hne_e₁ : e₁ ≠ 0 := ne_of_gt he₁_pos
    have hne_e₂ : e₂ ≠ 0 := ne_of_gt he₂_pos
    have hne_e₃ : e₃ ≠ 0 := ne_of_gt he₃_pos
    have hne_n₁ : n₁ ≠ 0 := ne_of_gt hn₁_pos
    have hne_n₂ : n₂ ≠ 0 := ne_of_gt hn₂_pos
    have hne_n₃ : n₃ ≠ 0 := ne_of_gt hn₃_pos
    have hne_n : n ≠ 0 := ne_of_gt hn_pos
    have hmem1 : ∀ (a : V₁) Q, Sum.inl a ∈ Q ↔ a ∈ part1 Q := fun a Q => by simp [part1]
    have hmem2 : ∀ (a : V₂) Q, Sum.inr (Sum.inl a) ∈ Q ↔ a ∈ part2 Q := fun a Q => by simp [part2]
    have hmem3 : ∀ (a : V₃) Q, Sum.inr (Sum.inr a) ∈ Q ↔ a ∈ part3 Q := fun a Q => by simp [part3]
    have hrew_if : ∀ (P A B C : Prop) [Decidable P] [Decidable A] [Decidable B] [Decidable C] (c : ℝ),
        (if P then if A ∧ B ∧ C then c else 0 else 0) = if P ∧ A ∧ B ∧ C then c else 0 := by
      intro P A B C _ _ _ _ c
      by_cases hP : P <;> by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp [hP, hA, hB, hC]
    -- Case split on which parts u and v belong to (9 cases, 3 internal + 6 cross)
    rcases u with a | (a | a) <;> rcases v with b | (b | b)
    · -- Internal edge in part 1: H₁.Adj a b
      have hab : H₁.Adj a b := huv
      have hne : a ≠ b := H₁.ne_of_adj hab
      have h0_1 : (Finset.univ.filter (fun S : Finset V₁ => S.card = 0 ∧ a ∈ S ∧ b ∈ S)).card = 0 := by
        have hsub : Finset.univ.filter (fun S : Finset V₁ => S.card = 0 ∧ a ∈ S ∧ b ∈ S) ⊆
            Finset.univ.filter (fun S : Finset V₁ => S.card ≤ 1 ∧ a ∈ S ∧ b ∈ S) :=
          fun S hS => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢; exact ⟨by omega, hS.2⟩
        have := Finset.card_le_card hsub; rw [hzero_pair hne] at this; omega
      have h1_1 : (Finset.univ.filter (fun S : Finset V₁ => S.card = 1 ∧ a ∈ S ∧ b ∈ S)).card = 0 := by
        have hsub : Finset.univ.filter (fun S : Finset V₁ => S.card = 1 ∧ a ∈ S ∧ b ∈ S) ⊆
            Finset.univ.filter (fun S : Finset V₁ => S.card ≤ 1 ∧ a ∈ S ∧ b ∈ S) :=
          fun S hS => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢; exact ⟨by omega, hS.2⟩
        have := Finset.card_le_card hsub; rw [hzero_pair hne] at this; omega
      have hsum_eq : ∀ (p₁ : Finset V₁ → Prop) (p₂ : Finset V₂ → Prop) (p₃ : Finset V₃ → Prop)
          [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p₃] (c : ℝ),
          (∑ Q : Finset (V₁ ⊕ V₂ ⊕ V₃),
            if Sum.inl a ∈ Q ∧ Sum.inl b ∈ Q then (if p₁ (part1 Q) ∧ p₂ (part2 Q) ∧ p₃ (part3 Q) then c else 0) else 0) =
          ((Finset.univ.filter (fun S₁ => p₁ S₁ ∧ a ∈ S₁ ∧ b ∈ S₁)).card : ℝ) *
            ((Finset.univ.filter p₂).card : ℝ) * ((Finset.univ.filter p₃).card : ℝ) * c := by
        intro p₁ p₂ p₃ _ _ _ c
        rw [← hsum_prod3 (fun S₁ => p₁ S₁ ∧ a ∈ S₁ ∧ b ∈ S₁) p₂ p₃ c]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [hrew_if]
        exact if_congr (by simp only [hmem1]; tauto) rfl rfl
      dsimp only [wP₁, wP₂, wP₃, wY₁, wY₂, wY₃]
      rw [hsum_eq (fun S => S.card = 0) (fun S => H₂.IsNClique 2 S) (fun S => H₃.IsNClique 2 S) cP₁,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => S.card = 0) (fun S => H₃.IsNClique 2 S) cP₂,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => H₂.IsNClique 2 S) (fun S => S.card = 0) cP₃,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => S.card = 1) (fun S => S.card = 1) cY₁,
          hsum_eq (fun S => S.card = 1) (fun S => H₂.IsNClique 2 S) (fun S => S.card = 1) cY₂,
          hsum_eq (fun S => S.card = 1) (fun S => S.card = 1) (fun S => H₃.IsNClique 2 S) cY₃]
      simp only [h0_1, h1_1, hcount_edges_pair H₁ hab,
        hcount_empty, hcount_singletons, he₂_eq, he₃_eq, Nat.cast_zero, Nat.cast_one]
      dsimp only [cP₂, cP₃, cY₁]
      have htot : P₂ * n ^ 2 / e₁ + P₃ * n ^ 2 / e₁ + Y₁ * n ^ 2 / e₁ = 1 := by
        have : P₂ * n ^ 2 / e₁ + P₃ * n ^ 2 / e₁ + Y₁ * n ^ 2 / e₁ = (P₂ + P₃ + Y₁) * n ^ 2 / e₁ := by ring
        rw [this, hid_b₁]; dsimp only [b₁, e₁]; field_simp [hne_n, hne_n₁, ne_of_gt hk₁_pos]
      have hsimp : (0 : ℝ) * e₂ * e₃ * cP₁ + 1 * 1 * e₃ * (P₂ * n ^ 2 / (e₁ * e₃)) +
          1 * e₂ * 1 * (P₃ * n ^ 2 / (e₁ * e₂)) + 1 * n₂ * n₃ * (Y₁ * n ^ 2 / (e₁ * n₂ * n₃)) +
          0 * e₂ * n₃ * cY₂ + 0 * n₂ * e₃ * cY₃ =
          P₂ * n ^ 2 / e₁ + P₃ * n ^ 2 / e₁ + Y₁ * n ^ 2 / e₁ := by
        field_simp [hne_e₁, hne_e₂, hne_e₃, hne_n₂, hne_n₃]; ring
      linarith
    · -- Cross edge (part 1, part 2)
      have hsum_eq : ∀ (p₁ : Finset V₁ → Prop) (p₂ : Finset V₂ → Prop) (p₃ : Finset V₃ → Prop)
          [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p₃] (c : ℝ),
          (∑ Q : Finset (V₁ ⊕ V₂ ⊕ V₃),
            if Sum.inl a ∈ Q ∧ Sum.inr (Sum.inl b) ∈ Q then
              (if p₁ (part1 Q) ∧ p₂ (part2 Q) ∧ p₃ (part3 Q) then c else 0) else 0) =
          ((Finset.univ.filter (fun S₁ => p₁ S₁ ∧ a ∈ S₁)).card : ℝ) *
            ((Finset.univ.filter (fun S₂ => p₂ S₂ ∧ b ∈ S₂)).card : ℝ) *
            ((Finset.univ.filter p₃).card : ℝ) * c := by
        intro p₁ p₂ p₃ _ _ _ c
        rw [← hsum_prod3 (fun S₁ => p₁ S₁ ∧ a ∈ S₁) (fun S₂ => p₂ S₂ ∧ b ∈ S₂) p₃ c]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [hrew_if]
        exact if_congr (by simp only [hmem1, hmem2]; tauto) rfl rfl
      dsimp only [wP₁, wP₂, wP₃, wY₁, wY₂, wY₃]
      rw [hsum_eq (fun S => S.card = 0) (fun S => H₂.IsNClique 2 S) (fun S => H₃.IsNClique 2 S) cP₁,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => S.card = 0) (fun S => H₃.IsNClique 2 S) cP₂,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => H₂.IsNClique 2 S) (fun S => S.card = 0) cP₃,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => S.card = 1) (fun S => S.card = 1) cY₁,
          hsum_eq (fun S => S.card = 1) (fun S => H₂.IsNClique 2 S) (fun S => S.card = 1) cY₂,
          hsum_eq (fun S => S.card = 1) (fun S => S.card = 1) (fun S => H₃.IsNClique 2 S) cY₃]
      simp only [hzero_card, hcount_edges_through H₁ k₁ hr₁,
        hcount_edges_through H₂ k₂ hr₂, hcount_singleton_through, hcount_empty, hcount_singletons,
        he₃_eq, Nat.cast_zero, Nat.cast_one]
      dsimp only [cP₃, cY₁, cY₂, cY₃]
      have hcal : (0 : ℝ) * (k₂ : ℝ) * e₃ * cP₁ + (k₁ : ℝ) * 0 * e₃ * cP₂ +
          (k₁ : ℝ) * (k₂ : ℝ) * 1 * (P₃ * n ^ 2 / (e₁ * e₂)) +
          (k₁ : ℝ) * 1 * n₃ * (Y₁ * n ^ 2 / (e₁ * n₂ * n₃)) +
          1 * (k₂ : ℝ) * n₃ * (Y₂ * n ^ 2 / (n₁ * e₂ * n₃)) +
          1 * 1 * e₃ * (Y₃ * n ^ 2 / (n₁ * n₂ * e₃)) =
          (4 * P₃ + 2 * Y₁ + 2 * Y₂ + Y₃) * n ^ 2 / (n₁ * n₂) := by
        dsimp only [e₁, e₂]
        field_simp [hne_e₃, hne_n₁, hne_n₂, hne_n₃, ne_of_gt hk₁_pos, ne_of_gt hk₂_pos]; ring
      rw [hcal, hid_x₁₂]; dsimp only [x₁, x₂]; field_simp [hne_n, hne_n₁, hne_n₂]
    · -- Cross edge (part 1, part 3)
      have hsum_eq : ∀ (p₁ : Finset V₁ → Prop) (p₂ : Finset V₂ → Prop) (p₃ : Finset V₃ → Prop)
          [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p₃] (c : ℝ),
          (∑ Q : Finset (V₁ ⊕ V₂ ⊕ V₃),
            if Sum.inl a ∈ Q ∧ Sum.inr (Sum.inr b) ∈ Q then
              (if p₁ (part1 Q) ∧ p₂ (part2 Q) ∧ p₃ (part3 Q) then c else 0) else 0) =
          ((Finset.univ.filter (fun S₁ => p₁ S₁ ∧ a ∈ S₁)).card : ℝ) *
            ((Finset.univ.filter p₂).card : ℝ) *
            ((Finset.univ.filter (fun S₃ => p₃ S₃ ∧ b ∈ S₃)).card : ℝ) * c := by
        intro p₁ p₂ p₃ _ _ _ c
        rw [← hsum_prod3 (fun S₁ => p₁ S₁ ∧ a ∈ S₁) p₂ (fun S₃ => p₃ S₃ ∧ b ∈ S₃) c]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [hrew_if]
        exact if_congr (by simp only [hmem1, hmem3]; tauto) rfl rfl
      dsimp only [wP₁, wP₂, wP₃, wY₁, wY₂, wY₃]
      rw [hsum_eq (fun S => S.card = 0) (fun S => H₂.IsNClique 2 S) (fun S => H₃.IsNClique 2 S) cP₁,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => S.card = 0) (fun S => H₃.IsNClique 2 S) cP₂,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => H₂.IsNClique 2 S) (fun S => S.card = 0) cP₃,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => S.card = 1) (fun S => S.card = 1) cY₁,
          hsum_eq (fun S => S.card = 1) (fun S => H₂.IsNClique 2 S) (fun S => S.card = 1) cY₂,
          hsum_eq (fun S => S.card = 1) (fun S => S.card = 1) (fun S => H₃.IsNClique 2 S) cY₃]
      simp only [hzero_card, hcount_edges_through H₁ k₁ hr₁,
        hcount_edges_through H₃ k₃ hr₃, hcount_singleton_through, hcount_empty, hcount_singletons,
        he₂_eq, Nat.cast_zero, Nat.cast_one]
      dsimp only [cP₂, cY₁, cY₂, cY₃]
      have hcal : (0 : ℝ) * e₂ * (k₃ : ℝ) * cP₁ + (k₁ : ℝ) * 1 * (k₃ : ℝ) * (P₂ * n ^ 2 / (e₁ * e₃)) +
          (k₁ : ℝ) * e₂ * 0 * cP₃ + (k₁ : ℝ) * n₂ * 1 * (Y₁ * n ^ 2 / (e₁ * n₂ * n₃)) +
          1 * e₂ * 1 * (Y₂ * n ^ 2 / (n₁ * e₂ * n₃)) +
          1 * n₂ * (k₃ : ℝ) * (Y₃ * n ^ 2 / (n₁ * n₂ * e₃)) =
          (4 * P₂ + 2 * Y₁ + Y₂ + 2 * Y₃) * n ^ 2 / (n₁ * n₃) := by
        dsimp only [e₁, e₃]
        field_simp [hne_e₂, hne_n₁, hne_n₂, hne_n₃, ne_of_gt hk₁_pos, ne_of_gt hk₃_pos]; ring
      rw [hcal, hid_x₁₃]; dsimp only [x₁, x₃]; field_simp [hne_n, hne_n₁, hne_n₃]
    · -- Cross edge (part 2, part 1) — symmetric to (1, 2)
      have hsum_eq : ∀ (p₁ : Finset V₁ → Prop) (p₂ : Finset V₂ → Prop) (p₃ : Finset V₃ → Prop)
          [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p₃] (c : ℝ),
          (∑ Q : Finset (V₁ ⊕ V₂ ⊕ V₃),
            if Sum.inr (Sum.inl a) ∈ Q ∧ Sum.inl b ∈ Q then
              (if p₁ (part1 Q) ∧ p₂ (part2 Q) ∧ p₃ (part3 Q) then c else 0) else 0) =
          ((Finset.univ.filter (fun S₁ => p₁ S₁ ∧ b ∈ S₁)).card : ℝ) *
            ((Finset.univ.filter (fun S₂ => p₂ S₂ ∧ a ∈ S₂)).card : ℝ) *
            ((Finset.univ.filter p₃).card : ℝ) * c := by
        intro p₁ p₂ p₃ _ _ _ c
        rw [← hsum_prod3 (fun S₁ => p₁ S₁ ∧ b ∈ S₁) (fun S₂ => p₂ S₂ ∧ a ∈ S₂) p₃ c]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [hrew_if]
        exact if_congr (by simp only [hmem1, hmem2]; tauto) rfl rfl
      dsimp only [wP₁, wP₂, wP₃, wY₁, wY₂, wY₃]
      rw [hsum_eq (fun S => S.card = 0) (fun S => H₂.IsNClique 2 S) (fun S => H₃.IsNClique 2 S) cP₁,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => S.card = 0) (fun S => H₃.IsNClique 2 S) cP₂,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => H₂.IsNClique 2 S) (fun S => S.card = 0) cP₃,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => S.card = 1) (fun S => S.card = 1) cY₁,
          hsum_eq (fun S => S.card = 1) (fun S => H₂.IsNClique 2 S) (fun S => S.card = 1) cY₂,
          hsum_eq (fun S => S.card = 1) (fun S => S.card = 1) (fun S => H₃.IsNClique 2 S) cY₃]
      simp only [hzero_card, hcount_edges_through H₁ k₁ hr₁,
        hcount_edges_through H₂ k₂ hr₂, hcount_singleton_through, hcount_empty, hcount_singletons,
        he₃_eq, Nat.cast_zero, Nat.cast_one]
      dsimp only [cP₃, cY₁, cY₂, cY₃]
      have hcal : (0 : ℝ) * (k₂ : ℝ) * e₃ * cP₁ + (k₁ : ℝ) * 0 * e₃ * cP₂ +
          (k₁ : ℝ) * (k₂ : ℝ) * 1 * (P₃ * n ^ 2 / (e₁ * e₂)) +
          (k₁ : ℝ) * 1 * n₃ * (Y₁ * n ^ 2 / (e₁ * n₂ * n₃)) +
          1 * (k₂ : ℝ) * n₃ * (Y₂ * n ^ 2 / (n₁ * e₂ * n₃)) +
          1 * 1 * e₃ * (Y₃ * n ^ 2 / (n₁ * n₂ * e₃)) =
          (4 * P₃ + 2 * Y₁ + 2 * Y₂ + Y₃) * n ^ 2 / (n₁ * n₂) := by
        dsimp only [e₁, e₂]
        field_simp [hne_e₃, hne_n₁, hne_n₂, hne_n₃, ne_of_gt hk₁_pos, ne_of_gt hk₂_pos]; ring
      rw [hcal, hid_x₁₂]; dsimp only [x₁, x₂]; field_simp [hne_n, hne_n₁, hne_n₂]
    · -- Internal edge in part 2: H₂.Adj a b
      have hab : H₂.Adj a b := huv
      have hne : a ≠ b := H₂.ne_of_adj hab
      have h0_2 : (Finset.univ.filter (fun S : Finset V₂ => S.card = 0 ∧ a ∈ S ∧ b ∈ S)).card = 0 := by
        have hsub : Finset.univ.filter (fun S : Finset V₂ => S.card = 0 ∧ a ∈ S ∧ b ∈ S) ⊆
            Finset.univ.filter (fun S : Finset V₂ => S.card ≤ 1 ∧ a ∈ S ∧ b ∈ S) :=
          fun S hS => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢; exact ⟨by omega, hS.2⟩
        have := Finset.card_le_card hsub; rw [hzero_pair hne] at this; omega
      have h1_2 : (Finset.univ.filter (fun S : Finset V₂ => S.card = 1 ∧ a ∈ S ∧ b ∈ S)).card = 0 := by
        have hsub : Finset.univ.filter (fun S : Finset V₂ => S.card = 1 ∧ a ∈ S ∧ b ∈ S) ⊆
            Finset.univ.filter (fun S : Finset V₂ => S.card ≤ 1 ∧ a ∈ S ∧ b ∈ S) :=
          fun S hS => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢; exact ⟨by omega, hS.2⟩
        have := Finset.card_le_card hsub; rw [hzero_pair hne] at this; omega
      have hsum_eq : ∀ (p₁ : Finset V₁ → Prop) (p₂ : Finset V₂ → Prop) (p₃ : Finset V₃ → Prop)
          [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p₃] (c : ℝ),
          (∑ Q : Finset (V₁ ⊕ V₂ ⊕ V₃),
            if Sum.inr (Sum.inl a) ∈ Q ∧ Sum.inr (Sum.inl b) ∈ Q then
              (if p₁ (part1 Q) ∧ p₂ (part2 Q) ∧ p₃ (part3 Q) then c else 0) else 0) =
          ((Finset.univ.filter p₁).card : ℝ) *
            ((Finset.univ.filter (fun S₂ => p₂ S₂ ∧ a ∈ S₂ ∧ b ∈ S₂)).card : ℝ) *
            ((Finset.univ.filter p₃).card : ℝ) * c := by
        intro p₁ p₂ p₃ _ _ _ c
        rw [← hsum_prod3 p₁ (fun S₂ => p₂ S₂ ∧ a ∈ S₂ ∧ b ∈ S₂) p₃ c]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [hrew_if]
        exact if_congr (by simp only [hmem2]; tauto) rfl rfl
      dsimp only [wP₁, wP₂, wP₃, wY₁, wY₂, wY₃]
      rw [hsum_eq (fun S => S.card = 0) (fun S => H₂.IsNClique 2 S) (fun S => H₃.IsNClique 2 S) cP₁,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => S.card = 0) (fun S => H₃.IsNClique 2 S) cP₂,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => H₂.IsNClique 2 S) (fun S => S.card = 0) cP₃,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => S.card = 1) (fun S => S.card = 1) cY₁,
          hsum_eq (fun S => S.card = 1) (fun S => H₂.IsNClique 2 S) (fun S => S.card = 1) cY₂,
          hsum_eq (fun S => S.card = 1) (fun S => S.card = 1) (fun S => H₃.IsNClique 2 S) cY₃]
      simp only [h0_2, h1_2, hcount_edges_pair H₂ hab,
        hcount_empty, hcount_singletons, he₁_eq, he₃_eq, Nat.cast_zero, Nat.cast_one]
      dsimp only [cP₁, cP₃, cY₂]
      have htot : P₁ * n ^ 2 / e₂ + P₃ * n ^ 2 / e₂ + Y₂ * n ^ 2 / e₂ = 1 := by
        have : P₁ * n ^ 2 / e₂ + P₃ * n ^ 2 / e₂ + Y₂ * n ^ 2 / e₂ = (P₁ + P₃ + Y₂) * n ^ 2 / e₂ := by ring
        rw [this, hid_b₂]; dsimp only [b₂, e₂]; field_simp [hne_n, hne_n₂, ne_of_gt hk₂_pos]
      have hsimp : (1 : ℝ) * 1 * e₃ * (P₁ * n ^ 2 / (e₂ * e₃)) + e₁ * 0 * e₃ * cP₂ +
          e₁ * 1 * 1 * (P₃ * n ^ 2 / (e₁ * e₂)) + e₁ * 0 * n₃ * cY₁ +
          n₁ * 1 * n₃ * (Y₂ * n ^ 2 / (n₁ * e₂ * n₃)) + n₁ * 0 * e₃ * cY₃ =
          P₁ * n ^ 2 / e₂ + P₃ * n ^ 2 / e₂ + Y₂ * n ^ 2 / e₂ := by
        field_simp [hne_e₁, hne_e₂, hne_e₃, hne_n₁, hne_n₃]; ring
      linarith
    · -- Cross edge (part 2, part 3)
      have hsum_eq : ∀ (p₁ : Finset V₁ → Prop) (p₂ : Finset V₂ → Prop) (p₃ : Finset V₃ → Prop)
          [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p₃] (c : ℝ),
          (∑ Q : Finset (V₁ ⊕ V₂ ⊕ V₃),
            if Sum.inr (Sum.inl a) ∈ Q ∧ Sum.inr (Sum.inr b) ∈ Q then
              (if p₁ (part1 Q) ∧ p₂ (part2 Q) ∧ p₃ (part3 Q) then c else 0) else 0) =
          ((Finset.univ.filter p₁).card : ℝ) *
            ((Finset.univ.filter (fun S₂ => p₂ S₂ ∧ a ∈ S₂)).card : ℝ) *
            ((Finset.univ.filter (fun S₃ => p₃ S₃ ∧ b ∈ S₃)).card : ℝ) * c := by
        intro p₁ p₂ p₃ _ _ _ c
        rw [← hsum_prod3 p₁ (fun S₂ => p₂ S₂ ∧ a ∈ S₂) (fun S₃ => p₃ S₃ ∧ b ∈ S₃) c]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [hrew_if]
        exact if_congr (by simp only [hmem2, hmem3]; tauto) rfl rfl
      dsimp only [wP₁, wP₂, wP₃, wY₁, wY₂, wY₃]
      rw [hsum_eq (fun S => S.card = 0) (fun S => H₂.IsNClique 2 S) (fun S => H₃.IsNClique 2 S) cP₁,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => S.card = 0) (fun S => H₃.IsNClique 2 S) cP₂,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => H₂.IsNClique 2 S) (fun S => S.card = 0) cP₃,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => S.card = 1) (fun S => S.card = 1) cY₁,
          hsum_eq (fun S => S.card = 1) (fun S => H₂.IsNClique 2 S) (fun S => S.card = 1) cY₂,
          hsum_eq (fun S => S.card = 1) (fun S => S.card = 1) (fun S => H₃.IsNClique 2 S) cY₃]
      simp only [hzero_card, hcount_edges_through H₂ k₂ hr₂,
        hcount_edges_through H₃ k₃ hr₃, hcount_singleton_through, hcount_empty, hcount_singletons,
        he₁_eq, Nat.cast_zero, Nat.cast_one]
      dsimp only [cP₁, cY₁, cY₂, cY₃]
      have hcal : (1 : ℝ) * (k₂ : ℝ) * (k₃ : ℝ) * (P₁ * n ^ 2 / (e₂ * e₃)) +
          e₁ * 0 * (k₃ : ℝ) * cP₂ + e₁ * (k₂ : ℝ) * 0 * cP₃ +
          e₁ * 1 * 1 * (Y₁ * n ^ 2 / (e₁ * n₂ * n₃)) +
          n₁ * (k₂ : ℝ) * 1 * (Y₂ * n ^ 2 / (n₁ * e₂ * n₃)) +
          n₁ * 1 * (k₃ : ℝ) * (Y₃ * n ^ 2 / (n₁ * n₂ * e₃)) =
          (4 * P₁ + Y₁ + 2 * Y₂ + 2 * Y₃) * n ^ 2 / (n₂ * n₃) := by
        dsimp only [e₂, e₃]
        field_simp [hne_e₁, hne_n₁, hne_n₂, hne_n₃, ne_of_gt hk₂_pos, ne_of_gt hk₃_pos]; ring
      rw [hcal, hid_x₂₃]; dsimp only [x₂, x₃]; field_simp [hne_n, hne_n₂, hne_n₃]
    · -- Cross edge (part 3, part 1) — symmetric to (1, 3)
      have hsum_eq : ∀ (p₁ : Finset V₁ → Prop) (p₂ : Finset V₂ → Prop) (p₃ : Finset V₃ → Prop)
          [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p₃] (c : ℝ),
          (∑ Q : Finset (V₁ ⊕ V₂ ⊕ V₃),
            if Sum.inr (Sum.inr a) ∈ Q ∧ Sum.inl b ∈ Q then
              (if p₁ (part1 Q) ∧ p₂ (part2 Q) ∧ p₃ (part3 Q) then c else 0) else 0) =
          ((Finset.univ.filter (fun S₁ => p₁ S₁ ∧ b ∈ S₁)).card : ℝ) *
            ((Finset.univ.filter p₂).card : ℝ) *
            ((Finset.univ.filter (fun S₃ => p₃ S₃ ∧ a ∈ S₃)).card : ℝ) * c := by
        intro p₁ p₂ p₃ _ _ _ c
        rw [← hsum_prod3 (fun S₁ => p₁ S₁ ∧ b ∈ S₁) p₂ (fun S₃ => p₃ S₃ ∧ a ∈ S₃) c]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [hrew_if]
        exact if_congr (by simp only [hmem1, hmem3]; tauto) rfl rfl
      dsimp only [wP₁, wP₂, wP₃, wY₁, wY₂, wY₃]
      rw [hsum_eq (fun S => S.card = 0) (fun S => H₂.IsNClique 2 S) (fun S => H₃.IsNClique 2 S) cP₁,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => S.card = 0) (fun S => H₃.IsNClique 2 S) cP₂,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => H₂.IsNClique 2 S) (fun S => S.card = 0) cP₃,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => S.card = 1) (fun S => S.card = 1) cY₁,
          hsum_eq (fun S => S.card = 1) (fun S => H₂.IsNClique 2 S) (fun S => S.card = 1) cY₂,
          hsum_eq (fun S => S.card = 1) (fun S => S.card = 1) (fun S => H₃.IsNClique 2 S) cY₃]
      simp only [hzero_card, hcount_edges_through H₁ k₁ hr₁,
        hcount_edges_through H₃ k₃ hr₃, hcount_singleton_through, hcount_empty, hcount_singletons,
        he₂_eq, Nat.cast_zero, Nat.cast_one]
      dsimp only [cP₂, cY₁, cY₂, cY₃]
      have hcal : (0 : ℝ) * e₂ * (k₃ : ℝ) * cP₁ + (k₁ : ℝ) * 1 * (k₃ : ℝ) * (P₂ * n ^ 2 / (e₁ * e₃)) +
          (k₁ : ℝ) * e₂ * 0 * cP₃ + (k₁ : ℝ) * n₂ * 1 * (Y₁ * n ^ 2 / (e₁ * n₂ * n₃)) +
          1 * e₂ * 1 * (Y₂ * n ^ 2 / (n₁ * e₂ * n₃)) +
          1 * n₂ * (k₃ : ℝ) * (Y₃ * n ^ 2 / (n₁ * n₂ * e₃)) =
          (4 * P₂ + 2 * Y₁ + Y₂ + 2 * Y₃) * n ^ 2 / (n₁ * n₃) := by
        dsimp only [e₁, e₃]
        field_simp [hne_e₂, hne_n₁, hne_n₂, hne_n₃, ne_of_gt hk₁_pos, ne_of_gt hk₃_pos]; ring
      rw [hcal, hid_x₁₃]; dsimp only [x₁, x₃]; field_simp [hne_n, hne_n₁, hne_n₃]
    · -- Cross edge (part 3, part 2) — symmetric to (2, 3)
      have hsum_eq : ∀ (p₁ : Finset V₁ → Prop) (p₂ : Finset V₂ → Prop) (p₃ : Finset V₃ → Prop)
          [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p₃] (c : ℝ),
          (∑ Q : Finset (V₁ ⊕ V₂ ⊕ V₃),
            if Sum.inr (Sum.inr a) ∈ Q ∧ Sum.inr (Sum.inl b) ∈ Q then
              (if p₁ (part1 Q) ∧ p₂ (part2 Q) ∧ p₃ (part3 Q) then c else 0) else 0) =
          ((Finset.univ.filter p₁).card : ℝ) *
            ((Finset.univ.filter (fun S₂ => p₂ S₂ ∧ b ∈ S₂)).card : ℝ) *
            ((Finset.univ.filter (fun S₃ => p₃ S₃ ∧ a ∈ S₃)).card : ℝ) * c := by
        intro p₁ p₂ p₃ _ _ _ c
        rw [← hsum_prod3 p₁ (fun S₂ => p₂ S₂ ∧ b ∈ S₂) (fun S₃ => p₃ S₃ ∧ a ∈ S₃) c]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [hrew_if]
        exact if_congr (by simp only [hmem2, hmem3]; tauto) rfl rfl
      dsimp only [wP₁, wP₂, wP₃, wY₁, wY₂, wY₃]
      rw [hsum_eq (fun S => S.card = 0) (fun S => H₂.IsNClique 2 S) (fun S => H₃.IsNClique 2 S) cP₁,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => S.card = 0) (fun S => H₃.IsNClique 2 S) cP₂,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => H₂.IsNClique 2 S) (fun S => S.card = 0) cP₃,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => S.card = 1) (fun S => S.card = 1) cY₁,
          hsum_eq (fun S => S.card = 1) (fun S => H₂.IsNClique 2 S) (fun S => S.card = 1) cY₂,
          hsum_eq (fun S => S.card = 1) (fun S => S.card = 1) (fun S => H₃.IsNClique 2 S) cY₃]
      simp only [hzero_card, hcount_edges_through H₂ k₂ hr₂,
        hcount_edges_through H₃ k₃ hr₃, hcount_singleton_through, hcount_empty, hcount_singletons,
        he₁_eq, Nat.cast_zero, Nat.cast_one]
      dsimp only [cP₁, cY₁, cY₂, cY₃]
      have hcal : (1 : ℝ) * (k₂ : ℝ) * (k₃ : ℝ) * (P₁ * n ^ 2 / (e₂ * e₃)) +
          e₁ * 0 * (k₃ : ℝ) * cP₂ + e₁ * (k₂ : ℝ) * 0 * cP₃ +
          e₁ * 1 * 1 * (Y₁ * n ^ 2 / (e₁ * n₂ * n₃)) +
          n₁ * (k₂ : ℝ) * 1 * (Y₂ * n ^ 2 / (n₁ * e₂ * n₃)) +
          n₁ * 1 * (k₃ : ℝ) * (Y₃ * n ^ 2 / (n₁ * n₂ * e₃)) =
          (4 * P₁ + Y₁ + 2 * Y₂ + 2 * Y₃) * n ^ 2 / (n₂ * n₃) := by
        dsimp only [e₂, e₃]
        field_simp [hne_e₁, hne_n₁, hne_n₂, hne_n₃, ne_of_gt hk₂_pos, ne_of_gt hk₃_pos]; ring
      rw [hcal, hid_x₂₃]; dsimp only [x₂, x₃]; field_simp [hne_n, hne_n₂, hne_n₃]
    · -- Internal edge in part 3: H₃.Adj a b
      have hab : H₃.Adj a b := huv
      have hne : a ≠ b := H₃.ne_of_adj hab
      have h0_3 : (Finset.univ.filter (fun S : Finset V₃ => S.card = 0 ∧ a ∈ S ∧ b ∈ S)).card = 0 := by
        have hsub : Finset.univ.filter (fun S : Finset V₃ => S.card = 0 ∧ a ∈ S ∧ b ∈ S) ⊆
            Finset.univ.filter (fun S : Finset V₃ => S.card ≤ 1 ∧ a ∈ S ∧ b ∈ S) :=
          fun S hS => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢; exact ⟨by omega, hS.2⟩
        have := Finset.card_le_card hsub; rw [hzero_pair hne] at this; omega
      have h1_3 : (Finset.univ.filter (fun S : Finset V₃ => S.card = 1 ∧ a ∈ S ∧ b ∈ S)).card = 0 := by
        have hsub : Finset.univ.filter (fun S : Finset V₃ => S.card = 1 ∧ a ∈ S ∧ b ∈ S) ⊆
            Finset.univ.filter (fun S : Finset V₃ => S.card ≤ 1 ∧ a ∈ S ∧ b ∈ S) :=
          fun S hS => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢; exact ⟨by omega, hS.2⟩
        have := Finset.card_le_card hsub; rw [hzero_pair hne] at this; omega
      have hsum_eq : ∀ (p₁ : Finset V₁ → Prop) (p₂ : Finset V₂ → Prop) (p₃ : Finset V₃ → Prop)
          [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p₃] (c : ℝ),
          (∑ Q : Finset (V₁ ⊕ V₂ ⊕ V₃),
            if Sum.inr (Sum.inr a) ∈ Q ∧ Sum.inr (Sum.inr b) ∈ Q then
              (if p₁ (part1 Q) ∧ p₂ (part2 Q) ∧ p₃ (part3 Q) then c else 0) else 0) =
          ((Finset.univ.filter p₁).card : ℝ) *
            ((Finset.univ.filter p₂).card : ℝ) *
            ((Finset.univ.filter (fun S₃ => p₃ S₃ ∧ a ∈ S₃ ∧ b ∈ S₃)).card : ℝ) * c := by
        intro p₁ p₂ p₃ _ _ _ c
        rw [← hsum_prod3 p₁ p₂ (fun S₃ => p₃ S₃ ∧ a ∈ S₃ ∧ b ∈ S₃) c]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [hrew_if]
        exact if_congr (by simp only [hmem3]; tauto) rfl rfl
      dsimp only [wP₁, wP₂, wP₃, wY₁, wY₂, wY₃]
      rw [hsum_eq (fun S => S.card = 0) (fun S => H₂.IsNClique 2 S) (fun S => H₃.IsNClique 2 S) cP₁,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => S.card = 0) (fun S => H₃.IsNClique 2 S) cP₂,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => H₂.IsNClique 2 S) (fun S => S.card = 0) cP₃,
          hsum_eq (fun S => H₁.IsNClique 2 S) (fun S => S.card = 1) (fun S => S.card = 1) cY₁,
          hsum_eq (fun S => S.card = 1) (fun S => H₂.IsNClique 2 S) (fun S => S.card = 1) cY₂,
          hsum_eq (fun S => S.card = 1) (fun S => S.card = 1) (fun S => H₃.IsNClique 2 S) cY₃]
      simp only [h0_3, h1_3, hcount_edges_pair H₃ hab,
        hcount_empty, hcount_singletons, he₁_eq, he₂_eq, Nat.cast_zero, Nat.cast_one]
      dsimp only [cP₁, cP₂, cY₃]
      have htot : P₁ * n ^ 2 / e₃ + P₂ * n ^ 2 / e₃ + Y₃ * n ^ 2 / e₃ = 1 := by
        have : P₁ * n ^ 2 / e₃ + P₂ * n ^ 2 / e₃ + Y₃ * n ^ 2 / e₃ = (P₁ + P₂ + Y₃) * n ^ 2 / e₃ := by ring
        rw [this, hid_b₃]; dsimp only [b₃, e₃]; field_simp [hne_n, hne_n₃, ne_of_gt hk₃_pos]
      have hsimp : (1 : ℝ) * e₂ * 1 * (P₁ * n ^ 2 / (e₂ * e₃)) + e₁ * 1 * 1 * (P₂ * n ^ 2 / (e₁ * e₃)) +
          e₁ * e₂ * 0 * cP₃ + e₁ * n₂ * 0 * cY₁ + n₁ * e₂ * 0 * cY₂ +
          n₁ * n₂ * 1 * (Y₃ * n ^ 2 / (n₁ * n₂ * e₃)) =
          P₁ * n ^ 2 / e₃ + P₂ * n ^ 2 / e₃ + Y₃ * n ^ 2 / e₃ := by
        field_simp [hne_e₁, hne_e₂, hne_e₃, hne_n₁, hne_n₂]; ring
      linarith


set_option maxHeartbeats 400000 in
/-- **Section 7.2 Exact Three-Part Sufficiency**: every complete join of three nonempty regular
triangle-free graphs with minimum degree `≥ (6 - 3√3) * n` admits a fractional $K_4$-decomposition! -/
theorem three_part_sufficiency {V₁ V₂ V₃ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype V₃] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (H₃ : SimpleGraph V₃)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] [DecidableRel H₃.Adj]
    (h1ne : 0 < Fintype.card V₁) (h2ne : 0 < Fintype.card V₂) (h3ne : 0 < Fintype.card V₃)
    (k₁ k₂ k₃ : ℕ)
    (hr₁ : ∀ v, H₁.degree v = k₁) (hr₂ : ∀ v, H₂.degree v = k₂) (hr₃ : ∀ v, H₃.degree v = k₃)
    (htf₁ : H₁.CliqueFree 3) (htf₂ : H₂.CliqueFree 3) (htf₃ : H₃.CliqueFree 3)
    (hmin : ∀ v : V₁ ⊕ V₂ ⊕ V₃,
      (6 - 3 * Real.sqrt 3) * (Fintype.card (V₁ ⊕ V₂ ⊕ V₃) : ℝ) ≤
      ((threePartJoin H₁ H₂ H₃).degree v : ℝ)) :
    HasFractionalCliqueDecomp (threePartJoin H₁ H₂ H₃) 4 := by
  classical
  set n₁ : ℝ := (Fintype.card V₁ : ℝ)
  set n₂ : ℝ := (Fintype.card V₂ : ℝ)
  set n₃ : ℝ := (Fintype.card V₃ : ℝ)
  set n : ℝ := n₁ + n₂ + n₃
  have hn₁_pos : 0 < n₁ := Nat.cast_pos.mpr h1ne
  have hn₂_pos : 0 < n₂ := Nat.cast_pos.mpr h2ne
  have hn₃_pos : 0 < n₃ := Nat.cast_pos.mpr h3ne
  have hn_pos : 0 < n := by linarith
  have hcard_eq : (Fintype.card (V₁ ⊕ V₂ ⊕ V₃) : ℝ) = n := by
    simp only [Fintype.card_sum, Nat.cast_add, n, n₁, n₂, n₃]; ring
  set d : ℝ := 3 * Real.sqrt 3 - 5
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd_pos : 0 < d := by dsimp only [d]; nlinarith [Real.sqrt_nonneg 3]
  have hd_lt : d < 1 / 5 := by dsimp only [d]; nlinarith [Real.sqrt_nonneg 3]
  have hd_eq0 : d ^ 2 + 10 * d - 2 = 0 := by
    dsimp only [d]
    have : (3 * Real.sqrt 3 - 5) ^ 2 + 10 * (3 * Real.sqrt 3 - 5) - 2 = 9 * Real.sqrt 3 ^ 2 - 27 := by ring
    rw [this, hsq3]; norm_num
  -- Degrees and part fractions
  rcases threePartJoin_degrees H₁ H₂ H₃ with ⟨hdeg₁, hdeg₂, hdeg₃⟩
  rcases Fintype.card_pos_iff.mp h1ne with ⟨v₁₀⟩
  rcases Fintype.card_pos_iff.mp h2ne with ⟨v₂₀⟩
  rcases Fintype.card_pos_iff.mp h3ne with ⟨v₃₀⟩
  have hmin₁ : (1 - d) * n ≤ (k₁ : ℝ) + n₂ + n₃ := by
    have h := hmin (Sum.inl v₁₀); rw [hcard_eq, hdeg₁, hr₁] at h
    push_cast at h; dsimp only [d, n₂, n₃] at *; linarith
  have hmin₂ : (1 - d) * n ≤ (k₂ : ℝ) + n₁ + n₃ := by
    have h := hmin (Sum.inr (Sum.inl v₂₀)); rw [hcard_eq, hdeg₂, hr₂] at h
    push_cast at h; dsimp only [d, n₁, n₃] at *; linarith
  have hmin₃ : (1 - d) * n ≤ (k₃ : ℝ) + n₁ + n₂ := by
    have h := hmin (Sum.inr (Sum.inr v₃₀)); rw [hcard_eq, hdeg₃, hr₃] at h
    push_cast at h; dsimp only [d, n₁, n₂] at *; linarith
  have htf_k₁ : 2 * (k₁ : ℝ) ≤ n₁ := by dsimp only [n₁]; exact_mod_cast regular_triangleFree_two_mul_le H₁ h1ne hr₁ htf₁
  have htf_k₂ : 2 * (k₂ : ℝ) ≤ n₂ := by dsimp only [n₂]; exact_mod_cast regular_triangleFree_two_mul_le H₂ h2ne hr₂ htf₂
  have htf_k₃ : 2 * (k₃ : ℝ) ≤ n₃ := by dsimp only [n₃]; exact_mod_cast regular_triangleFree_two_mul_le H₃ h3ne hr₃ htf₃
  set x₁ : ℝ := n₁ / n
  set x₂ : ℝ := n₂ / n
  set x₃ : ℝ := n₃ / n
  set b₁ : ℝ := n₁ * (k₁ : ℝ) / (2 * n ^ 2)
  set b₂ : ℝ := n₂ * (k₂ : ℝ) / (2 * n ^ 2)
  set b₃ : ℝ := n₃ * (k₃ : ℝ) / (2 * n ^ 2)
  have hx_sum : x₁ + x₂ + x₃ = 1 := by
    dsimp only [x₁, x₂, x₃, n]; field_simp [ne_of_gt hn_pos]
  have hx₁_pos : 0 < x₁ := div_pos hn₁_pos hn_pos
  have hx₂_pos : 0 < x₂ := div_pos hn₂_pos hn_pos
  have hx₃_pos : 0 < x₃ := div_pos hn₃_pos hn_pos
  have hb₁_lo : x₁ * (x₁ - d) / 2 ≤ b₁ := by
    dsimp only [b₁, x₁]
    have hk : n₁ - d * n ≤ (k₁ : ℝ) := by dsimp only [n] at *; linarith
    have h1 : n₁ * (n₁ - d * n) ≤ n₁ * (k₁ : ℝ) := mul_le_mul_of_nonneg_left hk (le_of_lt hn₁_pos)
    have h2 : n₁ * (n₁ - d * n) / (2 * n ^ 2) ≤ n₁ * (k₁ : ℝ) / (2 * n ^ 2) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have hid : n₁ / n * (n₁ / n - d) / 2 = n₁ * (n₁ - d * n) / (2 * n ^ 2) := by
      field_simp [ne_of_gt hn_pos]
    linarith
  have hb₂_lo : x₂ * (x₂ - d) / 2 ≤ b₂ := by
    dsimp only [b₂, x₂]
    have hk : n₂ - d * n ≤ (k₂ : ℝ) := by dsimp only [n] at *; linarith
    have h1 : n₂ * (n₂ - d * n) ≤ n₂ * (k₂ : ℝ) := mul_le_mul_of_nonneg_left hk (le_of_lt hn₂_pos)
    have h2 : n₂ * (n₂ - d * n) / (2 * n ^ 2) ≤ n₂ * (k₂ : ℝ) / (2 * n ^ 2) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have hid : n₂ / n * (n₂ / n - d) / 2 = n₂ * (n₂ - d * n) / (2 * n ^ 2) := by
      field_simp [ne_of_gt hn_pos]
    linarith
  have hb₃_lo : x₃ * (x₃ - d) / 2 ≤ b₃ := by
    dsimp only [b₃, x₃]
    have hk : n₃ - d * n ≤ (k₃ : ℝ) := by dsimp only [n] at *; linarith
    have h1 : n₃ * (n₃ - d * n) ≤ n₃ * (k₃ : ℝ) := mul_le_mul_of_nonneg_left hk (le_of_lt hn₃_pos)
    have h2 : n₃ * (n₃ - d * n) / (2 * n ^ 2) ≤ n₃ * (k₃ : ℝ) / (2 * n ^ 2) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have hid : n₃ / n * (n₃ / n - d) / 2 = n₃ * (n₃ - d * n) / (2 * n ^ 2) := by
      field_simp [ne_of_gt hn_pos]
    linarith
  have hb₁_hi : b₁ ≤ x₁ ^ 2 / 4 := by
    dsimp only [b₁, x₁]; rw [div_pow]
    have : n₁ * (k₁ : ℝ) ≤ n₁ ^ 2 / 2 := by nlinarith
    have := div_le_div_of_nonneg_right this (by positivity : 0 ≤ 2 * n ^ 2)
    linarith [show n₁ ^ 2 / 2 / (2 * n ^ 2) = n₁ ^ 2 / n ^ 2 / 4 by field_simp [ne_of_gt hn_pos]; ring]
  have hb₂_hi : b₂ ≤ x₂ ^ 2 / 4 := by
    dsimp only [b₂, x₂]; rw [div_pow]
    have : n₂ * (k₂ : ℝ) ≤ n₂ ^ 2 / 2 := by nlinarith
    have := div_le_div_of_nonneg_right this (by positivity : 0 ≤ 2 * n ^ 2)
    linarith [show n₂ ^ 2 / 2 / (2 * n ^ 2) = n₂ ^ 2 / n ^ 2 / 4 by field_simp [ne_of_gt hn_pos]; ring]
  have hb₃_hi : b₃ ≤ x₃ ^ 2 / 4 := by
    dsimp only [b₃, x₃]; rw [div_pow]
    have : n₃ * (k₃ : ℝ) ≤ n₃ ^ 2 / 2 := by nlinarith
    have := div_le_div_of_nonneg_right this (by positivity : 0 ≤ 2 * n ^ 2)
    linarith [show n₃ ^ 2 / 2 / (2 * n ^ 2) = n₃ ^ 2 / n ^ 2 / 4 by field_simp [ne_of_gt hn_pos]; ring]
  have hx₁_le : x₁ ≤ 2 * d := by nlinarith [hb₁_lo, hb₁_hi]
  have hx₂_le : x₂ ≤ 2 * d := by nlinarith [hb₂_lo, hb₂_hi]
  have hx₃_le : x₃ ≤ 2 * d := by nlinarith [hb₃_lo, hb₃_hi]
  have hx₁_ge : 1 - 4 * d ≤ x₁ := by linarith
  have hx₂_ge : 1 - 4 * d ≤ x₂ := by linarith
  have hx₃_ge : 1 - 4 * d ≤ x₃ := by linarith
  -- Every part has strictly positive degree (k_i > 0) since 1 - 4 d > d!
  have hk₁_pos : 0 < (k₁ : ℝ) := by
    have : d < x₁ := by linarith
    have : d * n < n₁ := by dsimp only [x₁] at this; exact (lt_div_iff₀ hn_pos).mp this
    dsimp only [n] at *; linarith
  have hk₂_pos : 0 < (k₂ : ℝ) := by
    have : d < x₂ := by linarith
    have : d * n < n₂ := by dsimp only [x₂] at this; exact (lt_div_iff₀ hn_pos).mp this
    dsimp only [n] at *; linarith
  have hk₃_pos : 0 < (k₃ : ℝ) := by
    have : d < x₃ := by linarith
    have : d * n < n₃ := by dsimp only [x₃] at this; exact (lt_div_iff₀ hn_pos).mp this
    dsimp only [n] at *; linarith
  -- Profile weights T, L_i, s_i, P_i, Y_i of Section 7.2
  set T : ℝ := (b₁ + b₂ + b₃ + x₁ * x₂ + x₁ * x₃ + x₂ * x₃) / 6
  set L₁ : ℝ := (2 * b₁ + x₁ * (1 - x₁)) / 3
  set L₂ : ℝ := (2 * b₂ + x₂ * (1 - x₂)) / 3
  set L₃ : ℝ := (2 * b₃ + x₃ * (1 - x₃)) / 3
  set s₁ : ℝ := L₁ - 2 * b₁
  set s₂ : ℝ := L₂ - 2 * b₂
  set s₃ : ℝ := L₃ - 2 * b₃
  set P₁ : ℝ := T - L₁ + b₁
  set P₂ : ℝ := T - L₂ + b₂
  set P₃ : ℝ := T - L₃ + b₃
  set Y₁ : ℝ := (-s₁ + s₂ + s₃) / 2
  set Y₂ : ℝ := (s₁ - s₂ + s₃) / 2
  set Y₃ : ℝ := (s₁ + s₂ - s₃) / 2
  -- Prove P_i ≥ 0 via the exact square (x_i - (d/2 + (1-d)/3))^2 + ... ≥ 0!
  have hP_nn : ∀ a y z ba by_ bz : ℝ, a + y + z = 1 →
      a * (a - d) / 2 ≤ ba → y * (y - d) / 2 ≤ by_ → z * (z - d) / 2 ≤ bz →
      0 ≤ (ba + by_ + bz + a * y + a * z + y * z) / 6 - (2 * ba + a * (1 - a)) / 3 + ba := by
    intro a y z ba by_ bz hsum hba hby hbz
    have hsimp : (ba + by_ + bz + a * y + a * z + y * z) / 6 - (2 * ba + a * (1 - a)) / 3 + ba =
        (3 * ba + by_ + bz + a * y + a * z + y * z - 2 * a * (1 - a)) / 6 := by ring
    rw [hsimp]
    have hlow : 3 * (a * (a - d) / 2) + (y * (y - d) / 2) + (z * (z - d) / 2) +
        a * y + a * z + y * z - 2 * a * (1 - a) =
        (3 * a - (2 + d) / 2) ^ 2 / 3 - (d ^ 2 + 10 * d - 2) / 12 := by
      have hz : z = 1 - a - y := by linarith
      rw [hz]; ring
    rw [hd_eq0] at hlow
    have hsq0 : 0 ≤ (3 * a - (2 + d) / 2) ^ 2 / 3 := by positivity
    linarith
  have hP₁_nn : 0 ≤ P₁ := hP_nn x₁ x₂ x₃ b₁ b₂ b₃ hx_sum hb₁_lo hb₂_lo hb₃_lo
  have hP₂_nn : 0 ≤ P₂ := by
    have := hP_nn x₂ x₁ x₃ b₂ b₁ b₃ (by linarith) hb₂_lo hb₁_lo hb₃_lo
    dsimp only [P₂, T, L₂]; linarith
  have hP₃_nn : 0 ≤ P₃ := by
    have := hP_nn x₃ x₁ x₂ b₃ b₁ b₂ (by linarith) hb₃_lo hb₁_lo hb₂_lo
    dsimp only [P₃, T, L₃]; linarith
  -- Prove Y_i ≥ 0 via concavity of g(x) = x(1-2x)/3 and endpoint bound 2(4d-1)(5d-1)/3 ≥ 0!
  have hY_nn : ∀ x y z bx by_ bz : ℝ, x + y + z = 1 →
      1 - 4 * d ≤ x → y ≤ 2 * d → z ≤ 2 * d →
      x * (x - d) / 2 ≤ bx → by_ ≤ y ^ 2 / 4 → bz ≤ z ^ 2 / 4 →
      0 ≤ (-((2 * bx + x * (1 - x)) / 3 - 2 * bx) +
           ((2 * by_ + y * (1 - y)) / 3 - 2 * by_) +
           ((2 * bz + z * (1 - z)) / 3 - 2 * bz)) / 2 := by
    intro x y z bx by_ bz hsum hxge hyle hzle hbx hby hbz
    have hsx : (2 * bx + x * (1 - x)) / 3 - 2 * bx ≤ x * (1 + 2 * d - 3 * x) / 3 := by linarith
    have hsy : y * (1 - 2 * y) / 3 ≤ (2 * by_ + y * (1 - y)) / 3 - 2 * by_ := by linarith
    have hsz : z * (1 - 2 * z) / 3 ≤ (2 * bz + z * (1 - z)) / 3 - 2 * bz := by linarith
    -- Concavity: y(1-2y) + z(1-2z) ≥ (2d)(1-4d) + (1-x-2d)(1-2(1-x-2d)) because (2d-y)(2d-z) ≥ 0!
    have hconc : (2 * d) * (1 - 4 * d) + (1 - x - 2 * d) * (1 - 2 * (1 - x - 2 * d)) ≤
        y * (1 - 2 * y) + z * (1 - 2 * z) := by
      have hid : y * (1 - 2 * y) + z * (1 - 2 * z) -
          ((2 * d) * (1 - 4 * d) + (1 - x - 2 * d) * (1 - 2 * (1 - x - 2 * d))) =
          4 * (2 * d - y) * (2 * d - z) := by
        have hyz : z = 1 - x - y := by linarith
        rw [hyz]; ring
      have hprod : 0 ≤ 4 * (2 * d - y) * (2 * d - z) :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
      linarith
    have hend : x * (1 + 2 * d - 3 * x) ≤
        (2 * d) * (1 - 4 * d) + (1 - x - 2 * d) * (1 - 2 * (1 - x - 2 * d)) := by
      have hid : (2 * d) * (1 - 4 * d) + (1 - x - 2 * d) * (1 - 2 * (1 - x - 2 * d)) -
          x * (1 + 2 * d - 3 * x) =
          (x - (1 - 4 * d)) * (x + (3 - 14 * d)) + 2 * (1 - 4 * d) * (1 - 5 * d) := by ring
      have h1 : 0 ≤ (x - (1 - 4 * d)) * (x + (3 - 14 * d)) :=
        mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ 2 * (1 - 4 * d) * (1 - 5 * d) :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
      linarith
    linarith
  have hY₁_nn : 0 ≤ Y₁ := hY_nn x₁ x₂ x₃ b₁ b₂ b₃ hx_sum hx₁_ge hx₂_le hx₃_le hb₁_lo hb₂_hi hb₃_hi
  have hY₂_nn : 0 ≤ Y₂ := by
    have := hY_nn x₂ x₁ x₃ b₂ b₁ b₃ (by linarith) hx₂_ge hx₁_le hx₃_le hb₂_lo hb₁_hi hb₃_hi
    dsimp only [Y₂, s₁, s₂, s₃, L₁, L₂, L₃]; linarith
  have hY₃_nn : 0 ≤ Y₃ := by
    have := hY_nn x₃ x₁ x₂ b₃ b₁ b₂ (by linarith) hx₃_ge hx₁_le hx₂_le hb₃_lo hb₁_hi hb₂_hi
    dsimp only [Y₃, s₁, s₂, s₃, L₁, L₂, L₃]; linarith
  -- Exact algebraic identities verifying the 6 edge loads!
  have hx₃_eq : x₃ = 1 - x₁ - x₂ := by linarith
  have hid_b₁ : P₂ + P₃ + Y₁ = b₁ := by
    dsimp only [P₂, P₃, Y₁, s₁, s₂, s₃, T, L₁, L₂, L₃]; rw [hx₃_eq]; ring
  have hid_b₂ : P₁ + P₃ + Y₂ = b₂ := by
    dsimp only [P₁, P₃, Y₂, s₁, s₂, s₃, T, L₁, L₂, L₃]; rw [hx₃_eq]; ring
  have hid_b₃ : P₁ + P₂ + Y₃ = b₃ := by
    dsimp only [P₁, P₂, Y₃, s₁, s₂, s₃, T, L₁, L₂, L₃]; rw [hx₃_eq]; ring
  have hid_x₁₂ : 4 * P₃ + 2 * Y₁ + 2 * Y₂ + Y₃ = x₁ * x₂ := by
    dsimp only [P₃, Y₁, Y₂, Y₃, s₁, s₂, s₃, T, L₁, L₂, L₃]; rw [hx₃_eq]; ring
  have hid_x₁₃ : 4 * P₂ + 2 * Y₁ + Y₂ + 2 * Y₃ = x₁ * x₃ := by
    dsimp only [P₂, Y₁, Y₂, Y₃, s₁, s₂, s₃, T, L₁, L₂, L₃]; rw [hx₃_eq]; ring
  have hid_x₂₃ : 4 * P₁ + Y₁ + 2 * Y₂ + 2 * Y₃ = x₂ * x₃ := by
    dsimp only [P₁, Y₁, Y₂, Y₃, s₁, s₂, s₃, T, L₁, L₂, L₃]; rw [hx₃_eq]; ring
  exact three_part_profile_decomp H₁ H₂ H₃ h1ne h2ne h3ne k₁ k₂ k₃ hr₁ hr₂ hr₃
    hk₁_pos hk₂_pos hk₃_pos P₁ P₂ P₃ Y₁ Y₂ Y₃
    hP₁_nn hP₂_nn hP₃_nn hY₁_nn hY₂_nn hY₃_nn
    hid_b₁ hid_b₂ hid_b₃ hid_x₁₂ hid_x₁₃ hid_x₂₃
set_option maxHeartbeats 400000 in
/-- **Section 7.1 Matching Necessity**: for every `ε > 0`, there exists a complete join of three
nonempty regular triangle-free (bipartite circulant) graphs with minimum degree
`≥ (6 - 3√3 - ε) * n` that admits NO fractional $K_4$-decomposition! -/
theorem three_part_necessity :
    ∀ ε > 0, ∃ (m₁₂ m₃ d₁₂ d₃ : ℕ), 0 < m₁₂ ∧ 0 < m₃ ∧ d₁₂ ≤ m₁₂ ∧ d₃ ≤ m₃ ∧
      (∀ v, (6 - 3 * Real.sqrt 3 - ε) *
          (Fintype.card ((Fin m₁₂ ⊕ Fin m₁₂) ⊕ (Fin m₁₂ ⊕ Fin m₁₂) ⊕ (Fin m₃ ⊕ Fin m₃)) : ℝ) ≤
        ((threePartJoin (bipCircGraph m₁₂ d₁₂) (bipCircGraph m₁₂ d₁₂) (bipCircGraph m₃ d₃)).degree v : ℝ)) ∧
      ¬ HasFractionalCliqueDecomp
        (threePartJoin (bipCircGraph m₁₂ d₁₂) (bipCircGraph m₁₂ d₁₂) (bipCircGraph m₃ d₃)) 4 := by
  intro ε hε
  -- Choose rational a ∈ (73/100, 74/100) close to √3 - 1 and small rational δ > 0 so
  -- (2 + u)/(2 + a) ≥ 6 - 3√3 - ε where u = (4a - 2)/(4 + a) - δ!
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_lo : (173 / 100 : ℝ) < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hs3_hi : Real.sqrt 3 < 174 / 100 := by nlinarith [Real.sqrt_nonneg 3]
  let astar : ℝ := Real.sqrt 3 - 1
  -- Pick rational a close to astar: |(2 + (4a-2)/(4+a))/(2+a) - (6 - 3√3)| ≤ 4 * |a - astar|
  let η : ℝ := min (1 / 1000) (ε / 10)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  rcases exists_rat_btwn (show astar < astar + η by linarith) with ⟨a, ha_gt, ha_lt⟩
  have ha_lo : (73 / 100 : ℚ) < a :=
    Rat.cast_lt (K := ℝ) |>.mp (by push_cast; dsimp only [astar] at *; linarith)
  have ha_hi : a < 75 / 100 := by
    have hη_le : η ≤ 1 / 1000 := min_le_left _ _
    exact Rat.cast_lt (K := ℝ) |>.mp (by push_cast; dsimp only [astar] at *; linarith)
  -- Pick rational δ > 0 with δ < min (1/100) (ε / 2)
  rcases exists_rat_btwn (show (0 : ℝ) < min (1 / 100) (ε / 2) by positivity) with ⟨δ, hδ_posR, hδ_ltR⟩
  have hδ_pos : (0 : ℚ) < δ := by exact_mod_cast hδ_posR
  have hδ_lt100 : δ < 1 / 100 :=
    Rat.cast_lt (K := ℝ) |>.mp (by push_cast; exact lt_of_lt_of_le hδ_ltR (min_le_left _ _))
  let u : ℚ := (4 * a - 2) / (4 + a) - δ
  have hu_pos : (0 : ℚ) < u := by
    dsimp only [u]
    have h1 : (4 + a : ℚ) > 0 := by linarith
    have h2 : (1 / 10 : ℚ) < (4 * a - 2) / (4 + a) := by
      rw [lt_div_iff₀ h1]; linarith
    linarith
  have hu_le_half_a : u ≤ a / 2 := by
    dsimp only [u]
    have h1 : (4 + a : ℚ) > 0 := by linarith
    have h2 : (4 * a - 2) / (4 + a) ≤ a / 2 := by
      rw [div_le_iff₀ h1]; nlinarith
    linarith
  have h1mau_le_half : 1 - a + u ≤ 1 / 2 := by
    dsimp only [u]
    have h1 : (4 + a : ℚ) > 0 := by linarith
    have h2 : (4 * a - 2) / (4 + a) ≤ a - 1 / 2 := by
      rw [div_le_iff₀ h1]; nlinarith
    linarith
  have h1mau_pos : (0 : ℚ) < 1 - a + u := by linarith
  -- Clear denominators so m₁₂ = M, m₃ = a * M, d₁₂ = 2 * M * (1 - a + u), d₃ = 2 * M * u are integers!
  let M : ℕ := a.den * u.den
  have hM_pos : 0 < M := Nat.mul_pos a.pos u.pos
  have haM : ∃ m₃ : ℕ, (m₃ : ℚ) = a * (M : ℚ) := by
    have hpos : 0 < a.num := Rat.num_pos.mpr (by linarith)
    refine ⟨a.num.toNat * u.den, ?_⟩
    have hden_ne : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt a.pos)
    calc ((a.num.toNat * u.den : ℕ) : ℚ)
        = (a.num : ℚ) * (u.den : ℚ) := by
          rw [Nat.cast_mul, ← Int.cast_natCast a.num.toNat, Int.toNat_of_nonneg (le_of_lt hpos)]
      _ = ((a.num : ℚ) / (a.den : ℚ)) * ((a.den : ℚ) * (u.den : ℚ)) := by field_simp [hden_ne]
      _ = a * (M : ℚ) := by rw [Rat.num_div_den a]; dsimp only [M]; push_cast; ring
  have huM : ∃ k₃ : ℕ, (k₃ : ℚ) = u * (M : ℚ) := by
    have hpos : 0 < u.num := Rat.num_pos.mpr hu_pos
    refine ⟨u.num.toNat * a.den, ?_⟩
    have hden_ne : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt u.pos)
    calc ((u.num.toNat * a.den : ℕ) : ℚ)
        = (u.num : ℚ) * (a.den : ℚ) := by
          rw [Nat.cast_mul, ← Int.cast_natCast u.num.toNat, Int.toNat_of_nonneg (le_of_lt hpos)]
      _ = ((u.num : ℚ) / (u.den : ℚ)) * ((a.den : ℚ) * (u.den : ℚ)) := by field_simp [hden_ne]
      _ = u * (M : ℚ) := by rw [Rat.num_div_den u]; dsimp only [M]; push_cast; ring
  rcases haM with ⟨m₃, hm₃⟩
  rcases huM with ⟨k₃, hk₃⟩
  let m₁₂ : ℕ := M
  let d₁₂ : ℕ := 2 * (M - m₃ + k₃)
  let d₃ : ℕ := 2 * k₃
  have hMQ_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM_pos
  have hm₃_lt_M : m₃ < M := by
    have : (m₃ : ℚ) < (M : ℚ) := by rw [hm₃]; nlinarith
    exact_mod_cast this
  have hm₃_pos : 0 < m₃ := by
    have : (0 : ℚ) < (m₃ : ℚ) := by rw [hm₃]; exact mul_pos (by linarith) hMQ_pos
    exact_mod_cast this
  have hd₁₂_le : d₁₂ ≤ m₁₂ := by
    have : (d₁₂ : ℚ) ≤ (m₁₂ : ℚ) := by
      have hcast : (d₁₂ : ℚ) = 2 * ((M : ℚ) - (m₃ : ℚ) + (k₃ : ℚ)) := by
        dsimp only [d₁₂]; push_cast [Nat.cast_sub (le_of_lt hm₃_lt_M)]; ring
      rw [hcast, hm₃, hk₃]
      have hM_nn : (0 : ℚ) ≤ (M : ℚ) := Nat.cast_nonneg M
      nlinarith
    exact_mod_cast this
  have hd₃_le : d₃ ≤ m₃ := by
    have : (d₃ : ℚ) ≤ (m₃ : ℚ) := by
      have hcast : (d₃ : ℚ) = 2 * (k₃ : ℚ) := by dsimp only [d₃]; push_cast; ring
      rw [hcast, hm₃, hk₃]
      have hM_nn : (0 : ℚ) ≤ (M : ℚ) := Nat.cast_nonneg M
      nlinarith
    exact_mod_cast this
  refine ⟨m₁₂, m₃, d₁₂, d₃, hM_pos, hm₃_pos, hd₁₂_le, hd₃_le, ?_, ?_⟩
  · -- Degree fraction check: every vertex has degree 2*M*(2 + u) out of total 2*M*(2 + a)
    let G := threePartJoin (bipCircGraph m₁₂ d₁₂) (bipCircGraph m₁₂ d₁₂) (bipCircGraph m₃ d₃)
    rcases threePartJoin_degrees (bipCircGraph m₁₂ d₁₂) (bipCircGraph m₁₂ d₁₂) (bipCircGraph m₃ d₃) with
      ⟨hdeg1, hdeg2, hdeg3⟩
    have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hm₃R : (m₃ : ℝ) = (a : ℝ) * (M : ℝ) := by exact_mod_cast hm₃
    have hk₃R : (k₃ : ℝ) = (u : ℝ) * (M : ℝ) := by exact_mod_cast hk₃
    have hd₁₂R : (d₁₂ : ℝ) = 2 * (1 - (a : ℝ) + (u : ℝ)) * (M : ℝ) := by
      have : (d₁₂ : ℝ) = 2 * ((M : ℝ) - (m₃ : ℝ) + (k₃ : ℝ)) := by
        dsimp only [d₁₂]; push_cast [Nat.cast_sub (le_of_lt hm₃_lt_M)]; ring
      rw [this, hm₃R, hk₃R]; ring
    have hd₃R : (d₃ : ℝ) = 2 * (u : ℝ) * (M : ℝ) := by
      dsimp only [d₃]; push_cast; rw [hk₃R]; ring
    have hcard_tot : (Fintype.card ((Fin m₁₂ ⊕ Fin m₁₂) ⊕ (Fin m₁₂ ⊕ Fin m₁₂) ⊕ (Fin m₃ ⊕ Fin m₃)) : ℝ) =
        2 * (2 + (a : ℝ)) * (M : ℝ) := by
      simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
      dsimp only [m₁₂]; rw [hm₃R]; ring
    have hdeg_all : ∀ v, (G.degree v : ℝ) = 2 * (2 + (u : ℝ)) * (M : ℝ) := by
      intro v
      rcases v with x | (x | x)
      · rw [hdeg1 x, bipCircGraph_degree hd₁₂_le x]
        simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
        dsimp only [m₁₂]; rw [hd₁₂R, hm₃R]; ring
      · rw [hdeg2 x, bipCircGraph_degree hd₁₂_le x]
        simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
        dsimp only [m₁₂]; rw [hd₁₂R, hm₃R]; ring
      · rw [hdeg3 x, bipCircGraph_degree hd₃_le x]
        simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
        dsimp only [m₁₂]; rw [hd₃R]; ring
    -- Bound (2 + u) / (2 + a) ≥ 6 - 3√3 - ε
    have hratio : 6 - 3 * Real.sqrt 3 - ε ≤ (2 + (u : ℝ)) / (2 + (a : ℝ)) := by
      have haR_lo : (73 / 100 : ℝ) < (a : ℝ) := by
        have := Rat.cast_lt (K := ℝ) |>.mpr ha_lo; push_cast at this; exact this
      have haR_hi : (a : ℝ) < 75 / 100 := by
        have := Rat.cast_lt (K := ℝ) |>.mpr ha_hi; push_cast at this; exact this
      have h2a_pos : 0 < 2 + (a : ℝ) := by linarith
      have h4a_pos : 0 < 4 + (a : ℝ) := by linarith
      have huR : (u : ℝ) = (4 * (a : ℝ) - 2) / (4 + (a : ℝ)) - (δ : ℝ) := by dsimp only [u]; push_cast; ring
      have hval : (2 + (4 * (a : ℝ) - 2) / (4 + (a : ℝ))) / (2 + (a : ℝ)) =
          1 - ((a : ℝ) ^ 2 + 2) / ((4 + (a : ℝ)) * (2 + (a : ℝ))) := by
        field_simp [ne_of_gt h2a_pos, ne_of_gt h4a_pos]; ring
      have hopt : (astar ^ 2 + 2) / ((4 + astar) * (2 + astar)) = 3 * Real.sqrt 3 - 5 := by
        dsimp only [astar]
        have hden : (4 + (Real.sqrt 3 - 1)) * (2 + (Real.sqrt 3 - 1)) ≠ 0 := by nlinarith
        rw [div_eq_iff hden]
        have h1 : (Real.sqrt 3 - 1) ^ 2 + 2 = Real.sqrt 3 ^ 2 - 2 * Real.sqrt 3 + 3 := by ring
        have h2 : (3 * Real.sqrt 3 - 5) * ((4 + (Real.sqrt 3 - 1)) * (2 + (Real.sqrt 3 - 1))) =
            3 * Real.sqrt 3 ^ 2 * Real.sqrt 3 + 7 * Real.sqrt 3 ^ 2 - 11 * Real.sqrt 3 - 15 := by ring
        rw [h1, h2, hsq3]; ring
      have hdiff_a : ((a : ℝ) ^ 2 + 2) / ((4 + (a : ℝ)) * (2 + (a : ℝ))) -
          (astar ^ 2 + 2) / ((4 + astar) * (2 + astar)) ≤ ε / 2 := by
        have hda : 0 < (a : ℝ) - astar := by linarith
        have hda_le : (a : ℝ) - astar ≤ ε / 10 := le_trans (le_of_lt (by linarith)) (min_le_right _ _)
        have hden1 : 0 < (4 + (a : ℝ)) * (2 + (a : ℝ)) := mul_pos h4a_pos h2a_pos
        have hden2 : 0 < (4 + astar) * (2 + astar) := by dsimp only [astar]; nlinarith
        have hdiff_id : ((a : ℝ) ^ 2 + 2) / ((4 + (a : ℝ)) * (2 + (a : ℝ))) -
            (astar ^ 2 + 2) / ((4 + astar) * (2 + astar)) =
            ((a : ℝ) - astar) * (6 * (a : ℝ) * astar + 6 * ((a : ℝ) + astar) - 12) /
              (((4 + (a : ℝ)) * (2 + (a : ℝ))) * ((4 + astar) * (2 + astar))) := by
          rw [div_sub_div _ _ (ne_of_gt hden1) (ne_of_gt hden2)]
          congr 1; ring
        rw [hdiff_id, div_le_iff₀ (mul_pos hden1 hden2)]
        have hnum_le : 6 * (a : ℝ) * astar + 6 * ((a : ℝ) + astar) - 12 ≤ 5 := by dsimp only [astar]; nlinarith
        have hden_ge : 10 ≤ ((4 + (a : ℝ)) * (2 + (a : ℝ))) * ((4 + astar) * (2 + astar)) := by
          dsimp only [astar]; nlinarith
        nlinarith
      have hδ_le : (δ : ℝ) / (2 + (a : ℝ)) ≤ ε / 2 := by
        rw [div_le_iff₀ h2a_pos]
        have h1 : (δ : ℝ) < ε / 2 := lt_of_lt_of_le hδ_ltR (min_le_right _ _)
        nlinarith
      rw [huR, show (2 + ((4 * (a : ℝ) - 2) / (4 + (a : ℝ)) - (δ : ℝ))) / (2 + (a : ℝ)) =
          (2 + (4 * (a : ℝ) - 2) / (4 + (a : ℝ))) / (2 + (a : ℝ)) - (δ : ℝ) / (2 + (a : ℝ)) by ring, hval]
      linarith [hopt, hdiff_a, hδ_le]
    intro v
    rw [hcard_tot, hdeg_all v]
    have h2a_pos : 0 < 2 + (a : ℝ) := by
      have h1 := Rat.cast_lt (K := ℝ) |>.mpr ha_lo; push_cast at h1; linarith
    have h1 := (le_div_iff₀ h2a_pos).mp hratio
    nlinarith
  · -- Non-decomposability via `set_occupancy_obstruction` with X = part 1 and k = 1!
    intro hdec
    let G := threePartJoin (bipCircGraph m₁₂ d₁₂) (bipCircGraph m₁₂ d₁₂) (bipCircGraph m₃ d₃)
    let X : Finset ((Fin m₁₂ ⊕ Fin m₁₂) ⊕ (Fin m₁₂ ⊕ Fin m₁₂) ⊕ (Fin m₃ ⊕ Fin m₃)) := Finset.univ.image Sum.inl
    have hobs := set_occupancy_obstruction G (by omega : 2 ≤ 4) hdec X 1
    rcases threePartJoin_degrees (bipCircGraph m₁₂ d₁₂) (bipCircGraph m₁₂ d₁₂) (bipCircGraph m₃ d₃) with
      ⟨hdeg1, hdeg2, hdeg3⟩
    have hm₃R : (m₃ : ℝ) = (a : ℝ) * (M : ℝ) := by exact_mod_cast hm₃
    have hk₃R : (k₃ : ℝ) = (u : ℝ) * (M : ℝ) := by exact_mod_cast hk₃
    have hd₁₂R : (d₁₂ : ℝ) = 2 * (1 - (a : ℝ) + (u : ℝ)) * (M : ℝ) := by
      have : (d₁₂ : ℝ) = 2 * ((M : ℝ) - (m₃ : ℝ) + (k₃ : ℝ)) := by
        dsimp only [d₁₂]; push_cast [Nat.cast_sub (le_of_lt hm₃_lt_M)]; ring
      rw [this, hm₃R, hk₃R]; ring
    have hd₃R : (d₃ : ℝ) = 2 * (u : ℝ) * (M : ℝ) := by
      dsimp only [d₃]; push_cast; rw [hk₃R]; ring
    have hdeg_all : ∀ v, (G.degree v : ℝ) = 2 * (2 + (u : ℝ)) * (M : ℝ) := by
      intro v
      rcases v with x | (x | x)
      · rw [hdeg1 x, bipCircGraph_degree hd₁₂_le x]; simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
        dsimp only [m₁₂]; rw [hd₁₂R, hm₃R]; ring
      · rw [hdeg2 x, bipCircGraph_degree hd₁₂_le x]; simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
        dsimp only [m₁₂]; rw [hd₁₂R, hm₃R]; ring
      · rw [hdeg3 x, bipCircGraph_degree hd₃_le x]; simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
        dsimp only [m₁₂]; rw [hd₃R]; ring
    have hXX : (∑ x ∈ X, ∑ y ∈ X, if G.Adj x y then (1 : ℝ) else 0) =
        2 * (M : ℝ) * (d₁₂ : ℝ) := by
      dsimp only [X]
      rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl_injective h)]
      have hinner : ∀ x : Fin m₁₂ ⊕ Fin m₁₂,
          (∑ y ∈ Finset.univ.image Sum.inl, if G.Adj (Sum.inl x) y then (1 : ℝ) else 0) = (d₁₂ : ℝ) := by
        intro x
        rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl_injective h)]
        change (∑ y : Fin m₁₂ ⊕ Fin m₁₂, if (bipCircGraph m₁₂ d₁₂).Adj x y then (1 : ℝ) else 0) = (d₁₂ : ℝ)
        conv_rhs => rw [← bipCircGraph_degree hd₁₂_le x]
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext y; simp [SimpleGraph.mem_neighborFinset]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [m₁₂]; push_cast; ring
    have hXdeg : ∑ x ∈ X, (G.degree x : ℝ) = 2 * (M : ℝ) * (2 * (2 + (u : ℝ)) * (M : ℝ)) := by
      dsimp only [X]
      rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl_injective h)]
      simp_rw [hdeg_all, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [m₁₂]; push_cast; ring
    have hVdeg : ∑ x, (G.degree x : ℝ) = 2 * (2 + (a : ℝ)) * (M : ℝ) * (2 * (2 + (u : ℝ)) * (M : ℝ)) := by
      simp_rw [hdeg_all, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [m₁₂]; push_cast; rw [hm₃R]; ring
    rw [hXX, hXdeg, hVdeg, hd₁₂R] at hobs
    have huR : (u : ℝ) = (4 * (a : ℝ) - 2) / (4 + (a : ℝ)) - (δ : ℝ) := by dsimp only [u]; push_cast; ring
    have h4a_ne : 4 + (a : ℝ) ≠ 0 := by
      have h1 := Rat.cast_lt (K := ℝ) |>.mpr ha_lo; push_cast at h1; linarith
    have hid :
        2 * (M : ℝ) * (2 * (1 - (a : ℝ) + (u : ℝ)) * (M : ℝ)) -
        2 * ((1 : ℕ) : ℝ) / ((4 : ℕ) - 1) * (2 * (M : ℝ) * (2 * (2 + (u : ℝ)) * (M : ℝ))) +
        ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) / ((4 : ℕ) * ((4 : ℕ) - 1)) *
          (2 * (2 + (a : ℝ)) * (M : ℝ) * (2 * (2 + (u : ℝ)) * (M : ℝ))) =
        -(2 / 3 : ℝ) * (4 + (a : ℝ)) * (δ : ℝ) * (M : ℝ) ^ 2 := by
      rw [huR]; push_cast; field_simp [h4a_ne]; ring
    rw [hid] at hobs
    have hpos : 0 < (2 / 3 : ℝ) * (4 + (a : ℝ)) * (δ : ℝ) * (M : ℝ) ^ 2 := by
      have ha_pos : 0 < 4 + (a : ℝ) := by
        have h1 := Rat.cast_lt (K := ℝ) |>.mpr ha_lo; push_cast at h1; linarith
      have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      positivity
    linarith

/-- **Exact Three-Part $K_4$ Threshold Theorem (§7)**: on complete joins of three nonempty regular
triangle-free graphs, the exact fractional $K_4$-decomposition threshold is $6 - 3\sqrt{3}$. -/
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
  ⟨fun H₁ H₂ H₃ _ _ _ h1 h2 h3 k₁ k₂ k₃ hr₁ hr₂ hr₃ htf₁ htf₂ htf₃ hmin =>
    three_part_sufficiency H₁ H₂ H₃ h1 h2 h3 k₁ k₂ k₃ hr₁ hr₂ hr₃ htf₁ htf₂ htf₃ hmin,
   three_part_necessity⟩

end ThreePartExact

end FractionalCliqueDecomp
