module

public import FractionalCliqueDecomp.Basic
public import FractionalCliqueDecomp.Sperner

/-!
# Simultaneous Vertex-and-Edge Reweighting Engine (§4), Repaired Convexity Condition `(4')`, and Inductive Transfer

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module formalizes the baseline reweighting engine completely end-to-end:
1. **§4.1 Excess Removal and Motzkin–Straus Bound** (`motzkin_straus_support`,
   `exists_peeled_remainder`): removes support $r$-cliques from the strict-excess set
   $S = \{i : a_i < d\}$ while preserving the degree floor, guaranteeing
   $\int u_i \le (r - 1) d^2 / 4$.
2. **§4.2–4.3 Repaired Scalar Certificate `StepCert` with Repaired `(4')` Convexity Condition**:
   drops the unused conditions $s \ge d$ and $2s \ge d + 2h/r$ (retaining $s > 0$), establishes
   term-by-term convexity of the row bound using $C_{ij} \ge (D + d - a_i') + B_{ij}$, and
   proves polytope invariance of the simultaneous map `(3)` (`jointMap_mem_polytope`).
3. **§4.5 Explicit Lipschitz Retraction + Sperner Approximate Fixed Point**
   (`exists_approx_fixed_point_jointMap`): constructs a Lipschitz self-map on the standard
   simplex retracting onto the admissible polytope and extracts an $\eta$-approximate fixed
   point for any $\eta > 0$.
4. **§4.4–4.5 Link Coverage, Cancellation Identity `(5)`, and Inductive Transfer**
   (`step_transfer`): drops $m_i = 0$ vertices from links, applies $P_{r-1}(b)$ to every
   positive-mass root link, proves the exact algebraic cancellation to $rS/(r-2)$ and the
   $(3 + 4/(r-2))\eta$ perturbation bound, and concludes `P_prop (r - 1) b → P_prop r d`.
-/

@[expose] public section

namespace FractionalCliqueDecomp

open Finset BigOperators

/-! ### 1. Section 4.1: Motzkin–Straus and Excess Removal -/

section ExcessRemoval

/-- Weighted Motzkin–Straus bound on a finite subset `S` containing no support $r$-clique of `W`. -/
theorem motzkin_straus_support {n r : ℕ} (hr : 2 ≤ r)
    (W : Fin n → Fin n → ℝ) (hW_symm : ∀ i j, W i j = W j i) (hW_diag : ∀ i, W i i = 0)
    (hW_le1 : ∀ i j, W i j ≤ 1)
    (S : Finset (Fin n)) (hno : ∀ Q ⊆ S, ¬ IsSupportClique W r Q)
    (y : Fin n → ℝ) (hy0 : ∀ i, 0 ≤ y i) (hy_supp : ∀ i, i ∉ S → y i = 0) :
    ∑ i : Fin n, ∑ j : Fin n, W i j * y i * y j ≤
      (1 - 1 / ((r : ℝ) - 1)) * (∑ i : Fin n, y i) ^ 2 := by
  classical
  -- Replace W by its 0-1 support adjacency matrix A
  let A : Fin n → Fin n → ℝ := fun i j => if 0 < W i j then 1 else 0
  have hA_symm : ∀ i j, A i j = A j i := fun i j => by simp only [A, hW_symm i j]
  have hA_diag : ∀ i, A i i = 0 := fun i => by simp [A, hW_diag i]
  have hW_le_A : ∀ i j, W i j * y i * y j ≤ A i j * y i * y j := by
    intro i j
    have hyij : 0 ≤ y i * y j := mul_nonneg (hy0 i) (hy0 j)
    have hWA : W i j ≤ A i j := by
      dsimp only [A]; split_ifs with hpos
      · exact hW_le1 i j
      · exact not_lt.mp hpos
    nlinarith
  suffices hA_bound : ∀ (m : ℕ) (z : Fin n → ℝ),
      (∀ i, 0 ≤ z i) → (∀ i, i ∉ S → z i = 0) →
      (Finset.univ.filter (fun i : Fin n => 0 < z i)).card ≤ m →
      ∑ i : Fin n, ∑ j : Fin n, A i j * z i * z j ≤
        (1 - 1 / ((r : ℝ) - 1)) * (∑ i : Fin n, z i) ^ 2 by
    have h1 : ∑ i : Fin n, ∑ j : Fin n, W i j * y i * y j ≤
        ∑ i : Fin n, ∑ j : Fin n, A i j * y i * y j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hW_le_A i j
    have hy_card : (Finset.univ.filter (fun i : Fin n => 0 < y i)).card ≤ n := by
      calc (Finset.univ.filter (fun i : Fin n => 0 < y i)).card
          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp
    exact le_trans h1 (hA_bound n y hy0 hy_supp hy_card)
  intro m
  induction m with
  | zero =>
    intro z hz0 _ hcard
    have hempty : Finset.univ.filter (fun i : Fin n => 0 < z i) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hz_eq0 : ∀ i, z i = 0 := fun i => by
      have hnot : ¬ (0 < z i) := by
        intro hpos
        have : i ∈ Finset.univ.filter (fun i : Fin n => 0 < z i) := by simp [hpos]
        rw [hempty] at this; exact Finset.notMem_empty i this
      linarith [hz0 i]
    simp [hz_eq0]
  | succ m ih =>
    intro z hz0 hz_supp hcard
    let supp := Finset.univ.filter (fun i : Fin n => 0 < z i)
    have hsupp_sub : supp ⊆ S := by
      intro i hi
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hnot
      linarith [hz_supp i hnot]
    by_cases hcl : ∀ u ∈ supp, ∀ v ∈ supp, u ≠ v → 0 < W u v
    · -- All positive-weight vertices form a support clique inside S, so |supp| ≤ r - 1
      have hcard_le : supp.card ≤ r - 1 := by
        by_contra hge
        have hge' : r ≤ supp.card := by omega
        rcases Finset.exists_subset_card_eq hge' with ⟨Q, hQsub, hQcard⟩
        exact hno Q (Finset.Subset.trans hQsub hsupp_sub)
          ⟨hQcard, fun u hu v hv huv => hcl u (hQsub hu) v (hQsub hv) huv⟩
      have hsum_z : ∑ i : Fin n, z i = ∑ i ∈ supp, z i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ supp) fun i _ hi => ?_
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact le_antisymm hi (hz0 i)
      have hquad : ∑ i : Fin n, ∑ j : Fin n, A i j * z i * z j ≤
          (∑ i ∈ supp, z i) ^ 2 - ∑ i ∈ supp, (z i) ^ 2 := by
        have h1 : ∑ i : Fin n, ∑ j : Fin n, A i j * z i * z j =
            ∑ i ∈ supp, ∑ j ∈ supp, A i j * z i * z j := by
          have hz0_out : ∀ i, i ∉ supp → z i = 0 := fun i hi => by
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
            exact le_antisymm hi (hz0 i)
          symm
          refine Finset.sum_subset (Finset.subset_univ supp) (fun i _ hi => ?_) |>.trans ?_
          · simp [hz0_out i hi]
          · refine Finset.sum_congr rfl fun i _ => ?_
            exact Finset.sum_subset (Finset.subset_univ supp) fun j _ hj => by
              rw [hz0_out j hj]; ring
        rw [h1]
        have h2 : ∑ i ∈ supp, ∑ j ∈ supp, (if i ≠ j then z i * z j else 0) =
            (∑ i ∈ supp, z i) ^ 2 - ∑ i ∈ supp, (z i) ^ 2 := by
          have hsq : (∑ i ∈ supp, z i) ^ 2 = ∑ i ∈ supp, ∑ j ∈ supp, z i * z j := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
          have hsplit : ∑ i ∈ supp, ∑ j ∈ supp, z i * z j =
              (∑ i ∈ supp, ∑ j ∈ supp, if i ≠ j then z i * z j else 0) +
              (∑ i ∈ supp, (z i) ^ 2) := by
            have hrow : ∀ i ∈ supp, ∑ j ∈ supp, z i * z j =
                (∑ j ∈ supp, if i ≠ j then z i * z j else 0) + (z i) ^ 2 := by
              intro i hi
              have hsum : ∑ j ∈ supp, (if i ≠ j then z i * z j else 0) =
                  ∑ j ∈ supp.erase i, z i * z j := by
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ (fun _ _ => rfl)
                ext j
                simp only [Finset.mem_filter, Finset.mem_erase]
                exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
              rw [hsum, sq, add_comm, Finset.add_sum_erase supp (fun j => z i * z j) hi]
            rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
          linarith
        rw [← h2]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp [hA_diag]
        · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
          have hAle1 : A i j ≤ 1 := by dsimp only [A]; split_ifs <;> norm_num
          have hyij : 0 ≤ z i * z j := mul_nonneg (hz0 i) (hz0 j)
          nlinarith
      -- Cauchy-Schwarz: (∑_{i ∈ supp} z i)^2 ≤ |supp| * ∑_{i ∈ supp} (z i)^2 ≤ (r - 1) * ∑ (z i)^2
      have hCS : (∑ i ∈ supp, z i) ^ 2 ≤ ((r : ℝ) - 1) * ∑ i ∈ supp, (z i) ^ 2 := by
        have hcs1 : (∑ i ∈ supp, (1 : ℝ) * z i) ^ 2 ≤
            (∑ _i ∈ supp, (1 : ℝ) ^ 2) * (∑ i ∈ supp, (z i) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq supp (fun _ => (1 : ℝ)) z
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs1
        have hcle : (supp.card : ℝ) ≤ (r : ℝ) - 1 := by
          have : (supp.card : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
          have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ r)]; norm_num
          linarith
        have hsq_nn : 0 ≤ ∑ i ∈ supp, (z i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        exact le_trans hcs1 (mul_le_mul_of_nonneg_right hcle hsq_nn)
      have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      have hsq_ge : (∑ i ∈ supp, z i) ^ 2 / ((r : ℝ) - 1) ≤ ∑ i ∈ supp, (z i) ^ 2 :=
        (div_le_iff₀ hr1_pos).mpr (by linarith)
      rw [hsum_z]
      calc ∑ i : Fin n, ∑ j : Fin n, A i j * z i * z j
          ≤ (∑ i ∈ supp, z i) ^ 2 - ∑ i ∈ supp, (z i) ^ 2 := hquad
        _ ≤ (∑ i ∈ supp, z i) ^ 2 - (∑ i ∈ supp, z i) ^ 2 / ((r : ℝ) - 1) := by linarith
        _ = (1 - 1 / ((r : ℝ) - 1)) * (∑ i ∈ supp, z i) ^ 2 := by
            field_simp [ne_of_gt hr1_pos]
    · -- Nonadjacent pair u ≠ v in supp: shift mass from smaller to larger A-neighborhood
      push Not at hcl
      rcases hcl with ⟨u₀, hu₀, v₀, hv₀, huv₀, hWle0⟩
      have hA_uv0 : A u₀ v₀ = 0 := by dsimp only [A]; exact ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hWle0)
      have hA_vu0 : A v₀ u₀ = 0 := by rw [hA_symm]; exact hA_uv0
      let du₀ := ∑ w : Fin n, A u₀ w * z w
      let dv₀ := ∑ w : Fin n, A v₀ w * z w
      -- Order so u gets mass from v and du ≥ dv
      have hex_pair : ∃ u v : Fin n, u ∈ supp ∧ v ∈ supp ∧ u ≠ v ∧ A u v = 0 ∧
          ∑ w : Fin n, A v w * z w ≤ ∑ w : Fin n, A u w * z w := by
        rcases le_total dv₀ du₀ with hle | hge
        · exact ⟨u₀, v₀, hu₀, hv₀, huv₀, hA_uv0, hle⟩
        · exact ⟨v₀, u₀, hv₀, hu₀, huv₀.symm, hA_vu0, hge⟩
      rcases hex_pair with ⟨u, v, hu, hv, huv, hAuv, hdv_le_du⟩
      have hAvu : A v u = 0 := by rw [hA_symm]; exact hAuv
      let z' : Fin n → ℝ := fun w => if w = u then z u + z v else if w = v then 0 else z w
      have hz'0 : ∀ w, 0 ≤ z' w := fun w => by
        dsimp only [z']; split_ifs
        · exact add_nonneg (hz0 u) (hz0 v)
        · exact le_refl 0
        · exact hz0 w
      have hz'_supp : ∀ w, w ∉ S → z' w = 0 := fun w hw => by
        dsimp only [z']; split_ifs with hwu hwv
        · subst hwu; exact absurd (hsupp_sub hu) hw
        · rfl
        · exact hz_supp w hw
      have hz'_sum : ∑ w : Fin n, z' w = ∑ w : Fin n, z w := by
        have hsplit : ∀ f : Fin n → ℝ, ∑ w : Fin n, f w =
            f u + f v + ∑ w ∈ (Finset.univ.erase u).erase v, f w := by
          intro f
          rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ u)]
          have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
          rw [← Finset.add_sum_erase (Finset.univ.erase u) f hv_mem]; ring
        rw [hsplit z', hsplit z]
        have hrest : ∑ w ∈ (Finset.univ.erase u).erase v, z' w =
            ∑ w ∈ (Finset.univ.erase u).erase v, z w := by
          refine Finset.sum_congr rfl fun w hw => ?_
          have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
          have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          simp [z', hwu, hwv]
        rw [hrest]
        simp [z', huv.symm]
      have hz'_card : (Finset.univ.filter (fun w : Fin n => 0 < z' w)).card ≤ m := by
        have hsub : Finset.univ.filter (fun w : Fin n => 0 < z' w) ⊆ supp.erase v := by
          intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro hwv; subst hwv; simp [z', huv.symm] at hw
          · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hwu : w = u
            · subst hwu; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hu; exact hu
            · by_cases hwv : w = v
              · subst hwv; simp [z', huv.symm] at hw
              · simpa [z', hwu, hwv] using hw
        have hcard_er : (supp.erase v).card = supp.card - 1 := Finset.card_erase_of_mem hv
        have hle := Finset.card_le_card hsub
        have hpos : 0 < supp.card := Finset.card_pos.mpr ⟨v, hv⟩
        have hsupp_le : supp.card ≤ m + 1 := hcard
        omega
      -- Quadratic form increases by 2 * z v * (du - dv) ≥ 0
      have hquad_inc : ∑ i : Fin n, ∑ j : Fin n, A i j * z i * z j ≤
          ∑ i : Fin n, ∑ j : Fin n, A i j * z' i * z' j := by
        -- Write z' = z + δ where δ u = z v, δ v = - z v, δ w = 0 otherwise
        let δ : Fin n → ℝ := fun w => if w = u then z v else if w = v then -z v else 0
        have hz'_eq : ∀ w, z' w = z w + δ w := fun w => by
          dsimp only [z', δ]
          by_cases hwu : w = u
          · subst hwu; simp
          · by_cases hwv : w = v
            · subst hwv; simp [huv.symm]
            · simp [hwu, hwv]
        have hdiff : ∑ i : Fin n, ∑ j : Fin n, A i j * z' i * z' j -
            ∑ i : Fin n, ∑ j : Fin n, A i j * z i * z j =
            2 * ∑ i : Fin n, ∑ j : Fin n, A i j * δ i * z j +
            ∑ i : Fin n, ∑ j : Fin n, A i j * δ i * δ j := by
          have hexp : ∑ i : Fin n, ∑ j : Fin n, A i j * z' i * z' j =
              (∑ i : Fin n, ∑ j : Fin n, A i j * z i * z j) +
              (∑ i : Fin n, ∑ j : Fin n, A i j * δ i * z j) +
              (∑ i : Fin n, ∑ j : Fin n, A i j * z i * δ j) +
              (∑ i : Fin n, ∑ j : Fin n, A i j * δ i * δ j) := by
            simp_rw [hz'_eq]
            have hterm : ∀ i j : Fin n, A i j * (z i + δ i) * (z j + δ j) =
                A i j * z i * z j + A i j * δ i * z j + A i j * z i * δ j + A i j * δ i * δ j :=
              fun _ _ => by ring
            simp_rw [hterm, Finset.sum_add_distrib]
          have hsym : ∑ i : Fin n, ∑ j : Fin n, A i j * z i * δ j =
              ∑ i : Fin n, ∑ j : Fin n, A i j * δ i * z j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hA_symm j i]; ring
          linarith
        have hlin : ∑ i : Fin n, ∑ j : Fin n, A i j * δ i * z j =
            z v * (∑ j : Fin n, A u j * z j - ∑ j : Fin n, A v j * z j) := by
          have hrow : ∀ i : Fin n, ∑ j : Fin n, A i j * δ i * z j =
              δ i * ∑ j : Fin n, A i j * z j := fun i => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          simp_rw [hrow]
          have hsum_δ : ∀ f : Fin n → ℝ, ∑ i : Fin n, δ i * f i = z v * (f u - f v) := by
            intro f
            rw [← Finset.add_sum_erase Finset.univ (fun i => δ i * f i) (Finset.mem_univ u)]
            have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
            rw [← Finset.add_sum_erase (Finset.univ.erase u) (fun i => δ i * f i) hv_mem]
            have hrest : ∑ i ∈ (Finset.univ.erase u).erase v, δ i * f i = 0 :=
              Finset.sum_eq_zero fun i hi => by
                have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
                have hiu : i ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                simp [δ, hiu, hiv]
            rw [hrest]
            simp only [δ, ↓reduceIte, huv.symm, add_zero]
            ring
          exact hsum_δ (fun i => ∑ j : Fin n, A i j * z j)
        have hquad_δ : ∑ i : Fin n, ∑ j : Fin n, A i j * δ i * δ j = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          by_cases hiu : i = u
          · subst i
            by_cases hju : j = u
            · subst j; simp [hA_diag]
            · by_cases hjv : j = v
              · subst j; simp [hAuv]
              · simp [δ, hju, hjv]
          · by_cases hiv : i = v
            · subst i
              by_cases hju : j = u
              · subst j; simp [hAvu]
              · by_cases hjv : j = v
                · subst j; simp [hA_diag]
                · simp [δ, hju, hjv]
            · simp [δ, hiu, hiv]
        have hzv0 : 0 ≤ z v := hz0 v
        nlinarith
      calc ∑ i : Fin n, ∑ j : Fin n, A i j * z i * z j
          ≤ ∑ i : Fin n, ∑ j : Fin n, A i j * z' i * z' j := hquad_inc
        _ ≤ (1 - 1 / ((r : ℝ) - 1)) * (∑ i : Fin n, z' i) ^ 2 := ih z' hz'0 hz'_supp hz'_card
        _ = (1 - 1 / ((r : ℝ) - 1)) * (∑ i : Fin n, z i) ^ 2 := by rw [hz'_sum]

/-- Section 4.1 Excess Removal: given `WG` with deficit `≤ d` and `2 ≤ r`, there exists a
peeled remainder `WG'` (same masses `μ`, weights `0 ≤ W' ≤ W`, still deficit `≤ d`) such that
any weighted $K_r$-decomposition of `WG'` extends to `WG` and the total excess satisfies
`∑ i, μ i * (d - ∑ j, μ j * (1 - W' i j)) ≤ (r - 1) * d^2 / 4`. -/
theorem exists_peeled_remainder {n r : ℕ} (hr : 2 ≤ r) {d : ℝ} (_hd : 0 ≤ d)
    (WG : WeightedGraph (Fin n)) (hdef : HasDeficitAtMost WG d) :
    ∃ WG' : WeightedGraph (Fin n),
      WG'.μ = WG.μ ∧
      HasDeficitAtMost WG' d ∧
      (HasWeightedDecomp WG' r → HasWeightedDecomp WG r) ∧
      ∑ i : Fin n, WG'.μ i * (d - ∑ j : Fin n, WG'.μ j * (1 - WG'.W i j)) ≤
        ((r : ℝ) - 1) * d ^ 2 / 4 := by
  classical
  -- Induct on the finite measure |supp(W)| + |{i | a_i < d}|
  suffices hrec : ∀ (M : ℕ) (W : Fin n → Fin n → ℝ)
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
        ∑ i : Fin n, WG'.μ i * (d - ∑ j : Fin n, WG'.μ j * (1 - WG'.W i j)) ≤
          ((r : ℝ) - 1) * d ^ 2 / 4 by
    have hres := hrec (n * n + n) WG.W WG.hW_symm WG.hW_diag WG.hW_nonneg WG.hW_le_one hdef (by
      have h1 : (Finset.univ.filter (fun p : Fin n × Fin n => 0 < WG.W p.1 p.2)).card ≤ n * n := by
        calc (Finset.univ.filter (fun p : Fin n × Fin n => 0 < WG.W p.1 p.2)).card
            ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_univ _
          _ = n * n := by simp [Fintype.card_prod]
      have h2 : (Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG.μ j * (1 - WG.W i j) < d)).card ≤ n := by
        calc (Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG.μ j * (1 - WG.W i j) < d)).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := by simp
      omega)
    rcases hres with ⟨WG', hμ, hdef', hlift, hexc⟩
    exact ⟨WG', hμ, hdef', hlift, hexc⟩
  intro M
  induction M with
  | zero =>
    intro W hW_symm hW_diag hW_nn hW_le1 hW_def hmeas
    have hS0 : (Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG.μ j * (1 - W i j) < d)).card = 0 := by
      omega
    have hall_eq : ∀ i, ∑ j : Fin n, WG.μ j * (1 - W i j) = d := fun i => by
      have hnot : ¬ (∑ j : Fin n, WG.μ j * (1 - W i j) < d) := by
        intro hlt
        have : i ∈ Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG.μ j * (1 - W i j) < d) := by
          simp [hlt]
        rw [Finset.card_eq_zero.mp hS0] at this
        exact Finset.notMem_empty i this
      linarith [hW_def i]
    refine ⟨⟨WG.μ, W, WG.hμ_pos, WG.hμ_sum, hW_symm, hW_diag, hW_nn, hW_le1⟩, rfl, hW_def, id, ?_⟩
    simp only [hall_eq, sub_self, mul_zero, Finset.sum_const_zero]
    have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    positivity
  | succ M ih =>
    intro W hW_symm hW_diag hW_nn hW_le1 hW_def hmeas
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG.μ j * (1 - W i j) < d)
    by_cases hex : ∃ Q : Finset (Fin n), Q ⊆ S ∧ IsSupportClique W r Q
    · -- Peel a maximal step δ > 0 from clique Q
      rcases hex with ⟨Q, hQS, hQcl⟩
      have hQcard : Q.card = r := hQcl.1
      have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
      let edgesQ : Finset (Fin n × Fin n) := (Q ×ˢ Q).filter (fun p => p.1 ≠ p.2)
      have hedgesQ_ne : edgesQ.Nonempty := by
        have h2 : 1 < Q.card := by omega
        rcases Finset.one_lt_card.mp h2 with ⟨a, ha, b, hb, hab⟩
        exact ⟨(a, b), by simp [edgesQ, ha, hb, hab]⟩
      let δ₁ : ℝ := edgesQ.inf' hedgesQ_ne (fun p => WG.μ p.1 * WG.μ p.2 * W p.1 p.2)
      let δ₂ : ℝ := Q.inf' hQne (fun u => WG.μ u * (d - ∑ j : Fin n, WG.μ j * (1 - W u j)) / ((r : ℝ) - 1))
      let δ : ℝ := min δ₁ δ₂
      have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      have hδ₁_pos : 0 < δ₁ := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        simp only [edgesQ, Finset.mem_filter, Finset.mem_product] at hp
        have hposW := hQcl.2 p.1 hp.1.1 p.2 hp.1.2 hp.2
        have hμ1 := WG.hμ_pos p.1
        have hμ2 := WG.hμ_pos p.2
        positivity
      have hδ₂_pos : 0 < δ₂ := by
        rw [Finset.lt_inf'_iff]
        intro u hu
        have huS : u ∈ S := hQS hu
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at huS
        have hμu := WG.hμ_pos u
        exact div_pos (mul_pos hμu (by linarith)) hr1_pos
      have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
      let W₁ : Fin n → Fin n → ℝ := fun i j =>
        if i ∈ Q ∧ j ∈ Q ∧ i ≠ j then W i j - δ / (WG.μ i * WG.μ j) else W i j
      have hW₁_symm : ∀ i j, W₁ i j = W₁ j i := fun i j => by
        dsimp only [W₁]
        by_cases h : i ∈ Q ∧ j ∈ Q ∧ i ≠ j
        · have h' : j ∈ Q ∧ i ∈ Q ∧ j ≠ i := ⟨h.2.1, h.1, h.2.2.symm⟩
          rw [ite_eq_left_iff.mpr (fun hn => absurd h hn),
              ite_eq_left_iff.mpr (fun hn => absurd h' hn), hW_symm i j, mul_comm (WG.μ i)]
        · have h' : ¬ (j ∈ Q ∧ i ∈ Q ∧ j ≠ i) := fun hc => h ⟨hc.2.1, hc.1, hc.2.2.symm⟩
          rw [ite_eq_right_iff.mpr (fun hc => absurd hc h),
              ite_eq_right_iff.mpr (fun hc => absurd hc h'), hW_symm i j]
      have hW₁_diag : ∀ i, W₁ i i = 0 := fun i => by simp [W₁, hW_diag i]
      have hW₁_nn : ∀ i j, 0 ≤ W₁ i j := fun i j => by
        dsimp only [W₁]; split_ifs with h
        · have hmem : (i, j) ∈ edgesQ := by simp [edgesQ, h.1, h.2.1, h.2.2]
          have hle : δ ≤ WG.μ i * WG.μ j * W i j :=
            le_trans (min_le_left _ _) (Finset.inf'_le _ hmem)
          have hμpos : 0 < WG.μ i * WG.μ j := mul_pos (WG.hμ_pos i) (WG.hμ_pos j)
          have hdiv : δ / (WG.μ i * WG.μ j) ≤ W i j := (div_le_iff₀ hμpos).mpr (by linarith)
          linarith
        · exact hW_nn i j
      have hW₁_le_W : ∀ i j, W₁ i j ≤ W i j := fun i j => by
        dsimp only [W₁]; split_ifs
        · have : 0 < δ / (WG.μ i * WG.μ j) := div_pos hδ_pos (mul_pos (WG.hμ_pos i) (WG.hμ_pos j))
          linarith
        · exact le_refl _
      have hW₁_le1 : ∀ i j, W₁ i j ≤ 1 := fun i j => le_trans (hW₁_le_W i j) (hW_le1 i j)
      -- Deficit of W₁ at i: increases by ((r - 1) * δ / μ i) for i ∈ Q, unchanged for i ∉ Q
      have hdef_shift : ∀ i : Fin n,
          ∑ j : Fin n, WG.μ j * (1 - W₁ i j) =
          (∑ j : Fin n, WG.μ j * (1 - W i j)) + (if i ∈ Q then ((r : ℝ) - 1) * δ / WG.μ i else 0) := by
        intro i
        have hsub : ∑ j : Fin n, WG.μ j * (1 - W₁ i j) - ∑ j : Fin n, WG.μ j * (1 - W i j) =
            ∑ j : Fin n, WG.μ j * (W i j - W₁ i j) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        suffices hsum : ∑ j : Fin n, WG.μ j * (W i j - W₁ i j) =
            if i ∈ Q then ((r : ℝ) - 1) * δ / WG.μ i else 0 by linarith
        by_cases hiQ : i ∈ Q
        · rw [ite_eq_left_iff.mpr (fun h => absurd hiQ h)]
          have hterm : ∀ j : Fin n, WG.μ j * (W i j - W₁ i j) =
              if j ∈ Q.erase i then δ / WG.μ i else 0 := by
            intro j
            dsimp only [W₁]
            by_cases hj : j ∈ Q.erase i
            · have hjQ : j ∈ Q := (Finset.mem_erase.mp hj).2
              have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
              have hcond : i ∈ Q ∧ j ∈ Q ∧ i ≠ j := ⟨hiQ, hjQ, hij⟩
              rw [ite_eq_left_iff.mpr (fun h => absurd hcond h),
                  ite_eq_left_iff.mpr (fun h => absurd hj h)]
              have hμi := ne_of_gt (WG.hμ_pos i)
              have hμj := ne_of_gt (WG.hμ_pos j)
              field_simp [hμi, hμj]; ring
            · have hnot : ¬ (i ∈ Q ∧ j ∈ Q ∧ i ≠ j) := fun ⟨_, hjQ, hij⟩ =>
                hj (Finset.mem_erase.mpr ⟨hij.symm, hjQ⟩)
              rw [ite_eq_right_iff.mpr (fun h => absurd h hnot),
                  ite_eq_right_iff.mpr (fun h => absurd h hj), sub_self, mul_zero]
          simp_rw [hterm]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hiQ, hQcl.1]
          have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ r)]; norm_num
          rw [hcast]; ring
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hiQ)]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hnot : ¬ (i ∈ Q ∧ j ∈ Q ∧ i ≠ j) := fun h => hiQ h.1
          simp [W₁, hnot]
      have hW₁_def : ∀ i, ∑ j : Fin n, WG.μ j * (1 - W₁ i j) ≤ d := by
        intro i
        rw [hdef_shift i]
        by_cases hiQ : i ∈ Q
        · rw [ite_eq_left_iff.mpr (fun h => absurd hiQ h)]
          have hle : δ ≤ WG.μ i * (d - ∑ j : Fin n, WG.μ j * (1 - W i j)) / ((r : ℝ) - 1) :=
            le_trans (min_le_right _ _) (Finset.inf'_le _ hiQ)
          have h1 : ((r : ℝ) - 1) * δ ≤ WG.μ i * (d - ∑ j : Fin n, WG.μ j * (1 - W i j)) := by
            have := (le_div_iff₀ hr1_pos).mp hle; linarith
          have h2 : ((r : ℝ) - 1) * δ / WG.μ i ≤ d - ∑ j : Fin n, WG.μ j * (1 - W i j) :=
            (div_le_iff₀ (WG.hμ_pos i)).mpr (by linarith)
          linarith
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hiQ), add_zero]; exact hW_def i
      -- Measure strictly decreases: support and strict-excess sets are subsets and one is proper!
      have hmeas_lt :
          (Finset.univ.filter (fun p : Fin n × Fin n => 0 < W₁ p.1 p.2)).card +
          (Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG.μ j * (1 - W₁ i j) < d)).card ≤ M := by
        let E₀ := Finset.univ.filter (fun p : Fin n × Fin n => 0 < W p.1 p.2)
        let E₁ := Finset.univ.filter (fun p : Fin n × Fin n => 0 < W₁ p.1 p.2)
        let S₁ := Finset.univ.filter (fun i : Fin n => ∑ j : Fin n, WG.μ j * (1 - W₁ i j) < d)
        have hEsub : E₁ ⊆ E₀ := fun p hp => by
          simp only [E₁, E₀, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact lt_of_lt_of_le hp (hW₁_le_W p.1 p.2)
        have hSsub : S₁ ⊆ S := fun i hi => by
          simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rw [hdef_shift i] at hi
          have hnn : 0 ≤ (if i ∈ Q then ((r : ℝ) - 1) * δ / WG.μ i else 0) := by
            split_ifs
            · exact div_nonneg (mul_nonneg (le_of_lt hr1_pos) (le_of_lt hδ_pos)) (le_of_lt (WG.hμ_pos i))
            · exact le_refl 0
          linarith
        have hEle := Finset.card_le_card hEsub
        have hSle := Finset.card_le_card hSsub
        rcases le_total δ₁ δ₂ with h12 | h21
        · have hδ_eq : δ = δ₁ := min_eq_left h12
          rcases Finset.exists_mem_eq_inf' hedgesQ_ne (fun p => WG.μ p.1 * WG.μ p.2 * W p.1 p.2) with
            ⟨p₀, hp₀, hδ₁_eq⟩
          simp only [edgesQ, Finset.mem_filter, Finset.mem_product] at hp₀
          have hp₀E₀ : p₀ ∈ E₀ := by
            simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hQcl.2 p₀.1 hp₀.1.1 p₀.2 hp₀.1.2 hp₀.2
          have hp₀_notE₁ : p₀ ∉ E₁ := by
            simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
            have hcond : p₀.1 ∈ Q ∧ p₀.2 ∈ Q ∧ p₀.1 ≠ p₀.2 := ⟨hp₀.1.1, hp₀.1.2, hp₀.2⟩
            dsimp only [W₁]
            rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), hδ_eq]
            dsimp only [δ₁]; rw [hδ₁_eq]
            have hμne : WG.μ p₀.1 * WG.μ p₀.2 ≠ 0 := ne_of_gt (mul_pos (WG.hμ_pos p₀.1) (WG.hμ_pos p₀.2))
            have : WG.μ p₀.1 * WG.μ p₀.2 * W p₀.1 p₀.2 / (WG.μ p₀.1 * WG.μ p₀.2) = W p₀.1 p₀.2 :=
              mul_div_cancel_left₀ (W p₀.1 p₀.2) hμne
            linarith
          have hElt : E₁.card < E₀.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hEsub, fun h => hp₀_notE₁ (h ▸ hp₀E₀)⟩)
          have hmeas' : E₀.card + S.card ≤ M + 1 := hmeas
          change E₁.card + S₁.card ≤ M
          omega
        · have hδ_eq : δ = δ₂ := min_eq_right h21
          rcases Finset.exists_mem_eq_inf' hQne
              (fun u => WG.μ u * (d - ∑ j : Fin n, WG.μ j * (1 - W u j)) / ((r : ℝ) - 1)) with
            ⟨u₀, hu₀, hδ₂_eq⟩
          have hu₀S : u₀ ∈ S := hQS hu₀
          have hu₀_notS₁ : u₀ ∉ S₁ := by
            simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
            rw [hdef_shift u₀, ite_eq_left_iff.mpr (fun h => absurd hu₀ h), hδ_eq]
            dsimp only [δ₂]; rw [hδ₂_eq]
            have hμne : WG.μ u₀ ≠ 0 := ne_of_gt (WG.hμ_pos u₀)
            have hrne : (r : ℝ) - 1 ≠ 0 := ne_of_gt hr1_pos
            have hcalc : ((r : ℝ) - 1) *
                (WG.μ u₀ * (d - ∑ j : Fin n, WG.μ j * (1 - W u₀ j)) / ((r : ℝ) - 1)) / WG.μ u₀ =
                d - ∑ j : Fin n, WG.μ j * (1 - W u₀ j) := by
              field_simp [hμne, hrne]
            linarith
          have hSlt : S₁.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hSsub, fun h => hu₀_notS₁ (h ▸ hu₀S)⟩)
          have hmeas' : E₀.card + S.card ≤ M + 1 := hmeas
          change E₁.card + S₁.card ≤ M
          omega
      rcases ih W₁ hW₁_symm hW₁_diag hW₁_nn hW₁_le1 hW₁_def hmeas_lt with
        ⟨WG', hμ', hdef', hlift', hexc'⟩
      refine ⟨WG', hμ', hdef', fun hdec' => ?_, hexc'⟩
      rcases hlift' hdec' with ⟨w₁, hw₁0, hsupp₁, hcov₁⟩
      -- Add weight δ on clique Q to reconstruct decomposition of W
      refine ⟨fun Q' => w₁ Q' + if Q' = Q then δ else 0, ?_, ?_, ?_⟩
      · intro Q'
        apply add_nonneg (hw₁0 Q')
        split_ifs
        · exact le_of_lt hδ_pos
        · exact le_refl 0
      · intro Q' hne
        by_cases hQQ : Q' = Q
        · subst hQQ; exact hQcl
        · have hw1ne : w₁ Q' ≠ 0 := by
            intro h0; exact hne (by simp [h0, hQQ])
          have hcl1 := hsupp₁ Q' hw1ne
          exact ⟨hcl1.1, fun u hu v hv huv => lt_of_lt_of_le (hcl1.2 u hu v hv huv) (hW₁_le_W u v)⟩
      · intro u v huv
        rw [Finset.sum_add_distrib, hcov₁ u v huv]
        dsimp only [W₁]
        by_cases hcond : u ∈ Q ∧ v ∈ Q
        · have hQmem : Q ∈ Finset.univ.filter (fun Q' : Finset (Fin n) => u ∈ Q' ∧ v ∈ Q') := by
            simp [hcond]
          have hsumδ : ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset (Fin n) => u ∈ Q' ∧ v ∈ Q'),
              (if Q' = Q then δ else 0) = δ := by
            rw [Finset.sum_ite_eq']
            exact ite_eq_left_iff.mpr (fun h => absurd hQmem h)
          rw [hsumδ]
          have hc : u ∈ Q ∧ v ∈ Q ∧ u ≠ v := ⟨hcond.1, hcond.2, huv⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
          have hμne : WG.μ u * WG.μ v ≠ 0 := ne_of_gt (mul_pos (WG.hμ_pos u) (WG.hμ_pos v))
          have hmul : WG.μ u * WG.μ v * (W u v - δ / (WG.μ u * WG.μ v)) + δ = WG.μ u * WG.μ v * W u v := by
            rw [mul_sub, mul_div_cancel₀ _ hμne]; ring
          exact hmul
        · have hQnm : Q ∉ Finset.univ.filter (fun Q' : Finset (Fin n) => u ∈ Q' ∧ v ∈ Q') := by
            simp [hcond]
          have hsumδ : ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset (Fin n) => u ∈ Q' ∧ v ∈ Q'),
              (if Q' = Q then δ else 0) = 0 := by
            rw [Finset.sum_ite_eq']
            exact ite_eq_right_iff.mpr (fun h => absurd h hQnm)
          have hnc : ¬ (u ∈ Q ∧ v ∈ Q ∧ u ≠ v) := fun h => hcond ⟨h.1, h.2.1⟩
          rw [hsumδ, ite_eq_right_iff.mpr (fun h => absurd h hnc), add_zero]
    · -- No support r-clique remains in S: apply Motzkin-Straus!
      push Not at hex
      let WG₀ : WeightedGraph (Fin n) := ⟨WG.μ, W, WG.hμ_pos, WG.hμ_sum, hW_symm, hW_diag, hW_nn, hW_le1⟩
      refine ⟨WG₀, rfl, hW_def, id, ?_⟩
      let y : Fin n → ℝ := fun i => if i ∈ S then WG.μ i else 0
      let t : ℝ := ∑ i : Fin n, y i
      have hy0 : ∀ i, 0 ≤ y i := fun i => by dsimp only [y]; split_ifs <;> linarith [WG.hμ_pos i]
      have hy_supp : ∀ i, i ∉ S → y i = 0 := fun i hi => by simp [y, hi]
      have hMS := motzkin_straus_support hr W hW_symm hW_diag hW_le1 S hex y hy0 hy_supp
      -- Bound excess sum by d * t - t^2 / (r - 1) ≤ (r - 1) * d^2 / 4
      have hexc_eq : ∑ i : Fin n, WG.μ i * (d - ∑ j : Fin n, WG.μ j * (1 - W i j)) ≤
          d * t - (t ^ 2 - ∑ i : Fin n, ∑ j : Fin n, W i j * y i * y j) := by
        have h1 : ∑ i : Fin n, WG.μ i * (d - ∑ j : Fin n, WG.μ j * (1 - W i j)) =
            ∑ i : Fin n, y i * (d - ∑ j : Fin n, WG.μ j * (1 - W i j)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [y]
          by_cases hiS : i ∈ S
          · simp [hiS]
          · simp only [hiS, ↓reduceIte, zero_mul]
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiS
            have heq : ∑ j : Fin n, WG.μ j * (1 - W i j) = d := le_antisymm (hW_def i) hiS
            rw [heq, sub_self, mul_zero]
        rw [h1]
        have h2 : ∑ i : Fin n, y i * (d - ∑ j : Fin n, WG.μ j * (1 - W i j)) ≤
            ∑ i : Fin n, y i * (d - ∑ j : Fin n, y j * (1 - W i j)) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hy0 i)
          have hsub : ∑ j : Fin n, y j * (1 - W i j) ≤ ∑ j : Fin n, WG.μ j * (1 - W i j) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h1W : 0 ≤ 1 - W i j := by linarith [hW_le1 i j]
            have hy_le : y j ≤ WG.μ j := by
              dsimp only [y]; split_ifs
              · exact le_refl _
              · exact le_of_lt (WG.hμ_pos j)
            exact mul_le_mul_of_nonneg_right hy_le h1W
          linarith
        have h3 : ∑ i : Fin n, y i * (d - ∑ j : Fin n, y j * (1 - W i j)) =
            d * t - (t ^ 2 - ∑ i : Fin n, ∑ j : Fin n, W i j * y i * y j) := by
          have hexp : ∀ i : Fin n, y i * (d - ∑ j : Fin n, y j * (1 - W i j)) =
              d * y i - y i * t + ∑ j : Fin n, W i j * y i * y j := by
            intro i
            have hinner : ∑ j : Fin n, y j * (1 - W i j) = t - ∑ j : Fin n, W i j * y j := by
              dsimp only [t]
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [hinner]
            have hmul : y i * ∑ j : Fin n, W i j * y j = ∑ j : Fin n, W i j * y i * y j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            linarith
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul]
          dsimp only [t]; ring
        linarith
      have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      have hquad : d * t - t ^ 2 / ((r : ℝ) - 1) ≤ ((r : ℝ) - 1) * d ^ 2 / 4 := by
        have hsq : 0 ≤ (t - ((r : ℝ) - 1) * d / 2) ^ 2 / ((r : ℝ) - 1) :=
          div_nonneg (sq_nonneg _) (le_of_lt hr1_pos)
        have hid : ((r : ℝ) - 1) * d ^ 2 / 4 - (d * t - t ^ 2 / ((r : ℝ) - 1)) =
            (t - ((r : ℝ) - 1) * d / 2) ^ 2 / ((r : ℝ) - 1) := by
          field_simp [ne_of_gt hr1_pos]; ring
        linarith
      have hcomb : t ^ 2 - ∑ i : Fin n, ∑ j : Fin n, W i j * y i * y j ≥
          t ^ 2 / ((r : ℝ) - 1) := by
        have : t ^ 2 - (1 - 1 / ((r : ℝ) - 1)) * t ^ 2 = t ^ 2 / ((r : ℝ) - 1) := by
          field_simp [ne_of_gt hr1_pos]; ring
        linarith [hMS]
      linarith

end ExcessRemoval

/-! ### 2. Section 4.2–4.3: Repaired Certificate `StepCert`, Map `(3)`, and Invariance via `(4')` -/

section JointMap

/-- Minimal rational/real step certificate for $P_{r-1}(b) \implies P_r(d)$ incorporating
the repaired convexity condition `(4')` and dropping the unused conditions `s ≥ d` and
`2s ≥ d + 2h/r` (keeping only `s > 0`, `z > 0`, `h > 0`). -/
structure StepCert (r : ℕ) (b d z h : ℝ) : Prop where
  hr : 4 ≤ r
  hd : 0 < d
  hz0 : 0 < z
  hz1 : z < 1
  hh0 : 0 < h
  hh1 : h < 1
  hs_pos : 0 < (1 - z - 2 * d) - 2 * h / (r : ℝ)
  hJ : ((r : ℝ) - 1) * d ^ 2 / 4 + d * z + h / (r : ℝ) ≤
      z * ((1 - z - 2 * d) - 2 * h / (r : ℝ))
  hrow_d :
      ((r : ℝ) * d ^ 2 / ((1 - z - 2 * d) + d ^ 2) +
       ((r : ℝ) * ((h / (r : ℝ)) ^ 2 + (d + h / (r : ℝ)) *
          (((r : ℝ) - 1) * d ^ 2 / 4 + d * z + h / (r : ℝ))) /
          (2 * ((1 - z - 2 * d) - 2 * h / (r : ℝ))) + 2 * d * h) /
       (1 - z - 2 * d)) / ((r : ℝ) - 2) ≤ h
  hrow_0 :
      ((r : ℝ) * ((d + h / (r : ℝ)) ^ 2 + (d + h / (r : ℝ)) *
          (((r : ℝ) - 1) * d ^ 2 / 4 + d * z + h / (r : ℝ))) /
          (2 * ((1 - z - 2 * d) - 2 * h / (r : ℝ))) + 2 * d * h) /
      (((r : ℝ) - 2) * (1 - z - d)) ≤ h
  hcap :
      ((r : ℝ) * (d + (d + h / (r : ℝ)) ^ 2 / (2 * ((1 - z - 2 * d) - 2 * h / (r : ℝ)))) + 2 * h) /
      (((r : ℝ) - 2) * (1 - z - 2 * d)) ≤ 1
  hlink : (d + h) / (1 - z - d) ≤ b

/-- Admissible compact convex polytope of vertex factors `m` and symmetric pair corrections `f`. -/
def InPolytope {n : ℕ} (WG : WeightedGraph (Fin n)) (z h : ℝ)
    (m : Fin n → ℝ) (f : Fin n → Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ m i ∧ m i ≤ 1) ∧
  (∀ i j, 0 ≤ f i j ∧ f i j ≤ 1 ∧ f i j = f j i) ∧
  (∑ i : Fin n, WG.μ i * (1 - m i) ≤ z) ∧
  (∀ i : Fin n, ∑ j : Fin n, WG.μ j * WG.W i j * f i j ≤ h)

/-- Algebraic Cauchy–Schwarz proof of Jensen's inequality for the concave function
`x ↦ x / (Da + x)` under sub-probability weights `∑ w_j ≤ 1`. -/
lemma subprob_concavity_frac {ι : Type*} (s : Finset ι) {Da : ℝ} (hDa : 0 < Da)
    (w x : ι → ℝ) (hw0 : ∀ j ∈ s, 0 ≤ w j) (hw1 : ∑ j ∈ s, w j ≤ 1)
    (hx0 : ∀ j ∈ s, 0 ≤ x j) :
    ∑ j ∈ s, w j * (x j / (Da + x j)) ≤ (∑ j ∈ s, w j * x j) / (Da + ∑ j ∈ s, w j * x j) := by
  let X := ∑ j ∈ s, w j * x j
  let W := ∑ j ∈ s, w j
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun j hj => mul_nonneg (hw0 j hj) (hx0 j hj)
  have hDen : 0 < Da + X := by linarith
  -- By Cauchy-Schwarz: (∑ w_j * Da / (Da + x_j)) * (∑ w_j * (Da + x_j)) ≥ W^2 * Da
  have hCS : (∑ j ∈ s, w j * Real.sqrt (Da / (Da + x j)) * Real.sqrt (Da + x j)) ^ 2 ≤
      (∑ j ∈ s, (Real.sqrt (w j) * Real.sqrt (Da / (Da + x j))) ^ 2) *
      (∑ j ∈ s, (Real.sqrt (w j) * Real.sqrt (Da + x j)) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun j => Real.sqrt (w j) * Real.sqrt (Da / (Da + x j)))
      (fun j => Real.sqrt (w j) * Real.sqrt (Da + x j))
    convert h using 2
    refine Finset.sum_congr rfl fun j hj => ?_
    have h1 : Real.sqrt (w j) * Real.sqrt (w j) = w j := Real.mul_self_sqrt (hw0 j hj)
    calc w j * Real.sqrt (Da / (Da + x j)) * Real.sqrt (Da + x j)
        = (Real.sqrt (w j) * Real.sqrt (w j)) * Real.sqrt (Da / (Da + x j)) * Real.sqrt (Da + x j) := by rw [h1]
      _ = (Real.sqrt (w j) * Real.sqrt (Da / (Da + x j))) * (Real.sqrt (w j) * Real.sqrt (Da + x j)) := by ring
  have hLHS : ∑ j ∈ s, w j * Real.sqrt (Da / (Da + x j)) * Real.sqrt (Da + x j) =
      W * Real.sqrt Da := by
    dsimp only [W]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hDax : 0 < Da + x j := by linarith [hx0 j hj]
    have hmul : Real.sqrt (Da / (Da + x j)) * Real.sqrt (Da + x j) = Real.sqrt Da := by
      rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ (ne_of_gt hDax)]
    rw [mul_assoc, hmul]
  have hRHS1 : ∑ j ∈ s, (Real.sqrt (w j) * Real.sqrt (Da / (Da + x j))) ^ 2 =
      ∑ j ∈ s, w j * (Da / (Da + x j)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hDax : 0 < Da + x j := by linarith [hx0 j hj]
    rw [mul_pow, Real.sq_sqrt (hw0 j hj), Real.sq_sqrt (by positivity)]
  have hRHS2 : ∑ j ∈ s, (Real.sqrt (w j) * Real.sqrt (Da + x j)) ^ 2 = W * Da + X := by
    have hterm : ∀ j ∈ s, (Real.sqrt (w j) * Real.sqrt (Da + x j)) ^ 2 =
        w j * Da + w j * x j := fun j hj => by
      have hDax : 0 < Da + x j := by linarith [hx0 j hj]
      rw [mul_pow, Real.sq_sqrt (hw0 j hj), Real.sq_sqrt (le_of_lt hDax)]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hLHS, hRHS1, hRHS2, mul_pow, Real.sq_sqrt (le_of_lt hDa)] at hCS
  -- Now 1 - ∑ w_j x_j/(Da+x_j) = (1 - W) + ∑ w_j Da/(Da+x_j) ≥ Da / (Da + X)
  have hsum_id : ∑ j ∈ s, w j * (x j / (Da + x j)) + ∑ j ∈ s, w j * (Da / (Da + x j)) = W := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hDax : Da + x j ≠ 0 := ne_of_gt (by linarith [hx0 j hj])
    field_simp [hDax]; ring
  have hW0 : 0 ≤ W := Finset.sum_nonneg hw0
  -- Check ((1 - W) + S) * (Da + X) ≥ Da where S = ∑ w_j Da / (Da + x_j)
  set S := ∑ j ∈ s, w j * (Da / (Da + x j))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j hj =>
    mul_nonneg (hw0 j hj) (div_nonneg (le_of_lt hDa) (by linarith [hx0 j hj]))
  have hkey : Da ≤ ((1 - W) + S) * (Da + X) := by
    have hWDaX : 0 ≤ W * Da + X := by nlinarith
    by_cases hWD : W * Da + X = 0
    · have hW0' : W = 0 := by nlinarith
      have hX0' : X = 0 := by nlinarith
      nlinarith
    · have hWDpos : 0 < W * Da + X := lt_of_le_of_ne hWDaX (Ne.symm hWD)
      have hSle : W ^ 2 * Da / (W * Da + X) ≤ S := (div_le_iff₀ hWDpos).mpr (by linarith)
      have hcomb : Da ≤ ((1 - W) + W ^ 2 * Da / (W * Da + X)) * (Da + X) := by
        have hdiff : ((1 - W) + W ^ 2 * Da / (W * Da + X)) * (Da + X) - Da =
            (1 - W) * X ^ 2 / (W * Da + X) := by
          have hne : W * Da + X ≠ 0 := ne_of_gt hWDpos
          rw [eq_div_iff hne]
          calc (((1 - W) + W ^ 2 * Da / (W * Da + X)) * (Da + X) - Da) * (W * Da + X)
              = ((1 - W) * (W * Da + X) + W ^ 2 * Da / (W * Da + X) * (W * Da + X)) * (Da + X) -
                Da * (W * Da + X) := by ring
            _ = ((1 - W) * (W * Da + X) + W ^ 2 * Da) * (Da + X) - Da * (W * Da + X) := by
                rw [div_mul_cancel₀ _ hne]
            _ = (1 - W) * X ^ 2 := by ring
        have hnum : 0 ≤ (1 - W) * X ^ 2 := mul_nonneg (by linarith) (sq_nonneg X)
        have hdiv : 0 ≤ (1 - W) * X ^ 2 / (W * Da + X) := div_nonneg hnum (le_of_lt hWDpos)
        linarith
      have hmul_le : ((1 - W) + W ^ 2 * Da / (W * Da + X)) * (Da + X) ≤ ((1 - W) + S) * (Da + X) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hDen)
      linarith
  have hfrac : Da / (Da + X) ≤ (1 - W) + S := (div_le_iff₀ hDen).mpr hkey
  have h1 : X / (Da + X) = 1 - Da / (Da + X) := by field_simp [ne_of_gt hDen]; ring
  linarith

/-- Repaired term-by-term convexity bound `(4')`: for any `a ∈ [0, d]`, the row upper
bound using `C_ij ≥ (E - a) + B_ij` is bounded by the convex combination of its endpoints at
`a = 0` and `a = d`. -/
lemma repaired_row_convexity {r : ℕ} {d h A E D s J V a : ℝ}
    (hr : (4 : ℝ) ≤ (r : ℝ)) (hd : 0 < d) (hE_eq : E = D + d) (hD_pos : 0 < D)
    (hs_pos : 0 < s) (hA_eq : A = d + h / (r : ℝ)) (hV_eq : V = (h / (r : ℝ)) ^ 2 + A * J)
    (hJ_nn : 0 ≤ J) (hh_nn : 0 ≤ h) (hd1 : d ≤ 1)
    (ha0 : 0 ≤ a) (had : a ≤ d)
    (hrow_d : ((r : ℝ) * d ^ 2 / (D + d ^ 2) +
        ((r : ℝ) * V / (2 * s) + 2 * d * h) / D) / ((r : ℝ) - 2) ≤ h)
    (hrow_0 : ((r : ℝ) * (A ^ 2 + A * J) / (2 * s) + 2 * d * h) / (((r : ℝ) - 2) * E) ≤ h) :
    ((r : ℝ) * (a * d) / ((E - a) + a * d) +
     ((r : ℝ) * ((A - a) ^ 2 + A * J) / (2 * s) + 2 * d * h) / (E - a)) / ((r : ℝ) - 2) ≤ h := by
  let t : ℝ := a / d
  have ht0 : 0 ≤ t := div_nonneg ha0 (le_of_lt hd)
  have ht1 : t ≤ 1 := (div_le_one hd).mpr had
  have ha_eq : a = t * d := by dsimp only [t]; field_simp [ne_of_gt hd]
  have hE_pos : 0 < E := by linarith
  have hDa_pos : 0 < E - a := by linarith
  have h1md : 0 ≤ 1 - d := by linarith
  -- Term 1 convexity: a*d/(E - a + a*d) ≤ t * (d^2/(D + d^2))
  have hT1 : a * d / ((E - a) + a * d) ≤ t * (d ^ 2 / (D + d ^ 2)) := by
    have hden1 : 0 < (E - a) + a * d := by nlinarith
    have hden2 : 0 < D + d ^ 2 := by nlinarith
    rw [ha_eq]
    have hdiff : t * (d ^ 2 / (D + d ^ 2)) - t * d * d / (E - t * d + t * d * d) =
        t * (1 - t) * d ^ 3 * (1 - d) / ((D + d ^ 2) * (E - t * d + t * d * d)) := by
      have hne1 : D + d ^ 2 ≠ 0 := ne_of_gt hden2
      have hne2 : E - t * d + t * d * d ≠ 0 := by
        have : E - t * d + t * d * d = (E - a) + a * d := by rw [ha_eq]
        rw [this]; exact ne_of_gt hden1
      rw [eq_div_iff (mul_ne_zero hne1 hne2)]
      calc (t * (d ^ 2 / (D + d ^ 2)) - t * d * d / (E - t * d + t * d * d)) *
            ((D + d ^ 2) * (E - t * d + t * d * d))
          = t * (d ^ 2 / (D + d ^ 2) * (D + d ^ 2)) * (E - t * d + t * d * d) -
            (t * d * d / (E - t * d + t * d * d) * (E - t * d + t * d * d)) * (D + d ^ 2) := by ring
        _ = t * d ^ 2 * (E - t * d + t * d * d) - t * d * d * (D + d ^ 2) := by
            rw [div_mul_cancel₀ _ hne1, div_mul_cancel₀ _ hne2]
        _ = t * (1 - t) * d ^ 3 * (1 - d) := by rw [hE_eq]; ring
    have hnum_nn : 0 ≤ t * (1 - t) * d ^ 3 * (1 - d) := by
      have h1mt : 0 ≤ 1 - t := by linarith
      positivity
    have hden_pos : 0 < (D + d ^ 2) * (E - t * d + t * d * d) := by
      have : E - t * d + t * d * d = (E - a) + a * d := by rw [ha_eq]
      rw [this]; exact mul_pos hden2 hden1
    have hge : 0 ≤ t * (d ^ 2 / (D + d ^ 2)) - t * d * d / (E - t * d + t * d * d) := by
      rw [hdiff]; exact div_nonneg hnum_nn (le_of_lt hden_pos)
    linarith
  -- Universal convexity of y ↦ 1 / y on [D, E] at y = E - a = (1 - t) * E + t * D
  have hinv_conv : 1 / (E - a) ≤ (1 - t) * (1 / E) + t * (1 / D) := by
    have hdiff : (1 - t) * (1 / E) + t * (1 / D) - 1 / (E - a) =
        t * (1 - t) * d ^ 2 / (E * D * (E - a)) := by
      field_simp [ne_of_gt hE_pos, ne_of_gt hD_pos, ne_of_gt hDa_pos]
      rw [hE_eq, ha_eq]; ring
    have hge : 0 ≤ (1 - t) * (1 / E) + t * (1 / D) - 1 / (E - a) := by
      rw [hdiff]
      have h1mt : 0 ≤ 1 - t := by linarith
      exact div_nonneg (by positivity) (by positivity)
    linarith
  -- Term 2 convexity: (A - a)^2 / (E - a) ≤ (1 - t) * (A^2 / E) + t * ((A - d)^2 / D)
  have hT2 : (A - a) ^ 2 / (E - a) ≤ (1 - t) * (A ^ 2 / E) + t * ((A - d) ^ 2 / D) := by
    have hid_a : (A - a) ^ 2 / (E - a) = (E - a) - 2 * (E - A) + (E - A) ^ 2 * (1 / (E - a)) := by
      field_simp [ne_of_gt hDa_pos]; ring
    have hid_0 : A ^ 2 / E = E - 2 * (E - A) + (E - A) ^ 2 * (1 / E) := by
      field_simp [ne_of_gt hE_pos]; ring
    have hid_d : (A - d) ^ 2 / D = D - 2 * (E - A) + (E - A) ^ 2 * (1 / D) := by
      field_simp [ne_of_gt hD_pos]; rw [hE_eq]; ring
    rw [hid_a, hid_0, hid_d]
    have haff : (E - a) - 2 * (E - A) = (1 - t) * (E - 2 * (E - A)) + t * (D - 2 * (E - A)) := by
      rw [hE_eq, ha_eq]; ring
    have hsq := mul_le_mul_of_nonneg_left hinv_conv (sq_nonneg (E - A))
    linarith
  -- Combine all 3 convex terms with constants r / (2s), A*J, 2dh
  have hk_pos : (0 : ℝ) < (r : ℝ) - 2 := by linarith
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := by linarith
  have hc_nn : 0 ≤ (r : ℝ) * (A * J) / (2 * s) + 2 * d * h := by
    have hA_nn : 0 ≤ A := by rw [hA_eq]; positivity
    positivity
  have hT3 : ((r : ℝ) * (A * J) / (2 * s) + 2 * d * h) / (E - a) ≤
      (1 - t) * (((r : ℝ) * (A * J) / (2 * s) + 2 * d * h) / E) +
      t * (((r : ℝ) * (A * J) / (2 * s) + 2 * d * h) / D) := by
    have hmul := mul_le_mul_of_nonneg_left hinv_conv hc_nn
    have h1 : ((r : ℝ) * (A * J) / (2 * s) + 2 * d * h) * (1 / (E - a)) =
        ((r : ℝ) * (A * J) / (2 * s) + 2 * d * h) / (E - a) := by ring
    have h2 : ((r : ℝ) * (A * J) / (2 * s) + 2 * d * h) * ((1 - t) * (1 / E) + t * (1 / D)) =
        (1 - t) * (((r : ℝ) * (A * J) / (2 * s) + 2 * d * h) / E) +
        t * (((r : ℝ) * (A * J) / (2 * s) + 2 * d * h) / D) := by ring
    linarith
  have hT2_scaled : (r : ℝ) / (2 * s) * ((A - a) ^ 2 / (E - a)) ≤
      (1 - t) * ((r : ℝ) / (2 * s) * (A ^ 2 / E)) +
      t * ((r : ℝ) / (2 * s) * ((A - d) ^ 2 / D)) := by
    have := mul_le_mul_of_nonneg_left hT2 (by positivity : 0 ≤ (r : ℝ) / (2 * s))
    linarith
  have hT1_scaled : (r : ℝ) * (a * d / ((E - a) + a * d)) ≤
      t * ((r : ℝ) * (d ^ 2 / (D + d ^ 2))) := by
    have := mul_le_mul_of_nonneg_left hT1 hr_nn
    linarith
  -- Rewrite endpoints and combine with (1 - t) * hrow_0 + t * hrow_d ≤ h
  have hAmd : A - d = h / (r : ℝ) := by rw [hA_eq]; ring
  have hLHS_split :
      (r : ℝ) * (a * d) / ((E - a) + a * d) +
        ((r : ℝ) * ((A - a) ^ 2 + A * J) / (2 * s) + 2 * d * h) / (E - a) =
      (r : ℝ) * (a * d / ((E - a) + a * d)) +
        (r : ℝ) / (2 * s) * ((A - a) ^ 2 / (E - a)) +
        ((r : ℝ) * (A * J) / (2 * s) + 2 * d * h) / (E - a) := by
    field_simp [ne_of_gt hs_pos, ne_of_gt hDa_pos]; ring
  have h0_split :
      (r : ℝ) / (2 * s) * (A ^ 2 / E) + ((r : ℝ) * (A * J) / (2 * s) + 2 * d * h) / E =
      ((r : ℝ) * (A ^ 2 + A * J) / (2 * s) + 2 * d * h) / E := by
    field_simp [ne_of_gt hs_pos, ne_of_gt hE_pos]; ring
  have hd_split :
      (r : ℝ) * (d ^ 2 / (D + d ^ 2)) + (r : ℝ) / (2 * s) * ((A - d) ^ 2 / D) +
        ((r : ℝ) * (A * J) / (2 * s) + 2 * d * h) / D =
      (r : ℝ) * d ^ 2 / (D + d ^ 2) + ((r : ℝ) * V / (2 * s) + 2 * d * h) / D := by
    rw [hAmd, hV_eq]
    have hD2 : D + d ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
    field_simp [ne_of_gt hs_pos, ne_of_gt hD_pos, hD2]; ring
  have hrow0' : ((r : ℝ) * (A ^ 2 + A * J) / (2 * s) + 2 * d * h) / E ≤ ((r : ℝ) - 2) * h := by
    have h1 := (div_le_iff₀ (mul_pos hk_pos hE_pos)).mp hrow_0
    exact (div_le_iff₀ hE_pos).mpr (by linarith)
  have hrowd' : (r : ℝ) * d ^ 2 / (D + d ^ 2) + ((r : ℝ) * V / (2 * s) + 2 * d * h) / D ≤
      ((r : ℝ) - 2) * h := by
    have := (div_le_iff₀ hk_pos).mp hrow_d; linarith
  rw [div_le_iff₀ hk_pos, hLHS_split]
  have h1mt : 0 ≤ 1 - t := by linarith
  have hcomb :
      (r : ℝ) * (a * d / ((E - a) + a * d)) + (r : ℝ) / (2 * s) * ((A - a) ^ 2 / (E - a)) +
        ((r : ℝ) * (A * J) / (2 * s) + 2 * d * h) / (E - a) ≤
      (1 - t) * (((r : ℝ) * (A ^ 2 + A * J) / (2 * s) + 2 * d * h) / E) +
      t * ((r : ℝ) * d ^ 2 / (D + d ^ 2) + ((r : ℝ) * V / (2 * s) + 2 * d * h) / D) := by
    rw [← h0_split, ← hd_split]; linarith
  nlinarith

/-- Auxiliaries for the simultaneous map `(3)` on a weighted graph `WG` at admissible `(m, f)`. -/
noncomputable def jointNu {n : ℕ} (WG : WeightedGraph (Fin n)) (m : Fin n → ℝ) (i : Fin n) : ℝ :=
  WG.μ i * m i

noncomputable def jointN {n : ℕ} (WG : WeightedGraph (Fin n)) (m : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, jointNu WG m i

noncomputable def jointA {n : ℕ} (WG : WeightedGraph (Fin n)) (m : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ l : Fin n, jointNu WG m l * (1 - WG.W i l)

noncomputable def jointH {n : ℕ} (WG : WeightedGraph (Fin n)) (m : Fin n → ℝ)
    (f : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ l : Fin n, jointNu WG m l * WG.W i l * f i l

noncomputable def jointB {n : ℕ} (WG : WeightedGraph (Fin n)) (m : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ l : Fin n, jointNu WG m l * (1 - WG.W i l) * (1 - WG.W j l)

noncomputable def jointC {n : ℕ} (WG : WeightedGraph (Fin n)) (m : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ l : Fin n, jointNu WG m l * WG.W i l * WG.W j l

noncomputable def jointR {n : ℕ} (WG : WeightedGraph (Fin n)) (m : Fin n → ℝ)
    (f : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ l : Fin n, jointNu WG m l * WG.W i l * f i l * (1 - WG.W j l)

noncomputable def jointS {n : ℕ} (WG : WeightedGraph (Fin n)) (r : ℕ) (d h : ℝ)
    (m : Fin n → ℝ) : ℝ :=
  jointN WG m - 2 * d - 2 * h / (r : ℝ)

noncomputable def jointP {n : ℕ} (WG : WeightedGraph (Fin n)) (r : ℕ) (d h : ℝ)
    (m : Fin n → ℝ) (f : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  d - jointA WG m i + (h - jointH WG m f i) / (r : ℝ)

noncomputable def jointV {n : ℕ} (WG : WeightedGraph (Fin n)) (r : ℕ) (d h : ℝ)
    (m : Fin n → ℝ) (f : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.sqrt (1 + 2 * jointP WG r d h m f i / jointS WG r d h m) - 1

/-- Next vertex factor `m_i^+` in Equation `(3)`. -/
noncomputable def jointMPlus {n : ℕ} (WG : WeightedGraph (Fin n)) (r : ℕ) (d h : ℝ)
    (m : Fin n → ℝ) (f : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  1 / (1 + jointV WG r d h m f i)

/-- Next pair correction `f_{ij}^+` in Equation `(3)`. -/
noncomputable def jointFPlus {n : ℕ} (WG : WeightedGraph (Fin n)) (r : ℕ) (d h : ℝ)
    (m : Fin n → ℝ) (f : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ((r : ℝ) * (jointB WG m i j +
      (jointS WG r d h m / 2) * (jointV WG r d h m f i - jointV WG r d h m f j) ^ 2) +
    jointR WG m f i j + jointR WG m f j i) / (((r : ℝ) - 2) * jointC WG m i j)

lemma jointC_identity {n : ℕ} (WG : WeightedGraph (Fin n)) (m : Fin n → ℝ) (i j : Fin n) :
    jointC WG m i j = jointN WG m - jointA WG m i - jointA WG m j + jointB WG m i j := by
  simp only [jointC, jointN, jointA, jointB]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => by ring

/-- Exact identity relating link residual demand to `C - H + R`. -/
lemma joint_link_row_identity {n : ℕ} (WG : WeightedGraph (Fin n)) (m : Fin n → ℝ)
    (f : Fin n → Fin n → ℝ) (i j : Fin n) :
    ∑ l : Fin n, jointNu WG m l * WG.W i l * WG.W j l * (1 - f i l) =
    jointC WG m i j - jointH WG m f i + jointR WG m f i j := by
  simp only [jointC, jointH, jointR]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => by ring

/-- **Polytope Invariance Theorem (§4.3 with Repaired `(4')`)**: if `WG` satisfies the
excess bound `(1)` and `StepCert r b d z h` holds, then `(jointMPlus, jointFPlus)` maps
`InPolytope WG z h` into itself. -/
theorem jointMap_mem_polytope {n r : ℕ} {b d z h : ℝ}
    (hC : StepCert r b d z h)
    (WG : WeightedGraph (Fin n)) (hdef : HasDeficitAtMost WG d)
    (hexc : ∑ i : Fin n, WG.μ i * (d - ∑ j : Fin n, WG.μ j * (1 - WG.W i j)) ≤
      ((r : ℝ) - 1) * d ^ 2 / 4)
    {m : Fin n → ℝ} {f : Fin n → Fin n → ℝ} (hpoly : InPolytope WG z h m f) :
    InPolytope WG z h (jointMPlus WG r d h m f) (jointFPlus WG r d h m f) := by
  rcases hpoly with ⟨hm_bd, hf_bd, hm_mom, hf_row⟩
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hC.hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (r : ℝ) - 2 := by linarith
  set D : ℝ := 1 - z - 2 * d
  set E : ℝ := 1 - z - d
  set s : ℝ := D - 2 * h / (r : ℝ)
  set p : ℝ := ((r : ℝ) - 1) * d ^ 2 / 4
  set A : ℝ := d + h / (r : ℝ)
  set J : ℝ := p + d * z + h / (r : ℝ)
  set V : ℝ := (h / (r : ℝ)) ^ 2 + A * J
  have hs_pos : 0 < s := hC.hs_pos
  have hD_pos : 0 < D := by
    have : 0 < 2 * h / (r : ℝ) := div_pos (by linarith [hC.hh0]) hr_pos
    dsimp only [s] at hs_pos; linarith
  have hE_pos : 0 < E := by dsimp only [E, D] at *; linarith [hC.hd]
  have hd_le1 : d ≤ 1 := by
    dsimp only [D] at hD_pos; linarith [hC.hz0]
  -- Basic bounds on ν, N, a', H, B, C, R, S, P
  have hnu_nn : ∀ i, 0 ≤ jointNu WG m i := fun i =>
    mul_nonneg (le_of_lt (WG.hμ_pos i)) (hm_bd i).1
  have hnu_le : ∀ i, jointNu WG m i ≤ WG.μ i := fun i =>
    mul_le_of_le_one_right (le_of_lt (WG.hμ_pos i)) (hm_bd i).2
  have hN_ge : 1 - z ≤ jointN WG m := by
    have h1 : 1 - jointN WG m = ∑ i : Fin n, WG.μ i * (1 - m i) := by
      calc 1 - jointN WG m = (∑ i : Fin n, WG.μ i) - ∑ i : Fin n, WG.μ i * m i := by
            rw [WG.hμ_sum]; rfl
        _ = ∑ i : Fin n, (WG.μ i - WG.μ i * m i) := (Finset.sum_sub_distrib _ _).symm
        _ = ∑ i : Fin n, WG.μ i * (1 - m i) := Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hS_ge : s ≤ jointS WG r d h m := by dsimp only [jointS, s, D]; linarith
  have hS_pos : 0 < jointS WG r d h m := lt_of_lt_of_le hs_pos hS_ge
  have ha'_nn : ∀ i, 0 ≤ jointA WG m i := fun i =>
    Finset.sum_nonneg fun l _ => mul_nonneg (hnu_nn l) (by linarith [WG.hW_le_one i l])
  have ha'_le : ∀ i, jointA WG m i ≤ d := fun i => by
    calc jointA WG m i = ∑ l : Fin n, jointNu WG m l * (1 - WG.W i l) := rfl
      _ ≤ ∑ l : Fin n, WG.μ l * (1 - WG.W i l) :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hnu_le l) (by linarith [WG.hW_le_one i l])
      _ ≤ d := hdef i
  have hH_nn : ∀ i, 0 ≤ jointH WG m f i := fun i =>
    Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (hnu_nn l) (WG.hW_nonneg i l)) (hf_bd i l).1
  have hH_le : ∀ i, jointH WG m f i ≤ h := fun i => by
    calc jointH WG m f i = ∑ l : Fin n, jointNu WG m l * WG.W i l * f i l := rfl
      _ ≤ ∑ l : Fin n, WG.μ l * WG.W i l * f i l :=
          Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hnu_le l) (WG.hW_nonneg i l)) (hf_bd i l).1
      _ ≤ h := hf_row i
  have hP_nn : ∀ i, 0 ≤ jointP WG r d h m f i := fun i => by
    dsimp only [jointP]
    have h1 : 0 ≤ d - jointA WG m i := by linarith [ha'_le i]
    have h2 : 0 ≤ (h - jointH WG m f i) / (r : ℝ) := div_nonneg (by linarith [hH_le i]) (le_of_lt hr_pos)
    linarith
  have hP_le_A : ∀ i, jointP WG r d h m f i ≤ A - jointA WG m i := fun i => by
    dsimp only [jointP, A]
    have : 0 ≤ jointH WG m f i / (r : ℝ) := div_nonneg (hH_nn i) (le_of_lt hr_pos)
    linarith [show (h - jointH WG m f i) / (r : ℝ) = h / (r : ℝ) - jointH WG m f i / (r : ℝ) by ring]
  have hP_le_A' : ∀ i, jointP WG r d h m f i ≤ A := fun i => by
    linarith [hP_le_A i, ha'_nn i]
  have hP_sum : ∑ i : Fin n, WG.μ i * jointP WG r d h m f i ≤ J := by
    have hsplit : ∑ i : Fin n, WG.μ i * jointP WG r d h m f i =
        (∑ i : Fin n, WG.μ i * (d - ∑ l : Fin n, WG.μ l * (1 - WG.W i l))) +
        (∑ i : Fin n, WG.μ i * ∑ l : Fin n, WG.μ l * (1 - m l) * (1 - WG.W i l)) +
        (∑ i : Fin n, WG.μ i * ((h - jointH WG m f i) / (r : ℝ))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [jointP, jointA, jointNu]
      have hdiff : (∑ l : Fin n, WG.μ l * (1 - WG.W i l)) -
          (∑ l : Fin n, WG.μ l * m l * (1 - WG.W i l)) =
          ∑ l : Fin n, WG.μ l * (1 - m l) * (1 - WG.W i l) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      have hterm_eq : WG.μ i * (d - ∑ l : Fin n, WG.μ l * m l * (1 - WG.W i l) +
            (h - jointH WG m f i) / (r : ℝ)) =
          WG.μ i * (d - ∑ l : Fin n, WG.μ l * (1 - WG.W i l)) +
          WG.μ i * ((∑ l : Fin n, WG.μ l * (1 - WG.W i l)) -
            ∑ l : Fin n, WG.μ l * m l * (1 - WG.W i l)) +
          WG.μ i * ((h - jointH WG m f i) / (r : ℝ)) := by ring
      rw [hterm_eq, hdiff]
    rw [hsplit]
    have hterm2 : ∑ i : Fin n, WG.μ i * ∑ l : Fin n, WG.μ l * (1 - m l) * (1 - WG.W i l) ≤ d * z := by
      have hswap : ∑ i : Fin n, WG.μ i * ∑ l : Fin n, WG.μ l * (1 - m l) * (1 - WG.W i l) =
          ∑ l : Fin n, WG.μ l * (1 - m l) * ∑ i : Fin n, WG.μ i * (1 - WG.W l i) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
          rw [WG.hW_symm i l]; ring
      rw [hswap]
      calc ∑ l : Fin n, WG.μ l * (1 - m l) * ∑ i : Fin n, WG.μ i * (1 - WG.W l i)
          ≤ ∑ l : Fin n, WG.μ l * (1 - m l) * d :=
            Finset.sum_le_sum fun l _ =>
              mul_le_mul_of_nonneg_left (hdef l)
                (mul_nonneg (le_of_lt (WG.hμ_pos l)) (by linarith [(hm_bd l).2]))
        _ = (∑ l : Fin n, WG.μ l * (1 - m l)) * d := (Finset.sum_mul _ _ _).symm
        _ ≤ z * d := mul_le_mul_of_nonneg_right hm_mom (le_of_lt hC.hd)
        _ = d * z := mul_comm _ _
    have hterm3 : ∑ i : Fin n, WG.μ i * ((h - jointH WG m f i) / (r : ℝ)) ≤ h / (r : ℝ) := by
      calc ∑ i : Fin n, WG.μ i * ((h - jointH WG m f i) / (r : ℝ))
          ≤ ∑ i : Fin n, WG.μ i * (h / (r : ℝ)) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (by linarith [hH_nn i]) (le_of_lt hr_pos))
                (le_of_lt (WG.hμ_pos i))
        _ = (∑ i : Fin n, WG.μ i) * (h / (r : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ = h / (r : ℝ) := by rw [WG.hμ_sum, one_mul]
    dsimp only [J, p]
    have h1 : (∑ i : Fin n, WG.μ i * (d - ∑ l : Fin n, WG.μ l * (1 - WG.W i l))) ≤
        ((r : ℝ) - 1) * d ^ 2 / 4 := hexc
    linarith [h1, hterm2, hterm3]
  have hB_nn : ∀ i j, 0 ≤ jointB WG m i j := fun i j =>
    Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (hnu_nn l) (by linarith [WG.hW_le_one i l])) (by linarith [WG.hW_le_one j l])
  have hB_le : ∀ i j, jointB WG m i j ≤ d := fun i j => by
    calc jointB WG m i j ≤ jointA WG m i :=
          Finset.sum_le_sum fun l _ =>
            mul_le_of_le_one_right (mul_nonneg (hnu_nn l) (by linarith [WG.hW_le_one i l]))
              (by linarith [WG.hW_nonneg j l])
      _ ≤ d := ha'_le i
  have hC_ge_a : ∀ i j, (E - jointA WG m i) + jointB WG m i j ≤ jointC WG m i j := fun i j => by
    rw [jointC_identity]
    dsimp only [E]
    linarith [hN_ge, ha'_le j]
  have hC_ge_D : ∀ i j, D + jointB WG m i j ≤ jointC WG m i j := fun i j => by
    have := hC_ge_a i j
    dsimp only [E, D] at *; linarith [ha'_le i]
  have hC_pos : ∀ i j, 0 < jointC WG m i j := fun i j => by
    linarith [hC_ge_D i j, hB_nn i j]
  have hR_nn : ∀ i j, 0 ≤ jointR WG m f i j := fun i j =>
    Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hnu_nn l) (WG.hW_nonneg i l)) (hf_bd i l).1)
        (by linarith [WG.hW_le_one j l])
  have hR_le : ∀ i j, jointR WG m f i j ≤ h := fun i j => by
    calc jointR WG m f i j ≤ jointH WG m f i :=
          Finset.sum_le_sum fun l _ =>
            mul_le_of_le_one_right
              (mul_nonneg (mul_nonneg (hnu_nn l) (WG.hW_nonneg i l)) (hf_bd i l).1)
              (by linarith [WG.hW_nonneg j l])
      _ ≤ h := hH_le i
  -- Key square-root bounds for v_i and m_i^+
  have hv_nn : ∀ i, 0 ≤ jointV WG r d h m f i := fun i => by
    dsimp only [jointV]
    have hge1 : 1 ≤ 1 + 2 * jointP WG r d h m f i / jointS WG r d h m := by
      have : 0 ≤ 2 * jointP WG r d h m f i / jointS WG r d h m :=
        div_nonneg (by linarith [hP_nn i]) (le_of_lt hS_pos)
      linarith
    have hsq1 : 1 ≤ Real.sqrt (1 + 2 * jointP WG r d h m f i / jointS WG r d h m) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + 2 * jointP WG r d h m f i / jointS WG r d h m) := Real.sqrt_le_sqrt hge1
    linarith
  have hm_plus_bd : ∀ i, 0 ≤ jointMPlus WG r d h m f i ∧ jointMPlus WG r d h m f i ≤ 1 := fun i => by
    have h1v : 1 ≤ 1 + jointV WG r d h m f i := by linarith [hv_nn i]
    dsimp only [jointMPlus]
    exact ⟨by positivity, div_le_one_of_le₀ h1v (by linarith)⟩
  have h1_sub_m_plus : ∀ i, 1 - jointMPlus WG r d h m f i ≤ jointP WG r d h m f i / s := by
    intro i
    set x := 1 + jointV WG r d h m f i
    have hx1 : 1 ≤ x := by linarith [hv_nn i]
    have hxsq : x ^ 2 = 1 + 2 * jointP WG r d h m f i / jointS WG r d h m := by
      dsimp only [x, jointV]
      have harg : 0 ≤ 1 + 2 * jointP WG r d h m f i / jointS WG r d h m := by
        have := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hP_nn i)) (le_of_lt hS_pos)
        linarith
      have hsimpl : 1 + (Real.sqrt (1 + 2 * jointP WG r d h m f i / jointS WG r d h m) - 1) =
          Real.sqrt (1 + 2 * jointP WG r d h m f i / jointS WG r d h m) := by ring
      rw [hsimpl, Real.sq_sqrt harg]
    have hstep1 : 1 - 1 / x ≤ (x ^ 2 - 1) / 2 := by
      have hdiff : (x ^ 2 - 1) / 2 - (1 - 1 / x) = (x - 1) ^ 2 * (x + 2) / (2 * x) := by
        field_simp [ne_of_gt (by linarith : 0 < x)]; ring
      have : 0 ≤ (x - 1) ^ 2 * (x + 2) / (2 * x) := by positivity
      linarith
    have hstep2 : (x ^ 2 - 1) / 2 = jointP WG r d h m f i / jointS WG r d h m := by
      rw [hxsq]; ring
    have hstep3 : jointP WG r d h m f i / jointS WG r d h m ≤ jointP WG r d h m f i / s :=
      div_le_div_of_nonneg_left (hP_nn i) hs_pos hS_ge
    dsimp only [jointMPlus]
    linarith
  have hv_diff_sq : ∀ i j,
      (jointS WG r d h m / 2) * (jointV WG r d h m f i - jointV WG r d h m f j) ^ 2 ≤
      (jointP WG r d h m f i - jointP WG r d h m f j) ^ 2 / (2 * s) := by
    intro i j
    set xi := 1 + jointV WG r d h m f i
    set xj := 1 + jointV WG r d h m f j
    have hxi1 : 1 ≤ xi := by linarith [hv_nn i]
    have hxj1 : 1 ≤ xj := by linarith [hv_nn j]
    have hxi_sq : xi ^ 2 = 1 + 2 * jointP WG r d h m f i / jointS WG r d h m := by
      dsimp only [xi, jointV]
      have harg : 0 ≤ 1 + 2 * jointP WG r d h m f i / jointS WG r d h m :=
        by linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hP_nn i)) (le_of_lt hS_pos)]
      have : 1 + (Real.sqrt (1 + 2 * jointP WG r d h m f i / jointS WG r d h m) - 1) =
          Real.sqrt (1 + 2 * jointP WG r d h m f i / jointS WG r d h m) := by ring
      rw [this, Real.sq_sqrt harg]
    have hxj_sq : xj ^ 2 = 1 + 2 * jointP WG r d h m f j / jointS WG r d h m := by
      dsimp only [xj, jointV]
      have harg : 0 ≤ 1 + 2 * jointP WG r d h m f j / jointS WG r d h m :=
        by linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hP_nn j)) (le_of_lt hS_pos)]
      have : 1 + (Real.sqrt (1 + 2 * jointP WG r d h m f j / jointS WG r d h m) - 1) =
          Real.sqrt (1 + 2 * jointP WG r d h m f j / jointS WG r d h m) := by ring
      rw [this, Real.sq_sqrt harg]
    have hdiff_id : (xi - xj) * (xi + xj) =
        2 * (jointP WG r d h m f i - jointP WG r d h m f j) / jointS WG r d h m := by
      have : (xi - xj) * (xi + xj) = xi ^ 2 - xj ^ 2 := by ring
      rw [this, hxi_sq, hxj_sq]; ring
    have hsum_ge2 : 2 ≤ xi + xj := by linarith
    have hsq_le : (xi - xj) ^ 2 ≤
        (jointP WG r d h m f i - jointP WG r d h m f j) ^ 2 / (jointS WG r d h m) ^ 2 := by
      have h4 : 4 * (xi - xj) ^ 2 ≤ ((xi - xj) * (xi + xj)) ^ 2 := by
        have : 4 ≤ (xi + xj) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (xi - xj)]
      rw [hdiff_id, div_pow] at h4
      have hS2 : 0 < (jointS WG r d h m) ^ 2 := sq_pos_of_pos hS_pos
      nlinarith [show (2 * (jointP WG r d h m f i - jointP WG r d h m f j)) ^ 2 /
          (jointS WG r d h m) ^ 2 =
          4 * ((jointP WG r d h m f i - jointP WG r d h m f j) ^ 2 / (jointS WG r d h m) ^ 2) by ring]
    have hv_eq : jointV WG r d h m f i - jointV WG r d h m f j = xi - xj := by
      dsimp only [xi, xj]; ring
    rw [hv_eq]
    calc (jointS WG r d h m / 2) * (xi - xj) ^ 2
        ≤ (jointS WG r d h m / 2) *
            ((jointP WG r d h m f i - jointP WG r d h m f j) ^ 2 / (jointS WG r d h m) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_le (by linarith)
      _ = (jointP WG r d h m f i - jointP WG r d h m f j) ^ 2 / (2 * jointS WG r d h m) := by
          field_simp [ne_of_gt hS_pos]
      _ ≤ (jointP WG r d h m f i - jointP WG r d h m f j) ^ 2 / (2 * s) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  -- Assemble all 4 polytope conditions
  refine ⟨hm_plus_bd, ?_, ?_, ?_⟩
  · -- Condition 2: 0 ≤ f^+ ≤ 1 and symmetry
    intro i j
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [jointFPlus]
      have hnum : 0 ≤ (r : ℝ) * (jointB WG m i j +
            (jointS WG r d h m / 2) * (jointV WG r d h m f i - jointV WG r d h m f j) ^ 2) +
          jointR WG m f i j + jointR WG m f j i := by
        have h1 := hB_nn i j
        have h2 := mul_nonneg (by linarith : 0 ≤ jointS WG r d h m / 2)
          (sq_nonneg (jointV WG r d h m f i - jointV WG r d h m f j))
        have h3 := hR_nn i j
        have h4 := hR_nn j i
        nlinarith
      exact div_nonneg hnum (mul_nonneg (le_of_lt hk_pos) (le_of_lt (hC_pos i j)))
    · dsimp only [jointFPlus]
      have hPdiff : (jointP WG r d h m f i - jointP WG r d h m f j) ^ 2 ≤ A ^ 2 := by
        have h1 : -A ≤ jointP WG r d h m f i - jointP WG r d h m f j := by linarith [hP_nn i, hP_le_A' j]
        have h2 : jointP WG r d h m f i - jointP WG r d h m f j ≤ A := by linarith [hP_nn j, hP_le_A' i]
        nlinarith
      have hnum_le :
          (r : ℝ) * (jointB WG m i j +
              (jointS WG r d h m / 2) * (jointV WG r d h m f i - jointV WG r d h m f j) ^ 2) +
            jointR WG m f i j + jointR WG m f j i ≤
          (r : ℝ) * (d + A ^ 2 / (2 * s)) + 2 * h := by
        have h1 := hB_le i j
        have h2 := le_trans (hv_diff_sq i j) (div_le_div_of_nonneg_right hPdiff (by positivity))
        have h3 := hR_le i j
        have h4 := hR_le j i
        nlinarith
      have hden_ge : ((r : ℝ) - 2) * D ≤ ((r : ℝ) - 2) * jointC WG m i j :=
        mul_le_mul_of_nonneg_left (by linarith [hC_ge_D i j, hB_nn i j]) (le_of_lt hk_pos)
      calc ((r : ℝ) * (jointB WG m i j +
              (jointS WG r d h m / 2) * (jointV WG r d h m f i - jointV WG r d h m f j) ^ 2) +
            jointR WG m f i j + jointR WG m f j i) / (((r : ℝ) - 2) * jointC WG m i j)
          ≤ ((r : ℝ) * (d + A ^ 2 / (2 * s)) + 2 * h) / (((r : ℝ) - 2) * D) := by
            have hnum_nn : 0 ≤ (r : ℝ) * (d + A ^ 2 / (2 * s)) + 2 * h := by
              have := hC.hd; have := hC.hh0; positivity
            calc _ ≤ ((r : ℝ) * (d + A ^ 2 / (2 * s)) + 2 * h) / (((r : ℝ) - 2) * jointC WG m i j) :=
                  div_le_div_of_nonneg_right hnum_le (mul_nonneg (le_of_lt hk_pos) (le_of_lt (hC_pos i j)))
              _ ≤ ((r : ℝ) * (d + A ^ 2 / (2 * s)) + 2 * h) / (((r : ℝ) - 2) * D) :=
                  div_le_div_of_nonneg_left hnum_nn (mul_pos hk_pos hD_pos) hden_ge
        _ ≤ 1 := hC.hcap
    · dsimp only [jointFPlus]
      have hBsym : jointB WG m i j = jointB WG m j i :=
        Finset.sum_congr rfl fun l _ => by ring
      have hCsym : jointC WG m i j = jointC WG m j i :=
        Finset.sum_congr rfl fun l _ => by ring
      rw [hBsym, hCsym]
      have hsqsym : (jointV WG r d h m f i - jointV WG r d h m f j) ^ 2 =
          (jointV WG r d h m f j - jointV WG r d h m f i) ^ 2 := by ring
      rw [hsqsym]
      ring
  · -- Condition 3: first moment ∫ (1 - m^+) ≤ z
    calc ∑ i : Fin n, WG.μ i * (1 - jointMPlus WG r d h m f i)
        ≤ ∑ i : Fin n, WG.μ i * (jointP WG r d h m f i / s) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (h1_sub_m_plus i) (le_of_lt (WG.hμ_pos i))
      _ = (∑ i : Fin n, WG.μ i * jointP WG r d h m f i) / s := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ J / s := div_le_div_of_nonneg_right hP_sum (le_of_lt hs_pos)
      _ ≤ z := (div_le_iff₀ hs_pos).mpr hC.hJ
  · -- Condition 4: row bound ∫ W_{ij} f^+_{ij} ≤ h using the repaired (4') condition!
    intro i
    set a := jointA WG m i
    have ha0 : 0 ≤ a := ha'_nn i
    have had : a ≤ d := ha'_le i
    have hDa_pos : 0 < E - a := by dsimp only [E, D] at *; linarith
    -- Split row sum into B/C, (v_i - v_j)^2 / C, R_{ij}/C, R_{ji}/C
    have hrow_split :
        ∑ j : Fin n, WG.μ j * WG.W i j * jointFPlus WG r d h m f i j ≤
        ((r : ℝ) * (∑ j : Fin n, WG.μ j * WG.W i j * (jointB WG m i j / ((E - a) + jointB WG m i j))) +
         ((r : ℝ) * (∑ j : Fin n, WG.μ j * WG.W i j * (jointP WG r d h m f i - jointP WG r d h m f j) ^ 2) / (2 * s) +
          (∑ j : Fin n, WG.μ j * WG.W i j * jointR WG m f i j) +
          (∑ j : Fin n, WG.μ j * WG.W i j * jointR WG m f j i)) / (E - a)) / ((r : ℝ) - 2) := by
      have hpt : ∀ j : Fin n,
          WG.μ j * WG.W i j * jointFPlus WG r d h m f i j ≤
          ((r : ℝ) * (WG.μ j * WG.W i j * (jointB WG m i j / ((E - a) + jointB WG m i j))) +
           ((r : ℝ) * (WG.μ j * WG.W i j * (jointP WG r d h m f i - jointP WG r d h m f j) ^ 2) / (2 * s) +
            WG.μ j * WG.W i j * jointR WG m f i j +
            WG.μ j * WG.W i j * jointR WG m f j i) / (E - a)) / ((r : ℝ) - 2) := by
        intro j
        have hμW : 0 ≤ WG.μ j * WG.W i j := mul_nonneg (le_of_lt (WG.hμ_pos j)) (WG.hW_nonneg i j)
        have hC_ge1 : (E - a) + jointB WG m i j ≤ jointC WG m i j := hC_ge_a i j
        have hC_ge2 : E - a ≤ jointC WG m i j := by linarith [hB_nn i j]
        have htB : jointB WG m i j / jointC WG m i j ≤
            jointB WG m i j / ((E - a) + jointB WG m i j) :=
          div_le_div_of_nonneg_left (hB_nn i j) (by linarith [hB_nn i j]) hC_ge1
        have htV : (jointS WG r d h m / 2) * (jointV WG r d h m f i - jointV WG r d h m f j) ^ 2 /
              jointC WG m i j ≤
            (jointP WG r d h m f i - jointP WG r d h m f j) ^ 2 / (2 * s) / (E - a) := by
          calc _ ≤ ((jointP WG r d h m f i - jointP WG r d h m f j) ^ 2 / (2 * s)) / jointC WG m i j :=
                div_le_div_of_nonneg_right (hv_diff_sq i j) (le_of_lt (hC_pos i j))
            _ ≤ ((jointP WG r d h m f i - jointP WG r d h m f j) ^ 2 / (2 * s)) / (E - a) :=
                div_le_div_of_nonneg_left (by positivity) hDa_pos hC_ge2
        have htR1 : jointR WG m f i j / jointC WG m i j ≤ jointR WG m f i j / (E - a) :=
          div_le_div_of_nonneg_left (hR_nn i j) hDa_pos hC_ge2
        have htR2 : jointR WG m f j i / jointC WG m i j ≤ jointR WG m f j i / (E - a) :=
          div_le_div_of_nonneg_left (hR_nn j i) hDa_pos hC_ge2
        have hdiv : jointFPlus WG r d h m f i j ≤
            ((r : ℝ) * (jointB WG m i j / ((E - a) + jointB WG m i j)) +
             ((r : ℝ) * ((jointP WG r d h m f i - jointP WG r d h m f j) ^ 2 / (2 * s)) +
              jointR WG m f i j + jointR WG m f j i) / (E - a)) / ((r : ℝ) - 2) := by
          dsimp only [jointFPlus]
          have hre : ((r : ℝ) * (jointB WG m i j +
                (jointS WG r d h m / 2) * (jointV WG r d h m f i - jointV WG r d h m f j) ^ 2) +
              jointR WG m f i j + jointR WG m f j i) / (((r : ℝ) - 2) * jointC WG m i j) =
              ((r : ℝ) * (jointB WG m i j / jointC WG m i j) +
               (r : ℝ) * ((jointS WG r d h m / 2) * (jointV WG r d h m f i - jointV WG r d h m f j) ^ 2 / jointC WG m i j) +
               jointR WG m f i j / jointC WG m i j + jointR WG m f j i / jointC WG m i j) / ((r : ℝ) - 2) := by
            field_simp [ne_of_gt hk_pos, ne_of_gt (hC_pos i j)]
          rw [hre]
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hk_pos)
          have hrhs : ((r : ℝ) * ((jointP WG r d h m f i - jointP WG r d h m f j) ^ 2 / (2 * s)) +
              jointR WG m f i j + jointR WG m f j i) / (E - a) =
              (r : ℝ) * ((jointP WG r d h m f i - jointP WG r d h m f j) ^ 2 / (2 * s) / (E - a)) +
              jointR WG m f i j / (E - a) + jointR WG m f j i / (E - a) := by ring
          rw [hrhs]
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hdiv hμW
        have hring : WG.μ j * WG.W i j *
            (((r : ℝ) * (jointB WG m i j / ((E - a) + jointB WG m i j)) +
             ((r : ℝ) * ((jointP WG r d h m f i - jointP WG r d h m f j) ^ 2 / (2 * s)) +
              jointR WG m f i j + jointR WG m f j i) / (E - a)) / ((r : ℝ) - 2)) =
            ((r : ℝ) * (WG.μ j * WG.W i j * (jointB WG m i j / ((E - a) + jointB WG m i j))) +
             ((r : ℝ) * (WG.μ j * WG.W i j * (jointP WG r d h m f i - jointP WG r d h m f j) ^ 2) / (2 * s) +
              WG.μ j * WG.W i j * jointR WG m f i j +
              WG.μ j * WG.W i j * jointR WG m f j i) / (E - a)) / ((r : ℝ) - 2) := by ring
        linarith
      calc ∑ j : Fin n, WG.μ j * WG.W i j * jointFPlus WG r d h m f i j
          ≤ ∑ j : Fin n, (((r : ℝ) * (WG.μ j * WG.W i j * (jointB WG m i j / ((E - a) + jointB WG m i j))) +
             ((r : ℝ) * (WG.μ j * WG.W i j * (jointP WG r d h m f i - jointP WG r d h m f j) ^ 2) / (2 * s) +
              WG.μ j * WG.W i j * jointR WG m f i j +
              WG.μ j * WG.W i j * jointR WG m f j i) / (E - a)) / ((r : ℝ) - 2)) :=
            Finset.sum_le_sum fun j _ => hpt j
        _ = _ := by
            rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
                Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    -- Bound each of the four sums
    have hw_sum_le1 : ∑ j : Fin n, WG.μ j * WG.W i j ≤ 1 := by
      calc ∑ j : Fin n, WG.μ j * WG.W i j ≤ ∑ j : Fin n, WG.μ j :=
            Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (le_of_lt (WG.hμ_pos j)) (WG.hW_le_one i j)
        _ = 1 := WG.hμ_sum
    have hsumB_le : ∑ j : Fin n, WG.μ j * WG.W i j * jointB WG m i j ≤ a * d := by
      have h1 : ∑ j : Fin n, WG.μ j * WG.W i j * jointB WG m i j ≤
          ∑ j : Fin n, WG.μ j * jointB WG m i j :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (le_of_lt (WG.hμ_pos j)) (WG.hW_le_one i j)) (hB_nn i j)
      have h2 : ∑ j : Fin n, WG.μ j * jointB WG m i j =
          ∑ l : Fin n, jointNu WG m l * (1 - WG.W i l) * ∑ j : Fin n, WG.μ j * (1 - WG.W l j) := by
        dsimp only [jointB]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by
          rw [WG.hW_symm j l]; ring
      calc ∑ j : Fin n, WG.μ j * WG.W i j * jointB WG m i j
          ≤ ∑ l : Fin n, jointNu WG m l * (1 - WG.W i l) * ∑ j : Fin n, WG.μ j * (1 - WG.W l j) := by
            rw [← h2]; exact h1
        _ ≤ ∑ l : Fin n, jointNu WG m l * (1 - WG.W i l) * d :=
            Finset.sum_le_sum fun l _ =>
              mul_le_mul_of_nonneg_left (hdef l) (mul_nonneg (hnu_nn l) (by linarith [WG.hW_le_one i l]))
        _ = a * d := by rw [← Finset.sum_mul]; rfl
    have hB_jensen :
        ∑ j : Fin n, WG.μ j * WG.W i j * (jointB WG m i j / ((E - a) + jointB WG m i j)) ≤
        a * d / ((E - a) + a * d) := by
      have h1 := subprob_concavity_frac Finset.univ hDa_pos
        (fun j => WG.μ j * WG.W i j) (fun j => jointB WG m i j)
        (fun j _ => mul_nonneg (le_of_lt (WG.hμ_pos j)) (WG.hW_nonneg i j))
        hw_sum_le1 (fun j _ => hB_nn i j)
      set X := ∑ j : Fin n, WG.μ j * WG.W i j * jointB WG m i j
      have hX0 : 0 ≤ X := Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos j)) (WG.hW_nonneg i j)) (hB_nn i j)
      have hmono : X / ((E - a) + X) ≤ a * d / ((E - a) + a * d) := by
        have hden1 : 0 < (E - a) + X := by linarith
        have hden2 : 0 < (E - a) + a * d := by nlinarith
        rw [div_le_div_iff₀ hden1 hden2]
        nlinarith [hsumB_le]
      exact le_trans h1 hmono
    have hPdiff_sum :
        ∑ j : Fin n, WG.μ j * WG.W i j * (jointP WG r d h m f i - jointP WG r d h m f j) ^ 2 ≤
        (A - a) ^ 2 + A * J := by
      have hptP : ∀ j : Fin n,
          (jointP WG r d h m f i - jointP WG r d h m f j) ^ 2 ≤
          (A - a) ^ 2 + A * jointP WG r d h m f j := by
        intro j
        have hPi0 := hP_nn i
        have hPj0 := hP_nn j
        have hPiA : jointP WG r d h m f i ≤ A - a := hP_le_A i
        have hPjA : jointP WG r d h m f j ≤ A := hP_le_A' j
        nlinarith
      calc ∑ j : Fin n, WG.μ j * WG.W i j * (jointP WG r d h m f i - jointP WG r d h m f j) ^ 2
          ≤ ∑ j : Fin n, WG.μ j * ((A - a) ^ 2 + A * jointP WG r d h m f j) :=
            Finset.sum_le_sum fun j _ => by
              have h1 := mul_le_of_le_one_right (le_of_lt (WG.hμ_pos j)) (WG.hW_le_one i j)
              have h2 := hptP j
              have h3 : 0 ≤ (jointP WG r d h m f i - jointP WG r d h m f j) ^ 2 := sq_nonneg _
              have h4 : 0 ≤ (A - a) ^ 2 + A * jointP WG r d h m f j := by linarith
              calc WG.μ j * WG.W i j * (jointP WG r d h m f i - jointP WG r d h m f j) ^ 2
                  ≤ WG.μ j * (jointP WG r d h m f i - jointP WG r d h m f j) ^ 2 :=
                    mul_le_mul_of_nonneg_right h1 h3
                _ ≤ WG.μ j * ((A - a) ^ 2 + A * jointP WG r d h m f j) :=
                    mul_le_mul_of_nonneg_left h2 (le_of_lt (WG.hμ_pos j))
        _ = (A - a) ^ 2 + A * ∑ j : Fin n, WG.μ j * jointP WG r d h m f j := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, WG.hμ_sum, one_mul]
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ (A - a) ^ 2 + A * J := by
            have hA0 : 0 ≤ A := by dsimp only [A]; linarith [hC.hd, div_pos hC.hh0 hr_pos]
            nlinarith [hP_sum]
    have hR1_sum : ∑ j : Fin n, WG.μ j * WG.W i j * jointR WG m f i j ≤ d * h := by
      have h1 : ∑ j : Fin n, WG.μ j * WG.W i j * jointR WG m f i j ≤
          ∑ j : Fin n, WG.μ j * jointR WG m f i j :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (le_of_lt (WG.hμ_pos j)) (WG.hW_le_one i j)) (hR_nn i j)
      have h2 : ∑ j : Fin n, WG.μ j * jointR WG m f i j =
          ∑ l : Fin n, jointNu WG m l * WG.W i l * f i l * ∑ j : Fin n, WG.μ j * (1 - WG.W l j) := by
        dsimp only [jointR]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by
          rw [WG.hW_symm j l]; ring
      calc ∑ j : Fin n, WG.μ j * WG.W i j * jointR WG m f i j
          ≤ ∑ l : Fin n, jointNu WG m l * WG.W i l * f i l * ∑ j : Fin n, WG.μ j * (1 - WG.W l j) := by
            rw [← h2]; exact h1
        _ ≤ ∑ l : Fin n, jointNu WG m l * WG.W i l * f i l * d :=
            Finset.sum_le_sum fun l _ =>
              mul_le_mul_of_nonneg_left (hdef l)
                (mul_nonneg (mul_nonneg (hnu_nn l) (WG.hW_nonneg i l)) (hf_bd i l).1)
        _ = jointH WG m f i * d := (Finset.sum_mul _ _ _).symm
        _ ≤ h * d := mul_le_mul_of_nonneg_right (hH_le i) (le_of_lt hC.hd)
        _ = d * h := mul_comm _ _
    have hR2_sum : ∑ j : Fin n, WG.μ j * WG.W i j * jointR WG m f j i ≤ d * h := by
      have h1 : ∑ j : Fin n, WG.μ j * WG.W i j * jointR WG m f j i ≤
          ∑ j : Fin n, WG.μ j * jointR WG m f j i :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (le_of_lt (WG.hμ_pos j)) (WG.hW_le_one i j)) (hR_nn j i)
      have h2 : ∑ j : Fin n, WG.μ j * jointR WG m f j i =
          ∑ l : Fin n, jointNu WG m l * (1 - WG.W i l) * ∑ j : Fin n, WG.μ j * WG.W l j * f l j := by
        dsimp only [jointR]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by
          rw [WG.hW_symm j l, (hf_bd j l).2.2]; ring
      calc ∑ j : Fin n, WG.μ j * WG.W i j * jointR WG m f j i
          ≤ ∑ l : Fin n, jointNu WG m l * (1 - WG.W i l) * ∑ j : Fin n, WG.μ j * WG.W l j * f l j := by
            rw [← h2]; exact h1
        _ ≤ ∑ l : Fin n, jointNu WG m l * (1 - WG.W i l) * h :=
            Finset.sum_le_sum fun l _ =>
              mul_le_mul_of_nonneg_left (hf_row l)
                (mul_nonneg (hnu_nn l) (by linarith [WG.hW_le_one i l]))
        _ = a * h := (Finset.sum_mul _ _ _).symm
        _ ≤ d * h := mul_le_mul_of_nonneg_right had (le_of_lt hC.hh0)
    -- Combine with `repaired_row_convexity`!
    have hJ_nn : 0 ≤ J := by
      dsimp only [J, p]
      have hd0 := hC.hd; have hz0 := hC.hz0; have hh0 := hC.hh0
      have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith
      positivity
    have hconv := repaired_row_convexity hr4 hC.hd (by dsimp only [E, D]; ring) hD_pos hs_pos
      rfl rfl hJ_nn (le_of_lt hC.hh0) hd_le1 ha0 had hC.hrow_d hC.hrow_0
    have hstep :
        ((r : ℝ) * (∑ j : Fin n, WG.μ j * WG.W i j * (jointB WG m i j / ((E - a) + jointB WG m i j))) +
         ((r : ℝ) * (∑ j : Fin n, WG.μ j * WG.W i j * (jointP WG r d h m f i - jointP WG r d h m f j) ^ 2) / (2 * s) +
          (∑ j : Fin n, WG.μ j * WG.W i j * jointR WG m f i j) +
          (∑ j : Fin n, WG.μ j * WG.W i j * jointR WG m f j i)) / (E - a)) / ((r : ℝ) - 2) ≤
        ((r : ℝ) * (a * d) / ((E - a) + a * d) +
         ((r : ℝ) * ((A - a) ^ 2 + A * J) / (2 * s) + 2 * d * h) / (E - a)) / ((r : ℝ) - 2) := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hk_pos)
      have ht1 : (r : ℝ) * (∑ j : Fin n, WG.μ j * WG.W i j * (jointB WG m i j / ((E - a) + jointB WG m i j))) ≤
          (r : ℝ) * (a * d) / ((E - a) + a * d) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hB_jensen (le_of_lt hr_pos)
      have ht2 : ((r : ℝ) * (∑ j : Fin n, WG.μ j * WG.W i j * (jointP WG r d h m f i - jointP WG r d h m f j) ^ 2) / (2 * s) +
            (∑ j : Fin n, WG.μ j * WG.W i j * jointR WG m f i j) +
            (∑ j : Fin n, WG.μ j * WG.W i j * jointR WG m f j i)) / (E - a) ≤
          ((r : ℝ) * ((A - a) ^ 2 + A * J) / (2 * s) + 2 * d * h) / (E - a) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hDa_pos)
        have hP2 : (r : ℝ) * (∑ j : Fin n, WG.μ j * WG.W i j * (jointP WG r d h m f i - jointP WG r d h m f j) ^ 2) / (2 * s) ≤
            (r : ℝ) * ((A - a) ^ 2 + A * J) / (2 * s) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPdiff_sum (le_of_lt hr_pos)) (by positivity)
        linarith
      linarith
    exact le_trans hrow_split (le_trans hstep hconv)

end JointMap

/-! ### 3. Section 4.5: Lipschitz Retraction & Approximate Fixed Point of `(jointMPlus, jointFPlus)` -/

section ApproxFixedPointJoint

/-- Lipschitz condition in `ℓ_∞` on the standard `d`-simplex. -/
def IsLipSimplex (d : ℕ) (F : (Fin (d + 1) → ℝ) → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x y, InStdSimplex d x → InStdSimplex d y →
    ∀ δ : ℝ, (∀ k, |x k - y k| ≤ δ) → |F x - F y| ≤ L * δ

lemma lip_const (d : ℕ) (c : ℝ) : IsLipSimplex d (fun _ => c) 0 :=
  ⟨le_refl 0, fun _ _ _ _ _ _ => by simp⟩

lemma lip_coord (d : ℕ) (k : Fin (d + 1)) : IsLipSimplex d (fun x => x k) 1 :=
  ⟨by norm_num, fun _ _ _ _ δ hδ => by simpa using hδ k⟩

lemma lip_add {d : ℕ} {F G : (Fin (d + 1) → ℝ) → ℝ} {LF LG : ℝ}
    (hF : IsLipSimplex d F LF) (hG : IsLipSimplex d G LG) :
    IsLipSimplex d (fun x => F x + G x) (LF + LG) := by
  refine ⟨add_nonneg hF.1 hG.1, fun x y hx hy δ hδ => ?_⟩
  have h1 := hF.2 x y hx hy δ hδ
  have h2 := hG.2 x y hx hy δ hδ
  have htri : |(F x + G x) - (F y + G y)| ≤ |F x - F y| + |G x - G y| := by
    rw [show (F x + G x) - (F y + G y) = (F x - F y) + (G x - G y) by ring]
    exact abs_add_le _ _
  linarith

lemma lip_sub {d : ℕ} {F G : (Fin (d + 1) → ℝ) → ℝ} {LF LG : ℝ}
    (hF : IsLipSimplex d F LF) (hG : IsLipSimplex d G LG) :
    IsLipSimplex d (fun x => F x - G x) (LF + LG) := by
  refine ⟨add_nonneg hF.1 hG.1, fun x y hx hy δ hδ => ?_⟩
  have h1 := hF.2 x y hx hy δ hδ
  have h2 := hG.2 x y hx hy δ hδ
  have htri : |(F x - G x) - (F y - G y)| ≤ |F x - F y| + |G x - G y| := by
    rw [show (F x - G x) - (F y - G y) = (F x - F y) + (-(G x - G y)) by ring]
    have h0 := abs_add_le (F x - F y) (-(G x - G y))
    rw [abs_neg] at h0
    exact h0
  linarith

lemma lip_const_mul {d : ℕ} {F : (Fin (d + 1) → ℝ) → ℝ} {LF : ℝ} (c : ℝ)
    (hF : IsLipSimplex d F LF) :
    IsLipSimplex d (fun x => c * F x) (|c| * LF) := by
  refine ⟨mul_nonneg (abs_nonneg c) hF.1, fun x y hx hy δ hδ => ?_⟩
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hF.2 x y hx hy δ hδ) (abs_nonneg c)

lemma lip_sum {d : ℕ} {ι : Type*} (s : Finset ι) (F : ι → (Fin (d + 1) → ℝ) → ℝ)
    (L : ι → ℝ) (hF : ∀ i ∈ s, IsLipSimplex d (F i) (L i)) :
    IsLipSimplex d (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, L i) := by
  refine ⟨Finset.sum_nonneg fun i hi => (hF i hi).1, fun x y hx hy δ hδ => ?_⟩
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact le_trans (Finset.abs_sum_le_sum_abs _ _)
    (Finset.sum_le_sum fun i hi => (hF i hi).2 x y hx hy δ hδ)

lemma lip_min_const {d : ℕ} {F : (Fin (d + 1) → ℝ) → ℝ} {LF : ℝ} (c : ℝ)
    (hF : IsLipSimplex d F LF) :
    IsLipSimplex d (fun x => min c (F x)) LF := by
  refine ⟨hF.1, fun x y hx hy δ hδ => ?_⟩
  have h1 : |min c (F x) - min c (F y)| ≤ |F x - F y| := by
    rcases le_total c (F x) with hcx | hxc <;> rcases le_total c (F y) with hcy | hyc
    · rw [min_eq_left hcx, min_eq_left hcy, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left hcx, min_eq_right hyc, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right hxc, min_eq_left hcy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right hxc, min_eq_right hyc]
  exact le_trans h1 (hF.2 x y hx hy δ hδ)

lemma lip_max_const {d : ℕ} {F : (Fin (d + 1) → ℝ) → ℝ} {LF : ℝ} (c : ℝ)
    (hF : IsLipSimplex d F LF) :
    IsLipSimplex d (fun x => max c (F x)) LF := by
  refine ⟨hF.1, fun x y hx hy δ hδ => ?_⟩
  have h1 : |max c (F x) - max c (F y)| ≤ |F x - F y| := by
    rcases le_total c (F x) with hcx | hxc <;> rcases le_total c (F y) with hcy | hyc
    · rw [max_eq_right hcx, max_eq_right hcy]
    · rw [max_eq_right hcx, max_eq_left hyc, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hxc, max_eq_right hcy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hxc, max_eq_left hyc, sub_self, abs_zero]; exact abs_nonneg _
  exact le_trans h1 (hF.2 x y hx hy δ hδ)

lemma lip_max {d : ℕ} {F G : (Fin (d + 1) → ℝ) → ℝ} {LF LG : ℝ}
    (hF : IsLipSimplex d F LF) (hG : IsLipSimplex d G LG) :
    IsLipSimplex d (fun x => max (F x) (G x)) (max LF LG) := by
  refine ⟨le_trans hF.1 (le_max_left _ _), fun x y hx hy δ hδ => ?_⟩
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hδ 0)
  have h1 := hF.2 x y hx hy δ hδ
  have h2 := hG.2 x y hx hy δ hδ
  have hm := abs_max_sub_max_le_max (F x) (G x) (F y) (G y)
  have hmax : max |F x - F y| |G x - G y| ≤ max LF LG * δ :=
    max_le (le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0))
           (le_trans h2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ0))
  exact le_trans hm hmax

lemma lip_finset_sup' {d : ℕ} {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (F : ι → (Fin (d + 1) → ℝ) → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hF : ∀ i ∈ s, IsLipSimplex d (F i) L) :
    IsLipSimplex d (fun x => s.sup' hs (fun i => F i x)) L := by
  refine ⟨hL, fun x y hx hy δ hδ => ?_⟩
  rw [abs_le]
  have h1 : ∀ i ∈ s, F i x - F i y ≤ L * δ := fun i hi => (abs_le.mp ((hF i hi).2 x y hx hy δ hδ)).2
  have h2 : ∀ i ∈ s, -(L * δ) ≤ F i x - F i y := fun i hi => (abs_le.mp ((hF i hi).2 x y hx hy δ hδ)).1
  have hup : s.sup' hs (fun i => F i x) ≤ s.sup' hs (fun i => F i y) + L * δ := by
    rw [Finset.sup'_le_iff]
    intro i hi
    have hiy : F i y ≤ s.sup' hs (fun j => F j y) := Finset.le_sup' (fun j => F j y) hi
    linarith [h1 i hi]
  have hlo : s.sup' hs (fun i => F i y) ≤ s.sup' hs (fun i => F i x) + L * δ := by
    rw [Finset.sup'_le_iff]
    intro i hi
    have hix : F i x ≤ s.sup' hs (fun j => F j x) := Finset.le_sup' (fun j => F j x) hi
    linarith [h2 i hi]
  constructor <;> linarith

lemma lip_mul {d : ℕ} {F G : (Fin (d + 1) → ℝ) → ℝ} {LF LG MF MG : ℝ}
    (hF : IsLipSimplex d F LF) (hG : IsLipSimplex d G LG)
    (hMF : 0 ≤ MF) (hMG : 0 ≤ MG)
    (hFbd : ∀ x, InStdSimplex d x → |F x| ≤ MF)
    (hGbd : ∀ x, InStdSimplex d x → |G x| ≤ MG) :
    IsLipSimplex d (fun x => F x * G x) (MF * LG + MG * LF) := by
  refine ⟨add_nonneg (mul_nonneg hMF hG.1) (mul_nonneg hMG hF.1), fun x y hx hy δ hδ => ?_⟩
  have h1 := hF.2 x y hx hy δ hδ
  have h2 := hG.2 x y hx hy δ hδ
  have hid : F x * G x - F y * G y = F x * (G x - G y) + (F x - F y) * G y := by ring
  rw [hid]
  calc |F x * (G x - G y) + (F x - F y) * G y|
      ≤ |F x * (G x - G y)| + |(F x - F y) * G y| := abs_add_le _ _
    _ = |F x| * |G x - G y| + |F x - F y| * |G y| := by rw [abs_mul, abs_mul]
    _ ≤ MF * (LG * δ) + (LF * δ) * MG := by
        have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hδ 0)
        exact add_le_add (mul_le_mul (hFbd x hx) h2 (abs_nonneg _) hMF)
          (mul_le_mul h1 (hGbd y hy) (abs_nonneg _) (mul_nonneg hF.1 hδ0))
    _ = (MF * LG + MG * LF) * δ := by ring

lemma lip_inv {d : ℕ} {F : (Fin (d + 1) → ℝ) → ℝ} {LF c : ℝ} (hc : 0 < c)
    (hF : IsLipSimplex d F LF) (hFge : ∀ x, InStdSimplex d x → c ≤ F x) :
    IsLipSimplex d (fun x => 1 / F x) (LF / c ^ 2) := by
  refine ⟨div_nonneg hF.1 (sq_nonneg c), fun x y hx hy δ hδ => ?_⟩
  have hFx : 0 < F x := lt_of_lt_of_le hc (hFge x hx)
  have hFy : 0 < F y := lt_of_lt_of_le hc (hFge y hy)
  have hid : 1 / F x - 1 / F y = -(F x - F y) / (F x * F y) := by
    field_simp [ne_of_gt hFx, ne_of_gt hFy]; ring
  rw [hid, abs_div, abs_neg, abs_of_pos (mul_pos hFx hFy)]
  have hc2 : c ^ 2 ≤ F x * F y := by
    rw [sq]; exact mul_le_mul (hFge x hx) (hFge y hy) (le_of_lt hc) (le_of_lt hFx)
  calc |F x - F y| / (F x * F y)
      ≤ (LF * δ) / (F x * F y) := div_le_div_of_nonneg_right (hF.2 x y hx hy δ hδ) (le_of_lt (mul_pos hFx hFy))
    _ ≤ (LF * δ) / c ^ 2 := by
        have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hδ 0)
        exact div_le_div_of_nonneg_left (mul_nonneg hF.1 hδ0) (sq_pos_of_pos hc) hc2
    _ = (LF / c ^ 2) * δ := by ring

lemma lip_div {d : ℕ} {F G : (Fin (d + 1) → ℝ) → ℝ} {LF LG MF c : ℝ} (hc : 0 < c)
    (hMF : 0 ≤ MF) (hF : IsLipSimplex d F LF) (hG : IsLipSimplex d G LG)
    (hFbd : ∀ x, InStdSimplex d x → |F x| ≤ MF)
    (hGge : ∀ x, InStdSimplex d x → c ≤ G x) :
    IsLipSimplex d (fun x => F x / G x) (MF * (LG / c ^ 2) + (1 / c) * LF) := by
  have hinv := lip_inv hc hG hGge
  have hinv_bd : ∀ x, InStdSimplex d x → |1 / G x| ≤ 1 / c := fun x hx => by
    have hGx : 0 < G x := lt_of_lt_of_le hc (hGge x hx)
    rw [abs_of_pos (div_pos one_pos hGx)]
    exact one_div_le_one_div_of_le hc (hGge x hx)
  have hmul := lip_mul hF hinv hMF (by positivity) hFbd hinv_bd
  have hEq : (fun x => F x / G x) = (fun x => F x * (1 / G x)) := funext fun x => by ring
  rw [hEq]
  exact hmul

lemma lip_sqrt_ge_one {d : ℕ} {F : (Fin (d + 1) → ℝ) → ℝ} {LF : ℝ}
    (hF : IsLipSimplex d F LF) (hF1 : ∀ x, InStdSimplex d x → 1 ≤ F x) :
    IsLipSimplex d (fun x => Real.sqrt (F x)) (LF / 2) := by
  refine ⟨div_nonneg hF.1 (by norm_num), fun x y hx hy δ hδ => ?_⟩
  have hsx : 1 ≤ Real.sqrt (F x) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hF1 x hx)
  have hsy : 1 ≤ Real.sqrt (F y) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hF1 y hy)
  have hsum_ge2 : 2 ≤ Real.sqrt (F x) + Real.sqrt (F y) := by linarith
  have hid : Real.sqrt (F x) - Real.sqrt (F y) =
      (F x - F y) / (Real.sqrt (F x) + Real.sqrt (F y)) := by
    have hne : Real.sqrt (F x) + Real.sqrt (F y) ≠ 0 := by linarith
    rw [eq_div_iff hne]
    have h1 : (Real.sqrt (F x) - Real.sqrt (F y)) * (Real.sqrt (F x) + Real.sqrt (F y)) =
        Real.sqrt (F x) ^ 2 - Real.sqrt (F y) ^ 2 := by ring
    rw [h1, Real.sq_sqrt (by linarith [hF1 x hx]), Real.sq_sqrt (by linarith [hF1 y hy])]
  rw [hid, abs_div, abs_of_pos (by linarith : 0 < Real.sqrt (F x) + Real.sqrt (F y))]
  calc |F x - F y| / (Real.sqrt (F x) + Real.sqrt (F y))
      ≤ (LF * δ) / (Real.sqrt (F x) + Real.sqrt (F y)) :=
        div_le_div_of_nonneg_right (hF.2 x y hx hy δ hδ) (by linarith)
    _ ≤ (LF * δ) / 2 := by
        have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hδ 0)
        exact div_le_div_of_nonneg_left (mul_nonneg hF.1 hδ0) (by norm_num) hsum_ge2
    _ = (LF / 2) * δ := by ring

lemma lip_weaken {d : ℕ} {F : (Fin (d + 1) → ℝ) → ℝ} {L₁ L₂ : ℝ}
    (hF : IsLipSimplex d F L₁) (hle : L₁ ≤ L₂) : IsLipSimplex d F L₂ := by
  refine ⟨le_trans hF.1 hle, fun x y hx hy δ hδ => ?_⟩
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hδ 0)
  exact le_trans (hF.2 x y hx hy δ hδ) (mul_le_mul_of_nonneg_right hle hδ0)

/-- **Approximate Fixed-Point Theorem for the Joint Reweighting Map (§4.5)**: for any `η > 0`,
there exists an admissible `(m, f) ∈ InPolytope WG z h` whose image `(m⁺, f⁺)` under `(3)`
deviates by at most `η` in every coordinate. -/
theorem exists_approx_fixed_point_jointMap {n r : ℕ} (hn : 0 < n) {b d z h η : ℝ}
    (hC : StepCert r b d z h) (hη : 0 < η)
    (WG : WeightedGraph (Fin n)) (hdef : HasDeficitAtMost WG d)
    (hexc : ∑ i : Fin n, WG.μ i * (d - ∑ j : Fin n, WG.μ j * (1 - WG.W i j)) ≤
      ((r : ℝ) - 1) * d ^ 2 / 4) :
    ∃ (m : Fin n → ℝ) (f : Fin n → Fin n → ℝ),
      InPolytope WG z h m f ∧
      (∀ i, |jointMPlus WG r d h m f i - m i| ≤ η) ∧
      (∀ i j, |jointFPlus WG r d h m f i j - f i j| ≤ η) := by
  -- Dimension l = n + n * n; coordinates: 0 = slack, 1..n = (1-m_i)/l, n+1..n+n^2 = f_{ij}/l
  let l : ℕ := n + n * n
  have hl_pos : 0 < l := by positivity
  have hlR : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl_pos
  let idxM : Fin n → Fin (l + 1) := fun i => ⟨1 + i.1, by omega⟩
  let idxF : Fin n → Fin n → Fin (l + 1) := fun i j => ⟨1 + n + i.1 * n + j.1, by
    have hi := i.2; have hj := j.2
    have hmul : i.1 * n + j.1 < n * n := by
      have h1 : i.1 * n + n ≤ n * n := by
        have : (i.1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi)
        linarith
      omega
    omega⟩
  -- Retraction from Δ_l to InPolytope WG z h
  let uRaw : (Fin (l + 1) → ℝ) → Fin n → ℝ := fun x i => min 1 ((l : ℝ) * x (idxM i))
  let gSym : (Fin (l + 1) → ℝ) → Fin n → Fin n → ℝ := fun x i j =>
    (min 1 ((l : ℝ) * x (idxF i j)) + min 1 ((l : ℝ) * x (idxF j i))) / 2
  let scaleM : (Fin (l + 1) → ℝ) → ℝ := fun x =>
    max 1 ((∑ i : Fin n, WG.μ i * uRaw x i) / z)
  let scaleF : (Fin (l + 1) → ℝ) → ℝ := fun x =>
    max 1 ((Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun i => (∑ j : Fin n, WG.μ j * WG.W i j * gSym x i j) / h))
  let retM : (Fin (l + 1) → ℝ) → Fin n → ℝ := fun x i => 1 - uRaw x i / scaleM x
  let retF : (Fin (l + 1) → ℝ) → Fin n → Fin n → ℝ := fun x i j => gSym x i j / scaleF x
  have hret_poly : ∀ x, InStdSimplex l x → InPolytope WG z h (retM x) (retF x) := by
    intro x hx
    have hu_bd : ∀ i, 0 ≤ uRaw x i ∧ uRaw x i ≤ 1 := fun i =>
      ⟨le_min (by norm_num) (mul_nonneg (le_of_lt hlR) (hx.1 _)), min_le_left _ _⟩
    have hg_bd : ∀ i j, 0 ≤ gSym x i j ∧ gSym x i j ≤ 1 := fun i j => by
      have h1 : 0 ≤ min 1 ((l : ℝ) * x (idxF i j)) ∧ min 1 ((l : ℝ) * x (idxF i j)) ≤ 1 :=
        ⟨le_min (by norm_num) (mul_nonneg (le_of_lt hlR) (hx.1 _)), min_le_left _ _⟩
      have h2 : 0 ≤ min 1 ((l : ℝ) * x (idxF j i)) ∧ min 1 ((l : ℝ) * x (idxF j i)) ≤ 1 :=
        ⟨le_min (by norm_num) (mul_nonneg (le_of_lt hlR) (hx.1 _)), min_le_left _ _⟩
      dsimp only [gSym]; constructor <;> linarith
    have hsM1 : 1 ≤ scaleM x := le_max_left _ _
    have hsF1 : 1 ≤ scaleF x := le_max_left _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [retM]
      have hdiv_nn : 0 ≤ uRaw x i / scaleM x := div_nonneg (hu_bd i).1 (by linarith)
      have hdiv_le1 : uRaw x i / scaleM x ≤ 1 := (div_le_one (by linarith)).mpr (le_trans (hu_bd i).2 hsM1)
      constructor <;> linarith
    · intro i j
      dsimp only [retF]
      refine ⟨div_nonneg (hg_bd i j).1 (by linarith),
        (div_le_one (by linarith)).mpr (le_trans (hg_bd i j).2 hsF1), ?_⟩
      dsimp only [gSym]; ring
    · have hsum_eq : ∑ i : Fin n, WG.μ i * (1 - retM x i) =
          (∑ i : Fin n, WG.μ i * uRaw x i) / scaleM x := by
        dsimp only [retM]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_eq, div_le_iff₀ (by linarith : 0 < scaleM x)]
      have hle : (∑ i : Fin n, WG.μ i * uRaw x i) / z ≤ scaleM x := le_max_right _ _
      have := (div_le_iff₀ hC.hz0).mp hle; linarith
    · intro i
      have hsum_eq : ∑ j : Fin n, WG.μ j * WG.W i j * retF x i j =
          (∑ j : Fin n, WG.μ j * WG.W i j * gSym x i j) / scaleF x := by
        dsimp only [retF]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum_eq, div_le_iff₀ (by linarith : 0 < scaleF x)]
      have hle1 : (∑ j : Fin n, WG.μ j * WG.W i j * gSym x i j) / h ≤
          (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            (fun i' => (∑ j : Fin n, WG.μ j * WG.W i' j * gSym x i' j) / h) :=
        Finset.le_sup' (fun i' => (∑ j : Fin n, WG.μ j * WG.W i' j * gSym x i' j) / h) (Finset.mem_univ i)
      have hle2 : (∑ j : Fin n, WG.μ j * WG.W i j * gSym x i j) / h ≤ scaleF x :=
        le_trans hle1 (le_max_right _ _)
      have := (div_le_iff₀ hC.hh0).mp hle2; linarith
  -- Encoding an element of InPolytope back into Δ_l
  let encode : (Fin n → ℝ) → (Fin n → Fin n → ℝ) → (Fin (l + 1) → ℝ) := fun m f k =>
    if hk0 : k.1 = 0 then
      1 - ((∑ i : Fin n, (1 - m i)) + ∑ i : Fin n, ∑ j : Fin n, f i j) / (l : ℝ)
    else if hkm : k.1 ≤ n then
      (1 - m ⟨k.1 - 1, by omega⟩) / (l : ℝ)
    else
      f ⟨(k.1 - 1 - n) / n, by
        have hklt := k.2
        have hsub : k.1 - 1 - n < n * n := by omega
        exact Nat.div_lt_of_lt_mul hsub⟩
        ⟨(k.1 - 1 - n) % n, Nat.mod_lt _ hn⟩ / (l : ℝ)
  have henc_M : ∀ m f (i : Fin n), encode m f (idxM i) = (1 - m i) / (l : ℝ) := by
    intro m f i
    dsimp only [encode, idxM]
    have h1 : ¬ (1 + i.1 = 0) := by omega
    have h2 : 1 + i.1 ≤ n := by omega
    simp only [h1, h2, ↓reduceDIte]
    have hidx : (⟨1 + i.1 - 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    rw [hidx]
  have henc_F : ∀ m f (i j : Fin n), encode m f (idxF i j) = f i j / (l : ℝ) := by
    intro m f i j
    dsimp only [encode, idxF]
    have h1 : ¬ (1 + n + i.1 * n + j.1 = 0) := by omega
    have h2 : ¬ (1 + n + i.1 * n + j.1 ≤ n) := by omega
    simp only [h1, h2, ↓reduceDIte]
    have hsub : 1 + n + i.1 * n + j.1 - 1 - n = j.1 + n * i.1 := by ring_nf; omega
    have hdiv : (1 + n + i.1 * n + j.1 - 1 - n) / n = i.1 := by
      rw [hsub, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.2, zero_add]
    have hmod : (1 + n + i.1 * n + j.1 - 1 - n) % n = j.1 := by
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
    congr 1
    exact congr_arg₂ f (Fin.ext hdiv) (Fin.ext hmod)
  have henc_simp : ∀ m f, InPolytope WG z h m f → InStdSimplex l (encode m f) := by
    intro m f ⟨hm_bd, hf_bd, _, _⟩
    have hsum_bd : (∑ i : Fin n, (1 - m i)) + ∑ i : Fin n, ∑ j : Fin n, f i j ≤ (l : ℝ) := by
      have h1 : ∑ i : Fin n, (1 - m i) ≤ (n : ℝ) := by
        calc ∑ i : Fin n, (1 - m i) ≤ ∑ _i : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => by linarith [(hm_bd i).1]
          _ = (n : ℝ) := by simp
      have h2 : ∑ i : Fin n, ∑ j : Fin n, f i j ≤ (n : ℝ) * (n : ℝ) := by
        calc ∑ i : Fin n, ∑ j : Fin n, f i j ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hf_bd i j).2.1
          _ = (n : ℝ) * (n : ℝ) := by simp
      dsimp only [l]; push_cast; linarith
    refine ⟨?_, ?_⟩
    · intro k
      dsimp only [encode]
      split_ifs with hk0 hkm
      · have : ((∑ i : Fin n, (1 - m i)) + ∑ i : Fin n, ∑ j : Fin n, f i j) / (l : ℝ) ≤ 1 :=
          (div_le_one hlR).mpr hsum_bd
        linarith
      · exact div_nonneg (by linarith [(hm_bd ⟨k.1 - 1, by omega⟩).2]) (le_of_lt hlR)
      · exact div_nonneg (hf_bd _ _).1 (le_of_lt hlR)
    · -- Sum of encode m f over Fin (l + 1) is 1
      have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin (l + 1)), encode m f k =
          ((∑ i : Fin n, (1 - m i)) + ∑ i : Fin n, ∑ j : Fin n, f i j) / (l : ℝ) := by
        -- Partition univ.erase 0 into image of idxM and image of idxF
        let IM : Finset (Fin (l + 1)) := Finset.univ.image idxM
        let IF : Finset (Fin (l + 1)) := (Finset.univ ×ˢ Finset.univ).image (fun p : Fin n × Fin n => idxF p.1 p.2)
        have hdisj : Disjoint IM IF := by
          rw [Finset.disjoint_left]
          intro k h1 h2
          rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨⟨a, b⟩, _, heq⟩
          have hv := congr_arg Fin.val heq
          simp only [idxM, idxF] at hv; omega
        have hunion : IM ∪ IF = Finset.univ.erase 0 := by
          ext k
          simp only [IM, IF, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_product, Finset.mem_erase]
          constructor
          · rintro (⟨i, rfl⟩ | ⟨⟨a, b⟩, rfl⟩)
            · refine ⟨fun h0 => ?_, trivial⟩
              have := congr_arg Fin.val h0; simp [idxM] at this
            · refine ⟨fun h0 => ?_, trivial⟩
              have := congr_arg Fin.val h0; simp [idxF] at this
          · rintro ⟨hk0, _⟩
            have hkpos : 1 ≤ k.1 := Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h))
            by_cases hkm : k.1 ≤ n
            · left; exact ⟨⟨k.1 - 1, by omega⟩, Fin.ext (by simp [idxM]; omega)⟩
            · right
              have hsub : k.1 - 1 - n < n * n := by have := k.2; omega
              refine ⟨(⟨(k.1 - 1 - n) / n, Nat.div_lt_of_lt_mul hsub⟩,
                       ⟨(k.1 - 1 - n) % n, Nat.mod_lt _ hn⟩), Fin.ext ?_⟩
              simp only [idxF]
              have hdm := Nat.div_add_mod (k.1 - 1 - n) n
              have : ((k.1 - 1 - n) / n) * n = n * ((k.1 - 1 - n) / n) := Nat.mul_comm _ _
              omega
        rw [← hunion, Finset.sum_union hdisj, add_div]
        congr 1
        · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congr_arg Fin.val h; simp [idxM] at this; omega))]
          simp_rw [henc_M, Finset.sum_div]
        · rw [Finset.sum_image]
          · rw [Finset.sum_product]
            simp_rw [henc_F, Finset.sum_div]
          · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
            have hv := congr_arg Fin.val h
            simp only [idxF] at hv
            have h1 : a₁.1 * n + b₁.1 = a₂.1 * n + b₂.1 := by omega
            have ha : a₁.1 = a₂.1 := by
              have hdiv1 : (a₁.1 * n + b₁.1) / n = a₁.1 := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt b₁.2, zero_add]
              have hdiv2 : (a₂.1 * n + b₂.1) / n = a₂.1 := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt b₂.2, zero_add]
              rw [← hdiv1, h1, hdiv2]
            have hb : b₁.1 = b₂.1 := by nlinarith
            exact Prod.ext (Fin.ext ha) (Fin.ext hb)
      rw [← Finset.add_sum_erase Finset.univ (encode m f) (Finset.mem_univ 0), hrest]
      simp [encode]
  -- Retraction fixes encoded polytope points identically!
  have hret_enc : ∀ m f, InPolytope WG z h m f →
      retM (encode m f) = m ∧ retF (encode m f) = f := by
    intro m f ⟨hm_bd, hf_bd, hm_mom, hf_row⟩
    have hu_eq : ∀ i, uRaw (encode m f) i = 1 - m i := fun i => by
      dsimp only [uRaw]
      rw [henc_M, mul_div_cancel₀ _ (ne_of_gt hlR)]
      exact min_eq_right (by linarith [(hm_bd i).1])
    have hg_eq : ∀ i j, gSym (encode m f) i j = f i j := fun i j => by
      dsimp only [gSym]
      rw [henc_F, henc_F, mul_div_cancel₀ _ (ne_of_gt hlR), mul_div_cancel₀ _ (ne_of_gt hlR),
          min_eq_right (hf_bd i j).2.1, min_eq_right (hf_bd j i).2.1, ← (hf_bd i j).2.2]
      ring
    have hsM_eq : scaleM (encode m f) = 1 := by
      dsimp only [scaleM]
      simp_rw [hu_eq]
      exact max_eq_left ((div_le_one hC.hz0).mpr hm_mom)
    have hsF_eq : scaleF (encode m f) = 1 := by
      dsimp only [scaleF]
      simp_rw [hg_eq]
      apply max_eq_left
      refine Finset.sup'_le _ _ fun i _ => ?_
      exact (div_le_one hC.hh0).mpr (hf_row i)
    constructor
    · funext i; dsimp only [retM]; rw [hu_eq i, hsM_eq]; ring
    · funext i j; dsimp only [retF]; rw [hg_eq i j, hsF_eq]; ring
  -- Self-map T : Δ_l → Δ_l
  let Mplus : (Fin (l + 1) → ℝ) → Fin n → ℝ := fun x => jointMPlus WG r d h (retM x) (retF x)
  let Fplus : (Fin (l + 1) → ℝ) → Fin n → Fin n → ℝ := fun x => jointFPlus WG r d h (retM x) (retF x)
  let T : (Fin (l + 1) → ℝ) → (Fin (l + 1) → ℝ) := fun x => encode (Mplus x) (Fplus x)
  have hT_maps : ∀ x, InStdSimplex l x → InStdSimplex l (T x) := fun x hx =>
    henc_simp _ _ (jointMap_mem_polytope hC WG hdef hexc (hret_poly x hx))
  -- Establish a uniform finite Lipschitz constant L for T on Δ_l
  have hT_lip_exists : ∃ L : ℝ, 0 ≤ L ∧ ∀ k : Fin (l + 1), IsLipSimplex l (fun x => T x k) L := by
    have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hC.hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    have hk_pos : (0 : ℝ) < (r : ℝ) - 2 := by linarith
    have hz0 : 0 < z := hC.hz0
    have hh0 : 0 < h := hC.hh0
    have hd0 : 0 < d := hC.hd
    have hD_pos : 0 < 1 - z - 2 * d := by
      have : 0 < 2 * h / (r : ℝ) := div_pos (by linarith) hr_pos
      linarith [hC.hs_pos]
    have hs_pos : 0 < (1 - z - 2 * d) - 2 * h / (r : ℝ) := hC.hs_pos
    -- Lipschitz of uRaw, gSym, scaleM, scaleF, retM, retF
    have hlip_uRaw : ∀ i, IsLipSimplex l (fun x => uRaw x i) (l : ℝ) := fun i => by
      have h1 := lip_const_mul (l : ℝ) (lip_coord l (idxM i))
      rw [abs_of_pos hlR, mul_one] at h1
      exact lip_min_const 1 h1
    have hlip_gSym : ∀ i j, IsLipSimplex l (fun x => gSym x i j) (l : ℝ) := fun i j => by
      have h1 := lip_min_const 1 (by simpa [abs_of_pos hlR] using lip_const_mul (l : ℝ) (lip_coord l (idxF i j)))
      have h2 := lip_min_const 1 (by simpa [abs_of_pos hlR] using lip_const_mul (l : ℝ) (lip_coord l (idxF j i)))
      have h3 := lip_const_mul (1 / 2) (lip_add h1 h2)
      have hEq : (fun x => gSym x i j) = (fun x => (1 / 2 : ℝ) * (min 1 ((l : ℝ) * x (idxF i j)) + min 1 ((l : ℝ) * x (idxF j i)))) := by
        funext x; dsimp only [gSym]; ring
      rw [hEq]
      refine lip_weaken h3 (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith)
    have hlip_sM : IsLipSimplex l scaleM ((l : ℝ) / z) := by
      have hsum := lip_sum Finset.univ (fun i x => WG.μ i * uRaw x i) (fun i => WG.μ i * (l : ℝ))
        (fun i _ => by simpa [abs_of_pos (WG.hμ_pos i)] using lip_const_mul (WG.μ i) (hlip_uRaw i))
      have hsum_eq : ∑ i : Fin n, WG.μ i * (l : ℝ) = (l : ℝ) := by
        rw [← Finset.sum_mul, WG.hμ_sum, one_mul]
      rw [hsum_eq] at hsum
      have hdiv := lip_const_mul (1 / z) hsum
      have hEq : (fun x => (∑ i : Fin n, WG.μ i * uRaw x i) / z) =
          (fun x => (1 / z) * ∑ i : Fin n, WG.μ i * uRaw x i) := by funext x; ring
      rw [← hEq, abs_of_pos (div_pos one_pos hC.hz0), one_div_mul_eq_div] at hdiv
      exact lip_max_const 1 hdiv
    have hlip_sF : IsLipSimplex l scaleF ((l : ℝ) / h) := by
      have hrow_lip : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          IsLipSimplex l (fun x => (∑ j : Fin n, WG.μ j * WG.W i j * gSym x i j) / h) ((l : ℝ) / h) := by
        intro i _
        have hsum := lip_sum Finset.univ (fun j x => (WG.μ j * WG.W i j) * gSym x i j)
          (fun j => (WG.μ j * WG.W i j) * (l : ℝ))
          (fun j _ => by
            have hnn : 0 ≤ WG.μ j * WG.W i j := mul_nonneg (le_of_lt (WG.hμ_pos j)) (WG.hW_nonneg i j)
            simpa [abs_of_nonneg hnn] using lip_const_mul (WG.μ j * WG.W i j) (hlip_gSym i j))
        have hsum_le : ∑ j : Fin n, WG.μ j * WG.W i j * (l : ℝ) ≤ (l : ℝ) := by
          rw [← Finset.sum_mul]
          calc (∑ j : Fin n, WG.μ j * WG.W i j) * (l : ℝ)
              ≤ (∑ j : Fin n, WG.μ j) * (l : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (le_of_lt (WG.hμ_pos j)) (WG.hW_le_one i j))
                  (le_of_lt hlR)
            _ = (l : ℝ) := by rw [WG.hμ_sum, one_mul]
        have hsum' := lip_weaken hsum hsum_le
        have hdiv := lip_const_mul (1 / h) hsum'
        have hEq : (fun x => (∑ j : Fin n, WG.μ j * WG.W i j * gSym x i j) / h) =
            (fun x => (1 / h) * ∑ j : Fin n, WG.μ j * WG.W i j * gSym x i j) := by funext x; ring
        rw [← hEq, abs_of_pos (div_pos one_pos hC.hh0), one_div_mul_eq_div] at hdiv
        exact hdiv
      exact lip_max_const 1 (lip_finset_sup' Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _ _ (by positivity) hrow_lip)
    let LM : ℝ := (l : ℝ) / z + (l : ℝ)
    let LF : ℝ := (l : ℝ) / h + (l : ℝ)
    have hlip_retM : ∀ i, IsLipSimplex l (fun x => retM x i) LM := fun i => by
      have hdiv := lip_div (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1)
        (hlip_uRaw i) hlip_sM
        (fun x hx => by
          rw [abs_of_nonneg (le_min (by norm_num) (mul_nonneg (le_of_lt hlR) (hx.1 _)))]
          exact min_le_left _ _)
        (fun x _ => le_max_left _ _)
      have hsub := lip_sub (lip_const l 1) hdiv
      refine lip_weaken hsub ?_; dsimp only [LM]; ring_nf; linarith
    have hlip_retF : ∀ i j, IsLipSimplex l (fun x => retF x i j) LF := fun i j => by
      have hdiv := lip_div (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1)
        (hlip_gSym i j) hlip_sF
        (fun x hx => by
          have h1 : 0 ≤ min 1 ((l : ℝ) * x (idxF i j)) ∧ min 1 ((l : ℝ) * x (idxF i j)) ≤ 1 :=
            ⟨le_min (by norm_num) (mul_nonneg (le_of_lt hlR) (hx.1 _)), min_le_left _ _⟩
          have h2 : 0 ≤ min 1 ((l : ℝ) * x (idxF j i)) ∧ min 1 ((l : ℝ) * x (idxF j i)) ≤ 1 :=
            ⟨le_min (by norm_num) (mul_nonneg (le_of_lt hlR) (hx.1 _)), min_le_left _ _⟩
          dsimp only [gSym]
          rw [abs_of_nonneg (by linarith)]; linarith)
        (fun x _ => le_max_left _ _)
      refine lip_weaken hdiv ?_; dsimp only [LF]; ring_nf; linarith
    -- Lipschitz of jointN, jointS, jointA, jointH, jointB, jointC, jointR, jointP, jointV, Mplus, Fplus
    have hlip_N : IsLipSimplex l (fun x => jointN WG (retM x)) LM := by
      have h := lip_sum Finset.univ (fun i x => WG.μ i * retM x i) (fun i => WG.μ i * LM)
        (fun i _ => by simpa [abs_of_pos (WG.hμ_pos i)] using lip_const_mul (WG.μ i) (hlip_retM i))
      have hsum : ∑ i : Fin n, WG.μ i * LM = LM := by rw [← Finset.sum_mul, WG.hμ_sum, one_mul]
      simpa [jointN, jointNu, hsum] using h
    have hlip_S : IsLipSimplex l (fun x => jointS WG r d h (retM x)) LM := by
      have h := lip_sub (lip_sub hlip_N (lip_const l (2 * d))) (lip_const l (2 * h / (r : ℝ)))
      simpa [jointS] using h
    have hlip_A : ∀ i, IsLipSimplex l (fun x => jointA WG (retM x) i) LM := fun i => by
      have h := lip_sum Finset.univ (fun k x => (WG.μ k * (1 - WG.W i k)) * retM x k)
        (fun k => (WG.μ k * (1 - WG.W i k)) * LM)
        (fun k _ => by
          have hnn : 0 ≤ WG.μ k * (1 - WG.W i k) :=
            mul_nonneg (le_of_lt (WG.hμ_pos k)) (by linarith [WG.hW_le_one i k])
          simpa [abs_of_nonneg hnn] using lip_const_mul (WG.μ k * (1 - WG.W i k)) (hlip_retM k))
      have hle : ∑ k : Fin n, WG.μ k * (1 - WG.W i k) * LM ≤ LM := by
        rw [← Finset.sum_mul]
        calc (∑ k : Fin n, WG.μ k * (1 - WG.W i k)) * LM
            ≤ (∑ k : Fin n, WG.μ k) * LM :=
              mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (le_of_lt (WG.hμ_pos k)) (by linarith [WG.hW_nonneg i k]))
                (by dsimp only [LM]; positivity)
          _ = LM := by rw [WG.hμ_sum, one_mul]
      have hEq : (fun x => jointA WG (retM x) i) = (fun x => ∑ k : Fin n, (WG.μ k * (1 - WG.W i k)) * retM x k) := by
        funext x; dsimp only [jointA, jointNu]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hEq]; exact lip_weaken h hle
    have hlip_B : ∀ i j, IsLipSimplex l (fun x => jointB WG (retM x) i j) LM := fun i j => by
      have h := lip_sum Finset.univ
        (fun k x => (WG.μ k * (1 - WG.W i k) * (1 - WG.W j k)) * retM x k)
        (fun k => (WG.μ k * (1 - WG.W i k) * (1 - WG.W j k)) * LM)
        (fun k _ => by
          have hnn : 0 ≤ WG.μ k * (1 - WG.W i k) * (1 - WG.W j k) :=
            mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos k)) (by linarith [WG.hW_le_one i k]))
              (by linarith [WG.hW_le_one j k])
          simpa [abs_of_nonneg hnn] using lip_const_mul (WG.μ k * (1 - WG.W i k) * (1 - WG.W j k)) (hlip_retM k))
      have hle : ∑ k : Fin n, WG.μ k * (1 - WG.W i k) * (1 - WG.W j k) * LM ≤ LM := by
        rw [← Finset.sum_mul]
        calc (∑ k : Fin n, WG.μ k * (1 - WG.W i k) * (1 - WG.W j k)) * LM
            ≤ (∑ k : Fin n, WG.μ k) * LM :=
              mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum fun k _ => by
                  have h1 : 0 ≤ 1 - WG.W i k := by linarith [WG.hW_le_one i k]
                  have h2 : 1 - WG.W i k ≤ 1 := by linarith [WG.hW_nonneg i k]
                  have h3 : 1 - WG.W j k ≤ 1 := by linarith [WG.hW_nonneg j k]
                  have hμ := le_of_lt (WG.hμ_pos k)
                  exact le_trans (mul_le_of_le_one_right (mul_nonneg hμ h1) h3)
                    (mul_le_of_le_one_right hμ h2))
                (by dsimp only [LM]; positivity)
          _ = LM := by rw [WG.hμ_sum, one_mul]
      have hEq : (fun x => jointB WG (retM x) i j) =
          (fun x => ∑ k : Fin n, (WG.μ k * (1 - WG.W i k) * (1 - WG.W j k)) * retM x k) := by
        funext x; dsimp only [jointB, jointNu]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hEq]; exact lip_weaken h hle
    have hlip_C : ∀ i j, IsLipSimplex l (fun x => jointC WG (retM x) i j) LM := fun i j => by
      have h := lip_sum Finset.univ
        (fun k x => (WG.μ k * WG.W i k * WG.W j k) * retM x k)
        (fun k => (WG.μ k * WG.W i k * WG.W j k) * LM)
        (fun k _ => by
          have hnn : 0 ≤ WG.μ k * WG.W i k * WG.W j k :=
            mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos k)) (WG.hW_nonneg i k)) (WG.hW_nonneg j k)
          simpa [abs_of_nonneg hnn] using lip_const_mul (WG.μ k * WG.W i k * WG.W j k) (hlip_retM k))
      have hle : ∑ k : Fin n, WG.μ k * WG.W i k * WG.W j k * LM ≤ LM := by
        rw [← Finset.sum_mul]
        calc (∑ k : Fin n, WG.μ k * WG.W i k * WG.W j k) * LM
            ≤ (∑ k : Fin n, WG.μ k) * LM :=
              mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum fun k _ => by
                  have hμ := le_of_lt (WG.hμ_pos k)
                  have h1 := WG.hW_nonneg i k; have h2 := WG.hW_le_one i k
                  have h3 := WG.hW_le_one j k
                  exact le_trans (mul_le_of_le_one_right (mul_nonneg hμ h1) h3)
                    (mul_le_of_le_one_right hμ h2))
                (by dsimp only [LM]; positivity)
          _ = LM := by rw [WG.hμ_sum, one_mul]
      have hEq : (fun x => jointC WG (retM x) i j) =
          (fun x => ∑ k : Fin n, (WG.μ k * WG.W i k * WG.W j k) * retM x k) := by
        funext x; dsimp only [jointC, jointNu]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hEq]; exact lip_weaken h hle
    have hlip_mf : ∀ i k, IsLipSimplex l (fun x => retM x k * retF x i k) (LF + LM) := fun i k => by
      have h := lip_mul (hlip_retM k) (hlip_retF i k) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
        (fun x hx => by
          have hb := (hret_poly x hx).1 k; rw [abs_of_nonneg hb.1]; exact hb.2)
        (fun x hx => by
          have hb := (hret_poly x hx).2.1 i k; rw [abs_of_nonneg hb.1]; exact hb.2.1)
      simpa using h
    have hlip_H : ∀ i, IsLipSimplex l (fun x => jointH WG (retM x) (retF x) i) (LF + LM) := fun i => by
      have h := lip_sum Finset.univ
        (fun k x => (WG.μ k * WG.W i k) * (retM x k * retF x i k))
        (fun k => (WG.μ k * WG.W i k) * (LF + LM))
        (fun k _ => by
          have hnn : 0 ≤ WG.μ k * WG.W i k := mul_nonneg (le_of_lt (WG.hμ_pos k)) (WG.hW_nonneg i k)
          simpa [abs_of_nonneg hnn] using lip_const_mul (WG.μ k * WG.W i k) (hlip_mf i k))
      have hle : ∑ k : Fin n, WG.μ k * WG.W i k * (LF + LM) ≤ LF + LM := by
        rw [← Finset.sum_mul]
        calc (∑ k : Fin n, WG.μ k * WG.W i k) * (LF + LM)
            ≤ (∑ k : Fin n, WG.μ k) * (LF + LM) :=
              mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (le_of_lt (WG.hμ_pos k)) (WG.hW_le_one i k))
                (by dsimp only [LF, LM]; positivity)
          _ = LF + LM := by rw [WG.hμ_sum, one_mul]
      have hEq : (fun x => jointH WG (retM x) (retF x) i) =
          (fun x => ∑ k : Fin n, (WG.μ k * WG.W i k) * (retM x k * retF x i k)) := by
        funext x; dsimp only [jointH, jointNu]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hEq]; exact lip_weaken h hle
    have hlip_R : ∀ i j, IsLipSimplex l (fun x => jointR WG (retM x) (retF x) i j) (LF + LM) := fun i j => by
      have h := lip_sum Finset.univ
        (fun k x => (WG.μ k * WG.W i k * (1 - WG.W j k)) * (retM x k * retF x i k))
        (fun k => (WG.μ k * WG.W i k * (1 - WG.W j k)) * (LF + LM))
        (fun k _ => by
          have hnn : 0 ≤ WG.μ k * WG.W i k * (1 - WG.W j k) :=
            mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos k)) (WG.hW_nonneg i k))
              (by linarith [WG.hW_le_one j k])
          simpa [abs_of_nonneg hnn] using lip_const_mul (WG.μ k * WG.W i k * (1 - WG.W j k)) (hlip_mf i k))
      have hle : ∑ k : Fin n, WG.μ k * WG.W i k * (1 - WG.W j k) * (LF + LM) ≤ LF + LM := by
        rw [← Finset.sum_mul]
        calc (∑ k : Fin n, WG.μ k * WG.W i k * (1 - WG.W j k)) * (LF + LM)
            ≤ (∑ k : Fin n, WG.μ k) * (LF + LM) :=
              mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum fun k _ => by
                  have hμ := le_of_lt (WG.hμ_pos k)
                  have h1 := WG.hW_nonneg i k; have h2 := WG.hW_le_one i k
                  have h3 : 1 - WG.W j k ≤ 1 := by linarith [WG.hW_nonneg j k]
                  exact le_trans (mul_le_of_le_one_right (mul_nonneg hμ h1) h3)
                    (mul_le_of_le_one_right hμ h2))
                (by dsimp only [LF, LM]; positivity)
          _ = LF + LM := by rw [WG.hμ_sum, one_mul]
      have hEq : (fun x => jointR WG (retM x) (retF x) i j) =
          (fun x => ∑ k : Fin n, (WG.μ k * WG.W i k * (1 - WG.W j k)) * (retM x k * retF x i k)) := by
        funext x; dsimp only [jointR, jointNu]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hEq]; exact lip_weaken h hle
    -- Lipschitz of P, V, Mplus, Fplus
    let LP : ℝ := LM + (LF + LM) / (r : ℝ)
    have hlip_P : ∀ i, IsLipSimplex l (fun x => jointP WG r d h (retM x) (retF x) i) LP := fun i => by
      have h1 := lip_sub (lip_const l d) (hlip_A i)
      have h2 := lip_const_mul (1 / (r : ℝ)) (lip_sub (lip_const l h) (hlip_H i))
      have h3 := lip_add h1 h2
      have hEq : (fun x => jointP WG r d h (retM x) (retF x) i) =
          (fun x => (d - jointA WG (retM x) i) + (1 / (r : ℝ)) * (h - jointH WG (retM x) (retF x) i)) := by
        funext x; dsimp only [jointP]; ring
      rw [hEq]
      refine lip_weaken h3 ?_
      rw [abs_of_pos (div_pos one_pos hr_pos)]
      dsimp only [LP]; ring_nf; linarith
    -- Bounds on P, S, V, C on Δ_l
    set s := (1 - z - 2 * d) - 2 * h / (r : ℝ)
    set D := 1 - z - 2 * d
    set A := d + h / (r : ℝ)
    have hA_nn : 0 ≤ A := by dsimp only [A]; linarith [hC.hd, div_pos hC.hh0 hr_pos]
    have hS_ge_s : ∀ x, InStdSimplex l x → s ≤ jointS WG r d h (retM x) := fun x hx => by
      have hpoly := hret_poly x hx
      have hN : 1 - z ≤ jointN WG (retM x) := by
        have : 1 - jointN WG (retM x) = ∑ i : Fin n, WG.μ i * (1 - retM x i) := by
          calc 1 - jointN WG (retM x) = (∑ i : Fin n, WG.μ i) - ∑ i : Fin n, WG.μ i * retM x i := by
                rw [WG.hμ_sum]; rfl
            _ = ∑ i : Fin n, (WG.μ i - WG.μ i * retM x i) := (Finset.sum_sub_distrib _ _).symm
            _ = ∑ i : Fin n, WG.μ i * (1 - retM x i) := Finset.sum_congr rfl fun i _ => by ring
        linarith [hpoly.2.2.1]
      dsimp only [jointS, s]; linarith
    have hP_bd : ∀ x, InStdSimplex l x → ∀ i,
        0 ≤ jointP WG r d h (retM x) (retF x) i ∧ jointP WG r d h (retM x) (retF x) i ≤ A := by
      intro x hx i
      have hpoly := hret_poly x hx
      have ha_le : jointA WG (retM x) i ≤ d := by
        calc jointA WG (retM x) i ≤ ∑ k : Fin n, WG.μ k * (1 - WG.W i k) :=
              Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_right
                  (mul_le_of_le_one_right (le_of_lt (WG.hμ_pos k)) (hpoly.1 k).2)
                  (by linarith [WG.hW_le_one i k])
          _ ≤ d := hdef i
      have ha_nn : 0 ≤ jointA WG (retM x) i :=
        Finset.sum_nonneg fun k _ =>
          mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos k)) (hpoly.1 k).1) (by linarith [WG.hW_le_one i k])
      have hH_le : jointH WG (retM x) (retF x) i ≤ h := by
        calc jointH WG (retM x) (retF x) i ≤ ∑ k : Fin n, WG.μ k * WG.W i k * retF x i k :=
              Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_of_le_one_right (le_of_lt (WG.hμ_pos k)) (hpoly.1 k).2)
                    (WG.hW_nonneg i k))
                  (hpoly.2.1 i k).1
          _ ≤ h := hpoly.2.2.2 i
      have hH_nn : 0 ≤ jointH WG (retM x) (retF x) i :=
        Finset.sum_nonneg fun k _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos k)) (hpoly.1 k).1) (WG.hW_nonneg i k))
            (hpoly.2.1 i k).1
      dsimp only [jointP, A]
      constructor
      · have := div_nonneg (by linarith : 0 ≤ h - jointH WG (retM x) (retF x) i) (le_of_lt hr_pos)
        linarith
      · have := div_le_div_of_nonneg_right (by linarith : h - jointH WG (retM x) (retF x) i ≤ h) (le_of_lt hr_pos)
        linarith
    have hC_ge_D : ∀ x, InStdSimplex l x → ∀ i j, D ≤ jointC WG (retM x) i j := by
      intro x hx i j
      have hpoly := hret_poly x hx
      have hN : 1 - z ≤ jointN WG (retM x) := by
        have : 1 - jointN WG (retM x) = ∑ k : Fin n, WG.μ k * (1 - retM x k) := by
          calc 1 - jointN WG (retM x) = (∑ k : Fin n, WG.μ k) - ∑ k : Fin n, WG.μ k * retM x k := by
                rw [WG.hμ_sum]; rfl
            _ = ∑ k : Fin n, (WG.μ k - WG.μ k * retM x k) := (Finset.sum_sub_distrib _ _).symm
            _ = ∑ k : Fin n, WG.μ k * (1 - retM x k) := Finset.sum_congr rfl fun k _ => by ring
        linarith [hpoly.2.2.1]
      have ha_le : ∀ u, jointA WG (retM x) u ≤ d := fun u =>
        le_trans (Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (le_of_lt (WG.hμ_pos k)) (hpoly.1 k).2)
            (by linarith [WG.hW_le_one u k])) (hdef u)
      have hB_nn : 0 ≤ jointB WG (retM x) i j :=
        Finset.sum_nonneg fun k _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos k)) (hpoly.1 k).1)
            (by linarith [WG.hW_le_one i k])) (by linarith [WG.hW_le_one j k])
      rw [jointC_identity]; dsimp only [D]; linarith [ha_le i, ha_le j]
    -- Lipschitz of jointV and Mplus
    let Lratio : ℝ := (2 * A) * (LM / s ^ 2) + (1 / s) * (2 * LP)
    have hlip_arg : ∀ i, IsLipSimplex l
        (fun x => 1 + 2 * jointP WG r d h (retM x) (retF x) i / jointS WG r d h (retM x)) Lratio := by
      intro i
      have h2P := lip_const_mul (2 : ℝ) (hlip_P i)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2P
      have hdiv := lip_div hs_pos (by linarith : 0 ≤ 2 * A) h2P hlip_S
        (fun x hx => by
          have hb := hP_bd x hx i
          rw [abs_of_nonneg (by linarith)]; linarith)
        hS_ge_s
      have hadd := lip_add (lip_const l 1) hdiv
      simpa [Lratio, mul_div_assoc] using hadd
    let LV : ℝ := Lratio / 2
    have hlip_V : ∀ i, IsLipSimplex l (fun x => jointV WG r d h (retM x) (retF x) i) LV := fun i => by
      have hsq := lip_sqrt_ge_one (hlip_arg i) (fun x hx => by
        have hb := hP_bd x hx i
        have hS := hS_ge_s x hx
        have : 0 ≤ 2 * jointP WG r d h (retM x) (retF x) i / jointS WG r d h (retM x) :=
          div_nonneg (by linarith) (le_of_lt (lt_of_lt_of_le hs_pos hS))
        linarith)
      simpa [jointV, LV] using lip_sub hsq (lip_const l 1)
    have hlip_Mplus : ∀ i, IsLipSimplex l (fun x => Mplus x i) LV := fun i => by
      have h1V := lip_add (lip_const l 1) (hlip_V i)
      have hinv := lip_inv (by norm_num : (0 : ℝ) < 1) h1V (fun x hx => by
        have hb := hP_bd x hx i; have hS := hS_ge_s x hx
        have hge1 : 1 ≤ 1 + 2 * jointP WG r d h (retM x) (retF x) i / jointS WG r d h (retM x) := by
          have hnum : 0 ≤ 2 * jointP WG r d h (retM x) (retF x) i := by linarith [hb.1]
          have := div_nonneg hnum (le_of_lt (lt_of_lt_of_le hs_pos hS)); linarith
        have hsq1 : 1 ≤ Real.sqrt (1 + 2 * jointP WG r d h (retM x) (retF x) i / jointS WG r d h (retM x)) := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (1 + 2 * jointP WG r d h (retM x) (retF x) i / jointS WG r d h (retM x)) :=
              Real.sqrt_le_sqrt hge1
        dsimp only [jointV]; linarith)
      simpa [Mplus, jointMPlus] using hinv
    -- Bound on V and Lipschitz of Fplus
    let MV : ℝ := Real.sqrt (1 + 2 * A / s)
    have hV_bd : ∀ x, InStdSimplex l x → ∀ i, |jointV WG r d h (retM x) (retF x) i| ≤ MV := by
      intro x hx i
      have hb := hP_bd x hx i; have hS := hS_ge_s x hx
      have harg_le : 1 + 2 * jointP WG r d h (retM x) (retF x) i / jointS WG r d h (retM x) ≤
          1 + 2 * A / s := by
        have h1 : 2 * jointP WG r d h (retM x) (retF x) i / jointS WG r d h (retM x) ≤
            2 * A / s := by
          calc 2 * jointP WG r d h (retM x) (retF x) i / jointS WG r d h (retM x)
              ≤ 2 * A / jointS WG r d h (retM x) :=
                div_le_div_of_nonneg_right (by linarith [hb.2]) (le_of_lt (lt_of_lt_of_le hs_pos hS))
            _ ≤ 2 * A / s := div_le_div_of_nonneg_left (by linarith) hs_pos hS
        linarith
      have hge1 : 1 ≤ Real.sqrt (1 + 2 * jointP WG r d h (retM x) (retF x) i / jointS WG r d h (retM x)) := by
        have hnum : 0 ≤ 2 * jointP WG r d h (retM x) (retF x) i := by linarith [hb.1]
        have hge : 1 ≤ 1 + 2 * jointP WG r d h (retM x) (retF x) i / jointS WG r d h (retM x) := by
          linarith [div_nonneg hnum (le_of_lt (lt_of_lt_of_le hs_pos hS))]
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + 2 * jointP WG r d h (retM x) (retF x) i / jointS WG r d h (retM x)) :=
            Real.sqrt_le_sqrt hge
      dsimp only [jointV, MV]
      rw [abs_of_nonneg (by linarith)]
      have hsq_le := Real.sqrt_le_sqrt harg_le
      linarith
    have hS_bd : ∀ x, InStdSimplex l x → |jointS WG r d h (retM x)| ≤ 1 := by
      intro x hx
      have hS_pos' : 0 < jointS WG r d h (retM x) := lt_of_lt_of_le hs_pos (hS_ge_s x hx)
      have hN_le1 : jointN WG (retM x) ≤ 1 := by
        calc jointN WG (retM x) ≤ ∑ i : Fin n, WG.μ i :=
              Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (le_of_lt (WG.hμ_pos i)) ((hret_poly x hx).1 i).2
          _ = 1 := WG.hμ_sum
      rw [abs_of_pos hS_pos']
      dsimp only [jointS]
      have : 0 < 2 * d + 2 * h / (r : ℝ) := by have := hC.hd; have := hC.hh0; positivity
      linarith
    -- Lipschitz of numerator of Fplus
    let Lsq : ℝ := (2 * MV) * (LV + LV) + (2 * MV) * (LV + LV)
    let Lsv : ℝ := (1 / 2) * Lsq + (4 * MV ^ 2) * (LM / 2)
    let Lnum : ℝ := (r : ℝ) * (LM + Lsv) + (LF + LM) + (LF + LM)
    let Mnum : ℝ := (r : ℝ) * (1 + (1 / 2) * (4 * MV ^ 2)) + 2
    have hMnum_nn : 0 ≤ Mnum := by positivity
    let LFplus : ℝ := Mnum * ((((r : ℝ) - 2) * LM) / (((r : ℝ) - 2) * D) ^ 2) +
        (1 / (((r : ℝ) - 2) * D)) * Lnum
    have hlip_Fplus : ∀ i j, IsLipSimplex l (fun x => Fplus x i j) LFplus := by
      intro i j
      have hdiffV := lip_sub (hlip_V i) (hlip_V j)
      have hdiffV_bd : ∀ x, InStdSimplex l x →
          |jointV WG r d h (retM x) (retF x) i - jointV WG r d h (retM x) (retF x) j| ≤ 2 * MV := by
        intro x hx
        have h1 := hV_bd x hx i; have h2 := hV_bd x hx j
        have := abs_sub (jointV WG r d h (retM x) (retF x) i) (jointV WG r d h (retM x) (retF x) j)
        linarith
      have hMV_nn : 0 ≤ MV := Real.sqrt_nonneg _
      have hsqV : IsLipSimplex l
          (fun x => (jointV WG r d h (retM x) (retF x) i - jointV WG r d h (retM x) (retF x) j) ^ 2) Lsq := by
        have h2MV : 0 ≤ 2 * MV := by linarith
        have h := lip_mul hdiffV hdiffV h2MV h2MV hdiffV_bd hdiffV_bd
        simpa [sq, Lsq] using h
      have hS2 : IsLipSimplex l (fun x => jointS WG r d h (retM x) / 2) (LM / 2) := by
        have hS2_lip := lip_const_mul (1 / 2 : ℝ) hlip_S
        have hEq : (fun x => jointS WG r d h (retM x) / 2) = (fun x => (1 / 2 : ℝ) * jointS WG r d h (retM x)) := by
          funext x; ring
        rw [hEq]
        refine lip_weaken hS2_lip ?_
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
      have hSV : IsLipSimplex l
          (fun x => (jointS WG r d h (retM x) / 2) *
            (jointV WG r d h (retM x) (retF x) i - jointV WG r d h (retM x) (retF x) j) ^ 2) Lsv := by
        have h := lip_mul hS2 hsqV (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity : 0 ≤ 4 * MV ^ 2)
          (fun x hx => by
            have := hS_bd x hx
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
          (fun x hx => by
            have h1 := hdiffV_bd x hx
            rw [abs_of_nonneg (sq_nonneg _)]
            have h2 : |jointV WG r d h (retM x) (retF x) i - jointV WG r d h (retM x) (retF x) j| ^ 2 ≤
                (2 * MV) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            rw [sq_abs] at h2
            linarith [show (2 * MV) ^ 2 = 4 * MV ^ 2 by ring])
        simpa [Lsv] using h
      have hnum_lip : IsLipSimplex l
          (fun x => (r : ℝ) * (jointB WG (retM x) i j +
              (jointS WG r d h (retM x) / 2) *
                (jointV WG r d h (retM x) (retF x) i - jointV WG r d h (retM x) (retF x) j) ^ 2) +
            jointR WG (retM x) (retF x) i j + jointR WG (retM x) (retF x) j i) Lnum := by
        have h1 := lip_const_mul (r : ℝ) (lip_add (hlip_B i j) hSV)
        rw [abs_of_pos hr_pos] at h1
        exact lip_add (lip_add h1 (hlip_R i j)) (hlip_R j i)
      have hnum_bd : ∀ x, InStdSimplex l x →
          |(r : ℝ) * (jointB WG (retM x) i j +
              (jointS WG r d h (retM x) / 2) *
                (jointV WG r d h (retM x) (retF x) i - jointV WG r d h (retM x) (retF x) j) ^ 2) +
            jointR WG (retM x) (retF x) i j + jointR WG (retM x) (retF x) j i| ≤ Mnum := by
        intro x hx
        have hpoly := hret_poly x hx
        have hB0 : 0 ≤ jointB WG (retM x) i j :=
          Finset.sum_nonneg fun k _ =>
            mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos k)) (hpoly.1 k).1)
              (by linarith [WG.hW_le_one i k])) (by linarith [WG.hW_le_one j k])
        have hB1 : jointB WG (retM x) i j ≤ 1 := by
          calc jointB WG (retM x) i j ≤ ∑ k : Fin n, WG.μ k :=
                Finset.sum_le_sum fun k _ => by
                  have hμ := le_of_lt (WG.hμ_pos k)
                  have hm := hpoly.1 k
                  have h1 : 0 ≤ 1 - WG.W i k := by linarith [WG.hW_le_one i k]
                  have h2 : 1 - WG.W i k ≤ 1 := by linarith [WG.hW_nonneg i k]
                  have h3 : 1 - WG.W j k ≤ 1 := by linarith [WG.hW_nonneg j k]
                  have hp1 : WG.μ k * retM x k ≤ WG.μ k := mul_le_of_le_one_right hμ hm.2
                  have hp2 : WG.μ k * retM x k * (1 - WG.W i k) ≤ WG.μ k :=
                    le_trans (mul_le_of_le_one_right (mul_nonneg hμ hm.1) h2) hp1
                  exact le_trans (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hμ hm.1) h1) h3) hp2
            _ = 1 := WG.hμ_sum
        have hR0 : ∀ u v, 0 ≤ jointR WG (retM x) (retF x) u v := fun u v =>
          Finset.sum_nonneg fun k _ =>
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos k)) (hpoly.1 k).1)
              (WG.hW_nonneg u k)) (hpoly.2.1 u k).1) (by linarith [WG.hW_le_one v k])
        have hR1 : ∀ u v, jointR WG (retM x) (retF x) u v ≤ 1 := fun u v => by
          calc jointR WG (retM x) (retF x) u v ≤ ∑ k : Fin n, WG.μ k :=
                Finset.sum_le_sum fun k _ => by
                  have hμ := le_of_lt (WG.hμ_pos k)
                  have hm := hpoly.1 k; have hf := hpoly.2.1 u k
                  have hW1 := WG.hW_nonneg u k; have hW2 := WG.hW_le_one u k
                  have hW3 : 1 - WG.W v k ≤ 1 := by linarith [WG.hW_nonneg v k]
                  have hprod1 : WG.μ k * retM x k ≤ WG.μ k := mul_le_of_le_one_right hμ hm.2
                  have hprod2 : WG.μ k * retM x k * WG.W u k ≤ WG.μ k :=
                    le_trans (mul_le_of_le_one_right (mul_nonneg hμ hm.1) hW2) hprod1
                  have hprod3 : WG.μ k * retM x k * WG.W u k * retF x u k ≤ WG.μ k :=
                    le_trans (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hμ hm.1) hW1) hf.2.1) hprod2
                  exact le_trans (mul_le_of_le_one_right
                    (mul_nonneg (mul_nonneg (mul_nonneg hμ hm.1) hW1) hf.1) hW3) hprod3
            _ = 1 := WG.hμ_sum
        have hSpos' : 0 ≤ jointS WG r d h (retM x) := le_of_lt (lt_of_lt_of_le hs_pos (hS_ge_s x hx))
        have hSle1' : jointS WG r d h (retM x) ≤ 1 := (abs_le.mp (hS_bd x hx)).2
        have hVsq : (jointV WG r d h (retM x) (retF x) i - jointV WG r d h (retM x) (retF x) j) ^ 2 ≤
            4 * MV ^ 2 := by
          have h1 := hdiffV_bd x hx
          have h2 : |jointV WG r d h (retM x) (retF x) i - jointV WG r d h (retM x) (retF x) j| ^ 2 ≤
              (2 * MV) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs] at h2
          linarith [show (2 * MV) ^ 2 = 4 * MV ^ 2 by ring]
        have hSV_nn : 0 ≤ (jointS WG r d h (retM x) / 2) *
            (jointV WG r d h (retM x) (retF x) i - jointV WG r d h (retM x) (retF x) j) ^ 2 :=
          mul_nonneg (by linarith) (sq_nonneg _)
        have hSV_le : (jointS WG r d h (retM x) / 2) *
            (jointV WG r d h (retM x) (retF x) i - jointV WG r d h (retM x) (retF x) j) ^ 2 ≤
            (1 / 2) * (4 * MV ^ 2) :=
          mul_le_mul (by linarith) hVsq (sq_nonneg _) (by norm_num)
        rw [abs_of_nonneg (by nlinarith [hR0 i j, hR0 j i])]
        dsimp only [Mnum]
        nlinarith [hR1 i j, hR1 j i]
      have hden_lip : IsLipSimplex l (fun x => ((r : ℝ) - 2) * jointC WG (retM x) i j)
          (((r : ℝ) - 2) * LM) := by
        simpa [abs_of_pos hk_pos] using lip_const_mul ((r : ℝ) - 2) (hlip_C i j)
      have hden_ge : ∀ x, InStdSimplex l x → ((r : ℝ) - 2) * D ≤ ((r : ℝ) - 2) * jointC WG (retM x) i j :=
        fun x hx => mul_le_mul_of_nonneg_left (hC_ge_D x hx i j) (le_of_lt hk_pos)
      exact lip_div (mul_pos hk_pos hD_pos) hMnum_nn hnum_lip hden_lip hnum_bd hden_ge
    -- Combine into a uniform Lipschitz constant for all coordinates of T
    let Lmax : ℝ := max LV LFplus
    have hLmax_nn : 0 ≤ Lmax := le_trans (hlip_Mplus ⟨0, hn⟩).1 (le_max_left _ _)
    refine ⟨Lmax, hLmax_nn, fun k => ?_⟩
    dsimp only [T, encode]
    split_ifs with hk0 hkm
    · -- Slack coordinate k = 0: 1 - (∑ (1 - Mplus i) + ∑∑ Fplus i j) / l
      have hsumM := lip_sum Finset.univ (fun i x => 1 - Mplus x i) (fun _ => Lmax)
        (fun i _ => lip_weaken (by simpa using lip_sub (lip_const l 1) (hlip_Mplus i)) (le_max_left _ _))
      have hsumF := lip_sum Finset.univ (fun i x => ∑ j : Fin n, Fplus x i j) (fun _ => (n : ℝ) * Lmax)
        (fun i _ => by
          have h := lip_sum Finset.univ (fun j x => Fplus x i j) (fun _ => Lmax)
            (fun j _ => lip_weaken (hlip_Fplus i j) (le_max_right _ _))
          simpa using h)
      have htot := lip_add hsumM hsumF
      have htot_eq : (∑ _i : Fin n, Lmax) + (∑ _i : Fin n, (n : ℝ) * Lmax) = (l : ℝ) * Lmax := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, l]
        push_cast; ring
      rw [htot_eq] at htot
      have hdiv := lip_const_mul (1 / (l : ℝ)) htot
      have hsub := lip_sub (lip_const l 1) hdiv
      have hEq : (fun x => 1 - ((∑ i : Fin n, (1 - Mplus x i)) + ∑ i : Fin n, ∑ j : Fin n, Fplus x i j) / (l : ℝ)) =
          (fun x => 1 - (1 / (l : ℝ)) * ((∑ i : Fin n, (1 - Mplus x i)) + ∑ i : Fin n, ∑ j : Fin n, Fplus x i j)) := by
        funext x; ring
      rw [hEq]
      refine lip_weaken hsub ?_
      rw [abs_of_pos (div_pos one_pos hlR)]
      have : (1 / (l : ℝ)) * ((l : ℝ) * Lmax) = Lmax := by field_simp [ne_of_gt hlR]
      linarith
    · have h1 := lip_const_mul (1 / (l : ℝ)) (lip_sub (lip_const l 1) (hlip_Mplus ⟨k.1 - 1, by omega⟩))
      have hEq : (fun x => (1 - Mplus x ⟨k.1 - 1, by omega⟩) / (l : ℝ)) =
          (fun x => (1 / (l : ℝ)) * (1 - Mplus x ⟨k.1 - 1, by omega⟩)) := by funext x; ring
      rw [hEq]
      refine lip_weaken h1 ?_
      rw [abs_of_pos (div_pos one_pos hlR), zero_add]
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_pos
      have h1div : (1 / (l : ℝ)) * LV ≤ LV := by
        have := div_le_self (hlip_Mplus ⟨0, hn⟩).1 hl1
        linarith [show (1 / (l : ℝ)) * LV = LV / (l : ℝ) by ring]
      exact le_trans h1div (le_max_left _ _)
    · let iF : Fin n := ⟨(k.1 - 1 - n) / n, Nat.div_lt_of_lt_mul (by have := k.2; omega)⟩
      let jF : Fin n := ⟨(k.1 - 1 - n) % n, Nat.mod_lt _ hn⟩
      have h1 := lip_const_mul (1 / (l : ℝ)) (hlip_Fplus iF jF)
      have hEq : (fun x => Fplus x iF jF / (l : ℝ)) = (fun x => (1 / (l : ℝ)) * Fplus x iF jF) := by
        funext x; ring
      rw [hEq]
      refine lip_weaken h1 ?_
      rw [abs_of_pos (div_pos one_pos hlR)]
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_pos
      have h1div : (1 / (l : ℝ)) * LFplus ≤ LFplus := by
        have := div_le_self (hlip_Fplus ⟨0, hn⟩ ⟨0, hn⟩).1 hl1
        linarith [show (1 / (l : ℝ)) * LFplus = LFplus / (l : ℝ) by ring]
      exact le_trans h1div (le_max_right _ _)
  rcases hT_lip_exists with ⟨L, hL_nn, hT_lip_k⟩
  -- Apply our self-contained Sperner approximate fixed-point theorem on Δ_l!
  let ε : ℝ := η / ((l : ℝ) * (L + 1))
  have hε_pos : 0 < ε := div_pos hη (mul_pos hlR (by linarith))
  rcases simplex_approx_fixed_point l hL_nn hε_pos T hT_maps
      (fun x y hx hy δ hδ i => (hT_lip_k i).2 x y hx hy δ hδ) with
    ⟨x, hx_simp, hx_approx⟩
  -- Take y = T x ∈ Δ_l (which encodes an admissible (m, f) = (Mplus x, Fplus x) ∈ InPolytope!)
  let m : Fin n → ℝ := Mplus x
  let f : Fin n → Fin n → ℝ := Fplus x
  have hmf_poly : InPolytope WG z h m f := jointMap_mem_polytope hC WG hdef hexc (hret_poly x hx_simp)
  have hTy_simp : InStdSimplex l (T x) := hT_maps x hx_simp
  have hret_Tx : retM (T x) = m ∧ retF (T x) = f := hret_enc m f hmf_poly
  have hTT_eq : T (T x) = encode (jointMPlus WG r d h m f) (jointFPlus WG r d h m f) := by
    dsimp only [T, Mplus, Fplus]
    rw [hret_Tx.1, hret_Tx.2]
  have hTT_close : ∀ k : Fin (l + 1), |T (T x) k - T x k| ≤ L * ε :=
    fun k => (hT_lip_k k).2 (T x) x hTy_simp hx_simp ε hx_approx
  refine ⟨m, f, hmf_poly, ?_, ?_⟩
  · intro i
    have h1 := hTT_close (idxM i)
    rw [hTT_eq, henc_M] at h1
    have h2 : T x (idxM i) = (1 - m i) / (l : ℝ) := henc_M m f i
    rw [h2] at h1
    have hdiff : (1 - jointMPlus WG r d h m f i) / (l : ℝ) - (1 - m i) / (l : ℝ) =
        -(jointMPlus WG r d h m f i - m i) / (l : ℝ) := by ring
    rw [hdiff, abs_div, abs_neg, abs_of_pos hlR] at h1
    have hmul : |jointMPlus WG r d h m f i - m i| ≤ (l : ℝ) * (L * ε) :=
      (div_le_iff₀ hlR).mp h1 |>.trans_eq (by ring)
    have hle : (l : ℝ) * (L * ε) ≤ η := by
      dsimp only [ε]
      have hne1 : (l : ℝ) ≠ 0 := ne_of_gt hlR
      have hne2 : L + 1 ≠ 0 := by linarith
      have hcalc : (l : ℝ) * (L * (η / ((l : ℝ) * (L + 1)))) = η * (L / (L + 1)) := by
        field_simp [hne1, hne2]
      rw [hcalc]
      have hfrac : L / (L + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
    exact le_trans hmul hle
  · intro i j
    have h1 := hTT_close (idxF i j)
    rw [hTT_eq, henc_F] at h1
    have h2 : T x (idxF i j) = f i j / (l : ℝ) := henc_F m f i j
    rw [h2] at h1
    have hdiff : jointFPlus WG r d h m f i j / (l : ℝ) - f i j / (l : ℝ) =
        (jointFPlus WG r d h m f i j - f i j) / (l : ℝ) := by ring
    rw [hdiff, abs_div, abs_of_pos hlR] at h1
    have hmul : |jointFPlus WG r d h m f i j - f i j| ≤ (l : ℝ) * (L * ε) :=
      (div_le_iff₀ hlR).mp h1 |>.trans_eq (by ring)
    have hle : (l : ℝ) * (L * ε) ≤ η := by
      dsimp only [ε]
      have hne1 : (l : ℝ) ≠ 0 := ne_of_gt hlR
      have hne2 : L + 1 ≠ 0 := by linarith
      have hcalc : (l : ℝ) * (L * (η / ((l : ℝ) * (L + 1)))) = η * (L / (L + 1)) := by
        field_simp [hne1, hne2]
      rw [hcalc]
      have hfrac : L / (L + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
    exact le_trans hmul hle

end ApproxFixedPointJoint

/-! ### 4. Section 4.4–4.5: Exact Cancellation `(5)` and Inductive Transfer `P_{r-1}(b) → P_r(d)` -/

section StepTransfer

/-- Exact cancellation identity `(5)` evaluated at `(m⁺, f⁺)` in the outer product and
`C_{ij}(1 - f⁺_{ij})`: equals `r * S / (r - 2)` identically for every pair `i, j`. -/
lemma cancellation_identity_exact {n r : ℕ} {d h : ℝ} (hr : 4 ≤ r)
    (WG : WeightedGraph (Fin n)) (m : Fin n → ℝ) (f : Fin n → Fin n → ℝ)
    (hS_pos : 0 < jointS WG r d h m)
    (hP_nn : ∀ i, 0 ≤ jointP WG r d h m f i)
    (hC_pos : ∀ i j, 0 < jointC WG m i j) (i j : Fin n) :
    jointMPlus WG r d h m f i * jointMPlus WG r d h m f j *
      (jointC WG m i j * (1 - jointFPlus WG r d h m f i j) +
        (2 * jointC WG m i j - jointH WG m f i - jointH WG m f j +
          jointR WG m f i j + jointR WG m f j i) / ((r : ℝ) - 2)) =
    (r : ℝ) * jointS WG r d h m / ((r : ℝ) - 2) := by
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_ne : (r : ℝ) ≠ 0 := by linarith
  have hk_ne : (r : ℝ) - 2 ≠ 0 := by linarith
  have hS_ne : jointS WG r d h m ≠ 0 := ne_of_gt hS_pos
  have hC_ne : jointC WG m i j ≠ 0 := ne_of_gt (hC_pos i j)
  set xi := 1 + jointV WG r d h m f i
  set xj := 1 + jointV WG r d h m f j
  have hxi_sq : xi ^ 2 = (jointN WG m - 2 * jointA WG m i - 2 * jointH WG m f i / (r : ℝ)) /
      jointS WG r d h m := by
    dsimp only [xi, jointV]
    have harg : 0 ≤ 1 + 2 * jointP WG r d h m f i / jointS WG r d h m := by
      have := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hP_nn i)) (le_of_lt hS_pos)
      linarith
    have hsimpl : 1 + (Real.sqrt (1 + 2 * jointP WG r d h m f i / jointS WG r d h m) - 1) =
        Real.sqrt (1 + 2 * jointP WG r d h m f i / jointS WG r d h m) := by ring
    rw [hsimpl, Real.sq_sqrt harg, eq_div_iff hS_ne]
    have hmul : (1 + 2 * jointP WG r d h m f i / jointS WG r d h m) * jointS WG r d h m =
        jointS WG r d h m + 2 * jointP WG r d h m f i := by
      field_simp [hS_ne]
    rw [hmul]
    dsimp only [jointP, jointS]; ring
  have hxj_sq : xj ^ 2 = (jointN WG m - 2 * jointA WG m j - 2 * jointH WG m f j / (r : ℝ)) /
      jointS WG r d h m := by
    dsimp only [xj, jointV]
    have harg : 0 ≤ 1 + 2 * jointP WG r d h m f j / jointS WG r d h m := by
      have := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hP_nn j)) (le_of_lt hS_pos)
      linarith
    have hsimpl : 1 + (Real.sqrt (1 + 2 * jointP WG r d h m f j / jointS WG r d h m) - 1) =
        Real.sqrt (1 + 2 * jointP WG r d h m f j / jointS WG r d h m) := by ring
    rw [hsimpl, Real.sq_sqrt harg, eq_div_iff hS_ne]
    have hmul : (1 + 2 * jointP WG r d h m f j / jointS WG r d h m) * jointS WG r d h m =
        jointS WG r d h m + 2 * jointP WG r d h m f j := by
      field_simp [hS_ne]
    rw [hmul]
    dsimp only [jointP, jointS]; ring
  have hxi_pos : 0 < xi := by
    dsimp only [xi, jointV]
    have harg : 1 ≤ 1 + 2 * jointP WG r d h m f i / jointS WG r d h m := by
      have := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hP_nn i)) (le_of_lt hS_pos)
      linarith
    have : 1 ≤ Real.sqrt (1 + 2 * jointP WG r d h m f i / jointS WG r d h m) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + 2 * jointP WG r d h m f i / jointS WG r d h m) := Real.sqrt_le_sqrt harg
    linarith
  have hxj_pos : 0 < xj := by
    dsimp only [xj, jointV]
    have harg : 1 ≤ 1 + 2 * jointP WG r d h m f j / jointS WG r d h m := by
      have := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hP_nn j)) (le_of_lt hS_pos)
      linarith
    have : 1 ≤ Real.sqrt (1 + 2 * jointP WG r d h m f j / jointS WG r d h m) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + 2 * jointP WG r d h m f j / jointS WG r d h m) := Real.sqrt_le_sqrt harg
    linarith
  have hCi : jointC WG m i j = jointN WG m - jointA WG m i - jointA WG m j + jointB WG m i j :=
    jointC_identity WG m i j
  have hv_diff : jointV WG r d h m f i - jointV WG r d h m f j = xi - xj := by
    dsimp only [xi, xj]; ring
  have hbracket :
      jointC WG m i j * (1 - jointFPlus WG r d h m f i j) +
        (2 * jointC WG m i j - jointH WG m f i - jointH WG m f j +
          jointR WG m f i j + jointR WG m f j i) / ((r : ℝ) - 2) =
      (r : ℝ) * jointS WG r d h m * (xi * xj) / ((r : ℝ) - 2) := by
    dsimp only [jointFPlus]
    rw [hv_diff]
    have h1 : jointC WG m i j * (1 - ((r : ℝ) * (jointB WG m i j + (jointS WG r d h m / 2) * (xi - xj) ^ 2) +
          jointR WG m f i j + jointR WG m f j i) / (((r : ℝ) - 2) * jointC WG m i j)) +
        (2 * jointC WG m i j - jointH WG m f i - jointH WG m f j +
          jointR WG m f i j + jointR WG m f j i) / ((r : ℝ) - 2) =
        ((r : ℝ) * (jointC WG m i j - jointB WG m i j) - jointH WG m f i - jointH WG m f j -
          (r : ℝ) * (jointS WG r d h m / 2) * (xi - xj) ^ 2) / ((r : ℝ) - 2) := by
      field_simp [hk_ne, hC_ne]; ring
    rw [h1, hCi]
    have h2 : (r : ℝ) * (jointN WG m - jointA WG m i - jointA WG m j + jointB WG m i j - jointB WG m i j) -
        jointH WG m f i - jointH WG m f j =
        (r : ℝ) * (jointS WG r d h m / 2) * (xi ^ 2 + xj ^ 2) := by
      rw [hxi_sq, hxj_sq]
      field_simp [hS_ne, hr_ne]; ring
    rw [h2]
    ring
  rw [hbracket]
  change (1 / xi) * (1 / xj) * ((r : ℝ) * jointS WG r d h m * (xi * xj) / ((r : ℝ) - 2)) = _
  field_simp [ne_of_gt hxi_pos, ne_of_gt hxj_pos, hk_ne]

set_option maxHeartbeats 800000 in
/-- **Main Inductive Transfer Theorem (§4.2–4.5)**: if `StepCert r b d z h` holds and
`P_prop (r - 1) b` holds, then `P_prop r d` holds on all finite weighted graphs. -/
theorem step_transfer {r : ℕ} {b d z h : ℝ} (hC : StepCert r b d z h)
    (hPrev : P_prop (r - 1) b) : P_prop r d := by
  classical
  intro n WG₀ hdef₀
  by_cases hn : n = 0
  · subst hn
    exact ⟨fun _ => 0, fun _ => le_refl 0, fun _ h => absurd rfl h, fun u => Fin.elim0 u⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  -- Step 1: Peel excess cliques (§4.1) to achieve excess sum ≤ (r - 1) d^2 / 4
  rcases exists_peeled_remainder (r := r) (by have := hC.hr; omega) (le_of_lt hC.hd) WG₀ hdef₀ with
    ⟨WG, _, hdef, hlift, hexc⟩
  apply hlift
  -- Step 2: Apply finite Farkas alternative; assume towards contradiction there is a separating witness p
  rcases exists_weightedDecomp_or_farkas WG (by have := hC.hr; omega : 2 ≤ r) with
    hdec | ⟨p, hp_symm, hp_diag, hp_cl, hp_neg⟩
  · exact hdec
  · exfalso
    have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hC.hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    have hk_pos : (0 : ℝ) < (r : ℝ) - 2 := by linarith
    set s : ℝ := (1 - z - 2 * d) - 2 * h / (r : ℝ)
    set D : ℝ := 1 - z - 2 * d
    have hs_pos : 0 < s := hC.hs_pos
    have hD_pos : 0 < D := by
      have : 0 < 2 * h / (r : ℝ) := div_pos (by linarith [hC.hh0]) hr_pos
      dsimp only [s] at hs_pos; linarith
    let b₀ : ℝ := -(∑ i : Fin n, ∑ j : Fin n, WG.μ i * WG.μ j * WG.W i j * p i j)
    let B₀ : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, WG.μ i * WG.μ j * WG.W i j * |p i j|
    have hb₀_pos : 0 < b₀ := by dsimp only [b₀]; linarith
    have hB₀_pos : 0 < B₀ := by
      have : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, WG.μ i * WG.μ j * WG.W i j * |p i j| :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos i)) (le_of_lt (WG.hμ_pos j)))
            (WG.hW_nonneg i j)) (abs_nonneg _)
      dsimp only [B₀]; linarith
    -- Target accuracy η for §4.5
    let errC : ℝ := 3 + 4 / ((r : ℝ) - 2)
    have herrC_pos : 0 < errC := by positivity
    let η : ℝ := ((r : ℝ) * s / ((r : ℝ) - 2)) * b₀ / (2 * errC * B₀)
    have hη_pos : 0 < η := div_pos (mul_pos (div_pos (mul_pos hr_pos hs_pos) hk_pos) hb₀_pos)
      (mul_pos (mul_pos (by norm_num) herrC_pos) hB₀_pos)
    -- Obtain η-approximate fixed point (m, f) ∈ InPolytope WG z h via Sperner!
    rcases exists_approx_fixed_point_jointMap hn_pos hC hη_pos WG hdef hexc with
      ⟨m, f, hpoly, hm_close, hf_close⟩
    have hpoly_plus : InPolytope WG z h (jointMPlus WG r d h m f) (jointFPlus WG r d h m f) :=
      jointMap_mem_polytope hC WG hdef hexc hpoly
    rcases hpoly with ⟨hm_bd, hf_bd, hm_mom, hf_row⟩
    -- Helper bounds at (m, f)
    have hN_ge : 1 - z ≤ jointN WG m := by
      have : 1 - jointN WG m = ∑ i : Fin n, WG.μ i * (1 - m i) := by
        calc 1 - jointN WG m = (∑ i : Fin n, WG.μ i) - ∑ i : Fin n, WG.μ i * m i := by
              rw [WG.hμ_sum]; rfl
          _ = ∑ i : Fin n, (WG.μ i - WG.μ i * m i) := (Finset.sum_sub_distrib _ _).symm
          _ = ∑ i : Fin n, WG.μ i * (1 - m i) := Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hS_ge : s ≤ jointS WG r d h m := by dsimp only [jointS, s, D]; linarith
    have hS_pos : 0 < jointS WG r d h m := lt_of_lt_of_le hs_pos hS_ge
    have hnu_nn : ∀ i, 0 ≤ jointNu WG m i := fun i =>
      mul_nonneg (le_of_lt (WG.hμ_pos i)) (hm_bd i).1
    have hnu_le : ∀ i, jointNu WG m i ≤ WG.μ i := fun i =>
      mul_le_of_le_one_right (le_of_lt (WG.hμ_pos i)) (hm_bd i).2
    have ha'_le : ∀ i, jointA WG m i ≤ d := fun i =>
      le_trans (Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_right (hnu_le l) (by linarith [WG.hW_le_one i l])) (hdef i)
    have hH_le : ∀ i, jointH WG m f i ≤ h := fun i =>
      le_trans (Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hnu_le l) (WG.hW_nonneg i l)) (hf_bd i l).1) (hf_row i)
    have hP_nn : ∀ i, 0 ≤ jointP WG r d h m f i := fun i => by
      dsimp only [jointP]
      have h1 : 0 ≤ d - jointA WG m i := by linarith [ha'_le i]
      have h2 : 0 ≤ (h - jointH WG m f i) / (r : ℝ) := div_nonneg (by linarith [hH_le i]) (le_of_lt hr_pos)
      linarith
    have hC_pos : ∀ i j, 0 < jointC WG m i j := fun i j => by
      have hB0 : 0 ≤ jointB WG m i j :=
        Finset.sum_nonneg fun l _ =>
          mul_nonneg (mul_nonneg (hnu_nn l) (by linarith [WG.hW_le_one i l])) (by linarith [WG.hW_le_one j l])
      rw [jointC_identity]; linarith [hN_ge, ha'_le i, ha'_le j]
    -- Step 3: For each root w, build its link (dropping m_i = 0 and W_{wi} = 0 vertices!) and
    -- apply P_{r-1}(b) to get a nonnegative (r-1)-clique decomposition in the link of w.
    have hlink_ex : ∀ w : Fin n, ∃ g : Finset (Fin n) → ℝ,
        (∀ Q, 0 ≤ g Q) ∧
        (∀ Q, g Q ≠ 0 → IsSupportClique WG.W r Q) ∧
        (∀ i j : Fin n, i ≠ j →
          ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Fin n) => i ∈ Q ∧ j ∈ Q), g Q =
          jointNu WG m w *
            ((if i ≠ w ∧ j ≠ w then
                jointNu WG m i * jointNu WG m j * WG.W w i * WG.W w j * WG.W i j * (1 - f i j)
              else 0) +
             (if i = w then
                (1 / ((r : ℝ) - 2)) * jointNu WG m j * WG.W w j *
                  ∑ l : Fin n, jointNu WG m l * WG.W w l * WG.W j l * (1 - f j l)
              else 0) +
             (if j = w then
                (1 / ((r : ℝ) - 2)) * jointNu WG m i * WG.W w i *
                  ∑ l : Fin n, jointNu WG m l * WG.W w l * WG.W i l * (1 - f i l)
              else 0))) := by
      intro w
      by_cases hmw0 : m w = 0
      · refine ⟨fun _ => 0, fun _ => le_refl 0, fun _ h => absurd rfl h, fun i j _ => ?_⟩
        simp [jointNu, hmw0]
      · have hmw_pos : 0 < m w := lt_of_le_of_ne (hm_bd w).1 (Ne.symm hmw0)
        -- Link vertex set: strictly positive mass vertices {i : Fin n // 0 < ν_i * W_{wi}}
        let Lw := { i : Fin n // 0 < jointNu WG m i * WG.W w i }
        let Nw : ℝ := ∑ i : Fin n, jointNu WG m i * WG.W w i
        have hNw_eq : Nw = jointN WG m - jointA WG m w := by
          dsimp only [Nw, jointN, jointA]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hNw_ge : 1 - z - d ≤ Nw := by linarith [hNw_eq, hN_ge, ha'_le w]
        have hNw_pos : 0 < Nw := by linarith [hD_pos, hC.hd]
        have hsum_Lw : ∀ φ : Fin n → ℝ, ∑ i : Lw, φ i.1 =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < jointNu WG m i * WG.W w i), φ i :=
          fun φ => (Finset.sum_subtype (Finset.univ.filter (fun i : Fin n => 0 < jointNu WG m i * WG.W w i))
            (fun _ => by simp) φ).symm
        have hsum_sub : ∑ i : Lw, jointNu WG m i.1 * WG.W w i.1 = Nw := by
          dsimp only [Nw]
          rw [hsum_Lw (fun i => jointNu WG m i * WG.W w i)]
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
          exact le_antisymm hi (mul_nonneg (hnu_nn i) (WG.hW_nonneg w i))
        let WGw : WeightedGraph Lw := {
          μ := fun i => (jointNu WG m i.1 * WG.W w i.1) / Nw
          W := fun i j => WG.W i.1 j.1 * (1 - f i.1 j.1)
          hμ_pos := fun i => div_pos i.2 hNw_pos
          hμ_sum := by
            rw [← Finset.sum_div, hsum_sub, div_self (ne_of_gt hNw_pos)]
          hW_symm := fun i j => by rw [WG.hW_symm i.1 j.1, (hf_bd i.1 j.1).2.2]
          hW_diag := fun i => by rw [WG.hW_diag i.1, zero_mul]
          hW_nonneg := fun i j => mul_nonneg (WG.hW_nonneg i.1 j.1) (by linarith [(hf_bd i.1 j.1).2.1])
          hW_le_one := fun i j => by
            have h1 := WG.hW_nonneg i.1 j.1
            have h2 := WG.hW_le_one i.1 j.1
            have h3 : 1 - f i.1 j.1 ≤ 1 := by linarith [(hf_bd i.1 j.1).1]
            have h4 : 0 ≤ 1 - f i.1 j.1 := by linarith [(hf_bd i.1 j.1).2.1]
            nlinarith
        }
        have hdef_w : HasDeficitAtMost WGw b := by
          intro i
          have hsum_def : ∑ j : Lw, WGw.μ j * (1 - WGw.W i j) ≤ (d + h) / Nw := by
            have h1 : ∑ j : Lw, WGw.μ j * (1 - WGw.W i j) =
                (∑ j : Lw, (jointNu WG m j.1 * WG.W w j.1) * (1 - WG.W i.1 j.1 * (1 - f i.1 j.1))) / Nw := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun j _ => by dsimp only [WGw]; ring
            rw [h1]
            refine div_le_div_of_nonneg_right ?_ (le_of_lt hNw_pos)
            have hle_full : ∑ j : Lw, (jointNu WG m j.1 * WG.W w j.1) * (1 - WG.W i.1 j.1 * (1 - f i.1 j.1)) ≤
                ∑ j : Fin n, jointNu WG m j * ((1 - WG.W i.1 j) + WG.W i.1 j * f i.1 j) := by
              rw [hsum_Lw (fun j => (jointNu WG m j * WG.W w j) * (1 - WG.W i.1 j * (1 - f i.1 j)))]
              calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => 0 < jointNu WG m j * WG.W w j),
                      (jointNu WG m j * WG.W w j) * (1 - WG.W i.1 j * (1 - f i.1 j))
                  ≤ ∑ j : Fin n, (jointNu WG m j * WG.W w j) * (1 - WG.W i.1 j * (1 - f i.1 j)) :=
                    Finset.sum_le_univ_sum_of_nonneg fun j => by
                      have h1 := mul_nonneg (hnu_nn j) (WG.hW_nonneg w j)
                      have h2 : WG.W i.1 j * (1 - f i.1 j) ≤ 1 := by
                        have := WG.hW_nonneg i.1 j; have := WG.hW_le_one i.1 j
                        have := (hf_bd i.1 j).1; have := (hf_bd i.1 j).2.1; nlinarith
                      nlinarith
                _ ≤ ∑ j : Fin n, jointNu WG m j * ((1 - WG.W i.1 j) + WG.W i.1 j * f i.1 j) :=
                    Finset.sum_le_sum fun j _ => by
                      have h1 : 1 - WG.W i.1 j * (1 - f i.1 j) = (1 - WG.W i.1 j) + WG.W i.1 j * f i.1 j := by ring
                      rw [h1]
                      have hnn : 0 ≤ (1 - WG.W i.1 j) + WG.W i.1 j * f i.1 j :=
                        add_nonneg (by linarith [WG.hW_le_one i.1 j])
                          (mul_nonneg (WG.hW_nonneg i.1 j) (hf_bd i.1 j).1)
                      exact mul_le_mul_of_nonneg_right
                        (mul_le_of_le_one_right (hnu_nn j) (WG.hW_le_one w j)) hnn
            have hsum_dh : ∑ j : Fin n, jointNu WG m j * ((1 - WG.W i.1 j) + WG.W i.1 j * f i.1 j) =
                jointA WG m i.1 + jointH WG m f i.1 := by
              dsimp only [jointA, jointH]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
            linarith [hle_full, hsum_dh, ha'_le i.1, hH_le i.1]
          have hle_b : (d + h) / Nw ≤ (d + h) / (1 - z - d) :=
            div_le_div_of_nonneg_left (by linarith [hC.hd, hC.hh0]) (by linarith [hD_pos, hC.hd]) hNw_ge
          exact le_trans hsum_def (le_trans hle_b hC.hlink)
        -- Apply P_{r-1}(b) to WGw
        rcases hasWeightedDecomp_of_P_prop hPrev hdef_w with ⟨ww, hww0, hww_supp, hww_cov⟩
        -- Lift every (r-1)-clique Q' in Lw to the r-clique insert w (Q'.image Subtype.val)
        let lift : Finset Lw → Finset (Fin n) := fun Q' => insert w (Q'.image Subtype.val)
        have hlift_not_mem : ∀ Q' : Finset Lw, w ∉ Q'.image Subtype.val := by
          intro Q' hmem
          rcases Finset.mem_image.mp hmem with ⟨x, _, hxw⟩
          have hx := x.2
          rw [hxw, WG.hW_diag w, mul_zero] at hx
          exact lt_irrefl 0 hx
        have hlift_inj : Function.Injective lift := by
          intro Q₁ Q₂ heq
          ext x
          have hx_ne : x.1 ≠ w := fun h => by
            have hx := x.2; rw [h, WG.hW_diag w, mul_zero] at hx; exact lt_irrefl 0 hx
          have hmem := Finset.ext_iff.mp heq x.1
          simp only [lift, Finset.mem_insert, hx_ne, false_or, Finset.mem_image,
            Subtype.val_injective.eq_iff, exists_eq_right] at hmem
          exact hmem
        -- Define g on Finset (Fin n) supported on the lifted cliques
        let g : Finset (Fin n) → ℝ := fun Q =>
          ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset Lw => lift Q' = Q),
            jointNu WG m w * Nw ^ 2 * ww Q'
        refine ⟨g, ?_, ?_, ?_⟩
        · intro Q
          exact Finset.sum_nonneg fun Q' _ =>
            mul_nonneg (mul_nonneg (hnu_nn w) (sq_nonneg Nw)) (hww0 Q')
        · intro Q hne
          rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨Q', hQ'mem, hterm_ne⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ'mem
          have hww_ne : ww Q' ≠ 0 := fun h => hterm_ne (by simp [h])
          have hcl' := hww_supp Q' hww_ne
          rw [← hQ'mem]
          refine ⟨?_, ?_⟩
          · dsimp only [lift]
            rw [Finset.card_insert_of_notMem (hlift_not_mem Q'),
                Finset.card_image_of_injective _ Subtype.val_injective, hcl'.1]
            have := hC.hr; omega
          · intro u hu v hv huv
            dsimp only [lift] at hu hv
            rw [Finset.mem_insert] at hu hv
            rcases hu with rfl | hu' <;> rcases hv with rfl | hv'
            · exact absurd rfl huv
            · rcases Finset.mem_image.mp hv' with ⟨y, _, rfl⟩
              have hy := y.2
              by_contra hW0
              have : WG.W u y.1 = 0 := le_antisymm (not_lt.mp hW0) (WG.hW_nonneg u y.1)
              rw [this, mul_zero] at hy; exact lt_irrefl 0 hy
            · rcases Finset.mem_image.mp hu' with ⟨x, _, rfl⟩
              have hx := x.2
              rw [WG.hW_symm x.1 v]
              by_contra hW0
              have : WG.W v x.1 = 0 := le_antisymm (not_lt.mp hW0) (WG.hW_nonneg v x.1)
              rw [this, mul_zero] at hx; exact lt_irrefl 0 hx
            · rcases Finset.mem_image.mp hu' with ⟨x, hxQ', rfl⟩
              rcases Finset.mem_image.mp hv' with ⟨y, hyQ', rfl⟩
              have hxy : x ≠ y := fun h => huv (congr_arg Subtype.val h)
              have hpos := hcl'.2 x hxQ' y hyQ' hxy
              dsimp only [WGw] at hpos
              by_contra hW0
              have : WG.W x.1 y.1 = 0 := le_antisymm (not_lt.mp hW0) (WG.hW_nonneg x.1 y.1)
              rw [this, zero_mul] at hpos; exact lt_irrefl 0 hpos
        · intro i j hij
          -- Rewrite sum of g over Q containing i, j as sum over Q' : Finset Lw with i, j ∈ lift Q'
          have hsum_g :
              ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Fin n) => i ∈ Q ∧ j ∈ Q), g Q =
              jointNu WG m w * Nw ^ 2 *
                ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset Lw => i ∈ lift Q' ∧ j ∈ lift Q'), ww Q' := by
            dsimp only [g]
            rw [← Finset.sum_biUnion]
            · rw [← Finset.mul_sum]
              congr 1
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext Q'
              simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨Q, ⟨hiQ, hjQ⟩, rfl⟩; exact ⟨hiQ, hjQ⟩
              · rintro ⟨hiQ, hjQ⟩; exact ⟨lift Q', ⟨hiQ, hjQ⟩, rfl⟩
            · intro Q₁ _ Q₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]; intro Q' h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              exact hne (h1.symm.trans h2)
          rw [hsum_g]
          by_cases hiw : i = w
          · subst hiw
            have hjw : j ≠ i := hij.symm
            have h1 : ¬ (i ≠ i ∧ j ≠ i) := fun h => h.1 rfl
            rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
                ite_eq_left_iff.mpr (fun h => absurd rfl h),
                ite_eq_right_iff.mpr (fun h => absurd h hjw), zero_add, add_zero]
            by_cases hjL : 0 < jointNu WG m j * WG.W i j
            · let j' : Lw := ⟨j, hjL⟩
              have hfilt_eq : Finset.univ.filter (fun Q' : Finset Lw => i ∈ lift Q' ∧ j ∈ lift Q') =
                  Finset.univ.filter (fun Q' : Finset Lw => j' ∈ Q') := by
                ext Q'
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, lift, Finset.mem_insert,
                  true_or, hjw, false_or, Finset.mem_image]
                constructor
                · rintro ⟨x, hxQ', hxj⟩
                  have : x = j' := Subtype.ext hxj
                  rwa [← this]
                · intro hjQ'; exact ⟨j', hjQ', rfl⟩
              rw [hfilt_eq]
              -- Each (r-1)-clique Q' through j' contains exactly r - 2 other vertices l' ≠ j'
              have hdeg_link :
                  ((r : ℝ) - 2) * ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset Lw => j' ∈ Q'), ww Q' =
                  ∑ l' : Lw, if l' ≠ j' then WGw.μ j' * WGw.μ l' * WGw.W j' l' else 0 := by
                have hinner : ∀ l' : Lw,
                    (if l' ≠ j' then WGw.μ j' * WGw.μ l' * WGw.W j' l' else 0) =
                    ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset Lw => j' ∈ Q' ∧ l' ∈ Q'),
                      if l' ≠ j' then ww Q' else 0 := by
                  intro l'
                  by_cases hlj : l' = j'
                  · subst hlj; simp
                  · simp only [hlj, ne_eq, not_false_eq_true, ↓reduceIte]
                    exact (hww_cov j' l' (Ne.symm hlj)).symm
                simp_rw [hinner, Finset.sum_filter]
                rw [Finset.sum_comm]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun Q' _ => ?_
                by_cases hww0' : ww Q' = 0
                · simp [hww0']
                · by_cases hjQ' : j' ∈ Q'
                  · simp only [hjQ', true_and, ↓reduceIte]
                    have hcardQ' : Q'.card = r - 1 := (hww_supp Q' hww0').1
                    have hsum_l : ∑ l' : Lw, (if l' ∈ Q' then if l' ≠ j' then ww Q' else 0 else 0) =
                        ((Q'.erase j').card : ℝ) * ww Q' := by
                      have : ∀ l' : Lw, (if l' ∈ Q' then if l' ≠ j' then ww Q' else 0 else 0) =
                          if l' ∈ Q'.erase j' then ww Q' else 0 := fun l' => by
                        by_cases h1 : l' ∈ Q' <;> by_cases h2 : l' = j' <;> simp [h1, h2]
                      simp_rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                        Finset.sum_const, nsmul_eq_mul]
                    rw [hsum_l, Finset.card_erase_of_mem hjQ', hcardQ']
                    have hcast : ((r - 1 - 1 : ℕ) : ℝ) = (r : ℝ) - 2 := by
                      have : r - 1 - 1 = r - 2 := by omega
                      rw [this, Nat.cast_sub (by have := hC.hr; omega)]; norm_num
                    rw [hcast]
                  · simp [hjQ']
              have hsum_l_full :
                  Nw ^ 2 * ∑ l' : Lw, (if l' ≠ j' then WGw.μ j' * WGw.μ l' * WGw.W j' l' else 0) =
                  jointNu WG m j * WG.W i j *
                    ∑ l : Fin n, jointNu WG m l * WG.W i l * WG.W j l * (1 - f j l) := by
                have hdiag_drop : ∀ l' : Lw,
                    (if l' ≠ j' then WGw.μ j' * WGw.μ l' * WGw.W j' l' else 0) =
                    WGw.μ j' * WGw.μ l' * WGw.W j' l' := fun l' => by
                  by_cases h : l' = j'
                  · subst h; simp [WGw.hW_diag]
                  · simp [h]
                simp_rw [hdiag_drop]
                have hNw_ne : Nw ≠ 0 := ne_of_gt hNw_pos
                have hsub_eq : Nw ^ 2 * ∑ l' : Lw, WGw.μ j' * WGw.μ l' * WGw.W j' l' =
                    jointNu WG m j * WG.W i j *
                      ∑ l' : Lw, jointNu WG m l'.1 * WG.W i l'.1 * WG.W j l'.1 * (1 - f j l'.1) := by
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun l' _ => ?_
                  dsimp only [WGw, j']; field_simp [hNw_ne]
                rw [hsub_eq]
                congr 1
                rw [hsum_Lw (fun l => jointNu WG m l * WG.W i l * WG.W j l * (1 - f j l))]
                refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hl
                have h0 : jointNu WG m l * WG.W i l = 0 :=
                  le_antisymm hl (mul_nonneg (hnu_nn l) (WG.hW_nonneg i l))
                rw [h0, zero_mul, zero_mul]
              have hQsum : ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset Lw => j' ∈ Q'), ww Q' =
                  (1 / ((r : ℝ) - 2)) * ∑ l' : Lw, if l' ≠ j' then WGw.μ j' * WGw.μ l' * WGw.W j' l' else 0 := by
                have hk_ne : (r : ℝ) - 2 ≠ 0 := ne_of_gt hk_pos
                rw [← hdeg_link]; field_simp [hk_ne]
              rw [hQsum]
              calc jointNu WG m i * Nw ^ 2 *
                    ((1 / ((r : ℝ) - 2)) * ∑ l' : Lw, if l' ≠ j' then WGw.μ j' * WGw.μ l' * WGw.W j' l' else 0)
                  = jointNu WG m i * ((1 / ((r : ℝ) - 2)) *
                      (Nw ^ 2 * ∑ l' : Lw, if l' ≠ j' then WGw.μ j' * WGw.μ l' * WGw.W j' l' else 0)) := by ring
                _ = jointNu WG m i * ((1 / ((r : ℝ) - 2)) * jointNu WG m j * WG.W i j *
                      ∑ l : Fin n, jointNu WG m l * WG.W i l * WG.W j l * (1 - f j l)) := by
                    rw [hsum_l_full]; ring
            · -- j ∉ Lw: both sides are 0!
              have h0 : jointNu WG m j * WG.W i j = 0 :=
                le_antisymm (not_lt.mp hjL) (mul_nonneg (hnu_nn j) (WG.hW_nonneg i j))
              have hempty : Finset.univ.filter (fun Q' : Finset Lw => i ∈ lift Q' ∧ j ∈ lift Q') = ∅ := by
                ext Q'
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                rintro ⟨_, hjmem⟩
                dsimp only [lift] at hjmem
                rw [Finset.mem_insert] at hjmem
                rcases hjmem with hji | hjimg
                · exact hjw hji
                · rcases Finset.mem_image.mp hjimg with ⟨y, _, hyj⟩
                  have hy := y.2; rw [hyj] at hy; exact hjL hy
              rw [hempty, Finset.sum_empty, mul_zero]
              have : (1 / ((r : ℝ) - 2)) * jointNu WG m j * WG.W i j *
                  ∑ l : Fin n, jointNu WG m l * WG.W i l * WG.W j l * (1 - f j l) = 0 := by
                rw [show (1 / ((r : ℝ) - 2)) * jointNu WG m j * WG.W i j =
                    (1 / ((r : ℝ) - 2)) * (jointNu WG m j * WG.W i j) by ring, h0, mul_zero, zero_mul]
              rw [this, mul_zero]
          · by_cases hjw : j = w
            · subst hjw
              have h1 : ¬ (i ≠ j ∧ j ≠ j) := fun h => h.2 rfl
              rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
                  ite_eq_right_iff.mpr (fun h => absurd h hiw),
                  ite_eq_left_iff.mpr (fun h => absurd rfl h), zero_add, zero_add]
              -- Symmetric to the i = w case
              by_cases hiL : 0 < jointNu WG m i * WG.W j i
              · let i' : Lw := ⟨i, hiL⟩
                have hfilt_eq : Finset.univ.filter (fun Q' : Finset Lw => i ∈ lift Q' ∧ j ∈ lift Q') =
                    Finset.univ.filter (fun Q' : Finset Lw => i' ∈ Q') := by
                  ext Q'
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, lift, Finset.mem_insert,
                    true_or, hiw, false_or, and_true, Finset.mem_image]
                  constructor
                  · rintro ⟨x, hxQ', hxi⟩; have : x = i' := Subtype.ext hxi; rwa [← this]
                  · intro hiQ'; exact ⟨i', hiQ', rfl⟩
                rw [hfilt_eq]
                have hdeg_link :
                    ((r : ℝ) - 2) * ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset Lw => i' ∈ Q'), ww Q' =
                    ∑ l' : Lw, if l' ≠ i' then WGw.μ i' * WGw.μ l' * WGw.W i' l' else 0 := by
                  have hinner : ∀ l' : Lw,
                      (if l' ≠ i' then WGw.μ i' * WGw.μ l' * WGw.W i' l' else 0) =
                      ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset Lw => i' ∈ Q' ∧ l' ∈ Q'),
                        if l' ≠ i' then ww Q' else 0 := by
                    intro l'
                    by_cases hli : l' = i'
                    · subst hli; simp
                    · simp only [hli, ne_eq, not_false_eq_true, ↓reduceIte]
                      exact (hww_cov i' l' (Ne.symm hli)).symm
                  simp_rw [hinner, Finset.sum_filter]
                  rw [Finset.sum_comm, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun Q' _ => ?_
                  by_cases hww0' : ww Q' = 0
                  · simp [hww0']
                  · by_cases hiQ' : i' ∈ Q'
                    · simp only [hiQ', true_and, ↓reduceIte]
                      have hcardQ' : Q'.card = r - 1 := (hww_supp Q' hww0').1
                      have hsum_l : ∑ l' : Lw, (if l' ∈ Q' then if l' ≠ i' then ww Q' else 0 else 0) =
                          ((Q'.erase i').card : ℝ) * ww Q' := by
                        have : ∀ l' : Lw, (if l' ∈ Q' then if l' ≠ i' then ww Q' else 0 else 0) =
                            if l' ∈ Q'.erase i' then ww Q' else 0 := fun l' => by
                          by_cases h1 : l' ∈ Q' <;> by_cases h2 : l' = i' <;> simp [h1, h2]
                        simp_rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                          Finset.sum_const, nsmul_eq_mul]
                      rw [hsum_l, Finset.card_erase_of_mem hiQ', hcardQ']
                      have hcast : ((r - 1 - 1 : ℕ) : ℝ) = (r : ℝ) - 2 := by
                        have : r - 1 - 1 = r - 2 := by omega
                        rw [this, Nat.cast_sub (by have := hC.hr; omega)]; norm_num
                      rw [hcast]
                    · simp [hiQ']
                have hsum_l_full :
                    Nw ^ 2 * ∑ l' : Lw, (if l' ≠ i' then WGw.μ i' * WGw.μ l' * WGw.W i' l' else 0) =
                    jointNu WG m i * WG.W j i *
                      ∑ l : Fin n, jointNu WG m l * WG.W j l * WG.W i l * (1 - f i l) := by
                  have hdiag_drop : ∀ l' : Lw,
                      (if l' ≠ i' then WGw.μ i' * WGw.μ l' * WGw.W i' l' else 0) =
                      WGw.μ i' * WGw.μ l' * WGw.W i' l' := fun l' => by
                    by_cases h : l' = i'
                    · subst h; simp [WGw.hW_diag]
                    · simp [h]
                  simp_rw [hdiag_drop]
                  have hNw_ne : Nw ≠ 0 := ne_of_gt hNw_pos
                  have hsub_eq : Nw ^ 2 * ∑ l' : Lw, WGw.μ i' * WGw.μ l' * WGw.W i' l' =
                      jointNu WG m i * WG.W j i *
                        ∑ l' : Lw, jointNu WG m l'.1 * WG.W j l'.1 * WG.W i l'.1 * (1 - f i l'.1) := by
                    rw [Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun l' _ => ?_
                    dsimp only [WGw, i']; field_simp [hNw_ne]
                  rw [hsub_eq]
                  congr 1
                  rw [hsum_Lw (fun l => jointNu WG m l * WG.W j l * WG.W i l * (1 - f i l))]
                  refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hl
                  have h0 : jointNu WG m l * WG.W j l = 0 :=
                    le_antisymm hl (mul_nonneg (hnu_nn l) (WG.hW_nonneg j l))
                  rw [h0, zero_mul, zero_mul]
                have hQsum : ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset Lw => i' ∈ Q'), ww Q' =
                    (1 / ((r : ℝ) - 2)) * ∑ l' : Lw, if l' ≠ i' then WGw.μ i' * WGw.μ l' * WGw.W i' l' else 0 := by
                  have hk_ne : (r : ℝ) - 2 ≠ 0 := ne_of_gt hk_pos
                  rw [← hdeg_link]; field_simp [hk_ne]
                rw [hQsum]
                calc jointNu WG m j * Nw ^ 2 *
                      ((1 / ((r : ℝ) - 2)) * ∑ l' : Lw, if l' ≠ i' then WGw.μ i' * WGw.μ l' * WGw.W i' l' else 0)
                    = jointNu WG m j * ((1 / ((r : ℝ) - 2)) *
                        (Nw ^ 2 * ∑ l' : Lw, if l' ≠ i' then WGw.μ i' * WGw.μ l' * WGw.W i' l' else 0)) := by ring
                  _ = jointNu WG m j * ((1 / ((r : ℝ) - 2)) * jointNu WG m i * WG.W j i *
                        ∑ l : Fin n, jointNu WG m l * WG.W j l * WG.W i l * (1 - f i l)) := by
                      rw [hsum_l_full]; ring
              · have h0 : jointNu WG m i * WG.W j i = 0 :=
                  le_antisymm (not_lt.mp hiL) (mul_nonneg (hnu_nn i) (WG.hW_nonneg j i))
                have hempty : Finset.univ.filter (fun Q' : Finset Lw => i ∈ lift Q' ∧ j ∈ lift Q') = ∅ := by
                  ext Q'
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                  rintro ⟨himem, _⟩
                  dsimp only [lift] at himem
                  rw [Finset.mem_insert] at himem
                  rcases himem with hij' | hiimg
                  · exact hiw hij'
                  · rcases Finset.mem_image.mp hiimg with ⟨x, _, hxi⟩
                    have hx := x.2; rw [hxi] at hx; exact hiL hx
                rw [hempty, Finset.sum_empty, mul_zero]
                have : (1 / ((r : ℝ) - 2)) * jointNu WG m i * WG.W j i *
                    ∑ l : Fin n, jointNu WG m l * WG.W j l * WG.W i l * (1 - f i l) = 0 := by
                  rw [show (1 / ((r : ℝ) - 2)) * jointNu WG m i * WG.W j i =
                      (1 / ((r : ℝ) - 2)) * (jointNu WG m i * WG.W j i) by ring, h0, mul_zero, zero_mul]
                rw [this, mul_zero]
            · -- Both i ≠ w and j ≠ w
              have hboth : i ≠ w ∧ j ≠ w := ⟨hiw, hjw⟩
              rw [ite_eq_left_iff.mpr (fun h => absurd hboth h),
                  ite_eq_right_iff.mpr (fun h => absurd h hiw),
                  ite_eq_right_iff.mpr (fun h => absurd h hjw), add_zero, add_zero]
              by_cases hL : 0 < jointNu WG m i * WG.W w i ∧ 0 < jointNu WG m j * WG.W w j
              · let i' : Lw := ⟨i, hL.1⟩
                let j' : Lw := ⟨j, hL.2⟩
                have hij' : i' ≠ j' := fun h => hij (congr_arg Subtype.val h)
                have hfilt_eq : Finset.univ.filter (fun Q' : Finset Lw => i ∈ lift Q' ∧ j ∈ lift Q') =
                    Finset.univ.filter (fun Q' : Finset Lw => i' ∈ Q' ∧ j' ∈ Q') := by
                  ext Q'
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, lift, Finset.mem_insert,
                    hiw, hjw, false_or, Finset.mem_image]
                  constructor
                  · rintro ⟨⟨x, hxQ', hxi⟩, ⟨y, hyQ', hyj⟩⟩
                    have hx : x = i' := Subtype.ext hxi
                    have hy : y = j' := Subtype.ext hyj
                    exact ⟨hx ▸ hxQ', hy ▸ hyQ'⟩
                  · rintro ⟨hiQ', hjQ'⟩; exact ⟨⟨i', hiQ', rfl⟩, ⟨j', hjQ', rfl⟩⟩
                rw [hfilt_eq, hww_cov i' j' hij']
                dsimp only [WGw, i', j']
                have hNw_ne : Nw ≠ 0 := ne_of_gt hNw_pos
                field_simp [hNw_ne]
              · have hempty : Finset.univ.filter (fun Q' : Finset Lw => i ∈ lift Q' ∧ j ∈ lift Q') = ∅ := by
                  ext Q'
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                  rintro ⟨hiQ, hjQ⟩
                  dsimp only [lift] at hiQ hjQ
                  rw [Finset.mem_insert] at hiQ hjQ
                  rcases hiQ with h1 | hiimg
                  · exact hiw h1
                  · rcases hjQ with h2 | hjimg
                    · exact hjw h2
                    · rcases Finset.mem_image.mp hiimg with ⟨x, _, hxi⟩
                      rcases Finset.mem_image.mp hjimg with ⟨y, _, hyj⟩
                      have hx := x.2; have hy := y.2
                      rw [hxi] at hx; rw [hyj] at hy
                      exact hL ⟨hx, hy⟩
                rw [hempty, Finset.sum_empty, mul_zero]
                have hprod0 : (jointNu WG m i * WG.W w i) * (jointNu WG m j * WG.W w j) = 0 := by
                  rcases not_and_or.mp hL with h1 | h2
                  · have h0 : jointNu WG m i * WG.W w i = 0 :=
                      le_antisymm (not_lt.mp h1) (mul_nonneg (hnu_nn i) (WG.hW_nonneg w i))
                    rw [h0, zero_mul]
                  · have h0 : jointNu WG m j * WG.W w j = 0 :=
                      le_antisymm (not_lt.mp h2) (mul_nonneg (hnu_nn j) (WG.hW_nonneg w j))
                    rw [h0, mul_zero]
                have : jointNu WG m i * jointNu WG m j * WG.W w i * WG.W w j * WG.W i j * (1 - f i j) =
                    ((jointNu WG m i * WG.W w i) * (jointNu WG m j * WG.W w j)) * (WG.W i j * (1 - f i j)) := by ring
                rw [this, hprod0, zero_mul, mul_zero]
    choose gw hgw0 hgw_supp hgw_cov using hlink_ex
    -- Total appended clique weight gTot Q = ∑ w, gw w Q
    let gTot : Finset (Fin n) → ℝ := fun Q => ∑ w : Fin n, gw w Q
    have hgTot_nn : 0 ≤ ∑ Q : Finset (Fin n), gTot Q * (∑ i ∈ Q, ∑ j ∈ Q, p i j) := by
      refine Finset.sum_nonneg fun Q _ => ?_
      dsimp only [gTot]
      rw [Finset.sum_mul]
      refine Finset.sum_nonneg fun w _ => ?_
      by_cases hgw : gw w Q = 0
      · simp [hgw]
      · exact mul_nonneg (hgw0 w Q) (hp_cl Q (hgw_supp w Q hgw))
    -- Compute exact edge coverage (5) summed over all roots w!
    let Cov : Fin n → Fin n → ℝ := fun i j =>
      m i * m j * (jointC WG m i j * (1 - f i j) +
        (2 * jointC WG m i j - jointH WG m f i - jointH WG m f j +
          jointR WG m f i j + jointR WG m f j i) / ((r : ℝ) - 2))
    have hcov_tot : ∀ i j : Fin n, i ≠ j →
        ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Fin n) => i ∈ Q ∧ j ∈ Q), gTot Q =
        WG.μ i * WG.μ j * WG.W i j * Cov i j := by
      intro i j hij
      dsimp only [gTot]
      rw [Finset.sum_comm]
      simp_rw [hgw_cov _ i j hij]
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hterm1 :
          ∑ w : Fin n, jointNu WG m w *
            (if i ≠ w ∧ j ≠ w then
              jointNu WG m i * jointNu WG m j * WG.W w i * WG.W w j * WG.W i j * (1 - f i j)
            else 0) =
          WG.μ i * WG.μ j * WG.W i j * (m i * m j * (jointC WG m i j * (1 - f i j))) := by
        have hdrop : ∀ w : Fin n,
            jointNu WG m w * (if i ≠ w ∧ j ≠ w then
              jointNu WG m i * jointNu WG m j * WG.W w i * WG.W w j * WG.W i j * (1 - f i j)
            else 0) =
            WG.μ i * WG.μ j * WG.W i j * m i * m j * (1 - f i j) *
              (jointNu WG m w * WG.W i w * WG.W j w) := by
          intro w
          by_cases hcond : i ≠ w ∧ j ≠ w
          · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), WG.hW_symm w i, WG.hW_symm w j]
            dsimp only [jointNu]; ring
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond), mul_zero]
            rcases not_and_or.mp hcond with hiw | hjw
            · have : i = w := not_not.mp hiw; subst this; simp [WG.hW_diag]
            · have : j = w := not_not.mp hjw; subst this; simp [WG.hW_diag]
        simp_rw [hdrop, ← Finset.mul_sum]
        dsimp only [jointC]; ring
      have hterm2 :
          ∑ w : Fin n, jointNu WG m w *
            (if i = w then
              (1 / ((r : ℝ) - 2)) * jointNu WG m j * WG.W w j *
                ∑ l : Fin n, jointNu WG m l * WG.W w l * WG.W j l * (1 - f j l)
            else 0) =
          WG.μ i * WG.μ j * WG.W i j * (m i * m j *
            ((jointC WG m j i - jointH WG m f j + jointR WG m f j i) / ((r : ℝ) - 2))) := by
        have hsingle : ∀ w : Fin n,
            jointNu WG m w * (if i = w then
              (1 / ((r : ℝ) - 2)) * jointNu WG m j * WG.W w j *
                ∑ l : Fin n, jointNu WG m l * WG.W w l * WG.W j l * (1 - f j l)
            else 0) =
            if w = i then jointNu WG m i * ((1 / ((r : ℝ) - 2)) * jointNu WG m j * WG.W i j *
              ∑ l : Fin n, jointNu WG m l * WG.W i l * WG.W j l * (1 - f j l)) else 0 := by
          intro w
          by_cases hwi : w = i
          · subst hwi; simp
          · have : i ≠ w := Ne.symm hwi; simp [this, hwi]
        simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hlid : ∑ l : Fin n, jointNu WG m l * WG.W i l * WG.W j l * (1 - f j l) =
            jointC WG m j i - jointH WG m f j + jointR WG m f j i := by
          rw [← joint_link_row_identity WG m f j i]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [hlid]
        dsimp only [jointNu]; ring
      have hterm3 :
          ∑ w : Fin n, jointNu WG m w *
            (if j = w then
              (1 / ((r : ℝ) - 2)) * jointNu WG m i * WG.W w i *
                ∑ l : Fin n, jointNu WG m l * WG.W w l * WG.W i l * (1 - f i l)
            else 0) =
          WG.μ i * WG.μ j * WG.W i j * (m i * m j *
            ((jointC WG m i j - jointH WG m f i + jointR WG m f i j) / ((r : ℝ) - 2))) := by
        have hsingle : ∀ w : Fin n,
            jointNu WG m w * (if j = w then
              (1 / ((r : ℝ) - 2)) * jointNu WG m i * WG.W w i *
                ∑ l : Fin n, jointNu WG m l * WG.W w l * WG.W i l * (1 - f i l)
            else 0) =
            if w = j then jointNu WG m j * ((1 / ((r : ℝ) - 2)) * jointNu WG m i * WG.W j i *
              ∑ l : Fin n, jointNu WG m l * WG.W j l * WG.W i l * (1 - f i l)) else 0 := by
          intro w
          by_cases hwj : w = j
          · subst hwj; simp
          · have : j ≠ w := Ne.symm hwj; simp [this, hwj]
        simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hlid : ∑ l : Fin n, jointNu WG m l * WG.W j l * WG.W i l * (1 - f i l) =
            jointC WG m i j - jointH WG m f i + jointR WG m f i j := by
          rw [← joint_link_row_identity WG m f i j]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [hlid, WG.hW_symm j i]
        dsimp only [jointNu]; ring
      have hCsym : jointC WG m j i = jointC WG m i j :=
        Finset.sum_congr rfl fun l _ => by ring
      rw [hterm1, hterm2, hterm3, hCsym]
      dsimp only [Cov]; ring
    -- Swap sum to express ∑ Q, gTot Q * p(Q) as ∑ i, ∑ j, μ i μ j W i j * Cov i j * p i j
    have hpair_eq : ∑ Q : Finset (Fin n), gTot Q * (∑ i ∈ Q, ∑ j ∈ Q, p i j) =
        ∑ i : Fin n, ∑ j : Fin n, WG.μ i * WG.μ j * WG.W i j * Cov i j * p i j := by
      have hexp : ∀ Q : Finset (Fin n),
          gTot Q * (∑ i ∈ Q, ∑ j ∈ Q, p i j) =
          ∑ i : Fin n, ∑ j : Fin n, (if i ∈ Q ∧ j ∈ Q then gTot Q * p i j else 0) := by
        intro Q
        rw [Finset.mul_sum]
        trans (∑ i : Fin n, if i ∈ Q then ∑ j ∈ Q, gTot Q * p i j else 0)
        · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
        · refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ Q
          · simp only [hi, ↓reduceIte, true_and]
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          · simp [hi]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp [hp_diag]
      · rw [← Finset.sum_filter, ← Finset.sum_mul, hcov_tot i j hij]
    -- Bound |Cov i j - r * S / (r - 2)| ≤ errC * η for all i, j
    have hCov_err : ∀ i j : Fin n,
        |Cov i j - (r : ℝ) * jointS WG r d h m / ((r : ℝ) - 2)| ≤ errC * η := by
      intro i j
      rw [← cancellation_identity_exact hC.hr WG m f hS_pos hP_nn hC_pos i j]
      set X : ℝ := (2 * jointC WG m i j - jointH WG m f i - jointH WG m f j +
          jointR WG m f i j + jointR WG m f j i) / ((r : ℝ) - 2)
      have hC_le1 : jointC WG m i j ≤ 1 := by
        calc jointC WG m i j ≤ ∑ l : Fin n, WG.μ l :=
              Finset.sum_le_sum fun l _ => by
                have h1 := hnu_le l; have h2 := hnu_nn l
                have h3 := WG.hW_nonneg i l; have h4 := WG.hW_le_one i l
                have h5 := WG.hW_nonneg j l; have h6 := WG.hW_le_one j l
                have hstep1 : jointNu WG m l * WG.W i l ≤ WG.μ l :=
                  le_trans (mul_le_of_le_one_right h2 h4) h1
                exact le_trans (mul_le_of_le_one_right (mul_nonneg h2 h3) h6) hstep1
          _ = 1 := WG.hμ_sum
      have hX_bd : 0 ≤ X ∧ X ≤ 2 / ((r : ℝ) - 2) := by
        have hCsym : jointC WG m j i = jointC WG m i j := Finset.sum_congr rfl fun l _ => by ring
        have h1 : 0 ≤ jointC WG m i j - jointH WG m f i + jointR WG m f i j ∧
            jointC WG m i j - jointH WG m f i + jointR WG m f i j ≤ 1 := by
          rw [← joint_link_row_identity WG m f i j]
          constructor
          · exact Finset.sum_nonneg fun l _ =>
              mul_nonneg (mul_nonneg (mul_nonneg (hnu_nn l) (WG.hW_nonneg i l)) (WG.hW_nonneg j l))
                (by linarith [(hf_bd i l).2.1])
          · calc ∑ l : Fin n, jointNu WG m l * WG.W i l * WG.W j l * (1 - f i l)
                ≤ jointC WG m i j := Finset.sum_le_sum fun l _ =>
                  mul_le_of_le_one_right
                    (mul_nonneg (mul_nonneg (hnu_nn l) (WG.hW_nonneg i l)) (WG.hW_nonneg j l))
                    (by linarith [(hf_bd i l).1])
              _ ≤ 1 := hC_le1
        have h2 : 0 ≤ jointC WG m j i - jointH WG m f j + jointR WG m f j i ∧
            jointC WG m j i - jointH WG m f j + jointR WG m f j i ≤ 1 := by
          rw [← joint_link_row_identity WG m f j i]
          constructor
          · exact Finset.sum_nonneg fun l _ =>
              mul_nonneg (mul_nonneg (mul_nonneg (hnu_nn l) (WG.hW_nonneg j l)) (WG.hW_nonneg i l))
                (by linarith [(hf_bd j l).2.1])
          · calc ∑ l : Fin n, jointNu WG m l * WG.W j l * WG.W i l * (1 - f j l)
                ≤ jointC WG m j i := Finset.sum_le_sum fun l _ =>
                  mul_le_of_le_one_right
                    (mul_nonneg (mul_nonneg (hnu_nn l) (WG.hW_nonneg j l)) (WG.hW_nonneg i l))
                    (by linarith [(hf_bd j l).1])
              _ ≤ 1 := by rw [hCsym]; exact hC_le1
        have hsum_eq : 2 * jointC WG m i j - jointH WG m f i - jointH WG m f j +
            jointR WG m f i j + jointR WG m f j i =
            (jointC WG m i j - jointH WG m f i + jointR WG m f i j) +
            (jointC WG m j i - jointH WG m f j + jointR WG m f j i) := by rw [hCsym]; ring
        dsimp only [X]; rw [hsum_eq]
        exact ⟨div_nonneg (by linarith [h1.1, h2.1]) (le_of_lt hk_pos),
          div_le_div_of_nonneg_right (by linarith [h1.2, h2.2]) (le_of_lt hk_pos)⟩
      set mp_i := jointMPlus WG r d h m f i
      set mp_j := jointMPlus WG r d h m f j
      set fp_ij := jointFPlus WG r d h m f i j
      have htel : Cov i j - mp_i * mp_j * (jointC WG m i j * (1 - fp_ij) + X) =
          (m i - mp_i) * (m j * (jointC WG m i j * (1 - f i j) + X)) +
          (m j - mp_j) * (mp_i * (jointC WG m i j * (1 - f i j) + X)) +
          (fp_ij - f i j) * (mp_i * mp_j * jointC WG m i j) := by
        dsimp only [Cov, X]; ring
      rw [htel]
      have hB_nn : 0 ≤ jointC WG m i j * (1 - f i j) + X :=
        add_nonneg (mul_nonneg (le_of_lt (hC_pos i j)) (by linarith [(hf_bd i j).2.1])) hX_bd.1
      have hB_le : jointC WG m i j * (1 - f i j) + X ≤ 1 + 2 / ((r : ℝ) - 2) := by
        have hCf : jointC WG m i j * (1 - f i j) ≤ 1 := by
          have := hC_pos i j; have := (hf_bd i j).1; have := (hf_bd i j).2.1; nlinarith
        linarith [hX_bd.2]
      have hm1 : |m i - mp_i| ≤ η := by rw [abs_sub_comm]; exact hm_close i
      have hm2 : |m j - mp_j| ≤ η := by rw [abs_sub_comm]; exact hm_close j
      have hf1 : |fp_ij - f i j| ≤ η := hf_close i j
      have hmp_i_bd := hpoly_plus.1 i
      have hmp_j_bd := hpoly_plus.1 j
      have ht1 : |(m i - mp_i) * (m j * (jointC WG m i j * (1 - f i j) + X))| ≤
          η * (1 + 2 / ((r : ℝ) - 2)) := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg (hm_bd j).1 hB_nn)]
        have hfactor : m j * (jointC WG m i j * (1 - f i j) + X) ≤ 1 + 2 / ((r : ℝ) - 2) :=
          le_trans (mul_le_of_le_one_left hB_nn (hm_bd j).2) hB_le
        exact mul_le_mul hm1 hfactor (mul_nonneg (hm_bd j).1 hB_nn) (le_of_lt hη_pos)
      have ht2 : |(m j - mp_j) * (mp_i * (jointC WG m i j * (1 - f i j) + X))| ≤
          η * (1 + 2 / ((r : ℝ) - 2)) := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hmp_i_bd.1 hB_nn)]
        have hfactor : mp_i * (jointC WG m i j * (1 - f i j) + X) ≤ 1 + 2 / ((r : ℝ) - 2) :=
          le_trans (mul_le_of_le_one_left hB_nn hmp_i_bd.2) hB_le
        exact mul_le_mul hm2 hfactor (mul_nonneg hmp_i_bd.1 hB_nn) (le_of_lt hη_pos)
      have ht3 : |(fp_ij - f i j) * (mp_i * mp_j * jointC WG m i j)| ≤ η * 1 := by
        have hnn : 0 ≤ mp_i * mp_j * jointC WG m i j :=
          mul_nonneg (mul_nonneg hmp_i_bd.1 hmp_j_bd.1) (le_of_lt (hC_pos i j))
        have hle1 : mp_i * mp_j * jointC WG m i j ≤ 1 := by
          have h1 : mp_i * mp_j ≤ 1 := le_trans (mul_le_of_le_one_right hmp_i_bd.1 hmp_j_bd.2) hmp_i_bd.2
          exact le_trans (mul_le_of_le_one_left (le_of_lt (hC_pos i j)) h1) hC_le1
        rw [abs_mul, abs_of_nonneg hnn]
        exact mul_le_mul hf1 hle1 hnn (le_of_lt hη_pos)
      have htri1 := abs_add_le
        ((m i - mp_i) * (m j * (jointC WG m i j * (1 - f i j) + X)) +
         (m j - mp_j) * (mp_i * (jointC WG m i j * (1 - f i j) + X)))
        ((fp_ij - f i j) * (mp_i * mp_j * jointC WG m i j))
      have htri2 := abs_add_le
        ((m i - mp_i) * (m j * (jointC WG m i j * (1 - f i j) + X)))
        ((m j - mp_j) * (mp_i * (jointC WG m i j * (1 - f i j) + X)))
      calc |(m i - mp_i) * (m j * (jointC WG m i j * (1 - f i j) + X)) +
            (m j - mp_j) * (mp_i * (jointC WG m i j * (1 - f i j) + X)) +
            (fp_ij - f i j) * (mp_i * mp_j * jointC WG m i j)|
          ≤ η * (1 + 2 / ((r : ℝ) - 2)) + η * (1 + 2 / ((r : ℝ) - 2)) + η * 1 := by
            linarith [htri1, htri2, ht1, ht2, ht3]
        _ = errC * η := by dsimp only [errC]; ring
    -- Contradict hgTot_nn ≥ 0 using strictly negative Farkas pairing!
    have hneg_tot : ∑ i : Fin n, ∑ j : Fin n, WG.μ i * WG.μ j * WG.W i j * Cov i j * p i j < 0 := by
      have hsplit : ∑ i : Fin n, ∑ j : Fin n, WG.μ i * WG.μ j * WG.W i j * Cov i j * p i j =
          ((r : ℝ) * jointS WG r d h m / ((r : ℝ) - 2)) * (-b₀) +
          ∑ i : Fin n, ∑ j : Fin n, WG.μ i * WG.μ j * WG.W i j *
            (Cov i j - (r : ℝ) * jointS WG r d h m / ((r : ℝ) - 2)) * p i j := by
        dsimp only [b₀]
        have h1 : ((r : ℝ) * jointS WG r d h m / ((r : ℝ) - 2)) *
            (-( -(∑ i : Fin n, ∑ j : Fin n, WG.μ i * WG.μ j * WG.W i j * p i j))) =
            ∑ i : Fin n, ∑ j : Fin n, WG.μ i * WG.μ j * WG.W i j *
              ((r : ℝ) * jointS WG r d h m / ((r : ℝ) - 2)) * p i j := by
          rw [neg_neg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have herr_sum :
          ∑ i : Fin n, ∑ j : Fin n, WG.μ i * WG.μ j * WG.W i j *
            (Cov i j - (r : ℝ) * jointS WG r d h m / ((r : ℝ) - 2)) * p i j ≤
          (errC * η) * B₀ := by
        calc ∑ i : Fin n, ∑ j : Fin n, WG.μ i * WG.μ j * WG.W i j *
              (Cov i j - (r : ℝ) * jointS WG r d h m / ((r : ℝ) - 2)) * p i j
            ≤ ∑ i : Fin n, ∑ j : Fin n, (errC * η) * (WG.μ i * WG.μ j * WG.W i j * |p i j|) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              have hnn : 0 ≤ WG.μ i * WG.μ j * WG.W i j :=
                mul_nonneg (mul_nonneg (le_of_lt (WG.hμ_pos i)) (le_of_lt (WG.hμ_pos j))) (WG.hW_nonneg i j)
              calc WG.μ i * WG.μ j * WG.W i j *
                    (Cov i j - (r : ℝ) * jointS WG r d h m / ((r : ℝ) - 2)) * p i j
                  ≤ |WG.μ i * WG.μ j * WG.W i j *
                      (Cov i j - (r : ℝ) * jointS WG r d h m / ((r : ℝ) - 2)) * p i j| := le_abs_self _
                _ = (WG.μ i * WG.μ j * WG.W i j) *
                      |Cov i j - (r : ℝ) * jointS WG r d h m / ((r : ℝ) - 2)| * |p i j| := by
                      rw [abs_mul, abs_mul, abs_of_nonneg hnn]
                _ ≤ (WG.μ i * WG.μ j * WG.W i j) * (errC * η) * |p i j| :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left (hCov_err i j) hnn) (abs_nonneg _)
                _ = (errC * η) * (WG.μ i * WG.μ j * WG.W i j * |p i j|) := by ring
          _ = (errC * η) * ∑ i : Fin n, ∑ j : Fin n, WG.μ i * WG.μ j * WG.W i j * |p i j| := by
              simp_rw [← Finset.mul_sum]
          _ ≤ (errC * η) * B₀ := by
              have hleB : ∑ i : Fin n, ∑ j : Fin n, WG.μ i * WG.μ j * WG.W i j * |p i j| ≤ B₀ := by
                dsimp only [B₀]; linarith
              exact mul_le_mul_of_nonneg_left hleB (mul_nonneg (le_of_lt herrC_pos) (le_of_lt hη_pos))
      have herr_val : (errC * η) * B₀ = ((r : ℝ) * s / ((r : ℝ) - 2)) * b₀ / 2 := by
        dsimp only [η]
        have hne1 : errC ≠ 0 := ne_of_gt herrC_pos
        have hne2 : B₀ ≠ 0 := ne_of_gt hB₀_pos
        field_simp [hne1, hne2]
      have hmain_ge : ((r : ℝ) * s / ((r : ℝ) - 2)) * b₀ ≤
          ((r : ℝ) * jointS WG r d h m / ((r : ℝ) - 2)) * b₀ :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS_ge (le_of_lt hr_pos)) (le_of_lt hk_pos))
          (le_of_lt hb₀_pos)
      have hpos_m : 0 < ((r : ℝ) * s / ((r : ℝ) - 2)) * b₀ :=
        mul_pos (div_pos (mul_pos hr_pos hs_pos) hk_pos) hb₀_pos
      linarith
    linarith [hgTot_nn, hpair_eq, hneg_tot]

end StepTransfer

end FractionalCliqueDecomp
