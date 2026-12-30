module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

/-!
# Self-Contained Finite Sperner Lemma via Iterated Barycentric Subdivision and Approximate Fixed-Point Theorem

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module proves, completely from scratch with zero external topology axioms:
1. Iterated barycentric subdivision `barySub` of a $d$-simplex and its two exact facet identities:
   - Interior facet cancellation via adjacent transposition `σ * Equiv.swap j.castSucc j.succ`,
   - Boundary facet bijection `Equiv.Perm (Fin (d + 2)) ≃ Fin (d + 2) × Equiv.Perm (Fin (d + 1))`.
2. Exact modulo-2 parity identity for panchromatic cells (`panchroCount_mod_two`) and
   **Sperner's Lemma** (`sperner_barycentric_odd`) for arbitrary dimension `d` and arbitrary
   subdivision depth `m`.
3. Exact barycentric diameter contraction by `d / (d + 1)` per subdivision (`barySub_diam_le`).
4. The **Simplex Approximate Fixed-Point Theorem** (`simplex_approx_fixed_point`) for any
   Lipschitz self-map of the standard $d$-simplex $\Delta_d$, supplying the deterministic finite
   fixed-point engine of Section 4.5.
-/

@[expose] public section

namespace FractionalCliqueDecomp

open Finset BigOperators

/-! ### 1. Barycentric Subdivision, Faces, and Convex-Hull Preservation -/

section Barycentric

/-- One step of barycentric subdivision of a $d$-simplex `v : Fin (d + 1) → E` indexed by a
permutation `σ : Equiv.Perm (Fin (d + 1))`. The `j`-th vertex is the barycenter of
`{v (σ a) | a ≤ j}`. -/
noncomputable def barySub {d : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : Fin (d + 1) → E) (σ : Equiv.Perm (Fin (d + 1))) : Fin (d + 1) → E :=
  fun j => (1 / ((j.1 : ℝ) + 1)) •
    ∑ a ∈ Finset.univ.filter (fun a : Fin (d + 1) => a.1 ≤ j.1), v (σ a)

/-- The `k`-th codimension-1 face of a `(d + 1)`-simplex `v` (dropping vertex `k`). -/
def simplexFace {d : ℕ} {E : Type*} (v : Fin (d + 2) → E) (k : Fin (d + 2)) : Fin (d + 1) → E :=
  fun i => v (k.succAbove i)

/-- A point `x : Fin D → ℝ` lies in the convex face spanned by `{v i | i ∈ S}`. -/
def InFace {d D : ℕ} (v : Fin (d + 1) → (Fin D → ℝ)) (S : Finset (Fin (d + 1)))
    (x : Fin D → ℝ) : Prop :=
  ∃ w : Fin (d + 1) → ℝ,
    (∀ i, 0 ≤ w i) ∧ (∀ i, i ∉ S → w i = 0) ∧ (∑ i, w i = 1) ∧ x = ∑ i, w i • v i

lemma inFace_mono {d D : ℕ} {v : Fin (d + 1) → (Fin D → ℝ)} {S T : Finset (Fin (d + 1))}
    {x : Fin D → ℝ} (hST : S ⊆ T) (hx : InFace v S x) : InFace v T x := by
  rcases hx with ⟨w, hw0, hws, hw1, hxeq⟩
  exact ⟨w, hw0, fun i hi => hws i (fun h => hi (hST h)), hw1, hxeq⟩

lemma inFace_vertex {d D : ℕ} (v : Fin (d + 1) → (Fin D → ℝ)) {S : Finset (Fin (d + 1))}
    {i : Fin (d + 1)} (hi : i ∈ S) : InFace v S (v i) := by
  refine ⟨fun j => if j = i then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro j; dsimp; split_ifs <;> norm_num
  · intro j hj; have hne : j ≠ i := fun h => hj (h ▸ hi); simp [hne]
  · simp
  · ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma inFace_avg {d D : ℕ} {ι : Type*} (v : Fin (d + 1) → (Fin D → ℝ))
    (S : Finset (Fin (d + 1))) (A : Finset ι) (hA : A.Nonempty)
    (x : ι → (Fin D → ℝ)) (hx : ∀ a ∈ A, InFace v S (x a)) :
    InFace v S ((1 / (A.card : ℝ)) • ∑ a ∈ A, x a) := by
  classical
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hex : ∀ a : ι, ∃ w : Fin (d + 1) → ℝ,
      a ∈ A → (∀ i, 0 ≤ w i) ∧ (∀ i, i ∉ S → w i = 0) ∧ (∑ i, w i = 1) ∧
        x a = ∑ i, w i • v i := by
    intro a
    by_cases ha : a ∈ A
    · rcases hx a ha with ⟨w, hw⟩; exact ⟨w, fun _ => hw⟩
    · exact ⟨fun _ => 0, fun h => absurd h ha⟩
  choose w hw using hex
  refine ⟨fun i => (1 / (A.card : ℝ)) * ∑ a ∈ A, w a i, ?_, ?_, ?_, ?_⟩
  · intro i
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a ha => (hw a ha).1 i)
  · intro i hi
    dsimp only
    have h0 : ∑ a ∈ A, w a i = 0 := Finset.sum_eq_zero fun a ha => (hw a ha).2.1 i hi
    rw [h0, mul_zero]
  · rw [← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∑ a ∈ A, ∑ i : Fin (d + 1), w a i = (A.card : ℝ) := by
      rw [Finset.sum_congr rfl fun a ha => (hw a ha).2.2.1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, one_div_mul_cancel (ne_of_gt hApos)]
  · ext k
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have hx_eq : ∑ a ∈ A, x a k = ∑ a ∈ A, ∑ i : Fin (d + 1), w a i * v i k := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have := congr_fun (hw a ha).2.2.2 k
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    rw [hx_eq, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul]; ring

lemma card_filter_le_fin {d : ℕ} (j : Fin (d + 1)) :
    (Finset.univ.filter (fun a : Fin (d + 1) => a.1 ≤ j.1)).card = j.1 + 1 := by
  have hbij : (Finset.univ.filter (fun a : Fin (d + 1) => a.1 ≤ j.1)).card =
      (Finset.range (j.1 + 1)).card := by
    refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact Finset.mem_range.mpr (by omega)
    · intro a₁ _ a₂ _ h; exact Fin.ext h
    · intro m hm
      have hm' : m ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      refine ⟨⟨m, lt_of_le_of_lt hm' j.2⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hm'
  rw [hbij, Finset.card_range]

lemma inFace_barySub {d D : ℕ} {v w : Fin (d + 1) → (Fin D → ℝ)} {S : Finset (Fin (d + 1))}
    (hw : ∀ i, InFace v S (w i)) (σ : Equiv.Perm (Fin (d + 1))) (j : Fin (d + 1)) :
    InFace v S (barySub w σ j) := by
  let A : Finset (Fin (d + 1)) := Finset.univ.filter (fun a : Fin (d + 1) => a.1 ≤ j.1)
  have hAcard : A.card = j.1 + 1 := card_filter_le_fin j
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have havg := inFace_avg v S A hAne (fun a => w (σ a)) (fun a _ => hw (σ a))
  have hcast : (A.card : ℝ) = (j.1 : ℝ) + 1 := by exact_mod_cast hAcard
  have heq : (1 / (A.card : ℝ)) • ∑ a ∈ A, w (σ a) = barySub w σ j := by
    rw [hcast]; rfl
  rwa [heq] at havg

lemma inFace_simplexFace {d D : ℕ} (v : Fin (d + 2) → (Fin D → ℝ)) (k : Fin (d + 2))
    (T : Finset (Fin (d + 1))) {x : Fin D → ℝ} (hx : InFace (simplexFace v k) T x) :
    InFace v (T.image k.succAbove) x := by
  classical
  rcases hx with ⟨w, hw0, hws, hw1, hxeq⟩
  let w' : Fin (d + 2) → ℝ := fun j =>
    if h : ∃ i : Fin (d + 1), k.succAbove i = j then w (Classical.choose h) else 0
  have hw'_succ : ∀ i : Fin (d + 1), w' (k.succAbove i) = w i := by
    intro i
    have hex : ∃ i' : Fin (d + 1), k.succAbove i' = k.succAbove i := ⟨i, rfl⟩
    simp only [w', hex, ↓reduceDIte]
    exact congr_arg w (k.succAbove_right_injective (Classical.choose_spec hex))
  have hw'_k : w' k = 0 := by
    have hno : ¬ ∃ i : Fin (d + 1), k.succAbove i = k := fun ⟨i, hi⟩ => k.succAbove_ne i hi
    simp only [w', hno, ↓reduceDIte]
  refine ⟨w', ?_, ?_, ?_, ?_⟩
  · intro j; dsimp only [w']; split_ifs
    · exact hw0 _
    · exact le_refl 0
  · intro j hj
    dsimp only [w']
    split_ifs with hex
    · apply hws
      intro hmem
      exact hj (Finset.mem_image.mpr ⟨Classical.choose hex, hmem, Classical.choose_spec hex⟩)
    · rfl
  · rw [Fin.sum_univ_succAbove _ k, hw'_k, zero_add]
    simp_rw [hw'_succ]
    exact hw1
  · rw [hxeq, Fin.sum_univ_succAbove _ k, hw'_k, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun i _ => by rw [hw'_succ i]; rfl

end Barycentric

/-! ### 2. Exact Facet Cancellation, Boundary Bijection, and Sperner Parity -/

section SpernerParity

/-- Key Face Identity 1: swapping `j.castSucc` and `j.succ` preserves the `j.castSucc`-facet of
`barySub v σ` identically. -/
lemma face_barySub_swap {d : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : Fin (d + 2) → E) (σ : Equiv.Perm (Fin (d + 2))) (j : Fin (d + 1)) :
    simplexFace (barySub v (σ * Equiv.swap j.castSucc j.succ)) j.castSucc =
    simplexFace (barySub v σ) j.castSucc := by
  funext i
  simp only [simplexFace, barySub]
  congr 1
  set r : Fin (d + 2) := j.castSucc.succAbove i
  set τ : Equiv.Perm (Fin (d + 2)) := Equiv.swap j.castSucc j.succ
  -- Observe r ≠ j.castSucc, so either r.1 < j.1 or j.1 + 1 ≤ r.1
  have hr_ne : r ≠ j.castSucc := Fin.succAbove_ne j.castSucc i
  have hmem_iff : ∀ a : Fin (d + 2), (τ a).1 ≤ r.1 ↔ a.1 ≤ r.1 := by
    intro a
    by_cases hlt : r.1 < j.1
    · by_cases ha1 : a = j.castSucc
      · subst ha1
        have : (τ j.castSucc).1 = j.1 + 1 := by simp [τ]
        simp only [this, Fin.val_castSucc]; omega
      · by_cases ha2 : a = j.succ
        · subst ha2
          have : (τ j.succ).1 = j.1 := by simp [τ]
          simp only [this, Fin.val_succ]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
    · have hr_ge : j.1 + 1 ≤ r.1 := by
        have hne_val : r.1 ≠ j.1 := fun h => hr_ne (Fin.ext h)
        omega
      by_cases ha1 : a = j.castSucc
      · subst ha1
        have : (τ j.castSucc).1 = j.1 + 1 := by simp [τ]
        simp only [this, Fin.val_castSucc]; omega
      · by_cases ha2 : a = j.succ
        · subst ha2
          have : (τ j.succ).1 = j.1 := by simp [τ]
          simp only [this, Fin.val_succ]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
  refine Finset.sum_bij (fun a _ => τ a) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact (hmem_iff a).mpr ha
  · intro a₁ _ a₂ _ h; exact τ.injective h
  · intro b hb
    refine ⟨τ b, ?_, by simp [τ]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    have := (hmem_iff (τ b)).mp
    simp only [τ, Equiv.swap_apply_self] at this
    exact this hb
  · intro a _; rfl

noncomputable def permSplitLastInv {d : ℕ} (p : Fin (d + 2) × Equiv.Perm (Fin (d + 1))) :
    Equiv.Perm (Fin (d + 2)) :=
  let r := p.1
  let ρ := p.2
  let g : Fin (d + 2) → Fin (d + 2) := Fin.lastCases r (fun i => r.succAbove (ρ i))
  have hg_inj : Function.Injective g := by
    intro a b
    refine Fin.lastCases ?_ (fun i => ?_) a
    · refine Fin.lastCases ?_ (fun j => ?_) b
      · intro _; rfl
      · intro hab
        exfalso
        simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        exact Fin.succAbove_ne r (ρ j) hab.symm
    · refine Fin.lastCases ?_ (fun j => ?_) b
      · intro hab
        exfalso
        simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        exact Fin.succAbove_ne r (ρ i) hab
      · intro hab
        simp only [g, Fin.lastCases_castSucc] at hab
        exact congr_arg Fin.castSucc (ρ.injective (r.succAbove_right_injective hab))
  Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)

/-- Explicit bijection `Equiv.Perm (Fin (d + 2)) ≃ Fin (d + 2) × Equiv.Perm (Fin (d + 1))`
splitting off the image of `Fin.last (d + 1)`. -/
noncomputable def permSplitLast (d : ℕ) :
    Equiv.Perm (Fin (d + 2)) ≃ Fin (d + 2) × Equiv.Perm (Fin (d + 1)) where
  toFun σ :=
    let r := σ (Fin.last (d + 1))
    let f : Fin (d + 1) → Fin (d + 1) := fun i =>
      Classical.choose (Fin.exists_succAbove_eq
        (show σ (Fin.castSucc i) ≠ r from fun h =>
          (Fin.castSucc_lt_last i).ne (σ.injective h)))
    have hf_spec : ∀ i, r.succAbove (f i) = σ (Fin.castSucc i) := fun i =>
      Classical.choose_spec (Fin.exists_succAbove_eq
        (show σ (Fin.castSucc i) ≠ r from fun h =>
          (Fin.castSucc_lt_last i).ne (σ.injective h)))
    have hf_inj : Function.Injective f := fun i₁ i₂ h => by
      have := congr_arg r.succAbove h
      rw [hf_spec, hf_spec] at this
      exact Fin.castSucc_injective _ (σ.injective this)
    (r, Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj))
  invFun := permSplitLastInv
  left_inv σ := by
    ext a
    refine Fin.lastCases ?_ (fun i => ?_) a
    · simp [permSplitLastInv, Fin.lastCases_last]
    · dsimp only [permSplitLastInv, Equiv.ofBijective_apply]
      rw [Fin.lastCases_castSucc]
      exact congr_arg Fin.val (Classical.choose_spec (Fin.exists_succAbove_eq
        (show σ (Fin.castSucc i) ≠ σ (Fin.last (d + 1)) from fun h =>
          (Fin.castSucc_lt_last i).ne (σ.injective h))))
  right_inv p := by
    rcases p with ⟨r, ρ⟩
    let σ := permSplitLastInv (r, ρ)
    have hσ_last : σ (Fin.last (d + 1)) = r := by
      simp [σ, permSplitLastInv, Fin.lastCases_last]
    have hσ_cast : ∀ i : Fin (d + 1), σ (Fin.castSucc i) = r.succAbove (ρ i) := fun i => by
      simp [σ, permSplitLastInv, Fin.lastCases_castSucc]
    apply Prod.ext
    · exact hσ_last
    · ext i
      apply congr_arg Fin.val
      apply r.succAbove_right_injective
      dsimp only [Equiv.ofBijective_apply]
      have hspec := Classical.choose_spec (Fin.exists_succAbove_eq
        (show σ (Fin.castSucc i) ≠ σ (Fin.last (d + 1)) from fun h =>
          (Fin.castSucc_lt_last i).ne (σ.injective h)))
      have hLHS : r.succAbove (Classical.choose (Fin.exists_succAbove_eq
          (show σ (Fin.castSucc i) ≠ σ (Fin.last (d + 1)) from fun h =>
            (Fin.castSucc_lt_last i).ne (σ.injective h)))) = σ (Fin.castSucc i) := by
        simpa [hσ_last] using hspec
      exact hLHS.trans (hσ_cast i)

/-- Key Face Identity 2: dropping the barycenter vertex `Fin.last (d + 1)` of `barySub v σ`
yields `barySub (simplexFace v r) ρ` where `(r, ρ) = permSplitLast d σ`. -/
lemma face_barySub_last {d : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : Fin (d + 2) → E) (σ : Equiv.Perm (Fin (d + 2))) :
    simplexFace (barySub v σ) (Fin.last (d + 1)) =
    barySub (simplexFace v (permSplitLast d σ).1) (permSplitLast d σ).2 := by
  funext j
  simp only [simplexFace, barySub, Fin.succAbove_last]
  congr 1
  have hspec : ∀ a : Fin (d + 1),
      ((permSplitLast d σ).1).succAbove ((permSplitLast d σ).2 a) = σ (Fin.castSucc a) := by
    intro a
    exact Classical.choose_spec (Fin.exists_succAbove_eq
      (show σ (Fin.castSucc a) ≠ σ (Fin.last (d + 1)) from fun h =>
        (Fin.castSucc_lt_last a).ne (σ.injective h)))
  refine Finset.sum_bij (fun a ha =>
      ⟨a.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at ha
        exact lt_of_le_of_lt ha j.2⟩) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at ha ⊢
    exact ha
  · intro a₁ _ a₂ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro b hb
    refine ⟨Fin.castSucc b, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hb ⊢
    exact hb
  · intro a ha
    rw [hspec]
    congr 1

/-- Any fixed-point-free involution preserving `f` makes `∑ x, f x` even. -/
lemma sum_mod_two_eq_zero_of_involution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ι) (hg_inv : ∀ x, g (g x) = x) (hg_ne : ∀ x, g x ≠ x)
    (f : ι → ℕ) (hf : ∀ x, f (g x) = f x) :
    (∑ x : ι, f x) % 2 = 0 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let A : Finset ι := Finset.univ.filter (fun x => (e x).1 < (e (g x)).1)
  let B : Finset ι := Finset.univ.filter (fun x => (e (g x)).1 < (e x).1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hunion : A ∪ B = Finset.univ := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hne : (e x).1 ≠ (e (g x)).1 := fun h => hg_ne x (e.injective (Fin.ext h)).symm
    omega
  have hsumB : ∑ x ∈ B, f x = ∑ x ∈ A, f x := by
    refine Finset.sum_bij (fun x _ => g x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, hg_inv] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ h
      have := congr_arg g h; simpa [hg_inv] using this
    · intro y hy
      refine ⟨g y, ?_, hg_inv y⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, hg_inv] at hy ⊢
      exact hy
    · intro x _; exact (hf x).symm
  have htot : ∑ x : ι, f x = 2 * ∑ x ∈ A, f x := by
    rw [← hunion, Finset.sum_union hdisj, hsumB]; ring
  rw [htot]
  omega

/-- Number of panchromatic (fully labelled `{0, ..., d}`) cells in the `m`-th barycentric
subdivision of `v : Fin (d + 1) → E` under labelling `L : E → ℕ`. -/
noncomputable def panchroCount {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : E → ℕ) : (d m : ℕ) → (Fin (d + 1) → E) → ℕ
  | d, 0, v =>
      if (Finset.univ.image (fun i : Fin (d + 1) => L (v i)) = Finset.range (d + 1)) then 1 else 0
  | d, m + 1, v =>
      ∑ σ : Equiv.Perm (Fin (d + 1)), panchroCount L d m (barySub v σ)

/-- Base `m = 0` parity lemma for a single `(d + 1)`-simplex with labels in `{0, ..., d + 1}`:
it is panchromatic iff it has an odd number of `{0, ..., d}`-labelled facets (specifically, 1 if
panchromatic, 2 if image is `{0, ..., d}`, and 0 otherwise). -/
lemma single_simplex_doors_mod_two {d : ℕ} (f : Fin (d + 2) → ℕ) (hf : ∀ i, f i < d + 2) :
    (if Finset.univ.image f = Finset.range (d + 2) then 1 else 0) % 2 =
    (∑ k : Fin (d + 2),
      if Finset.univ.image (fun i : Fin (d + 1) => f (k.succAbove i)) = Finset.range (d + 1)
      then 1 else 0) % 2 := by
  let S : Finset ℕ := Finset.univ.image f
  have hS_sub : S ⊆ Finset.range (d + 2) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr (hf i)
  have hface_eq : ∀ k : Fin (d + 2),
      Finset.univ.image (fun i : Fin (d + 1) => f (k.succAbove i)) =
      (Finset.univ.erase k).image f := by
    intro k
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨k.succAbove i, ⟨Fin.succAbove_ne k i, trivial⟩, rfl⟩
    · rintro ⟨j, ⟨hjk, _⟩, rfl⟩
      rcases Fin.exists_succAbove_eq hjk with ⟨i, hi⟩
      exact ⟨i, by rw [hi]⟩
  by_cases hsub : Finset.range (d + 1) ⊆ S
  · by_cases hlast : d + 1 ∈ S
    · -- S = range (d + 2), so f is injective and has exactly 1 door (the unique k with f k = d + 1)
      have hSeq : S = Finset.range (d + 2) := by
        refine Finset.Subset.antisymm hS_sub ?_
        intro y hy
        have hylt : y < d + 2 := Finset.mem_range.mp hy
        by_cases hy' : y = d + 1
        · subst hy'; exact hlast
        · exact hsub (Finset.mem_range.mpr (by omega))
      have hf_inj : Function.Injective f := by
        have hcard : (Finset.univ.image f).card = (Finset.univ : Finset (Fin (d + 2))).card := by
          change S.card = _; rw [hSeq, Finset.card_range, Finset.card_univ, Fintype.card_fin]
        have hinjOn := Finset.injOn_of_card_image_eq hcard
        intro a b hab
        exact hinjOn (Finset.mem_univ a) (Finset.mem_univ b) hab
      rcases Finset.mem_image.mp hlast with ⟨k₀, _, hk₀⟩
      have hdoor_iff : ∀ k : Fin (d + 2),
          (Finset.univ.erase k).image f = Finset.range (d + 1) ↔ k = k₀ := by
        intro k
        constructor
        · intro heq
          by_contra hne
          have hne' : k₀ ≠ k := fun h => hne h.symm
          have hmem : d + 1 ∈ (Finset.univ.erase k).image f :=
            Finset.mem_image.mpr ⟨k₀, Finset.mem_erase.mpr ⟨hne', Finset.mem_univ _⟩, hk₀⟩
          rw [heq, Finset.mem_range] at hmem
          omega
        · rintro rfl
          ext y
          simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_range]
          constructor
          · rintro ⟨j, hjk, rfl⟩
            have hne_val : f j ≠ d + 1 := fun h => hjk (hf_inj (h.trans hk₀.symm))
            have := hf j; omega
          · intro hylt
            have hyS : y ∈ S := hsub (Finset.mem_range.mpr hylt)
            rcases Finset.mem_image.mp hyS with ⟨j, _, rfl⟩
            exact ⟨j, fun h => by subst h; omega, rfl⟩
      simp_rw [hface_eq, hdoor_iff]
      simp [S] at hSeq
      simp [hSeq]
    · -- S = range (d + 1): exactly one value y₀ has fiber size 2, giving exactly 2 doors!
      have hSeq : S = Finset.range (d + 1) := by
        refine Finset.Subset.antisymm ?_ hsub
        intro y hy
        have hylt : y < d + 2 := Finset.mem_range.mp (hS_sub hy)
        have hyne : y ≠ d + 1 := fun h => hlast (h ▸ hy)
        exact Finset.mem_range.mpr (by omega)
      have hSne : S ≠ Finset.range (d + 2) := fun h => hlast (h ▸ Finset.mem_range.mpr (by omega))
      -- Count fibers: ∑_{y ∈ S} |f⁻¹(y)| = d + 2, |S| = d + 1, each fiber ≥ 1
      let fib : ℕ → Finset (Fin (d + 2)) := fun y => Finset.univ.filter (fun k => f k = y)
      have hfib_sum : ∑ y ∈ S, (fib y).card = d + 2 := by
        have hpart : (Finset.univ : Finset (Fin (d + 2))).card =
            ∑ y ∈ S, (fib y).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext k; simp [fib, S]
          · intro y₁ _ y₂ _ hne
            change Disjoint (fib y₁) (fib y₂)
            rw [Finset.disjoint_left]; intro k h1 h2
            simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact hne (h1.symm.trans h2)
        simpa using hpart.symm
      have hfib_pos : ∀ y ∈ S, 1 ≤ (fib y).card := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
        exact Finset.card_pos.mpr ⟨k, by simp [fib]⟩
      -- Excess sum ∑_{y ∈ S} (|fib y| - 1) = 1
      have hexcess : ∑ y ∈ S, ((fib y).card - 1) = 1 := by
        have h1 : ∑ y ∈ S, ((fib y).card - 1) + ∑ _y ∈ S, 1 = ∑ y ∈ S, (fib y).card := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y hy => ?_
          have := hfib_pos y hy; omega
        have hScard : S.card = d + 1 := by rw [hSeq, Finset.card_range]
        simp only [Finset.sum_const, smul_eq_mul, mul_one, hScard, hfib_sum] at h1
        omega
      -- There exists a unique y₀ ∈ S with (fib y₀).card - 1 = 1 (so (fib y₀).card = 2)
      have hex_y₀ : ∃ y₀ ∈ S, (fib y₀).card = 2 ∧ ∀ y ∈ S, y ≠ y₀ → (fib y).card = 1 := by
        have hne0 : ∑ y ∈ S, ((fib y).card - 1) ≠ 0 := by omega
        rcases Finset.exists_ne_zero_of_sum_ne_zero hne0 with ⟨y₀, hy₀S, hy₀ne⟩
        have hsplit : ((fib y₀).card - 1) + ∑ y ∈ S.erase y₀, ((fib y).card - 1) = 1 := by
          rw [← Finset.add_sum_erase S _ hy₀S] at hexcess; exact hexcess
        have hge1 : 1 ≤ (fib y₀).card - 1 := Nat.pos_of_ne_zero hy₀ne
        have hy₀_eq : (fib y₀).card = 2 := by have := hfib_pos y₀ hy₀S; omega
        have hrest0 : ∑ y ∈ S.erase y₀, ((fib y).card - 1) = 0 := by omega
        refine ⟨y₀, hy₀S, hy₀_eq, fun y hyS hyne => ?_⟩
        have hy_er : y ∈ S.erase y₀ := Finset.mem_erase.mpr ⟨hyne, hyS⟩
        have h0 : (fib y).card - 1 = 0 :=
          (Finset.sum_eq_zero_iff.mp hrest0) y hy_er
        have := hfib_pos y hyS; omega
      rcases hex_y₀ with ⟨y₀, hy₀S, hy₀_card, hother⟩
      -- A facet k is a door iff k ∈ fib y₀
      have hdoor_iff : ∀ k : Fin (d + 2),
          (Finset.univ.erase k).image f = Finset.range (d + 1) ↔ k ∈ fib y₀ := by
        intro k
        constructor
        · intro heq
          by_contra hnot
          have hfkS : f k ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ k)
          have hfk_ne : f k ≠ y₀ := fun h => hnot (by simp [fib, h])
          have hcard1 : (fib (f k)).card = 1 := hother (f k) hfkS hfk_ne
          have hmem : f k ∈ (Finset.univ.erase k).image f := by
            rw [heq, ← hSeq]; exact hfkS
          rcases Finset.mem_image.mp hmem with ⟨k', hk', hfk'⟩
          have hk'ne : k' ≠ k := (Finset.mem_erase.mp hk').1
          have h2 : 2 ≤ (fib (f k)).card := by
            have hsub2 : ({k, k'} : Finset (Fin (d + 2))) ⊆ fib (f k) := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> simp [fib, hfk']
            have hcard_pair : ({k, k'} : Finset (Fin (d + 2))).card = 2 :=
              Finset.card_pair hk'ne.symm
            have hle := Finset.card_le_card hsub2
            omega
          omega
        · intro hk
          rw [← hSeq]
          refine Finset.Subset.antisymm (Finset.image_subset_image (Finset.subset_univ _)) ?_
          intro y hyS
          by_cases hy : y = y₀
          · have hex2 : ∃ k' ∈ fib y₀, k' ≠ k := by
              have hcard_er : ((fib y₀).erase k).card = 1 := by
                rw [Finset.card_erase_of_mem hk, hy₀_card]
              rcases Finset.card_pos.mp (by omega : 0 < ((fib y₀).erase k).card) with ⟨k', hk'⟩
              exact ⟨k', (Finset.mem_erase.mp hk').2, (Finset.mem_erase.mp hk').1⟩
            rcases hex2 with ⟨k', hk'fib, hk'ne⟩
            simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hk'fib
            exact Finset.mem_image.mpr ⟨k', Finset.mem_erase.mpr ⟨hk'ne, Finset.mem_univ _⟩,
              hk'fib.trans hy.symm⟩
          · rcases Finset.mem_image.mp hyS with ⟨k', _, rfl⟩
            have hk'ne : k' ≠ k := fun h => by
              subst h
              simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact hy hk
            exact Finset.mem_image.mpr ⟨k', Finset.mem_erase.mpr ⟨hk'ne, Finset.mem_univ _⟩, rfl⟩
      simp_rw [hface_eq, hdoor_iff]
      have hLHS : (if Finset.univ.image f = Finset.range (d + 2) then 1 else 0) = 0 :=
        ite_eq_right_iff.mpr fun h => absurd h hSne
      have hRHS : (∑ k : Fin (d + 2), if k ∈ fib y₀ then 1 else 0) = 2 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, smul_eq_mul, mul_one, hy₀_card]
      rw [hLHS, hRHS]
  · -- range (d + 1) ⊄ S, so neither S nor any facet equals range (d + 1) or range (d + 2)
    have hSne : S ≠ Finset.range (d + 2) := fun h => hsub (by
      rw [h]; intro y hy; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hy; omega))
    have hno_door : ∀ k : Fin (d + 2),
        Finset.univ.image (fun i : Fin (d + 1) => f (k.succAbove i)) ≠ Finset.range (d + 1) := by
      intro k heq
      apply hsub
      rw [← heq, hface_eq]
      exact Finset.image_subset_image (Finset.subset_univ _)
    simp only [S] at hSne
    simp [hSne, hno_door]

/-- Exact modulo-2 parity identity across arbitrary dimension `d` and arbitrary subdivision
depth `m`: `panchroCount L (d + 1) m v ≡ ∑ k, panchroCount L d m (simplexFace v k) (mod 2)`
whenever `L` takes values in `{0, ..., d + 1}` on the simplex. -/
theorem panchroCount_mod_two {d : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : E → ℕ) (hL_bd : ∀ x, L x < d + 2) :
    ∀ (m : ℕ) (v : Fin (d + 2) → E),
      panchroCount L (d + 1) m v % 2 =
      (∑ k : Fin (d + 2), panchroCount L d m (simplexFace v k)) % 2
  | 0, v => by
      simp only [panchroCount, simplexFace]
      exact single_simplex_doors_mod_two (fun i => L (v i)) (fun i => hL_bd (v i))
  | m + 1, v => by
      simp only [panchroCount]
      have hstep1 :
          (∑ σ : Equiv.Perm (Fin (d + 2)), panchroCount L (d + 1) m (barySub v σ)) % 2 =
          (∑ σ : Equiv.Perm (Fin (d + 2)),
            ∑ k : Fin (d + 2), panchroCount L d m (simplexFace (barySub v σ) k)) % 2 := by
        rw [Finset.sum_nat_mod]
        conv_rhs => rw [Finset.sum_nat_mod]
        congr 1
        refine Finset.sum_congr rfl fun σ _ => panchroCount_mod_two L hL_bd m (barySub v σ)
      rw [hstep1, Finset.sum_comm, Fin.sum_univ_castSucc]
      -- Interior facets k = j.castSucc cancel modulo 2 via adjacent swap
      have hint_zero :
          (∑ j : Fin (d + 1), ∑ σ : Equiv.Perm (Fin (d + 2)),
            panchroCount L d m (simplexFace (barySub v σ) j.castSucc)) % 2 = 0 := by
        rw [Finset.sum_nat_mod]
        have hzero : ∀ j : Fin (d + 1),
            (∑ σ : Equiv.Perm (Fin (d + 2)),
              panchroCount L d m (simplexFace (barySub v σ) j.castSucc)) % 2 = 0 := by
          intro j
          let τ : Equiv.Perm (Fin (d + 2)) := Equiv.swap j.castSucc j.succ
          have hτ_ne : τ ≠ 1 := by
            intro h1
            have h0 := congr_arg (fun π : Equiv.Perm (Fin (d + 2)) => π j.castSucc) h1
            simp only [τ, Equiv.swap_apply_left, Equiv.Perm.one_apply] at h0
            have hval := congr_arg Fin.val h0
            simp only [Fin.val_succ, Fin.val_castSucc] at hval
            omega
          exact sum_mod_two_eq_zero_of_involution (fun σ => σ * τ)
            (fun σ => by simp [τ, mul_assoc])
            (fun σ h => hτ_ne (mul_left_cancel (h.trans (mul_one σ).symm)))
            (fun σ => panchroCount L d m (simplexFace (barySub v σ) j.castSucc))
            (fun σ => by rw [face_barySub_swap])
        simp [hzero]
      -- Boundary facet k = Fin.last (d + 1) matches the sum over all faces via permSplitLast
      have hbdry :
          ∑ σ : Equiv.Perm (Fin (d + 2)),
            panchroCount L d m (simplexFace (barySub v σ) (Fin.last (d + 1))) =
          ∑ r : Fin (d + 2), ∑ ρ : Equiv.Perm (Fin (d + 1)),
            panchroCount L d m (barySub (simplexFace v r) ρ) := by
        calc ∑ σ : Equiv.Perm (Fin (d + 2)),
              panchroCount L d m (simplexFace (barySub v σ) (Fin.last (d + 1)))
            = ∑ σ : Equiv.Perm (Fin (d + 2)),
              panchroCount L d m (barySub (simplexFace v (permSplitLast d σ).1) (permSplitLast d σ).2) := by
              refine Finset.sum_congr rfl fun σ _ => by rw [face_barySub_last]
          _ = ∑ p : Fin (d + 2) × Equiv.Perm (Fin (d + 1)),
              panchroCount L d m (barySub (simplexFace v p.1) p.2) :=
              Fintype.sum_equiv (permSplitLast d) _ _ (fun _ => rfl)
          _ = ∑ r : Fin (d + 2), ∑ ρ : Equiv.Perm (Fin (d + 1)),
              panchroCount L d m (barySub (simplexFace v r) ρ) := Fintype.sum_prod_type _
      rw [Nat.add_mod, hint_zero, zero_add, Nat.mod_mod, hbdry]

/-- Any cell generated by `m` steps of barycentric subdivision of `v` whose vertices all lie in
`InFace v S` has all vertices in `InFace v S`, so if `L` never takes a value `r` on `InFace v S`
with `r < d + 1`, then `panchroCount L d m v = 0`. -/
lemma panchroCount_eq_zero_of_missing_label {d D : ℕ} (L : (Fin D → ℝ) → ℕ)
    (v₀ : Fin (d + 1) → (Fin D → ℝ)) (S : Finset (Fin (d + 1)))
    {r : ℕ} (hr : r < d + 1) (hmiss : ∀ x, InFace v₀ S x → L x ≠ r) :
    ∀ (m : ℕ) (w : Fin (d + 1) → (Fin D → ℝ)),
      (∀ i, InFace v₀ S (w i)) → panchroCount L d m w = 0
  | 0, w, hw => by
      simp only [panchroCount]
      refine ite_eq_right_iff.mpr fun heq => ?_
      exfalso
      have hr_mem : r ∈ Finset.univ.image (fun i : Fin (d + 1) => L (w i)) := by
        rw [heq]; exact Finset.mem_range.mpr hr
      rcases Finset.mem_image.mp hr_mem with ⟨i, _, hi⟩
      exact hmiss (w i) (hw i) hi
  | m + 1, w, hw => by
      simp only [panchroCount]
      refine Finset.sum_eq_zero fun σ _ =>
        panchroCount_eq_zero_of_missing_label L v₀ S hr hmiss m (barySub w σ)
          (fun j => inFace_barySub hw σ j)

/-- **Sperner's Lemma on Iterated Barycentric Subdivision**: for every dimension `d`, every
subdivision depth `m`, every simplex `v : Fin (d + 1) → (Fin D → ℝ)`, and every Sperner-valid
labelling `L` (meaning `InFace v S x → ∃ i ∈ S, L x = i.1`), the number of panchromatic cells
is **odd**. -/
theorem sperner_barycentric_odd {D : ℕ} :
    ∀ (d m : ℕ) (v : Fin (d + 1) → (Fin D → ℝ)) (L : (Fin D → ℝ) → ℕ),
      (∀ x, L x < d + 1) →
      (∀ (S : Finset (Fin (d + 1))) (x : Fin D → ℝ), InFace v S x → ∃ i ∈ S, L x = i.1) →
      panchroCount L d m v % 2 = 1
  | 0, 0, v, L, _, hSp => by
      simp only [panchroCount]
      have h0 : L (v 0) = 0 := by
        rcases hSp {0} (v 0) (inFace_vertex v (by simp)) with ⟨i, _, hLi⟩
        have : i = 0 := Fin.ext (by omega)
        subst this; exact hLi
      have himg : Finset.univ.image (fun i : Fin 1 => L (v i)) = Finset.range 1 := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨i, rfl⟩; rw [Fin.eq_zero i, h0]; omega
        · intro hy; exact ⟨0, by rw [h0]; omega⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd himg h)]
  | 0, m + 1, v, L, hbd, hSp => by
      simp only [panchroCount]
      have hperm : ∀ σ : Equiv.Perm (Fin 1), σ = 1 := fun σ => by
        ext i; simp [Fin.eq_zero i]
      have hsub : barySub v 1 = v := by
        funext j
        have hj : j = 0 := Fin.eq_zero j
        subst hj
        simp [barySub]
      have hcard1 : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
        ext σ; simp [hperm σ]
      rw [hcard1, Finset.sum_singleton, hsub]
      exact sperner_barycentric_odd 0 m v L hbd hSp
  | d + 1, m, v, L, hbd, hSp => by
      rw [panchroCount_mod_two L hbd m v, Fin.sum_univ_castSucc]
      -- Every face opposite k = j.castSucc misses label j.1 < d + 1, so its panchroCount is 0!
      have hfaces0 : ∀ j : Fin (d + 1),
          panchroCount L d m (simplexFace v j.castSucc) = 0 := by
        intro j
        have hmiss : ∀ x, InFace (simplexFace v j.castSucc) Finset.univ x → L x ≠ j.1 := by
          intro x hx hEq
          have hx' : InFace v (Finset.univ.image j.castSucc.succAbove) x :=
            inFace_simplexFace v j.castSucc Finset.univ hx
          rcases hSp _ x hx' with ⟨a, ha, hLa⟩
          rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
          have hval : (j.castSucc.succAbove i).1 = j.castSucc.1 := by
            simpa [Fin.val_castSucc] using hLa.symm.trans hEq
          exact Fin.succAbove_ne j.castSucc i (Fin.ext hval)
        exact panchroCount_eq_zero_of_missing_label L (simplexFace v j.castSucc) Finset.univ
          j.2 hmiss m (simplexFace v j.castSucc) (fun i => inFace_vertex _ (Finset.mem_univ i))
      simp only [hfaces0, Finset.sum_const_zero, zero_add]
      -- On the last face (opposite Fin.last (d + 1)), L is Sperner-valid into {0, ..., d}!
      let L' : (Fin D → ℝ) → ℕ := fun x => if L x < d + 1 then L x else 0
      have hL'_bd : ∀ x, L' x < d + 1 := fun x => by dsimp only [L']; split_ifs <;> omega
      have hL'_eq_on_face : ∀ x, InFace (simplexFace v (Fin.last (d + 1))) Finset.univ x →
          L' x = L x := by
        intro x hx
        have hx' := inFace_simplexFace v (Fin.last (d + 1)) Finset.univ hx
        rcases hSp _ x hx' with ⟨a, ha, hLa⟩
        rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
        have hlt : L x < d + 1 := by
          rw [hLa, Fin.succAbove_last]; exact i.2
        dsimp only [L']
        exact ite_eq_left_iff.mpr (fun h => absurd hlt h)
      have hL'_Sp : ∀ (T : Finset (Fin (d + 1))) (x : Fin D → ℝ),
          InFace (simplexFace v (Fin.last (d + 1))) T x → ∃ i ∈ T, L' x = i.1 := by
        intro T x hx
        have hxU : InFace (simplexFace v (Fin.last (d + 1))) Finset.univ x :=
          inFace_mono (Finset.subset_univ T) hx
        rw [hL'_eq_on_face x hxU]
        have hx' := inFace_simplexFace v (Fin.last (d + 1)) T hx
        rcases hSp _ x hx' with ⟨a, ha, hLa⟩
        rcases Finset.mem_image.mp ha with ⟨i, hiT, rfl⟩
        exact ⟨i, hiT, by simpa [Fin.succAbove_last] using hLa⟩
      -- Since L and L' agree on every point of the last face, their panchroCounts agree!
      have hcount_congr : ∀ (m' : ℕ) (w : Fin (d + 1) → (Fin D → ℝ)),
          (∀ i, InFace (simplexFace v (Fin.last (d + 1))) Finset.univ (w i)) →
          panchroCount L d m' w = panchroCount L' d m' w := by
        intro m'
        induction m' with
        | zero =>
          intro w hw
          simp only [panchroCount]
          have heq : (Finset.univ.image fun i : Fin (d + 1) => L (w i)) =
              (Finset.univ.image fun i : Fin (d + 1) => L' (w i)) := by
            ext y
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor <;> rintro ⟨i, rfl⟩
            · exact ⟨i, (hL'_eq_on_face (w i) (hw i))⟩
            · exact ⟨i, (hL'_eq_on_face (w i) (hw i)).symm⟩
          rw [heq]
        | succ m' ih =>
          intro w hw
          simp only [panchroCount]
          exact Finset.sum_congr rfl fun σ _ => ih (barySub w σ) (fun j => inFace_barySub hw σ j)
      rw [hcount_congr m (simplexFace v (Fin.last (d + 1)))
          (fun i => inFace_vertex _ (Finset.mem_univ i))]
      exact sperner_barycentric_odd d m (simplexFace v (Fin.last (d + 1))) L' hL'_bd hL'_Sp

end SpernerParity

/-! ### 3. Diameter Contraction and Simplex Approximate Fixed-Point Theorem -/

section ApproxFixedPoint

/-- Maximum coordinatewise diameter bound `M` for a simplex `v : Fin (d + 1) → (Fin D → ℝ)`. -/
def SimplexDiamLe {d D : ℕ} (v : Fin (d + 1) → (Fin D → ℝ)) (M : ℝ) : Prop :=
  ∀ i j : Fin (d + 1), ∀ k : Fin D, |v i k - v j k| ≤ M

/-- One barycentric subdivision shrinks the coordinatewise diameter by at least `d / (d + 1)`. -/
lemma barySub_diam_le {d D : ℕ} {v : Fin (d + 1) → (Fin D → ℝ)} {M : ℝ} (hM : 0 ≤ M)
    (hdiam : SimplexDiamLe v M) (σ : Equiv.Perm (Fin (d + 1))) :
    SimplexDiamLe (barySub v σ) (((d : ℝ) / ((d : ℝ) + 1)) * M) := by
  have hord : ∀ p q : Fin (d + 1), p.1 ≤ q.1 → ∀ k : Fin D,
      |barySub v σ q k - barySub v σ p k| ≤ ((d : ℝ) / ((d : ℝ) + 1)) * M := by
    intro p q hpq k
    let Ap : Finset (Fin (d + 1)) := Finset.univ.filter (fun a : Fin (d + 1) => a.1 ≤ p.1)
    let Aq : Finset (Fin (d + 1)) := Finset.univ.filter (fun a : Fin (d + 1) => a.1 ≤ q.1)
    let Diff : Finset (Fin (d + 1)) := Finset.univ.filter (fun a : Fin (d + 1) => p.1 < a.1 ∧ a.1 ≤ q.1)
    have hAp_card : Ap.card = p.1 + 1 := card_filter_le_fin p
    have hAq_card : Aq.card = q.1 + 1 := card_filter_le_fin q
    have hdisj : Disjoint Ap Diff := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [Ap, Diff, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hunion : Ap ∪ Diff = Aq := by
      ext a
      simp only [Ap, Diff, Aq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hDiff_card : Diff.card = q.1 - p.1 := by
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, hAp_card, hAq_card] at this
      omega
    have hp1 : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
    have hq1 : (0 : ℝ) < (q.1 : ℝ) + 1 := by positivity
    -- Express barySub v σ q k - barySub v σ p k as (1/(q+1)) * ∑_{b ∈ Diff} (v(σ b) k - barySub v σ p k)
    have hdiff_eq : barySub v σ q k - barySub v σ p k =
        (1 / ((q.1 : ℝ) + 1)) * ∑ b ∈ Diff, (v (σ b) k - barySub v σ p k) := by
      have hsum_q : ∑ a ∈ Aq, v (σ a) k =
          ((p.1 : ℝ) + 1) * barySub v σ p k + ∑ b ∈ Diff, v (σ b) k := by
        rw [← hunion, Finset.sum_union hdisj]
        congr 1
        simp only [barySub, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Ap]
        field_simp [ne_of_gt hp1]
      have hdiff_sum : ∑ b ∈ Diff, (v (σ b) k - barySub v σ p k) =
          (∑ b ∈ Diff, v (σ b) k) - ((q.1 : ℝ) - (p.1 : ℝ)) * barySub v σ p k := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hDiff_card]
        have hcast : ((q.1 - p.1 : ℕ) : ℝ) = (q.1 : ℝ) - (p.1 : ℝ) := Nat.cast_sub hpq
        rw [hcast]
      have hq_eq : barySub v σ q k = (1 / ((q.1 : ℝ) + 1)) * ∑ a ∈ Aq, v (σ a) k := by
        simp [barySub, Aq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hq_eq, hsum_q, hdiff_sum]
      field_simp [ne_of_gt hq1]
      ring
    -- Each term |v(σ b) k - barySub v σ p k| ≤ M
    have hterm_le : ∀ b : Fin (d + 1), |v (σ b) k - barySub v σ p k| ≤ M := by
      intro b
      have hrep : v (σ b) k - barySub v σ p k =
          (1 / ((p.1 : ℝ) + 1)) * ∑ a ∈ Ap, (v (σ b) k - v (σ a) k) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hAp_card]
        simp only [barySub, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Ap]
        have hcast : ((p.1 + 1 : ℕ) : ℝ) = (p.1 : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        field_simp [ne_of_gt hp1]
      rw [hrep, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((p.1 : ℝ) + 1))]
      calc (1 / ((p.1 : ℝ) + 1)) * |∑ a ∈ Ap, (v (σ b) k - v (σ a) k)|
          ≤ (1 / ((p.1 : ℝ) + 1)) * ∑ a ∈ Ap, |v (σ b) k - v (σ a) k| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / ((p.1 : ℝ) + 1)) * ∑ _a ∈ Ap, M :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hdiam (σ b) (σ a) k) (by positivity)
        _ = (1 / ((p.1 : ℝ) + 1)) * (((p.1 : ℝ) + 1) * M) := by
            rw [Finset.sum_const, nsmul_eq_mul, hAp_card]; push_cast; ring
        _ = M := by field_simp [ne_of_gt hp1]
    rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((q.1 : ℝ) + 1))]
    have hratio : ((q.1 : ℝ) - (p.1 : ℝ)) / ((q.1 : ℝ) + 1) ≤ (d : ℝ) / ((d : ℝ) + 1) := by
      have hqd : (q.1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp q.2
      have hp0 : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
      have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      rw [div_le_div_iff₀ hq1 hd1]
      nlinarith
    calc (1 / ((q.1 : ℝ) + 1)) * |∑ b ∈ Diff, (v (σ b) k - barySub v σ p k)|
        ≤ (1 / ((q.1 : ℝ) + 1)) * ∑ b ∈ Diff, |v (σ b) k - barySub v σ p k| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / ((q.1 : ℝ) + 1)) * ∑ _b ∈ Diff, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hterm_le b) (by positivity)
      _ = (((q.1 : ℝ) - (p.1 : ℝ)) / ((q.1 : ℝ) + 1)) * M := by
          rw [Finset.sum_const, nsmul_eq_mul, hDiff_card, Nat.cast_sub hpq]; ring
      _ ≤ ((d : ℝ) / ((d : ℝ) + 1)) * M := mul_le_mul_of_nonneg_right hratio hM
  intro p q k
  rcases le_total p.1 q.1 with hle | hge
  · rw [abs_sub_comm]; exact hord p q hle k
  · exact hord q p hge k

/-- Extracting an explicit panchromatic sub-simplex from `panchroCount > 0`. -/
lemma exists_panchro_subsimplex {d D : ℕ} (L : (Fin D → ℝ) → ℕ)
    (v₀ : Fin (d + 1) → (Fin D → ℝ)) :
    ∀ (m : ℕ) (w : Fin (d + 1) → (Fin D → ℝ)) (M : ℝ),
      0 ≤ M → (∀ i, InFace v₀ Finset.univ (w i)) → SimplexDiamLe w M →
      panchroCount L d m w ≠ 0 →
      ∃ u : Fin (d + 1) → (Fin D → ℝ),
        (∀ i, InFace v₀ Finset.univ (u i)) ∧
        SimplexDiamLe u (((d : ℝ) / ((d : ℝ) + 1)) ^ m * M) ∧
        Finset.univ.image (fun i : Fin (d + 1) => L (u i)) = Finset.range (d + 1)
  | 0, w, M, _, hw, hdiam, hne => by
      simp only [panchroCount] at hne
      have himg : Finset.univ.image (fun i : Fin (d + 1) => L (w i)) = Finset.range (d + 1) := by
        by_contra hnot; simp [hnot] at hne
      exact ⟨w, hw, by simpa using hdiam, himg⟩
  | m + 1, w, M, hM, hw, hdiam, hne => by
      simp only [panchroCount] at hne
      rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨σ, _, hσne⟩
      have hM' : 0 ≤ ((d : ℝ) / ((d : ℝ) + 1)) * M := mul_nonneg (by positivity) hM
      rcases exists_panchro_subsimplex L v₀ m (barySub w σ) (((d : ℝ) / ((d : ℝ) + 1)) * M)
          hM' (fun j => inFace_barySub hw σ j) (barySub_diam_le hM hdiam σ) hσne with
        ⟨u, hu, hudiam, huimg⟩
      refine ⟨u, hu, ?_, huimg⟩
      have hpow : ((d : ℝ) / ((d : ℝ) + 1)) ^ m * (((d : ℝ) / ((d : ℝ) + 1)) * M) =
          ((d : ℝ) / ((d : ℝ) + 1)) ^ (m + 1) * M := by ring
      simpa [hpow] using hudiam

/-- Membership in the standard $d$-simplex $\Delta_d \subseteq \mathbb{R}^{d+1}$. -/
def InStdSimplex (d : ℕ) (x : Fin (d + 1) → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

/-- **Simplex Approximate Fixed-Point Theorem (§4.5)**: for every dimension `d`, every Lipschitz
constant `L ≥ 0`, every accuracy `ε > 0`, and every `L`-Lipschitz self-map `T` of the standard
$d$-simplex $\Delta_d$, there exists `x ∈ Δ_d` with `∀ i, |T x i - x i| ≤ ε`. -/
theorem simplex_approx_fixed_point (d : ℕ) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε)
    (T : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (hT_maps : ∀ x, InStdSimplex d x → InStdSimplex d (T x))
    (hT_lip : ∀ x y, InStdSimplex d x → InStdSimplex d y →
      ∀ δ : ℝ, (∀ j, |x j - y j| ≤ δ) → ∀ i, |T x i - T y i| ≤ L * δ) :
    ∃ x : Fin (d + 1) → ℝ, InStdSimplex d x ∧ ∀ i, |T x i - x i| ≤ ε := by
  classical
  -- Standard basis vertices e_i ∈ Δ_d
  let v : Fin (d + 1) → (Fin (d + 1) → ℝ) := fun i j => if j = i then 1 else 0
  have hinFace_iff : ∀ (S : Finset (Fin (d + 1))) (x : Fin (d + 1) → ℝ),
      InFace v S x → InStdSimplex d x ∧ ∀ i, i ∉ S → x i = 0 := by
    rintro S x ⟨w, hw0, hws, hw1, hxeq⟩
    have hx_eq_w : ∀ i, x i = w i := by
      intro i
      have := congr_fun hxeq i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v] at this
      simpa using this
    exact ⟨⟨fun i => by rw [hx_eq_w i]; exact hw0 i, by simp_rw [hx_eq_w]; exact hw1⟩,
      fun i hi => by rw [hx_eq_w i]; exact hws i hi⟩
  -- Sperner labelling: if x has some i with x i > T x i, pick the smallest such i;
  -- otherwise x is an exact fixed point, pick any i with x i > 0.
  let lab : (Fin (d + 1) → ℝ) → ℕ := fun x =>
    if h : ∃ i : Fin (d + 1), T x i < x i then (Classical.choose h).1
    else if h2 : ∃ i : Fin (d + 1), 0 < x i then (Classical.choose h2).1
    else 0
  have hlab_bd : ∀ x, lab x < d + 1 := by
    intro x; dsimp only [lab]; split_ifs with h1 h2
    · exact (Classical.choose h1).2
    · exact (Classical.choose h2).2
    · omega
  have hlab_Sp : ∀ (S : Finset (Fin (d + 1))) (x : Fin (d + 1) → ℝ),
      InFace v S x → ∃ i ∈ S, lab x = i.1 := by
    intro S x hx
    rcases hinFace_iff S x hx with ⟨hxS, hx0⟩
    dsimp only [lab]
    split_ifs with h1 h2
    · let i := Classical.choose h1
      have hi : T x i < x i := Classical.choose_spec h1
      have hiS : i ∈ S := by
        by_contra hnot
        have hxi0 : x i = 0 := hx0 i hnot
        have hTnn : 0 ≤ T x i := (hT_maps x hxS).1 i
        linarith
      exact ⟨i, hiS, rfl⟩
    · let i := Classical.choose h2
      have hi : 0 < x i := Classical.choose_spec h2
      have hiS : i ∈ S := by
        by_contra hnot
        have hxi0 : x i = 0 := hx0 i hnot
        linarith
      exact ⟨i, hiS, rfl⟩
    · exfalso
      have hle0 : ∀ i : Fin (d + 1), x i = 0 := fun i =>
        le_antisymm (not_lt.mp fun hpos => h2 ⟨i, hpos⟩) (hxS.1 i)
      have hsum0 : ∑ i : Fin (d + 1), x i = 0 := Finset.sum_eq_zero fun i _ => hle0 i
      linarith [hxS.2]
  -- Crucial property: at any x ∈ Δ_d with lab x = i.1, we have T x i ≤ x i!
  have hlab_le : ∀ (x : Fin (d + 1) → ℝ) (i : Fin (d + 1)),
      InStdSimplex d x → lab x = i.1 → T x i ≤ x i := by
    intro x i hxS hlab
    dsimp only [lab] at hlab
    by_cases h1 : ∃ j : Fin (d + 1), T x j < x j
    · simp only [h1, ↓reduceDIte] at hlab
      have hi_eq : Classical.choose h1 = i := Fin.ext hlab
      rw [← hi_eq]; exact le_of_lt (Classical.choose_spec h1)
    · -- No coordinate has T x j < x j, so since ∑ T x j = 1 = ∑ x j, T x j = x j for ALL j!
      have hge : ∀ j : Fin (d + 1), x j ≤ T x j := fun j => not_lt.mp fun hlt => h1 ⟨j, hlt⟩
      have hsum_eq : ∑ j : Fin (d + 1), (T x j - x j) = 0 := by
        rw [Finset.sum_sub_distrib, (hT_maps x hxS).2, hxS.2, sub_self]
      have hall0 : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))), T x j - x j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hge j))).mp hsum_eq
      have hi0 := hall0 i (Finset.mem_univ i)
      linarith
  -- Choose subdivision depth m so ((d/(d+1))^m) * (d * (1 + L) + 1) ≤ ε
  let C : ℝ := ((d : ℝ) + 1) * (1 + L)
  have hC_pos : 0 < C := by positivity
  have hratio_lt1 : (d : ℝ) / ((d : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < (d : ℝ) + 1)]; linarith
  have hratio_nn : 0 ≤ (d : ℝ) / ((d : ℝ) + 1) := by positivity
  have htend : Filter.Tendsto (fun m : ℕ => ((d : ℝ) / ((d : ℝ) + 1)) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt1
  have hev := (Metric.tendsto_atTop.mp htend) (ε / C) (div_pos hε hC_pos)
  rcases hev with ⟨m, hm⟩
  have hρ_le : ((d : ℝ) / ((d : ℝ) + 1)) ^ m ≤ ε / C := by
    have h1 := hm m (le_refl m)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hratio_nn m)] at h1
    exact le_of_lt h1
  -- Diameter of standard basis v is at most 1
  have hdiam_v : SimplexDiamLe v 1 := by
    intro i j k
    dsimp only [v]
    split_ifs <;> norm_num
  have hodd := sperner_barycentric_odd d m v lab hlab_bd hlab_Sp
  have hne : panchroCount lab d m v ≠ 0 := by omega
  rcases exists_panchro_subsimplex lab v m v 1 (by norm_num)
      (fun i => inFace_vertex v (Finset.mem_univ i)) hdiam_v hne with
    ⟨u, hu_face, hu_diam, hu_img⟩
  have hu_simp : ∀ a : Fin (d + 1), InStdSimplex d (u a) :=
    fun a => (hinFace_iff Finset.univ (u a) (hu_face a)).1
  let ρ : ℝ := ((d : ℝ) / ((d : ℝ) + 1)) ^ m
  have hu_diam' : SimplexDiamLe u ρ := by simpa [ρ] using hu_diam
  -- Pick x = u 0 ∈ Δ_d
  refine ⟨u 0, hu_simp 0, ?_⟩
  -- For every coordinate j, there exists a vertex u a with lab (u a) = j.1, so T (u a) j ≤ u a j
  have hlow : ∀ j : Fin (d + 1), -((1 + L) * ρ) ≤ u 0 j - T (u 0) j := by
    intro j
    have hj_mem : j.1 ∈ Finset.univ.image (fun a : Fin (d + 1) => lab (u a)) := by
      rw [hu_img]; exact Finset.mem_range.mpr j.2
    rcases Finset.mem_image.mp hj_mem with ⟨a, _, ha⟩
    have hTa_le : T (u a) j ≤ u a j := hlab_le (u a) j (hu_simp a) ha
    have hdiff_u : |u 0 j - u a j| ≤ ρ := hu_diam' 0 a j
    have hdiff_T : |T (u 0) j - T (u a) j| ≤ L * ρ :=
      hT_lip (u 0) (u a) (hu_simp 0) (hu_simp a) ρ (fun k => hu_diam' 0 a k) j
    have h1 := (abs_le.mp hdiff_u).1
    have h2 := (abs_le.mp hdiff_T).2
    linarith
  -- Since ∑_j (u 0 j - T (u 0) j) = 0, every coordinate difference is also ≤ d * (1 + L) * ρ
  have hhigh : ∀ j : Fin (d + 1), u 0 j - T (u 0) j ≤ (d : ℝ) * ((1 + L) * ρ) := by
    intro j
    have hsum0 : ∑ k : Fin (d + 1), (u 0 k - T (u 0) k) = 0 := by
      rw [Finset.sum_sub_distrib, (hu_simp 0).2, (hT_maps (u 0) (hu_simp 0)).2, sub_self]
    have hsplit : (u 0 j - T (u 0) j) +
        ∑ k ∈ Finset.univ.erase j, (u 0 k - T (u 0) k) = 0 := by
      have hadd := Finset.add_sum_erase Finset.univ (fun k => u 0 k - T (u 0) k) (Finset.mem_univ j)
      linarith
    have hsum_er : -((d : ℝ) * ((1 + L) * ρ)) ≤ ∑ k ∈ Finset.univ.erase j, (u 0 k - T (u 0) k) := by
      calc -((d : ℝ) * ((1 + L) * ρ))
          = ∑ _k ∈ Finset.univ.erase j, -((1 + L) * ρ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
            have : ((d + 1 - 1 : ℕ) : ℝ) = (d : ℝ) := by simp
            rw [this]; ring
        _ ≤ ∑ k ∈ Finset.univ.erase j, (u 0 k - T (u 0) k) :=
            Finset.sum_le_sum fun k _ => hlow k
    linarith
  intro i
  rw [abs_sub_comm, abs_le]
  have hρC : C * ρ ≤ ε := by
    have := (le_div_iff₀ hC_pos).mp hρ_le
    linarith
  have hρ_nn : 0 ≤ ρ := pow_nonneg hratio_nn m
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  dsimp only [C] at hρC
  constructor <;> nlinarith [hlow i, hhigh i]

end ApproxFixedPoint

end FractionalCliqueDecomp
