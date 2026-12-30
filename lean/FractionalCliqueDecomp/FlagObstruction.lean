module

public import FractionalCliqueDecomp.Basic
public import FractionalCliqueDecomp.FlagCertData
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic

/-!
# Theorem 4: Exact 5-Vertex Flag-SDP Obstruction and Two-Price Farkas Exclusion

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Proves **Theorem 4** on any nonempty finite simple graph `G` with minimum degree
$\delta(G) \ge 0.8038 |V(G)|$ (self-contained, zero external hypotheses or axioms):
1. `flag_red_edge_bound`: for every symmetric red edge subset $F \subseteq E(G)$ such that
   every $K_4$ in $G$ contains at most $k \in \{1, 2, 3, 4, 5\}$ red edges,
   $$k \frac{2 e(G)}{n^2} - 6 \frac{2 |F|}{n^2} \ge \varepsilon_k,$$
   with $(\varepsilon_1, \dots, \varepsilon_5) = (3/100, 3/50, 4/125, 2/25, 17/1000)$.
2. `bounded_ratio_farkas_obstruction` and `two_price_farkas_obstruction`: at
   $\delta(G) \ge 0.8038 n$, no symmetric nonzero Farkas separator can have magnitude ratios
   satisfying $(A/a)(B/b) \le 51/50 = 1.02$; in particular, no two-price Farkas separator exists.

All 792 $S_5$-orbit representatives of $3^{10}$, the Orbit-Stabilizer completeness count
$\sum_{r} 120/|\mathrm{Stab}(r)| = 59049$, the $S_3$-symmetrized degree trees, multiplier
nonnegativity, and all 5 exact integer Flag-SDP dual margins are verified directly in the Lean
kernel via `decide +kernel` (zero `native_decide`, zero external solvers).
-/

@[expose] public section

namespace FractionalCliqueDecomp

open FlagCertData

/-! ### 1. Base-3 Five-Vertex Encoding and Orbit-Stabilizer Completeness -/

section FlagEncoding

/-- Index of unordered pair `{u, v}` (`u ≠ v`) among the 10 pairs of `Fin 5` in lexicographic order. -/
def pairIdx5 (u v : Fin 5) : Nat :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  match a, b with
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3
  | 1, 2 => 4 | 1, 3 => 5 | 1, 4 => 6
  | 2, 3 => 7 | 2, 4 => 8
  | 3, 4 => 9
  | _, _ => 0

lemma pairIdx5_symm (u v : Fin 5) : pairIdx5 u v = pairIdx5 v u := by
  dsimp only [pairIdx5]; rw [Nat.min_comm, Nat.max_comm]

def pow3 (i : Nat) : Nat :=
  match i with
  | 0 => 1 | 1 => 3 | 2 => 9 | 3 => 27 | 4 => 81
  | 5 => 243 | 6 => 729 | 7 => 2187 | 8 => 6561 | 9 => 19683
  | _ => 59049

/-- Extract the base-3 color in `{0, 1, 2}` of pair `(u, v)` from a 10-trit code (`0` if `u = v`). -/
def col5 (code : Nat) (u v : Fin 5) : Nat :=
  if u = v then 0 else (code / pow3 (pairIdx5 u v)) % 3

lemma col5_symm (code : Nat) (u v : Fin 5) : col5 code u v = col5 code v u := by
  dsimp only [col5]
  by_cases h : u = v
  · subst h; simp
  · have h' : v ≠ u := Ne.symm h
    simp only [h, h', ↓reduceIte, pairIdx5_symm]

lemma col5_lt3 (code : Nat) (u v : Fin 5) : col5 code u v < 3 := by
  dsimp only [col5]; split_ifs
  · omega
  · exact Nat.mod_lt _ (by omega)

/-- Encode 10 base-3 colors back into a natural number `< 59049`. -/
def encode5 (c : Fin 5 → Fin 5 → Nat) : Nat :=
  c 0 1 + 3 * c 0 2 + 9 * c 0 3 + 27 * c 0 4 +
  81 * c 1 2 + 243 * c 1 3 + 729 * c 1 4 +
  2187 * c 2 3 + 6561 * c 2 4 + 19683 * c 3 4

lemma encode5_lt (c : Fin 5 → Fin 5 → Nat) (hc : ∀ u v, c u v < 3) :
    encode5 c < 59049 := by
  dsimp only [encode5]
  have h01 := hc 0 1; have h02 := hc 0 2; have h03 := hc 0 3; have h04 := hc 0 4
  have h12 := hc 1 2; have h13 := hc 1 3; have h14 := hc 1 4
  have h23 := hc 2 3; have h24 := hc 2 4; have h34 := hc 3 4
  omega

/-- Pre-decoded 10 base-3 edge colors of a 5-vertex code. -/
structure Trits10 where
  c01 : Nat
  c02 : Nat
  c03 : Nat
  c04 : Nat
  c12 : Nat
  c13 : Nat
  c14 : Nat
  c23 : Nat
  c24 : Nat
  c34 : Nat

def decodeTrits (code : Nat) : Trits10 :=
  let c01 := code % 3; let q1 := code / 3
  let c02 := q1 % 3; let q2 := q1 / 3
  let c03 := q2 % 3; let q3 := q2 / 3
  let c04 := q3 % 3; let q4 := q3 / 3
  let c12 := q4 % 3; let q5 := q4 / 3
  let c13 := q5 % 3; let q6 := q5 / 3
  let c14 := q6 % 3; let q7 := q6 / 3
  let c23 := q7 % 3; let q8 := q7 / 3
  let c24 := q8 % 3; let q9 := q8 / 3
  let c34 := q9 % 3
  ⟨c01, c02, c03, c04, c12, c13, c14, c23, c24, c34⟩

def colTN (t : Trits10) (u v : Nat) : Nat :=
  match u, v with
  | 0, 1 | 1, 0 => t.c01
  | 0, 2 | 2, 0 => t.c02
  | 0, 3 | 3, 0 => t.c03
  | 0, 4 | 4, 0 => t.c04
  | 1, 2 | 2, 1 => t.c12
  | 1, 3 | 3, 1 => t.c13
  | 1, 4 | 4, 1 => t.c14
  | 2, 3 | 3, 2 => t.c23
  | 2, 4 | 4, 2 => t.c24
  | 3, 4 | 4, 3 => t.c34
  | _, _ => 0

lemma colTN_decodeTrits (code : Nat) (u v : Fin 5) :
    colTN (decodeTrits code) u.1 v.1 = col5 code u v := by
  fin_cases u <;> fin_cases v
  all_goals dsimp only [colTN, decodeTrits, col5, pairIdx5, pow3]
  all_goals simp only [↓reduceIte, Nat.div_div_eq_div_mul]
  all_goals norm_num

lemma col5_encode5 (c : Fin 5 → Fin 5 → Nat) (hsymm : ∀ u v, c u v = c v u)
    (hdiag : ∀ u, c u u = 0) (hc : ∀ u v, c u v < 3) (u v : Fin 5) :
    col5 (encode5 c) u v = c u v := by
  have h01 := hc 0 1; have h02 := hc 0 2; have h03 := hc 0 3; have h04 := hc 0 4
  have h12 := hc 1 2; have h13 := hc 1 3; have h14 := hc 1 4
  have h23 := hc 2 3; have h24 := hc 2 4; have h34 := hc 3 4
  fin_cases u <;> fin_cases v
  all_goals dsimp only [col5, pairIdx5, pow3, encode5]
  all_goals try simp only [↓reduceIte, hdiag]
  all_goals norm_num
  all_goals try simp only [hsymm 1 0, hsymm 2 0, hsymm 2 1, hsymm 3 0, hsymm 3 1, hsymm 3 2,
    hsymm 4 0, hsymm 4 1, hsymm 4 2, hsymm 4 3]
  all_goals omega

/-- Pull back a 5-vertex code by a permutation `σ : Equiv.Perm (Fin 5)`. -/
def permCode (code : Nat) (σ : Equiv.Perm (Fin 5)) : Nat :=
  encode5 (fun u v => col5 code (σ u) (σ v))

lemma permCode_lt (code : Nat) (σ : Equiv.Perm (Fin 5)) : permCode code σ < 59049 :=
  encode5_lt _ (fun u v => col5_lt3 code (σ u) (σ v))

lemma col5_permCode (code : Nat) (σ : Equiv.Perm (Fin 5)) (u v : Fin 5) :
    col5 (permCode code σ) u v = col5 code (σ u) (σ v) :=
  col5_encode5 _ (fun a b => col5_symm code (σ a) (σ b))
    (fun a => by simp [col5]) (fun a b => col5_lt3 code (σ a) (σ b)) u v

lemma permCode_one {code : Nat} (hcode : code < 59049) : permCode code 1 = code := by
  dsimp only [permCode, encode5, Equiv.Perm.coe_one, id_eq, col5, pairIdx5, pow3]
  simp only [Fin.reduceEq, ↓reduceIte]
  norm_num; omega

lemma permCode_mul (code : Nat) (σ τ : Equiv.Perm (Fin 5)) :
    permCode (permCode code σ) τ = permCode code (σ * τ) := by
  show encode5 (fun u v => col5 (permCode code σ) (τ u) (τ v)) =
    encode5 (fun u v => col5 code ((σ * τ) u) ((σ * τ) v))
  congr 1; funext u v
  rw [col5_permCode]; rfl

/-- All 120 permutations of `Fin 5` as 5-tuples `(p0, p1, p2, p3, p4)`. -/
def allPerms5 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  let fs : List (Fin 5) := [0, 1, 2, 3, 4]
  fs.flatMap fun p0 =>
  (fs.filter (· != p0)).flatMap fun p1 =>
  (fs.filter (fun x => x != p0 && x != p1)).flatMap fun p2 =>
  (fs.filter (fun x => x != p0 && x != p1 && x != p2)).flatMap fun p3 =>
  (fs.filter (fun x => x != p0 && x != p1 && x != p2 && x != p3)).map fun p4 =>
    (p0, p1, p2, p3, p4)

lemma mem_allPerms5_of_perm (σ : Equiv.Perm (Fin 5)) :
    (σ 0, σ 1, σ 2, σ 3, σ 4) ∈ allPerms5 := by
  have hmem : ∀ x : Fin 5, x ∈ ([0, 1, 2, 3, 4] : List (Fin 5)) := fun x => by fin_cases x <;> simp
  dsimp only [allPerms5]
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, bne_iff_ne, Bool.and_eq_true]
  refine ⟨σ 0, hmem _, σ 1, ⟨hmem _, σ.injective.ne (by decide)⟩,
    σ 2, ⟨hmem _, ⟨σ.injective.ne (by decide), σ.injective.ne (by decide)⟩⟩,
    σ 3, ⟨hmem _, ⟨⟨σ.injective.ne (by decide), σ.injective.ne (by decide)⟩,
      σ.injective.ne (by decide)⟩⟩,
    σ 4, ⟨hmem _, ⟨⟨⟨σ.injective.ne (by decide), σ.injective.ne (by decide)⟩,
      σ.injective.ne (by decide)⟩, σ.injective.ne (by decide)⟩⟩, rfl⟩

lemma allPerms5_length : allPerms5.length = 120 := by decide +kernel

lemma allPerms5_nodup : allPerms5.Nodup := by decide +kernel

lemma allPerms5_toFinset_eq_image :
    allPerms5.toFinset =
      Finset.univ.image (fun σ : Equiv.Perm (Fin 5) => (σ 0, σ 1, σ 2, σ 3, σ 4)) := by
  let f : Equiv.Perm (Fin 5) → (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
    fun σ => (σ 0, σ 1, σ 2, σ 3, σ 4)
  have hf_inj : Function.Injective f := by
    intro σ τ h
    apply Equiv.ext; intro i
    fin_cases i
    · exact congr_arg Prod.fst h
    · exact congr_arg (fun t => t.2.1) h
    · exact congr_arg (fun t => t.2.2.1) h
    · exact congr_arg (fun t => t.2.2.2.1) h
    · exact congr_arg (fun t => t.2.2.2.2) h
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨σ, _, rfl⟩
    exact List.mem_toFinset.mpr (mem_allPerms5_of_perm σ)
  · rw [List.toFinset_card_of_nodup allPerms5_nodup, allPerms5_length,
        Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin]
    decide

lemma sum_perm_eq_allPerms5_map {M : Type*} [AddCommMonoid M]
    (F : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → M) :
    ∑ σ : Equiv.Perm (Fin 5), F (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) =
      (allPerms5.map (fun p => F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)).sum := by
  let f : Equiv.Perm (Fin 5) → (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
    fun σ => (σ 0, σ 1, σ 2, σ 3, σ 4)
  have hf_inj : Function.Injective f := by
    intro σ τ h; apply Equiv.ext; intro i; fin_cases i
    · exact congr_arg Prod.fst h
    · exact congr_arg (fun t => t.2.1) h
    · exact congr_arg (fun t => t.2.2.1) h
    · exact congr_arg (fun t => t.2.2.2.1) h
    · exact congr_arg (fun t => t.2.2.2.2) h
  have h1 : ∑ σ : Equiv.Perm (Fin 5), F (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) =
      ∑ p ∈ Finset.univ.image f, F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
    (Finset.sum_image (f := fun p : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 =>
      F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (fun a _ b _ h => hf_inj h)).symm
  rw [h1, ← allPerms5_toFinset_eq_image, List.sum_toFinset _ allPerms5_nodup]

/-- Linear-time strict-sortedness and `< 59049` checker on `List Nat`. -/
def isStrictSortedLt : List Nat → Bool
  | [] => true
  | [x] => decide (x < 59049)
  | x :: y :: rest => decide (x < y) && isStrictSortedLt (y :: rest)

lemma isStrictSortedLt_lt {L : List Nat} (h : isStrictSortedLt L = true) :
    ∀ x ∈ L, x < 59049 := by
  induction L with
  | nil => intro _ hx; cases hx
  | cons a tl ih =>
    cases tl with
    | nil =>
      intro x hx
      simp only [List.mem_singleton] at hx; subst hx
      simpa [isStrictSortedLt] using h
    | cons b tl' =>
      simp only [isStrictSortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact lt_trans h.1 (ih h.2 b List.mem_cons_self)
      · exact ih h.2 x hxtl

lemma isStrictSortedLt_step {L : List Nat} (h : isStrictSortedLt L = true) :
    ∀ (i : Nat) (hi : i + 1 < L.length), L[i]'(by omega) < L[i + 1]'hi := by
  induction L with
  | nil => intro i hi; simp at hi
  | cons a tl ih =>
    cases tl with
    | nil => intro i hi; simp at hi
    | cons b tl' =>
      simp only [isStrictSortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
      intro i hi
      cases i with
      | zero => exact h.1
      | succ k => exact ih h.2 k (by simpa using hi)

/-- MSB-first branch-and-bound stabilizer & minimality checker (level `p1`). -/
def btP1 (t : Trits10) (p4 p3 p2 : Nat) : List Nat → Nat → Nat
  | [], a1 => a1
  | p1 :: r1, a1 =>
    if p1 == p4 || p1 == p3 || p1 == p2 then btP1 t p4 p3 p2 r1 a1
    else
      let p0 := 10 - p4 - p3 - p2 - p1
      let c14 := colTN t p1 p4
      if c14 < t.c14 then 0
      else if c14 > t.c14 then btP1 t p4 p3 p2 r1 a1
      else let c13 := colTN t p1 p3
      if c13 < t.c13 then 0
      else if c13 > t.c13 then btP1 t p4 p3 p2 r1 a1
      else let c12 := colTN t p1 p2
      if c12 < t.c12 then 0
      else if c12 > t.c12 then btP1 t p4 p3 p2 r1 a1
      else let c04 := colTN t p0 p4
      if c04 < t.c04 then 0
      else if c04 > t.c04 then btP1 t p4 p3 p2 r1 a1
      else let c03 := colTN t p0 p3
      if c03 < t.c03 then 0
      else if c03 > t.c03 then btP1 t p4 p3 p2 r1 a1
      else let c02 := colTN t p0 p2
      if c02 < t.c02 then 0
      else if c02 > t.c02 then btP1 t p4 p3 p2 r1 a1
      else let c01 := colTN t p0 p1
      if c01 < t.c01 then 0
      else if c01 > t.c01 then btP1 t p4 p3 p2 r1 a1
      else btP1 t p4 p3 p2 r1 (a1 + 1)

def btP2 (t : Trits10) (p4 p3 : Nat) : List Nat → Nat → Nat
  | [], a2 => a2
  | p2 :: r2, a2 =>
    if p2 == p4 || p2 == p3 then btP2 t p4 p3 r2 a2
    else
      let c24 := colTN t p2 p4
      if c24 < t.c24 then 0
      else if c24 > t.c24 then btP2 t p4 p3 r2 a2
      else
        let c23 := colTN t p2 p3
        if c23 < t.c23 then 0
        else if c23 > t.c23 then btP2 t p4 p3 r2 a2
        else
          let s1 := btP1 t p4 p3 p2 [0, 1, 2, 3, 4] 1
          if s1 == 0 then 0 else btP2 t p4 p3 r2 (a2 + (s1 - 1))

def btP3 (t : Trits10) (p4 : Nat) : List Nat → Nat → Nat
  | [], a3 => a3
  | p3 :: r3, a3 =>
    if p3 == p4 then btP3 t p4 r3 a3
    else
      let c34 := colTN t p3 p4
      if c34 < t.c34 then 0
      else if c34 > t.c34 then btP3 t p4 r3 a3
      else
        let s2 := btP2 t p4 p3 [0, 1, 2, 3, 4] 1
        if s2 == 0 then 0 else btP3 t p4 r3 (a3 + (s2 - 1))

def btP4 (t : Trits10) : List Nat → Nat → Nat
  | [], acc => acc
  | p4 :: r4, acc =>
    let s3 := btP3 t p4 [0, 1, 2, 3, 4] 1
    if s3 == 0 then 0 else btP4 t r4 (acc + (s3 - 1))

/-- Returns `0` if any permutation yields a strictly smaller code, else `1 + |Stab(r)|`. -/
def checkRepBT (r : Nat) : Nat :=
  btP4 (decodeTrits r) [0, 1, 2, 3, 4] 1

/-- Check strict-sortedness `< 59049`, $S_5$-orbit minimality, and Orbit-Stabilizer sum `= 59049`. -/
def checkRepsComplete (reps : Array Nat) : Bool :=
  let sortedOk := isStrictSortedLt reps.toList
  let minAndSum := reps.toList.foldl (fun (acc : Bool × Nat) r =>
    if !acc.1 then acc
    else
      let res := checkRepBT r
      if res ≤ 1 then (false, 0)
      else
        let stab := res - 1
        (decide (120 % stab == 0), acc.2 + 120 / stab)
  ) (true, 0)
  sortedOk && minAndSum.1 && decide (minAndSum.2 == 59049)

set_option maxRecDepth 20000 in
lemma reps792_complete_bool : checkRepsComplete reps792 = true := by decide +kernel

-- Soundness of the MSB-first backtracking orbit checker `checkRepBT`!
private lemma perm_sum_five (σ : Equiv.Perm (Fin 5)) :
    (σ 0).1 + (σ 1).1 + (σ 2).1 + (σ 3).1 + (σ 4).1 = 10 := by
  have h1 : ∑ i : Fin 5, (σ i).1 = ∑ i : Fin 5, i.1 := Equiv.sum_comp σ (fun i : Fin 5 => i.1)
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two] at h1
  omega

private lemma decodeTrits_eq_self {r : Nat} (hr : r < 59049) :
    let t := decodeTrits r
    r = t.c01 + 3 * t.c02 + 9 * t.c03 + 27 * t.c04 + 81 * t.c12 +
        243 * t.c13 + 729 * t.c14 + 2187 * t.c23 + 6561 * t.c24 + 19683 * t.c34 ∧
    t.c01 < 3 ∧ t.c02 < 3 ∧ t.c03 < 3 ∧ t.c04 < 3 ∧ t.c12 < 3 ∧
    t.c13 < 3 ∧ t.c14 < 3 ∧ t.c23 < 3 ∧ t.c24 < 3 ∧ t.c34 < 3 := by
  dsimp only [decodeTrits]; omega

set_option maxHeartbeats 400000 in
private lemma btP1_sound {r : Nat} (hr : r < 59049) (p4 p3 p2 : Nat)
    (hp4 : p4 < 5) (hp3 : p3 < 5) (hp2 : p2 < 5) (h43 : p4 ≠ p3) (h42 : p4 ≠ p2) (h32 : p3 ≠ p2)
    (hc34 : colTN (decodeTrits r) p3 p4 = (decodeTrits r).c34)
    (hc24 : colTN (decodeTrits r) p2 p4 = (decodeTrits r).c24)
    (hc23 : colTN (decodeTrits r) p2 p3 = (decodeTrits r).c23) :
    ∀ (l1 : List Nat) (acc : Nat), l1.Nodup → (∀ x ∈ l1, x < 5) → 0 < acc →
      0 < btP1 (decodeTrits r) p4 p3 p2 l1 acc →
      (∀ σ : Equiv.Perm (Fin 5), (σ 4).1 = p4 → (σ 3).1 = p3 → (σ 2).1 = p2 → (σ 1).1 ∈ l1 →
        r ≤ permCode r σ) ∧
      btP1 (decodeTrits r) p4 p3 p2 l1 acc =
        acc + (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
          (σ 4).1 = p4 ∧ (σ 3).1 = p3 ∧ (σ 2).1 = p2 ∧ (σ 1).1 ∈ l1 ∧ permCode r σ = r)).card := by
  classical
  set t := decodeTrits r with ht_def
  have hdec := decodeTrits_eq_self hr
  dsimp only at hdec; rw [← ht_def] at hdec
  rcases hdec with ⟨hdec_eq, ht01, ht02, ht03, ht04, ht12, ht13, ht14, ht23, ht24, ht34⟩
  intro l1
  induction l1 with
  | nil =>
    intro acc _ _ _ _
    refine ⟨fun _ _ _ _ h => (by cases h), ?_⟩
    simp [btP1]
  | cons p1 rest ih =>
    intro acc hnodup hlt5 hacc hpos
    rw [List.nodup_cons] at hnodup
    have hp1_lt : p1 < 5 := hlt5 p1 List.mem_cons_self
    have hrest_lt : ∀ x ∈ rest, x < 5 := fun x hx => hlt5 x (List.mem_cons_of_mem _ hx)
    dsimp only [btP1] at hpos ⊢
    by_cases hskip : (p1 == p4 || p1 == p3 || p1 == p2) = true
    · simp only [hskip, ↓reduceIte] at hpos ⊢
      rcases ih acc hnodup.2 hrest_lt hacc hpos with ⟨hmin, hcard⟩
      have hne_sig : ∀ σ : Equiv.Perm (Fin 5), (σ 4).1 = p4 → (σ 3).1 = p3 → (σ 2).1 = p2 → (σ 1).1 ≠ p1 := by
        intro σ h4 h3 h2 heq
        simp only [Bool.or_eq_true, beq_iff_eq] at hskip
        rcases hskip with (h | h) | h
        · exact (σ.injective.ne (by decide : (1 : Fin 5) ≠ 4)) (Fin.ext (by omega))
        · exact (σ.injective.ne (by decide : (1 : Fin 5) ≠ 3)) (Fin.ext (by omega))
        · exact (σ.injective.ne (by decide : (1 : Fin 5) ≠ 2)) (Fin.ext (by omega))
      refine ⟨fun σ h4 h3 h2 hm => ?_, ?_⟩
      · rcases List.mem_cons.mp hm with rfl | hm'
        · exact absurd rfl (hne_sig σ h4 h3 h2)
        · exact hmin σ h4 h3 h2 hm'
      · rw [hcard]; congr 2; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons]
        constructor
        · rintro ⟨h4, h3, h2, hm, he⟩; exact ⟨h4, h3, h2, Or.inr hm, he⟩
        · rintro ⟨h4, h3, h2, rfl | hm, he⟩
          · exact absurd rfl (hne_sig σ h4 h3 h2)
          · exact ⟨h4, h3, h2, hm, he⟩
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
      have h14 : p1 ≠ p4 := by intro h; simp [h] at hskip
      have h13 : p1 ≠ p3 := by intro h; simp [h] at hskip
      have h12 : p1 ≠ p2 := by intro h; simp [h] at hskip
      set p0 := 10 - p4 - p3 - p2 - p1
      -- Helper: for ANY σ matching (p4, p3, p2, p1), its `permCode r σ` has exact trits `colTN t ...`!
      have hpc_form : ∀ σ : Equiv.Perm (Fin 5),
          (σ 4).1 = p4 → (σ 3).1 = p3 → (σ 2).1 = p2 → (σ 1).1 = p1 →
          (σ 0).1 = p0 ∧
          permCode r σ = colTN t p0 p1 + 3 * colTN t p0 p2 + 9 * colTN t p0 p3 + 27 * colTN t p0 p4 +
            81 * colTN t p1 p2 + 243 * colTN t p1 p3 + 729 * colTN t p1 p4 +
            2187 * t.c23 + 6561 * t.c24 + 19683 * t.c34 := fun σ h4 h3 h2 h1 => by
        have hp0 : (σ 0).1 = p0 := by have := perm_sum_five σ; dsimp only [p0]; omega
        refine ⟨hp0, ?_⟩
        dsimp only [permCode, encode5]
        simp only [← colTN_decodeTrits, h4, h3, h2, h1, hp0]
        change colTN t p0 p1 + 3 * colTN t p0 p2 + 9 * colTN t p0 p3 + 27 * colTN t p0 p4 +
            81 * colTN t p1 p2 + 243 * colTN t p1 p3 + 729 * colTN t p1 p4 +
            2187 * colTN t p2 p3 + 6561 * colTN t p2 p4 + 19683 * colTN t p3 p4 = _
        rw [hc23, hc24, hc34]
      have hcol_lt : ∀ u v : Nat, colTN t u v < 3 := fun u v => by
        dsimp only [colTN]; split <;> omega
      -- Helper: split filter on `p1 :: rest` into `{σ | σ 1 = p1} ∪ {σ | σ 1 ∈ rest}`
      have hsplit_card :
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
            (σ 4).1 = p4 ∧ (σ 3).1 = p3 ∧ (σ 2).1 = p2 ∧ (σ 1).1 ∈ p1 :: rest ∧ permCode r σ = r)).card =
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
            (σ 4).1 = p4 ∧ (σ 3).1 = p3 ∧ (σ 2).1 = p2 ∧ (σ 1).1 = p1 ∧ permCode r σ = r)).card +
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
            (σ 4).1 = p4 ∧ (σ 3).1 = p3 ∧ (σ 2).1 = p2 ∧ (σ 1).1 ∈ rest ∧ permCode r σ = r)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext σ; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, List.mem_cons]; tauto
        · rw [Finset.disjoint_left]; intro σ ha hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact hnodup.1 (ha.2.2.2.1 ▸ hb.2.2.2.1)
      -- Uniqueness of σ given (p4, p3, p2, p1): at most 1 (and in fact exactly 1!) permutation matches!
      have hcard_one : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
          (σ 4).1 = p4 ∧ (σ 3).1 = p3 ∧ (σ 2).1 = p2 ∧ (σ 1).1 = p1)).card = 1 := by
        have hp0_lt : p0 < 5 := by dsimp only [p0]; omega
        have h04 : p0 ≠ p4 := by dsimp only [p0]; omega
        have h03 : p0 ≠ p3 := by dsimp only [p0]; omega
        have h02 : p0 ≠ p2 := by dsimp only [p0]; omega
        have h01 : p0 ≠ p1 := by dsimp only [p0]; omega
        let f : Fin 5 → Fin 5 := fun i => match i with
          | 0 => ⟨p0, hp0_lt⟩ | 1 => ⟨p1, hp1_lt⟩ | 2 => ⟨p2, hp2⟩ | 3 => ⟨p3, hp3⟩ | 4 => ⟨p4, hp4⟩
        have hfv : ∀ x : Fin 5, (f x).1 = if x.1 = 0 then p0 else if x.1 = 1 then p1
            else if x.1 = 2 then p2 else if x.1 = 3 then p3 else p4 := fun x => by fin_cases x <;> rfl
        have hf_inj : Function.Injective f := by
          intro a b hab
          have hv := congr_arg Fin.val hab
          rw [hfv a, hfv b] at hv
          fin_cases a <;> fin_cases b <;> norm_num at hv <;> first | rfl | omega
        let σ0 : Equiv.Perm (Fin 5) := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
        rw [Finset.card_eq_one]
        refine ⟨σ0, ?_⟩
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h4, h3, h2, h1⟩
          have hp0_eq : (σ 0).1 = p0 := by have := perm_sum_five σ; dsimp only [p0]; omega
          ext i; fin_cases i <;> simp [σ0, f, hp0_eq, h1, h2, h3, h4]
        · rintro rfl; simp [σ0, f]
      -- Case-split on the 7 trit comparisons (c14, c13, c12, c04, c03, c02, c01)!
      have hgt_case : (∀ σ : Equiv.Perm (Fin 5), (σ 4).1 = p4 → (σ 3).1 = p3 → (σ 2).1 = p2 → (σ 1).1 = p1 →
            r < permCode r σ) →
          0 < btP1 t p4 p3 p2 rest acc →
          (∀ σ : Equiv.Perm (Fin 5), (σ 4).1 = p4 → (σ 3).1 = p3 → (σ 2).1 = p2 → (σ 1).1 ∈ p1 :: rest →
            r ≤ permCode r σ) ∧
          btP1 t p4 p3 p2 rest acc = acc + (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
            (σ 4).1 = p4 ∧ (σ 3).1 = p3 ∧ (σ 2).1 = p2 ∧ (σ 1).1 ∈ p1 :: rest ∧ permCode r σ = r)).card := by
        intro hgt hpos'
        rcases ih acc hnodup.2 hrest_lt hacc hpos' with ⟨hmin, hcard⟩
        refine ⟨fun σ h4 h3 h2 hm => ?_, ?_⟩
        · rcases List.mem_cons.mp hm with heq | hm'
          · exact le_of_lt (hgt σ h4 h3 h2 heq)
          · exact hmin σ h4 h3 h2 hm'
        · rw [hsplit_card, hcard]
          have h0 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
              (σ 4).1 = p4 ∧ (σ 3).1 = p3 ∧ (σ 2).1 = p2 ∧ (σ 1).1 = p1 ∧ permCode r σ = r)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro σ _; rintro ⟨h4, h3, h2, h1, heq⟩; have := hgt σ h4 h3 h2 h1; omega
          omega
      have hc01_lt := hcol_lt p0 p1; have hc02_lt := hcol_lt p0 p2; have hc03_lt := hcol_lt p0 p3
      have hc04_lt := hcol_lt p0 p4; have hc12_lt := hcol_lt p1 p2; have hc13_lt := hcol_lt p1 p3
      have hc14_lt := hcol_lt p1 p4
      by_cases h14l : colTN t p1 p4 < t.c14
      · simp only [h14l, ↓reduceIte] at hpos; omega
      simp only [h14l, ↓reduceIte] at hpos ⊢
      by_cases h14g : colTN t p1 p4 > t.c14
      · simp only [h14g, ↓reduceIte] at hpos ⊢
        exact hgt_case (fun σ h4 h3 h2 h1 => by have := (hpc_form σ h4 h3 h2 h1).2; omega) hpos
      simp only [h14g, ↓reduceIte] at hpos ⊢
      by_cases h13l : colTN t p1 p3 < t.c13
      · simp only [h13l, ↓reduceIte] at hpos; omega
      simp only [h13l, ↓reduceIte] at hpos ⊢
      by_cases h13g : colTN t p1 p3 > t.c13
      · simp only [h13g, ↓reduceIte] at hpos ⊢
        exact hgt_case (fun σ h4 h3 h2 h1 => by have := (hpc_form σ h4 h3 h2 h1).2; omega) hpos
      simp only [h13g, ↓reduceIte] at hpos ⊢
      by_cases h12l : colTN t p1 p2 < t.c12
      · simp only [h12l, ↓reduceIte] at hpos; omega
      simp only [h12l, ↓reduceIte] at hpos ⊢
      by_cases h12g : colTN t p1 p2 > t.c12
      · simp only [h12g, ↓reduceIte] at hpos ⊢
        exact hgt_case (fun σ h4 h3 h2 h1 => by have := (hpc_form σ h4 h3 h2 h1).2; omega) hpos
      simp only [h12g, ↓reduceIte] at hpos ⊢
      by_cases h04l : colTN t p0 p4 < t.c04
      · simp only [h04l, ↓reduceIte] at hpos; omega
      simp only [h04l, ↓reduceIte] at hpos ⊢
      by_cases h04g : colTN t p0 p4 > t.c04
      · simp only [h04g, ↓reduceIte] at hpos ⊢
        exact hgt_case (fun σ h4 h3 h2 h1 => by have := (hpc_form σ h4 h3 h2 h1).2; omega) hpos
      simp only [h04g, ↓reduceIte] at hpos ⊢
      by_cases h03l : colTN t p0 p3 < t.c03
      · simp only [h03l, ↓reduceIte] at hpos; omega
      simp only [h03l, ↓reduceIte] at hpos ⊢
      by_cases h03g : colTN t p0 p3 > t.c03
      · simp only [h03g, ↓reduceIte] at hpos ⊢
        exact hgt_case (fun σ h4 h3 h2 h1 => by have := (hpc_form σ h4 h3 h2 h1).2; omega) hpos
      simp only [h03g, ↓reduceIte] at hpos ⊢
      by_cases h02l : colTN t p0 p2 < t.c02
      · simp only [h02l, ↓reduceIte] at hpos; omega
      simp only [h02l, ↓reduceIte] at hpos ⊢
      by_cases h02g : colTN t p0 p2 > t.c02
      · simp only [h02g, ↓reduceIte] at hpos ⊢
        exact hgt_case (fun σ h4 h3 h2 h1 => by have := (hpc_form σ h4 h3 h2 h1).2; omega) hpos
      simp only [h02g, ↓reduceIte] at hpos ⊢
      by_cases h01l : colTN t p0 p1 < t.c01
      · simp only [h01l, ↓reduceIte] at hpos; omega
      simp only [h01l, ↓reduceIte] at hpos ⊢
      by_cases h01g : colTN t p0 p1 > t.c01
      · simp only [h01g, ↓reduceIte] at hpos ⊢
        exact hgt_case (fun σ h4 h3 h2 h1 => by have := (hpc_form σ h4 h3 h2 h1).2; omega) hpos
      simp only [h01g, ↓reduceIte] at hpos ⊢
      -- Equality case: all 10 trits match, so permCode r σ = r!
      have heq_pc : ∀ σ : Equiv.Perm (Fin 5), (σ 4).1 = p4 → (σ 3).1 = p3 → (σ 2).1 = p2 → (σ 1).1 = p1 →
          permCode r σ = r := fun σ h4 h3 h2 h1 => by
        have := (hpc_form σ h4 h3 h2 h1).2; omega
      rcases ih (acc + 1) hnodup.2 hrest_lt (by omega) hpos with ⟨hmin, hcard⟩
      refine ⟨fun σ h4 h3 h2 hm => ?_, ?_⟩
      · rcases List.mem_cons.mp hm with heq | hm'
        · exact le_of_eq (heq_pc σ h4 h3 h2 heq).symm
        · exact hmin σ h4 h3 h2 hm'
      · rw [hsplit_card, hcard]
        have h1c : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
            (σ 4).1 = p4 ∧ (σ 3).1 = p3 ∧ (σ 2).1 = p2 ∧ (σ 1).1 = p1 ∧ permCode r σ = r)).card = 1 := by
          rw [← hcard_one]; congr 1; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨a, b, c, d, _⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d, heq_pc σ a b c d⟩⟩
        omega

private lemma btP2_sound {r : Nat} (hr : r < 59049) (p4 p3 : Nat)
    (hp4 : p4 < 5) (hp3 : p3 < 5) (h43 : p4 ≠ p3)
    (hc34 : colTN (decodeTrits r) p3 p4 = (decodeTrits r).c34) :
    ∀ (l2 : List Nat) (acc : Nat), l2.Nodup → (∀ x ∈ l2, x < 5) → 0 < acc →
      0 < btP2 (decodeTrits r) p4 p3 l2 acc →
      (∀ σ : Equiv.Perm (Fin 5), (σ 4).1 = p4 → (σ 3).1 = p3 → (σ 2).1 ∈ l2 → r ≤ permCode r σ) ∧
      btP2 (decodeTrits r) p4 p3 l2 acc =
        acc + (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
          (σ 4).1 = p4 ∧ (σ 3).1 = p3 ∧ (σ 2).1 ∈ l2 ∧ permCode r σ = r)).card := by
  classical
  set t := decodeTrits r with ht_def
  have hdec := decodeTrits_eq_self hr
  intro l2
  induction l2 with
  | nil => intro acc _ _ _ _; refine ⟨fun _ _ _ h => (by cases h), by simp [btP2]⟩
  | cons p2 rest ih =>
    intro acc hnodup hlt5 hacc hpos
    rw [List.nodup_cons] at hnodup
    have hp2_lt : p2 < 5 := hlt5 p2 List.mem_cons_self
    have hrest_lt : ∀ x ∈ rest, x < 5 := fun x hx => hlt5 x (List.mem_cons_of_mem _ hx)
    dsimp only [btP2] at hpos ⊢
    by_cases hskip : (p2 == p4 || p2 == p3) = true
    · simp only [hskip, ↓reduceIte] at hpos ⊢
      rcases ih acc hnodup.2 hrest_lt hacc hpos with ⟨hmin, hcard⟩
      have hne_sig : ∀ σ : Equiv.Perm (Fin 5), (σ 4).1 = p4 → (σ 3).1 = p3 → (σ 2).1 ≠ p2 := by
        intro σ h4 h3 heq
        simp only [Bool.or_eq_true, beq_iff_eq] at hskip
        rcases hskip with h | h
        · exact (σ.injective.ne (by decide : (2 : Fin 5) ≠ 4)) (Fin.ext (by omega))
        · exact (σ.injective.ne (by decide : (2 : Fin 5) ≠ 3)) (Fin.ext (by omega))
      refine ⟨fun σ h4 h3 hm => ?_, ?_⟩
      · rcases List.mem_cons.mp hm with rfl | hm'
        · exact absurd rfl (hne_sig σ h4 h3)
        · exact hmin σ h4 h3 hm'
      · rw [hcard]; congr 2; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons]
        constructor
        · rintro ⟨h4, h3, hm, he⟩; exact ⟨h4, h3, Or.inr hm, he⟩
        · rintro ⟨h4, h3, rfl | hm, he⟩
          · exact absurd rfl (hne_sig σ h4 h3)
          · exact ⟨h4, h3, hm, he⟩
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
      have h24 : p4 ≠ p2 := by intro h; simp [h] at hskip
      have h23 : p3 ≠ p2 := by intro h; simp [h] at hskip
      have hsplit_card :
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
            (σ 4).1 = p4 ∧ (σ 3).1 = p3 ∧ (σ 2).1 ∈ p2 :: rest ∧ permCode r σ = r)).card =
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
            (σ 4).1 = p4 ∧ (σ 3).1 = p3 ∧ (σ 2).1 = p2 ∧ permCode r σ = r)).card +
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
            (σ 4).1 = p4 ∧ (σ 3).1 = p3 ∧ (σ 2).1 ∈ rest ∧ permCode r σ = r)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext σ; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, List.mem_cons]; tauto
        · rw [Finset.disjoint_left]; intro σ ha hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact hnodup.1 (ha.2.2.1 ▸ hb.2.2.1)
      have hgt_case : (∀ σ : Equiv.Perm (Fin 5), (σ 4).1 = p4 → (σ 3).1 = p3 → (σ 2).1 = p2 → r < permCode r σ) →
          0 < btP2 t p4 p3 rest acc →
          (∀ σ : Equiv.Perm (Fin 5), (σ 4).1 = p4 → (σ 3).1 = p3 → (σ 2).1 ∈ p2 :: rest → r ≤ permCode r σ) ∧
          btP2 t p4 p3 rest acc = acc + (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
            (σ 4).1 = p4 ∧ (σ 3).1 = p3 ∧ (σ 2).1 ∈ p2 :: rest ∧ permCode r σ = r)).card := by
        intro hgt hpos'
        rcases ih acc hnodup.2 hrest_lt hacc hpos' with ⟨hmin, hcard⟩
        refine ⟨fun σ h4 h3 hm => ?_, ?_⟩
        · rcases List.mem_cons.mp hm with heq | hm'
          · exact le_of_lt (hgt σ h4 h3 heq)
          · exact hmin σ h4 h3 hm'
        · rw [hsplit_card, hcard]
          have h0 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
              (σ 4).1 = p4 ∧ (σ 3).1 = p3 ∧ (σ 2).1 = p2 ∧ permCode r σ = r)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro σ _; rintro ⟨h4, h3, h2, heq⟩; have := hgt σ h4 h3 h2; omega
          omega
      dsimp only at hdec; rw [← ht_def] at hdec
      rcases hdec with ⟨hdec_eq, ht01, ht02, ht03, ht04, ht12, ht13, ht14, ht23, ht24, ht34⟩
      have hpc_ge : ∀ σ : Equiv.Perm (Fin 5), (σ 4).1 = p4 → (σ 3).1 = p3 → (σ 2).1 = p2 →
          2187 * colTN t p2 p3 + 6561 * colTN t p2 p4 + 19683 * t.c34 ≤ permCode r σ := fun σ h4 h3 h2 => by
        dsimp only [permCode, encode5]
        simp only [← colTN_decodeTrits, h4, h3, h2]
        change _ ≤ _ + _ + _ + _ + _ + _ + _ + 2187 * colTN t p2 p3 + 6561 * colTN t p2 p4 + 19683 * colTN t p3 p4
        rw [hc34]; omega
      split_ifs at hpos ⊢ with h24l h24g h23l h23g hs1
      all_goals try omega
      · exact hgt_case (fun σ h4 h3 h2 => by have := hpc_ge σ h4 h3 h2; omega) hpos
      · exact hgt_case (fun σ h4 h3 h2 => by have := hpc_ge σ h4 h3 h2; omega) hpos
      · have hs1_pos : 0 < btP1 t p4 p3 p2 [0, 1, 2, 3, 4] 1 := by
          have : btP1 t p4 p3 p2 [0, 1, 2, 3, 4] 1 ≠ 0 := by intro hz; simp [hz] at hs1
          omega
        rcases btP1_sound hr p4 p3 p2 hp4 hp3 hp2_lt h43 h24 h23 hc34
            (show colTN t p2 p4 = t.c24 by omega) (show colTN t p2 p3 = t.c23 by omega)
            [0, 1, 2, 3, 4] 1 (by decide) (by decide) (by omega) hs1_pos with ⟨h1min, h1card⟩
        rcases ih (acc + (btP1 t p4 p3 p2 [0, 1, 2, 3, 4] 1 - 1)) hnodup.2 hrest_lt (by omega) hpos with ⟨h2min, h2card⟩
        have hmem5 : ∀ x : Fin 5, x.1 ∈ ([0, 1, 2, 3, 4] : List Nat) := fun x => by fin_cases x <;> decide
        refine ⟨fun σ h4 h3 hm => ?_, ?_⟩
        · rcases List.mem_cons.mp hm with heq | hm'
          · exact h1min σ h4 h3 heq (hmem5 (σ 1))
          · exact h2min σ h4 h3 hm'
        · rw [hsplit_card, h2card, h1card]
          have hfeq : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
              (σ 4).1 = p4 ∧ (σ 3).1 = p3 ∧ (σ 2).1 = p2 ∧ (σ 1).1 ∈ ([0, 1, 2, 3, 4] : List Nat) ∧ permCode r σ = r)) =
            Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
              (σ 4).1 = p4 ∧ (σ 3).1 = p3 ∧ (σ 2).1 = p2 ∧ permCode r σ = r) := by
            ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem5 (σ 1)]
          rw [hfeq]; omega

private lemma btP3_sound {r : Nat} (hr : r < 59049) (p4 : Nat) (hp4 : p4 < 5) :
    ∀ (l3 : List Nat) (acc : Nat), l3.Nodup → (∀ x ∈ l3, x < 5) → 0 < acc →
      0 < btP3 (decodeTrits r) p4 l3 acc →
      (∀ σ : Equiv.Perm (Fin 5), (σ 4).1 = p4 → (σ 3).1 ∈ l3 → r ≤ permCode r σ) ∧
      btP3 (decodeTrits r) p4 l3 acc =
        acc + (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
          (σ 4).1 = p4 ∧ (σ 3).1 ∈ l3 ∧ permCode r σ = r)).card := by
  classical
  set t := decodeTrits r with ht_def
  have hdec := decodeTrits_eq_self hr
  intro l3
  induction l3 with
  | nil => intro acc _ _ _ _; refine ⟨fun _ _ h => (by cases h), by simp [btP3]⟩
  | cons p3 rest ih =>
    intro acc hnodup hlt5 hacc hpos
    rw [List.nodup_cons] at hnodup
    have hp3_lt : p3 < 5 := hlt5 p3 List.mem_cons_self
    have hrest_lt : ∀ x ∈ rest, x < 5 := fun x hx => hlt5 x (List.mem_cons_of_mem _ hx)
    dsimp only [btP3] at hpos ⊢
    by_cases hskip : (p3 == p4) = true
    · simp only [hskip, ↓reduceIte] at hpos ⊢
      rcases ih acc hnodup.2 hrest_lt hacc hpos with ⟨hmin, hcard⟩
      have hne_sig : ∀ σ : Equiv.Perm (Fin 5), (σ 4).1 = p4 → (σ 3).1 ≠ p3 := fun σ h4 heq => by
        simp only [beq_iff_eq] at hskip
        exact (σ.injective.ne (by decide : (3 : Fin 5) ≠ 4)) (Fin.ext (by omega))
      refine ⟨fun σ h4 hm => ?_, ?_⟩
      · rcases List.mem_cons.mp hm with rfl | hm'
        · exact absurd rfl (hne_sig σ h4)
        · exact hmin σ h4 hm'
      · rw [hcard]; congr 2; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons]
        constructor
        · rintro ⟨h4, hm, he⟩; exact ⟨h4, Or.inr hm, he⟩
        · rintro ⟨h4, rfl | hm, he⟩
          · exact absurd rfl (hne_sig σ h4)
          · exact ⟨h4, hm, he⟩
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
      have h43 : p4 ≠ p3 := by intro h; simp [h] at hskip
      have hsplit_card :
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
            (σ 4).1 = p4 ∧ (σ 3).1 ∈ p3 :: rest ∧ permCode r σ = r)).card =
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
            (σ 4).1 = p4 ∧ (σ 3).1 = p3 ∧ permCode r σ = r)).card +
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
            (σ 4).1 = p4 ∧ (σ 3).1 ∈ rest ∧ permCode r σ = r)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext σ; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, List.mem_cons]; tauto
        · rw [Finset.disjoint_left]; intro σ ha hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact hnodup.1 (ha.2.1 ▸ hb.2.1)
      dsimp only at hdec; rw [← ht_def] at hdec
      rcases hdec with ⟨hdec_eq, ht01, ht02, ht03, ht04, ht12, ht13, ht14, ht23, ht24, ht34⟩
      have hpc_ge : ∀ σ : Equiv.Perm (Fin 5), (σ 4).1 = p4 → (σ 3).1 = p3 →
          19683 * colTN t p3 p4 ≤ permCode r σ := fun σ h4 h3 => by
        dsimp only [permCode, encode5]; simp only [← colTN_decodeTrits, h4, h3]
        change 19683 * colTN t p3 p4 ≤ _ + 19683 * colTN t p3 p4; omega
      split_ifs at hpos ⊢ with h34l h34g hs2
      all_goals try omega
      · rcases ih acc hnodup.2 hrest_lt hacc hpos with ⟨hmin, hcard⟩
        refine ⟨fun σ h4 hm => ?_, ?_⟩
        · rcases List.mem_cons.mp hm with heq | hm'
          · have := hpc_ge σ h4 heq; omega
          · exact hmin σ h4 hm'
        · rw [hsplit_card, hcard]
          have h0 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
              (σ 4).1 = p4 ∧ (σ 3).1 = p3 ∧ permCode r σ = r)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro σ _; rintro ⟨h4, h3, heq⟩; have := hpc_ge σ h4 h3; omega
          omega
      · have hs2_pos : 0 < btP2 t p4 p3 [0, 1, 2, 3, 4] 1 := by
          have : btP2 t p4 p3 [0, 1, 2, 3, 4] 1 ≠ 0 := by intro hz; simp [hz] at hs2
          omega
        rcases btP2_sound hr p4 p3 hp4 hp3_lt h43 (show colTN t p3 p4 = t.c34 by omega) [0, 1, 2, 3, 4] 1
            (by decide) (by decide) (by omega) hs2_pos with ⟨h2min, h2card⟩
        rcases ih (acc + (btP2 t p4 p3 [0, 1, 2, 3, 4] 1 - 1)) hnodup.2 hrest_lt (by omega) hpos with ⟨h3min, h3card⟩
        have hmem5 : ∀ x : Fin 5, x.1 ∈ ([0, 1, 2, 3, 4] : List Nat) := fun x => by fin_cases x <;> decide
        refine ⟨fun σ h4 hm => ?_, ?_⟩
        · rcases List.mem_cons.mp hm with heq | hm'
          · exact h2min σ h4 heq (hmem5 (σ 2))
          · exact h3min σ h4 hm'
        · rw [hsplit_card, h3card, h2card]
          have hfeq : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
              (σ 4).1 = p4 ∧ (σ 3).1 = p3 ∧ (σ 2).1 ∈ ([0, 1, 2, 3, 4] : List Nat) ∧ permCode r σ = r)) =
            Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
              (σ 4).1 = p4 ∧ (σ 3).1 = p3 ∧ permCode r σ = r) := by
            ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem5 (σ 2)]
          rw [hfeq]; omega

private lemma btP4_sound {r : Nat} (hr : r < 59049) :
    ∀ (l4 : List Nat) (acc : Nat), l4.Nodup → (∀ x ∈ l4, x < 5) → 0 < acc →
      0 < btP4 (decodeTrits r) l4 acc →
      (∀ σ : Equiv.Perm (Fin 5), (σ 4).1 ∈ l4 → r ≤ permCode r σ) ∧
      btP4 (decodeTrits r) l4 acc =
        acc + (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
          (σ 4).1 ∈ l4 ∧ permCode r σ = r)).card := by
  classical
  set t := decodeTrits r
  intro l4
  induction l4 with
  | nil => intro acc _ _ _ _; refine ⟨fun _ h => (by cases h), by simp [btP4]⟩
  | cons p4 rest ih =>
    intro acc hnodup hlt5 hacc hpos
    rw [List.nodup_cons] at hnodup
    have hp4_lt : p4 < 5 := hlt5 p4 List.mem_cons_self
    have hrest_lt : ∀ x ∈ rest, x < 5 := fun x hx => hlt5 x (List.mem_cons_of_mem _ hx)
    dsimp only [btP4] at hpos ⊢
    split_ifs at hpos ⊢ with hs3
    · omega
    · have hs3_pos : 0 < btP3 t p4 [0, 1, 2, 3, 4] 1 := by
        have : btP3 t p4 [0, 1, 2, 3, 4] 1 ≠ 0 := by intro hz; simp [hz] at hs3
        omega
      rcases btP3_sound hr p4 hp4_lt [0, 1, 2, 3, 4] 1 (by decide) (by decide) (by omega) hs3_pos with ⟨h3min, h3card⟩
      rcases ih (acc + (btP3 t p4 [0, 1, 2, 3, 4] 1 - 1)) hnodup.2 hrest_lt (by omega) hpos with ⟨h4min, h4card⟩
      have hmem5 : ∀ x : Fin 5, x.1 ∈ ([0, 1, 2, 3, 4] : List Nat) := fun x => by fin_cases x <;> decide
      have hsplit_card :
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => (σ 4).1 ∈ p4 :: rest ∧ permCode r σ = r)).card =
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => (σ 4).1 = p4 ∧ permCode r σ = r)).card +
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => (σ 4).1 ∈ rest ∧ permCode r σ = r)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext σ; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, List.mem_cons]; tauto
        · rw [Finset.disjoint_left]; intro σ ha hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact hnodup.1 (ha.1 ▸ hb.1)
      refine ⟨fun σ hm => ?_, ?_⟩
      · rcases List.mem_cons.mp hm with heq | hm'
        · exact h3min σ heq (hmem5 (σ 3))
        · exact h4min σ hm'
      · rw [hsplit_card, h4card, h3card]
        have hfeq : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
            (σ 4).1 = p4 ∧ (σ 3).1 ∈ ([0, 1, 2, 3, 4] : List Nat) ∧ permCode r σ = r)) =
          Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => (σ 4).1 = p4 ∧ permCode r σ = r) := by
          ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem5 (σ 3)]
        rw [hfeq]; omega

private lemma exists_rep_of_checkRepsComplete (reps : Array Nat) (hchk : checkRepsComplete reps = true)
    (code : Nat) (hcode : code < 59049) :
    ∃ (i : Fin reps.size) (σ : Equiv.Perm (Fin 5)), permCode code σ = reps[i] := by
  classical
  dsimp only [checkRepsComplete] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hsorted, hmin_all⟩, hsum_eq⟩
  have hlt_59049 : ∀ i : Fin reps.size, reps[i] < 59049 := fun i =>
    isStrictSortedLt_lt hsorted reps[i] (by
      have : reps[i] = reps.toList[i.1]'(by simp) := rfl
      rw [this]; exact List.getElem_mem _)
  have hstep_lt : ∀ (i : Nat) (hi : i + 1 < reps.size), reps[i] < reps[i + 1] := fun i hi =>
    isStrictSortedLt_step hsorted i (by simpa using hi)
  have hstrict : StrictMono (fun i : Fin reps.size => reps[i]) := by
    intro a b hab
    have : ∀ d : Nat, ∀ a0 : Nat, (ha : a0 + d < reps.size) →
        d > 0 → reps[a0]'(by omega) < reps[a0 + d]'ha := by
      intro d; induction d with
      | zero => intro _ _ h0; omega
      | succ d ih =>
        intro a0 ha _
        by_cases hd0 : d = 0
        · subst hd0; exact hstep_lt a0 ha
        · exact lt_trans (ih a0 (by omega) (by omega)) (hstep_lt (a0 + d) (by omega))
    have hsub : a.1 + (b.1 - a.1) = b.1 := by omega
    have hres := this (b.1 - a.1) a.1 (by omega) (by omega)
    convert hres using 1; simp [hsub]
  have houter : ∀ (L : List Nat) (b0 : Bool) (s0 : Nat),
      (L.foldl (fun (acc : Bool × Nat) r =>
        if !acc.1 then acc
        else
          let res := checkRepBT r
          if res ≤ 1 then (false, 0)
          else
            let stab := res - 1
            (decide (120 % stab == 0), acc.2 + 120 / stab)
      ) (b0, s0)).1 = true →
      b0 = true ∧
      (∀ r ∈ L, 1 < checkRepBT r ∧ 120 % (checkRepBT r - 1) = 0) ∧
      (L.foldl (fun (acc : Bool × Nat) r =>
        if !acc.1 then acc
        else
          let res := checkRepBT r
          if res ≤ 1 then (false, 0)
          else
            let stab := res - 1
            (decide (120 % stab == 0), acc.2 + 120 / stab)
      ) (b0, s0)).2 = s0 + (L.map (fun r => 120 / (checkRepBT r - 1))).sum := by
    intro L; induction L with
    | nil => intro b0 s0 h; simp at h ⊢; exact h
    | cons r tl ih =>
      intro b0 s0 h
      simp only [List.foldl_cons] at h ⊢
      have hstay : ∀ (M : List Nat) (s : Nat),
          (M.foldl (fun (acc : Bool × Nat) r =>
            if !acc.1 then acc
            else
              let res := checkRepBT r
              if res ≤ 1 then (false, 0)
              else
                let stab := res - 1
                (decide (120 % stab == 0), acc.2 + 120 / stab)
          ) (false, s)).1 = false := by
        intro M; induction M with
        | nil => intro _; rfl
        | cons _ m ihM => intro s; simp only [List.foldl_cons, Bool.not_false, ↓reduceIte]; exact ihM s
      by_cases hb0 : b0 = true
      · subst hb0
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hle : checkRepBT r ≤ 1
        · simp only [hle, ↓reduceIte] at h; rw [hstay] at h; cases h
        · simp only [hle, ↓reduceIte] at h ⊢
          rcases ih _ _ h with ⟨hstep, htl_all, htl_sum⟩
          simp only [decide_eq_true_eq, beq_iff_eq] at hstep
          refine ⟨trivial, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hxtl
            · exact ⟨by omega, hstep⟩
            · exact htl_all x hxtl
          · rw [htl_sum, List.map_cons, List.sum_cons]; omega
      · have hbf : b0 = false := Bool.eq_false_iff.mpr hb0
        subst hbf; simp only [Bool.not_false, ↓reduceIte] at h; rw [hstay] at h; cases h
  rcases houter reps.toList true 0 hmin_all with ⟨_, hreps_prop, hsum_list⟩
  simp only [beq_iff_eq] at hsum_list
  rw [hsum_list, Nat.zero_add] at hsum_eq
  have hrep_spec : ∀ i : Fin reps.size,
      (∀ σ : Equiv.Perm (Fin 5), reps[i] ≤ permCode reps[i] σ) ∧
      checkRepBT reps[i] - 1 = (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
        permCode reps[i] σ = reps[i])).card := fun i => by
    have hr_mem : reps[i] ∈ reps.toList := by
      have : reps[i] = reps.toList[i.1]'(by simp) := rfl
      rw [this]; exact List.getElem_mem _
    have hgt1 := (hreps_prop reps[i] hr_mem).1
    dsimp only [checkRepBT] at hgt1
    rcases btP4_sound (hlt_59049 i) [0, 1, 2, 3, 4] 1 (by decide) (by decide) (by omega) (by omega) with ⟨hmin, hcard⟩
    have hmem5 : ∀ x : Fin 5, x.1 ∈ ([0, 1, 2, 3, 4] : List Nat) := fun x => by fin_cases x <;> decide
    refine ⟨fun σ => hmin σ (hmem5 (σ 4)), ?_⟩
    dsimp only [checkRepBT]
    rw [hcard]
    have hfeq : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
        (σ 4).1 ∈ ([0, 1, 2, 3, 4] : List Nat) ∧ permCode reps[i] σ = reps[i])) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => permCode reps[i] σ = reps[i]) := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem5 (σ 4)]
    rw [hfeq]; omega
  let orb (r : Nat) : Finset (Fin 59049) :=
    Finset.univ.image (fun σ : Equiv.Perm (Fin 5) => ⟨permCode r σ, permCode_lt r σ⟩)
  have horb_card : ∀ (i : Fin reps.size),
      (orb reps[i]).card = 120 / (checkRepBT reps[i] - 1) := by
    intro i
    let r := reps[i]
    have hr_lt : r < 59049 := hlt_59049 i
    have hr_mem : r ∈ reps.toList := by
      have : r = reps.toList[i.1]'(by simp) := rfl
      rw [this]; exact List.getElem_mem _
    have hr_gt1 := (hreps_prop r hr_mem).1
    have hstab_eq := (hrep_spec i).2
    have hfib : ∀ y ∈ orb r,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
          (⟨permCode r σ, permCode_lt r σ⟩ : Fin 59049) = y)).card = checkRepBT r - 1 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨σ₀, _, rfl⟩
      rw [hstab_eq]
      refine Finset.card_bij (fun σ _ => σ * σ₀⁻¹) ?_ ?_ ?_
      · intro σ hσ
        have heq : permCode r σ = permCode r σ₀ := congr_arg Fin.val (Finset.mem_filter.mp hσ).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← permCode_mul, heq, permCode_mul, mul_inv_cancel, permCode_one hr_lt]
      · intro a _ b _ hab; exact mul_right_cancel hab
      · intro τ hτ
        have heq : permCode r τ = r := (Finset.mem_filter.mp hτ).2
        refine ⟨τ * σ₀, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.ext (show permCode r (τ * σ₀) = permCode r σ₀ by rw [← permCode_mul, heq])
    have htot : (Finset.univ : Finset (Equiv.Perm (Fin 5))).card =
        ∑ y ∈ orb r, (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
          (⟨permCode r σ, permCode_lt r σ⟩ : Fin 59049) = y)).card := by
      rw [← Finset.card_biUnion]
      · refine congrArg Finset.card ?_
        ext σ
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        exact ⟨⟨permCode r σ, permCode_lt r σ⟩, Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩, rfl⟩
      · intro y1 _ y2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro σ h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin] at htot
    have h120 : Nat.factorial 5 = 120 := by decide
    rw [h120] at htot
    have hpos_st : checkRepBT r - 1 ≠ 0 := by omega
    exact (Nat.eq_div_of_mul_eq_left hpos_st htot.symm)
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin reps.size)) : Set (Fin reps.size))
      (fun i => orb reps[i]) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.mp hy1 with ⟨σ₁, _, h1⟩
    rcases Finset.mem_image.mp hy2 with ⟨σ₂, _, h2⟩
    have heq : permCode reps[i] σ₁ = permCode reps[j] σ₂ :=
      congr_arg Fin.val (h1.trans h2.symm)
    have hle1 : reps[i] ≤ reps[j] := by
      have h1' := (hrep_spec i).1 (σ₁ * σ₂⁻¹)
      have hpc : permCode reps[i] (σ₁ * σ₂⁻¹) = reps[j] := by
        rw [← permCode_mul, heq, permCode_mul, mul_inv_cancel, permCode_one (hlt_59049 j)]
      exact hpc ▸ h1'
    have hle2 : reps[j] ≤ reps[i] := by
      have h2' := (hrep_spec j).1 (σ₂ * σ₁⁻¹)
      have hpc : permCode reps[j] (σ₂ * σ₁⁻¹) = reps[i] := by
        rw [← permCode_mul, ← heq, permCode_mul, mul_inv_cancel, permCode_one (hlt_59049 i)]
      exact hpc ▸ h2'
    exact hij (hstrict.injective (le_antisymm hle1 hle2))
  have hunion : (Finset.univ.biUnion (fun i : Fin reps.size => orb reps[i])) =
      (Finset.univ : Finset (Fin 59049)) := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun i _ => horb_card i),
        Finset.card_univ, Fintype.card_fin]
    have hlist_sum : ∑ i : Fin reps.size, (120 / (checkRepBT reps[i] - 1)) =
        (reps.toList.map (fun r => 120 / (checkRepBT r - 1))).sum := by
      rw [← List.sum_ofFn]
      congr 1; apply List.ext_getElem
      · simp
      · intro k hk1 hk2; simp
    rw [hlist_sum, hsum_eq]
  have hmem : (⟨code, hcode⟩ : Fin 59049) ∈
      Finset.univ.biUnion (fun i : Fin reps.size => orb reps[i]) := by
    rw [hunion]; exact Finset.mem_univ _
  rcases Finset.mem_biUnion.mp hmem with ⟨i, _, horb⟩
  rcases Finset.mem_image.mp horb with ⟨τ, _, hτ⟩
  have hcode_eq : permCode reps[i] τ = code := congr_arg Fin.val hτ
  refine ⟨i, τ⁻¹, ?_⟩
  rw [← hcode_eq, permCode_mul, mul_inv_cancel, permCode_one (hlt_59049 i)]

/-- **Orbit-Stabilizer Completeness**: every 5-vertex 3-colored code `< 59049` lies in the
$S_5$-orbit of some canonical representative `r ∈ reps792`. -/
theorem exists_rep792_of_lt (code : Nat) (hcode : code < 59049) :
    ∃ (i : Fin reps792.size) (σ : Equiv.Perm (Fin 5)), permCode code σ = reps792[i] :=
  exists_rep_of_checkRepsComplete reps792 reps792_complete_bool code hcode

end FlagEncoding

/-! ### 2. Literal `GTree` Factored $S_5$-Sums and Exact Kernel Certificate Checks -/

section FlagCertVerification

lemma GTree.get_prop_of_all {α : Type} {p : α → Bool} {T : GTree α} (h : T.all p = true) :
    ∀ half idx, p (T.get half idx) = true := by
  induction T with
  | L v => intro _ _; exact h
  | N l r ihl ihr =>
    intro half idx
    simp only [GTree.all, Bool.and_eq_true] at h
    dsimp only [GTree.get]
    split_ifs
    · exact ihl h.1 _ _
    · exact ihr h.2 _ _

/-- Base-3 encoding of the 6 edges of the 4-vertex pattern `(v0, v1, v2, v3)`. -/
def pat4Of (code : Nat) (v0 v1 v2 v3 : Fin 5) : Nat :=
  col5 code v0 v1 + 3 * col5 code v0 v2 + 9 * col5 code v0 v3 +
  27 * col5 code v1 v2 + 81 * col5 code v1 v3 + 243 * col5 code v2 v3

/-- Permute the 3 non-root vertices `(1, 2, 3)` of a 4-vertex pattern code `< 729`. -/
def perm4Pat (pat : Nat) (a b c : Nat) : Nat :=
  let c01 := pat % 3
  let c02 := (pat / 3) % 3
  let c03 := (pat / 9) % 3
  let c12 := (pat / 27) % 3
  let c13 := (pat / 81) % 3
  let c23 := (pat / 243) % 3
  let c0 (i : Nat) : Nat := match i with | 0 => c01 | 1 => c02 | _ => c03
  let cPair (i j : Nat) : Nat :=
    match min i j, max i j with
    | 0, 1 => c12 | 0, 2 => c13 | 1, 2 => c23 | _, _ => 0
  c0 a + 3 * (c0 b + 3 * (c0 c + 3 * (cPair a b + 3 * (cPair a c + 3 * cPair b c))))

/-- Verify every multiplier in `degRawTree` is `≥ 0` and `degSymTree` equals the exact
$S_3$-symmetrized sum of `degRawTree` on all 729 4-vertex patterns. -/
def checkDegTree (degRawTree degSymTree : ITree) : Bool :=
  degRawTree.all (fun v => decide (0 ≤ v)) &&
  (List.range 729).all fun pat =>
    let s :=
      degRawTree.get 512 (perm4Pat pat 0 1 2) +
      degRawTree.get 512 (perm4Pat pat 0 2 1) +
      degRawTree.get 512 (perm4Pat pat 1 0 2) +
      degRawTree.get 512 (perm4Pat pat 1 2 0) +
      degRawTree.get 512 (perm4Pat pat 2 0 1) +
      degRawTree.get 512 (perm4Pat pat 2 1 0)
    degSymTree.get 512 pat == s

/-- Verify all PSD row multipliers are `≥ 0`. -/
def checkPsdTrees
    (p11 : List (Int × ITree)) (p21 : GTree (List (Int × ITree)))
    (p12 : List (Int × ITree)) (p31 : GTree (List (Int × ITree))) : Bool :=
  p11.all (fun r => decide (0 ≤ r.1)) &&
  p21.all (fun L => L.all fun r => decide (0 ≤ r.1)) &&
  p12.all (fun r => decide (0 ≤ r.1)) &&
  p31.all (fun L => L.all fun r => decide (0 ≤ r.1))

/-- Fully unrolled 20-term factored $S_5$-sum for the degree rows on pre-decoded `Trits10`. -/
def degFactoredU (d : ITree) (t : Trits10) : Int :=
  let s (c0a c0b c0c cab cac cbc c04 : Nat) : Int :=
    let dv := d.get 512 (c0a + 3 * (c0b + 3 * (c0c + 3 * (cab + 3 * (cac + 3 * cbc)))))
    if dv == 0 then 0 else dv * (if c04 == 0 then -4019 else 981)
  s t.c02 t.c03 t.c04 t.c23 t.c24 t.c34 t.c01 +
  s t.c01 t.c03 t.c04 t.c13 t.c14 t.c34 t.c02 +
  s t.c01 t.c02 t.c04 t.c12 t.c14 t.c24 t.c03 +
  s t.c01 t.c02 t.c03 t.c12 t.c13 t.c23 t.c04 +
  s t.c12 t.c13 t.c14 t.c23 t.c24 t.c34 t.c01 +
  s t.c01 t.c13 t.c14 t.c03 t.c04 t.c34 t.c12 +
  s t.c01 t.c12 t.c14 t.c02 t.c04 t.c24 t.c13 +
  s t.c01 t.c12 t.c13 t.c02 t.c03 t.c23 t.c14 +
  s t.c12 t.c23 t.c24 t.c13 t.c14 t.c34 t.c02 +
  s t.c02 t.c23 t.c24 t.c03 t.c04 t.c34 t.c12 +
  s t.c02 t.c12 t.c24 t.c01 t.c04 t.c14 t.c23 +
  s t.c02 t.c12 t.c23 t.c01 t.c03 t.c13 t.c24 +
  s t.c13 t.c23 t.c34 t.c12 t.c14 t.c24 t.c03 +
  s t.c03 t.c23 t.c34 t.c02 t.c04 t.c24 t.c13 +
  s t.c03 t.c13 t.c34 t.c01 t.c04 t.c14 t.c23 +
  s t.c03 t.c13 t.c23 t.c01 t.c02 t.c12 t.c34 +
  s t.c14 t.c24 t.c34 t.c12 t.c13 t.c23 t.c04 +
  s t.c04 t.c24 t.c34 t.c02 t.c03 t.c23 t.c14 +
  s t.c04 t.c14 t.c34 t.c01 t.c03 t.c13 t.c24 +
  s t.c04 t.c14 t.c24 t.c01 t.c02 t.c12 t.c34

/-- Unrolled 5-vertex factored $S_5$-sum for `(1, 1)` PSD rows. -/
def psd11Quad (ya yb yc yd : Int) : Int :=
  4 * (ya * (yb + yc + yd) + yb * (yc + yd) + yc * yd)

def psd11FactoredU (y : ITree) (t : Trits10) : Int :=
  psd11Quad (y.get 2 t.c01) (y.get 2 t.c02) (y.get 2 t.c03) (y.get 2 t.c04) +
  psd11Quad (y.get 2 t.c01) (y.get 2 t.c12) (y.get 2 t.c13) (y.get 2 t.c14) +
  psd11Quad (y.get 2 t.c02) (y.get 2 t.c12) (y.get 2 t.c23) (y.get 2 t.c24) +
  psd11Quad (y.get 2 t.c03) (y.get 2 t.c13) (y.get 2 t.c23) (y.get 2 t.c34) +
  psd11Quad (y.get 2 t.c04) (y.get 2 t.c14) (y.get 2 t.c24) (y.get 2 t.c34)

def psd21Triple (y0 y1 y2 : Int) : Int :=
  2 * (y0 * (y1 + y2) + y1 * y2)

def psd21Pair (p21 : GTree (List (Int × ITree))) (rc a0 a1 b0 b1 c0 c1 : Nat) : Int :=
  match p21.get 2 rc with
  | [] => 0
  | rows =>
    let i0 := a0 + 3 * a1; let i1 := b0 + 3 * b1; let i2 := c0 + 3 * c1
    rows.foldl (fun acc r => acc + r.1 * psd21Triple (r.2.get 8 i0) (r.2.get 8 i1) (r.2.get 8 i2)) 0

/-- Unrolled 20-pair root-grouped factored $S_5$-sum for `(2, 1)` PSD rows. -/
def psd21FactoredU (p21 : GTree (List (Int × ITree))) (t : Trits10) : Int :=
  let pair := psd21Pair p21
  pair t.c01 t.c02 t.c12 t.c03 t.c13 t.c04 t.c14 +
  pair t.c02 t.c01 t.c12 t.c03 t.c23 t.c04 t.c24 +
  pair t.c03 t.c01 t.c13 t.c02 t.c23 t.c04 t.c34 +
  pair t.c04 t.c01 t.c14 t.c02 t.c24 t.c03 t.c34 +
  pair t.c01 t.c12 t.c02 t.c13 t.c03 t.c14 t.c04 +
  pair t.c12 t.c01 t.c02 t.c13 t.c23 t.c14 t.c24 +
  pair t.c13 t.c01 t.c03 t.c12 t.c23 t.c14 t.c34 +
  pair t.c14 t.c01 t.c04 t.c12 t.c24 t.c13 t.c34 +
  pair t.c02 t.c12 t.c01 t.c23 t.c03 t.c24 t.c04 +
  pair t.c12 t.c02 t.c01 t.c23 t.c13 t.c24 t.c14 +
  pair t.c23 t.c02 t.c03 t.c12 t.c13 t.c24 t.c34 +
  pair t.c24 t.c02 t.c04 t.c12 t.c14 t.c23 t.c34 +
  pair t.c03 t.c13 t.c01 t.c23 t.c02 t.c34 t.c04 +
  pair t.c13 t.c03 t.c01 t.c23 t.c12 t.c34 t.c14 +
  pair t.c23 t.c03 t.c02 t.c13 t.c12 t.c34 t.c24 +
  pair t.c34 t.c03 t.c04 t.c13 t.c14 t.c23 t.c24 +
  pair t.c04 t.c14 t.c01 t.c24 t.c02 t.c34 t.c03 +
  pair t.c14 t.c04 t.c01 t.c24 t.c12 t.c34 t.c13 +
  pair t.c24 t.c04 t.c02 t.c14 t.c12 t.c34 t.c23 +
  pair t.c34 t.c04 t.c03 t.c14 t.c13 t.c24 t.c23

/-- Unrolled 5-vertex factored $S_5$-sum for `(1, 2)` PSD rows. -/
def psd12FactoredU (y : ITree) (t : Trits10) : Int :=
  let v (ca cb cc cd cab cac cad cbc cbd ccd : Nat) : Int :=
    let py (x1 x2 x12 : Nat) : Int :=
      y.get 16 (x1 + 3 * (x2 + 3 * x12)) + y.get 16 (x2 + 3 * (x1 + 3 * x12))
    2 * (py ca cb cab * py cc cd ccd + py ca cc cac * py cb cd cbd + py ca cd cad * py cb cc cbc)
  v t.c01 t.c02 t.c03 t.c04 t.c12 t.c13 t.c14 t.c23 t.c24 t.c34 +
  v t.c01 t.c12 t.c13 t.c14 t.c02 t.c03 t.c04 t.c23 t.c24 t.c34 +
  v t.c02 t.c12 t.c23 t.c24 t.c01 t.c03 t.c04 t.c13 t.c14 t.c34 +
  v t.c03 t.c13 t.c23 t.c34 t.c01 t.c02 t.c04 t.c12 t.c14 t.c24 +
  v t.c04 t.c14 t.c24 t.c34 t.c01 t.c02 t.c03 t.c12 t.c13 t.c23

/-- Helper for a single `(3, 1)` ordered triple `(v0, v1, v2)` with remaining `(a, b)`. -/
def psd31Triple (p31 : GTree (List (Int × ITree)))
    (c01 c02 c12 c0a c1a c2a c0b c1b c2b : Nat) : Int :=
  match p31.get 16 (c01 + 3 * (c02 + 3 * c12)) with
  | [] => 0
  | rows =>
    let ia := c0a + 3 * (c1a + 3 * c2a)
    let ib := c0b + 3 * (c1b + 3 * c2b)
    rows.foldl (fun acc r => acc + r.1 * (2 * r.2.get 16 ia * r.2.get 16 ib)) 0

/-- Unrolled 60-triple root-grouped factored $S_5$-sum for `(3, 1)` PSD rows (5 blocks of 12). -/
def psd31Block0 (p31 : GTree (List (Int × ITree))) (t : Trits10) : Int :=
  let f := psd31Triple p31
  f t.c01 t.c02 t.c12 t.c03 t.c13 t.c23 t.c04 t.c14 t.c24 +
  f t.c01 t.c03 t.c13 t.c02 t.c12 t.c23 t.c04 t.c14 t.c34 +
  f t.c01 t.c04 t.c14 t.c02 t.c12 t.c24 t.c03 t.c13 t.c34 +
  f t.c02 t.c01 t.c12 t.c03 t.c23 t.c13 t.c04 t.c24 t.c14 +
  f t.c02 t.c03 t.c23 t.c01 t.c12 t.c13 t.c04 t.c24 t.c34 +
  f t.c02 t.c04 t.c24 t.c01 t.c12 t.c14 t.c03 t.c23 t.c34 +
  f t.c03 t.c01 t.c13 t.c02 t.c23 t.c12 t.c04 t.c34 t.c14 +
  f t.c03 t.c02 t.c23 t.c01 t.c13 t.c12 t.c04 t.c34 t.c24 +
  f t.c03 t.c04 t.c34 t.c01 t.c13 t.c14 t.c02 t.c23 t.c24 +
  f t.c04 t.c01 t.c14 t.c02 t.c24 t.c12 t.c03 t.c34 t.c13 +
  f t.c04 t.c02 t.c24 t.c01 t.c14 t.c12 t.c03 t.c34 t.c23 +
  f t.c04 t.c03 t.c34 t.c01 t.c14 t.c13 t.c02 t.c24 t.c23

def psd31Block1 (p31 : GTree (List (Int × ITree))) (t : Trits10) : Int :=
  let f := psd31Triple p31
  f t.c01 t.c12 t.c02 t.c13 t.c03 t.c23 t.c14 t.c04 t.c24 +
  f t.c01 t.c13 t.c03 t.c12 t.c02 t.c23 t.c14 t.c04 t.c34 +
  f t.c01 t.c14 t.c04 t.c12 t.c02 t.c24 t.c13 t.c03 t.c34 +
  f t.c12 t.c01 t.c02 t.c13 t.c23 t.c03 t.c14 t.c24 t.c04 +
  f t.c12 t.c13 t.c23 t.c01 t.c02 t.c03 t.c14 t.c24 t.c34 +
  f t.c12 t.c14 t.c24 t.c01 t.c02 t.c04 t.c13 t.c23 t.c34 +
  f t.c13 t.c01 t.c03 t.c12 t.c23 t.c02 t.c14 t.c34 t.c04 +
  f t.c13 t.c12 t.c23 t.c01 t.c03 t.c02 t.c14 t.c34 t.c24 +
  f t.c13 t.c14 t.c34 t.c01 t.c03 t.c04 t.c12 t.c23 t.c24 +
  f t.c14 t.c01 t.c04 t.c12 t.c24 t.c02 t.c13 t.c34 t.c03 +
  f t.c14 t.c12 t.c24 t.c01 t.c04 t.c02 t.c13 t.c34 t.c23 +
  f t.c14 t.c13 t.c34 t.c01 t.c04 t.c03 t.c12 t.c24 t.c23

def psd31Block2 (p31 : GTree (List (Int × ITree))) (t : Trits10) : Int :=
  let f := psd31Triple p31
  f t.c02 t.c12 t.c01 t.c23 t.c03 t.c13 t.c24 t.c04 t.c14 +
  f t.c02 t.c23 t.c03 t.c12 t.c01 t.c13 t.c24 t.c04 t.c34 +
  f t.c02 t.c24 t.c04 t.c12 t.c01 t.c14 t.c23 t.c03 t.c34 +
  f t.c12 t.c02 t.c01 t.c23 t.c13 t.c03 t.c24 t.c14 t.c04 +
  f t.c12 t.c23 t.c13 t.c02 t.c01 t.c03 t.c24 t.c14 t.c34 +
  f t.c12 t.c24 t.c14 t.c02 t.c01 t.c04 t.c23 t.c13 t.c34 +
  f t.c23 t.c02 t.c03 t.c12 t.c13 t.c01 t.c24 t.c34 t.c04 +
  f t.c23 t.c12 t.c13 t.c02 t.c03 t.c01 t.c24 t.c34 t.c14 +
  f t.c23 t.c24 t.c34 t.c02 t.c03 t.c04 t.c12 t.c13 t.c14 +
  f t.c24 t.c02 t.c04 t.c12 t.c14 t.c01 t.c23 t.c34 t.c03 +
  f t.c24 t.c12 t.c14 t.c02 t.c04 t.c01 t.c23 t.c34 t.c13 +
  f t.c24 t.c23 t.c34 t.c02 t.c04 t.c03 t.c12 t.c14 t.c13

def psd31Block3 (p31 : GTree (List (Int × ITree))) (t : Trits10) : Int :=
  let f := psd31Triple p31
  f t.c03 t.c13 t.c01 t.c23 t.c02 t.c12 t.c34 t.c04 t.c14 +
  f t.c03 t.c23 t.c02 t.c13 t.c01 t.c12 t.c34 t.c04 t.c24 +
  f t.c03 t.c34 t.c04 t.c13 t.c01 t.c14 t.c23 t.c02 t.c24 +
  f t.c13 t.c03 t.c01 t.c23 t.c12 t.c02 t.c34 t.c14 t.c04 +
  f t.c13 t.c23 t.c12 t.c03 t.c01 t.c02 t.c34 t.c14 t.c24 +
  f t.c13 t.c34 t.c14 t.c03 t.c01 t.c04 t.c23 t.c12 t.c24 +
  f t.c23 t.c03 t.c02 t.c13 t.c12 t.c01 t.c34 t.c24 t.c04 +
  f t.c23 t.c13 t.c12 t.c03 t.c02 t.c01 t.c34 t.c24 t.c14 +
  f t.c23 t.c34 t.c24 t.c03 t.c02 t.c04 t.c13 t.c12 t.c14 +
  f t.c34 t.c03 t.c04 t.c13 t.c14 t.c01 t.c23 t.c24 t.c02 +
  f t.c34 t.c13 t.c14 t.c03 t.c04 t.c01 t.c23 t.c24 t.c12 +
  f t.c34 t.c23 t.c24 t.c03 t.c04 t.c02 t.c13 t.c14 t.c12

def psd31Block4 (p31 : GTree (List (Int × ITree))) (t : Trits10) : Int :=
  let f := psd31Triple p31
  f t.c04 t.c14 t.c01 t.c24 t.c02 t.c12 t.c34 t.c03 t.c13 +
  f t.c04 t.c24 t.c02 t.c14 t.c01 t.c12 t.c34 t.c03 t.c23 +
  f t.c04 t.c34 t.c03 t.c14 t.c01 t.c13 t.c24 t.c02 t.c23 +
  f t.c14 t.c04 t.c01 t.c24 t.c12 t.c02 t.c34 t.c13 t.c03 +
  f t.c14 t.c24 t.c12 t.c04 t.c01 t.c02 t.c34 t.c13 t.c23 +
  f t.c14 t.c34 t.c13 t.c04 t.c01 t.c03 t.c24 t.c12 t.c23 +
  f t.c24 t.c04 t.c02 t.c14 t.c12 t.c01 t.c34 t.c23 t.c03 +
  f t.c24 t.c14 t.c12 t.c04 t.c02 t.c01 t.c34 t.c23 t.c13 +
  f t.c24 t.c34 t.c23 t.c04 t.c02 t.c03 t.c14 t.c12 t.c13 +
  f t.c34 t.c04 t.c03 t.c14 t.c13 t.c01 t.c24 t.c23 t.c02 +
  f t.c34 t.c14 t.c13 t.c04 t.c03 t.c01 t.c24 t.c23 t.c12 +
  f t.c34 t.c24 t.c23 t.c04 t.c03 t.c02 t.c14 t.c13 t.c12

def psd31FactoredU (p31 : GTree (List (Int × ITree))) (t : Trits10) : Int :=
  psd31Block0 p31 t + psd31Block1 p31 t + psd31Block2 p31 t + psd31Block3 p31 t + psd31Block4 p31 t

/-- Total unrolled factored dual score on pre-decoded `Trits10`. -/
def dualScoreT (degSymTree : ITree)
    (p11 : List (Int × ITree)) (p21 : GTree (List (Int × ITree)))
    (p12 : List (Int × ITree)) (p31 : GTree (List (Int × ITree)))
    (t : Trits10) : Int :=
  degFactoredU degSymTree t +
  p11.foldl (fun acc r => acc + r.1 * psd11FactoredU r.2 t) 0 +
  psd21FactoredU p21 t +
  p12.foldl (fun acc r => acc + r.1 * psd12FactoredU r.2 t) 0 +
  psd31FactoredU p31 t

def dualScore (degSymTree : ITree)
    (p11 : List (Int × ITree)) (p21 : GTree (List (Int × ITree)))
    (p12 : List (Int × ITree)) (p31 : GTree (List (Int × ITree)))
    (code : Nat) : Int :=
  dualScoreT degSymTree p11 p21 p12 p31 (decodeTrits code)

/-- Check whether 4-face `(a, b, c, d)` is a complete $K_4$ with strictly more than `k` red edges. -/
def faceExceeds (k code : Nat) (a b c d : Fin 5) : Bool :=
  let c0 := col5 code a b; let c1 := col5 code a c; let c2 := col5 code a d
  let c3 := col5 code b c; let c4 := col5 code b d; let c5 := col5 code c d
  (c0 > 0 && c1 > 0 && c2 > 0 && c3 > 0 && c4 > 0 && c5 > 0) &&
  ((if c0 == 2 then 1 else 0) + (if c1 == 2 then 1 else 0) + (if c2 == 2 then 1 else 0) +
   (if c3 == 2 then 1 else 0) + (if c4 == 2 then 1 else 0) + (if c5 == 2 then 1 else 0) > k)

def isAllowed (k code : Nat) : Bool :=
  !(faceExceeds k code 0 1 2 3 || faceExceeds k code 0 1 2 4 ||
    faceExceeds k code 0 1 3 4 || faceExceeds k code 0 2 3 4 ||
    faceExceeds k code 1 2 3 4)

def faceExceedsT (k c0 c1 c2 c3 c4 c5 : Nat) : Bool :=
  (c0 > 0 && c1 > 0 && c2 > 0 && c3 > 0 && c4 > 0 && c5 > 0) &&
  ((if c0 == 2 then 1 else 0) + (if c1 == 2 then 1 else 0) + (if c2 == 2 then 1 else 0) +
   (if c3 == 2 then 1 else 0) + (if c4 == 2 then 1 else 0) + (if c5 == 2 then 1 else 0) > k)

def isAllowedT (k : Nat) (t : Trits10) : Bool :=
  !(faceExceedsT k t.c01 t.c02 t.c03 t.c12 t.c13 t.c23 ||
    faceExceedsT k t.c01 t.c02 t.c04 t.c12 t.c14 t.c24 ||
    faceExceedsT k t.c01 t.c03 t.c04 t.c13 t.c14 t.c34 ||
    faceExceedsT k t.c02 t.c03 t.c04 t.c23 t.c24 t.c34 ||
    faceExceedsT k t.c12 t.c13 t.c14 t.c23 t.c24 t.c34)

def priceVal (k code : Nat) : Int :=
  let pairs : List (Fin 5 × Fin 5) :=
    [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
  pairs.foldl (fun acc uv =>
    let c := col5 code uv.1 uv.2
    acc + (if c > 0 then (k : Int) else 0) - (if c == 2 then (6 : Int) else 0)
  ) 0

def priceValT (k : Nat) (t : Trits10) : Int :=
  let f (c : Nat) : Int := (if c > 0 then (k : Int) else 0) - (if c == 2 then (6 : Int) else 0)
  f t.c01 + f t.c02 + f t.c03 + f t.c04 + f t.c12 +
  f t.c13 + f t.c14 + f t.c23 + f t.c24 + f t.c34

private lemma isAllowedT_eq (k code : Nat) : isAllowedT k (decodeTrits code) = isAllowed k code := by
  dsimp only [isAllowedT, isAllowed, faceExceedsT, faceExceeds]
  simp only [← colTN_decodeTrits]; rfl

private lemma priceValT_eq (k code : Nat) : priceValT k (decodeTrits code) = priceVal k code := by
  dsimp only [priceValT, priceVal]
  simp only [List.foldl,
    show col5 code 0 1 = (decodeTrits code).c01 from (colTN_decodeTrits code 0 1).symm,
    show col5 code 0 2 = (decodeTrits code).c02 from (colTN_decodeTrits code 0 2).symm,
    show col5 code 0 3 = (decodeTrits code).c03 from (colTN_decodeTrits code 0 3).symm,
    show col5 code 0 4 = (decodeTrits code).c04 from (colTN_decodeTrits code 0 4).symm,
    show col5 code 1 2 = (decodeTrits code).c12 from (colTN_decodeTrits code 1 2).symm,
    show col5 code 1 3 = (decodeTrits code).c13 from (colTN_decodeTrits code 1 3).symm,
    show col5 code 1 4 = (decodeTrits code).c14 from (colTN_decodeTrits code 1 4).symm,
    show col5 code 2 3 = (decodeTrits code).c23 from (colTN_decodeTrits code 2 3).symm,
    show col5 code 2 4 = (decodeTrits code).c24 from (colTN_decodeTrits code 2 4).symm,
    show col5 code 3 4 = (decodeTrits code).c34 from (colTN_decodeTrits code 3 4).symm]
  ring

def checkMarginOne (k : Nat) (target : Int) (degSymTree : ITree)
    (p11 : List (Int × ITree)) (p21 : GTree (List (Int × ITree)))
    (p12 : List (Int × ITree)) (p31 : GTree (List (Int × ITree))) (t : Trits10) : Bool :=
  if isAllowedT k t then
    decide (target ≤ priceValT k t * 100000000000000 - dualScoreT degSymTree p11 p21 p12 p31 t)
  else true

/-- Check the exact integer Flag-SDP margin inequality on ALL 792 orbit reps using literal `GTree`s. -/
def checkMarginsAll (k : Nat) (target : Int) (degSymTree : ITree)
    (p11 : List (Int × ITree)) (p21 : GTree (List (Int × ITree)))
    (p12 : List (Int × ITree)) (p31 : GTree (List (Int × ITree))) : Bool :=
  reps792.toList.all fun r => checkMarginOne k target degSymTree p11 p21 p12 p31 (decodeTrits r)

/-- Check the exact integer Flag-SDP margin inequality on a slice `[s, s + n)` of `reps792`. -/
def checkMarginsSlice (k : Nat) (target : Int) (degSymTree : ITree)
    (p11 : List (Int × ITree)) (p21 : GTree (List (Int × ITree)))
    (p12 : List (Int × ITree)) (p31 : GTree (List (Int × ITree)))
    (s n : Nat) : Bool :=
  ((reps792.toList.drop s).take n).all fun r =>
    checkMarginOne k target degSymTree p11 p21 p12 p31 (decodeTrits r)

private lemma list_drop_drop_add {α : Type*} (L : List α) (s n : Nat) :
    (L.drop s).drop n = L.drop (s + n) := by
  induction s generalizing L with
  | zero => simp
  | succ s ih =>
    cases L with
    | nil => simp
    | cons _ tl => simp [Nat.succ_add, ih]

private lemma list_all_of_drop {α : Type*} (L : List α) (p : α → Bool) (s n : Nat)
    (h1 : ((L.drop s).take n).all p = true)
    (h2 : (L.drop (s + n)).all p = true) :
    (L.drop s).all p = true := by
  have hsplit : L.drop s = (L.drop s).take n ++ (L.drop s).drop n := (List.take_append_drop n _).symm
  rw [hsplit, List.all_append, h1, list_drop_drop_add, h2]; rfl

private lemma reps792_drop_800 : reps792.toList.drop 800 = [] := by decide +kernel

private lemma checkMarginsAll_of_slices {k : Nat} {target : Int} {degSymTree : ITree}
    {p11 : List (Int × ITree)} {p21 : GTree (List (Int × ITree))}
    {p12 : List (Int × ITree)} {p31 : GTree (List (Int × ITree))}
    (h0 : checkMarginsSlice k target degSymTree p11 p21 p12 p31 0 80 = true)
    (h1 : checkMarginsSlice k target degSymTree p11 p21 p12 p31 80 80 = true)
    (h2 : checkMarginsSlice k target degSymTree p11 p21 p12 p31 160 80 = true)
    (h3 : checkMarginsSlice k target degSymTree p11 p21 p12 p31 240 80 = true)
    (h4 : checkMarginsSlice k target degSymTree p11 p21 p12 p31 320 80 = true)
    (h5 : checkMarginsSlice k target degSymTree p11 p21 p12 p31 400 80 = true)
    (h6 : checkMarginsSlice k target degSymTree p11 p21 p12 p31 480 80 = true)
    (h7 : checkMarginsSlice k target degSymTree p11 p21 p12 p31 560 80 = true)
    (h8 : checkMarginsSlice k target degSymTree p11 p21 p12 p31 640 80 = true)
    (h9 : checkMarginsSlice k target degSymTree p11 p21 p12 p31 720 80 = true) :
    checkMarginsAll k target degSymTree p11 p21 p12 p31 = true := by
  dsimp only [checkMarginsAll]
  have hend : (reps792.toList.drop 800).all (fun r => checkMarginOne k target degSymTree p11 p21 p12 p31 (decodeTrits r)) = true := by
    rw [reps792_drop_800]; rfl
  have s9 := list_all_of_drop _ _ 720 80 h9 hend
  have s8 := list_all_of_drop _ _ 640 80 h8 s9
  have s7 := list_all_of_drop _ _ 560 80 h7 s8
  have s6 := list_all_of_drop _ _ 480 80 h6 s7
  have s5 := list_all_of_drop _ _ 400 80 h5 s6
  have s4 := list_all_of_drop _ _ 320 80 h4 s5
  have s3 := list_all_of_drop _ _ 240 80 h3 s4
  have s2 := list_all_of_drop _ _ 160 80 h2 s3
  have s1 := list_all_of_drop _ _ 80 80 h1 s2
  have s0 := list_all_of_drop _ _ 0 80 h0 s1
  simpa using s0

-- Kernel verification of all 5 degree/PSD trees and all 792 orbit margins (chunked in slices of 80) for k = 1..5!
set_option maxRecDepth 20000 in
lemma cert_tables_k1 : checkDegTree degRawTreeK1 degSymTreeK1 && checkPsdTrees psd11TK1 psd21TK1 psd12TK1 psd31TK1 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma cert_tables_k2 : checkDegTree degRawTreeK2 degSymTreeK2 && checkPsdTrees psd11TK2 psd21TK2 psd12TK2 psd31TK2 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma cert_tables_k3 : checkDegTree degRawTreeK3 degSymTreeK3 && checkPsdTrees psd11TK3 psd21TK3 psd12TK3 psd31TK3 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma cert_tables_k4 : checkDegTree degRawTreeK4 degSymTreeK4 && checkPsdTrees psd11TK4 psd21TK4 psd12TK4 psd31TK4 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma cert_tables_k5 : checkDegTree degRawTreeK5 degSymTreeK5 && checkPsdTrees psd11TK5 psd21TK5 psd12TK5 psd31TK5 = true := by decide +kernel

private lemma cert_margins_k1_0 : checkMarginsSlice 1 targetK1 degSymTreeK1 psd11TK1 psd21TK1 psd12TK1 psd31TK1 0 80 = true := by decide +kernel
private lemma cert_margins_k1_1 : checkMarginsSlice 1 targetK1 degSymTreeK1 psd11TK1 psd21TK1 psd12TK1 psd31TK1 80 80 = true := by decide +kernel
private lemma cert_margins_k1_2 : checkMarginsSlice 1 targetK1 degSymTreeK1 psd11TK1 psd21TK1 psd12TK1 psd31TK1 160 80 = true := by decide +kernel
private lemma cert_margins_k1_3 : checkMarginsSlice 1 targetK1 degSymTreeK1 psd11TK1 psd21TK1 psd12TK1 psd31TK1 240 80 = true := by decide +kernel
private lemma cert_margins_k1_4 : checkMarginsSlice 1 targetK1 degSymTreeK1 psd11TK1 psd21TK1 psd12TK1 psd31TK1 320 80 = true := by decide +kernel
private lemma cert_margins_k1_5 : checkMarginsSlice 1 targetK1 degSymTreeK1 psd11TK1 psd21TK1 psd12TK1 psd31TK1 400 80 = true := by decide +kernel
private lemma cert_margins_k1_6 : checkMarginsSlice 1 targetK1 degSymTreeK1 psd11TK1 psd21TK1 psd12TK1 psd31TK1 480 80 = true := by decide +kernel
private lemma cert_margins_k1_7 : checkMarginsSlice 1 targetK1 degSymTreeK1 psd11TK1 psd21TK1 psd12TK1 psd31TK1 560 80 = true := by decide +kernel
private lemma cert_margins_k1_8 : checkMarginsSlice 1 targetK1 degSymTreeK1 psd11TK1 psd21TK1 psd12TK1 psd31TK1 640 80 = true := by decide +kernel
private lemma cert_margins_k1_9 : checkMarginsSlice 1 targetK1 degSymTreeK1 psd11TK1 psd21TK1 psd12TK1 psd31TK1 720 80 = true := by decide +kernel
lemma cert_margins_k1 : checkMarginsAll 1 targetK1 degSymTreeK1 psd11TK1 psd21TK1 psd12TK1 psd31TK1 = true :=
  checkMarginsAll_of_slices cert_margins_k1_0 cert_margins_k1_1 cert_margins_k1_2 cert_margins_k1_3
    cert_margins_k1_4 cert_margins_k1_5 cert_margins_k1_6 cert_margins_k1_7 cert_margins_k1_8 cert_margins_k1_9

private lemma cert_margins_k2_0 : checkMarginsSlice 2 targetK2 degSymTreeK2 psd11TK2 psd21TK2 psd12TK2 psd31TK2 0 80 = true := by decide +kernel
private lemma cert_margins_k2_1 : checkMarginsSlice 2 targetK2 degSymTreeK2 psd11TK2 psd21TK2 psd12TK2 psd31TK2 80 80 = true := by decide +kernel
private lemma cert_margins_k2_2 : checkMarginsSlice 2 targetK2 degSymTreeK2 psd11TK2 psd21TK2 psd12TK2 psd31TK2 160 80 = true := by decide +kernel
private lemma cert_margins_k2_3 : checkMarginsSlice 2 targetK2 degSymTreeK2 psd11TK2 psd21TK2 psd12TK2 psd31TK2 240 80 = true := by decide +kernel
private lemma cert_margins_k2_4 : checkMarginsSlice 2 targetK2 degSymTreeK2 psd11TK2 psd21TK2 psd12TK2 psd31TK2 320 80 = true := by decide +kernel
private lemma cert_margins_k2_5 : checkMarginsSlice 2 targetK2 degSymTreeK2 psd11TK2 psd21TK2 psd12TK2 psd31TK2 400 80 = true := by decide +kernel
private lemma cert_margins_k2_6 : checkMarginsSlice 2 targetK2 degSymTreeK2 psd11TK2 psd21TK2 psd12TK2 psd31TK2 480 80 = true := by decide +kernel
private lemma cert_margins_k2_7 : checkMarginsSlice 2 targetK2 degSymTreeK2 psd11TK2 psd21TK2 psd12TK2 psd31TK2 560 80 = true := by decide +kernel
private lemma cert_margins_k2_8 : checkMarginsSlice 2 targetK2 degSymTreeK2 psd11TK2 psd21TK2 psd12TK2 psd31TK2 640 80 = true := by decide +kernel
private lemma cert_margins_k2_9 : checkMarginsSlice 2 targetK2 degSymTreeK2 psd11TK2 psd21TK2 psd12TK2 psd31TK2 720 80 = true := by decide +kernel
lemma cert_margins_k2 : checkMarginsAll 2 targetK2 degSymTreeK2 psd11TK2 psd21TK2 psd12TK2 psd31TK2 = true :=
  checkMarginsAll_of_slices cert_margins_k2_0 cert_margins_k2_1 cert_margins_k2_2 cert_margins_k2_3
    cert_margins_k2_4 cert_margins_k2_5 cert_margins_k2_6 cert_margins_k2_7 cert_margins_k2_8 cert_margins_k2_9

private lemma cert_margins_k3_0 : checkMarginsSlice 3 targetK3 degSymTreeK3 psd11TK3 psd21TK3 psd12TK3 psd31TK3 0 80 = true := by decide +kernel
private lemma cert_margins_k3_1 : checkMarginsSlice 3 targetK3 degSymTreeK3 psd11TK3 psd21TK3 psd12TK3 psd31TK3 80 80 = true := by decide +kernel
private lemma cert_margins_k3_2 : checkMarginsSlice 3 targetK3 degSymTreeK3 psd11TK3 psd21TK3 psd12TK3 psd31TK3 160 80 = true := by decide +kernel
private lemma cert_margins_k3_3 : checkMarginsSlice 3 targetK3 degSymTreeK3 psd11TK3 psd21TK3 psd12TK3 psd31TK3 240 80 = true := by decide +kernel
private lemma cert_margins_k3_4 : checkMarginsSlice 3 targetK3 degSymTreeK3 psd11TK3 psd21TK3 psd12TK3 psd31TK3 320 80 = true := by decide +kernel
private lemma cert_margins_k3_5 : checkMarginsSlice 3 targetK3 degSymTreeK3 psd11TK3 psd21TK3 psd12TK3 psd31TK3 400 80 = true := by decide +kernel
private lemma cert_margins_k3_6 : checkMarginsSlice 3 targetK3 degSymTreeK3 psd11TK3 psd21TK3 psd12TK3 psd31TK3 480 80 = true := by decide +kernel
private lemma cert_margins_k3_7 : checkMarginsSlice 3 targetK3 degSymTreeK3 psd11TK3 psd21TK3 psd12TK3 psd31TK3 560 80 = true := by decide +kernel
private lemma cert_margins_k3_8 : checkMarginsSlice 3 targetK3 degSymTreeK3 psd11TK3 psd21TK3 psd12TK3 psd31TK3 640 80 = true := by decide +kernel
private lemma cert_margins_k3_9 : checkMarginsSlice 3 targetK3 degSymTreeK3 psd11TK3 psd21TK3 psd12TK3 psd31TK3 720 80 = true := by decide +kernel
lemma cert_margins_k3 : checkMarginsAll 3 targetK3 degSymTreeK3 psd11TK3 psd21TK3 psd12TK3 psd31TK3 = true :=
  checkMarginsAll_of_slices cert_margins_k3_0 cert_margins_k3_1 cert_margins_k3_2 cert_margins_k3_3
    cert_margins_k3_4 cert_margins_k3_5 cert_margins_k3_6 cert_margins_k3_7 cert_margins_k3_8 cert_margins_k3_9

private lemma cert_margins_k4_0 : checkMarginsSlice 4 targetK4 degSymTreeK4 psd11TK4 psd21TK4 psd12TK4 psd31TK4 0 80 = true := by decide +kernel
private lemma cert_margins_k4_1 : checkMarginsSlice 4 targetK4 degSymTreeK4 psd11TK4 psd21TK4 psd12TK4 psd31TK4 80 80 = true := by decide +kernel
private lemma cert_margins_k4_2 : checkMarginsSlice 4 targetK4 degSymTreeK4 psd11TK4 psd21TK4 psd12TK4 psd31TK4 160 80 = true := by decide +kernel
private lemma cert_margins_k4_3 : checkMarginsSlice 4 targetK4 degSymTreeK4 psd11TK4 psd21TK4 psd12TK4 psd31TK4 240 80 = true := by decide +kernel
private lemma cert_margins_k4_4 : checkMarginsSlice 4 targetK4 degSymTreeK4 psd11TK4 psd21TK4 psd12TK4 psd31TK4 320 80 = true := by decide +kernel
private lemma cert_margins_k4_5 : checkMarginsSlice 4 targetK4 degSymTreeK4 psd11TK4 psd21TK4 psd12TK4 psd31TK4 400 80 = true := by decide +kernel
private lemma cert_margins_k4_6 : checkMarginsSlice 4 targetK4 degSymTreeK4 psd11TK4 psd21TK4 psd12TK4 psd31TK4 480 80 = true := by decide +kernel
private lemma cert_margins_k4_7 : checkMarginsSlice 4 targetK4 degSymTreeK4 psd11TK4 psd21TK4 psd12TK4 psd31TK4 560 80 = true := by decide +kernel
private lemma cert_margins_k4_8 : checkMarginsSlice 4 targetK4 degSymTreeK4 psd11TK4 psd21TK4 psd12TK4 psd31TK4 640 80 = true := by decide +kernel
private lemma cert_margins_k4_9 : checkMarginsSlice 4 targetK4 degSymTreeK4 psd11TK4 psd21TK4 psd12TK4 psd31TK4 720 80 = true := by decide +kernel
lemma cert_margins_k4 : checkMarginsAll 4 targetK4 degSymTreeK4 psd11TK4 psd21TK4 psd12TK4 psd31TK4 = true :=
  checkMarginsAll_of_slices cert_margins_k4_0 cert_margins_k4_1 cert_margins_k4_2 cert_margins_k4_3
    cert_margins_k4_4 cert_margins_k4_5 cert_margins_k4_6 cert_margins_k4_7 cert_margins_k4_8 cert_margins_k4_9

private lemma cert_margins_k5_0 : checkMarginsSlice 5 targetK5 degSymTreeK5 psd11TK5 psd21TK5 psd12TK5 psd31TK5 0 80 = true := by decide +kernel
private lemma cert_margins_k5_1 : checkMarginsSlice 5 targetK5 degSymTreeK5 psd11TK5 psd21TK5 psd12TK5 psd31TK5 80 80 = true := by decide +kernel
private lemma cert_margins_k5_2 : checkMarginsSlice 5 targetK5 degSymTreeK5 psd11TK5 psd21TK5 psd12TK5 psd31TK5 160 80 = true := by decide +kernel
private lemma cert_margins_k5_3 : checkMarginsSlice 5 targetK5 degSymTreeK5 psd11TK5 psd21TK5 psd12TK5 psd31TK5 240 80 = true := by decide +kernel
private lemma cert_margins_k5_4 : checkMarginsSlice 5 targetK5 degSymTreeK5 psd11TK5 psd21TK5 psd12TK5 psd31TK5 320 80 = true := by decide +kernel
private lemma cert_margins_k5_5 : checkMarginsSlice 5 targetK5 degSymTreeK5 psd11TK5 psd21TK5 psd12TK5 psd31TK5 400 80 = true := by decide +kernel
private lemma cert_margins_k5_6 : checkMarginsSlice 5 targetK5 degSymTreeK5 psd11TK5 psd21TK5 psd12TK5 psd31TK5 480 80 = true := by decide +kernel
private lemma cert_margins_k5_7 : checkMarginsSlice 5 targetK5 degSymTreeK5 psd11TK5 psd21TK5 psd12TK5 psd31TK5 560 80 = true := by decide +kernel
private lemma cert_margins_k5_8 : checkMarginsSlice 5 targetK5 degSymTreeK5 psd11TK5 psd21TK5 psd12TK5 psd31TK5 640 80 = true := by decide +kernel
private lemma cert_margins_k5_9 : checkMarginsSlice 5 targetK5 degSymTreeK5 psd11TK5 psd21TK5 psd12TK5 psd31TK5 720 80 = true := by decide +kernel
lemma cert_margins_k5 : checkMarginsAll 5 targetK5 degSymTreeK5 psd11TK5 psd21TK5 psd12TK5 psd31TK5 = true :=
  checkMarginsAll_of_slices cert_margins_k5_0 cert_margins_k5_1 cert_margins_k5_2 cert_margins_k5_3
    cert_margins_k5_4 cert_margins_k5_5 cert_margins_k5_6 cert_margins_k5_7 cert_margins_k5_8 cert_margins_k5_9

/-- Unfactored single-permutation dual contribution on a 5-vertex code `c`. -/
def rawDualTerm (degRawTree : ITree)
    (p11 : List (Int × ITree)) (p21 : GTree (List (Int × ITree)))
    (p12 : List (Int × ITree)) (p31 : GTree (List (Int × ITree)))
    (c : Nat) : Int :=
  degRawTree.get 512 (pat4Of c 0 1 2 3) * (if col5 c 0 4 == 0 then -4019 else 981) +
  p11.foldl (fun acc r => acc + r.1 * (r.2.get 2 (col5 c 0 1) * r.2.get 2 (col5 c 0 2))) 0 +
  (p21.get 2 (col5 c 0 1)).foldl (fun acc r => acc + r.1 *
    (r.2.get 8 (col5 c 0 2 + 3 * col5 c 1 2) * r.2.get 8 (col5 c 0 3 + 3 * col5 c 1 3))) 0 +
  p12.foldl (fun acc r => acc + r.1 *
    (r.2.get 16 (col5 c 0 1 + 3 * col5 c 0 2 + 9 * col5 c 1 2) *
     r.2.get 16 (col5 c 0 3 + 3 * col5 c 0 4 + 9 * col5 c 3 4))) 0 +
  (p31.get 16 (col5 c 0 1 + 3 * col5 c 0 2 + 9 * col5 c 1 2)).foldl (fun acc r => acc + r.1 *
    (r.2.get 16 (col5 c 0 3 + 3 * col5 c 1 3 + 9 * col5 c 2 3) *
     r.2.get 16 (col5 c 0 4 + 3 * col5 c 1 4 + 9 * col5 c 2 4))) 0

-- Five pure algebraic S_5 factoring identities on `allPerms5` (split by `p0 : Fin 5`!)
private lemma foldl_add_list {α : Type*} (L : List α) (f : α → Int) (z : Int) :
    L.foldl (fun acc a => acc + f a) z = z + (L.map f).sum := by
  induction L generalizing z with
  | nil => simp
  | cons a tl ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

private def perms5WithFirst (p0 : Fin 5) : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  let fs : List (Fin 5) := [0, 1, 2, 3, 4]
  (fs.filter (· != p0)).flatMap fun p1 =>
  (fs.filter (fun x => x != p0 && x != p1)).flatMap fun p2 =>
  (fs.filter (fun x => x != p0 && x != p1 && x != p2)).flatMap fun p3 =>
  (fs.filter (fun x => x != p0 && x != p1 && x != p2 && x != p3)).map fun p4 =>
    (p0, p1, p2, p3, p4)

private lemma perms5WithFirst_0 : perms5WithFirst 0 =
    [(0,1,2,3,4),(0,1,2,4,3),(0,1,3,2,4),(0,1,3,4,2),(0,1,4,2,3),(0,1,4,3,2),
     (0,2,1,3,4),(0,2,1,4,3),(0,2,3,1,4),(0,2,3,4,1),(0,2,4,1,3),(0,2,4,3,1),
     (0,3,1,2,4),(0,3,1,4,2),(0,3,2,1,4),(0,3,2,4,1),(0,3,4,1,2),(0,3,4,2,1),
     (0,4,1,2,3),(0,4,1,3,2),(0,4,2,1,3),(0,4,2,3,1),(0,4,3,1,2),(0,4,3,2,1)] := by decide

private lemma perms5WithFirst_1 : perms5WithFirst 1 =
    [(1,0,2,3,4),(1,0,2,4,3),(1,0,3,2,4),(1,0,3,4,2),(1,0,4,2,3),(1,0,4,3,2),
     (1,2,0,3,4),(1,2,0,4,3),(1,2,3,0,4),(1,2,3,4,0),(1,2,4,0,3),(1,2,4,3,0),
     (1,3,0,2,4),(1,3,0,4,2),(1,3,2,0,4),(1,3,2,4,0),(1,3,4,0,2),(1,3,4,2,0),
     (1,4,0,2,3),(1,4,0,3,2),(1,4,2,0,3),(1,4,2,3,0),(1,4,3,0,2),(1,4,3,2,0)] := by decide

private lemma perms5WithFirst_2 : perms5WithFirst 2 =
    [(2,0,1,3,4),(2,0,1,4,3),(2,0,3,1,4),(2,0,3,4,1),(2,0,4,1,3),(2,0,4,3,1),
     (2,1,0,3,4),(2,1,0,4,3),(2,1,3,0,4),(2,1,3,4,0),(2,1,4,0,3),(2,1,4,3,0),
     (2,3,0,1,4),(2,3,0,4,1),(2,3,1,0,4),(2,3,1,4,0),(2,3,4,0,1),(2,3,4,1,0),
     (2,4,0,1,3),(2,4,0,3,1),(2,4,1,0,3),(2,4,1,3,0),(2,4,3,0,1),(2,4,3,1,0)] := by decide

private lemma perms5WithFirst_3 : perms5WithFirst 3 =
    [(3,0,1,2,4),(3,0,1,4,2),(3,0,2,1,4),(3,0,2,4,1),(3,0,4,1,2),(3,0,4,2,1),
     (3,1,0,2,4),(3,1,0,4,2),(3,1,2,0,4),(3,1,2,4,0),(3,1,4,0,2),(3,1,4,2,0),
     (3,2,0,1,4),(3,2,0,4,1),(3,2,1,0,4),(3,2,1,4,0),(3,2,4,0,1),(3,2,4,1,0),
     (3,4,0,1,2),(3,4,0,2,1),(3,4,1,0,2),(3,4,1,2,0),(3,4,2,0,1),(3,4,2,1,0)] := by decide

private lemma perms5WithFirst_4 : perms5WithFirst 4 =
    [(4,0,1,2,3),(4,0,1,3,2),(4,0,2,1,3),(4,0,2,3,1),(4,0,3,1,2),(4,0,3,2,1),
     (4,1,0,2,3),(4,1,0,3,2),(4,1,2,0,3),(4,1,2,3,0),(4,1,3,0,2),(4,1,3,2,0),
     (4,2,0,1,3),(4,2,0,3,1),(4,2,1,0,3),(4,2,1,3,0),(4,2,3,0,1),(4,2,3,1,0),
     (4,3,0,1,2),(4,3,0,2,1),(4,3,1,0,2),(4,3,1,2,0),(4,3,2,0,1),(4,3,2,1,0)] := by decide

private lemma allPerms5_sum_by_first (g : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 → Int) :
    (allPerms5.map g).sum =
      ((perms5WithFirst 0).map g).sum + ((perms5WithFirst 1).map g).sum +
      ((perms5WithFirst 2).map g).sum + ((perms5WithFirst 3).map g).sum +
      ((perms5WithFirst 4).map g).sum := by
  change ((([0, 1, 2, 3, 4] : List (Fin 5)).flatMap perms5WithFirst).map g).sum = _
  simp only [List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_nil,
    List.sum_append, List.sum_nil, add_zero, add_assoc]

private lemma pat4Of_lt729 (code : Nat) (v0 v1 v2 v3 : Fin 5) :
    pat4Of code v0 v1 v2 v3 < 729 := by
  dsimp only [pat4Of]
  have h1 := col5_lt3 code v0 v1; have h2 := col5_lt3 code v0 v2; have h3 := col5_lt3 code v0 v3
  have h4 := col5_lt3 code v1 v2; have h5 := col5_lt3 code v1 v3; have h6 := col5_lt3 code v2 v3
  omega

private lemma perm4Pat_pat4Of (code : Nat) (v0 a b c : Fin 5) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    perm4Pat (pat4Of code v0 a b c) i.1 j.1 l.1 =
      let pick (q : Fin 3) : Fin 5 := match q with | 0 => a | 1 => b | 2 => c
      pat4Of code v0 (pick i) (pick j) (pick l) := by
  have h1 := col5_lt3 code v0 a; have h2 := col5_lt3 code v0 b; have h3 := col5_lt3 code v0 c
  have h4 := col5_lt3 code a b; have h5 := col5_lt3 code a c; have h6 := col5_lt3 code b c
  have hd0 : pat4Of code v0 a b c % 3 = col5 code v0 a := by dsimp only [pat4Of]; omega
  have hd1 : (pat4Of code v0 a b c / 3) % 3 = col5 code v0 b := by dsimp only [pat4Of]; omega
  have hd2 : (pat4Of code v0 a b c / 9) % 3 = col5 code v0 c := by dsimp only [pat4Of]; omega
  have hd3 : (pat4Of code v0 a b c / 27) % 3 = col5 code a b := by dsimp only [pat4Of]; omega
  have hd4 : (pat4Of code v0 a b c / 81) % 3 = col5 code a c := by dsimp only [pat4Of]; omega
  have hd5 : (pat4Of code v0 a b c / 243) % 3 = col5 code b c := by dsimp only [pat4Of]; omega
  fin_cases i <;> fin_cases j <;> fin_cases l
  all_goals try exact absurd rfl hij
  all_goals try exact absurd rfl hil
  all_goals try exact absurd rfl hjl
  all_goals dsimp only [perm4Pat]
  all_goals simp only [hd0, hd1, hd2, hd3, hd4, hd5]
  all_goals dsimp only [pat4Of]
  all_goals norm_num
  all_goals try simp only [col5_symm code b a, col5_symm code c a, col5_symm code c b]
  all_goals ring

private lemma sym6_pat4 (degRawTree degSymTree : ITree) (hdeg : checkDegTree degRawTree degSymTree = true)
    (code : Nat) (v0 a b c : Fin 5) :
    degSymTree.get 512 (pat4Of code v0 a b c) =
      degRawTree.get 512 (pat4Of code v0 a b c) + degRawTree.get 512 (pat4Of code v0 a c b) +
      degRawTree.get 512 (pat4Of code v0 b a c) + degRawTree.get 512 (pat4Of code v0 b c a) +
      degRawTree.get 512 (pat4Of code v0 c a b) + degRawTree.get 512 (pat4Of code v0 c b a) := by
  dsimp only [checkDegTree] at hdeg
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hdeg
  have h := hdeg.2 (pat4Of code v0 a b c) (List.mem_range.mpr (pat4Of_lt729 code v0 a b c))
  rw [h]
  have h1 := perm4Pat_pat4Of code v0 a b c 0 1 2 (by decide) (by decide) (by decide)
  have h2 := perm4Pat_pat4Of code v0 a b c 0 2 1 (by decide) (by decide) (by decide)
  have h3 := perm4Pat_pat4Of code v0 a b c 1 0 2 (by decide) (by decide) (by decide)
  have h4 := perm4Pat_pat4Of code v0 a b c 1 2 0 (by decide) (by decide) (by decide)
  have h5 := perm4Pat_pat4Of code v0 a b c 2 0 1 (by decide) (by decide) (by decide)
  have h6 := perm4Pat_pat4Of code v0 a b c 2 1 0 (by decide) (by decide) (by decide)
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5, h6]

set_option maxHeartbeats 800000 in
/-- **Master Factored-to-Full Identity**: whenever `checkDegTree degRawTree degSymTree = true`,
`dualScore` on any `code` equals the exact sum of `rawDualTerm` over all 120 permutations
`σ : Equiv.Perm (Fin 5)`. -/
theorem dualScore_eq_sum_perm (degRawTree degSymTree : ITree)
    (hdeg : checkDegTree degRawTree degSymTree = true)
    (p11 : List (Int × ITree)) (p21 : GTree (List (Int × ITree)))
    (p12 : List (Int × ITree)) (p31 : GTree (List (Int × ITree)))
    (code : Nat) :
    dualScore degSymTree p11 p21 p12 p31 code =
      ∑ σ : Equiv.Perm (Fin 5), rawDualTerm degRawTree p11 p21 p12 p31 (permCode code σ) := by
  have hsplit : ∑ σ : Equiv.Perm (Fin 5), rawDualTerm degRawTree p11 p21 p12 p31 (permCode code σ) =
      (∑ σ : Equiv.Perm (Fin 5),
        degRawTree.get 512 (pat4Of (permCode code σ) 0 1 2 3) *
          (if col5 (permCode code σ) 0 4 == 0 then -4019 else 981)) +
      (∑ σ : Equiv.Perm (Fin 5),
        p11.foldl (fun acc r => acc + r.1 * (r.2.get 2 (col5 (permCode code σ) 0 1) * r.2.get 2 (col5 (permCode code σ) 0 2))) 0) +
      (∑ σ : Equiv.Perm (Fin 5),
        (p21.get 2 (col5 (permCode code σ) 0 1)).foldl (fun acc r => acc + r.1 *
          (r.2.get 8 (col5 (permCode code σ) 0 2 + 3 * col5 (permCode code σ) 1 2) *
           r.2.get 8 (col5 (permCode code σ) 0 3 + 3 * col5 (permCode code σ) 1 3))) 0) +
      (∑ σ : Equiv.Perm (Fin 5),
        p12.foldl (fun acc r => acc + r.1 *
          (r.2.get 16 (col5 (permCode code σ) 0 1 + 3 * col5 (permCode code σ) 0 2 + 9 * col5 (permCode code σ) 1 2) *
           r.2.get 16 (col5 (permCode code σ) 0 3 + 3 * col5 (permCode code σ) 0 4 + 9 * col5 (permCode code σ) 3 4))) 0) +
      (∑ σ : Equiv.Perm (Fin 5),
        (p31.get 16 (col5 (permCode code σ) 0 1 + 3 * col5 (permCode code σ) 0 2 + 9 * col5 (permCode code σ) 1 2)).foldl
          (fun acc r => acc + r.1 *
            (r.2.get 16 (col5 (permCode code σ) 0 3 + 3 * col5 (permCode code σ) 1 3 + 9 * col5 (permCode code σ) 2 3) *
             r.2.get 16 (col5 (permCode code σ) 0 4 + 3 * col5 (permCode code σ) 1 4 + 9 * col5 (permCode code σ) 2 4))) 0) := by
    dsimp only [rawDualTerm]; simp only [Finset.sum_add_distrib]
  rw [hsplit]
  dsimp only [dualScore, dualScoreT]
  -- Helper: equate `t.cXY` with `col5 code X Y`
  have ht01 : (decodeTrits code).c01 = col5 code 0 1 := colTN_decodeTrits code 0 1
  have ht02 : (decodeTrits code).c02 = col5 code 0 2 := colTN_decodeTrits code 0 2
  have ht03 : (decodeTrits code).c03 = col5 code 0 3 := colTN_decodeTrits code 0 3
  have ht04 : (decodeTrits code).c04 = col5 code 0 4 := colTN_decodeTrits code 0 4
  have ht12 : (decodeTrits code).c12 = col5 code 1 2 := colTN_decodeTrits code 1 2
  have ht13 : (decodeTrits code).c13 = col5 code 1 3 := colTN_decodeTrits code 1 3
  have ht14 : (decodeTrits code).c14 = col5 code 1 4 := colTN_decodeTrits code 1 4
  have ht23 : (decodeTrits code).c23 = col5 code 2 3 := colTN_decodeTrits code 2 3
  have ht24 : (decodeTrits code).c24 = col5 code 2 4 := colTN_decodeTrits code 2 4
  have ht34 : (decodeTrits code).c34 = col5 code 3 4 := colTN_decodeTrits code 3 4
  have hzero_mul : ∀ (x c : Int), (if x == 0 then 0 else x * c) = x * c := fun x c => by
    by_cases hx : x = 0 <;> simp [hx]
  have hhorner6 : ∀ a b c d e f : Nat,
      a + 3 * (b + 3 * (c + 3 * (d + 3 * (e + 3 * f)))) =
      a + 3 * b + 9 * c + 27 * d + 81 * e + 243 * f := fun _ _ _ _ _ _ => by ring
  have hhorner3 : ∀ a b c : Nat, a + 3 * (b + 3 * c) = a + 3 * b + 9 * c := fun _ _ _ => by ring
  congr 1; congr 1; congr 1; congr 1
  · -- 1. Degree rows
    have hrew : ∀ σ : Equiv.Perm (Fin 5),
        degRawTree.get 512 (pat4Of (permCode code σ) 0 1 2 3) *
          (if col5 (permCode code σ) 0 4 == 0 then -4019 else 981) =
        degRawTree.get 512 (pat4Of code (σ 0) (σ 1) (σ 2) (σ 3)) *
          (if col5 code (σ 0) (σ 4) == 0 then -4019 else 981) := fun σ => by
      simp only [pat4Of, col5_permCode]
    simp_rw [hrew]
    rw [sum_perm_eq_allPerms5_map
      (fun p0 p1 p2 p3 p4 => degRawTree.get 512 (pat4Of code p0 p1 p2 p3) *
        (if col5 code p0 p4 == 0 then -4019 else 981)),
      allPerms5_sum_by_first]
    dsimp only [degFactoredU]
    simp only [hzero_mul, hhorner6, ht01, ht02, ht03, ht04, ht12, ht13, ht14, ht23, ht24, ht34]
    have hblock : ∀ (v0 p1 p2 p3 p4 : Fin 5),
        let term (a b c d : Fin 5) : Int :=
          degSymTree.get 512 (pat4Of code v0 a b c) * (if col5 code v0 d == 0 then -4019 else 981)
        term p2 p3 p4 p1 + term p1 p3 p4 p2 + term p1 p2 p4 p3 + term p1 p2 p3 p4 =
          (let f (a b c d : Fin 5) : Int :=
            degRawTree.get 512 (pat4Of code v0 a b c) * (if col5 code v0 d == 0 then -4019 else 981)
          (f p2 p3 p4 p1 + f p2 p4 p3 p1 + f p3 p2 p4 p1 + f p3 p4 p2 p1 + f p4 p2 p3 p1 + f p4 p3 p2 p1) +
          (f p1 p3 p4 p2 + f p1 p4 p3 p2 + f p3 p1 p4 p2 + f p3 p4 p1 p2 + f p4 p1 p3 p2 + f p4 p3 p1 p2) +
          (f p1 p2 p4 p3 + f p1 p4 p2 p3 + f p2 p1 p4 p3 + f p2 p4 p1 p3 + f p4 p1 p2 p3 + f p4 p2 p1 p3) +
          (f p1 p2 p3 p4 + f p1 p3 p2 p4 + f p2 p1 p3 p4 + f p2 p3 p1 p4 + f p3 p1 p2 p4 + f p3 p2 p1 p4)) := by
      intro v0 p1 p2 p3 p4; dsimp only
      rw [sym6_pat4 degRawTree degSymTree hdeg code v0 p2 p3 p4,
          sym6_pat4 degRawTree degSymTree hdeg code v0 p1 p3 p4,
          sym6_pat4 degRawTree degSymTree hdeg code v0 p1 p2 p4,
          sym6_pat4 degRawTree degSymTree hdeg code v0 p1 p2 p3]
      ring
    -- Match each of the 5 blocks (v0 = 0, 1, 2, 3, 4) independently!
    have h0 : degSymTree.get 512 (pat4Of code 0 2 3 4) * (if col5 code 0 1 == 0 then -4019 else 981) +
        degSymTree.get 512 (pat4Of code 0 1 3 4) * (if col5 code 0 2 == 0 then -4019 else 981) +
        degSymTree.get 512 (pat4Of code 0 1 2 4) * (if col5 code 0 3 == 0 then -4019 else 981) +
        degSymTree.get 512 (pat4Of code 0 1 2 3) * (if col5 code 0 4 == 0 then -4019 else 981) =
        ((perms5WithFirst 0).map (fun p => degRawTree.get 512 (pat4Of code p.1 p.2.1 p.2.2.1 p.2.2.2.1) *
          (if col5 code p.1 p.2.2.2.2 == 0 then -4019 else 981))).sum := by
      rw [hblock 0 1 2 3 4, perms5WithFirst_0]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
    have h1 : degSymTree.get 512 (pat4Of code 1 2 3 4) * (if col5 code 1 0 == 0 then -4019 else 981) +
        degSymTree.get 512 (pat4Of code 1 0 3 4) * (if col5 code 1 2 == 0 then -4019 else 981) +
        degSymTree.get 512 (pat4Of code 1 0 2 4) * (if col5 code 1 3 == 0 then -4019 else 981) +
        degSymTree.get 512 (pat4Of code 1 0 2 3) * (if col5 code 1 4 == 0 then -4019 else 981) =
        ((perms5WithFirst 1).map (fun p => degRawTree.get 512 (pat4Of code p.1 p.2.1 p.2.2.1 p.2.2.2.1) *
          (if col5 code p.1 p.2.2.2.2 == 0 then -4019 else 981))).sum := by
      rw [hblock 1 0 2 3 4, perms5WithFirst_1]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
    have h2 : degSymTree.get 512 (pat4Of code 2 1 3 4) * (if col5 code 2 0 == 0 then -4019 else 981) +
        degSymTree.get 512 (pat4Of code 2 0 3 4) * (if col5 code 2 1 == 0 then -4019 else 981) +
        degSymTree.get 512 (pat4Of code 2 0 1 4) * (if col5 code 2 3 == 0 then -4019 else 981) +
        degSymTree.get 512 (pat4Of code 2 0 1 3) * (if col5 code 2 4 == 0 then -4019 else 981) =
        ((perms5WithFirst 2).map (fun p => degRawTree.get 512 (pat4Of code p.1 p.2.1 p.2.2.1 p.2.2.2.1) *
          (if col5 code p.1 p.2.2.2.2 == 0 then -4019 else 981))).sum := by
      rw [hblock 2 0 1 3 4, perms5WithFirst_2]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
    have h3 : degSymTree.get 512 (pat4Of code 3 1 2 4) * (if col5 code 3 0 == 0 then -4019 else 981) +
        degSymTree.get 512 (pat4Of code 3 0 2 4) * (if col5 code 3 1 == 0 then -4019 else 981) +
        degSymTree.get 512 (pat4Of code 3 0 1 4) * (if col5 code 3 2 == 0 then -4019 else 981) +
        degSymTree.get 512 (pat4Of code 3 0 1 2) * (if col5 code 3 4 == 0 then -4019 else 981) =
        ((perms5WithFirst 3).map (fun p => degRawTree.get 512 (pat4Of code p.1 p.2.1 p.2.2.1 p.2.2.2.1) *
          (if col5 code p.1 p.2.2.2.2 == 0 then -4019 else 981))).sum := by
      rw [hblock 3 0 1 2 4, perms5WithFirst_3]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
    have h4 : degSymTree.get 512 (pat4Of code 4 1 2 3) * (if col5 code 4 0 == 0 then -4019 else 981) +
        degSymTree.get 512 (pat4Of code 4 0 2 3) * (if col5 code 4 1 == 0 then -4019 else 981) +
        degSymTree.get 512 (pat4Of code 4 0 1 3) * (if col5 code 4 2 == 0 then -4019 else 981) +
        degSymTree.get 512 (pat4Of code 4 0 1 2) * (if col5 code 4 3 == 0 then -4019 else 981) =
        ((perms5WithFirst 4).map (fun p => degRawTree.get 512 (pat4Of code p.1 p.2.1 p.2.2.1 p.2.2.2.1) *
          (if col5 code p.1 p.2.2.2.2 == 0 then -4019 else 981))).sum := by
      rw [hblock 4 0 1 2 3, perms5WithFirst_4]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
    rw [← h0, ← h1, ← h2, ← h3, ← h4]
    simp only [pat4Of, col5_symm code 1 0, col5_symm code 2 0, col5_symm code 3 0, col5_symm code 4 0,
      col5_symm code 2 1, col5_symm code 3 1, col5_symm code 4 1, col5_symm code 3 2,
      col5_symm code 4 2, col5_symm code 4 3]
    ring
  · -- 2. (1, 1) PSD rows
    simp only [foldl_add_list, zero_add]
    have hswap : ∀ (L : List (Int × ITree)),
        (L.map (fun r => r.1 * psd11FactoredU r.2 (decodeTrits code))).sum =
        ∑ σ : Equiv.Perm (Fin 5), (L.map (fun r =>
          r.1 * (r.2.get 2 (col5 (permCode code σ) 0 1) * r.2.get 2 (col5 (permCode code σ) 0 2)))).sum := by
      intro L; induction L with
      | nil => simp
      | cons r tl ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
        congr 1; rw [← Finset.mul_sum]; congr 1
        simp_rw [col5_permCode]
        rw [sum_perm_eq_allPerms5_map (fun p0 p1 p2 _ _ =>
          r.2.get 2 (col5 code p0 p1) * r.2.get 2 (col5 code p0 p2)), allPerms5_sum_by_first]
        dsimp only [psd11FactoredU, psd11Quad]
        simp only [ht01, ht02, ht03, ht04, ht12, ht13, ht14, ht23, ht24, ht34]
        have hb : ∀ v0 : Fin 5, ((perms5WithFirst v0).map (fun p =>
            r.2.get 2 (col5 code p.1 p.2.1) * r.2.get 2 (col5 code p.1 p.2.2.1))).sum =
            match v0 with
            | 0 => psd11Quad (r.2.get 2 (col5 code 0 1)) (r.2.get 2 (col5 code 0 2)) (r.2.get 2 (col5 code 0 3)) (r.2.get 2 (col5 code 0 4))
            | 1 => psd11Quad (r.2.get 2 (col5 code 0 1)) (r.2.get 2 (col5 code 1 2)) (r.2.get 2 (col5 code 1 3)) (r.2.get 2 (col5 code 1 4))
            | 2 => psd11Quad (r.2.get 2 (col5 code 0 2)) (r.2.get 2 (col5 code 1 2)) (r.2.get 2 (col5 code 2 3)) (r.2.get 2 (col5 code 2 4))
            | 3 => psd11Quad (r.2.get 2 (col5 code 0 3)) (r.2.get 2 (col5 code 1 3)) (r.2.get 2 (col5 code 2 3)) (r.2.get 2 (col5 code 3 4))
            | 4 => psd11Quad (r.2.get 2 (col5 code 0 4)) (r.2.get 2 (col5 code 1 4)) (r.2.get 2 (col5 code 2 4)) (r.2.get 2 (col5 code 3 4)) := by
          intro v0
          rcases (show v0 = 0 ∨ v0 = 1 ∨ v0 = 2 ∨ v0 = 3 ∨ v0 = 4 by fin_cases v0 <;> simp) with rfl | rfl | rfl | rfl | rfl
          · rw [perms5WithFirst_0]; dsimp only [psd11Quad]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
          · rw [perms5WithFirst_1]; dsimp only [psd11Quad]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, col5_symm code 1 0]; ring
          · rw [perms5WithFirst_2]; dsimp only [psd11Quad]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, col5_symm code 2 0, col5_symm code 2 1]; ring
          · rw [perms5WithFirst_3]; dsimp only [psd11Quad]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, col5_symm code 3 0, col5_symm code 3 1, col5_symm code 3 2]; ring
          · rw [perms5WithFirst_4]; dsimp only [psd11Quad]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, col5_symm code 4 0, col5_symm code 4 1, col5_symm code 4 2, col5_symm code 4 3]; ring
        rw [hb 0, hb 1, hb 2, hb 3, hb 4]; dsimp only [psd11Quad]
    exact hswap p11
  · -- 3. (2, 1) PSD rows (root-grouped in `p21`)
    have hpair_id : ∀ (rc a0 a1 b0 b1 c0 c1 : Nat),
        psd21Pair p21 rc a0 a1 b0 b1 c0 c1 =
        (p21.get 2 rc).foldl (fun acc r => acc + r.1 * (r.2.get 8 (a0 + 3 * a1) * r.2.get 8 (b0 + 3 * b1))) 0 +
        (p21.get 2 rc).foldl (fun acc r => acc + r.1 * (r.2.get 8 (a0 + 3 * a1) * r.2.get 8 (c0 + 3 * c1))) 0 +
        (p21.get 2 rc).foldl (fun acc r => acc + r.1 * (r.2.get 8 (b0 + 3 * b1) * r.2.get 8 (a0 + 3 * a1))) 0 +
        (p21.get 2 rc).foldl (fun acc r => acc + r.1 * (r.2.get 8 (b0 + 3 * b1) * r.2.get 8 (c0 + 3 * c1))) 0 +
        (p21.get 2 rc).foldl (fun acc r => acc + r.1 * (r.2.get 8 (c0 + 3 * c1) * r.2.get 8 (a0 + 3 * a1))) 0 +
        (p21.get 2 rc).foldl (fun acc r => acc + r.1 * (r.2.get 8 (c0 + 3 * c1) * r.2.get 8 (b0 + 3 * b1))) 0 := by
      intro rc a0 a1 b0 b1 c0 c1
      dsimp only [psd21Pair, psd21Triple]
      cases hL : p21.get 2 rc with
      | nil => simp
      | cons r tl =>
        simp only [foldl_add_list, zero_add]
        induction (r :: tl) with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    simp_rw [col5_permCode]
    rw [sum_perm_eq_allPerms5_map (fun p0 p1 p2 p3 _ =>
      (p21.get 2 (col5 code p0 p1)).foldl (fun acc r => acc + r.1 *
        (r.2.get 8 (col5 code p0 p2 + 3 * col5 code p1 p2) *
         r.2.get 8 (col5 code p0 p3 + 3 * col5 code p1 p3))) 0), allPerms5_sum_by_first]
    dsimp only [psd21FactoredU]
    simp only [ht01, ht02, ht03, ht04, ht12, ht13, ht14, ht23, ht24, ht34, hpair_id]
    have hb : ∀ v0 : Fin 5, ((perms5WithFirst v0).map (fun p =>
        (p21.get 2 (col5 code p.1 p.2.1)).foldl (fun acc r => acc + r.1 *
          (r.2.get 8 (col5 code p.1 p.2.2.1 + 3 * col5 code p.2.1 p.2.2.1) *
           r.2.get 8 (col5 code p.1 p.2.2.2.1 + 3 * col5 code p.2.1 p.2.2.2.1))) 0)).sum =
        let pair (a b c d e : Fin 5) : Int :=
          let L := p21.get 2 (col5 code a b)
          let i0 := col5 code a c + 3 * col5 code b c
          let i1 := col5 code a d + 3 * col5 code b d
          let i2 := col5 code a e + 3 * col5 code b e
          L.foldl (fun acc r => acc + r.1 * (r.2.get 8 i0 * r.2.get 8 i1)) 0 +
          L.foldl (fun acc r => acc + r.1 * (r.2.get 8 i0 * r.2.get 8 i2)) 0 +
          L.foldl (fun acc r => acc + r.1 * (r.2.get 8 i1 * r.2.get 8 i0)) 0 +
          L.foldl (fun acc r => acc + r.1 * (r.2.get 8 i1 * r.2.get 8 i2)) 0 +
          L.foldl (fun acc r => acc + r.1 * (r.2.get 8 i2 * r.2.get 8 i0)) 0 +
          L.foldl (fun acc r => acc + r.1 * (r.2.get 8 i2 * r.2.get 8 i1)) 0
        match v0 with
        | 0 => pair 0 1 2 3 4 + pair 0 2 1 3 4 + pair 0 3 1 2 4 + pair 0 4 1 2 3
        | 1 => pair 1 0 2 3 4 + pair 1 2 0 3 4 + pair 1 3 0 2 4 + pair 1 4 0 2 3
        | 2 => pair 2 0 1 3 4 + pair 2 1 0 3 4 + pair 2 3 0 1 4 + pair 2 4 0 1 3
        | 3 => pair 3 0 1 2 4 + pair 3 1 0 2 4 + pair 3 2 0 1 4 + pair 3 4 0 1 2
        | 4 => pair 4 0 1 2 3 + pair 4 1 0 2 3 + pair 4 2 0 1 3 + pair 4 3 0 1 2 := by
      intro v0
      rcases (show v0 = 0 ∨ v0 = 1 ∨ v0 = 2 ∨ v0 = 3 ∨ v0 = 4 by fin_cases v0 <;> simp) with rfl | rfl | rfl | rfl | rfl
      · rw [perms5WithFirst_0]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
      · rw [perms5WithFirst_1]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
      · rw [perms5WithFirst_2]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
      · rw [perms5WithFirst_3]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
      · rw [perms5WithFirst_4]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
    rw [hb 0, hb 1, hb 2, hb 3, hb 4]
    simp only [col5_symm code 1 0, col5_symm code 2 0, col5_symm code 3 0, col5_symm code 4 0,
      col5_symm code 2 1, col5_symm code 3 1, col5_symm code 4 1, col5_symm code 3 2,
      col5_symm code 4 2, col5_symm code 4 3]
    ring
  · -- 4. (1, 2) PSD rows
    simp only [foldl_add_list, zero_add]
    have hswap : ∀ (L : List (Int × ITree)),
        (L.map (fun r => r.1 * psd12FactoredU r.2 (decodeTrits code))).sum =
        ∑ σ : Equiv.Perm (Fin 5), (L.map (fun r =>
          r.1 * (r.2.get 16 (col5 (permCode code σ) 0 1 + 3 * col5 (permCode code σ) 0 2 + 9 * col5 (permCode code σ) 1 2) *
                 r.2.get 16 (col5 (permCode code σ) 0 3 + 3 * col5 (permCode code σ) 0 4 + 9 * col5 (permCode code σ) 3 4)))).sum := by
      intro L; induction L with
      | nil => simp
      | cons r tl ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
        congr 1; rw [← Finset.mul_sum]; congr 1
        simp_rw [col5_permCode]
        rw [sum_perm_eq_allPerms5_map (fun p0 p1 p2 p3 p4 =>
          r.2.get 16 (col5 code p0 p1 + 3 * col5 code p0 p2 + 9 * col5 code p1 p2) *
          r.2.get 16 (col5 code p0 p3 + 3 * col5 code p0 p4 + 9 * col5 code p3 p4)), allPerms5_sum_by_first]
        dsimp only [psd12FactoredU]
        simp only [hhorner3, ht01, ht02, ht03, ht04, ht12, ht13, ht14, ht23, ht24, ht34]
        have hb : ∀ v0 : Fin 5, ((perms5WithFirst v0).map (fun p =>
            r.2.get 16 (col5 code p.1 p.2.1 + 3 * col5 code p.1 p.2.2.1 + 9 * col5 code p.2.1 p.2.2.1) *
            r.2.get 16 (col5 code p.1 p.2.2.2.1 + 3 * col5 code p.1 p.2.2.2.2 + 9 * col5 code p.2.2.2.1 p.2.2.2.2))).sum =
            let v (a b c d : Fin 5) : Int :=
              let py (u w : Fin 5) : Int :=
                r.2.get 16 (col5 code v0 u + 3 * col5 code v0 w + 9 * col5 code u w) +
                r.2.get 16 (col5 code v0 w + 3 * col5 code v0 u + 9 * col5 code u w)
              2 * (py a b * py c d + py a c * py b d + py a d * py b c)
            match v0 with | 0 => v 1 2 3 4 | 1 => v 0 2 3 4 | 2 => v 0 1 3 4 | 3 => v 0 1 2 4 | 4 => v 0 1 2 3 := by
          intro v0
          rcases (show v0 = 0 ∨ v0 = 1 ∨ v0 = 2 ∨ v0 = 3 ∨ v0 = 4 by fin_cases v0 <;> simp) with rfl | rfl | rfl | rfl | rfl
          · rw [perms5WithFirst_0]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, col5_symm code 2 1, col5_symm code 3 1, col5_symm code 4 1, col5_symm code 3 2, col5_symm code 4 2, col5_symm code 4 3]; ring
          · rw [perms5WithFirst_1]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, col5_symm code 2 0, col5_symm code 3 0, col5_symm code 4 0, col5_symm code 3 2, col5_symm code 4 2, col5_symm code 4 3]; ring
          · rw [perms5WithFirst_2]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, col5_symm code 1 0, col5_symm code 3 0, col5_symm code 4 0, col5_symm code 3 1, col5_symm code 4 1, col5_symm code 4 3]; ring
          · rw [perms5WithFirst_3]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, col5_symm code 1 0, col5_symm code 2 0, col5_symm code 4 0, col5_symm code 2 1, col5_symm code 4 1, col5_symm code 4 2]; ring
          · rw [perms5WithFirst_4]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, col5_symm code 1 0, col5_symm code 2 0, col5_symm code 3 0, col5_symm code 2 1, col5_symm code 3 1, col5_symm code 3 2]; ring
        rw [hb 0, hb 1, hb 2, hb 3, hb 4]
        simp only [col5_symm code 1 0, col5_symm code 2 0, col5_symm code 3 0, col5_symm code 4 0,
          col5_symm code 2 1, col5_symm code 3 1, col5_symm code 4 1, col5_symm code 3 2,
          col5_symm code 4 2, col5_symm code 4 3]
    exact hswap p12
  · -- 5. (3, 1) PSD rows (root-grouped in `p31`)
    have htri_id : ∀ (rc ia ib : Nat),
        (match p31.get 16 rc with
         | [] => (0 : Int)
         | rows => rows.foldl (fun acc r => acc + r.1 * (2 * r.2.get 16 ia * r.2.get 16 ib)) 0) =
        (p31.get 16 rc).foldl (fun acc r => acc + r.1 * (r.2.get 16 ia * r.2.get 16 ib)) 0 +
        (p31.get 16 rc).foldl (fun acc r => acc + r.1 * (r.2.get 16 ib * r.2.get 16 ia)) 0 := by
      intro rc ia ib
      cases hL : p31.get 16 rc with
      | nil => simp
      | cons r tl =>
        simp only [foldl_add_list, zero_add]
        induction (r :: tl) with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have htri_eq : ∀ (c01 c02 c12 c0a c1a c2a c0b c1b c2b : Nat),
        psd31Triple p31 c01 c02 c12 c0a c1a c2a c0b c1b c2b =
        (p31.get 16 (c01 + 3 * c02 + 9 * c12)).foldl (fun acc r => acc + r.1 * (r.2.get 16 (c0a + 3 * c1a + 9 * c2a) * r.2.get 16 (c0b + 3 * c1b + 9 * c2b))) 0 +
        (p31.get 16 (c01 + 3 * c02 + 9 * c12)).foldl (fun acc r => acc + r.1 * (r.2.get 16 (c0b + 3 * c1b + 9 * c2b) * r.2.get 16 (c0a + 3 * c1a + 9 * c2a))) 0 := by
      intro c01 c02 c12 c0a c1a c2a c0b c1b c2b
      dsimp only [psd31Triple]; simp only [hhorner3]; exact htri_id _ _ _
    simp_rw [col5_permCode]
    rw [sum_perm_eq_allPerms5_map (fun p0 p1 p2 p3 p4 =>
      (p31.get 16 (col5 code p0 p1 + 3 * col5 code p0 p2 + 9 * col5 code p1 p2)).foldl (fun acc r => acc + r.1 *
        (r.2.get 16 (col5 code p0 p3 + 3 * col5 code p1 p3 + 9 * col5 code p2 p3) *
         r.2.get 16 (col5 code p0 p4 + 3 * col5 code p1 p4 + 9 * col5 code p2 p4))) 0),
      allPerms5_sum_by_first]
    dsimp only [psd31FactoredU]
    have hb0 : psd31Block0 p31 (decodeTrits code) =
        ((perms5WithFirst 0).map (fun p =>
          (p31.get 16 (col5 code p.1 p.2.1 + 3 * col5 code p.1 p.2.2.1 + 9 * col5 code p.2.1 p.2.2.1)).foldl
            (fun acc r => acc + r.1 *
              (r.2.get 16 (col5 code p.1 p.2.2.2.1 + 3 * col5 code p.2.1 p.2.2.2.1 + 9 * col5 code p.2.2.1 p.2.2.2.1) *
               r.2.get 16 (col5 code p.1 p.2.2.2.2 + 3 * col5 code p.2.1 p.2.2.2.2 + 9 * col5 code p.2.2.1 p.2.2.2.2))) 0)).sum := by
      dsimp only [psd31Block0]
      rw [perms5WithFirst_0]
      simp only [htri_eq, ht01, ht02, ht03, ht04, ht12, ht13, ht14, ht23, ht24, ht34]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        col5_symm code 2 1, col5_symm code 3 1, col5_symm code 4 1, col5_symm code 3 2,
        col5_symm code 4 2, col5_symm code 4 3]; ring
    have hb1 : psd31Block1 p31 (decodeTrits code) =
        ((perms5WithFirst 1).map (fun p =>
          (p31.get 16 (col5 code p.1 p.2.1 + 3 * col5 code p.1 p.2.2.1 + 9 * col5 code p.2.1 p.2.2.1)).foldl
            (fun acc r => acc + r.1 *
              (r.2.get 16 (col5 code p.1 p.2.2.2.1 + 3 * col5 code p.2.1 p.2.2.2.1 + 9 * col5 code p.2.2.1 p.2.2.2.1) *
               r.2.get 16 (col5 code p.1 p.2.2.2.2 + 3 * col5 code p.2.1 p.2.2.2.2 + 9 * col5 code p.2.2.1 p.2.2.2.2))) 0)).sum := by
      dsimp only [psd31Block1]
      rw [perms5WithFirst_1]
      simp only [htri_eq, ht01, ht02, ht03, ht04, ht12, ht13, ht14, ht23, ht24, ht34]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        col5_symm code 1 0, col5_symm code 2 0, col5_symm code 3 0, col5_symm code 4 0,
        col5_symm code 3 2, col5_symm code 4 2, col5_symm code 4 3]; ring
    have hb2 : psd31Block2 p31 (decodeTrits code) =
        ((perms5WithFirst 2).map (fun p =>
          (p31.get 16 (col5 code p.1 p.2.1 + 3 * col5 code p.1 p.2.2.1 + 9 * col5 code p.2.1 p.2.2.1)).foldl
            (fun acc r => acc + r.1 *
              (r.2.get 16 (col5 code p.1 p.2.2.2.1 + 3 * col5 code p.2.1 p.2.2.2.1 + 9 * col5 code p.2.2.1 p.2.2.2.1) *
               r.2.get 16 (col5 code p.1 p.2.2.2.2 + 3 * col5 code p.2.1 p.2.2.2.2 + 9 * col5 code p.2.2.1 p.2.2.2.2))) 0)).sum := by
      dsimp only [psd31Block2]
      rw [perms5WithFirst_2]
      simp only [htri_eq, ht01, ht02, ht03, ht04, ht12, ht13, ht14, ht23, ht24, ht34]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        col5_symm code 1 0, col5_symm code 2 0, col5_symm code 3 0, col5_symm code 4 0,
        col5_symm code 2 1, col5_symm code 3 1, col5_symm code 4 1,
        col5_symm code 4 3]; ring
    have hb3 : psd31Block3 p31 (decodeTrits code) =
        ((perms5WithFirst 3).map (fun p =>
          (p31.get 16 (col5 code p.1 p.2.1 + 3 * col5 code p.1 p.2.2.1 + 9 * col5 code p.2.1 p.2.2.1)).foldl
            (fun acc r => acc + r.1 *
              (r.2.get 16 (col5 code p.1 p.2.2.2.1 + 3 * col5 code p.2.1 p.2.2.2.1 + 9 * col5 code p.2.2.1 p.2.2.2.1) *
               r.2.get 16 (col5 code p.1 p.2.2.2.2 + 3 * col5 code p.2.1 p.2.2.2.2 + 9 * col5 code p.2.2.1 p.2.2.2.2))) 0)).sum := by
      dsimp only [psd31Block3]
      rw [perms5WithFirst_3]
      simp only [htri_eq, ht01, ht02, ht03, ht04, ht12, ht13, ht14, ht23, ht24, ht34]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        col5_symm code 1 0, col5_symm code 2 0, col5_symm code 3 0, col5_symm code 4 0,
        col5_symm code 2 1, col5_symm code 3 1, col5_symm code 4 1, col5_symm code 3 2,
        col5_symm code 4 2]; ring
    have hb4 : psd31Block4 p31 (decodeTrits code) =
        ((perms5WithFirst 4).map (fun p =>
          (p31.get 16 (col5 code p.1 p.2.1 + 3 * col5 code p.1 p.2.2.1 + 9 * col5 code p.2.1 p.2.2.1)).foldl
            (fun acc r => acc + r.1 *
              (r.2.get 16 (col5 code p.1 p.2.2.2.1 + 3 * col5 code p.2.1 p.2.2.2.1 + 9 * col5 code p.2.2.1 p.2.2.2.1) *
               r.2.get 16 (col5 code p.1 p.2.2.2.2 + 3 * col5 code p.2.1 p.2.2.2.2 + 9 * col5 code p.2.2.1 p.2.2.2.2))) 0)).sum := by
      dsimp only [psd31Block4]
      rw [perms5WithFirst_4]
      simp only [htri_eq, ht01, ht02, ht03, ht04, ht12, ht13, ht14, ht23, ht24, ht34]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        col5_symm code 1 0, col5_symm code 2 0, col5_symm code 3 0, col5_symm code 4 0,
        col5_symm code 2 1, col5_symm code 3 1, col5_symm code 4 1, col5_symm code 3 2,
        col5_symm code 4 2, col5_symm code 4 3]; ring
    rw [hb0, hb1, hb2, hb3, hb4]

/-- `priceVal k` is $S_5$-invariant on codes. -/
lemma priceVal_permCode (k code : Nat) (σ : Equiv.Perm (Fin 5)) :
    priceVal k (permCode code σ) = priceVal k code := by
  have hrew : ∀ c : Nat, (2 : Int) * priceVal k c =
      ∑ u : Fin 5, ∑ v : Fin 5,
        ((if col5 c u v > 0 then (k : Int) else 0) - (if col5 c u v == 2 then (6 : Int) else 0)) := fun c => by
    have hdiag : ∀ u : Fin 5, col5 c u u = 0 := fun u => by simp [col5]
    dsimp only [priceVal]
    simp only [List.foldl, Fin.sum_univ_five, hdiag,
      col5_symm c 1 0, col5_symm c 2 0, col5_symm c 3 0, col5_symm c 4 0,
      col5_symm c 2 1, col5_symm c 3 1, col5_symm c 4 1, col5_symm c 3 2,
      col5_symm c 4 2, col5_symm c 4 3]
    norm_num; ring
  have h1 : (2 : Int) * priceVal k (permCode code σ) = (2 : Int) * priceVal k code := by
    rw [hrew, hrew]; simp_rw [col5_permCode]
    rw [Equiv.sum_comp σ (fun u => ∑ v : Fin 5, ((if col5 code u (σ v) > 0 then (k : Int) else 0) -
      (if col5 code u (σ v) == 2 then (6 : Int) else 0)))]
    refine Finset.sum_congr rfl fun u _ => Equiv.sum_comp σ (fun v =>
      (if col5 code u v > 0 then (k : Int) else 0) - (if col5 code u v == 2 then (6 : Int) else 0))
  omega

/-- `isAllowed k` is $S_5$-invariant on codes. -/
lemma isAllowed_permCode (k code : Nat) (σ : Equiv.Perm (Fin 5)) :
    isAllowed k (permCode code σ) = isAllowed k code := by
  have hiff : ∀ c : Nat, isAllowed k c = true ↔
      ∀ (S : Finset (Fin 5)), S.card = 4 →
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → col5 c u v > 0) →
        (∑ u ∈ S, ∑ v ∈ S, if u ≠ v ∧ col5 c u v = 2 then (1 : Nat) else 0) ≤ 2 * k := by
    intro c
    have hfaces : ∀ (a b c0 d : Fin 5), a < b → b < c0 → c0 < d →
        (faceExceeds k c a b c0 d = false ↔
          ((col5 c a b > 0 ∧ col5 c a c0 > 0 ∧ col5 c a d > 0 ∧
            col5 c b c0 > 0 ∧ col5 c b d > 0 ∧ col5 c c0 d > 0) →
           (if col5 c a b = 2 then 1 else 0) + (if col5 c a c0 = 2 then 1 else 0) +
           (if col5 c a d = 2 then 1 else 0) + (if col5 c b c0 = 2 then 1 else 0) +
           (if col5 c b d = 2 then 1 else 0) + (if col5 c c0 d = 2 then 1 else 0) ≤ k)) := by
      intro a b c0 d _ _ _
      dsimp only [faceExceeds]
      rw [Bool.and_eq_false_iff]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_iff_eq, not_lt]
      constructor
      · intro h hall
        rcases h with (((((h1 | h2) | h3) | h4) | h5) | h6) | hle
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · exact hle
      · intro h
        by_cases hall : col5 c a b > 0 ∧ col5 c a c0 > 0 ∧ col5 c a d > 0 ∧
            col5 c b c0 > 0 ∧ col5 c b d > 0 ∧ col5 c c0 d > 0
        · right; exact h hall
        · left; omega
    have h4eq : ∀ S : Finset (Fin 5), S.card = 4 →
        S = {0, 1, 2, 3} ∨ S = {0, 1, 2, 4} ∨ S = {0, 1, 3, 4} ∨ S = {0, 2, 3, 4} ∨ S = {1, 2, 3, 4} := by
      intro S hS
      have hcompl : (Finset.univ \ S).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS]
      rcases Finset.card_eq_one.mp hcompl with ⟨x, hx⟩
      have hSx : S = Finset.univ.erase x := by
        ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        have hy : y ∈ Finset.univ \ S ↔ y = x := by rw [hx, Finset.mem_singleton]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hy; tauto
      rw [hSx]; fin_cases x
      · right; right; right; right; decide
      · right; right; right; left; decide
      · right; right; left; decide
      · right; left; decide
      · left; decide
    have hsum4 : ∀ (a b c0 d : Fin 5), a < b → b < c0 → c0 < d →
        (∑ u ∈ ({a, b, c0, d} : Finset (Fin 5)), ∑ v ∈ ({a, b, c0, d} : Finset (Fin 5)),
          if u ≠ v ∧ col5 c u v = 2 then (1 : Nat) else 0) =
        2 * ((if col5 c a b = 2 then 1 else 0) + (if col5 c a c0 = 2 then 1 else 0) +
             (if col5 c a d = 2 then 1 else 0) + (if col5 c b c0 = 2 then 1 else 0) +
             (if col5 c b d = 2 then 1 else 0) + (if col5 c c0 d = 2 then 1 else 0)) := by
      intro a b c0 d hab hbc hcd
      have hne1 : a ≠ b := ne_of_lt hab
      have hne2 : a ≠ c0 := ne_of_lt (lt_trans hab hbc)
      have hne3 : a ≠ d := ne_of_lt (lt_trans (lt_trans hab hbc) hcd)
      have hne4 : b ≠ c0 := ne_of_lt hbc
      have hne5 : b ≠ d := ne_of_lt (lt_trans hbc hcd)
      have hne6 : c0 ≠ d := ne_of_lt hcd
      simp only [Finset.sum_insert (show a ∉ ({b, c0, d} : Finset (Fin 5)) by simp [hne1, hne2, hne3]),
        Finset.sum_insert (show b ∉ ({c0, d} : Finset (Fin 5)) by simp [hne4, hne5]),
        Finset.sum_insert (show c0 ∉ ({d} : Finset (Fin 5)) by simp [hne6]),
        Finset.sum_singleton, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
        hne1, hne2, hne3, hne4, hne5, hne6, hne1.symm, hne2.symm, hne3.symm, hne4.symm, hne5.symm, hne6.symm,
        not_false_eq_true, true_and, col5_symm c b a, col5_symm c c0 a, col5_symm c d a,
        col5_symm c c0 b, col5_symm c d b, col5_symm c d c0]; omega
    have hcl4 : ∀ (a b c0 d : Fin 5), a < b → b < c0 → c0 < d →
        ((∀ u ∈ ({a, b, c0, d} : Finset (Fin 5)), ∀ v ∈ ({a, b, c0, d} : Finset (Fin 5)), u ≠ v → col5 c u v > 0) ↔
         (col5 c a b > 0 ∧ col5 c a c0 > 0 ∧ col5 c a d > 0 ∧
          col5 c b c0 > 0 ∧ col5 c b d > 0 ∧ col5 c c0 d > 0)) := by
      intro a b c0 d hab hbc hcd
      have hne1 : a ≠ b := ne_of_lt hab
      have hne2 : a ≠ c0 := ne_of_lt (lt_trans hab hbc)
      have hne3 : a ≠ d := ne_of_lt (lt_trans (lt_trans hab hbc) hcd)
      have hne4 : b ≠ c0 := ne_of_lt hbc
      have hne5 : b ≠ d := ne_of_lt (lt_trans hbc hcd)
      have hne6 : c0 ≠ d := ne_of_lt hcd
      constructor
      · intro h
        exact ⟨h a (by simp) b (by simp) hne1, h a (by simp) c0 (by simp) hne2,
          h a (by simp) d (by simp) hne3, h b (by simp) c0 (by simp) hne4,
          h b (by simp) d (by simp) hne5, h c0 (by simp) d (by simp) hne6⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩ u hu v hv huv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
        all_goals first | exact absurd rfl huv | assumption | (rw [col5_symm]; assumption)
    dsimp only [isAllowed]
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff,
      hfaces 0 1 2 3 (by decide) (by decide) (by decide),
      hfaces 0 1 2 4 (by decide) (by decide) (by decide),
      hfaces 0 1 3 4 (by decide) (by decide) (by decide),
      hfaces 0 2 3 4 (by decide) (by decide) (by decide),
      hfaces 1 2 3 4 (by decide) (by decide) (by decide)]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ S hSc hcl
      rcases h4eq S hSc with rfl | rfl | rfl | rfl | rfl
      · rw [hsum4 0 1 2 3 (by decide) (by decide) (by decide)]
        have := h1 ((hcl4 0 1 2 3 (by decide) (by decide) (by decide)).mp hcl); omega
      · rw [hsum4 0 1 2 4 (by decide) (by decide) (by decide)]
        have := h2 ((hcl4 0 1 2 4 (by decide) (by decide) (by decide)).mp hcl); omega
      · rw [hsum4 0 1 3 4 (by decide) (by decide) (by decide)]
        have := h3 ((hcl4 0 1 3 4 (by decide) (by decide) (by decide)).mp hcl); omega
      · rw [hsum4 0 2 3 4 (by decide) (by decide) (by decide)]
        have := h4 ((hcl4 0 2 3 4 (by decide) (by decide) (by decide)).mp hcl); omega
      · rw [hsum4 1 2 3 4 (by decide) (by decide) (by decide)]
        have := h5 ((hcl4 1 2 3 4 (by decide) (by decide) (by decide)).mp hcl); omega
    · intro h
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · intro hcl
        have := h {0, 1, 2, 3} (by decide) ((hcl4 0 1 2 3 (by decide) (by decide) (by decide)).mpr hcl)
        rw [hsum4 0 1 2 3 (by decide) (by decide) (by decide)] at this; omega
      · intro hcl
        have := h {0, 1, 2, 4} (by decide) ((hcl4 0 1 2 4 (by decide) (by decide) (by decide)).mpr hcl)
        rw [hsum4 0 1 2 4 (by decide) (by decide) (by decide)] at this; omega
      · intro hcl
        have := h {0, 1, 3, 4} (by decide) ((hcl4 0 1 3 4 (by decide) (by decide) (by decide)).mpr hcl)
        rw [hsum4 0 1 3 4 (by decide) (by decide) (by decide)] at this; omega
      · intro hcl
        have := h {0, 2, 3, 4} (by decide) ((hcl4 0 2 3 4 (by decide) (by decide) (by decide)).mpr hcl)
        rw [hsum4 0 2 3 4 (by decide) (by decide) (by decide)] at this; omega
      · intro hcl
        have := h {1, 2, 3, 4} (by decide) ((hcl4 1 2 3 4 (by decide) (by decide) (by decide)).mpr hcl)
        rw [hsum4 1 2 3 4 (by decide) (by decide) (by decide)] at this; omega
  rw [Bool.eq_iff_iff, hiff, hiff]
  constructor
  · intro h S hSc hcl
    let T := S.image σ.symm
    have hTc : T.card = 4 := by rw [Finset.card_image_of_injective _ σ.symm.injective, hSc]
    have hTcl : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → col5 (permCode code σ) u v > 0 := by
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
      rw [col5_permCode, σ.apply_symm_apply, σ.apply_symm_apply]
      exact hcl a ha b hb (fun heq => huv (by rw [heq]))
    have hres := h T hTc hTcl
    have hsum_eq : (∑ u ∈ T, ∑ v ∈ T, if u ≠ v ∧ col5 (permCode code σ) u v = 2 then (1 : Nat) else 0) =
        ∑ a ∈ S, ∑ b ∈ S, if a ≠ b ∧ col5 code a b = 2 then (1 : Nat) else 0 := by
      dsimp only [T]
      rw [Finset.sum_image (fun _ _ _ _ h => σ.symm.injective h)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => σ.symm.injective h)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [col5_permCode, σ.apply_symm_apply, σ.apply_symm_apply]
      simp [σ.symm.injective.ne_iff]
    rwa [hsum_eq] at hres
  · intro h S hSc hcl
    let T := S.image σ
    have hTc : T.card = 4 := by rw [Finset.card_image_of_injective _ σ.injective, hSc]
    have hTcl : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → col5 code u v > 0 := by
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
      have h1 := hcl a ha b hb (fun heq => huv (by rw [heq]))
      rwa [col5_permCode] at h1
    have hres := h T hTc hTcl
    have hsum_eq : (∑ u ∈ T, ∑ v ∈ T, if u ≠ v ∧ col5 code u v = 2 then (1 : Nat) else 0) =
        ∑ a ∈ S, ∑ b ∈ S, if a ≠ b ∧ col5 (permCode code σ) a b = 2 then (1 : Nat) else 0 := by
      dsimp only [T]
      rw [Finset.sum_image (fun _ _ _ _ h => σ.injective h)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => σ.injective h)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [col5_permCode]
      simp [σ.injective.ne_iff]
    rwa [hsum_eq] at hres

/-- `dualScore` is $S_5$-invariant whenever `checkDegTree` holds. -/
lemma dualScore_permCode (degRawTree degSymTree : ITree)
    (hdeg : checkDegTree degRawTree degSymTree = true)
    (p11 : List (Int × ITree)) (p21 : GTree (List (Int × ITree)))
    (p12 : List (Int × ITree)) (p31 : GTree (List (Int × ITree)))
    (code : Nat) (τ : Equiv.Perm (Fin 5)) :
    dualScore degSymTree p11 p21 p12 p31 (permCode code τ) =
      dualScore degSymTree p11 p21 p12 p31 code := by
  rw [dualScore_eq_sum_perm degRawTree degSymTree hdeg, dualScore_eq_sum_perm degRawTree degSymTree hdeg]
  simp_rw [permCode_mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => rawDualTerm degRawTree p11 p21 p12 p31 (permCode code σ))

end FlagCertVerification

/-! ### 3. Main Theorem 4: Five-Vertex Flag-SDP Inequality on Arbitrary Finite Simple Graphs -/

section Theorem4Main

/-- The five Flag-SDP margin constants $(\varepsilon_1, \dots, \varepsilon_5) = (0.030, 0.060, 0.032, 0.080, 0.017)$. -/
noncomputable def flagEps (k : ℕ) : ℝ :=
  match k with
  | 1 => 3 / 100
  | 2 => 3 / 50
  | 3 => 4 / 125
  | 4 => 2 / 25
  | 5 => 17 / 1000
  | _ => 0

private theorem flag_ineq_of_cert {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (hmin : ∀ v : V, (8038 / 10000 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ))
    (F : V → V → Prop) [DecidableRel F]
    (hF_symm : ∀ u v, F u v ↔ F v u)
    (hF_sub : ∀ u v, F u v → G.Adj u v)
    (k : Nat) (hFk : ∀ Q : Finset V, G.IsNClique 4 Q →
      (∑ u ∈ Q, ∑ v ∈ Q, if u ≠ v ∧ F u v then (1 : Nat) else 0) ≤ 2 * k)
    (target : Int) (degRawTree degSymTree : ITree)
    (p11 : List (Int × ITree)) (p21 : GTree (List (Int × ITree)))
    (p12 : List (Int × ITree)) (p31 : GTree (List (Int × ITree)))
    (hdeg : checkDegTree degRawTree degSymTree = true)
    (hpsd : checkPsdTrees p11 p21 p12 p31 = true)
    (hmarg : ∀ i : Fin reps792.size, isAllowed k reps792[i] = true →
      target ≤ priceVal k reps792[i] * 100000000000000 - dualScore degSymTree p11 p21 p12 p31 reps792[i]) :
    (target : ℝ) / (1000000000000000 : ℝ) ≤
      (k : ℝ) * ((∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) ^ 2) -
      6 * ((∑ u : V, ∑ v : V, if F u v then (1 : ℝ) else 0) / (Fintype.card V : ℝ) ^ 2) := by
  classical
  let colV (u v : V) : Nat := if G.Adj u v then (if F u v then 2 else 1) else 0
  have hcolV_symm : ∀ u v : V, colV u v = colV v u := fun u v => by
    dsimp only [colV]
    by_cases hG : G.Adj u v
    · have hG' : G.Adj v u := (G.adj_comm u v).mp hG
      by_cases hF : F u v
      · have hF' : F v u := (hF_symm u v).mp hF; simp [hG, hG', hF, hF']
      · have hF' : ¬ F v u := fun x => hF ((hF_symm u v).mpr x); simp [hG, hG', hF, hF']
    · have hG' : ¬ G.Adj v u := fun x => hG ((G.adj_comm u v).mpr x); simp [hG, hG']
  have hcolV_diag : ∀ u : V, colV u u = 0 := fun u => by simp [colV]
  have hcolV_lt3 : ∀ u v : V, colV u v < 3 := fun u v => by dsimp only [colV]; split_ifs <;> omega
  let code5 (x : Fin 5 → V) : Nat := encode5 (fun i j => colV (x i) (x j))
  have hcol5_code5 : ∀ (x : Fin 5 → V) (i j : Fin 5), col5 (code5 x) i j = colV (x i) (x j) :=
    fun x i j => col5_encode5 _ (fun a b => hcolV_symm (x a) (x b))
      (fun a => hcolV_diag (x a)) (fun a b => hcolV_lt3 (x a) (x b)) i j
  have hcode5_perm : ∀ (x : Fin 5 → V) (σ : Equiv.Perm (Fin 5)),
      permCode (code5 x) σ = code5 (x ∘ σ) := fun x σ => by
    dsimp only [permCode, code5]; congr 1; funext u v; exact hcol5_code5 x (σ u) (σ v)
  have hcode5_allowed : ∀ x : Fin 5 → V, isAllowed k (code5 x) = true := by
    intro x
    have hface : ∀ a b c d : Fin 5, a < b → b < c → c < d → faceExceeds k (code5 x) a b c d = false := by
      intro a b c d hab hbc hcd
      dsimp only [faceExceeds]
      simp only [hcol5_code5, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_iff_eq, not_lt]
      by_cases hall : colV (x a) (x b) > 0 ∧ colV (x a) (x c) > 0 ∧ colV (x a) (x d) > 0 ∧
          colV (x b) (x c) > 0 ∧ colV (x b) (x d) > 0 ∧ colV (x c) (x d) > 0
      · right
        have hadj_of_pos : ∀ u v : V, colV u v > 0 → G.Adj u v := fun u v h => by
          by_cases hG : G.Adj u v
          · exact hG
          · simp [colV, hG] at h
        have h1 : G.Adj (x a) (x b) := hadj_of_pos _ _ hall.1
        have h2 : G.Adj (x a) (x c) := hadj_of_pos _ _ hall.2.1
        have h3 : G.Adj (x a) (x d) := hadj_of_pos _ _ hall.2.2.1
        have h4 : G.Adj (x b) (x c) := hadj_of_pos _ _ hall.2.2.2.1
        have h5 : G.Adj (x b) (x d) := hadj_of_pos _ _ hall.2.2.2.2.1
        have h6 : G.Adj (x c) (x d) := hadj_of_pos _ _ hall.2.2.2.2.2
        have hne1 : x a ≠ x b := G.ne_of_adj h1; have hne2 : x a ≠ x c := G.ne_of_adj h2
        have hne3 : x a ≠ x d := G.ne_of_adj h3; have hne4 : x b ≠ x c := G.ne_of_adj h4
        have hne5 : x b ≠ x d := G.ne_of_adj h5; have hne6 : x c ≠ x d := G.ne_of_adj h6
        let Q : Finset V := {x a, x b, x c, x d}
        have hQcl : G.IsNClique 4 Q := by
          refine ⟨?_, ?_⟩
          · intro u hu v hv huv
            simp only [Q, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
            all_goals first
              | exact absurd rfl huv
              | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm
              | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm
          · rw [Finset.card_insert_of_notMem (by simp [hne1, hne2, hne3]),
                Finset.card_insert_of_notMem (by simp [hne4, hne5]),
                Finset.card_insert_of_notMem (by simp [hne6]), Finset.card_singleton]
        have hQred := hFk Q hQcl
        dsimp only [Q] at hQred
        simp only [Finset.sum_insert (show x a ∉ ({x b, x c, x d} : Finset V) by simp [hne1, hne2, hne3]),
          Finset.sum_insert (show x b ∉ ({x c, x d} : Finset V) by simp [hne4, hne5]),
          Finset.sum_insert (show x c ∉ ({x d} : Finset V) by simp [hne6]),
          Finset.sum_singleton, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
          hne1, hne2, hne3, hne4, hne5, hne6, hne1.symm, hne2.symm, hne3.symm,
          hne4.symm, hne5.symm, hne6.symm, not_false_eq_true, true_and] at hQred
        have hFcol : ∀ u v : V, G.Adj u v → (colV u v = 2 ↔ F u v) := fun u v huv => by
          dsimp only [colV]; simp only [huv, ↓reduceIte]; split_ifs with hF <;> simp [hF]
        simp only [hFcol _ _ h1, hFcol _ _ h2, hFcol _ _ h3, hFcol _ _ h4, hFcol _ _ h5, hFcol _ _ h6]
        have hs1 : F (x b) (x a) ↔ F (x a) (x b) := hF_symm _ _
        have hs2 : F (x c) (x a) ↔ F (x a) (x c) := hF_symm _ _
        have hs3 : F (x d) (x a) ↔ F (x a) (x d) := hF_symm _ _
        have hs4 : F (x c) (x b) ↔ F (x b) (x c) := hF_symm _ _
        have hs5 : F (x d) (x b) ↔ F (x b) (x d) := hF_symm _ _
        have hs6 : F (x d) (x c) ↔ F (x c) (x d) := hF_symm _ _
        simp only [hs1, hs2, hs3, hs4, hs5, hs6] at hQred; omega
      · left; omega
    dsimp only [isAllowed]
    simp [hface 0 1 2 3 (by decide) (by decide) (by decide),
      hface 0 1 2 4 (by decide) (by decide) (by decide),
      hface 0 1 3 4 (by decide) (by decide) (by decide),
      hface 0 2 3 4 (by decide) (by decide) (by decide),
      hface 1 2 3 4 (by decide) (by decide) (by decide)]
  have hpt : ∀ x : Fin 5 → V,
      target ≤ priceVal k (code5 x) * 100000000000000 - dualScore degSymTree p11 p21 p12 p31 (code5 x) := by
    intro x
    have hlt : code5 x < 59049 := encode5_lt _ (fun i j => hcolV_lt3 (x i) (x j))
    rcases exists_rep792_of_lt (code5 x) hlt with ⟨i, σ, hσ⟩
    have hall_i : isAllowed k reps792[i] = true := by rw [← hσ, isAllowed_permCode, hcode5_allowed x]
    have hmi := hmarg i hall_i
    rw [← hσ, priceVal_permCode, dualScore_permCode degRawTree degSymTree hdeg] at hmi
    exact hmi
  -- 3. Nonnegativity of `∑ x : Fin 5 → V, rawDualTerm ... (code5 x)`!
  have hraw_nonneg : 0 ≤ ∑ x : Fin 5 → V, rawDualTerm degRawTree p11 p21 p12 p31 (code5 x) := by
    dsimp only [checkDegTree] at hdeg
    simp only [Bool.and_eq_true] at hdeg
    have hdeg_nn : ∀ pat, 0 ≤ degRawTree.get 512 pat := fun pat => by
      have := GTree.get_prop_of_all hdeg.1 512 pat; simpa using this
    dsimp only [checkPsdTrees] at hpsd
    simp only [Bool.and_eq_true] at hpsd
    rcases hpsd with ⟨⟨⟨hp11_nn, hp21_nn⟩, hp12_nn⟩, hp31_nn⟩
    let e5 : (Fin 5 → V) ≃ (V × V × V × V × V) := {
      toFun := fun x => (x 0, x 1, x 2, x 3, x 4)
      invFun := fun t i => match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2.1 | 4 => t.2.2.2.2
      left_inv := fun x => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl
    }
    have h5sum : ∀ f : V → V → V → V → V → Int,
        ∑ x : Fin 5 → V, f (x 0) (x 1) (x 2) (x 3) (x 4) =
        ∑ v0 : V, ∑ v1 : V, ∑ v2 : V, ∑ v3 : V, ∑ v4 : V, f v0 v1 v2 v3 v4 := fun f => by
      rw [← Equiv.sum_comp e5.symm]; simp only [e5, Equiv.coe_fn_symm_mk]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ => ?_; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ => ?_; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ => ?_; rw [Fintype.sum_prod_type]
    dsimp only [rawDualTerm]
    simp only [Finset.sum_add_distrib]
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_
    · -- (a) Degree rows
      have hrew : ∀ x : Fin 5 → V,
          degRawTree.get 512 (pat4Of (code5 x) 0 1 2 3) * (if col5 (code5 x) 0 4 == 0 then -4019 else 981) =
          degRawTree.get 512 (colV (x 0) (x 1) + 3 * colV (x 0) (x 2) + 9 * colV (x 0) (x 3) +
            27 * colV (x 1) (x 2) + 81 * colV (x 1) (x 3) + 243 * colV (x 2) (x 3)) *
          (if colV (x 0) (x 4) == 0 then -4019 else 981) := fun x => by simp only [pat4Of, hcol5_code5]
      simp_rw [hrew]
      rw [h5sum (fun v0 v1 v2 v3 v4 =>
        degRawTree.get 512 (colV v0 v1 + 3 * colV v0 v2 + 9 * colV v0 v3 +
          27 * colV v1 v2 + 81 * colV v1 v3 + 243 * colV v2 v3) *
        (if colV v0 v4 == 0 then -4019 else 981))]
      refine Finset.sum_nonneg fun v0 _ => Finset.sum_nonneg fun v1 _ =>
        Finset.sum_nonneg fun v2 _ => Finset.sum_nonneg fun v3 _ => ?_
      rw [← Finset.mul_sum]; refine mul_nonneg (hdeg_nn _) ?_
      have hterm : ∀ v4 : V, (if colV v0 v4 == 0 then (-4019 : Int) else 981) =
          (if G.Adj v0 v4 then (5000 : Int) else 0) - 4019 := fun v4 => by
        dsimp only [colV]; by_cases hG : G.Adj v0 v4
        · by_cases hF : F v0 v4 <;> simp [hG, hF]
        · simp [hG]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_filter]
      have hf : (Finset.univ.filter (fun v4 : V => G.Adj v0 v4)).card = G.degree v0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext v4; simp [SimpleGraph.mem_neighborFinset]
      rw [Finset.sum_const, hf, nsmul_eq_mul]
      have hmin0 := hmin v0
      have hR : (0 : ℝ) ≤ ((G.degree v0 : Int) * 5000 - (Fintype.card V : Int) * 4019 : Int) := by push_cast; linarith
      exact_mod_cast hR
    · -- (b) (1, 1) PSD rows
      simp_rw [foldl_add_list, zero_add]
      have : ∀ (L : List (Int × ITree)), (∀ r ∈ L, 0 ≤ r.1) →
          0 ≤ ∑ x : Fin 5 → V, (L.map (fun r =>
            r.1 * (r.2.get 2 (col5 (code5 x) 0 1) * r.2.get 2 (col5 (code5 x) 0 2)))).sum := by
        intro L hL; induction L with
        | nil => simp
        | cons r tl ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
          refine add_nonneg ?_ (ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)))
          rw [← Finset.mul_sum]; refine mul_nonneg (hL r List.mem_cons_self) ?_
          simp_rw [hcol5_code5]
          rw [h5sum (fun v0 v1 v2 _ _ => r.2.get 2 (colV v0 v1) * r.2.get 2 (colV v0 v2))]
          refine Finset.sum_nonneg fun v0 _ => ?_
          have hinner : ∑ v1 : V, ∑ v2 : V, ∑ _ : V, ∑ _ : V,
                (r.2.get 2 (colV v0 v1) * r.2.get 2 (colV v0 v2)) =
              ((Fintype.card V : Int) ^ 2) * (∑ u : V, r.2.get 2 (colV v0 u)) ^ 2 := by
            simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
          rw [hinner]; positivity
      exact this p11 (fun r hr => by
        rw [List.all_eq_true] at hp11_nn; simpa using hp11_nn r hr)
    · -- (c) (2, 1) PSD rows (root-grouped)
      simp_rw [hcol5_code5, foldl_add_list, zero_add]
      rw [h5sum (fun v0 v1 v2 v3 _ =>
        ((p21.get 2 (colV v0 v1)).map (fun r =>
          r.1 * (r.2.get 8 (colV v0 v2 + 3 * colV v1 v2) * r.2.get 8 (colV v0 v3 + 3 * colV v1 v3)))).sum)]
      refine Finset.sum_nonneg fun v0 _ => Finset.sum_nonneg fun v1 _ => ?_
      have hL_nn : ∀ r ∈ p21.get 2 (colV v0 v1), 0 ≤ r.1 := fun r hr => by
        have h1 := GTree.get_prop_of_all hp21_nn 2 (colV v0 v1)
        rw [List.all_eq_true] at h1; simpa using h1 r hr
      have : ∀ (L : List (Int × ITree)), (∀ r ∈ L, 0 ≤ r.1) →
          0 ≤ ∑ v2 : V, ∑ v3 : V, ∑ _ : V, (L.map (fun r =>
            r.1 * (r.2.get 8 (colV v0 v2 + 3 * colV v1 v2) * r.2.get 8 (colV v0 v3 + 3 * colV v1 v3)))).sum := by
        intro L hL; induction L with
        | nil => simp
        | cons r tl ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
          refine add_nonneg ?_ (ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)))
          simp_rw [← Finset.mul_sum]
          refine mul_nonneg (hL r List.mem_cons_self) ?_
          simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          have : (∑ x : V, r.2.get 8 (colV v0 x + 3 * colV v1 x)) *
              ((Fintype.card V : Int) * ∑ x : V, r.2.get 8 (colV v0 x + 3 * colV v1 x)) =
              (Fintype.card V : Int) * (∑ x : V, r.2.get 8 (colV v0 x + 3 * colV v1 x)) ^ 2 := by ring
          rw [this]; positivity
      exact this _ hL_nn
    · -- (d) (1, 2) PSD rows
      simp_rw [foldl_add_list, zero_add]
      have : ∀ (L : List (Int × ITree)), (∀ r ∈ L, 0 ≤ r.1) →
          0 ≤ ∑ x : Fin 5 → V, (L.map (fun r =>
            r.1 * (r.2.get 16 (col5 (code5 x) 0 1 + 3 * col5 (code5 x) 0 2 + 9 * col5 (code5 x) 1 2) *
                   r.2.get 16 (col5 (code5 x) 0 3 + 3 * col5 (code5 x) 0 4 + 9 * col5 (code5 x) 3 4)))).sum := by
        intro L hL; induction L with
        | nil => simp
        | cons r tl ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
          refine add_nonneg ?_ (ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)))
          rw [← Finset.mul_sum]; refine mul_nonneg (hL r List.mem_cons_self) ?_
          simp_rw [hcol5_code5]
          rw [h5sum (fun v0 v1 v2 v3 v4 =>
            r.2.get 16 (colV v0 v1 + 3 * colV v0 v2 + 9 * colV v1 v2) *
            r.2.get 16 (colV v0 v3 + 3 * colV v0 v4 + 9 * colV v3 v4))]
          refine Finset.sum_nonneg fun v0 _ => ?_
          have hinner : ∑ v1 : V, ∑ v2 : V, ∑ v3 : V, ∑ v4 : V,
                (r.2.get 16 (colV v0 v1 + 3 * colV v0 v2 + 9 * colV v1 v2) *
                 r.2.get 16 (colV v0 v3 + 3 * colV v0 v4 + 9 * colV v3 v4)) =
              (∑ v1 : V, ∑ v2 : V, r.2.get 16 (colV v0 v1 + 3 * colV v0 v2 + 9 * colV v1 v2)) ^ 2 := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
          rw [hinner]; exact sq_nonneg _
      exact this p12 (fun r hr => by
        rw [List.all_eq_true] at hp12_nn; simpa using hp12_nn r hr)
    · -- (e) (3, 1) PSD rows (root-grouped)
      simp_rw [hcol5_code5, foldl_add_list, zero_add]
      rw [h5sum (fun v0 v1 v2 v3 v4 =>
        ((p31.get 16 (colV v0 v1 + 3 * colV v0 v2 + 9 * colV v1 v2)).map (fun r =>
          r.1 * (r.2.get 16 (colV v0 v3 + 3 * colV v1 v3 + 9 * colV v2 v3) *
                 r.2.get 16 (colV v0 v4 + 3 * colV v1 v4 + 9 * colV v2 v4)))).sum)]
      refine Finset.sum_nonneg fun v0 _ => Finset.sum_nonneg fun v1 _ => Finset.sum_nonneg fun v2 _ => ?_
      have hL_nn : ∀ r ∈ p31.get 16 (colV v0 v1 + 3 * colV v0 v2 + 9 * colV v1 v2), 0 ≤ r.1 := fun r hr => by
        have h1 := GTree.get_prop_of_all hp31_nn 16 (colV v0 v1 + 3 * colV v0 v2 + 9 * colV v1 v2)
        rw [List.all_eq_true] at h1; simpa using h1 r hr
      have : ∀ (L : List (Int × ITree)), (∀ r ∈ L, 0 ≤ r.1) →
          0 ≤ ∑ v3 : V, ∑ v4 : V, (L.map (fun r =>
            r.1 * (r.2.get 16 (colV v0 v3 + 3 * colV v1 v3 + 9 * colV v2 v3) *
                   r.2.get 16 (colV v0 v4 + 3 * colV v1 v4 + 9 * colV v2 v4)))).sum := by
        intro L hL; induction L with
        | nil => simp
        | cons r tl ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
          refine add_nonneg ?_ (ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)))
          simp_rw [← Finset.mul_sum]
          refine mul_nonneg (hL r List.mem_cons_self) ?_
          rw [← Finset.sum_mul, ← sq]; exact sq_nonneg _
      exact this _ hL_nn
  -- 4. Hence `∑ x, dualScore ... (code5 x) ≥ 0`!
  have hdual_nonneg : 0 ≤ ∑ x : Fin 5 → V, dualScore degSymTree p11 p21 p12 p31 (code5 x) := by
    have h1 : ∀ x : Fin 5 → V, dualScore degSymTree p11 p21 p12 p31 (code5 x) =
        ∑ σ : Equiv.Perm (Fin 5), rawDualTerm degRawTree p11 p21 p12 p31 (code5 (x ∘ σ)) := fun x => by
      rw [dualScore_eq_sum_perm degRawTree degSymTree hdeg]
      refine Finset.sum_congr rfl fun σ _ => by rw [hcode5_perm]
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun σ _ => ?_
    have hbij : ∑ x : Fin 5 → V, rawDualTerm degRawTree p11 p21 p12 p31 (code5 (x ∘ σ)) =
        ∑ x : Fin 5 → V, rawDualTerm degRawTree p11 p21 p12 p31 (code5 x) :=
      Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl V)).symm (fun x => rawDualTerm degRawTree p11 p21 p12 p31 (code5 x))
    rw [hbij]; exact hraw_nonneg
  -- 5. Sum `hpt` over all `x : Fin 5 → V`!
  have hsum_pt : (Fintype.card V : Int) ^ 5 * target ≤
      (∑ x : Fin 5 → V, priceVal k (code5 x)) * 100000000000000 := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5 → V))) (fun x _ => hpt x)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
        Finset.sum_sub_distrib, ← Finset.sum_mul] at h1
    push_cast at h1; linarith
  -- 6. Evaluate `∑ x, priceVal k (code5 x) = 10 * n^3 * (k * 2e(G) - 6 * 2|F|)`!
  have hprice_sum : ((∑ x : Fin 5 → V, priceVal k (code5 x) : Int) : ℝ) =
      10 * (Fintype.card V : ℝ) ^ 3 *
        ((k : ℝ) * (∑ v : V, (G.degree v : ℝ)) - 6 * (∑ u : V, ∑ v : V, if F u v then (1 : ℝ) else 0)) := by
    have hpair : ∀ (i j : Fin 5), i ≠ j → ∀ (g : V → V → Int),
        ∑ x : Fin 5 → V, g (x i) (x j) = (Fintype.card V : Int) ^ 3 * ∑ u : V, ∑ v : V, g u v := by
      intro i j hij g
      have hex : ∃ σ : Equiv.Perm (Fin 5), σ 0 = i ∧ σ 1 = j := by
        fin_cases i <;> fin_cases j
        all_goals try exact absurd rfl hij
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
        · exact ⟨Equiv.swap 1 3, by decide, by decide⟩
        · exact ⟨Equiv.swap 1 4, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 2 * Equiv.swap 0 1, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 3 * Equiv.swap 0 1, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 4 * Equiv.swap 0 1, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 2, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 4, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 3, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 3, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 4, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 4 * Equiv.swap 1 4, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 4, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 4 * Equiv.swap 1 2, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 4 * Equiv.swap 1 3, by decide, by decide⟩
      rcases hex with ⟨σ, hσ0, hσ1⟩
      have hre : ∑ x : Fin 5 → V, g (x i) (x j) = ∑ x : Fin 5 → V, g (x 0) (x 1) := by
        rw [← hσ0, ← hσ1]
        exact Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl V)).symm (fun x => g (x 0) (x 1))
      rw [hre]
      let e5 : (Fin 5 → V) ≃ (V × V × V × V × V) := {
        toFun := fun x => (x 0, x 1, x 2, x 3, x 4)
        invFun := fun t a => match a with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2.1 | 4 => t.2.2.2.2
        left_inv := fun x => by ext a; fin_cases a <;> rfl
        right_inv := fun ⟨_, _, _, _, _⟩ => rfl
      }
      rw [← Equiv.sum_comp e5.symm]; simp only [e5, Equiv.coe_fn_symm_mk]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; ring
    let pairScore (u v : V) : Int :=
      (if colV u v > 0 then (k : Int) else 0) - (if colV u v == 2 then (6 : Int) else 0)
    have hp_exp : ∀ x : Fin 5 → V, priceVal k (code5 x) =
        pairScore (x 0) (x 1) + pairScore (x 0) (x 2) + pairScore (x 0) (x 3) + pairScore (x 0) (x 4) +
        pairScore (x 1) (x 2) + pairScore (x 1) (x 3) + pairScore (x 1) (x 4) +
        pairScore (x 2) (x 3) + pairScore (x 2) (x 4) + pairScore (x 3) (x 4) := fun x => by
      dsimp only [priceVal, pairScore]; simp only [List.foldl, hcol5_code5]; ring
    simp_rw [hp_exp, Finset.sum_add_distrib]
    rw [hpair 0 1 (by decide), hpair 0 2 (by decide), hpair 0 3 (by decide), hpair 0 4 (by decide),
        hpair 1 2 (by decide), hpair 1 3 (by decide), hpair 1 4 (by decide),
        hpair 2 3 (by decide), hpair 2 4 (by decide), hpair 3 4 (by decide)]
    have hps_sum : ((∑ u : V, ∑ v : V, pairScore u v : Int) : ℝ) =
        (k : ℝ) * (∑ v : V, (G.degree v : ℝ)) - 6 * (∑ u : V, ∑ v : V, if F u v then (1 : ℝ) else 0) := by
      have hterm : ∀ u v : V, (pairScore u v : ℝ) =
          (k : ℝ) * (if G.Adj u v then (1 : ℝ) else 0) - 6 * (if F u v then (1 : ℝ) else 0) := fun u v => by
        dsimp only [pairScore, colV]
        by_cases hG : G.Adj u v
        · by_cases hF : F u v <;> simp [hG, hF]
        · have hF : ¬ F u v := fun h => hG (hF_sub u v h); simp [hG, hF]
      push_cast; simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun v : V => G.Adj u v) = G.neighborFinset u := by
        ext v; simp [SimpleGraph.mem_neighborFinset]
      rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hps_sum]; ring
  have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn
  have hsum_ptR : ((Fintype.card V : ℝ) ^ 5) * (target : ℝ) ≤
      ((∑ x : Fin 5 → V, priceVal k (code5 x) : Int) : ℝ) * 100000000000000 := by exact_mod_cast hsum_pt
  rw [hprice_sum] at hsum_ptR
  have hdiv : (target : ℝ) / (1000000000000000 : ℝ) * ((Fintype.card V : ℝ) ^ 5 * 1000000000000000) ≤
      ((k : ℝ) * ((∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) ^ 2) -
       6 * ((∑ u : V, ∑ v : V, if F u v then (1 : ℝ) else 0) / (Fintype.card V : ℝ) ^ 2)) *
      ((Fintype.card V : ℝ) ^ 5 * 1000000000000000) := by
    have hL : (target : ℝ) / 1000000000000000 * ((Fintype.card V : ℝ) ^ 5 * 1000000000000000) =
        (Fintype.card V : ℝ) ^ 5 * (target : ℝ) := by ring
    have hR : ((k : ℝ) * ((∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) ^ 2) -
        6 * ((∑ u : V, ∑ v : V, if F u v then (1 : ℝ) else 0) / (Fintype.card V : ℝ) ^ 2)) *
        ((Fintype.card V : ℝ) ^ 5 * 1000000000000000) =
        10 * (Fintype.card V : ℝ) ^ 3 *
        ((k : ℝ) * (∑ v : V, (G.degree v : ℝ)) - 6 * (∑ u : V, ∑ v : V, if F u v then (1 : ℝ) else 0)) *
        100000000000000 := by field_simp [ne_of_gt hnR]; ring
    rw [hL, hR]; exact hsum_ptR
  exact le_of_mul_le_mul_right hdiv (by positivity)

private lemma margins_all_extract {k : Nat} {target : Int} {degSymTree : ITree}
    {p11 : List (Int × ITree)} {p21 : GTree (List (Int × ITree))}
    {p12 : List (Int × ITree)} {p31 : GTree (List (Int × ITree))}
    (h : checkMarginsAll k target degSymTree p11 p21 p12 p31 = true)
    (i : Fin reps792.size) (hall : isAllowed k reps792[i] = true) :
    target ≤ priceVal k reps792[i] * 100000000000000 - dualScore degSymTree p11 p21 p12 p31 reps792[i] := by
  dsimp only [checkMarginsAll, checkMarginOne] at h
  rw [List.all_eq_true] at h
  have hmem : reps792[i] ∈ reps792.toList := by
    have : reps792[i] = reps792.toList[i.1]'(by simp) := rfl
    rw [this]; exact List.getElem_mem _
  have hd := h reps792[i] hmem
  rw [isAllowedT_eq, priceValT_eq, hall] at hd
  simpa [dualScore] using hd

/-- **Theorem 4a (Exact 5-Vertex Flag-SDP Red-Edge Inequality, Self-Contained)**:
on ANY nonempty finite simple graph `G` with minimum degree $\delta(G) \ge 0.8038 |V(G)|$ and
any symmetric red edge subset $F \subseteq E(G)$ such that every $K_4$ in $G$ contains at most
$k \in \{1, 2, 3, 4, 5\}$ red edges,
$$k \frac{2 e(G)}{|V|^2} - 6 \frac{2 |F|}{|V|^2} \ge \varepsilon_k,$$
where $(\varepsilon_1, \dots, \varepsilon_5) = (3/100, 3/50, 4/125, 2/25, 17/1000)$. -/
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
      6 * ((∑ u : V, ∑ v : V, if F u v then (1 : ℝ) else 0) / (Fintype.card V : ℝ) ^ 2) := by
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl
  · have ht := cert_tables_k1; simp only [Bool.and_eq_true] at ht
    have h := flag_ineq_of_cert G hn hmin F hF_symm hF_sub 1 hFk targetK1 degRawTreeK1 degSymTreeK1
      psd11TK1 psd21TK1 psd12TK1 psd31TK1 ht.1 ht.2 (margins_all_extract cert_margins_k1)
    dsimp only [flagEps, targetK1] at h ⊢; norm_num at h ⊢; linarith
  · have ht := cert_tables_k2; simp only [Bool.and_eq_true] at ht
    have h := flag_ineq_of_cert G hn hmin F hF_symm hF_sub 2 hFk targetK2 degRawTreeK2 degSymTreeK2
      psd11TK2 psd21TK2 psd12TK2 psd31TK2 ht.1 ht.2 (margins_all_extract cert_margins_k2)
    dsimp only [flagEps, targetK2] at h ⊢; norm_num at h ⊢; linarith
  · have ht := cert_tables_k3; simp only [Bool.and_eq_true] at ht
    have h := flag_ineq_of_cert G hn hmin F hF_symm hF_sub 3 hFk targetK3 degRawTreeK3 degSymTreeK3
      psd11TK3 psd21TK3 psd12TK3 psd31TK3 ht.1 ht.2 (margins_all_extract cert_margins_k3)
    dsimp only [flagEps, targetK3] at h ⊢; norm_num at h ⊢; linarith
  · have ht := cert_tables_k4; simp only [Bool.and_eq_true] at ht
    have h := flag_ineq_of_cert G hn hmin F hF_symm hF_sub 4 hFk targetK4 degRawTreeK4 degSymTreeK4
      psd11TK4 psd21TK4 psd12TK4 psd31TK4 ht.1 ht.2 (margins_all_extract cert_margins_k4)
    dsimp only [flagEps, targetK4] at h ⊢; norm_num at h ⊢; linarith
  · have ht := cert_tables_k5; simp only [Bool.and_eq_true] at ht
    have h := flag_ineq_of_cert G hn hmin F hF_symm hF_sub 5 hFk targetK5 degRawTreeK5 degSymTreeK5
      psd11TK5 psd21TK5 psd12TK5 psd31TK5 ht.1 ht.2 (margins_all_extract cert_margins_k5)
    dsimp only [flagEps, targetK5] at h ⊢; norm_num at h ⊢; linarith

/-- Every edge of a graph with $\delta(G) \ge 0.8038 |V(G)|$ extends to a $K_4$. -/
lemma edge_extends_to_k4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, (8038 / 10000 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ))
    {u v : V} (huv : G.Adj u v) :
    ∃ Q : Finset V, G.IsNClique 4 Q ∧ u ∈ Q ∧ v ∈ Q := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hnR : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hn
  have hinter2 : ∀ a b : V, (6076 / 10000 : ℝ) * (Fintype.card V : ℝ) ≤
      ((G.neighborFinset a ∩ G.neighborFinset b).card : ℝ) := fun a b => by
    have hu := Finset.card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
    have hle : (G.neighborFinset a ∪ G.neighborFinset b).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hu
    have huR : ((G.neighborFinset a ∪ G.neighborFinset b).card : ℝ) +
        ((G.neighborFinset a ∩ G.neighborFinset b).card : ℝ) = (G.degree a : ℝ) + (G.degree b : ℝ) := by
      exact_mod_cast hu
    have hleR : ((G.neighborFinset a ∪ G.neighborFinset b).card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast hle
    linarith [hmin a, hmin b]
  have hpos_uv : 0 < (G.neighborFinset u ∩ G.neighborFinset v).card := by
    have : (0 : ℝ) < ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) := by nlinarith [hinter2 u v]
    exact_mod_cast this
  rcases Finset.card_pos.mp hpos_uv with ⟨w, hw⟩
  rcases Finset.mem_inter.mp hw with ⟨hwu, hwv⟩
  have huw : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp hwu
  have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hwv
  have hpos_uvw : 0 < ((G.neighborFinset u ∩ G.neighborFinset v) ∩ G.neighborFinset w).card := by
    have hu := Finset.card_union_add_card_inter (G.neighborFinset u ∩ G.neighborFinset v) (G.neighborFinset w)
    have hle : ((G.neighborFinset u ∩ G.neighborFinset v) ∪ G.neighborFinset w).card ≤ Fintype.card V :=
      Finset.card_le_univ _
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hu
    have huR : (((G.neighborFinset u ∩ G.neighborFinset v) ∪ G.neighborFinset w).card : ℝ) +
        (((G.neighborFinset u ∩ G.neighborFinset v) ∩ G.neighborFinset w).card : ℝ) =
        ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) + (G.degree w : ℝ) := by exact_mod_cast hu
    have hleR : (((G.neighborFinset u ∩ G.neighborFinset v) ∪ G.neighborFinset w).card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast hle
    have hposR : (0 : ℝ) < (((G.neighborFinset u ∩ G.neighborFinset v) ∩ G.neighborFinset w).card : ℝ) := by
      nlinarith [hinter2 u v, hmin w]
    exact_mod_cast hposR
  rcases Finset.card_pos.mp hpos_uvw with ⟨z, hz⟩
  rcases Finset.mem_inter.mp hz with ⟨hzuv, hzw⟩
  rcases Finset.mem_inter.mp hzuv with ⟨hzu, hzv⟩
  have huz : G.Adj u z := (SimpleGraph.mem_neighborFinset G u z).mp hzu
  have hvz : G.Adj v z := (SimpleGraph.mem_neighborFinset G v z).mp hzv
  have hwz : G.Adj w z := (SimpleGraph.mem_neighborFinset G w z).mp hzw
  refine ⟨{u, v, w, z}, ⟨?_, ?_⟩, by simp, by simp⟩
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hab
      | exact huv | exact huv.symm | exact huw | exact huw.symm | exact huz | exact huz.symm
      | exact hvw | exact hvw.symm | exact hvz | exact hvz.symm | exact hwz | exact hwz.symm
  · rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj huv, G.ne_of_adj huw, G.ne_of_adj huz]),
        Finset.card_insert_of_notMem (by simp [G.ne_of_adj hvw, G.ne_of_adj hvz]),
        Finset.card_insert_of_notMem (by simp [G.ne_of_adj hwz]), Finset.card_singleton]

/-- **Theorem 4b (Bounded-Ratio Farkas Obstruction, Self-Contained)**:
on ANY nonempty finite simple graph `G` with $\delta(G) \ge 0.8038 |V(G)|$, no symmetric
edge pricing `p` satisfying `∀ Q, G.IsNClique 4 Q → 0 ≤ ∑_{u ≠ v ∈ Q} p u v`, having all
negative edge weights in `[-A, -a]` and all positive edge weights in `[b, B]` (`0 < a ≤ A`,
`0 < b ≤ B`, `(A / a) * (B / b) ≤ 51 / 50`), and nonzero on every edge, can have a negative
total pairing! -/
theorem bounded_ratio_farkas_obstruction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (hmin : ∀ v : V, (8038 / 10000 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ))
    (p : V → V → ℝ) (hp_symm : ∀ u v, p u v = p v u)
    (hp_k4 : ∀ Q : Finset V, G.IsNClique 4 Q → 0 ≤ ∑ u ∈ Q, ∑ v ∈ Q, if u ≠ v then p u v else 0)
    {a A b B : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hratio : (A / a) * (B / b) ≤ 51 / 50)
    (hbounds : ∀ u v : V, G.Adj u v → (-A ≤ p u v ∧ p u v ≤ -a) ∨ (b ≤ p u v ∧ p u v ≤ B)) :
    0 ≤ ∑ u : V, ∑ v : V, if G.Adj u v then p u v else 0 := by
  classical
  let F : V → V → Prop := fun u v => G.Adj u v ∧ p u v < 0
  have hF_symm : ∀ u v, F u v ↔ F v u := fun u v => by dsimp only [F]; rw [G.adj_comm, hp_symm]
  have hF_sub : ∀ u v, F u v → G.Adj u v := fun _ _ h => h.1
  by_cases hneg : ∃ u v : V, F u v
  · rcases hneg with ⟨u0, v0, hF0⟩
    rcases edge_extends_to_k4 G hmin hF0.1 with ⟨Q0, hQ0cl, hu0Q, hv0Q⟩
    let cliques4 : Finset (Finset V) := Finset.univ.filter (fun Q : Finset V => G.IsNClique 4 Q)
    have hcl_ne : cliques4.Nonempty := ⟨Q0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ0cl⟩⟩
    let redCnt (Q : Finset V) : Nat := ∑ u ∈ Q, ∑ v ∈ Q, if u ≠ v ∧ F u v then 1 else 0
    have hred_even : ∀ Q : Finset V, Even (redCnt Q) := fun Q => by
      dsimp only [redCnt]
      induction Q using Finset.induction with
      | empty => exact ⟨0, by simp⟩
      | @insert x s hx ih =>
        rcases ih with ⟨m, hm⟩
        have hstep : (∑ u ∈ insert x s, ∑ v ∈ insert x s, if u ≠ v ∧ F u v then (1 : Nat) else 0) =
            (∑ u ∈ s, ∑ v ∈ s, if u ≠ v ∧ F u v then (1 : Nat) else 0) +
            2 * (∑ v ∈ s, if x ≠ v ∧ F x v then (1 : Nat) else 0) := by
          rw [Finset.sum_insert hx, Finset.sum_insert hx]
          simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
          have h1 : ∑ u ∈ s, ∑ v ∈ insert x s, (if u ≠ v ∧ F u v then (1 : Nat) else 0) =
              (∑ u ∈ s, if u ≠ x ∧ F u x then (1 : Nat) else 0) +
              (∑ u ∈ s, ∑ v ∈ s, if u ≠ v ∧ F u v then (1 : Nat) else 0) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun u _ => Finset.sum_insert hx
          have h2 : (∑ u ∈ s, if u ≠ x ∧ F u x then (1 : Nat) else 0) =
              ∑ v ∈ s, if x ≠ v ∧ F x v then (1 : Nat) else 0 :=
            Finset.sum_congr rfl fun u _ => by simp only [ne_comm, hF_symm u x]
          rw [h1, h2]; ring
        rw [hstep, hm]
        exact ⟨m + ∑ v ∈ s, if x ≠ v ∧ F x v then 1 else 0, by omega⟩
    have hred_le12 : ∀ Q : Finset V, G.IsNClique 4 Q → redCnt Q ≤ 12 := fun Q hQ => by
      dsimp only [redCnt]
      calc ∑ u ∈ Q, ∑ v ∈ Q, (if u ≠ v ∧ F u v then (1 : Nat) else 0)
          ≤ ∑ u ∈ Q, ∑ v ∈ Q, (if u ≠ v then (1 : Nat) else 0) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
              by_cases h1 : u ≠ v <;> by_cases h2 : F u v <;> simp [h1, h2]
        _ = 12 := by
            have h1 : ∀ u ∈ Q, ∑ v ∈ Q, (if u ≠ v then (1 : Nat) else 0) = 3 := fun u hu => by
              have hf : Q.filter (fun v => u ≠ v) = Q.erase u := by
                ext v; simp only [Finset.mem_filter, Finset.mem_erase]
                exact ⟨fun ⟨a, b⟩ => ⟨b.symm, a⟩, fun ⟨a, b⟩ => ⟨b, a.symm⟩⟩
              rw [← Finset.sum_filter, hf, Finset.sum_const, smul_eq_mul, mul_one,
                  Finset.card_erase_of_mem hu, hQ.2]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, hQ.2]
    rcases Finset.exists_max_image cliques4 redCnt hcl_ne with ⟨Qmax, hQmax_mem, hQmax_ge⟩
    have hQmax_cl : G.IsNClique 4 Qmax := (Finset.mem_filter.mp hQmax_mem).2
    rcases hred_even Qmax with ⟨k, hk_eq⟩
    have hk_eq2 : redCnt Qmax = 2 * k := by omega
    have hQmax_ineq : (k : ℝ) * a ≤ (6 - (k : ℝ)) * B := by
      have hsum := hp_k4 Qmax hQmax_cl
      have hupper : ∑ u ∈ Qmax, ∑ v ∈ Qmax, (if u ≠ v then p u v else 0) ≤
          ((12 - 2 * k : Nat) : ℝ) * B - ((2 * k : Nat) : ℝ) * a := by
        have hpt_uv : ∀ u ∈ Qmax, ∀ v ∈ Qmax, (if u ≠ v then p u v else 0) ≤
            (if u ≠ v ∧ ¬ F u v then B else 0) - (if u ≠ v ∧ F u v then a else 0) := fun u hu v hv => by
          by_cases huv : u ≠ v
          · have hadj : G.Adj u v := hQmax_cl.1 hu hv huv
            rcases hbounds u v hadj with ⟨_, hle⟩ | ⟨_, hle⟩
            · have hF : F u v := ⟨hadj, by linarith⟩
              simp [huv, hF]; linarith
            · have hF : ¬ F u v := fun h => by linarith [h.2]
              simp [huv, hF]; linarith
          · simp [huv]
        calc ∑ u ∈ Qmax, ∑ v ∈ Qmax, (if u ≠ v then p u v else 0)
            ≤ ∑ u ∈ Qmax, ∑ v ∈ Qmax,
                ((if u ≠ v ∧ ¬ F u v then B else 0) - (if u ≠ v ∧ F u v then a else 0)) :=
              Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hpt_uv u hu v hv
          _ = (∑ u ∈ Qmax, ∑ v ∈ Qmax, if u ≠ v ∧ ¬ F u v then B else 0) -
              (∑ u ∈ Qmax, ∑ v ∈ Qmax, if u ≠ v ∧ F u v then a else 0) := by simp_rw [Finset.sum_sub_distrib]
          _ = ((12 - 2 * k : Nat) : ℝ) * B - ((2 * k : Nat) : ℝ) * a := by
              have hredR : (∑ u ∈ Qmax, ∑ v ∈ Qmax, if u ≠ v ∧ F u v then a else 0) =
                  ((redCnt Qmax : Nat) : ℝ) * a := by
                dsimp only [redCnt]; push_cast
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
              have hposR : (∑ u ∈ Qmax, ∑ v ∈ Qmax, if u ≠ v ∧ ¬ F u v then B else 0) =
                  ((12 - redCnt Qmax : Nat) : ℝ) * B := by
                have htot12 : ∑ u ∈ Qmax, ∑ v ∈ Qmax, (if u ≠ v then (1 : Nat) else 0) = 12 := by
                  have h1 : ∀ u ∈ Qmax, ∑ v ∈ Qmax, (if u ≠ v then (1 : Nat) else 0) = 3 := fun u hu => by
                    have hf : Qmax.filter (fun v => u ≠ v) = Qmax.erase u := by
                      ext v; simp only [Finset.mem_filter, Finset.mem_erase]
                      exact ⟨fun ⟨x, y⟩ => ⟨y.symm, x⟩, fun ⟨x, y⟩ => ⟨y, x.symm⟩⟩
                    rw [← Finset.sum_filter, hf, Finset.sum_const, smul_eq_mul, mul_one,
                        Finset.card_erase_of_mem hu, hQmax_cl.2]
                  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, hQmax_cl.2]
                have hsplit12 : (∑ u ∈ Qmax, ∑ v ∈ Qmax, if u ≠ v ∧ ¬ F u v then (1 : Nat) else 0) +
                    redCnt Qmax = 12 := by
                  dsimp only [redCnt]; rw [← htot12, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun u _ => ?_
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun v _ => by by_cases h1 : u ≠ v <;> by_cases h2 : F u v <;> simp [h1, h2]
                have hcnt_pos : (∑ u ∈ Qmax, ∑ v ∈ Qmax, if u ≠ v ∧ ¬ F u v then (1 : Nat) else 0) = 12 - redCnt Qmax := by omega
                rw [← hcnt_pos]; push_cast
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
              rw [hredR, hposR, hk_eq2]
      have hk_le6 : 2 * k ≤ 12 := by have := hred_le12 Qmax hQmax_cl; omega
      have hcast_sub : ((12 - 2 * k : Nat) : ℝ) = 12 - 2 * (k : ℝ) := by rw [Nat.cast_sub hk_le6]; push_cast; ring
      rw [hcast_sub] at hupper; push_cast at hupper; linarith
    have hk_ge1 : 1 ≤ k := by
      have hQ0_ge2 : 2 ≤ redCnt Q0 := by
        dsimp only [redCnt]
        have hne0 : u0 ≠ v0 := G.ne_of_adj hF0.1
        have hF0' : F v0 u0 := (hF_symm u0 v0).mp hF0
        have hsub : ({u0, v0} : Finset V) ⊆ Q0 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        calc 2 = (if u0 ≠ v0 ∧ F u0 v0 then 1 else 0) + (if v0 ≠ u0 ∧ F v0 u0 then 1 else 0) := by
              simp [hne0, hne0.symm, hF0, hF0']
          _ ≤ (∑ v ∈ Q0, if u0 ≠ v ∧ F u0 v then 1 else 0) +
              (∑ v ∈ Q0, if v0 ≠ v ∧ F v0 v then 1 else 0) := add_le_add
              (Finset.single_le_sum (f := fun v => if u0 ≠ v ∧ F u0 v then 1 else 0) (fun _ _ => Nat.zero_le _) hv0Q)
              (Finset.single_le_sum (f := fun v => if v0 ≠ v ∧ F v0 v then 1 else 0) (fun _ _ => Nat.zero_le _) hu0Q)
          _ = ∑ u ∈ ({u0, v0} : Finset V), ∑ v ∈ Q0, if u ≠ v ∧ F u v then 1 else 0 := by rw [Finset.sum_pair hne0]
          _ ≤ ∑ u ∈ Q0, ∑ v ∈ Q0, if u ≠ v ∧ F u v then 1 else 0 := Finset.sum_le_sum_of_subset hsub
      have hge := hQmax_ge Q0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ0cl⟩); omega
    have hk_le5 : k ≤ 5 := by
      have hle6 : k ≤ 6 := by have := hred_le12 Qmax hQmax_cl; omega
      by_contra hnot; have hk6 : k = 6 := by omega
      subst hk6; norm_num at hQmax_ineq; linarith
    have hFk_all : ∀ Q : Finset V, G.IsNClique 4 Q → redCnt Q ≤ 2 * k := fun Q hQ => by
      rw [← hk_eq2]; exact hQmax_ge Q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩)
    have hflag := flag_red_edge_bound G hn hmin F hF_symm hF_sub k hk_ge1 hk_le5 hFk_all
    set E2 : ℝ := ∑ v : V, (G.degree v : ℝ)
    set F2 : ℝ := ∑ u : V, ∑ v : V, if F u v then (1 : ℝ) else 0
    have hnR : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hn
    have hE2_le : E2 ≤ (Fintype.card V : ℝ) ^ 2 := by
      dsimp only [E2]
      calc ∑ v : V, (G.degree v : ℝ) ≤ ∑ _ : V, (Fintype.card V : ℝ) := Finset.sum_le_sum fun v _ => by
            have : G.degree v ≤ Fintype.card V := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_univ _
            exact_mod_cast this
        _ = (Fintype.card V : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]
    have hE2_pos : 0 < E2 := by
      have h1 : (8038 / 10000 : ℝ) * (Fintype.card V : ℝ) ^ 2 ≤ E2 := by
        dsimp only [E2]
        calc (8038 / 10000 : ℝ) * (Fintype.card V : ℝ) ^ 2
            = ∑ _ : V, (8038 / 10000 : ℝ) * (Fintype.card V : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
          _ ≤ ∑ v : V, (G.degree v : ℝ) := Finset.sum_le_sum fun v _ => hmin v
      nlinarith [sq_pos_of_pos hnR]
    have hF2_nn : 0 ≤ F2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have h6F2 : 6 * F2 ≤ ((k : ℝ) - flagEps k) * E2 := by
      have hmul := mul_le_mul_of_nonneg_right hflag (sq_nonneg (Fintype.card V : ℝ))
      have hrew : ((k : ℝ) * (E2 / (Fintype.card V : ℝ) ^ 2) - 6 * (F2 / (Fintype.card V : ℝ) ^ 2)) *
          (Fintype.card V : ℝ) ^ 2 = (k : ℝ) * E2 - 6 * F2 := by field_simp [ne_of_gt hnR]
      rw [hrew] at hmul
      have heps_nn : 0 ≤ flagEps k := by
        have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> dsimp only [flagEps] <;> norm_num
      nlinarith
    have hpair_ge : (E2 - F2) * b - F2 * A ≤ ∑ u : V, ∑ v : V, if G.Adj u v then p u v else 0 := by
      have hE2_sum : E2 = ∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0 := by
        dsimp only [E2]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter]
        have hf : Finset.univ.filter (fun v : V => G.Adj u v) = G.neighborFinset u := by
          ext v; simp [SimpleGraph.mem_neighborFinset]
        rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hL : (E2 - F2) * b - F2 * A =
          ∑ u : V, ∑ v : V, ((if G.Adj u v then b else 0) - (if F u v then b + A else 0)) := by
        rw [hE2_sum]; dsimp only [F2]
        have h1 : (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0) * b =
            ∑ u : V, ∑ v : V, if G.Adj u v then b else 0 := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        have h2 : (∑ u : V, ∑ v : V, if F u v then (1 : ℝ) else 0) * (b + A) =
            ∑ u : V, ∑ v : V, if F u v then b + A else 0 := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        simp_rw [Finset.sum_sub_distrib]; linarith
      rw [hL]
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      by_cases hG : G.Adj u v
      · rcases hbounds u v hG with ⟨hlo, hhi⟩ | ⟨hlo, _⟩
        · have hF : F u v := ⟨hG, by linarith⟩
          simp [hG, hF]; linarith
        · have hF : ¬ F u v := fun h => by linarith [h.2]
          simp [hG, hF]; linarith
      · have hF : ¬ F u v := fun h => hG h.1; simp [hG, hF]
    have hAB_le : A * B ≤ (51 / 50 : ℝ) * a * b := by
      have h1 : (A / a) * (B / b) = (A * B) / (a * b) := by ring
      rw [h1, div_le_iff₀ (mul_pos ha hb)] at hratio; linarith
    have h6mk_pos : 0 < 6 - (k : ℝ) := by
      have : (k : ℝ) ≤ 5 := by exact_mod_cast hk_le5
      linarith
    have hA_le : (k : ℝ) * A ≤ (51 / 50 : ℝ) * (6 - (k : ℝ)) * b := by
      have hB_pos : 0 < B := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge1
        nlinarith [hQmax_ineq]
      have hmul1 : (k : ℝ) * A * B ≤ (51 / 50 : ℝ) * (k : ℝ) * a * b := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith [hAB_le]
      have hmul2 : (51 / 50 : ℝ) * ((k : ℝ) * a) * b ≤ (51 / 50 : ℝ) * ((6 - (k : ℝ)) * B) * b := by
        nlinarith [hQmax_ineq]
      nlinarith
    have hrat_strict : (51 / 50 : ℝ) * (6 - (k : ℝ)) * ((k : ℝ) - flagEps k) ≤
        (k : ℝ) * (6 - (k : ℝ) + flagEps k) := by
      have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl <;> dsimp only [flagEps] <;> norm_num
    have hcomb : 0 ≤ (E2 - F2) * b - F2 * A := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge1
      have h1 : 6 * (k : ℝ) * ((E2 - F2) * b - F2 * A) =
          6 * (k : ℝ) * E2 * b - 6 * F2 * ((k : ℝ) * b + (k : ℝ) * A) := by ring
      have h2 : (k : ℝ) * b + (k : ℝ) * A ≤ ((k : ℝ) + (51 / 50 : ℝ) * (6 - (k : ℝ))) * b := by linarith
      have h3 : 6 * F2 * ((k : ℝ) * b + (k : ℝ) * A) ≤
          ((k : ℝ) - flagEps k) * E2 * (((k : ℝ) + (51 / 50 : ℝ) * (6 - (k : ℝ))) * b) := by
        have hpos_rhs : 0 ≤ ((k : ℝ) + (51 / 50 : ℝ) * (6 - (k : ℝ))) * b := by positivity
        calc 6 * F2 * ((k : ℝ) * b + (k : ℝ) * A)
            ≤ 6 * F2 * (((k : ℝ) + (51 / 50 : ℝ) * (6 - (k : ℝ))) * b) :=
              mul_le_mul_of_nonneg_left h2 (by linarith)
          _ ≤ ((k : ℝ) - flagEps k) * E2 * (((k : ℝ) + (51 / 50 : ℝ) * (6 - (k : ℝ))) * b) :=
              mul_le_mul_of_nonneg_right h6F2 hpos_rhs
      have h4 : ((k : ℝ) - flagEps k) * ((k : ℝ) + (51 / 50 : ℝ) * (6 - (k : ℝ))) ≤ 6 * (k : ℝ) := by
        linarith [hrat_strict]
      have h5 : 0 ≤ 6 * (k : ℝ) * ((E2 - F2) * b - F2 * A) := by
        rw [h1]; have hEb : 0 < E2 * b := mul_pos hE2_pos hb; nlinarith [h3, h4]
      nlinarith
    linarith
  · refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
    by_cases hG : G.Adj u v
    · simp only [hG, ↓reduceIte]
      rcases hbounds u v hG with ⟨_, hhi⟩ | ⟨hlo, _⟩
      · exact absurd ⟨u, v, hG, by linarith⟩ hneg
      · linarith
    · simp [hG]

/-- **Theorem 4c (Two-Price Farkas Obstruction, Self-Contained)**:
at $\delta(G) \ge 0.8038 |V(G)|$, NO two-price Farkas separator exists (every edge priced at
either `-a < 0` or `b > 0`). -/
theorem two_price_farkas_obstruction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (hmin : ∀ v : V, (8038 / 10000 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ))
    (p : V → V → ℝ) (hp_symm : ∀ u v, p u v = p v u)
    (hp_k4 : ∀ Q : Finset V, G.IsNClique 4 Q → 0 ≤ ∑ u ∈ Q, ∑ v ∈ Q, if u ≠ v then p u v else 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (htwo : ∀ u v : V, G.Adj u v → p u v = -a ∨ p u v = b) :
    0 ≤ ∑ u : V, ∑ v : V, if G.Adj u v then p u v else 0 :=
  bounded_ratio_farkas_obstruction G hn hmin p hp_symm hp_k4 ha hb
    (by rw [div_self (ne_of_gt ha), div_self (ne_of_gt hb)]; norm_num)
    (fun u v huv => by rcases htwo u v huv with h | h <;> [left; right] <;> exact ⟨le_of_eq h.symm, le_of_eq h⟩)

end Theorem4Main

end FractionalCliqueDecomp
