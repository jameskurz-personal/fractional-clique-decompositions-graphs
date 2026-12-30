module

public import FractionalCliqueDecomp.Basic
public import FractionalCliqueDecomp.JoinRegularData
public import Mathlib.Tactic

/-!
# Theorem 2: Exact $6 - 3\sqrt{3}$ Fractional $K_4$-Decomposition Threshold on Arbitrary Regular Joins

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Proves **Theorem 2** (self-contained, zero external hypotheses or axioms):
1. `arbitrary_regular_join_k4_threshold`: for ANY finite nonempty family of nonempty regular
   simple graphs $H_i$ ($i \in \iota$) each of internal degree $d_i \le |V_i|/2$, if the complete
   join $G = \sum_{i \in \iota} H_i$ satisfies $\delta(G) \ge (6 - 3\sqrt{3}) |V(G)|$, then $G$
   admits a fractional $K_4$-decomposition.
2. `arbitrary_regular_triangleFree_join_k4_threshold`: in particular, the complete join of
   arbitrarily many nonempty regular triangle-free graphs with $\delta(G) \ge (6 - 3\sqrt{3}) |V(G)|$
   admits a fractional $K_4$-decomposition.

All 916 exact integer-scaled $\mathbb{Q}(\sqrt{3})$ polarization witnesses and all 399 topological
DAG cells across $m \in \{2, 3, 4, 5\}$ from `JoinRegularData` are verified directly in the Lean
kernel via `decide +kernel` (zero `native_decide`, zero external solvers).
-/

@[expose] public section

namespace FractionalCliqueDecomp

open JoinRegularData

instance : Inhabited JoinWit := ⟨⟨[], [], 1, []⟩⟩
instance : Inhabited CellNode := ⟨⟨[], .empty⟩⟩

/-! ### 1. Exact Scaled $\mathbb{Q}(\sqrt{3})$ Integer Arithmetic and Soundness -/

section Q3Arithmetic

def q3Add (x y : Q3Int) : Q3Int := (x.1 + y.1, x.2 + y.2)
def q3Sub (x y : Q3Int) : Q3Int := (x.1 - y.1, x.2 - y.2)
def q3Scale (k : Int) (x : Q3Int) : Q3Int := (k * x.1, k * x.2)
def q3Mul (x y : Q3Int) : Q3Int := (x.1 * y.1 + 3 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Exact decision procedure for `a + b * √3 ≥ 0` over `ℤ × ℤ`. -/
def q3Nonneg (x : Q3Int) : Bool :=
  let a := x.1; let b := x.2
  if a ≥ 0 && b ≥ 0 then true
  else if a ≤ 0 && b ≤ 0 then a == 0 && b == 0
  else if a ≥ 0 then decide (a * a ≥ 3 * b * b)
  else decide (3 * b * b ≥ a * a)

/-- Real value `(a + b * √3)` without scale division. -/
noncomputable def q3Val (x : Q3Int) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 3

/-- Scaled real value `(a + b * √3) / K`. -/
noncomputable def q3Real (K : Nat) (x : Q3Int) : ℝ := q3Val x / (K : ℝ)

lemma q3Val_add (x y : Q3Int) : q3Val (q3Add x y) = q3Val x + q3Val y := by
  dsimp only [q3Val, q3Add]; push_cast; ring

lemma q3Val_sub (x y : Q3Int) : q3Val (q3Sub x y) = q3Val x - q3Val y := by
  dsimp only [q3Val, q3Sub]; push_cast; ring

lemma q3Val_scale (k : Int) (x : Q3Int) : q3Val (q3Scale k x) = (k : ℝ) * q3Val x := by
  dsimp only [q3Val, q3Scale]; push_cast; ring

lemma q3Val_mul (x y : Q3Int) : q3Val (q3Mul x y) = q3Val x * q3Val y := by
  dsimp only [q3Val, q3Mul]; push_cast
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  calc (x.1 : ℝ) * (y.1 : ℝ) + 3 * (x.2 : ℝ) * (y.2 : ℝ) + ((x.1 : ℝ) * (y.2 : ℝ) + (x.2 : ℝ) * (y.1 : ℝ)) * Real.sqrt 3
      = (x.1 : ℝ) * (y.1 : ℝ) + (x.2 : ℝ) * (y.2 : ℝ) * (Real.sqrt 3 * Real.sqrt 3) +
        ((x.1 : ℝ) * (y.2 : ℝ) + (x.2 : ℝ) * (y.1 : ℝ)) * Real.sqrt 3 := by rw [hsq]; ring
    _ = ((x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 3) * ((y.1 : ℝ) + (y.2 : ℝ) * Real.sqrt 3) := by ring

lemma q3Val_nonneg_of_bool {x : Q3Int} (h : q3Nonneg x = true) : 0 ≤ q3Val x := by
  rcases x with ⟨a, b⟩
  dsimp only [q3Nonneg, q3Val] at h ⊢
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  by_cases h1 : a ≥ 0 ∧ b ≥ 0
  · have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1.1
    have hb : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h1.2
    nlinarith
  · have h1b : (decide (a ≥ 0) && decide (b ≥ 0)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
    rw [h1b] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : a ≤ 0 ∧ b ≤ 0
    · have h2b : (decide (a ≤ 0) && decide (b ≤ 0)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h2
      rw [h2b] at h; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, h.2]; norm_num
    · have h2b : (decide (a ≤ 0) && decide (b ≤ 0)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
      rw [h2b] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases ha0 : a ≥ 0
      · simp only [ha0, ↓reduceIte, decide_eq_true_eq] at h
        have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha0
        have hsqR : (3 : ℝ) * (b : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := by
          have : 3 * b * b ≤ a * a := h
          have hR : (3 * b * b : ℝ) ≤ (a * a : ℝ) := by exact_mod_cast this
          nlinarith
        have hdiff : ((a : ℝ) + (b : ℝ) * Real.sqrt 3) * ((a : ℝ) - (b : ℝ) * Real.sqrt 3) =
            (a : ℝ) ^ 2 - 3 * (b : ℝ) ^ 2 := by nlinarith [hsq]
        have hb_neg : (b : ℝ) < 0 := by
          have : b < 0 := by omega
          exact_mod_cast this
        have hpos : 0 < (a : ℝ) - (b : ℝ) * Real.sqrt 3 := by nlinarith
        nlinarith
      · simp only [ha0, ↓reduceIte, decide_eq_true_eq] at h
        have hb_pos : (0 : ℝ) < (b : ℝ) := by
          have : 0 < b := by omega
          exact_mod_cast this
        have ha_neg : (a : ℝ) < 0 := by
          have : a < 0 := by omega
          exact_mod_cast this
        have hsqR : (a : ℝ) ^ 2 ≤ (3 : ℝ) * (b : ℝ) ^ 2 := by
          have : a * a ≤ 3 * b * b := h
          have hR : (a * a : ℝ) ≤ (3 * b * b : ℝ) := by exact_mod_cast this
          nlinarith
        have hdiff : ((b : ℝ) * Real.sqrt 3 + (a : ℝ)) * ((b : ℝ) * Real.sqrt 3 - (a : ℝ)) =
            3 * (b : ℝ) ^ 2 - (a : ℝ) ^ 2 := by nlinarith [hsq]
        have hpos : 0 < (b : ℝ) * Real.sqrt 3 - (a : ℝ) := by nlinarith
        nlinarith

lemma q3Real_le_of_bool {K : Nat} (hK : 0 < K) {x y : Q3Int} (h : q3Nonneg (q3Sub y x) = true) :
    q3Real K x ≤ q3Real K y := by
  have hnn := q3Val_nonneg_of_bool h
  rw [q3Val_sub] at hnn
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  dsimp only [q3Real]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hKR)

lemma q3Val_nonneg_iff (q : Q3Int) (hnn : 0 ≤ q3Val q) : q3Nonneg q = true := by
  rcases q with ⟨a, b⟩
  by_contra hfalse
  have hneg_b : q3Nonneg (-a, -b) = true := by
    dsimp only [q3Nonneg] at hfalse ⊢
    by_cases ha0 : a ≥ 0 <;> by_cases hb0 : b ≥ 0
    · exfalso; exact hfalse (by simp [ha0, hb0])
    · have hbn : b < 0 := by omega
      have hlt : a * a < 3 * b * b := by
        simp only [ha0, hb0, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hfalse
        by_cases hal : a ≤ 0
        · have haeq : a = 0 := by omega
          subst haeq; simp only [le_refl, decide_true, show b ≤ 0 by omega, Bool.and_self, ↓reduceIte,
            beq_self_eq_true, Bool.true_and, beq_iff_eq] at hfalse; nlinarith
        · simp only [hal, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            decide_eq_true_eq] at hfalse; omega
      have hnb : -b ≥ 0 := by omega
      by_cases hna0 : -a ≥ 0
      · simp only [hna0, hnb, decide_true, Bool.and_self, ↓reduceIte]
      · simp only [hna0, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          show ¬ (-b ≤ 0) by omega, Bool.and_false, decide_eq_true_eq]
        nlinarith
    · have han : a < 0 := by omega
      by_cases hbe : b = 0
      · subst hbe
        have hna : -a ≥ 0 := by omega
        have h00 : (-(0 : Int)) ≥ 0 := by omega
        simp only [hna, h00, decide_true, Bool.and_self, ↓reduceIte]
      · have hlt : 3 * b * b < a * a := by
          simp only [show ¬ (a ≥ 0) by omega, decide_false, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, show ¬ (b ≤ 0) by omega, Bool.and_false, decide_eq_true_eq] at hfalse
          omega
        have hna : -a ≥ 0 := by omega
        have hnb : ¬ (-b ≥ 0) := by omega
        have hnal : ¬ (-a ≤ 0) := by omega
        simp only [hna, hnb, hnal, decide_true, decide_false, Bool.and_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        nlinarith
    · have hna : -a ≥ 0 := by omega
      have hnb : -b ≥ 0 := by omega
      simp only [hna, hnb, decide_true, Bool.and_self, ↓reduceIte]
  have hle := q3Val_nonneg_of_bool hneg_b
  dsimp only [q3Val] at hnn hle; push_cast at hle
  have h0 : (a : ℝ) + (b : ℝ) * Real.sqrt 3 = 0 := by linarith
  have hirr : Irrational (Real.sqrt 3) := irrational_sqrt_ofNat_iff.mpr (fun ⟨q, hq⟩ => by
    have : q < 2 := by nlinarith
    interval_cases q <;> omega)
  have hb0 : b = 0 := by
    by_contra hne
    have hneR : (b : ℝ) ≠ 0 := by exact_mod_cast hne
    have hrat : ((((-a : Int) : ℚ) / ((b : Int) : ℚ) : ℚ) : ℝ) = Real.sqrt 3 := by
      push_cast; field_simp [hneR]; linarith
    exact hirr ⟨((-a : Int) : ℚ) / ((b : Int) : ℚ), hrat⟩
  subst hb0
  have ha0 : a = 0 := by
    have : (a : ℝ) = 0 := by simpa using h0
    exact_mod_cast this
  subst ha0; exact hfalse (by decide)

def q3Lt (x y : Q3Int) : Bool := x != y && q3Nonneg (q3Sub y x)

lemma q3Val_lt_of_bool {x y : Q3Int} (h : q3Lt x y = true) : q3Val x < q3Val y := by
  dsimp only [q3Lt] at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  have hle := q3Val_nonneg_of_bool h.2
  rw [q3Val_sub] at hle
  refine lt_of_le_of_ne (by linarith) fun heq => h.1 ?_
  have h0 : q3Val (q3Sub y x) = 0 := by rw [q3Val_sub]; linarith
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
  dsimp only [q3Sub, q3Val] at h0; push_cast at h0
  have hirr : Irrational (Real.sqrt 3) := irrational_sqrt_ofNat_iff.mpr (fun ⟨q, hq⟩ => by
    have : q < 2 := by nlinarith
    interval_cases q <;> omega)
  have hb : b1 = b2 := by
    by_contra hne
    have hneR : (b2 : ℝ) - (b1 : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Ne.symm hne)
    have hrat : ((((a1 - a2 : Int) : ℚ) / ((b2 - b1 : Int) : ℚ) : ℚ) : ℝ) = Real.sqrt 3 := by
      push_cast; field_simp [hneR]; linarith
    exact hirr ⟨((a1 - a2 : Int) : ℚ) / ((b2 - b1 : Int) : ℚ), hrat⟩
  subst hb
  have ha : a1 = a2 := by
    have : (a1 : ℝ) = (a2 : ℝ) := by linarith
    exact_mod_cast this
  subst ha; rfl

end Q3Arithmetic

/-! ### 2. Continuum Profile Cone $\mathcal{C}_m$, Polarization $B_m$, and Kernel DAG Verification -/

section ContinuumCone

/-- Ordered list of all allowed 4-clique profiles for case `m` (`n = m + 3`):
4-tuples `(a, b, c, d)` with `a ≤ b ≤ c ≤ d < m + 3` where each `i < m` appears at most twice
and each `i ≥ m` appears at most once. Matches Python `combinations_with_replacement(range(m+3), 4)`. -/
def profilesList (m : Nat) : List (Nat × Nat × Nat × Nat) :=
  let n := m + 3
  (List.range n).flatMap fun a =>
  (List.range n).flatMap fun b =>
  if a ≤ b then
    (List.range n).flatMap fun c =>
    if b ≤ c then
      (List.range n).flatMap fun d =>
      if c ≤ d then
        let cnt (i : Nat) : Nat :=
          (if a == i then 1 else 0) + (if b == i then 1 else 0) +
          (if c == i then 1 else 0) + (if d == i then 1 else 0)
        let ok := (List.range n).all fun i => cnt i ≤ (if i < m then 2 else 1)
        if ok then [(a, b, c, d)] else []
      else []
    else []
  else []

/-- Exact multiplicity of pair `(i, j)` (`i ≤ j`) in profile `q = (a, b, c, d)`. -/
def profPairMult (q : Nat × Nat × Nat × Nat) (i j : Nat) : Nat :=
  let (a, b, c, d) := q
  (if a == i && b == j then 1 else 0) +
  (if a == i && c == j then 1 else 0) +
  (if a == i && d == j then 1 else 0) +
  (if b == i && c == j then 1 else 0) +
  (if b == i && d == j then 1 else 0) +
  (if c == i && d == j then 1 else 0)

/-- Ordered list of demand rows for case `m`: cross pairs `(i, j)` (`i < j`) followed by
internal pairs `(i, i)` (`i < m`). -/
def edgesList (m : Nat) : List (Nat × Nat) :=
  let n := m + 3
  let cross := (List.range n).flatMap fun i =>
    (List.range n).flatMap fun j => if i < j then [(i, j)] else []
  let internal := (List.range m).map fun i => (i, i)
  cross ++ internal

/-- Check a single integer-scaled $\mathbb{Q}(\sqrt{3})$ witness `w : JoinWit` at `(K, m)`:
1. `w.xv.length = m + 3`, `w.yv.length = m + 3`, `w.den > 0`,
2. Every entry `(colIdx, c)` has `colIdx < profs.size` and `q3Nonneg c = true`,
3. For every edge row `(i, j) ∈ edgesList m`, `K^2 * ∑ mult * c = w.den * (4 * K^2 * B(x, y))`! -/
def checkSingleWit (K m : Nat) (profs : Array (Nat × Nat × Nat × Nat)) (edges : List (Nat × Nat))
    (w : JoinWit) : Bool :=
  let n := m + 3
  let KInt : Int := (K : Int)
  let K2 : Int := KInt * KInt
  let denInt : Int := (w.den : Int)
  w.xv.length == n && w.yv.length == n && w.den > 0 &&
  w.entries.all (fun e => decide (e.1 < profs.size) && q3Nonneg e.2) &&
  edges.all fun (i, j) =>
    let lhs := w.entries.foldl (fun (acc : Q3Int) e =>
      let mult := profPairMult profs[e.1]! i j
      if mult == 0 then acc else q3Add acc (q3Scale ((mult : Int) * K2) e.2)
    ) (0, 0)
    let yi := w.xv[i]!
    let zi := w.yv[i]!
    let xi := if i < m then q3Add yi (KInt, 0) else yi
    let wi := if i < m then q3Add zi (KInt, 0) else zi
    let rhs :=
      if i != j then
        let yj := w.xv[j]!
        let zj := w.yv[j]!
        let xj := if j < m then q3Add yj (KInt, 0) else yj
        let wj := if j < m then q3Add zj (KInt, 0) else zj
        q3Scale (2 * denInt) (q3Add (q3Mul xi wj) (q3Mul xj wi))
      else
        q3Scale denInt (q3Add (q3Mul xi zi) (q3Mul wi yi))
    lhs == rhs

/-- Check a slice `[lo, hi)` of witnesses in `wits`. -/
def checkWitsSlice (K m : Nat) (wits : Array JoinWit) (lo hi : Nat) : Bool :=
  let profs := (profilesList m).toArray
  let edges := edgesList m
  (List.range (hi - lo)).all fun d =>
    checkSingleWit K m profs edges wits[lo + d]!

/-- Sum of `List Q3Int`. -/
def q3ListSum (xs : List Q3Int) : Q3Int := xs.foldl q3Add (0, 0)

/-- Target sum `S_m = (5/2 - m) + (3/2) √3` at even integer scale `K`. -/
def targetSumQ3 (K m : Nat) : Q3Int :=
  (((5 : Int) - 2 * (m : Int)) * ((K / 2 : Nat) : Int), 3 * ((K / 2 : Nat) : Int))

/-- Check that `p` is a valid permutation of `0..len-1`. -/
def isPermList (len : Nat) (p : List Nat) : Bool :=
  p.length == len && (List.range len).all (fun i => p.contains i)

/-- Apply group permutation `(p1, p2)` (`p1` on `0..m-1`, `p2` on `m..m+2`). -/
def applyGroupPerm {α : Type} [Inhabited α] (m : Nat) (p1 p2 : List Nat) (xs : List α) : List α :=
  (p1.map fun i => xs[i]!) ++ (p2.map fun j => xs[m + j]!)

/-- Check that `PairRef` witnesses the pair `(u, v)` from `wits`. -/
def checkPairRef (m : Nat) (wits : Array JoinWit) (u v : List Q3Int) (ref : PairRef) : Bool :=
  ref.wid < wits.size && isPermList m ref.p1 && isPermList 3 ref.p2 &&
  let w := wits[ref.wid]!
  let pu := applyGroupPerm m ref.p1 ref.p2 u
  let pv := applyGroupPerm m ref.p1 ref.p2 v
  if ref.swapped then pu == w.yv && pv == w.xv else pu == w.xv && pv == w.yv

/-- Suffix sum bounds `(∑_{j ≥ k} lo_j, ∑_{j ≥ k} hi_j)` for branch-and-bound pruning. -/
def sufSumBounds : List (Q3Int × Q3Int) → List (Q3Int × Q3Int)
  | [] => [((0, 0), (0, 0))]
  | b :: rest =>
    match sufSumBounds rest with
    | [] => [((0, 0), (0, 0))]
    | s :: ss => (q3Add b.1 s.1, q3Add b.2 s.2) :: s :: ss

/-- Pruned branch-and-bound enumeration of box-slice vertex templates (free coord `i` set to `0`). -/
def enumPruned (S : Q3Int) (i : Nat) :
    Nat → List (Q3Int × Q3Int) → List (Q3Int × Q3Int) → Q3Int → Q3Int → List (List Q3Int)
  | _, [], _, _, _ => [[]]
  | k, b :: bs, _ :: sufs, curLo, curHi =>
    let rem := match sufs with | s :: _ => s | [] => ((0, 0), (0, 0))
    if k == i then
      let nLo := q3Add curLo b.1
      let nHi := q3Add curHi b.2
      if q3Nonneg (q3Sub S (q3Add nLo rem.1)) && q3Nonneg (q3Sub (q3Add nHi rem.2) S) then
        (enumPruned S i (k + 1) bs sufs nLo nHi).map fun xs => ((0 : Int), (0 : Int)) :: xs
      else []
    else
      let tryVal (v : Q3Int) : List (List Q3Int) :=
        let nLo := q3Add curLo v
        let nHi := q3Add curHi v
        if q3Nonneg (q3Sub S (q3Add nLo rem.1)) && q3Nonneg (q3Sub (q3Add nHi rem.2) S) then
          (enumPruned S i (k + 1) bs sufs nLo nHi).map fun xs => v :: xs
        else []
      if b.1 == b.2 then tryVal b.1 else tryVal b.1 ++ tryVal b.2
  | _, _, [], _, _ => []

/-- Enumerate exact box-slice vertices (at most 1 interior coordinate) with exact branch-and-bound pruning. -/
def cellVertices (K m : Nat) (bounds : List (Q3Int × Q3Int)) : List (List Q3Int) :=
  let n := m + 3
  let S := targetSumQ3 K m
  let sufs := sufSumBounds bounds
  let raw := (List.range n).flatMap fun i =>
    (enumPruned S i 0 bounds sufs (0, 0) (0, 0)).filterMap fun x =>
      let t := q3Sub S (q3ListSum x)
      let bi := bounds[i]!
      if q3Nonneg (q3Sub t bi.1) && q3Nonneg (q3Sub bi.2 t) then
        some (x.set i t)
      else none
  raw.foldl (fun acc v => if acc.contains v then acc else acc ++ [v]) []

/-- Single-pass length-and-zip predicate checker (prevents double evaluation in kernel WHNF). -/
def checkListZipLen {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && checkListZipLen p as bs
  | _, _ => false

lemma checkListZipLen_eq {α β : Type} (p : α → β → Bool) (xs : List α) (ys : List β) :
    checkListZipLen p xs ys = (xs.length == ys.length && (List.zip xs ys).all (fun ab => p ab.1 ab.2)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a as ih =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      simp only [checkListZipLen, ih, List.length_cons, List.zip_cons_cons, List.all_cons]
      have hlen : (as.length + 1 == bs.length + 1) = (as.length == bs.length) := by
        rw [Bool.eq_iff_iff]; simp
      rw [hlen]
      cases p a b <;> cases (as.length == bs.length) <;> rfl

/-- Upper-triangular pairs `(vs[i], vs[j])` with `i ≤ j`. -/
def upperPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => (x :: xs).map (fun y => (x, y)) ++ upperPairs xs

/-- Check a `ChildRef` against target bounds `targetB`, requiring `ref.cid < curCid`. -/
def checkChildRef (m : Nat) (cells : Array CellNode) (curCid : Nat)
    (targetB : List (Q3Int × Q3Int)) (ref : ChildRef) : Bool :=
  ref.cid < curCid && isPermList m ref.p1 && isPermList 3 ref.p2 &&
  applyGroupPerm m ref.p1 ref.p2 targetB == cells[ref.cid]!.bounds

/-- Check a single DAG cell `cells[cid]` at `(K, m)`. -/
def checkCellNode (K m : Nat) (wits : Array JoinWit) (cells : Array CellNode) (cid : Nat) : Bool :=
  let n := m + 3
  let node := cells[cid]!
  let bounds := node.bounds
  bounds.length == n &&
  bounds.all (fun b => q3Nonneg (q3Sub b.2 b.1)) &&
  match node.kind with
  | .empty =>
    let S := targetSumQ3 K m
    q3Lt S (q3ListSum (bounds.map Prod.fst)) || q3Lt (q3ListSum (bounds.map Prod.snd)) S
  | .allPairs refs =>
    checkListZipLen (fun uv ref => checkPairRef m wits uv.1 uv.2 ref)
      (upperPairs (cellVertices K m bounds)) refs
  | .cone z zzRef zvRefs children =>
    z.length == n &&
    q3ListSum z == targetSumQ3 K m &&
    (List.zip bounds z).all (fun (b, zv) => q3Nonneg (q3Sub zv b.1) && q3Nonneg (q3Sub b.2 zv)) &&
    checkPairRef m wits z z zzRef &&
    checkListZipLen (fun vx ref => checkPairRef m wits z vx ref)
      (cellVertices K m bounds) zvRefs &&
    let facets := (List.range n).flatMap fun i =>
      let b := bounds[i]!
      if b.1 == b.2 then []
      else
        ([b.1, b.2].filter (fun t => t != z[i]!)).map fun t => bounds.set i (t, t)
    checkListZipLen (fun fb cref => checkChildRef m cells cid fb cref) facets children
  | .halve coord left right =>
    coord < n &&
    let b := bounds[coord]!
    let s1 := b.1.1 + b.2.1
    let s2 := b.1.2 + b.2.2
    b.1 != b.2 && s1 % 2 == 0 && s2 % 2 == 0 &&
    let mid : Q3Int := (s1 / 2, s2 / 2)
    checkChildRef m cells cid (bounds.set coord (b.1, mid)) left &&
    checkChildRef m cells cid (bounds.set coord (mid, b.2)) right

/-- Check a slice `[lo, hi)` of DAG cells for case `m`. -/
def checkCellsSlice (K m : Nat) (wits : Array JoinWit) (cells : Array CellNode) (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun d => checkCellNode K m wits cells (lo + d)

/-- Check all initial partition refs for case `m`. -/
def checkInitRefs (K m : Nat) (cells : Array CellNode) (initRefs : List ChildRef) : Bool :=
  let zero : Q3Int := (0, 0)
  let one : Q3Int := ((K : Int), 0)
  let cut : Q3Int := (0, ((K / 2 : Nat) : Int))
  let initBoxes := (List.range (m + 1)).map fun j =>
    List.replicate (m - j) (zero, cut) ++ List.replicate j (cut, one) ++ List.replicate 3 (zero, one)
  initBoxes.length == initRefs.length &&
  (List.zip initBoxes initRefs).all fun (ib, ref) =>
    ref.cid < cells.size && isPermList m ref.p1 && isPermList 3 ref.p2 &&
    applyGroupPerm m ref.p1 ref.p2 ib == cells[ref.cid]!.bounds

/-- Check all cells in a DAG and all initial partition refs for case `m`. -/
def checkAllCellsAndInit (K m : Nat) (wits : Array JoinWit) (cells : Array CellNode)
    (initRefs : List ChildRef) : Bool :=
  checkCellsSlice K m wits cells 0 cells.size && checkInitRefs K m cells initRefs

-- Kernel verification of all 916 Q(√3) witnesses (in fast slices) and all 399 DAG cells!
set_option maxRecDepth 20000 in
lemma witsM2_ok_0 : checkWitsSlice scaleM2 2 witsM2 0 120 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma witsM2_ok_1 : checkWitsSlice scaleM2 2 witsM2 120 232 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma cellsM2_ok : checkAllCellsAndInit scaleM2 2 witsM2 cellsM2 initRefsM2 = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma witsM3_ok_0 : checkWitsSlice scaleM3 3 witsM3 0 100 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma witsM3_ok_1 : checkWitsSlice scaleM3 3 witsM3 100 200 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma witsM3_ok_2 : checkWitsSlice scaleM3 3 witsM3 200 300 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma witsM3_ok_3 : checkWitsSlice scaleM3 3 witsM3 300 400 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma witsM3_ok_4 : checkWitsSlice scaleM3 3 witsM3 400 499 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma cellsM3_ok_0 : checkCellsSlice scaleM3 3 witsM3 cellsM3 0 60 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma cellsM3_ok_1 : checkCellsSlice scaleM3 3 witsM3 cellsM3 60 120 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma cellsM3_ok_2 : checkCellsSlice scaleM3 3 witsM3 cellsM3 120 180 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma cellsM3_ok_3 : checkCellsSlice scaleM3 3 witsM3 cellsM3 180 224 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma initM3_ok : checkInitRefs scaleM3 3 cellsM3 initRefsM3 = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma witsM4_ok_0 : checkWitsSlice scaleM4 4 witsM4 0 90 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma witsM4_ok_1 : checkWitsSlice scaleM4 4 witsM4 90 180 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma cellsM4_ok_0 : checkCellsSlice scaleM4 4 witsM4 cellsM4 0 40 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma cellsM4_ok_1 : checkCellsSlice scaleM4 4 witsM4 cellsM4 40 79 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma initM4_ok : checkInitRefs scaleM4 4 cellsM4 initRefsM4 = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma witsM5_ok_0 : checkWitsSlice scaleM5 5 witsM5 0 5 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma cellsM5_ok : checkAllCellsAndInit scaleM5 5 witsM5 cellsM5 initRefsM5 = true := by decide +kernel

/-- Continuum cone membership in $\mathcal{C}_m$: a cross demand `dCross` and internal demand
`dInt` lie in the nonnegative span of the allowed 4-clique profiles `profilesList m`. -/
def InConeM (m : Nat) (dCross : Fin (m + 3) → Fin (m + 3) → ℝ) (dInt : Fin m → ℝ) : Prop :=
  ∃ w : Fin (profilesList m).length → ℝ,
    (∀ k, 0 ≤ w k) ∧
    (∀ i j : Fin (m + 3), i.1 < j.1 →
      ∑ k : Fin (profilesList m).length, w k * (profPairMult (profilesList m)[k] i.1 j.1 : ℝ) = dCross i j) ∧
    (∀ i : Fin m,
      ∑ k : Fin (profilesList m).length, w k * (profPairMult (profilesList m)[k] i.1 i.1 : ℝ) = dInt i)

lemma InConeM.add {m : Nat} {c1 c2 : Fin (m + 3) → Fin (m + 3) → ℝ} {d1 d2 : Fin m → ℝ}
    (h1 : InConeM m c1 d1) (h2 : InConeM m c2 d2) :
    InConeM m (fun i j => c1 i j + c2 i j) (fun i => d1 i + d2 i) := by
  rcases h1 with ⟨w1, hw1, hc1, hd1⟩
  rcases h2 with ⟨w2, hw2, hc2, hd2⟩
  refine ⟨fun k => w1 k + w2 k, fun k => add_nonneg (hw1 k) (hw2 k), ?_, ?_⟩
  · intro i j hij
    simp_rw [add_mul, Finset.sum_add_distrib, hc1 i j hij, hc2 i j hij]
  · intro i
    simp_rw [add_mul, Finset.sum_add_distrib, hd1 i, hd2 i]

lemma InConeM.smul {m : Nat} {c : Fin (m + 3) → Fin (m + 3) → ℝ} {d : Fin m → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (h : InConeM m c d) :
    InConeM m (fun i j => t * c i j) (fun i => t * d i) := by
  rcases h with ⟨w, hw, hc, hd⟩
  refine ⟨fun k => t * w k, fun k => mul_nonneg ht (hw k), ?_, ?_⟩
  · intro i j hij
    simp_rw [mul_assoc, ← Finset.mul_sum, hc i j hij]
  · intro i
    simp_rw [mul_assoc, ← Finset.mul_sum, hd i]

lemma InConeM.zero {m : Nat} : InConeM m (fun _ _ => 0) (fun _ => 0) :=
  ⟨fun _ => 0, fun _ => le_refl 0, fun _ _ _ => by simp, fun _ => by simp⟩

lemma InConeM.sum {m : Nat} {ι : Type*} (s : Finset ι)
    (c : ι → Fin (m + 3) → Fin (m + 3) → ℝ) (d : ι → Fin m → ℝ)
    (h : ∀ a ∈ s, InConeM m (c a) (d a)) :
    InConeM m (fun i j => ∑ a ∈ s, c a i j) (fun i => ∑ a ∈ s, d a i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using InConeM.zero
  | @insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    have hadd := InConeM.add h1 h2
    convert hadd using 1 <;> ext <;> simp [Finset.sum_insert ha]

/-- Part size `x_i(y) = y_i + 1_{i < m}`. -/
def xOfY (m : Nat) (y : Fin (m + 3) → ℝ) (i : Fin (m + 3)) : ℝ :=
  y i + if i.1 < m then 1 else 0

/-- Polarized bi-affine cross demand `4 * B_cross(u, v) = 2 * (x_i(u) x_j(v) + x_j(u) x_i(v))`. -/
def polCross (m : Nat) (u v : Fin (m + 3) → ℝ) (i j : Fin (m + 3)) : ℝ :=
  2 * (xOfY m u i * xOfY m v j + xOfY m u j * xOfY m v i)

/-- Polarized bi-affine internal demand `4 * B_int(u, v) = x_i(u) v_i + x_i(v) u_i`. -/
def polInt (m : Nat) (u v : Fin (m + 3) → ℝ) (i : Fin m) : ℝ :=
  xOfY m u ⟨i.1, by omega⟩ * v ⟨i.1, by omega⟩ + xOfY m v ⟨i.1, by omega⟩ * u ⟨i.1, by omega⟩

lemma polCross_symm (m : Nat) (u v : Fin (m + 3) → ℝ) (i j : Fin (m + 3)) :
    polCross m u v i j = polCross m v u i j := by dsimp only [polCross]; ring

lemma polInt_symm (m : Nat) (u v : Fin (m + 3) → ℝ) (i : Fin m) :
    polInt m u v i = polInt m v u i := by dsimp only [polInt]; ring

/-- Diagonal evaluation `polCross m u u = 4 * x_i(u) x_j(u)` and `polInt m u u = 4 * (x_i(u) u_i / 2)`. -/
lemma pol_diag (m : Nat) (u : Fin (m + 3) → ℝ) :
    (∀ i j, polCross m u u i j = 4 * (xOfY m u i * xOfY m u j)) ∧
    (∀ i : Fin m, polInt m u u i = 4 * (xOfY m u ⟨i.1, by omega⟩ * u ⟨i.1, by omega⟩ / 2)) :=
  ⟨fun _ _ => by dsimp only [polCross]; ring, fun _ => by dsimp only [polInt]; ring⟩

/-- Affine expansion of `polCross` and `polInt` in the second argument for convex combinations. -/
lemma pol_convex_right {m : Nat} {ι : Type*} (s : Finset ι) (u : Fin (m + 3) → ℝ)
    (lam : ι → ℝ) (hsum : ∑ t ∈ s, lam t = 1) (vs : ι → Fin (m + 3) → ℝ) :
    (∀ i j, polCross m u (fun k => ∑ t ∈ s, lam t * vs t k) i j =
      ∑ t ∈ s, lam t * polCross m u (vs t) i j) ∧
    (∀ i : Fin m, polInt m u (fun k => ∑ t ∈ s, lam t * vs t k) i =
      ∑ t ∈ s, lam t * polInt m u (vs t) i) := by
  have hx : ∀ k : Fin (m + 3), xOfY m (fun l => ∑ t ∈ s, lam t * vs t l) k =
      ∑ t ∈ s, lam t * xOfY m (vs t) k := fun k => by
    dsimp only [xOfY]
    split_ifs
    · calc (∑ t ∈ s, lam t * vs t k) + 1 = (∑ t ∈ s, lam t * vs t k) + (∑ t ∈ s, lam t) := by rw [hsum]
        _ = ∑ t ∈ s, lam t * (vs t k + 1) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ => by ring
    · simp only [add_zero]
  constructor
  · intro i j; dsimp only [polCross]
    rw [hx i, hx j, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  · intro i; dsimp only [polInt]
    rw [hx ⟨i.1, by omega⟩, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring

/-- Quadratic polarization identity on convex combinations:
`B(∑ λ_a v_a, ∑ λ_b v_b) = ∑_a ∑_b λ_a λ_b B(v_a, v_b)`. -/
lemma pol_convex_both {m : Nat} {ι : Type*} (s : Finset ι)
    (lam : ι → ℝ) (hsum : ∑ t ∈ s, lam t = 1) (vs : ι → Fin (m + 3) → ℝ) :
    (∀ i j, polCross m (fun k => ∑ t ∈ s, lam t * vs t k) (fun k => ∑ t ∈ s, lam t * vs t k) i j =
      ∑ a ∈ s, ∑ b ∈ s, (lam a * lam b) * polCross m (vs a) (vs b) i j) ∧
    (∀ i : Fin m, polInt m (fun k => ∑ t ∈ s, lam t * vs t k) (fun k => ∑ t ∈ s, lam t * vs t k) i =
      ∑ a ∈ s, ∑ b ∈ s, (lam a * lam b) * polInt m (vs a) (vs b) i) := by
  let v := fun k => ∑ t ∈ s, lam t * vs t k
  have hr := pol_convex_right s v lam hsum vs
  constructor
  · intro i j
    rw [hr.1 i j]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [polCross_symm, (pol_convex_right s (vs b) lam hsum vs).1 i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by rw [polCross_symm]; ring
  · intro i
    rw [hr.2 i]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [polInt_symm, (pol_convex_right s (vs b) lam hsum vs).2 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by rw [polInt_symm]; ring

/-- Segment polarization identity: for `u = (1 - t) • z + t • y`,
`B(u, u) = (1 - t)^2 B(z, z) + 2 t (1 - t) B(z, y) + t^2 B(y, y)`. -/
lemma inConeM_of_segment {m : Nat} {z y : Fin (m + 3) → ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hzz : InConeM m (polCross m z z) (polInt m z z))
    (hzy : InConeM m (polCross m z y) (polInt m z y))
    (hyy : InConeM m (polCross m y y) (polInt m y y)) :
    let u := fun k => (1 - t) * z k + t * y k
    InConeM m (polCross m u u) (polInt m u u) := by
  have hcomb := InConeM.add (InConeM.add
    (InConeM.smul (sq_nonneg (1 - t)) hzz)
    (InConeM.smul (by nlinarith : 0 ≤ 2 * t * (1 - t)) hzy))
    (InConeM.smul (sq_nonneg t) hyy)
  have h1 : ∀ i j, ((1 - t) ^ 2 * polCross m z z i j + 2 * t * (1 - t) * polCross m z y i j) +
      t ^ 2 * polCross m y y i j =
      polCross m (fun k => (1 - t) * z k + t * y k) (fun k => (1 - t) * z k + t * y k) i j := fun i j => by
    dsimp only [polCross, xOfY]; split_ifs <;> ring
  have h2 : ∀ i : Fin m, ((1 - t) ^ 2 * polInt m z z i + 2 * t * (1 - t) * polInt m z y i) +
      t ^ 2 * polInt m y y i =
      polInt m (fun k => (1 - t) * z k + t * y k) (fun k => (1 - t) * z k + t * y k) i := fun i => by
    dsimp only [polInt, xOfY]; split_ifs <;> ring
  convert hcomb using 1
  · ext i j; exact (h1 i j).symm
  · ext i; exact (h2 i).symm

/-- Any valid group permutation `(p1, p2)` yields an `Equiv.Perm (Fin (m + 3))` preserving
`{0..m-1}` and `{m..m+2}`. -/
private lemma exists_perm_of_isPermList {len : Nat} {p : List Nat} (hp : isPermList len p = true) :
    ∃ σ : Equiv.Perm (Fin len), ∀ i : Fin len, (σ i).1 = p[i.1]! := by
  dsimp only [isPermList] at hp
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hp
  rcases hp with ⟨hlen, hsurj⟩
  have hlt : ∀ i : Fin len, p[i.1]! < len := by
    -- Wait: p has length len and contains every j < len, so by pigeonhole p is a bijection Fin len → Fin len!
    have hsub : (List.range len).toFinset ⊆ p.toFinset := by
      intro x hx; rw [List.mem_toFinset] at hx ⊢
      exact hsurj x hx
    have hcard : p.toFinset.card ≤ len := by
      calc p.toFinset.card ≤ p.length := List.toFinset_card_le p
        _ = len := hlen
    have heq : p.toFinset = (List.range len).toFinset := by
      symm; refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]; exact hcard
    intro i
    have hmem : p[i.1]'(by omega) ∈ p.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
    rw [heq, List.mem_toFinset, List.mem_range] at hmem
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.1 < p.length)] using hmem
  let f : Fin len → Fin len := fun i => ⟨p[i.1]!, hlt i⟩
  have hf_surj : Function.Surjective f := by
    intro y
    have hmem : y.1 ∈ p := hsurj y.1 (List.mem_range.mpr y.2)
    rcases List.getElem_of_mem hmem with ⟨k, hk, hpk⟩
    refine ⟨⟨k, by omega⟩, Fin.ext ?_⟩
    dsimp only [f]
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk] using hpk
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, rfl⟩),
    fun i => rfl⟩

/-- `InConeM m` is invariant under `S_m × S_3` coordinate permutations! -/
lemma inConeM_perm {m : Nat} (σ : Equiv.Perm (Fin (m + 3)))
    (hpres : ∀ i : Fin (m + 3), (σ i).1 < m ↔ i.1 < m)
    {dCross : Fin (m + 3) → Fin (m + 3) → ℝ} (hCross_symm : ∀ i j, dCross i j = dCross j i)
    {dInt : Fin m → ℝ}
    (h : InConeM m
      (fun i j => dCross (σ i) (σ j))
      (fun i => dInt ⟨(σ ⟨i.1, by omega⟩).1, (hpres ⟨i.1, by omega⟩).mpr i.2⟩)) :
    InConeM m dCross dInt := by
  classical
  -- Map each profile `q = (a, b, c, d)` by applying `σ` and sorting back into `profilesList m`!
  rcases h with ⟨w, hw0, hwc, hwd⟩
  let profs := profilesList m
  -- Build the profile permutation `π : Fin profs.length → Fin profs.length` sending profile `q`
  -- to the sorted 4-tuple of `σ(q)` (which has the exact same multiplicities in `{0..m-1}` and `{m..m+2}`)!
  have hmem_sort : ∀ (a b c d : Fin (m + 3)),
      (∀ i : Fin (m + 3),
        (if a = i then 1 else 0) + (if b = i then 1 else 0) +
        (if c = i then 1 else 0) + (if d = i then 1 else 0) ≤ if i.1 < m then 2 else 1) →
      ∃ idx : Fin profs.length,
        (∀ i j : Fin (m + 3), i.1 < j.1 →
          profPairMult profs[idx] i.1 j.1 =
            (if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then 1 else 0) +
            (if (a = i ∧ c = j) ∨ (a = j ∧ c = i) then 1 else 0) +
            (if (a = i ∧ d = j) ∨ (a = j ∧ d = i) then 1 else 0) +
            (if (b = i ∧ c = j) ∨ (b = j ∧ c = i) then 1 else 0) +
            (if (b = i ∧ d = j) ∨ (b = j ∧ d = i) then 1 else 0) +
            (if (c = i ∧ d = j) ∨ (c = j ∧ d = i) then 1 else 0)) ∧
        (∀ i : Fin m,
          profPairMult profs[idx] i.1 i.1 =
            (if a.1 = i.1 ∧ b.1 = i.1 then 1 else 0) +
            (if a.1 = i.1 ∧ c.1 = i.1 then 1 else 0) +
            (if a.1 = i.1 ∧ d.1 = i.1 then 1 else 0) +
            (if b.1 = i.1 ∧ c.1 = i.1 then 1 else 0) +
            (if b.1 = i.1 ∧ d.1 = i.1 then 1 else 0) +
            (if c.1 = i.1 ∧ d.1 = i.1 then 1 else 0)) := by
    intro a b c d hcnt
    -- Sort the 4-element list `[a.1, b.1, c.1, d.1]`
    let L := ([a.1, b.1, c.1, d.1] : List Nat).mergeSort (· ≤ ·)
    have hpermL : L.Perm [a.1, b.1, c.1, d.1] := List.mergeSort_perm _ _
    have hlenL : L.length = 4 := by rw [hpermL.length_eq]; rfl
    have hsorted : L.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) _
    rcases List.length_eq_four.mp hlenL with ⟨x0, x1, x2, x3, hLeq⟩
    rw [hLeq] at hpermL hsorted
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hsorted
    have hlt4 : x0 < m + 3 ∧ x1 < m + 3 ∧ x2 < m + 3 ∧ x3 < m + 3 := by
      have hm : ∀ x ∈ ([x0, x1, x2, x3] : List Nat), x < m + 3 := fun x hx => by
        have hx' := hpermL.subset hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
        rcases hx' with rfl | rfl | rfl | rfl <;> exact Fin.isLt _
      exact ⟨hm x0 (by simp), hm x1 (by simp), hm x2 (by simp), hm x3 (by simp)⟩
    have hcnt_eq : ∀ i : Nat,
        (if x0 == i then 1 else 0) + (if x1 == i then 1 else 0) +
        (if x2 == i then 1 else 0) + (if x3 == i then 1 else 0) =
        (if a.1 == i then 1 else 0) + (if b.1 == i then 1 else 0) +
        (if c.1 == i then 1 else 0) + (if d.1 == i then 1 else 0) := fun i => by
      have hc := hpermL.count_eq i
      simp only [List.count_cons, List.count_nil, beq_iff_eq] at hc ⊢
      omega
    have hin : (x0, x1, x2, x3) ∈ profs := by
      dsimp only [profs, profilesList]
      simp only [List.mem_flatMap, List.mem_range]
      refine ⟨x0, hlt4.1, x1, hlt4.2.1, ?_⟩
      simp only [hsorted.1.1, ↓reduceIte, List.mem_flatMap, List.mem_range]
      refine ⟨x2, hlt4.2.2.1, ?_⟩
      simp only [hsorted.2.1.1, ↓reduceIte, List.mem_flatMap, List.mem_range]
      refine ⟨x3, hlt4.2.2.2, ?_⟩
      simp only [hsorted.2.2.1, ↓reduceIte]
      have hok : ((List.range (m + 3)).all fun i =>
          decide ((if x0 == i then 1 else 0) + (if x1 == i then 1 else 0) +
                  (if x2 == i then 1 else 0) + (if x3 == i then 1 else 0) ≤ if i < m then 2 else 1)) = true := by
        rw [List.all_eq_true]; intro i hi
        rw [List.mem_range] at hi
        rw [decide_eq_true_eq, hcnt_eq i]
        have := hcnt ⟨i, hi⟩
        simpa [Fin.ext_iff] using this
      simp only [hok, ↓reduceIte, List.mem_singleton]
    rcases List.getElem_of_mem hin with ⟨k, hk, hget⟩
    refine ⟨⟨k, hk⟩, ?_, ?_⟩
    · intro i j hij
      change profPairMult profs[k] i.1 j.1 = _
      rw [hget]; dsimp only [profPairMult]
      have hci := hcnt_eq i.1
      have hcj := hcnt_eq j.1
      have hne : i.1 ≠ j.1 := Nat.ne_of_lt hij
      have hL : ((if x0 == i.1 && x1 == j.1 then 1 else 0) +
          (if x0 == i.1 && x2 == j.1 then 1 else 0) +
          (if x0 == i.1 && x3 == j.1 then 1 else 0) +
          (if x1 == i.1 && x2 == j.1 then 1 else 0) +
          (if x1 == i.1 && x3 == j.1 then 1 else 0) +
          (if x2 == i.1 && x3 == j.1 then 1 else 0)) =
          ((if x0 == i.1 then 1 else 0) + (if x1 == i.1 then 1 else 0) +
           (if x2 == i.1 then 1 else 0) + (if x3 == i.1 then 1 else 0)) *
          ((if x0 == j.1 then 1 else 0) + (if x1 == j.1 then 1 else 0) +
           (if x2 == j.1 then 1 else 0) + (if x3 == j.1 then 1 else 0)) := by
        have hp : ∀ u v : Nat, u ≤ v →
            (if u == i.1 && v == j.1 then 1 else 0) =
              (if u == i.1 then 1 else 0) * (if v == j.1 then 1 else 0) +
              (if u == j.1 then 1 else 0) * (if v == i.1 then 1 else 0) := fun u v huv => by
          by_cases h1 : u = i.1 <;> by_cases h2 : v = j.1 <;>
          by_cases h3 : u = j.1 <;> by_cases h4 : v = i.1 <;>
          simp [h1, h2, h3, h4] <;> omega
        have h0 : ∀ u : Nat, (if u == i.1 then 1 else 0) * (if u == j.1 then 1 else 0) = 0 := fun u => by
          by_cases h1 : u = i.1 <;> by_cases h2 : u = j.1 <;> simp [h1, h2] <;> omega
        rw [hp x0 x1 hsorted.1.1, hp x0 x2 hsorted.1.2.1, hp x0 x3 hsorted.1.2.2,
            hp x1 x2 hsorted.2.1.1, hp x1 x3 hsorted.2.1.2, hp x2 x3 hsorted.2.2.1]
        have := h0 x0; have := h0 x1; have := h0 x2; have := h0 x3
        linarith
      have hR : ((if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then 1 else 0) +
          (if (a = i ∧ c = j) ∨ (a = j ∧ c = i) then 1 else 0) +
          (if (a = i ∧ d = j) ∨ (a = j ∧ d = i) then 1 else 0) +
          (if (b = i ∧ c = j) ∨ (b = j ∧ c = i) then 1 else 0) +
          (if (b = i ∧ d = j) ∨ (b = j ∧ d = i) then 1 else 0) +
          (if (c = i ∧ d = j) ∨ (c = j ∧ d = i) then 1 else 0)) =
          ((if a.1 == i.1 then 1 else 0) + (if b.1 == i.1 then 1 else 0) +
           (if c.1 == i.1 then 1 else 0) + (if d.1 == i.1 then 1 else 0)) *
          ((if a.1 == j.1 then 1 else 0) + (if b.1 == j.1 then 1 else 0) +
           (if c.1 == j.1 then 1 else 0) + (if d.1 == j.1 then 1 else 0)) := by
        simp only [Fin.ext_iff, beq_iff_eq]
        have hp : ∀ u v : Nat,
            (if (u = i.1 ∧ v = j.1) ∨ (u = j.1 ∧ v = i.1) then 1 else 0) =
              (if u = i.1 then 1 else 0) * (if v = j.1 then 1 else 0) +
              (if u = j.1 then 1 else 0) * (if v = i.1 then 1 else 0) := fun u v => by
          by_cases h1 : u = i.1 <;> by_cases h2 : v = j.1 <;>
          by_cases h3 : u = j.1 <;> by_cases h4 : v = i.1 <;>
          simp [h1, h2, h3, h4] <;> omega
        have h0 : ∀ u : Nat, (if u = i.1 then 1 else 0) * (if u = j.1 then 1 else 0) = 0 := fun u => by
          by_cases h1 : u = i.1 <;> by_cases h2 : u = j.1 <;> simp [h1, h2] <;> omega
        rw [hp a.1 b.1, hp a.1 c.1, hp a.1 d.1, hp b.1 c.1, hp b.1 d.1, hp c.1 d.1]
        have := h0 a.1; have := h0 b.1; have := h0 c.1; have := h0 d.1
        linarith
      rw [hL, hR, hci, hcj]
    · intro i
      change profPairMult profs[k] i.1 i.1 = _
      rw [hget]; dsimp only [profPairMult]
      have hci := hcnt_eq i.1
      -- Number of pairs (p < q) both equal to i is `count(i) * (count(i) - 1) / 2`!
      have hL : 2 * ((if x0 == i.1 && x1 == i.1 then 1 else 0) +
          (if x0 == i.1 && x2 == i.1 then 1 else 0) +
          (if x0 == i.1 && x3 == i.1 then 1 else 0) +
          (if x1 == i.1 && x2 == i.1 then 1 else 0) +
          (if x1 == i.1 && x3 == i.1 then 1 else 0) +
          (if x2 == i.1 && x3 == i.1 then 1 else 0)) =
          let s := (if x0 == i.1 then 1 else 0) + (if x1 == i.1 then 1 else 0) +
                   (if x2 == i.1 then 1 else 0) + (if x3 == i.1 then 1 else 0)
          s * (s - 1) := by
        by_cases h0 : x0 = i.1 <;> by_cases h1 : x1 = i.1 <;> by_cases h2 : x2 = i.1 <;> by_cases h3 : x3 = i.1 <;>
        simp [h0, h1, h2, h3]
      have hR : 2 * ((if a.1 = i.1 ∧ b.1 = i.1 then 1 else 0) +
          (if a.1 = i.1 ∧ c.1 = i.1 then 1 else 0) +
          (if a.1 = i.1 ∧ d.1 = i.1 then 1 else 0) +
          (if b.1 = i.1 ∧ c.1 = i.1 then 1 else 0) +
          (if b.1 = i.1 ∧ d.1 = i.1 then 1 else 0) +
          (if c.1 = i.1 ∧ d.1 = i.1 then 1 else 0)) =
          let s := (if a.1 == i.1 then 1 else 0) + (if b.1 == i.1 then 1 else 0) +
                   (if c.1 == i.1 then 1 else 0) + (if d.1 == i.1 then 1 else 0)
          s * (s - 1) := by
        by_cases h0 : a.1 = i.1 <;> by_cases h1 : b.1 = i.1 <;> by_cases h2 : c.1 = i.1 <;> by_cases h3 : d.1 = i.1 <;>
        simp [h0, h1, h2, h3]
      dsimp only at hL hR
      rw [hci] at hL
      omega
  -- Extract valid bounds & counts for every profile in `profs`
  have hprof_valid : ∀ k : Fin profs.length,
      let q := profs[k]
      q.1 < m + 3 ∧ q.2.1 < m + 3 ∧ q.2.2.1 < m + 3 ∧ q.2.2.2 < m + 3 ∧
      q.1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2.1 ∧ q.2.2.1 ≤ q.2.2.2 ∧
      ∀ i : Fin (m + 3),
        (if q.1 = i.1 then 1 else 0) + (if q.2.1 = i.1 then 1 else 0) +
        (if q.2.2.1 = i.1 then 1 else 0) + (if q.2.2.2 = i.1 then 1 else 0) ≤ if i.1 < m then 2 else 1 := by
    intro k
    have hmem : profs[k] ∈ profs := List.getElem_mem k.2
    dsimp only [profs, profilesList] at hmem
    simp only [List.mem_flatMap, List.mem_range] at hmem
    rcases hmem with ⟨a, ha, b, hb, hab_mem⟩
    split_ifs at hab_mem with hab
    · simp only [List.mem_flatMap, List.mem_range] at hab_mem
      rcases hab_mem with ⟨c, hc, hbc_mem⟩
      split_ifs at hbc_mem with hbc
      · simp only [List.mem_flatMap, List.mem_range] at hbc_mem
        rcases hbc_mem with ⟨d, hd, hcd_mem⟩
        split_ifs at hcd_mem with hcd hok
        · simp only [List.mem_singleton] at hcd_mem
          have hq_eq : profs[k] = (a, b, c, d) := hcd_mem
          rw [hq_eq]
          refine ⟨ha, hb, hc, hd, hab, hbc, hcd, fun i => ?_⟩
          rw [List.all_eq_true] at hok
          have hi := hok i.1 (List.mem_range.mpr i.2)
          simpa only [decide_eq_true_eq, beq_iff_eq] using hi
        · simp at hcd_mem
        · simp at hcd_mem
      · simp at hbc_mem
    · simp at hab_mem
  -- Push each profile `k` forward by `σ` via `Classical.choose (hmem_sort ...)`!
  have hpush : ∀ k : Fin profs.length,
      ∃ dst : Fin profs.length,
        (∀ i j : Fin (m + 3), i.1 < j.1 →
          profPairMult profs[dst] i.1 j.1 =
            if (σ.symm i).1 < (σ.symm j).1 then profPairMult profs[k] (σ.symm i).1 (σ.symm j).1
            else profPairMult profs[k] (σ.symm j).1 (σ.symm i).1) ∧
        (∀ i : Fin m,
          profPairMult profs[dst] i.1 i.1 =
            profPairMult profs[k] (σ.symm ⟨i.1, by omega⟩).1 (σ.symm ⟨i.1, by omega⟩).1) := by
    intro k
    have hv := hprof_valid k
    set q := profs[k] with hq_def
    let a : Fin (m + 3) := σ ⟨q.1, hv.1⟩
    let b : Fin (m + 3) := σ ⟨q.2.1, hv.2.1⟩
    let c : Fin (m + 3) := σ ⟨q.2.2.1, hv.2.2.1⟩
    let d : Fin (m + 3) := σ ⟨q.2.2.2, hv.2.2.2.1⟩
    have hcnt : ∀ i : Fin (m + 3),
        (if a = i then 1 else 0) + (if b = i then 1 else 0) +
        (if c = i then 1 else 0) + (if d = i then 1 else 0) ≤ if i.1 < m then 2 else 1 := fun i => by
      have h1 := hv.2.2.2.2.2.2.2 (σ.symm i)
      have hpr : (σ.symm i).1 < m ↔ i.1 < m := by
        have := hpres (σ.symm i); rw [σ.apply_symm_apply] at this; exact this.symm
      have heq : ∀ x : Fin (m + 3), (σ x = i ↔ x.1 = (σ.symm i).1) := fun x => by
        rw [← Fin.ext_iff]; exact (Equiv.eq_symm_apply σ).symm
      simp only [a, b, c, d, heq]
      by_cases hm : i.1 < m
      · have hm' : (σ.symm i).1 < m := hpr.mpr hm
        simp only [hm, hm', ↓reduceIte] at h1 ⊢; exact h1
      · have hm' : ¬ ((σ.symm i).1 < m) := fun h => hm (hpr.mp h)
        simp only [hm, hm', ↓reduceIte] at h1 ⊢; exact h1
    rcases hmem_sort a b c d hcnt with ⟨dst, hdst_c, hdst_i⟩
    refine ⟨dst, ?_, ?_⟩
    · intro i j hij
      rw [hdst_c i j hij]
      have hord := hv.2.2.2.2
      have heq_i : ∀ x : Fin (m + 3), (σ x = i ↔ x.1 = (σ.symm i).1) := fun x => by
        rw [← Fin.ext_iff]; exact (Equiv.eq_symm_apply σ).symm
      have heq_j : ∀ x : Fin (m + 3), (σ x = j ↔ x.1 = (σ.symm j).1) := fun x => by
        rw [← Fin.ext_iff]; exact (Equiv.eq_symm_apply σ).symm
      simp only [a, b, c, d, heq_i, heq_j]
      dsimp only [profPairMult]
      have hne_sym : (σ.symm i).1 ≠ (σ.symm j).1 := fun h =>
        Nat.ne_of_lt hij (congr_arg Fin.val (σ.symm.injective (Fin.ext h)))
      have hpair_sym : ∀ (x y u v : Nat), x ≤ y → u < v →
          (if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then (1 : Nat) else 0) =
          (if x == u && y == v then 1 else 0) := fun x y u v hxy huv => by
        by_cases h1 : x = u <;> by_cases h2 : y = v <;> simp [h1, h2] <;> omega
      have hpair_sym' : ∀ (x y u v : Nat), x ≤ y → v < u →
          (if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then (1 : Nat) else 0) =
          (if x == v && y == u then 1 else 0) := fun x y u v hxy hvu => by
        by_cases h1 : x = v <;> by_cases h2 : y = u <;> simp [h1, h2] <;> omega
      have h12 : q.1 ≤ q.2.1 := hord.1
      have h23 : q.2.1 ≤ q.2.2.1 := hord.2.1
      have h34 : q.2.2.1 ≤ q.2.2.2 := hord.2.2.1
      by_cases hlt : (σ.symm i).1 < (σ.symm j).1
      · simp only [hlt, ↓reduceIte]
        rw [hpair_sym _ _ _ _ h12 hlt, hpair_sym _ _ _ _ (le_trans h12 h23) hlt,
            hpair_sym _ _ _ _ (le_trans (le_trans h12 h23) h34) hlt,
            hpair_sym _ _ _ _ h23 hlt, hpair_sym _ _ _ _ (le_trans h23 h34) hlt,
            hpair_sym _ _ _ _ h34 hlt]
      · simp only [hlt, ↓reduceIte]
        have hgt : (σ.symm j).1 < (σ.symm i).1 := by omega
        rw [hpair_sym' _ _ _ _ h12 hgt, hpair_sym' _ _ _ _ (le_trans h12 h23) hgt,
            hpair_sym' _ _ _ _ (le_trans (le_trans h12 h23) h34) hgt,
            hpair_sym' _ _ _ _ h23 hgt, hpair_sym' _ _ _ _ (le_trans h23 h34) hgt,
            hpair_sym' _ _ _ _ h34 hgt]
    · intro i
      rw [hdst_i i]
      have heq_i : ∀ x : Fin (m + 3), ((σ x).1 = i.1 ↔ x.1 = (σ.symm ⟨i.1, by omega⟩).1) := fun x => by
        rw [← Fin.ext_iff (a := σ x) (b := ⟨i.1, by omega⟩), ← Equiv.eq_symm_apply σ, Fin.ext_iff]
      simp only [a, b, c, d, heq_i, profPairMult, beq_iff_eq, Bool.and_eq_true]
  let dstOf (k : Fin profs.length) : Fin profs.length := (hpush k).choose
  let w' : Fin profs.length → ℝ := fun q =>
    ∑ k ∈ Finset.univ.filter (fun k => dstOf k = q), w k
  refine ⟨w', fun q => Finset.sum_nonneg fun k _ => hw0 k, ?_, ?_⟩
  · intro i j hij
    have hpush_sum : ∑ q : Fin profs.length, w' q * (profPairMult profs[q] i.1 j.1 : ℝ) =
        ∑ k : Fin profs.length, w k * (profPairMult profs[dstOf k] i.1 j.1 : ℝ) := by
      dsimp only [w']
      simp_rw [Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (dstOf k)]
      · simp
      · intro q _ hq; simp [Ne.symm hq]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpush_sum]
    have hrew : ∀ k, (profPairMult profs[dstOf k] i.1 j.1 : ℝ) =
        if (σ.symm i).1 < (σ.symm j).1 then (profPairMult profs[k] (σ.symm i).1 (σ.symm j).1 : ℝ)
        else (profPairMult profs[k] (σ.symm j).1 (σ.symm i).1 : ℝ) := fun k => by
      rw [(hpush k).choose_spec.1 i j hij]; split_ifs <;> rfl
    simp_rw [hrew]
    by_cases hlt : (σ.symm i).1 < (σ.symm j).1
    · simp only [hlt, ↓reduceIte]
      have h1 := hwc (σ.symm i) (σ.symm j) hlt
      simpa only [σ.apply_symm_apply] using h1
    · have hgt : (σ.symm j).1 < (σ.symm i).1 := by
        have hne : (σ.symm i).1 ≠ (σ.symm j).1 := fun h =>
          Nat.ne_of_lt hij (congr_arg Fin.val (σ.symm.injective (Fin.ext h)))
        omega
      simp only [hlt, ↓reduceIte]
      have h1 := hwc (σ.symm j) (σ.symm i) hgt
      simp only [σ.apply_symm_apply] at h1
      rw [hCross_symm j i] at h1
      exact h1
  · intro i
    have hpush_sum : ∑ q : Fin profs.length, w' q * (profPairMult profs[q] i.1 i.1 : ℝ) =
        ∑ k : Fin profs.length, w k * (profPairMult profs[dstOf k] i.1 i.1 : ℝ) := by
      dsimp only [w']
      simp_rw [Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (dstOf k)]
      · simp
      · intro q _ hq; simp [Ne.symm hq]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpush_sum]
    have hrew : ∀ k, (profPairMult profs[dstOf k] i.1 i.1 : ℝ) =
        (profPairMult profs[k] (σ.symm ⟨i.1, by omega⟩).1 (σ.symm ⟨i.1, by omega⟩).1 : ℝ) := fun k => by
      rw [(hpush k).choose_spec.2 i]
    simp_rw [hrew]
    have hlt_m : (σ.symm ⟨i.1, by omega⟩).1 < m := by
      have := hpres (σ.symm ⟨i.1, by omega⟩); rw [σ.apply_symm_apply] at this; exact this.mp i.2
    have h1 := hwd ⟨(σ.symm ⟨i.1, by omega⟩).1, hlt_m⟩
    have hfin : (⟨(σ ⟨(σ.symm ⟨i.1, by omega⟩).1, by omega⟩).1,
        (hpres ⟨(σ.symm ⟨i.1, by omega⟩).1, by omega⟩).mpr hlt_m⟩ : Fin m) = i := by
      apply Fin.ext
      change (σ ⟨(σ.symm ⟨i.1, by omega⟩).1, by omega⟩).1 = i.1
      have h2 : (⟨(σ.symm ⟨i.1, by omega⟩).1, by omega⟩ : Fin (m + 3)) = σ.symm ⟨i.1, by omega⟩ := rfl
      rw [h2, σ.apply_symm_apply]
    dsimp only at h1
    rwa [hfin] at h1

set_option maxHeartbeats 400000 in
/-- Soundness of `checkSingleWit`: if `checkSingleWit K m profs edges w = true`, then
`4 * B_m(u, v) ∈ C_m` where `u = q3Real K w.xv` and `v = q3Real K w.yv`! -/
lemma inConeM_of_checkSingleWit {K m : Nat} (hK : 0 < K) {w : JoinWit}
    (hw : checkSingleWit K m (profilesList m).toArray (edgesList m) w = true) :
    InConeM m
      (polCross m (fun i => q3Real K w.xv[i.1]!) (fun i => q3Real K w.yv[i.1]!))
      (polInt m (fun i => q3Real K w.xv[i.1]!) (fun i => q3Real K w.yv[i.1]!)) := by
  classical
  dsimp only [checkSingleWit] at hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hw
  rcases hw with ⟨⟨⟨⟨_, _⟩, hden⟩, hent_ok⟩, hedges_ok⟩
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hdenR : (0 : ℝ) < (w.den : ℝ) := Nat.cast_pos.mpr hden
  -- Define profile weights `wt k = (∑_{(col, c) ∈ w.entries, col = k} q3Val c) / w.den ≥ 0`!
  let wt : Fin (profilesList m).length → ℝ := fun k =>
    (w.entries.foldl (fun (acc : ℝ) e => if e.1 = k.1 then acc + q3Val e.2 else acc) 0) / (w.den : ℝ)
  have hwt_nn : ∀ k, 0 ≤ wt k := fun k => by
    dsimp only [wt]
    refine div_nonneg ?_ (le_of_lt hdenR)
    have : ∀ (L : List (Nat × Q3Int)) (z : ℝ), 0 ≤ z → (∀ e ∈ L, q3Nonneg e.2 = true) →
        0 ≤ L.foldl (fun (acc : ℝ) e => if e.1 = k.1 then acc + q3Val e.2 else acc) z := by
      intro L; induction L with
      | nil => intro z hz _; exact hz
      | cons e tl ih =>
        intro z hz hL
        simp only [List.foldl_cons]
        apply ih
        · split_ifs
          · exact add_nonneg hz (q3Val_nonneg_of_bool (hL e List.mem_cons_self))
          · exact hz
        · intro x hx; exact hL x (List.mem_cons_of_mem _ hx)
    exact this w.entries 0 (le_refl 0) (fun e he => (hent_ok e he).2)
  -- Helper: real value of `lhs` equals `(K : ℝ)^2 * (w.den : ℝ) * ∑ k, wt k * profPairMult profs[k] i j`!
  have hlhs_eq : ∀ (i j : Nat),
      q3Val (w.entries.foldl (fun (acc : Q3Int) e =>
        let mult := profPairMult (profilesList m).toArray[e.1]! i j
        if mult = 0 then acc else q3Add acc (q3Scale ((mult : Int) * ((K : Int) * (K : Int))) e.2)) (0, 0)) =
      (K : ℝ) ^ 2 * (w.den : ℝ) *
        ∑ k : Fin (profilesList m).length, wt k * (profPairMult (profilesList m)[k] i j : ℝ) := by
    intro i j
    have hfold_val : ∀ (L : List (Nat × Q3Int)) (z : Q3Int),
        (∀ e ∈ L, e.1 < (profilesList m).length) →
        q3Val (L.foldl (fun (acc : Q3Int) e =>
          let mult := profPairMult (profilesList m).toArray[e.1]! i j
          if mult = 0 then acc else q3Add acc (q3Scale ((mult : Int) * ((K : Int) * (K : Int))) e.2)) z) =
        q3Val z + (K : ℝ) ^ 2 *
          (L.map fun e => q3Val e.2 * (profPairMult (profilesList m).toArray[e.1]! i j : ℝ)).sum := by
      intro L; induction L with
      | nil => intro z _; simp
      | cons e tl ih =>
        intro z hL
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih _ (fun x hx => hL x (List.mem_cons_of_mem _ hx))]
        by_cases hm0 : profPairMult (profilesList m).toArray[e.1]! i j = 0
        · simp only [hm0, ↓reduceIte, Nat.cast_zero, mul_zero, zero_add]
        · simp only [hm0, ↓reduceIte, q3Val_add, q3Val_scale]; push_cast; ring
    have hfold_wt : ∀ (k : Fin (profilesList m).length) (L : List (Nat × Q3Int)) (z : ℝ),
        L.foldl (fun (acc : ℝ) e => if e.1 = k.1 then acc + q3Val e.2 else acc) z =
        z + (L.map fun e => if e.1 = k.1 then q3Val e.2 else 0).sum := by
      intro k L; induction L with
      | nil => intro z; simp
      | cons e tl ih =>
        intro z; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        split_ifs <;> ring
    have hent_lt : ∀ e ∈ w.entries, e.1 < (profilesList m).length := fun e he => by
      have := (hent_ok e he).1; simpa using this
    rw [hfold_val w.entries (0, 0) hent_lt]
    have hzero : q3Val (0, 0) = 0 := by dsimp only [q3Val]; norm_num
    rw [hzero, zero_add]
    have hrhs_rew : (w.den : ℝ) * ∑ k : Fin (profilesList m).length,
          wt k * (profPairMult (profilesList m)[k] i j : ℝ) =
        (w.entries.map fun e => q3Val e.2 * (profPairMult (profilesList m).toArray[e.1]! i j : ℝ)).sum := by
      rw [Finset.mul_sum]
      have hterm : ∀ k : Fin (profilesList m).length,
          (w.den : ℝ) * (wt k * (profPairMult (profilesList m)[k] i j : ℝ)) =
          (w.entries.map fun e => if e.1 = k.1 then q3Val e.2 * (profPairMult (profilesList m)[k] i j : ℝ) else 0).sum := fun k => by
        dsimp only [wt]
        rw [hfold_wt k w.entries 0, zero_add]
        have hmul : (w.den : ℝ) * ((w.entries.map fun e => if e.1 = k.1 then q3Val e.2 else 0).sum / (w.den : ℝ) *
            (profPairMult (profilesList m)[k] i j : ℝ)) =
            (w.entries.map fun e => if e.1 = k.1 then q3Val e.2 else 0).sum *
            (profPairMult (profilesList m)[k] i j : ℝ) := by field_simp [ne_of_gt hdenR]
        rw [hmul]
        clear hmul; induction w.entries with
        | nil => simp
        | cons e tl ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]; split_ifs <;> ring
      simp_rw [hterm]
      clear hterm
      have hrec : ∀ (L : List (Nat × Q3Int)), (∀ e ∈ L, e.1 < (profilesList m).length) →
          ∑ k : Fin (profilesList m).length,
            (L.map fun e => if e.1 = k.1 then q3Val e.2 * (profPairMult (profilesList m)[k] i j : ℝ) else 0).sum =
          (L.map fun e => q3Val e.2 * (profPairMult (profilesList m).toArray[e.1]! i j : ℝ)).sum := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons e tl ih =>
          intro hL
          have he_lt := hL e List.mem_cons_self
          have ihtl := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ihtl]
          congr 1
          rw [Finset.sum_eq_single (⟨e.1, he_lt⟩ : Fin (profilesList m).length)]
          · simp only [↓reduceIte]
            congr 2
            simp [he_lt]
          · intro k _ hk
            have hne : e.1 ≠ k.1 := fun h => hk (Fin.ext h.symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      exact hrec w.entries hent_lt
    rw [mul_assoc, hrhs_rew]
  refine ⟨wt, hwt_nn, ?_, ?_⟩
  · intro i j hij
    have hmem : (i.1, j.1) ∈ edgesList m := by
      dsimp only [edgesList]
      rw [List.mem_append]; left
      simp only [List.mem_flatMap, List.mem_range]
      exact ⟨i.1, i.2, j.1, j.2, by simp [hij]⟩
    have heq := hedges_ok (i.1, j.1) hmem
    have hval := congr_arg q3Val heq
    dsimp only at hval
    rw [hlhs_eq i.1 j.1] at hval
    have hne : (i.1 != j.1) = true := bne_iff_ne.mpr (Nat.ne_of_lt hij)
    simp only [hne, ↓reduceIte, q3Val_scale, q3Val_add, q3Val_mul] at hval
    have hx_eq : ∀ (xs : List Q3Int) (p : Fin (m + 3)),
        q3Val (if p.1 < m then q3Add xs[p.1]! ((K : Int), 0) else xs[p.1]!) =
        (K : ℝ) * xOfY m (fun l => q3Real K xs[l.1]!) p := fun xs p => by
      dsimp only [xOfY, q3Real]
      split_ifs
      · rw [q3Val_add]; dsimp only [q3Val]; push_cast; field_simp [ne_of_gt hKR]; ring
      · rw [add_zero]; field_simp [ne_of_gt hKR]
    rw [hx_eq w.xv i, hx_eq w.yv j, hx_eq w.xv j, hx_eq w.yv i] at hval
    push_cast at hval
    dsimp only [polCross]
    have hpos : 0 < (K : ℝ) ^ 2 * (w.den : ℝ) := by positivity
    nlinarith [hval]
  · intro i
    have hmem : (i.1, i.1) ∈ edgesList m := by
      dsimp only [edgesList]
      rw [List.mem_append]; right
      simp only [List.mem_map, List.mem_range]
      exact ⟨i.1, i.2, rfl⟩
    have heq := hedges_ok (i.1, i.1) hmem
    have hval := congr_arg q3Val heq
    dsimp only at hval
    rw [hlhs_eq i.1 i.1] at hval
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, i.2, q3Val_scale, q3Val_add, q3Val_mul] at hval
    have hx_eq : ∀ (xs : List Q3Int),
        q3Val xs[i.1]! + q3Val ((K : Int), 0) =
        (K : ℝ) * xOfY m (fun l => q3Real K xs[l.1]!) ⟨i.1, by omega⟩ := fun xs => by
      dsimp only [xOfY, q3Real]
      simp only [i.2, ↓reduceIte]
      dsimp only [q3Val]; push_cast; field_simp [ne_of_gt hKR]; ring
    have hy_eq : ∀ (xs : List Q3Int),
        q3Val xs[i.1]! = (K : ℝ) * q3Real K xs[i.1]! := fun xs => by
      dsimp only [q3Real]; field_simp [ne_of_gt hKR]
    rw [hx_eq w.xv, hx_eq w.yv, hy_eq w.xv, hy_eq w.yv] at hval
    dsimp only [polInt]
    push_cast at hval
    have hpos : 0 < (K : ℝ) ^ 2 * (w.den : ℝ) := by positivity
    nlinarith [hval]

/-- Soundness of `checkPairRef`: if all witnesses in `wits` pass `checkSingleWit` and `ref` passes
`checkPairRef m wits u v ref`, then `4 * B_m(q3Real u, q3Real v) ∈ C_m`! -/
lemma inConeM_of_checkPairRef {K m : Nat} (hK : 0 < K) {wits : Array JoinWit}
    (hwits : ∀ wid : Fin wits.size, checkSingleWit K m (profilesList m).toArray (edgesList m) wits[wid] = true)
    {u v : List Q3Int} {ref : PairRef}
    (href : checkPairRef m wits u v ref = true) :
    InConeM m
      (polCross m (fun i => q3Real K u[i.1]!) (fun i => q3Real K v[i.1]!))
      (polInt m (fun i => q3Real K u[i.1]!) (fun i => q3Real K v[i.1]!)) := by
  dsimp only [checkPairRef] at href
  simp only [Bool.and_eq_true, decide_eq_true_eq] at href
  rcases href with ⟨⟨⟨hwid, hp1⟩, hp2⟩, hmatch⟩
  rcases exists_perm_of_isPermList hp1 with ⟨σ₁, hσ₁⟩
  rcases exists_perm_of_isPermList hp2 with ⟨σ₂, hσ₂⟩
  -- Combine σ₁ : Perm (Fin m) and σ₂ : Perm (Fin 3) into σ : Perm (Fin (m + 3))
  let toF : Fin (m + 3) → Fin (m + 3) := fun i =>
    if h : i.1 < m then ⟨(σ₁ ⟨i.1, h⟩).1, by omega⟩
    else ⟨m + (σ₂ ⟨i.1 - m, by omega⟩).1, by omega⟩
  let invF : Fin (m + 3) → Fin (m + 3) := fun i =>
    if h : i.1 < m then ⟨(σ₁.symm ⟨i.1, h⟩).1, by omega⟩
    else ⟨m + (σ₂.symm ⟨i.1 - m, by omega⟩).1, by omega⟩
  let σ : Equiv.Perm (Fin (m + 3)) := {
    toFun := toF
    invFun := invF
    left_inv := fun i => by
      dsimp only [toF, invF]
      by_cases h : i.1 < m
      · simp [h]
      · have hge : ¬ (m + (σ₂ ⟨i.1 - m, by omega⟩).1 < m) := by omega
        simp only [h, hge, ↓reduceDIte]
        have hfin : (⟨m + (σ₂ ⟨i.1 - m, by omega⟩).1 - m, by omega⟩ : Fin 3) = σ₂ ⟨i.1 - m, by omega⟩ :=
          Fin.ext (Nat.add_sub_cancel_left _ _)
        apply Fin.ext; simp only [hfin, Equiv.symm_apply_apply]; omega
    right_inv := fun i => by
      dsimp only [toF, invF]
      by_cases h : i.1 < m
      · simp [h]
      · have hge : ¬ (m + (σ₂.symm ⟨i.1 - m, by omega⟩).1 < m) := by omega
        simp only [h, hge, ↓reduceDIte]
        have hfin : (⟨m + (σ₂.symm ⟨i.1 - m, by omega⟩).1 - m, by omega⟩ : Fin 3) = σ₂.symm ⟨i.1 - m, by omega⟩ :=
          Fin.ext (Nat.add_sub_cancel_left _ _)
        apply Fin.ext; simp only [hfin, Equiv.apply_symm_apply]; omega
  }
  have hpres : ∀ i : Fin (m + 3), (σ i).1 < m ↔ i.1 < m := fun i => by
    change (toF i).1 < m ↔ i.1 < m
    dsimp only [toF]; split_ifs with h
    · simp [h]
    · simp [h]
  have hget_perm : ∀ (xs : List Q3Int) (i : Fin (m + 3)),
      (applyGroupPerm m ref.p1 ref.p2 xs)[i.1]! = xs[(σ i).1]! := fun xs i => by
    change (applyGroupPerm m ref.p1 ref.p2 xs)[i.1]! = xs[(toF i).1]!
    dsimp only [applyGroupPerm, toF]
    have hp1_len : ref.p1.length = m := by
      dsimp only [isPermList] at hp1; simp only [Bool.and_eq_true, beq_iff_eq] at hp1; exact hp1.1
    have hp2_len : ref.p2.length = 3 := by
      dsimp only [isPermList] at hp2; simp only [Bool.and_eq_true, beq_iff_eq] at hp2; exact hp2.1
    by_cases h : i.1 < m
    · simp only [h, ↓reduceDIte]
      have hidx : i.1 < (ref.p1.map fun k => xs[k]!).length := by simp [hp1_len, h]
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hidx,
          List.getElem?_eq_getElem hidx, List.getElem_map]
      simp only [Option.getD_some, hσ₁ ⟨i.1, h⟩]
      congr 1; rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    · simp only [h, ↓reduceDIte]
      have hle : (ref.p1.map fun k => xs[k]!).length ≤ i.1 := by simp [hp1_len]; omega
      have hidx2 : i.1 - (ref.p1.map fun k => xs[k]!).length < (ref.p2.map fun j => xs[m + j]!).length := by
        simp [hp1_len, hp2_len]; omega
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right hle,
          List.getElem?_eq_getElem hidx2, List.getElem_map]
      simp only [Option.getD_some, List.length_map, hp1_len, hσ₂ ⟨i.1 - m, by omega⟩]
      congr 2; rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hw := inConeM_of_checkSingleWit hK (hwits ⟨ref.wid, hwid⟩)
  have hpull : InConeM m
      (fun i j => polCross m (fun l => q3Real K u[l.1]!) (fun l => q3Real K v[l.1]!) (σ i) (σ j))
      (fun i => polInt m (fun l => q3Real K u[l.1]!) (fun l => q3Real K v[l.1]!)
        ⟨(σ ⟨i.1, by omega⟩).1, (hpres ⟨i.1, by omega⟩).mpr i.2⟩) := by
    have heq_pol : ∀ (a b : List Q3Int),
        (∀ i : Fin (m + 3), a[i.1]! = u[(σ i).1]!) → (∀ i : Fin (m + 3), b[i.1]! = v[(σ i).1]!) →
        (∀ i j, polCross m (fun l => q3Real K a[l.1]!) (fun l => q3Real K b[l.1]!) i j =
          polCross m (fun l => q3Real K u[l.1]!) (fun l => q3Real K v[l.1]!) (σ i) (σ j)) ∧
        (∀ i : Fin m, polInt m (fun l => q3Real K a[l.1]!) (fun l => q3Real K b[l.1]!) i =
          polInt m (fun l => q3Real K u[l.1]!) (fun l => q3Real K v[l.1]!)
            ⟨(σ ⟨i.1, by omega⟩).1, (hpres ⟨i.1, by omega⟩).mpr i.2⟩) := fun a b ha hb => by
      constructor
      · intro i j; dsimp only [polCross, xOfY]; simp only [ha, hb, hpres]
      · intro i; dsimp only [polInt, xOfY]
        have h1 := ha ⟨i.1, by omega⟩; have h2 := hb ⟨i.1, by omega⟩
        have hm1 : (σ ⟨i.1, by omega⟩).1 < m := (hpres ⟨i.1, by omega⟩).mpr i.2
        simp only [i.2, hm1, ↓reduceIte, h1, h2]
    have hget_w : wits[ref.wid]! = wits[ref.wid] := by simp [hwid]
    rw [hget_w] at hmatch
    by_cases hsw : ref.swapped = true
    · simp only [hsw, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hmatch
      have h1 := heq_pol wits[ref.wid].yv wits[ref.wid].xv
        (fun i => by rw [← hmatch.1, hget_perm]) (fun i => by rw [← hmatch.2, hget_perm])
      convert hw using 1
      · ext i j; rw [← h1.1 i j, polCross_symm]; rfl
      · ext i; rw [← h1.2 i, polInt_symm]; rfl
    · have hsw' : ref.swapped = false := Bool.eq_false_iff.mpr hsw
      simp only [hsw', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hmatch
      have h1 := heq_pol wits[ref.wid].xv wits[ref.wid].yv
        (fun i => by rw [← hmatch.1, hget_perm]) (fun i => by rw [← hmatch.2, hget_perm])
      convert hw using 1
      · ext i j; exact (h1.1 i j).symm
      · ext i; exact (h1.2 i).symm
  exact inConeM_perm σ hpres (fun i j => by dsimp only [polCross]; ring) hpull

private lemma q3Val_listSum (L : List Q3Int) : q3Val (q3ListSum L) = (L.map q3Val).sum := by
  have hfold : ∀ (M : List Q3Int) (z : Q3Int), q3Val (M.foldl q3Add z) = q3Val z + (M.map q3Val).sum := by
    intro M; induction M with
    | nil => intro z; simp
    | cons a tl ih => intro z; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, q3Val_add]; ring
  dsimp only [q3ListSum]; rw [hfold, show q3Val (0, 0) = 0 by dsimp only [q3Val]; norm_num, zero_add]

private lemma sufSumBounds_spec (bs : List (Q3Int × Q3Int)) :
    ∃ s ss, sufSumBounds bs = s :: ss ∧
      q3Val s.1 = ((bs.map Prod.fst).map q3Val).sum ∧
      q3Val s.2 = ((bs.map Prod.snd).map q3Val).sum := by
  induction bs with
  | nil =>
    refine ⟨((0, 0), (0, 0)), [], rfl, ?_, ?_⟩ <;> (dsimp only [q3Val]; norm_num)
  | cons b rest ih =>
    rcases ih with ⟨s, ss, hEq, h1, h2⟩
    refine ⟨(q3Add b.1 s.1, q3Add b.2 s.2), s :: ss, ?_, ?_, ?_⟩
    · simp [sufSumBounds, hEq]
    · simp [q3Val_add, h1]
    · simp [q3Val_add, h2]

private lemma mem_enumPruned (S : Q3Int) (i : Nat) :
    ∀ (k : Nat) (bs : List (Q3Int × Q3Int)) (xs : List Q3Int) (curLo curHi : Q3Int)
      (ys : List ℝ)
      (hlen : xs.length = bs.length) (hylen : ys.length = bs.length),
      q3Val curLo + ys.sum ≤ q3Val S → q3Val S ≤ q3Val curHi + ys.sum →
      (∀ t (ht : t < bs.length), q3Val (bs[t]'ht).1 ≤ ys[t]'(by omega) ∧ ys[t]'(by omega) ≤ q3Val (bs[t]'ht).2) →
      (∀ t (ht : t < bs.length),
        if k + t = i then xs[t]'(by omega) = (0, 0)
        else (xs[t]'(by omega) = (bs[t]'ht).1 ∨ xs[t]'(by omega) = (bs[t]'ht).2) ∧
             q3Val (xs[t]'(by omega)) = ys[t]'(by omega)) →
      xs ∈ enumPruned S i k bs (sufSumBounds bs) curLo curHi := by
  intro k bs
  induction bs generalizing k with
  | nil =>
    intro xs curLo curHi ys hlen _ _ _ _ _
    cases xs with | nil => simp [enumPruned] | cons _ _ => simp at hlen
  | cons b rest ih =>
    intro xs curLo curHi ys hlen hylen hSlo hShi hbounds hxs
    cases xs with
    | nil => simp at hlen
    | cons x xtl =>
      cases ys with
      | nil => simp at hylen
      | cons y ytl =>
        rcases sufSumBounds_spec rest with ⟨rem, ss, hremEq, hrem1, hrem2⟩
        have hsuf : sufSumBounds (b :: rest) = (q3Add b.1 rem.1, q3Add b.2 rem.2) :: rem :: ss := by
          simp [sufSumBounds, hremEq]
        rw [hsuf]
        dsimp only [enumPruned]
        have hrem_le : q3Val rem.1 ≤ ytl.sum ∧ ytl.sum ≤ q3Val rem.2 := by
          have hsum_cmp : ∀ (M : List (Q3Int × Q3Int)) (Y : List ℝ) (hY : Y.length = M.length),
              (∀ t (ht : t < M.length), q3Val (M[t]'ht).1 ≤ Y[t]'(by omega) ∧ Y[t]'(by omega) ≤ q3Val (M[t]'ht).2) →
              ((M.map Prod.fst).map q3Val).sum ≤ Y.sum ∧ Y.sum ≤ ((M.map Prod.snd).map q3Val).sum := by
            intro M; induction M with
            | nil => intro Y hY _; cases Y with | nil => simp | cons _ _ => simp at hY
            | cons m tl ihM =>
              intro Y hY hM
              cases Y with
              | nil => simp at hY
              | cons v vt =>
                have h0 := hM 0 (by simp)
                have htl := ihM vt (by simp at hY; omega) (fun t ht => hM (t + 1) (Nat.succ_lt_succ ht))
                simp only [List.map_cons, List.sum_cons, List.getElem_cons_zero] at h0 ⊢; exact ⟨by linarith, by linarith⟩
          rw [hrem1, hrem2]
          exact hsum_cmp rest ytl (by simp at hylen; omega) (fun t ht => hbounds (t + 1) (Nat.succ_lt_succ ht))
        have h0b := hbounds 0 (by simp)
        have h0x := hxs 0 (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero] at h0b h0x
        simp only [List.sum_cons] at hSlo hShi
        by_cases hki : k = i
        · subst hki
          simp only [beq_self_eq_true, ↓reduceIte] at h0x ⊢
          have hn1 : q3Nonneg (q3Sub S (q3Add (q3Add curLo b.1) rem.1)) = true :=
            q3Val_nonneg_iff _ (by rw [q3Val_sub, q3Val_add, q3Val_add]; linarith)
          have hn2 : q3Nonneg (q3Sub (q3Add (q3Add curHi b.2) rem.2) S) = true :=
            q3Val_nonneg_iff _ (by rw [q3Val_sub, q3Val_add, q3Val_add]; linarith)
          simp only [hn1, hn2, Bool.and_self, ↓reduceIte, List.mem_map]
          refine ⟨xtl, ?_, by rw [h0x]⟩
          rw [← hremEq]
          exact ih (k + 1) xtl (q3Add curLo b.1) (q3Add curHi b.2) ytl
            (by simp at hlen; omega) (by simp at hylen; omega)
            (by rw [q3Val_add]; linarith) (by rw [q3Val_add]; linarith)
            (fun t ht => by simpa only [List.getElem_cons_succ] using hbounds (t + 1) (Nat.succ_lt_succ ht))
            (fun t ht => by
              have h' := hxs (t + 1) (Nat.succ_lt_succ ht)
              have hk' : k + (t + 1) = k + 1 + t := by omega
              simpa [hk'] using h')
        · simp only [hki, ↓reduceIte, beq_iff_eq] at h0x ⊢
          have htry : ∀ v : Q3Int, x = v → q3Val v = y →
              x :: xtl ∈ (let nLo := q3Add curLo v; let nHi := q3Add curHi v;
                if q3Nonneg (q3Sub S (q3Add nLo rem.1)) && q3Nonneg (q3Sub (q3Add nHi rem.2) S) then
                  (enumPruned S i (k + 1) rest (rem :: ss) nLo nHi).map fun xs => v :: xs
                else []) := fun v hxv hvy => by
            dsimp only
            have hn1 : q3Nonneg (q3Sub S (q3Add (q3Add curLo v) rem.1)) = true :=
              q3Val_nonneg_iff _ (by rw [q3Val_sub, q3Val_add, q3Val_add]; linarith)
            have hn2 : q3Nonneg (q3Sub (q3Add (q3Add curHi v) rem.2) S) = true :=
              q3Val_nonneg_iff _ (by rw [q3Val_sub, q3Val_add, q3Val_add]; linarith)
            simp only [hn1, hn2, Bool.and_self, ↓reduceIte, List.mem_map]
            refine ⟨xtl, ?_, by rw [hxv]⟩
            rw [← hremEq]
            exact ih (k + 1) xtl (q3Add curLo v) (q3Add curHi v) ytl
              (by simp at hlen; omega) (by simp at hylen; omega)
              (by rw [q3Val_add]; linarith) (by rw [q3Val_add]; linarith)
              (fun t ht => by simpa only [List.getElem_cons_succ] using hbounds (t + 1) (Nat.succ_lt_succ ht))
              (fun t ht => by
                have h' := hxs (t + 1) (Nat.succ_lt_succ ht)
                have hk' : k + (t + 1) = k + 1 + t := by omega
                simpa [hk'] using h')
          by_cases hbeq : b.1 = b.2
          · simp only [hbeq, ↓reduceIte]
            rcases h0x.1 with hx1 | hx2
            · exact htry b.2 (by rw [hx1, hbeq]) (by rw [← hbeq, ← hx1]; exact h0x.2)
            · exact htry b.2 hx2 (by rw [← hx2]; exact h0x.2)
          · simp only [hbeq, ↓reduceIte, List.mem_append]
            rcases h0x.1 with hx1 | hx2
            · left; exact htry b.1 hx1 (by rw [← hx1]; exact h0x.2)
            · right; exact htry b.2 hx2 (by rw [← hx2]; exact h0x.2)

/-- **Box-Slice Convex Hull Lemma**: every real point `u` in the box slice
`{lo_i ≤ u_i ≤ hi_i, ∑ u_i = S}` (with endpoints in `Q3Int / K` and `S = targetSumQ3 K m / K`)
is a convex combination of vertices in `cellVertices K m bounds`! -/
private lemma boxSlice_convex_hull {K m : Nat} (hK : 0 < K) (_heven : K % 2 = 0)
    (bounds : List (Q3Int × Q3Int)) (hlen : bounds.length = m + 3)
    (hvalid : ∀ i : Fin (m + 3), q3Nonneg (q3Sub bounds[i.1]!.2 bounds[i.1]!.1) = true)
    (u : Fin (m + 3) → ℝ)
    (hlo : ∀ i : Fin (m + 3), q3Real K bounds[i.1]!.1 ≤ u i)
    (hhi : ∀ i : Fin (m + 3), u i ≤ q3Real K bounds[i.1]!.2)
    (hsum : ∑ i : Fin (m + 3), u i = q3Real K (targetSumQ3 K m)) :
    ∃ (lam : Fin (cellVertices K m bounds).length → ℝ),
      (∀ t, 0 ≤ lam t) ∧ (∑ t, lam t = 1) ∧
      ∀ i : Fin (m + 3), u i = ∑ t, lam t * q3Real K (cellVertices K m bounds)[t][i.1]! := by
  classical
  -- Strong induction on the number of strictly interior coordinates!
  let strictCnt (x : Fin (m + 3) → ℝ) : Nat :=
    (Finset.univ.filter (fun i : Fin (m + 3) => q3Real K bounds[i.1]!.1 < x i ∧ x i < q3Real K bounds[i.1]!.2)).card
  have hind : ∀ c : Nat, ∀ x : Fin (m + 3) → ℝ, strictCnt x ≤ c →
      (∀ i : Fin (m + 3), q3Real K bounds[i.1]!.1 ≤ x i) →
      (∀ i : Fin (m + 3), x i ≤ q3Real K bounds[i.1]!.2) →
      (∑ i : Fin (m + 3), x i = q3Real K (targetSumQ3 K m)) →
      ∃ (lam : Fin (cellVertices K m bounds).length → ℝ),
        (∀ t, 0 ≤ lam t) ∧ (∑ t, lam t = 1) ∧
        ∀ i : Fin (m + 3), x i = ∑ t, lam t * q3Real K (cellVertices K m bounds)[t][i.1]! := by
    intro c
    induction c with
    | zero =>
      intro x hcnt hxlo hxhi hxsum
      -- Every coordinate is at an endpoint; pick i0 = 0 (or any Fin (m+3)) to match `cellVertices`!
      have hex_v : ∃ v ∈ cellVertices K m bounds, ∀ i : Fin (m + 3), x i = q3Real K v[i.1]! := by
        -- Build exact Q3Int vector `v` matching `x` at every coordinate!
        have hat : ∀ i : Fin (m + 3), x i = q3Real K bounds[i.1]!.1 ∨ x i = q3Real K bounds[i.1]!.2 := fun i => by
          by_contra hnot; push Not at hnot
          have hmem : i ∈ Finset.univ.filter (fun i : Fin (m + 3) =>
              q3Real K bounds[i.1]!.1 < x i ∧ x i < q3Real K bounds[i.1]!.2) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨lt_of_le_of_ne (hxlo i) (Ne.symm hnot.1), lt_of_le_of_ne (hxhi i) hnot.2⟩
          have hpos : 0 < strictCnt x := Finset.card_pos.mpr ⟨i, hmem⟩
          omega
        let vQ : List Q3Int := (List.range (m + 3)).map fun k =>
          if hk : k < m + 3 then
            if x ⟨k, hk⟩ = q3Real K bounds[k]!.1 then bounds[k]!.1 else bounds[k]!.2
          else (0, 0)
        have hvQ_val : ∀ i : Fin (m + 3), x i = q3Real K vQ[i.1]! := fun i => by
          have hidx : i.1 < vQ.length := by simp [vQ, i.2]
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
          simp only [Option.getD_some, vQ, List.getElem_map, List.getElem_range, i.2, ↓reduceDIte]
          split_ifs with h1
          · exact h1
          · exact (hat i).resolve_left h1
        have hvQ_sum : q3ListSum vQ = targetSumQ3 K m := by
          -- Two Q3Int values with the same real value are equal (since √3 is irrational)!
          have hreal : q3Val (q3ListSum vQ) = q3Val (targetSumQ3 K m) := by
            have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
            have h1 : q3Val (q3ListSum vQ) / (K : ℝ) = ∑ i : Fin (m + 3), x i := by
              have hfold : ∀ (L : List Q3Int) (z : Q3Int), q3Val (L.foldl q3Add z) = q3Val z + (L.map q3Val).sum := by
                intro L; induction L with
                | nil => intro z; simp
                | cons a tl ih => intro z; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, q3Val_add]; ring
              dsimp only [q3ListSum]
              rw [hfold, show q3Val (0, 0) = 0 by dsimp only [q3Val]; norm_num, zero_add]
              have hmap : (vQ.map q3Val).sum / (K : ℝ) = ∑ i : Fin (m + 3), q3Real K vQ[i.1]! := by
                have hvlen : vQ.length = m + 3 := by simp [vQ]
                have hfin : (List.ofFn fun i : Fin (m + 3) => q3Val vQ[i.1]!).sum = (vQ.map q3Val).sum := by
                  congr 1; apply List.ext_getElem
                  · simp [hvlen]
                  · intro k hk1 hk2
                    simp only [List.getElem_ofFn, List.getElem_map]
                    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [hvlen] using hk2)]; rfl
                rw [← hfin, List.sum_ofFn, Finset.sum_div]; rfl
              rw [hmap]
              exact Finset.sum_congr rfl fun i _ => (hvQ_val i).symm
            rw [hxsum] at h1; dsimp only [q3Real] at h1
            exact (div_left_inj₀ (ne_of_gt hKR)).mp h1
          have hirr : Irrational (Real.sqrt 3) := irrational_sqrt_ofNat_iff.mpr (fun ⟨q, hq⟩ => by
            have : q < 2 := by nlinarith
            interval_cases q <;> omega)
          rcases hq1 : q3ListSum vQ with ⟨a1, b1⟩
          rcases hq2 : targetSumQ3 K m with ⟨a2, b2⟩
          rw [hq1, hq2] at hreal; dsimp only [q3Val] at hreal
          have hb : b1 = b2 := by
            by_contra hne
            have hneR : (b1 : ℝ) - (b2 : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
            have hrat : ((((a2 - a1 : Int) : ℚ) / ((b1 - b2 : Int) : ℚ) : ℚ) : ℝ) = Real.sqrt 3 := by
              push_cast; field_simp [hneR]; linarith
            exact hirr ⟨((a2 - a1 : Int) : ℚ) / ((b1 - b2 : Int) : ℚ), hrat⟩
          subst hb
          have ha : a1 = a2 := by
            have : (a1 : ℝ) = (a2 : ℝ) := by linarith
            exact_mod_cast this
          subst ha; rfl
        -- Show vQ ∈ cellVertices K m bounds (using i = 0)!
        refine ⟨vQ, ?_, hvQ_val⟩
        dsimp only [cellVertices]
        -- Helper: membership in deduplicated list equals membership in raw list!
        have hdedup : ∀ (L acc : List (List Q3Int)) (v : List Q3Int),
            v ∈ L.foldl (fun a x => if a.contains x then a else a ++ [x]) acc ↔ v ∈ acc ∨ v ∈ L := by
          intro L; induction L with
          | nil => intro acc v; simp
          | cons y tl ih =>
            intro acc v; simp only [List.foldl_cons, ih, List.mem_cons]
            by_cases hc : acc.contains y = true
            · simp only [hc, ↓reduceIte]; rw [List.contains_eq_mem, decide_eq_true_eq] at hc
              constructor
              · rintro (h | h)
                · left; exact h
                · right; right; exact h
              · rintro (h | rfl | h)
                · left; exact h
                · left; exact hc
                · right; exact h
            · have hc' : acc.contains y = false := Bool.eq_false_iff.mpr hc
              simp only [hc', Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton]
              tauto
        rw [hdedup]; right
        simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
        let x0 := vQ.set 0 (0, 0)
        refine ⟨0, by omega, x0, ?_, ?_⟩
        · -- Show x0 ∈ enumPruned (targetSumQ3 K m) 0 0 bounds (sufSumBounds bounds) (0, 0) (0, 0)
          have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
          let ys : List ℝ := List.ofFn fun t : Fin (m + 3) => (K : ℝ) * x t
          have hys_sum : ys.sum = q3Val (targetSumQ3 K m) := by
            dsimp only [ys]; rw [List.sum_ofFn, ← Finset.mul_sum, hxsum]; dsimp only [q3Real]; field_simp [ne_of_gt hKR]
          refine mem_enumPruned (targetSumQ3 K m) 0 0 bounds x0 (0, 0) (0, 0) ys
            (by simp [x0, vQ, hlen]) (by simp [ys, hlen])
            (by rw [hys_sum, show q3Val (0, 0) = 0 by dsimp only [q3Val]; norm_num, zero_add])
            (by rw [hys_sum, show q3Val (0, 0) = 0 by dsimp only [q3Val]; norm_num, zero_add]) ?_ ?_
          · intro t ht
            have hlt : t < m + 3 := hlen ▸ ht
            simp only [ys, List.getElem_ofFn]
            have hgetb : bounds[t]! = bounds[t]'ht := by
              rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ht]; rfl
            have h1 := hxlo ⟨t, hlt⟩; have h2 := hxhi ⟨t, hlt⟩
            rw [hgetb] at h1 h2; dsimp only [q3Real] at h1 h2
            exact ⟨(div_le_iff₀ hKR).mp h1 |>.trans_eq (mul_comm _ _),
                   (mul_comm _ _).trans_le ((le_div_iff₀ hKR).mp h2)⟩
          · intro t ht
            have hlt : t < m + 3 := hlen ▸ ht
            simp only [Nat.zero_add, ys, List.getElem_ofFn]
            by_cases ht0 : t = 0
            · subst ht0; simp [x0, vQ]
            · simp only [ht0, ↓reduceIte]
              have hgetb : bounds[t]! = bounds[t]'ht := by
                rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ht]; rfl
              have hx0t : x0[t]'(by simp [x0, vQ, hlt]) = vQ[t]'(by simp [vQ, hlt]) := by
                simp only [x0, List.getElem_set_ne (Ne.symm ht0)]
              rw [hx0t]
              have hv_eq : q3Val (vQ[t]'(by simp [vQ, hlt])) = (K : ℝ) * x ⟨t, hlt⟩ := by
                have h := hvQ_val ⟨t, hlt⟩
                have hgv : vQ[t]! = vQ[t]'(by simp [vQ, hlt]) := by
                  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [vQ, hlt])]; rfl
                rw [hgv] at h; dsimp only [q3Real] at h; field_simp [ne_of_gt hKR] at h; linarith
              refine ⟨?_, hv_eq⟩
              simp only [vQ, List.getElem_map, List.getElem_range, hlt, ↓reduceDIte, hgetb]
              split_ifs <;> simp
        · -- Show t = vQ[0], bounds check passes, and x0.set 0 t = vQ!
          have ht_eq : q3Sub (targetSumQ3 K m) (q3ListSum x0) = vQ[0]! := by
            have hv0 : vQ = vQ[0]! :: vQ.tail := by
              cases hv : vQ with
              | nil => simp [vQ] at hv
              | cons a tl => simp
            have hx0_eq : x0 = (0, 0) :: vQ.tail := by
              dsimp only [x0]; rw [hv0]; rfl
            have hs1 : q3ListSum vQ = q3Add vQ[0]! (q3ListSum vQ.tail) := by
              have hfold : ∀ (L : List Q3Int) (z : Q3Int), L.foldl q3Add z = q3Add z (L.foldl q3Add (0, 0)) := by
                intro L; induction L with
                | nil => intro z; simp [q3Add]
                | cons a tl ih =>
                  intro z; rw [List.foldl_cons, List.foldl_cons, ih (q3Add z a), ih (q3Add (0, 0) a)]
                  rcases z with ⟨z1, z2⟩; rcases a with ⟨a1, a2⟩
                  rcases tl.foldl q3Add (0, 0) with ⟨t1, t2⟩
                  simp only [q3Add, Prod.mk.injEq]; omega
              conv_lhs => rw [hv0]; dsimp only [q3ListSum]; rw [List.foldl_cons, hfold]
              simp only [q3Add, zero_add]; rfl
            have hs2 : q3ListSum x0 = q3ListSum vQ.tail := by
              rw [hx0_eq]; dsimp only [q3ListSum]; rw [List.foldl_cons]; simp [q3Add]
            rw [← hvQ_sum, hs1, hs2]
            rcases vQ[0]! with ⟨a1, b1⟩; rcases q3ListSum vQ.tail with ⟨a2, b2⟩
            simp [q3Sub, q3Add]
          rw [ht_eq]
          have hnn1 : q3Nonneg (q3Sub vQ[0]! bounds[0]!.1) = true := by
            have hv0 : vQ[0]! = bounds[0]!.1 ∨ vQ[0]! = bounds[0]!.2 := by
              have h0lt : 0 < vQ.length := by simp [vQ]
              rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h0lt]
              simp only [Option.getD_some, vQ, List.getElem_map, List.getElem_range, Nat.zero_lt_succ, ↓reduceDIte]
              split_ifs <;> simp
            rcases hv0 with h | h
            · rw [h]; dsimp only [q3Sub, q3Nonneg]; simp
            · rw [h]; exact hvalid ⟨0, by omega⟩
          have hnn2 : q3Nonneg (q3Sub bounds[0]!.2 vQ[0]!) = true := by
            have hv0 : vQ[0]! = bounds[0]!.1 ∨ vQ[0]! = bounds[0]!.2 := by
              have h0lt : 0 < vQ.length := by simp [vQ]
              rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h0lt]
              simp only [Option.getD_some, vQ, List.getElem_map, List.getElem_range, Nat.zero_lt_succ, ↓reduceDIte]
              split_ifs <;> simp
            rcases hv0 with h | h
            · rw [h]; exact hvalid ⟨0, by omega⟩
            · rw [h]; dsimp only [q3Sub, q3Nonneg]; simp
          simp only [hnn1, hnn2, Bool.and_self, ↓reduceIte, Option.some.injEq]
          dsimp only [x0]; rw [List.set_set]
          cases hv : vQ with
          | nil => simp [vQ] at hv
          | cons a tl => simp
      rcases hex_v with ⟨v, hv_mem, hv_eq⟩
      rcases List.getElem_of_mem hv_mem with ⟨idx, hidx, hget⟩
      refine ⟨fun t => if t.1 = idx then 1 else 0, fun t => by by_cases h : t.1 = idx <;> simp [h], ?_, ?_⟩
      · rw [Finset.sum_eq_single (⟨idx, hidx⟩ : Fin (cellVertices K m bounds).length)]
        · simp
        · intro t _ ht; have : t.1 ≠ idx := fun h => ht (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i
        rw [Finset.sum_eq_single (⟨idx, hidx⟩ : Fin (cellVertices K m bounds).length)]
        · simp [hget, hv_eq i]
        · intro t _ ht; have : t.1 ≠ idx := fun h => ht (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
    | succ c ih =>
      intro x hcnt hxlo hxhi hxsum
      by_cases h1 : strictCnt x ≤ 1
      · -- At most 1 strictly interior coordinate: `x` ITSELF is in `cellVertices K m bounds`!
        by_cases h0 : strictCnt x = 0
        · exact ih x (by omega) hxlo hxhi hxsum
        · have hcard1 : strictCnt x = 1 := by omega
          rcases Finset.card_eq_one.mp hcard1 with ⟨i0, hi0⟩
          have hat_ne : ∀ i : Fin (m + 3), i ≠ i0 →
              x i = q3Real K bounds[i.1]!.1 ∨ x i = q3Real K bounds[i.1]!.2 := fun i hne => by
            by_contra hnot; push Not at hnot
            have hmem : i ∈ Finset.univ.filter (fun i : Fin (m + 3) =>
                q3Real K bounds[i.1]!.1 < x i ∧ x i < q3Real K bounds[i.1]!.2) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨lt_of_le_of_ne (hxlo i) (Ne.symm hnot.1), lt_of_le_of_ne (hxhi i) hnot.2⟩
            rw [hi0, Finset.mem_singleton] at hmem
            exact hne hmem
          let baseQ : List Q3Int := (List.range (m + 3)).map fun k =>
            if hk : k < m + 3 then
              if k = i0.1 then (0, 0)
              else if x ⟨k, hk⟩ = q3Real K bounds[k]!.1 then bounds[k]!.1 else bounds[k]!.2
            else (0, 0)
          let tQ : Q3Int := q3Sub (targetSumQ3 K m) (q3ListSum baseQ)
          let vQ : List Q3Int := baseQ.set i0.1 tQ
          have hbase_eq : ∀ i : Fin (m + 3), i ≠ i0 → x i = q3Real K baseQ[i.1]! := fun i hne => by
            have hidx : i.1 < baseQ.length := by simp [baseQ, i.2]
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
            simp only [Option.getD_some, baseQ, List.getElem_map, List.getElem_range, i.2, ↓reduceDIte,
              Fin.val_ne_of_ne hne, ↓reduceIte]
            split_ifs with h1'
            · exact h1'
            · exact (hat_ne i hne).resolve_left h1'
          have htQ_real : x i0 = q3Real K tQ := by
            have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
            have hfold : ∀ (L : List Q3Int) (z : Q3Int), q3Val (L.foldl q3Add z) = q3Val z + (L.map q3Val).sum := by
              intro L; induction L with
              | nil => intro z; simp
              | cons a tl ihL => intro z; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ihL, q3Val_add]; ring
            have hbase_sum : q3Real K (q3ListSum baseQ) = ∑ i ∈ Finset.univ.erase i0, x i := by
              dsimp only [q3Real, q3ListSum]
              rw [hfold, show q3Val (0, 0) = 0 by dsimp only [q3Val]; norm_num, zero_add]
              have hlenB : baseQ.length = m + 3 := by simp [baseQ]
              have hsum_all : (baseQ.map q3Val).sum / (K : ℝ) = ∑ i : Fin (m + 3), q3Real K baseQ[i.1]! := by
                have hfin : (List.ofFn fun i : Fin (m + 3) => q3Val baseQ[i.1]!).sum = (baseQ.map q3Val).sum := by
                  congr 1; apply List.ext_getElem
                  · simp [hlenB]
                  · intro k hk1 hk2
                    simp only [List.getElem_ofFn, List.getElem_map]
                    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [hlenB] using hk2)]; rfl
                rw [← hfin, List.sum_ofFn, Finset.sum_div]; rfl
              rw [hsum_all, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
              have hi0_zero : q3Real K baseQ[i0.1]! = 0 := by
                have hidx : i0.1 < baseQ.length := by simp [baseQ, i0.2]
                rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
                simp [Option.getD_some, baseQ, i0.2, q3Real, q3Val]
              rw [hi0_zero, zero_add]
              refine Finset.sum_congr rfl fun i hi => (hbase_eq i (Finset.mem_erase.mp hi).1).symm
            have hx_split : x i0 + ∑ i ∈ Finset.univ.erase i0, x i = q3Real K (targetSumQ3 K m) := by
              rw [Finset.add_sum_erase _ _ (Finset.mem_univ i0), hxsum]
            dsimp only [tQ, q3Real] at hbase_sum hx_split ⊢
            rw [q3Val_sub, sub_div]; linarith
          have hvQ_val : ∀ i : Fin (m + 3), x i = q3Real K vQ[i.1]! := fun i => by
            have hlenB : baseQ.length = m + 3 := by simp [baseQ]
            have hidx : i.1 < vQ.length := by simp [vQ, hlenB, i.2]
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
            simp only [Option.getD_some, vQ]
            by_cases hi : i = i0
            · subst hi; simp only [List.getElem_set_self]; exact htQ_real
            · rw [List.getElem_set_ne (Ne.symm (Fin.val_ne_of_ne hi))]
              rw [hbase_eq i hi, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
          have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
          have hnn1 : q3Nonneg (q3Sub tQ bounds[i0.1]!.1) = true := by
            apply q3Val_nonneg_iff; rw [q3Val_sub]
            have := hxlo i0; rw [htQ_real] at this; dsimp only [q3Real] at this
            have := (div_le_div_iff_of_pos_right hKR).mp this; linarith
          have hnn2 : q3Nonneg (q3Sub bounds[i0.1]!.2 tQ) = true := by
            apply q3Val_nonneg_iff; rw [q3Val_sub]
            have := hxhi i0; rw [htQ_real] at this; dsimp only [q3Real] at this
            have := (div_le_div_iff_of_pos_right hKR).mp this; linarith
          have hvQ_mem : vQ ∈ cellVertices K m bounds := by
            dsimp only [cellVertices]
            have hdedup : ∀ (L acc : List (List Q3Int)) (v : List Q3Int),
                v ∈ L.foldl (fun a x => if a.contains x then a else a ++ [x]) acc ↔ v ∈ acc ∨ v ∈ L := by
              intro L; induction L with
              | nil => intro acc v; simp
              | cons y tl ihL =>
                intro acc v; simp only [List.foldl_cons, ihL, List.mem_cons]
                by_cases hc : acc.contains y = true
                · simp only [hc, ↓reduceIte]; rw [List.contains_eq_mem, decide_eq_true_eq] at hc
                  constructor
                  · rintro (h | h)
                    · left; exact h
                    · right; right; exact h
                  · rintro (h | rfl | h)
                    · left; exact h
                    · left; exact hc
                    · right; exact h
                · have hc' : acc.contains y = false := Bool.eq_false_iff.mpr hc
                  simp only [hc', Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton]; tauto
            rw [hdedup]; right
            simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
            refine ⟨i0.1, i0.2, baseQ, ?_, ?_⟩
            swap
            · change (if q3Nonneg (q3Sub tQ bounds[i0.1]!.1) && q3Nonneg (q3Sub bounds[i0.1]!.2 tQ) then some vQ else none) = some vQ
              simp only [hnn1, hnn2, Bool.and_self, ↓reduceIte]
            let ys : List ℝ := List.ofFn fun t : Fin (m + 3) => (K : ℝ) * x t
            have hys_sum : ys.sum = q3Val (targetSumQ3 K m) := by
              dsimp only [ys]; rw [List.sum_ofFn, ← Finset.mul_sum, hxsum]; dsimp only [q3Real]; field_simp [ne_of_gt hKR]
            refine mem_enumPruned (targetSumQ3 K m) i0.1 0 bounds baseQ (0, 0) (0, 0) ys
              (by simp [baseQ, hlen]) (by simp [ys, hlen])
              (by rw [hys_sum, show q3Val (0, 0) = 0 by dsimp only [q3Val]; norm_num, zero_add])
              (by rw [hys_sum, show q3Val (0, 0) = 0 by dsimp only [q3Val]; norm_num, zero_add]) ?_ ?_
            · intro t ht
              have hlt : t < m + 3 := hlen ▸ ht
              simp only [ys, List.getElem_ofFn]
              have hgetb : bounds[t]! = bounds[t]'ht := by
                rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ht]; rfl
              have h1 := hxlo ⟨t, hlt⟩; have h2 := hxhi ⟨t, hlt⟩
              rw [hgetb] at h1 h2; dsimp only [q3Real] at h1 h2
              exact ⟨(div_le_iff₀ hKR).mp h1 |>.trans_eq (mul_comm _ _),
                     (mul_comm _ _).trans_le ((le_div_iff₀ hKR).mp h2)⟩
            · intro t ht
              have hlt : t < m + 3 := hlen ▸ ht
              simp only [Nat.zero_add, ys, List.getElem_ofFn]
              by_cases hti : t = i0.1
              · simp [hti, baseQ]
              · simp only [hti, ↓reduceIte]
                have hne : (⟨t, hlt⟩ : Fin (m + 3)) ≠ i0 := fun h => hti (congr_arg Fin.val h)
                have hgetb : bounds[t]! = bounds[t]'ht := by
                  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ht]; rfl
                have hbv : q3Val (baseQ[t]'(by simp [baseQ, hlt])) = (K : ℝ) * x ⟨t, hlt⟩ := by
                  have h := hbase_eq ⟨t, hlt⟩ hne
                  have hgb : baseQ[t]! = baseQ[t]'(by simp [baseQ, hlt]) := by
                    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [baseQ, hlt])]; rfl
                  rw [hgb] at h; dsimp only [q3Real] at h; field_simp [ne_of_gt hKR] at h; linarith
                refine ⟨?_, hbv⟩
                simp only [baseQ, List.getElem_map, List.getElem_range, hlt, ↓reduceDIte, hti, ↓reduceIte, hgetb]
                split_ifs <;> simp
          rcases List.getElem_of_mem hvQ_mem with ⟨idx, hidx, hget⟩
          refine ⟨fun t => if t.1 = idx then 1 else 0, fun t => by by_cases h : t.1 = idx <;> simp [h], ?_, ?_⟩
          · rw [Finset.sum_eq_single (⟨idx, hidx⟩ : Fin (cellVertices K m bounds).length)]
            · simp
            · intro t _ ht; have : t.1 ≠ idx := fun h => ht (Fin.ext h); simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i
            rw [Finset.sum_eq_single (⟨idx, hidx⟩ : Fin (cellVertices K m bounds).length)]
            · simp [hget, hvQ_val i]
            · intro t _ ht; have : t.1 ≠ idx := fun h => ht (Fin.ext h); simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
      · -- At least 2 strictly interior coordinates `i1 ≠ i2`: push `(x i1, x i2)` along `(t, -t)`
        -- until hitting a bound in both directions `t_pos > 0` and `t_neg > 0`!
        have hge2 : 1 < strictCnt x := by omega
        rcases Finset.one_lt_card.mp hge2 with ⟨i1, hi1, i2, hi2, hne⟩
        have h1_int := (Finset.mem_filter.mp hi1).2
        have h2_int := (Finset.mem_filter.mp hi2).2
        let tp : ℝ := min (q3Real K bounds[i1.1]!.2 - x i1) (x i2 - q3Real K bounds[i2.1]!.1)
        let tn : ℝ := min (x i1 - q3Real K bounds[i1.1]!.1) (q3Real K bounds[i2.1]!.2 - x i2)
        have htp_pos : 0 < tp := lt_min (by linarith) (by linarith)
        have htn_pos : 0 < tn := lt_min (by linarith) (by linarith)
        let xp : Fin (m + 3) → ℝ := fun i => if i = i1 then x i + tp else if i = i2 then x i - tp else x i
        let xn : Fin (m + 3) → ℝ := fun i => if i = i1 then x i - tn else if i = i2 then x i + tn else x i
        have hxp_lo : ∀ i, q3Real K bounds[i.1]!.1 ≤ xp i := fun i => by
          dsimp only [xp]; split_ifs with h1' h2'
          · rw [h1']; linarith
          · rw [h2']; have : tp ≤ x i2 - q3Real K bounds[i2.1]!.1 := min_le_right _ _; linarith
          · exact hxlo i
        have hxp_hi : ∀ i, xp i ≤ q3Real K bounds[i.1]!.2 := fun i => by
          dsimp only [xp]; split_ifs with h1' h2'
          · rw [h1']; have : tp ≤ q3Real K bounds[i1.1]!.2 - x i1 := min_le_left _ _; linarith
          · rw [h2']; linarith
          · exact hxhi i
        have hxn_lo : ∀ i, q3Real K bounds[i.1]!.1 ≤ xn i := fun i => by
          dsimp only [xn]; split_ifs with h1' h2'
          · rw [h1']; have : tn ≤ x i1 - q3Real K bounds[i1.1]!.1 := min_le_left _ _; linarith
          · rw [h2']; linarith
          · exact hxlo i
        have hxn_hi : ∀ i, xn i ≤ q3Real K bounds[i.1]!.2 := fun i => by
          dsimp only [xn]; split_ifs with h1' h2'
          · rw [h1']; linarith
          · rw [h2']; have : tn ≤ q3Real K bounds[i2.1]!.2 - x i2 := min_le_right _ _; linarith
          · exact hxhi i
        have hxp_sum : ∑ i, xp i = q3Real K (targetSumQ3 K m) := by
          have hd : ∑ i : Fin (m + 3), (xp i - x i) = 0 := by
            have hterm : ∀ i : Fin (m + 3), xp i - x i = (if i = i1 then tp else 0) + (if i = i2 then -tp else 0) := fun i => by
              dsimp only [xp]; by_cases h1' : i = i1
              · subst h1'; simp [hne]
              · by_cases h2' : i = i2
                · subst h2'; simp [h1']
                · simp [h1', h2']
            simp_rw [hterm, Finset.sum_add_distrib]; simp
          rw [Finset.sum_sub_distrib] at hd; linarith
        have hxn_sum : ∑ i, xn i = q3Real K (targetSumQ3 K m) := by
          have hd : ∑ i : Fin (m + 3), (xn i - x i) = 0 := by
            have hterm : ∀ i : Fin (m + 3), xn i - x i = (if i = i1 then -tn else 0) + (if i = i2 then tn else 0) := fun i => by
              dsimp only [xn]; by_cases h1' : i = i1
              · subst h1'; simp [hne]
              · by_cases h2' : i = i2
                · subst h2'; simp [h1']
                · simp [h1', h2']
            simp_rw [hterm, Finset.sum_add_distrib]; simp
          rw [Finset.sum_sub_distrib] at hd; linarith
        have hxp_cnt : strictCnt xp ≤ c := by
          have hsub : Finset.univ.filter (fun i : Fin (m + 3) =>
              q3Real K bounds[i.1]!.1 < xp i ∧ xp i < q3Real K bounds[i.1]!.2) ⊂
              Finset.univ.filter (fun i : Fin (m + 3) =>
              q3Real K bounds[i.1]!.1 < x i ∧ x i < q3Real K bounds[i.1]!.2) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              by_cases h1' : i = i1; · subst h1'; exact h1_int
              · by_cases h2' : i = i2; · subst h2'; exact h2_int
                · dsimp only [xp] at hi; simp only [h1', h2', ↓reduceIte] at hi; exact hi
            · intro heq
              rcases min_cases (q3Real K bounds[i1.1]!.2 - x i1) (x i2 - q3Real K bounds[i2.1]!.1) with ⟨hmin, _⟩ | ⟨hmin, _⟩
              · have hmem : i1 ∈ Finset.univ.filter (fun i : Fin (m + 3) =>
                    q3Real K bounds[i.1]!.1 < xp i ∧ xp i < q3Real K bounds[i.1]!.2) := heq.symm ▸ hi1
                have hlt := (Finset.mem_filter.mp hmem).2.2
                dsimp only [xp] at hlt; simp only [↓reduceIte] at hlt; linarith
              · have hmem : i2 ∈ Finset.univ.filter (fun i : Fin (m + 3) =>
                    q3Real K bounds[i.1]!.1 < xp i ∧ xp i < q3Real K bounds[i.1]!.2) := heq.symm ▸ hi2
                have hlt := (Finset.mem_filter.mp hmem).2.1
                dsimp only [xp] at hlt; simp only [hne.symm, ↓reduceIte] at hlt; linarith
          have hlt := Finset.card_lt_card hsub; change strictCnt xp < strictCnt x at hlt; omega
        have hxn_cnt : strictCnt xn ≤ c := by
          have hsub : Finset.univ.filter (fun i : Fin (m + 3) =>
              q3Real K bounds[i.1]!.1 < xn i ∧ xn i < q3Real K bounds[i.1]!.2) ⊂
              Finset.univ.filter (fun i : Fin (m + 3) =>
              q3Real K bounds[i.1]!.1 < x i ∧ x i < q3Real K bounds[i.1]!.2) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              by_cases h1' : i = i1; · subst h1'; exact h1_int
              · by_cases h2' : i = i2; · subst h2'; exact h2_int
                · dsimp only [xn] at hi; simp only [h1', h2', ↓reduceIte] at hi; exact hi
            · intro heq
              rcases min_cases (x i1 - q3Real K bounds[i1.1]!.1) (q3Real K bounds[i2.1]!.2 - x i2) with ⟨hmin, _⟩ | ⟨hmin, _⟩
              · have hmem : i1 ∈ Finset.univ.filter (fun i : Fin (m + 3) =>
                    q3Real K bounds[i.1]!.1 < xn i ∧ xn i < q3Real K bounds[i.1]!.2) := heq.symm ▸ hi1
                have hlt := (Finset.mem_filter.mp hmem).2.1
                dsimp only [xn] at hlt; simp only [↓reduceIte] at hlt; linarith
              · have hmem : i2 ∈ Finset.univ.filter (fun i : Fin (m + 3) =>
                    q3Real K bounds[i.1]!.1 < xn i ∧ xn i < q3Real K bounds[i.1]!.2) := heq.symm ▸ hi2
                have hlt := (Finset.mem_filter.mp hmem).2.2
                dsimp only [xn] at hlt; simp only [hne.symm, ↓reduceIte] at hlt; linarith
          have hlt := Finset.card_lt_card hsub; change strictCnt xn < strictCnt x at hlt; omega
        rcases ih xp hxp_cnt hxp_lo hxp_hi hxp_sum with ⟨lp, hlp0, hlp1, hlpx⟩
        rcases ih xn hxn_cnt hxn_lo hxn_hi hxn_sum with ⟨ln, hln0, hln1, hlnx⟩
        let α : ℝ := tn / (tp + tn)
        have hα0 : 0 ≤ α := div_nonneg (le_of_lt htn_pos) (by linarith)
        have h1mα0 : 0 ≤ 1 - α := by
          dsimp only [α]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
        refine ⟨fun t => α * lp t + (1 - α) * ln t,
          fun t => add_nonneg (mul_nonneg hα0 (hlp0 t)) (mul_nonneg h1mα0 (hln0 t)), ?_, ?_⟩
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlp1, hln1]; ring
        · intro i
          have hcomb : x i = α * xp i + (1 - α) * xn i := by
            dsimp only [xp, xn, α]
            by_cases h1' : i = i1
            · subst h1'; simp only [↓reduceIte]; field_simp [show tp + tn ≠ 0 by linarith]; ring
            · by_cases h2' : i = i2
              · subst h2'; simp only [h1', ↓reduceIte]; field_simp [show tp + tn ≠ 0 by linarith]; ring
              · simp only [h1', h2', ↓reduceIte]; field_simp [show tp + tn ≠ 0 by linarith]; ring
          rw [hcomb, hlpx i, hlnx i, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => by ring
  exact hind (m + 3) u (by exact le_trans (Finset.card_le_univ _) (by simp)) hlo hhi hsum

/-- **DAG Soundness by Strong Induction**: if all witnesses and cells pass verification, then for
every cell `cid < cells.size` and every point `u` in `cells[cid]`'s box slice, `4 * B_m(u, u) ∈ C_m`! -/
lemma inConeM_of_dag {K m : Nat} (hK : 0 < K) (heven : K % 2 = 0)
    {wits : Array JoinWit} {cells : Array CellNode}
    (hwits : ∀ wid : Fin wits.size, checkSingleWit K m (profilesList m).toArray (edgesList m) wits[wid] = true)
    (hcells : ∀ cid : Fin cells.size, checkCellNode K m wits cells cid.1 = true) :
    ∀ (cid : Nat) (hcid : cid < cells.size) (u : Fin (m + 3) → ℝ),
      (∀ i : Fin (m + 3), q3Real K cells[cid].bounds[i.1]!.1 ≤ u i) →
      (∀ i : Fin (m + 3), u i ≤ q3Real K cells[cid].bounds[i.1]!.2) →
      (∑ i : Fin (m + 3), u i = q3Real K (targetSumQ3 K m)) →
      InConeM m (polCross m u u) (polInt m u u) := by
  classical
  intro cid
  induction cid using Nat.strong_induction_on with
  | ind cid ih =>
    intro hcid u hlo hhi hsum
    have hchk := hcells ⟨cid, hcid⟩
    dsimp only [checkCellNode] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
    rcases hchk with ⟨⟨hlen, hvalid_b⟩, hkind⟩
    have hcell_eq : cells[cid]! = cells[cid] := by simp [hcid]
    rw [hcell_eq] at hlen hvalid_b hkind
    have hvalid : ∀ i : Fin (m + 3), q3Nonneg (q3Sub cells[cid].bounds[i.1]!.2 cells[cid].bounds[i.1]!.1) = true := fun i => by
      have hmem : cells[cid].bounds[i.1]! ∈ cells[cid].bounds := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact List.getElem_mem (by omega)
      exact hvalid_b _ hmem
    -- Helper: apply IH through a verified ChildRef!
    have hchild_apply : ∀ (targetB : List (Q3Int × Q3Int)) (ref : ChildRef) (y : Fin (m + 3) → ℝ),
        checkChildRef m cells cid targetB ref = true →
        (∀ i : Fin (m + 3), q3Real K targetB[i.1]!.1 ≤ y i) →
        (∀ i : Fin (m + 3), y i ≤ q3Real K targetB[i.1]!.2) →
        (∑ i : Fin (m + 3), y i = q3Real K (targetSumQ3 K m)) →
        InConeM m (polCross m y y) (polInt m y y) := by
      intro targetB ref y href hylo hyhi hysum
      dsimp only [checkChildRef] at href
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at href
      rcases href with ⟨⟨⟨hlt_cid, hp1⟩, hp2⟩, hbeq⟩
      rcases exists_perm_of_isPermList hp1 with ⟨σ₁, hσ₁⟩
      rcases exists_perm_of_isPermList hp2 with ⟨σ₂, hσ₂⟩
      let toF : Fin (m + 3) → Fin (m + 3) := fun i =>
        if h : i.1 < m then ⟨(σ₁ ⟨i.1, h⟩).1, by omega⟩
        else ⟨m + (σ₂ ⟨i.1 - m, by omega⟩).1, by omega⟩
      let invF : Fin (m + 3) → Fin (m + 3) := fun i =>
        if h : i.1 < m then ⟨(σ₁.symm ⟨i.1, h⟩).1, by omega⟩
        else ⟨m + (σ₂.symm ⟨i.1 - m, by omega⟩).1, by omega⟩
      let σ : Equiv.Perm (Fin (m + 3)) := {
        toFun := toF, invFun := invF
        left_inv := fun i => by
          dsimp only [toF, invF]; by_cases h : i.1 < m
          · simp [h]
          · have hge : ¬ (m + (σ₂ ⟨i.1 - m, by omega⟩).1 < m) := by omega
            simp only [h, hge, ↓reduceDIte]
            have hfin : (⟨m + (σ₂ ⟨i.1 - m, by omega⟩).1 - m, by omega⟩ : Fin 3) = σ₂ ⟨i.1 - m, by omega⟩ :=
              Fin.ext (Nat.add_sub_cancel_left _ _)
            apply Fin.ext; simp only [hfin, Equiv.symm_apply_apply]; omega
        right_inv := fun i => by
          dsimp only [toF, invF]; by_cases h : i.1 < m
          · simp [h]
          · have hge : ¬ (m + (σ₂.symm ⟨i.1 - m, by omega⟩).1 < m) := by omega
            simp only [h, hge, ↓reduceDIte]
            have hfin : (⟨m + (σ₂.symm ⟨i.1 - m, by omega⟩).1 - m, by omega⟩ : Fin 3) = σ₂.symm ⟨i.1 - m, by omega⟩ :=
              Fin.ext (Nat.add_sub_cancel_left _ _)
            apply Fin.ext; simp only [hfin, Equiv.apply_symm_apply]; omega
      }
      have hpres : ∀ i : Fin (m + 3), (σ i).1 < m ↔ i.1 < m := fun i => by
        change (toF i).1 < m ↔ i.1 < m
        dsimp only [toF]; split_ifs with h <;> simp [h]
      have hget_b : ∀ i : Fin (m + 3), cells[ref.cid]!.bounds[i.1]! = targetB[(σ i).1]! := fun i => by
        rw [← hbeq]; change (applyGroupPerm m ref.p1 ref.p2 targetB)[i.1]! = targetB[(toF i).1]!
        dsimp only [applyGroupPerm, toF]
        have hp1_len : ref.p1.length = m := by
          dsimp only [isPermList] at hp1; simp only [Bool.and_eq_true, beq_iff_eq] at hp1; exact hp1.1
        have hp2_len : ref.p2.length = 3 := by
          dsimp only [isPermList] at hp2; simp only [Bool.and_eq_true, beq_iff_eq] at hp2; exact hp2.1
        by_cases h : i.1 < m
        · simp only [h, ↓reduceDIte]
          have hidx : i.1 < (ref.p1.map fun k => targetB[k]!).length := by simp [hp1_len, h]
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hidx,
              List.getElem?_eq_getElem hidx, List.getElem_map]
          simp only [Option.getD_some, hσ₁ ⟨i.1, h⟩]
          congr 1; rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        · simp only [h, ↓reduceDIte]
          have hle : (ref.p1.map fun k => targetB[k]!).length ≤ i.1 := by simp [hp1_len]; omega
          have hidx2 : i.1 - (ref.p1.map fun k => targetB[k]!).length < (ref.p2.map fun j => targetB[m + j]!).length := by
            simp [hp1_len, hp2_len]; omega
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right hle,
              List.getElem?_eq_getElem hidx2, List.getElem_map]
          simp only [Option.getD_some, List.length_map, hp1_len, hσ₂ ⟨i.1 - m, by omega⟩]
          congr 2; rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have hcid_lt : ref.cid < cells.size := lt_trans hlt_cid hcid
      have hget_cell : cells[ref.cid]! = cells[ref.cid] := by simp [hcid_lt]
      have hchild_res := ih ref.cid hlt_cid hcid_lt (y ∘ σ)
        (fun i => by rw [← hget_cell, hget_b i]; exact hylo (σ i))
        (fun i => by rw [← hget_cell, hget_b i]; exact hyhi (σ i))
        (by simp only [Function.comp_apply]; rw [Equiv.sum_comp σ y, hysum])
      have hrew : InConeM m
          (fun i j => polCross m y y (σ i) (σ j))
          (fun i => polInt m y y ⟨(σ ⟨i.1, by omega⟩).1, (hpres ⟨i.1, by omega⟩).mpr i.2⟩) := by
        convert hchild_res using 1
        · ext i j; dsimp only [polCross, xOfY, Function.comp_apply]; simp only [hpres]
        · ext i; dsimp only [polInt, xOfY, Function.comp_apply]
          have hm1 : (σ ⟨i.1, by omega⟩).1 < m := (hpres ⟨i.1, by omega⟩).mpr i.2
          simp only [i.2, hm1, ↓reduceIte]
      exact inConeM_perm σ hpres (fun i j => by dsimp only [polCross]; ring) hrew
    cases hk : cells[cid].kind with
    | empty =>
      rw [hk] at hkind
      simp only [Bool.or_eq_true] at hkind
      have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      have hsum_lo : q3Val (q3ListSum (cells[cid].bounds.map Prod.fst)) ≤ (K : ℝ) * ∑ i : Fin (m + 3), u i := by
        rw [q3Val_listSum]
        have h1 : ((cells[cid].bounds.map Prod.fst).map q3Val).sum =
            ∑ i : Fin (m + 3), q3Val cells[cid].bounds[i.1]!.1 := by
          have hfin : (List.ofFn fun i : Fin (m + 3) => q3Val cells[cid].bounds[i.1]!.1).sum =
              ((cells[cid].bounds.map Prod.fst).map q3Val).sum := by
            congr 1; apply List.ext_getElem
            · simp [hlen]
            · intro k hk1 hk2
              simp only [List.getElem_ofFn, List.getElem_map]
              rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [hlen] using hk2)]; rfl
          rw [← hfin, List.sum_ofFn]
        rw [h1, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have h := hlo i; dsimp only [q3Real] at h
        exact (div_le_iff₀ hKR).mp h |>.trans_eq (mul_comm _ _)
      have hsum_hi : (K : ℝ) * ∑ i : Fin (m + 3), u i ≤ q3Val (q3ListSum (cells[cid].bounds.map Prod.snd)) := by
        rw [q3Val_listSum]
        have h1 : ((cells[cid].bounds.map Prod.snd).map q3Val).sum =
            ∑ i : Fin (m + 3), q3Val cells[cid].bounds[i.1]!.2 := by
          have hfin : (List.ofFn fun i : Fin (m + 3) => q3Val cells[cid].bounds[i.1]!.2).sum =
              ((cells[cid].bounds.map Prod.snd).map q3Val).sum := by
            congr 1; apply List.ext_getElem
            · simp [hlen]
            · intro k hk1 hk2
              simp only [List.getElem_ofFn, List.getElem_map]
              rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [hlen] using hk2)]; rfl
          rw [← hfin, List.sum_ofFn]
        rw [h1, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have h := hhi i; dsimp only [q3Real] at h
        exact (mul_comm _ _).trans_le ((le_div_iff₀ hKR).mp h)
      have hSu : (K : ℝ) * ∑ i : Fin (m + 3), u i = q3Val (targetSumQ3 K m) := by
        rw [hsum]; dsimp only [q3Real]; field_simp [ne_of_gt hKR]
      rcases hkind with hlt | hlt
      · exfalso; linarith [q3Val_lt_of_bool hlt]
      · exfalso; linarith [q3Val_lt_of_bool hlt]
    | allPairs refs =>
      rcases boxSlice_convex_hull hK heven cells[cid].bounds hlen hvalid u hlo hhi hsum with
        ⟨lam, hlam0, hlam1, hu_conv⟩
      rw [hk] at hkind; dsimp only at hkind; rw [checkListZipLen_eq] at hkind
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hkind
      rcases hkind with ⟨hlen_p, hpairs_ok⟩
      let vs := cellVertices K m cells[cid].bounds
      -- Every pair `(vs[a], vs[b])` (`a, b : Fin vs.length`) has `B(vs[a], vs[b]) ∈ C_m`!
      have hpair_cone : ∀ a b : Fin vs.length,
          InConeM m
            (polCross m (fun i => q3Real K vs[a][i.1]!) (fun i => q3Real K vs[b][i.1]!))
            (polInt m (fun i => q3Real K vs[a][i.1]!) (fun i => q3Real K vs[b][i.1]!)) := by
        have hmem_up : ∀ (L : List (List Q3Int)) (a b : Fin L.length), a.1 ≤ b.1 →
            (L[a], L[b]) ∈ upperPairs L := by
          intro L; induction L with
          | nil => intro a; exact Fin.elim0 a
          | cons x tl ihL =>
            intro a b hab
            simp only [upperPairs, List.mem_append, List.mem_map]
            cases a using Fin.cases with
            | zero =>
              left; refine ⟨(x :: tl)[b], List.getElem_mem b.2, rfl⟩
            | succ a' =>
              cases b using Fin.cases with
              | zero => simp at hab
              | succ b' =>
                right; exact ihL a' b' (by simp at hab; omega)
        have hpair_le : ∀ a b : Fin vs.length, a.1 ≤ b.1 →
            InConeM m
              (polCross m (fun i => q3Real K vs[a][i.1]!) (fun i => q3Real K vs[b][i.1]!))
              (polInt m (fun i => q3Real K vs[a][i.1]!) (fun i => q3Real K vs[b][i.1]!)) := fun a b hab => by
          have hm := hmem_up vs a b hab
          rcases List.getElem_of_mem hm with ⟨pidx, hpidx, hpget⟩
          have hlen_vs : (upperPairs vs).length = refs.length := hlen_p
          have hz_mem : ((upperPairs vs)[pidx], refs[pidx]'(by omega)) ∈ List.zip (upperPairs vs) refs := by
            have hz_lt : pidx < (List.zip (upperPairs vs) refs).length := by
              rw [List.length_zip]; omega
            have : (List.zip (upperPairs vs) refs)[pidx]'hz_lt =
                ((upperPairs vs)[pidx], refs[pidx]'(by omega)) := by simp
            rw [← this]; exact List.getElem_mem _
          have href := hpairs_ok _ hz_mem
          rw [hpget] at href
          exact inConeM_of_checkPairRef hK hwits href
        intro a b
        by_cases hab : a.1 ≤ b.1
        · exact hpair_le a b hab
        · have hba : b.1 ≤ a.1 := by omega
          have h1 := hpair_le b a hba
          convert h1 using 1
          · ext i j; exact polCross_symm m _ _ i j
          · ext i; exact polInt_symm m _ _ i
      -- Apply quadratic polarization `pol_convex_both`!
      have hpol := pol_convex_both (Finset.univ : Finset (Fin vs.length)) lam hlam1
        (fun t (i : Fin (m + 3)) => q3Real K vs[t][i.1]!)
      have hu_eq : u = fun i => ∑ t : Fin vs.length, lam t * q3Real K vs[t][i.1]! := funext hu_conv
      rw [hu_eq]
      have hcomb := InConeM.sum (Finset.univ : Finset (Fin vs.length)) _ _ fun a _ =>
        InConeM.sum (Finset.univ : Finset (Fin vs.length)) _ _ fun b _ =>
          InConeM.smul (mul_nonneg (hlam0 a) (hlam0 b)) (hpair_cone a b)
      convert hcomb using 1
      · ext i j; exact hpol.1 i j
      · ext i; exact hpol.2 i
    | cone z zzRef zvRefs children =>
      rw [hk] at hkind; dsimp only at hkind; rw [checkListZipLen_eq, checkListZipLen_eq] at hkind
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hkind
      rcases hkind with ⟨⟨⟨⟨⟨hz_len, hz_sum⟩, hz_box⟩, hzz_ref⟩, ⟨hzv_len, hzv_ok⟩⟩, ⟨hch_len, hch_ok⟩⟩
      let zR : Fin (m + 3) → ℝ := fun i => q3Real K z[i.1]!
      have hzz_cone : InConeM m (polCross m zR zR) (polInt m zR zR) :=
        inConeM_of_checkPairRef hK hwits hzz_ref
      by_cases huz : u = zR
      · rw [huz]; exact hzz_cone
      · -- Extend ray `zR + s * (u - zR)` for `s ≥ 1` until some coordinate hits a facet bound `≠ zR i`!
        let vs := cellVertices K m cells[cid].bounds
        -- First show `B(zR, y) ∈ C_m` for ANY `y` in this box slice (by `zvRefs` + affinity `pol_convex_right`)!
        have hzy_cone : ∀ y : Fin (m + 3) → ℝ,
            (∀ i, q3Real K cells[cid].bounds[i.1]!.1 ≤ y i) →
            (∀ i, y i ≤ q3Real K cells[cid].bounds[i.1]!.2) →
            (∑ i, y i = q3Real K (targetSumQ3 K m)) →
            InConeM m (polCross m zR y) (polInt m zR y) := by
          intro y hylo hyhi hysum
          rcases boxSlice_convex_hull hK heven cells[cid].bounds hlen hvalid y hylo hyhi hysum with
            ⟨ly, hly0, hly1, hy_conv⟩
          have hzv_vs : vs.length = zvRefs.length := hzv_len
          have hzv : ∀ t : Fin vs.length,
              InConeM m (polCross m zR (fun i => q3Real K vs[t][i.1]!))
                        (polInt m zR (fun i => q3Real K vs[t][i.1]!)) := fun t => by
            have ht_lt : t.1 < zvRefs.length := by omega
            have hz_lt : t.1 < (List.zip vs zvRefs).length := by rw [List.length_zip]; omega
            have hz_mem : (vs[t], zvRefs[t.1]'ht_lt) ∈ List.zip vs zvRefs := by
              have : (List.zip vs zvRefs)[t.1]'hz_lt = (vs[t], zvRefs[t.1]'ht_lt) := by simp
              rw [← this]; exact List.getElem_mem _
            exact inConeM_of_checkPairRef hK hwits (hzv_ok _ hz_mem)
          have hpol := pol_convex_right (Finset.univ : Finset (Fin vs.length)) zR ly hly1
            (fun t i => q3Real K vs[t][i.1]!)
          have hy_eq : y = fun i => ∑ t : Fin vs.length, ly t * q3Real K vs[t][i.1]! := funext hy_conv
          rw [hy_eq]
          have hcomb := InConeM.sum (Finset.univ : Finset (Fin vs.length)) _ _ fun t _ =>
            InConeM.smul (hly0 t) (hzv t)
          convert hcomb using 1
          · ext i j; exact hpol.1 i j
          · ext i; exact hpol.2 i
        -- Find the minimum ray step `s ≥ 1` where `zR i + s * (u i - zR i)` hits a facet bound!
        have hne_exists : (Finset.univ.filter (fun i : Fin (m + 3) => u i ≠ zR i)).Nonempty := by
          by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply huz; ext i; by_contra hne
          have : i ∈ Finset.univ.filter (fun i : Fin (m + 3) => u i ≠ zR i) := by simp [hne]
          rw [hempty] at this; exact Finset.notMem_empty _ this
        let stepOf (i : Fin (m + 3)) : ℝ :=
          if u i > zR i then (q3Real K cells[cid].bounds[i.1]!.2 - zR i) / (u i - zR i)
          else (zR i - q3Real K cells[cid].bounds[i.1]!.1) / (zR i - u i)
        rcases Finset.exists_min_image _ stepOf hne_exists with ⟨i_hit, hi_hit, hs_min⟩
        set s : ℝ := stepOf i_hit
        have hz_lo : ∀ i : Fin (m + 3), q3Real K cells[cid].bounds[i.1]!.1 ≤ zR i := fun i => by
          have hz_lt : i.1 < (List.zip cells[cid].bounds z).length := by
            rw [List.length_zip, hlen, hz_len, min_self]; exact i.2
          have hz_mem : (cells[cid].bounds[i.1]!, z[i.1]!) ∈ List.zip cells[cid].bounds z := by
            have : (List.zip cells[cid].bounds z)[i.1]'hz_lt =
                (cells[cid].bounds[i.1]!, z[i.1]!) := by
              simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.1 < cells[cid].bounds.length),
                List.getElem?_eq_getElem (by omega : i.1 < z.length)]
            rw [← this]; exact List.getElem_mem _
          exact q3Real_le_of_bool hK (hz_box _ hz_mem).1
        have hz_hi : ∀ i : Fin (m + 3), zR i ≤ q3Real K cells[cid].bounds[i.1]!.2 := fun i => by
          have hz_lt : i.1 < (List.zip cells[cid].bounds z).length := by
            rw [List.length_zip, hlen, hz_len, min_self]; exact i.2
          have hz_mem : (cells[cid].bounds[i.1]!, z[i.1]!) ∈ List.zip cells[cid].bounds z := by
            have : (List.zip cells[cid].bounds z)[i.1]'hz_lt =
                (cells[cid].bounds[i.1]!, z[i.1]!) := by
              simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.1 < cells[cid].bounds.length),
                List.getElem?_eq_getElem (by omega : i.1 < z.length)]
            rw [← this]; exact List.getElem_mem _
          exact q3Real_le_of_bool hK (hz_box _ hz_mem).2
        have hs_ge1 : 1 ≤ s := by
          have hne := (Finset.mem_filter.mp hi_hit).2
          dsimp only [s, stepOf]
          split_ifs with hgt
          · rw [one_le_div (by linarith)]; linarith [hhi i_hit]
          · have hlt : u i_hit < zR i_hit := lt_of_le_of_ne (le_of_not_gt hgt) hne
            rw [one_le_div (by linarith)]; linarith [hlo i_hit]
        let y : Fin (m + 3) → ℝ := fun i => zR i + s * (u i - zR i)
        have hy_lo : ∀ i : Fin (m + 3), q3Real K cells[cid].bounds[i.1]!.1 ≤ y i := fun i => by
          dsimp only [y]
          by_cases hgt : u i > zR i
          · nlinarith [hz_lo i]
          · by_cases heq : u i = zR i
            · rw [heq]; linarith [hz_lo i]
            · have hle : s ≤ stepOf i := hs_min i (by simp [heq])
              dsimp only [stepOf] at hle; simp only [hgt, ↓reduceIte] at hle
              have hpos : 0 < zR i - u i := by linarith [lt_of_le_of_ne (le_of_not_gt hgt) heq]
              have := (le_div_iff₀ hpos).mp hle; linarith
        have hy_hi : ∀ i : Fin (m + 3), y i ≤ q3Real K cells[cid].bounds[i.1]!.2 := fun i => by
          dsimp only [y]
          by_cases hgt : u i > zR i
          · have hle : s ≤ stepOf i := hs_min i (by simp [ne_of_gt hgt])
            dsimp only [stepOf] at hle; simp only [hgt, ↓reduceIte] at hle
            have := (le_div_iff₀ (by linarith : 0 < u i - zR i)).mp hle; linarith
          · nlinarith [hz_hi i]
        have hy_sum : ∑ i : Fin (m + 3), y i = q3Real K (targetSumQ3 K m) := by
          have hz_sumR : ∑ i : Fin (m + 3), zR i = q3Real K (targetSumQ3 K m) := by
            have hfold : ∀ (L : List Q3Int) (a : Q3Int), q3Val (L.foldl q3Add a) = q3Val a + (L.map q3Val).sum := by
              intro L; induction L with
              | nil => intro a; simp
              | cons e tl ihL => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ihL, q3Val_add]; ring
            have hval := congr_arg q3Val hz_sum
            dsimp only [q3ListSum] at hval
            rw [hfold, show q3Val (0, 0) = 0 by dsimp only [q3Val]; norm_num, zero_add] at hval
            dsimp only [zR, q3Real]
            rw [← Finset.sum_div, ← hval]; congr 1
            have hfin : (List.ofFn fun i : Fin (m + 3) => q3Val z[i.1]!).sum = (z.map q3Val).sum := by
              congr 1; apply List.ext_getElem
              · simp [hz_len]
              · intro k hk1 hk2
                simp only [List.getElem_ofFn, List.getElem_map]
                have hk_z : k < z.length := by simpa using hk2
                rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk_z]; rfl
            rw [← hfin, List.sum_ofFn]
          dsimp only [y]
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum, hz_sumR]
          ring
        -- Identify the facet hit by `y` at coordinate `i_hit` and apply `hchild_apply`!
        let t_hit : Q3Int := if u i_hit > zR i_hit then cells[cid].bounds[i_hit.1]!.2 else cells[cid].bounds[i_hit.1]!.1
        have hy_hit : y i_hit = q3Real K t_hit := by
          have hne := (Finset.mem_filter.mp hi_hit).2
          dsimp only [y, s, stepOf, t_hit]
          split_ifs with hgt
          · have hpos : u i_hit - zR i_hit ≠ 0 := by linarith
            rw [div_mul_cancel₀ _ hpos]; ring
          · have hpos : zR i_hit - u i_hit ≠ 0 := by linarith [lt_of_le_of_ne (le_of_not_gt hgt) hne]
            have : (zR i_hit - q3Real K cells[cid].bounds[i_hit.1]!.1) / (zR i_hit - u i_hit) * (u i_hit - zR i_hit) =
                -(zR i_hit - q3Real K cells[cid].bounds[i_hit.1]!.1) := by field_simp [hpos]; ring
            linarith
        have hb_ne : cells[cid].bounds[i_hit.1]!.1 ≠ cells[cid].bounds[i_hit.1]!.2 := by
          intro heq
          have hne := (Finset.mem_filter.mp hi_hit).2
          have h1 := hlo i_hit; have h2 := hhi i_hit; have h3 := hz_lo i_hit; have h4 := hz_hi i_hit
          rw [heq] at h1 h3; exact hne (by linarith)
        have ht_ne_z : t_hit ≠ z[i_hit.1]! := by
          intro heq
          have hne := (Finset.mem_filter.mp hi_hit).2
          dsimp only [t_hit] at heq
          split_ifs at heq with hgt
          · have h1 := hhi i_hit; dsimp only [zR] at hgt; rw [← heq] at hgt; linarith
          · have h1 := hlo i_hit; have hlt : u i_hit < zR i_hit := lt_of_le_of_ne (le_of_not_gt hgt) hne
            dsimp only [zR] at hlt; rw [← heq] at hlt; linarith
        let facets := (List.range (m + 3)).flatMap fun i =>
          if cells[cid].bounds[i]!.1 = cells[cid].bounds[i]!.2 then []
          else ([cells[cid].bounds[i]!.1, cells[cid].bounds[i]!.2].filter (fun t => t != z[i]!)).map
            fun t => cells[cid].bounds.set i (t, t)
        have hfac_mem : cells[cid].bounds.set i_hit.1 (t_hit, t_hit) ∈ facets := by
          dsimp only [facets]
          simp only [List.mem_flatMap, List.mem_range]
          refine ⟨i_hit.1, i_hit.2, ?_⟩
          simp only [hb_ne, ↓reduceIte, List.mem_map, List.mem_filter,
            List.mem_cons, List.not_mem_nil, or_false, bne_iff_ne]
          refine ⟨t_hit, ⟨?_, ht_ne_z⟩, rfl⟩
          dsimp only [t_hit]; split_ifs <;> simp
        rcases List.getElem_of_mem hfac_mem with ⟨fidx, hfidx, hfget⟩
        have hch_f : facets.length = children.length := hch_len
        have hf_lt : fidx < children.length := by omega
        have hz_lt : fidx < (List.zip facets children).length := by rw [List.length_zip]; omega
        have hch_mem : (facets[fidx], children[fidx]'hf_lt) ∈ List.zip facets children := by
          have : (List.zip facets children)[fidx]'hz_lt = (facets[fidx], children[fidx]'hf_lt) := by simp
          rw [← this]; exact List.getElem_mem _
        have hcref := hch_ok _ hch_mem
        rw [hfget] at hcref
        have hyy_cone : InConeM m (polCross m y y) (polInt m y y) := by
          refine hchild_apply (cells[cid].bounds.set i_hit.1 (t_hit, t_hit)) _ y hcref ?_ ?_ hy_sum
          · intro i
            have hidx : i.1 < (cells[cid].bounds.set i_hit.1 (t_hit, t_hit)).length := by simp [hlen, i.2]
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
            simp only [Option.getD_some]
            by_cases hi : i = i_hit
            · subst hi; rw [List.getElem_set_self (by omega)]; exact le_of_eq hy_hit.symm
            · rw [List.getElem_set_ne (Ne.symm (Fin.val_ne_of_ne hi))]
              have := hy_lo i
              rwa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
          · intro i
            have hidx : i.1 < (cells[cid].bounds.set i_hit.1 (t_hit, t_hit)).length := by simp [hlen, i.2]
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
            simp only [Option.getD_some]
            by_cases hi : i = i_hit
            · subst hi; rw [List.getElem_set_self (by omega)]; exact le_of_eq hy_hit
            · rw [List.getElem_set_ne (Ne.symm (Fin.val_ne_of_ne hi))]
              have := hy_hi i
              rwa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
        -- Finally `u = (1 - 1/s) zR + (1/s) y`!
        let t : ℝ := 1 / s
        have ht0 : 0 ≤ t := by dsimp only [t]; positivity
        have ht1 : t ≤ 1 := by dsimp only [t]; exact div_le_one_of_le₀ hs_ge1 (by linarith)
        have hseg := inConeM_of_segment ht0 ht1 hzz_cone (hzy_cone y hy_lo hy_hi hy_sum) hyy_cone
        have hu_seg : (fun k => (1 - t) * zR k + t * y k) = u := by
          ext k; dsimp only [t, y]; field_simp [show s ≠ 0 by linarith]; ring
        rwa [hu_seg] at hseg
    | halve coord left right =>
      rw [hk] at hkind; dsimp only at hkind
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hkind
      rcases hkind with ⟨hcoord, ⟨⟨_, hev1⟩, hev2⟩, hleft, hright⟩
      let b := cells[cid].bounds[coord]!
      let mid : Q3Int := ((b.1.1 + b.2.1) / 2, (b.1.2 + b.2.2) / 2)
      by_cases hle_mid : u ⟨coord, hcoord⟩ ≤ q3Real K mid
      · refine hchild_apply (cells[cid].bounds.set coord (b.1, mid)) left u hleft ?_ ?_ hsum
        · intro i
          have hidx : i.1 < (cells[cid].bounds.set coord (b.1, mid)).length := by simp [hlen, i.2]
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
          simp only [Option.getD_some]
          by_cases hi : i.1 = coord
          · simp only [hi, List.getElem_set_self]
            have := hlo ⟨coord, hcoord⟩; exact (show u ⟨coord, hcoord⟩ = u i by congr 1; exact Fin.ext hi.symm) ▸ this
          · rw [List.getElem_set_ne (Ne.symm hi)]
            have := hlo i
            rwa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
        · intro i
          have hidx : i.1 < (cells[cid].bounds.set coord (b.1, mid)).length := by simp [hlen, i.2]
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
          simp only [Option.getD_some]
          by_cases hi : i.1 = coord
          · simp only [hi, List.getElem_set_self]
            exact (show u ⟨coord, hcoord⟩ = u i by congr 1; exact Fin.ext hi.symm) ▸ hle_mid
          · rw [List.getElem_set_ne (Ne.symm hi)]
            have := hhi i
            rwa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
      · refine hchild_apply (cells[cid].bounds.set coord (mid, b.2)) right u hright ?_ ?_ hsum
        · intro i
          have hidx : i.1 < (cells[cid].bounds.set coord (mid, b.2)).length := by simp [hlen, i.2]
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
          simp only [Option.getD_some]
          by_cases hi : i.1 = coord
          · simp only [hi, List.getElem_set_self]
            exact (show u ⟨coord, hcoord⟩ = u i by congr 1; exact Fin.ext hi.symm) ▸ le_of_not_ge hle_mid
          · rw [List.getElem_set_ne (Ne.symm hi)]
            have := hlo i
            rwa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
        · intro i
          have hidx : i.1 < (cells[cid].bounds.set coord (mid, b.2)).length := by simp [hlen, i.2]
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
          simp only [Option.getD_some]
          by_cases hi : i.1 = coord
          · simp only [hi, List.getElem_set_self]
            have := hhi ⟨coord, hcoord⟩; exact (show u ⟨coord, hcoord⟩ = u i by congr 1; exact Fin.ext hi.symm) ▸ this
          · rw [List.getElem_set_ne (Ne.symm hi)]
            have := hhi i
            rwa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this

/-- Soundness for any verified case `(K, m, wits, cells, initRefs)`: EVERY `y : Fin (m + 3) → ℝ`
with `0 ≤ y i ≤ 1` and `∑ y i = (5/2 - m) + (3/2)√3` satisfies `b_m(y) ∈ C_m`! -/
private lemma continuum_case_of_verified {K m : Nat} (hK : 0 < K) (heven : K % 2 = 0)
    {wits : Array JoinWit} {cells : Array CellNode} {initRefs : List ChildRef}
    (hwits : ∀ wid : Fin wits.size, checkSingleWit K m (profilesList m).toArray (edgesList m) wits[wid] = true)
    (hinit : checkAllCellsAndInit K m wits cells initRefs = true)
    (y : Fin (m + 3) → ℝ) (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ 1)
    (hysum : ∑ i : Fin (m + 3), y i = ((5 : ℝ) / 2 - (m : ℝ)) + (3 : ℝ) / 2 * Real.sqrt 3) :
    InConeM m
      (fun i j => xOfY m y i * xOfY m y j)
      (fun i => xOfY m y ⟨i.1, by omega⟩ * y ⟨i.1, by omega⟩ / 2) := by
  classical
  dsimp only [checkAllCellsAndInit, checkCellsSlice, checkInitRefs] at hinit
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Nat.sub_zero, Nat.zero_add] at hinit
  rcases hinit with ⟨hcells_ok, hinit_len, hinit_ok⟩
  have hcells : ∀ cid : Fin cells.size, checkCellNode K m wits cells cid.1 = true := fun cid =>
    hcells_ok cid.1 (List.mem_range.mpr cid.2)
  -- Sort the first `m` coordinates so those `< √3/2` come first and those `≥ √3/2` come last!
  let s3h : ℝ := Real.sqrt 3 / 2
  let S_hi : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => s3h ≤ y ⟨i.1, by omega⟩)
  let j : Nat := S_hi.card
  have hj_le : j ≤ m := by
    calc j ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := Fintype.card_fin m
  -- Build a permutation `π₁ : Equiv.Perm (Fin m)` putting `S_hiᶜ` on `0..(m-j-1)` and `S_hi` on `(m-j)..(m-1)`!
  have hπ₁_ex : ∃ π₁ : Equiv.Perm (Fin m), ∀ i : Fin m, (m - j ≤ i.1 ↔ π₁ i ∈ S_hi) := by
    let S_lo := Finset.univ \ S_hi
    have hcard_lo : S_lo.card = m - j := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    let e_lo : Fin (m - j) ≃ {x : Fin m // x ∈ S_lo} :=
      (Fintype.equivFinOfCardEq (by simp [hcard_lo])).symm
    let e_hi : Fin j ≃ {x : Fin m // x ∈ S_hi} :=
      (Fintype.equivFinOfCardEq (by simp [j])).symm
    let f : Fin m → Fin m := fun i =>
      if h : i.1 < m - j then (e_lo ⟨i.1, h⟩).1 else (e_hi ⟨i.1 - (m - j), by omega⟩).1
    have hf_inj : Function.Injective f := by
      intro a b hab
      dsimp only [f] at hab
      split_ifs at hab with ha hb hb
      · have h1 := e_lo.injective (Subtype.ext hab)
        exact Fin.ext (congr_arg (Fin.val : Fin (m - j) → Nat) h1)
      · exfalso
        have hlo_m := (e_lo ⟨a.1, ha⟩).2
        have hhi_m := (e_hi ⟨b.1 - (m - j), by omega⟩).2
        rw [hab] at hlo_m
        exact (Finset.mem_sdiff.mp hlo_m).2 hhi_m
      · exfalso
        have hhi_m := (e_hi ⟨a.1 - (m - j), by omega⟩).2
        have hlo_m := (e_lo ⟨b.1, hb⟩).2
        rw [hab] at hhi_m
        exact (Finset.mem_sdiff.mp hlo_m).2 hhi_m
      · have h1 := e_hi.injective (Subtype.ext hab)
        have hv : a.1 - (m - j) = b.1 - (m - j) := congr_arg Fin.val h1
        exact Fin.ext (by omega)
    refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩), fun i => ?_⟩
    show m - j ≤ i.1 ↔ f i ∈ S_hi
    dsimp only [f]
    split_ifs with h
    · constructor
      · intro hge; omega
      · intro hm; exact absurd hm (Finset.mem_sdiff.mp (e_lo ⟨i.1, h⟩).2).2
    · constructor
      · intro _; exact (e_hi ⟨i.1 - (m - j), by omega⟩).2
      · intro _; omega
  rcases hπ₁_ex with ⟨π₁, hπ₁⟩
  -- Extend `π₁` to `Fin (m + 3)` fixing `{m, m+1, m+2}`
  let π : Equiv.Perm (Fin (m + 3)) := {
    toFun := fun i => if h : i.1 < m then ⟨(π₁ ⟨i.1, h⟩).1, by omega⟩ else i
    invFun := fun i => if h : i.1 < m then ⟨(π₁.symm ⟨i.1, h⟩).1, by omega⟩ else i
    left_inv := fun i => by by_cases h : i.1 < m <;> simp [h]
    right_inv := fun i => by by_cases h : i.1 < m <;> simp [h]
  }
  have hπ_pres : ∀ i : Fin (m + 3), (π i).1 < m ↔ i.1 < m := fun i => by
    change (if h : i.1 < m then (⟨(π₁ ⟨i.1, h⟩).1, _⟩ : Fin (m + 3)) else i).1 < m ↔ i.1 < m
    split_ifs with h <;> simp [h]
  -- Look up the `j`-th initial box ref!
  let zero : Q3Int := (0, 0)
  let one : Q3Int := ((K : Int), 0)
  let cut : Q3Int := (0, ((K / 2 : Nat) : Int))
  let initBoxes := (List.range (m + 1)).map fun j' =>
    List.replicate (m - j') (zero, cut) ++ List.replicate j' (cut, one) ++ List.replicate 3 (zero, one)
  have hj_lt : j < initBoxes.length := by simp [initBoxes]; omega
  have hj_lt_refs : j < initRefs.length := by rw [← hinit_len]; exact hj_lt
  have hzip_mem : (initBoxes[j], initRefs[j]'hj_lt_refs) ∈ List.zip initBoxes initRefs := by
    have : (List.zip initBoxes initRefs)[j]'(by simp [hj_lt, hj_lt_refs]) = (initBoxes[j], initRefs[j]'hj_lt_refs) := by simp
    rw [← this]; exact List.getElem_mem _
  have href := hinit_ok _ hzip_mem
  rcases href with ⟨⟨⟨hcid_lt_b, hp1⟩, hp2⟩, hbeq⟩
  have hcid_lt : (initRefs[j]'hj_lt_refs).cid < cells.size := decide_eq_true_eq.mp hcid_lt_b
  rcases exists_perm_of_isPermList hp1 with ⟨σ₁, hσ₁⟩
  rcases exists_perm_of_isPermList hp2 with ⟨σ₂, hσ₂⟩
  let toF : Fin (m + 3) → Fin (m + 3) := fun i =>
    if h : i.1 < m then ⟨(σ₁ ⟨i.1, h⟩).1, by omega⟩
    else ⟨m + (σ₂ ⟨i.1 - m, by omega⟩).1, by omega⟩
  let invF : Fin (m + 3) → Fin (m + 3) := fun i =>
    if h : i.1 < m then ⟨(σ₁.symm ⟨i.1, h⟩).1, by omega⟩
    else ⟨m + (σ₂.symm ⟨i.1 - m, by omega⟩).1, by omega⟩
  let σ : Equiv.Perm (Fin (m + 3)) := {
    toFun := toF, invFun := invF
    left_inv := fun i => by
      dsimp only [toF, invF]; by_cases h : i.1 < m
      · simp [h]
      · have hge : ¬ (m + (σ₂ ⟨i.1 - m, by omega⟩).1 < m) := by omega
        simp only [h, hge, ↓reduceDIte]
        have hfin : (⟨m + (σ₂ ⟨i.1 - m, by omega⟩).1 - m, by omega⟩ : Fin 3) = σ₂ ⟨i.1 - m, by omega⟩ :=
          Fin.ext (Nat.add_sub_cancel_left _ _)
        apply Fin.ext; simp only [hfin, Equiv.symm_apply_apply]; omega
    right_inv := fun i => by
      dsimp only [toF, invF]; by_cases h : i.1 < m
      · simp [h]
      · have hge : ¬ (m + (σ₂.symm ⟨i.1 - m, by omega⟩).1 < m) := by omega
        simp only [h, hge, ↓reduceDIte]
        have hfin : (⟨m + (σ₂.symm ⟨i.1 - m, by omega⟩).1 - m, by omega⟩ : Fin 3) = σ₂.symm ⟨i.1 - m, by omega⟩ :=
          Fin.ext (Nat.add_sub_cancel_left _ _)
        apply Fin.ext; simp only [hfin, Equiv.apply_symm_apply]; omega
  }
  have hσ_pres : ∀ i : Fin (m + 3), (σ i).1 < m ↔ i.1 < m := fun i => by
    change (toF i).1 < m ↔ i.1 < m
    dsimp only [toF]; split_ifs with h <;> simp [h]
  -- Apply `inConeM_of_dag` to `u = y ∘ π ∘ σ`!
  let yπ : Fin (m + 3) → ℝ := y ∘ π
  have hK2 : (((K : Int) / 2 : Int) : ℝ) = (K : ℝ) / 2 := by
    have : (2 : Int) * ((K : Int) / 2) = (K : Int) := by omega
    have h2 : (2 : ℝ) * (((K : Int) / 2 : Int) : ℝ) = (K : ℝ) := by exact_mod_cast this
    linarith
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hq_zero : q3Real K zero = 0 := by dsimp only [q3Real, q3Val, zero]; norm_num
  have hq_one : q3Real K one = 1 := by dsimp only [q3Real, q3Val, one]; push_cast; field_simp [ne_of_gt hKR]; ring
  have hq_cut : q3Real K cut = s3h := by
    dsimp only [q3Real, q3Val, cut, s3h]; push_cast; rw [hK2]; field_simp [ne_of_gt hKR]; ring
  have hq_sum : q3Real K (targetSumQ3 K m) = ((5 : ℝ) / 2 - (m : ℝ)) + (3 : ℝ) / 2 * Real.sqrt 3 := by
    dsimp only [q3Real, q3Val, targetSumQ3]; push_cast; rw [hK2]; field_simp [ne_of_gt hKR]
  have hyπ_in : ∀ i : Fin (m + 3),
      q3Real K initBoxes[j][i.1]!.1 ≤ yπ i ∧ yπ i ≤ q3Real K initBoxes[j][i.1]!.2 := by
    intro i
    have hget_ib : initBoxes[j][i.1]! =
        if i.1 < m - j then (zero, cut) else if i.1 < m then (cut, one) else (zero, one) := by
      dsimp only [initBoxes]
      simp only [List.getElem_map, List.getElem_range]
      have hlen1 : (List.replicate (m - j) (zero, cut)).length = m - j := List.length_replicate
      have hlen2 : (List.replicate (m - j) (zero, cut) ++ List.replicate j (cut, one)).length = m := by
        simp; omega
      rw [List.getElem!_eq_getElem?_getD]
      by_cases h1 : i.1 < m - j
      · simp only [h1, ↓reduceIte]
        rw [List.getElem?_append_left (by omega : i.1 < (List.replicate (m - j) (zero, cut) ++ List.replicate j (cut, one)).length),
            List.getElem?_append_left (by omega : i.1 < (List.replicate (m - j) (zero, cut)).length),
            List.getElem?_replicate]; simp [h1]
      · by_cases h2 : i.1 < m
        · simp only [h1, h2, ↓reduceIte]
          rw [List.getElem?_append_left (by omega : i.1 < (List.replicate (m - j) (zero, cut) ++ List.replicate j (cut, one)).length),
              List.getElem?_append_right (by omega : (List.replicate (m - j) (zero, cut)).length ≤ i.1),
              hlen1, List.getElem?_replicate]; simp [show i.1 - (m - j) < j by omega]
        · simp only [h1, h2, ↓reduceIte]
          rw [List.getElem?_append_right (by omega : (List.replicate (m - j) (zero, cut) ++ List.replicate j (cut, one)).length ≤ i.1),
              hlen2, List.getElem?_replicate]; simp [show i.1 - m < 3 by omega]
    rw [hget_ib]
    by_cases h1 : i.1 < m - j
    · simp only [h1, ↓reduceIte, hq_zero, hq_cut]
      have hm : i.1 < m := by omega
      have hnot : ¬ (π₁ ⟨i.1, hm⟩ ∈ S_hi) := by
        intro hm'; have hge := (hπ₁ ⟨i.1, hm⟩).mpr hm'; change m - j ≤ i.1 at hge; omega
      simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      exact ⟨hy0 _, le_of_lt (by simpa [yπ, π, hm] using hnot)⟩
    · by_cases h2 : i.1 < m
      · simp only [h1, h2, ↓reduceIte, hq_cut, hq_one]
        have hge : m - j ≤ i.1 := by omega
        have hin : π₁ ⟨i.1, h2⟩ ∈ S_hi := (hπ₁ ⟨i.1, h2⟩).mp hge
        simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hin
        exact ⟨by simpa [yπ, π, h2] using hin, hy1 _⟩
      · simp only [h1, h2, ↓reduceIte, hq_zero, hq_one]
        exact ⟨hy0 _, hy1 _⟩
  have hget_b : ∀ i : Fin (m + 3), cells[(initRefs[j]'hj_lt_refs).cid].bounds[i.1]! = initBoxes[j][(σ i).1]! := fun i => by
    have hget_c : cells[(initRefs[j]'hj_lt_refs).cid]! = cells[(initRefs[j]'hj_lt_refs).cid] := by
      simp [hcid_lt]
    rw [← hget_c, ← hbeq]; change (applyGroupPerm m (initRefs[j]'hj_lt_refs).p1 (initRefs[j]'hj_lt_refs).p2 initBoxes[j])[i.1]! = initBoxes[j][(toF i).1]!
    dsimp only [applyGroupPerm, toF]
    have hp1_len : (initRefs[j]'hj_lt_refs).p1.length = m := by
      dsimp only [isPermList] at hp1; simp only [Bool.and_eq_true, beq_iff_eq] at hp1; exact hp1.1
    have hp2_len : (initRefs[j]'hj_lt_refs).p2.length = 3 := by
      dsimp only [isPermList] at hp2; simp only [Bool.and_eq_true, beq_iff_eq] at hp2; exact hp2.1
    by_cases h : i.1 < m
    · simp only [h, ↓reduceDIte]
      have hidx : i.1 < ((initRefs[j]'hj_lt_refs).p1.map fun k => initBoxes[j][k]!).length := by simp [hp1_len, h]
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hidx,
          List.getElem?_eq_getElem hidx, List.getElem_map]
      simp only [Option.getD_some, hσ₁ ⟨i.1, h⟩]
      congr 1; rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    · simp only [h, ↓reduceDIte]
      have hle : ((initRefs[j]'hj_lt_refs).p1.map fun k => initBoxes[j][k]!).length ≤ i.1 := by simp [hp1_len]; omega
      have hidx2 : i.1 - ((initRefs[j]'hj_lt_refs).p1.map fun k => initBoxes[j][k]!).length <
          ((initRefs[j]'hj_lt_refs).p2.map fun k => initBoxes[j][m + k]!).length := by
        simp [hp1_len, hp2_len]; omega
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right hle,
          List.getElem?_eq_getElem hidx2, List.getElem_map]
      simp only [Option.getD_some, List.length_map, hp1_len, hσ₂ ⟨i.1 - m, by omega⟩]
      congr 2; rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hdag := inConeM_of_dag hK heven hwits hcells (initRefs[j]'hj_lt_refs).cid hcid_lt (yπ ∘ σ)
    (fun i => by rw [hget_b i]; exact (hyπ_in (σ i)).1)
    (fun i => by rw [hget_b i]; exact (hyπ_in (σ i)).2)
    (by simp only [Function.comp_apply, yπ]; rw [Equiv.sum_comp σ (fun x => y (π x)), Equiv.sum_comp π y, hysum, hq_sum])
  -- Pull back through `π * σ` and divide by 4!
  let τ : Equiv.Perm (Fin (m + 3)) := π * σ
  have hτ_pres : ∀ i : Fin (m + 3), (τ i).1 < m ↔ i.1 < m := fun i => by
    dsimp only [τ, Equiv.Perm.coe_mul, Function.comp_apply]; rw [hπ_pres, hσ_pres]
  have hrew : InConeM m
      (fun i j => polCross m y y (τ i) (τ j))
      (fun i => polInt m y y ⟨(τ ⟨i.1, by omega⟩).1, (hτ_pres ⟨i.1, by omega⟩).mpr i.2⟩) := by
    convert hdag using 1
    · ext i j; dsimp only [polCross, xOfY, yπ, τ, Equiv.Perm.coe_mul, Function.comp_apply]
      simp only [hπ_pres, hσ_pres]
    · ext i; dsimp only [polInt, xOfY, yπ, τ, Equiv.Perm.coe_mul, Function.comp_apply]
      have hm1 : (π (σ ⟨i.1, by omega⟩)).1 < m := (hτ_pres ⟨i.1, by omega⟩).mpr i.2
      simp only [i.2, hm1, ↓reduceIte]
  have hpol_y := inConeM_perm τ hτ_pres (fun i j => by dsimp only [polCross]; ring) hrew
  have hdiv4 := InConeM.smul (t := (1 / 4 : ℝ)) (by norm_num) hpol_y
  convert hdiv4 using 1
  · ext i j; rw [(pol_diag m y).1]; ring
  · ext i; rw [(pol_diag m y).2]; ring

/-- **Unified Continuum Theorem for all $m \in \{2, 3, 4, 5\}$**: every point $y \in [0, 1]^{m+3}$
with $\sum y_i = (5/2 - m) + \frac{3}{2}\sqrt{3}$ has its quadratic demand $b_m(y)$ in $\mathcal{C}_m$. -/
theorem continuum_join_cone_mem (m : Nat) (hm2 : 2 ≤ m) (hm5 : m ≤ 5)
    (y : Fin (m + 3) → ℝ) (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ 1)
    (hysum : ∑ i : Fin (m + 3), y i = ((5 : ℝ) / 2 - (m : ℝ)) + (3 : ℝ) / 2 * Real.sqrt 3) :
    InConeM m
      (fun i j => xOfY m y i * xOfY m y j)
      (fun i => xOfY m y ⟨i.1, by omega⟩ * y ⟨i.1, by omega⟩ / 2) := by
  have hslice : ∀ {K m' : Nat} {wits : Array JoinWit} {lo hi : Nat} (hhi : hi ≤ wits.size),
      checkWitsSlice K m' wits lo hi = true →
      ∀ wid : Fin wits.size, lo ≤ wid.1 → wid.1 < hi →
        checkSingleWit K m' (profilesList m').toArray (edgesList m') wits[wid] = true := by
    intro K m' wits lo hi hhi hchk wid hlo hlt
    dsimp only [checkWitsSlice] at hchk
    rw [List.all_eq_true] at hchk
    have hd := hchk (wid.1 - lo) (List.mem_range.mpr (by omega))
    have hidx : lo + (wid.1 - lo) = wid.1 := by omega
    have hget : wits[lo + (wid.1 - lo)]! = wits[wid] := by
      simp [hidx]
    rwa [hget] at hd
  have hcells_slice : ∀ {K m' : Nat} {wits : Array JoinWit} {cells : Array CellNode} {lo hi : Nat},
      checkCellsSlice K m' wits cells lo hi = true →
      ∀ cid : Fin cells.size, lo ≤ cid.1 → cid.1 < hi →
        checkCellNode K m' wits cells cid.1 = true := by
    intro K m' wits cells lo hi hchk cid hlo hlt
    dsimp only [checkCellsSlice] at hchk
    rw [List.all_eq_true] at hchk
    have hd := hchk (cid.1 - lo) (List.mem_range.mpr (by omega))
    have hidx : lo + (cid.1 - lo) = cid.1 := by omega
    rwa [hidx] at hd
  have hall_from_slices : ∀ {K m' : Nat} {wits : Array JoinWit} {cells : Array CellNode} {initRefs : List ChildRef},
      (∀ cid : Fin cells.size, checkCellNode K m' wits cells cid.1 = true) →
      checkInitRefs K m' cells initRefs = true →
      checkAllCellsAndInit K m' wits cells initRefs = true := by
    intro K m' wits cells initRefs hcells hinit
    dsimp only [checkAllCellsAndInit, checkCellsSlice]
    rw [Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun d hd => ?_, hinit⟩
    rw [List.mem_range] at hd
    simpa using hcells ⟨d, by omega⟩
  have hm_cases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl
  · have hsz : witsM2.size = 232 := by decide +kernel
    exact continuum_case_of_verified (by decide) (by decide) (fun wid => by
      by_cases hlt : wid.1 < 120
      · exact hslice (by omega) witsM2_ok_0 wid (by omega) hlt
      · exact hslice (by omega) witsM2_ok_1 wid (by omega) (by omega)) cellsM2_ok y hy0 hy1 hysum
  · have hsz : witsM3.size = 499 := by decide +kernel
    have hcsz : cellsM3.size = 224 := by decide +kernel
    have hcells3 : checkAllCellsAndInit scaleM3 3 witsM3 cellsM3 initRefsM3 = true :=
      hall_from_slices (fun cid => by
        by_cases h1 : cid.1 < 60; · exact hcells_slice cellsM3_ok_0 cid (by omega) h1
        · by_cases h2 : cid.1 < 120; · exact hcells_slice cellsM3_ok_1 cid (by omega) h2
          · by_cases h3 : cid.1 < 180; · exact hcells_slice cellsM3_ok_2 cid (by omega) h3
            · exact hcells_slice cellsM3_ok_3 cid (by omega) (by omega)) initM3_ok
    exact continuum_case_of_verified (by decide) (by decide) (fun wid => by
      by_cases h1 : wid.1 < 100; · exact hslice (by omega) witsM3_ok_0 wid (by omega) h1
      · by_cases h2 : wid.1 < 200; · exact hslice (by omega) witsM3_ok_1 wid (by omega) h2
        · by_cases h3 : wid.1 < 300; · exact hslice (by omega) witsM3_ok_2 wid (by omega) h3
          · by_cases h4 : wid.1 < 400; · exact hslice (by omega) witsM3_ok_3 wid (by omega) h4
            · exact hslice (by omega) witsM3_ok_4 wid (by omega) (by omega)) hcells3 y hy0 hy1 hysum
  · have hsz : witsM4.size = 180 := by decide +kernel
    have hcsz : cellsM4.size = 79 := by decide +kernel
    have hcells4 : checkAllCellsAndInit scaleM4 4 witsM4 cellsM4 initRefsM4 = true :=
      hall_from_slices (fun cid => by
        by_cases h1 : cid.1 < 40; · exact hcells_slice cellsM4_ok_0 cid (by omega) h1
        · exact hcells_slice cellsM4_ok_1 cid (by omega) (by omega)) initM4_ok
    exact continuum_case_of_verified (by decide) (by decide) (fun wid => by
      by_cases hlt : wid.1 < 90
      · exact hslice (by omega) witsM4_ok_0 wid (by omega) hlt
      · exact hslice (by omega) witsM4_ok_1 wid (by omega) (by omega)) hcells4 y hy0 hy1 hysum
  · have hsz : witsM5.size = 5 := by decide +kernel
    exact continuum_case_of_verified (by decide) (by decide) (fun wid =>
      hslice (by omega) witsM5_ok_0 wid (by omega) (by omega)) cellsM5_ok y hy0 hy1 hysum

end ContinuumCone

end FractionalCliqueDecomp
