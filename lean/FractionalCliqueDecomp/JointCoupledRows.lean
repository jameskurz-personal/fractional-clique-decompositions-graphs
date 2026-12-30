module

public import FractionalCliqueDecomp.Basic
public import FractionalCliqueDecomp.TriangleBase
public import FractionalCliqueDecomp.JointCoupledStep
public import FractionalCliqueDecomp.MainTheorems

/-!
# Upgraded Coupled General-$r$ Rows, Bridge Rows, Infinite Tails, and Headline Bounds

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module verifies in the Lean 4 kernel (`decide` and `norm_num`, ZERO `native_decide`,
ZERO `sorry`, ZERO custom axioms) all 42 coupled Bernstein rows ($r = 4, \dots, 24$ for both
the Delcourt--Postle base $1/4$ and the self-contained base $43/200$), the 4 bridge rows
($r = 25, \dots, 28$), and the upgraded infinite tail certificates, yielding:

1. **Delcourt--Postle-Conditional Branch** (explicit hypothesis `UnweightedThreshold 3 (1 / 4)`, ZERO axioms):
   - `upgraded_conditional_k4_bound`: $\delta_{K_4}^* \le 0.863500$ (`P_prop 4 (136500 / 1000000)`).
   - `upgraded_conditional_k5_bound`: $\delta_{K_5}^* \le 0.901917$ (`P_prop 5 (98083 / 1000000)`).
   - `upgraded_conditional_delta_kr_bound`: $\delta_{K_r}^* \le 1 - 0.436 / r$ for ALL $r \ge 4$.
2. **Self-Contained Branch** (zero external hypotheses):
   - `upgraded_self_contained_k4_bound`: $\delta_{K_4}^* \le 0.873960$ (`P_prop 4 (126040 / 1000000)`).
   - `upgraded_self_contained_k5_bound`: $\delta_{K_5}^* \le 0.907331$ (`P_prop 5 (92669 / 1000000)`).
   - `upgraded_self_contained_delta_kr_bound`: $\delta_{K_r}^* \le 1 - 0.428 / r$ for ALL $r \ge 4$.
-/

@[expose] public section

namespace FractionalCliqueDecomp

/-! ### 1. Upgraded Self-Contained Coupled Branch (Base `43 / 200`, ZERO External Hypotheses) -/

section UpgradedSelfContainedBranch

private lemma usc_row_4 : P_prop 4 ((126040 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 4) (β := 43/200) (d := 126040/1000000) (z := 50161/1000000)
    (L := 16120/100000) (lam := 629/1000) (kap := 677/10000) (by decide +kernel) (by simpa using self_contained_triangle_base)

private lemma usc_row_5 : P_prop 5 ((92669 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 5) (β := 126040/1000000) (d := 92669/1000000) (z := 18591/1000000)
    (L := 10423/100000) (lam := 480/1000) (kap := 390/10000) (by decide +kernel) usc_row_4

private lemma usc_row_6 : P_prop 6 ((74313 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 6) (β := 92669/1000000) (d := 74313/1000000) (z := 11574/1000000)
    (L := 8036/100000) (lam := 444/1000) (kap := 260/10000) (by decide +kernel) usc_row_5

private lemma usc_row_7 : P_prop 7 ((62449 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 7) (β := 74313/1000000) (d := 62449/1000000) (z := 8584/1000000)
    (L := 6625/100000) (lam := 431/1000) (kap := 200/10000) (by decide +kernel) usc_row_6

private lemma usc_row_8 : P_prop 8 ((54067 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 8) (β := 62449/1000000) (d := 54067/1000000) (z := 6924/1000000)
    (L := 5671/100000) (lam := 425/1000) (kap := 161/10000) (by decide +kernel) usc_row_7

private lemma usc_row_9 : P_prop 9 ((47784 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 9) (β := 54067/1000000) (d := 47784/1000000) (z := 5859/1000000)
    (L := 4974/100000) (lam := 422/1000) (kap := 135/10000) (by decide +kernel) usc_row_8

private lemma usc_row_10 : P_prop 10 ((42877 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 10) (β := 47784/1000000) (d := 42877/1000000) (z := 5111/1000000)
    (L := 4439/100000) (lam := 421/1000) (kap := 117/10000) (by decide +kernel) usc_row_9

private lemma usc_row_11 : P_prop 11 ((38927 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 11) (β := 42877/1000000) (d := 38927/1000000) (z := 4552/1000000)
    (L := 4014/100000) (lam := 421/1000) (kap := 104/10000) (by decide +kernel) usc_row_10

private lemma usc_row_12 : P_prop 12 ((35672 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 12) (β := 38927/1000000) (d := 35672/1000000) (z := 4116/1000000)
    (L := 3667/100000) (lam := 422/1000) (kap := 93/10000) (by decide +kernel) usc_row_11

private lemma usc_row_13 : P_prop 13 ((32939 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 13) (β := 35672/1000000) (d := 32939/1000000) (z := 3764/1000000)
    (L := 3377/100000) (lam := 422/1000) (kap := 84/10000) (by decide +kernel) usc_row_12

private lemma usc_row_14 : P_prop 14 ((30609 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 14) (β := 32939/1000000) (d := 30609/1000000) (z := 3473/1000000)
    (L := 3132/100000) (lam := 423/1000) (kap := 77/10000) (by decide +kernel) usc_row_13

private lemma usc_row_15 : P_prop 15 ((28600 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 15) (β := 30609/1000000) (d := 28600/1000000) (z := 3228/1000000)
    (L := 2921/100000) (lam := 424/1000) (kap := 71/10000) (by decide +kernel) usc_row_14

private lemma usc_row_16 : P_prop 16 ((26847 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 16) (β := 28600/1000000) (d := 26847/1000000) (z := 3019/1000000)
    (L := 2738/100000) (lam := 425/1000) (kap := 66/10000) (by decide +kernel) usc_row_15

private lemma usc_row_17 : P_prop 17 ((25302 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 17) (β := 26847/1000000) (d := 25302/1000000) (z := 2837/1000000)
    (L := 2577/100000) (lam := 426/1000) (kap := 61/10000) (by decide +kernel) usc_row_16

private lemma usc_row_18 : P_prop 18 ((23930 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 18) (β := 25302/1000000) (d := 23930/1000000) (z := 2678/1000000)
    (L := 2435/100000) (lam := 427/1000) (kap := 58/10000) (by decide +kernel) usc_row_17

private lemma usc_row_19 : P_prop 19 ((22703 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 19) (β := 23930/1000000) (d := 22703/1000000) (z := 2536/1000000)
    (L := 2308/100000) (lam := 427/1000) (kap := 55/10000) (by decide +kernel) usc_row_18

private lemma usc_row_20 : P_prop 20 ((21598 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 20) (β := 22703/1000000) (d := 21598/1000000) (z := 2410/1000000)
    (L := 2194/100000) (lam := 428/1000) (kap := 52/10000) (by decide +kernel) usc_row_19

private lemma usc_row_21 : P_prop 21 ((20598 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 21) (β := 21598/1000000) (d := 20598/1000000) (z := 2297/1000000)
    (L := 2091/100000) (lam := 429/1000) (kap := 49/10000) (by decide +kernel) usc_row_20

private lemma usc_row_22 : P_prop 22 ((19689 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 22) (β := 20598/1000000) (d := 19689/1000000) (z := 2194/1000000)
    (L := 1997/100000) (lam := 430/1000) (kap := 47/10000) (by decide +kernel) usc_row_21

private lemma usc_row_23 : P_prop 23 ((18858 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 23) (β := 19689/1000000) (d := 18858/1000000) (z := 2101/1000000)
    (L := 1911/100000) (lam := 431/1000) (kap := 45/10000) (by decide +kernel) usc_row_22

private lemma usc_row_24 : P_prop 24 ((18096 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 24) (β := 18858/1000000) (d := 18096/1000000) (z := 2015/1000000)
    (L := 1833/100000) (lam := 431/1000) (kap := 43/10000) (by decide +kernel) usc_row_23

private lemma usc_tail_cert : TailCert (428 / 1000) (61 / 1250) (279787 / 1250000) (1 / 25) := by
  constructor <;> norm_num

/-- **Upgraded Self-Contained Weighted Uniform Theorem**: `P_prop r (0.428 / r)` holds for EVERY
`r ≥ 4` with ZERO external hypotheses! -/
theorem upgraded_self_contained_P_prop_all_r {r : ℕ} (hr : 4 ≤ r) :
    P_prop r ((428 / 1000 : ℝ) / (r : ℝ)) := by
  by_cases h24 : r ≤ 24
  · interval_cases r
    · exact P_prop_mono (by push_cast; norm_num) usc_row_4
    · exact P_prop_mono (by push_cast; norm_num) usc_row_5
    · exact P_prop_mono (by push_cast; norm_num) usc_row_6
    · exact P_prop_mono (by push_cast; norm_num) usc_row_7
    · exact P_prop_mono (by push_cast; norm_num) usc_row_8
    · exact P_prop_mono (by push_cast; norm_num) usc_row_9
    · exact P_prop_mono (by push_cast; norm_num) usc_row_10
    · exact P_prop_mono (by push_cast; norm_num) usc_row_11
    · exact P_prop_mono (by push_cast; norm_num) usc_row_12
    · exact P_prop_mono (by push_cast; norm_num) usc_row_13
    · exact P_prop_mono (by push_cast; norm_num) usc_row_14
    · exact P_prop_mono (by push_cast; norm_num) usc_row_15
    · exact P_prop_mono (by push_cast; norm_num) usc_row_16
    · exact P_prop_mono (by push_cast; norm_num) usc_row_17
    · exact P_prop_mono (by push_cast; norm_num) usc_row_18
    · exact P_prop_mono (by push_cast; norm_num) usc_row_19
    · exact P_prop_mono (by push_cast; norm_num) usc_row_20
    · exact P_prop_mono (by push_cast; norm_num) usc_row_21
    · exact P_prop_mono (by push_cast; norm_num) usc_row_22
    · exact P_prop_mono (by push_cast; norm_num) usc_row_23
    · exact P_prop_mono (by push_cast; norm_num) usc_row_24
  · have h24_base : P_prop 24 ((428 / 1000 : ℝ) / ((24 : ℕ) + (0 : ℕ) : ℝ)) :=
      P_prop_mono (by push_cast; norm_num) usc_row_24
    have htail := tail_induction usc_tail_cert (r₀ := 24) (L := 0) (by omega) (by norm_num) h24_base r (by omega)
    simpa using htail

/-- **Upgraded Self-Contained $K_4$ Threshold $\le 0.873960$**: every finite simple graph $G$ with
$\delta(G) \ge 0.873960\,|V(G)|$ admits a fractional $K_4$-decomposition (ZERO external hypotheses!). -/
theorem upgraded_self_contained_k4_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, (873960 / 1000000 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G 4 := by
  refine hasFractionalCliqueDecomp_of_P_prop G (d := 126040 / 1000000) (by simpa using usc_row_4) ?_
  intro v; have := hmin v; linarith

/-- **Upgraded Self-Contained $K_5$ Threshold $\le 0.907331$**: every finite simple graph $G$ with
$\delta(G) \ge 0.907331\,|V(G)|$ admits a fractional $K_5$-decomposition (ZERO external hypotheses!). -/
theorem upgraded_self_contained_k5_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, (907331 / 1000000 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G 5 := by
  refine hasFractionalCliqueDecomp_of_P_prop G (d := 92669 / 1000000) (by simpa using usc_row_5) ?_
  intro v; have := hmin v; linarith

/-- **Upgraded Self-Contained Uniform $K_r$ Threshold $\le 1 - 0.428 / r$**: for EVERY $r \ge 4$
and EVERY finite simple graph $G$ with $\delta(G) \ge (1 - 0.428 / r)|V(G)|$, $G$ admits a
fractional $K_r$-decomposition (ZERO external hypotheses!). -/
theorem upgraded_self_contained_delta_kr_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 4 ≤ r)
    (hmin : ∀ v : V, (1 - (428 / 1000 : ℝ) / (r : ℝ)) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G r :=
  hasFractionalCliqueDecomp_of_P_prop G (upgraded_self_contained_P_prop_all_r hr) hmin

end UpgradedSelfContainedBranch

/-! ### 2. Upgraded Conditional Delcourt--Postle Branch (Explicit Hypothesis `P_prop 3 (1 / 4)`, ZERO Axioms) -/

section UpgradedConditionalBranch

private lemma udp_row_4 (hDP : P_prop 3 (1 / 4)) : P_prop 4 ((136500 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 4) (β := 1/4) (d := 136500/1000000) (z := 68999/1000000)
    (L := 18326/100000) (lam := 775/1000) (kap := 685/10000) (by decide +kernel) (by simpa using hDP)

private lemma udp_row_5 (hDP : P_prop 3 (1 / 4)) : P_prop 5 ((98083 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 5) (β := 136500/1000000) (d := 98083/1000000) (z := 21673/1000000)
    (L := 11152/100000) (lam := 530/1000) (kap := 430/10000) (by decide +kernel) (udp_row_4 hDP)

private lemma udp_row_6 (hDP : P_prop 3 (1 / 4)) : P_prop 6 ((77710 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 6) (β := 98083/1000000) (d := 77710/1000000) (z := 12904/1000000)
    (L := 8445/100000) (lam := 475/1000) (kap := 287/10000) (by decide +kernel) (udp_row_5 hDP)

private lemma udp_row_7 (hDP : P_prop 3 (1 / 4)) : P_prop 7 ((64809 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 7) (β := 77710/1000000) (d := 64809/1000000) (z := 9353/1000000)
    (L := 6896/100000) (lam := 453/1000) (kap := 215/10000) (by decide +kernel) (udp_row_6 hDP)

private lemma udp_row_8 (hDP : P_prop 3 (1 / 4)) : P_prop 8 ((55813 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 8) (β := 64809/1000000) (d := 55813/1000000) (z := 7437/1000000)
    (L := 5865/100000) (lam := 443/1000) (kap := 172/10000) (by decide +kernel) (udp_row_7 hDP)

private lemma udp_row_9 (hDP : P_prop 3 (1 / 4)) : P_prop 9 ((49133 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 9) (β := 55813/1000000) (d := 49133/1000000) (z := 6231/1000000)
    (L := 5122/100000) (lam := 437/1000) (kap := 143/10000) (by decide +kernel) (udp_row_8 hDP)

private lemma udp_row_10 (hDP : P_prop 3 (1 / 4)) : P_prop 10 ((43954 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 10) (β := 49133/1000000) (d := 43954/1000000) (z := 5395/1000000)
    (L := 4556/100000) (lam := 434/1000) (kap := 123/10000) (by decide +kernel) (udp_row_9 hDP)

private lemma udp_row_11 (hDP : P_prop 3 (1 / 4)) : P_prop 11 ((39809 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 11) (β := 43954/1000000) (d := 39809/1000000) (z := 4778/1000000)
    (L := 4109/100000) (lam := 433/1000) (kap := 108/10000) (by decide +kernel) (udp_row_10 hDP)

private lemma udp_row_12 (hDP : P_prop 3 (1 / 4)) : P_prop 12 ((36411 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 12) (β := 39809/1000000) (d := 36411/1000000) (z := 4300/1000000)
    (L := 3745/100000) (lam := 432/1000) (kap := 97/10000) (by decide +kernel) (udp_row_11 hDP)

private lemma udp_row_13 (hDP : P_prop 3 (1 / 4)) : P_prop 13 ((33566 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 13) (β := 36411/1000000) (d := 33566/1000000) (z := 3918/1000000)
    (L := 3444/100000) (lam := 432/1000) (kap := 87/10000) (by decide +kernel) (udp_row_12 hDP)

private lemma udp_row_14 (hDP : P_prop 3 (1 / 4)) : P_prop 14 ((31151 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 14) (β := 33566/1000000) (d := 31151/1000000) (z := 3604/1000000)
    (L := 3189/100000) (lam := 432/1000) (kap := 80/10000) (by decide +kernel) (udp_row_13 hDP)

private lemma udp_row_15 (hDP : P_prop 3 (1 / 4)) : P_prop 15 ((29071 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 15) (β := 31151/1000000) (d := 29071/1000000) (z := 3341/1000000)
    (L := 2971/100000) (lam := 432/1000) (kap := 74/10000) (by decide +kernel) (udp_row_14 hDP)

private lemma udp_row_16 (hDP : P_prop 3 (1 / 4)) : P_prop 16 ((27260 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 16) (β := 29071/1000000) (d := 27260/1000000) (z := 3117/1000000)
    (L := 2781/100000) (lam := 432/1000) (kap := 68/10000) (by decide +kernel) (udp_row_15 hDP)

private lemma udp_row_17 (hDP : P_prop 3 (1 / 4)) : P_prop 17 ((25667 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 17) (β := 27260/1000000) (d := 25667/1000000) (z := 2924/1000000)
    (L := 2615/100000) (lam := 433/1000) (kap := 64/10000) (by decide +kernel) (udp_row_16 hDP)

private lemma udp_row_18 (hDP : P_prop 3 (1 / 4)) : P_prop 18 ((24255 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 18) (β := 25667/1000000) (d := 24255/1000000) (z := 2754/1000000)
    (L := 2469/100000) (lam := 433/1000) (kap := 60/10000) (by decide +kernel) (udp_row_17 hDP)

private lemma udp_row_19 (hDP : P_prop 3 (1 / 4)) : P_prop 19 ((22994 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 19) (β := 24255/1000000) (d := 22994/1000000) (z := 2605/1000000)
    (L := 2338/100000) (lam := 434/1000) (kap := 56/10000) (by decide +kernel) (udp_row_18 hDP)

private lemma udp_row_20 (hDP : P_prop 3 (1 / 4)) : P_prop 20 ((21861 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 20) (β := 22994/1000000) (d := 21861/1000000) (z := 2472/1000000)
    (L := 2221/100000) (lam := 434/1000) (kap := 53/10000) (by decide +kernel) (udp_row_19 hDP)

private lemma udp_row_21 (hDP : P_prop 3 (1 / 4)) : P_prop 21 ((20837 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 21) (β := 21861/1000000) (d := 20837/1000000) (z := 2352/1000000)
    (L := 2115/100000) (lam := 435/1000) (kap := 50/10000) (by decide +kernel) (udp_row_20 hDP)

private lemma udp_row_22 (hDP : P_prop 3 (1 / 4)) : P_prop 22 ((19906 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 22) (β := 20837/1000000) (d := 19906/1000000) (z := 2244/1000000)
    (L := 2019/100000) (lam := 435/1000) (kap := 48/10000) (by decide +kernel) (udp_row_21 hDP)

private lemma udp_row_23 (hDP : P_prop 3 (1 / 4)) : P_prop 23 ((19056 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 23) (β := 19906/1000000) (d := 19056/1000000) (z := 2147/1000000)
    (L := 1932/100000) (lam := 436/1000) (kap := 45/10000) (by decide +kernel) (udp_row_22 hDP)

private lemma udp_row_24 (hDP : P_prop 3 (1 / 4)) : P_prop 24 ((18277 / 1000000 : ℚ) : ℝ) :=
  coupled_step_transfer_rat (r := 24) (β := 19056/1000000) (d := 18277/1000000) (z := 2057/1000000)
    (L := 1852/100000) (lam := 436/1000) (kap := 44/10000) (by decide +kernel) (udp_row_23 hDP)

-- Bridge rows r = 25..28 via standard `StepCertRat` handing off directly to `TailCert (436/1000)` at r ≥ 29!
private lemma udp_bridge_25 (hDP : P_prop 3 (1 / 4)) : P_prop 25 ((17551 / 1000000 : ℚ) : ℝ) :=
  step_transfer_rat (b := 18277/1000000) (d := 17551/1000000) (z := 201200/100000000)
    (h := 36844/100000000) (by unfold StepCertRat; norm_num) (udp_row_24 hDP)

private lemma udp_bridge_26 (hDP : P_prop 3 (1 / 4)) : P_prop 26 ((16882 / 1000000 : ℚ) : ℝ) :=
  step_transfer_rat (b := 17551/1000000) (d := 16882/1000000) (z := 193783/100000000)
    (h := 33869/100000000) (by unfold StepCertRat; norm_num) (udp_bridge_25 hDP)

private lemma udp_bridge_27 (hDP : P_prop 3 (1 / 4)) : P_prop 27 ((16263 / 1000000 : ℚ) : ℝ) :=
  step_transfer_rat (b := 16882/1000000) (d := 16263/1000000) (z := 186920/100000000)
    (h := 31289/100000000) (by unfold StepCertRat; norm_num) (udp_bridge_26 hDP)

private lemma udp_bridge_28 (hDP : P_prop 3 (1 / 4)) : P_prop 28 ((15688 / 1000000 : ℚ) : ℝ) :=
  step_transfer_rat (b := 16263/1000000) (d := 15688/1000000) (z := 180537/100000000)
    (h := 29050/100000000) (by unfold StepCertRat; norm_num) (udp_bridge_27 hDP)

private lemma udp_tail_cert : TailCert (436 / 1000) (251 / 5000) (34987 / 156250) (1 / 29) := by
  constructor <;> norm_num

/-- **Upgraded Conditional Weighted Uniform Theorem**: assuming `hDP : P_prop 3 (1 / 4)` explicitly,
`P_prop r (0.436 / r)` holds for EVERY `r ≥ 4`! -/
theorem upgraded_conditional_P_prop_all_r (hDP : P_prop 3 (1 / 4)) {r : ℕ} (hr : 4 ≤ r) :
    P_prop r ((436 / 1000 : ℝ) / (r : ℝ)) := by
  by_cases h28 : r ≤ 28
  · interval_cases r
    · exact P_prop_mono (by push_cast; norm_num) (udp_row_4 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_row_5 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_row_6 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_row_7 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_row_8 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_row_9 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_row_10 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_row_11 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_row_12 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_row_13 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_row_14 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_row_15 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_row_16 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_row_17 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_row_18 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_row_19 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_row_20 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_row_21 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_row_22 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_row_23 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_row_24 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_bridge_25 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_bridge_26 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_bridge_27 hDP)
    · exact P_prop_mono (by push_cast; norm_num) (udp_bridge_28 hDP)
  · have h28_base : P_prop 28 ((436 / 1000 : ℝ) / ((28 : ℕ) + (0 : ℕ) : ℝ)) :=
      P_prop_mono (by push_cast; norm_num) (udp_bridge_28 hDP)
    have htail := tail_induction udp_tail_cert (r₀ := 28) (L := 0) (by omega) (by norm_num) h28_base r (by omega)
    simpa using htail

/-- **Upgraded Conditional $K_4$ Threshold $\le 0.863500$**: assuming `UnweightedThreshold 3 (1 / 4)`
explicitly (ZERO axioms!), every finite simple graph $G$ with $\delta(G) \ge 0.863500\,|V(G)|$
admits a fractional $K_4$-decomposition. -/
theorem upgraded_conditional_k4_bound (hDP : UnweightedThreshold 3 (1 / 4))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, (863500 / 1000000 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G 4 := by
  have hP3 : P_prop 3 (1 / 4) := P_prop_of_unweighted (by omega) (by norm_num) (by norm_num) hDP
  refine hasFractionalCliqueDecomp_of_P_prop G (d := 136500 / 1000000) (by simpa using udp_row_4 hP3) ?_
  intro v; have := hmin v; linarith

/-- **Upgraded Conditional $K_5$ Threshold $\le 0.901917$**: assuming `UnweightedThreshold 3 (1 / 4)`
explicitly (ZERO axioms!), every finite simple graph $G$ with $\delta(G) \ge 0.901917\,|V(G)|$
admits a fractional $K_5$-decomposition. -/
theorem upgraded_conditional_k5_bound (hDP : UnweightedThreshold 3 (1 / 4))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, (901917 / 1000000 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G 5 := by
  have hP3 : P_prop 3 (1 / 4) := P_prop_of_unweighted (by omega) (by norm_num) (by norm_num) hDP
  refine hasFractionalCliqueDecomp_of_P_prop G (d := 98083 / 1000000) (by simpa using udp_row_5 hP3) ?_
  intro v; have := hmin v; linarith

/-- **Upgraded Conditional Uniform $K_r$ Threshold $\le 1 - 0.436 / r$**: assuming
`UnweightedThreshold 3 (1 / 4)` explicitly (ZERO axioms!), for EVERY $r \ge 4$ and EVERY finite
simple graph $G$ with $\delta(G) \ge (1 - 0.436 / r)|V(G)|$, $G$ admits a fractional
$K_r$-decomposition. -/
theorem upgraded_conditional_delta_kr_bound (hDP : UnweightedThreshold 3 (1 / 4))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hr : 4 ≤ r)
    (hmin : ∀ v : V, (1 - (436 / 1000 : ℝ) / (r : ℝ)) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    HasFractionalCliqueDecomp G r := by
  have hP3 : P_prop 3 (1 / 4) := P_prop_of_unweighted (by omega) (by norm_num) (by norm_num) hDP
  exact hasFractionalCliqueDecomp_of_P_prop G (upgraded_conditional_P_prop_all_r hP3 hr) hmin

/-- **Upgraded Packaged Conditional Delcourt--Postle Flagship Bounds**: under the single explicit
unweighted triangle hypothesis `UnweightedThreshold 3 (1 / 4)` (ZERO axioms!), proves:
1. $\delta_{K_4}^* \le 0.863500$ for all finite simple graphs;
2. $\delta_{K_5}^* \le 0.901917$ for all finite simple graphs;
3. $\delta_{K_r}^* \le 1 - 0.436 / r$ for all $r \ge 4$ and all finite simple graphs;
4. Regular $K_4$ threshold $\le 0.8599$ for all finite regular simple graphs. -/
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
      HasFractionalCliqueDecomp G 4) := by
  have hP3 : P_prop 3 (1 / 4) := P_prop_of_unweighted (by omega) (by norm_num) (by norm_num) hDP
  exact ⟨fun {_} _ _ G _ hmin => upgraded_conditional_k4_bound hDP G hmin,
         fun {_} _ _ G _ hmin => upgraded_conditional_k5_bound hDP G hmin,
         fun {_} _ _ G _ {_} hr hmin => upgraded_conditional_delta_kr_bound hDP G hr hmin,
         fun {_} _ _ G _ k hreg hmin => conditional_regular_k4_bound G hP3 k hreg hmin⟩

end UpgradedConditionalBranch

end FractionalCliqueDecomp
