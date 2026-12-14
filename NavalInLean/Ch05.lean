module

public import NavalInLean.Core

public section

/-! # Ch. 5 · Judgment & Clear Thinking -/

namespace NavalInLean.Ch05

/-- Expected value (scaled by 100) of a decision that succeeds with probability `p%` (paying
`vRight` in $M) and fails with probability `(100 - p)%` (paying `vWrong` in $M, signed). -/
def scaledEV (p vRight vWrong : Int) : Int :=
  p * vRight + (100 - p) * vWrong

/-- Claim: managing $1B ($1,000M) and being right 80% instead of 70% of the time creates $100M
of expected value (`100 * 100` scaled) on a judgment call, regardless of the payoff spread
between right and wrong calls (`vWrong < vRight`). -/
def judgment_ten_percent : Prop :=
  ∀ vRight vWrong : Int, vWrong < vRight →
    scaledEV 80 vRight vWrong - scaledEV 70 vRight vWrong = 100 * 100

theorem judgment_ten_percent_counterexample : ¬judgment_ten_percent := by
  intro h
  have := h 200 0 (by decide)
  unfold scaledEV at this
  omega

/-- Repair: for any accuracies `p1, p2` and signed payoffs `vRight, vWrong`, the expected value
gain equals `(p2 - p1) * (vRight - vWrong)`. Thus a 10-percentage-point edge on $1B creates
$100M if and only if the right-vs-wrong payoff spread equals $1,000M (100% of the entire fund,
e.g., +100% vs 0%, +50% vs -50%, or 0% vs -100%). -/
def judgment_ten_percent_qualified : Prop :=
  ∀ p1 p2 vRight vWrong : Int,
    scaledEV p2 vRight vWrong - scaledEV p1 vRight vWrong = (p2 - p1) * (vRight - vWrong) ∧
    (p2 - p1 = 10 →
      (scaledEV p2 vRight vWrong - scaledEV p1 vRight vWrong = 100 * 100 ↔
        vRight - vWrong = 1000))

theorem judgment_ten_percent_repaired : judgment_ten_percent_qualified := by
  intro p1 p2 vRight vWrong
  have hid : scaledEV p2 vRight vWrong - scaledEV p1 vRight vWrong =
      (p2 - p1) * (vRight - vWrong) := by
    unfold scaledEV
    have h1 : (p2 - p1) * (vRight - vWrong) =
        p2 * vRight - p2 * vWrong - (p1 * vRight - p1 * vWrong) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h2 : (100 - p2) * vWrong = 100 * vWrong - p2 * vWrong := Int.sub_mul 100 p2 vWrong
    have h3 : (100 - p1) * vWrong = 100 * vWrong - p1 * vWrong := Int.sub_mul 100 p1 vWrong
    omega
  refine ⟨hid, fun h10 => ?_⟩
  rw [hid, h10]
  omega

/-- Direction vs speed: moving negatively (`-fast * t`) strictly increases distance from any
positive goal `G`, whereas moving positively at any `slow > 0` reaches `G` in finite time. -/
theorem direction_beats_speed :
    ∀ G fast slow : Int, 0 < G → 0 < fast → 0 < slow →
      (∀ t : Nat, 0 < t → G < G - (-fast) * (t : Int)) ∧
      (∃ t : Nat, G ≤ slow * (t : Int)) := by
  intro G fast slow hG hf hs
  constructor
  · intro t ht
    have htpos : (0 : Int) < (t : Int) := by omega
    have hmul : 0 < fast * (t : Int) := Int.mul_pos hf htpos
    have hneg : (-fast) * (t : Int) = -(fast * (t : Int)) := Int.neg_mul fast (t : Int)
    omega
  · refine ⟨G.toNat, ?_⟩
    have hto : (G.toNat : Int) = G := Int.toNat_of_nonneg (by omega)
    rw [hto]
    have h1 : 1 * G ≤ slow * G := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

/-- Principal-agent alignment: under a flat wage `W`, an agent strictly prefers low effort when
`cLow < cHigh`. Under output share `alpha` (out of 100), high effort beats low effort iff
`100 * (cHigh - cLow) < alpha * (outHigh - outLow)`. -/
theorem principal_agent_alignment :
    ∀ W outLow outHigh cLow cHigh alpha : Int,
      cLow < cHigh →
      W - cHigh < W - cLow ∧
      (alpha * outLow - 100 * cLow < alpha * outHigh - 100 * cHigh ↔
        100 * (cHigh - cLow) < alpha * (outHigh - outLow)) := by
  intro W outLow outHigh cLow cHigh alpha hc
  have hdiff : alpha * outHigh - alpha * outLow = alpha * (outHigh - outLow) := by
    rw [Int.mul_sub]
  constructor <;> omega

/-- Inversion (eliminating mistakes raises average payoff): removing a strictly below-average
option `uBad` from `n + 1` options with sum `S` strictly raises the mean of the remaining `n`
options (`S / (n + 1) < (S - uBad) / n`, cleared of fractions). -/
theorem inversion_raises_mean :
    ∀ (n : Nat) (S uBad : Int),
      0 < n →
      ((n : Int) + 1) * uBad < S →
      (n : Int) * S < ((n : Int) + 1) * (S - uBad) := by
  intro n S uBad _ hbad
  have h1 : ((n : Int) + 1) * (S - uBad) = ((n : Int) + 1) * S - ((n : Int) + 1) * uBad :=
    Int.mul_sub _ _ _
  have h2 : ((n : Int) + 1) * S = (n : Int) * S + S := by
    rw [Int.add_mul, Int.one_mul]
  omega

def claims : List Claim := [
  { id := "ch05.judgment-ten-percent", chapter := .ch 5, section_ := "Learn the Skills of Decision-Making",
    text := "Managing $1 billion and being right 10 percent more often creates $100 million of value on a judgment call.",
    kind := .numeric, reading := "Compute expected value explicitly as scaledEV p vR vW = p * vR + (100 - p) * vW over signed payoffs in $M. Compare 80% vs 70% accuracy across arbitrary spreads vR - vW > 0.",
    prop := some judgment_ten_percent,
    verdict := .repaired judgment_ten_percent_qualified judgment_ten_percent_counterexample judgment_ten_percent_repaired,
    flaw := some .nonSequitur,
    note := "An extra 10 percentage points of accuracy adds (10%) * (vRight - vWrong), which equals $100M on $1B iff the payoff spread between right and wrong is $1,000M—100% of the entire fund (e.g., +100% vs 0%, +50% vs -50%, or 0% vs -100%). At a 20% spread (+$200M vs $0), it creates $20M. Naval's qualitative leverage point holds once scaled by the actual spread." },
  { id := "ch05.direction-speed", chapter := .ch 5, section_ := "Judgment",
    text := "Direction matters more than speed: moving negatively increases distance from a positive goal, while any positive speed reaches it in finite time.",
    kind := .argument, reading := "Prove divergence for -fast * t and finite-time reachability ∃ t, G ≤ slow * t for any positive goal G, fast, slow.",
    prop := some (∀ G fast slow : Int, 0 < G → 0 < fast → 0 < slow →
      (∀ t : Nat, 0 < t → G < G - (-fast) * (t : Int)) ∧ (∃ t : Nat, G ≤ slow * (t : Int))),
    verdict := .proved direction_beats_speed },
  { id := "ch05.principal-agent", chapter := .ch 5, section_ := "Collect Mental Models · Principal-Agent Problem",
    text := "A flat wage gives an agent no incentive for costly effort, whereas output-linked pay induces high effort if and only if the agent's share of extra output beats extra effort cost.",
    kind := .argument, reading := "Exact iff characterization comparing agent utility under flat pay W versus scaled output share alpha.",
    prop := some (∀ W outLow outHigh cLow cHigh alpha : Int,
      cLow < cHigh →
      W - cHigh < W - cLow ∧
      (alpha * outLow - 100 * cLow < alpha * outHigh - 100 * cHigh ↔
        100 * (cHigh - cLow) < alpha * (outHigh - outLow))),
    verdict := .proved principal_agent_alignment },
  { id := "ch05.inversion", chapter := .ch 5, section_ := "Collect Mental Models · Inversion",
    text := "Eliminating a strictly below-average mistake raises the average payoff of the remaining choices.",
    kind := .argument, reading := "Clear-of-fractions mean inequality: if (n + 1) * uBad < S, then n * S < (n + 1) * (S - uBad).",
    prop := some (∀ (n : Nat) (S uBad : Int),
      0 < n → ((n : Int) + 1) * uBad < S → (n : Int) * S < ((n : Int) + 1) * (S - uBad)),
    verdict := .proved inversion_raises_mean },
  { id := "ch05.two-think-days", chapter := .ch 5, section_ := "How to Think Clearly",
    text := "Budget two unscheduled thinking days per week so at least one survives ordinary interruptions.",
    kind := .normative, reading := "Practical calendar-buffer heuristic.",
    verdict := .premise },
  { id := "ch05.judgment-def", chapter := .ch 5, section_ := "Judgment",
    text := "Wisdom is knowing the long-term consequences of your actions; judgment is wisdom applied to external problems.",
    kind := .definition, reading := "Working definition of wisdom and judgment.",
    verdict := .premise },
  { id := "ch05.clear-basics", chapter := .ch 5, section_ := "How to Think Clearly",
    text := "Clear thinkers understand fundamentals well enough to rederive advanced ideas and explain them simply.",
    kind := .empirical, reading := "Epistemic principle illustrated via Richard Feynman.",
    verdict := .premise },
  { id := "ch05.ego-reality", chapter := .ch 5, section_ := "How to Think Clearly",
    text := "Preconceived desires and packaged group identities cloud perception of reality; suffering is the moment reality can no longer be denied.",
    kind := .empirical, reading := "Psychological model of bias, identity and truth-seeking.",
    verdict := .premise },
  { id := "ch05.praise-criticize", chapter := .ch 5, section_ := "Learn the Skills of Decision-Making",
    text := "Combine radical honesty with Warren Buffett's rule: praise specifically, criticize generally.",
    kind := .normative, reading := "Communication heuristic for preserving candor without triggering ego defense.",
    verdict := .premise }
]

end NavalInLean.Ch05
