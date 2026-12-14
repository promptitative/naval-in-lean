module

public import NavalInLean.Core

public section

/-! # Ch. 6 · Mental Models & Reading -/

namespace NavalInLean.Ch06

/-- Naval's exact Run Uphill debiasing theorem: when two paths appear evenly split under
present bias (`w * s1 + l1 = w * s2 + l2` with `w > 1`, because the brain overweights
short-term comfort and avoids short-term pain) and path 1 is more painful in the short term
(`s1 < s2`), path 1 necessarily carries BOTH strictly higher long-term gain (`l2 < l1`) AND
strictly higher true undiscounted total value (`s2 + l2 < s1 + l1`). -/
theorem uphill_debias :
    ∀ w s1 l1 s2 l2 : Int,
      1 < w →
      w * s1 + l1 = w * s2 + l2 →
      s1 < s2 →
      l2 < l1 ∧ s2 + l2 < s1 + l1 := by
  intro w s1 l1 s2 l2 hw htie hs
  have hdiff : 0 < s2 - s1 := by omega
  have hmul : 1 * (s2 - s1) < w * (s2 - s1) := Int.mul_lt_mul_of_pos_right hw hdiff
  have hexp : w * (s2 - s1) = w * s2 - w * s1 := Int.mul_sub w s2 s1
  constructor <;> omega

/-- Reading 1 hour a day for 7 non-leap years accumulates 2,555 hours. -/
theorem reading_seven_years :
    7 * 365 = 2555 := by
  decide

/-- Checking Naval's figure: 0.00001% of 7 billion people (his population figure in the same
chapter) is exactly 700 people worldwide. -/
theorem reading_percentile_700 :
    7000000000 / 10000000 = 700 := by
  decide

def claims : List Claim := [
  { id := "ch06.uphill-debias", chapter := .ch 6, section_ := "Run Uphill",
    text := "When two choices feel evenly split because your brain overweights short-term comfort, the choice more painful in the short term has both higher long-term gain and higher true total value.",
    kind := .argument, reading := "Model perceived value as w * short + long with present-bias weight w > 1 (Naval explicitly states that the brain overvalues short-term happiness in the same paragraph). If w * s1 + l1 = w * s2 + l2 and s1 < s2, then both l2 < l1 and s2 + l2 < s1 + l1 follow.",
    prop := some (∀ w s1 l1 s2 l2 : Int,
      1 < w → w * s1 + l1 = w * s2 + l2 → s1 < s2 → l2 < l1 ∧ s2 + l2 < s1 + l1),
    verdict := .proved uphill_debias },
  { id := "ch06.reading-7yr", chapter := .ch 6, section_ := "Learn to Love to Read",
    text := "Reading science, math and philosophy one hour a day for seven years totals at least 2,555 hours.",
    kind := .numeric, reading := "Exact arithmetic on 7 × 365 days (calendar spans include 1–2 leap days; Naval gives 1 hour/day and 7 years without printing the total).",
    prop := some (7 * 365 = 2555),
    verdict := .computed reading_seven_years },
  { id := "ch06.reading-percentile", chapter := .ch 6, section_ := "Learn to Love to Read",
    text := "Reading 1–2 hours a day is said to put you in the top 0.00001 percent; on Naval's 7-billion-person planet, that literal percentage equals 700 people worldwide.",
    kind := .numeric, reading := "Arithmetic check of 0.00001% = 1 / 10,000,000 of 7,000,000,000. Recorded as computed arithmetic rather than a reasoning flaw because the figure is conversational hyperbole in an interview.",
    prop := some (7000000000 / 10000000 = 700),
    verdict := .computed reading_percentile_700 },
  { id := "ch06.falsifiability", chapter := .ch 6, section_ := "Collect Mental Models · Falsifiability",
    text := "A scientific claim must make falsifiable predictions; without predictive power and potential counterexamples, it is not science.",
    kind := .definition, reading := "Popperian demarcation criterion applied to science and macroeconomics.",
    verdict := .premise },
  { id := "ch06.lindy-books", chapter := .ch 6, section_ := "Learn to Love to Read",
    text := "For enduring human problems, books that have survived 2,000 years have passed more filters and are more likely to hold general principles.",
    kind := .empirical, reading := "Lindy heuristic for choosing classic texts on old problems.",
    verdict := .premise },
  { id := "ch06.cant-decide-no", chapter := .ch 6, section_ := "If You Can't Decide, the Answer Is No",
    text := "For long-lived lock-in decisions in a world of abundant options, if you cannot decide, the answer is no.",
    kind := .normative, reading := "Decision heuristic for multi-year commitments (marriage, job, city, business partner).",
    verdict := .premise },
  { id := "ch06.mental-models", chapter := .ch 6, section_ := "Collect Mental Models",
    text := "Principles from evolution, microeconomics, game theory, complexity and probability outlast case-by-case memory predictions.",
    kind := .framework, reading := "Core curriculum of foundational mental models.",
    verdict := .premise },
  { id := "ch06.read-originals", chapter := .ch 6, section_ := "Learn to Love to Read",
    text := "Read what you love until you love to read, drop books freely, and build foundations from original classics rather than summaries.",
    kind := .normative, reading := "Reading strategy for compounding judgment.",
    verdict := .premise }
]

end NavalInLean.Ch06
