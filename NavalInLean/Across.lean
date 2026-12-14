module

public import NavalInLean.Core

public section

/-! # Across the book -/

namespace NavalInLean.Across

/-- Rule 1 ("If you can't decide, the answer is no") always returns `false` on a split yes/no
choice. -/
def sayNoRule (_yesPain _noPain : Int) : Bool := false

/-- Rule 2 ("Run Uphill: if evenly split, take the path more painful in the short term")
returns `true` (yes) when `yes` carries strictly more short-term pain than `no`, and `false`
otherwise. -/
def runUphillRule (yesPain noPain : Int) : Bool := decide (noPain < yesPain)

/-- Adjacent heuristics in Chapter 2 (*Building Judgment*):
(1) `sayNoRule` and `runUphillRule` agree iff saying `yes` is no more painful in the short term
than saying `no` (`yesPain ≤ noPain`).
(2) Consequently, no single unscoped decision function can satisfy both rules across all pairs. -/
theorem undecided_conflict :
    (∀ yesPain noPain : Int,
      (sayNoRule yesPain noPain = runUphillRule yesPain noPain ↔ yesPain ≤ noPain)) ∧
    ¬∃ f : Int → Int → Bool,
      (∀ yp np, f yp np = sayNoRule yp np) ∧ (∀ yp np, f yp np = runUphillRule yp np) := by
  constructor
  · intro yesPain noPain
    unfold sayNoRule runUphillRule
    by_cases h : noPain < yesPain
    · simp [h, Int.not_le.mpr h]
    · have hle : yesPain ≤ noPain := by omega
      simp [h, hle]
  · rintro ⟨f, h1, h2⟩
    have ha := h1 5 1
    have hb := h2 5 1
    simp [sayNoRule, runUphillRule] at ha hb
    rw [ha] at hb
    cases hb

/-- Reconciliation: separate long-term lock-in commitments with abundant outside options
(`isLockIn = true`, Naval's examples of marriage, job, city, business) from short-term effort
tradeoffs (`isLockIn = false`, workouts, difficult books). One dispatch policy obeys both rules
across their respective domains. -/
theorem undecided_scope :
    ∃ policy : Bool → Int → Int → Bool,
      (∀ yp np, policy true yp np = sayNoRule yp np) ∧
      (∀ yp np, policy false yp np = runUphillRule yp np) :=
  ⟨fun isLockIn yp np => if isLockIn then sayNoRule yp np else runUphillRule yp np,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Reconciling "specific knowledge cannot be trained for / cannot be taught" with
"when specific knowledge is taught, it's through apprenticeships" and "door-to-door sales will
train you very quickly": a learnable skill can still have scarce apprenticeship capacity
(`slots < demand`) and high training cost (`trainCost + horizon * wBase ≥ horizon * wage`),
preventing mass-schooling commoditization. -/
theorem taught_vs_apprentice :
    ∃ (learnable : Bool) (slots demand trainCost horizon wBase wage : Nat),
      learnable = true ∧ slots < demand ∧ wBase < wage ∧
      horizon * wage ≤ trainCost + horizon * wBase :=
  ⟨true, 10, 100, 600, 4, 100, 200, by decide⟩

/-- Comparing Life Formulas I (2008: `Happiness = Health + Wealth + Relationships`) against
Building Wealth / Learning Happiness (money solves money problems and removes obstacles up to
financial freedom, then levels off): replacing linear wealth with `min wealth burn` rises
strictly below `burn` and stays flat for all wealth at or above `burn`. -/
theorem wealth_happiness_shift :
    ∀ health rel burn w1 w2 w3 w4 : Nat,
      w1 < w2 → w2 ≤ burn → burn ≤ w3 → burn ≤ w4 →
      health + rel + min w1 burn < health + rel + min w2 burn ∧
      health + rel + min w3 burn = health + rel + min w4 burn := by
  intro health rel burn w1 w2 w3 w4 h12 h2b hb3 hb4
  constructor <;> omega

def claims : List Claim := [
  { id := "x.undecided-conflict", chapter := .cross, section_ := "If You Can't Decide & Run Uphill",
    text := "On an evenly split yes/no choice, 'if you can't decide, say no' and 'run uphill' agree iff saying yes is no more painful in the short term than saying no; no unscoped rule obeys both.",
    kind := .argument, reading := "Encode 'can't decide -> no' as sayNoRule := false and 'run uphill' as runUphillRule := decide (noPain < yesPain). Whenever noPain < yesPain (e.g., leaving a safe job to start a company), the two adjacent rules prescribe opposite actions. Naval scopes 'say no' to long-lived lock-ins; 'run uphill' is stated generally.",
    prop := some ((∀ yesPain noPain : Int,
      (sayNoRule yesPain noPain = runUphillRule yesPain noPain ↔ yesPain ≤ noPain)) ∧
      ¬∃ f : Int → Int → Bool,
        (∀ yp np, f yp np = sayNoRule yp np) ∧ (∀ yp np, f yp np = runUphillRule yp np)),
    verdict := .proved undecided_conflict },
  { id := "x.undecided-scope", chapter := .cross, section_ := "If You Can't Decide & Run Uphill",
    text := "Separating long-term lock-in commitments (say no) from short-term effort tradeoffs (run uphill) lets one policy obey both rules on their respective domains.",
    kind := .framework, reading := "Dispatch on isLockIn: apply sayNoRule to multi-year lock-ins (job, marriage, city) and runUphillRule to short-term effort tradeoffs (workout, difficult book).",
    prop := some (∃ policy : Bool → Int → Int → Bool,
      (∀ yp np, policy true yp np = sayNoRule yp np) ∧
      (∀ yp np, policy false yp np = runUphillRule yp np)),
    verdict := .witnessed undecided_scope },
  { id := "x.taught-vs-apprentice", chapter := .cross, section_ := "Building Wealth · Specific Knowledge",
    text := "A skill can be learnable through apprenticeship or practice while remaining scarce and costly to replace, reconciling 'cannot be taught' with 'taught through apprenticeships'.",
    kind := .framework, reading := "Witness a learnable skill (learnable = true) whose apprenticeship slots stay below demand (10 < 100) and whose training cost exceeds the wage differential over a 4-year horizon.",
    prop := some (∃ (learnable : Bool) (slots demand trainCost horizon wBase wage : Nat),
      learnable = true ∧ slots < demand ∧ wBase < wage ∧
      horizon * wage ≤ trainCost + horizon * wBase),
    verdict := .witnessed taught_vs_apprentice },
  { id := "x.wealth-happiness-shift", chapter := .cross, section_ := "Life Formulas I & Building Wealth / Learning Happiness",
    text := "Money can raise happiness up to covering your burn rate and level off for all wealth above it, reconciling the 2008 additive formula with Naval's later obstacle-removal model.",
    kind := .argument, reading := "Replace linear wealth (Life Formulas I, 2008) with min(wealth, burn) (Building Wealth: money solves money problems and removes obstacles; Learning Happiness: money is a small piece). Below burn, more money strictly raises the total; at or above burn, all wealth levels yield the same score.",
    prop := some (∀ health rel burn w1 w2 w3 w4 : Nat,
      w1 < w2 → w2 ≤ burn → burn ≤ w3 → burn ≤ w4 →
      health + rel + min w1 burn < health + rel + min w2 burn ∧
      health + rel + min w3 burn = health + rel + min w4 burn),
    verdict := .proved wealth_happiness_shift }
]

end NavalInLean.Across
