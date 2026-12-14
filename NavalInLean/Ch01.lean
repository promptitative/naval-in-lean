module

public import NavalInLean.Core

public section

/-! # Ch. 1 · Wealth Creation & Specific Knowledge -/

namespace NavalInLean.Ch01

/-- Claim ("The internet enables any niche interest, as long as you're the best person at it to
scale out" + "Keep redefining what you do until this is true"):
As you narrow a category (both `competitors` and addressable `demand` decline monotonically),
starting from scalable demand (`target ≤ demand 0`) and eventually reaching #1 (`competitors k ≤ 1`)
guarantees some narrowing step has BOTH #1 rank and scalable demand. -/
def redefine_best : Prop :=
  ∀ (competitors demand : Nat → Nat) (target : Nat),
    0 < target →
    target ≤ demand 0 →
    (∀ k, competitors (k + 1) ≤ competitors k) →
    (∀ k, demand (k + 1) ≤ demand k) →
    (∃ k, competitors k ≤ 1) →
    ∃ k, competitors k ≤ 1 ∧ target ≤ demand k

theorem redefine_best_counterexample : ¬redefine_best := by
  intro h
  let comp : Nat → Nat := fun k => match k with | 0 => 100 | 1 => 10 | _ => 1
  let dem : Nat → Nat := fun k => match k with | 0 => 1000 | 1 => 50 | _ => 5
  have hcomp : ∀ k, comp (k + 1) ≤ comp k := by
    intro k; cases k with | zero => simp [comp] | succ m => cases m <;> simp [comp]
  have hdem : ∀ k, dem (k + 1) ≤ dem k := by
    intro k; cases k with | zero => simp [dem] | succ m => cases m <;> simp [dem]
  rcases h comp dem 100 (by decide) (by decide) hcomp hdem ⟨2, by decide⟩ with ⟨k, hc, hd⟩
  cases k with
  | zero => simp [comp] at hc
  | succ m =>
    cases m with
    | zero => simp [comp] at hc
    | succ _ => simp [dem] at hd

/-- Repair (exact feasibility window): for monotonically shrinking competitors and demand,
let `kComp` be the earliest narrowing step where you reach #1 (`competitors kComp ≤ 1`,
`∀ k < kComp, 1 < competitors k`) and `kDem` the last step where scalable demand survives
(`target ≤ demand kDem`, `∀ k > kDem, demand k < target`). A viable #1 scalable niche exists
if and only if `kComp ≤ kDem`. -/
def redefine_best_qualified : Prop :=
  ∀ (competitors demand : Nat → Nat) (target kComp kDem : Nat),
    (∀ k, competitors (k + 1) ≤ competitors k) →
    (∀ k, demand (k + 1) ≤ demand k) →
    competitors kComp ≤ 1 →
    (∀ k, k < kComp → 1 < competitors k) →
    target ≤ demand kDem →
    (∀ k, kDem < k → demand k < target) →
    ((∃ k, competitors k ≤ 1 ∧ target ≤ demand k) ↔ kComp ≤ kDem)

private theorem antitone_step (f : Nat → Nat) (h : ∀ k, f (k + 1) ≤ f k) :
    ∀ a b, a ≤ b → f b ≤ f a := by
  intro a b hab
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact Nat.le_trans (h m) ih

theorem redefine_best_repaired : redefine_best_qualified := by
  intro comp dem target kComp kDem _ hdem hc1 hcmin hd1 hdmax
  constructor
  · rintro ⟨k, hck, hdk⟩
    have h1 : kComp ≤ k := by
      cases Nat.lt_or_ge k kComp with
      | inl hlt => have := hcmin k hlt; omega
      | inr hge => exact hge
    have h2 : k ≤ kDem := by
      cases Nat.lt_or_ge kDem k with
      | inl hlt => have := hdmax k hlt; omega
      | inr hge => exact hge
    omega
  · intro hle
    exact ⟨kComp, hc1, Nat.le_trans hd1 (antitone_step dem hdem kComp kDem hle)⟩

/-- Claim ("If society can train you, it can train someone else and replace you. If they can
replace you, then they don't have to pay you a lot"):
Whenever a role is trainable over a hiring `horizon > 0` with base wage `wBase < wage` and
positive market demand, training a replacement beats paying the incumbent (`trainCost + horizon * wBase < horizon * wage`)
and training slots meet market demand (`demand ≤ slots`). -/
def train_replace : Prop :=
  ∀ (horizon wBase wage trainCost slots demand : Nat),
    0 < horizon → wBase < wage → 0 < demand →
    trainCost + horizon * wBase < horizon * wage ∧ demand ≤ slots

theorem train_replace_counterexample : ¬train_replace := by
  intro h
  have ⟨hcost, _⟩ := h 4 100 200 600 50 100 (by decide) (by decide) (by decide)
  omega

/-- Repair (replacement-cost rent bound): over a positive horizon with `wBase ≤ wage`,
replacing an incumbent via training saves money iff `trainCost < horizon * (wage - wBase)`.
Consequently, an incumbent retains a replacement-proof wage premium up to `trainCost / horizon`
even when the skill is 100% trainable. -/
def train_replace_qualified : Prop :=
  ∀ (horizon wBase wage trainCost : Nat),
    0 < horizon → wBase ≤ wage →
    (trainCost + horizon * wBase < horizon * wage ↔ trainCost < horizon * (wage - wBase)) ∧
    (wage ≤ wBase + trainCost / horizon → horizon * wage ≤ trainCost + horizon * wBase)

theorem train_replace_repaired : train_replace_qualified := by
  intro horizon wBase wage trainCost hpos hle
  have hmul : horizon * (wage - wBase) = horizon * wage - horizon * wBase :=
    Nat.mul_sub_left_distrib horizon wage wBase
  have hle_mul : horizon * wBase ≤ horizon * wage := Nat.mul_le_mul_left horizon hle
  constructor
  · omega
  · intro hw
    have h1 : horizon * wage ≤ horizon * (wBase + trainCost / horizon) :=
      Nat.mul_le_mul_left horizon hw
    have h2 : horizon * (wBase + trainCost / horizon) =
        horizon * wBase + horizon * (trainCost / horizon) :=
      Nat.mul_add horizon wBase (trainCost / horizon)
    have h3 : horizon * (trainCost / horizon) ≤ trainCost :=
      Nat.mul_div_le trainCost horizon
    omega

/-- Naval's continuous-learning timeline: ramping up in 9–12 months on a 4-year (48-month)
skill cycle leaves 36–39 productive months. -/
theorem ramp_window_months :
    48 - 12 = 36 ∧ 48 - 9 = 39 := by
  decide

/-- Under a finite mastery budget, higher required depth per field strictly bounds the number of
fields you can master and shrinks that cap monotonically as depth grows. -/
theorem foundations_depth_tradeoff :
    ∀ budget d1 d2 fields : Nat,
      0 < d1 → d1 ≤ d2 → fields * d2 ≤ budget →
      fields ≤ budget / d2 ∧ budget / d2 ≤ budget / d1 := by
  intro budget d1 d2 fields hd1 hle hprod
  have hd2 : 0 < d2 := Nat.lt_of_lt_of_le hd1 hle
  exact ⟨(Nat.le_div_iff_mul_le hd2).2 hprod, Nat.div_le_div_left hle hd1⟩

def claims : List Claim := [
  { id := "ch01.productize", chapter := .ch 1, section_ := "Summary: Productize Yourself",
    text := "Productize yourself combines uniqueness and accountability ('yourself') with specific knowledge and leverage ('productize').",
    kind := .framework, reading := "Mnemonic summarizing the wealth creation framework.",
    verdict := .premise },
  { id := "ch01.money-iou", chapter := .ch 1, section_ := "Understand How Wealth Is Created",
    text := "Money is social credit—an IOU society issues for past value created that can be traded for other people's time.",
    kind := .definition, reading := "Conceptual definition of money distinct from productive assets.",
    verdict := .premise },
  { id := "ch01.tech-frontier", chapter := .ch 1, section_ := "Understand How Wealth Is Created",
    text := "Technology is the set of things that do not quite work yet; once something is routinely stamped out, wealth shifts to the next frontier.",
    kind := .definition, reading := "Dynamic framing of wealth creation attributed to Alan Kay / Danny Hillis.",
    verdict := .premise },
  { id := "ch01.redefine-best", chapter := .ch 1, section_ := "Find and Build Specific Knowledge",
    text := "The internet enables any niche interest to scale out as long as you are the best person at it; keep redefining what you do until you are the best in the world.",
    kind := .argument, reading := "Tests the sufficiency claim in Building Wealth ('any niche interest, as long as you're the best person at it to scale out', plus 'keep redefining what you do until this is true'). Model narrowing a category as monotonically decreasing competitors and demand starting from scalable demand.",
    prop := some redefine_best,
    verdict := .repaired redefine_best_qualified redefine_best_counterexample redefine_best_repaired,
    flaw := some .nonSequitur,
    note := "Narrowing shrinks competition (e.g., 100 -> 10 -> 1) while also shrinking addressable demand (1,000 -> 50 -> 5). A scalable #1 niche exists iff you reach #1 at or before the last step where demand stays above threshold (kComp ≤ kDem). Naval states the demand condition elsewhere in the chapter ('giving society what it wants... at scale' and 'map that to what society actually wants'), but the standalone niche-redefinition rule omits the demand floor." },
  { id := "ch01.authentic-unique", chapter := .ch 1, section_ := "Find and Build Specific Knowledge",
    text := "No one can compete with you on being you; escape competition through authenticity.",
    kind := .normative, reading := "Differentiation principle; quantitative uniqueness is checked separately via trait combinatorics in Ch. 8.",
    verdict := .premise },
  { id := "ch01.train-replace", chapter := .ch 1, section_ := "Find a Position of Leverage",
    text := "If society can train someone else to do your skill, they can replace you and avoid paying you a lot.",
    kind := .argument, reading := "Compare incumbent pay (horizon * wage) against total replacement cost (trainCost + horizon * wBase) and training pipeline capacity (slots vs demand). Check whether trainability alone guarantees profitable replacement and ample supply.",
    prop := some train_replace,
    verdict := .repaired train_replace_qualified train_replace_counterexample train_replace_repaired,
    flaw := some .nonSequitur,
    note := "Even a 100% trainable skill protects an incumbent wage premium up to trainCost / horizon (plus slot bottlenecks), which is why trained specialists like neurosurgeons earn high pay. Notably, Naval's own 2008 Life Formulas I included the missing qualifier ('cannot yet easily train'), and Building Wealth elsewhere notes doctors and lawyers earn a 'high bare minimum'." },
  { id := "ch01.ramp-window", chapter := .ch 1, section_ := "Find and Build Specific Knowledge",
    text := "Mastering a new field in 9 to 12 months before it goes obsolete in 4 years leaves 36 to 39 productive months.",
    kind := .numeric, reading := "Exact subtraction on Naval's 4-year (48-month) obsolescence cycle minus 9–12 months of ramp-up.",
    prop := some (48 - 12 = 36 ∧ 48 - 9 = 39),
    verdict := .computed ramp_window_months },
  { id := "ch01.depth-budget", chapter := .ch 1, section_ := "Find and Build Specific Knowledge",
    text := "Under a finite mastery budget, increasing required depth per field caps and weakly shrinks how many fields you can master deeply.",
    kind := .argument, reading := "With 0 < d1 ≤ d2 and fields * d2 ≤ budget, prove fields ≤ budget / d2 ≤ budget / d1.",
    prop := some (∀ budget d1 d2 fields : Nat, 0 < d1 → d1 ≤ d2 → fields * d2 ≤ budget →
      fields ≤ budget / d2 ∧ budget / d2 ≤ budget / d1),
    verdict := .proved foundations_depth_tradeoff },
  { id := "ch01.curiosity-edge", chapter := .ch 1, section_ := "Find and Build Specific Knowledge",
    text := "Specific knowledge is found by following genuine curiosity and innate talent rather than chasing whatever job is hot.",
    kind := .normative, reading := "Career heuristic about discovering comparative advantage.",
    verdict := .premise },
  { id := "ch01.science-engine", chapter := .ch 1, section_ := "Find and Build Specific Knowledge",
    text := "Society, business and money are downstream of technology, which is downstream of science.",
    kind := .empirical, reading := "Historical and economic thesis on the sources of growth.",
    verdict := .premise }
]

end NavalInLean.Ch01
