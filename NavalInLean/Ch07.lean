module

public import NavalInLean.Core

public section

/-! # Ch. 7 · Learning Happiness -/

namespace NavalInLean.Ch07

/-- Claim ("Happiness is being satisfied with what you have. Success comes from
dissatisfaction. Choose."): if happiness is satisfaction (`happy x ↔ satisfied x`) and success
can be produced either by dissatisfaction or by intrinsic play (`successful x ↔ ¬satisfied x ∨ play x`,
as Naval himself reports in Part I), then no person can be both happy and successful. -/
def success_dissatisfaction : Prop :=
  ∀ (happy satisfied play successful : Nat → Prop),
    (∀ x, happy x ↔ satisfied x) →
    (∀ x, successful x ↔ ¬satisfied x ∨ play x) →
    ∀ x, ¬(happy x ∧ successful x)

theorem success_dissatisfaction_counterexample : ¬success_dissatisfaction := by
  intro h
  have h0 := h (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True)
    (fun _ => Iff.rfl) (fun _ => ⟨fun _ => Or.inr trivial, fun _ => trivial⟩) 0
  exact h0 ⟨trivial, trivial⟩

/-- Repair (exact exclusion criterion): under `happy x ↔ satisfied x` and Part I's dual-engine
model `successful x ↔ ¬satisfied x ∨ play x`, happiness and success are mutually exclusive
if and only if satisfaction and intrinsic play never coexist (`∀ x, ¬(satisfied x ∧ play x)`). -/
def success_dissatisfaction_qualified : Prop :=
  ∀ (happy satisfied play successful : Nat → Prop),
    (∀ x, happy x ↔ satisfied x) →
    (∀ x, successful x ↔ ¬satisfied x ∨ play x) →
    ((∀ x, ¬(happy x ∧ successful x)) ↔ (∀ x, ¬(satisfied x ∧ play x)))

theorem success_dissatisfaction_repaired : success_dissatisfaction_qualified := by
  intro happy satisfied play successful hh hs
  constructor
  · intro hno x ⟨hsat, hplay⟩
    exact hno x ⟨(hh x).2 hsat, (hs x).2 (Or.inr hplay)⟩
  · intro hno x ⟨hhap, hsuc⟩
    have hsat : satisfied x := (hh x).1 hhap
    rcases (hs x).1 hsuc with hnsat | hplay
    · exact hnsat hsat
    · exact hno x ⟨hsat, hplay⟩

/-- Unbundled cherry-picking vs wholesale swap: if life traits (`w`, `p`) are separable rather
than indivisibly bundled, then whenever someone beats you on even one trait (`wY < wT ∨ pY < pT`),
the cherry-picked hybrid strictly beats your own bundle—even when you reject a 100% swap. -/
theorem unbundled_cherry_picking :
    ∀ wY pY wT pT : Int,
      (wY < wT ∨ pY < pT) →
      wY + pY < max wY wT + max pY pT := by
  intro wY pY wT pT h
  rcases h with hw | hp <;> omega

/-- Concrete witness of separable traits: you reject a 100% swap (`4 + 9 = 13 > 10 + 2 = 12`)
while strictly preferring the hybrid (`10 + 9 = 19 > 13`). -/
theorem separable_trait_envy :
    ∃ wY pY wT pT : Nat, wT + pT < wY + pY ∧ wY < wT ∧ wY + pY < wT + pY :=
  ⟨4, 9, 10, 2, by decide⟩

/-- The life trifecta: young (time, health, ¬money), middle (¬time, health, money), old
(time, ¬health, money). Each stage holds 2 of 3; none holds all 3. -/
theorem trifecta_stages :
    ∃ stage : Fin 3 → Bool × Bool × Bool,
      (∀ i, ¬((stage i).1 = true ∧ (stage i).2.1 = true ∧ (stage i).2.2 = true)) ∧
      (∃ i, (stage i).1 = true ∧ (stage i).2.1 = true) ∧
      (∃ i, (stage i).2.1 = true ∧ (stage i).2.2 = true) ∧
      (∃ i, (stage i).1 = true ∧ (stage i).2.2 = true) := by
  refine ⟨fun i => match i with
    | ⟨0, _⟩ => (true, true, false)
    | ⟨1, _⟩ => (false, true, true)
    | ⟨2, _⟩ => (true, false, true), ?_, ?_, ?_, ?_⟩
  · intro i
    match i with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
    | ⟨2, _⟩ => simp
  · exact ⟨⟨0, by decide⟩, by decide⟩
  · exact ⟨⟨1, by decide⟩, by decide⟩
  · exact ⟨⟨2, by decide⟩, by decide⟩

def claims : List Claim := [
  { id := "ch07.success-dissatisfaction", chapter := .ch 7, section_ := "Success Does Not Earn Happiness",
    text := "Happiness is being satisfied with what you have; success comes from dissatisfaction; choose between them.",
    kind := .argument, reading := "Model Ch. 7's binary choice alongside Naval's own Part I driver of intrinsic play (successful x ↔ ¬satisfied x ∨ play x). Check whether happiness (satisfied x) and success remain mutually exclusive.",
    prop := some success_dissatisfaction,
    verdict := .repaired success_dissatisfaction_qualified success_dissatisfaction_counterexample success_dissatisfaction_repaired,
    flaw := some .falseDilemma,
    note := "Posing 'Choose' between satisfaction and success omits intrinsic play—the driver Naval himself credits in Part I for his highest-wealth year ('doing things for the sheer fun of it', after early desperation faded). Satisfaction precludes success iff play cannot drive success alongside satisfaction." },
  { id := "ch07.wholesale-swap", chapter := .ch 7, section_ := "Envy Is the Enemy of Happiness",
    text := "Rejecting a 100 percent life swap rules out envy only if traits are indivisible; whenever another person beats you on even one separable trait, the hybrid strictly beats your bundle.",
    kind := .argument, reading := "For additive two-trait bundles (w, p), if wY < wT or pY < pT then wY + pY < max wY wT + max pY pT. The anti-jealousy argument relies on non-separability of a person's traits.",
    prop := some (∀ wY pY wT pT : Int, (wY < wT ∨ pY < pT) → wY + pY < max wY wT + max pY pT),
    verdict := .proved unbundled_cherry_picking },
  { id := "ch07.separable-envy", chapter := .ch 7, section_ := "Envy Is the Enemy of Happiness",
    text := "A concrete bundle (4, 9) beats (10, 2) wholesale (13 > 12) while losing to the hybrid (10, 9) (19 > 13).",
    kind := .framework, reading := "Concrete witness illustrating why rejecting a wholesale swap does not exclude wanting a single separable trait.",
    prop := some (∃ wY pY wT pT : Nat, wT + pT < wY + pY ∧ wY < wT ∧ wY + pY < wT + pY),
    verdict := .witnessed separable_trait_envy },
  { id := "ch07.trifecta", chapter := .ch 7, section_ := "Every Desire Is a Chosen Unhappiness",
    text := "Across youth, middle age and old age, each default stage carries two of time, health and money while missing the third.",
    kind := .framework, reading := "Witness a three-stage Boolean model covering all three pairs while excluding the triple.",
    prop := some (∃ stage : Fin 3 → Bool × Bool × Bool,
      (∀ i, ¬((stage i).1 = true ∧ (stage i).2.1 = true ∧ (stage i).2.2 = true)) ∧
      (∃ i, (stage i).1 = true ∧ (stage i).2.1 = true) ∧
      (∃ i, (stage i).2.1 = true ∧ (stage i).2.2 = true) ∧
      (∃ i, (stage i).1 = true ∧ (stage i).2.2 = true)),
    verdict := .witnessed trifecta_stages },
  { id := "ch07.desire-contract", chapter := .ch 7, section_ := "Every Desire Is a Chosen Unhappiness",
    text := "Desire is a contract you make with yourself to be unhappy until you get what you want.",
    kind := .definition, reading := "Buddhist-inspired psychological framing of desire and peace.",
    verdict := .premise },
  { id := "ch07.three-options", chapter := .ch 7, section_ := "Find Happiness in Acceptance",
    text := "In any situation you can change it, accept it, or leave it; wishing without acting creates misery.",
    kind := .normative, reading := "Practical acceptance heuristic.",
    verdict := .premise },
  { id := "ch07.happiness-skill", chapter := .ch 7, section_ := "Happiness Is Learned",
    text := "Happiness is a skill you can build methodically through habits, presence and interpretation rather than a fixed trait.",
    kind := .empirical, reading := "Core psychological claim of Part II.",
    verdict := .premise },
  { id := "ch07.single-player", chapter := .ch 7, section_ := "Envy Is the Enemy of Happiness",
    text := "Life is fundamentally a single-player game measured on an internal scorecard.",
    kind := .normative, reading := "Framing against social comparison.",
    verdict := .premise },
  { id := "ch07.five-chimps", chapter := .ch 7, section_ := "Happiness Is Built by Habits",
    text := "Your mood and behavior track the five people you spend the most time with.",
    kind := .empirical, reading := "Social-environment heuristic ('five chimps theory').",
    verdict := .premise },
  { id := "ch07.embrace-death", chapter := .ch 7, section_ := "Find Happiness in Acceptance",
    text := "Remembering mortality dissolves ego battles and makes the present moment feel precious.",
    kind := .normative, reading := "Stoic/Buddhist acceptance practice.",
    verdict := .premise }
]

end NavalInLean.Ch07
