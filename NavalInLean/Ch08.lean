module

public import NavalInLean.Core
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

/-! # Ch. 8 · Saving Yourself -/

namespace NavalInLean.Ch08

/-- Combinatorics of uniqueness: even 33 independent binary traits generate over 8.5 billion
distinct profiles, exceeding a 7-billion human population. -/
theorem trait_combinatorics :
    7000000000 < (2 : Nat) ^ 33 := by
  decide

/-- Finset priority capacity bound: if every active priority in `s` requires at least `cMin > 0`
time and the total spent fits inside daily time budget `T`, then at most `T / cMin` priorities
can fit simultaneously. -/
theorem priority_capacity :
    ∀ (s : Finset Nat) (cost : Nat → Nat) (cMin T : Nat),
      0 < cMin →
      (∀ i ∈ s, cMin ≤ cost i) →
      ∑ i ∈ s, cost i ≤ T →
      s.card ≤ T / cMin := by
  intro s cost cMin T hpos hmin hsum
  have h1 : s.card * cMin ≤ ∑ i ∈ s, cost i := by
    calc s.card * cMin = ∑ _i ∈ s, cMin := by simp
      _ ≤ ∑ i ∈ s, cost i := Finset.sum_le_sum hmin
  exact (Nat.le_div_iff_mul_le hpos).2 (Nat.le_trans h1 hsum)

/-- Breaking or building one habit every 6 months over a 10-year horizon (120 months) covers
20 habit transitions. -/
theorem ten_year_habits :
    120 / 6 = 20 := by
  decide

/-- "Freedom to" (external options) and "freedom from" (internal non-reactivity) are distinct:
someone can hold either one without the other. -/
theorem freedom_to_vs_from :
    ∃ freedomTo freedomFrom : Nat → Prop,
      (∃ a, freedomTo a ∧ ¬freedomFrom a) ∧
      (∃ b, ¬freedomTo b ∧ freedomFrom b) := by
  refine ⟨fun n => n = 0, fun n => n = 1, ?_, ?_⟩
  · exact ⟨0, rfl, by omega⟩
  · exact ⟨1, by omega, rfl⟩

def claims : List Claim := [
  { id := "ch08.combinatorics", chapter := .ch 8, section_ := "Choosing to Be Yourself",
    text := "The combinatorics of human DNA and experience easily surpass the number of living humans.",
    kind := .numeric, reading := "Even 33 independent binary traits produce 2^33 = 8,589,934,592 combinations, strictly above 7 billion.",
    prop := some (7000000000 < (2 : Nat) ^ 33),
    verdict := .computed trait_combinatorics },
  { id := "ch08.priority-cap", chapter := .ch 8, section_ := "Exercise",
    text := "Under a finite daily time budget T, if every priority demands at least cMin time, at most T / cMin priorities can fit simultaneously.",
    kind := .argument, reading := "Finset sum bound: if ∀ i ∈ s, cMin ≤ cost i and ∑ cost i ≤ T, then s.card ≤ T / cMin.",
    prop := some (∀ (s : Finset Nat) (cost : Nat → Nat) (cMin T : Nat),
      0 < cMin → (∀ i ∈ s, cMin ≤ cost i) → ∑ i ∈ s, cost i ≤ T → s.card ≤ T / cMin),
    verdict := .proved priority_capacity },
  { id := "ch08.ten-year-habits", chapter := .ch 8, section_ := "Choosing to Build Yourself",
    text := "Replacing a habit every 6 months over a 10-year fitness journey equals 20 habit cycles.",
    kind := .numeric, reading := "Exact division check: 120 months / 6 months = 20 cycles.",
    prop := some (120 / 6 = 20),
    verdict := .computed ten_year_habits },
  { id := "ch08.freedom-two-kinds", chapter := .ch 8, section_ := "Choosing to Free Yourself",
    text := "External 'freedom to' and internal 'freedom from' are independent states: having one does not imply the other.",
    kind := .framework, reading := "Witness an agent with external options but internal reactivity, and another with internal calm under external constraints.",
    prop := some (∃ freedomTo freedomFrom : Nat → Prop,
      (∃ a, freedomTo a ∧ ¬freedomFrom a) ∧ (∃ b, ¬freedomTo b ∧ freedomFrom b)),
    verdict := .witnessed freedom_to_vs_from },
  { id := "ch08.sugar-fat", chapter := .ch 8, section_ := "Diet",
    text := "Dietary fat drives satiety while sugar drives hunger, and the sugar effect dominates when combined.",
    kind := .empirical, reading := "Empirical nutrition claim; requires physiological evidence rather than logic.",
    verdict := .premise },
  { id := "ch08.bed-meditation", chapter := .ch 8, section_ := "Meditation + Mental Strength",
    text := "Meditating in bed leads either to deep meditation or to sleep.",
    kind := .normative, reading := "Practical habit hack (assumes insomnia does not prevent both).",
    verdict := .premise },
  { id := "ch08.save-yourself", chapter := .ch 8, section_ := "Saving Yourself",
    text := "Doctors, teachers, mentors and trainers cannot save you without your own responsibility and daily habits.",
    kind := .normative, reading := "Agency thesis opening the 'Saving Yourself' chapter.",
    verdict := .premise },
  { id := "ch08.health-first", chapter := .ch 8, section_ := "Choosing to Care for Yourself",
    text := "Physical health sits as the #1 daily priority ahead of work, happiness and other commitments.",
    kind := .normative, reading := "Personal priority hierarchy.",
    verdict := .premise },
  { id := "ch08.impatience-actions", chapter := .ch 8, section_ := "Choosing to Build Yourself",
    text := "Be impatient with actions and patient with results, because inspiration is perishable while complex systems adapt slowly.",
    kind := .normative, reading := "Execution and compounding heuristic.",
    verdict := .premise },
  { id := "ch08.systems-not-goals", chapter := .ch 8, section_ := "Choosing to Grow Yourself",
    text := "Design environments and systems that make success statistically likely rather than fixating on isolated goals.",
    kind := .normative, reading := "Systems-design principle adapted from Scott Adams.",
    verdict := .premise },
  { id := "ch08.meditation-inbox", chapter := .ch 8, section_ := "Meditation + Mental Strength",
    text := "Unresisted silent observation lets unresolved thoughts surface and clear toward a mental 'inbox zero'.",
    kind := .empirical, reading := "Experiential claim about daily silent meditation.",
    verdict := .premise }
]

end NavalInLean.Ch08
