module

public import NavalInLean.Core

public section

/-! # Background & Tweetstorm (*How to Get Rich (Without Getting Lucky)*) -/

namespace NavalInLean.Intro

/-- Repeating a higher-probability skill strategy (`p_skill > p_luck`) widens the gap
exponentially across `k` independent ventures, and Naval's 999/1,000 vs 50/1,000 benchmark
cuts failure count by 950x. -/
theorem skill_not_luck :
    (∀ p_luck p_skill k : Nat, 0 < k → p_luck < p_skill → p_luck ^ k < p_skill ^ k) ∧
    (1000 - 50 = 950 * (1000 - 999)) := by
  constructor
  · intro p_luck p_skill k hk hlt
    exact Nat.pow_lt_pow_left hlt (Nat.ne_of_gt hk)
  · decide

theorem build_and_sell_partition :
    ∃ canBuild canSell : Nat → Prop,
      (∃ x, canBuild x ∧ ¬canSell x) ∧
      (∃ x, ¬canBuild x ∧ canSell x) ∧
      (∃ x, canBuild x ∧ canSell x) := by
  refine ⟨fun n => n = 0 ∨ n = 2, fun n => n = 1 ∨ n = 2, ?_, ?_, ?_⟩
  · exact ⟨0, Or.inl rfl, by omega⟩
  · exact ⟨1, by omega, Or.inl rfl⟩
  · exact ⟨2, Or.inr rfl, Or.inr rfl⟩

/-- Exact positivity criterion for a multiplicative three-pillar model: specific knowledge,
accountability and leverage yield a positive product iff all three are strictly positive. -/
theorem three_pillars_product :
    ∀ sk acc lev : Nat,
      (0 < sk * acc * lev ↔ 0 < sk ∧ 0 < acc ∧ 0 < lev) := by
  intro sk acc lev
  constructor
  · intro h
    have h12 : 0 < sk * acc := Nat.pos_of_mul_pos_right h
    have h3 : 0 < lev := Nat.pos_of_mul_pos_left h
    exact ⟨Nat.pos_of_mul_pos_right h12, Nat.pos_of_mul_pos_left h12, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3

def claims : List Claim := [
  { id := "intro.wealth-def", chapter := .intro, section_ := "How to Get Rich",
    text := "Wealth is assets that earn while you sleep; money transfers time and wealth; status is rank in the social hierarchy.",
    kind := .definition, reading := "Three foundational definitions opening the tweetstorm.",
    verdict := .premise },
  { id := "intro.skill-not-luck", chapter := .intro, section_ := "Understand How Wealth Is Created",
    text := "Raising per-venture success probability compounds strictly across repeated trials, and moving from 50/1,000 (luck) to 999/1,000 cuts failures by 950x.",
    kind := .argument, reading := "Monotonicity of p^k for k > 0 alongside exact arithmetic on Naval's 50 vs 999 out of 1,000 universes benchmark.",
    prop := some ((∀ p_luck p_skill k : Nat, 0 < k → p_luck < p_skill → p_luck ^ k < p_skill ^ k) ∧
      (1000 - 50 = 950 * (1000 - 999))),
    verdict := .proved skill_not_luck },
  { id := "intro.build-sell", chapter := .intro, section_ := "How to Get Rich",
    text := "Building and selling are independent capabilities: someone can hold either alone or both together.",
    kind := .framework, reading := "Witness three agents covering builder-only, seller-only and both.",
    prop := some (∃ canBuild canSell : Nat → Prop,
      (∃ x, canBuild x ∧ ¬canSell x) ∧
      (∃ x, ¬canBuild x ∧ canSell x) ∧
      (∃ x, canBuild x ∧ canSell x)),
    verdict := .witnessed build_and_sell_partition },
  { id := "intro.pillars", chapter := .intro, section_ := "How to Get Rich",
    text := "In a multiplicative model of specific knowledge, accountability and leverage, the product is strictly positive if and only if every pillar is strictly positive.",
    kind := .framework, reading := "Model the three pillars as natural-number factors multiplied together. The book states their combination qualitatively; the iff captures necessity and sufficiency.",
    prop := some (∀ sk acc lev : Nat, (0 < sk * acc * lev ↔ 0 < sk ∧ 0 < acc ∧ 0 < lev)),
    verdict := .proved three_pillars_product },
  { id := "intro.ethical-wealth", chapter := .intro, section_ := "How to Get Rich",
    text := "Ethical wealth creation is possible, and secretly despising wealth makes it elude you.",
    kind := .empirical, reading := "Normative and psychological claim about attitude toward wealth creation.",
    verdict := .premise },
  { id := "intro.hard-work-direction", chapter := .intro, section_ := "Understand How Wealth Is Created",
    text := "Knowing what to work on, who to work with and when matters more than raw hours of hard work.",
    kind := .empirical, reading := "General claim about return on effort in modern economies.",
    verdict := .premise },
  { id := "intro.get-rich-quick", chapter := .intro, section_ := "How to Get Rich",
    text := "Get-rich-quick schemes enrich the seller rather than the buyer.",
    kind := .empirical, reading := "Empirical generalization about commercial wealth schemes.",
    verdict := .premise }
]

end NavalInLean.Intro
