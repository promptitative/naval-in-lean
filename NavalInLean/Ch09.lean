module

public import NavalInLean.Core
public import Mathlib.Data.Finset.Card

public section

/-! # Ch. 9 · Philosophy & Life Formulas -/

namespace NavalInLean.Ch09

/-- Life Formulas I (2008) describes `Wealth = Income + Wealth * (Return on Investment)` as an
informal algorithm rather than a static definition. Read as a period-to-period stock-flow update
`W_next = W + I + W * r`, wealth grows strictly whenever income or return on positive capital is
positive. -/
theorem wealth_recurrence :
    ∀ W I r : Nat, (0 < I ∨ (0 < W ∧ 0 < r)) →
      W < W + I + W * r := by
  intro W I r h
  rcases h with hI | ⟨hW, hr⟩
  · omega
  · have hmul : 0 < W * r := Nat.mul_pos hW hr
    omega

private lemma finite_strict_order_has_minimal {α : Type} [DecidableEq α]
    (prior : α → α → Prop)
    (hirr : ∀ x, ¬prior x x)
    (htrans : ∀ x y z, prior x y → prior y z → prior x z) :
    ∀ (s : Finset α), s.Nonempty → ∃ b ∈ s, ∀ y ∈ s, ¬prior y b := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro h; cases h with | intro x hx => exact absurd hx (Finset.notMem_empty x)
  | @insert a s ha ih =>
    intro _
    by_cases hs : s.Nonempty
    · rcases ih hs with ⟨b, hbs, hmin⟩
      by_cases hab : prior a b
      · refine ⟨a, Finset.mem_insert_self a s, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with hya | hys
        · subst hya; exact hirr y
        · intro hya
          exact hmin y hys (htrans y a b hya hab)
      · refine ⟨b, Finset.mem_insert_of_mem hbs, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with hya | hys
        · subst hya; exact hab
        · exact hmin y hys
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hse
      refine ⟨a, Finset.mem_singleton_self a, fun y hy => ?_⟩
      rw [Finset.mem_singleton.mp hy]
      exact hirr a

/-- Agrippa's trilemma / "turtles all the way down": on any nonempty finite set `s` of reasons
under a strict (irreflexive, transitive) justification order `prior`, there MUST exist an
ungrounded bottom element `b ∈ s`. Therefore, demanding a strictly deeper reason inside `s` for
every reason (`∀ x ∈ s, ∃ y ∈ s, prior y x`) is mathematically impossible on any finite set. -/
theorem meaning_regress :
    ∀ (s : Finset Nat) (prior : Nat → Nat → Prop),
      s.Nonempty →
      (∀ x, ¬prior x x) →
      (∀ x y z, prior x y → prior y z → prior x z) →
      ¬(∀ x ∈ s, ∃ y ∈ s, prior y x) := by
  intro s prior hne hirr htrans hall
  rcases finite_strict_order_has_minimal prior hirr htrans s hne with ⟨b, hbs, hmin⟩
  rcases hall b hbs with ⟨y, hys, hyb⟩
  exact hmin y hys hyb

/-- Second Law dissipation bound: any organism locally decreasing entropy (`dLocal < 0`) while
obeying non-decreasing global entropy (`0 ≤ dLocal + dEnv`) must dissipate at least `-dLocal`
entropy into its environment, and `k` such strictly dissipative systems scale global entropy
upward by `k * (dLocal + dEnv) > 0`. -/
theorem entropy_dissipation_bound :
    ∀ (dLocal dEnv : Int) (k : Nat),
      dLocal < 0 → 0 ≤ dLocal + dEnv →
      -dLocal ≤ dEnv ∧ (0 < dLocal + dEnv → 0 < k → 0 < (k : Int) * (dLocal + dEnv)) := by
  intro dLocal dEnv k _ htot
  constructor
  · omega
  · intro hpos hk
    have hkpos : (0 : Int) < (k : Int) := by omega
    exact Int.mul_pos hkpos hpos

def claims : List Claim := [
  { id := "ch09.wealth-recurrence", chapter := .ch 9, section_ := "Naval's Writing · Life Formulas I",
    text := "Read as a period-to-period update ('algorithms for success', not static definitions), adding income and investment returns strictly grows wealth.",
    kind := .argument, reading := "Model the 2008 note 'Wealth = Income + Wealth * (Return on Investment)' as the update step W_next = W + I + W * r over natural numbers.",
    prop := some (∀ W I r : Nat, (0 < I ∨ (0 < W ∧ 0 < r)) → W < W + I + W * r),
    verdict := .proved wealth_recurrence },
  { id := "ch09.meaning-regress", chapter := .ch 9, section_ := "The Meanings of Life",
    text := "Under an irreflexive, transitive 'why?' relation, no nonempty finite set of meanings can give every meaning a strictly deeper reason inside the set.",
    kind := .argument, reading := "Formalizes Naval's 'turtles all the way down' argument via finite strict-order minimality: avoiding infinite regress requires either a stopping point or a cycle.",
    prop := some (∀ (s : Finset Nat) (prior : Nat → Nat → Prop),
      s.Nonempty → (∀ x, ¬prior x x) → (∀ x y z, prior x y → prior y z → prior x z) →
      ¬(∀ x ∈ s, ∃ y ∈ s, prior y x)),
    verdict := .proved meaning_regress },
  { id := "ch09.entropy", chapter := .ch 9, section_ := "The Meanings of Life",
    text := "Any living system that locally lowers entropy under the second law must export at least that much entropy to its environment, scaling global entropy upward across k dissipative systems.",
    kind := .argument, reading := "Necessary dissipation bound: dLocal < 0 and 0 ≤ dLocal + dEnv imply -dLocal ≤ dEnv, and positive net dissipation scales strictly with k > 0.",
    prop := some (∀ (dLocal dEnv : Int) (k : Nat),
      dLocal < 0 → 0 ≤ dLocal + dEnv →
      -dLocal ≤ dEnv ∧ (0 < dLocal + dEnv → 0 < k → 0 < (k : Int) * (dLocal + dEnv))),
    verdict := .proved entropy_dissipation_bound },
  { id := "ch09.peer-hierarchy", chapter := .ch 9, section_ := "Live by Your Values",
    text := "Only cultivate peer relationships rather than hierarchical ones where one person sits above another.",
    kind := .normative, reading := "Personal relational value commitment.",
    verdict := .premise },
  { id := "ch09.present-only", chapter := .ch 9, section_ := "The Present Is All We Have",
    text := "The past is memory and the future is unverified; only the present moment is directly experienced.",
    kind := .empirical, reading := "Philosophical claim about subjective presence.",
    verdict := .premise },
  { id := "ch09.rational-buddhism", chapter := .ch 9, section_ := "Rational Buddhism",
    text := "Keep verifiable internal practices from Buddhism while rejecting unfalsifiable metaphysical claims, reconciling internal work with evolution.",
    kind := .framework, reading := "Personal philosophical synthesis.",
    verdict := .premise },
  { id := "ch09.core-values", chapter := .ch 9, section_ := "Live by Your Values",
    text := "Honesty, long-term dealing, peer relationships and dropping anger serve as non-negotiable filters for relationships and work.",
    kind := .normative, reading := "Personal value commitments.",
    verdict := .premise },
  { id := "ch09.child-meaning", chapter := .ch 9, section_ := "Live by Your Values",
    text := "Having a child shifts what feels most important outside oneself and dissolves abstract angst over meaning.",
    kind := .empirical, reading := "Personal observation on parenthood and values.",
    verdict := .premise }
]

end NavalInLean.Ch09
