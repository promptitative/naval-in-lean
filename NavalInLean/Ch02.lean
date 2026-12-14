module

public import NavalInLean.Core

public section

/-! # Ch. 2 · Compounding, Accountability & Equity -/

namespace NavalInLean.Ch02

/-- 30% annual compounding for 30 years exceeds 2,619x (> 2,000x, "thousands of times"). -/
theorem compounding_30_years :
    2619 * (10 : Nat) ^ 30 < (13 : Nat) ^ 30 ∧ (13 : Nat) ^ 30 < 2620 * (10 : Nat) ^ 30 := by
  decide

/-- 100 users growing 20% per month crosses 1,000,000 users in 51 months. -/
theorem users_20pct_monthly :
    100 * (6 : Nat) ^ 50 < 1000000 * (5 : Nat) ^ 50 ∧
    1000000 * (5 : Nat) ^ 51 < 100 * (6 : Nat) ^ 51 := by
  decide

/-- Simple 10% compounding steps quoted in the book: $1 -> $1.10 -> $1.21 -> $1.331. -/
theorem compounding_10_steps :
    1000 * 11 / 10 = 1100 ∧ 1100 * 11 / 10 = 1210 ∧ 1210 * 11 / 10 = 1331 := by
  decide

private theorem two_pow_gt_sq : ∀ t : Nat, 5 ≤ t → t * t < 2 ^ t := by
  intro t ht
  induction ht with
  | refl => decide
  | @step k hk ih =>
    have hstep : (k + 1) * (k + 1) ≤ 2 * (k * k) := by
      have : 2 * k + 1 ≤ k * k := by
        have hk5 : 5 ≤ k := hk
        have : 5 * k ≤ k * k := Nat.mul_le_mul_right k hk5
        omega
      calc (k + 1) * (k + 1) = k * k + (2 * k + 1) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
            omega
        _ ≤ k * k + k * k := Nat.add_le_add_left this _
        _ = 2 * (k * k) := by omega
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    change (k + 1) * (k + 1) < 2 ^ (k + 1)
    omega

/-- Exponential equity compounding eventually overtakes any fixed linear wage stream `t * wage`,
whereas zero-hour wage work pays `0`. -/
theorem compounding_beats_linear_wage :
    ∀ wage P : Nat, 0 < P →
      wage * 0 = 0 ∧ ∃ t : Nat, t * wage < P * 2 ^ t := by
  intro wage P hP
  refine ⟨Nat.mul_zero wage, max 5 (wage + 1), ?_⟩
  let t := max 5 (wage + 1)
  have ht5 : 5 ≤ t := Nat.le_max_left 5 (wage + 1)
  have htw : wage < t := Nat.lt_of_lt_of_le (Nat.lt_succ_self wage) (Nat.le_max_right 5 (wage + 1))
  have hsq : t * t < 2 ^ t := two_pow_gt_sq t ht5
  have h1 : t * wage ≤ t * t := Nat.mul_le_mul_left t (Nat.le_of_lt htw)
  have h2 : 2 ^ t ≤ P * 2 ^ t := Nat.le_mul_of_pos_left (2 ^ t) hP
  exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le hsq h2)

/-- Multi-period solvency vs finite-time depletion: when passive return covers burn, wealth
stays at or above its starting level forever; when passive return falls short of burn, any
finite nest egg is exhausted in finitely many periods. -/
theorem passive_solvency_threshold :
    ∀ wealth passive burn : Nat,
      (burn ≤ passive → ∀ t : Nat, wealth ≤ wealth + t * (passive - burn)) ∧
      (passive < burn → ∃ t : Nat, wealth ≤ t * (burn - passive)) := by
  intro wealth passive burn
  constructor
  · intro _ t; omega
  · intro hlt
    refine ⟨wealth, ?_⟩
    have hpos : 0 < burn - passive := by omega
    exact Nat.le_mul_of_pos_right wealth hpos

/-- A high wage earner who saves surplus above burn can purchase equity and enter ownership,
reconciling "renting time won't make you rich" with "buying stock as a small shareholder." -/
theorem wage_to_equity_bridge :
    ∃ wage hours burn equityPrice shares : Nat,
      0 < shares ∧ burn + shares * equityPrice ≤ wage * hours :=
  ⟨200, 2000, 100000, 100, 3000, by decide⟩

/-- Equity carries residual upside above fixed debt (`value - debt`), debt caps payout at
`min value debt`, the two partition firm value (`min V D + (V - D) = V`), and equity upside
is unbounded as firm value grows. -/
theorem equity_vs_debt_payoff :
    (∀ value debt : Nat, min value debt + (value - debt) = value) ∧
    (∀ debt M : Nat, ∃ value : Nat, M < value - debt) := by
  constructor
  · intro value debt; omega
  · intro debt M; exact ⟨debt + M + 1, by omega⟩

/-- Reallocating positive effort `wasted` from 1x non-compounding return into a compounding
channel with multiplier `g > 1` strictly increases total output. -/
theorem reallocate_to_compounding :
    ∀ kept wasted g : Nat, 0 < wasted → 1 < g →
      kept * g + wasted < (kept + wasted) * g := by
  intro kept wasted g hw hg
  have hmul : wasted * 1 < wasted * g := Nat.mul_lt_mul_of_pos_left hg hw
  rw [Nat.add_mul, Nat.mul_one] at *
  omega

def claims : List Claim := [
  { id := "ch02.compounding-30", chapter := .ch 2, section_ := "Compound Interest (Building Judgment)",
    text := "Compounding at 30 percent a year for 30 years yields thousands of times your money.",
    kind := .numeric, reading := "Exact integer check of (13/10)^30 from the Compound Interest section. The ratio lies strictly between 2,619 and 2,620.",
    prop := some (2619 * (10 : Nat) ^ 30 < (13 : Nat) ^ 30 ∧
      (13 : Nat) ^ 30 < 2620 * (10 : Nat) ^ 30),
    verdict := .computed compounding_30_years },
  { id := "ch02.users-20pct", chapter := .ch 2, section_ := "Compound Interest (Building Judgment)",
    text := "A business with 100 users growing 20 percent per month stacks up to millions of users.",
    kind := .numeric, reading := "Exact integer check of 100 * (6/5)^t. It sits below 1,000,000 at month 50 and crosses 1,000,000 at month 51 (just over 4 years).",
    prop := some (100 * (6 : Nat) ^ 50 < 1000000 * (5 : Nat) ^ 50 ∧
      1000000 * (5 : Nat) ^ 51 < 100 * (6 : Nat) ^ 51),
    verdict := .computed users_20pct_monthly },
  { id := "ch02.compounding-10", chapter := .ch 2, section_ := "Compound Interest (Building Judgment)",
    text := "At 10 percent a year, $1 becomes $1.10, then $1.21, then $1.33.",
    kind := .numeric, reading := "Exact arithmetic in tenths of a cent: 1000 -> 1100 -> 1210 -> 1331 ($1.331, rounded to $1.33 in the text).",
    prop := some (1000 * 11 / 10 = 1100 ∧ 1100 * 11 / 10 = 1210 ∧ 1210 * 11 / 10 = 1331),
    verdict := .computed compounding_10_steps },
  { id := "ch02.linear-wage", chapter := .ch 2, section_ := "Build or Buy Equity in a Business",
    text := "Pure hourly work pays zero when hours stop, while exponential equity compounding eventually overtakes any fixed linear wage stream.",
    kind := .argument, reading := "Compare cumulative linear wage t * wage against compounding equity P * 2^t (for any positive starting equity P > 0) and zero-hour pay wage * 0 = 0.",
    prop := some (∀ wage P : Nat, 0 < P → wage * 0 = 0 ∧ ∃ t : Nat, t * wage < P * 2 ^ t),
    verdict := .proved compounding_beats_linear_wage },
  { id := "ch02.passive-freedom", chapter := .ch 2, section_ := "Find Work That Feels Like Play",
    text := "When passive returns cover burn rate, wealth is sustained indefinitely with zero hours worked; when they fall short, any finite savings deplete in finite time.",
    kind := .argument, reading := "Compare multi-period balance under burn ≤ passive versus passive < burn.",
    prop := some (∀ wealth passive burn : Nat,
      (burn ≤ passive → ∀ t : Nat, wealth ≤ wealth + t * (passive - burn)) ∧
      (passive < burn → ∃ t : Nat, wealth ≤ t * (burn - passive))),
    verdict := .proved passive_solvency_threshold },
  { id := "ch02.wage-to-equity", chapter := .ch 2, section_ := "Build or Buy Equity in a Business",
    text := "Renting out your time cannot itself produce passive income, yet saving surplus wages can purchase equity shares.",
    kind := .framework, reading := "Witness a salaried worker whose wage income exceeds burn rate by enough to buy positive equity shares, showing Naval's advice to avoid pure wage dependence is compatible with using a salary as a starting bridge.",
    prop := some (∃ wage hours burn equityPrice shares : Nat,
      0 < shares ∧ burn + shares * equityPrice ≤ wage * hours),
    verdict := .witnessed wage_to_equity_bridge },
  { id := "ch02.equity-debt", chapter := .ch 2, section_ := "Build or Buy Equity in a Business",
    text := "Debt and equity partition firm value, with debt capped at face value and equity holding unbounded residual upside.",
    kind := .argument, reading := "Model a firm with value V and fixed debt D: debt receives min(V, D), equity receives V - D, their sum equals V, and equity exceeds any bound M for sufficiently large V.",
    prop := some ((∀ value debt : Nat, min value debt + (value - debt) = value) ∧
      (∀ debt M : Nat, ∃ value : Nat, M < value - debt)),
    verdict := .proved equity_vs_debt_payoff },
  { id := "ch02.reallocate-99", chapter := .ch 2, section_ := "Play Long-Term Games with Long-Term People",
    text := "Shifting effort out of 1x non-compounding work into a compounding activity (g > 1) strictly raises total output.",
    kind := .argument, reading := "Compare kept * g + wasted * 1 against (kept + wasted) * g for wasted > 0 and g > 1.",
    prop := some (∀ kept wasted g : Nat, 0 < wasted → 1 < g →
      kept * g + wasted < (kept + wasted) * g),
    verdict := .proved reallocate_to_compounding },
  { id := "ch02.reputation-compound", chapter := .ch 2, section_ := "Play Long-Term Games with Long-Term People",
    text := "Compound interest applies to reputation and trusted business relationships over decades.",
    kind := .empirical, reading := "Empirical observation on trust and repeated-game payoffs.",
    verdict := .premise },
  { id := "ch02.accountability-name", chapter := .ch 2, section_ := "Take on Accountability",
    text := "Taking business risks under your own name creates credibility, equity and leverage, while modern bankruptcy limits downside.",
    kind := .normative, reading := "Risk-reward advice grounded in Silicon Valley legal and social norms.",
    verdict := .premise },
  { id := "ch02.partner-traits", chapter := .ch 2, section_ := "How to Get Rich",
    text := "Pick business partners with high intelligence, energy and above all integrity; avoid cynics and pessimists.",
    kind := .normative, reading := "Partner-selection heuristic.",
    verdict := .premise }
]

end NavalInLean.Ch02
