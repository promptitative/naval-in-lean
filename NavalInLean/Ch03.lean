module

public import NavalInLean.Core

public section

/-! # Ch. 3 · Leverage & Paid for Judgment -/

namespace NavalInLean.Ch03

/-- Leverage multiplies judgment symmetrically: it magnifies positive judgment upward AND
magnifies negative judgment downward. -/
theorem leverage_amplifies_sign :
    ∀ L j : Int, 1 < L →
      (0 < j → j < L * j) ∧ (j < 0 → L * j < j) := by
  intro L j hL
  constructor
  · intro hj
    have h1 : 1 * j < L * j := Int.mul_lt_mul_of_pos_right hL hj
    simpa using h1
  · intro hj
    have h1 : 1 * (-j) < L * (-j) := Int.mul_lt_mul_of_pos_right hL (by omega)
    have hneg : L * (-j) = -(L * j) := Int.mul_neg L j
    omega

/-- Zero marginal cost of replication (`m = 0`) vs positive unit cost (`m > 0`):
(1) Positive unit cost imposes an asymptotic unit-cost floor `m ≤ (F + m * n) / n`.
(2) Even when fixed development cost `F_code` exceeds `F_phys`, zero-marginal-cost products
become strictly cheaper beyond a finite crossover volume `N`. -/
theorem zero_marginal_cost_scaling :
    (∀ F m n : Nat, 0 < n → m ≤ (F + m * n) / n) ∧
    (∀ F_code F_phys m : Nat, 0 < m → ∃ N : Nat, ∀ n : Nat, N ≤ n → F_code < F_phys + m * n) := by
  constructor
  · intro F m n hn
    have h1 : m * n ≤ F + m * n := Nat.le_add_left (m * n) F
    exact (Nat.le_div_iff_mul_le hn).2 h1
  · intro F_code F_phys m hm
    refine ⟨F_code + 1, fun n hn => ?_⟩
    have h1 : n ≤ m * n := Nat.le_mul_of_pos_left n hm
    omega

/-- Permissionless vs permissioned gatekeepers: if each independent gatekeeper approves with
probability `p / 100` (`0 < p < 100`), passing `k ≥ 1` gatekeepers strictly lowers approval
odds below 100% (`p^k < 100^k`) and every extra gatekeeper strictly lowers odds further. -/
theorem permissionless_gatekeepers :
    ∀ p k : Nat, 0 < p → p < 100 → 0 < k →
      p ^ k < 100 ^ k ∧ p ^ (k + 1) * 100 < p ^ k * 100 * 100 := by
  intro p k hp hlt hk
  constructor
  · exact Nat.pow_lt_pow_left hlt (Nat.ne_of_gt hk)
  · have hpk : 0 < p ^ k := Nat.pow_pos hp
    have h1 : p ^ k * p < p ^ k * 100 := Nat.mul_lt_mul_of_pos_left hlt hpk
    have h2 : p ^ k * p * 100 < p ^ k * 100 * 100 := Nat.mul_lt_mul_of_pos_right h1 (by decide)
    simpa [Nat.pow_succ] using h2

/-- With disconnected input and output, a smaller time input at higher leverage can strictly
outproduce a larger unleveraged effort. -/
theorem leverage_beats_hours :
    ∃ h1 L1 h2 L2 : Nat, h1 < h2 ∧ h2 * L2 < h1 * L1 :=
  ⟨1, 1000, 10, 1, by decide⟩

private theorem foldl_mul_zero (xs : List Nat) : xs.foldl (· * ·) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons, Nat.zero_mul]
    exact ih

/-- Risk of ruin is a trajectory-absorbing state: if a `0` (total wipeout) appears anywhere in
a multi-period multiplicative sequence `factors`, final wealth collapses to `0` regardless of
all past or future multipliers. -/
theorem ruin_is_absorbing :
    ∀ (start : Nat) (factors : List Nat), 0 ∈ factors →
      factors.foldl (· * ·) start = 0 := by
  intro start factors hmem
  induction factors generalizing start with
  | nil => cases hmem
  | cons x rest ih =>
    simp only [List.foldl_cons]
    cases hmem with
    | head =>
      simp only [Nat.mul_zero]
      exact foldl_mul_zero rest
    | tail _ hrest =>
      exact ih (start * x) hrest

/-- Avoiding a ruinous gamble dominates a higher single-round payoff once a single wipeout
absorbs wealth to zero. -/
theorem survival_beats_ruin :
    ∃ safeReturn riskyGain : Nat,
      0 < safeReturn ∧ safeReturn < riskyGain ∧
      0 < safeReturn * safeReturn ∧ 0 * riskyGain = 0 :=
  ⟨2, 10, by decide⟩

def claims : List Claim := [
  { id := "ch03.leverage-sign", chapter := .ch 3, section_ := "Find a Position of Leverage",
    text := "Leverage is a force multiplier for judgment: it amplifies positive judgment upward and negative judgment downward.",
    kind := .argument, reading := "Model outcome as L * j over integers with leverage L > 1. Positive j gives L * j > j; negative j gives L * j < j.",
    prop := some (∀ L j : Int, 1 < L → (0 < j → j < L * j) ∧ (j < 0 → L * j < j)),
    verdict := .proved leverage_amplifies_sign },
  { id := "ch03.zero-marginal", chapter := .ch 3, section_ := "Find a Position of Leverage",
    text := "Positive marginal cost imposes a unit-cost floor m, whereas zero-marginal-cost products (code and media) overtake any fixed-cost disadvantage past a finite volume.",
    kind := .argument, reading := "Prove both m ≤ (F + m * n) / n for n > 0 and existence of a crossover scale N beyond which F_code < F_phys + m * n.",
    prop := some ((∀ F m n : Nat, 0 < n → m ≤ (F + m * n) / n) ∧
      (∀ F_code F_phys m : Nat, 0 < m → ∃ N : Nat, ∀ n : Nat, N ≤ n → F_code < F_phys + m * n)),
    verdict := .proved zero_marginal_cost_scaling },
  { id := "ch03.permissionless-gatekeepers", chapter := .ch 3, section_ := "Find a Position of Leverage",
    text := "Each independent gatekeeper with sub-100% approval odds strictly compounds rejection risk compared with permissionless code and media.",
    kind := .argument, reading := "Model k independent gatekeepers each approving with probability p/100 (0 < p < 100). Prove p^k < 100^k and strict decay at k + 1.",
    prop := some (∀ p k : Nat, 0 < p → p < 100 → 0 < k →
      p ^ k < 100 ^ k ∧ p ^ (k + 1) * 100 < p ^ k * 100 * 100),
    verdict := .proved permissionless_gatekeepers },
  { id := "ch03.leverage-hours", chapter := .ch 3, section_ := "Find a Position of Leverage",
    text := "When leverage disconnects inputs from outputs, fewer hours at high leverage can outproduce many unleveraged hours.",
    kind := .framework, reading := "Witness 1 hour at 1,000x leverage exceeding 10 hours at 1x leverage.",
    prop := some (∃ h1 L1 h2 L2 : Nat, h1 < h2 ∧ h2 * L2 < h1 * L1),
    verdict := .witnessed leverage_beats_hours },
  { id := "ch03.ruin-absorbing", chapter := .ch 3, section_ := "Find a Position of Leverage",
    text := "Total ruin anywhere in a compounding trajectory wipes out all prior and subsequent multipliers.",
    kind := .argument, reading := "Prove over an arbitrary finite list of multiplicative return factors that 0 ∈ factors forces factors.foldl (· * ·) start = 0.",
    prop := some (∀ (start : Nat) (factors : List Nat), 0 ∈ factors →
      factors.foldl (· * ·) start = 0),
    verdict := .proved ruin_is_absorbing },
  { id := "ch03.survival-ruin", chapter := .ch 3, section_ := "Find a Position of Leverage",
    text := "A modest compounding return that stays non-zero beats a higher-upside bet once a single wipeout occurs.",
    kind := .framework, reading := "Exhibit a positive two-step compounding path alongside a ruined path whose zero wealth cannot recover.",
    prop := some (∃ safeReturn riskyGain : Nat,
      0 < safeReturn ∧ safeReturn < riskyGain ∧
      0 < safeReturn * safeReturn ∧ 0 * riskyGain = 0),
    verdict := .witnessed survival_beats_ruin },
  { id := "ch03.three-leverages", chapter := .ch 3, section_ := "Find a Position of Leverage",
    text := "Business leverage comes in three classes: labor, capital, and products with zero marginal cost of replication (code and media).",
    kind := .framework, reading := "Taxonomy dividing permissioned leverage (labor, capital) from permissionless leverage (code, media).",
    verdict := .premise },
  { id := "ch03.labor-messy", chapter := .ch 3, section_ := "Find a Position of Leverage",
    text := "Labor is the oldest and messiest form of leverage; code and media are permissionless and behind the newest fortunes.",
    kind := .empirical, reading := "Historical and managerial claim about modern wealth creation.",
    verdict := .premise },
  { id := "ch03.athlete-sprints", chapter := .ch 3, section_ := "Find a Position of Leverage",
    text := "Knowledge workers function like athletes—train, sprint, rest and reassess—rather than fitting a 40-hour industrial week.",
    kind := .normative, reading := "Work-rhythm recommendation for leveraged creative roles.",
    verdict := .premise },
  { id := "ch03.credibility-buffett", chapter := .ch 3, section_ := "Get Paid for Your Judgment",
    text := "Demonstrated judgment with public accountability attracts large capital leverage, as seen with Warren Buffett.",
    kind := .empirical, reading := "Empirical observation on capital allocation and track records.",
    verdict := .premise }
]

end NavalInLean.Ch03
