module

public import NavalInLean.Core
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

/-! # Ch. 4 · Prioritize, Status Games & Luck -/

namespace NavalInLean.Ch04

/-- Claim: outsourcing any 1-hour task that costs less than an arbitrarily high aspirational
hourly rate `asp` leaves you financially ahead (`cost ≤ real` marginal value of the freed hour). -/
def hourly_rate : Prop :=
  ∀ real cost asp : Nat,
    real < asp → cost < asp → cost ≤ real

theorem hourly_rate_counterexample : ¬hourly_rate := by
  intro h
  have := h 1000 2000 5000 (by decide) (by decide)
  omega

/-- Repair (unique optimal cutoff + finite-bankroll drain):
(1) The unique outsourcing threshold `T` that accepts every net-positive task and rejects every
net-negative task is `T = v`, your actual expected marginal value of the freed hour (including
equity/nonlinear upside).
(2) Any recurring task in the inflated dead zone `v < cost < asp` drains any finite bankroll in
finitely many hours—colliding with "avoid risk of ruin" when applied before you have money. -/
def hourly_rate_qualified : Prop :=
  (∀ v T : Nat, (∀ cost : Nat, cost < T ↔ 0 < (v : Int) - (cost : Int)) ↔ T = v) ∧
  (∀ v cost asp bankroll : Nat, v < cost → cost < asp → ∃ n : Nat, bankroll < n * (cost - v))

theorem hourly_rate_repaired : hourly_rate_qualified := by
  constructor
  · intro v T
    constructor
    · intro h
      have h1 : ¬(v < T) := by
        intro hv
        have := (h v).1 hv
        omega
      have h2 : ¬(T < v) := by
        intro hT
        have : 0 < (v : Int) - (T : Int) := by omega
        have := (h T).2 this
        omega
      omega
    · intro hEq cost
      rw [hEq]
      omega
  · intro v cost _ bankroll hvc _
    refine ⟨bankroll + 1, ?_⟩
    have hpos : 0 < cost - v := by omega
    have hle : bankroll + 1 ≤ (bankroll + 1) * (cost - v) := Nat.le_mul_of_pos_right _ hpos
    omega

/-- In any strict ranking of `n` players (bijection onto `Fin n`), if player `i` strictly
improves their rank (`r' i < r i`), some other player `j` must strictly lose rank (`r j < r' j`).
This formalizes Naval's statement that ordinal status is zero-sum. -/
theorem rank_zero_sum :
    ∀ (n : Nat) (r r' : Fin n → Fin n),
      Function.Bijective r → Function.Bijective r' →
      ∀ i : Fin n, (r' i).val < (r i).val →
      ∃ j : Fin n, (r j).val < (r' j).val := by
  intro n r r' hr hr' i hi
  by_contra hall
  have hle : ∀ j : Fin n, (r' j).val ≤ (r j).val := by
    intro j
    by_contra hgt
    exact hall ⟨j, Nat.lt_of_not_le hgt⟩
  have hsum_r : ∑ j : Fin n, (r j).val = ∑ k : Fin n, k.val :=
    Fintype.sum_bijective r hr _ _ (fun _ => rfl)
  have hsum_r' : ∑ j : Fin n, (r' j).val = ∑ k : Fin n, k.val :=
    Fintype.sum_bijective r' hr' _ _ (fun _ => rfl)
  have hlt : ∑ j : Fin n, (r' j).val < ∑ j : Fin n, (r j).val :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hi⟩
  omega

/-- Claim: overtaking another player in a rank-order game requires reducing their underlying
absolute score ("to win at a status game, you have to put somebody else down"). -/
def status_put_down : Prop :=
  ∀ (sA sB sA' sB' : Nat),
    sA < sB → sB' < sA' → sB' < sB

theorem status_put_down_counterexample : ¬status_put_down := by
  intro h
  have := h 80 90 95 92 (by decide) (by decide)
  omega

/-- Repair: overtaking someone in a score-induced ranking requires either raising your own score
above theirs (`sA < sA'`) or lowering theirs (`sB' < sB`). Putting them down is necessary only
when your own score cannot rise above theirs (`sA' ≤ sB`). -/
def status_put_down_qualified : Prop :=
  ∀ (sA sB sA' sB' : Nat),
    sA < sB → sB' < sA' →
    (sA < sA' ∨ sB' < sB) ∧ (sA' ≤ sB → sB' < sB)

theorem status_put_down_repaired : status_put_down_qualified := by
  intro sA sB sA' sB' h1 h2
  constructor
  · omega
  · intro hcap; omega

/-- Positive-sum trade: two parties can both finish strictly richer than where they started. -/
theorem positive_sum_trade :
    ∃ a0 b0 a1 b1 : Nat, a0 < a1 ∧ b0 < b1 ∧ a0 + b0 < a1 + b1 :=
  ⟨10, 10, 15, 14, by decide⟩

/-- Holding lifestyle burn fixed below income reaches any finite freedom target in finite time,
whereas matching every income raise with equal burn keeps net wealth stagnant forever. -/
theorem lifestyle_creep_horizon :
    ∀ W0 income burn target : Nat,
      (burn = income → ∀ t : Nat, W0 + t * (income - burn) = W0) ∧
      (burn < income → ∃ t : Nat, target ≤ W0 + t * (income - burn)) := by
  intro W0 income burn target
  constructor
  · intro heq t
    subst heq
    simp
  · intro hlt
    refine ⟨target, ?_⟩
    have hpos : 0 < income - burn := by omega
    have h1 : target ≤ target * (income - burn) := Nat.le_mul_of_pos_right target hpos
    omega

def claims : List Claim := [
  { id := "ch04.hourly-rate", chapter := .ch 4, section_ := "Prioritize and Focus",
    text := "Set an absurdly high aspirational hourly rate—even before you have money—and outsource any task costing less than that rate.",
    kind := .argument, reading := "Let `real` be the actual expected marginal value (including equity or nonlinear upside) of the freed hour, `asp` an aspirational rate above `real`, and `cost` the outsourcing fee. Check whether `cost < asp` guarantees `cost ≤ real`.",
    prop := some hourly_rate,
    verdict := .repaired hourly_rate_qualified hourly_rate_counterexample hourly_rate_repaired,
    flaw := some .nonSequitur,
    note := "Using Naval's own numbers ($5,000/hr aspirational vs. $1,000/hr realized in hindsight), outsourcing a $2,000 task satisfies cost < aspirational while burning $1,000 net. The unique cutoff that accepts all net-positive tasks and rejects all net-negative ones is your true expected marginal value v; any task in the inflated zone (v, asp) drains a finite bankroll in finitely many hours." },
  { id := "ch04.rank-zero-sum", chapter := .ch 4, section_ := "Prioritize and Focus",
    text := "In a strict ranking, moving up into a higher slot necessarily pushes at least one other person down in rank.",
    kind := .argument, reading := "Model a strict hierarchy of n players as a bijection r : Fin n → Fin n. Because the sum of ranks is invariant, lowering one player's rank index forces another player's rank index strictly upward.",
    prop := some (∀ (n : Nat) (r r' : Fin n → Fin n),
      Function.Bijective r → Function.Bijective r' →
      ∀ i : Fin n, (r' i).val < (r i).val → ∃ j : Fin n, (r j).val < (r' j).val),
    verdict := .proved rank_zero_sum },
  { id := "ch04.status-put-down", chapter := .ch 4, section_ := "Prioritize and Focus",
    text := "To win at a status game (including hierarchical games like sports), you have to put somebody else down.",
    kind := .argument, reading := "Distinguish ordinal rank displacement from lowering another player's absolute performance or welfare. Given initial scores sA < sB and final scores sB' < sA', check whether overtaking forces sB' < sB.",
    prop := some status_put_down,
    verdict := .repaired status_put_down_qualified status_put_down_counterexample status_put_down_repaired,
    flaw := some .nonSequitur,
    note := "Zero-sum rank means passing #2 lowers their rank, not their underlying performance. Runner A can improve from 80 to 95 while Runner B improves from 90 to 92—both improve, nobody was sabotaged, yet the rank flips. Putting someone down is forced only when you cannot raise your own score past theirs." },
  { id := "ch04.positive-sum", chapter := .ch 4, section_ := "Prioritize and Focus",
    text := "Wealth creation can be positive-sum: both parties can end strictly ahead of where they began.",
    kind := .framework, reading := "Witness two agents whose individual holdings and combined total all increase.",
    prop := some (∃ a0 b0 a1 b1 : Nat, a0 < a1 ∧ b0 < b1 ∧ a0 + b0 < a1 + b1),
    verdict := .witnessed positive_sum_trade },
  { id := "ch04.lifestyle-creep", chapter := .ch 4, section_ := "Find Work That Feels Like Play",
    text := "Holding lifestyle fixed below income reaches any savings target in finite time, whereas upgrading burn to match income stalls wealth permanently.",
    kind := .argument, reading := "Compare cumulative net savings W0 + t * (income - burn) under burn = income versus burn < income.",
    prop := some (∀ W0 income burn target : Nat,
      (burn = income → ∀ t : Nat, W0 + t * (income - burn) = W0) ∧
      (burn < income → ∃ t : Nat, target ≤ W0 + t * (income - burn))),
    verdict := .proved lifestyle_creep_horizon },
  { id := "ch04.retirement-routes", chapter := .ch 4, section_ := "Find Work That Feels Like Play",
    text := "Retirement—stopping the sacrifice of today for an imaginary tomorrow—can be reached via passive income covering burn, driving burn to zero, or doing work you love for its own sake.",
    kind := .framework, reading := "Three-route taxonomy for retirement.",
    verdict := .premise },
  { id := "ch04.four-lucks", chapter := .ch 4, section_ := "How to Get Lucky",
    text := "Luck comes in four kinds: blind luck, luck from hustle, luck spotted by preparation, and luck attracted by unique character and reputation.",
    kind := .framework, reading := "Four-part taxonomy of opportunity generation.",
    verdict := .premise },
  { id := "ch04.three-big-decisions", chapter := .ch 4, section_ := "Prioritize and Focus",
    text := "Where you live, who you are with and what you do dominate early life and deserve far more decision time.",
    kind := .normative, reading := "Priority advice on high-leverage life choices.",
    verdict := .premise },
  { id := "ch04.networking-craft", chapter := .ch 4, section_ := "How to Get Lucky",
    text := "Cold business networking is mostly wasted; making something interesting attracts the right people.",
    kind := .normative, reading := "Advice on relationship building via craft.",
    verdict := .premise },
  { id := "ch04.patient-karma", chapter := .ch 4, section_ := "Be Patient",
    text := "Capable, high-integrity people tend to get great outcomes on a long enough timescale, though never on the schedule they expect.",
    kind := .empirical, reading := "Empirical reflection on Silicon Valley career arcs.",
    verdict := .premise }
]

end NavalInLean.Ch04
