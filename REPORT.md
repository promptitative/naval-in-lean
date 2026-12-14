# The Almanack of Naval Ravikant in Lean

Selected arguments, aphorisms, mental models and life formulas from *The Almanack of Naval Ravikant* (compiled by Eric Jorgenson from Naval Ravikant's interviews, tweets and writings). Read each result with its stated interpretation. Hypothetical examples are illustrative. Biographical and psychological claims have not been independently verified.

Lean checks conditional deductions (`proved`), possible models (`witnessed`) and arithmetic (`computed`). A `repaired` inference has a counterexample and a proved alternative. A `refuted` inference has a counterexample alone. A `premise` records a claim in words and carries no proof.

**98 entries** · **6 inference gaps** · 54 theorems · 1693 lines of Lean

## By section

| Section | Entries | Proved | Witnessed | Computed | Repaired | Refuted | Premise | Flaws | of which minor |
|---|---|---|---|---|---|---|---|---|---|
| Tweetstorm | 7 | 2 | 1 | 0 | 0 | 0 | 4 | 0 | 0 |
| Ch. 1 · Wealth & Specific Knowledge | 10 | 1 | 0 | 1 | 2 | 0 | 6 | 2 | 0 |
| Ch. 2 · Compounding & Equity | 11 | 4 | 1 | 3 | 0 | 0 | 3 | 0 | 0 |
| Ch. 3 · Leverage & Judgment Pay | 10 | 4 | 2 | 0 | 0 | 0 | 4 | 0 | 0 |
| Ch. 4 · Focus, Status & Luck | 10 | 2 | 1 | 0 | 2 | 0 | 5 | 2 | 0 |
| Ch. 5 · Clear Thinking & Decisions | 9 | 3 | 0 | 0 | 1 | 0 | 5 | 1 | 0 |
| Ch. 6 · Mental Models & Reading | 8 | 1 | 0 | 2 | 0 | 0 | 5 | 0 | 0 |
| Ch. 7 · Learning Happiness | 10 | 1 | 2 | 0 | 1 | 0 | 6 | 1 | 0 |
| Ch. 8 · Saving Yourself | 11 | 1 | 1 | 2 | 0 | 0 | 7 | 0 | 0 |
| Ch. 9 · Philosophy & Formulas | 8 | 3 | 0 | 0 | 0 | 0 | 5 | 0 | 0 |
| Across the book | 4 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| **Total** | 98 | 24 | 10 | 8 | 6 | 0 | 50 | 6 | 0 |

## By flaw

| Flaw | Count | of which minor |
|---|---|---|
| non sequitur | 5 | 0 |
| false dilemma | 1 | 0 |

## Inferences with counterexamples

`repaired`: a counterexample to the stated inference and a proof of a narrower one. `refuted`: false as stated, with no repair offered.

### Ch. 1 · Wealth & Specific Knowledge

- **`ch01.redefine-best`** (non sequitur, repaired). *The internet enables any niche interest to scale out as long as you are the best person at it; keep redefining what you do until you are the best in the world.* Narrowing shrinks competition (e.g., 100 -> 10 -> 1) while also shrinking addressable demand (1,000 -> 50 -> 5). A scalable #1 niche exists iff you reach #1 at or before the last step where demand stays above threshold (kComp ≤ kDem). Naval states the demand condition elsewhere in the chapter ('giving society what it wants... at scale' and 'map that to what society actually wants'), but the standalone niche-redefinition rule omits the demand floor.
- **`ch01.train-replace`** (non sequitur, repaired). *If society can train someone else to do your skill, they can replace you and avoid paying you a lot.* Even a 100% trainable skill protects an incumbent wage premium up to trainCost / horizon (plus slot bottlenecks), which is why trained specialists like neurosurgeons earn high pay. Notably, Naval's own 2008 Life Formulas I included the missing qualifier ('cannot yet easily train'), and Building Wealth elsewhere notes doctors and lawyers earn a 'high bare minimum'.

### Ch. 4 · Focus, Status & Luck

- **`ch04.hourly-rate`** (non sequitur, repaired). *Set an absurdly high aspirational hourly rate—even before you have money—and outsource any task costing less than that rate.* Using Naval's own numbers ($5,000/hr aspirational vs. $1,000/hr realized in hindsight), outsourcing a $2,000 task satisfies cost < aspirational while burning $1,000 net. The unique cutoff that accepts all net-positive tasks and rejects all net-negative ones is your true expected marginal value v; any task in the inflated zone (v, asp) drains a finite bankroll in finitely many hours.
- **`ch04.status-put-down`** (non sequitur, repaired). *To win at a status game (including hierarchical games like sports), you have to put somebody else down.* Zero-sum rank means passing #2 lowers their rank, not their underlying performance. Runner A can improve from 80 to 95 while Runner B improves from 90 to 92—both improve, nobody was sabotaged, yet the rank flips. Putting someone down is forced only when you cannot raise your own score past theirs.

### Ch. 5 · Clear Thinking & Decisions

- **`ch05.judgment-ten-percent`** (non sequitur, repaired). *Managing $1 billion and being right 10 percent more often creates $100 million of value on a judgment call.* An extra 10 percentage points of accuracy adds (10%) * (vRight - vWrong), which equals $100M on $1B iff the payoff spread between right and wrong is $1,000M—100% of the entire fund (e.g., +100% vs 0%, +50% vs -50%, or 0% vs -100%). At a 20% spread (+$200M vs $0), it creates $20M. Naval's qualitative leverage point holds once scaled by the actual spread.

### Ch. 7 · Learning Happiness

- **`ch07.success-dissatisfaction`** (false dilemma, repaired). *Happiness is being satisfied with what you have; success comes from dissatisfaction; choose between them.* Posing 'Choose' between satisfaction and success omits intrinsic play—the driver Naval himself credits in Part I for his highest-wealth year ('doing things for the sheer fun of it', after early desperation faded). Satisfaction precludes success iff play cannot drive success alongside satisfaction.

## The full ledger

### Tweetstorm

| Id | Section | Kind | Verdict | Claim | Reading |
|---|---|---|---|---|---|
| `intro.wealth-def` | How to Get Rich | definition | premise | Wealth is assets that earn while you sleep; money transfers time and wealth; status is rank in the social hierarchy. | Three foundational definitions opening the tweetstorm. |
| `intro.skill-not-luck` | Understand How Wealth Is Created | argument | proved | Raising per-venture success probability compounds strictly across repeated trials, and moving from 50/1,000 (luck) to 999/1,000 cuts failures by 950x. | Monotonicity of p^k for k > 0 alongside exact arithmetic on Naval's 50 vs 999 out of 1,000 universes benchmark. |
| `intro.build-sell` | How to Get Rich | framework | witnessed | Building and selling are independent capabilities: someone can hold either alone or both together. | Witness three agents covering builder-only, seller-only and both. |
| `intro.pillars` | How to Get Rich | framework | proved | In a multiplicative model of specific knowledge, accountability and leverage, the product is strictly positive if and only if every pillar is strictly positive. | Model the three pillars as natural-number factors multiplied together. The book states their combination qualitatively; the iff captures necessity and sufficiency. |
| `intro.ethical-wealth` | How to Get Rich | empirical | premise | Ethical wealth creation is possible, and secretly despising wealth makes it elude you. | Normative and psychological claim about attitude toward wealth creation. |
| `intro.hard-work-direction` | Understand How Wealth Is Created | empirical | premise | Knowing what to work on, who to work with and when matters more than raw hours of hard work. | General claim about return on effort in modern economies. |
| `intro.get-rich-quick` | How to Get Rich | empirical | premise | Get-rich-quick schemes enrich the seller rather than the buyer. | Empirical generalization about commercial wealth schemes. |

### Ch. 1 · Wealth & Specific Knowledge

| Id | Section | Kind | Verdict | Claim | Reading |
|---|---|---|---|---|---|
| `ch01.productize` | Summary: Productize Yourself | framework | premise | Productize yourself combines uniqueness and accountability ('yourself') with specific knowledge and leverage ('productize'). | Mnemonic summarizing the wealth creation framework. |
| `ch01.money-iou` | Understand How Wealth Is Created | definition | premise | Money is social credit—an IOU society issues for past value created that can be traded for other people's time. | Conceptual definition of money distinct from productive assets. |
| `ch01.tech-frontier` | Understand How Wealth Is Created | definition | premise | Technology is the set of things that do not quite work yet; once something is routinely stamped out, wealth shifts to the next frontier. | Dynamic framing of wealth creation attributed to Alan Kay / Danny Hillis. |
| `ch01.redefine-best` | Find and Build Specific Knowledge | argument | repaired | The internet enables any niche interest to scale out as long as you are the best person at it; keep redefining what you do until you are the best in the world. | Tests the sufficiency claim in Building Wealth ('any niche interest, as long as you're the best person at it to scale out', plus 'keep redefining what you do until this is true'). Model narrowing a category as monotonically decreasing competitors and demand starting from scalable demand. |
| `ch01.authentic-unique` | Find and Build Specific Knowledge | normative | premise | No one can compete with you on being you; escape competition through authenticity. | Differentiation principle; quantitative uniqueness is checked separately via trait combinatorics in Ch. 8. |
| `ch01.train-replace` | Find a Position of Leverage | argument | repaired | If society can train someone else to do your skill, they can replace you and avoid paying you a lot. | Compare incumbent pay (horizon * wage) against total replacement cost (trainCost + horizon * wBase) and training pipeline capacity (slots vs demand). Check whether trainability alone guarantees profitable replacement and ample supply. |
| `ch01.ramp-window` | Find and Build Specific Knowledge | numeric | computed | Mastering a new field in 9 to 12 months before it goes obsolete in 4 years leaves 36 to 39 productive months. | Exact subtraction on Naval's 4-year (48-month) obsolescence cycle minus 9–12 months of ramp-up. |
| `ch01.depth-budget` | Find and Build Specific Knowledge | argument | proved | Under a finite mastery budget, increasing required depth per field caps and weakly shrinks how many fields you can master deeply. | With 0 < d1 ≤ d2 and fields * d2 ≤ budget, prove fields ≤ budget / d2 ≤ budget / d1. |
| `ch01.curiosity-edge` | Find and Build Specific Knowledge | normative | premise | Specific knowledge is found by following genuine curiosity and innate talent rather than chasing whatever job is hot. | Career heuristic about discovering comparative advantage. |
| `ch01.science-engine` | Find and Build Specific Knowledge | empirical | premise | Society, business and money are downstream of technology, which is downstream of science. | Historical and economic thesis on the sources of growth. |

### Ch. 2 · Compounding & Equity

| Id | Section | Kind | Verdict | Claim | Reading |
|---|---|---|---|---|---|
| `ch02.compounding-30` | Compound Interest (Building Judgment) | numeric | computed | Compounding at 30 percent a year for 30 years yields thousands of times your money. | Exact integer check of (13/10)^30 from the Compound Interest section. The ratio lies strictly between 2,619 and 2,620. |
| `ch02.users-20pct` | Compound Interest (Building Judgment) | numeric | computed | A business with 100 users growing 20 percent per month stacks up to millions of users. | Exact integer check of 100 * (6/5)^t. It sits below 1,000,000 at month 50 and crosses 1,000,000 at month 51 (just over 4 years). |
| `ch02.compounding-10` | Compound Interest (Building Judgment) | numeric | computed | At 10 percent a year, $1 becomes $1.10, then $1.21, then $1.33. | Exact arithmetic in tenths of a cent: 1000 -> 1100 -> 1210 -> 1331 ($1.331, rounded to $1.33 in the text). |
| `ch02.linear-wage` | Build or Buy Equity in a Business | argument | proved | Pure hourly work pays zero when hours stop, while exponential equity compounding eventually overtakes any fixed linear wage stream. | Compare cumulative linear wage t * wage against compounding equity P * 2^t (for any positive starting equity P > 0) and zero-hour pay wage * 0 = 0. |
| `ch02.passive-freedom` | Find Work That Feels Like Play | argument | proved | When passive returns cover burn rate, wealth is sustained indefinitely with zero hours worked; when they fall short, any finite savings deplete in finite time. | Compare multi-period balance under burn ≤ passive versus passive < burn. |
| `ch02.wage-to-equity` | Build or Buy Equity in a Business | framework | witnessed | Renting out your time cannot itself produce passive income, yet saving surplus wages can purchase equity shares. | Witness a salaried worker whose wage income exceeds burn rate by enough to buy positive equity shares, showing Naval's advice to avoid pure wage dependence is compatible with using a salary as a starting bridge. |
| `ch02.equity-debt` | Build or Buy Equity in a Business | argument | proved | Debt and equity partition firm value, with debt capped at face value and equity holding unbounded residual upside. | Model a firm with value V and fixed debt D: debt receives min(V, D), equity receives V - D, their sum equals V, and equity exceeds any bound M for sufficiently large V. |
| `ch02.reallocate-99` | Play Long-Term Games with Long-Term People | argument | proved | Shifting effort out of 1x non-compounding work into a compounding activity (g > 1) strictly raises total output. | Compare kept * g + wasted * 1 against (kept + wasted) * g for wasted > 0 and g > 1. |
| `ch02.reputation-compound` | Play Long-Term Games with Long-Term People | empirical | premise | Compound interest applies to reputation and trusted business relationships over decades. | Empirical observation on trust and repeated-game payoffs. |
| `ch02.accountability-name` | Take on Accountability | normative | premise | Taking business risks under your own name creates credibility, equity and leverage, while modern bankruptcy limits downside. | Risk-reward advice grounded in Silicon Valley legal and social norms. |
| `ch02.partner-traits` | How to Get Rich | normative | premise | Pick business partners with high intelligence, energy and above all integrity; avoid cynics and pessimists. | Partner-selection heuristic. |

### Ch. 3 · Leverage & Judgment Pay

| Id | Section | Kind | Verdict | Claim | Reading |
|---|---|---|---|---|---|
| `ch03.leverage-sign` | Find a Position of Leverage | argument | proved | Leverage is a force multiplier for judgment: it amplifies positive judgment upward and negative judgment downward. | Model outcome as L * j over integers with leverage L > 1. Positive j gives L * j > j; negative j gives L * j < j. |
| `ch03.zero-marginal` | Find a Position of Leverage | argument | proved | Positive marginal cost imposes a unit-cost floor m, whereas zero-marginal-cost products (code and media) overtake any fixed-cost disadvantage past a finite volume. | Prove both m ≤ (F + m * n) / n for n > 0 and existence of a crossover scale N beyond which F_code < F_phys + m * n. |
| `ch03.permissionless-gatekeepers` | Find a Position of Leverage | argument | proved | Each independent gatekeeper with sub-100% approval odds strictly compounds rejection risk compared with permissionless code and media. | Model k independent gatekeepers each approving with probability p/100 (0 < p < 100). Prove p^k < 100^k and strict decay at k + 1. |
| `ch03.leverage-hours` | Find a Position of Leverage | framework | witnessed | When leverage disconnects inputs from outputs, fewer hours at high leverage can outproduce many unleveraged hours. | Witness 1 hour at 1,000x leverage exceeding 10 hours at 1x leverage. |
| `ch03.ruin-absorbing` | Find a Position of Leverage | argument | proved | Total ruin anywhere in a compounding trajectory wipes out all prior and subsequent multipliers. | Prove over an arbitrary finite list of multiplicative return factors that 0 ∈ factors forces factors.foldl (· * ·) start = 0. |
| `ch03.survival-ruin` | Find a Position of Leverage | framework | witnessed | A modest compounding return that stays non-zero beats a higher-upside bet once a single wipeout occurs. | Exhibit a positive two-step compounding path alongside a ruined path whose zero wealth cannot recover. |
| `ch03.three-leverages` | Find a Position of Leverage | framework | premise | Business leverage comes in three classes: labor, capital, and products with zero marginal cost of replication (code and media). | Taxonomy dividing permissioned leverage (labor, capital) from permissionless leverage (code, media). |
| `ch03.labor-messy` | Find a Position of Leverage | empirical | premise | Labor is the oldest and messiest form of leverage; code and media are permissionless and behind the newest fortunes. | Historical and managerial claim about modern wealth creation. |
| `ch03.athlete-sprints` | Find a Position of Leverage | normative | premise | Knowledge workers function like athletes—train, sprint, rest and reassess—rather than fitting a 40-hour industrial week. | Work-rhythm recommendation for leveraged creative roles. |
| `ch03.credibility-buffett` | Get Paid for Your Judgment | empirical | premise | Demonstrated judgment with public accountability attracts large capital leverage, as seen with Warren Buffett. | Empirical observation on capital allocation and track records. |

### Ch. 4 · Focus, Status & Luck

| Id | Section | Kind | Verdict | Claim | Reading |
|---|---|---|---|---|---|
| `ch04.hourly-rate` | Prioritize and Focus | argument | repaired | Set an absurdly high aspirational hourly rate—even before you have money—and outsource any task costing less than that rate. | Let `real` be the actual expected marginal value (including equity or nonlinear upside) of the freed hour, `asp` an aspirational rate above `real`, and `cost` the outsourcing fee. Check whether `cost < asp` guarantees `cost ≤ real`. |
| `ch04.rank-zero-sum` | Prioritize and Focus | argument | proved | In a strict ranking, moving up into a higher slot necessarily pushes at least one other person down in rank. | Model a strict hierarchy of n players as a bijection r : Fin n → Fin n. Because the sum of ranks is invariant, lowering one player's rank index forces another player's rank index strictly upward. |
| `ch04.status-put-down` | Prioritize and Focus | argument | repaired | To win at a status game (including hierarchical games like sports), you have to put somebody else down. | Distinguish ordinal rank displacement from lowering another player's absolute performance or welfare. Given initial scores sA < sB and final scores sB' < sA', check whether overtaking forces sB' < sB. |
| `ch04.positive-sum` | Prioritize and Focus | framework | witnessed | Wealth creation can be positive-sum: both parties can end strictly ahead of where they began. | Witness two agents whose individual holdings and combined total all increase. |
| `ch04.lifestyle-creep` | Find Work That Feels Like Play | argument | proved | Holding lifestyle fixed below income reaches any savings target in finite time, whereas upgrading burn to match income stalls wealth permanently. | Compare cumulative net savings W0 + t * (income - burn) under burn = income versus burn < income. |
| `ch04.retirement-routes` | Find Work That Feels Like Play | framework | premise | Retirement—stopping the sacrifice of today for an imaginary tomorrow—can be reached via passive income covering burn, driving burn to zero, or doing work you love for its own sake. | Three-route taxonomy for retirement. |
| `ch04.four-lucks` | How to Get Lucky | framework | premise | Luck comes in four kinds: blind luck, luck from hustle, luck spotted by preparation, and luck attracted by unique character and reputation. | Four-part taxonomy of opportunity generation. |
| `ch04.three-big-decisions` | Prioritize and Focus | normative | premise | Where you live, who you are with and what you do dominate early life and deserve far more decision time. | Priority advice on high-leverage life choices. |
| `ch04.networking-craft` | How to Get Lucky | normative | premise | Cold business networking is mostly wasted; making something interesting attracts the right people. | Advice on relationship building via craft. |
| `ch04.patient-karma` | Be Patient | empirical | premise | Capable, high-integrity people tend to get great outcomes on a long enough timescale, though never on the schedule they expect. | Empirical reflection on Silicon Valley career arcs. |

### Ch. 5 · Clear Thinking & Decisions

| Id | Section | Kind | Verdict | Claim | Reading |
|---|---|---|---|---|---|
| `ch05.judgment-ten-percent` | Learn the Skills of Decision-Making | numeric | repaired | Managing $1 billion and being right 10 percent more often creates $100 million of value on a judgment call. | Compute expected value explicitly as scaledEV p vR vW = p * vR + (100 - p) * vW over signed payoffs in $M. Compare 80% vs 70% accuracy across arbitrary spreads vR - vW > 0. |
| `ch05.direction-speed` | Judgment | argument | proved | Direction matters more than speed: moving negatively increases distance from a positive goal, while any positive speed reaches it in finite time. | Prove divergence for -fast * t and finite-time reachability ∃ t, G ≤ slow * t for any positive goal G, fast, slow. |
| `ch05.principal-agent` | Collect Mental Models · Principal-Agent Problem | argument | proved | A flat wage gives an agent no incentive for costly effort, whereas output-linked pay induces high effort if and only if the agent's share of extra output beats extra effort cost. | Exact iff characterization comparing agent utility under flat pay W versus scaled output share alpha. |
| `ch05.inversion` | Collect Mental Models · Inversion | argument | proved | Eliminating a strictly below-average mistake raises the average payoff of the remaining choices. | Clear-of-fractions mean inequality: if (n + 1) * uBad < S, then n * S < (n + 1) * (S - uBad). |
| `ch05.two-think-days` | How to Think Clearly | normative | premise | Budget two unscheduled thinking days per week so at least one survives ordinary interruptions. | Practical calendar-buffer heuristic. |
| `ch05.judgment-def` | Judgment | definition | premise | Wisdom is knowing the long-term consequences of your actions; judgment is wisdom applied to external problems. | Working definition of wisdom and judgment. |
| `ch05.clear-basics` | How to Think Clearly | empirical | premise | Clear thinkers understand fundamentals well enough to rederive advanced ideas and explain them simply. | Epistemic principle illustrated via Richard Feynman. |
| `ch05.ego-reality` | How to Think Clearly | empirical | premise | Preconceived desires and packaged group identities cloud perception of reality; suffering is the moment reality can no longer be denied. | Psychological model of bias, identity and truth-seeking. |
| `ch05.praise-criticize` | Learn the Skills of Decision-Making | normative | premise | Combine radical honesty with Warren Buffett's rule: praise specifically, criticize generally. | Communication heuristic for preserving candor without triggering ego defense. |

### Ch. 6 · Mental Models & Reading

| Id | Section | Kind | Verdict | Claim | Reading |
|---|---|---|---|---|---|
| `ch06.uphill-debias` | Run Uphill | argument | proved | When two choices feel evenly split because your brain overweights short-term comfort, the choice more painful in the short term has both higher long-term gain and higher true total value. | Model perceived value as w * short + long with present-bias weight w > 1 (Naval explicitly states that the brain overvalues short-term happiness in the same paragraph). If w * s1 + l1 = w * s2 + l2 and s1 < s2, then both l2 < l1 and s2 + l2 < s1 + l1 follow. |
| `ch06.reading-7yr` | Learn to Love to Read | numeric | computed | Reading science, math and philosophy one hour a day for seven years totals at least 2,555 hours. | Exact arithmetic on 7 × 365 days (calendar spans include 1–2 leap days; Naval gives 1 hour/day and 7 years without printing the total). |
| `ch06.reading-percentile` | Learn to Love to Read | numeric | computed | Reading 1–2 hours a day is said to put you in the top 0.00001 percent; on Naval's 7-billion-person planet, that literal percentage equals 700 people worldwide. | Arithmetic check of 0.00001% = 1 / 10,000,000 of 7,000,000,000. Recorded as computed arithmetic rather than a reasoning flaw because the figure is conversational hyperbole in an interview. |
| `ch06.falsifiability` | Collect Mental Models · Falsifiability | definition | premise | A scientific claim must make falsifiable predictions; without predictive power and potential counterexamples, it is not science. | Popperian demarcation criterion applied to science and macroeconomics. |
| `ch06.lindy-books` | Learn to Love to Read | empirical | premise | For enduring human problems, books that have survived 2,000 years have passed more filters and are more likely to hold general principles. | Lindy heuristic for choosing classic texts on old problems. |
| `ch06.cant-decide-no` | If You Can't Decide, the Answer Is No | normative | premise | For long-lived lock-in decisions in a world of abundant options, if you cannot decide, the answer is no. | Decision heuristic for multi-year commitments (marriage, job, city, business partner). |
| `ch06.mental-models` | Collect Mental Models | framework | premise | Principles from evolution, microeconomics, game theory, complexity and probability outlast case-by-case memory predictions. | Core curriculum of foundational mental models. |
| `ch06.read-originals` | Learn to Love to Read | normative | premise | Read what you love until you love to read, drop books freely, and build foundations from original classics rather than summaries. | Reading strategy for compounding judgment. |

### Ch. 7 · Learning Happiness

| Id | Section | Kind | Verdict | Claim | Reading |
|---|---|---|---|---|---|
| `ch07.success-dissatisfaction` | Success Does Not Earn Happiness | argument | repaired | Happiness is being satisfied with what you have; success comes from dissatisfaction; choose between them. | Model Ch. 7's binary choice alongside Naval's own Part I driver of intrinsic play (successful x ↔ ¬satisfied x ∨ play x). Check whether happiness (satisfied x) and success remain mutually exclusive. |
| `ch07.wholesale-swap` | Envy Is the Enemy of Happiness | argument | proved | Rejecting a 100 percent life swap rules out envy only if traits are indivisible; whenever another person beats you on even one separable trait, the hybrid strictly beats your bundle. | For additive two-trait bundles (w, p), if wY < wT or pY < pT then wY + pY < max wY wT + max pY pT. The anti-jealousy argument relies on non-separability of a person's traits. |
| `ch07.separable-envy` | Envy Is the Enemy of Happiness | framework | witnessed | A concrete bundle (4, 9) beats (10, 2) wholesale (13 > 12) while losing to the hybrid (10, 9) (19 > 13). | Concrete witness illustrating why rejecting a wholesale swap does not exclude wanting a single separable trait. |
| `ch07.trifecta` | Every Desire Is a Chosen Unhappiness | framework | witnessed | Across youth, middle age and old age, each default stage carries two of time, health and money while missing the third. | Witness a three-stage Boolean model covering all three pairs while excluding the triple. |
| `ch07.desire-contract` | Every Desire Is a Chosen Unhappiness | definition | premise | Desire is a contract you make with yourself to be unhappy until you get what you want. | Buddhist-inspired psychological framing of desire and peace. |
| `ch07.three-options` | Find Happiness in Acceptance | normative | premise | In any situation you can change it, accept it, or leave it; wishing without acting creates misery. | Practical acceptance heuristic. |
| `ch07.happiness-skill` | Happiness Is Learned | empirical | premise | Happiness is a skill you can build methodically through habits, presence and interpretation rather than a fixed trait. | Core psychological claim of Part II. |
| `ch07.single-player` | Envy Is the Enemy of Happiness | normative | premise | Life is fundamentally a single-player game measured on an internal scorecard. | Framing against social comparison. |
| `ch07.five-chimps` | Happiness Is Built by Habits | empirical | premise | Your mood and behavior track the five people you spend the most time with. | Social-environment heuristic ('five chimps theory'). |
| `ch07.embrace-death` | Find Happiness in Acceptance | normative | premise | Remembering mortality dissolves ego battles and makes the present moment feel precious. | Stoic/Buddhist acceptance practice. |

### Ch. 8 · Saving Yourself

| Id | Section | Kind | Verdict | Claim | Reading |
|---|---|---|---|---|---|
| `ch08.combinatorics` | Choosing to Be Yourself | numeric | computed | The combinatorics of human DNA and experience easily surpass the number of living humans. | Even 33 independent binary traits produce 2^33 = 8,589,934,592 combinations, strictly above 7 billion. |
| `ch08.priority-cap` | Exercise | argument | proved | Under a finite daily time budget T, if every priority demands at least cMin time, at most T / cMin priorities can fit simultaneously. | Finset sum bound: if ∀ i ∈ s, cMin ≤ cost i and ∑ cost i ≤ T, then s.card ≤ T / cMin. |
| `ch08.ten-year-habits` | Choosing to Build Yourself | numeric | computed | Replacing a habit every 6 months over a 10-year fitness journey equals 20 habit cycles. | Exact division check: 120 months / 6 months = 20 cycles. |
| `ch08.freedom-two-kinds` | Choosing to Free Yourself | framework | witnessed | External 'freedom to' and internal 'freedom from' are independent states: having one does not imply the other. | Witness an agent with external options but internal reactivity, and another with internal calm under external constraints. |
| `ch08.sugar-fat` | Diet | empirical | premise | Dietary fat drives satiety while sugar drives hunger, and the sugar effect dominates when combined. | Empirical nutrition claim; requires physiological evidence rather than logic. |
| `ch08.bed-meditation` | Meditation + Mental Strength | normative | premise | Meditating in bed leads either to deep meditation or to sleep. | Practical habit hack (assumes insomnia does not prevent both). |
| `ch08.save-yourself` | Saving Yourself | normative | premise | Doctors, teachers, mentors and trainers cannot save you without your own responsibility and daily habits. | Agency thesis opening the 'Saving Yourself' chapter. |
| `ch08.health-first` | Choosing to Care for Yourself | normative | premise | Physical health sits as the #1 daily priority ahead of work, happiness and other commitments. | Personal priority hierarchy. |
| `ch08.impatience-actions` | Choosing to Build Yourself | normative | premise | Be impatient with actions and patient with results, because inspiration is perishable while complex systems adapt slowly. | Execution and compounding heuristic. |
| `ch08.systems-not-goals` | Choosing to Grow Yourself | normative | premise | Design environments and systems that make success statistically likely rather than fixating on isolated goals. | Systems-design principle adapted from Scott Adams. |
| `ch08.meditation-inbox` | Meditation + Mental Strength | empirical | premise | Unresisted silent observation lets unresolved thoughts surface and clear toward a mental 'inbox zero'. | Experiential claim about daily silent meditation. |

### Ch. 9 · Philosophy & Formulas

| Id | Section | Kind | Verdict | Claim | Reading |
|---|---|---|---|---|---|
| `ch09.wealth-recurrence` | Naval's Writing · Life Formulas I | argument | proved | Read as a period-to-period update ('algorithms for success', not static definitions), adding income and investment returns strictly grows wealth. | Model the 2008 note 'Wealth = Income + Wealth * (Return on Investment)' as the update step W_next = W + I + W * r over natural numbers. |
| `ch09.meaning-regress` | The Meanings of Life | argument | proved | Under an irreflexive, transitive 'why?' relation, no nonempty finite set of meanings can give every meaning a strictly deeper reason inside the set. | Formalizes Naval's 'turtles all the way down' argument via finite strict-order minimality: avoiding infinite regress requires either a stopping point or a cycle. |
| `ch09.entropy` | The Meanings of Life | argument | proved | Any living system that locally lowers entropy under the second law must export at least that much entropy to its environment, scaling global entropy upward across k dissipative systems. | Necessary dissipation bound: dLocal < 0 and 0 ≤ dLocal + dEnv imply -dLocal ≤ dEnv, and positive net dissipation scales strictly with k > 0. |
| `ch09.peer-hierarchy` | Live by Your Values | normative | premise | Only cultivate peer relationships rather than hierarchical ones where one person sits above another. | Personal relational value commitment. |
| `ch09.present-only` | The Present Is All We Have | empirical | premise | The past is memory and the future is unverified; only the present moment is directly experienced. | Philosophical claim about subjective presence. |
| `ch09.rational-buddhism` | Rational Buddhism | framework | premise | Keep verifiable internal practices from Buddhism while rejecting unfalsifiable metaphysical claims, reconciling internal work with evolution. | Personal philosophical synthesis. |
| `ch09.core-values` | Live by Your Values | normative | premise | Honesty, long-term dealing, peer relationships and dropping anger serve as non-negotiable filters for relationships and work. | Personal value commitments. |
| `ch09.child-meaning` | Live by Your Values | empirical | premise | Having a child shifts what feels most important outside oneself and dissolves abstract angst over meaning. | Personal observation on parenthood and values. |

### Across the book

| Id | Section | Kind | Verdict | Claim | Reading |
|---|---|---|---|---|---|
| `x.undecided-conflict` | If You Can't Decide & Run Uphill | argument | proved | On an evenly split yes/no choice, 'if you can't decide, say no' and 'run uphill' agree iff saying yes is no more painful in the short term than saying no; no unscoped rule obeys both. | Encode 'can't decide -> no' as sayNoRule := false and 'run uphill' as runUphillRule := decide (noPain < yesPain). Whenever noPain < yesPain (e.g., leaving a safe job to start a company), the two adjacent rules prescribe opposite actions. Naval scopes 'say no' to long-lived lock-ins; 'run uphill' is stated generally. |
| `x.undecided-scope` | If You Can't Decide & Run Uphill | framework | witnessed | Separating long-term lock-in commitments (say no) from short-term effort tradeoffs (run uphill) lets one policy obey both rules on their respective domains. | Dispatch on isLockIn: apply sayNoRule to multi-year lock-ins (job, marriage, city) and runUphillRule to short-term effort tradeoffs (workout, difficult book). |
| `x.taught-vs-apprentice` | Building Wealth · Specific Knowledge | framework | witnessed | A skill can be learnable through apprenticeship or practice while remaining scarce and costly to replace, reconciling 'cannot be taught' with 'taught through apprenticeships'. | Witness a learnable skill (learnable = true) whose apprenticeship slots stay below demand (10 < 100) and whose training cost exceeds the wage differential over a 4-year horizon. |
| `x.wealth-happiness-shift` | Life Formulas I & Building Wealth / Learning Happiness | argument | proved | Money can raise happiness up to covering your burn rate and level off for all wealth above it, reconciling the 2008 additive formula with Naval's later obstacle-removal model. | Replace linear wealth (Life Formulas I, 2008) with min(wealth, burn) (Building Wealth: money solves money problems and removes obstacles; Learning Happiness: money is a small piece). Below burn, more money strictly raises the total; at or above burn, all wealth levels yield the same score. |
