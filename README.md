# Naval in Lean

[![The Almanack of Naval Ravikant in Lean 4. Each mark represents one ledger entry.](site/img/card.png)](https://promptitative.github.io/naval-in-lean/)

Naval Ravikant recommends setting an "absurdly high" aspirational hourly rate—even before you have money ($5,000/hr when his own realized rate in hindsight was $1,000/hr)—and outsourcing any task that costs less than that rate.

What happens to tasks priced at $2,000/hr?

[Try the hourly-rate model](https://promptitative.github.io/naval-in-lean/#f=ch04.hourly-rate) · [Try the $1B judgment spread](https://promptitative.github.io/naval-in-lean/#f=ch05.judgment-ten-percent) · [Read the full ledger](REPORT.md) · [Inspect the proofs](NavalInLean/Ch04.lean)

This is a Lean 4 audit of selected arguments, arithmetic claims, mental models and life formulas from *The Almanack of Naval Ravikant* (compiled by Eric Jorgenson). Of 98 entries across the book, 48 carry formal Lean checks and 50 record advice, definitions or empirical premises. Six inferences have counterexamples under the stated readings, and every one carries a proved repair.

## One $1B judgment call, different spreads

In *Building Judgment*, Naval writes that managing $1 billion and being right 10 percent more often (80% instead of 70%) creates $100 million of value on a judgment call. Expected value gain equals `(accuracy edge) × (right payoff − wrong payoff)`.

| Right-vs-wrong spread on $1B | Accuracy edge | Expected value added | Matches $100M? |
| ---: | ---: | ---: | --- |
| +20% vs. 0% ($200M) | +10 pts | $20M | No |
| +50% vs. 0% ($500M) | +10 pts | $50M | No |
| +100% vs. 0% ($1,000M) | +10 pts | $100M | Yes |
| +50% vs. −50% ($1,000M) | +10 pts | $100M | Yes |

[Ch05.lean](NavalInLean/Ch05.lean) proves the exact identity over signed payoffs: a 10-percentage-point edge on $1B creates $100M if and only if the spread between right and wrong equals 100% of the entire fund.

## Six inferences to inspect

| Passage | What the check adds |
| --- | --- |
| [Aspirational hourly rate](NavalInLean/Ch04.lean) | The unique cutoff that accepts net-positive outsourcing and rejects net-negative outsourcing is your actual expected freed-hour value `v`; any recurring task in `(v, asp)` drains a finite bankroll in finitely many hours. |
| [10% better judgment on $1B](NavalInLean/Ch05.lean) | Expected value added is `(p₂ − p₁) × (vRight − vWrong)`. Getting $100M from a 10-point edge requires a $1,000M spread between right and wrong calls. |
| [Status games & putting others down](NavalInLean/Ch04.lean) | Strict rankings are proved zero-sum (`Fintype.sum_bijective`), yet two runners can both improve (80 → 95 vs. 90 → 92) and swap rank without anyone sabotaging anyone. |
| [Redefining until you are #1](NavalInLean/Ch01.lean) | Narrowing cuts both competitors and buyers. A viable #1 scalable niche exists iff you reach 1 competitor at or before the last step where demand stays above target (`kComp ≤ kDem`). |
| [Trainable vs. replaceable](NavalInLean/Ch01.lean) | Replacing an incumbent via training pays iff `trainCost < horizon × (wage − wBase)`, leaving incumbents a replacement-proof rent up to `trainCost / horizon` even for 100% trainable skills. |
| [Satisfaction vs. success](NavalInLean/Ch07.lean) | Part II poses a binary choice ("Choose"), yet Part I credits Naval’s highest-earning year to intrinsic play. Once play can drive success, mutual exclusion holds iff satisfaction and play never coexist. |

## What checks out (and how adjacent rules fit)

- **30% compounding for 30 years** ([Ch02.lean](NavalInLean/Ch02.lean)): `13^30 / 10^30` lies strictly between `2,619` and `2,620` ("thousands of times your money" checks out by exact integer arithmetic).
- **100 users at 20%/month** ([Ch02.lean](NavalInLean/Ch02.lean)): crosses 1,000,000 users in month 51 (just over 4 years).
- **Run Uphill** ([Ch06.lean](NavalInLean/Ch06.lean)): under present bias (`w > 1`), if two choices feel tied (`w · s₁ + l₁ = w · s₂ + l₂`) and choice 1 hurts more now (`s₁ < s₂`), choice 1 strictly beats choice 2 in both long-term gain and true total value.
- **Say no vs. run uphill** ([Across.lean](NavalInLean/Across.lean)): adjacent sections disagree iff saying yes hurts more in the short term; separating multi-year lock-ins from short-term effort tradeoffs lets one policy satisfy both.
- **"Turtles all the way down"** ([Ch09.lean](NavalInLean/Ch09.lean)): every nonempty finite set under an irreflexive, transitive "why?" relation has an ungrounded minimal element—endless justification is impossible on a finite chain.

## Verdicts

| Verdict | Entries | Evidence |
| --- | ---: | --- |
| Proved | 24 | A deduction under explicit assumptions |
| Witnessed | 10 | A model exhibiting a possibility or compatibility |
| Computed | 8 | Exact arithmetic on figures in the book |
| Repaired | 6 | A counterexample and a proof of a qualified claim |
| Refuted | 0 | A counterexample without a repair |
| Premise | 50 | A statement recorded in words with no proof |
| **Total** | **98** | **54 named theorems across 48 checked entries** |

[Core.lean](NavalInLean/Core.lean) ties each verdict to its proof term. A premise carries no Lean proposition. Each repair requires both a counterexample and a proof of the alternative. [Report.lean](Report.lean) enforces coverage, unique IDs and consistency between verdicts and flaw labels.

## Reading the results

*The Almanack of Naval Ravikant* compiles tweets, essays and podcast interviews spanning 2008–2020. We read each aphorism alongside its surrounding explanation and separated conversational hyperbole (such as "top 0.00001%" of readers, computed at 700 people on a 7-billion planet) and informal 2008 notes ("algorithms for success, not definitions") from structural claims.

Two independent AI referees audited every proposed flaw and every Lean theorem against the extracted book text. Two initial flaw candidates (*Run Uphill* and the 2008 *Life Formulas* recurrence) were dropped as unfair or pedantic, and weak proofs were rewritten or downgraded to premises before publication.

## Reproduce the audit

Lean and Mathlib are pinned to 4.36.0. Run from the repository root.

```sh
lake exe cache get
lake build
./tools/audit.sh
lake exe report
python3 tools/site_data.py
git diff --exit-code REPORT.md site/data
```

The audit verifies that the ledger depends only on `propext`, `Classical.choice` and `Quot.sound` (zero `sorry`, `admit`, `native_decide` or custom axioms). Rebuild the 1600 × 900 social cards with `./tools/render_images.sh` and Chrome.

The [MIT license](LICENSE) covers the code and site. The book itself is freely available at [navalmanack.com](https://www.navalmanack.com/) and is not included.

[Book 1 · Zero to Lean](https://github.com/promptitative/zero-to-lean) · [Book 2 · Laws of Lean](https://github.com/promptitative/laws-of-lean) · [promptitative.com](https://promptitative.com/)
