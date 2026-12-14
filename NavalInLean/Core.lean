module

public section

/-!
# The claim ledger

Each selected statement or model drawn from *The Almanack of Naval Ravikant* (compiled by
Eric Jorgenson) becomes one `Claim`. A claim holds:

* `prop`: the statement written as an optional Lean proposition, under a reading we state in `reading`;
* `verdict`: what Lean found. A verdict that says "true" or "false" must carry the proof,
  so the ledger cannot report a result that Lean did not check.

The verdicts:

* `proved h`: the statement follows from the premises written in the file (`h : prop`): a real
  inference or a general theorem.
* `witnessed h`: a model is exhibited in which the statement holds (`h : prop`, usually an `∃`).
  This shows the statement is coherent (a definition is not empty, two claims can hold
  together), not that it is true of the world.
* `computed h`: arithmetic on figures in the book (`h : prop`).
* `refuted h`: the statement is false as read: a counter-model, a contradiction or
  arithmetic that does not come out (`h : ¬ prop`).
* `repaired Q h fix`: false as stated (`h : ¬ prop`), but a nearby statement `Q`, usually
  the claim plus the assumption the book left out, is proved (`fix : Q`).
* `premise`: an empirical or normative claim. Logic cannot prove it; it is recorded as text
  without assigning it a spurious proof or proposition.

A claim marked `refuted` or `repaired` must name its `flaw`; no other claim may. `minor` marks
a flaw that is real but small (a loose phrase, a notation slip that does not affect the argument).
`Report.lean` enforces this and fails if it is broken.
-/

namespace NavalInLean

/-- Where the claim sits in the book. -/
inductive Chapter
  | intro
  | ch (n : Nat)
  | cross
  deriving Repr, DecidableEq, Inhabited

/-- What kind of statement the book makes. -/
inductive Kind
  /-- Introduces a concept or term. -/
  | definition
  /-- A classification: a 2×2, a list of n things, a partition. -/
  | framework
  /-- A fact about the world: history, psychology, a data point. -/
  | empirical
  /-- Advice: what one should do. -/
  | normative
  /-- An inference from premises to a conclusion. -/
  | argument
  /-- A figure or arithmetic relation printed in the text. -/
  | numeric
  deriving Repr, DecidableEq, Inhabited

/-- Named reasoning flaws. -/
inductive Flaw
  /-- Two statements in the book cannot both hold. -/
  | contradiction
  /-- The claim undermines itself when applied to itself. -/
  | selfDefeating
  /-- The conclusion does not follow from the stated premises (a counter-model exists). -/
  | nonSequitur
  /-- A split presented as exhaustive is not. -/
  | falseDilemma
  /-- From `P → Q` and `Q`, concluding `P`. -/
  | affirmingConsequent
  /-- Inference drawn only from the survivors. -/
  | survivorship
  /-- One word used in two senses within one argument. -/
  | equivocation
  /-- The conclusion is assumed in a premise. -/
  | circular
  /-- What holds for each part is taken to hold for the whole, or the reverse. -/
  | composition
  /-- A general rule drawn from too few cases. -/
  | hastyGeneralization
  /-- The book's own arithmetic or formula does not come out. -/
  | numericError
  /-- No possible observation could count against the claim. -/
  | unfalsifiable
  /-- Two different measures compared as if they were the same. -/
  | unitMismatch
  deriving Repr, DecidableEq, Inhabited

/-- The verdict carries its evidence. -/
inductive Verdict : Option Prop → Type
  | proved {P : Prop} (h : P) : Verdict (some P)
  | witnessed {P : Prop} (h : P) : Verdict (some P)
  | computed {P : Prop} (h : P) : Verdict (some P)
  | refuted {P : Prop} (h : ¬P) : Verdict (some P)
  | repaired {P : Prop} (Q : Prop) (h : ¬P) (fix : Q) : Verdict (some P)
  | premise : Verdict none

namespace Verdict

def tag {P : Option Prop} : Verdict P → String
  | proved _ => "proved"
  | witnessed _ => "witnessed"
  | computed _ => "computed"
  | refuted _ => "refuted"
  | repaired _ _ _ => "repaired"
  | premise => "premise"

/-- `true` for the verdicts that say the statement, as read, fails. -/
def negative {P : Option Prop} : Verdict P → Bool
  | refuted _ => true
  | repaired _ _ _ => true
  | _ => false

end Verdict

/-- One statement from the book and what Lean found about it. -/
structure Claim where
  /-- Unique id: `chNN.short-slug` (`intro.` for the Tweetstorm overview,
  `x.` for cross-chapter findings). -/
  id : String
  chapter : Chapter
  /-- The section heading in the book. -/
  section_ : String
  /-- The claim in plain words. Paraphrase; quote at most a short phrase. -/
  text : String
  kind : Kind
  /-- How the words were turned into logic: the choices a reader could dispute. -/
  reading : String
  prop : Option Prop := none
  verdict : Verdict prop
  flaw : Option Flaw := none
  /-- The flaw is real but small. Only allowed when `flaw` is set. -/
  minor : Bool := false
  /-- What the finding means, in one or two sentences. Required for flaws. -/
  note : String := ""

namespace Claim

/-- A claim's flaw field agrees with its verdict. -/
def wellFormed (c : Claim) : Bool :=
  c.flaw.isSome == c.verdict.negative && (c.flaw.isNone || c.note != "") &&
    (!c.minor || c.flaw.isSome)

end Claim

def Chapter.label : Chapter → String
  | .intro => "Tweetstorm"
  | .ch 1 => "Ch. 1 · Wealth & Specific Knowledge"
  | .ch 2 => "Ch. 2 · Compounding & Equity"
  | .ch 3 => "Ch. 3 · Leverage & Judgment Pay"
  | .ch 4 => "Ch. 4 · Focus, Status & Luck"
  | .ch 5 => "Ch. 5 · Clear Thinking & Decisions"
  | .ch 6 => "Ch. 6 · Mental Models & Reading"
  | .ch 7 => "Ch. 7 · Learning Happiness"
  | .ch 8 => "Ch. 8 · Saving Yourself"
  | .ch 9 => "Ch. 9 · Philosophy & Formulas"
  | .ch n => s!"Ch. {n}"
  | .cross => "Across the book"

def Kind.label : Kind → String
  | .definition => "definition"
  | .framework => "framework"
  | .empirical => "empirical"
  | .normative => "normative"
  | .argument => "argument"
  | .numeric => "numeric"

def Flaw.label : Flaw → String
  | .contradiction => "contradiction"
  | .selfDefeating => "self-defeating"
  | .nonSequitur => "non sequitur"
  | .falseDilemma => "false dilemma"
  | .affirmingConsequent => "affirming the consequent"
  | .survivorship => "survivorship bias"
  | .equivocation => "equivocation"
  | .circular => "circular"
  | .composition => "composition"
  | .hastyGeneralization => "hasty generalization"
  | .numericError => "numeric error"
  | .unfalsifiable => "unfalsifiable"
  | .unitMismatch => "unit mismatch"

end NavalInLean
