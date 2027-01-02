import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Arithmetic

/-! FND04 D02 and FND05 D03. Names in the two sorts are independent.
The only set terms are variables. -/
namespace PC2D1.FND04.TwoSort
universe w
abbrev Tm := Arithmetic.Tm []
def one : Tm := Arithmetic.succ Arithmetic.zero

inductive Formula where
  | equal (s t : Tm)
  | setEq (u v : Nat)
  | mem (t : Tm) (u : Nat)
  | neg (a : Formula)
  | imp (a b : Formula)
  | all (x : Nat) (a : Formula)
  | allSet (u : Nat) (a : Formula)

namespace Formula
def conj (a b : Formula) := (a.imp b.neg).neg
def disj (a b : Formula) := a.neg.imp b
def iff (a b : Formula) := (a.imp b).conj (b.imp a)
def ex (x : Nat) (a : Formula) := (all x a.neg).neg
def exSet (u : Nat) (a : Formula) := (allSet u a.neg).neg

def fv : Formula → Finset Nat
  | .equal s t => s.varFinset ∪ t.varFinset
  | .setEq .. => ∅
  | .mem t _ => t.varFinset
  | .neg a | .allSet _ a => a.fv
  | .imp a b => a.fv ∪ b.fv
  | .all x a => a.fv.erase x

def fs : Formula → Finset Nat
  | .equal .. => ∅
  | .setEq u v => {u, v}
  | .mem _ u => {u}
  | .neg a | .all _ a => a.fs
  | .imp a b => a.fs ∪ b.fs
  | .allSet u a => a.fs.erase u

def binder (x : Nat) (used : Finset Nat) : Nat :=
  if x ∈ used then used.sup id + 1 else x

/-- Rename precisely when a free image could be captured. An update
shadows the original substitution at the bound variable. -/
def subst : Formula → (Nat → Tm) → (Nat → Nat) → Formula
  | .equal s t, σ, _ => .equal (s.subst σ) (t.subst σ)
  | .setEq u v, _, τ => .setEq (τ u) (τ v)
  | .mem t u, σ, τ => .mem (t.subst σ) (τ u)
  | .neg a, σ, τ => .neg (a.subst σ τ)
  | .imp a b, σ, τ => .imp (a.subst σ τ) (b.subst σ τ)
  | .all x a, σ, τ =>
    let y := binder x ((a.fv.erase x).biUnion fun i => (σ i).varFinset)
    .all y (a.subst (Function.update σ x (.var y)) τ)
  | .allSet u a, σ, τ =>
    let v := binder u ((a.fs.erase u).image τ)
    .allSet v (a.subst σ (Function.update τ u v))

def inst (a : Formula) (x : Nat) (t : Tm) := a.subst (FOL.single x t) id
def instSet (a : Formula) (u v : Nat) :=
  a.subst FirstOrder.Language.Term.var (Function.update id u v)

def IsArithmetic : Formula → Prop
  | .equal .. | .setEq .. | .mem .. => True
  | .neg a | .all _ a => a.IsArithmetic
  | .imp a b => a.IsArithmetic ∧ b.IsArithmetic
  | .allSet .. => False

/-- Separate stacks of binder depths, with even codes for free names. -/
def alphaCode : Formula → List Nat → List Nat → Formula
  | .equal s t, xs, _ =>
    .equal (s.relabel (FOL.Formula.leafCode xs)) (t.relabel (FOL.Formula.leafCode xs))
  | .setEq u v, _, us => .setEq (FOL.Formula.leafCode us u) (FOL.Formula.leafCode us v)
  | .mem t u, xs, us => .mem (t.relabel (FOL.Formula.leafCode xs)) (FOL.Formula.leafCode us u)
  | .neg a, xs, us => .neg (a.alphaCode xs us)
  | .imp a b, xs, us => .imp (a.alphaCode xs us) (b.alphaCode xs us)
  | .all x a, xs, us => .all 0 (a.alphaCode (x :: xs) us)
  | .allSet u a, xs, us => .allSet 0 (a.alphaCode xs (u :: us))

def Alpha (a b : Formula) := a.alphaCode [] [] = b.alphaCode [] []
end Formula

abbrev Sentence := {a : Formula // a.fv = ∅ ∧ a.fs = ∅}
abbrev Theory := Set Sentence

def close (a : Formula) : Sentence :=
  let b := (a.fv.sort (· ≤ ·)).foldr Formula.all a
  ⟨(a.fs.sort (· ≤ ·)).foldr Formula.allSet b, by
    have hn (l : List Nat) (i : Nat) :
        i ∈ (l.foldr Formula.all a).fv ↔ i ∈ a.fv ∧ i ∉ l := by
      induction l <;> simp [Formula.fv, *]
      grind
    have hs (l : List Nat) : (l.foldr Formula.all a).fs = a.fs := by
      induction l <;> simp [Formula.fs, *]
    have kn (l : List Nat) : (l.foldr Formula.allSet b).fv = b.fv := by
      induction l <;> simp [Formula.fv, *]
    have ks (l : List Nat) (i : Nat) :
        i ∈ (l.foldr Formula.allSet b).fs ↔ i ∈ b.fs ∧ i ∉ l := by
      induction l <;> simp [Formula.fs, *]
      grind
    constructor
    · rw [kn]
      ext i
      simp [b, hn]
    · ext i
      simp only [ks]
      simp [b, hs]⟩

def ofArithmetic : Arithmetic.Fm [] → Formula
  | .atom r _ => Fin.elim0 r.val
  | .equal s t => .equal s t
  | .neg a => .neg (ofArithmetic a)
  | .imp a b => .imp (ofArithmetic a) (ofArithmetic b)
  | .all x a => .all x (ofArithmetic a)

def Q : Theory := {s | s ∈ (Arithmetic.qBodies []).map (fun a => close (ofArithmetic a))}
def le (s t : Tm) := ofArithmetic (Arithmetic.le s t)
def lt (s t : Tm) := ofArithmetic (Arithmetic.lt s t)
def comparison (strict : Bool) (s t : Tm) := ofArithmetic (Arithmetic.comparison strict s t)
def boundedAll (strict : Bool) (x : Nat) (t : Tm) (a : Formula) : Formula :=
  .all x (.imp (comparison strict (.var x) t) a)
def boundedEx (strict : Bool) (x : Nat) (t : Tm) (a : Formula) : Formula :=
  .ex x (.conj (comparison strict (.var x) t) a)

/-- Set equality expands extensionally with an unbounded number
quantifier, so is not an elementary bounded test. -/
inductive Delta0 : Formula → Prop where
  | equal (s t : Tm) : Delta0 (.equal s t)
  | mem (t : Tm) (u : Nat) : Delta0 (.mem t u)
  | cmp (strict : Bool) (s t : Tm) : Delta0 (comparison strict s t)
  | neg {a} : Delta0 a → Delta0 (.neg a)
  | imp {a b} : Delta0 a → Delta0 b → Delta0 (.imp a b)
  | all (strict : Bool) (x : Nat) (t : Tm) {a} :
      x ∉ t.varFinset → Delta0 a → Delta0 (boundedAll strict x t a)
  | ex (strict : Bool) (x : Nat) (t : Tm) {a} :
      x ∉ t.varFinset → Delta0 a → Delta0 (boundedEx strict x t a)
  | alpha {a b} : Delta0 a → Formula.Alpha a b → Delta0 b

def Sigma1 (a : Formula) := ∃ (xs : List Nat), ∃ b, Delta0 b ∧ a = xs.foldr Formula.ex b

def extensionality : Sentence :=
  close (.imp (.all 0 (.iff (.mem (.var 0) 0) (.mem (.var 0) 1))) (.setEq 0 1))

def setInduction : Sentence :=
  close (.imp (.conj (.mem Arithmetic.zero 0)
    (.all 0 (.imp (.mem (.var 0) 0) (.mem (Arithmetic.succ (.var 0)) 0))))
    (.all 0 (.mem (.var 0) 0)))

def comprehension (x u : Nat) (a : Formula) : Sentence :=
  close (.exSet u (.all x (.iff (.mem (.var x) u) a)))

def ACA : Theory := Q ∪ {extensionality, setInduction} ∪
  {s | ∃ x u a, Formula.IsArithmetic a ∧ u ∉ a.fs ∧ s = comprehension x u a}

open HilbertSyntax (Pattern)
def fill {n : Nat} : Pattern n → (Fin n → Formula) → Formula
  | .letter i, f => f i
  | .neg a, f => .neg (fill a f)
  | .imp a b, f => .imp (fill a f) (fill b f)

/-- Finite derivations from sentences. Both sorts use the classical
Hilbert rules, with alpha variants permitted at substitution outputs. -/
inductive HilbertTree (T : Theory) : Formula → Type where
  | premise (s : Sentence) (h : s ∈ T) : HilbertTree T s.val
  | taut {n} (p : Pattern n) (f : Fin n → Formula) (h : ∀ v, p.eval v = true) :
      HilbertTree T (fill p f)
  | inst (x : Nat) (a : Formula) (t : Tm) (b : Formula) (h : (a.inst x t).Alpha b) :
      HilbertTree T (.imp (.all x a) b)
  | instSet (u : Nat) (a : Formula) (v : Nat) (b : Formula) (h : (a.instSet u v).Alpha b) :
      HilbertTree T (.imp (.allSet u a) b)
  | dist (x : Nat) (a b : Formula) (h : x ∉ a.fv) :
      HilbertTree T (.imp (.all x (.imp a b)) (.imp a (.all x b)))
  | distSet (u : Nat) (a b : Formula) (h : u ∉ a.fs) :
      HilbertTree T (.imp (.allSet u (.imp a b)) (.imp a (.allSet u b)))
  | refl (t : Tm) : HilbertTree T (.equal t t)
  | reflSet (u : Nat) : HilbertTree T (.setEq u u)
  | replace (x : Nat) (a : Formula) (s t : Tm) (b c : Formula)
      (hs : (a.inst x s).Alpha b) (ht : (a.inst x t).Alpha c) :
      HilbertTree T (.imp (.equal s t) (.imp b c))
  | replaceSet (w : Nat) (a : Formula) (u v : Nat) (b c : Formula)
      (hu : (a.instSet w u).Alpha b) (hv : (a.instSet w v).Alpha c) :
      HilbertTree T (.imp (.setEq u v) (.imp b c))
  | mp {a b} (major : HilbertTree T (.imp a b)) (minor : HilbertTree T a) : HilbertTree T b
  | gen (x : Nat) {a} (d : HilbertTree T a) : HilbertTree T (.all x a)
  | genSet (u : Nat) {a} (d : HilbertTree T a) : HilbertTree T (.allSet u a)

def Derives (T : Theory) (a : Formula) := Nonempty (HilbertTree T a)
def Proves (T : Theory) (s : Sentence) := Derives T s.val

/- The structure interprets exactly the arithmetic functions. Neither
standardness nor satisfaction of Q is built into realization. -/
def Formula.Realize {M : Type w} [(Arithmetic.lang []).Structure M] [Nonempty M] (S : Set (Set M)) [Nonempty S] : Formula → (Nat → M) → (Nat → S) → Prop
  | .equal s t, ρ, _ => s.realize ρ = t.realize ρ
  | .setEq u v, _, η => η u = η v
  | .mem t u, ρ, η => t.realize ρ ∈ (η u).val
  | .neg a, ρ, η => ¬ a.Realize S ρ η
  | .imp a b, ρ, η => a.Realize S ρ η → b.Realize S ρ η
  | .all x a, ρ, η => ∀ m : M, a.Realize S (Function.update ρ x m) η
  | .allSet u a, ρ, η => ∀ U : S, a.Realize S ρ (Function.update η u U)

def Valid {M : Type w} [(Arithmetic.lang []).Structure M] [Nonempty M] (S : Set (Set M)) [Nonempty S] (a : Formula) := ∀ ρ η, a.Realize S ρ η
def Models {M : Type w} [(Arithmetic.lang []).Structure M] [Nonempty M] (S : Set (Set M)) [Nonempty S] (T : Theory) := ∀ s ∈ T, Valid S s.val

namespace Expected
def TmType := Type
def FormulaType := Type
def FormulaValue := @PC2D1.FND04.TwoSort.Formula
def SentenceType := Type
def TheoryType := Type
def oneType := Tm
def Formula_conjType := Formula → Formula → Formula
def Formula_disjType := Formula → Formula → Formula
def Formula_iffType := Formula → Formula → Formula
def Formula_exType := Nat → Formula → Formula
def Formula_exSetType := Nat → Formula → Formula
def Formula_fvType := Formula → Finset Nat
def Formula_fsType := Formula → Finset Nat
def Formula_binderType := Nat → Finset Nat → Nat
def Formula_substType := Formula → (Nat → Tm) → (Nat → Nat) → Formula
def Formula_instType := Formula → Nat → Tm → Formula
def Formula_instSetType := Formula → Nat → Nat → Formula
def Formula_IsArithmeticType := Formula → Prop
def Delta0Type := Formula → Prop
def Delta0Value := @PC2D1.FND04.TwoSort.Delta0
def Sigma1Type := Formula → Prop
def Formula_alphaCodeType := Formula → List Nat → List Nat → Formula
def Formula_AlphaType := Formula → Formula → Prop
def closeType := Formula → Sentence
def ofArithmeticType := Arithmetic.Fm [] → Formula
def QType := Theory
def ACAType := Theory
def leType := Tm → Tm → Formula
def ltType := Tm → Tm → Formula
def comparisonType := Bool → Tm → Tm → Formula
def boundedAllType := Bool → Nat → Tm → Formula → Formula
def boundedExType := Bool → Nat → Tm → Formula → Formula
def extensionalityType := Sentence
def setInductionType := Sentence
def comprehensionType := Nat → Nat → Formula → Sentence
def fillType := {n : Nat} → Pattern n → (Fin n → Formula) → Formula
def HilbertTreeType := Theory → Formula → Type
def HilbertTreeValue := @PC2D1.FND04.TwoSort.HilbertTree
def DerivesType := Theory → Formula → Prop
def ProvesType := Theory → Sentence → Prop
def Formula_RealizeType := {M : Type w} → [(Arithmetic.lang []).Structure M] → [Nonempty M] → (S : Set (Set M)) → [Nonempty S] → Formula → (Nat → M) → (Nat → S) → Prop
def ValidType := {M : Type w} → [(Arithmetic.lang []).Structure M] → [Nonempty M] → (S : Set (Set M)) → [Nonempty S] → Formula → Prop
def ModelsType := {M : Type w} → [(Arithmetic.lang []).Structure M] → [Nonempty M] → (S : Set (Set M)) → [Nonempty S] → Theory → Prop
end Expected
end PC2D1.FND04.TwoSort
