import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Arithmetic
import Mathlib.SetTheory.Ordinal.Family

namespace PC2D1.FND04.InductionOrders
open Arithmetic HilbertSyntax

/-- D02. The only free names allowed are the displayed argument slots.
Numerical parameters are already part of the syntax as numerals. -/
structure Presentation where
  D : Fm [1]
  R : Fm [1]
  arg : Nat
  left : Nat
  right : Nat
  distinct : left ≠ right
  pureD : IsArithmetic D
  pureR : IsArithmetic R
  freeD : D.fv ⊆ {arg}
  freeR : R.fv ⊆ {left, right}

namespace Presentation

/-- The interpretation of the unused predicate is immaterial by purity. -/
def domain (p : Presentation) : Set Nat :=
  letI := standardExpansion [1] (fun _ _ => False)
  {n | p.D.toFOL.Realize (Function.update (fun _ => 0) p.arg n)}

def precedes (p : Presentation) (m n : Nat) : Prop :=
  letI := standardExpansion [1] (fun _ _ => False)
  p.R.toFOL.Realize (Function.update (Function.update (fun _ => 0) p.left m) p.right n)

def rel (p : Presentation) (m n : p.domain) : Prop := p.precedes m.val n.val

def Ordered (p : Presentation) : Prop := IsWellOrder p.domain p.rel

noncomputable def otp (p : Presentation) (h : p.Ordered) : Ordinal.{0} :=
  @Ordinal.type p.domain p.rel h

def member (p : Presentation) (t : Tm [1]) := p.D.inst p.arg t

/-- Simultaneous substitution also handles names exchanged between slots. -/
def before (p : Presentation) (s t : Tm [1]) :=
  p.R.subst (Function.update (FOL.single p.left s) p.right t)

def segment (p : Presentation) (a t : Tm [1]) :=
  (p.member t).conj (p.before t a)

end Presentation

/-- x is the distinguished argument of Y. The second binder is fresh
for all its free parameters, including when Y ignores x. -/
def progOn (p : Presentation) (d : Tm [1] → Fm [1]) (x : Nat) (Y : Fm [1]) : Fm [1] :=
  let m := (insert x Y.fv).sup id + 1
  let prev := Formula.all m ((d (.var m)).imp
    ((p.before (.var m) (.var x)).imp (Y.inst x (.var m))))
  .all x ((d (.var x)).imp (prev.imp Y))

def allOn (d : Tm [1] → Fm [1]) (x : Nat) (Y : Fm [1]) : Fm [1] :=
  .all x ((d (.var x)).imp Y)

def tiOn (p : Presentation) (d : Tm [1] → Fm [1]) (x : Nat) (Y : Fm [1]) :=
  close ((progOn p d x Y).imp (allOn d x Y))

namespace Presentation

def prog (p : Presentation) (x : Nat) (Y : Fm [1]) :=
  progOn p p.member x Y

def TI (p : Presentation) (x : Nat) (Y : Fm [1]) :=
  tiOn p p.member x Y

/-- Y<a. The binder avoids both the bound term and Y's parameters. -/
def below (p : Presentation) (a : Tm [1]) (x : Nat) (Y : Fm [1]) : Fm [1] :=
  let c := (insert x (a.varFinset ∪ Y.fv)).sup id + 1
  .all c ((p.member (.var c)).imp ((p.before (.var c) a).imp (Y.inst x (.var c))))

def TIbelow (p : Presentation) (a x : Nat) (Y : Fm [1]) :=
  tiOn p (p.segment (numeral a)) x Y

def test (p : Presentation) := p.TI 0 (X (.var 0))

def measured (p : Presentation) : Prop := p.Ordered ∧ Proves PAX p.test

end Presentation

noncomputable def inductionOrdinal : Ordinal.{0} :=
  ⨆ p : {p : Presentation // p.measured}, p.val.otp p.property.1

namespace Expected
def PresentationType := Type
def PresentationValue := Presentation
def domainType := Presentation → Set Nat
def precedesType := Presentation → Nat → Nat → Prop
def relType := (p : Presentation) → p.domain → p.domain → Prop
def OrderedType := Presentation → Prop
def otpType := (p : Presentation) → p.Ordered → Ordinal.{0}
def memberType := Presentation → Tm [1] → Fm [1]
def beforeType := Presentation → Tm [1] → Tm [1] → Fm [1]
def segmentType := Presentation → Tm [1] → Tm [1] → Fm [1]
def progOnType := Presentation → (Tm [1] → Fm [1]) → Nat → Fm [1] → Fm [1]
def allOnType := (Tm [1] → Fm [1]) → Nat → Fm [1] → Fm [1]
def tiOnType := Presentation → (Tm [1] → Fm [1]) → Nat → Fm [1] → Sentence (lang [1])
def progType := Presentation → Nat → Fm [1] → Fm [1]
def TIType := Presentation → Nat → Fm [1] → Sentence (lang [1])
def belowType := Presentation → Tm [1] → Nat → Fm [1] → Fm [1]
def TIbelowType := Presentation → Nat → Nat → Fm [1] → Sentence (lang [1])
def testType := Presentation → Sentence (lang [1])
def measuredType := Presentation → Prop
def inductionOrdinalType := Ordinal.{0}
end Expected
end PC2D1.FND04.InductionOrders

