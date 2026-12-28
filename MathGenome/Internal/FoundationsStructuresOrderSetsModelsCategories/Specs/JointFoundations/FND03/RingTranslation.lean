import Mathlib.ModelTheory.Algebra.Field.Basic
import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing
import Mathlib.ModelTheory.Complexity
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Valuation.Basic

open FirstOrder FirstOrder.Language MvPolynomial
universe u v
noncomputable section
namespace JointFoundations.FND03.RingTranslation

abbrev lang (R : ℕ → Type) : Language := ⟨ringFunc, R⟩
abbrev pureRing := Language.ring
inductive Binary : ℕ → Type
  | symbol : Binary 2
abbrev expanded := lang Binary

abbrev Interpretation (R : ℕ → Type) (K : Type u) :=
  ∀ {k}, R k → (Fin k → K) → Prop

variable {R : ℕ → Type} {K : Type u} {α : Type} {n : ℕ}

@[instance_reducible] def model [CommRing K] (r : Interpretation R K) : (lang R).Structure K where
  funMap := (FirstOrder.Ring.compatibleRingOfRing K).toStructure.funMap
  RelMap := r

@[instance_reducible] def pureModel (K : Type u) [Field K] : pureRing.Structure K :=
  (FirstOrder.Ring.compatibleRingOfRing K).toStructure

def pureRel (K : Type u) : Interpretation (fun _ => Empty) K := fun a => Empty.elim a

def orderRel [LT K] : Interpretation Binary K
  | _, .symbol, x => x 0 < x 1

def divRel [Field K] {Γ : Type v} [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) : Interpretation Binary K
  | _, .symbol, x => w (x 1) ≤ w (x 0)

def inclusion (R : ℕ → Type) : pureRing →ᴸ lang R where
  onFunction := fun {_} => id
  onRelation := fun {_} => Empty.elim

abbrev Poly (α : Type) := MvPolynomial α ℤ

def polynomial (t : (lang R).Term α) : Poly α :=
  letI := model (R := R) (K := Poly α) (fun _ _ => False)
  t.realize X

def asTerm (R : ℕ → Type) (p : Poly α) : (lang R).Term α :=
  (inclusion R).onTerm (FirstOrder.Ring.termOfFreeCommRing
    ((freeCommRingEquivMvPolynomialInt α).symm p))

inductive Conditions (R : ℕ → Type) (α : Type) : ℕ → Type
  | bot {n : ℕ} : Conditions R α n
  | eq {n : ℕ} (p q : Poly (α ⊕ Fin n)) : Conditions R α n
  | rel {n k : ℕ} (a : R k) (p : Fin k → Poly (α ⊕ Fin n)) : Conditions R α n
  | imp {n : ℕ} (p q : Conditions R α n) : Conditions R α n
  | all {n : ℕ} (p : Conditions R α (n+1)) : Conditions R α n

def translate : ∀ {n}, (lang R).BoundedFormula α n → Conditions R α n
  | _, .falsum => .bot
  | _, .equal t s => .eq (polynomial t) (polynomial s)
  | _, .rel a t => .rel a (fun i => polynomial (t i))
  | _, .imp p q => .imp (translate p) (translate q)
  | _, .all p => .all (translate p)

def Conditions.formula : ∀ {n}, Conditions R α n → (lang R).BoundedFormula α n
  | _, .bot => .falsum
  | _, .eq p q => .equal (asTerm R p) (asTerm R q)
  | _, .rel a p => .rel a (fun i => asTerm R (p i))
  | _, .imp p q => .imp p.formula q.formula
  | _, .all p => .all p.formula

def Conditions.QF : ∀ {n}, Conditions R α n → Prop
  | _, .imp p q => p.QF ∧ q.QF
  | _, .all _ => False
  | _, _ => True

def Conditions.Holds [Field K] (r : Interpretation R K) (s : α → K) :
    ∀ {n}, Conditions R α n → (Fin n → K) → Prop
  | _, .bot, _ => False
  | _, .eq p q, b => aeval (Sum.elim s b) p = aeval (Sum.elim s b) q
  | _, .rel a p, b => r a (fun i => aeval (Sum.elim s b) (p i))
  | _, .imp p q, b => p.Holds r s b → q.Holds r s b
  | _, .all p, b => ∀ x : K, p.Holds r s (Fin.snoc b x)

end JointFoundations.FND03.RingTranslation

open JointFoundations.FND03.RingTranslation
namespace Specs.JointFoundations.FND03.RingTranslation

def fieldModel_type : Prop := ∀ (K : Type u) [Field K],
  letI := pureModel K
  K ⊨ Theory.field

def evalPolynomial_type : Prop := ∀ {R : ℕ → Type} {α : Type} {K : Type u} [Field K]
    (r : Interpretation R K) (s : α → K) (t : (lang R).Term α),
  letI := model r
  aeval s (polynomial t) = t.realize s

def evalTerm_type : Prop := ∀ {R : ℕ → Type} {α : Type} {K : Type u} [Field K]
    (r : Interpretation R K) (s : α → K) (p : Poly α),
  letI := model r
  (asTerm R p).realize s = aeval s p

def familyTerms_type : Prop := ∀ {R : ℕ → Type} {α : Type} {ι : Type v} (p : ι → Poly α),
  ∃ t : ι → (lang R).Term α, ∀ {K : Type u} [Field K] (r : Interpretation R K) (s : α → K),
    letI := model r
    ∀ i, (t i).realize s = aeval s (p i)

def translateTruth_type : Prop := ∀ {R : ℕ → Type} {α : Type} {K : Type u} [Field K]
    (r : Interpretation R K) (s : α → K) {n : ℕ} (p : (lang R).BoundedFormula α n) (b : Fin n → K),
  letI := model r
  (translate p).Holds r s b ↔ p.Realize s b

def formulaTruth_type : Prop := ∀ {R : ℕ → Type} {α : Type} {K : Type u} [Field K]
    (r : Interpretation R K) (s : α → K) {n : ℕ} (p : Conditions R α n) (b : Fin n → K),
  letI := model r
  p.formula.Realize s b ↔ p.Holds r s b

def translateQF_type : Prop := ∀ {R : ℕ → Type} {α : Type} {n : ℕ}
    (p : (lang R).BoundedFormula α n), p.IsQF → (translate p).QF

def formulaQF_type : Prop := ∀ {R : ℕ → Type} {α : Type} {n : ℕ}
    (p : Conditions R α n), p.QF → p.formula.IsQF

def extendFractions_type : Prop := ∀ {A : Type u} {B : Type v} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] (e : A ≃+* B),
  ∃ f : FractionRing A ≃+* FractionRing B, ∀ a,
    f (algebraMap A (FractionRing A) a) = algebraMap B (FractionRing B) (e a)

end Specs.JointFoundations.FND03.RingTranslation
