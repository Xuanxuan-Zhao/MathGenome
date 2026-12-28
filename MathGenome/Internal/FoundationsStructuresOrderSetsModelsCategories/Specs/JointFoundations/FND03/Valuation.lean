import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.Order.AddGroupWithTop
import Mathlib.Algebra.Order.Group.Units
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Polynomial.Derivative

noncomputable section
namespace JointFoundations.FND03.Valued

universe u v
variable {K : Type u} [Field K] {L : Type v} [Field L]
variable (A : ValuationSubring K) (B : ValuationSubring L)

abbrev Residue := IsLocalRing.ResidueField A
abbrev maximalIdeal := IsLocalRing.maximalIdeal A
abbrev Gamma := OrderDual (Additive A.ValueGroupˣ)

def finiteValue (x : Kˣ) : Gamma A :=
  OrderDual.toDual (Additive.ofMul (Units.map A.valuation.toMonoidHom x))

def value (x : K) : WithTop (Gamma A) := by
  classical
  exact if h : x = 0 then ⊤ else ↑(finiteValue A (Units.mk0 x h))

def residue (x : K) : Residue A := by
  classical
  exact if h : x ∈ A then IsLocalRing.residue A ⟨x,h⟩ else 0

def Divides (x y : K) : Prop := A.valuation y ≤ A.valuation x

def IsValuedEmbedding (f : K →+* L) : Prop :=
  ∀ x y, Divides A x y ↔ Divides B (f x) (f y)

def Extends (f : K →+* L) : Prop := IsValuedEmbedding A B f

def Henselian : Prop :=
  ∀ (p : Polynomial A) (a : Residue A),
    (p.map (IsLocalRing.residue A)).eval a = 0 →
    (Polynomial.derivative (p.map (IsLocalRing.residue A))).eval a ≠ 0 →
    ∃ x : A, IsLocalRing.residue A x = a ∧ p.eval x = 0

def IsAngularComponent (ac : K → Residue A) : Prop :=
  (∀ x y : K, x ≠ 0 → y ≠ 0 → ac (x*y) = ac x * ac y) ∧
  (∀ x : Aˣ, ac (x : K) = IsLocalRing.residue A (x : A)) ∧ ac 0 = 0

variable {A B} {f : K →+* L}

theorem IsValuedEmbedding.mem_iff (h : IsValuedEmbedding A B f) (x : K) :
    x ∈ A ↔ f x ∈ B := by
  simpa [Divides] using h 1 x

def integralMap (h : IsValuedEmbedding A B f) : A →+* B :=
  (f.comp A.subtype).codRestrict B (fun x => (h.mem_iff x).mp x.property)

instance integralMap_local (h : IsValuedEmbedding A B f) : IsLocalHom (integralMap h) where
  map_nonunit x hx := by
    apply (A.valuation_eq_one_iff x).mpr
    apply le_antisymm (A.valuation_le_one x)
    apply (show Divides A x 1 → 1 ≤ A.valuation x by simp [Divides])
    apply (h x 1).mpr
    have he : B.valuation (f x) = 1 := (B.valuation_eq_one_iff _).mp hx
    simp [Divides, he]

def residueMap (h : IsValuedEmbedding A B f) : Residue A →+* Residue B :=
  IsLocalRing.ResidueField.map (integralMap h)

theorem finiteValue_surjective (A : ValuationSubring K) :
    Function.Surjective (finiteValue A) := by
  intro g
  let a := (OrderDual.ofDual g).toMul
  obtain ⟨x,hx⟩ := A.valuation_surjective (a : A.ValueGroup)
  have hn : x ≠ 0 := by
    intro e
    apply a.ne_zero
    rw [← hx,e,map_zero]
  refine ⟨Units.mk0 x hn, ?_⟩
  change Units.map A.valuation.toMonoidHom (Units.mk0 x hn) = a
  exact Units.ext hx

/-- Descend the field map along the quotient on nonzero elements. -/
def valueMap (_h : IsValuedEmbedding A B f) (g : Gamma A) : Gamma B :=
  finiteValue B (Units.map f.toMonoidHom ((finiteValue_surjective A g).choose))

theorem valueMap_finiteValue (h : IsValuedEmbedding A B f) (x : Kˣ) :
    valueMap h (finiteValue A x) = finiteValue B (Units.map f.toMonoidHom x) := by
  let y := (finiteValue_surjective A (finiteValue A x)).choose
  have hy : finiteValue A y = finiteValue A x :=
    (finiteValue_surjective A (finiteValue A x)).choose_spec
  have he : A.valuation y = A.valuation x :=
    congrArg (fun g : Gamma A => ((OrderDual.ofDual g).toMul : A.ValueGroup)) hy
  change Units.map B.valuation.toMonoidHom (Units.map f.toMonoidHom y) =
    Units.map B.valuation.toMonoidHom (Units.map f.toMonoidHom x)
  exact Units.ext (le_antisymm ((h x y).mp he.le) ((h y x).mp he.ge))

def Immediate (h : IsValuedEmbedding A B f) : Prop :=
  Function.Surjective (valueMap h) ∧ Function.Surjective (residueMap h)

end JointFoundations.FND03.Valued

namespace JointFoundations.FND03.Valued.Types
universe u v
def ResidueType := ∀ {K : Type u} [Field K] (A : ValuationSubring K), Type u
def maximalIdealType := ∀ {K : Type u} [Field K] (A : ValuationSubring K), Ideal A
def GammaType := ∀ {K : Type u} [Field K] (A : ValuationSubring K), Type u
def finiteValueType := ∀ {K : Type u} [Field K] (A : ValuationSubring K), Kˣ → Gamma A
def valueType := ∀ {K : Type u} [Field K] (A : ValuationSubring K), K → WithTop (Gamma A)
def residueType := ∀ {K : Type u} [Field K] (A : ValuationSubring K), K → Residue A
def DividesType := ∀ {K : Type u} [Field K] (A : ValuationSubring K), K → K → Prop
def IsValuedEmbeddingType := ∀ {K : Type u} [Field K] {L : Type v} [Field L] (A : ValuationSubring K) (B : ValuationSubring L), (K →+* L) → Prop
def ExtendsType := ∀ {K : Type u} [Field K] {L : Type v} [Field L] (A : ValuationSubring K) (B : ValuationSubring L), (K →+* L) → Prop
def HenselianType := ∀ {K : Type u} [Field K] (A : ValuationSubring K), Prop
def IsAngularComponentType := ∀ {K : Type u} [Field K] (A : ValuationSubring K), (K → Residue A) → Prop
def integralMapType := ∀ {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L}, IsValuedEmbedding A B f → (A →+* B)
def residueMapType := ∀ {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L}, IsValuedEmbedding A B f → (Residue A →+* Residue B)
def valueMapType := ∀ {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L}, IsValuedEmbedding A B f → Gamma A → Gamma B
def ImmediateType := ∀ {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L}, IsValuedEmbedding A B f → Prop
end JointFoundations.FND03.Valued.Types
