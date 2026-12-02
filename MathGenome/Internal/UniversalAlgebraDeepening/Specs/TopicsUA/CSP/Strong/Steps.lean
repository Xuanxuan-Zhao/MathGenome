import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.Basic
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Centers

/-! Independent specifications for SA01, with congruences in the fixed ambient algebra. -/

namespace TopicsUA.CSP.Strong.StepsSpec

open UniversalAlgebra

universe s u

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

/-- The allowed flavors of ambient dividing congruence. -/
inductive DividingType
  | D
  | L
  | PC

/-- An individual dividing step carries its ambient congruence as part of its label. -/
inductive StepType (M : Algebra S A)
  | BA
  | C
  | S
  | D (σ : Congruence M)
  | L (σ : Congruence M)
  | PC (σ : Congruence M)
  | multiple (t : DividingType)

def isChainType : StepType M → Prop
  | .BA | .C | .S | .D _ => True
  | .L _ | .PC _ | .multiple _ => False

def dividingCongruence : StepType M → Option (Congruence M)
  | .D σ | .L σ | .PC σ => some σ
  | .BA | .C | .S | .multiple _ => none

def ambient (M : Algebra S A) (w : S.Symbol) : Prop :=
  AbsorptionSpec.idempotentAlgebra M ∧ OperationIdentitiesSpec.specialWNU (M.op w)

def nonemptySubalgebra (M : Algebra S A) (B : Set A) : Prop :=
  IsSubuniverse M B ∧ B.Nonempty

def properSubalgebra (M : Algebra S A) (C B : Set A) : Prop :=
  nonemptySubalgebra M C ∧ C ⊂ B

def subsetIn (C B : Set A) : Set B := Subtype.val ⁻¹' C

def quotientImage (σ : Congruence M) (B : Set A) : Set (Quotient σ.toSetoid) :=
  σ.quotientMap '' B

theorem quotientImageClosed (σ : Congruence M) {B : Set A} (hB : IsSubuniverse M B) :
    IsSubuniverse σ.quotientAlgebra (quotientImage σ B) :=
  σ.quotientMap.isSubuniverse_image hB

def quotientImageAlgebra (σ : Congruence M) {B : Set A} (hB : IsSubuniverse M B) :
    Algebra S (quotientImage σ B) :=
  (quotientImageClosed σ hB).algebra

def saturation (σ : Congruence M) (B : Set A) : Set A :=
  σ.quotientMap ⁻¹' quotientImage σ B

def isSaturated (σ : Congruence M) (B : Set A) : Prop :=
  saturation σ B = B

def leastExtension (σ : Congruence M) : Set (A × A) :=
  ⋂₀ Bridges.Spec.strictExtensions σ

def hasStrictDiagonalSelfBridge (σ : Congruence M) : Prop :=
  ∃ R : Set ((A × A) × (A × A)),
    Bridges.Spec.IsBridge σ σ R ∧ Bridges.Spec.congruenceGraph σ ⊂ Bridges.Spec.diagonal R

def linear (σ : Congruence M) : Prop :=
  Bridges.Spec.IsIrreducible σ ∧ hasStrictDiagonalSelfBridge σ

def polynomialType (σ : Congruence M) : Prop :=
  Bridges.Spec.IsIrreducible σ ∧ ¬hasStrictDiagonalSelfBridge σ

def dividingType (t : DividingType) (σ : Congruence M) : Prop :=
  match t with
  | .D => Bridges.Spec.IsIrreducible σ
  | .L => linear σ
  | .PC => polynomialType σ

def binaryAbsorbsIn {B : Set A} (hB : IsSubuniverse M B) (C : Set A) : Prop :=
  C ⊆ B ∧ CentersSpec.binaryAbsorber hB.algebra (subsetIn C B)

def centerIn [Finite A] (w : S.Symbol) {B : Set A} (hB : IsSubuniverse M B)
    (C : Set A) : Prop :=
  C ⊆ B ∧ CentersSpec.center hB.algebra w (subsetIn C B)

def simultaneous [Finite A] (w : S.Symbol) {B : Set A} (hB : IsSubuniverse M B)
    (C : Set A) : Prop :=
  binaryAbsorbsIn hB C ∧ centerIn w hB C

def divides [Finite A] (w : S.Symbol) (σ : Congruence M) (B : Set A) : Prop :=
  ambient M w ∧ Bridges.Spec.IsIrreducible σ ∧ B ×ˢ B ⊆ leastExtension σ ∧
    ∃ hB : IsSubuniverse M B,
      Nontrivial (quotientImage σ B) ∧
        CentersSpec.noProperBinaryAbsorber (quotientImageAlgebra σ hB) ∧
        CentersSpec.noProperCenter (quotientImageAlgebra σ hB) w

def dividingClass (σ : Congruence M) (C B : Set A) : Prop :=
  ∃ q : Quotient σ.toSetoid, C = B ∩ σ.quotientMap ⁻¹' {q}

def dividingStep [Finite A] (w : S.Symbol) (t : DividingType) (σ : Congruence M)
    (C B : Set A) : Prop :=
  divides w σ B ∧ dividingType t σ ∧ C.Nonempty ∧ dividingClass σ C B

def multipleStep [Finite A] (w : S.Symbol) (t : DividingType) (C B : Set A) : Prop :=
  ambient M w ∧ IsSubuniverse M B ∧ properSubalgebra M C B ∧
    ∃ (n : Nat) (σ : Fin n → Congruence M) (U : Fin n → Set A),
      (∀ i, dividingStep w t (σ i) (U i) B) ∧ C = B ∩ ⋂ i, U i

def baStep [Finite A] (M : Algebra S A) (w : S.Symbol) (C B : Set A) : Prop :=
  ambient M w ∧ properSubalgebra M C B ∧
    ∃ hB : IsSubuniverse M B, binaryAbsorbsIn hB C

def centerStep [Finite A] (M : Algebra S A) (w : S.Symbol) (C B : Set A) : Prop :=
  ambient M w ∧ properSubalgebra M C B ∧
    ∃ hB : IsSubuniverse M B, centerIn w hB C

def sStep [Finite A] (M : Algebra S A) (w : S.Symbol) (C B : Set A) : Prop :=
  ambient M w ∧ properSubalgebra M C B ∧
    ∃ hB : IsSubuniverse M B, ∃ G : Set A, G ⊆ C ∧ simultaneous w hB G

def isStep [Finite A] (w : S.Symbol) (T : StepType M) (C B : Set A) : Prop :=
  match T with
  | .BA => baStep M w C B
  | .C => centerStep M w C B
  | .S => sStep M w C B
  | .D σ => dividingStep w .D σ C B
  | .L σ => dividingStep w .L σ C B
  | .PC σ => dividingStep w .PC σ C B
  | .multiple t => multipleStep (M := M) w t C B

def isWeakStep [Finite A] (w : S.Symbol) (T : StepType M) (C B : Set A) : Prop :=
  (C = B ∧ ambient M w ∧ nonemptySubalgebra M B) ∨ isStep w T C B

/-- A chain starts at B, ends at C, and each successive link is labeled. -/
structure Chain [Finite A] (M : Algebra S A) (w : S.Symbol) (C B : Set A) where
  ambient : StepsSpec.ambient M w
  length : Nat
  domain : Fin (length + 1) → Set A
  first : domain 0 = B
  last : domain (Fin.last length) = C
  subalgebra : ∀ i, nonemptySubalgebra M (domain i)
  label : Fin length → StepType M
  chainType : ∀ i, isChainType (label i)
  step : ∀ i, isStep w (label i) (domain i.succ) (domain i.castSucc)

def isStrongIn [Finite A] (M : Algebra S A) (w : S.Symbol) (C B : Set A) : Prop :=
  Nonempty (Chain M w C B)

def isStrong [Finite A] (M : Algebra S A) (w : S.Symbol) (B : Set A) : Prop :=
  isStrongIn M w B Set.univ

def sFree [Finite A] (w : S.Symbol) {B : Set A}
    (hB : IsSubuniverse M B) : Prop :=
  ∀ G : Set A, G ⊂ B → ¬simultaneous w hB G

def quotientImageMap (σ : Congruence M) {B : Set A} (hB : IsSubuniverse M B) :
    Hom hB.algebra (quotientImageAlgebra σ hB) where
  toFun x := ⟨σ.quotientMap x.val, ⟨x.val, x.property, rfl⟩⟩
  map_op' f a := Subtype.ext (σ.quotientMap.map_op f (fun i => (a i).val))

/-! Full propositions for the typing and chain lemmas. -/

universe v

def quotientImageMapSurjective : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (σ : Congruence M) {B : Set A} (hB : IsSubuniverse M B),
    Function.Surjective (quotientImageMap σ hB)

def ambientSubuniverse : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {w : S.Symbol},
    ambient M w → ∀ {B : Set A} (hB : IsSubuniverse M B), ambient hB.algebra w

def ambientSurjective : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    {X : Type v} {N : Algebra S X} {w : S.Symbol},
    ambient M w → ∀ f : Hom M N, Function.Surjective f → ambient N w

def ambientQuotientImage : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {w : S.Symbol},
    ambient M w → ∀ (σ : Congruence M) {B : Set A} (hB : IsSubuniverse M B),
      ambient (quotientImageAlgebra σ hB) w

def binaryAbsorbsInNonemptySubalgebra : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {B C : Set A}
    {hB : IsSubuniverse M B}, binaryAbsorbsIn hB C → nonemptySubalgebra M C

def leastExtensionIsLeast : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {σ : Congruence M},
    Bridges.Spec.IsIrreducible σ → Bridges.Spec.IsLeastExtension σ (leastExtension σ)

def linearOrPolynomialType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {σ : Congruence M},
    Bridges.Spec.IsIrreducible σ → linear σ ∨ polynomialType σ

def memSaturationIff : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (σ : Congruence M) (B : Set A) (x : A), x ∈ saturation σ B ↔ ∃ y ∈ B, σ y x

def dividingStepProperSubalgebra : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} [Finite A]
    {w : S.Symbol} {t : DividingType} {σ : Congruence M} {C B : Set A},
    dividingStep w t σ C B → properSubalgebra M C B

def stepProperSubalgebra : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} [Finite A]
    {w : S.Symbol} {T : StepType M} {C B : Set A},
    isStep w T C B → properSubalgebra M C B

def strongInRefl : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} [Finite A]
    {w : S.Symbol} {B : Set A},
    ambient M w → nonemptySubalgebra M B → isStrongIn M w B B

def strongInSubset : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} [Finite A]
    {w : S.Symbol} {C B : Set A},
    isStrongIn M w C B → C ⊆ B

/-! Types for the definition bindings. -/

set_option linter.checkUnivs false

def dividingTypeCarrier := DividingType
def stepTypeFamily := @StepType
def chainFamily := @Chain

def DividingTypeType := type_of% (@dividingTypeCarrier)
def StepTypeType := type_of% (@stepTypeFamily)
def isChainTypeType := type_of% (@isChainType)
def dividingCongruenceType := type_of% (@dividingCongruence)
def ChainType := type_of% (@chainFamily)
def ambientType := type_of% (@ambient)
def nonemptySubalgebraType := type_of% (@nonemptySubalgebra)
def properSubalgebraType := type_of% (@properSubalgebra)
def subsetInType := type_of% (@subsetIn)
def quotientImageType := type_of% (@quotientImage)
def quotientImageAlgebraType := type_of% (@quotientImageAlgebra)
def saturationType := type_of% (@saturation)
def isSaturatedType := type_of% (@isSaturated)
def leastExtensionType := type_of% (@leastExtension)
def hasStrictDiagonalSelfBridgeType := type_of% (@hasStrictDiagonalSelfBridge)
def linearType := type_of% (@linear)
def polynomialTypeType := type_of% (@polynomialType)
def dividingTypeType := type_of% (@dividingType)
def binaryAbsorbsInType := type_of% (@binaryAbsorbsIn)
def centerInType := type_of% (@centerIn)
def simultaneousType := type_of% (@simultaneous)
def dividesType := type_of% (@divides)
def dividingClassType := type_of% (@dividingClass)
def dividingStepType := type_of% (@dividingStep)
def multipleStepType := type_of% (@multipleStep)
def baStepType := type_of% (@baStep)
def centerStepType := type_of% (@centerStep)
def sStepType := type_of% (@sStep)
def isStepType := type_of% (@isStep)
def isWeakStepType := type_of% (@isWeakStep)
def isStrongInType := type_of% (@isStrongIn)
def isStrongType := type_of% (@isStrong)
def sFreeType := type_of% (@sFree)
def quotientImageMapType := type_of% (@quotientImageMap)
def quotientImageClosedType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (σ : Congruence M) {B : Set A}, IsSubuniverse M B →
      IsSubuniverse σ.quotientAlgebra (quotientImage σ B)

end TopicsUA.CSP.Strong.StepsSpec
