import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.CongruenceCorrespondence
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.ChainIntersection

/-! Full preimages in the ambient algebra and the coordinate restrictions of a subdirect product. -/

namespace TopicsUA.CSP.Strong.SurjectivePreimagesSpec

open UniversalAlgebra StepsSpec

universe s i u v

variable {S : Signature.{s}} {A : Type u} {A' : Type v}
    {M : Algebra S A} {N : Algebra S A'} {w : S.Symbol}

def stepTypeComap (f : Hom M N) : StepType N → StepType M
  | .BA => .BA
  | .C => .C
  | .S => .S
  | .D σ => .D (Congruence.comap f σ)
  | .L σ => .L (Congruence.comap f σ)
  | .PC σ => .PC (Congruence.comap f σ)
  | .multiple t => .multiple t

abbrev StepTypeComapType :=
  ∀ {S : Signature.{s}} {A : Type u} {A' : Type v}
    {M : Algebra S A} {N : Algebra S A'}, Hom M N → StepType N → StepType M

def quotientComap (f : Hom M N) (σ : Congruence N) :
    Hom (Congruence.comap f σ).quotientAlgebra σ.quotientAlgebra :=
  (Congruence.comap f σ).quotientLift (σ.quotientMap.comp f)
    (fun a b h => (σ.quotientMap_eq_iff (f a) (f b)).2 h)

abbrev QuotientComapType :=
  ∀ {S : Signature.{s}} {A : Type u} {A' : Type v}
    {M : Algebra S A} {N : Algebra S A'} (f : Hom M N) (σ : Congruence N),
    Hom (Congruence.comap f σ).quotientAlgebra σ.quotientAlgebra

def QuotientComapBijective : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {A' : Type v}
    {M : Algebra S A} {N : Algebra S A'} (f : Hom M N), Function.Surjective f → ∀ σ : Congruence N,
    Function.Bijective (quotientComap f σ)

def QuotientComapImage : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {A' : Type v}
    {M : Algebra S A} {N : Algebra S A'} (f : Hom M N) (σ : Congruence N) (C : Set A),
    quotientComap f σ '' quotientImage (Congruence.comap f σ) C =
      quotientImage σ (f '' C)

def StrictExtensionsOrderIso : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {A' : Type v}
    {M : Algebra S A} {N : Algebra S A'} (f : Hom M N), Function.Surjective f → ∀ σ : Congruence N,
    ∃ e : Bridges.Spec.strictExtensions σ ≃o
        Bridges.Spec.strictExtensions (Congruence.comap f σ),
      ∀ U, (e U).val = Bridges.Spec.productHom f f ⁻¹' U.val

def IrreducibleComap : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {A' : Type v}
    {M : Algebra S A} {N : Algebra S A'} (f : Hom M N), Function.Surjective f → ∀ σ : Congruence N,
    Bridges.Spec.IsIrreducible (Congruence.comap f σ) ↔ Bridges.Spec.IsIrreducible σ

def LeastExtensionComap : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {A' : Type v}
    {M : Algebra S A} {N : Algebra S A'} (f : Hom M N), Function.Surjective f → ∀ σ : Congruence N,
    leastExtension (Congruence.comap f σ) = Bridges.Spec.productHom f f ⁻¹' leastExtension σ

def DividingTypeComap : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {A' : Type v}
    {M : Algebra S A} {N : Algebra S A'} (f : Hom M N), Function.Surjective f → ∀ (t : DividingType) (σ : Congruence N),
    dividingType t (Congruence.comap f σ) ↔ dividingType t σ

def DividesPreimage : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {A' : Type v}
    {M : Algebra S A} {N : Algebra S A'} {w : S.Symbol} [Finite A] [Finite A']
    (f : Hom M N), Function.Surjective f → ambient M w →
    ∀ {σ : Congruence N} {B : Set A'}, divides w σ B →
      divides w (Congruence.comap f σ) (f ⁻¹' B)

def StepPreimage : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {A' : Type v}
    {M : Algebra S A} {N : Algebra S A'} {w : S.Symbol} [Finite A] [Finite A']
    (f : Hom M N), Function.Surjective f → ambient M w →
    ∀ {T : StepType N} {C B : Set A'}, isStep w T C B →
      isStep w (stepTypeComap f T) (f ⁻¹' C) (f ⁻¹' B)

def WeakStepPreimage : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {A' : Type v}
    {M : Algebra S A} {N : Algebra S A'} {w : S.Symbol} [Finite A] [Finite A']
    (f : Hom M N), Function.Surjective f → ambient M w →
    ∀ {T : StepType N} {C B : Set A'}, isWeakStep w T C B →
      isWeakStep w (stepTypeComap f T) (f ⁻¹' C) (f ⁻¹' B)

def ChainPreimage : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {A' : Type v}
    {M : Algebra S A} {N : Algebra S A'} {w : S.Symbol} [Finite A] [Finite A']
    (f : Hom M N), Function.Surjective f → ambient M w →
    ∀ {C B : Set A'}, isStrongIn N w C B → isStrongIn M w (f ⁻¹' C) (f ⁻¹' B)

section Product

variable {I : Type i} {X : I → Type u} {n : Nat}
    {P : ∀ j, Algebra (OperationIdentitiesSpec.signature n) (X j)}
    {R : Set (∀ j, X j)} (hR : IsSubuniverse (Algebra.pi P) R)

/-- Each coordinate map has domain the compatible relation itself. -/
def relationProjection (j : I) : Hom hR.algebra (P j) :=
  (Hom.piProj P j).comp hR.inclusion

abbrev RelationProjectionType :=
  ∀ {I : Type i} {X : I → Type u} {n : Nat}
    {P : ∀ j, Algebra (OperationIdentitiesSpec.signature n) (X j)}
    {R : Set (∀ j, X j)} (hR : IsSubuniverse (Algebra.pi P) R) (j : I),
    Hom hR.algebra (P j)

/-- The restriction inside the relation, represented on its subtype carrier. -/
def relationRestriction (B : ∀ j, Set (X j)) : Set R :=
  {r | ∀ j, r.val j ∈ B j}

def SubdirectRestriction : Prop :=
  ∀ {I : Type i} {X : I → Type u} {n : Nat}
    {P : ∀ j, Algebra (OperationIdentitiesSpec.signature n) (X j)}
    {R : Set (∀ j, X j)} [Finite I] [∀ j, Finite (X j)]
    (hR : IsSubuniverse (Algebra.pi P) R) (B : ∀ j, Set (X j)), 2 ≤ n →
    (∀ j, Function.Surjective (relationProjection hR j)) →
    (∀ j, isStrong (P j) () (B j)) → (relationRestriction (R := R) B).Nonempty →
      isStrong hR.algebra () (relationRestriction B)

def SubdirectRestrictionImage : Prop :=
  ∀ {I : Type i} {X : I → Type u} {n : Nat}
    {P : ∀ j, Algebra (OperationIdentitiesSpec.signature n) (X j)}
    {R : Set (∀ j, X j)} [Finite I] [∀ j, Finite (X j)]
    (hR : IsSubuniverse (Algebra.pi P) R) (B : ∀ j, Set (X j)), 2 ≤ n →
    (∀ j, Function.Surjective (relationProjection hR j)) →
    (∀ j, isStrong (P j) () (B j)) → (relationRestriction (R := R) B).Nonempty →
    ∀ (j : I) (η : Congruence (P j)), divides () η (B j) →
      let Q := quotientImage η (relationProjection hR j '' relationRestriction B)
      Q = quotientImage η (B j) ∨ ∃ q, Q = {q}

end Product
end TopicsUA.CSP.Strong.SurjectivePreimagesSpec
