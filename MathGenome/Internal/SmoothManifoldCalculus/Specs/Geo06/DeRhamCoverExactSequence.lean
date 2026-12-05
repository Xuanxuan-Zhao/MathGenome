import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DeRhamComplex
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.DeRham.MayerVietoris

/-! The degreewise short exact sequence for an open cover (GEO-06 C05.06). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

namespace Specs.Geo06.DeRhamCoverExactSequence

open CategoryTheory CategoryTheory.Limits
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.DeRhamData
  _root_.SmoothManifolds.MayerVietorisData
open Specs.Geo06.DeRhamComplex (CanonicalCalculus OpenSubset)

attribute [local irreducible] _root_.SmoothManifolds.TangentData.smoothGermAlgebra
  _root_.SmoothManifolds.TangentData.pointDerivations

universe u

/-- The usual extension of a nonnegative cochain complex by zero. -/
def integerTerms (A : Cochain.{u}) : ℤ → ModuleCat.{u} ℝ
  | .ofNat k => ModuleCat.of ℝ (A.Obj k)
  | .negSucc _ => ModuleCat.of ℝ (ULift.{u} (Fin 0) → ℝ)

def integerDifferential (A : Cochain.{u}) :
    ∀ i : ℤ, integerTerms A i ⟶ integerTerms A (i + 1)
  | .ofNat k => ModuleCat.ofHom (A.d k)
  | .negSucc _ => 0

def integerComplexValue (A : Cochain.{u}) : CochainComplex (ModuleCat.{u} ℝ) ℤ :=
  CochainComplex.of (integerTerms A) (integerDifferential A) (by
    intro i
    cases i with
    | ofNat k =>
      apply ModuleCat.hom_ext
      exact LinearMap.ext (A.square k)
    | negSucc j => rw [integerDifferential, zero_comp])

def integerDegreeMap {A B : Cochain.{u}} (f : ChainMap A B) :
    ∀ i : ℤ, integerTerms A i ⟶ integerTerms B i
  | .ofNat k => ModuleCat.ofHom (f.map k)
  | .negSucc _ => 0

def integerMapValue {A B : Cochain.{u}} (f : ChainMap A B) :
    integerComplexValue A ⟶ integerComplexValue B :=
  CochainComplex.ofHom (integerDegreeMap f) (by
    intro i
    simp only [integerComplexValue, CochainComplex.of_d]
    cases i with
    | ofNat k =>
      apply ModuleCat.hom_ext
      exact LinearMap.ext (f.comm k)
    | negSucc j => simp [integerDegreeMap, integerDifferential])

abbrev integerComplexType := type_of% @integerComplexValue
abbrev integerMapType := type_of% @integerMapValue

section Cover

def global_complexType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    (K : CanonicalCalculus C B),
    integerComplexValue (globalComplex K.val) = DeRhamComplex.complexValue K.val

/-- The restricted realizations include every smooth form and carry the
same local coordinate derivative. The lift uses a single subordinate
partition of unity with closed support for all degrees. -/
def cover_existsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    (K : CanonicalCalculus C B) (O : OpenCover M),
    ∃ D : CoverComplex K.val O, HasPartitionLift D

/-- Comparison with the intrinsic calculus of the induced open submanifold
via the differential of the inclusion, in every nonnegative degree. Both
integer extensions have zero terms in negative degrees. -/
def open_comparisonType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    (_K : CanonicalCalculus C B) (U : TopologicalSpace.Opens M)
    (R : OpenSubset S U U.isOpen) (C' : CotangentBundle R.manifold)
    (B' : ∀ k, FormBundle C' k) (J : CanonicalCalculus C' B')
    (D : OpenCalculus C B U),
    ∃ P : ChainMap D.complex (globalComplex J.val),
      (∀ k, Function.Bijective (P.map k)) ∧
      ∀ k (ω : D.complex.Obj k), (P.map k ω).val =
        FormPullback.smoothPullbackValue R.manifold S Subtype.val R.smooth_inclusion
          (zeroExtend (D.field k ω))

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}

variable {K : Calculus C B} {O : OpenCover M}

/-- Restriction to both members, with pointwise formula given by the cover realization. -/
def restrictionValue (D : CoverComplex K O) :=
  integerMapValue D.sequence.r

/-- On the overlap the restriction of the second entry minus that of the first. -/
def differenceValue (D : CoverComplex K O) :=
  integerMapValue D.sequence.q

abbrev restrictionType := type_of% @restrictionValue
abbrev differenceType := type_of% @differenceValue

/-- Exactness in all integer degrees, with unique gluing at the middle. -/
def degreewise_exactType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    {K : Calculus C B} {O : OpenCover M} (D : CoverComplex K O) (i : ℤ),
    Function.Injective ((restrictionValue D).f i) ∧
    Function.Surjective ((differenceValue D).f i) ∧
    ∀ x, (differenceValue D).f i x = 0 ↔ ∃! y, (restrictionValue D).f i y = x

end Cover

section Naturality

/-- The sequence morphism is the genuine pullback on all four manifolds.
The labels of both members of the cover are preserved. -/
def pullback_existsType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {C : CotangentBundle S} {A : CotangentBundle T}
    {B : ∀ k, FormBundle C k} {E : ∀ k, FormBundle A k}
    {K : Calculus C B} {J : Calculus A E} {O : OpenCover M} {Q : OpenCover N}
    (D : CoverComplex K O) (G : CoverComplex J Q) (f : M → N)
    (hf : IsSmoothMap S T f) (hU : Set.MapsTo f O.U Q.U) (hV : Set.MapsTo f O.V Q.V),
    Nonempty (CoverPullback D G f (TangentDifferential.differentialValue S T f hf) hU hV)

/-- Both squares commute as maps of integer-graded cochain complexes. -/
def pullback_naturalType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {C : CotangentBundle S} {A : CotangentBundle T}
    {B : ∀ k, FormBundle C k} {E : ∀ k, FormBundle A k}
    {K : Calculus C B} {J : Calculus A E} {O : OpenCover M} {Q : OpenCover N}
    (D : CoverComplex K O) (G : CoverComplex J Q) (f : M → N)
    (hf : IsSmoothMap S T f) (hU : Set.MapsTo f O.U Q.U) (hV : Set.MapsTo f O.V Q.V)
    (P : CoverPullback D G f (TangentDifferential.differentialValue S T f hf) hU hV),
    restrictionValue G ≫ integerMapValue P.morphism.middle =
      integerMapValue P.morphism.left ≫ restrictionValue D ∧
    differenceValue G ≫ integerMapValue P.morphism.right =
      integerMapValue P.morphism.middle ≫ differenceValue D

end Naturality
end Specs.Geo06.DeRhamCoverExactSequence
