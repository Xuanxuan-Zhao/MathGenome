import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ExteriorDerivativeLaws
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.DeRham.Algebra
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex

/-! The ordinary de Rham complex and its induced maps (GEO-06 C05.06). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

namespace Specs.Geo06.DeRhamComplex

open CategoryTheory CategoryTheory.Limits
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.ExteriorDerivativeData
  _root_.SmoothManifolds.DeRhamData

attribute [local irreducible] _root_.SmoothManifolds.TangentData.smoothGermAlgebra
  _root_.SmoothManifolds.TangentData.pointDerivations

universe u

section Manifold
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

/-- All smooth intrinsic forms, with the exterior derivative from C04.02. The
underlying calculus carries its coordinate formula and smoothness laws. -/
def CanonicalCalculus (C : CotangentBundle S) (B : ∀ k, FormBundle C k) :=
  {K : Calculus C B // K.D = ExteriorDerivative.exteriorDerivativeValue C}

def calculus_existsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (B : ∀ k, FormBundle C k),
    Nonempty (CanonicalCalculus C B)

def manifold_calculus_existsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M),
    ∃ (C : CotangentBundle S) (B : ∀ k, FormBundle C k), Nonempty (CanonicalCalculus C B)

variable {C : CotangentBundle S} {B : ∀ k, FormBundle C k}

/-- The terms in integer degrees, using the zero vector space in negative degrees. -/
def terms (K : Calculus C B) : ℤ → ModuleCat.{u} ℝ
  | .ofNat k => ModuleCat.of ℝ (K.forms k)
  | .negSucc _ => ModuleCat.of ℝ (ULift.{u} (Fin 0) → ℝ)

def differential (K : Calculus C B) : ∀ i : ℤ, terms K i ⟶ terms K (i+1)
  | .ofNat k => ModuleCat.ofHom (K.d k)
  | .negSucc _ => 0

theorem square (K : Calculus C B) (k : ℕ) (ω : K.forms k) :
    K.d (k+1) (K.d k ω) = 0 :=
  Subtype.ext (K.axioms.square k ω.val ((K.mem_forms k ω.val).mp ω.property))

theorem differential_square (K : Calculus C B) (i : ℤ) :
    differential K i ≫ differential K (i+1) = 0 := by
  cases i with
  | ofNat k =>
    apply ModuleCat.hom_ext
    exact LinearMap.ext (square K k)
  | negSucc j =>
    rw [differential, zero_comp]

/-- The cochain complex with the differential of the calculus in every
nonnegative degree and the zero differential out of negative degrees. -/
def complexValue (K : Calculus C B) : CochainComplex (ModuleCat.{u} ℝ) ℤ :=
  CochainComplex.of (terms K) (differential K) (differential_square K)

/-- The usual quotient of the closed smooth forms by the exact smooth forms. -/
abbrev cohomologyValue (K : Calculus C B) : ℤ → Type u := K.CohomologyZ

def cohomologyTerm (K : Calculus C B) : ℤ → ModuleCat.{u} ℝ
  | .ofNat k => ModuleCat.of ℝ (K.Cohomology k)
  | .negSucc _ => ModuleCat.of ℝ (ULift.{u} (Fin 0) → ℝ)

def exact_closedType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    (K : Calculus C B) (k : ℕ), K.exact k ≤ K.closed k

def class_zero_iff_exactType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    (K : Calculus C B) (k : ℕ) (ω : K.closed k),
    K.classOf k ω = 0 ↔ ω.val ∈ K.exact k

def negative_degreesType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    (K : Calculus C B) (j : ℕ),
    Subsingleton (terms K (.negSucc j)) ∧ Subsingleton (cohomologyValue K (.negSucc j))

/-- A presentation of the actual open submanifold, with its induced
maximal smooth atlas and its smooth inclusion into the ambient manifold. -/
structure OpenSubset (S : SmoothManifold n a M) (s : Set M) (hs : IsOpen s) where
  manifold : SmoothManifold n a s
  induced : manifold.smoothStructure.val =
    maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val s hs)
  smooth_inclusion : IsSmoothMap manifold S Subtype.val

def open_subset_existsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (s : Set M) (hs : IsOpen s),
    Nonempty (OpenSubset S s hs)

end Manifold

abbrev complexType := type_of% @complexValue
abbrev cohomologyType := type_of% @cohomologyValue

section Maps
variable {n m : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold m b N}
  {C : CotangentBundle S} {A : CotangentBundle T}
  {B : ∀ k, FormBundle C k} {E : ∀ k, FormBundle A k}

/-- Degreewise pullback is the intrinsic pullback along the actual germ tangent
map, restricted to smooth forms. Naturality gives its cochain law. -/
structure Pullback (K : Calculus C B) (J : Calculus A E)
    (f : M → N) (hf : IsSmoothMap S T f) where
  forms : ∀ k, J.forms k →ₗ[ℝ] K.forms k
  forms_apply : ∀ k (ω : J.forms k), (forms k ω).val =
    FormPullback.smoothPullbackValue S T f hf ω.val
  comm : ∀ k (ω : J.forms k), forms (k+1) (J.d k ω) = K.d k (forms k ω)

def pullback_existsType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {C : CotangentBundle S} {A : CotangentBundle T}
    {B : ∀ k, FormBundle C k} {E : ∀ k, FormBundle A k}
    (K : CanonicalCalculus C B) (J : CanonicalCalculus A E)
    (f : M → N) (hf : IsSmoothMap S T f), Nonempty (Pullback K.val J.val f hf)

variable {K : Calculus C B} {J : Calculus A E} {f : M → N} {hf : IsSmoothMap S T f}

namespace Pullback

def degreeMap (P : Pullback K J f hf) : ∀ i : ℤ, terms J i ⟶ terms K i
  | .ofNat k => ModuleCat.ofHom (P.forms k)
  | .negSucc _ => 0

def cochainValue (P : Pullback K J f hf) : complexValue J ⟶ complexValue K :=
  CochainComplex.ofHom (degreeMap P) (by
    intro i
    simp only [complexValue, CochainComplex.of_d]
    cases i with
    | ofNat k =>
      apply ModuleCat.hom_ext
      exact LinearMap.ext (fun ω => (P.comm k ω).symm)
    | negSucc j => simp [degreeMap, differential])

def closed (P : Pullback K J f hf) (k : ℕ) : J.closed k →ₗ[ℝ] K.closed k :=
  ((P.forms k).comp (J.closed k).subtype).codRestrict (K.closed k) (by
    intro ω
    change K.d k (P.forms k ω.val) = 0
    rw [← P.comm, show J.d k ω.val = 0 from ω.property, map_zero])

theorem maps_boundaries (P : Pullback K J f hf) (k : ℕ) :
    J.boundaries k ≤ (K.boundaries k).comap (closed P k) := by
  intro ω hω
  cases k with
  | zero =>
    have h : ω.val = 0 := hω
    change P.forms 0 ω.val = 0
    rw [h, map_zero]
  | succ k =>
    obtain ⟨η, hη⟩ := hω
    exact ⟨P.forms k η, (P.comm k η).symm.trans (congrArg (P.forms (k+1)) hη)⟩

/-- The linear map on the closed-forms quotient induced by actual pullback. -/
def cohomologyValue (P : Pullback K J f hf) (k : ℕ) : J.Cohomology k →ₗ[ℝ] K.Cohomology k :=
  (J.boundaries k).mapQ (K.boundaries k) (closed P k) (maps_boundaries P k)

/-- The induced map in every integer degree. In negative degrees this is
the unique map between zero spaces. -/
def cohomologyZValue (P : Pullback K J f hf) : ∀ i : ℤ, cohomologyTerm J i ⟶ cohomologyTerm K i
  | .ofNat k => ModuleCat.ofHom (cohomologyValue P k)
  | .negSucc _ => 0

end Pullback

def pullback_classType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {C : CotangentBundle S} {A : CotangentBundle T}
    {B : ∀ k, FormBundle C k} {E : ∀ k, FormBundle A k}
    {K : Calculus C B} {J : Calculus A E} {f : M → N} {hf : IsSmoothMap S T f}
    (P : Pullback K J f hf) (k : ℕ) (ω : J.closed k),
    Pullback.cohomologyValue P k (J.classOf k ω) = K.classOf k (Pullback.closed P k ω)

/-- Restriction along the actual open inclusion, with no support condition. -/
def restriction_existsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    {s : Set M} {hs : IsOpen s} (U : OpenSubset S s hs)
    (K : CanonicalCalculus C B) (A : CotangentBundle U.manifold) (E : ∀ k, FormBundle A k)
    (J : CanonicalCalculus A E),
    Nonempty (Pullback J.val K.val Subtype.val U.smooth_inclusion)

end Maps

abbrev cochainPullbackType := type_of% @Pullback.cochainValue
abbrev cohomologyPullbackType := type_of% @Pullback.cohomologyValue
abbrev cohomologyPullbackZType := type_of% @Pullback.cohomologyZValue
end Specs.Geo06.DeRhamComplex
