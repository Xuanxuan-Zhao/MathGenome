import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DeRhamComplex
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.DeRham.CompactSupport

/-! The compact-support subcomplex in GEO-06 C05.07, with its intrinsic
quotient and the inclusion into the ordinary de Rham complex. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

namespace Specs.Geo06.CompactFormComplex

open CategoryTheory CategoryTheory.Limits Set
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.DeRhamData _root_.SmoothManifolds.MayerVietorisData
  _root_.SmoothManifolds.CompactSupportData
open Specs.Geo06.DeRhamComplex (CanonicalCalculus)

attribute [local irreducible] _root_.SmoothManifolds.TangentData.smoothGermAlgebra
  _root_.SmoothManifolds.TangentData.pointDerivations

universe u

private theorem support_add_subset {X : Type*} [TopologicalSpace X] {E : X → Type*}
    [∀ p, AddCommGroup (E p)] (f g : ∀ p, E p) :
    sectionSupport (f + g) ⊆ sectionSupport f ∪ sectionSupport g := by
  apply closure_minimal _ (isClosed_closure.union isClosed_closure)
  intro p hp
  by_cases hf : f p = 0
  · exact Or.inr (subset_closure (by simpa [hf] using hp))
  · exact Or.inl (subset_closure hf)

private theorem support_smul_subset {X : Type*} [TopologicalSpace X] {E : X → Type*}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)] (r : ℝ) (f : ∀ p, E p) :
    sectionSupport (r • f) ⊆ sectionSupport f := by
  apply closure_mono
  intro p hp hf
  exact hp (by simp [hf])

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}

/-- All smooth forms whose closed support in the base is compact. -/
def compactFormsValue (K : CanonicalCalculus C B) (k : ℕ) :
    Submodule ℝ (K.val.forms k) where
  carrier := {ω | IsCompact (sectionSupport ω.val)}
  zero_mem' := by simp [sectionSupport]
  add_mem' := fun {α β} hα hβ =>
    (hα.union hβ).of_isClosed_subset isClosed_closure (support_add_subset α.val β.val)
  smul_mem' := fun r α hα =>
    hα.of_isClosed_subset isClosed_closure (support_smul_subset r α.val)

/-- The pinned compact calculus must realize these full submodules through
its injective inclusion. Its chain law uses the ordinary differential. -/
def realization_existsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    (K : CanonicalCalculus C B),
    ∃ D : CompactCalculus K.val ⊤, ∀ k,
      LinearMap.range (D.inclusion.map k) = compactFormsValue K k

variable {K : CanonicalCalculus C B}
variable (D : CompactCalculus K.val ⊤)

/-- Terms of the compact complex, extended by the zero space in negative degrees. -/
def terms : ℤ → ModuleCat.{u} ℝ
  | .ofNat k => ModuleCat.of ℝ (D.complex.Obj k)
  | .negSucc _ => ModuleCat.of ℝ (ULift.{u} (Fin 0) → ℝ)

def differential : ∀ i : ℤ, terms D i ⟶ terms D (i + 1)
  | .ofNat k => ModuleCat.ofHom (D.complex.d k)
  | .negSucc _ => 0

theorem differential_square (i : ℤ) : differential D i ≫ differential D (i + 1) = 0 := by
  cases i with
  | ofNat k =>
    apply ModuleCat.hom_ext
    exact LinearMap.ext (D.complex.square k)
  | negSucc j => rw [differential, zero_comp]

/-- The compact de Rham complex in integer degrees. -/
def complexValue : CochainComplex (ModuleCat.{u} ℝ) ℤ :=
  CochainComplex.of (terms D) (differential D) (differential_square D)

def inclusionDegree : ∀ i : ℤ, terms D i ⟶ DeRhamComplex.terms K.val i
  | .ofNat k => ModuleCat.ofHom (D.inclusion.map k)
  | .negSucc _ => 𝟙 _

/-- The cochain map forgetting compact support, given by inclusion on forms. -/
def inclusionValue : complexValue D ⟶ DeRhamComplex.complexValue K.val :=
  CochainComplex.ofHom (inclusionDegree D) (by
    intro i
    simp only [complexValue, DeRhamComplex.complexValue, CochainComplex.of_d]
    cases i with
    | ofNat k =>
      apply ModuleCat.hom_ext
      exact LinearMap.ext (D.inclusion.comm k)
    | negSucc j => simp [differential, DeRhamComplex.differential])

/-- Closed compact forms modulo the image of the compact differential. -/
abbrev cohomologyValue (k : ℕ) : Type u := D.complex.H k

def cohomologyZValue : ℤ → Type u
  | .ofNat k => cohomologyValue D k
  | .negSucc _ => ULift.{u} (Fin 0) → ℝ

private theorem inclusion_maps_boundaries (k : ℕ) :
    D.complex.boundaries k ≤ (K.val.boundaries k).comap (D.inclusion.onClosed k) := by
  intro ω hω
  cases k with
  | zero =>
    have h : ω.val = 0 := hω
    change D.inclusion.map 0 ω.val = 0
    rw [h, map_zero]
  | succ k =>
    obtain ⟨η, hη⟩ := hω
    exact ⟨D.inclusion.map k η, (D.inclusion.comm k η).trans
      (congrArg (D.inclusion.map (k + 1)) hη)⟩

/-- The map from the compact quotient to the ordinary de Rham quotient. -/
def forgetSupportValue (k : ℕ) : cohomologyValue D k →ₗ[ℝ] K.val.Cohomology k :=
  (D.complex.boundaries k).mapQ (K.val.boundaries k) (D.inclusion.onClosed k)
    (inclusion_maps_boundaries D k)

def inclusion_injectiveType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    {K : CanonicalCalculus C B} (D : CompactCalculus K.val ⊤) (i : ℤ),
    Function.Injective ((inclusionValue D).f i)

def negative_degreesType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    {K : CanonicalCalculus C B} (D : CompactCalculus K.val ⊤) (j : ℕ),
    Subsingleton (terms D (.negSucc j)) ∧ Subsingleton (cohomologyZValue D (.negSucc j))

/-- In degree zero there are no primitives from a nonzero previous space. -/
def class_zero_degree_zeroType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    {K : CanonicalCalculus C B} (D : CompactCalculus K.val ⊤) (ω : D.complex.closed 0),
    D.complex.classOf 0 ω = 0 ↔ (D.inclusion.map 0 ω.val).val = 0

/-- In positive degree exactness requires an actual compactly supported
smooth primitive for the canonical differential. -/
def class_zero_iff_compact_primitiveType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    {K : CanonicalCalculus C B} (D : CompactCalculus K.val ⊤)
    (k : ℕ) (ω : D.complex.closed (k + 1)),
    D.complex.classOf (k + 1) ω = 0 ↔
      ∃ η : K.val.forms k, IsCompact (sectionSupport η.val) ∧
        K.val.d k η = D.inclusion.map (k + 1) ω.val

def forget_support_classType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    {K : CanonicalCalculus C B} (D : CompactCalculus K.val ⊤)
    (k : ℕ) (ω : D.complex.closed k),
    forgetSupportValue D k (D.complex.classOf k ω) =
      K.val.classOf k (D.inclusion.onClosed k ω)

abbrev compactFormsType := type_of% @compactFormsValue
abbrev complexType := type_of% @complexValue
abbrev inclusionType := type_of% @inclusionValue
abbrev cohomologyType := type_of% @cohomologyValue
abbrev cohomologyZType := type_of% @cohomologyZValue
abbrev forgetSupportType := type_of% @forgetSupportValue

end Specs.Geo06.CompactFormComplex
