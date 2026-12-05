import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CompactFormComplex
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.DeRham.CompactSupport

/-! Compactly supported smooth forms as a subcomplex of the ordinary
de Rham complex, including on manifolds with boundary. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

namespace Geo06.CompactFormComplex

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.CompactSupportData
open Specs.Geo06.DeRhamComplex (CanonicalCalculus)
open Specs.Geo06.CompactFormComplex

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

universe u

abbrev compactForms : compactFormsType.{u} := @compactFormsValue.{u}
abbrev complex : complexType.{u} := @complexValue.{u}
abbrev inclusion : inclusionType.{u} := @inclusionValue.{u}
abbrev cohomology : cohomologyType.{u} := @cohomologyValue.{u}
abbrev cohomologyZ : cohomologyZType.{u} := @cohomologyZValue.{u}
abbrev forgetSupport : forgetSupportType.{u} := @forgetSupportValue.{u}

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}

/-- The canonical compact calculus uses the submodule of all compactly
supported forms and restricts the ordinary differential to it. -/
def compactCalculus (K : CanonicalCalculus C B) : CompactCalculus K.val ⊤ :=
  SmoothManifolds.CompactSupportResults.supportedCalculus K.val ⊤

theorem realization_exists : realization_existsType.{u} := by
  intro n a M _ S C B K
  refine ⟨compactCalculus K, fun k => ?_⟩
  ext ω
  change (∃ x, (compactCalculus K).inclusion.map k x = ω) ↔ IsCompact (sectionSupport ω.val)
  rw [← (compactCalculus K).range k ω]
  exact ⟨And.left, fun h => ⟨h, Set.subset_univ _⟩⟩

theorem inclusion_injective : inclusion_injectiveType.{u} := by
  intro n a M _ S C B K D i
  cases i with
  | ofNat k => exact D.injective k
  | negSucc j =>
    intro x y _
    exact Subsingleton.elim (α := ULift.{u} (Fin 0) → ℝ) x y

theorem negative_degrees : negative_degreesType.{u} := by
  intro n a M _ S C B K D j
  constructor <;> exact inferInstanceAs (Subsingleton (ULift.{u} (Fin 0) → ℝ))

theorem class_zero_degree_zero : class_zero_degree_zeroType.{u} := by
  intro n a M _ S C B K D ω
  change (Submodule.Quotient.mk ω : D.complex.H 0) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  change ω.val = 0 ↔ (D.inclusion.map 0 ω.val).val = 0
  constructor
  · intro h
    rw [h, map_zero]
    rfl
  · intro h
    apply D.injective 0
    rw [map_zero]
    exact Subtype.ext h

theorem class_zero_iff_compact_primitive : class_zero_iff_compact_primitiveType.{u} := by
  intro n a M _ S C B K D k ω
  change (Submodule.Quotient.mk ω : D.complex.H (k + 1)) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  change (∃ x, D.complex.d k x = ω.val) ↔ _
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨D.inclusion.map k x, ((D.range k _).mpr ⟨x, rfl⟩).1,
      (D.inclusion.comm k x).trans (congrArg (D.inclusion.map (k + 1)) hx)⟩
  · rintro ⟨η, hη, hDerivative⟩
    obtain ⟨x, hx⟩ := (D.range k η).mp ⟨hη, Set.subset_univ _⟩
    refine ⟨x, D.injective (k + 1) ?_⟩
    rw [← D.inclusion.comm, hx]
    exact hDerivative

theorem forget_support_class : forget_support_classType.{u} := by
  intro n a M _ S C B K D k ω
  rfl

end Geo06.CompactFormComplex
