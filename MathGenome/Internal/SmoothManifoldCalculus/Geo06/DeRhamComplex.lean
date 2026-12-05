import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DeRhamComplex
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ExteriorDerivativeLaws

/-! The ordinary de Rham complex of a smooth manifold, including with boundary. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

namespace Geo06.DeRhamComplex

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.ExteriorDerivativeData SmoothManifolds.ExteriorDerivativeResults
  SmoothManifolds.DeRhamData
open Specs.Geo06.DeRhamComplex

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

universe u

section Manifold

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

/-- In each degree, the whole space of smooth intrinsic forms. -/
def smoothForms (C : CotangentBundle S) (k : ℕ) (B : FormBundle C k) :
    Submodule ℝ (Field S k) where
  carrier := {ω | IsForm B ω}
  zero_mem' := zero_form C k B
  add_mem' := fun hα hβ => add_form C k B _ _ hα hβ
  smul_mem' := fun r ω hω => (Geo06.DifferentialForms.smooth_iff_regular C k B (r • ω)).mpr
    (regularField_smul C k ⊤ r (smooth_regular C k B ω ⊤ hω))

/-- The coordinate-compatible calculus built with the established exterior derivative. -/
def canonicalCalculus (C : CotangentBundle S) (B : ∀ k, FormBundle C k) :
    CanonicalCalculus C B :=
  ⟨{ forms := fun k => smoothForms C k (B k)
     mem_forms := fun _ _ => Iff.rfl
     D := Geo06.ExteriorDerivative.exteriorDerivative C
     axioms := Geo06.ExteriorDerivativeLaws.characterization.1 C B
     coordinates := fun k ω hω =>
       Geo06.ExteriorDerivative.chart_formula C k ω (smooth_regular C k (B k) ω 1 hω) },
    rfl⟩

abbrev calculus (C : CotangentBundle S) (B : ∀ k, FormBundle C k) : Calculus C B :=
  (canonicalCalculus C B).val

end Manifold

theorem calculus_exists : calculus_existsType.{u} := by
  intro n a M _ S C B
  exact ⟨canonicalCalculus C B⟩

theorem manifold_calculus_exists : manifold_calculus_existsType.{u} := by
  intro n a M _ S
  obtain ⟨C, B, _⟩ := Geo06.DifferentialForms.exists_formBundles S
  exact ⟨C, B, calculus_exists C B⟩

abbrev complex : complexType.{u} := @complexValue
abbrev cohomology : cohomologyType.{u} := @cohomologyValue

theorem exact_closed : exact_closedType.{u} := by
  intro n a M _ S C B K k
  cases k with
  | zero => exact bot_le
  | succ k =>
    rintro _ ⟨α, rfl⟩
    exact square K k α

theorem class_zero_iff_exact : class_zero_iff_exactType.{u} := by
  intro n a M _ S C B K k ω
  exact Submodule.Quotient.mk_eq_zero (K.boundaries k)

theorem negative_degrees : negative_degreesType.{u} := by
  intro n a M _ S C B K j
  constructor <;> exact inferInstanceAs (Subsingleton (ULift.{u} (Fin 0) → ℝ))

theorem open_subset_exists : open_subset_existsType.{u} := by
  intro n a M _ S s hs
  obtain ⟨C, _, _⟩ := Geo06.DifferentialForms.exists_formBundles S
  obtain ⟨R, hi, _, hmax, _⟩ := Geo06.ExteriorDerivative.open_restriction C s hs
  exact ⟨⟨R, hmax, hi⟩⟩

/-- The open subset with its induced smooth structure. -/
def openSubset {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (s : Set M) (hs : IsOpen s) : OpenSubset S s hs :=
  Classical.choice (open_subset_exists S s hs)

section Pullback

variable {n m : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold m b N}
  {C : CotangentBundle S} {A : CotangentBundle T}
  {B : ∀ k, FormBundle C k} {E : ∀ k, FormBundle A k}
  (K : CanonicalCalculus C B) (J : CanonicalCalculus A E)
  (f : M → N) (hf : IsSmoothMap S T f)

private def pullbackForms (k : ℕ) : J.val.forms k →ₗ[ℝ] K.val.forms k where
  toFun ω := ⟨Specs.Geo06.FormPullback.smoothPullbackValue S T f hf ω.val,
    (K.val.mem_forms k _).mpr (Geo06.ExteriorDerivative.smooth_naturality C A f hf k
      ω.val (B k) (E k) ((J.val.mem_forms k _).mp ω.property)).1⟩
  map_add' α β := by
    apply Subtype.ext
    funext p
    exact map_add (SmoothManifolds.FormPullbackData.fiberPullback
      (V := TangentSpace S p) (W := TangentSpace T (f p)) k
      (Specs.Geo06.TangentDifferential.differentialValue S T f hf p))
      (α.val (f p)) (β.val (f p))
  map_smul' r α := by
    apply Subtype.ext
    funext p
    exact map_smul (SmoothManifolds.FormPullbackData.fiberPullback
      (V := TangentSpace S p) (W := TangentSpace T (f p)) k
      (Specs.Geo06.TangentDifferential.differentialValue S T f hf p)) r (α.val (f p))

/-- Pullback along an arbitrary smooth map, with the cochain law given by
naturality of the canonical exterior derivative. -/
def pullback : Pullback K.val J.val f hf where
  forms := pullbackForms K J f hf
  forms_apply := fun _ _ => rfl
  comm := by
    intro k ω
    apply Subtype.ext
    let pull := @Specs.Geo06.FormPullback.smoothPullbackValue n m a b M N _ _ S T f hf
    change pull (J.val.D k ω.val) = K.val.D k (pull ω.val)
    rw [J.property, K.property]
    exact (Geo06.ExteriorDerivative.smooth_naturality C A f hf k ω.val (B k) (E k)
      ((J.val.mem_forms k _).mp ω.property)).2

end Pullback

theorem pullback_exists : pullback_existsType.{u} := by
  intro n m a b M N _ _ S T C A B E K J f hf
  exact ⟨pullback K J f hf⟩

abbrev cochainPullback : cochainPullbackType.{u} := @Pullback.cochainValue
abbrev cohomologyPullback : cohomologyPullbackType.{u} := @Pullback.cohomologyValue
abbrev cohomologyPullbackZ : cohomologyPullbackZType.{u} := @Pullback.cohomologyZValue

theorem pullback_class : pullback_classType.{u} := by
  intro n m a b M N _ _ S T C A B E K J f hf P k ω
  rfl

/-- Restriction of smooth forms and their classes along the open inclusion. -/
def restriction {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    {s : Set M} {hs : IsOpen s} (U : OpenSubset S s hs)
    (K : CanonicalCalculus C B) (A : CotangentBundle U.manifold) (E : ∀ k, FormBundle A k)
    (J : CanonicalCalculus A E) :
    Pullback J.val K.val Subtype.val U.smooth_inclusion :=
  pullback J K Subtype.val U.smooth_inclusion

theorem restriction_exists : restriction_existsType.{u} := by
  intro n a M _ S C B s hs U K A E J
  exact ⟨restriction U K A E J⟩

end Geo06.DeRhamComplex
