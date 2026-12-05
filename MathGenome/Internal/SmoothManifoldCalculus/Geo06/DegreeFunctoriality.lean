import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DegreeFunctoriality
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FormSupport
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedIntegration

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProperMapDegree
/-! The degree identities follow from the defining integral formula. -/

set_option autoImplicit false

namespace Geo06.DegreeFunctoriality

open Set
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.BoundaryData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorDerivativeData
  SmoothManifolds.OrientationData SmoothManifolds.LocalIntegrationData
  SmoothManifolds.MapClassData
open Specs.Geo06.DegreeFunctoriality Specs.Geo06.ProperMapDegree
open Specs.Geo06.FormPullback (smoothPullbackValue)
open Specs.Geo06.OrientedIntegration (integralValue)
open Specs.Geo06.TangentDifferential (differentialValue)

universe u

private theorem degree_eq_iff_integral_formula
    (hdegree : degree_exists_uniqueType.{u})
    {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [ConnectedSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold n b N}
    (hS : intrinsicBoundary S = ∅) (hT : intrinsicBoundary T = ∅)
    (o : Orientation S) (q : Orientation T) (f : M → N)
    (hf : IsSmoothMap S T f) (hpf : IsProper f) (d : ℤ) :
    degreeValue hS hT o q f hf hpf = d ↔ IntegralFormula o q f hf d := by
  obtain ⟨k, hk, huniq⟩ := hdegree S T hS hT o q f hf hpf
  have hchosen : IntegralFormula o q f hf (degreeValue hS hT o q f hf hpf) :=
    Classical.epsilon_spec ⟨k, hk⟩
  constructor
  · intro heq
    rwa [← heq]
  · intro hd
    exact (huniq _ hchosen).trans (huniq _ hd).symm

theorem degree_id_conditional (hdegree : degree_exists_uniqueType.{u}) : degree_idType.{u} := by
  intro n a N _ _ T hT q
  have hid : IsSmoothMap T T id :=
    Geo06.ManifoldMaps.manifoldContDiff_id _ _ T.smoothStructure.property.1
  have hproper : IsProper (id : N → N) := fun _ hK => hK
  refine ⟨hid, hproper, (degree_eq_iff_integral_formula hdegree hT hT q q id hid hproper 1).mpr ?_⟩
  intro A η _
  refine ⟨η, ?_, by simp⟩
  exact (Geo06.FormPullback.pullback_id T (differentialValue T T id hid)
    (Geo06.TangentDifferential.differential_spec T T id hid) n η.field).symm

theorem degree_comp_conditional
    (hdegree : degree_exists_uniqueType.{u}) : degree_compType.{u} := by
  intro n a b c M N P _ _ _ _ _ S T U hS hT hU o q r f g hf hg hpf hpg
  have hgf : IsSmoothMap S U (g ∘ f) :=
    Geo06.ManifoldMaps.manifoldContDiff_comp _ _ _ _ T.smoothStructure.property.1.1 f g hf hg
  have hpgf : IsProper (g ∘ f) := fun K hK => hpf (g ⁻¹' K) (hpg K hK)
  refine ⟨hgf, hpgf, (degree_eq_iff_integral_formula hdegree hS hU o r (g ∘ f) hgf hpgf _).mpr ?_⟩
  let dF := degreeValue hS hT o q f hf hpf
  let dG := degreeValue hT hU q r g hg hpg
  have hF := (degree_eq_iff_integral_formula hdegree hS hT o q f hf hpf dF).mp rfl
  have hG := (degree_eq_iff_integral_formula hdegree hT hU q r g hg hpg dG).mp rfl
  intro A η hη
  obtain ⟨B⟩ := Geo06.CotangentBundles.exists_cotangent T
  obtain ⟨θ, hθ, hIntθ⟩ := hG A η hη
  have hθsmooth : IsRegularField B ⊤ n θ.field := by
    rw [hθ]
    exact (Geo06.FormSupport.proper_smooth_pullback T U B A g hg hpg n
      η.field η.compact_support).2.2 _ hη
  obtain ⟨ξ, hξ, hIntξ⟩ := hF B θ hθsmooth
  refine ⟨ξ, ?_, ?_⟩
  · rw [hξ, hθ]
    exact (Geo06.FormPullback.pullback_comp S T U f g hf hg
      (differentialValue S T f hf) (differentialValue T U g hg)
      (differentialValue S U (g ∘ f) hgf)
      (Geo06.TangentDifferential.differential_spec S T f hf)
      (Geo06.TangentDifferential.differential_spec T U g hg)
      (Geo06.TangentDifferential.differential_spec S U (g ∘ f) hgf) n η.field).symm
  · change integralValue o ξ = ((dG * dF : ℤ) : ℝ) * integralValue r η
    rw [hIntξ, hIntθ, Int.cast_mul, mul_comm (dG : ℝ) (dF : ℝ), mul_assoc]

theorem degree_integral_closed_conditional
    (hdegree : degree_exists_uniqueType.{u}) : degree_integral_closedType.{u} := by
  intro n a b M N _ _ _ _ _ _ S T hS hT o q f hf
  let : T2Space N := T.topologicalManifold.hausdorff
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun p => (hf p).1
  have hpf : IsProper f := fun K hK => (hK.isClosed.preimage hcont).isCompact
  refine ⟨hpf, ?_⟩
  intro A η hη
  have hηcont := SmoothManifolds.ExteriorDerivativeResults.regular_continuous A n ⊤ η hη
  let ηc : CompactTopForm T :=
    ⟨η, (Geo06.OrientedIntegration.continuous_top_form_iff A η).mpr hηcont,
      isClosed_closure.isCompact⟩
  have hd := (degree_eq_iff_integral_formula hdegree hS hT o q f hf hpf _).mp rfl
  obtain ⟨ξc, hξc, hInt⟩ := hd A ηc hη
  exact ⟨ηc, ξc, rfl, hξc, hInt⟩

end Geo06.DegreeFunctoriality

universe v8_closure_f058766408e9e547_u0
theorem _root_.«Geo06».«DegreeFunctoriality».«degree_comp» : _root_.«Specs».«Geo06».«DegreeFunctoriality».«degree_compType».{v8_closure_f058766408e9e547_u0} :=
  @_root_.«Geo06».«DegreeFunctoriality».«degree_comp_conditional».{v8_closure_f058766408e9e547_u0} (@_root_.«Geo06».«ProperMapDegree».«degree_exists_unique».{v8_closure_f058766408e9e547_u0})
theorem _root_.«Geo06».«DegreeFunctoriality».«degree_id» : _root_.«Specs».«Geo06».«DegreeFunctoriality».«degree_idType».{v8_closure_f058766408e9e547_u0} :=
  @_root_.«Geo06».«DegreeFunctoriality».«degree_id_conditional».{v8_closure_f058766408e9e547_u0} (@_root_.«Geo06».«ProperMapDegree».«degree_exists_unique».{v8_closure_f058766408e9e547_u0})
theorem _root_.«Geo06».«DegreeFunctoriality».«degree_integral_closed» : _root_.«Specs».«Geo06».«DegreeFunctoriality».«degree_integral_closedType».{v8_closure_f058766408e9e547_u0} :=
  @_root_.«Geo06».«DegreeFunctoriality».«degree_integral_closed_conditional».{v8_closure_f058766408e9e547_u0} (@_root_.«Geo06».«ProperMapDegree».«degree_exists_unique».{v8_closure_f058766408e9e547_u0})
