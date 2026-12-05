import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DegreeHomotopyInvariance
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProperMapDegree
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrdinaryStokes
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamHomotopyInvariance
import Batteries.Tactic.OpenPrivate

/-! Homotopy invariance of degree, using the compactly supported primitive
from the form homotopy operator. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Geo06.DegreeHomotopyInvariance

open Set
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.MapClassData SmoothManifolds.BoundaryData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.ExteriorDerivativeData SmoothManifolds.ExteriorDerivativeResults
  SmoothManifolds.OrientationData SmoothManifolds.LocalIntegrationData
  SmoothManifolds.DeRhamData SmoothManifolds.HomotopyData
  SmoothManifolds.InteriorHomotopyData
open Specs.Geo06.DegreeHomotopyInvariance
open Specs.Geo06.DeRhamComplex (CanonicalCalculus)
open Specs.Geo06.OrientedIntegration (integralValue)

open private smooth_cylinder from
  MathGenome.Internal.SmoothManifolds.SmoothManifolds.DeRham.HomotopyInvariance

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

universe u

section Operator

variable {n m : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold m b N}
  {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
  {A : CotangentBundle T} {E : ∀ k, FormBundle A k}
  {K : Calculus C B} {J : Calculus A E} {F : M × UnitInterval → N}

/-- The primitive vanishes off the projection of the preimage of the
closed support. Properness makes this projection compact. -/
private theorem integrated_form_compact
    (op : Specs.Geo06.FormHomotopyOperator.Operator K J F)
    (hF : IsProper F) (k : ℕ) (ω : J.forms (k + 1))
    (hω : IsCompact (sectionSupport ω.val)) :
    IsCompact (sectionSupport (op.integrate k ω).val) := by
  let : T2Space M := S.topologicalManifold.hausdorff
  have hcompact := (hF _ hω).image (continuous_fst : Continuous (Prod.fst : M × UnitInterval → M))
  apply hcompact.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hcompact.isClosed
  intro p hp
  by_contra hnot
  apply hp
  have hz (t : UnitInterval) : ω.val (F (p, t)) = 0 := by
    by_contra hn
    exact hnot ⟨(p, t), subset_closure hn, rfl⟩
  obtain ⟨c, hc, hp'⟩ := S.smoothStructure.property.1.1 p
  let x : c.source := ⟨p, hp'⟩
  let basis := ((Pi.basisFun ℝ (Fin n)).map
    (C.tangent.fiberCoordinates.equiv c hc p hp').symm).dualBasis.exteriorPower k
  apply basis.repr.injective
  ext I
  change coefficients C k c hc (op.integrate k ω).val x I = _
  rw [(op.coefficient_integral k ω c hc x I).2, map_zero]
  have hβ (t : ℝ) : beta C op.differential ω.val (intervalTime t) p = 0 := by
    simp [beta, hz]
  simp [coefficients, x, hβ]

private theorem slice_field
    (op : Specs.Geo06.FormHomotopyOperator.Operator K J F)
    {f : M → N} (hf : IsSmoothMap S T f) (t : UnitInterval)
    (ht : ∀ p, F (p, t) = f p) (k : ℕ) (ω : J.forms k) :
    alpha op.differential ω.val t =
      Specs.Geo06.FormPullback.smoothPullbackValue S T f hf ω.val := by
  have he : f = fun p => F (p, t) := (funext ht).symm
  subst f
  rw [op.alpha_eq_pullback, (op.pullback t).forms_apply]

end Operator

theorem proper_smooth_homotopy : proper_smooth_homotopyType.{u} := by
  intro n a b M N _ _ _ S T hS hT o q f₀ f₁ hf₀ hf₁ hp₀ hp₁ H hH hpH h₀ h₁
  obtain ⟨C, B, ⟨K⟩⟩ := Geo06.DeRhamComplex.manifold_calculus_exists S
  obtain ⟨A, E, ⟨J⟩⟩ := Geo06.DeRhamComplex.manifold_calculus_exists T
  obtain ⟨η, hη, hunit⟩ := Geo06.DegreeIntegralScalar.exists_unit_integral T hT q A
  obtain ⟨ξ₀, hξ₀, hI₀⟩ := (Geo06.ProperMapDegree.degree_spec S T hS hT o q f₀ hf₀ hp₀).1 A η hη
  obtain ⟨ξ₁, hξ₁, hI₁⟩ := (Geo06.ProperMapDegree.degree_spec S T hS hT o q f₁ hf₁ hp₁).1 A η hη
  rw [hunit, mul_one] at hI₀ hI₁
  apply Int.cast_injective (α := ℝ)
  rw [← hI₀, ← hI₁]
  let ω : J.val.forms n :=
    ⟨η.field, (J.val.mem_forms n _).mpr
      ((Geo06.DifferentialForms.smooth_iff_regular A n (E n) _).mpr hη)⟩
  let F : M × UnitInterval → N := fun z => H (z.2, z.1)
  have hF : IsProper F := by
    intro s hs
    exact (Homeomorph.prodComm M HomotopyTime).isCompact_preimage.mpr (hpH s hs)
  obtain ⟨op⟩ := Geo06.FormHomotopyOperator.homotopy_operator_of_calculi K J F
    (smooth_cylinder S T hH)
  have hd : J.val.d n ω = 0 := by
    apply Subtype.ext
    funext p
    exact SmoothManifolds.ExteriorAlgebraResults.fields_above_dimension A
      (n + 1) (Nat.lt_succ_self n) (J.val.d n ω).val p
  have hα₀ : alpha op.differential ω.val initialTime = ξ₀.field :=
    (slice_field op hf₀ initialTime h₀ n ω).trans hξ₀.symm
  have hα₁ : alpha op.differential ω.val finalTime = ξ₁.field :=
    (slice_field op hf₁ finalTime h₁ n ω).trans hξ₁.symm
  cases n with
  | zero =>
    have h := op.chain.2 ω
    rw [hd, map_zero, Submodule.coe_zero, hα₁, hα₀] at h
    exact congrArg (integralValue o)
      (SmoothManifolds.DegreeResults.compactTopForm_ext (sub_eq_zero.mp h.symm).symm)
  | succ k =>
    let β := op.integrate k ω
    have he : (K.val.d k β).val = ξ₁.field - ξ₀.field := by
      simpa only [hd, map_zero, Submodule.coe_zero, add_zero, hα₁, hα₀] using op.chain.1 k ω
    have hβ : IsRegularField C 1 k β.val :=
      smooth_regular C k (B k) _ 1 ((K.val.mem_forms k _).mp β.property)
    obtain ⟨D, _, r, _, _, _, α, γ, hα, _, hStokes⟩ :=
      Geo06.OrdinaryStokes.stokes S C o β.val hβ
        (integrated_form_compact op hF k ω η.compact_support)
    have hzero : integralValue o α = 0 :=
      hStokes.trans (Geo06.OrdinaryStokes.empty_boundary_integral S D r hS γ)
    have hdiff : α.field = ξ₁.field - ξ₀.field := by
      calc
        α.field = Specs.Geo06.ExteriorDerivative.exteriorDerivativeValue C k β.val := hα
        _ = (K.val.d k β).val := by
          change Specs.Geo06.ExteriorDerivative.exteriorDerivativeValue C k β.val = K.val.D k β.val
          rw [K.property]
        _ = _ := he
    have hadd := (Geo06.OrientedIntegration.integral_spec o).1 α ξ₀ ξ₁
      (by rw [hdiff, sub_add_cancel])
    rw [hzero, zero_add] at hadd
    exact hadd.symm

private theorem proper_of_compact {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
    {f : X → Y} (hf : Continuous f) : IsProper f :=
  fun _ hs => (hs.isClosed.preimage hf).isCompact

theorem compact_continuous_homotopy : compact_continuous_homotopyType.{u} := by
  intro n a b M N _ _ _ _ S T hS hT o q f₀ f₁ hf₀ hf₁ h
  let : T2Space N := T.topologicalManifold.hausdorff
  have hp₀ := proper_of_compact (continuous_iff_continuousAt.mpr fun p => (hf₀ p).1)
  have hp₁ := proper_of_compact (continuous_iff_continuousAt.mpr fun p => (hf₁ p).1)
  obtain ⟨H, hH, h₀, h₁⟩ :=
    Geo06.BoundaryTargetSmoothing.continuous_homotopy_smoothing S T f₀ f₁ hf₀ hf₁ h
  exact ⟨hp₀, hp₁, proper_smooth_homotopy S T hS hT o q f₀ f₁ hf₀ hf₁ hp₀ hp₁
    H hH (proper_of_compact hH.1) h₀ h₁⟩

end Geo06.DegreeHomotopyInvariance
