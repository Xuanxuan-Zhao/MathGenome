import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FormPullback
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CotangentBundles
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.ExteriorDerivative
import Mathlib.Topology.Instances.Matrix
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DifferentialForms
/-! Pullback of ordinary differential forms on the intrinsic tangent spaces. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false
noncomputable section

namespace Geo06.FormPullback

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData SmoothManifolds.BundleOperationsData
  SmoothManifolds.CovectorData SmoothManifolds.ExteriorData SmoothManifolds.ExteriorDerivativeData
  SmoothManifolds.FormPullbackData SmoothManifolds.FiniteRegularityData
open Specs.Geo06.FormPullback
open SmoothManifolds.FrameData (totalize totalize_of_mem)
open Filter Set
open scoped Topology

open private finite_coordinates chartDerivative_eventually_eq from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CotangentBundles

universe u

noncomputable def smoothPullback_conditional : smoothPullbackType.{u} := @smoothPullbackValue
noncomputable def finitePullback_conditional : finitePullbackType.{u} := @finitePullbackValue

theorem pullback_apply_conditional : pullback_applyType.{u} :=
  SmoothManifolds.FormPullbackResults.pullback_apply

theorem pullback_zero_conditional : pullback_zeroType.{u} :=
  SmoothManifolds.FormPullbackResults.pullback_zero

theorem pullback_id_conditional : pullback_idType.{u} :=
  SmoothManifolds.FormPullbackResults.pullback_id

theorem pullback_comp_conditional : pullback_compType.{u} :=
  SmoothManifolds.FormPullbackResults.pullback_comp

theorem pullback_wedge_conditional : pullback_wedgeType.{u} :=
  SmoothManifolds.FormPullbackResults.pullback_wedge

theorem signed_jacobian_conditional : signed_jacobianType.{u} :=
  SmoothManifolds.FormPullbackResults.signed_jacobian

theorem pullback_smooth_conditional : pullback_smoothType.{u} :=
  SmoothManifolds.FormPullbackResults.pullback_smooth

theorem pullback_regular_conditional : pullback_regularType.{u} :=
  SmoothManifolds.ExteriorDerivativeResults.pullback_regular

theorem pullback_coefficients_conditional
    (heval : Specs.Geo06.DifferentialForms.coefficients_evaluateType.{u})
    (hexpand : Specs.Geo06.DifferentialForms.coefficient_expansionType.{u}) :
    pullback_coefficientsType.{u} := by
  classical
  intro n m a b M N _ _ S T C D f L c hc d hd p hp hq J hJ k ω I
  let v : Fin k → TangentSpace S p := fun j =>
    (C.tangent.fiberCoordinates.equiv c hc p hp).symm
      (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm I j) 1)
  rw [heval C k c hc _ ⟨p, hp⟩ I, pullback_apply_conditional S T f L k ω p v]
  conv_lhs => rw [hexpand D k d hd ω ⟨f p, hq⟩]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro K _
  congr 1
  rw [SmoothManifolds.ExteriorAlgebraResults.determinant_normalization]
  unfold jacobianMinor
  congr 1
  ext i j
  change D.tangent.fiberCoordinates.equiv d hd (f p) hq (L p (v j))
      (Set.powersetCard.ofFinEmbEquiv.symm K i) = _
  simpa only [Matrix.of_apply, v, LinearEquiv.apply_symm_apply] using
    congrFun (hJ (v j)) (Set.powersetCard.ofFinEmbEquiv.symm K i)

theorem pullback_continuous_smooth_conditional
    (hregular : Specs.Geo06.DifferentialForms.regular_iff_continuousType.{u}) :
    pullback_continuous_smoothType.{u} := by
  intro n m a b M N _ _ S T C D f hf k ω hω
  apply (hregular C k _).mp
  exact pullback_regular_conditional S T C D f hf
    (Specs.Geo06.TangentDifferential.differentialValue S T f hf)
    (Geo06.TangentDifferential.differential_spec S T f hf) k 0 ω
    ((hregular D k ω).mpr hω)

theorem pullback_one_conditional : pullback_oneType.{u} := by
  intro n m a b M N _ _ S T f L ω p
  exact LinearMap.congr_fun (exteriorPower.oneEquiv_naturality (L p).dualMap) (ω (f p))

private theorem totalized_coefficient_continuousAt {X : Type u} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) (g : U → ℝ) (hg : Continuous g) (p : U) :
    ContinuousAt (totalize g) p.val := by
  apply hU.isOpenEmbedding_subtypeVal.continuousAt_iff.mp
  simpa only [Function.comp_def, totalize_of_mem g _ (Subtype.property _)]
    using hg.continuousAt (x := p)

theorem pullback_continuous_conditional
    (heval : Specs.Geo06.DifferentialForms.coefficients_evaluateType.{u})
    (hexpand : Specs.Geo06.DifferentialForms.coefficient_expansionType.{u}) :
    pullback_continuousType.{u} := by
  classical
  intro n m a b M N _ _ S T C D f hf E F k ω hω c hc I
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨d, hd, hfp⟩ := T.smoothStructure.property.1.1 (f p.val)
  obtain ⟨U, hU, hpU, G, hG, heG⟩ := chartDerivative_eventually_eq f p.val
    ⟨c, hc⟩ ⟨d, hd⟩ p.property ((hf p.val).2 c hc d hd p.property hfp)
  let J (q : c.source) := fderiv ℝ G (c q.val).val
  have hJ : ContinuousAt J p := by
    have hG' := (hG.fderiv_of_isOpen hU (by decide :
      (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
    have hc' : ContinuousAt (fun q : M => (c q).val) p.val :=
      continuous_subtype_val.continuousAt.comp (c.continuousAt p.property)
    have hcG : ContinuousAt (fun x : M => fderiv ℝ G (c x).val) p.val :=
      (hG'.continuousAt (hU.mem_nhds hpU)).comp (f := fun x : M => (c x).val) hc'
    exact hcG.comp continuous_subtype_val.continuousAt
  let b (K : Index m k) (q : c.source) :=
    totalize (fun x : d.source => coefficients D k d hd ω x K) (f q.val)
  have hf' : ContinuousAt (fun q : c.source => f q.val) p :=
    (hf p.val).1.comp continuous_subtype_val.continuousAt
  have hb (K : Index m k) : ContinuousAt (b K) p :=
    (totalized_coefficient_continuousAt d.open_source _
      (hω d hd K) ⟨f p.val, hfp⟩).comp (f := fun q : c.source => f q.val) hf'
  have hm (K : Index m k) : ContinuousAt (fun q => jacobianMinor k (J q) I K) p := by
    have hminor : Continuous (fun A : Euclidean n →L[ℝ] Euclidean m => jacobianMinor k A I K) := by
      unfold jacobianMinor
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      simp only [Matrix.of_apply]
      exact (continuous_apply (Set.powersetCard.ofFinEmbEquiv.symm K i)).comp
        (ContinuousLinearMap.apply ℝ (Euclidean m)
          (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm I j) 1)).continuous
    exact hminor.continuousAt.comp hJ
  have hsum : ContinuousAt
      (fun q => ∑ K : Index m k, b K q * jacobianMinor k (J q) I K) p := by
    exact tendsto_finsetSum _ (fun K _ => (hb K).mul (hm K))
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hf'.preimage_mem_nhds (d.open_source.mem_nhds hfp),
    continuous_subtype_val.continuousAt.preimage_mem_nhds heG] with q hqd hqG
  change f q.val ∈ d.source at hqd
  change chartDerivative c d f q.val = J q at hqG
  have hqJ (v : TangentSpace S q.val) :
      D.tangent.fiberCoordinates.equiv d hd (f q.val) hqd
        (finiteDifferential S T f q.val (E q.val) (F (f q.val)) v) =
      J q (C.tangent.fiberCoordinates.equiv c hc q.val q.property v) := by
    rw [← hqG]
    exact finite_coordinates D C f hf q.val (E q.val).fiber (F (f q.val)).fiber
      (E q.val).equiv (F (f q.val)).equiv (E q.val).compatible (F (f q.val)).compatible
      ⟨c, hc⟩ ⟨d, hd⟩ q.property hqd v
  simpa only [b, totalize_of_mem _ _ hqd, finitePullbackValue] using
    (pullback_coefficients_conditional heval hexpand S T C D f
      (fun x => finiteDifferential S T f x (E x) (F (f x)))
      c hc d hd q.val q.property hqd (J q) hqJ k ω I)

theorem signed_jacobian_finite_conditional : signed_jacobian_finiteType.{u} := by
  intro n a b M N _ _ S T C D f hf E F c hc d hd p hp hq ω
  let L := fun x => finiteDifferential S T f x (E x) (F (f x))
  let X := C.tangent.fiberCoordinates.equiv c hc p hp
  let Y := D.tangent.fiberCoordinates.equiv d hd (f p) hq
  let b := (Pi.basisFun ℝ (Fin n)).map Y.symm
  let w := coordinateVector C.tangent.fiberCoordinates c hc p hp
  have hb (j : Fin n) : b j = coordinateVector D.tangent.fiberCoordinates d hd (f p) hq j := by
    simp [b, Y, coordinateVector, Pi.basisFun_apply]
  have hdet : b.det (fun j => L p (w j)) =
      (Matrix.of (fun i j => chartDerivative c d f p (Pi.single j 1) i)).det := by
    rw [Module.Basis.det_apply]
    congr 1
    ext i j
    have hJ := finite_coordinates D C f hf p (E p).fiber (F (f p)).fiber
      (E p).equiv (F (f p)).equiv (E p).compatible (F (f p)).compatible
      ⟨c, hc⟩ ⟨d, hd⟩ hp hq (w j)
    change Y (L p (w j)) = chartDerivative c d f p (X (X.symm (Pi.single j 1))) at hJ
    rw [LinearEquiv.apply_symm_apply] at hJ
    change (b.repr (L p (w j))) i = _
    simpa [b, Module.Basis.map_repr, Y] using congrFun hJ i
  change evaluate (TangentSpace S p) n (pullbackField S T f L ω p) w = _
  rw [pullback_apply_conditional S T f L n ω p w]
  have h := congrArg (fun A : AlternatingMap ℝ (TangentSpace T (f p)) ℝ (Fin n) =>
      A (fun j => L p (w j)))
    (AlternatingMap.eq_smul_basis_det (R := ℝ) (M := TangentSpace T (f p))
      b (evaluate (TangentSpace T (f p)) n (ω (f p))))
  simpa only [smul_apply, smul_eq_mul, hdet, topCoefficient, ← funext hb] using h

private theorem comparison_nonempty {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] (S : SmoothManifold n a M) (p : M) :
    Nonempty (TangentComparison S p) := by
  obtain ⟨E, e, he⟩ := Geo06.CotangentBundles.finiteComparison_exists S p
  exact ⟨⟨E, e, he⟩⟩

private theorem finiteDifferential_eq_of_comparisons
    {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (C : CotangentBundle S) (D : CotangentBundle T) (f : M → N)
    (hf : ManifoldContDiff 1 S.smoothStructure.val T.smoothStructure.val f) (p : M)
    (E E' : TangentComparison S p) (F F' : TangentComparison T (f p)) :
    finiteDifferential S T f p E F = finiteDifferential S T f p E' F' := by
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨d, hd, hq⟩ := T.smoothStructure.property.1.1 (f p)
  apply LinearMap.ext
  intro v
  apply (D.tangent.fiberCoordinates.equiv d hd (f p) hq).injective
  exact (finite_coordinates D C f hf p E.fiber F.fiber E.equiv F.equiv
    E.compatible F.compatible ⟨c, hc⟩ ⟨d, hd⟩ hp hq v).trans
    (finite_coordinates D C f hf p E'.fiber F'.fiber E'.equiv F'.equiv
      E'.compatible F'.compatible ⟨c, hc⟩ ⟨d, hd⟩ hp hq v).symm

theorem finite_pullback_exists_conditional
    (heval : Specs.Geo06.DifferentialForms.coefficients_evaluateType.{u})
    (hexpand : Specs.Geo06.DifferentialForms.coefficient_expansionType.{u}) :
    finite_pullback_existsType.{u} := by
  classical
  intro n m a b M N _ _ S T C D f hf k ω hω
  let E (p : M) := Classical.choice (comparison_nonempty S p)
  let F (q : N) := Classical.choice (comparison_nonempty T q)
  refine ⟨finitePullbackValue S T f E F ω, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact pullback_continuous_conditional heval hexpand S T C D f hf E F k ω hω
  · intro E' F'
    unfold finitePullbackValue
    apply congrArg (fun L => SmoothManifolds.FormPullbackData.pullbackField S T f L ω)
    funext p
    exact finiteDifferential_eq_of_comparisons S T C D f hf p (E p) (E' p) (F (f p)) (F' (f p))
  · intro hs
    unfold finitePullbackValue smoothPullbackValue
    apply congrArg (fun L => SmoothManifolds.FormPullbackData.pullbackField S T f L ω)
    funext p
    exact Geo06.CotangentBundles.finiteDifferential_agrees_smooth T S f hs p
      (E p).fiber (F (f p)).fiber (E p).equiv (F (f p)).equiv
      (E p).compatible (F (f p)).compatible
  · intro η hη
    exact hη.2.1 E F

theorem restriction_continuous_conditional
    (heval : Specs.Geo06.DifferentialForms.coefficients_evaluateType.{u})
    (hexpand : Specs.Geo06.DifferentialForms.coefficient_expansionType.{u}) :
    restriction_continuousType.{u} := by
  intro n m a b N _ s t S T C D
  letI : TopologicalSpace s := t
  intro h k ω hω
  have hi : ManifoldContDiff 1 S.smoothStructure.val T.smoothStructure.val Subtype.val :=
    h.elim (fun hImm => hImm.2) (fun hEmb => hEmb.2)
  exact finite_pullback_exists_conditional heval hexpand S T C D Subtype.val hi k ω hω

theorem restriction_regular_conditional
    (hregular : Specs.Geo06.DifferentialForms.regular_iff_continuousType.{u}) :
    restriction_regularType.{u} := by
  intro n m a b N _ s t S T C D
  letI : TopologicalSpace s := t
  intro h
  let i : s → N := Subtype.val
  have hi : IsSmoothMap S T i := h.elim (fun hImm => hImm.2) (fun hEmb => hEmb.2)
  refine ⟨hi, fun k ω => ⟨?_, pullback_continuous_smooth_conditional hregular S T C D i hi k ω, ?_⟩⟩
  · intro r hω
    exact pullback_regular_conditional S T C D i hi
      (Specs.Geo06.TangentDifferential.differentialValue S T i hi)
      (Geo06.TangentDifferential.differential_spec S T i hi) k r ω hω
  · intro B A hω
    exact pullback_smooth_conditional S T C D i hi
      (Specs.Geo06.TangentDifferential.differentialValue S T i hi)
      (Geo06.TangentDifferential.differential_spec S T i hi) k A B ω hω

end Geo06.FormPullback

universe v8_closure_6a7522acd58c1a99_u0
def _root_.«Geo06».«FormPullback».«finitePullback» : _root_.«Specs».«Geo06».«FormPullback».«finitePullbackType».{v8_closure_6a7522acd58c1a99_u0} :=
  @_root_.«Geo06».«FormPullback».«finitePullback_conditional».{v8_closure_6a7522acd58c1a99_u0}
theorem _root_.«Geo06».«FormPullback».«finite_pullback_exists» : _root_.«Specs».«Geo06».«FormPullback».«finite_pullback_existsType».{v8_closure_6a7522acd58c1a99_u0} :=
  @_root_.«Geo06».«FormPullback».«finite_pullback_exists_conditional».{v8_closure_6a7522acd58c1a99_u0} (@_root_.«Geo06».«DifferentialForms».«coefficients_evaluate».{v8_closure_6a7522acd58c1a99_u0}) (@_root_.«Geo06».«DifferentialForms».«coefficient_expansion».{v8_closure_6a7522acd58c1a99_u0})
theorem _root_.«Geo06».«FormPullback».«pullback_apply» : _root_.«Specs».«Geo06».«FormPullback».«pullback_applyType».{v8_closure_6a7522acd58c1a99_u0} :=
  @_root_.«Geo06».«FormPullback».«pullback_apply_conditional».{v8_closure_6a7522acd58c1a99_u0}
theorem _root_.«Geo06».«FormPullback».«pullback_coefficients» : _root_.«Specs».«Geo06».«FormPullback».«pullback_coefficientsType».{v8_closure_6a7522acd58c1a99_u0} :=
  @_root_.«Geo06».«FormPullback».«pullback_coefficients_conditional».{v8_closure_6a7522acd58c1a99_u0} (@_root_.«Geo06».«DifferentialForms».«coefficients_evaluate».{v8_closure_6a7522acd58c1a99_u0}) (@_root_.«Geo06».«DifferentialForms».«coefficient_expansion».{v8_closure_6a7522acd58c1a99_u0})
theorem _root_.«Geo06».«FormPullback».«pullback_comp» : _root_.«Specs».«Geo06».«FormPullback».«pullback_compType».{v8_closure_6a7522acd58c1a99_u0} :=
  @_root_.«Geo06».«FormPullback».«pullback_comp_conditional».{v8_closure_6a7522acd58c1a99_u0}
theorem _root_.«Geo06».«FormPullback».«pullback_continuous» : _root_.«Specs».«Geo06».«FormPullback».«pullback_continuousType».{v8_closure_6a7522acd58c1a99_u0} :=
  @_root_.«Geo06».«FormPullback».«pullback_continuous_conditional».{v8_closure_6a7522acd58c1a99_u0} (@_root_.«Geo06».«DifferentialForms».«coefficients_evaluate».{v8_closure_6a7522acd58c1a99_u0}) (@_root_.«Geo06».«DifferentialForms».«coefficient_expansion».{v8_closure_6a7522acd58c1a99_u0})
theorem _root_.«Geo06».«FormPullback».«pullback_continuous_smooth» : _root_.«Specs».«Geo06».«FormPullback».«pullback_continuous_smoothType».{v8_closure_6a7522acd58c1a99_u0} :=
  @_root_.«Geo06».«FormPullback».«pullback_continuous_smooth_conditional».{v8_closure_6a7522acd58c1a99_u0} (@_root_.«Geo06».«DifferentialForms».«regular_iff_continuous».{v8_closure_6a7522acd58c1a99_u0})
theorem _root_.«Geo06».«FormPullback».«pullback_id» : _root_.«Specs».«Geo06».«FormPullback».«pullback_idType».{v8_closure_6a7522acd58c1a99_u0} :=
  @_root_.«Geo06».«FormPullback».«pullback_id_conditional».{v8_closure_6a7522acd58c1a99_u0}
theorem _root_.«Geo06».«FormPullback».«pullback_one» : _root_.«Specs».«Geo06».«FormPullback».«pullback_oneType».{v8_closure_6a7522acd58c1a99_u0} :=
  @_root_.«Geo06».«FormPullback».«pullback_one_conditional».{v8_closure_6a7522acd58c1a99_u0}
theorem _root_.«Geo06».«FormPullback».«pullback_regular» : _root_.«Specs».«Geo06».«FormPullback».«pullback_regularType».{v8_closure_6a7522acd58c1a99_u0} :=
  @_root_.«Geo06».«FormPullback».«pullback_regular_conditional».{v8_closure_6a7522acd58c1a99_u0}
theorem _root_.«Geo06».«FormPullback».«pullback_smooth» : _root_.«Specs».«Geo06».«FormPullback».«pullback_smoothType».{v8_closure_6a7522acd58c1a99_u0} :=
  @_root_.«Geo06».«FormPullback».«pullback_smooth_conditional».{v8_closure_6a7522acd58c1a99_u0}
theorem _root_.«Geo06».«FormPullback».«pullback_wedge» : _root_.«Specs».«Geo06».«FormPullback».«pullback_wedgeType».{v8_closure_6a7522acd58c1a99_u0} :=
  @_root_.«Geo06».«FormPullback».«pullback_wedge_conditional».{v8_closure_6a7522acd58c1a99_u0}
theorem _root_.«Geo06».«FormPullback».«pullback_zero» : _root_.«Specs».«Geo06».«FormPullback».«pullback_zeroType».{v8_closure_6a7522acd58c1a99_u0} :=
  @_root_.«Geo06».«FormPullback».«pullback_zero_conditional».{v8_closure_6a7522acd58c1a99_u0}
theorem _root_.«Geo06».«FormPullback».«restriction_continuous» : _root_.«Specs».«Geo06».«FormPullback».«restriction_continuousType».{v8_closure_6a7522acd58c1a99_u0} :=
  @_root_.«Geo06».«FormPullback».«restriction_continuous_conditional».{v8_closure_6a7522acd58c1a99_u0} (@_root_.«Geo06».«DifferentialForms».«coefficients_evaluate».{v8_closure_6a7522acd58c1a99_u0}) (@_root_.«Geo06».«DifferentialForms».«coefficient_expansion».{v8_closure_6a7522acd58c1a99_u0})
theorem _root_.«Geo06».«FormPullback».«restriction_regular» : _root_.«Specs».«Geo06».«FormPullback».«restriction_regularType».{v8_closure_6a7522acd58c1a99_u0} :=
  @_root_.«Geo06».«FormPullback».«restriction_regular_conditional».{v8_closure_6a7522acd58c1a99_u0} (@_root_.«Geo06».«DifferentialForms».«regular_iff_continuous».{v8_closure_6a7522acd58c1a99_u0})
theorem _root_.«Geo06».«FormPullback».«signed_jacobian» : _root_.«Specs».«Geo06».«FormPullback».«signed_jacobianType».{v8_closure_6a7522acd58c1a99_u0} :=
  @_root_.«Geo06».«FormPullback».«signed_jacobian_conditional».{v8_closure_6a7522acd58c1a99_u0}
theorem _root_.«Geo06».«FormPullback».«signed_jacobian_finite» : _root_.«Specs».«Geo06».«FormPullback».«signed_jacobian_finiteType».{v8_closure_6a7522acd58c1a99_u0} :=
  @_root_.«Geo06».«FormPullback».«signed_jacobian_finite_conditional».{v8_closure_6a7522acd58c1a99_u0}
def _root_.«Geo06».«FormPullback».«smoothPullback» : _root_.«Specs».«Geo06».«FormPullback».«smoothPullbackType».{v8_closure_6a7522acd58c1a99_u0} :=
  @_root_.«Geo06».«FormPullback».«smoothPullback_conditional».{v8_closure_6a7522acd58c1a99_u0}
