import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0401
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RadialDeterminant
import MathGenome.Internal.RiemannianGeometry01.Geo0701.RadialData
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.JacobiMatrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.ENNReal.Lemmas

import MathGenome.Internal.RiemannianGeometry01.Geo0701.NormalJacobiSystem
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PrecutSegment
import MathGenome.Internal.RiemannianGeometry01.Geo0701.RadialDeterminant
import MathGenome.Internal.RiemannianGeometry01.Geo0701.RadialHessian
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ShapeAsymptotics
set_option autoImplicit false

open scoped BigOperators ENNReal Topology
open Filter Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.CurvatureData
  P202.LeviCivitaData P202.ExponentialData P202.CompleteExponentialData
open P202.CutTimeData (UnitDirection)
open P202.PolarVolumeData (IsOrthonormalNormalFrame)
open P202.Geometry.JacobiMatrix
open Geo0701Specs.RadialData
open Specs.Geo0701.LocalScalar

namespace Geo0701.C0401

universe u

theorem normalSystem_conditional :
    Geo0701Specs.NormalJacobiSystem.normal_frame_existsType.{u} →
    Geo0701Specs.C0401.normalSystemType.{u} := fun h => h

theorem systemInFrame_conditional :
    Geo0701Specs.NormalJacobiSystem.exists_in_frameType.{u} →
    Geo0701Specs.C0401.systemInFrameType.{u} := fun h => h

theorem shape_conditional :
    Geo0701Specs.RadialHessian.shapeType.{u} → Geo0701Specs.C0401.shapeType.{u} := fun h => h

theorem nearZero_conditional :
    Geo0701Specs.ShapeAsymptotics.nearZeroType.{u} → Geo0701Specs.C0401.nearZeroType.{u} := fun h => h

theorem completeCutTime_conditional :
    Specs.Geo0701.PrecutSegment.cutTime_eq_of_completeType.{u} →
    Geo0701Specs.C0401.completeCutTimeType.{u} := fun h => h

theorem riccati_conditional (hmin : Specs.Geo0701.PrecutSegment.precut_minimizingType.{u})
    (hshape : Geo0701Specs.RadialHessian.shapeType.{u}) : Geo0701Specs.C0401.riccatiType.{u} := by
  intro n M _ _ S g C hC R hR F hF p v D hD t ht hcut
  let w : Phase S := ⟨p, v.val⟩
  have htd : t ∈ timeDomain F p v := (hmin g C hC F hF p v ht hcut).2.1
  have hbij := (hshape g C hC R hR F hF p v D hD t ht hcut).1
  have hsym := riccati_self_adjoint_of_bijective g C hC R hR (F.interval w) (F.curve w)
    (hF w).2.2.1 (hF w).1 D t htd hbij
  refine ⟨fun x y => ?_, riccati_derivative_of_bijective D t htd hbij⟩
  have hpair (a b : Euclidean (n - 1)) :
      pairing g (F.curve w t).1 (D.frame t a) (D.frame t b) = ∑ i, a i * b i :=
    hD.1 t htd a b
  simpa only [Geo0701Specs.RadialData.shapeOperator, hpair] using hsym x y

private theorem precut_eventually {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {F : CurveFamily (Phase S)} {p : M} {v : UnitDirection g p} {t : ℝ}
    (ht : 0 < t) (hc : ENNReal.ofReal t < cutTime g F p v) :
    ∀ᶠ s in 𝓝 t, 0 < s ∧ ENNReal.ofReal s < cutTime g F p v := by
  exact Filter.Eventually.and (Ioi_mem_nhds ht)
    (ENNReal.continuous_ofReal.continuousAt (x := t) (Iio_mem_nhds hc))

theorem density_conditional (hmin : Specs.Geo0701.PrecutSegment.precut_minimizingType.{u})
    (hshape : Geo0701Specs.RadialHessian.shapeType.{u}) (hden : Geo0701Specs.RadialDeterminant.densityType.{u})
    (hzero : Geo0701Specs.ShapeAsymptotics.nearZeroType.{u}) : Geo0701Specs.C0401.densityType.{u} := by
  intro n M _ _ S g C hC R hR F hF p v D hD t ht hcut
  let w : Phase S := ⟨p, v.val⟩
  let detA := fun s => LinearMap.det (D.A s).toLinearMap
  have htd : t ∈ timeDomain F p v := (hmin g C hC F hF p v ht hcut).2.1
  have h0 : 0 ∈ timeDomain F p v := (hF w).1
  have hlimit : Tendsto (fun s => detA s / s ^ (n - 1)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    (hzero h0 D).2.2.2
  have hpositive : ∀ s : ℝ, 0 < s → ENNReal.ofReal s < cutTime g F p v →
      0 < detA s := by
    intro s hs hsc
    have hnear : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < detA a / a ^ (n - 1) :=
      hlimit (Ioi_mem_nhds zero_lt_one)
    have hlt : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < s := nhdsWithin_le_nhds (Iio_mem_nhds hs)
    have hevent : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a < s ∧
        0 < detA a / a ^ (n - 1) := Filter.Eventually.and self_mem_nhdsWithin (hlt.and hnear)
    obtain ⟨a, ha, has, hquot⟩ := hevent.exists
    have hda : 0 < detA a := (div_pos_iff_of_pos_right (pow_pos ha _)).mp hquot
    have hsubcut (b : ℝ) (hb : b ≤ s) : ENNReal.ofReal b < cutTime g F p v :=
      (ENNReal.ofReal_le_ofReal hb).trans_lt hsc
    have hdom : Icc a s ⊆ timeDomain F p v :=
      fun b hb => (hmin g C hC F hF p v (ha.trans_le hb.1) (hsubcut b hb.2)).2.1
    have hcont : ContinuousOn detA (Icc a s) :=
      ContinuousLinearMap.continuous_det.comp_continuousOn
        (fun b hb => (D.derivatives b (hdom hb)).1.continuousAt.continuousWithinAt)
    by_contra! hbad
    obtain ⟨b, hb, hbzero⟩ := intermediate_value_Icc' has.le hcont
      (show (0 : ℝ) ∈ Icc (detA s) (detA a) from ⟨hbad, hda.le⟩)
    have hbij := (hshape g C hC R hR F hF p v D hD b (ha.trans_le hb.1)
      (hsubcut b hb.2)).1
    have hunit := (LinearEquiv.ofBijective (D.A b).toLinearMap hbij).isUnit_det'
    exact hunit.ne_zero hbzero
  have hpos := hpositive t ht hcut
  have hval : radialDensity g F p v t = detA t :=
    (hden g C hC R hR F hF p v D hD t ht htd).trans (abs_of_pos hpos)
  obtain ⟨hbij, _, _, _, htrace⟩ := hshape g C hC R hR F hF p v D hD t ht hcut
  refine ⟨hval, hval.symm ▸ hpos, ?_, htrace.symm⟩
  apply (logarithmic_determinant_derivative D t htd hbij hpos).congr_of_eventuallyEq
  filter_upwards [precut_eventually ht hcut] with s hs
  rw [hden g C hC R hR F hF p v D hD s hs.1 (hmin g C hC F hF p v hs.1 hs.2).2.1,
    abs_of_pos (hpositive s hs.1 hs.2)]

theorem angularMetric_conditional (hmin : Specs.Geo0701.PrecutSegment.precut_minimizingType.{u})
    (hshape : Geo0701Specs.RadialHessian.shapeType.{u}) (hang : Geo0701Specs.RadialDeterminant.angularType.{u}) :
    Geo0701Specs.C0401.angularMetricType.{u} := by
  intro n M _ _ S g C hC R hR F hF p v D hD t ht hcut
  let w : Phase S := ⟨p, v.val⟩
  let q := F.curve w
  let I := F.interval w
  have htd : t ∈ I.carrier := (hmin g C hC F hF p v ht hcut).2.1
  have hbij := (hshape g C hC R hR F hF p v D hD t ht hcut).1
  have he := (Geo0701.RadialData.initialFrame_orthonormal hF D hD).2
  have hangular (s : ℝ) (hs : s ∈ I.carrier)
      (h : fiberExponential F p (s • v.val) = (q s).1)
      (X : angularSpace g p v) (a : Euclidean (n - 1)) (ha : initialFrame hF D a = X.val) :
      angularDifferentialAlong g F p v s h X = D.frame s (D.A s a) := by
    obtain ⟨Z, hZ, hL⟩ := hang g C hC R hR F hF p v D hD s hs h a
    rwa [show Z = X from Subtype.ext (hZ.trans ha)] at hL
  obtain ⟨_, h⟩ := Geo0701.RadialData.radialIdentity hF p v t htd
  refine ⟨h, ?_⟩
  intro L X Y
  have hxmem : X.val ∈ (initialFrame hF D).range := he.symm ▸ X.property
  have hymem : Y.val ∈ (initialFrame hF D).range := he.symm ▸ Y.property
  obtain ⟨a, ha⟩ := hxmem
  obtain ⟨b, hb⟩ := hymem
  have hSA (x : Euclidean (n - 1)) : shapeOperator D t (D.A t x) = D.B t x := by
    change ((D.B t * Ring.inverse (D.A t)) * D.A t) x = _
    rw [Ring.inverse_mul_cancel_right (D.A t) (D.B t)
      (ContinuousLinearMap.isUnit_iff_bijective.mpr hbij)]
  obtain ⟨c, hc⟩ := hbij.2 (D.B t a)
  obtain ⟨Z, hZ, hLZ⟩ := hang g C hC R hR F hF p v D hD t htd h c
  refine ⟨D.A t a, Z, hangular t htd h X a ha, by simpa only [hSA, hc] using hLZ, ?_⟩
  have hwr := P202.Geometry.JacobiMatrix.wronskian S g C hC R hR I q
    (hF w).2.2.1 (hF w).1 D t htd a b
  have hpair (s : ℝ) (hs : s ∈ I.carrier) (x y : Euclidean (n - 1)) :
      pairing g (q s).1 (D.frame s x) (D.frame s y) = ∑ i, x i * y i :=
    hD.1 s hs x y
  simp only [hpair t htd] at hwr
  have hd (z : Euclidean (n - 1)) (i : Fin (n - 1)) :
      HasDerivAt (fun s => D.A s z i) (D.B t z i) t := by
    apply hasDerivAt_pi.mp _ i
    simpa only [map_zero, add_zero] using
      (D.derivatives t htd).1.clm_apply (hasDerivAt_const t z)
  have hprod := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hd a i).mul (hd b i))
  have hmetric : angularMetric g F p v t Z Y = ∑ i, D.B t a i * D.A t b i := by
    rw [Geo0701.RadialData.angularMetric_along g hF p v t htd h,
      hLZ, hangular t htd h Y b hb, hc, hpair t htd]
  have hderval : (∑ i, (D.B t a i * D.A t b i + D.A t a i * D.B t b i)) =
      2 * angularMetric g F p v t Z Y := by
    rw [hmetric, Finset.sum_add_distrib, hwr, two_mul]
  rw [← hderval]
  apply hprod.congr_of_eventuallyEq
  filter_upwards [I.isOpen.mem_nhds htd] with s hs
  obtain ⟨_, hsEq⟩ := Geo0701.RadialData.radialIdentity hF p v s hs
  rw [Geo0701.RadialData.angularMetric_along g hF p v s hs hsEq,
    hangular s hs hsEq X a ha, hangular s hs hsEq Y b hb, hpair s hs]
  rfl

end Geo0701.C0401

universe v8_closure_d8145869c8066641_u0
theorem _root_.«Geo0701».«C0401».«angularMetric» : _root_.«Geo0701Specs».«C0401».«angularMetricType».{v8_closure_d8145869c8066641_u0} :=
  @_root_.«Geo0701».«C0401».«angularMetric_conditional».{v8_closure_d8145869c8066641_u0} (@_root_.«Geo0701».«PrecutSegment».«precut_minimizing».{v8_closure_d8145869c8066641_u0}) (@_root_.«Geo0701».«RadialHessian».«shape».{v8_closure_d8145869c8066641_u0}) (@_root_.«Geo0701».«RadialDeterminant».«angular».{v8_closure_d8145869c8066641_u0})
theorem _root_.«Geo0701».«C0401».«completeCutTime» : _root_.«Geo0701Specs».«C0401».«completeCutTimeType».{v8_closure_d8145869c8066641_u0} :=
  @_root_.«Geo0701».«C0401».«completeCutTime_conditional».{v8_closure_d8145869c8066641_u0} (@_root_.«Geo0701».«PrecutSegment».«cutTime_eq_of_complete».{v8_closure_d8145869c8066641_u0})
theorem _root_.«Geo0701».«C0401».«density» : _root_.«Geo0701Specs».«C0401».«densityType».{v8_closure_d8145869c8066641_u0} :=
  @_root_.«Geo0701».«C0401».«density_conditional».{v8_closure_d8145869c8066641_u0} (@_root_.«Geo0701».«PrecutSegment».«precut_minimizing».{v8_closure_d8145869c8066641_u0}) (@_root_.«Geo0701».«RadialHessian».«shape».{v8_closure_d8145869c8066641_u0}) (@_root_.«Geo0701».«RadialDeterminant».«density».{v8_closure_d8145869c8066641_u0}) (@_root_.«Geo0701».«ShapeAsymptotics».«nearZero».{v8_closure_d8145869c8066641_u0})
theorem _root_.«Geo0701».«C0401».«nearZero» : _root_.«Geo0701Specs».«C0401».«nearZeroType».{v8_closure_d8145869c8066641_u0} :=
  @_root_.«Geo0701».«C0401».«nearZero_conditional».{v8_closure_d8145869c8066641_u0} (@_root_.«Geo0701».«ShapeAsymptotics».«nearZero».{v8_closure_d8145869c8066641_u0})
theorem _root_.«Geo0701».«C0401».«normalSystem» : _root_.«Geo0701Specs».«C0401».«normalSystemType».{v8_closure_d8145869c8066641_u0} :=
  @_root_.«Geo0701».«C0401».«normalSystem_conditional».{v8_closure_d8145869c8066641_u0} (@_root_.«Geo0701».«NormalJacobiSystem».«normal_frame_exists».{v8_closure_d8145869c8066641_u0})
theorem _root_.«Geo0701».«C0401».«riccati» : _root_.«Geo0701Specs».«C0401».«riccatiType».{v8_closure_d8145869c8066641_u0} :=
  @_root_.«Geo0701».«C0401».«riccati_conditional».{v8_closure_d8145869c8066641_u0} (@_root_.«Geo0701».«PrecutSegment».«precut_minimizing».{v8_closure_d8145869c8066641_u0}) (@_root_.«Geo0701».«RadialHessian».«shape».{v8_closure_d8145869c8066641_u0})
theorem _root_.«Geo0701».«C0401».«shape» : _root_.«Geo0701Specs».«C0401».«shapeType».{v8_closure_d8145869c8066641_u0} :=
  @_root_.«Geo0701».«C0401».«shape_conditional».{v8_closure_d8145869c8066641_u0} (@_root_.«Geo0701».«RadialHessian».«shape».{v8_closure_d8145869c8066641_u0})
theorem _root_.«Geo0701».«C0401».«systemInFrame» : _root_.«Geo0701Specs».«C0401».«systemInFrameType».{v8_closure_d8145869c8066641_u0} :=
  @_root_.«Geo0701».«C0401».«systemInFrame_conditional».{v8_closure_d8145869c8066641_u0} (@_root_.«Geo0701».«NormalJacobiSystem».«exists_in_frame».{v8_closure_d8145869c8066641_u0})
