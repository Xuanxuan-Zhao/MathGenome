import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.NormalJacobiSystem
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0105
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolarVolumeDensity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Geo0701.NormalJacobiSystem

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.CurvatureData P202.GeodesicData P202.LeviCivitaData
  P202.MetricData P202.CutTimeData P202.PolarVolumeData P202.JacobiMatrixData
  P202.ExponentialJacobiData
open P202.Geometry P202.Geometry.PolarVolumeDensity
open Geo0701Specs.NormalJacobiSystem
open Geo0701Specs.RadialData

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem radial_system (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
    (p : M) (v : UnitDirection g p) :
    ∃ D : NormalJacobiSystem C R F p v, ∀ t ∈ timeDomain F p v,
      ∀ w, (∃ x, D.frame t x = w) ↔
        pairing g (F.curve ⟨p, v.val⟩ t).1 w (F.curve ⟨p, v.val⟩ t).2 = 0 := by
  let z : Phase S := ⟨p, v.val⟩
  let I := F.interval z
  let q := F.curve z
  have h0 : 0 ∈ I.carrier := (hF z).1
  have hq : IsGeodesicOn S C I.carrier q := (hF z).2.2.1
  have hnorm0 : tangentNorm g (q 0).1 (q 0).2 = 1 := by
    change tangentNorm g (F.curve z 0).1 (F.curve z 0).2 = 1
    rw [(hF z).2.1]
    exact v.property
  apply JacobiMatrix.normal_construction S g C hC R hR I q hq h0
  intro t ht
  rw [← SmoothMetrics.tangentNorm_sq, C0105.constant_speed S g C hC I q hq t ht 0 h0, hnorm0]
  norm_num

private theorem orthonormal_reframe {C : Connection (tangentBundle S)}
    {R : CurvatureTensor S} {I : D13Unified.OpenTimeInterval} {q : ℝ → Phase S}
    (g : RiemannianMetric S) (hC : IsLeviCivita g C)
    (h0 : 0 ∈ I.carrier) (D : JacobiSystem S C R I q (n - 1))
    (hD : ∀ t ∈ I.carrier, ∀ w,
      (∃ x, D.frame t x = w) ↔ pairing g (q t).1 w (q t).2 = 0)
    (Q : Euclidean (n - 1) ≃ₗ[ℝ] Euclidean (n - 1))
    (hQ : ∀ x y, pairing g (q 0).1 (D.frame 0 (Q x)) (D.frame 0 (Q y)) =
      ∑ i, x i * y i) :
    IsOrthonormalNormalFrame g (reframeSystem D Q) := by
  constructor
  · intro t ht x y
    change pairing g (q t).1 (D.frame t (Q x)) (D.frame t (Q y)) = _
    rw [frame_pairing_constant g hC D h0 t ht]
    exact hQ x y
  · intro t ht w
    rw [← hD t ht w]
    change (∃ x, D.frame t (Q x) = w) ↔ ∃ x, D.frame t x = w
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨Q x, hx⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := Q.surjective x
      exact ⟨y, hx⟩

theorem normal_frame_exists : normal_frame_existsType.{u} := by
  intro n M _ S g C hC R hR F hF p v
  obtain ⟨D, hD⟩ := radial_system g C hC R hR F hF p v
  have h0 := (hF ⟨p, v.val⟩).1
  let q := F.curve ⟨p, v.val⟩
  let B := (pairing g (q 0).1).compl₁₂ (D.frame 0) (D.frame 0)
  have hs (x y : Euclidean (n - 1)) : B x y = B y x :=
    g.symmetric (q 0).1 (D.frame 0 x) (D.frame 0 y)
  have hp (x : Euclidean (n - 1)) (hx : x ≠ 0) : 0 < B x x := by
    apply g.positive
    intro he
    exact hx (D.frame_injective 0 h0 (he.trans (D.frame 0).map_zero.symm))
  obtain ⟨Q, hQ⟩ := orthonormal_coordinates (n - 1) B hs hp
  exact ⟨reframeSystem D Q, orthonormal_reframe g hC h0 D hD Q hQ⟩

private theorem system_with_initial_frame
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
    (p : M) (v : UnitDirection g p)
    (e : Euclidean (n - 1) →ₗ[ℝ] TangentSpace S (F.curve ⟨p, v.val⟩ 0).1)
    (he : ∀ x y, pairing g (F.curve ⟨p, v.val⟩ 0).1 (e x) (e y) = ∑ i, x i * y i)
    (hn : ∀ x, pairing g (F.curve ⟨p, v.val⟩ 0).1 (e x) (F.curve ⟨p, v.val⟩ 0).2 = 0) :
    ∃ D : NormalJacobiSystem C R F p v, IsOrthonormalNormalFrame g D ∧ D.frame 0 = e := by
  obtain ⟨D, hD⟩ := radial_system g C hC R hR F hF p v
  have h0 := (hF ⟨p, v.val⟩).1
  let E := LinearEquiv.ofInjective (D.frame 0) (D.frame_injective 0 h0)
  let Q' := E.symm.toLinearMap.comp (e.codRestrict _ (fun x => (hD 0 h0 (e x)).mpr (hn x)))
  have hQ' (x : Euclidean (n - 1)) : D.frame 0 (Q' x) = e x :=
    LinearEquiv.ofInjective_symm_apply (D.frame 0) (h := D.frame_injective 0 h0) _
  have hei : Function.Injective e := by
    intro x y hxy
    have hzero : e (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hsum := he (x - y) (x - y)
    rw [hzero, map_zero] at hsum
    apply sub_eq_zero.mp
    funext i
    have hi : (x - y) i * (x - y) i ≤ ∑ j, (x - y) j * (x - y) j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg ((x - y) j)) (Finset.mem_univ i)
    rw [← hsum] at hi
    change (x - y) i = 0
    exact mul_self_eq_zero.mp (le_antisymm hi (mul_self_nonneg _))
  have hQi : Function.Injective Q' := by
    intro x y hxy
    apply hei
    rw [← hQ' x, ← hQ' y, hxy]
  let Q := LinearEquiv.ofBijective Q' ⟨hQi, (LinearMap.injective_iff_surjective (f := Q')).mp hQi⟩
  have hQ (x : Euclidean (n - 1)) : D.frame 0 (Q x) = e x := hQ' x
  refine ⟨reframeSystem D Q, orthonormal_reframe g hC h0 D hD Q ?_, ?_⟩
  · intro x y
    rw [hQ, hQ, he]
  · exact LinearMap.ext hQ

theorem exists_with_initial_frame : exists_with_initial_frameType.{u} := by
  intro n M _ S g C hC R hR F hF p v e he hrange
  let z : Phase S := ⟨p, v.val⟩
  let E := initialIdentification S C F hF p v.val
  have hpair (w : Phase S) (hw : w = z) (x y : TangentSpace S p) :
      pairing g w.1 (castTangent S (congrArg Sigma.fst hw).symm x)
        (castTangent S (congrArg Sigma.fst hw).symm y) = pairing g p x y := by
    subst w
    rfl
  have hvel (w : Phase S) (hw : w = z) :
      castTangent S (congrArg Sigma.fst hw).symm v.val = w.2 := by
    subst w
    rfl
  let e' := E.toLinearMap.comp e
  obtain ⟨D, hD, hDe⟩ := system_with_initial_frame g C hC R hR F hF p v e' (by
    intro x y
    exact (hpair _ (hF z).2.1 (e x) (e y)).trans (he x y)) (by
    intro x
    change pairing g (F.curve z 0).1 (E (e x)) (F.curve z 0).2 = 0
    rw [← hvel _ (hF z).2.1]
    have hx : e x ∈ angularSpace g p v := hrange ▸ LinearMap.mem_range_self e x
    exact (hpair _ (hF z).2.1 _ _).trans hx)
  refine ⟨D, hD, ?_⟩
  apply LinearMap.ext
  intro x
  change E.symm (D.frame 0 x) = e x
  rw [hDe]
  exact E.symm_apply_apply (e x)

theorem exists_in_frame : exists_in_frameType.{u} := by
  intro n M _ S g C hC R hR F hF p v q I e hp he hn
  let z : Phase S := ⟨p, v.val⟩
  have h0 : 0 ∈ I := (hF z).1
  have hq : IsGeodesicOn S C I q := (hF z).2.2.1
  obtain ⟨D, hD, hDe⟩ := system_with_initial_frame g C hC R hR F hF p v (e 0)
    (he 0 h0) (fun x => (hn 0 h0 (e 0 x)).mp ⟨x, rfl⟩)
  refine ⟨D, hD, ?_⟩
  intro t ht
  apply LinearMap.ext
  intro x
  obtain ⟨f, _, _, hu⟩ := JacobiIVP.global_parallel_ivp C (F.interval z) q hq 0 h0 (e 0 x)
  exact (hu (fun s => D.frame s x) (congrFun (congrArg DFunLike.coe hDe) x)
    (D.frame_parallel x) t ht).trans (hu (fun s => e s x) rfl (hp x) t ht).symm

theorem frame_compatibility : frame_compatibilityType.{u} :=
  P202.Geometry.PolarVolumeDensity.frame_compatibility

theorem operator_unique : operator_uniqueType.{u} := by
  intro n M _ S g C hC R hR F hF p v D E hD hE he
  let z : Phase S := ⟨p, v.val⟩
  have h0 := (hF z).1
  obtain ⟨Q, _, hQ⟩ := frame_compatibility S g C hC R hR (F.interval z) (F.curve z)
    (hF z).2.2.1 h0 D E hD hE
  have hsame (x : Euclidean (n - 1)) : Q x = x := by
    apply D.frame_injective 0 h0
    rw [← (hQ 0 h0).1 x]
    apply (initialIdentification S C F hF p v.val).symm.injective
    exact congrFun (congrArg DFunLike.coe he.symm) x
  intro t ht
  apply ContinuousLinearMap.ext
  intro x
  simpa only [hsame] using (hQ t ht).2.1 x

end Geo0701.NormalJacobiSystem
