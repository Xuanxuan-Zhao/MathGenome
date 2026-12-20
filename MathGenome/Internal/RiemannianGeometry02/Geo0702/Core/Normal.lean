import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Normal
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Geodesics
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0105
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0205
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0206
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConvexNormalNeighborhoods

set_option autoImplicit false

namespace Geo0702

open Set
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ExponentialData P202.ExponentialJacobiData P202.CurveConnectionData
open Specs.Geo0702.Core.Normal

universe u

noncomputable abbrev exponentialDifferential := @exponentialDifferentialValue

theorem exponential_smooth : ExponentialSmooth.{u} := by
  intro n M _ S g
  exact ⟨exponentialDomain_open (leviCivitaConnection g) _ (riemannianGeodesicFamily_spec g),
    Geo0701.C0106.smooth S _ _ (riemannianGeodesicFamily_spec g)⟩

theorem exponential_zero : ExponentialZero.{u} := by
  intro n M _ S g p
  have hF := riemannianGeodesicFamily_spec g
  obtain ⟨h₀, hp⟩ := Geo0701.C0106.zero_section S _ _ hF p
  exact ⟨h₀, hp, Geo0701.C0106.fiber_differential_zero S _ _ hF p hp⟩

theorem exponential_fiberStarShaped : ExponentialFiberStarShaped.{u} := by
  intro n M _ S g p v
  dsimp only
  intro hv t ht
  exact Geo0701.C0106.fiber_star_shaped S _ _ (riemannianGeodesicFamily_spec g) p v hv
    t ht.1 ht.2

theorem normalBall_exists : NormalBallExists.{u} := by
  intro n M _ S g p
  obtain ⟨E, hE⟩ := Geo0701.C0106.orthonormal_exists S g p
  obtain ⟨r, c, hc⟩ := Geo0701.C0106.normal_chart_exists S g _ (leviCivitaConnection_spec g)
    _ (riemannianGeodesicFamily_spec g) p E hE
  exact ⟨r, c.source, E, c, hE, hc, rfl⟩

theorem riemannianExponential_radial : RiemannianExponentialRadial.{u} := by
  intro n M _ S g p v t
  exact exponentialAt_radial (leviCivitaConnection g) _ (riemannianGeodesicFamily_spec g) p v t

theorem isAffineGeodesicOn_reparam : AffineGeodesicReparam.{u} :=
  Geo0701.C0105.affine_geodesic

theorem maximalGeodesic_reparam : MaximalAffineGeodesicReparam.{u} :=
  Geo0701.C0105.maximal_affine

theorem exponential_gauss : ExponentialGauss.{u} := by
  intro n M _ S g p v w
  let F := riemannianGeodesicFamily g
  let C := leviCivitaConnection g
  have hF := riemannianGeodesicFamily_spec g
  let e := selectedChart S p
  let d := selectedChart S (fiberExponential F p v.val)
  have hL := Geo0701.C0106.differential_eq_gauss S C F hF p v.val v.property
    e.val d.val e.property.1 d.property.1 e.property.2 d.property.2
  change pairing g (fiberExponential F p v.val)
    (fiberDifferential S F p v.val v.val) (fiberDifferential S F p v.val w) = _
  rw [hL]
  exact P202.Geometry.ConvexNormalNeighborhoods.gauss_normal.{u}.1 S g C
    (leviCivitaConnection_spec g) F hF p v.val v.property
    e.val e.property.1 e.property.2 d.val d.property.1 d.property.2 w

theorem radial_jacobiField : RadialJacobiField.{u} :=
  Geo0701.C0206.radialJacobiField

theorem exponentialDifferential_jacobi : ExponentialDifferentialJacobi.{u} := by
  intro n M _ S g R hR p v w
  let F := riemannianGeodesicFamily g
  let C := leviCivitaConnection g
  have hF := riemannianGeodesicFamily_spec g
  have hp : p = (F.curve ⟨p, v.val⟩ 0).1 :=
    (congrArg Sigma.fst (hF ⟨p, v.val⟩).2.1).symm
  obtain ⟨J, hJ, hzero, hjet, hformula, hunique⟩ :=
    radial_jacobiField S g C (leviCivitaConnection_spec g) R hR F hF p v.val w
  have h1 : 1 ∈ (F.interval ⟨p, v.val⟩).carrier := v.property
  -- Rewriting the scaled velocity also changes the codomain fiber.
  have hvelocity {x y : TangentSpace S p} (h : x = y) :
      HEq (fiberDifferential S F p x w) (fiberDifferential S F p y w) := by
    subst y
    rfl
  have htimeOne := hformula 1 h1
  rw [one_smul ℝ w] at htimeOne
  have hend := htimeOne.trans (hvelocity (one_smul ℝ v.val))
  exact ⟨hp, J, hJ, hzero, hjet, (eq_of_heq hend).symm, hunique⟩

theorem jacobi_initialValue : JacobiInitialValue.{u} :=
  Geo0701.C0205.exists_unique

theorem jacobi_geodesicVariation : JacobiGeodesicVariation.{u} :=
  Geo0701.C0205.variation_jacobi

theorem jacobi_variationRealization : JacobiVariationRealization.{u} :=
  Geo0701.C0205.realization

theorem jacobi_tangentialDecomposition : JacobiTangentialDecomposition.{u} :=
  Geo0701.C0205.decomposition

theorem jacobi_variationOnSegment : JacobiVariationOnSegment.{u} := by
  intro n M _ S g C hC R hR I q hq U hU V J hJ a b hab hsub hsegment
  have hvar := jacobi_geodesicVariation S g C hC R hR U hU q V J hJ
  -- Choose an open interval containing the segment in the overlap of the two domains.
  have hboth : Icc a b ⊆ U ∩ I.carrier := fun _ ht => ⟨hsegment ht, hsub ht⟩
  have hopen := hU.inter I.isOpen
  obtain ⟨εa, ha, hleft⟩ := Metric.isOpen_iff.mp hopen a (hboth ⟨le_rfl, hab.le⟩)
  obtain ⟨εb, hb, hright⟩ := Metric.isOpen_iff.mp hopen b (hboth ⟨hab.le, le_rfl⟩)
  have hcover : Icc a b ⊆ Ioo (a - εa) (b + εb) :=
    Icc_subset_Ioo (sub_lt_self a ha) (lt_add_of_pos_right b hb)
  let K : D13Unified.OpenTimeInterval :=
    { carrier := Ioo (a - εa) (b + εb)
      nonempty := ⟨a, hcover ⟨le_rfl, hab.le⟩⟩
      ordConnected := inferInstance
      isOpen := isOpen_Ioo }
  have hKU : K.carrier ⊆ U ∩ I.carrier := by
    intro t ht
    change a - εa < t ∧ t < b + εb at ht
    by_cases hta : t < a
    · apply hleft
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hta)]
      linarith [ht.1]
    by_cases hbt : b < t
    · apply hright
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hbt)]
      linarith [ht.2]
    exact hboth ⟨le_of_not_gt hta, le_of_not_gt hbt⟩
  have hqK : P202.GeodesicData.IsGeodesicOn S C K.carrier q :=
    fun t ht => hq t (hKU ht).2
  obtain ⟨D, hD⟩ := hvar
  have hJK : P202.JacobiData.IsJacobiField C R K.carrier q J :=
    ⟨D, fun t ht => hD t (hKU ht).1⟩
  exact GeodesicSegment.restrictJacobi hqK hab hcover hJK

end Geo0702
