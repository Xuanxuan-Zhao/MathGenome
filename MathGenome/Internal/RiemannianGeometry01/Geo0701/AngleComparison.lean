import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.AngleComparison
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ShiftedSupport
import MathGenome.Internal.RiemannianGeometry01.Geo0701.TriangleData
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LocalScalarCalculus

set_option autoImplicit false

noncomputable section

namespace Geo0701.AngleComparison

open Set SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.CurveData
  P202.CompleteExponentialData P202.SecondVariationData P202.MinimizingIndexData
open P202.Geometry
open Specs.Geo0701.AngleComparison Specs.Geo0701.TriangleData
open Specs.Geo0701.LocalScalar Specs.Geo0701.LocalScalarCalculus
open scoped ENNReal

universe u v

private theorem phase_at_start
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)} {x y : M} (s : Side g C x y) :
    s.phase 0 = ⟨x, s.initialVelocity⟩ :=
  Sigma.ext s.start_eq (eqRec_heq s.start_eq (s.phase 0).2).symm

private theorem deriv_le_of_contact {L f' d' : ℝ} {f d : ℝ → ℝ}
    (hL : 0 < L) (hf : HasDerivWithinAt f f' (Icc 0 L) 0)
    (hd : HasDerivWithinAt d d' (Icc 0 L) 0) (heq : f 0 = d 0)
    (horder : ∀ t ∈ Icc 0 L, d t ≤ f t) : d' ≤ f' := by
  have hmin : IsMinOn (fun t => f t - d t) (Icc 0 L) 0 := by
    intro t ht
    change f 0 - d 0 ≤ f t - d t
    rw [heq, sub_self]
    exact sub_nonneg.mpr (horder t ht)
  have htangent : L ∈ posTangentConeAt (Icc 0 L) (0 : ℝ) := by
    have hsegment : segment ℝ 0 L ⊆ Icc 0 L := by rw [segment_eq_Icc hL.le]
    simpa only [sub_zero] using sub_mem_posTangentConeAt_of_segment_subset hsegment
  have hnonneg := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg
    (hf.sub hd).hasFDerivWithinAt htangent
  have hproduct : 0 ≤ (f' - d') * L := by simpa [mul_comm] using hnonneg
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hproduct hL)

theorem angle_comparison : angle_comparisonType.{u, v} := by
  intro n m M N _ _ _ S Sbar g gbar k _ hc C Cbar hC R hR _ F hF hModel
    p x y pbar xbar ybar radial side radialBar sideBar haEq hLEq hOppEq hper
    ha hL haBar hLBar hDistance
  let a := radial.length
  let L := side.length
  -- The support runs from the opposite vertex to the angle vertex.
  let rev := radial.reverse
  have hrev : rev.length = a := CompleteExponentialMinimizers.lengthDistance_comm g p x
  have hdom : Icc 0 a ⊆ rev.domain.carrier := by
    rw [← hrev]
    exact rev.segment_subset
  let γ := CompleteExponentialMinimizers.geodesicRepresentative C rev.domain rev.phase
    rev.geodesic (a := 0) (b := a) ha.le hdom
  have h0 : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, ha.le⟩
  have haMem : a ∈ Icc 0 a := ⟨ha.le, le_rfl⟩
  have hγ0 : γ 0 = p := rev.start_eq
  have hγa : γ a = x := by
    change rev.point a = x
    rw [← hrev]
    exact rev.end_eq
  have hne : γ a ≠ γ 0 := by
    rw [hγa, hγ0]
    exact fun h => ha.ne' ((CompleteExponentialMinimizers.lengthDistance_eq_zero_iff g x p).mpr h)
  have hgeo : IsAffineGeodesicSegment C γ 0 a :=
    CutCriterion.affine_segment_of_geodesic C rev.domain rev.phase rev.geodesic ha hdom
  have htan (t : ℝ) (ht : t ∈ Icc 0 a) :
      segmentTangent S γ 0 a t = (rev.phase t).2 :=
    IndexLemma.segmentTangent_eq_phase C rev.domain rev.phase rev.geodesic ha hdom ht
  have hspeed (t : ℝ) (ht : t ∈ Icc 0 a) :
      tangentNorm g (rev.phase t).1 (rev.phase t).2 = 1 := by
    have hpos : 0 < rev.length := by rw [hrev]; exact ha
    have hmem : t ∈ Icc 0 rev.length := by rwa [hrev]
    exact rev.unit_speed hpos t hmem
  have hl : length g γ = a := by
    change (∫ t in 0..a, speed g γ t) = a
    rw [GeodesicCriticalityCorners.geodesic_piece_length_of_eqOn g C hC
      rev.domain rev.phase rev.geodesic ha hdom γ (fun _ _ => rfl),
      hspeed 0 h0, one_mul, sub_zero]
  have hmin : IsLengthMinimizing g γ := by
    intro l r η hη0 hη1
    have h := CompleteExponentialMinimizers.lengthDistance_le_length g η
    rw [hη0, hη1, hγ0, hγa] at h
    exact (hl.trans hrev.symm).le.trans h
  let ε := a / 2
  let rε : M → ℝ := fun z => ε + lengthDistance g (γ ε) z
  obtain ⟨⟨U, _, hU, hSmooth⟩, hUpper, hContact, _, hGrad⟩ :=
    Geo0701.ShiftedSupport.shifted_support S g hc C hC R hR F hF
      (show 0 < ε by dsimp [ε]; linarith) (show ε < a by dsimp [ε]; linarith)
      γ hne hgeo hmin (fun t ht => by rw [htan t ht]; exact hspeed t ht)
  change γ a ∈ U at hU
  have hphase : rev.phase a = ⟨x, -radial.initialVelocity⟩ := by
    change affineCurve S radial.phase (-1) a a = _
    have htime : (-1 : ℝ) * a + a = 0 := by ring
    have h := congrArg (fun z : Phase S => (⟨z.1, (-1 : ℝ) • z.2⟩ : Phase S))
      ((congrArg radial.phase htime).trans (phase_at_start radial))
    refine h.trans (Sigma.ext rfl (heq_of_eq ?_))
    exact neg_one_smul ℝ radial.initialVelocity
  have hGrad' : ∀ w : TangentSpace S x,
      differentialValue S rε x w = pairing g x (-radial.initialVelocity) w := by
    change ∀ w : TangentSpace S (γ a),
      differentialValue S rε (γ a) w = pairing g (γ a) (segmentTangent S γ 0 a a) w at hGrad
    rw [htan a haMem] at hGrad
    change ∀ w : TangentSpace S (rev.phase a).1,
      differentialValue S rε (rev.phase a).1 w = pairing g (rev.phase a).1 (rev.phase a).2 w at hGrad
    rwa [hphase] at hGrad
  have hstart : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hside0 : side.point 0 = x := side.start_eq
  have hbar0 : sideBar.point 0 = xbar := sideBar.start_eq
  have hbarL : sideBar.point sideBar.length = ybar := sideBar.end_eq
  have hsmooth : SmoothAt (S := S) rε (side.point 0) := hside0.symm ▸
    hSmooth x (hγa ▸ hU)
  have hf := Geo0701.LocalScalarCalculus.curve_first_derivative rε side.point (Icc 0 L) 0
    hsmooth (side.phase 0).2
    (ParallelTransport.hasVelocityWithinAt_mono
      (side.geodesic 0 (side.segment_subset hstart)).1 (subset_univ _))
  have hp := NormalMinimality.abs_pairing_le g x radial.initialVelocity side.initialVelocity
  rw [Geo0701.TriangleData.Side.initialVelocity_unit radial ha,
    Geo0701.TriangleData.Side.initialVelocity_unit side hL, mul_one, abs_le] at hp
  have hcoef : differentialValue S rε (side.phase 0).1 (side.phase 0).2 =
      -Real.cos (includedAngle radial side ha hL) := by
    rw [phase_at_start, hGrad', includedAngle, Real.cos_arccos hp.1 hp.2]
    simp only [pairing, LinearMap.BilinForm.neg_left]
  change HasDerivWithinAt (rε ∘ side.point)
    (differentialValue S rε (side.phase 0).1 (side.phase 0).2) (Icc 0 L) 0 at hf
  rw [hcoef] at hf
  let d := fun t => lengthDistance gbar pbar (sideBar.point t)
  have hperBar : ENNReal.ofReal ((radialBar.length + sideBar.length + d sideBar.length) / 2) <
      Specs.Geo0701.ModelFunctions.bValue k := by
    change ENNReal.ofReal ((radialBar.length + sideBar.length +
      lengthDistance gbar pbar (sideBar.point sideBar.length)) / 2) <
        P202.PolarIntegrationData.rho k
    rw [hbarL, ← haEq, ← hLEq, ← hOppEq]
    exact hper
  have hd := ((hModel pbar xbar ybar radialBar sideBar hLBar hperBar).2.2.2.2 haBar).1
  change HasDerivWithinAt d (-Real.cos (includedAngle radialBar sideBar haBar hLBar))
    (Icc 0 sideBar.length) 0 at hd
  rw [← hLEq] at hd
  have heq : (rε ∘ side.point) 0 = d 0 := by
    change rε (side.point 0) = lengthDistance gbar pbar (sideBar.point 0)
    rw [hside0, hbar0, ← hγa]
    rw [show rε (γ a) = a from hContact, show a = radialBar.length from haEq]
    exact CompleteExponentialMinimizers.lengthDistance_comm gbar xbar pbar
  -- The support and model distance agree at zero and are ordered on the right.
  have hdle := deriv_le_of_contact hL hf hd heq (fun t ht => by
    refine (hDistance t ht).trans ?_
    change lengthDistance g p (side.point t) ≤ rε (side.point t)
    rw [← hγ0]
    exact hUpper (side.point t))
  have hactual := Geo0701.TriangleData.includedAngle_mem radial side ha hL
  have hmodel := Geo0701.TriangleData.includedAngle_mem radialBar sideBar haBar hLBar
  exact (Real.strictAntiOn_cos.le_iff_ge hactual hmodel).mp (neg_le_neg_iff.mp hdle)

end Geo0701.AngleComparison
