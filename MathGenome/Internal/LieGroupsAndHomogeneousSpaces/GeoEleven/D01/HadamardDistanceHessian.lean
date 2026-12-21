import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.HadamardDistanceHessian
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.HadamardBasic
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0402
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

open Set Filter
open scoped ContDiff Manifold Topology ENNReal
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.MetricData P202.ExponentialData P202.GeodesicData
open P202.CompleteExponentialData
open P202.Geometry.SmoothMetrics (tangentNorm_sq tangentNorm_smul)
open P202.Geometry.ExponentialNormalCoordinates (radial_identity_at)
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs
open Specs.GeoEleven.GeodesicDefs Specs.GeoEleven.LeviCivitaBasic Specs.GeoEleven.GenomeMetrics
open Specs.GeoEleven.LengthDistance Specs.GeoEleven.NormalCoordinates
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Holonomy.PartnerData
open Specs.Geo0701.LocalScalar Specs.Geo0701.LocalScalarCalculus

namespace GeoEleven.HadamardDistanceHessian

open private transfer_maximal from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.GeodesicBasic
open private exp_compare from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.NormalCoordinates
open private scalarSmooth_iff from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GenomeAffine
open private comparisonGeodesic nonpositiveComparison from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.HadamardBasic

noncomputable section

set_option maxHeartbeats 1000000

private theorem second_half_sq {r : ℝ → ℝ} {t u b : ℝ}
    (hr : HasDerivAt r u t)
    (hnear : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ r s)
    (hbr : HasDerivAt (deriv r) b t) :
    HasDerivAt (deriv fun s => r s ^ 2 / 2) (u ^ 2 + r t * b) t := by
  have hh := hr.mul hbr
  rw [hr.deriv] at hh
  convert hh.congr_of_eventuallyEq (f₁ := deriv fun s => r s ^ 2 / 2) ?_ using 1
  · ring
  · filter_upwards [hnear] with s hs
    have h := (hs.hasDerivAt.pow 2).div_const 2
    rw [show deriv (fun s => r s ^ 2 / 2) s = _ from h.deriv]
    change _ = r s * deriv r s
    ring

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M}

local notation "TS" => SmoothManifolds.TangentData.TangentSpace
local notation "Phase" => P202.GeodesicData.Phase

private theorem hessian_on_ray (G : P202.MetricData.RiemannianMetric S) (D : Connection (tangentBundle S))
    (hD : P202.LeviCivitaData.IsLeviCivita G D)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S D F)
    (hall : ∀ w, (F.interval w).carrier = univ)
    (p : M) (f : M → ℝ) (hf : ∀ x, SmoothAt (S := S) f x)
    (hrad : ∀ v : TS S p, ∀ s : ℝ,
      f (F.curve ⟨p, v⟩ s).1 = s ^ 2 * pairing G p v v / 2)
    (v : TS S p) (t : ℝ) :
    hessianValue G D f (F.curve ⟨p, v⟩ t).1 (F.curve ⟨p, v⟩ t).2
      (F.curve ⟨p, v⟩ t).2 = pairing G p v v := by
  have hgeo : P202.GeodesicData.IsGeodesicOn S D univ (F.curve ⟨p, v⟩) :=
    hall _ ▸ (hF ⟨p, v⟩).2.2.1
  have hess := (Geo0701.LocalScalarCalculus.geodesic_derivatives G D hD.2 f univ
    (F.curve ⟨p, v⟩) isOpen_univ hgeo (fun s _ => hf _) t (mem_univ t)).2
  have he : (fun s => f (F.curve ⟨p, v⟩ s).1) =
      (fun s => s ^ 2 * pairing G p v v / 2) := funext (hrad v)
  rw [he] at hess
  have hder : deriv (fun s : ℝ => s ^ 2 * pairing G p v v / 2) =
      fun s => s * pairing G p v v := by
    funext s
    have h := (((hasDerivAt_id s).pow 2).mul_const (pairing G p v v)).div_const 2
    rw [show deriv (fun s : ℝ => s ^ 2 * pairing G p v v / 2) s = _ from h.deriv]
    dsimp
    ring
  rw [hder] at hess
  exact hess.unique (by simpa using (hasDerivAt_id t).mul_const (pairing G p v v))

private theorem square_hessian_at (G : P202.MetricData.RiemannianMetric S) (D : Connection (tangentBundle S))
    (hD : P202.LeviCivitaData.IsLeviCivita G D)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S D F)
    (hall : ∀ w, (F.interval w).carrier = univ)
    (r : M → ℝ) (f : M → ℝ) (hfdef : ∀ y, f y = (r y)^2 / 2)
    (hf : ∀ y, SmoothAt (S := S) f y)
    (U : Set M) (hU : IsOpen U) (hr : ∀ y ∈ U, SmoothAt (S := S) r y)
    (x : M) (hx : x ∈ U) (w : TS S x) :
    hessianValue G D f x w w =
      (differentialValue S r x w)^2 + r x * hessianValue G D r x w w := by
  let q := F.curve (⟨x, w⟩ : Phase S)
  let c : ℝ → M := fun s => (q s).1
  have hq0 : q 0 = ⟨x, w⟩ := (hF ⟨x, w⟩).2.1
  have hgeo : P202.GeodesicData.IsGeodesicOn S D univ q :=
    hall _ ▸ (hF ⟨x, w⟩).2.2.1
  have hc : Continuous c := continuous_iff_continuousAt.mpr fun s => by
    have hs := (hgeo s (mem_univ _)).1.1
    exact hs.continuousAt Filter.univ_mem
  let J := c ⁻¹' U
  have hJ : IsOpen J := hU.preimage hc
  have h0 : (0 : ℝ) ∈ J := by change (q 0).1 ∈ U; rwa [hq0]
  have hgeoJ : P202.GeodesicData.IsGeodesicOn S D J q :=
    fun s _ => hgeo s (mem_univ _)
  have hf'' := (Geo0701.LocalScalarCalculus.geodesic_derivatives G D hD.2 f J q hJ
    hgeoJ (fun s _ => hf _) 0 h0).2
  obtain ⟨hr', hr''⟩ := Geo0701.LocalScalarCalculus.geodesic_derivatives G D hD.2 r J q hJ
    hgeoJ (fun s hs => hr (c s) hs) 0 h0
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun s => r (q s).1) s := by
    filter_upwards [hJ.mem_nhds h0] with s hs
    exact (Geo0701.LocalScalarCalculus.geodesic_derivatives G D hD.2 r J q hJ
      hgeoJ (fun a ha => hr (c a) ha) s hs).1.differentiableAt
  have hfg : (fun s => f (q s).1) = fun s => (r (q s).1)^2 / 2 := funext fun s => hfdef _
  rw [hfg] at hf''
  have he := hf''.unique (second_half_sq hr' hnear hr'')
  rw [hq0] at he
  exact he

open Specs.GeoEleven.HadamardDistanceHessian

theorem distanceHessian : distanceHessianType := by
  intro E M _ _ _ _ _ _ _ _ _ _ g C hC R hR hK hc p
  let n := Module.finrank ℝ E
  obtain ⟨A⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) A
  obtain ⟨L, H, B, e, hL, hH, hB, hp, hLC, hcurv⟩ := GenomeCurvature.comparison A S hS
  obtain ⟨R', hR'⟩ := hcurv g C hC
  have hRR := hR'.unique R hR
  subst R'
  let G := e g
  let D := B C
  have hDeq : D = leviCivitaConnectionValue G := (hLC g C).mp hC
  have hD : P202.LeviCivitaData.IsLeviCivita G D :=
    hDeq.symm ▸ Geo0702.leviCivitaConnection_spec G
  have hT : P202.CurvatureData.RepresentsCurvature D (riemannianCurvatureValue G) :=
    hDeq.symm ▸ Geo0702.riemannianCurvature_spec G
  have hKG : P202.NonpositiveJacobiData.NonpositiveSectionalCurvature G
      (riemannianCurvatureValue G) :=
    nonpositiveComparison L g G R (riemannianCurvatureValue G) hR'.sectional hK
  have hcG := (LengthDistance.complete_iff hS L hL g G (hp g)).mp hc
  have hgeo := comparisonGeodesic A hS L H B hL hH hB C
  obtain ⟨F, hF⟩ := Geo0701.C0105.family_exists S D
  have hmax := transfer_maximal L C D hgeo F hF
  have hglobal := (Geo0701.C0301.hopfRinow S G D hD).1.mp hcG
  have hall (w : Phase S) : (F.interval w).carrier = univ := hglobal w _ _ (hF w)
  have hfull (v : TS S p) : (⟨p, v⟩ : Phase S) ∈ exponentialDomain F := by
    change 1 ∈ (F.interval ⟨p, v⟩).carrier
    simp [hall]
  obtain ⟨_, ⟨d, hd⟩, _, _⟩ := HadamardBasic.cartanHadamard g C hC R hR hK hc p
  let r := lengthDistance G p
  let f : M → ℝ := fun x => (r x)^2 / 2
  have hdist (x : M) : distanceDef g p x = r x :=
    LengthDistance.distance_agrees hS L hL g G (hp g) p x
  have hdexp (v : E) :
      d v = fiberExponential F p (L p ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm v)) := by
    rw [hd]
    exact (exp_compare L C F hmax p _).2 (hfull _)
  have hinj : Function.Injective (fiberExponential F p) := by
    intro v w h
    let K := (tangentSpaceCastModel 𝓘(ℝ, E) p).symm.toLinearEquiv.trans (L p)
    obtain ⟨a, rfl⟩ := K.surjective v
    obtain ⟨b, rfl⟩ := K.surjective w
    exact congrArg K (d.injective ((hdexp a).trans (h.trans (hdexp b).symm)))
  -- Injectivity identifies the minimizing initial vector with the exponential coordinate.
  have hnorm (v : TS S p) : r (fiberExponential F p v) = tangentNorm G p v := by
    obtain ⟨w, hw, hwn⟩ := Geo0701.C0301.minimizingInitialVectorExists
      G D hD hcG F hF p (fiberExponential F p v)
    rw [hinj hw] at hwn
    exact hwn.symm
  have hray (v : TS S p) (s : ℝ) :
      r (F.curve ⟨p, v⟩ s).1 = |s| * tangentNorm G p v := by
    have ht : s ∈ (F.interval ⟨p, v⟩).carrier := by simp [hall]
    rw [← (radial_identity_at D F hF p v s ht).2, hnorm, tangentNorm_smul]
  have hquad (v : TS S p) (s : ℝ) :
      f (F.curve ⟨p, v⟩ s).1 = s ^ 2 * pairing G p v v / 2 := by
    change r _ ^ 2 / 2 = _
    rw [hray, mul_pow, sq_abs, tangentNorm_sq]
  let K := (tangentSpaceCastModel 𝓘(ℝ, E) p).symm.toLinearEquiv.trans (L p)
  let P : E →L[ℝ] E →L[ℝ] ℝ :=
    ((pairing G p).comp K.toLinearMap K.toLinearMap).toContinuousBilinearMap
  have hP : ContDiff ℝ ∞ (fun v : E => P v v / 2) :=
    ((P.contDiff).clm_apply contDiff_id).div_const 2
  -- This expression is smooth even where the distance itself has a corner.
  have hf_eq : f = fun x => P (d.symm x) (d.symm x) / 2 := by
    funext x
    obtain ⟨v, rfl⟩ := d.surjective x
    change r (d v) ^ 2 / 2 = P (d.symm (d v)) (d.symm (d v)) / 2
    rw [d.symm_apply_apply, hdexp, hnorm, tangentNorm_sq]
    rfl
  have hfM : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f := by
    rw [hf_eq]
    exact hP.comp_contMDiff d.symm.contMDiff
  have hfS : ∀ x, SmoothAt (S := S) f x := (scalarSmooth_iff hS f).mp hfM
  have hcenter (w : TS S p) : hessianValue G D f p w w = pairing G p w w := by
    have hh := hessian_on_ray G D hD F hF hall p f hfS hquad w 0
    rw [(hF ⟨p, w⟩).2.1] at hh
    exact hh
  have hcomparison (u : P202.CutTimeData.UnitDirection G p) (t : ℝ)
      (ht : 0 < t) (hcut : ENNReal.ofReal t < Geo0701Specs.RadialData.cutTime G F p u) :
      let q := F.curve (⟨p, u.val⟩ : Phase S)
      ∀ w : TS S (q t).1,
        pairing G (q t).1 w w ≤ hessianValue G D f (q t).1 w w ∧
        (Module.finrank ℝ E ≤ 1 →
          hessianValue G D f (q t).1 w w = pairing G (q t).1 w w) := by
    intro q w
    have htime (s : ℝ) : s ∈ (F.interval ⟨p, u.val⟩).carrier := by simp [hall]
    have hTnorm : pairing G (q t).1 (q t).2 (q t).2 = 1 := by
      have hi : tangentNorm G (q 0).1 (q 0).2 = 1 :=
        (congrArg (fun z : Phase S => tangentNorm G z.1 z.2) (hF ⟨p, u.val⟩).2.1).trans u.property
      rw [← tangentNorm_sq, P202.Geometry.GeodesicIVP.speed_is_constant G D hD
        (F.interval ⟨p, u.val⟩) q (hF ⟨p, u.val⟩).2.2.1 (htime t) (htime 0), hi, one_pow]
    have hdim : Module.finrank ℝ E = n := rfl
    by_cases hn : 2 ≤ n
    · obtain ⟨_, U, _, _, hU, hxU, _, hrU, _, _⟩ :=
        Geo0701.PrecutGradient.precut_gradient G D hD F hF p u ht hcut
      have hsq := square_hessian_at G D hD F hF hall r f (fun _ => rfl) hfS
        U hU hrU (q t).1 hxU w
      have hmod : t ∈ Specs.Geo0701.ModelFunctions.comparisonIntervalValue 0 :=
        ⟨ht, fun h => (lt_irrefl 0 h).elim⟩
      have hcmp := (Geo0701.C0402.radialComparison hn G D hD _ hT F hF p u 0 t hmod hcut).2.1
        (fun s _ X hX => hKG (q s).1 X (q s).2 hX) w
      have hrq : r (q t).1 = t := by rw [hray, u.property, mul_one, abs_of_pos ht]
      rw [hsq, hrq]
      change Specs.Geo0701.ModelFunctions.comparisonCotangentValue 0 t *
        (pairing G (q t).1 w w - (differentialValue S r (q t).1 w)^2) ≤
        hessianValue G D r (q t).1 w w at hcmp
      simp [Specs.Geo0701.ModelFunctions.comparisonCotangentValue,
        P202.ConstantCurvaturePolarData.c, P202.ConstantCurvaturePolarData.s] at hcmp
      rw [inv_mul_eq_div] at hcmp
      refine ⟨?_, ?_⟩
      · have hh := (div_le_iff₀ ht).mp hcmp
        linarith only [hh]
      · omega
    · -- The unit radial velocity spans the evaluation fiber in this case.
      obtain ⟨hfinite, hnd⟩ := SmoothManifolds.tangent_dimension S (q t).1
      let : FiniteDimensional ℝ (TS S (q t).1) := hfinite
      change Module.finrank ℝ (TS S (q t).1) = n at hnd
      have hne : (q t).2 ≠ 0 := by
        intro hz
        simp [hz] at hTnorm
      have hpos : 0 < Module.finrank ℝ (TS S (q t).1) :=
        (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := TS S (q t).1)).mpr
          ⟨(q t).2, hne⟩
      have hone : Module.finrank ℝ (TS S (q t).1) = 1 := by omega
      obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one hone hne w
      have hh := hessian_on_ray G D hD F hF hall p f hfS hquad u.val t
      have hu : pairing G p u.val u.val = 1 := by rw [← tangentNorm_sq, u.property, one_pow]
      change hessianValue G D f (q t).1 (q t).2 (q t).2 = _ at hh
      have he : hessianValue G D f (q t).1 (a • (q t).2) (a • (q t).2) =
          pairing G (q t).1 (a • (q t).2) (a • (q t).2) := by
        simp only [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hh, hu, hTnorm]
      exact ⟨he.ge, fun _ => he⟩
  have hoff (x : M) (hx : x ≠ p) (w : TS S x) :
      pairing G x w w ≤ hessianValue G D f x w w ∧
        (Module.finrank ℝ E ≤ 1 → hessianValue G D f x w w = pairing G x w w) := by
    have ht : 0 < r x := lt_of_le_of_ne (P202.Geometry.CompleteExponentialMinimizers.lengthDistance_nonneg G p x)
      (fun h => hx ((P202.Geometry.CompleteExponentialMinimizers.lengthDistance_eq_zero_iff G p x).mp h.symm |>.symm))
    obtain ⟨v, hv, hvnorm⟩ := Geo0701.C0301.minimizingInitialVectorExists G D hD hcG F hF p x
    let u : P202.CutTimeData.UnitDirection G p := ⟨(r x)⁻¹ • v, by
      rw [tangentNorm_smul, abs_of_pos (inv_pos.mpr ht), hvnorm, inv_mul_cancel₀ ht.ne']⟩
    let q := F.curve (⟨p, u.val⟩ : Phase S)
    have hscale : r x • u.val = v := by
      change r x • ((r x)⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    have htime (s : ℝ) : s ∈ (F.interval ⟨p, u.val⟩).carrier := by simp [hall]
    have hqx : (q (r x)).1 = x := by
      rw [← (radial_identity_at D F hF p u.val (r x) (htime _)).2, hscale, hv]
    have hcut : ENNReal.ofReal (r x) < Geo0701Specs.RadialData.cutTime G F p u := by
      -- The whole positive unit ray realizes distance, including at a later time.
      apply (Geo0701.PrecutSegment.before_cut_iff G F p u ht).mpr
      refine ⟨r x + 1, ⟨by linarith, htime _, ?_⟩, by linarith⟩
      change r (q (r x + 1)).1 = _
      rw [hray, u.property, mul_one, abs_of_pos (by linarith)]
    have hh := hcomparison u (r x) ht hcut
    change (∀ w : TS S (q (r x)).1, _) at hh
    rw [hqx] at hh
    exact hh w
  change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => (distanceDef g p x)^2 / 2) ∧ _
  simp_rw [hdist]
  refine ⟨hfM, ?_⟩
  intro γ V J hJ hγ t ht
  let q : ℝ → Phase S := fun s => ⟨γ s, L (γ s) (V s)⟩
  have hq := (hgeo γ V J hJ).mp hγ
  let z := hessianValue G D f (γ t) (L (γ t) (V t)) (L (γ t) (V t))
  have hz : HasDerivAt (deriv (fun s => f (γ s))) z t :=
    (Geo0701.LocalScalarCalculus.geodesic_derivatives G D hD.2 f J q hJ hq
      (fun s _ => hfS _) t ht).2
  refine ⟨z, hz, ?_⟩
  rw [show g.inner (γ t) (V t) (V t) =
    pairing G (γ t) (L (γ t) (V t)) (L (γ t) (V t)) from (hp g _ _ _).symm]
  by_cases h : γ t = p
  · have hcenterAt (x : M) (hx : x = p) (v : TS S x) :
        hessianValue G D f x v v = pairing G x v v := by
      subst x
      exact hcenter v
    have he : z = _ := hcenterAt (γ t) h (L (γ t) (V t))
    exact ⟨he.ge, fun _ => he⟩
  · simpa [z, h] using hoff (γ t) h (L (γ t) (V t))

end
end GeoEleven.HadamardDistanceHessian
