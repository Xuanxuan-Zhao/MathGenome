import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RoundPoleCharts
import MathGenome.Internal.RiemannianGeometry01.Geo0701.FullPoleRays
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0402
import MathGenome.Internal.RiemannianGeometry01.Geo0701.TracePolarRigidity
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PolarIsometry
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelIdentities
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelRadius

set_option autoImplicit false

namespace Geo0701.RoundPoleCharts

open Filter Set
open scoped ENNReal Topology
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CurvatureData P202.CompletenessData P202.CompleteExponentialData
  P202.CutTimeData P202.CutPolarData P202.ExponentialData P202.PolarComparisonData
  P202.PolarIntegrationData P202.RicciData P202.SpaceFormData P202.ModelPolarData
open P202.Geometry.CompleteExponentialMinimizers
open P202.Geometry
open _root_.Specs.Geo0701.FullPoleRays _root_.Specs.Geo0701.LocalScalar
  _root_.Specs.Geo0701.LocalScalarCalculus _root_.Specs.Geo0701.PolarIsometry
  _root_.Specs.Geo0701.RoundPoleCharts

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem laplacian_sum_of_constant (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) {f h : M → ℝ} {x : M} {b : ℝ}
    (hf : SmoothAt (S := S) f x) (hsum : ∀ y, f y + h y = b) :
    laplacianValue g C f x + laplacianValue g C h x = 0 := by
  obtain ⟨v, hv⟩ := LocalScalarCalculus.exists_representative_at hf
  let w : GlobalSmooth S := algebraMap ℝ (GlobalSmooth S) b - v
  have hw : w.val =ᶠ[𝓝 x] h := by
    filter_upwards [hv] with y hy
    change b - v.val y = h y
    rw [hy, ← hsum y, add_sub_cancel_left]
  have hgrad (y : M) :
      (P202.ScalarData.gradient g w).val y = (-1 : ℝ) • (P202.ScalarData.gradient g v).val y := by
    apply (P202.ScalarData.musical g y).injective
    ext z
    simp only [map_smul, LinearMap.smul_apply, ScalarCalculus.musical_apply,
      ScalarCalculus.gradient_pairing, neg_one_smul]
    rw [ConnectionForms.scalarDerivative_representative _ w y EventuallyEq.rfl,
      ConnectionForms.scalarDerivative_representative _ v y EventuallyEq.rfl]
    simp only [w, map_sub, AlgHom.commutes]
    rw [Algebra.algebraMap_eq_smul_one, map_smul,
      ScalarCalculus.PointDerivationCalculus.point_one _ z, smul_zero, zero_sub]
  have hderiv : pointDerivative C (P202.ScalarData.gradient g w).val x =
      (-1 : ℝ) • pointDerivative C (P202.ScalarData.gradient g v).val x := by
    apply LinearMap.ext
    intro z
    let V := P202.ScalarData.gradient g v
    have he : ∀ᶠ y in 𝓝 x, (P202.ScalarData.gradient g w).val y = ((-1 : ℝ) • V).val y :=
      Eventually.of_forall fun y => (hgrad y).trans (ConnectionForms.section_smul_apply _ _ _).symm
    calc
      _ = ConnectionForms.pointDerivative C ((-1 : ℝ) • V).val x z :=
        DFunLike.congr_fun (ConnectionForms.pointDerivative_congr (tangentBundle S) C _ _ x
          ⟨P202.ScalarData.gradient g w, Eventually.of_forall (fun _ => rfl)⟩ he) z
      _ = (-1 : ℝ) • ConnectionForms.pointDerivative C V.val x z :=
        ConnectionForms.pointDerivative_smul_section (tangentBundle S) C V (-1) x z
      _ = _ := rfl
  rw [(LocalScalarCalculus.representative_calculus g C _ x v hv).2.2.2.2,
    (LocalScalarCalculus.representative_calculus g C _ x w hw).2.2.2.2]
  unfold P202.ScalarData.laplacian P202.ScalarData.divergence
  rw [hderiv, map_smul, neg_one_smul, add_neg_cancel]

variable [ConnectedSpace M]

private theorem radial_laplacian_le
    (g : RiemannianMetric S) (hn : 2 ≤ n) (hc : LengthMetricComplete g)
    (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
    {k b : ℝ} (hb : 0 < b) (hradius : _root_.Specs.Geo0701.ModelFunctions.bValue k = ENNReal.ofReal b)
    (hRic : RicciLowerBound g R k) {p q : M} (hp : PoleRays g F p q b)
    (v : UnitDirection g p) {t : ℝ} (ht : t ∈ Ioo 0 b) :
    laplacianValue g C (lengthDistance g p) (fiberExponential F p (t • v.val)) ≤
      ((n - 1 : ℕ) : ℝ) * _root_.Specs.Geo0701.ModelFunctions.comparisonCotangentValue k t := by
  have hlt := (ENNReal.ofReal_lt_ofReal_iff hb).mpr ht.2
  have hltModel : ENNReal.ofReal t < _root_.Specs.Geo0701.ModelFunctions.bValue k := by
    rwa [hradius]
  have hmodel := (ModelFunctions.mem_comparisonInterval k t).mpr ⟨ht.1, hltModel⟩
  have hcut : ENNReal.ofReal t < Geo0701Specs.RadialData.cutTime g F p v := by
    rw [C0401.completeCutTime g hc C hC F hF p v, (hp.1 v).2.2]
    exact hlt
  let γ := F.curve ⟨p, v.val⟩
  let I := F.interval ⟨p, v.val⟩
  have h0 : 0 ∈ I.carrier := (hF ⟨p, v.val⟩).1
  have htI : t ∈ I.carrier :=
    (PrecutSegment.precut_minimizing g C hC F hF p v ht.1 hcut).2.1
  have hnorm : tangentNorm g (γ 0).1 (γ 0).2 = 1 := by
    change tangentNorm g (F.curve ⟨p, v.val⟩ 0).1 (F.curve ⟨p, v.val⟩ 0).2 = 1
    rw [(hF ⟨p, v.val⟩).2.1]
    exact v.property
  have hRic' (s : ℝ) (hs : s ∈ Icc 0 t) :
      ((n - 1 : ℕ) : ℝ) * k ≤ ricci R (γ s).1 (γ s).2 (γ s).2 := by
    have hunit : pairing g (γ s).1 (γ s).2 (γ s).2 = 1 := by
      rw [← P202.Geometry.SmoothMetrics.tangentNorm_sq,
        P202.Geometry.GeodesicIVP.speed_is_constant g C hC I γ
          (hF ⟨p, v.val⟩).2.2.1 (I.ordConnected.out h0 htI hs) h0, hnorm, one_pow]
    simpa only [hunit, mul_one] using hRic (γ s).1 (γ s).2
  rw [(RadialData.radialIdentity hF p v t htI).2]
  exact (C0402.radialComparison hn g C hC R hR F hF p v k t hmodel hcut).2.2 hRic'

private theorem spherical_ball_complement {a : ℝ} {A : EuclideanModel (n + 1)}
    {B : SphericalModel n a A} (hB : _root_.Specs.Geo0701.ModelRadius.SphericalDistances B)
    {o o' : Sphere n a} (hant : o'.val = -o.val) :
    metricBall B.metric o (Real.pi * a) = ({o'} : Set (Sphere n a))ᶜ := by
  ext x
  obtain ⟨_, hle, heq⟩ := (hB.2 o).1 x
  change modelDistance B.metric o x < Real.pi * a ↔ x ≠ o'
  rw [lt_iff_le_and_ne]
  refine ⟨fun hx hxo => hx.2 (heq.mpr (hxo ▸ hant)), fun hx => ⟨hle, ?_⟩⟩
  exact fun hd => hx (Subtype.ext ((heq.mp hd).trans hant.symm))

theorem round_pole_charts : round_pole_chartsType.{u} := by
  intro n M _ _ S g hn hc C hC R hR F hF p q k hk hRic a b hpq hsum
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hk)
  have hb : 0 < b := mul_pos Real.pi_pos ha
  obtain ⟨hradius, A, B, hB, _, hdist, _⟩ := (ModelRadius.models n hn).2.1 k hk
  obtain ⟨hp, hq⟩ := FullPoleRays.full_pole_rays S g (by omega) hc C hC R hR F hF p q b hb hpq hsum
  have hupper {p' q' : M} (hP : PoleRays g F p' q' b) {x : M}
      (hx : x ∈ (({p'} : Set M) ∪ {q'})ᶜ) :
      laplacianValue g C (lengthDistance g p') x ≤
        ((n - 1 : ℕ) : ℝ) * _root_.Specs.Geo0701.ModelFunctions.comparisonCotangentValue k
          (lengthDistance g p' x) := by
    obtain ⟨⟨t, v⟩, ht, rfl⟩ := hP.2.2.2.2.2.1.surjOn hx
    have hmin : lengthDistance g p' (fiberExponential F p' (t • v.val)) = t := by
      have hm : t ∈ minimizingTimes g F p' v := by
        rw [(hP.1 v).2.1]
        exact ⟨ht.1.1.le, ht.1.2.le⟩
      exact hm.2
    change laplacianValue g C (lengthDistance g p') (fiberExponential F p' (t • v.val)) ≤
      _ * _root_.Specs.Geo0701.ModelFunctions.comparisonCotangentValue k
        (lengthDistance g p' (fiberExponential F p' (t • v.val)))
    rw [hmin]
    exact radial_laplacian_le g hn hc C hC R hR F hF hb hradius hRic hP v ht.1
  have hequal (x : M) (hxp : x ≠ p) (hxq : x ≠ q) :
      let ct := _root_.Specs.Geo0701.ModelFunctions.comparisonCotangentValue k
      laplacianValue g C (lengthDistance g p) x = ((n - 1 : ℕ) : ℝ) * ct (lengthDistance g p x) ∧
      laplacianValue g C (lengthDistance g q) x = ((n - 1 : ℕ) : ℝ) * ct (lengthDistance g q x) := by
    dsimp only
    have hxpq : x ∈ (({p} : Set M) ∪ {q})ᶜ := by simp [hxp, hxq]
    have hxqp : x ∈ (({q} : Set M) ∪ {p})ᶜ := by simp [hxp, hxq]
    have hrp : 0 < lengthDistance g p x :=
      lt_of_le_of_ne (lengthDistance_nonneg g p x)
        (Ne.symm (fun he => hxp ((lengthDistance_eq_zero_iff g p x).mp he).symm))
    have hrpb : lengthDistance g p x < b := by
      change x ∈ {y | lengthDistance g p y < b}
      rw [hp.2.1]
      exact hxq
    have hltModel : ENNReal.ofReal (lengthDistance g p x) <
        _root_.Specs.Geo0701.ModelFunctions.bValue k := by
      rw [hradius]
      exact (ENNReal.ofReal_lt_ofReal_iff hb).mpr hrpb
    have hmodel := (ModelFunctions.mem_comparisonInterval k (lengthDistance g p x)).mpr
      ⟨hrp, hltModel⟩
    have hreal : (_root_.Specs.Geo0701.ModelFunctions.bValue k).toReal = b := by
      rw [hradius, ENNReal.toReal_ofReal hb.le]
    have hreflect := ModelIdentities.comparisonCotangent_reflect hk hmodel
    change _root_.Specs.Geo0701.ModelFunctions.comparisonCotangentValue k
      ((_root_.Specs.Geo0701.ModelFunctions.bValue k).toReal - lengthDistance g p x) =
        -_root_.Specs.Geo0701.ModelFunctions.comparisonCotangentValue k (lengthDistance g p x)
      at hreflect
    rw [hreal, ← hsum x, add_sub_cancel_left] at hreflect
    have hs := laplacian_sum_of_constant g C (hp.2.2.2.2.2.2 x hxpq) hsum
    have h₁ := hupper hp hxpq
    have h₂ := hupper hq hxqp
    rw [hreflect, mul_neg] at h₂ ⊢
    exact ⟨by linarith, by linarith⟩
  have hsource {p' q' : M} (hP : PoleRays g F p' q' b)
      (hLap : ∀ x ∈ (({p'} : Set M) ∪ {q'})ᶜ,
        laplacianValue g C (lengthDistance g p') x =
          ((n - 1 : ℕ) : ℝ) * _root_.Specs.Geo0701.ModelFunctions.comparisonCotangentValue k
            (lengthDistance g p' x)) : SourceBall g F p' b k := by
    have hcut (v : UnitDirection g p') : ENNReal.ofReal b ≤ cutTime g F p' v :=
      (hP.1 v).2.2.ge
    refine ⟨hcut, ?_⟩
    intro t v ht htb hv
    have hvnorm : tangentNorm g p' v = 1 := by
      unfold tangentNorm
      rw [hv, Real.sqrt_one]
    let v' : UnitDirection g p' := ⟨v, hvnorm⟩
    apply TracePolarRigidity.polar_metric g hn hc C hC R hR F hF p' k b hRic hb hradius.ge hcut
      ?_ v' t ht htb
    intro w s hs hsb
    have hw := hP.2.2.2.2.2.1.mapsTo (show (s, w) ∈ Ioo 0 b ×ˢ univ from ⟨⟨hs, hsb⟩, trivial⟩)
    have hm : s ∈ minimizingTimes g F p' w := by
      rw [(hP.1 w).2.1]
      exact ⟨hs.le, hsb.le⟩
    exact (hLap _ hw).trans (congrArg
      (fun d => ((n - 1 : ℕ) : ℝ) * _root_.Specs.Geo0701.ModelFunctions.comparisonCotangentValue k d)
      hm.2)
  have hsp : SourceBall g F p b k := hsource (p' := p) (q' := q) hp (fun x hx => by
    have hx' : x ≠ p ∧ x ≠ q := by
      simpa only [mem_compl_iff, mem_union, mem_singleton_iff, not_or] using hx
    exact (hequal x hx'.1 hx'.2).1)
  have hsq : SourceBall g F q b k := hsource (p' := q) (q' := p) hq (fun x hx => by
    have hx' : x ≠ q ∧ x ≠ p := by
      simpa only [mem_compl_iff, mem_union, mem_singleton_iff, not_or] using hx
    exact (hequal x hx'.2 hx'.1).2)
  obtain ⟨G, hG⟩ := P202.Geometry.ExponentialNormalCoordinates.family_exists B.manifold B.connection
  refine ⟨hp.2.1, hq.2.1, hequal, A, B, hB, G, hG, ?_⟩
  intro o
  obtain ⟨o', ho', _⟩ := (hdist.2 o).2
  have ho : o.val = -o'.val := by rw [ho', neg_neg]
  exact ⟨o', ho', spherical_ball_complement hdist ho', spherical_ball_complement hdist ho,
    PolarIsometry.spherical g hn hc C hC F hF p b k hb hk hradius.ge hsp A B hB G hG o,
    PolarIsometry.spherical g hn hc C hC F hF q b k hb hk hradius.ge hsq A B hB G hG o'⟩

end Geo0701.RoundPoleCharts
