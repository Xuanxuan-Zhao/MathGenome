import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.SideSupports
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0403
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LocalScalarCalculus
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelIdentities
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.MyersDiameterCompact

set_option autoImplicit false
noncomputable section

namespace Geo0701.SideSupports

open Set Filter
open scoped ENNReal Topology ContDiff
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.CurveData P202.ConnectionData P202.LeviCivitaData
  P202.GeodesicData P202.CompleteExponentialData P202.DistanceData
  P202.SecondVariationData P202.MinimizingIndexData
open P202.Geometry
open CompleteExponentialMinimizers
open Specs.Geo0701.LocalScalar Specs.Geo0701.LocalScalarCalculus
open Geo0701.ModelFunctions
open Geo0701.ModelIdentities

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem comparisonInterval_open (k : ℝ) : IsOpen (comparisonInterval k) := by
  have he : comparisonInterval k =
      {s : ℝ | 0 < s} ∩ ENNReal.ofReal ⁻¹' Iio (b k) := by
    ext s
    exact Geo0701.ModelFunctions.mem_comparisonInterval k s
  rw [he]
  exact isOpen_Ioi.inter (isOpen_Iio.preimage ENNReal.continuous_ofReal)

omit [ConnectedSpace M] in
private theorem phase_comp_smooth
    (C : Connection (tangentBundle S)) (I : D13Unified.OpenTimeInterval)
    (q : ℝ → Phase S) (hq : IsGeodesicOn S C I.carrier q)
    {f : M → ℝ} {t : ℝ} (ht : t ∈ I.carrier) (hf : SmoothAt (S := S) f (q t).1) :
    ContDiffAt ℝ ∞ (fun s => f (q s).1) t := by
  have hc := GeodesicCriticalityCorners.geodesic_position_smoothCurveOn C I q hq
    (Subset.rfl : I.carrier ⊆ I.carrier)
  have hct := (hc.1 t ht).continuousAt (I.isOpen.mem_nhds ht)
  obtain ⟨e, he, hp, x, hx, hxt, heq⟩ := hc.2 t ht
  obtain ⟨U, hU, hpU, φ, hφ, hrep⟩ :=
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hf).2 e he hp
  have hcomp := (hφ.contDiffAt (hU.mem_nhds (hxt ▸ hpU : x t ∈ U))).comp t hx
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hrep.comp_tendsto hct, (nhdsWithin_eq_nhds.mpr (I.isOpen.mem_nhds ht)) ▸ heq]
    with s hs hs'
  exact hs.symm.trans (congrArg φ hs')

private theorem side_distance
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    {L : ℝ} (hL : 0 < L) (σ : PiecewiseC1Curve S 0 L)
    (hσ : IsAffineGeodesicSegment C σ 0 L) (hmin : IsLengthMinimizing g σ)
    (hunit : ∀ t ∈ Icc 0 L, tangentNorm g (σ t) (segmentTangent S σ 0 L t) = 1)
    (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S)
    (hdom : Icc 0 L ⊆ I.carrier) (hq : IsGeodesicOn S C I.carrier q)
    (heq : EqOn q (fun t => ⟨σ t, segmentTangent S σ 0 L t⟩) (Icc 0 L))
    {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    lengthDistance g (σ a) (σ b) = |b - a| := by
  have htotal : lengthDistance g (σ 0) (σ L) = L := by
    have hlen := Geo0701.GeodesicSegments.piecewise_length g C hC σ hL hσ 0
      (left_mem_Icc.mpr hL.le)
    rw [hunit 0 (left_mem_Icc.mpr hL.le), mul_one, sub_zero] at hlen
    refine (Eq.trans ?_ hlen)
    refine le_antisymm (lengthDistance_le_length g σ) ?_
    apply le_csInf
    · exact ⟨length g σ, 0, L, σ, rfl, rfl, rfl⟩
    · rintro _ ⟨l, r, c, hl, hr, rfl⟩
      exact hmin c hl hr
  have hle {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) (hst : s ≤ t) :
      lengthDistance g (σ s) (σ t) ≤ t - s := by
    rcases hst.eq_or_lt with rfl | hst
    · rw [lengthDistance_self, sub_self]
    have hsub := I.ordConnected.out (hdom hs) (hdom ht)
    have hseg := CutCriterion.affine_segment_of_geodesic C I q hq hst hsub
    obtain ⟨c, hc⟩ := Geo0701.GeodesicSegments.piecewise_representative C _ hst hseg
    have hca : IsAffineGeodesicSegment C c s t := by simpa only [hc] using hseg
    have hnorm : tangentNorm g (q s).1 (q s).2 = 1 :=
      (congrArg (fun z : Phase S => tangentNorm g z.1 z.2) (heq hs)).trans (hunit s hs)
    have hlen := Geo0701.GeodesicSegments.piecewise_length g C hC c hst hca s
      (left_mem_Icc.mpr hst.le)
    change length g c =
      (t - s) * tangentNorm g (c.toFun s) (segmentTangent S c.toFun s t s) at hlen
    rw [hc, IndexLemma.segmentTangent_eq_phase C I q hq hst hsub (left_mem_Icc.mpr hst.le),
      hnorm, mul_one] at hlen
    have hd := lengthDistance_le_length g c
    change lengthDistance g (c.toFun s) (c.toFun t) ≤ length g c at hd
    rw [hc, hlen] at hd
    simpa only [heq hs, heq ht] using hd
  have hordered {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) (hst : s ≤ t) :
      lengthDistance g (σ s) (σ t) = t - s := by
    refine le_antisymm (hle hs ht hst) ?_
    have hleft := hle (left_mem_Icc.mpr hL.le) hs hs.1
    have hright := hle ht (right_mem_Icc.mpr hL.le) ht.2
    have htri₁ := lengthDistance_triangle g (σ 0) (σ s) (σ L)
    have htri₂ := lengthDistance_triangle g (σ s) (σ t) (σ L)
    linarith
  rcases le_total a b with hab | hba
  · rw [hordered ha hb hab, abs_of_nonneg (sub_nonneg.mpr hab)]
  · rw [lengthDistance_comm, hordered hb ha hba, abs_of_nonpos (sub_nonpos.mpr hba)]
    ring

private theorem transformed_second (k : ℝ) {f : ℝ → ℝ} {t a d : ℝ}
    (hsm : ContDiffAt ℝ ∞ f t) (h₁ : HasDerivAt f a t)
    (h₂ : HasDerivAt (deriv f) d t) :
    deriv (deriv (m k ∘ f)) t =
      deriv (ModelFunctions.s k) (f t) * a ^ 2 + ModelFunctions.s k (f t) * d := by
  have hd := ((hasDerivAt_s k (f t)).comp t h₁).mul h₂
  rw [h₁.deriv] at hd
  change HasDerivAt (fun s => ModelFunctions.s k (f s) * deriv f s) _ t at hd
  have he : deriv (m k ∘ f) =ᶠ[𝓝 t] fun s => ModelFunctions.s k (f s) * deriv f s := by
    have hfOne : ContDiffAt ℝ 1 f t := hsm.of_le (by simp)
    filter_upwards [hfOne.eventually (by simp)] with s hs
    exact ((hasDerivAt_m k (f s)).comp s
      (hs.differentiableAt (by simp)).hasDerivAt).deriv
  rw [he.deriv_eq, hd.deriv, ← (hasDerivAt_s k (f t)).deriv]
  simp only [Function.comp_apply]
  ring

theorem side_supports : Specs.Geo0701.SideSupports.side_supportsType.{u} := by
  intro n M _ _ hn S g hcomplete C hC R hR F hF k hsec p L hL σ hσ hmin hunit hrange
  dsimp only
  let u := fun s => m k (lengthDistance g p (σ s))
  change ContinuousOn u (Icc 0 L) ∧ _
  have hdist : Continuous (lengthDistance g p) :=
    (lengthDistance_continuous g).comp (continuous_const.prodMk continuous_id)
  refine ⟨(contDiff_m k).continuous.comp_continuousOn
    (hdist.comp_continuousOn σ.continuousOn), ?_⟩
  intro t ht η hη
  have hLpos : 0 < L := hL.1
  have ht' : t ∈ Icc 0 L := Ioo_subset_Icc_self ht
  have hnear : Icc (0 : ℝ) L ∈ 𝓝 t :=
    mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
  obtain ⟨I, q, hdom, hq, heq⟩ :=
    (Geo0701.GeodesicSegments.affine_iff_extension C σ hLpos).mp hσ
  let c := fun s => (q s).1
  have htrace (s : ℝ) (hs : s ∈ Icc 0 L) : c s = σ s := congrArg Sigma.fst (heq hs)
  let r := lengthDistance g p (c t)
  by_cases hrzero : r = 0
  · have hp : p = σ t := (lengthDistance_eq_zero_iff g _ _).mp
      (by simpa only [r, htrace t ht'] using hrzero)
    let f : ℝ → ℝ := fun s => s - t
    let h := m k ∘ f
    have hf : ContDiff ℝ ∞ f := contDiff_id.sub contDiff_const
    have h₁ (s : ℝ) : HasDerivAt f 1 s := by simpa [f] using (hasDerivAt_id s).sub_const t
    have h₂ : HasDerivAt (deriv f) 0 t := by
      have he : deriv f = fun _ => 1 := funext fun s => (h₁ s).deriv
      rw [he]
      exact hasDerivAt_const t 1
    have hsec' := transformed_second k hf.contDiffAt (h₁ t) h₂
    have hu : u =ᶠ[𝓝 t] h := by
      filter_upwards [hnear] with s hs
      change m k (lengthDistance g p (σ s)) = m k (s - t)
      rw [hp, side_distance g C hC hLpos σ hσ hmin hunit I q hdom hq heq ht' hs]
      rcases le_total 0 (s - t) with hs | hs
      · rw [abs_of_nonneg hs]
      · rw [abs_of_nonpos hs, even_m]
    refine ⟨h, ⟨univ, isOpen_univ, mem_univ t, ((contDiff_m k).comp hf).contDiffOn⟩,
      hu.eq_of_nhds.symm,
      hu.mono (fun _ hs => hs.le), ?_⟩
    change deriv (deriv (m k ∘ f)) t + k * m k (f t) ≤ 1 + η
    rw [hsec']
    simp only [f, sub_self, deriv_s_zero, one_pow, mul_one, mul_zero, add_zero, m_zero]
    linarith
  have hrpos : 0 < r := lt_of_le_of_ne (lengthDistance_nonneg g p (c t)) (Ne.symm hrzero)
  have hrI : r ∈ comparisonInterval k :=
    (Geo0701.ModelFunctions.mem_comparisonInterval k r).mpr
      ⟨hrpos, by
        change ENNReal.ofReal (lengthDistance g p (c t)) < b k
        rw [htrace t ht']
        exact hrange t ht'⟩
  have hp : p ≠ c t := by
    intro he
    apply hrzero
    change lengthDistance g p (c t) = 0
    rw [← he, lengthDistance_self]
  obtain ⟨γ, hγ0, hγr, hγ, hγmin, hγunit⟩ :=
    MyersDiameterCompact.unit_minimizer g C hC hcomplete p (c t) hp
  let z : Phase S := q t
  let X : TangentSpace S (γ r) := hγr.symm ▸ z.2
  let α := pairing g (γ r) (segmentTangent S γ 0 r r) X
  have hnorm : pairing g z.1 z.2 z.2 = 1 := by
    have hspeed := (congrArg (fun w : Phase S => tangentNorm g w.1 w.2)
      (heq ht')).trans (hunit t ht')
    change tangentNorm g z.1 z.2 = 1 at hspeed
    rw [← SmoothMetrics.tangentNorm_sq, hspeed, one_pow]
  let B := fun ε : ℝ =>
    deriv (ModelFunctions.s k) r * α ^ 2 +
      ModelFunctions.s k r * comparisonCotangent k (r - ε) * (1 - α ^ 2) + k * m k r
  have hcot := (hasDerivAt_comparisonCotangent hrI).continuousAt
  have hB : ContinuousAt B 0 := by
    have hsub : ContinuousAt (fun ε : ℝ => r - ε) 0 := continuousAt_const.sub continuousAt_id
    have hc' : ContinuousAt (fun ε : ℝ => comparisonCotangent k (r - ε)) 0 :=
      (show ContinuousAt (comparisonCotangent k) (r - 0) by simpa using hcot).comp hsub
    exact (continuousAt_const.add ((continuousAt_const.mul hc').mul continuousAt_const)).add
      continuousAt_const
  have hB0 : B 0 = 1 := by
    have hode := (hasDerivAt_deriv_m_one_sub k r).unique (hasDerivAt_deriv_m k r)
    have hquot : ModelFunctions.s k r * comparisonCotangent k r = deriv (ModelFunctions.s k) r := by
      rw [(hasDerivAt_s k r).deriv]
      change ModelFunctions.s k r * (companion k r / ModelFunctions.s k r) = companion k r
      field_simp [(s_pos hrI).ne']
    dsimp only [B]
    rw [sub_zero, hquot, ← hode]
    ring
  have hBnear : ∀ᶠ ε in 𝓝 (0 : ℝ), B ε < 1 + η :=
    hB.preimage_mem_nhds (isOpen_Iio.mem_nhds (show B 0 < 1 + η by rw [hB0]; linarith))
  obtain ⟨δ, hδ, hδB⟩ := Metric.eventually_nhds_iff.mp hBnear
  let ε := min δ r / 2
  have hε : 0 < ε := half_pos (lt_min hδ hrpos)
  have hεr : ε < r := (half_lt_self (lt_min hδ hrpos)).trans_le (min_le_right _ _)
  have hεB : B ε < 1 + η := hδB (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]
    exact (half_lt_self (lt_min hδ hrpos)).trans_le (min_le_left _ _))
  let f : M → ℝ := fun y => ε + lengthDistance g (γ ε) y
  obtain ⟨hsmooth, hsupp, htouch, _, hd, hH⟩ :=
    Geo0701.C0403.shifted_support_comparison S g hcomplete C hC R hR F hF hε hεr γ
      (fun he => hp (hγ0.symm.trans (he.symm.trans hγr))) hγ hγmin hγunit
  obtain ⟨U, hU, hxU, hsm⟩ := hsmooth
  have hbound (w : Phase S) (hw : γ r = w.1) :
      differentialValue S f w.1 w.2 =
        pairing g (γ r) (segmentTangent S γ 0 r r) (hw.symm ▸ w.2) ∧
      hessianValue g C f w.1 w.2 w.2 ≤ comparisonCotangent k (r - ε) *
        (pairing g w.1 w.2 w.2 - (differentialValue S f w.1 w.2)^2) := by
    rcases w with ⟨y, v⟩
    dsimp only at hw ⊢
    subst y
    exact ⟨hd v, hH k hrI hsec v⟩
  obtain ⟨halpha, hhess⟩ := hbound z hγr
  change differentialValue S f z.1 z.2 = α at halpha
  rw [halpha, hnorm] at hhess
  let J := I.carrier ∩ c ⁻¹' U
  have hcont : ContinuousOn c I.carrier :=
    fun s hs => (hq s hs).1.1.mono (subset_univ _)
  have hJ : IsOpen J := isOpen_iff_mem_nhds.mpr fun s hs =>
    inter_mem (I.isOpen.mem_nhds hs.1)
      (((hcont s hs.1).continuousAt (I.isOpen.mem_nhds hs.1)).preimage_mem_nhds
        (hU.mem_nhds hs.2))
  have htJ : t ∈ J := by
    refine ⟨hdom ht', ?_⟩
    change c t ∈ U
    rwa [← hγr]
  have hqJ : IsGeodesicOn S C J q := fun s hs => hq s hs.1
  have hsmJ : ∀ s ∈ J, SmoothAt (S := S) f (c s) := fun s hs => hsm _ hs.2
  let v := f ∘ c
  let h := m k ∘ v
  have hv : ContDiffAt ℝ ∞ v t := phase_comp_smooth C I q hq htJ.1 (hsmJ t htJ)
  obtain ⟨hv₁, hv₂⟩ :=
    Geo0701.LocalScalarCalculus.geodesic_derivatives g C hC.2 f J q hJ hqJ hsmJ t htJ
  change HasDerivAt v (differentialValue S f z.1 z.2) t at hv₁
  change HasDerivAt (deriv v) (hessianValue g C f z.1 z.2 z.2) t at hv₂
  rw [halpha] at hv₁
  have hvr : v t = r := by
    change f (c t) = r
    rw [← hγr]
    exact htouch
  have hhSmooth : ContDiffOn ℝ ∞ h J := by
    intro s hs
    exact ((contDiff_m k).contDiffAt.comp s
      (phase_comp_smooth C I q hq hs.1 (hsmJ s hs))).contDiffWithinAt
  refine ⟨h, ⟨J, hJ, htJ, hhSmooth⟩, ?_, ?_, ?_⟩
  · change m k (v t) = m k (lengthDistance g p (σ t))
    rw [hvr]
    change m k (lengthDistance g p (c t)) = m k (lengthDistance g p (σ t))
    rw [htrace t ht']
  · have hvrange : ∀ᶠ s in 𝓝 t, v s ∈ comparisonInterval k :=
      hv.continuousAt.preimage_mem_nhds
        ((comparisonInterval_open k).mem_nhds (hvr.symm ▸ hrI))
    filter_upwards [hnear, hvrange] with s hs hvs
    have hvle : lengthDistance g p (σ s) ≤ v s := by
      have hh := hsupp (c s)
      change lengthDistance g (γ 0) (c s) ≤ v s at hh
      rwa [hγ0, htrace s hs] at hh
    have hvI := (Geo0701.ModelFunctions.mem_comparisonInterval k _).mp hvs
    exact (strictMonoOn_m k).monotoneOn
      ⟨lengthDistance_nonneg g _ _, hrange s hs⟩ ⟨hvI.1.le, hvI.2⟩ hvle
  · have hsecond := transformed_second k hv hv₁ hv₂
    change deriv (deriv (m k ∘ v)) t + k * m k (v t) ≤ 1 + η
    rw [hsecond, hvr]
    calc
      _ ≤ B ε := by
        dsimp only [B]
        rw [mul_assoc (ModelFunctions.s k r)]
        exact add_le_add (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hhess (s_pos hrI).le)) le_rfl
      _ ≤ 1 + η := hεB.le

end Geo0701.SideSupports
