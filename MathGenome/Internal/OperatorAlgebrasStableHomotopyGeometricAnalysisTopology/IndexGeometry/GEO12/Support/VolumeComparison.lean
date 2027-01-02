import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.VolumeComparison
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0511
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0105
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open scoped ENNReal Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData P202.MetricData P202.ConnectionData
  P202.LeviCivitaData P202.GeodesicData P202.CompletenessData P202.CurvatureData
  P202.ExponentialData P202.ExponentialJacobiData P202.CompleteExponentialData P202.CutTimeData
  P202.CutPolarData P202.PolarVolumeData P202.PolarIntegrationData
  P202.PolarComparisonData P202.BishopGromovData P202.ConstantCurvaturePolarData
  P202.Geometry P202.Geometry.PolarVolumeDensity P202.Geometry.PolarVolumeIntegration
  Set Filter MeasureTheory
namespace IndexGeometry.GEO12.VolumeComparison
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {M : Type} [TopologicalSpace M] [ConnectedSpace M]

omit [ConnectedSpace M] in
private lemma lineDensity {S : SmoothManifold 1 .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
    (p : M) (hf : FullExponentialAt F p) (tv : ℝ × UnitDirection g p)
    (ht : tv ∈ polarDomain g F p) : P202.PolarVolumeData.radialDensity g F p tv = 1 := by
  let w := tv.1 • tv.2.val
  let E := selectedCoordinates S p
  have hw : w ≠ 0 := by
    have hn : tangentNorm g p w = tv.1 := by
      rw [show w = _ from rfl, SmoothMetrics.tangentNorm_smul, tv.2.property,
        abs_of_pos ht.1, mul_one]
    intro he
    rw [he, SmoothMetrics.tangentNorm_zero] at hn
    exact ht.1.ne hn
  have hex : ∃ a : ℝ, fiberBasis p E 0 = a • w := by
    have he : E w 0 ≠ 0 := by
      intro h
      apply hw
      apply E.injective
      ext i
      rw [map_zero, Subsingleton.elim i 0]
      exact h
    refine ⟨E (fiberBasis p E 0) 0 / E w 0, E.injective ?_⟩
    ext i
    rw [map_smul, Pi.smul_apply, smul_eq_mul, Subsingleton.elim i 0, div_mul_cancel₀ _ he]
  obtain ⟨a,ha⟩ := hex
  have hg := ConstantCurvaturePolar.gauss_selected g C hC F hF p w w (hf w)
  simp only [P202.PolarVolumeData.radialDensity, Nat.sub_self, pow_zero, one_mul, exponentialJacobian]
  apply (div_eq_one_iff_eq (fiberVolume_pos g p E).ne').mpr
  rw [fiberVolume, tuple_density_gram, tuple_density_gram, Matrix.det_fin_one,
    Matrix.det_fin_one, Matrix.of_apply, Matrix.of_apply]
  change Real.sqrt (pairing g _ (fiberDifferential S F p w (fiberBasis p E 0))
    (fiberDifferential S F p w (fiberBasis p E 0))) = Real.sqrt (pairing g p (fiberBasis p E 0) _)
  simp only [ha, map_smul, LinearMap.smul_apply, hg]

private lemma pointBall {S : SmoothManifold 0 .euclidean M} (g : RiemannianMetric S)
    (p : M) (r : ℝ) (hr : 0 < r) : ballVolume g p r = 1 := by
  let : T2Space M := S.topologicalManifold.hausdorff
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨c,hc,hp⟩ := selectedChart S p
  have hs : c.source = {p} := by
    ext q
    exact ⟨fun h => c.injOn h hp (Subtype.ext (Subsingleton.elim _ _)),
      fun h => (mem_singleton_iff.mp h).symm ▸ hp⟩
  have hu : c.source = univ := IsClopen.eq_univ
    ⟨hs.symm ▸ isClosed_singleton, c.open_source⟩ ⟨p,hp⟩
  have : Subsingleton M := ⟨fun x y => by
    apply c.injOn (show x ∈ c.source by simp [hu]) (show y ∈ c.source by simp [hu])
    exact Subtype.ext (Subsingleton.elim _ _)⟩
  have hb : metricBall g p r = c.source := by
    ext x
    rw [Subsingleton.elim x p, hu]
    simp [metricBall, CompleteExponentialMinimizers.lengthDistance_self, hr]
  let μ := P202.CutNullData.volume g
  let : μ.Regular := (volume_properties g).1
  let K := (tangentStructure S).fiberCoordinates
  have h := riemannianMeasure_chart_comap g μ (volume_properties g).2.2 K c hc
  have hw : (fun q : c.source => ENNReal.ofReal
      (SmoothManifolds.MetricVolumeData.densityCoefficient K c hc q
        (P202.VolumeData.density g q.val))) = 1 := by
    funext q
    rw [(RiemannianVolume.density_coordinates g K c hc q).1, Matrix.det_isEmpty]
    simp
  rw [hw, withDensity_one] at h
  let f := fun q : c.source => (c q.val).val
  have hf : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
  have hsur : f '' univ = univ := eq_univ_of_forall fun y =>
    ⟨⟨p,hp⟩,mem_univ _,Subsingleton.elim _ _⟩
  have he := congrArg (fun ν : Measure c.source => ν univ) h
  rw [Measure.comap_apply _ Subtype.val_injective
    (MeasurableEmbedding.subtype_coe c.open_source.measurableSet).measurableSet_image' _
    MeasurableSet.univ, image_univ, Subtype.range_coe,
    Measure.comap_apply f hf (fun s _ => (show (f '' s).Subsingleton from Set.subsingleton_of_subsingleton).measurableSet)
      _ MeasurableSet.univ, hsur] at he
  rw [ballVolume, hb, show P202.CutNullData.volume g = μ from rfl, he, volume_pi, Measure.pi_univ]
  simp

omit [ConnectedSpace M] in
private lemma lineMass {S : SmoothManifold 1 .euclidean M} (g : RiemannianMetric S)
    (p : M) : P202.PolarVolumeData.sphereMeasure g p univ = 2 := by
  obtain ⟨E,hE⟩ := ExponentialNormalCoordinates.orthonormal_coordinates_exist g p
  rw [sphere_cone g p E univ MeasurableSet.univ,
    PolarVolumeIntegration.fiberVolume_orthonormal g p E hE, mul_one, unitCone_univ,
    measure_sdiff_null (measure_singleton (0 : Euclidean 1))]
  have hball : {x : Euclidean 1 | tangentNorm g p (E.symm x) < 1} = Metric.ball 0 1 := by
    ext x
    simp [ExponentialNormalCoordinates.orthonormal_norm_formula g p E hE,
      Metric.mem_ball, dist_zero_right, Real.sqrt_sq_eq_abs, pi_norm_lt_iff]
  rw [hball, volume_pi_ball _ one_pos]
  simp [Real.volume_ball]

private lemma lineBall {S : SmoothManifold 1 .euclidean M} (g : RiemannianMetric S)
    (hc : LengthMetricComplete g)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
    (p : M) (r : ℝ) :
    ballVolume g p r = ∫⁻ v, min (ENNReal.ofReal r) (cutTime g F p v)
      ∂P202.PolarVolumeData.sphereMeasure g p := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : SecondCountableTopology M := S.topologicalManifold.secondCountable
  let μ := P202.CutNullData.volume g
  let : μ.Regular := (volume_properties g).1
  let σ := P202.PolarVolumeData.sphereMeasure g p
  let : IsFiniteMeasure σ := sphere_finite g p
  let D := polarDomain g F p
  let P := polarMap g F p
  let d := fun tv => ENNReal.ofReal (P202.PolarVolumeData.truncatedDensity g F p tv)
  have full := HopfRinow.full_exponential_of_geodesicallyComplete C
    ((HopfRinow.hopf_rinow S g C hC).1.mp hc) F hF p
  have hP : Measurable P := (PolarVolumeDensity.polarMap_continuous g C F hF p full).measurable
  have hmap : Measure.map P ((volume.prod σ).withDensity d) = μ := by
    unfold μ
    rw [← volume_regularDomain g one_pos hc C hC F hF p]
    apply polar_measure_of_local g one_pos hc C hC R hR F hF p μ
    intro y hy
    obtain ⟨w,E,c,U,_,hi,ho,hyU,hs,hl⟩ :=
      CutPolarDomain.regular_inverse_chart g one_pos hc C hC R hR F hF p y hy
    refine ⟨U,ho,hyU,fun z hz => (hs hz).1,?_⟩
    let f := fun x => fiberExponential F p (E.symm x)
    have hm : Measurable f :=
      (CompleteExponentialMinimizers.exponential_coordinates_continuous C F hF p full E).measurable
    let K := (tangentStructure S).fiberCoordinates
    have he : P = f ∘ (fun tv : ℝ × UnitDirection g p => tv.1 • E tv.2.val) := by
      funext tv
      simp [P, polarMap, f, ← map_smul]
    exact (local_polar_transport g one_pos p E P hP f hm he d U ho.measurableSet
      (chartDensityExtension g K c hi.1 U)
      (chartDensityExtension_measurable g K c hi.1 U ho.measurableSet)
      (polar_local_density_identity g C F hF p full w E c hi U (fun z hz => (hs hz).2)
        (CutPolarDomain.polar_bijection S g one_pos hc C hC R hR F hF p) hl)).trans
      (exponentialInverse_pushforward_density g C F hF p full w E c hi μ
        (volume_properties g).2.2 K U ho.measurableSet (fun z hz => (hs hz).2))
  let B := metricBall g p r
  have hb : MeasurableSet B := (metricBall_open g p r).measurableSet
  let A := D ∩ P ⁻¹' B
  have ha : MeasurableSet A :=
    (CutPolarDomain.polar_domain_open g one_pos hc C hC R hR F hF p (selectedCoordinates S p)).measurableSet.inter
      (hb.preimage hP)
  have he : (P ⁻¹' B).indicator d = A.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext tv
    by_cases h : tv ∈ D
    · have hd : d tv = 1 := by
        unfold d P202.PolarVolumeData.truncatedDensity
        rw [indicator_of_mem h, lineDensity g C hC F hF p full tv h, ENNReal.ofReal_one]
      by_cases hq : tv ∈ P ⁻¹' B
      · rw [indicator_of_mem hq, indicator_of_mem (show tv ∈ A from ⟨h,hq⟩), hd]
      · rw [indicator_of_notMem hq, indicator_of_notMem (show tv ∉ A from fun z => hq z.2)]
    · have hd : d tv = 0 := by
        unfold d P202.PolarVolumeData.truncatedDensity
        rw [indicator_of_notMem h, ENNReal.ofReal_zero]
      simp [A, h, hd]
  change μ B = _
  rw [← hmap, Measure.map_apply hP hb, withDensity_apply _ (hb.preimage hP),
    ← lintegral_indicator (hb.preimage hP), he,
    lintegral_prod_symm _ ((measurable_const.indicator ha).aemeasurable)]
  apply lintegral_congr
  intro v
  let b := min (ENNReal.ofReal r) (cutTime g F p v)
  have hfin : b ≠ ∞ := ne_of_lt (lt_of_le_of_lt (min_le_left _ _) ENNReal.ofReal_lt_top)
  have hs : (fun t => A.indicator (fun _ => (1 : ℝ≥0∞)) (t,v)) =
      (Ioo 0 b.toReal).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext t
    have hi : (t,v) ∈ A ↔ t ∈ Ioo 0 b.toReal := by
      constructor
      · rintro ⟨ht,hq⟩
        change lengthDistance g p (polarMap g F p (t,v)) < r at hq
        rw [polar_distance g one_pos hc C hC F hF p _ ht] at hq
        exact ⟨ht.1,(ENNReal.ofReal_lt_iff_lt_toReal ht.1.le hfin).mp
          (lt_min ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1.le).mpr hq) ht.2)⟩
      · intro ht
        have hh := (ENNReal.ofReal_lt_iff_lt_toReal ht.1.le hfin).mpr ht.2
        have hd : (t,v) ∈ D := ⟨ht.1,lt_of_lt_of_le hh (min_le_right _ _)⟩
        refine ⟨hd,?_⟩
        change lengthDistance g p (polarMap g F p (t,v)) < r
        rw [polar_distance g one_pos hc C hC F hF p _ hd]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1.le).mp
          (lt_of_lt_of_le hh (min_le_left _ _))
    simp only [indicator,hi]
  rw [hs, lintegral_indicator measurableSet_Ioo, setLIntegral_one, Real.volume_Ioo,
    sub_zero, ENNReal.ofReal_toReal hfin]

theorem relative : Specs.IndexGeometry.GEO12.VolumeComparison.relative := by
  intro n M _ _ S g hc C hC R hR k hk hRic
  have hf := ball_volume_finite S g hc
  match n with
  | 0 =>
    refine ⟨fun _ => 1, by omega, fun r hr => by simp, fun p => ⟨hf p, ?_, ?_⟩⟩
    · intro r hr t ht _
      simp [volumeRatio, pointBall g p r hr, pointBall g p t ht]
    · intro r hr
      simp [pointBall g p r hr]
  | 1 =>
    obtain ⟨F,hF⟩ := Geo0701.C0105.family_exists S C
    let V := fun r : ℝ => ENNReal.ofReal (2*r)
    have hv : ∀ r : ℝ, 0 < r → (V r).toReal = 2*r :=
      fun _ hr => ENNReal.toReal_ofReal (by positivity)
    refine ⟨V, by omega, fun r hr => ⟨by rw [hv r hr]; positivity,
      ENNReal.ofReal_lt_top, by simp, fun _ => hv r hr⟩, fun p => ⟨hf p, ?_, ?_⟩⟩
    · intro r hr t ht hrt
      change 0 < r at hr
      change 0 < t at ht
      rw [volumeRatio,volumeRatio,hv r hr,hv t ht,div_le_div_iff₀ (by positivity) (by positivity)]
      have h : ballVolume g p t * ENNReal.ofReal r ≤ ballVolume g p r * ENNReal.ofReal t := by
        rw [lineBall g hc C hC R hR F hF, lineBall g hc C hC R hR F hF,
          ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_mono
        intro v
        dsimp only
        rcases le_total (ENNReal.ofReal r) (cutTime g F p v) with h|h
        · rw [min_eq_left h, mul_comm (ENNReal.ofReal r)]
          exact mul_le_mul' (min_le_left _ _) le_rfl
        · rw [min_eq_right h]
          exact mul_le_mul' (min_le_right _ _) (ENNReal.ofReal_le_ofReal hrt)
      have h' := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (hf p r).ne ENNReal.ofReal_ne_top) h
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le,
        ENNReal.toReal_ofReal ht.le] at h'
      linarith
    · intro r hr
      have h : ballVolume g p r ≤ ENNReal.ofReal r * 2 := by
        rw [lineBall g hc C hC R hR F hF, ← lineMass g p, ← lintegral_const]
        exact lintegral_mono fun v => min_le_left _ _
      rw [hv r hr, mul_comm]
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le] using
        ENNReal.toReal_mono (by finiteness) h
  | n+2 =>
    have hn : 2 ≤ n+2 := by omega
    obtain ⟨V,hV,_⟩ := Geo0701.C0511.model_profiles _ hn k
    have hi : comparisonInterval k = Ioi 0 := by ext; simp [comparisonInterval, hk.not_gt]
    refine ⟨V,fun _ => hV,?_,?_⟩
    · intro r hr
      obtain ⟨_,hp,ht⟩ := Geo0701.C0511.model_volume_formula hn hV r hr (fun h => (hk.not_gt h).elim)
      exact ⟨hp,ht,by omega,by omega⟩
    intro p
    obtain ⟨hf',ha,hl,_⟩ := Geo0701.C0511.bishop_gromov S g hn hc C hC R hR k hRic V hV p
    rw [hi] at ha
    refine ⟨hf',ha,?_⟩
    intro r hr
    have h : volumeRatio g p V r ≤ 1 := by
      apply ge_of_tendsto hl
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
        with t ht htr using ha ht hr (le_of_lt htr)
    have hp := (Geo0701.C0511.model_volume_formula hn hV r hr (fun h => (hk.not_gt h).elim)).2.1
    exact (div_le_one hp).mp h

private lemma radialBounds {k t r : ℝ} (hk : k ≤ 0) (ht : 0 ≤ t) (htr : t ≤ r) :
    t ≤ s k t ∧ s k t ≤ t * Real.exp (Real.sqrt (-k) * r) := by
  rcases hk.eq_or_lt with h|h
  · simp [s,h]
  have ha : 0 < Real.sqrt (-k) := Real.sqrt_pos.mpr (by linarith)
  let x := Real.sqrt (-k) * t
  have hx : 0 ≤ x := mul_nonneg ha.le ht
  have hu : Real.sinh x ≤ x * Real.exp x := by
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x + -x)) (Real.exp_pos x).le
    rw [← Real.exp_add, show -x + -x + x = -x by ring] at hh
    rw [Real.sinh_eq]
    linarith
  rw [s, ite_eq_right hk.not_gt, ite_eq_right h.ne, le_div_iff₀ ha, div_le_iff₀ ha, mul_comm t (Real.sqrt _)]
  refine ⟨Real.self_le_sinh_iff.mpr hx, hu.trans ?_⟩
  calc
    _ ≤ x * Real.exp (Real.sqrt (-k) * r) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htr ha.le)) hx
    _ = _ := by unfold x; ring

private lemma integralBounds (m : ℕ) {k r : ℝ} (hk : k ≤ 0) (hr : 0 < r) :
    r^(m+1) / (m+1 : ℝ) ≤ (∫ t in (0:ℝ)..r, s k t ^ m) ∧
    (∫ t in (0:ℝ)..r, s k t ^ m) ≤
      r^(m+1) / (m+1 : ℝ) * Real.exp (m * (Real.sqrt (-k) * r)) := by
  have he : (∫ t in (0:ℝ)..r, t ^ m) = r^(m+1) / (m+1 : ℝ) := by
    simp [integral_pow]
  have hi := (BishopGromov.weight_continuous (m+1) k).intervalIntegrable (μ := volume) 0 r
  rw [← he,Real.exp_nat_mul,← intervalIntegral.integral_mul_const]
  constructor
  · apply intervalIntegral.integral_mono_on hr.le (Continuous.intervalIntegrable (by fun_prop) _ _) hi
    intro t ht
    exact pow_le_pow_left₀ ht.1 (radialBounds hk ht.1 ht.2).1 m
  · apply intervalIntegral.integral_mono_on hr.le hi (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t ht
    rw [← mul_pow]
    have h := radialBounds hk ht.1 ht.2
    exact pow_le_pow_left₀ (ht.1.trans h.1) h.2 m

private def coefficient (n : ℕ) : ℝ :=
  if n = 0 then 1 else if n = 1 then 2 else (omega n).toReal / n

private lemma modelBounds {n : ℕ} {k : ℝ} (hk : k ≤ 0) {V : ℝ → ℝ≥0∞}
    (hm : 2 ≤ n → IsModelVolume n k V)
    (hl : ∀ r : ℝ, 0 < r → 0 < (V r).toReal ∧ V r < ⊤ ∧
        (n = 0 → (V r).toReal = 1) ∧ (n = 1 → (V r).toReal = 2 * r))
    (r : ℝ) (hr : 0 < r) :
    coefficient n * r^n ≤ (V r).toReal ∧
    (V r).toReal ≤ coefficient n * r^n * Real.exp ((n-1 : ℕ) * (Real.sqrt (-k) * r)) := by
  match n with
  | 0 => simp [coefficient, (hl r hr).2.2.1 rfl]
  | 1 => simp [coefficient, (hl r hr).2.2.2 rfl]
  | m+2 =>
    have hn : 2 ≤ m+2 := by omega
    rw [(Geo0701.C0511.model_volume_formula hn (hm hn) r hr (fun h => (hk.not_gt h).elim)).1]
    have h := integralBounds (m+1) hk hr
    have hl' := mul_le_mul_of_nonneg_left h.1 (omega (m+2)).toReal_nonneg
    have hu := mul_le_mul_of_nonneg_left h.2 (omega (m+2)).toReal_nonneg
    have he : coefficient (m+2) * r^(m+2) =
        (omega (m+2)).toReal * (r^(m+2) / (↑(m+1 : ℕ)+1 : ℝ)) := by
      simp only [coefficient, show m+2 ≠ 0 by omega, show m+2 ≠ 1 by omega,
        ite_false, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring
    rw [he, mul_assoc (omega (m+2)).toReal]
    exact ⟨hl',hu⟩

theorem bounds : Specs.IndexGeometry.GEO12.VolumeComparison.bounds := by
  intro n
  refine ⟨max 1 (coefficient n), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro M _ _ S g hc C hC R hR k hk hRic p r hr
  obtain ⟨V,hm,hl,h⟩ := relative S g hc C hC R hR k hk hRic
  have hh : 0 < r/2 := half_pos hr
  have hu := (modelBounds hk hm hl r hr).2
  have hd := (modelBounds hk hm hl (r/2) hh).1
  let e := Real.exp ((n-1 : ℕ) * (Real.sqrt (-k) * r))
  have ep : 0 < e := Real.exp_pos _
  constructor
  · have ha := (h p).2.1 (show r/2 ∈ Ioi (0:ℝ) from hh)
      (show r ∈ Ioi (0:ℝ) from hr) (half_le_self hr.le)
    rw [volumeRatio,volumeRatio, div_le_div_iff₀ (hl r hr).1 (hl _ hh).1] at ha
    apply le_of_mul_le_mul_right _ (hl _ hh).1
    refine ha.trans ?_
    calc
      _ ≤ (ballVolume g p (r/2)).toReal * (coefficient n * r^n * e) :=
        mul_le_mul_of_nonneg_left hu ENNReal.toReal_nonneg
      _ = (ballVolume g p (r/2)).toReal * (2^n * e * (coefficient n * (r/2)^n)) := by
        rw [div_pow]
        field_simp
      _ ≤ (ballVolume g p (r/2)).toReal * (2^n * e * (V (r/2)).toReal) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity)) ENNReal.toReal_nonneg
      _ = _ := by dsimp [e]; ring
  · refine ((h p).2.2 r hr).trans (hu.trans ?_)
    have he : (↑(n-1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have hx : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    have hb : 0 ≤ coefficient n := by unfold coefficient; split_ifs <;> positivity
    rw [mul_assoc]
    apply mul_le_mul (le_max_right _ _) _ (by positivity) (by positivity)
    calc
      _ ≤ Real.exp r ^ n * e :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hx n) ep.le
      _ = Real.exp (n * r + (↑(n-1 : ℕ) : ℝ) * (Real.sqrt (-k) * r)) := by
        rw [Real.exp_add,Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ Real.sqrt (-k) * r by positivity)])

end IndexGeometry.GEO12.VolumeComparison
