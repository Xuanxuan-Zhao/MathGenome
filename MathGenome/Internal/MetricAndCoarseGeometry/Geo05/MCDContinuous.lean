import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCDContinuous
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCDIntegrals
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MEmbeddingEntropy
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MPathLimit
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MContinuousWeights
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MEntropyLimit

open Filter MeasureTheory unitInterval
open scoped ENNReal Topology

noncomputable section

namespace Geo05.MCDContinuous

open _root_.Specs.Geo05.MContinuousWeights
open MPathImages

theorem diameter_le_of_hausdorff : _root_.Specs.Geo05.MCDContinuous.diameter_le_of_hausdorff := by
  intro Xj X Z _ _ _ _ _ _ _ ij i hj hi hHaus L hL
  apply Metric.diam_le_of_forall_dist_le (Metric.diam_nonneg.trans (hL 0))
  intro x _ y _
  by_contra! hxy
  let ε := (dist x y - L) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨j, hjε⟩ := (hHaus.eventually (eventually_lt_nhds hε)).exists
  have hfin : Metric.hausdorffEDist (Set.range (ij j)) (Set.range i) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (Set.range_nonempty _) (Set.range_nonempty _)
      (isCompact_range (hj j).continuous).isBounded (isCompact_range hi.continuous).isBounded
  obtain ⟨_, ⟨x', rfl⟩, hx'⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt' (Set.mem_range_self x) hjε hfin
  obtain ⟨_, ⟨y', rfl⟩, hy'⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt' (Set.mem_range_self y) hjε hfin
  have hmid : dist (ij j x') (ij j y') ≤ L := by
    rw [(hj j).dist_eq]
    exact (Metric.dist_le_diam_of_mem isCompact_univ.isBounded
      (Set.mem_univ _) (Set.mem_univ _)).trans (hL j)
  have htri := dist_triangle (i x) (ij j x') (i y)
  have htri' := dist_triangle (ij j x') (ij j y') (i y)
  rw [hi.dist_eq, dist_comm (i x)] at htri
  dsimp [ε] at hx' hy'
  linarith

section Embedding

variable {X Z : Type*}
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]

private def restrictDensity (f : C(Z, ℝ)) {i : X → Z} (hi : Isometry i) : C(X, ℝ) :=
  ⟨f ∘ i, f.continuous.comp hi.continuous⟩

private theorem normalizedDensity_pos (m : ProbabilityMeasure X) (f : C(X, ℝ))
    (hf : ∀ x, 0 < f x) (x : X) : 0 < normalizedDensity m f x :=
  div_pos (hf x) (normalizingMass_pos m f hf)

omit [BorelSpace X] [CompactSpace X] in
private theorem continuous_normalizedDensity (m : ProbabilityMeasure X) (f : C(X, ℝ)) :
    Continuous (normalizedDensity m f) := f.continuous.div_const _

omit [CompactSpace Z] in
private theorem density_restrict (m : ProbabilityMeasure X) {i : X → Z}
    (hi : Isometry i) (f : C(Z, ℝ)) (x : X) :
    normalizedDensity m (restrictDensity f hi) x = normalizedDensity (m.map i) f (i x) := by
  unfold normalizedDensity
  rw [ProbabilityMeasure.toMeasure_map, hi.isClosedEmbedding.measurableEmbedding.integral_map]
  rfl

private theorem normalizedLaw_map (m : ProbabilityMeasure X) {i : X → Z}
    (hi : Isometry i) (f : C(Z, ℝ)) (hf : ∀ z, 0 < f z) :
    (normalizedLaw m (restrictDensity f hi) (fun x => hf (i x))).map i =
      normalizedLaw (m.map i) f hf := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  ext s hs
  rw [Measure.map_apply hi.continuous.measurable hs]
  change (m.toMeasure.withDensity _ (i ⁻¹' s)) = ((m.map i).toMeasure.withDensity _ s)
  rw [withDensity_apply _ (hi.continuous.measurable hs), withDensity_apply _ hs,
    ProbabilityMeasure.toMeasure_map, Measure.restrict_map hi.continuous.measurable hs]
  simp only [Function.comp_apply]
  rw [lintegral_map ((continuous_normalizedDensity (m.map i) f).measurable.ennreal_ofReal)
      hi.continuous.measurable]
  exact lintegral_congr fun x => congrArg ENNReal.ofReal (density_restrict m hi f x)

private theorem normalizedLaw_ac (m : ProbabilityMeasure X) (f : C(X, ℝ))
    (hf : ∀ x, 0 < f x) : (normalizedLaw m f hf).toMeasure ≪ m.toMeasure :=
  withDensity_absolutelyContinuous _ _

private theorem density_div (m : ProbabilityMeasure X) (f : C(X, ℝ))
    (hf : ∀ x, 0 < f x) (a : ℝ) (ha : a ≠ 0) :
    normalizedDensity m ⟨fun x => f x / a, f.continuous.div_const a⟩ =
      normalizedDensity m f := by
  funext x
  change (f x / a) / (∫ y, f y / a ∂m.toMeasure) = f x / (∫ y, f y ∂m.toMeasure)
  rw [integral_div]
  field_simp [(normalizingMass_pos m f hf).ne']

private theorem law_div (m : ProbabilityMeasure X) (f : C(X, ℝ))
    (hf : ∀ x, 0 < f x) (a : ℝ) (ha : 0 < a) :
    normalizedLaw m ⟨fun x => f x / a, f.continuous.div_const a⟩ (fun x => div_pos (hf x) ha) =
      normalizedLaw m f hf := by
  apply ProbabilityMeasure.toMeasure_injective
  change m.toMeasure.withDensity (ENNReal.ofReal ∘ normalizedDensity m _) = _
  rw [density_div m f hf a ha.ne']
  rfl

private theorem ae_dist_le_map {i : X → Z} (hi : Isometry i) (q : ProbabilityMeasure (X × X))
    {L : ℝ} (hL : Metric.diam (Set.univ : Set X) ≤ L) :
    ∀ᵐ z ∂(q.map (Prod.map i i)).toMeasure, dist z.1 z.2 ≤ L := by
  rw [ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff (hi.continuous.measurable.prodMap hi.continuous.measurable).aemeasurable
    (measurableSet_le (continuous_fst.dist continuous_snd).measurable measurable_const)).2
    (ae_of_all _ fun z => by
      change dist (i z.1) (i z.2) ≤ L
      rw [hi.dist_eq]
      exact (Metric.dist_le_diam_of_mem isCompact_univ.isBounded
        (Set.mem_univ _) (Set.mem_univ _)).trans hL)

omit [CompactSpace Z] in
/-- Express the intrinsic extended integral using the ambient real coefficient integrals. -/
private theorem cdIntegral_normalized {i : X → Z} (hi : Isometry i)
    (m : ProbabilityMeasure X) (f₀ f₁ : C(Z, ℝ))
    (hf₀ : ∀ z, 0 < f₀ z) (hf₁ : ∀ z, 0 < f₁ z)
    (q : ProbabilityMeasure (X × X))
    (hq : q ∈ couplings (normalizedLaw m (restrictDensity f₀ hi) (fun x => hf₀ (i x)))
        (normalizedLaw m (restrictDensity f₁ hi) (fun x => hf₁ (i x))))
    (K N : ℝ) (t : I) (hN : 1 < N) (ht : 0 < (t : ℝ)) (ht' : (t : ℝ) < 1)
    (L : ℝ) (hL : Metric.diam (Set.univ : Set X) ≤ L)
    (hD : ENNReal.ofReal L < MDistortion.D K N) :
    cdIntegral K N t m (normalizedLaw m (restrictDensity f₀ hi) (fun x => hf₀ (i x)))
        (normalizedLaw m (restrictDensity f₁ hi) (fun x => hf₁ (i x))) q =
      ENNReal.ofReal
        (coefficientIntegral K N (1 - (t : ℝ)) (q.map (Prod.map i i))
          (normalizedDensity (m.map i) f₀) Prod.fst +
         coefficientIntegral K N (t : ℝ) (q.map (Prod.map i i))
          (normalizedDensity (m.map i) f₁) Prod.snd) := by
  let d₀ := normalizedDensity m (restrictDensity f₀ hi)
  let d₁ := normalizedDensity m (restrictDensity f₁ hi)
  have hd₀ := normalizedDensity_pos m (restrictDensity f₀ hi) (fun x => hf₀ (i x))
  have hd₁ := normalizedDensity_pos m (restrictDensity f₁ hi) (fun x => hf₁ (i x))
  let r₀ := ENNReal.ofReal ∘ d₀
  let r₁ := ENNReal.ofReal ∘ d₁
  let g₀ := fun x => ENNReal.ofReal (d₀ x ^ (-(1 / N)))
  let g₁ := fun x => ENNReal.ofReal (d₁ x ^ (-(1 / N)))
  have hr₀ := (Measure.rnDeriv_withDensity m.toMeasure
    (continuous_normalizedDensity m (restrictDensity f₀ hi)).measurable.ennreal_ofReal).symm
  have hr₁ := (Measure.rnDeriv_withDensity m.toMeasure
    (continuous_normalizedDensity m (restrictDensity f₁ hi)).measurable.ennreal_ofReal).symm
  obtain ⟨_, hver⟩ := cdIntegralVersions K N t m _ _ q hq
    (normalizedLaw_ac _ _ _) (normalizedLaw_ac _ _ _) r₀ r₁ g₀ g₁ hr₀ hr₁
    (fun x _ _ => by dsimp [g₀, r₀]; rw [ENNReal.toReal_ofReal (hd₀ x).le])
    (fun x _ _ => by dsimp [g₁, r₁]; rw [ENNReal.toReal_ofReal (hd₁ x).le])
  let F := fun (s : ℝ) (d : X → ℝ) (coord : X × X → X) (z : X × X) =>
    (MDistortion.tau K N s (dist z.1 z.2)).toReal * d (coord z) ^ (-(1 / N))
  have hdist (z : X × X) : dist z.1 z.2 ≤ L :=
    (Metric.dist_le_diam_of_mem isCompact_univ.isBounded
      (Set.mem_univ _) (Set.mem_univ _)).trans hL
  have hcont (s : ℝ) (hs : 0 < s) (hs' : s < 1) (d : X → ℝ)
      (hd : Continuous d) (hdp : ∀ x, 0 < d x) (coord : X × X → X)
      (hc : Continuous coord) : Continuous (F s d coord) := by
    have hτ := (MCoefficients.tau_clamped K N s L hN hs hs'
      (Metric.diam_nonneg.trans hL) hD).1
    have hτ' := hτ.comp (continuous_fst.dist continuous_snd :
      Continuous (fun z : X × X => dist z.1 z.2))
    have heq : (fun z : X × X =>
        (MDistortion.tau K N s (min (max 0 (dist z.1 z.2)) L)).toReal) =
        (fun z : X × X => (MDistortion.tau K N s (dist z.1 z.2)).toReal) := by
      funext z
      rw [max_eq_right dist_nonneg, min_eq_left (hdist z)]
    rw [Function.comp_def, heq] at hτ'
    exact hτ'.mul ((hd.comp hc).rpow_const (fun z => .inl (hdp (coord z)).ne'))
  have hF₀ := (hcont _ (sub_pos.mpr ht') (sub_lt_self _ ht) d₀
    (continuous_normalizedDensity _ _) hd₀ _ continuous_fst)
  have hF₁ := (hcont _ ht ht' d₁ (continuous_normalizedDensity _ _) hd₁ _ continuous_snd)
  have hmul (s : ℝ) (hs : 0 < s) (hs' : s < 1) (z : X × X) (a : ℝ) :
      MDistortion.tau K N s (dist z.1 z.2) * ENNReal.ofReal a =
        ENNReal.ofReal ((MDistortion.tau K N s (dist z.1 z.2)).toReal * a) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (MCoefficients.tau_pos_finite K N s _ hN hs hs'
        dist_nonneg ((ENNReal.ofReal_le_ofReal (hdist z)).trans_lt hD)).2.ne]
  have hnonneg (s : ℝ) (d : X → ℝ) (hd : ∀ x, 0 ≤ d x) (coord : X × X → X) (z : X × X) :
      0 ≤ F s d coord z :=
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hd _) _)
  have hqmap : MeasurableEmbedding (Prod.map i i) :=
    hi.isClosedEmbedding.measurableEmbedding.prodMap hi.isClosedEmbedding.measurableEmbedding
  have hcoef (s : ℝ) (f : C(Z, ℝ)) (coord : Z × Z → Z) (coord' : X × X → X)
      (hcoord : ∀ z, coord (Prod.map i i z) = i (coord' z)) :
      coefficientIntegral K N s (q.map (Prod.map i i)) (normalizedDensity (m.map i) f) coord =
        ∫ z, F s (normalizedDensity m (restrictDensity f hi)) coord' z ∂q.toMeasure := by
    unfold coefficientIntegral
    rw [ProbabilityMeasure.toMeasure_map, hqmap.integral_map]
    congr 1
    funext z
    change (MDistortion.tau K N s (dist (i z.1) (i z.2))).toReal *
      normalizedDensity (m.map i) f (coord (Prod.map i i z)) ^ (-(1 / N)) = _
    rw [hi.dist_eq, hcoord, ← density_restrict m hi]
  rw [hcoef _ f₀ _ Prod.fst (fun _ => rfl), hcoef _ f₁ _ Prod.snd (fun _ => rfl)]
  rw [← hver]
  have hI₀ := hF₀.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := q.toMeasure)
  have hI₁ := hF₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := q.toMeasure)
  rw [← integral_add hI₀ hI₁]
  have hsum := ofReal_integral_eq_lintegral_ofReal (hI₀.add hI₁)
    (ae_of_all _ fun z => add_nonneg (hnonneg _ _ (fun x => (hd₀ x).le) _ z)
      (hnonneg _ _ (fun x => (hd₁ x).le) _ z))
  simp only [Pi.add_apply] at hsum
  rw [hsum]
  apply lintegral_congr
  intro z
  rw [ENNReal.ofReal_add (hnonneg _ _ (fun x => (hd₀ x).le) _ z)
    (hnonneg _ _ (fun x => (hd₁ x).le) _ z)]
  exact congrArg₂ (· + ·)
    (hmul _ (sub_pos.mpr ht') (sub_lt_self _ ht) z _)
    (hmul _ ht ht' z _)

end Embedding

theorem exists_plan : _root_.Specs.Geo05.MCDContinuous.exists_plan := by
  intro Xj X Z _ _ _ _ _ _ _ _ _ _ _ _ ij i hj hi mj m K N hHaus hm _ _ hN hCD hbound
  let _ (j : ℕ) : Nonempty (Xj j) := (mj j).nonempty
  let _ : Nonempty X := m.nonempty
  let Mj := fun j => (mj j).map (ij j)
  let M := m.map i
  obtain ⟨L, hDL, hLj⟩ : ∃ L : ℝ, ENNReal.ofReal L < MDistortion.D K N ∧
      ∀ j, Metric.diam (Set.univ : Set (Xj j)) ≤ L := by
    by_cases hK : 0 < K
    · exact hbound hK
    · refine ⟨Metric.diam (Set.univ : Set Z), ?_, fun j => ?_⟩
      · rw [MDistortion.D_eq K N hN, ite_eq_right hK]
        exact ENNReal.ofReal_lt_top
      · rw [← (hj j).diam_range]
        exact Metric.diam_mono (Set.subset_univ _) isCompact_univ.isBounded
  have hL := diameter_le_of_hausdorff hj hi hHaus L hLj
  have hL₀ : 0 ≤ L := Metric.diam_nonneg.trans hL
  let μ := fun (f : C(Z, ℝ)) (hf : ∀ z, 0 < f z) =>
    normalizedLaw m (restrictDensity f hi) (fun x => hf (i x))
  let μj := fun j (f : C(Z, ℝ)) (hf : ∀ z, 0 < f z) =>
    normalizedLaw (mj j) (restrictDensity f (hj j)) (fun x => hf (ij j x))
  have hUnit (f₀ f₁ : C(Z, ℝ)) (hf₀ : ∀ z, 0 < f₀ z) (hf₁ : ∀ z, 0 < f₁ z)
      (hf₀int : (∫ z, f₀ z ∂M.toMeasure) = 1)
      (hf₁int : (∫ z, f₁ z ∂M.toMeasure) = 1) :
      ∃ plan : DynamicalPlan X, IsCDPlan K N m (μ f₀ hf₀) (μ f₁ hf₁) plan := by
    have hEndpoints (f : C(Z, ℝ)) (hf : ∀ z, 0 < f z)
        (hint : (∫ z, f z ∂M.toMeasure) = 1) :
        Tendsto (fun j => (μj j f hf).map (ij j)) atTop (𝓝 ((μ f hf).map i)) := by
      simpa only [μ, μj, normalizedLaw_map] using
        (Geo05.MContinuousWeights.normalizedLaw_tendsto Mj M f hf hm hint)
    have hex (j : ℕ) :
        ∃ plan : DynamicalPlan (Xj j),
          IsCDPlan K N (mj j) (μj j f₀ hf₀) (μj j f₁ hf₁) plan :=
      (hCD j).2.2.2.2 _ _ (normalizedLaw_ac _ _ _) (normalizedLaw_ac _ _ _)
    choose plans hplans using hex
    -- Fix the limit plan before considering any particular time or dimension.
    obtain ⟨sub, plan, hsub, hopt, _, htime, hpair⟩ :=
      MPathLimit.embeddedSubsequence hj hi hHaus (fun j => μj j f₀ hf₀)
        (fun j => μj j f₁ hf₁) (μ f₀ hf₀) (μ f₁ hf₁) plans
        (fun j => (hplans j).1) (hEndpoints f₀ hf₀ hf₀int) (hEndpoints f₁ hf₁ hf₁int)
    refine ⟨plan, hopt, ?_⟩
    intro N' hNN' t ht ht'
    have hN' := hN.trans_le hNN'
    have hD' := hDL.trans_le (MCoefficients.D_mono K N N' hN hNN')
    let p := 1 - 1 / N'
    have hp : 0 < p := sub_pos.mpr (by simpa using one_div_lt_one_div_of_lt zero_lt_one hN')
    have hp' : p < 1 := sub_lt_self _ (one_div_pos.mpr (zero_lt_one.trans hN'))
    let qs := fun k => (endpointLaw (plans (sub k))).map (Prod.map (ij (sub k)) (ij (sub k)))
    let q := (endpointLaw plan).map (Prod.map i i)
    let ms := fun k => Mj (sub k)
    have hms : Tendsto ms atTop (𝓝 M) := hm.comp hsub.tendsto_atTop
    have hqj (k : ℕ) : qs k ∈ couplings
        (normalizedLaw (ms k) f₀ hf₀) (normalizedLaw (ms k) f₁ hf₁) := by
      have ho := (isOptimalDynamicalPlan_map_iff (hj (sub k)) _ _ _).2 (hplans (sub k)).1
      have hc := ho.1
      simpa only [endpointLaw_map, μj, normalizedLaw_map] using hc
    have hq : q ∈ couplings (normalizedLaw M f₀ hf₀) (normalizedLaw M f₁ hf₁) := by
      have ho := (isOptimalDynamicalPlan_map_iff hi _ _ _).2 hopt
      have hc := ho.1
      simpa only [endpointLaw_map, μ, normalizedLaw_map] using hc
    obtain ⟨hc₀, hc₁⟩ :=
      Geo05.MContinuousWeights.coefficientIntegrals_tendsto ms M f₀ f₁ hf₀ hf₁ qs q K N
        hms hf₀int hf₁int hpair hqj hq hN
        (fun _ => ⟨L, hL₀, hDL, fun k => ae_dist_le_map (hj (sub k)) _ (hLj (sub k)),
          ae_dist_le_map hi _ hL⟩) t N' ht ht' hNN'
    let a := fun k =>
      coefficientIntegral K N' (1 - (t : ℝ)) (qs k) (normalizedDensity (ms k) f₀) Prod.fst +
      coefficientIntegral K N' (t : ℝ) (qs k) (normalizedDensity (ms k) f₁) Prod.snd
    let A := coefficientIntegral K N' (1 - (t : ℝ)) q f₀ Prod.fst +
      coefficientIntegral K N' (t : ℝ) q f₁ Prod.snd
    have ha : Tendsto a atTop (𝓝 A) := hc₀.add hc₁
    let E := fun (ν ref : ProbabilityMeasure Z) => powerEntropy p ν.toMeasure ref.toMeasure
    let νs := fun k => (timeMarginal t (plans (sub k))).map (ij (sub k))
    let ν := (timeMarginal t plan).map i
    have hE (k : ℕ) : a k ≤ E (νs k) (ms k) := by
      have hk := (hplans (sub k)).2 N' hNN' t ht ht'
      rw [cdIntegral_normalized (hj (sub k)) (mj (sub k)) f₀ f₁ hf₀ hf₁ _
        (hplans (sub k)).1.1 K N' t hN' ht ht' L (hLj (sub k)) hD'] at hk
      have hkin : a k ≤ powerEntropy p (timeMarginal t (plans (sub k))).toMeasure
          (mj (sub k)).toMeasure := by
        apply (ENNReal.ofReal_le_ofReal_iff
          (integral_nonneg (fun x => Real.rpow_nonneg (entropyDensity_nonneg _ _ x) p))).1
        exact hk
      simpa only [E, νs, ms, Mj, ProbabilityMeasure.toMeasure_map,
        powerEntropy_map (hj (sub k)) _ _ p hp hp'] using hkin
    have hLim : A ≤ E ν M := by
      by_contra! h
      obtain ⟨b, hb, hbA⟩ := exists_between h
      have hsc := upperSemicontinuous_powerEntropy (X := Z) p hp hp' (ν, M) b hb
      have htend : Tendsto (fun k => (νs k, ms k)) atTop (𝓝 (ν, M)) :=
        (htime t).prodMk_nhds hms
      obtain ⟨k, hk, hk'⟩ :=
        ((htend.eventually hsc).and (ha.eventually (eventually_gt_nhds hbA))).exists
      exact (hk'.trans_le (hE k)).not_gt hk
    have hoptCoupling : endpointLaw plan ∈ couplings (μ f₀ hf₀) (μ f₁ hf₁) := hopt.1
    dsimp only [μ]
    rw [cdIntegral_normalized hi m f₀ f₁ hf₀ hf₁ (endpointLaw plan) hoptCoupling
      K N' t hN' ht ht' L hL hD']
    have hEv : E ν M = powerEntropy p (timeMarginal t plan).toMeasure m.toMeasure := by
      simp only [E, ν, M, ProbabilityMeasure.toMeasure_map, powerEntropy_map hi _ _ p hp hp']
    have hDensity (f : C(Z, ℝ)) (hfint : (∫ z, f z ∂M.toMeasure) = 1) :
        normalizedDensity M f = f := by
      funext z
      simp [normalizedDensity, hfint]
    change ENNReal.ofReal (coefficientIntegral K N' (1 - (t : ℝ)) q
      (normalizedDensity M f₀) Prod.fst + coefficientIntegral K N' (t : ℝ) q
      (normalizedDensity M f₁) Prod.snd) ≤ _
    rw [hDensity f₀ hf₀int, hDensity f₁ hf₁int]
    exact ENNReal.ofReal_le_ofReal (hLim.trans_eq hEv)
  intro f₀ f₁ hf₀ hf₁
  -- Rescaling the ambient functions to unit limit mass preserves the intrinsic laws.
  let norm (f : C(Z, ℝ)) : C(Z, ℝ) :=
    ⟨fun z => f z / (∫ y, f y ∂M.toMeasure), f.continuous.div_const _⟩
  have hpos (f : C(Z, ℝ)) (hf : ∀ z, 0 < f z) (z : Z) : 0 < norm f z :=
    normalizedDensity_pos M f hf z
  have hmass (f : C(Z, ℝ)) (hf : ∀ z, 0 < f z) : (∫ z, norm f z ∂M.toMeasure) = 1 := by
    change (∫ z, f z / (∫ y, f y ∂M.toMeasure) ∂M.toMeasure) = 1
    rw [integral_div, div_self (normalizingMass_pos M f hf).ne']
  have hμ (f : C(Z, ℝ)) (hf : ∀ z, 0 < f z) : μ (norm f) (hpos f hf) = μ f hf := by
    exact law_div m (restrictDensity f hi) (fun x => hf (i x)) _ (normalizingMass_pos M f hf)
  change ∃ plan : DynamicalPlan X, IsCDPlan K N m (μ f₀ hf₀) (μ f₁ hf₁) plan
  obtain ⟨plan, hplan⟩ := hUnit (norm f₀) (norm f₁) (hpos f₀ hf₀) (hpos f₁ hf₁)
    (hmass f₀ hf₀) (hmass f₁ hf₁)
  rw [hμ f₀ hf₀, hμ f₁ hf₁] at hplan
  exact ⟨plan, hplan⟩

end Geo05.MCDContinuous
