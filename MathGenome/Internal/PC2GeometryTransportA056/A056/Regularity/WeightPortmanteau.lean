import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.WeightPortmanteau
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PlaneCompact
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory Filter Topology Metric Set
open scoped ENNReal CompactlySupported
namespace A056.WeightPortmanteau

section General
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [LocallyCompactSpace X] [SecondCountableTopology X]
  {v : ℕ → Measure X} {μ : Measure X} [IsLocallyFiniteMeasure μ]

private lemma intK {K : Set X} (hK : IsCompact K) {ν : Measure X}
    (h : ν K < ∞) {f : X → ℝ} (hf : Continuous f) : IntegrableOn f K ν := by
  have : IsFiniteMeasure (ν.restrict K) := ⟨by simpa using h⟩
  have hi := hf.continuousOn.integrableOn_compact (μ := ν.restrict K) hK
  rwa [IntegrableOn, Measure.restrict_restrict hK.measurableSet, inter_self] at hi

private lemma cutoff {K O : Set X} (hK : IsCompact K) (hO : IsOpen O) (hs : K ⊆ O) :
    ∃ f : C_c(X, ℝ), tsupport f ⊆ O ∧ ∀ ν : Measure X, ν (tsupport f) < ∞ →
      ν K ≤ ENNReal.ofReal (∫ x, f x ∂ν) ∧ ENNReal.ofReal (∫ x, f x ∂ν) ≤ ν (tsupport f) := by
  obtain ⟨g, hg, hc, ho, hb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hO hs
  refine ⟨⟨g,hc⟩, ho, ?_⟩
  intro ν hn
  change ν K ≤ ENNReal.ofReal (∫ x, g x ∂ν) ∧ ENNReal.ofReal (∫ x, g x ∂ν) ≤ ν (tsupport g)
  have hi : Integrable g ν :=
    (integrableOn_iff_integrable_of_support_subset (subset_tsupport g)).mp (intK hc hn g.continuous)
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (hb x).1)]
  constructor
  · rw [← lintegral_indicator_one hK.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ K
    · simp [hx, show g x = 1 from hg hx]
    · simp [hx]
  · rw [← lintegral_indicator_one hc.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ tsupport g
    · simpa [hx] using ENNReal.ofReal_le_ofReal (hb x).2
    · simp [hx, image_eq_zero_of_notMem_tsupport hx]

private lemma testLimit (hv : VaguelyConverges atTop v μ) (f : C_c(X, ℝ)) :
    Tendsto (fun i => ENNReal.ofReal (∫ x, f x ∂v i)) atTop
      (𝓝 (ENNReal.ofReal (∫ x, f x ∂μ))) :=
  (ENNReal.continuous_ofReal.tendsto _).comp (hv f)

private lemma lower (hf : ∀ K, IsCompact K → ∀ᶠ i in atTop, v i K < ∞)
    (hv : VaguelyConverges atTop v μ) {O : Set X} (ho : IsOpen O)
    (s : ℕ → Set X) (hs : ∀ K, IsCompact K → K ⊆ O → ∀ᶠ i in atTop, K ⊆ s i) :
    μ O ≤ liminf (fun i => v i (s i)) atTop := by
  rw [ho.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hk => iSup_le fun hc => ?_
  obtain ⟨f, hfo, h⟩ := cutoff hc ho hk
  have ht : IsCompact (tsupport f) := f.hasCompactSupport
  refine (h μ ht.measure_lt_top).1.trans ?_
  rw [← (testLimit hv f).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [hf _ ht, hs _ ht hfo] with i hi hi'
  exact (h _ hi).2.trans (measure_mono hi')

private lemma upper (hf : ∀ K, IsCompact K → ∀ᶠ i in atTop, v i K < ∞)
    (hv : VaguelyConverges atTop v μ) {K : Set X} (hc : IsCompact K)
    (s : ℕ → Set X) (hs : ∀ O, IsOpen O → K ⊆ O → ∀ᶠ i in atTop, s i ⊆ O) :
    limsup (fun i => v i (s i)) atTop ≤ μ K := by
  rw [K.measure_eq_iInf_isOpen μ]
  refine le_iInf fun O => le_iInf fun hk => le_iInf fun ho => ?_
  obtain ⟨W, hw, hkw, hwo, hwc⟩ := exists_open_between_and_isCompact_closure hc ho hk
  obtain ⟨f, hfo, h⟩ := cutoff hwc ho hwo
  have ht : IsCompact (tsupport f) := f.hasCompactSupport
  refine le_trans ?_ ((h μ ht.measure_lt_top).2.trans (measure_mono hfo))
  rw [← (testLimit hv f).limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [hf _ ht, hs _ hw hkw] with i hi hi'
  exact (measure_mono (hi'.trans subset_closure)).trans (h _ hi).1


variable {A B : Set X} {s : ℕ → Set X}

private lemma mass (hf : ∀ K, IsCompact K → ∀ᶠ i in atTop, v i K < ∞)
    (hv : VaguelyConverges atTop v μ) (ha : IsOpen A) (hb : IsCompact B)
    (hne : μ (B \ A) = 0)
    (hl : ∀ K, IsCompact K → K ⊆ A → ∀ᶠ i in atTop, K ⊆ s i)
    (hu : ∀ O, IsOpen O → B ⊆ O → ∀ᶠ i in atTop, s i ⊆ O) :
    Tendsto (fun i => v i (s i)) atTop (𝓝 (μ A)) :=
  tendsto_of_le_liminf_of_limsup_le (lower hf hv ha s hl)
    ((upper hf hv hb s hu).trans (measure_mono_ae (ae_le_set.mpr hne)))

private lemma positive (hf : ∀ K, IsCompact K → ∀ᶠ i in atTop, v i K < ∞)
    (hv : VaguelyConverges atTop v μ) (ha : IsOpen A) (hb : IsCompact B)
    (hab : A ⊆ B) (hne : μ (B \ A) = 0) (hs : ∀ i, MeasurableSet (s i))
    (hl : ∀ K, IsCompact K → K ⊆ A → ∀ᶠ i in atTop, K ⊆ s i)
    (hu : ∀ O, IsOpen O → B ⊆ O → ∀ᶠ i in atTop, s i ⊆ O)
    (f : X → ℝ) (hc : Continuous f) (hp : ∀ x, 0 ≤ f x) :
    Tendsto (fun i => ∫ z in s i, f z ∂v i) atTop (𝓝 (∫ z in A, f z ∂μ)) := by
  let w := fun x => ENNReal.ofReal (f x)
  have fin (ν : Measure X) (K : Set X) (hk : IsCompact K) (hn : ν K < ∞) :
      ν.withDensity w K < ∞ := by
    rw [withDensity_apply _ hk.measurableSet]
    unfold w
    rw [← ofReal_integral_eq_lintegral_ofReal (intK hk hn hc) (ae_of_all _ hp)]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasureOnCompacts (μ.withDensity w) :=
    ⟨fun {K} hk => fin μ K hk hk.measure_lt_top⟩
  have hv' : VaguelyConverges atTop (fun i => (v i).withDensity w) (μ.withDensity w) := by
    intro g
    have eq (ν : Measure X) : (∫ x, g x ∂ν.withDensity w) = ∫ x, f x * g x ∂ν := by
      rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]
    simp_rw [eq]
    exact hv ⟨⟨_, hc.mul g.continuous⟩, g.hasCompactSupport.mul_left⟩
  have ht := mass (fun K hk => (hf K hk).mono fun i hi => fin _ K hk hi)
    hv' ha hb ((withDensity_absolutelyContinuous μ w) hne) hl hu
  have hn : μ.withDensity w A < ∞ := lt_of_le_of_lt (measure_mono hab) hb.measure_lt_top
  have eq (ν : Measure X) {T : Set X} (ht : MeasurableSet T) :
      (∫ z in T, f z ∂ν) = (ν.withDensity w T).toReal := by
    rw [withDensity_apply _ ht]
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hc.aestronglyMeasurable
  simp_rw [eq μ ha.measurableSet, fun i => eq (v i) (hs i)]
  exact (ENNReal.tendsto_toReal hn.ne).comp ht

private lemma signedLimit (hf : ∀ K, IsCompact K → ∀ᶠ i in atTop, v i K < ∞)
    (hv : VaguelyConverges atTop v μ) (ha : IsOpen A) (hb : IsCompact B)
    (hab : A ⊆ B) (hne : μ (B \ A) = 0) (hs : ∀ i, MeasurableSet (s i))
    (hl : ∀ K, IsCompact K → K ⊆ A → ∀ᶠ i in atTop, K ⊆ s i)
    (hu : ∀ O, IsOpen O → B ⊆ O → ∀ᶠ i in atTop, s i ⊆ O)
    (f : X → ℝ) (hc : Continuous f) :
    Tendsto (fun i => ∫ z in s i, f z ∂v i) atTop (𝓝 (∫ z in A, f z ∂μ)) := by
  let p := fun x => max (f x) 0
  let q := fun x => max (-f x) 0
  have cp : Continuous p := hc.max continuous_const
  have cq : Continuous q := hc.neg.max continuous_const
  have eq (ν : Measure X) (T K : Set X) (hk : IsCompact K) (hn : ν K < ∞) (ht : T ⊆ K) :
      (∫ z in T, f z ∂ν) = (∫ z in T, p z ∂ν) - ∫ z in T, q z ∂ν := by
    rw [← integral_sub ((intK hk hn cp).mono_set ht) ((intK hk hn cq).mono_set ht)]
    congr 1
    funext z
    dsimp [p, q]
    grind
  rw [eq μ A B hb hb.measure_lt_top hab]
  have h := positive hf hv ha hb hab hne hs hl hu
  refine ((h p cp fun _ => le_max_right _ _).sub
    (h q cq fun _ => le_max_right _ _)).congr' ?_
  obtain ⟨W, hw, hbw, _, hwc⟩ :=
    exists_open_between_and_isCompact_closure hb isOpen_univ (subset_univ _)
  filter_upwards [hu _ hw hbw, hf _ hwc] with i hi hi'
  exact (eq _ _ _ hwc hi' (hi.trans subset_closure)).symm
end General


variable {N m : ℕ} {U : Set (E N)}

private lemma buffer (hU : IsOpen U) (x : U) (r : ℝ)
    (h : closedBall x.val r ⊆ U) :
    ∃ R > r, IsCompact (closedBall x R) := by
  have hk := (isCompact_closedBall x.val (r + 1)).diff hU
  obtain ⟨b, hb, hmin⟩ := hk.exists_forall_le'
    (continuous_id.dist (continuous_const (y := x.val))).continuousOn
    (a := r) (fun z hz => lt_of_not_ge fun he => hz.2 (h he))
  obtain ⟨R, hr, hR⟩ := exists_between (lt_min hb (lt_add_one r))
  refine ⟨R, hr, Subtype.isCompact_iff.mpr ?_⟩
  have he : Subtype.val '' closedBall x R = closedBall x.val R := by
    refine Subset.antisymm (image_subset_iff.mpr fun z hz => hz) ?_
    intro z hz
    have hz' := mem_closedBall.mp hz
    have hu : z ∈ U := by
      by_contra hn
      exact (hz'.trans_lt (lt_min_iff.mp hR).1).not_ge
        (hmin z ⟨mem_closedBall.mpr (hz'.trans (lt_min_iff.mp hR).2.le), hn⟩)
    exact ⟨⟨z, hu⟩, hz, rfl⟩
  rw [he]
  exact isCompact_closedBall _ _

private lemma bundleCompact [CompactSpace (G N m)] {K : Set U} (hk : IsCompact K) :
    IsCompact ((Prod.fst : GrassmannBundle U m → U) ⁻¹' K) := by
  have he : (Prod.fst : GrassmannBundle U m → U) ⁻¹' K = K ×ˢ univ := by ext; simp
  rw [he]
  exact hk.prod isCompact_univ

private lemma innerBall (x : U) (y : ℕ → U) (r : ℝ) (hy : Tendsto y atTop (𝓝 x))
    (K : Set (GrassmannBundle U m)) (hk : IsCompact K) (hs : K ⊆ Prod.fst ⁻¹' ball x r) :
    ∀ᶠ i in atTop, K ⊆ Prod.fst ⁻¹' ball (y i) r := by
  obtain ⟨b, hb, hmin⟩ := hk.exists_forall_le'
    (continuous_fst.dist (continuous_const (y := x))).neg.continuousOn
    (a := -r) (fun z hz => neg_lt_neg (mem_ball.mp (hs hz)))
  filter_upwards [hy.eventually (ball_mem_nhds x (show 0 < r + b by linarith))] with i hi
  intro z hz
  apply mem_ball.mpr
  have hd : dist z.1 x ≤ -b := le_neg.mp (hmin z hz)
  have hd' := mem_ball.mp hi
  linarith [dist_triangle_right z.1 (y i) x]

private lemma outerBall [CompactSpace (G N m)] (hU : IsOpen U)
    (x : U) (y : ℕ → U) (r : ℝ) (hy : Tendsto y atTop (𝓝 x))
    (h : closedBall x.val r ⊆ U)
    (O : Set (GrassmannBundle U m)) (ho : IsOpen O) (hs : Prod.fst ⁻¹' closedBall x r ⊆ O) :
    ∀ᶠ i in atTop, Prod.fst ⁻¹' ball (y i) r ⊆ O := by
  obtain ⟨R, hr, hc⟩ := buffer hU x r h
  have hk := (bundleCompact (m := m) hc).diff ho
  obtain ⟨b, hb, hmin⟩ := hk.exists_forall_le'
    (continuous_fst.dist (continuous_const (y := x))).continuousOn
    (a := r) (fun z hz => lt_of_not_ge fun he => hz.2 (hs he))
  filter_upwards [hy.eventually (ball_mem_nhds x (sub_pos.mpr (lt_min hr hb)))] with i hi
  intro z hz
  have hd : dist z.1 x < min R b := by
    have h₁ : dist z.1 (y i) < r := hz
    linarith [mem_ball.mp hi, dist_triangle z.1 (y i) x]
  by_contra hn
  exact (lt_min_iff.mp hd).2.not_ge (hmin z ⟨(lt_min_iff.mp hd).1.le, hn⟩)

private lemma liftTests [CompactSpace (G N m)] (v : ℕ → Measure (GrassmannBundle U m))
    (V : Varifold U m) (hv : VaguelyConverges atTop v V.val) :
    VaguelyConverges atTop (fun i => (v i).map Prod.fst) V.weight := by
  intro f
  have ht : HasCompactSupport (fun z : GrassmannBundle U m => f z.1) :=
    HasCompactSupport.intro (bundleCompact (m := m) (U := U) (K := tsupport f) f.hasCompactSupport)
      fun _ hz => image_eq_zero_of_notMem_tsupport hz
  unfold Varifold.weight
  have eq (ν : Measure (GrassmannBundle U m)) : (∫ z, f z ∂ν.map Prod.fst) =
      ∫ z, f z.1 ∂ν := integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [eq]
  exact hv ⟨⟨_, f.continuous.comp continuous_fst⟩, ht⟩


theorem expanding (v : ℕ → Measure (GrassmannBundle U m)) (V : Varifold U m)
    (D : ℕ → Set U) (hd : ∀ K : Set U, IsCompact K → ∀ᶠ i in atTop, K ⊆ D i)
    (hfin : ∀ i (K : Set U), IsCompact K → K ⊆ D i → v i (Prod.fst ⁻¹' K) < ∞)
    (hv : VaguelyConverges atTop v V.val) : WeightPortmanteauSpec.conclusions v V := by
  have hU := V.property.1
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have : CompactSpace (G N m) := plane_compact N m
  have : IsLocallyFiniteMeasure V.val := V.property.2.2.2.1
  have hf (K : Set (GrassmannBundle U m)) (hk : IsCompact K) :
      ∀ᶠ i in atTop, v i K < ∞ := by
    have hc := hk.image continuous_fst
    filter_upwards [hd _ hc] with i hi
    exact lt_of_le_of_lt (measure_mono (subset_preimage_image Prod.fst K)) (hfin i _ hc hi)
  have eq (ν : Measure (GrassmannBundle U m)) {T : Set U} (ht : MeasurableSet T) :
      ν.map Prod.fst T = ν (Prod.fst ⁻¹' T) := Measure.map_apply measurable_fst ht
  refine ⟨liftTests v V hv, ?_, ?_, ?_⟩
  · intro O ho
    unfold Varifold.weight
    simp_rw [fun ν => eq ν ho.measurableSet]
    exact lower hf hv (ho.preimage continuous_fst) _ fun _ _ h => Eventually.of_forall fun _ => h
  · intro K hk
    unfold Varifold.weight
    simp_rw [fun ν => eq ν hk.measurableSet]
    exact upper hf hv (bundleCompact hk) _ fun _ _ h => Eventually.of_forall fun _ => h
  intro x y r hy _hr hr hn
  obtain ⟨R, hR, hc⟩ := buffer hU x r hr
  have hb := bundleCompact (m := m) (hc.of_isClosed_subset isClosed_closedBall
    (closedBall_subset_closedBall hR.le))
  have ha : IsOpen ((Prod.fst : GrassmannBundle U m → U) ⁻¹' ball x r) :=
    isOpen_ball.preimage continuous_fst
  unfold Varifold.weight at hn
  rw [eq _ isClosed_sphere.measurableSet] at hn
  have hne : V.val ((Prod.fst ⁻¹' closedBall x r) \ (Prod.fst ⁻¹' ball x r)) = 0 := by
    refine measure_mono_null ?_ hn
    intro z hz
    exact mem_sphere.mpr (le_antisymm hz.1 (le_of_not_gt hz.2))
  have hl := innerBall (m := m) x y r hy
  have hu := outerBall (m := m) hU x y r hy hr
  constructor
  · unfold Varifold.weight
    simp_rw [fun i => eq (v i) (measurableSet_ball (x := y i) (ε := r)),
      eq V.val (show MeasurableSet (ball x r) from measurableSet_ball)]
    exact mass hf hv ha hb hne hl hu
  · exact signedLimit hf hv ha hb (preimage_mono ball_subset_closedBall) hne
      (fun _ => measurable_fst measurableSet_ball) hl hu

theorem fixed (v : ℕ → Varifold U m) (V : Varifold U m)
    (hv : Varifold.WeaklyConverges atTop v V) :
    WeightPortmanteauSpec.conclusions (fun i => (v i).val) V := by
  have : CompactSpace (G N m) := plane_compact N m
  refine expanding _ V (fun _ => univ) (fun _ _ => Eventually.of_forall fun _ => subset_univ _) ?_ hv
  intro i K hk _
  have : IsLocallyFiniteMeasure (v i).val := (v i).property.2.2.2.1
  exact (bundleCompact hk).measure_lt_top



theorem varying (W : ℕ → Set (E N)) (v : ∀ i, Varifold (W i) m) (V : Varifold U m)
    (hd : ∀ K : Set (E N), IsCompact K → K ⊆ U → ∀ᶠ i in atTop, K ⊆ W i) :
    let w : ℕ → Measure (GrassmannBundle U m) := fun i =>
      ((v i).val.map (Prod.map Subtype.val id)).comap (Prod.map Subtype.val id)
    VaguelyConverges atTop w V.val → WeightPortmanteauSpec.conclusions w V := by
  intro w hv
  have : CompactSpace (G N m) := plane_compact N m
  refine expanding w V (fun i => Subtype.val ⁻¹' W i) ?_ ?_ hv
  · intro K hk
    exact (hd _ (hk.image continuous_subtype_val) (by rintro _ ⟨x, _, rfl⟩; exact x.property)).mono
      fun i hi x hx => hi (mem_image_of_mem _ hx)
  intro i K hk hs
  have : IsLocallyFiniteMeasure (v i).val := (v i).property.2.2.2.1
  let j (A : Set (E N)) : GrassmannBundle A m → E N × G N m := Prod.map Subtype.val id
  have hj (A : Set (E N)) (ha : IsOpen A) : IsOpenEmbedding (j A) :=
    ha.isOpenEmbedding_subtypeVal.prodMap .id
  have h₁ := hj U V.property.1
  have h₂ := hj (W i) (v i).property.1
  let T : Set (GrassmannBundle U m) := Prod.fst ⁻¹' K
  have ht : IsCompact T := bundleCompact hk
  have hc := ht.image h₁.continuous
  change (((v i).val.map (j (W i))).comap (j U)) T < ∞
  rw [h₁.measurableEmbedding.comap_apply, Measure.map_apply h₂.continuous.measurable hc.measurableSet]
  apply IsCompact.measure_lt_top
  rw [h₂.isEmbedding.isCompact_iff, image_preimage_eq_of_subset]
  · exact hc
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(⟨z.1.val, hs hz⟩, z.2), rfl⟩

end A056.WeightPortmanteau

