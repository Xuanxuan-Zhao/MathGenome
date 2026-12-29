import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.TestApproximation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SmoothConvolution
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
open MeasureTheory Filter Topology Metric ContinuousLinearMap
open scoped ContDiff Convolution
namespace A056.TestApproximation
open Smoothing
variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

private abbrev avg (f : E d → V) := smooth (byFunction Set.univ f)

omit [FiniteDimensional ℝ V] in
private lemma support_avg (f : E d → V) {r t : ℝ} (ht : 0 < t) (h : t < r) :
    tsupport (avg f t) ⊆ cthickening r (tsupport f) := by
  apply closure_minimal _ isClosed_cthickening
  intro x hx
  by_contra hn
  apply hx
  unfold avg smooth byFunction
  have hz : (fun y => scaledMollifier d t (x-y) • f y) = (fun _ => (0 : V)) := by
    funext y
    by_cases hy : y ∈ tsupport f
    · have hk : y ∉ tsupport (fun z => scaledMollifier d t (x-z)) := by
        intro hm
        have hd := mem_closedBall.mp (kernel_support ht x hm)
        exact hn (mem_cthickening_of_dist_le x y r _ hy (by rw [dist_comm]; exact hd.trans h.le))
      rw [show scaledMollifier d t (x-y) = 0 from image_eq_zero_of_notMem_tsupport (f := fun z => scaledMollifier d t (x-z)) hk, zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport hy, smul_zero]
  rw [hz, integral_zero]

private lemma avg_props {f : E d → V} (hf : Continuous f) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (avg f t) ∧ ((∀ x, ‖f x‖ ≤ 1) → ∀ x, ‖avg f t x‖ ≤ 1) := by
  obtain ⟨hs, _, hn, _, _, hc, hi, he⟩ := scaledMollifier_properties d t ht
  unfold avg
  rw [smooth_eq_conv _ MeasurableSet.univ, Set.indicator_univ]
  refine ⟨hc.contDiff_convolution_left _ hs hf.locallyIntegrable, ?_⟩
  intro hb x
  have ha := hc.convolutionExists_left (lsmul ℝ ℝ) hs.continuous
    (hf.locallyIntegrable (μ := volume)) x
  rw [convolution_def]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono ha.integrable.norm hi ?_).trans he.le)
  intro y
  simp only [lsmul_apply, norm_smul, Real.norm_of_nonneg (hn y)]
  exact mul_le_of_le_one_right (hn y) (hb _)

omit [FiniteDimensional ℝ V] in
private lemma avg_deriv {f : E d → V} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (avg f t) = avg (fderiv ℝ f) t := by
  unfold avg
  rw [smooth_eq_conv _ MeasurableSet.univ, Set.indicator_univ,
    smooth_eq_conv _ MeasurableSet.univ, Set.indicator_univ]
  funext x
  exact (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    ((scaledMollifier_properties d t ht).1.continuous.locallyIntegrable (μ := volume)) hf x).fderiv

private lemma eventual_avg {U : Set (E d)} (ho : IsOpen U) {f : E d → V}
    (hf : Continuous f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ U)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), HasCompactSupport (avg f t) ∧ tsupport (avg f t) ⊆ U ∧
      ∀ x, dist (avg f t x) (f x) < ε := by
  obtain ⟨r, hr, hu⟩ := hc.isCompact.exists_cthickening_subset_open ho hs
  have hk : IsCompact (cthickening r (tsupport f)) := hc.isCompact.cthickening
  have ha := Metric.tendstoUniformlyOn_iff.mp
    (Smoothing.uniform Set.univ f isOpen_univ hf.continuousOn _ hk (Set.subset_univ _)) ε he
  filter_upwards [ha, self_mem_nhdsWithin,
    (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with t ht hp htr
  have hsub := support_avg f hp htr
  refine ⟨hk.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hu, fun x => ?_⟩
  by_cases hx : x ∈ cthickening r (tsupport f)
  · rw [dist_comm]
    exact ht x hx
  · rw [image_eq_zero_of_notMem_tsupport (mt (@hsub x) hx),
      image_eq_zero_of_notMem_tsupport (mt (@self_subset_cthickening _ _ r (tsupport f) x) hx),
      dist_self]
    exact he

theorem continuousApprox : Spec.continuousApprox := by
  intro d V _ _ _ U ho f hf hc hs ε he
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hk, hu, hd⟩ := (hp.and
    (eventual_avg ho hf hc hs he)).exists
  exact ⟨_, (avg_props hf ht).1, hk, hu, (avg_props hf ht).2, hd⟩

theorem c1Approx : Spec.c1Approx := by
  intro d V _ _ _ U ho f hf hc hs ε he
  have hd := eventual_avg ho (hf.continuous_fderiv one_ne_zero)
    (hc.fderiv ℝ) ((tsupport_fderiv_subset ℝ).trans hs) he
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ⟨hk, hu, ha⟩, _, _, hb⟩ := (hp.and
    ((eventual_avg ho hf.continuous hc hs he).and hd)).exists
  refine ⟨_, (avg_props hf.continuous ht).1, hk, hu, (avg_props hf.continuous ht).2, fun x => ⟨ha x, ?_⟩⟩
  rw [avg_deriv hf hc ht]
  exact hb x

private lemma countable_selection {α β : Type*} [MetricSpace β]
    [SecondCountableTopology β] (j : α → β) :
    ∃ s : Set α, s.Countable ∧ ∀ a ε, 0 < ε → ∃ b ∈ s, dist (j b) (j a) < ε := by
  choose rep hrep using fun y : Set.range j => y.property
  obtain ⟨D, hc, hd⟩ := TopologicalSpace.exists_countable_dense (Set.range j)
  refine ⟨rep '' D, hc.image _, fun a ε he => ?_⟩
  obtain ⟨y, hy, hm⟩ := Metric.dense_iff.mp hd ⟨j a, a, rfl⟩ ε he
  refine ⟨rep y, Set.mem_image_of_mem _ hm, ?_⟩
  rw [hrep]
  exact hy

private def tests (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : Set (E d)) : Set (E d → V) :=
  {g | ContDiff ℝ ∞ g ∧ tsupport g ⊆ L ∧ ∀ x, ‖g x‖ ≤ 1}

private lemma select_tests (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {L : Set (E d)} (hl : IsCompact L) :
    ∃ S : Set (E d → V), S.Countable ∧ S ⊆ tests V L ∧
      ∀ g ∈ tests V L, ∀ ε : ℝ, 0 < ε → ∃ h ∈ S, ∀ x,
        dist (h x) (g x) < ε ∧ dist (fderiv ℝ h x) (fderiv ℝ g x) < ε := by
  let _ := isCompact_iff_compactSpace.mp hl
  let j : tests V L → C(↥L, V) × C(↥L, E d →L[ℝ] V) := fun g =>
    (⟨fun x => g.val x, g.property.1.continuous.comp continuous_subtype_val⟩,
     ⟨fun x => fderiv ℝ g.val x,
       (g.property.1.continuous_fderiv (by simp)).comp continuous_subtype_val⟩)
  obtain ⟨s, hs, ha⟩ := countable_selection j
  refine ⟨Subtype.val '' s, hs.image _, ?_, ?_⟩
  · rintro _ ⟨g, _, rfl⟩
    exact g.property
  intro g hg ε he
  obtain ⟨h, hh, hd⟩ := ha ⟨g,hg⟩ ε he
  refine ⟨h.val, Set.mem_image_of_mem _ hh, fun x => ?_⟩
  by_cases hx : x ∈ L
  · rw [Prod.dist_eq, max_lt_iff] at hd
    exact ⟨(ContinuousMap.dist_apply_le_dist (⟨x,hx⟩ : L)).trans_lt hd.1,
      (ContinuousMap.dist_apply_le_dist (⟨x,hx⟩ : L)).trans_lt hd.2⟩
  · have hz (u : E d → V) (hu : u ∈ tests V L) : u x = 0 ∧ fderiv ℝ u x = 0 := by
      have hn : x ∉ tsupport u := fun h => hx (hu.2.1 h)
      exact ⟨image_eq_zero_of_notMem_tsupport hn,
        image_eq_zero_of_notMem_tsupport (fun h => hn (tsupport_fderiv_subset ℝ h))⟩
    rw [(hz g hg).1, (hz g hg).2, (hz h.val h.property).1, (hz h.val h.property).2,
      dist_self, dist_self]
    exact ⟨he, he⟩

private lemma half_triangle {X : Type*} [MetricSpace X] {a b c : X} {ε : ℝ}
    (h : dist a b < ε / 2) (k : dist b c < ε / 2) : dist a c < ε :=
  (dist_triangle a b c).trans_lt ((add_lt_add h k).trans_eq (add_halves ε))

theorem countableApprox : Spec.countableApprox := by
  intro d V _ _ _ U ho K hk hu
  choose r hr hsub using fun i => (hk i).exists_cthickening_subset_open ho (hu i)
  let L := fun i => cthickening (r i) (K i)
  have hl (i) : IsCompact (L i) := (hk i).cthickening
  choose S hs ht ha using fun i => select_tests V (hl i)
  refine ⟨⋃ i, S i, Set.countable_iUnion hs, ?_, ?_⟩
  · intro g hg
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg
    obtain ⟨hd, hm, hb⟩ := ht i hi
    exact ⟨hd, (hl i).of_isClosed_subset (isClosed_tsupport _) hm, hm.trans (hsub i), hb⟩
  intro i
  have hi : K i ⊆ interior (L i) :=
    (self_subset_thickening (hr i) _).trans (thickening_subset_interior_cthickening _ _)
  refine ⟨L i, hl i, hi, hsub i, ?_⟩
  intro f hf hfk hb ε he
  obtain ⟨g, hg, _, hgl, hgb, hgf⟩ := c1Approx isOpen_interior f hf
    ((hk i).of_isClosed_subset (isClosed_tsupport _) hfk) (hfk.trans hi) _ (half_pos he)
  obtain ⟨h, hh, hhg⟩ := ha i g ⟨hg, hgl.trans interior_subset, hgb hb⟩ _ (half_pos he)
  refine ⟨h, Set.mem_iUnion.mpr ⟨i, hh⟩, (ht i hh).2.1, fun x => ?_⟩
  exact ⟨half_triangle (hhg x).1 (hgf x).1,
    half_triangle (hhg x).2 (hgf x).2⟩

end A056.TestApproximation
