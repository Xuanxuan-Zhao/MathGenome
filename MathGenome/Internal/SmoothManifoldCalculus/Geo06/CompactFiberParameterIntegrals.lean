import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CompactFiberParameterIntegrals
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldOrientations
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothPartitions
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Smooth dependence of oriented integrals of top forms on a compact fiber. -/

set_option autoImplicit false
noncomputable section

namespace Geo06.CompactFiberParameterIntegrals

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.ExteriorData SmoothManifolds.FormPullbackData
  SmoothManifolds.LocalIntegrationData SmoothManifolds.PartitionData
  SmoothManifolds.OrientationData SmoothManifolds.GlobalIntegrationData
  SmoothManifolds.TangentBundleData
open Specs.Geo06.CompactFiberParameterIntegrals
open Specs.Geo06.OrientedIntegration (integralValue)
open Set Filter MeasureTheory Topology
open scoped Topology BigOperators

universe u v

/-- On a compact manifold a fixed finite smooth chart partition computes the
integral of every compact top form. The chart supports are themselves compact. -/
theorem exists_finite_chart_integral_localization
    {n : ℕ} {b : ModelKind} {B : Type u} [TopologicalSpace B] [CompactSpace B]
    (T : SmoothManifold n b B) :
    ∃ (s : Finset B) (c : ↥s → ModelChart n b B)
      (hc : ∀ i, c i ∈ T.smoothStructure.val) (ρ : ↥s → B → ℝ),
      (∀ i, ScalarSmooth T.smoothStructure.val (ρ i)) ∧
      (∀ i, IsCompact (sectionSupport (ρ i))) ∧
      (∀ i, sectionSupport (ρ i) ⊆ (c i).source) ∧
      ∀ (o : Orientation T) (q : SignedCharts T), RepresentsSignedCharts o.val q →
        ∀ (K : FiberCoordinates T) (η : CompactTopForm T),
          integralValue o η =
            ∑ i, coordinateIntegral q K (c i) (hc i) (fun x => ρ i x • η.field x) := by
  classical
  choose e he hx using T.smoothStructure.property.1.1
  let U (x : B) := (e x).source
  have hcover : univ ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U (fun x => (e x).open_source) hcover
  have hsub (x : B) : ∃ i : ↥s, x ∈ U i.val := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs (mem_univ x))
    obtain ⟨his, hxi⟩ := mem_iUnion.mp hi
    exact ⟨⟨i, his⟩, hxi⟩
  obtain ⟨ρ, hρ, hρs⟩ := Geo06.SmoothPartitions.exists_smooth_partition T
    (fun i : ↥s => U i.val) (fun x => (e x.val).open_source) hsub
  refine ⟨s, fun i => e i.val, fun i => he i.val, ρ, hρ.1,
    fun i => isClosed_closure.isCompact, hρs, ?_⟩
  intro o q hq K η
  have hcont (i : ↥s) : Continuous (ρ i) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (continuous_apply (0 : Fin 1)).continuousAt.comp (hρ.1 i x).1
  have hloc : IsLocalization (fun i : ↥s => e i.val) ρ η :=
    ⟨hcont, hρ.2.2.1, hρs, ⟨univ, isOpen_univ, subset_univ _, fun x _ => hρ.2.2.2 x⟩⟩
  simpa only [finsum_eq_sum_of_fintype] using
    (Geo06.OrientedIntegration.localization T o (integralValue o)
      (Geo06.OrientedIntegration.integral_spec o) q hq K
      (fun i : ↥s => e i.val) (fun i => he i.val) ρ η hloc)

section ParameterIntegral

open scoped ContDiff Manifold
/-- Finitely many extensions on fiber neighborhoods can be patched on one
parameter neighborhood using a partition independent of the parameter. -/
theorem extend_smooth_on_compact_slices
    {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {D : Set X} {K : Set Y} (hK : IsCompact K) (f : X × Y → ℝ) (x₀ : X)
    (hloc : ∀ y ∈ K, ∃ U V, IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ y ∈ V ∧
      ∃ g : X × Y → ℝ, ContDiffOn ℝ ∞ g (U ×ˢ V) ∧
        ∀ x ∈ U ∩ D, ∀ z ∈ V ∩ K, g (x, z) = f (x, z)) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      ∃ F : X × Y → ℝ, ContDiffOn ℝ ∞ F (U ×ˢ univ) ∧
        ∀ x ∈ U ∩ D, ∀ y ∈ K, F (x, y) = f (x, y) := by
  classical
  choose U V hU hV hU₀ hVy g hg hgf using fun y : K => hloc y.val y.property
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hV fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hVy ⟨z, hz⟩⟩
  have hc : K ⊆ ⋃ i : ↥s, V i.val := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hz)
    obtain ⟨his, hzi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, his⟩, hzi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, Y))
    hK.isClosed (fun i : ↥s => V i.val) (fun i => hV i.val) hc
  let W := ⋂ i : ↥s, U i.val
  have hW : IsOpen W := isOpen_iInter_of_finite (fun i : ↥s => hU i.val)
  have hW₀ : x₀ ∈ W := mem_iInter.mpr fun i => hU₀ i.val
  have hWU (i : ↥s) : W ⊆ U i.val := iInter_subset (fun j : ↥s => U j.val) i
  let F : X × Y → ℝ := fun z => ∑ i : ↥s, ρ i z.2 * g i.val z
  have hρs (i : ↥s) : ContDiff ℝ ∞ (ρ i : Y → ℝ) :=
    contMDiff_iff_contDiff.mp (ρ i).contMDiff
  have hF : ContDiffOn ℝ ∞ F (W ×ˢ univ) := by
    unfold F
    apply ContDiffOn.sum
    intro i _ z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hzV : z.2 ∈ V i.val
    · exact (hρs i).contDiffAt.comp z contDiffAt_snd |>.mul
        ((hg i.val).contDiffAt (((hU i.val).prod (hV i.val)).mem_nhds
          ⟨hWU i hz.1, hzV⟩))
    · have he : ∀ᶠ y in 𝓝 z.2, ρ i y = 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun ht => hzV (hρ i ht)
      have he' : (fun w : X × Y => ρ i w.2 * g i.val w) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [continuousAt_snd.eventually he] with w hw
        simp [hw]
      exact contDiffAt_const.congr_of_eventuallyEq he'
  refine ⟨W, hW, hW₀, F, hF, ?_⟩
  intro x hx y hy
  unfold F
  calc
    (∑ i : ↥s, ρ i y * g i.val (x, y)) = ∑ i : ↥s, ρ i y * f (x, y) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hyi : y ∈ V i.val
      · rw [hgf i.val x ⟨hWU i hx.1, hx.2⟩ y ⟨hyi, hy⟩]
      · have hzero : ρ i y = 0 := by
          by_contra hne
          exact hyi (hρ i (subset_tsupport _ hne))
        simp [hzero]
    _ = f (x, y) := by rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one hy, one_mul]

/-- Smooth fiber coefficients on an open parameter domain integrate smoothly
when they are supported in a common compact set in the integration variable. -/
theorem contDiffOn_integral_parameter
    {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsLocallyFiniteMeasure μ] {U : Set X} (hU : IsOpen U)
    {K : Set Y} (hK : IsCompact K) (f : X × Y → ℝ)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ))
    (hzero : ∀ x ∈ U, ∀ y ∉ K, f (x, y) = 0) :
    ContDiffOn ℝ ∞ (fun x => ∫ y, f (x, y) ∂μ) U := by
  let g (x : X) (y : Y) := f (x, -y)
  have hg : ContDiffOn ℝ ∞ (Function.uncurry g) (U ×ˢ univ) :=
    hf.comp (contDiffOn_fst.prodMk ((contDiff_neg.comp contDiff_snd).contDiffOn)) (fun x hx => ⟨hx.1, mem_univ _⟩)
  have hnegK : IsCompact ((fun y : Y => -y) '' K) := hK.image continuous_neg
  have hgs (x : X) (y : Y) (hx : x ∈ U) (hy : y ∉ (fun t : Y => -t) '' K) :
      g x y = 0 := hzero x hx (-y) (fun h => hy ⟨-y, h, neg_neg y⟩)
  have h :=
    contDiffOn_convolution_right_with_param_comp
      (ContinuousLinearMap.mul ℝ ℝ) (v := fun _ : X => (0 : Y)) contDiffOn_const
      hU hnegK hgs (locallyIntegrable_const (μ := μ) (1 : ℝ)) hg
  simpa only [convolution, ContinuousLinearMap.mul_apply', one_mul, zero_sub, g, neg_neg] using h

/-- Differentiation of a fixed compact integral with local smooth extensions
at every integration point, including points on the boundary of the chart. -/
theorem exists_smooth_extension_of_compact_integral
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    {D : Set X} {K : Set Y} (hK : IsCompact K) (f : X × Y → ℝ) (x₀ : X)
    (hloc : ∀ y ∈ K, ∃ U V, IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ y ∈ V ∧
      ∃ g : X × Y → ℝ, ContDiffOn ℝ ∞ g (U ×ˢ V) ∧
        ∀ x ∈ U ∩ D, ∀ z ∈ V ∩ K, g (x, z) = f (x, z)) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      ∃ I : X → ℝ, ContDiffOn ℝ ∞ I U ∧
        ∀ x ∈ U ∩ D, I x = ∫ y in K, f (x, y) ∂μ := by
  obtain ⟨W, hW, hW₀, F, hF, hFeq⟩ := extend_smooth_on_compact_slices hK f x₀ hloc
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  let χ : ContDiffBump (0 : Y) := ⟨max r 1, max r 1 + 1, by positivity, by linarith⟩
  let g (t : X × Y) := χ t.2 * F t
  have hg : ContDiffOn ℝ ∞ g (W ×ˢ univ) :=
    (χ.contDiff.comp contDiff_snd).contDiffOn.mul hF
  have hzero (x : X) (_ : x ∈ W) (y : Y) (hy : y ∉ tsupport χ) : g (x, y) = 0 := by
    have hy' : χ y = 0 := by
      by_contra hne
      exact hy (subset_tsupport _ hne)
    simp [g, hy']
  let : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  refine ⟨W, hW, hW₀, fun x => ∫ y in K, g (x, y) ∂μ,
    contDiffOn_integral_parameter (μ.restrict K) hW χ.hasCompactSupport g hg hzero, ?_⟩
  intro x hx
  apply setIntegral_congr_fun hK.measurableSet
  intro y hy
  have hyχ : y ∈ Metric.closedBall (0 : Y) χ.rIn :=
    Metric.closedBall_subset_closedBall (le_max_left r 1) (hr hy)
  change χ y * F (x, y) = _
  rw [χ.one_of_mem_closedBall hyχ, one_mul, hFeq x hx y hy]

end ParameterIntegral

open scoped ContDiff

private theorem signed_weight_extension
    {n : ℕ} {a : ModelKind} {F : Type u} [TopologicalSpace F]
    {S : SmoothManifold n a F} (c : ModelChart n a F)
    (hc : c ∈ S.smoothStructure.val) (q : SignedCharts S)
    (ρ : F → ℝ) (hρ : ScalarSmooth S.smoothStructure.val ρ) (p : c.source) :
    ∃ V : Set (Euclidean n), IsOpen V ∧ (c p.val).val ∈ V ∧
      ∃ w : Euclidean n → ℝ, ContDiffOn ℝ ∞ w V ∧
        ∀ z : c.source, (c z.val).val ∈ V →
          w (c z.val).val = signValue (q.sign c hc z) * ρ z.val := by
  obtain ⟨W, hW, hpW, w, hw, hweq⟩ :=
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (hρ p.val)).2 c hc p.property
  have hchart : Topology.IsEmbedding (fun z : c.source => (c z.val).val) :=
    IsEmbedding.subtypeVal.comp
      (IsEmbedding.subtypeVal.comp c.toHomeomorphSourceTarget.isEmbedding)
  have heq : ∀ᶠ z : c.source in 𝓝 p,
      w (c z.val).val = ρ z.val ∧ q.sign c hc z = q.sign c hc p := by
    exact (continuous_subtype_val.continuousAt.eventually hweq).and
      ((q.locallyConstant c hc).eventually_eq p)
  rw [hchart.isInducing.nhds_eq_comap] at heq
  obtain ⟨A, hA, hAe⟩ := Filter.mem_comap.mp heq
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp (inter_mem hA (hW.mem_nhds hpW))
  refine ⟨V, hV, hpV, fun y => signValue (q.sign c hc p) * w y,
    contDiffOn_const.mul (hw.mono fun _ hy => (hVsub hy).2), ?_⟩
  intro z hz
  obtain ⟨hwz, hqz⟩ := hAe ((hVsub hz).1 : (c z.val).val ∈ A)
  change signValue (q.sign c hc p) * w (c z.val).val = _
  rw [hwz, hqz]

/-- A localized signed coefficient is integrated over the ambient image of the
closed support of its weight. This compact set lies in the chart model. -/
private theorem chart_integral_local_extension
    {m n : ℕ} {a : ModelKind} {F : Type u} [TopologicalSpace F]
    {S : SmoothManifold n a F} (q : SignedCharts S) (K : FiberCoordinates S)
    (c : ModelChart n a F) (hc : c ∈ S.smoothStructure.val)
    (ρ : F → ℝ) (hρ : ScalarSmooth S.smoothStructure.val ρ)
    (hcompact : IsCompact (sectionSupport ρ)) (hsub : sectionSupport ρ ⊆ c.source)
    {D : Set (Euclidean m)} (ξ : D → CompactTopForm S) (t : D)
    (hlocal : ∀ p : c.source,
      ∃ W : Set (Euclidean m × Euclidean n), IsOpen W ∧ (t.val, (c p.val).val) ∈ W ∧
        ∃ g : Euclidean m × Euclidean n → ℝ, ContDiffOn ℝ ∞ g W ∧
          ∀ (s : D) (z : c.source), (s.val, (c z.val).val) ∈ W →
            g (s.val, (c z.val).val) = topCoefficient K c hc z.val z.property (ξ s).field) :
    HasLocalContDiffExtensionAt ⊤ Subtype.val
      (fun s : D => coordinateIntegral q K c hc (fun p => ρ p • (ξ s).field p)) t := by
  classical
  let L := (fun p : F => (c p).val) '' sectionSupport ρ
  have hL : IsCompact L := hcompact.image_of_continuousOn
    ((continuous_subtype_val.comp_continuousOn c.continuousOn).mono hsub)
  have hmodel : L ⊆ modelSet n a := fun _ ⟨p, _, hp⟩ => hp ▸ (c p).property
  let f (x : Euclidean m × Euclidean n) : ℝ :=
    if hx : x.1 ∈ D then
      signedCoordinateCoefficient q K c hc (fun z => ρ z • (ξ ⟨x.1, hx⟩).field z) x.2
    else 0
  have hf (s : D) (p : c.source) :
      f (s.val, (c p.val).val) =
        (signValue (q.sign c hc p) * ρ p.val) *
          topCoefficient K c hc p.val p.property (ξ s).field := by
    simp only [f, dite_eq_left s.property,
      SmoothManifolds.LocalIntegrationResults.signedCoefficient_at q K c hc _ p,
      SmoothManifolds.GlobalConstructionResults.topCoefficient_weight, mul_assoc]
  obtain ⟨U, hU, htU, I, hI, heq⟩ :=
    exists_smooth_extension_of_compact_integral (volume.restrict (modelSet n a))
      hL f t.val (D := D) (by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := hy
      let z : c.source := ⟨p, hsub hp⟩
      obtain ⟨W, hW, hzW, g, hg, hgeq⟩ := hlocal z
      obtain ⟨U, V, hU, htU, hV, hzV, hUV⟩ := mem_nhds_prod_iff'.mp (hW.mem_nhds hzW)
      obtain ⟨A, hA, hzA, w, hw, hweq⟩ := signed_weight_extension c hc q ρ hρ z
      refine ⟨U, V ∩ A, hU, hV.inter hA, htU, ⟨hzV, hzA⟩,
        fun x => w x.2 * g x,
        (hw.comp contDiffOn_snd (fun _ hx => hx.2.2)).mul
          (hg.mono fun _ hx => hUV ⟨hx.1, hx.2.1⟩), ?_⟩
      intro s hs y hy
      obtain ⟨p', hp', rfl⟩ := hy.2
      let z' : c.source := ⟨p', hsub hp'⟩
      change w (c z'.val).val * g (s, (c z'.val).val) = f (s, (c z'.val).val)
      rw [hf ⟨s, hs.2⟩ z', hweq z' hy.1.2, hgeq ⟨s, hs.2⟩ z' (hUV ⟨hs.1, hy.1.1⟩)])
  refine ⟨U, hU, htU, I, hI, ?_⟩
  intro s hs
  change I s.val = ∫ y, signedCoordinateCoefficient q K c hc
    (fun p => ρ p • (ξ s).field p) y
  rw [heq s.val ⟨hs, s.property⟩, Measure.restrict_restrict_of_subset hmodel]
  simp only [f, dite_eq_left s.property]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  by_contra hne
  obtain ⟨p, hp, _, rfl⟩ :=
    SmoothManifolds.LocalIntegrationResults.signedCoefficient_nonzero q K c hc _ y hne
  exact hy ⟨p, (SmoothManifolds.GlobalConstructionResults.weight_support
    (ξ s).field ρ hp).1, rfl⟩

theorem compact_top_form_integral_local_extension :
    compact_top_form_integral_local_extensionType.{u} := by
  classical
  intro m n a F _ _ S q D ξ hlocal t
  obtain ⟨s, c, hc, ρ, hρ, hcompact, hsub, hsum⟩ := exists_finite_chart_integral_localization S
  obtain ⟨σ, hσ, _⟩ := (Geo06.ManifoldOrientations.signed_charts S q.val).mp q.property
  obtain ⟨K⟩ := Geo06.TangentBundleStructure.fiberCoordinates_exists S
  have hext (i : ↥s) := chart_integral_local_extension σ K (c i) (hc i) (ρ i)
    (hρ i) (hcompact i) (hsub i) ξ t (hlocal K (c i) (hc i) t)
  choose U hU htU g hg hgeq using hext
  let V := ⋂ i : ↥s, U i
  have hVU (i : ↥s) : V ⊆ U i := iInter_subset U i
  refine ⟨V, isOpen_iInter_of_finite hU, mem_iInter.mpr htU,
    fun x => ∑ i : ↥s, g i x, ContDiffOn.sum (fun i _ => (hg i).mono (hVU i)), ?_⟩
  intro x hx
  change (∑ i : ↥s, g i x.val) = integralValue q (ξ x)
  rw [hsum q σ hσ K (ξ x)]
  exact Finset.sum_congr rfl (fun i _ => hgeq i x (hVU i hx))

end Geo06.CompactFiberParameterIntegrals
