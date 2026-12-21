import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.SmoothParameterIntegral
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Manifolds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.PartitionOfUnity

open Set Filter MeasureTheory
open scoped ContDiff Manifold Topology

namespace GeoEleven

variable {P E V : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

section Integration

variable [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [IsFiniteMeasure μ]

private theorem integrable_continuous_parameter {B : Type*} [NormedAddCommGroup B]
    {g : P → B} (hg : Continuous g) : Integrable g μ := by
  simpa only [IntegrableOn, Measure.restrict_univ] using
    hg.continuousOn.integrableOn_compact (μ := μ) isCompact_univ

private theorem integral_hasFDerivAt_of_continuous_family {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {W : Set E} (hW : IsOpen W) {f : P → E → B} {d : P → E → E →L[ℝ] B}
    (hf : ContinuousOn (fun q : P × E => f q.1 q.2) (univ ×ˢ W))
    (hd : ContinuousOn (fun q : P × E => d q.1 q.2) (univ ×ˢ W))
    (hder : ∀ p x, x ∈ W → HasFDerivAt (f p) (d p x) x) {x : E} (hx : x ∈ W) :
    HasFDerivAt (fun y => ∫ p, f p y ∂μ) (∫ p, d p x ∂μ) x := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds hx)
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_closedBall x r)).bddAbove_image
    (hd.mono (prod_mono_right hrW)).norm
  have hfi (y : E) (hy : y ∈ W) : Integrable (fun p => f p y) μ :=
    integrable_continuous_parameter μ <| continuousOn_univ.mp <|
      hf.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun p _ => ⟨mem_univ p, hy⟩)
  have hdi : Integrable (fun p => d p x) μ :=
    integrable_continuous_parameter μ <| continuousOn_univ.mp <|
      hd.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun p _ => ⟨mem_univ p, hx⟩)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y p => f p y) (F' := fun y p => d p y) (bound := fun _ => C)
    (Metric.ball_mem_nhds x hr) ?_ (hfi x hx) hdi.aestronglyMeasurable ?_
    (integrable_const C) ?_
  · filter_upwards [hW.mem_nhds hx] with y hy using (hfi y hy).aestronglyMeasurable
  · refine Eventually.of_forall fun p y hy => hC ?_
    exact mem_image_of_mem (fun q : P × E => ‖d q.1 q.2‖)
      (show (p, y) ∈ univ ×ˢ Metric.closedBall x r from ⟨mem_univ p, Metric.ball_subset_closedBall hy⟩)
  · exact Eventually.of_forall fun p y hy => hder p y (hrW (Metric.ball_subset_closedBall hy))

private theorem integral_partialTaylor [CompleteSpace V] {W : Set E} (hW : IsOpen W)
    {f : P → E → V} {D : P → E → FormalMultilinearSeries ℝ E V}
    (h : HasContinuousPartialTaylorOn f D univ W) :
    HasFTaylorSeriesUpToOn ∞ (fun x => ∫ p, f p x ∂μ)
      (fun x n => ∫ p, D p x n ∂μ) W := by
  let C (n : ℕ) := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) V
  have hder (n : ℕ) (x : E) (hx : x ∈ W) :=
    integral_hasFDerivAt_of_continuous_family μ hW (h.2 n)
      ((C n).continuous.comp_continuousOn (h.2 (n+1)))
      (fun p y hy => ((h.1 p (mem_univ p)).fderivWithin n (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n) y hy).hasFDerivAt
        (hW.mem_nhds hy)) hx
  constructor
  · intro x hx
    change continuousMultilinearCurryFin0 ℝ E V (∫ p, D p x 0 ∂μ) = _
    exact ((continuousMultilinearCurryFin0 ℝ E V).toLinearIsometry.integral_comp_comm
      (μ := μ) (fun p => D p x 0)).symm.trans
      (integral_congr_ae (Eventually.of_forall fun p => (h.1 p (mem_univ p)).zero_eq x hx))
  · intro n _ x hx
    change HasFDerivWithinAt (fun y => ∫ p, D p y n ∂μ)
      ((C n) (∫ p, D p x (n+1) ∂μ)) W x
    have hcomm := LinearIsometry.integral_comp_comm (𝕜 := ℝ) (μ := μ)
      (E := E [×(n+1)]→L[ℝ] V) (F := E →L[ℝ] E [×n]→L[ℝ] V)
      (C n).toLinearIsometry (fun p => D p x n.succ)
    exact (hder n x hx).hasFDerivWithinAt.congr_fderiv hcomm
  · exact fun n _ x hx => (hder n x hx).continuousAt.continuousWithinAt

end Integration

omit [CompactSpace P] [T2Space P] [FiniteDimensional ℝ E] in
private theorem partialTaylor_zero {U : Set P} {W : Set E} :
    HasContinuousPartialTaylorOn (0 : P → E → V) 0 U W := by
  constructor
  · intro p hp
    constructor
    · simp
    · intro n hn x hx
      have hz : (0 : E [×(n+1)]→L[ℝ] V).curryLeft = 0 := by
        ext v m
        rfl
      change HasFDerivWithinAt (fun _ => (0 : E [×n]→L[ℝ] V)) _ W x
      convert hasFDerivWithinAt_const (𝕜 := ℝ) (c := (0 : E [×n]→L[ℝ] V)) x W using 1
    · intro n hn
      exact continuousOn_const
  · intro n
    exact continuousOn_const

omit [CompactSpace P] [T2Space P] [FiniteDimensional ℝ E] in
private theorem partialTaylor_smul {U : Set P} {W : Set E}
    {f : P → E → V} {D : P → E → FormalMultilinearSeries ℝ E V}
    {a : P → ℝ} (ha : Continuous a) (hU : IsOpen U) (hsupp : tsupport a ⊆ U)
    (h : HasContinuousPartialTaylorOn f D U W) :
    HasContinuousPartialTaylorOn (fun p x => a p • f p x) (fun p x n => a p • D p x n)
      univ W := by
  constructor
  · intro p _
    by_cases hp : p ∈ U
    · have H := (h.1 p hp).continuousLinearMap_comp (a p • ContinuousLinearMap.id ℝ V)
      have he : (fun x k => (a p • ContinuousLinearMap.id ℝ V).compContinuousMultilinearMap
          (D p x k)) = (fun x k => a p • D p x k) := by
        funext x k
        ext m
        rfl
      rwa [he] at H
    · have hz : a p = 0 := notMem_tsupport_iff_eventuallyEq.mp (fun hh => hp (hsupp hh)) |>.eq_of_nhds
      simp only [hz, zero_smul]
      exact (partialTaylor_zero (P := P) (E := E) (V := V) (U := univ) (W := W)).1 p (mem_univ p)
  · intro n q hq
    by_cases hp : q.1 ∈ U
    · apply ContinuousWithinAt.mono_of_mem_nhdsWithin
        ((ha.comp continuous_fst).continuousWithinAt.smul (h.2 n q ⟨hp, hq.2⟩))
      exact inter_mem (mem_nhdsWithin_of_mem_nhds ((hU.preimage continuous_fst).mem_nhds hp))
        (mem_of_superset self_mem_nhdsWithin fun _ hy => hy.2)
    · have hz := notMem_tsupport_iff_eventuallyEq.mp (fun hh => hp (hsupp hh))
      have heq : (fun r : P × E => a r.1 • D r.1 r.2 n) =ᶠ[𝓝 q] fun _ => 0 :=
        (continuous_fst.continuousAt.eventually hz).mono fun r hr => by simp [hr]
      exact continuousWithinAt_const.congr_of_eventuallyEq
        (heq.filter_mono nhdsWithin_le_nhds) heq.eq_of_nhds

omit [CompactSpace P] [T2Space P] [FiniteDimensional ℝ E] in
private theorem partialTaylor_sum {ι : Type*} (t : Finset ι) {U : Set P} {W : Set E}
    {f : ι → P → E → V} {D : ι → P → E → FormalMultilinearSeries ℝ E V}
    (h : ∀ i ∈ t, HasContinuousPartialTaylorOn (f i) (D i) U W) :
    HasContinuousPartialTaylorOn (∑ i ∈ t, f i) (∑ i ∈ t, D i) U W := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using partialTaylor_zero
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h₁ := h i (Finset.mem_insert_self i t)
    have h₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact ⟨fun p hp => (h₁.1 p hp).add (h₂.1 p hp), fun n => (h₁.2 n).add (h₂.2 n)⟩

omit [FiniteDimensional ℝ E] in
private theorem localPartialSmoothExtensions_glue
    {f : P → E → V} {s : Set E} {x : E}
    (hf : ∀ p : P, ∃ (U : Set P) (W : Set E) (g : P → E → V)
      (D : P → E → FormalMultilinearSeries ℝ E V),
      IsOpen U ∧ p ∈ U ∧ IsOpen W ∧ x ∈ W ∧
      HasContinuousPartialTaylorOn g D U W ∧ ∀ q ∈ U, EqOn (g q) (f q) (s ∩ W)) :
    ∃ (W : Set E) (g : P → E → V) (D : P → E → FormalMultilinearSeries ℝ E V),
      IsOpen W ∧ x ∈ W ∧ HasContinuousPartialTaylorOn g D univ W ∧
      ∀ p, EqOn (g p) (f p) (s ∩ W) := by
  classical
  choose U W g D hU hp hW hxW hTaylor heq using hf
  have hc : (univ : Set P) ⊆ ⋃ p, U p := fun p _ => mem_iUnion.mpr ⟨p, hp p⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU hc
  have hc' : (univ : Set P) ⊆ ⋃ i : t, U i := by
    intro p h
    obtain ⟨i, hi, hp'⟩ := mem_iUnion₂.mp (ht h)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hp'⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    isClosed_univ (fun i : t => U i) (fun i => hU i) (locallyFinite_of_finite _) hc'
  let O := ⋂ i : t, W i
  have hOW (i : t) : O ⊆ W i := iInter_subset _ i
  have hsum (p : P) : ∑ i : t, ρ i p = 1 := by
    rw [← ρ.sum_eq_one (mem_univ p), finsum_eq_sum_of_fintype]
  let G (i : t) (p : P) (y : E) := ρ i p • g i p y
  let T (i : t) (p : P) (y : E) (n : ℕ) := ρ i p • D i p y n
  refine ⟨O, ∑ i, G i, ∑ i, T i, isOpen_iInter_of_finite (fun i => hW i),
    mem_iInter.mpr (fun i => hxW i), partialTaylor_sum Finset.univ ?_, ?_⟩
  · intro i _
    exact partialTaylor_smul (ρ i).continuous (hU i) (hρ i)
      ⟨fun p hp => (hTaylor i).1 p hp |>.mono (hOW i),
        fun n => ((hTaylor i).2 n).mono (prod_mono_right (hOW i))⟩
  · intro p y hy
    simp only [Finset.sum_apply, G]
    rw [← one_smul ℝ (f p y), ← hsum p, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : p ∈ U i
    · rw [heq i p hi ⟨hy.1, hOW i hy.2⟩]
    · have hz : ρ i p = 0 := notMem_tsupport_iff_eventuallyEq.mp
          (fun hh => hi (hρ i hh)) |>.eq_of_nhds
      simp [hz]

open Specs.GeoEleven.SmoothParameterIntegral

private theorem integral_coordinate_at [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) [IsFiniteMeasure μ] [CompleteSpace V]
    {s : Set E} {f : P → E → V} {a : P → ℝ} {x : E}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (ha : Continuous a)
    (hf : ∀ p : P, ∃ (U : Set P) (W : Set E) (g : P → E → V)
      (D : P → E → FormalMultilinearSeries ℝ E V),
      IsOpen U ∧ p ∈ U ∧ IsOpen W ∧ x ∈ W ∧
      HasContinuousPartialTaylorOn g D U W ∧ ∀ q ∈ U, EqOn (g q) (f q) (s ∩ W)) :
    HasSmoothExtensionAt (fun y => ∫ p, a p • f p y ∂μ) s x ∧
    ∀ n : ℕ, Integrable (fun p => a p • iteratedFDerivWithin ℝ n (f p) s x) μ ∧
      iteratedFDerivWithin ℝ n (fun y => ∫ p, a p • f p y ∂μ) s x =
        ∫ p, a p • iteratedFDerivWithin ℝ n (f p) s x ∂μ := by
  obtain ⟨W, g, D, hW, hxW, hg, heq⟩ := localPartialSmoothExtensions_glue hf
  let G (y : E) := ∫ p, a p • g p y ∂μ
  have hT := integral_partialTaylor μ hW
    (partialTaylor_smul ha isOpen_univ (subset_univ _) hg)
  have hEq : EqOn G (fun y => ∫ p, a p • f p y ∂μ) (s ∩ W) := by
    intro y hy
    exact integral_congr_ae (Eventually.of_forall fun p => congrArg (a p • ·) (heq p hy))
  refine ⟨⟨W, G, hW, hxW, hT.contDiffOn, hEq, hEq ⟨hx, hxW⟩⟩, fun n => ?_⟩
  have huniq := hs.inter hW
  have hx' : x ∈ s ∩ W := ⟨hx, hxW⟩
  have hD (p : P) : D p x n = iteratedFDerivWithin ℝ n (f p) s x := by
    rw [← iteratedFDerivWithin_inter_open hW hxW]
    exact (((hg.1 p (mem_univ p)).mono inter_subset_right).congr (heq p).symm)
      |>.eq_iteratedFDerivWithin_of_uniqueDiffOn
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl n) huniq hx'
  have hInt : Integrable (fun p => a p • D p x n) μ :=
    integrable_continuous_parameter μ <| ha.smul <| continuousOn_univ.mp <|
      (hg.2 n).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun p _ => ⟨mem_univ p, hxW⟩)
  have hAE : ∀ᵐ p ∂μ, a p • D p x n = a p • iteratedFDerivWithin ℝ n (f p) s x :=
    Eventually.of_forall fun p => congrArg (a p • ·) (hD p)
  refine ⟨hInt.congr hAE, ?_⟩
  rw [← iteratedFDerivWithin_inter_open hW hxW,
    ← ((hT.mono inter_subset_right).congr hEq.symm).eq_iteratedFDerivWithin_of_uniqueDiffOn
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl n) huniq hx']
  exact integral_congr_ae hAE

theorem integral_contDiffOn_and_iteratedFDerivWithin :
    integral_contDiffOn_and_iteratedFDerivWithinType := by
  intro P E V _ _ _ _ _ _ _ _ _ _ _ μ _ s f a hs hf ha
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  have patch (x : E) (hx : x ∈ s) := integral_coordinate_at μ hs hx ha (fun p => hf p x hx)
  exact ⟨fun x hx => (patch x hx).1,
    fun x hx => smoothExtensionAt_contDiffWithinAt (patch x hx).1,
    fun n x hx => (patch x hx).2 n⟩

omit [CompactSpace P] [T2Space P] [FiniteDimensional ℝ E] in
private theorem partialTaylor_of_ambient {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {b : P → A} {U : Set P} {W : Set E} {O : Set (A × E)} {g : A × E → V}
    (hb : ContinuousOn b U) (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O)
    (hm : MapsTo (fun q : P × E => (b q.1, q.2)) (U ×ˢ W) O) :
    ∃ D, HasContinuousPartialTaylorOn (fun p x => g (b p, x)) D U W := by
  let l : E →L[ℝ] A × E := (0 : E →L[ℝ] A).prod (ContinuousLinearMap.id ℝ E)
  let e (p : P) : E →ᴬ[ℝ] A × E :=
    ContinuousAffineMap.const ℝ E (b p, (0 : E)) + l.toContinuousAffineMap
  have he (p : P) (x : E) : e p x = (b p, x) := by simp [e, l]
  have hl (p : P) : (e p).contLinear = l := by simp [e]
  let F := ftaylorSeriesWithin ℝ g O
  have hF := hg.ftaylorSeriesWithin hO.uniqueDiffOn
  refine ⟨fun p x n => (F (b p, x) n).compContinuousLinearMap (fun _ => l), ?_, ?_⟩
  · intro p hp
    have H := (hF.comp_continuousAffineMap (e p)).mono
      (show W ⊆ e p ⁻¹' O from fun x hx => by simpa [he] using hm (show (p, x) ∈ U ×ˢ W from ⟨hp, hx⟩))
    simpa only [hl, Function.comp_def, he] using H
  · intro n
    exact (ContinuousMultilinearMap.compContinuousLinearMapL (F := V)
      (fun _ : Fin n => l)).continuous.comp_continuousOn
      ((hF.cont n (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).comp
        ((hb.comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
          continuous_snd.continuousOn) hm)

section Charts

variable {M A H K : Type*} [TopologicalSpace M] [TopologicalSpace H] [TopologicalSpace K]
  [ChartedSpace H P] [ChartedSpace K M] [NormedAddCommGroup A] [NormedSpace ℝ A]
  {I : ModelWithCorners ℝ A H} {J : ModelWithCorners ℝ E K} {f : P × M → V}

omit [CompactSpace P] [T2Space P] [FiniteDimensional ℝ E] in
private theorem partialTaylor_in_coordinate_germ
    (hf : AmbientSmooth (I.prod J) 𝓘(ℝ, V) f)
    {u : E → M} {s W : Set E} {y : E} {k : E → E} {z : M}
    (hW : IsOpen W) (hy : y ∈ W) (hk : ContDiffOn ℝ ∞ k W)
    (hyz : k y = extChartAt J z z)
    (hagree : ∀ t ∈ s ∩ W, k t ∈ (extChartAt J z).target ∧ (extChartAt J z).symm (k t) = u t)
    (p : P) :
    ∃ (U : Set P) (W' : Set E) (g : P → E → V) (D : P → E → FormalMultilinearSeries ℝ E V),
      IsOpen U ∧ p ∈ U ∧ IsOpen W' ∧ y ∈ W' ∧
      HasContinuousPartialTaylorOn g D U W' ∧ ∀ q ∈ U, EqOn (g q) (fun t => f (q, u t)) (s ∩ W') := by
  have h := hf.2 (p, z) (mem_univ _)
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, preimage_univ,
    inter_univ, PartialEquiv.refl_coe, Function.id_comp, extChartAt_prod,
    PartialEquiv.prod_target] at h
  obtain ⟨O, g, hO, hxO, hg, heq, _⟩ := h
  have hcenter : (extChartAt I p p, extChartAt J z z) ∈ O := hxO
  obtain ⟨B, N, hB, hN, hpB, hzN, hBN⟩ := isOpen_prod_iff.mp hO _ _ hcenter
  let U := (extChartAt I p).source ∩ (extChartAt I p) ⁻¹' B
  let W' := W ∩ k ⁻¹' N
  let G (r : A × E) := g (r.1, k r.2)
  have hpU : p ∈ U := ⟨mem_extChartAt_source p, hpB⟩
  have hU : IsOpen U :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) hB
  have hW' : IsOpen W' := hk.continuousOn.isOpen_inter_preimage hW hN
  have hm : MapsTo (fun q : P × E => (extChartAt I p q.1, q.2)) (U ×ˢ W') (B ×ˢ W') :=
    fun q hq => ⟨hq.1.2, hq.2⟩
  have hG : ContDiffOn ℝ ∞ G (B ×ˢ W') :=
    hg.comp (contDiff_fst.contDiffOn.prodMk
      (hk.comp contDiff_snd.contDiffOn (fun _ h => h.2.1))) (fun r hr => hBN ⟨hr.1, hr.2.2⟩)
  obtain ⟨D, hD⟩ := partialTaylor_of_ambient
    ((continuousOn_extChartAt p).mono inter_subset_left) (hB.prod hW') hG hm
  refine ⟨U, W', fun q t => G (extChartAt I p q, t), D, hU, hpU,
    hW', ⟨hy, show k y ∈ N from hyz.symm ▸ hzN⟩, hD, ?_⟩
  intro q hq t ht
  have ht' := hagree t ⟨ht.1, ht.2.1⟩
  have hmem : (extChartAt I p q, k t) ∈
      ((extChartAt I p).target ×ˢ (extChartAt J z).target) ∩ O :=
    ⟨⟨(extChartAt I p).map_source hq.1, ht'.1⟩, hBN ⟨hq.2, ht.2.2⟩⟩
  simpa only [G, Function.comp_apply, PartialEquiv.prod_coe_symm, id_eq,
    Prod.map_apply, (extChartAt I p).left_inv hq.1, ht'.2] using heq hmem

end Charts

theorem integral_ambientSmooth_and_chartDerivatives :
    integral_ambientSmooth_and_chartDerivativesType := by
  intro P M A E V H K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I J μ _ f a hf ha
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  let Aavg (x : M) : V := ∫ p, a p • f (p, x) ∂μ
  have patch (x : M) := integral_coordinate_at μ
    (uniqueDiffOn_extChartAt_target (I := J) x) (mem_extChartAt_target (I := J) x)
    (f := fun p y => f (p, (extChartAt J x).symm y)) ha
    (partialTaylor_in_coordinate_germ hf isOpen_univ (mem_univ _) contDiff_id.contDiffOn rfl
      (fun _ ht => ⟨ht.1, rfl⟩))
  have hAmbient : AmbientSmooth J 𝓘(ℝ, V) Aavg := by
    constructor
    · apply continuousOn_univ.mpr
      refine continuous_iff_continuousAt.mpr fun x => ?_
      obtain ⟨W, g, hW, hxW, hg, heq, _⟩ := (patch x).1
      apply ((hg.contDiffAt (hW.mem_nhds hxW)).continuousAt.comp
        (continuousAt_extChartAt x)).congr_of_eventuallyEq
      filter_upwards [(isOpen_extChartAt_source (I := J) x).mem_nhds (mem_extChartAt_source x),
        (continuousAt_extChartAt (I := J) x).preimage_mem_nhds (hW.mem_nhds hxW)] with y hy hyW
      have hh := heq ⟨(extChartAt J x).map_source hy, hyW⟩
      simpa only [Function.comp_apply, (extChartAt J x).left_inv hy] using hh.symm
    · intro x _
      simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, preimage_univ,
        inter_univ, PartialEquiv.refl_coe, Function.id_comp, Function.comp_def, id_eq, Aavg] using (patch x).1
  exact ⟨hAmbient, contMDiffOn_univ.mp (ambientSmoothOn_contMDiffOn hAmbient),
    fun x n => (patch x).2 n⟩

theorem ambientSmooth_of_contMDiff_boundaryless :
    ambientSmooth_of_contMDiff_boundarylessType := by
  intro M A V H _ _ _ _ _ _ _ I _ _ f hf
  refine ⟨hf.continuous.continuousOn, fun x _ => ?_⟩
  have hGlobal : ContMDiffOn I 𝓘(ℝ, V) ∞ f univ := hf.contMDiffOn
  have h : ContDiffOn ℝ ∞ (f ∘ (extChartAt I x).symm) (extChartAt I x).target :=
    (hGlobal.comp (contMDiffOn_extChartAt_symm x) (fun _ _ => mem_univ _)).contDiffOn
  simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, preimage_univ,
    inter_univ, PartialEquiv.refl_coe, Function.id_comp] using
    (show HasSmoothExtensionAt (f ∘ (extChartAt I x).symm)
        (extChartAt I x).target (extChartAt I x x) from
      ⟨_, _, isOpen_extChartAt_target x, mem_extChartAt_target x, h, fun _ _ => rfl, rfl⟩)

theorem hasAmbientSmoothAtlas_of_boundaryless {A H M : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] (I : ModelWithCorners ℝ A H) [I.Boundaryless] [IsManifold I ∞ M] :
    HasAmbientSmoothAtlas I M := by
  intro e d he hd x hx
  have hdomain : (I.extendCoordChange e d).source =
      I.symm ⁻¹' (e.symm ≫ₕ d).source ∩ range I := by
    rw [I.extendCoordChange_source, I.image_eq]
  have hopen : IsOpen (I.extendCoordChange e d).source := by
    rw [hdomain, I.range_eq_univ, inter_univ]
    exact (e.symm ≫ₕ d).open_source.preimage I.toHomeomorph.symm.continuous
  have h := I.contDiffOn_extendCoordChange (n := ∞) (IsManifold.subset_maximalAtlas he)
    (IsManifold.subset_maximalAtlas hd)
  exact ⟨_, _, hopen, hdomain ▸ hx, h, fun _ _ => rfl, rfl⟩

theorem integral_iteratedFDerivWithin_extChartAt :
    integral_iteratedFDerivWithin_extChartAtType := by
  intro P M A E V H K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I J μ _ f a hAtlas hf ha x n y hy
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  let e := extChartAt J x
  let z := e.symm y
  let d := extChartAt J z
  let c₁ := chartAt K x
  let c₂ := chartAt K z
  have hc : (J.extendCoordChange c₁ c₂).source =
      e.target ∩ e.symm ⁻¹' d.source := rfl
  have hdom : (J.extendCoordChange c₁ c₂).source =
      J.symm ⁻¹' (c₁.symm ≫ₕ c₂).source ∩ range J := by
    rw [J.extendCoordChange_source, J.image_eq]
  have hy' : y ∈ (J.extendCoordChange c₁ c₂).source := by
    rw [hc]
    exact ⟨hy, mem_extChartAt_source z⟩
  obtain ⟨W, k, hW, hyW, hk, heq, hyz⟩ := hAtlas c₁ c₂ (chart_mem_atlas K x)
    (chart_mem_atlas K z) y (hdom ▸ hy')
  have hvalue : k y = d z := hyz
  have hpre : e.symm ⁻¹' d.source ∈ 𝓝 y :=
    (continuousAt_extChartAt_symm'' hy).preimage_mem_nhds
      ((isOpen_extChartAt_source (I := J) z).mem_nhds (mem_extChartAt_source z))
  obtain ⟨R, hRsub, hR, hyR⟩ := mem_nhds_iff.mp hpre
  have hagree : ∀ t ∈ e.target ∩ (W ∩ R),
      k t ∈ d.target ∧ d.symm (k t) = e.symm t := by
    intro t ht
    have hd : e.symm t ∈ d.source := hRsub ht.2.2
    have htd : t ∈ (J.extendCoordChange c₁ c₂).source :=
      hc ▸ ⟨ht.1, hd⟩
    have htk : k t = d (e.symm t) := heq ⟨hdom ▸ htd, ht.2.1⟩
    rw [htk]
    exact ⟨d.map_source hd, d.left_inv hd⟩
  exact (integral_coordinate_at μ (uniqueDiffOn_extChartAt_target x) hy
    (f := fun p t => f (p, e.symm t)) ha
    (partialTaylor_in_coordinate_germ hf (hW.inter hR) ⟨hyW, hyR⟩
      (hk.mono inter_subset_left) hvalue hagree)).2 n

end GeoEleven
