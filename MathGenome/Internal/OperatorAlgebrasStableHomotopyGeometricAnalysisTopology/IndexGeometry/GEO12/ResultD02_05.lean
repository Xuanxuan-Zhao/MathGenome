import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD02_05
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeCompact
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompactnessFrame
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompactnessEquation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompactnessExterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompactnessEnergy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompactnessExtension
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Metrizable.Urysohn

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
namespace IndexGeometry.GEO12.Concentration
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

theorem extract (μ : ℕ → FiniteMeasure Y) (C : ℝ≥0) (h : ∀ n, (μ n).mass ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : FiniteMeasure Y, Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  cases isEmpty_or_nonempty Y with
  | inl he =>
    have hz (n) : μ n = 0 := by
      ext s
      simp [Set.eq_empty_of_isEmpty s]
    exact ⟨id, strictMono_id, 0, by simpa only [Function.comp_def, hz] using
      (tendsto_const_nhds (x := (0 : FiniteMeasure Y)) (f := (atTop : Filter ℕ)))⟩
  | inr hn =>
    let f := fun n => ((μ n).mass, (μ n).normalize)
    obtain ⟨p, _, φ, hφ, hp⟩ := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := C)).prod
      (isCompact_univ (X := ProbabilityMeasure Y))).tendsto_subseq
        (x := f) (fun i => ⟨⟨zero_le, h i⟩, trivial⟩)
    refine ⟨φ,hφ,p.1 • p.2.toFiniteMeasure, ?_⟩
    exact (hp.fst_nhds.smul (ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp
      hp.snd_nhds)).congr ( fun n => (μ (φ n)).self_eq_mass_smul_normalize.symm)

theorem mark {ν : FiniteMeasure Y} {μ : ℕ → FiniteMeasure Y}
    (h : Tendsto μ atTop (𝓝 ν)) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ S : Finset Y, (∀ x, x ∈ S ↔ ε ≤ (ν : Measure Y) {x}) ∧
    ∀ x ∉ S, ∃ U : Set Y, IsOpen U ∧ x ∈ U ∧ Disjoint U (S : Set Y) ∧
      ∀ᶠ n in atTop, (μ n : Measure Y) (closure U) < ε := by
  classical
  have hf := Measure.finite_const_le_meas_of_disjoint_iUnion (ν : Measure Y) he
    (As := fun x : Y => {x}) (fun _ => measurableSet_singleton _)
    (fun _ _ hxy => Set.disjoint_singleton.mpr hxy) (measure_ne_top _ _)
  refine ⟨hf.toFinset, fun x => hf.mem_toFinset, ?_⟩
  intro x hx
  have lt : (ν : Measure Y) {x} < ε := lt_of_not_ge (fun hn => hx (hf.mem_toFinset.mpr hn))
  obtain ⟨V,hV,ho,hlt⟩ := Set.exists_isOpen_lt_of_lt {x} ε lt
  obtain ⟨U,hU,hxU,hs⟩ := normal_exists_closure_subset
    (isClosed_singleton (x := x)) (ho.sdiff hf.toFinset.finite_toSet.isClosed)
    (singleton_subset_iff.mpr ⟨hV (mem_singleton x), hx⟩)
  refine ⟨U,hU,hxU (mem_singleton x), disjoint_left.mpr (fun y hy => (hs (subset_closure hy)).2), ?_⟩
  exact eventually_lt_of_limsup_lt ((FiniteMeasure.limsup_measure_closed_le_of_tendsto h
    isClosed_closure).trans_lt ((measure_mono (hs.trans sdiff_subset)).trans_lt hlt))

omit [CompactSpace Y] in
theorem atomicPart (ν : Measure Y) (S : Finset Y) :
    ν.restrict (S : Set Y) = ∑ x ∈ S, ν {x} • Measure.dirac x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.coe_insert, ← singleton_union, Measure.restrict_union
      (Set.disjoint_singleton_left.mpr hx) s.finite_toSet.measurableSet,
      Measure.restrict_singleton, ih, Finset.sum_insert hx]

omit [CompactSpace Y] in
theorem defect (ν σ : Measure Y) (S : Finset Y)
    (h : ν.restrict (S : Set Y)ᶜ = σ.restrict (S : Set Y)ᶜ)
    (ha : ∀ x ∈ S, σ {x} = 0) :
    ν = σ + ∑ x ∈ S, ν {x} • Measure.dirac x := by
  have hd (ρ : Measure Y) := Measure.restrict_add_restrict_compl
    (μ := ρ) S.finite_toSet.measurableSet
  have hs : σ.restrict (S : Set Y) = 0 := by
    rw [atomicPart]
    exact Finset.sum_eq_zero fun x hx => by rw [ha x hx, zero_smul]
  have he := hd σ
  rw [hs, zero_add] at he
  exact (hd ν).symm.trans (by rw [h, he, atomicPart, add_comm])

theorem finiteOfLocalMass {μ : ℕ → FiniteMeasure Y} {ν : FiniteMeasure Y}
    (h : Tendsto μ atTop (𝓝 ν)) (σ : Measure Y) (S : Finset Y)
    (hz : ∀ x ∈ S, σ {x} = 0)
    (hl : ∀ U : Set Y, MeasurableSet U → closure U ⊆ (S : Set Y)ᶜ →
      Tendsto (fun n => (μ n : Measure Y) U) atTop (𝓝 (σ U))) :
    IsFiniteMeasure σ := by
  let W := (S : Set Y)ᶜ
  have hw : IsOpen W := S.finite_toSet.isClosed.isOpen_compl
  have : LocallyCompactSpace W := hw.locallyCompactSpace
  let K : ℕ → Set Y := fun n => Subtype.val '' compactCovering W n
  have hK : Monotone K := fun _ _ hmn => image_mono (compactCovering_subset W hmn)
  have he : (⋃ n, K n) = W := by
    simp only [K, ← image_iUnion, iUnion_compactCovering, image_univ, Subtype.range_val]
  have bound : σ W ≤ (ν : Measure Y) univ := by
    rw [← he, hK.measure_iUnion]
    refine iSup_le fun n => ?_
    have hc := ((isCompact_compactCovering W n).image
      (continuous_subtype_val : Continuous (Subtype.val : W → Y))).isClosed
    have ht := hl (K n) hc.measurableSet (by
      rw [show closure (K n) = K n from hc.closure_eq]
      exact Subtype.coe_image_subset _ _)
    rw [← ht.limsup_eq]
    exact (FiniteMeasure.limsup_measure_closed_le_of_tendsto h hc).trans
      (measure_mono (subset_univ _))
  have hs : σ.restrict (S : Set Y) = 0 := by
    rw [atomicPart]
    exact Finset.sum_eq_zero fun x hx => by rw [hz x hx, zero_smul]
  have heq := Measure.restrict_add_restrict_compl (μ := σ) S.finite_toSet.measurableSet
  rw [hs, zero_add] at heq
  constructor
  calc
    σ univ = σ.restrict W univ := congrArg (fun ρ : Measure Y => ρ univ) heq.symm
    _ = σ W := Measure.restrict_apply_univ _
    _ < ∞ := bound.trans_lt (measure_lt_top _ _)

/-- Local convergence of masses on relatively compact measurable sets identifies
the restriction of the weak limit. No boundary-null assumption is needed. -/
theorem identify {μ : ℕ → FiniteMeasure Y} {ν : FiniteMeasure Y}
    (h : Tendsto μ atTop (𝓝 ν)) (σ : Measure Y) [IsFiniteMeasure σ]
    (W : Set Y) (hw : IsOpen W)
    (hl : ∀ U : Set Y, MeasurableSet U → closure U ⊆ W →
      Tendsto (fun n => (μ n : Measure Y) U) atTop (𝓝 (σ U))) :
    (ν : Measure Y).restrict W = σ.restrict W := by
  have hm : Tendsto (fun n => (μ n : Measure Y) univ) atTop
      (𝓝 ((ν : Measure Y) univ)) := by
    simpa only [Function.comp_def, FiniteMeasure.mass, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      using (ENNReal.continuous_coe.tendsto ν.mass).comp h.mass
  have hu (U : Set Y) (ho : IsOpen U) (hs : closure U ⊆ W) :
      (ν : Measure Y) U ≤ σ U := by
    have ht : Tendsto (fun n => (μ n : Measure Y) Uᶜ) atTop
        (𝓝 ((ν : Measure Y) univ - σ U)) := by
      simp only [measure_compl ho.measurableSet (measure_ne_top _ _)]
      exact ENNReal.Tendsto.sub hm (hl U ho.measurableSet hs) (.inl (measure_ne_top _ _))
    have ht' := FiniteMeasure.limsup_measure_closed_le_of_tendsto h ho.isClosed_compl
    rw [ht.limsup_eq, tsub_le_iff_right, add_comm] at ht'
    have hh := tsub_le_iff_right.mpr ht'
    rwa [← measure_compl ho.isClosed_compl.measurableSet (measure_ne_top _ _), compl_compl] at hh
  have hk (K : Set Y) (hs : K ⊆ W) (hc : IsClosed K) : (ν : Measure Y) K = σ K := by
    apply le_antisymm
    · by_contra! hn
      obtain ⟨V,hv,ho,ht⟩ := K.exists_isOpen_lt_of_lt _ hn
      obtain ⟨U,ho',hku,hsub⟩ := normal_exists_closure_subset hc (ho.inter hw)
        (subset_inter hv hs)
      exact ht.not_ge ((measure_mono hku).trans ((hu U ho' (hsub.trans inter_subset_right)).trans
        (measure_mono (subset_closure.trans (hsub.trans inter_subset_left)))))
    · have hh := FiniteMeasure.limsup_measure_closed_le_of_tendsto h hc
      rwa [(hl K hc.measurableSet (by rwa [hc.closure_eq])).limsup_eq] at hh
  ext A ha
  have hme := ha.inter hw.measurableSet
  rw [Measure.restrict_apply ha, Measure.restrict_apply ha,
    hme.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top (ν : Measure Y) _),
    hme.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top σ _)]
  exact iSup_congr fun K => iSup_congr fun hK => iSup_congr fun hC =>
    hk K (hK.trans inter_subset_right) hC

open Gauge _root_.IndexGeometry.GEO12.Geometry
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {g : RiemannianMetric M}

/-- A disjoint measurable chart partition can always be chosen, also for the empty manifold. -/
theorem chartPartitionExists (M : Manifold) : Nonempty (ChartPartition M) := by
  classical
  cases isEmpty_or_nonempty M with
  | inl h =>
    refine ⟨⟨∅,fun i => False.elim i.property,fun _ => ∅,fun _ => MeasurableSet.empty,
      fun _ => empty_subset _,fun _ _ _ => by simp,?_⟩⟩
    exact Subsingleton.elim _ _
  | inr h =>
    let U := fun x : M => (extChartAt M.model x).source
    obtain ⟨T,hT,hcov⟩ := TopologicalSpace.countable_cover_nhds (f := U)
      (fun x => (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
    obtain ⟨x,hx,_⟩ := mem_iUnion₂.mp (hcov.symm.subset (mem_univ h.some))
    obtain ⟨f,rfl⟩ := hT.exists_eq_range ⟨x,hx⟩
    let W := U ∘ f
    refine ⟨⟨univ,fun i => f i,fun i => disjointed W i,
      fun i => MeasurableSet.disjointed (f := W) (fun j =>
        (isOpen_extChartAt_source (f j)).measurableSet) i,
      fun i => disjointed_subset W i,?_,?_⟩⟩
    · exact fun _ _ hne => disjoint_disjointed W (Subtype.val_injective.ne hne)
    · simp only [iUnion_subtype, iUnion_true, mem_univ, iUnion_disjointed]
      simpa only [W, Function.comp_def, biUnion_range] using hcov

private theorem chart_null (a : M) (s : Set M)
    (hs : s ⊆ (extChartAt M.model a).source) (f : Model M → ℝ≥0∞) (x : M)
    [NeZero M.dim] :
    let e := extChartAt M.model a
    Measure.map e.symm ((volume.restrict (e '' s)).withDensity f) {x} = 0 := by
  intro e
  have ht : MeasurableSet e.target := by
    change MeasurableSet (extChartAt M.model a).target
    rw [extChartAt_target]
    exact ((chartAt _ a).open_target.preimage M.model.continuous_symm).measurableSet.inter
      M.model.isClosed_range.measurableSet
  have sub : e '' s ⊆ e.target := image_subset_iff.mpr fun _ h => e.map_source (hs h)
  have hm : AEMeasurable e.symm (volume.restrict e.target) :=
    (continuousOn_extChartAt_symm a).aemeasurable ht
  have hle := Measure.restrict_mono_set volume sub
  have hac := withDensity_absolutelyContinuous (volume.restrict (e '' s)) f
  rw [Measure.map_apply_of_aemeasurable ((hm.mono_measure hle).mono_ac hac)
    (measurableSet_singleton x)]
  apply hac
  apply le_zero_iff.mp
  refine (hle _).trans ?_
  rw [Measure.restrict_apply' ht]
  apply le_zero_iff.mpr
  apply measure_mono_null (t := {e x}) _ (measure_singleton _)
  intro z hz
  have he : e.symm z = x := hz.1
  exact show z = e x from (e.right_inv hz.2).symm.trans (congrArg e he)

theorem Solution.noAtoms (D : Solution g G) (P : ChartPartition M) (d : M.dim = 4) (x : M) :
    D.measure P {x} = 0 := by
  have : NeZero M.dim := ⟨by omega⟩
  rw [Solution.measure, Measure.sum_apply _ (measurableSet_singleton x)]
  rw [← tsum_zero (α := ℝ≥0∞) (β := P.indices)]
  exact tsum_congr fun i => chart_null (P.center i) (P.piece i) (P.subordinate i) _ x

omit [T2Space Y] [SecondCountableTopology Y] in
/-- It suffices to compare the masses on individual chart neighborhoods.
Compact induction subdivides measurable sets without double counting. -/
theorem glueLocalMass (m : ℕ → Measure Y) (σ : Measure Y) (W : Set Y)
    (h : ∀ x ∈ W, ∃ V : Set Y, IsOpen V ∧ x ∈ V ∧
      ∀ B : Set Y, MeasurableSet B → B ⊆ V →
        Tendsto (fun n => m n B) atTop (𝓝 (σ B)))
    (U : Set Y) (hu : MeasurableSet U) (hs : closure U ⊆ W) :
    Tendsto (fun n => m n U) atTop (𝓝 (σ U)) := by
  let P := fun K : Set Y => ∃ V : Set Y, MeasurableSet V ∧ K ⊆ V ∧
    ∀ B : Set Y, MeasurableSet B → B ⊆ V →
      Tendsto (fun n => m n B) atTop (𝓝 (σ B))
  suffices P (closure U) by
    obtain ⟨V,_,hv,hv'⟩ := this
    exact hv' U hu (subset_closure.trans hv)
  apply isClosed_closure.isCompact.induction_on (p := P)
  · refine ⟨∅,MeasurableSet.empty,Subset.rfl,fun B _ hb => ?_⟩
    simp [subset_empty_iff.mp hb]
  · rintro s t st ⟨V,hV,ht,hb⟩
    exact ⟨V,hV,st.trans ht,hb⟩
  · rintro s t ⟨V,hV,hsV,hv⟩ ⟨Z,hZ,htZ,hz⟩
    refine ⟨V ∪ Z,hV.union hZ,union_subset_union hsV htZ,fun B hB hb => ?_⟩
    have eq (ρ : Measure Y) : ρ B = ρ (B ∩ V) + ρ (B \ V) :=
      (measure_inter_add_sdiff B hV).symm
    simp only [eq]
    exact (hv _ (hB.inter hV) inter_subset_right).add
      (hz _ (hB.diff hV) (fun x hx => (hb hx.1).resolve_left hx.2))
  · intro x hx
    obtain ⟨V,hV,hxV,hb⟩ := h x (hs hx)
    exact ⟨V,mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV),V,hV.measurableSet,Subset.rfl,hb⟩

section Local
open BoundaryHodge GaugeCompact
open scoped ContDiff Matrix.Norms.Elementwise
set_option synthInstance.maxSize 4096

/-- Each chart may have a different first small-energy index. -/
theorem boundedJetsPrefix {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set X} (ho : IsOpen U) {a b : ℕ → X → E}
    (ha : ∀ n, ContDiffOn ℝ ∞ (a n) U) (hb : BoundedJets U b)
    (N : ℕ) : BoundedJets U (fun n => if n < N then a n else b n) := by
  intro K hc hK k
  obtain ⟨C,hC⟩ := hb K hc hK k
  have bd (n : ℕ) : ∃ R : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (a n) x‖ ≤ R := by
    apply hc.exists_bound_of_continuousOn
    intro x hx
    exact ((ho.contDiffOn_iff.mp (ha n) (hK hx)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast ENat.natCast_lt_top k)).continuousAt.continuousWithinAt
  choose R hR using bd
  obtain ⟨B,hB⟩ := ((Finset.range N).finite_toSet.image R).bddAbove
  refine ⟨max B C,fun n x hx => ?_⟩
  dsimp only
  split
  next hn => exact (hR n x hx).trans ((hB ⟨n,Finset.mem_range.mpr hn,rfl⟩).trans (le_max_left ..))
  next => exact (hC n x hx).trans (le_max_right ..)

theorem eventualLocalBounds
    (est : Specs.IndexGeometry.GEO12.GaugeCompact.localBounds)
    {T : Type} [TopologicalSpace T] [CompactSpace T] (m : Metrics T)
    (G : StructureGroup r) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ (t : ℕ → T) (A : ℕ → X → One r),
      (∀ n, PotentialOn G ball (A n)) →
      (∀ᶠ n in atTop, YMEquation m (t n) (A n) ∧
        Integrable (mass m (t n) G (A n)) μ ∧ (∫ x, mass m (t n) G (A n) x ∂μ) < ε) →
      let U := Metric.ball (0 : X) (1/2)
      ∃ (u : ℕ → X → Mat r) (a : ℕ → X → One r), BoundedJets U a ∧
        ∀ n, GaugeCompact.FrameOn G U (u n) ∧ PotentialOn G U (a n) ∧
          ∀ x ∈ U, ∀ v, fderiv ℝ (u n) x v = u n x * a n x v - A n x v * u n x := by
  obtain ⟨ε,he,h⟩ := est T m r G
  refine ⟨⟨ε,he.le⟩,he,?_⟩
  intro t A ha hs U
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  obtain ⟨u,a,hb,hu⟩ := h (fun n => t (max n N)) (fun n => A (max n N))
    (fun n => ⟨ha _, hN _ (le_max_right n N)⟩)
  have sub : U ⊆ (ball : Set X) := Metric.ball_subset_ball (by norm_num)
  refine ⟨fun n => if n < N then fun _ => 1 else u n,
    fun n => if n < N then A n else a n,
    boundedJetsPrefix Metric.isOpen_ball (fun n => (ha n).1.mono sub) hb N, ?_⟩
  intro n
  by_cases hn : n < N
  · simp only [ite_eq_left hn]
    refine ⟨⟨contDiffOn_const,fun _ _ => G.one⟩,
      ⟨(ha n).1.mono sub,fun x hx => (ha n).2 x (sub hx)⟩,?_⟩
    intro x _ v
    simp
  · simp only [ite_eq_right hn]
    simpa only [max_eq_left (le_of_not_gt hn)] using hu n

theorem smoothLimitLinear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set X} (ho : IsOpen U)
    {a : ℕ → X → E} {b : X → E} (ha : ∀ n, ContDiffOn ℝ ∞ (a n) U)
    (h : SmoothLimit U a b) (L : E →L[ℝ] F) :
    SmoothLimit U (fun n => L ∘ a n) (L ∘ b) := by
  refine ⟨L.contDiff.comp_contDiffOn h.1,fun k => ?_⟩
  let J := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => X) E F L
  have eq (f : X → E) (hf : ContDiffOn ℝ ∞ f U) :
      EqOn (J ∘ iteratedFDeriv ℝ k f) (iteratedFDeriv ℝ k (L ∘ f)) U := by
    intro x hx
    exact (L.iteratedFDeriv_comp_left (ho.contDiffOn_iff.mp hf hx)
      (i := k) (by exact_mod_cast (ENat.natCast_lt_top k).le)).symm
  exact ((J.uniformContinuous.comp_tendstoLocallyUniformlyOn (h.2 k)).congr
    (fun n => eq _ (ha n))).congr_right (eq _ h.1)

theorem componentLimits {U : Set X} (ho : IsOpen U) {a : ℕ → X → One r} {b : X → One r}
    (ha : ∀ n, PotentialOn G U (a n)) (h : SmoothLimit U a b) :
    SmoothLimit U (fun n x i => a n x (vec i)) (fun x i => b x (vec i)) := by
  let L : One r →L[ℝ] (D → Mat r) :=
    LinearMap.toContinuousLinearMap { toFun := fun a i => a (vec i), map_add' := by intros; rfl, map_smul' := by intros; rfl }
  exact smoothLimitLinear ho (fun n => (ha n).1) h L

abbrev JetPair (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  X × (X [×0]→L[ℝ] E) × (X [×1]→L[ℝ] E)

noncomputable def firstJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : X → E) (x : X) : JetPair E :=
  (x, iteratedFDeriv ℝ 0 a x, iteratedFDeriv ℝ 1 a x)

theorem integralFirstJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U K B : Set X} (ho : IsOpen U)
    (hc : IsCompact K) (hk : K ⊆ U) (hm : MeasurableSet B) (hs : B ⊆ K)
    {a : ℕ → X → E} {b : X → E} (ha : ∀ n, ContDiffOn ℝ ∞ (a n) U)
    (hb : BoundedJets U a) (h : SmoothLimit U a b)
    (F : JetPair E → ℝ) (hf : ContinuousOn F {p | p.1 ∈ K}) :
    Tendsto (fun n => ∫ x in B, F (firstJet (a n) x)) atTop
      (𝓝 (∫ x in B, F (firstJet b x))) := by
  obtain ⟨R,hR⟩ := hb K hc hk 0
  obtain ⟨S,hS⟩ := hb K hc hk 1
  have : FiniteDimensional ℝ (X [×0]→L[ℝ] E) := (continuousMultilinearCurryFin0 ℝ X E).symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ (X [×1]→L[ℝ] E) := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => X) E).symm.toLinearEquiv.finiteDimensional
  have : ProperSpace (X [×0]→L[ℝ] E) := FiniteDimensional.proper ℝ _
  have : ProperSpace (X [×1]→L[ℝ] E) := FiniteDimensional.proper ℝ _
  obtain ⟨C,hC⟩ := (hc.prod ((isCompact_closedBall (0 : X [×0]→L[ℝ] E) R).prod
    (isCompact_closedBall (0 : X [×1]→L[ℝ] E) S))).exists_bound_of_continuousOn
      (hf.mono fun _ hx => hx.1)
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hs).trans_lt hc.measure_lt_top⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · refine Eventually.of_forall fun n => ?_
    have ct (k : ℕ) : ContinuousOn (iteratedFDeriv ℝ k (a n)) B := fun x hx =>
      ((ho.contDiffOn_iff.mp (ha n) (hk (hs hx))).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top k)).continuousAt.continuousWithinAt
    exact (hf.comp (continuousOn_id.prodMk ((ct 0).prodMk (ct 1))) (fun _ hx => hs hx)).aestronglyMeasurable hm
  · refine Eventually.of_forall fun n => (ae_restrict_mem hm).mono fun x hx => ?_
    exact hC _ ⟨hs hx,by simpa only [Metric.mem_closedBall, dist_zero_right, firstJet] using hR n x (hs hx),
      by simpa only [Metric.mem_closedBall, dist_zero_right, firstJet] using hS n x (hs hx)⟩
  · exact integrable_const _
  · refine (ae_restrict_mem hm).mono fun x hx => ?_
    have ht : Tendsto (fun n => firstJet (a n) x) atTop (𝓝 (firstJet b x)) :=
      tendsto_const_nhds.prodMk_nhds (((h.2 0).tendsto_at (hk (hs hx))).prodMk_nhds
        ((h.2 1).tendsto_at (hk (hs hx))))
    exact (hf _ (show firstJet b x ∈ {p : JetPair E | p.1 ∈ K} from hs hx)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun _ => hs hx⟩)

private noncomputable def jetField (p : JetPair (One r)) (i j : D) : Mat r :=
  let A := p.2.1 0
  p.2.2 (fun _ => vec i) (vec j) - p.2.2 (fun _ => vec j) (vec i) +
    (A (vec i) * A (vec j) - A (vec j) * A (vec i))

private theorem jetFieldContinuous (i j : D) :
    Continuous (fun p : JetPair (One r) => jetField p i j) := by
  let mul : Mat r →L[ℝ] Mat r →L[ℝ] Mat r :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (LinearMap.mul ℝ (Mat r)))
  have h (i j : D) : Continuous (fun p : JetPair (One r) =>
      mul (p.2.1 0 (vec i)) (p.2.1 0 (vec j))) := by fun_prop
  exact Continuous.add (Continuous.sub (by fun_prop) (by fun_prop)) ((h i j).sub (h j i))

variable {T : Type} [TopologicalSpace T]
private noncomputable def jetMass (m : Metrics T) (t : T) (G : StructureGroup r)
    (p : JetPair (One r)) :=
  m.density t p.1 * NormalGauge.tensorSq m t G p.1 (jetField p) / 2

private theorem jetMassContinuous (m : Metrics T) (t : T) (G : StructureGroup r)
    {K : Set X} (hs : K ⊆ Metric.closedBall (0 : X) 1) :
    ContinuousOn (jetMass m t G) {p | p.1 ∈ K} := by
  let S := {p : JetPair (One r) | p.1 ∈ K}
  have hi (i j : D) : ContinuousOn (fun p : JetPair (One r) => m.inv t p.1 i j) S :=
    (m.smooth t i j).continuousOn.comp continuous_fst.continuousOn (fun _ hx => hs hx)
  have hd : ContinuousOn (fun p : JetPair (One r) => (m.inv t p.1).det) S := by
    simp_rw [Matrix.det_apply']
    exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd _ fun i _ => hi (σ i) i)
  have hv := hd.sqrt.inv₀ fun p hp => (Real.sqrt_pos.mpr (m.positive t p.1 (hs hp)).det_pos).ne'
  let L : Mat r →L[ℝ] Mat r →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp G.inner)
  apply ContinuousOn.div_const
  apply hv.mul
  unfold NormalGauge.tensorSq
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun l _ => ?_
  exact ((hi i k).mul (hi j l)).mul
    (((L.continuous.comp (jetFieldContinuous i j)).clm_apply (jetFieldContinuous k l)).continuousOn)

theorem massIntegralLimit (m : Metrics T) (t : T) (G : StructureGroup r)
    {U K B : Set X} (ho : IsOpen U) (hu : U ⊆ (ball : Set X))
    (hc : IsCompact K) (hk : K ⊆ U) (hm : MeasurableSet B) (hs : B ⊆ K)
    {a : ℕ → X → One r} {b : X → One r} (ha : ∀ n, PotentialOn G U (a n))
    (hb : BoundedJets U a) (h : SmoothLimit U a b) :
    Tendsto (fun n => ∫ x in B, mass m t G (a n) x) atTop
      (𝓝 (∫ x in B, mass m t G b x)) := by
  have eq (f : X → One r) (x : X) : jetMass m t G (firstJet f x) = mass m t G f x := by
    simp only [jetMass, firstJet, jetField, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply,
      mass, field, NormalGauge.tensorSq]
  simpa only [eq] using integralFirstJet ho hc hk hm hs (fun n => (ha n).1) hb h
    (jetMass m t G) (jetMassContinuous m t G ((hk.trans hu).trans Metric.ball_subset_closedBall))

open scoped _root_.Manifold

theorem countableCharts (W : Set M) (P : LocalChart M → Prop)
    (h : ∀ x ∈ W, ∃ c : LocalChart M, x ∈ c.e.target ∧ c.e.target ⊆ W ∧ P c) :
    ∃ (I : Type) (_ : Countable I) (c : I → LocalChart M),
      (∀ i, P (c i)) ∧ (⋃ i, (c i).e.target) = W := by
  choose c hc hs hp using (fun x : W => h x x.property)
  obtain ⟨s,hcount,hcov⟩ := (HereditarilyLindelofSpace.isLindelof W).elim_countable_subcover
    (fun x => (c x).e.target) (fun x => (c x).e.open_target)
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hc ⟨y,hy⟩⟩)
  refine ⟨s,hcount.to_subtype,fun i => c i, fun i => hp i,Subset.antisymm
    (iUnion_subset fun i => hs i) ?_⟩
  intro x hx
  obtain ⟨i,hi,hix⟩ := mem_iUnion₂.mp (hcov hx)
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hix⟩

/-- Coordinate representatives on one ball, with the same metric for all indices. -/
structure EnergyChart (G : StructureGroup r) (ρ : ℕ → Measure M) (σ : Measure M) (x : M) where
  c : LocalChart M
  center : x ∈ c.e.target
  sub : c.e.source ⊆ (ball : Set X)
  T : Type
  [top : TopologicalSpace T]
  m : @Metrics T top
  t : T
  a : ℕ → X → One r
  b : X → One r
  potential : ∀ n, PotentialOn G c.e.source (a n)
  bounded : BoundedJets c.e.source a
  limit : SmoothLimit c.e.source a b
  integral : ∀ B : Set M, MeasurableSet B → B ⊆ c.e.target →
    IsCompact (closure (c.e.symm '' B)) → closure (c.e.symm '' B) ⊆ c.e.source →
    (∀ n, ρ n B = ENNReal.ofReal (∫ z in c.e.symm '' B, mass m t G (a n) z)) ∧
    σ B = ENNReal.ofReal (∫ z in c.e.symm '' B, mass m t G b z)

theorem EnergyChart.localMass {ρ : ℕ → Measure M} {σ : Measure M} {x : M}
    (d : EnergyChart G ρ σ x) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∀ B : Set M, MeasurableSet B → B ⊆ V →
      Tendsto (fun n => ρ n B) atTop (𝓝 (σ B)) := by
  let := d.top
  let e := d.c.e
  obtain ⟨K,hK,hi,hk⟩ := exists_compact_subset e.open_source (e.map_target d.center)
  have hsub := interior_subset.trans hk
  refine ⟨e '' interior K,e.isOpen_image_of_subset_source isOpen_interior hsub,
    ⟨_,hi,e.right_inv d.center⟩,?_⟩
  intro B hB hb
  have ht : B ⊆ e.target := hb.trans (image_subset_iff.mpr fun _ h => e.map_source (hsub h))
  have hs : e.symm '' B ⊆ K := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := hb hy
    rw [e.left_inv (hsub hz)]
    exact interior_subset hz
  have hm : MeasurableSet (e.symm '' B) := by
    rw [e.symm_image_eq_source_inter_preimage ht]
    have h := (continuousOn_iff_continuous_domRestrict.mp e.continuousOn).measurable hB
    have hh := MeasurableSet.subtype_image e.open_source.measurableSet h
    convert hh using 1
    ext z
    exact ⟨fun hz => ⟨⟨z,hz.1⟩,hz.2,rfl⟩,by rintro ⟨w,hw,rfl⟩; exact ⟨w.2,hw⟩⟩
  have hcl := closure_minimal hs hK.isClosed
  obtain ⟨hn,hl⟩ := d.integral B hB ht (hK.of_isClosed_subset isClosed_closure hcl) (hcl.trans hk)
  simp only [hn,hl]
  exact (ENNReal.continuous_ofReal.tendsto _).comp
    (massIntegralLimit d.m d.t G e.open_source d.sub hK hk hm hs d.potential d.bounded d.limit)

section Frames
open scoped Matrix
set_option maxHeartbeats 600000

variable {s : Solution g G} {c d : LocalChart M} {u w : M → M → Mat r}
  {a b : X → One r} {z : X}

theorem Represents.components (h : Represents s c u a) :
    EqOn (coeffs s c.e u) (fun z i => a z (vec i)) c.e.source := by
  intro x hx
  exact funext fun i => (h.formula x hx _ (s.B.covers _) (vec i)).symm

theorem frameChange_eq (hu : LocalFrame s c.e u) (hw : LocalFrame s d.e w)
    {x p : M} (hc : x ∈ c.e.target) (hd : x ∈ d.e.target) (hp : x ∈ s.B.patch p) :
    frameChange u w x = (u p x)ᴴ * w p x := by
  have hx := s.B.covers x
  have ht := (G.unitary _ (s.B.group x p x ⟨hx,hp⟩)).1
  unfold frameChange
  rw [← hu.2 x p x ⟨⟨hc,hx⟩,hp⟩, ← hw.2 x p x ⟨⟨hd,hx⟩,hp⟩,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (s.B.t x p x), ht, one_mul]

theorem frameChange_mem (hu : LocalFrame s c.e u) (hw : LocalFrame s d.e w)
    {x : M} (hc : x ∈ c.e.target) (hd : x ∈ d.e.target) :
    frameChange u w x ∈ G.carrier :=
  G.mul _ (G.inv _ ((hu.1 x).2 _ ⟨hc,s.B.covers x⟩)) _ ((hw.1 x).2 _ ⟨hd,s.B.covers x⟩)

theorem frameChange_mul (hu : LocalFrame s c.e u) (hw : LocalFrame s d.e w)
    {x p : M} (hc : x ∈ c.e.target) (hd : x ∈ d.e.target) (hp : x ∈ s.B.patch p) :
    u p x * frameChange u w x = w p x := by
  rw [frameChange_eq hu hw hc hd hp, ← Matrix.mul_assoc,
    (G.unitary _ ((hu.1 p).2 _ ⟨hc,hp⟩)).2, one_mul]

private theorem framePullSmooth (hu : LocalFrame s d.e w) (hz : z ∈ c.e.source)
    (hd : c.e z ∈ d.e.target) {p : M} (hp : c.e z ∈ s.B.patch p) :
    ContDiffAt ℝ ∞ (w p ∘ c.e) z := by
  let L : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have h : ContDiffAt ℝ ∞ (fun x i j => w p (c.e x) i j) z :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      ((((hu.1 p).1 i j).contMDiffAt
        ((d.e.open_target.inter (s.B.opened p)).mem_nhds ⟨hd,hp⟩)).comp z
          (c.smooth.contMDiffAt (c.e.open_source.mem_nhds hz))).contDiffAt
  exact L.contDiff.contDiffAt.comp z h

private theorem framePullDiff (hu : LocalFrame s d.e w) (hz : z ∈ c.e.source)
    (hd : c.e z ∈ d.e.target) {p : M} (hp : c.e z ∈ s.B.patch p) (v : X) :
    fderiv ℝ (w p ∘ c.e) z v = Gauge.diff (w p) (c.e z) (mfderiv 𝓘(ℝ,X) M.model c.e z v) := by
  ext i j
  let E := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  have h := ((hu.1 p).1 i j).contMDiffAt
    ((d.e.open_target.inter (s.B.opened p)).mem_nhds ⟨hd,hp⟩)
  have eq := mfderiv_comp_apply z (h.mdifferentiableAt (by simp))
    ((c.smooth.contMDiffAt (c.e.open_source.mem_nhds hz)).mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv] at eq
  have hdif := (framePullSmooth hu hz hd hp).differentiableAt (by simp)
  have H := congrArg (fun L : X →L[ℝ] ℂ => L v)
    ((E.hasFDerivAt.comp z hdif.hasFDerivAt).fderiv)
  exact H.symm.trans eq

open private frameMulSmooth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompactnessFrame

private theorem changeSmoothAt (hu : LocalFrame s c.e u) (hw : LocalFrame s d.e w)
    (hz : z ∈ c.e.source) (hd : c.e z ∈ d.e.target) :
    ContDiffAt ℝ ∞ (frameChange u w ∘ c.e) z := by
  let p := c.e z
  have hp : c.e z ∈ s.B.patch p := s.B.covers p
  have hc := c.e.map_source hz
  let starL : Mat r →L[ℝ] Mat r := LinearMap.toContinuousLinearMap {
    toFun := Matrix.conjTranspose
    map_add' := Matrix.conjTranspose_add
    map_smul' := by intro r A; simp }
  have H := frameMulSmooth (starL.contDiff.contDiffAt.comp z (framePullSmooth hu hz hc hp))
    (framePullSmooth hw hz hd hp)
  apply H.congr_of_eventuallyEq
  have ht := c.e.continuousAt hz
  filter_upwards [c.e.open_source.mem_nhds hz, ht (d.e.open_target.mem_nhds hd),
    ht ((s.B.opened p).mem_nhds hp)] with y hy hy' hy''
  exact frameChange_eq hu hw (c.e.map_source hy) hy' hy''

private theorem Represents.pull (h : Represents s d w b) (hz : z ∈ c.e.source)
    (hd : c.e z ∈ d.e.target) {p : M} (hp : c.e z ∈ s.B.patch p) (v : X) :
    let f := d.e.symm ∘ c.e
    b (f z) (fderiv ℝ f z v) =
      transform (s.A p) (w p) (c.e z) (mfderiv 𝓘(ℝ,X) M.model c.e z v) := by
  intro f
  have hs : f z ∈ d.e.source := d.e.map_target hd
  have germ : d.e ∘ f =ᶠ[𝓝 z] c.e :=
    eventually_of_mem (c.e.continuousAt hz (d.e.open_target.mem_nhds hd))
      fun y hy => d.e.right_inv hy
  have eq : d.e (f z) = c.e z := germ.self_of_nhds
  have hdiff : DifferentiableAt ℝ f z :=
    ((d.inverse.contMDiffAt (d.e.open_target.mem_nhds hd)).comp z
      (c.smooth.contMDiffAt (c.e.open_source.mem_nhds hz))).contDiffAt.differentiableAt (by simp)
  have chain := mfderiv_comp z
    ((d.smooth.contMDiffAt (d.e.open_source.mem_nhds hs)).mdifferentiableAt (by simp))
    hdiff.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at chain
  have cast {x y : M} (he : x = y) (V : Tangent M x) :
      transform (s.A p) (w p) y (tangentSpaceCast M.model x y V) =
        transform (s.A p) (w p) x V := by subst y; rfl
  rw [h.formula _ hs p (eq.symm ▸ hp : d.e (f z) ∈ s.B.patch p),germ.symm.mfderiv_eq,chain]
  exact (cast eq _).symm

private theorem solveFrame {U A B W : Mat r} (hU : Unitary U)
    (h : B = Uᴴ * A * U + Uᴴ * W) : W = U * B - A * U := by
  rw [h,mul_add,← mul_assoc,← mul_assoc,hU.2,one_mul,← mul_assoc,hU.2,one_mul,
    add_sub_cancel_left]

private theorem solveChange {U V T dU dV dT A B C : Mat r} (hU : Unitary U)
    (hv : U * T = V) (hu : dU = U * A - C * U) (hw : dV = V * B - C * V)
    (ht : U * dT + dU * T = dV) : dT = T * B - A * T := by
  have h : U * dT = U * (T * B - A * T) := by
    rw [eq_sub_iff_add_eq.mpr ht,hu,hw,← hv]
    noncomm_ring
  have k := congrArg (fun x => Uᴴ * x) h
  simpa only [← mul_assoc,hU.1,one_mul] using k

open private productDeriv from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeCurvatureSup

theorem changeDerivative (ha : Represents s c u a) (hb : Represents s d w b)
    (hz : z ∈ c.e.source) (hd : c.e z ∈ d.e.target) (v : X) :
    let f := d.e.symm ∘ c.e
    let t := frameChange u w ∘ c.e
    fderiv ℝ t z v = t z * b (f z) (fderiv ℝ f z v) - a z v * t z := by
  intro f t
  let p := c.e z
  have hp : c.e z ∈ s.B.patch p := s.B.covers p
  have hx := c.e.map_source hz
  have hu := G.unitary _ ((ha.frame.1 p).2 _ ⟨hx,hp⟩)
  have hw := G.unitary _ ((hb.frame.1 p).2 _ ⟨hd,hp⟩)
  have hgerm : (fun y => (u p ∘ c.e) y * t y) =ᶠ[𝓝 z] w p ∘ c.e := by
    have h := c.e.continuousAt hz
    filter_upwards [c.e.open_source.mem_nhds hz,h (d.e.open_target.mem_nhds hd),
      h ((s.B.opened p).mem_nhds hp)] with y hy hy' hy''
    exact frameChange_mul ha.frame hb.frame (c.e.map_source hy) hy' hy''
  have hprod := productDeriv (LinearMap.mul ℝ (Mat r))
    ((framePullSmooth ha.frame hz hx hp).differentiableAt (by simp))
    ((changeSmoothAt ha.frame hb.frame hz hd).differentiableAt (by simp)) v
  have hdiff := congrArg (fun L : X →L[ℝ] Mat r => L v) hgerm.fderiv_eq
  refine solveChange hu (frameChange_mul ha.frame hb.frame hx hd hp)
    (solveFrame hu (ha.formula z hz p hp v)) (solveFrame hw (hb.pull hz hd hp v)) ?_
  rw [← framePullDiff ha.frame hz hx hp v,← framePullDiff hb.frame hz hd hp v]
  exact hprod.symm.trans hdiff

theorem representedCompatible {I : Type} {c : I → LocalChart M}
    {u : I → M → M → Mat r} {a : I → X → One r}
    (h : ∀ i, Represents s (c i) (u i) (a i)) :
    Compatible G (chartCover c) a (fun i j => frameChange (u i) (u j) ∘ (c i).e) := by
  refine ⟨fun i => (h i).potential,?_,?_,?_,?_⟩
  · intro i j
    exact ⟨fun _ hx => (changeSmoothAt (h i).frame (h j).frame hx.1 hx.2).contDiffWithinAt,
      fun _ hx => frameChange_mem (h i).frame (h j).frame ((c i).e.map_source hx.1) hx.2⟩
  · intro i x hx
    exact (G.unitary _ (((h i).frame.1 _).2 _
      ⟨(c i).e.map_source hx,s.B.covers _⟩)).1
  · intro i j k x hx
    let y := (c i).e x
    have hj : y ∈ (c j).e.target := hx.1.2
    have hk : y ∈ (c k).e.target := hx.2.2
    change frameChange (u i) (u j) y * frameChange (u j) (u k) ((c j).e ((c j).e.symm y)) =
      frameChange (u i) (u k) y
    rw [(c j).e.right_inv hj]
    exact (Matrix.mul_assoc _ _ _).trans (congrArg (fun A => (u i y y)ᴴ * A)
      (frameChange_mul (h j).frame (h k).frame hj hk (s.B.covers y)))
  · exact fun i j _ hx v => changeDerivative (h i) (h j) hx.1 hx.2 v

private theorem smoothLimitCongr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set X} (ho : IsOpen U) {A A' : ℕ → X → E} {B B' : X → E}
    (h : SmoothLimit U A B) (ha : ∀ n, EqOn (A' n) (A n) U) (hb : EqOn B' B U) :
    SmoothLimit U A' B' := by
  have jets {f g : X → E} (he : EqOn f g U) (k : ℕ) :
      EqOn (iteratedFDeriv ℝ k g) (iteratedFDeriv ℝ k f) U := by
    intro x hx
    exact ((he.eventuallyEq_of_mem (ho.mem_nhds hx)).symm.iteratedFDeriv ℝ k).eq_of_nhds
  exact ⟨h.1.congr hb,fun k => ((h.2 k).congr (fun n => jets (ha n) k)).congr_right (jets hb k)⟩

variable {S : ℕ → Solution g G} {I : Type} {C : I → LocalChart M}
theorem extractAtlas [Countable I] (q : ∀ i, GaugeSequence S (C i)) :
    Nonempty (AtlasLimit q) := by
  obtain ⟨ψ,A,t,hψ,ht,ha,hg⟩ := GaugeCompact.extraction I (chartCover C) r G
    (fun n i => (q i).a n)
    (fun n i j => frameChange ((q i).u n) ((q j).u n) ∘ (C i).e)
    (fun n => representedCompatible (fun i => (q i).rep n)) (fun i => (q i).bounds)
  exact ⟨⟨ψ,hψ,A,t,ht,ha,hg⟩⟩

variable {q : ∀ i, GaugeSequence S (C i)} {F : Finset M}
private noncomputable def unusedChart (x : M) : OpenPartialHomeomorph X M where
  source := ∅
  target := ∅
  toFun _ := x
  invFun _ := 0
  map_source' := by simp
  map_target' := by simp
  left_inv' := by simp
  right_inv' := by simp
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const
  open_source := isOpen_empty
  open_target := isOpen_empty

theorem Realizes.convergence {H : AtlasLimit q} {L : Solution g G} (h : Realizes H F L)
    (hc : (⋃ i, (C i).e.target) = (F : Set M)ᶜ) :
    LocalConvergence F (S ∘ H.ψ) L := by
  classical
  let e := fun x : M => if hx : x ∉ F then (C (h.idx x hx)).e else unusedChart x
  let u := fun (x : M) (n : ℕ) => if hx : x ∉ F then (q (h.idx x hx)).u (H.ψ n) else 0
  refine ⟨e,u,?_,?_⟩
  · intro x hx
    rw [show e x = (C (h.idx x hx)).e from dite_eq_left hx]
    simp only [u,dite_eq_left hx]
    let i := h.idx x hx
    have sub : (C i).e.target ⊆ (F : Set M)ᶜ := hc ▸ subset_iUnion (fun j => (C j).e.target) i
    refine ⟨h.center x hx,fun y hy => ⟨(h.patch x hx).1 hy,sub hy⟩,
      (C i).smooth,(C i).inverse,fun n => ((q i).rep (H.ψ n)).frame,?_⟩
    have ht := componentLimits (C i).e.open_source
      (fun n => ((q i).rep (H.ψ n)).potential) (H.pot i)
    exact smoothLimitCongr (C i).e.open_source ht
      (fun n => ((q i).rep (H.ψ n)).components)
      (fun z hz => funext fun j => (h.patch x hx).2 z hz (vec j))
  · intro x hx y hy
    simp only [e,u,dite_eq_left hx,dite_eq_left hy]
    exact smoothLimitCongr ((chartCover C).op _ _) (H.trans (h.idx x hx) (h.idx y hy))
      (fun _ _ _ => rfl) (h.overlap x hx y hy)

private theorem measurableInterPreimage {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [MeasurableSpace Y] [MeasurableSpace Z] [BorelSpace Y] [BorelSpace Z]
    {f : Y → Z} {W : Set Y} (hw : MeasurableSet W) (hf : ContinuousOn f W)
    {B : Set Z} (hb : MeasurableSet B) : MeasurableSet (W ∩ f ⁻¹' B) := by
  have hm := (continuousOn_iff_continuous_domRestrict.mp hf).measurable hb
  have hh := MeasurableSet.subtype_image hw hm
  convert hh using 1
  ext z
  exact ⟨fun hz => ⟨⟨z,hz.1⟩,hz.2,rfl⟩,by rintro ⟨w,hw',rfl⟩; exact ⟨w.2,hw'⟩⟩

private theorem chartPiece (a : M) {V B : Set M} (hv : MeasurableSet V)
    (hs : V ⊆ (extChartAt M.model a).source) (hb : MeasurableSet B) (f : Model M → ℝ≥0∞) :
    let e := extChartAt M.model a
    Measure.map e.symm ((volume.restrict (e '' V)).withDensity f) B =
      ∫⁻ z in e '' (B ∩ V), f z := by
  intro e
  have ht : MeasurableSet e.target := by
    change MeasurableSet (extChartAt M.model a).target
    rw [extChartAt_target]
    exact ((chartAt _ a).open_target.preimage M.model.continuous_symm).measurableSet.inter
      M.model.isClosed_range.measurableSet
  have sub : e '' V ⊆ e.target := image_subset_iff.mpr fun _ h => e.map_source (hs h)
  have eq (W : Set M) (hw : W ⊆ e.source) : e '' W = e.target ∩ e.symm ⁻¹' W := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨e.map_source (hw hy),show e.symm (e y) ∈ W by rwa [e.left_inv (hw hy)]⟩
    · exact fun h => ⟨_,h.2,e.right_inv h.1⟩
  have hm : MeasurableSet (e '' V) := by
    rw [eq V hs]
    exact measurableInterPreimage ht (continuousOn_extChartAt_symm a) hv
  have ha := ((continuousOn_extChartAt_symm a).aemeasurable ht).mono_measure
    (Measure.restrict_mono_set volume sub)
  have H : e.symm ⁻¹' B ∩ e '' V = e '' (B ∩ V) := by
    rw [eq V hs,eq _ (inter_subset_right.trans hs),preimage_inter]
    grind
  rw [Measure.map_apply_of_aemeasurable (ha.mono_ac (withDensity_absolutelyContinuous _ f)) hb,
    withDensity_apply',Measure.restrict_restrict' hm,H]

private noncomputable def densityAt (D : Solution g G) (p : M) (z : Model M) : ℝ :=
  let x := (extChartAt M.model p).symm z
  formPair g (fun u v => G.inner u v) (D.F x) (D.F x) x *
    Real.sqrt (Matrix.of fun j k => g.g x (chartFrame p x j) (chartFrame p x k)).det

open private reindex chartAtPoint unitChart from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompactnessExtension

private theorem reindexVolume (n : ℕ) (d : n = 4) : MeasurePreserving (reindex n d) := by
  subst n
  exact EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp D

private noncomputable def preferredChange (dim : M.dim = 4) (c : LocalChart M) (p : M) :=
  (reindex M.dim dim).symm ∘ (extChartAt M.model p) ∘ c.e

private theorem measureInChart (dim : M.dim = 4) (P : ChartPartition M)
    (D : Solution g G) (c : LocalChart M) (f : X → ℝ≥0∞)
    (hf : ∀ p z, z ∈ c.e.source → c.e z ∈ (extChartAt M.model p).source →
      f z = ENNReal.ofReal |(fderiv ℝ (preferredChange dim c p) z).det| *
        ENNReal.ofReal (densityAt D p (extChartAt M.model p (c.e z))))
    {B : Set M} (hb : MeasurableSet B) (hs : B ⊆ c.e.target) :
    D.measure P B = ∫⁻ z in c.e.symm '' B, f z := by
  let V := fun i : P.indices => c.e.source ∩ c.e ⁻¹' (B ∩ P.piece i)
  have hm (i) : MeasurableSet (V i) :=
    measurableInterPreimage c.e.open_source.measurableSet c.e.continuousOn (hb.inter (P.borel i))
  have hd : Pairwise (Function.onFun Disjoint V) := fun i j hij =>
    disjoint_left.mpr fun _ hi hj => disjoint_left.mp (P.disjoint hij) hi.2.2 hj.2.2
  have eq : c.e.symm '' B = ⋃ i, V i := by
    rw [c.e.symm_image_eq_source_inter_preimage hs]
    simp only [V,← inter_iUnion,← preimage_iUnion,P.covers,inter_univ]
  rw [eq,lintegral_iUnion hm hd, Solution.measure,Measure.sum_apply _ hb]
  refine tsum_congr fun i => ?_
  let p := P.center i
  let e := extChartAt M.model p
  let L := reindex M.dim dim
  let F := preferredChange dim c p
  let w := fun z => ENNReal.ofReal (densityAt D p z)
  have src {z} (hz : z ∈ V i) : c.e z ∈ e.source := P.subordinate i hz.2.2
  have inj : InjOn F (V i) := by
    intro x hx y hy h
    exact c.e.injOn hx.1 hy.1 (e.injOn (src hx) (src hy) (L.symm.injective h))
  have image : e '' (B ∩ P.piece i) = L '' (F '' V i) := by
    rw [image_image]
    have aux : (fun x => L (F x)) = e ∘ c.e := by
      funext x
      exact L.apply_symm_apply _
    rw [aux,Set.image_comp]
    congr 1
    ext y
    constructor
    · intro hy
      have hty := hs hy.1
      exact ⟨c.e.symm y,⟨c.e.map_target hty,by
        change c.e (c.e.symm y) ∈ B ∩ P.piece i
        rwa [c.e.right_inv hty]⟩,c.e.right_inv hty⟩
    · rintro ⟨z,hz,rfl⟩
      exact hz.2
  have der (z) (hz : z ∈ V i) : HasFDerivWithinAt F (fderiv ℝ F z) (V i) z := by
    have h : MDifferentiableAt M.model 𝓘(ℝ,Model M) e (c.e z) :=
      mdifferentiableAt_extChartAt (by simpa [e] using src hz)
    have h' := (c.smooth.contMDiffAt (c.e.open_source.mem_nhds hz.1)).mdifferentiableAt (by simp)
    exact (L.symm.differentiableAt.comp z (h.comp z h').differentiableAt).hasFDerivAt.hasFDerivWithinAt
  change Measure.map e.symm ((volume.restrict (e '' P.piece i)).withDensity w) B = _
  rw [chartPiece p (P.borel i) (P.subordinate i) hb w,image,
    ← (reindexVolume _ dim).setLIntegral_comp_emb L.toHomeomorph.measurableEmbedding,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hm i) der inj]
  apply setLIntegral_congr_fun (hm i)
  intro z hz
  have hL : L (F z) = e (c.e z) := L.apply_symm_apply _
  change _ * w (L (F z)) = f z
  rw [hL]
  exact (hf p z hz.1 (src hz)).symm

open private bracketLie from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces

theorem fieldMem {U : Set X} (ho : IsOpen U) (ha : PotentialOn G U a)
    (hz : z ∈ U) (i j : D) : field a z i j ∈ G.lie := by
  have hd (v w : X) : fderiv ℝ a z v w ∈ G.lie := by
    have h := ((ha.1.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have ht := (h.hasLineDerivAt (v := v)).tendsto_slope_zero
    have ev : Continuous (fun p : One r => p w) := by fun_prop
    apply G.lie.closed_of_finiteDimensional.mem_of_tendsto ((ev.tendsto _).comp ht)
    have hm : Tendsto (fun t : ℝ => z + t • v) (𝓝[≠] 0) (𝓝 z) := by
      simpa using ((show Continuous (fun t : ℝ => z + t • v) by fun_prop).continuousWithinAt
        (x := 0) (s := {0}ᶜ)).tendsto
    filter_upwards [hm (ho.mem_nhds hz)] with t hy
    exact G.lie.smul_mem t⁻¹ (G.lie.sub_mem (ha.2 _ hy w) (ha.2 _ hz w))
  exact G.lie.add_mem (G.lie.sub_mem (hd _ _) (hd _ _))
    (bracketLie (ha.2 _ hz _) (ha.2 _ hz _))

theorem chartMassNonneg (m : ChartMetric g c) (ha : PotentialOn G c.e.source a)
    (hz : z ∈ c.e.source) :
    let _ := m.top
    0 ≤ mass m.m m.t G a z := by
  let _ := m.top
  let F : NormalGauge.LieTensor G := fun i j =>
    ⟨_,fieldMem c.e.open_source ha hz i j⟩
  by_cases h : F = 0
  · have eq (i j : D) : field a z i j = 0 :=
      congrArg (fun f : NormalGauge.LieTensor G => (f i j).val) h
    simp [mass, NormalGauge.tensorSq, eq]
  exact (Real.sqrt_pos.mp (NormalGauge.size_pos m.m G (m.t,z)
    (Metric.ball_subset_closedBall (m.sub hz)) F h)).le

theorem chartMassContinuous (m : ChartMetric g c) (ha : PotentialOn G c.e.source a) :
    let _ := m.top
    ContinuousOn (mass m.m m.t G a) c.e.source := by
  let _ := m.top
  have ht (k : ℕ) : ContinuousOn (iteratedFDeriv ℝ k a) c.e.source := fun x hx =>
    ((ha.1.contDiffAt (c.e.open_source.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast ENat.natCast_lt_top k)).continuousAt.continuousWithinAt
  have hJ : ContinuousOn (firstJet a) c.e.source :=
    continuousOn_id.prodMk ((ht 0).prodMk (ht 1))
  have H := (jetMassContinuous m.m m.t G (m.sub.trans Metric.ball_subset_closedBall)).comp
    hJ (fun _ hx => hx)
  apply H.congr
  intro x _
  simp only [Function.comp_apply,jetMass,firstJet,jetField,iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply,mass,field,NormalGauge.tensorSq]

private theorem reindexVec (n : ℕ) (d : n = 4) (i : D) :
    reindex n d (vec i) = Pi.basisFun ℝ (Fin n) (finCongr d.symm i) := by
  subst n
  ext j
  simp [vec,reindex,Pi.basisFun_apply,Pi.single_apply]

open private chartGram scaledVolume scaledInv gramPos gramEntry Es frame frame_eq
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompactnessEquation

private theorem preferredVolume (dim : M.dim = 4) (g : RiemannianMetric M) (p : M)
    (hz : z ∈ c.e.source) (hp : c.e z ∈ (extChartAt M.model p).source) :
    Real.sqrt (chartGram g c z).det = |(fderiv ℝ (preferredChange dim c p) z).det| *
      Real.sqrt (Matrix.of fun i j => g.g (c.e z) (chartFrame p (c.e z) i)
        (chartFrame p (c.e z) j)).det := by
  let x := c.e z
  let e := extChartAt M.model p
  let L := reindex M.dim dim
  let U := mfderiv M.model 𝓘(ℝ,Model M) e x
  let J := mfderiv 𝓘(ℝ,X) M.model c.e z
  let A := (fderiv ℝ (preferredChange dim c p) z).toLinearMap
  let K := (U.inverse.comp L.toContinuousLinearMap).toLinearMap
  have h : MDifferentiableAt M.model 𝓘(ℝ,Model M) e x :=
    mdifferentiableAt_extChartAt (by simpa [e,x] using hp)
  have h' := (c.smooth.contMDiffAt (c.e.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have he : fderiv ℝ (e ∘ c.e) z = U.comp J := by
    have chain := mfderiv_comp z h h'
    rw [mfderiv_eq_fderiv] at chain
    exact chain
  have hinv := isInvertible_mfderiv_extChartAt (I := M.model) (x := p) (y := x) hp
  have key (v : X) : K (A v) = J v := by
    change U.inverse (L (fderiv ℝ (L.symm ∘ (e ∘ c.e)) z v)) = _
    have hD : DifferentiableAt ℝ (e ∘ c.e) z := (h.comp z h').differentiableAt
    have H := (L.symm.hasFDerivAt.comp z hD.hasFDerivAt).fderiv
    rw [H,he]
    exact hinv.inverse_apply_eq.mpr (L.apply_symm_apply (U (J v)))
  let B : LinearMap.BilinForm ℝ X := (g.g x).compl₁₂ K K
  let b := (EuclideanSpace.basisFun D ℝ).toBasis
  have hb (i : D) : b i = vec i := by simp [b,vec]
  have comp : chartGram g c z = (B.comp A A).toMatrix b := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,hb,hb]
    change g.g x (J (vec i)) (J (vec j)) = g.g x (K (A (vec i))) (K (A (vec j)))
    rw [key,key]
  have hk (i : D) : K (b i) = chartFrame p x (finCongr dim.symm i) := by
    rw [hb]
    change U.inverse (reindex M.dim dim (vec i)) = _
    rw [reindexVec,chartFrame,Geometry.extend,components,mfderiv_extChartAt_self]
    rfl
  let Q := Matrix.of fun i j => g.g x (chartFrame p x i) (chartFrame p x j)
  have det : (B.toMatrix b).det = Q.det := by
    rw [← Matrix.det_submatrix_equiv_self (finCongr dim.symm) Q]
    congr 1
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    change g.g x (K (b i)) (K (b j)) = _
    rw [hk,hk]
    rfl
  rw [comp,LinearMap.BilinForm.toMatrix_comp b b B A A,Matrix.det_mul,
    Matrix.det_mul,Matrix.det_transpose,LinearMap.det_toMatrix,det,
    show LinearMap.det A * Q.det * LinearMap.det A = (LinearMap.det A)^2 * Q.det by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

/-- The Riemannian density in arbitrary coordinates, before choosing a gauge. -/
private theorem chartEnergyDensity (dim : M.dim = 4) (D : Solution g G) (c : LocalChart M)
    (p : M) (z : X) (hz : z ∈ c.e.source) (hp : c.e z ∈ (extChartAt M.model p).source) :
    chartEnergy D c z = |(fderiv ℝ (preferredChange dim c p) z).det| *
      densityAt D p (extChartAt M.model p (c.e z)) := by
  let f := fun x : M => formPair g (fun u v => G.inner u v) (D.F x) (D.F x) x *
    Real.sqrt (Matrix.of fun i j => g.g x (chartFrame p x i) (chartFrame p x j)).det
  have e : densityAt D p (extChartAt M.model p (c.e z)) = f (c.e z) :=
    congrArg f ((extChartAt M.model p).left_inv hp)
  rw [e]
  unfold f
  rw [mul_left_comm,← preferredVolume dim g p hz hp]
  rfl

/-- The curvature measure in a local chart, for every measurable part of its target. -/
theorem Solution.measure_chart (D : Solution g G) (dim : M.dim = 4)
    (P : ChartPartition M) (c : LocalChart M) {B : Set M}
    (hb : MeasurableSet B) (hs : B ⊆ c.e.target) :
    D.measure P B = ∫⁻ z in c.e.symm '' B, ENNReal.ofReal (chartEnergy D c z) :=
  measureInChart dim P D c (fun z => ENNReal.ofReal (chartEnergy D c z))
    (fun p z hz hp => by
      rw [chartEnergyDensity dim D c p z hz hp, ENNReal.ofReal_mul (abs_nonneg _)]) hb hs

/-- The formula holds on a whole open chart, without a bound near its boundary. -/
theorem Solution.measure_target (D : Solution g G) (dim : M.dim = 4)
    (P : ChartPartition M) (c : LocalChart M) :
    D.measure P c.e.target = ∫⁻ z in c.e.source, ENNReal.ofReal (chartEnergy D c z) := by
  rw [D.measure_chart dim P c c.e.open_target.measurableSet Subset.rfl,
    c.e.symm_image_target_eq_source]

theorem Solution.measure_partition_independent (D : Solution g G) (hc : Closed M)
    (dim : M.dim = 4) (P Q : ChartPartition M) : D.measure P = D.measure Q := by
  choose c h using chartAtPoint hc dim
  obtain ⟨T,hT,hcov⟩ := TopologicalSpace.countable_cover_nhds (f := fun x => (c x).e.target)
    (fun x => (c x).e.open_target.mem_nhds (h x))
  refine Measure.ext_of_biUnion_eq_univ hT hcov ?_
  intro i _
  ext B hb
  have hm := hb.inter (c i).e.open_target.measurableSet
  rw [Measure.restrict_apply hb, Measure.restrict_apply hb,
    D.measure_chart dim P (c i) hm inter_subset_right,
    D.measure_chart dim Q (c i) hm inter_subset_right]

section Pullback
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem InPatch.rep {L : Solution g G} {p : M} (h : InPatch L c p a)
    (ha : PotentialOn G c.e.source a) : Represents L c (fun i => L.B.t i p) a := by
  refine ⟨⟨fun i => ⟨?_,?_⟩,?_⟩,ha,?_⟩
  · intro k l
    exact (L.B.smooth i p k l).mono fun _ hx => ⟨hx.2,h.1 hx.1⟩
  · exact fun x hx => L.B.group i p x ⟨hx.2,h.1 hx.1⟩
  · exact fun i j x hx => L.B.cocycle i j p x ⟨⟨hx.1.2,hx.2⟩,h.1 hx.1.1⟩
  · intro x hx i hi v
    rw [← h.2 x hx v]
    exact L.ym.1.2 i p _ ⟨hi,h.1 (c.e.map_source hx)⟩ _

open private representedField from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompactnessExterior

private theorem representedFieldPair (h : Represents s c u a) (hz : z ∈ c.e.source)
    (i j k l : D) :
    let F := s.F (c.e z) (c.e z)
    G.inner (field a z i j) (field a z k l) =
      G.inner (F ![frame hz i, frame hz j]) (F ![frame hz k, frame hz l]) := by
  intro F
  let x := c.e z
  have hx := s.B.covers x
  have hm := YM.CurvatureEstimate.curvature_mem G (s.B.opened x) (s.ym.1.1 x).1
    (s.ym.1.1 x).2 (s.curvature x) hx
  rw [representedField h hz i j, representedField h hz k l]
  exact G.invariant _ ((h.frame.1 x).2 _ ⟨c.e.map_source hz,hx⟩) _ (hm _ _) _ (hm _ _)

end Pullback

private theorem coordinateNorm (hc : Closed M) (dim : M.dim = 4)
    (m : ChartMetric g c) (D : Solution g G) (a : X → One r)
    (ha : (∃ u, Represents D c u a) ∨ (∃ x, InPatch D c x a))
    (hA : PotentialOn G c.e.source a)
    (z : X) (hz : z ∈ c.e.source) :
    let _ := m.top
    formPair g (fun u v => G.inner u v) (D.F (c.e z)) (D.F (c.e z)) (c.e z) * m.scale ^ 4 =
      NormalGauge.tensorSq m.m m.t G z (field a z) / 2 := by
  let _ := m.top
  obtain ⟨u,h⟩ : ∃ u, Represents D c u a := by
    rcases ha with ha | ⟨x,hx⟩
    · exact ha
    · exact ⟨_,hx.rep hA⟩
  have hg : (Matrix.of fun i j => g.g (c.e z) (frame hz i) (frame hz j)) = chartGram g c z := by
    ext i j
    rw [Matrix.of_apply, frame_eq, frame_eq, gramEntry g hz]
  rw [YM.Puncture.Limit.pair_basis g G dim (frame hz) (D.curvature _).1 (D.B.covers (c.e z)),hg,
    scaledInv m hz,div_mul_eq_mul_div]
  congr 1
  simp only [NormalGauge.tensorSq, Finset.sum_mul, Matrix.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [representedFieldPair h hz i j k l]
  have hp := m.pos
  field_simp <;> rfl

private theorem coordinateDensity (hc : Closed M) (dim : M.dim = 4)
    (m : ChartMetric g c) (D : Solution g G) (a : X → One r)
    (ha : (∃ u, Represents D c u a) ∨ (∃ x, InPatch D c x a))
    (hA : PotentialOn G c.e.source a)
    (p : M) (z : X) (hz : z ∈ c.e.source) (hp : c.e z ∈ (extChartAt M.model p).source) :
    let _ := m.top
    mass m.m m.t G a z = |(fderiv ℝ (preferredChange dim c p) z).det| *
      densityAt D p (extChartAt M.model p (c.e z)) := by
  let _ := m.top
  rw [← chartEnergyDensity dim D c p z hz hp]
  change _ = formPair g (fun u v => G.inner u v) (D.F (c.e z)) (D.F (c.e z)) (c.e z) *
    Real.sqrt (chartGram g c z).det
  rw [scaledVolume m hz,← mul_assoc,coordinateNorm hc dim m D a ha hA z hz]
  unfold mass
  ring

private theorem coordinateMeasure (hc : Closed M) (dim : M.dim = 4) (P : ChartPartition M)
    (m : ChartMetric g c) (D : Solution g G) (a : X → One r)
    (ha : (∃ u, Represents D c u a) ∨ (∃ x, InPatch D c x a))
    (hA : PotentialOn G c.e.source a)
    (B : Set M) (hb : MeasurableSet B) (hs : B ⊆ c.e.target)
    (hk : IsCompact (closure (c.e.symm '' B))) (hu : closure (c.e.symm '' B) ⊆ c.e.source) :
    let _ := m.top
    D.measure P B = ENNReal.ofReal (∫ z in c.e.symm '' B, mass m.m m.t G a z) := by
  let _ := m.top
  have eq := measureInChart dim P D c (fun z => ENNReal.ofReal (mass m.m m.t G a z))
    (fun p z hz hp => by
      rw [coordinateDensity hc dim m D a ha hA p z hz hp,ENNReal.ofReal_mul (abs_nonneg _)]) hb hs
  have hi : IntegrableOn (mass m.m m.t G a) (c.e.symm '' B) :=
    (((chartMassContinuous m hA).mono hu).integrableOn_compact hk).mono_set subset_closure
  have hmeas : MeasurableSet (c.e.symm '' B) := by
    rw [c.e.symm_image_eq_source_inter_preimage hs]
    exact measurableInterPreimage c.e.open_source.measurableSet c.e.continuousOn hb
  exact eq.trans (ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_mem hmeas).mono fun x hx => chartMassNonneg m hA (hu (subset_closure hx)))).symm

theorem Realizes.energy {H : AtlasLimit q} {L : Solution g G} (h : Realizes H F L)
    (hc : Closed M) (dim : M.dim = 4) (P : ChartPartition M) (ρ : ℕ → FiniteMeasure M)
    (hρ : ∀ n, (ρ n : Measure M) = (S n).measure P) (x : M) (hx : x ∉ F) :
    Nonempty (EnergyChart G (fun n => (ρ (H.ψ n) : Measure M)) (L.measure P) x) := by
  let i := h.idx x hx
  let m := (q i).metric
  refine ⟨{ c := C i
            center := h.center x hx
            sub := m.sub
            T := m.T
            top := m.top
            m := m.m
            t := m.t
            a := fun n => (q i).a (H.ψ n)
            b := H.A i
            potential := fun n => ((q i).rep _).potential
            bounded := ?_
            limit := H.pot i
            integral := ?_ }⟩
  · intro K hk hu k
    obtain ⟨R,hr⟩ := (q i).bounds K hk hu k
    exact ⟨R,fun n => hr (H.ψ n)⟩
  · intro B hb hs hk hu
    refine ⟨fun n => ?_,coordinateMeasure hc dim P m L (H.A i)
      (.inr ⟨x,h.patch x hx⟩) (H.compat.1 i) B hb hs hk hu⟩
    rw [hρ]
    exact coordinateMeasure hc dim P m _ _ (.inl ⟨_,(q i).rep _⟩) ((q i).rep _).potential B hb hs hk hu

noncomputable def rotate (c : LocalChart M) (u : M → M → Mat r) (k : X → Mat r)
    (p y : M) := u p y * k (c.e.symm y)

private theorem rotateFrame (hu : LocalFrame s c.e u) {k : X → Mat r}
    (hk : GaugeCompact.FrameOn G c.e.source k) :
    LocalFrame s c.e (rotate c u k) := by
  constructor
  · intro p
    refine ⟨?_,fun y hy => G.mul _ ((hu.1 p).2 y hy) _ (hk.2 _ (c.e.map_target hy.1))⟩
    intro i j
    have entry (l : Fin r) : ContDiffOn ℝ ∞ (fun x => k x l j) c.e.source :=
      (Matrix.entryLinearMap ℝ ℂ l j).toContinuousLinearMap.contDiff.comp_contDiffOn hk.1
    change ContMDiffOn M.model 𝓘(ℝ,ℂ) ∞ (fun y => (u p y * k (c.e.symm y)) i j) _
    simp only [Matrix.mul_apply]
    have mult : ContDiff ℝ ∞ (fun a : ℂ × ℂ => a.1 * a.2) := contDiff_fst.mul contDiff_snd
    exact contMDiffOn_finsetSum fun l _ => mult.contMDiff.comp_contMDiffOn
      (((hu.1 p).1 i l).prodMk_space
      ((entry l).contMDiffOn.comp (c.inverse.mono inter_subset_left)
        (fun _ h => c.e.map_target h.1)))
  · intro p q y hy
    unfold rotate
    rw [← mul_assoc,hu.2 p q y hy]

private theorem composeFrameAlgebra {U K A B C dU dK : Mat r}
    (hu : Unitary U) (hk : Unitary K)
    (h : A = Uᴴ * C * U + Uᴴ * dU) (he : dK = K * B - A * K) :
    B = (U*K)ᴴ * C * (U*K) + (U*K)ᴴ * (U*dK + dU*K) := by
  have d : U*dK + dU*K = U*K*B - C*(U*K) := by
    rw [he,solveFrame hu h]
    noncomm_ring
  have hunit : (U*K)ᴴ * (U*K) = 1 := by
    rw [Matrix.conjTranspose_mul,mul_assoc,← mul_assoc Uᴴ,hu.1,one_mul,hk.1]
  rw [d,mul_sub,← mul_assoc _ (U*K) B,hunit,one_mul,mul_assoc]
  abel

theorem Represents.rotateFrameOn (h : Represents s c u a) {k : X → Mat r}
    (hk : GaugeCompact.FrameOn G c.e.source k) (hb : PotentialOn G c.e.source b)
    (he : ∀ z ∈ c.e.source, ∀ v, fderiv ℝ k z v = k z * b z v - a z v * k z) :
    Represents s c (rotate c u k) b := by
  have hr := rotateFrame h.frame hk
  refine ⟨hr,hb,?_⟩
  intro x hx p hp v
  have ht := c.e.map_source hx
  have germ : rotate c u k p ∘ c.e =ᶠ[𝓝 x] (fun y => (u p ∘ c.e) y * k y) := by
    filter_upwards [c.e.open_source.mem_nhds hx] with y hy
    simp only [Function.comp_apply,rotate,c.e.left_inv hy]
  have d := productDeriv (LinearMap.mul ℝ (Mat r))
    ((framePullSmooth h.frame hx ht hp).differentiableAt (by simp))
    ((hk.1.contDiffAt (c.e.open_source.mem_nhds hx)).differentiableAt (by simp)) v
  unfold transform
  rw [← framePullDiff hr hx ht hp,germ.fderiv_eq]
  change b x v = (u p (c.e x) * k (c.e.symm (c.e x)))ᴴ * _ *
    (u p (c.e x) * k (c.e.symm (c.e x))) + (u p (c.e x) * k (c.e.symm (c.e x)))ᴴ * _
  rw [c.e.left_inv hx]
  have eq := h.formula x hx p hp v
  unfold transform at eq
  rw [← framePullDiff h.frame hx ht hp] at eq
  have hd : fderiv ℝ (fun y => (u p ∘ c.e) y * k y) x v =
      u p (c.e x) * fderiv ℝ k x v + fderiv ℝ (u p ∘ c.e) x v * k x := d
  rw [hd]
  exact composeFrameAlgebra (G.unitary _ ((h.frame.1 p).2 _ ⟨ht,hp⟩))
    (G.unitary _ (hk.2 _ hx)) eq (he x hx v)

private theorem fullBallMass (hc : Closed M) (dim : M.dim = 4)
    (m : ChartMetric g c) (hdom : c.e.source = (ball : Set X))
    (h : Represents s c u a) (P : ChartPartition M)
    (hf : s.measure P univ ≠ ⊤) {U : Set M} (hs : c.e.target ⊆ U) :
    let _ := m.top
    Integrable (mass m.m m.t G a) μ ∧
      (∫ z, mass m.m m.t G a z ∂μ) ≤ (s.measure P (closure U)).toReal := by
  let _ := m.top
  have eq := measureInChart dim P s c (fun z => ENNReal.ofReal (mass m.m m.t G a z))
    (fun p z hz hp => by
      rw [coordinateDensity hc dim m s a (.inl ⟨u,h⟩) h.potential p z hz hp,
        ENNReal.ofReal_mul (abs_nonneg _)]) c.e.open_target.measurableSet Subset.rfl
  rw [c.e.symm_image_target_eq_source,hdom] at eq
  have ha : PotentialOn G ball a := by rw [← hdom]; exact h.potential
  have hn := GaugeCompact.mass_nn m.m m.t ha
  have hm : AEStronglyMeasurable (mass m.m m.t G a) μ := by
    have ht := chartMassContinuous m h.potential
    rw [hdom] at ht
    exact ht.aestronglyMeasurable ball.isOpen.measurableSet
  have bound : s.measure P (closure U) < ⊤ :=
    (measure_mono (subset_univ _)).trans_lt hf.lt_top
  have le : (∫⁻ z, ENNReal.ofReal (mass m.m m.t G a z) ∂μ) ≤ s.measure P (closure U) :=
    eq.symm.le.trans (measure_mono (hs.trans subset_closure))
  exact ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hn).mpr (le.trans_lt bound)⟩,
    (integral_eq_lintegral_of_nonneg_ae hn hm).le.trans (ENNReal.toReal_mono bound.ne le)⟩

private noncomputable def LocalChart.half (c : LocalChart M) : LocalChart M where
  e := c.e.restrOpen (Metric.ball (0 : X) (1/2)) Metric.isOpen_ball
  smooth := c.smooth.mono inter_subset_left
  inverse := c.inverse.mono inter_subset_left

private theorem Represents.half (h : Represents s c u a) : Represents s c.half u a := by
  refine ⟨⟨fun p => ⟨?_,?_⟩,?_⟩,⟨h.potential.1.mono inter_subset_left,?_⟩,?_⟩
  · exact fun i j => ((h.frame.1 p).1 i j).mono fun _ hx => ⟨hx.1.1,hx.2⟩
  · exact fun y hy => (h.frame.1 p).2 y ⟨hy.1.1,hy.2⟩
  · exact fun p q y hy => h.frame.2 p q y ⟨⟨hy.1.1.1,hy.1.2⟩,hy.2⟩
  · exact fun y hy => h.potential.2 y hy.1
  · exact fun y hy => h.formula y hy.1

section Scaling
open BoundaryHodge.Localization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem gramSmooth (g : RiemannianMetric M) (c : LocalChart M) (i j : D) :
    ContDiffOn ℝ ∞ (fun z => chartGram g c z i j) c.e.source := by
  have H := g.smooth _ c.e.open_target _ _ (Es c i) (Es c j)
  apply (H.comp c.smooth (fun _ h => c.e.map_source h)).contDiffOn.congr
  intro y hy
  exact (gramEntry g hy i j).symm

private theorem constantFamily {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : T → E} (hf : Continuous f) : Family K (fun t (_ : X) => f t) := by
  refine ⟨uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨0,interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self one_pos)⟩,fun _ => contDiffOn_const,?_⟩
  intro n
  by_cases hn : n = 0
  · subst n
    simp only [iteratedFDerivWithin_zero_eq_comp,Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ X E).symm.continuous.comp
      (hf.comp continuous_fst)).continuousOn
  · simp only [iteratedFDerivWithin_const_of_ne hn,Pi.zero_apply]
    exact continuousOn_const

private theorem metricFamily (g : RiemannianMetric M) {y : T → X} {R : T → ℝ}
    (hy : Continuous y) (hr : Continuous R)
    (hs : ∀ t, MapsTo (fun z => y t + R t • z) K c.e.source) :
    ∃ m : Metrics T, ∀ t, ∀ z ∈ K, (m.inv t z)⁻¹ = chartGram g c (y t + R t • z) := by
  let A := fun t z => chartGram g c (y t + R t • z)
  have hf := constantFamily hy
  have h : Family K (fun t z => y t + R t • z) :=
    hf.add ((constantFamily hr).smul (Family.fixed hf.unique contDiffOn_id))
  have ha : EntryFamily K A := fun i j =>
    (Family.fixed c.e.open_source.uniqueDiffOn (gramSmooth g c i j)).comp h hs
  have hp (t) (x) (hx : x ∈ K) : (A t x).PosDef := gramPos g (hs t hx)
  have hi := ha.inv fun t x hx => (hp t x hx).isUnit
  refine ⟨⟨fun t x => (A t x)⁻¹, fun t x hx => (hp t x hx).inv,
    fun t i j => (hi i j).smooth t,fun n i j => (hi i j).jets n⟩,?_⟩
  intro t x hx
  let := (hp t x hx).isUnit.invertible
  exact Matrix.inv_inv_of_invertible _

private theorem smallChart (g : RiemannianMetric M) (c : LocalChart M)
    (y : X) {R : ℝ} (hr : 0 < R) (hs : ∀ z ∈ (ball : Set X), y + R • z ∈ c.e.source) :
    ∃ b : LocalChart M, b.e.source = (ball : Set X) ∧
      (∀ z, b.e z = c.e (y + R • z)) ∧ ∀ z ∈ b.e.source,
        chartGram g b z = (R ^ 2) • chartGram g c (y + R • z) := by
  obtain ⟨b,src,eb,_⟩ := unitChart c y hr hs
  refine ⟨b,src,eb,?_⟩
  intro z hz
  let f : X → X := fun z => y + R • z
  have eq : (b.e : X → M) = c.e ∘ f := funext eb
  have d : HasFDerivAt f (dil R) z := (dil R).hasFDerivAt.const_add y
  have hmd := (c.smooth.contMDiffAt (c.e.open_source.mem_nhds (hs z (src.subset hz)))).mdifferentiableAt
    (by simp)
  have key (v : X) : mfderiv 𝓘(ℝ,X) M.model (c.e ∘ f) z v =
      R • mfderiv 𝓘(ℝ,X) M.model c.e (f z) v := by
    have k := mfderiv_comp_apply z hmd d.differentiableAt.mdifferentiableAt v
    rw [mfderiv_eq_fderiv,d.fderiv] at k
    exact k.trans (map_smul _ R v)
  unfold chartGram
  rw [eq]
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, key, map_smul, LinearMap.smul_apply,
    smul_eq_mul, sq, mul_assoc]
  rfl

private theorem scaledCharts (hc : Closed M) (dim : M.dim = 4) (g : RiemannianMetric M) (p : M) :
    ∃ V ∈ 𝓝 p, ∃ (T : Type) (_ : TopologicalSpace T) (_ : CompactSpace T) (m : Metrics T),
    ∀ x ∈ V, ∀ U : Set M, IsOpen U → x ∈ U →
      ∃ (c : LocalChart M) (t : T) (R : ℝ), 0 < R ∧ c.e 0 = x ∧ c.e.target ⊆ U ∧
        c.e.source = (ball : Set X) ∧ ContinuousOn c.e K ∧ ∀ z ∈ c.e.source,
          chartGram g c z = (R ^ 2) • (m.inv t z)⁻¹ := by
  obtain ⟨c,hp⟩ := chartAtPoint hc dim p
  let o := c.e.symm p
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (c.e.open_source.mem_nhds (c.e.map_target hp))
  let B := Metric.closedBall o (r/2)
  let V := c.e.target ∩ c.e.symm ⁻¹' Metric.ball o (r/2)
  have hv : V ∈ 𝓝 p := inter_mem (c.e.open_target.mem_nhds hp)
    (c.e.symm.continuousAt hp (Metric.ball_mem_nhds o (by positivity)))
  let T := B × Set.Icc (0 : ℝ) (r/2)
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let y := fun t : T => t.1.val
  let R := fun t : T => t.2.val
  have hm (t : T) : MapsTo (fun z => y t + R t • z) K c.e.source := by
    intro z hz
    apply hs
    rw [Metric.mem_closedBall]
    have hz' : ‖z‖ ≤ 1 := by simpa [K,Metric.mem_closedBall] using hz
    have hR : 0 ≤ R t := t.2.property.1
    refine (dist_triangle _ (y t) _).trans ?_
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hR]
    have h1 := (mul_le_of_le_one_right hR hz').trans t.2.property.2
    have h2 : dist (y t) o ≤ r/2 := t.1.property
    change R t * ‖z‖ + dist (y t) o ≤ r
    linarith
  obtain ⟨m,hg⟩ := metricFamily g (show Continuous y from continuous_subtype_val.comp continuous_fst)
    (show Continuous R from continuous_subtype_val.comp continuous_snd) hm
  refine ⟨V,hv,T,inferInstance,inferInstance,m,?_⟩
  intro x hx U hu hxu
  let a := c.e.symm x
  obtain ⟨s,hs',hU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (c.e.continuousAt (c.e.map_target hx.1)
      (hu.mem_nhds (show c.e a ∈ U by rw [show c.e a = x from c.e.right_inv hx.1]; exact hxu)))
  let t : T := (⟨a,Metric.ball_subset_closedBall hx.2⟩,
    ⟨min s (r/2),le_min hs'.le (by positivity),min_le_right ..⟩)
  have hr' : 0 < R t := lt_min hs' (by positivity)
  obtain ⟨b,hb,he,hgram⟩ := smallChart g c (y t) hr'
    (fun _ hz => hm t (Metric.ball_subset_closedBall hz))
  refine ⟨b,t,R t,hr',?_,?_,hb,?_,?_⟩
  · rw [he,smul_zero,add_zero]
    exact c.e.right_inv hx.1
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := b.e.image_source_eq_target.symm.subset hw
    rw [he]
    apply hU
    change dist (y t + R t • z) (y t) ≤ s
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr']
    have hz' : ‖z‖ < 1 := by simpa [ball,Metric.mem_ball] using hb.subset hz
    exact (mul_le_of_le_one_right hr'.le hz'.le).trans (min_le_left ..)
  · exact (c.e.continuousOn.comp (show ContinuousOn (fun z : X => y t + R t • z) K by fun_prop) (hm t)).congr (fun z _ => he z)
  · intro z hz
    rw [hgram z hz,hg t z (Metric.ball_subset_closedBall (hb.subset hz))]

end Scaling

private theorem initialPotential (hc : Closed M) (dim : M.dim = 4)
    (m : ChartMetric g c) (hdom : c.e.source = (ball : Set X)) (hb : ContinuousOn c.e Localization.K) (D : Solution g G) :
    let _ := m.top
    ∃ (a : X → One r) (u : M → M → Mat r), Represents D c u a ∧ YMEquation m.m m.t a := by
  obtain ⟨a,u,h⟩ := ballRepresentation hc dim D c hdom hb
  exact ⟨a,u,h,representedYM hc dim D m hdom h⟩

/-- Before making any small-energy assumption, use scaled coordinate balls
and trivialize each individual bundle on the ball. -/
private theorem localModels (hc : Closed M) (dim : M.dim = 4) (g : RiemannianMetric M)
    (G : StructureGroup r) (p : M) :
    ∃ V ∈ 𝓝 p, ∃ (T : Type) (_ : TopologicalSpace T) (_ : CompactSpace T) (m : Metrics T),
    ∀ x ∈ V, ∀ U : Set M, IsOpen U → x ∈ U →
      ∃ (c : LocalChart M) (t : T), x ∈ c.e.target ∧ c.e.target ⊆ U ∧
        c.e.source = Metric.ball (0 : X) (1/2) ∧ Nonempty (ChartMetric g c) ∧
        ∀ (P : ChartPartition M) (D : Solution g G), (D.measure P) univ ≠ ⊤ →
          ∃ (A : X → One r) (u : M → M → Mat r), Represents D c u A ∧
            PotentialOn G ball A ∧ YMEquation m t A ∧ Integrable (mass m t G A) μ ∧
            (∫ z, mass m t G A z ∂μ) ≤ (D.measure P (closure U)).toReal := by
  obtain ⟨V,hv,T,top,comp,m,h⟩ := scaledCharts hc dim g p
  refine ⟨V,hv,T,top,comp,m,?_⟩
  intro x hxV U ho hx
  obtain ⟨c,t,R,hR,hx',ht,hdom,hbd,hg⟩ := h x hxV U ho hx
  let m' : ChartMetric g c := {
    T := T
    top := top
    m := m
    t := t
    sub := hdom.subset
    scale := R
    pos := hR
    gram := fun z hz i j => congrArg (fun A => A i j) (hg z hz) }
  have hhalf : c.half.e.source = Metric.ball (0 : X) (1/2) :=
    inter_eq_self_of_subset_right (by rw [hdom]; exact Metric.ball_subset_ball (by norm_num))
  have hx0 : x ∈ c.half.e.target := by
    rw [← hx']
    exact c.half.e.map_source (by rw [hhalf]; exact Metric.mem_ball_self (by norm_num))
  let mh : ChartMetric g c.half :=
    ⟨T,m,t,inter_subset_left.trans hdom.subset,R,hR,fun z hz => m'.gram z hz.1⟩
  refine ⟨c.half,t,hx0,fun y hy => ht hy.1,hhalf,⟨mh⟩,?_⟩
  intro P D hf
  obtain ⟨A,u,ha,hym⟩ := initialPotential hc dim m' hdom hbd D
  exact ⟨A,u,ha.half,(by rw [← hdom]; exact ha.potential),hym,fullBallMass hc dim m' hdom ha P hf ht⟩

private theorem uniformThreshold (hc : Closed M) (R : M → ℝ≥0 → Prop)
    (h : ∀ p, ∃ V ∈ 𝓝 p, ∃ ε, 0 < ε ∧ ∀ x ∈ V, R x ε) :
    ∃ δ, 0 < δ ∧ ∀ x, ∃ ε, δ ≤ ε ∧ R x ε := by
  have : CompactSpace M := hc.1
  let Good := fun K : Set M => ∃ δ, 0 < δ ∧ ∀ x ∈ K, ∃ ε, δ ≤ ε ∧ R x ε
  suffices Good univ by simpa [Good] using this
  apply isCompact_univ.induction_on (p := Good)
  · exact ⟨1,one_pos,fun _ hx => hx.elim⟩
  · rintro A B hAB ⟨δ,hδ,hh⟩
    exact ⟨δ,hδ,fun x hx => hh x (hAB hx)⟩
  · rintro A B ⟨δ,hδ,hA⟩ ⟨η,hη,hB⟩
    refine ⟨min δ η,lt_min hδ hη,?_⟩
    rintro x (hx|hx)
    · obtain ⟨ε,he,hr⟩ := hA x hx
      exact ⟨ε,(min_le_left ..).trans he,hr⟩
    · obtain ⟨ε,he,hr⟩ := hB x hx
      exact ⟨ε,(min_le_right ..).trans he,hr⟩
  · intro p _
    obtain ⟨V,hv,ε,hε,hr⟩ := h p
    exact ⟨V,mem_nhdsWithin_of_mem_nhds hv,ε,hε,fun x hx => ⟨ε,le_rfl,hr x hx⟩⟩

theorem boundedCharts (hc : Closed M) (dim : M.dim = 4) (g : RiemannianMetric M)
    (G : StructureGroup r) :
    ∃ ε : ℝ≥0, 0 < ε ∧
    ∀ (P : ChartPartition M) (S : ℕ → Solution g G) (ρ : ℕ → FiniteMeasure M)
      (W : Set M), (∀ n, (ρ n : Measure M) = (S n).measure P) →
      (∀ x ∈ W, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧
        ∀ᶠ n in atTop, (ρ n : Measure M) (closure U) < ε) →
      ∃ (I : Type) (_ : Countable I) (C : I → LocalChart M),
        Nonempty (∀ i, GaugeSequence S (C i)) ∧ (⋃ i, (C i).e.target) = W := by
  let R := fun (x : M) (ε : ℝ≥0) =>
    ∀ (P : ChartPartition M) (S : ℕ → Solution g G) (ρ : ℕ → FiniteMeasure M),
      (∀ n, (ρ n : Measure M) = (S n).measure P) →
      ∀ U : Set M, IsOpen U → x ∈ U → (∀ᶠ n in atTop, (ρ n : Measure M) (closure U) < ε) →
        ∃ c : LocalChart M, x ∈ c.e.target ∧ c.e.target ⊆ U ∧ Nonempty (GaugeSequence S c)
  have hpoint (p : M) : ∃ V ∈ 𝓝 p, ∃ ε, 0 < ε ∧ ∀ x ∈ V, R x ε := by
    obtain ⟨V,hv,T,top,comp,m,model⟩ := localModels hc dim g G p
    obtain ⟨ε,hε,est⟩ := eventualLocalBounds GaugeCompact.localBounds m G
    refine ⟨V,hv,ε,hε,?_⟩
    intro x hxV P S ρ he U ho hxU hl
    obtain ⟨c,t,hx',ht,hdom,⟨m'⟩,hm⟩ := model x hxV U ho hxU
    choose A u hu hA hym hint hb using fun n => hm P (S n) (by rw [← he]; exact measure_ne_top _ _)
    have small : ∀ᶠ n in atTop, YMEquation m t (A n) ∧ Integrable (mass m t G (A n)) μ ∧
        (∫ z, mass m t G (A n) z ∂μ) < ε := by
      filter_upwards [hl] with n hn
      refine ⟨hym n,hint n,(hb n).trans_lt ?_⟩
      rw [← he]
      simpa only [ENNReal.coe_toReal] using
        (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).mpr hn
    obtain ⟨k,b,hb',hk⟩ := est (fun _ => t) A hA small
    rw [← hdom] at hb' hk
    exact ⟨c,hx',ht,⟨⟨m',fun n => rotate c (u n) (k n),b,
      fun n => (hu n).rotateFrameOn (hk n).1 (hk n).2.1 (hk n).2.2,hb'⟩⟩⟩

  obtain ⟨ε,hε,hr⟩ := uniformThreshold hc R hpoint
  refine ⟨ε,hε,?_⟩
  intro P S ρ W he h
  suffices ∀ x ∈ W, ∃ c : LocalChart M, x ∈ c.e.target ∧ c.e.target ⊆ W ∧
      Nonempty (GaugeSequence S c) by
    obtain ⟨I,hi,C,hc,hcov⟩ := countableCharts W (fun c => Nonempty (GaugeSequence S c)) this
    exact ⟨I,hi,C,⟨fun i => (hc i).some⟩,hcov⟩
  intro x hx
  obtain ⟨U,ho,hxU,hs,hl⟩ := h x hx
  obtain ⟨η,hη,hR⟩ := hr x
  obtain ⟨c,hx',ht,hc⟩ := hR P S ρ he U ho hxU
    (hl.mono fun _ hn => hn.trans_le (ENNReal.coe_le_coe.mpr hη))
  exact ⟨c,hx',ht.trans hs,hc⟩

private theorem extendAtlas (hc : Closed M) (dim : M.dim = 4) (P : ChartPartition M)
    (ρ : ℕ → FiniteMeasure M) (ν : FiniteMeasure M)
    (he : ∀ n, (ρ n : Measure M) = (S n).measure P) (ht : Tendsto ρ atTop (𝓝 ν))
    (hcov : (⋃ i, (C i).e.target) = (F : Set M)ᶜ) (H : AtlasLimit q) :
    ∃ L : Solution g G, Nonempty (Realizes H F L) ∧
      ∀ o : Orientation M, (∀ j, (S j).asd dim o) → L.asd dim o := by
  obtain ⟨E⟩ := exteriorLimit hc dim H
  exact extendExterior hc dim E F hcov
    (punctureEnergy hc dim E F hcov P ρ ν ht he
      (fun n c => (S n).measure_target dim P c))

end Frames

end Local

private theorem geometricLimit (hc : Closed M) (d : M.dim = 4) (g : RiemannianMetric M)
    (G : StructureGroup r) :
    ∃ ε : ℝ≥0, 0 < ε ∧
    ∀ (P : ChartPartition M) (D : ℕ → Solution g G) (μ : ℕ → FiniteMeasure M)
      (ν : FiniteMeasure M) (S : Finset M),
      (∀ n, (μ n : Measure M) = (D n).measure P) →
      Tendsto μ atTop (𝓝 ν) →
      (∀ x ∉ S, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ Disjoint U (S : Set M) ∧
        ∀ᶠ n in atTop, (μ n : Measure M) (closure U) < ε) →
      ∃ (ψ : ℕ → ℕ) (L : Solution g G), StrictMono ψ ∧ LocalConvergence S (D ∘ ψ) L ∧
        (∀ x ∈ (S : Set M)ᶜ, Nonempty
          (EnergyChart G (fun n => (μ (ψ n) : Measure M)) (L.measure P) x)) ∧
        ∀ o : Orientation M, (∀ j, (D j).asd d o) → L.asd d o := by
  obtain ⟨ε,hε,h⟩ := boundedCharts hc d g G
  refine ⟨ε,hε,?_⟩
  intro P D μ ν S he ht hu
  obtain ⟨I,hi,C,⟨q⟩,hcov⟩ := h P D μ (S : Set M)ᶜ he (by
    intro x hx
    obtain ⟨U,ho,hxU,hs,hsmall⟩ := hu x hx
    exact ⟨U,ho,hxU,fun _ h => disjoint_left.mp hs h,hsmall⟩)
  obtain ⟨H⟩ := extractAtlas q
  obtain ⟨L,⟨hr⟩,ha⟩ := extendAtlas hc d P μ ν he ht hcov H
  exact ⟨H.ψ,L,H.mono,hr.convergence hcov,hr.energy hc d P μ he,ha⟩

omit [CompactSpace Y] [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [BorelSpace Y] in
private theorem packageMeasures (m : ℕ → Measure Y) (C : ℝ≥0)
    (hb : ∀ n, m n univ ≤ C) : ∃ μ : ℕ → FiniteMeasure Y,
      (∀ n, (μ n : Measure Y) = m n) ∧ ∀ n, (μ n).mass ≤ C := by
  let μ : ℕ → FiniteMeasure Y := fun n => ⟨m n, ⟨(hb n).trans_lt ENNReal.coe_lt_top⟩⟩
  refine ⟨μ,fun _ => rfl, fun n => ENNReal.coe_le_coe.mp ?_⟩
  rw [FiniteMeasure.mass, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact hb n

set_option maxHeartbeats 400000 in
theorem uhlenbeckCompactness : Specs.IndexGeometry.GEO12.uhlenbeckCompactnessType := by
  intro M hc d g r G
  have : CompactSpace M := hc.1
  obtain ⟨ε,he,hg⟩ := geometricLimit hc d g G
  refine ⟨ε,he,?_⟩
  intro P D C hb
  obtain ⟨μ,hμ,hm⟩ := packageMeasures (fun n => (D n).measure P) C hb
  obtain ⟨φ,hφ,ν,hν⟩ := extract μ C hm
  obtain ⟨S,hS,hu⟩ := mark hν (ENNReal.coe_pos.mpr he)
  obtain ⟨ψ,L,hψ,hl,hchart,ha⟩ := hg P (D ∘ φ) (μ ∘ φ) ν S (fun n => hμ (φ n)) hν hu
  have hlocal := glueLocalMass (fun n => (μ (φ (ψ n)) : Measure M)) (L.measure P)
    (S : Set M)ᶜ (fun x hx => (hchart x hx).some.localMass)
  have hfin := finiteOfLocalMass (hν.comp hψ.tendsto_atTop) (L.measure P) S
    (fun x _ => L.noAtoms P d x) hlocal
  have hr := identify (hν.comp hψ.tendsto_atTop) (L.measure P) (S : Set M)ᶜ
    S.finite_toSet.isClosed.isOpen_compl hlocal
  refine ⟨φ ∘ ψ,S,L,(fun x => ν {x}),μ ∘ φ ∘ ψ,ν,hφ.comp hψ,hl,fun n => hμ (φ (ψ n)),
    hν.comp hψ.tendsto_atTop,?_,?_,fun o h => ha o fun j => h (φ j)⟩
  · intro x hx
    apply ENNReal.coe_le_coe.mp
    rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact (hS x).mp hx
  · simp only [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact defect _ _ S hr (fun x _ => L.noAtoms P d x)

end IndexGeometry.GEO12.Concentration
