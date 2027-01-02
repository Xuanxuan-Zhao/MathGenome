import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC04_08
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MapHeatBounds
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalMapHeat

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
namespace IndexGeometry.GEO12.C0408
open Geometry MapEnergy Extrinsic LocalMapHeat MapHeatBounds Parabolic Parabolic.Systems
open Sobolev Parabolic.C06_05
variable {M N : Manifold} {n : ℕ} (D : Projection N n)
  (hc : Closed M) (hn : Closed N) (g : RiemannianMetric M) (h : RiemannianMetric N)
  (curv : ∀ y v w, rm h y v w w v ≤ 0)
  {F : ℝ → M → N} {I : Set ℝ}

open Transport.Native TensorCalculus Bochner.MapFormula Sobolev.Scale
include hc hn curv D in
lemma tailBounds (hi : I.OrdConnected) (hz : 0 ∈ I) (hf : heatFlow g h I F)
    {δ : ℝ} (hd : 0 < δ) {J : Set ℝ} (hj : J ⊆ I) (hl : ∀ t ∈ J, 2*δ ≤ t) :
    SpatialBounds (E := ambientBundle M n) J (fun t => D.emb ∘ F t) := by
  intro k a S hS hs
  have sub : S ⊆ (chart a).source := fun _ hx => (hs hx).1
  obtain ⟨C,hC⟩ := derivative hc hn g h curv I F hi hz hf n D.emb D.smooth δ hd a
    (chart a '' S) (hS.image_of_continuousOn ((continuousOn_extChartAt (I := M.model) a).mono sub))
    (image_subset_iff.mpr fun _ hx => (chart a).map_source (sub hx)) k
  refine ⟨‖(coords n).toContinuousLinearMap‖ * C, fun t ht x hx => ?_⟩
  change ‖iteratedFDeriv ℝ k (coords n ∘ (D.emb ∘ F t ∘ (chart a).symm)) (chart a x)‖ ≤ _
  rw [ContinuousLinearEquiv.iteratedFDeriv_comp_left]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_left (hC t (hj ht) (hl t ht) _ (mem_image_of_mem _ hx)) (norm_nonneg _))

include hc g in
lemma slope (a x : M) (hx : x ∈ (chart a).source) {u : M → N}
    (hu : Smooth M N u) (i : Ix M) :
    first (flat M n) (D.emb ∘ u) x (axis a x i) =
    fderiv ℝ (D.emb ∘ u ∘ (chart a).symm) (chart a x) (Pi.single i 1) := by
  have H := Reference.first_cov (background hc g n) isOpen_univ (mem_univ x)
    (ambientSection.mpr (D.smooth.comp hu).contMDiffOn) (axis a x i)
  have A := chart_first hc a ((chart a).map_source hx) hu D.smooth (Pi.single i 1)
  dsimp only at A
  rw [(chart a).left_inv hx] at A
  refine H.trans ?_
  change mvfderiv M.model (D.emb ∘ u) x (axis a x i) = _
  rw [A, mvfderiv_comp_apply x ((D.smooth _).mdifferentiableAt (by simp))
    ((hu _).mdifferentiableAt (by simp))]
  unfold axis coordField Geometry.extend
  rw [coord_basis, Pi.basisFun_apply]
  rfl

include hc hn curv D in
lemma extendFlow {T : ℝ} (ht : 0 < T) (hf : heatFlow g h (Ico 0 T) F) :
    ∃ b, T < b ∧ ∃ G, G 0 = F 0 ∧ heatFlow g h (Icc 0 b) G := by
  let B := D.coefficient g h
  let Q := D.system g B
  let U := fun t => D.emb ∘ F t
  have rep := D.represents g h hc
  have hs := (D.solution_iff hc g h B rep (uniqueDiffOn_Ico 0 T) U).mpr
    (D.liftFlow g h (uniqueDiffOn_Ico 0 T) hf)
  let J := Ico (T/2) T
  have hj : J ⊆ Ico 0 T := Ico_subset_Ico_left (by linarith)
  have hz : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,ht⟩
  have hb := tailBounds D hc hn g h curv ordConnected_Ico hz hf
    (δ := T/4) (by linarith) hj (fun t h => by linarith [h.1])
  have ha : CompactJets (background hc g n) Q J U := by
    intro a S hS hs'
    have sub : S ⊆ (chart a).source := fun _ hx => (hs' hx).1
    obtain ⟨C,hC⟩ := derivative hc hn g h curv _ F ordConnected_Ico hz hf n D.emb D.smooth
      (T/4) (by linarith) a (chart a '' S)
      (hS.image_of_continuousOn ((continuousOn_extChartAt (I := M.model) a).mono sub))
      (image_subset_iff.mpr fun _ hx => (chart a).map_source (sub hx)) 1
    let L := fun (p : Model M × ℝ × N × (Model M →L[ℝ] Ambient n)) =>
      (p.1,p.2.1,coords n (D.emb p.2.2.1),fun i : Ix M => coords n (p.2.2.2 (Pi.single i 1)))
    let := hn.1
    refine ⟨L '' ((chart a '' S) ×ˢ Icc (T/2) T ×ˢ univ ×ˢ Metric.closedBall 0 C),
      ((hS.image_of_continuousOn ((continuousOn_extChartAt (I := M.model) a).mono sub)).prod
        (isCompact_Icc.prod (isCompact_univ.prod (isCompact_closedBall _ _)))).image ?_, ?_, ?_⟩
    · have := D.smooth.continuous
      unfold L
      fun_prop
    · rintro _ ⟨⟨z,t,y,A⟩,hp,rfl⟩
      obtain ⟨x,hx,rfl⟩ := hp.1
      refine ⟨⟨x,⟨⟨sub hx,trivial⟩,trivial⟩,rfl⟩,?_⟩
      change (coords n).symm (coords n (D.emb y)) ∈ D.W
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact D.covers (mem_range_self _)
    · intro t hJ x hx
      have H := hC t (hj hJ) (by linarith [hJ.1]) _ (mem_image_of_mem _ hx)
      rw [norm_iteratedFDeriv_one] at H
      refine ⟨(chart a x,t,F t x,fderiv ℝ (D.emb ∘ F t ∘ (chart a).symm) (chart a x)),
        ⟨mem_image_of_mem _ hx,⟨hJ.1,hJ.2.le⟩,trivial,by simpa using H⟩,?_⟩
      exact congrArg (fun d : Ix M → Fin n → ℝ => (chart a x,t,coords n (D.emb (F t x)),d))
        (funext fun i => congrArg (coords n) (slope D hc g a x (sub hx)
          (flow_slice g h hf (hj hJ)) i).symm)
  obtain ⟨b,hb',V,hV,he,_⟩ := smooth_continuation _ _ 0
    (D.parabolic hc g h B rep (D.coefficientSmooth g h hc)) (Or.inl rfl) 0 T ht U hs
    ⟨T/2,⟨by linarith,by linarith⟩,ha,hb⟩
  have sol := (D.solution_iff hc g h B rep (uniqueDiffOn_Icc (ht.trans hb')) V).mp hV
  have hr := (preservation M N hc hn g h n D.emb D.smooth D.embedding D.inj D.W D.P D.isOpen
    D.covers D.regular D.nearest 0 b (ht.trans hb') V sol.1 sol.2.1 sol.2.2).2
    (fun x => ⟨F 0 x,(congrFun (he hz) x).symm⟩)
  refine ⟨b,hb',_,?_,D.projectFlow g h (uniqueDiffOn_Icc (ht.trans hb')) sol hr⟩
  rw [he hz]
  exact funext fun x => D.left (F 0 x)

lemma restrictFlow (hf : heatFlow g h I F) {J : Set ℝ} (hj : J ⊆ I)
    (hu : UniqueDiffOn ℝ J) : heatFlow g h J F := by
  refine ⟨hf.1.mono (prod_mono hj Subset.rfl), fun t ht x => ?_⟩
  have H : ContMDiffOn 𝓘(ℝ,ℝ) N.model ∞ (fun r => F r x) I :=
    hf.1.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ hr => ⟨hr,trivial⟩)
  unfold velocity
  rw [mfderivWithin_subset hj (hu t ht).uniqueMDiffWithinAt
    ((H t (hj ht)).mdifferentiableWithinAt (by simp))]
  exact hf.2 t (hj ht) x

def Times (u : M → N) := {b : ℝ | 0 < b ∧ ∃ F, F 0 = u ∧ heatFlow g h (Icc 0 b) F}

include hc hn in
lemma glue {u : M → N} (hI : I ⊆ Ici 0) (hz : 0 ∈ I)
    (hop : ∀ t ∈ I, I =ᶠ[𝓝 t] Ici 0)
    (ht : ∀ t ∈ I, ∃ b ∈ Times g h u, t < b) :
    ∃ F, F 0 = u ∧ heatFlow g h I F := by
  classical
  have ex (t : ℝ) (ht' : t ∈ I) :
      ∃ b : ℝ, t < b ∧ ∃ G, G 0 = u ∧ heatFlow g h (Icc 0 b) G := by
    obtain ⟨b,⟨_,H⟩,hb⟩ := ht t ht'
    exact ⟨b,hb,H⟩
  let : Nonempty (ℝ → M → N) := ⟨fun _ => u⟩
  choose! b hb G hi hs using ex
  let F := fun t => G t t
  have eq (t : ℝ) (ht' : t ∈ I) (r : ℝ) (hr : r ∈ I) (hr' : r < b t) : F r = G t r := by
    have h0 : 0 ≤ r := hI hr
    have hm := lt_min (hb r hr) hr'
    exact LocalMapHeat.uniqueness M N hc hn g h (Icc 0 (min (b r) (b t))) 0
      ordConnected_Icc (isLeast_Icc (h0.trans hm.le)) _ _
      (restrictFlow g h (hs r hr) (Icc_subset_Icc_right (min_le_left _ _))
        (uniqueDiffOn_Icc (h0.trans_lt hm)))
      (restrictFlow g h (hs t ht') (Icc_subset_Icc_right (min_le_right _ _))
        (uniqueDiffOn_Icc (h0.trans_lt hm)))
      ((hi r hr).trans (hi t ht').symm) ⟨h0,hm.le⟩
  refine ⟨F,hi 0 hz,?_,?_⟩
  · rintro ⟨t,x⟩ ⟨ht',_⟩
    have H := (hs t ht').1 (t,x) ⟨⟨hI ht',(hb t ht').le⟩,trivial⟩
    apply (H.mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq _ rfl
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (continuous_fst.continuousAt (gt_mem_nhds (hb t ht')))] with p hp hp'
      exact ⟨⟨hI hp.1,le_of_lt hp'⟩,trivial⟩
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (continuous_fst.continuousAt (gt_mem_nhds (hb t ht')))] with p hp hp'
      exact congrFun (eq t ht' _ hp.1 hp') _
  · intro t ht' x
    have he : (fun r => F r x) =ᶠ[𝓝[I] t] (fun r => G t r x) := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (hb t ht'))] with r hr hlt
      exact congrFun (eq t ht' r hr hlt) x
    have H := (hs t ht').2 t ⟨hI ht',(hb t ht').le⟩ x
    have heq : I =ᶠ[𝓝 t] Icc 0 (b t) := by
      apply (hop t ht').trans
      filter_upwards [gt_mem_nhds (hb t ht')] with r hr
      exact propext ⟨fun h => ⟨h,le_of_lt hr⟩,fun h => h.1⟩
    unfold velocity
    rw [he.mfderivWithin_eq rfl, mfderivWithin_congr_set heq]
    exact H

include hc hn curv D in
lemma globalFlow (u : M → N) (hu : Smooth M N u) :
    ∃ F, F 0 = u ∧ heatFlow g h (Ici 0) F := by
  obtain ⟨b,hb,hf⟩ := LocalMapHeat.existence M N hc hn g h 0 u hu
  have hm : b ∈ Times g h u := ⟨hb,hf⟩
  apply glue hc hn g h Subset.rfl (show (0:ℝ) ≤ 0 from le_rfl) (fun _ _ => EventuallyEq.rfl)
  intro t _
  by_contra! H
  have hbd : BddAbove (Times g h u) := ⟨t,fun _ h => H _ h⟩
  let T := sSup (Times g h u)
  have ht : 0 < T := hb.trans_le (le_csSup hbd hm)
  obtain ⟨F,h0,hF⟩ := glue hc hn g h (u := u) (I := Ico 0 T)
    (fun _ h => h.1) ⟨le_rfl,ht⟩ (fun r hr => by
      filter_upwards [gt_mem_nhds hr.2] with s hs
      exact propext ⟨fun h => h.1,fun h => ⟨h,hs⟩⟩)
    (fun r hr => exists_lt_of_lt_csSup ⟨b,hm⟩ hr.2)
  obtain ⟨c,hc',G,hG,hs⟩ := extendFlow D hc hn g h curv ht hF
  exact hc'.not_ge (le_csSup hbd (show c ∈ Times g h u from ⟨ht.trans hc',G,hG.trans h0,hs⟩))

section Compactness
open scoped NNReal
open BoundedContinuousFunction
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
abbrev Der (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin k => X) V

lemma limitJets {s : Set X} (ho : IsOpen s) (f : ℕ → X → V) (v : X → V)
    (hs : ∀ j, ∀ x ∈ s, ContDiffAt ℝ ∞ (f j) x)
    (hp : ∀ x ∈ s, Tendsto (fun j => f j x) atTop (𝓝 (v x)))
    (hL : ∀ k : ℕ, ∃ L, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (f j)) L atTop s) :
    ContDiffOn ℝ ∞ v s ∧ ∀ k : ℕ, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (f j))
      (iteratedFDeriv ℝ k v) atTop s := by
  choose L hl using hL
  have H (k : ℕ) : EqOn (L k) (iteratedFDeriv ℝ k v) s ∧
      ∀ x ∈ s, DifferentiableAt ℝ (iteratedFDeriv ℝ k v) x := by
    have step (i : ℕ) (he : EqOn (L i) (iteratedFDeriv ℝ i v) s) (x : X) (hx : x ∈ s) :
        HasFDerivAt (iteratedFDeriv ℝ i v)
          ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => X) V) (L (i+1) x)) x := by
      let A := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => X) V
      apply hasFDerivAt_of_tendstoUniformlyOn (l := atTop) (f := fun j => iteratedFDeriv ℝ i (f j))
        (f' := fun j => fderiv ℝ (iteratedFDeriv ℝ i (f j))) (g' := A ∘ L (i+1)) ho _ _ _ hx
      · apply (A.isometry.uniformContinuous.comp_tendstoUniformlyOn (hl (i+1))).congr
        exact Eventually.of_forall fun j y _ => A.apply_symm_apply _
      · exact fun j y hy => ((hs j y hy).differentiableAt_iteratedFDeriv (m := i) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))).hasFDerivAt
      · exact fun y hy => ((hl i).congr_right he).tendsto_at hy
    have aux (i : ℕ) : EqOn (L i) (iteratedFDeriv ℝ i v) s := by
      induction i with
      | zero =>
        intro x hx
        apply tendsto_nhds_unique ((hl 0).tendsto_at hx)
        exact (continuousMultilinearCurryFin0 ℝ X V).symm.continuous.continuousAt.tendsto.comp
          (hp x hx)
      | succ i ih =>
        intro x hx
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,(step i ih x hx).fderiv]
        exact (LinearIsometryEquiv.symm_apply_apply _ _).symm
    exact ⟨aux k,fun x hx => (step k (aux k) x hx).differentiableAt⟩
  refine ⟨contDiffOn_of_differentiableOn fun i _ => ?_,fun k => (hl k).congr_right (H k).1⟩
  exact (show DifferentiableOn ℝ (iteratedFDeriv ℝ i v) s from
    fun x hx => ((H i).2 x hx).differentiableWithinAt).congr
      (fun x hx => iteratedFDerivWithin_of_isOpen i ho hx)

lemma extract [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] {ι : Type} [Countable ι]
    (B : ι → Set X) (hk : ∀ i, IsCompact (B i)) (hv : ∀ i, Convex ℝ (B i))
    (f : ι → ℕ → X → V) (hs : ∀ i j, ∀ x ∈ B i, ContDiffAt ℝ ∞ (f i j) x)
    (hb : ∀ i k, ∃ C, ∀ j, ∀ x ∈ B i, ‖iteratedFDeriv ℝ k (f i j) x‖ ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i k, ∃ L,
      TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (f i (σ j))) L atTop (B i) := by
  classical
  have (i : ι) : CompactSpace (B i) := isCompact_iff_compactSpace.mp (hk i)
  let Y (p : ι × ℕ) := BoundedContinuousFunction (B p.1) (Der X V p.2)
  let A (j : ℕ) (p : ι × ℕ) : Y p := mkOfCompact
    ⟨_,continuousOn_iff_continuous_domRestrict.mp (show ContinuousOn
      (iteratedFDeriv ℝ p.2 (f p.1 j)) (B p.1) from fun x hx =>
      ((hs _ _ x hx).differentiableAt_iteratedFDeriv (m := p.2) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))).continuousAt.continuousWithinAt)⟩
  have fd (k : ℕ) : FiniteDimensional ℝ (Der X V k) := by
    induction k with
    | zero => exact (continuousMultilinearCurryFin0 ℝ X V).symm.toLinearEquiv.finiteDimensional
    | succ k ih =>
      let e : Der X V (k+1) ≃ₗᵢ[ℝ] (X →L[ℝ] Der X V k) :=
        continuousMultilinearCurryLeftEquiv ℝ (fun _ => X) V
      exact e.symm.toLinearEquiv.finiteDimensional
  have ha (p : ι × ℕ) : IsCompact (closure (range fun j => A j p)) := by
    have := fd p.2
    obtain ⟨C,hC⟩ := hb p.1 p.2
    obtain ⟨R,hR⟩ := hb p.1 (p.2+1)
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 C) (isCompact_closedBall _ _)
    · rintro _ x ⟨j,rfl⟩
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hC j x x.property
    apply (LipschitzWith.uniformEquicontinuous _ (Real.toNNReal R) ?_).equicontinuous
    rintro ⟨_,j,rfl⟩
    apply LipschitzOnWith.to_restrict (f := iteratedFDeriv ℝ p.2 (f p.1 j))
    apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (𝕜 := ℝ) (fun x hx => (hs _ _ _ hx).differentiableAt_iteratedFDeriv (m := p.2) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))) _ (hv _)
    intro x hx
    rw [← NNReal.coe_le_coe,coe_nnnorm,norm_fderiv_iteratedFDeriv]
    exact (hR j x hx).trans (Real.le_coe_toNNReal _)
  obtain ⟨l,_,σ,hσ,hl⟩ := (isCompact_pi_infinite ha).tendsto_subseq
    (x := A) (fun j p => subset_closure (mem_range_self j))
  refine ⟨σ,hσ,fun i k => ⟨fun x => if hx : x ∈ B i then l (i,k) ⟨x,hx⟩ else 0,?_⟩⟩
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  have H := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (tendsto_pi_nhds.mp hl (i,k))
  convert H using 1
  · rfl
  · funext x
    exact dite_eq_left x.property
end Compactness

def Converges (u : ℕ → M → N) (v : M → N) :=
  ∀ x : M, ∃ (a : M) (B : Set (Model M)), x ∈ (chart a).source ∧
    B ∈ 𝓝 (chart a x) ∧ B ⊆ (chart a).target ∧
    ∀ k : ℕ, TendstoUniformlyOn
      (fun j => iteratedFDeriv ℝ k (D.emb ∘ u j ∘ (chart a).symm))
      (iteratedFDeriv ℝ k (D.emb ∘ v ∘ (chart a).symm)) atTop B

include hc hn curv in
lemma compactSlices (hf : heatFlow g h (Ici 0) F) (t : ℕ → ℝ) (ht : ∀ j, 2 ≤ t j) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ v, Smooth M N v ∧ Converges D (F ∘ t ∘ σ) v := by
  classical
  let := hc.1
  let := hn.1
  choose r hr hsub using fun a : M => Metric.nhds_basis_closedBall.mem_iff.mp
    ((openTarget hc a).mem_nhds ((chart a).map_source (mem_extChartAt_source a)))
  let B := fun a => Metric.closedBall (chart a a) (r a)
  let U := fun a => (chart a).source ∩ (chart a) ⁻¹' interior (B a)
  have hu (a : M) : IsOpen (U a) :=
    (continuousOn_extChartAt (I := M.model) a).isOpen_inter_preimage (isOpen_extChartAt_source a) isOpen_interior
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hu (fun x _ => mem_iUnion.mpr
    ⟨x,mem_extChartAt_source x,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ (hr x))⟩)
  let f := fun (a : s) j => D.emb ∘ F (t j) ∘ (chart a.val).symm
  have ht' (j) : t j ∈ Ici 0 := (show (0:ℝ) ≤ 2 by norm_num).trans (ht j)
  have sm (a : s) (j) (z) (hz : z ∈ B a.val) : ContDiffAt ℝ ∞ (f a j) z := by
    have hinv := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) a.val
      (hsub a.val hz)).contMDiffAt ((openTarget hc a.val).mem_nhds (hsub a.val hz))
    exact contMDiffAt_iff_contDiffAt.mp ((D.smooth _).comp z
      (((flow_slice g h hf (ht' j)) _).comp z hinv))
  obtain ⟨σ,hσ,hL⟩ := extract (fun a : s => B a.val) (fun _ => isCompact_closedBall _ _)
    (fun _ => convex_closedBall _ _) f sm (fun a k => by
      obtain ⟨C,hC⟩ := derivative hc hn g h curv _ F ordConnected_Ici (show (0:ℝ) ≤ 0 from le_rfl) hf n
        D.emb D.smooth 1 one_pos a.val (B a.val) (isCompact_closedBall _ _) (hsub a.val) k
      exact ⟨C,fun j => hC _ (ht' j) (by simpa using ht j)⟩)
  have cover (x : M) : ∃ a : s, x ∈ U a.val := by
    obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨⟨a,ha⟩,hx⟩
  let u := F ∘ t ∘ σ
  have pt (x : M) : ∃ y, Tendsto (fun j => D.emb (u j x)) atTop (𝓝 (D.emb y)) := by
    obtain ⟨a,hx,hz⟩ := cover x
    obtain ⟨L,hl⟩ := hL a 0
    have H := (continuousMultilinearCurryFin0 ℝ (Model M) (Ambient n)).continuous.continuousAt.tendsto.comp
      (hl.tendsto_at (interior_subset hz))
    have hh : Tendsto (fun j => D.emb (u j x)) atTop
        (𝓝 ((continuousMultilinearCurryFin0 ℝ (Model M) (Ambient n)) (L (chart a.val x)))) := by
      change Tendsto (fun j => D.emb (u j ((chart a.val).symm (chart a.val x)))) _ _ at H
      rwa [(chart a.val).left_inv hx] at H
    obtain ⟨y,hy⟩ := (isCompact_range D.smooth.continuous).isClosed.mem_of_tendsto hh
      (Eventually.of_forall fun j => mem_range_self _)
    exact ⟨y,hy.symm ▸ hh⟩
  choose v hv using pt
  have loc (a : s) := limitJets (s := interior (B a.val)) isOpen_interior (fun j => f a (σ j))
    (D.emb ∘ v ∘ (chart a.val).symm) (fun j z hz => sm a _ z (interior_subset hz))
    (fun z _ => hv _) (fun k => (hL a k).imp fun _ hl => hl.mono interior_subset)
  refine ⟨σ,hσ,v,?_,?_⟩
  · have he : ContMDiff M.model 𝓘(ℝ,Ambient n) ∞ (D.emb ∘ v) := by
      intro x
      obtain ⟨a,hx,hz⟩ := cover x
      have H := (contMDiffAt_iff_contDiffAt.mpr ((loc a).1.contDiffAt
        (isOpen_interior.mem_nhds hz))).comp x (contMDiffAt_extChartAt' (I := M.model) (n := ∞) (x := a.val) (by simpa [Sobolev.chart] using hx))
      apply H.congr_of_eventuallyEq
      filter_upwards [(isOpen_extChartAt_source a.val).mem_nhds hx] with y hy
      simp only [Function.comp_apply,(chart a.val).left_inv hy]
    exact (D.regular.comp_contMDiff he (fun x => D.covers (mem_range_self _))).congr
      (fun x => (D.left (v x)).symm)
  · intro x
    obtain ⟨a,hx,hz⟩ := cover x
    exact ⟨a.val,interior (B a.val),hx,isOpen_interior.mem_nhds hz,
      interior_subset.trans (hsub a.val),(loc a).2⟩

include hc in
lemma uniformSlices {u : ℕ → M → N} {v : M → N} (hl : Converges D u v)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ j in atTop, ∀ x, dist (D.emb (v x)) (D.emb (u j x)) < ε := by
  let := hc.1
  choose a B hx hb _ hL using hl
  let U (x : M) := (chart (a x)).source ∩ (chart (a x)) ⁻¹' B x
  obtain ⟨s,_,hs⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => by
    have h := (isOpen_extChartAt_source (I := M.model) (a x)).mem_nhds (hx x)
    exact inter_mem h ((continuousOn_extChartAt (a x)).continuousAt h (hb x)))
  have H (x : M) : ∀ᶠ j in atTop, ∀ y ∈ U x, dist (D.emb (v y)) (D.emb (u j y)) < ε := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hL x 0) ε he] with j hj
    intro y hy
    have h := hj _ hy.2
    rw [← (continuousMultilinearCurryFin0 ℝ (Model M) (Ambient n)).isometry.dist_eq] at h
    change dist (D.emb (v ((chart (a x)).symm (chart (a x) y))))
      (D.emb (u j ((chart (a x)).symm (chart (a x) y)))) < ε at h
    rwa [(chart (a x)).left_inv hy.1] at h
  filter_upwards [(eventually_all_finset s).mpr (fun x _ => H x)] with j hj
  intro y
  obtain ⟨x,hx',hy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
  exact hj x hx' y hy

include hc hn in
lemma homotopy (hf : heatFlow g h (Ici 0) F) {t : ℕ → ℝ} (ht : ∀ j, 0 ≤ t j)
    {v : M → N} (hv : Smooth M N v) (hl : Converges D (F ∘ t) v) :
    ∃ H : ℝ × M → N, ContinuousOn H (Icc 0 1 ×ˢ univ) ∧
      (∀ x, H (0,x) = F 0 x) ∧ ∀ x, H (1,x) = v x := by
  let := hn.1
  obtain ⟨ε,he,hw⟩ := (isCompact_range D.smooth.continuous).exists_thickening_subset_open
    D.isOpen D.covers
  obtain ⟨j,hj⟩ := (uniformSlices D hc hl he).exists
  let r := fun s : ℝ => min (2*s) 1 * t j
  let b := fun s : ℝ => max (2*s-1) 0
  let A := fun p : ℝ × M => D.emb (F (r p.1) p.2)
  let V := fun p : ℝ × M => A p + b p.1 • (D.emb (v p.2) - A p)
  refine ⟨D.P ∘ V, D.regular.continuousOn.comp ?_ ?_, ?_, ?_⟩
  · have ha : ContinuousOn A (Icc 0 1 ×ˢ univ) := by
      apply D.smooth.continuous.comp_continuousOn
      apply hf.1.continuousOn.comp (f := fun p : ℝ × M => (r p.1,p.2))
      · unfold r
        fun_prop
      · exact fun p hp => ⟨mul_nonneg (le_min (mul_nonneg (by norm_num) hp.1.1) zero_le_one)
          (ht j),trivial⟩
    exact ha.add ((show Continuous (fun p : ℝ × M => b p.1) by unfold b; fun_prop).continuousOn.smul
      (((D.smooth.continuous.comp hv.continuous).comp continuous_snd).continuousOn.sub ha))
  · rintro ⟨s,x⟩ ⟨hs,_⟩
    apply hw
    refine Metric.mem_thickening_iff.mpr ⟨A (s,x),mem_range_self _,?_⟩
    simp only [V,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    by_cases hle : 2*s ≤ 1
    · simpa [b,max_eq_right (sub_nonpos.mpr hle)] using he
    · have ha : A (s,x) = D.emb (F (t j) x) := by simp [A,r,min_eq_right (le_of_not_ge hle)]
      rw [ha]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
        (abs_le.mpr ⟨by unfold b; grind,by unfold b; grind⟩)) (by simpa [dist_eq_norm] using hj x)
  · intro x
    simp [V,A,b,r]
    exact D.left _
  · intro x
    norm_num [V,A,b,r]
    exact D.left _

open MeasureTheory
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

def square (u : M → N) (x : M) := h.g (u x) (tension g h u x) (tension g h u x)

lemma squareCont {u : M → N} (hu : Smooth M N u) : Continuous (square g h u) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (along_metric h hu isOpen_univ (mem_univ x) (tension_smooth g h hu)
    (tension_smooth g h hu) 0).1.continuousAt

include hc hn in
lemma times (P : ChartPartition M) (hf : heatFlow g h (Ici 0) F) :
    ∃ t : ℕ → ℝ, (∀ j, 2 ≤ t j) ∧ Tendsto t atTop atTop ∧
      Tendsto (fun j => loss g h P (F (t j))) atTop (𝓝 0) := by
  let E := fun s => Variation.E g h P (F s)
  have aux (j : ℕ) : ∃ t : ℝ, j + 2 ≤ t ∧ loss g h P (F t) ≤ E 0 / (j + 1) := by
    let a : ℝ := j + 2
    let b : ℝ := a + (j + 1)
    have ha : 0 < a := by unfold a; positivity
    have hb : a < b := by unfold b; linarith
    have H (s : ℝ) (hs : a ≤ s) := energy_rate g h P hc hf
      (Ici_mem_nhds (ha.trans_le hs))
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope E (fun s => -loss g h P (F s)) hb
      (fun s hs => (H s hs.1).continuousAt.continuousWithinAt) (fun s hs => H s hs.1.le)
    refine ⟨t,ht.1.le,?_⟩
    have he' : E a ≤ E 0 := energy_le_initial g h P hc hn ordConnected_Ici
      (show (0:ℝ) ≤ 0 from le_rfl) hf ha.le ha.le
    have h0 : 0 ≤ E b := ENNReal.toReal_nonneg
    rw [show b-a = j+1 by unfold b; ring,eq_div_iff (by positivity)] at he
    rw [le_div_iff₀ (by positivity)]
    linarith
  choose t ht hE using aux
  refine ⟨t,fun j => by linarith [ht j],tendsto_atTop_mono
    (fun j => (show (j:ℝ) ≤ t j by linarith [ht j])) tendsto_natCast_atTop_atTop,?_⟩
  exact squeeze_zero (fun j => loss_nonneg g h P _) hE
    (tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ => show (j:ℝ) ≤ j+1 by linarith) tendsto_natCast_atTop_atTop))

include hc in
lemma aeSmall (P : ChartPartition M) (μ : Heat.Volume g) {u : ℕ → M → N}
    (hu : ∀ j, Smooth M N (u j)) (hl : Tendsto (fun j => loss g h P (u j)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ.ν.μ,
      Tendsto (fun j => square g h (u (σ j)) x) atTop (𝓝 0) := by
  let := hc.1
  let := Heat.Spectrum.finiteDensity hc μ.ν
  apply TendstoInMeasure.exists_seq_tendsto_ae (μ := μ.ν.μ)
    (f := fun j => square g h (u j)) (g := fun _ => (0 : ℝ))
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) (by simp)
  have H := (ENNReal.continuous_ofReal.tendsto _).comp hl
  rw [ENNReal.ofReal_zero] at H
  apply H.congr'
  filter_upwards with j
  have hi := (squareCont g h (hu j)).integrable_of_hasCompactSupport
    (μ := μ.ν.μ) (HasCompactSupport.of_compactSpace _)
  change ENNReal.ofReal (Variation.integral g P (square g h (u j))) =
    eLpNorm (square g h (u j) - 0) 1 μ.ν.μ
  rw [sub_zero,integral_eq g P hc μ _ (squareCont g h (hu j)),
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => nonneg h _),
    eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable]
  exact lintegral_congr fun x => by
    rw [Real.enorm_eq_ofReal (show 0 ≤ square g h (u j) x from nonneg h _)]

open Localization.Bundle Flat
lemma d2_eq {f : Model M → ℝ} {z : Model M} (hf : ContDiffAt ℝ ∞ f z) (i j : Ix M) :
    d2 (M := M) f z i j =
      iteratedFDeriv ℝ 2 f z ![Pi.single i 1,Pi.single j 1] := by
  unfold d2
  rw [iteratedFDeriv_succ_apply_right (n := 1),iteratedFDeriv_one_apply]
  have hd := (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  rw [fderiv_clm_apply hd (differentiableAt_const (Pi.single j (1 : ℝ)))]
  simp only [fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add]
  rfl

def Stable {Y : Type} [TopologicalSpace Y] {A : Type} (u : ℕ → A) (v : A) (p : A → Y) :=
  Tendsto (p ∘ u) atTop (𝓝 (p v))

section
variable {A : Type} {u : ℕ → A} {v : A}
lemma Stable.add {Y : Type} [TopologicalSpace Y] [Add Y] [ContinuousAdd Y] {p q : A → Y}
    (hp : Stable u v p) (hq : Stable u v q) : Stable u v (fun w => p w + q w) :=
  Tendsto.add hp hq
lemma Stable.mul {p : A → ℝ} (c : ℝ) (hp : Stable u v p) : Stable u v (fun w => c * p w) :=
  tendsto_const_nhds.mul hp
lemma Stable.sum {ι Y : Type} [Fintype ι] [TopologicalSpace Y] [AddCommMonoid Y]
    [ContinuousAdd Y] {p : A → ι → Y}
    (hp : ∀ i, Stable u v (fun w => p w i)) : Stable u v (fun w => ∑ i, p w i) :=
  tendsto_finsetSum (f := fun i j => p (u j) i) _ (fun i _ => hp i)
lemma Stable.eq {Y : Type} [TopologicalSpace Y] {p q : A → Y} {P : A → Prop}
    (hp : ∀ j, P (u j)) (hv : P v) (he : ∀ w, P w → p w = q w)
    (hq : Stable u v q) : Stable u v p := by
  unfold Stable
  rw [he v hv]
  exact Tendsto.congr' (Eventually.of_forall fun j => (he _ (hp j)).symm) hq
end

include hc in
lemma localJet {u : ℕ → M → N} {v : M → N} (hu : ∀ j, Smooth M N (u j))
    (hv : Smooth M N v) (a x : M) (hx : x ∈ (chart a).source)
    (hl : ∀ k : ℕ, Stable u v (fun w => iteratedFDeriv ℝ k
      (D.emb ∘ w ∘ (chart a).symm) (chart a x))) (i : Fin n) (k : ℕ) (m : Fin k → Model M) :
    Stable u v (fun w => iteratedFDeriv ℝ k
      (localField (E := ambientBundle M n) a (D.emb ∘ w) i) (chart a x) m) := by
  let L := Projection.component i
  refine Stable.eq hu hv (q := fun w => L (iteratedFDeriv ℝ k
    (D.emb ∘ w ∘ (chart a).symm) (chart a x) m)) ?_ ?_
  · intro w hw
    have hz := (chart a).map_source hx
    have hi := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) a hz).contMDiffAt
      ((openTarget hc a).mem_nhds hz)
    have hd := contMDiffAt_iff_contDiffAt.mp ((D.smooth _).comp _ ((hw _).comp _ hi))
    change iteratedFDeriv ℝ k (L ∘ (D.emb ∘ w ∘ (chart a).symm)) _ m = _
    rw [L.iteratedFDeriv_comp_left hd (by simp)]
    rfl
  · exact L.continuous.continuousAt.tendsto.comp
      (Tendsto.eval_const (hl k) m)

def embeddedTension (w : M → N) (x : M) :=
  mvfderiv N.model D.emb (w x) (tension g h w x)

include hc in
lemma tensionFormula (a x : M) (hx : x ∈ (chart a).source) (w : M → N)
    (hw : Smooth M N w) :
    embeddedTension D g h w x =
    (show Ambient n from principal g (flat M n) a (Reference.invMetric g a (chart a x)) (D.emb ∘ w) x) +
    (coords n).symm (D.coefficient g h a (jet (flat M n) a 0 (D.emb ∘ w) x)) := by
  have H := D.systemAt hc g h _ (D.represents g h hc) hx 0 isOpen_univ (mem_univ x)
    (D.smooth.comp hw).contMDiffOn (D.covers (mem_range_self _))
  have he : D.P ∘ (D.emb ∘ w) = w := funext fun _ => D.left _
  refine Eq.trans ?_ H.symm
  unfold Projection.term
  rw [he,Extrinsic.composition M N g h n D.emb w D.smooth hw x,add_sub_cancel_right]
  rfl

set_option maxHeartbeats 1600000 in
include hc in
lemma tensionLimit {u : ℕ → M → N} {v : M → N} (hu : ∀ j, Smooth M N (u j))
    (hv : Smooth M N v) (hl : Converges D u v) (x : M) :
    Stable u v (fun w => embeddedTension D g h w x) := by
  obtain ⟨a,B,hx,hB,_,hl⟩ := hl x
  let z := chart a x
  let E := ambientBundle M n
  let A := fun w : M → N => D.emb ∘ w
  let G := background hc g n
  have hm : x ∈ Sobolev.patch E a := ⟨hx,trivial⟩
  have loc := localJet D hc hu hv a x hx (fun k => (hl k).tendsto_at (mem_of_mem_nhds hB))
  have sm (w : M → N) (hw : Smooth M N w) (i : Fin E.rank) :
      ContDiffAt ℝ ∞ (localField (E := E) a (A w) i) z :=
    Reference.local_smooth G hm isOpen_univ (mem_univ x)
      (ambientSection.mpr (D.smooth.comp hw).contMDiffOn) i
  have val (i : Fin E.rank) : Stable u v (fun w => localField (E := E) a (A w) i z) :=
    loc i 0 0
  have grad (i : Ix M) (r : Fin E.rank) :
      Stable u v (fun w => spatialPartial (E := E) a (A w) z i r) := by
    have H := loc r 1 (fun _ => Pi.single i 1)
    simp only [iteratedFDeriv_one_apply] at H
    exact H
  have hes (i j : Ix M) (r : Fin E.rank) :
      Stable u v (fun w => d2 (M := M) (localField (E := E) a (A w) r) z i j) :=
    Stable.eq hu hv (fun w hw => d2_eq (sm w hw r) i j) (loc r 2 _)
  obtain ⟨W,hW⟩ := Local.chart_formula G a
  have ex (w : M → N) (hw : Smooth M N w) :=
    hW.2 z ⟨x,⟨hm,trivial⟩,rfl⟩ (A w) (fun i => (sm w hw i).of_le (by simp))
  unfold Expansion at ex
  dsimp only at ex
  have exx : (chart a).symm z = x := (chart a).left_inv hx
  erw [exx] at ex
  have one (i : Ix M) (r : Fin E.rank) : Stable u v
      (fun w => E.coord a x (first G.conn (A w) x (axis a x i)) r) := by
    apply Stable.eq hu hv (fun w hw => (ex w hw).1 i r)
    exact (grad i r).add (Stable.sum fun l => Stable.mul _ (val l))
  have two (i j : Ix M) (r : Fin E.rank) : Stable u v
      (fun w => E.coord a x (second G.metric G.conn a (A w) x i j) r) := by
    apply Stable.eq hu hv (fun w hw => (ex w hw).2 i j r)
    exact ((hes i j r).add (Stable.sum fun k => Stable.sum fun l =>
      Stable.mul _ (grad k l))).add (Stable.sum fun l => Stable.mul _ (val l))
  have coord {p : (M → N) → Ambient n}
      (hh : ∀ r : Fin E.rank, Stable u v (fun w => E.coord a x (p w) r)) :
      Stable u v p := by
    have H : Stable u v (fun w => coords n (p w)) := tendsto_pi_nhds.mpr hh
    simpa only [Stable,Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using
      (coords n).symm.continuous.continuousAt.tendsto.comp (show Tendsto _ _ _ from H)
  have jetLim : Stable u v (fun w => jet G.conn a 0 (A w) x) := by
    have v0 (i : Fin E.rank) : Stable u v (fun w => E.coord a x (A w x) i) := by
      have H := val i
      unfold localField at H
      erw [exx] at H
      exact H
    exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      ((tendsto_pi_nhds.mpr v0).prodMk_nhds
        (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (one i))))
  apply Stable.eq hu hv (tensionFormula D hc g h a x hx)
  apply Stable.add
  · let R := Reference.invMetric g a (chart a x)
    let S := fun (w : M → N) (i j : Ix M) =>
      (show Ambient n from second G.metric G.conn a (A w) x i j)
    have hS (i j : Ix M) : Stable u v (fun w => R i j • S w i j) :=
      Tendsto.const_smul (coord (p := fun w => S w i j) (two i j)) (R i j)
    have hR : Stable u v (fun w => ∑ i, ∑ j, R i j • S w i j) :=
      Stable.sum fun i => Stable.sum fun j => hS i j
    exact hR
  · have hq := D.parabolic hc g h _ (D.represents g h hc) (D.coefficientSmooth g h hc)
    have hmem := (D.allowed_iff g (D.coefficient g h) hx 0 (A v)).mpr (D.covers (mem_range_self _))
    have H := (D.coefficientSmooth g h hc a).contDiffAt ((hq.1 a).1.mem_nhds hmem)
    exact (coords n).symm.continuous.continuousAt.tendsto.comp (H.continuousAt.tendsto.comp jetLim)

include hc hn in
lemma harmonicLimit {u : ℕ → M → N} {v : M → N} (hu : ∀ j, Smooth M N (u j))
    (hv : Smooth M N v) (hl : Converges D u v) (μ : Heat.Volume g)
    (ha : ∀ᵐ x ∂μ.ν.μ, Tendsto (fun j => square g h (u j) x) atTop (𝓝 0)) :
    harmonic g h v := by
  have := Heat.C03_02.openPositive hc μ
  obtain ⟨C,_,hC⟩ := test_bound h hn D.smooth
  have H : square g h v =ᵐ[μ.ν.μ] fun _ => 0 := by
    filter_upwards [ha] with x hx
    have hz : Tendsto (fun j => ‖embeddedTension D g h (u j) x‖) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => norm_nonneg _) (fun j => hC _ (tension g h (u j) x))
      simpa only [Real.sqrt_zero,mul_zero,lengthG,square] using hx.sqrt.const_mul C
    have hh := norm_eq_zero.mp (tendsto_nhds_unique (Tendsto.norm (tensionLimit D hc g h hu hv hl x)) hz)
    have he : tension g h v x = 0 := D.inj _ (hh.trans (map_zero _).symm)
    simp [square,he]
  have he := Measure.eq_of_ae_eq H (squareCont g h hv) continuous_const
  refine ⟨hv,fun x => ?_⟩
  by_contra hne
  exact (h.positive _ _ hne).ne' (congrFun he x)

theorem heatFlowToHarmonic : statement := by
  intro M N hc hn g h curv u hu
  have unique (F : ℝ → M → N) (hi : F 0 = u) (hf : heatFlow g h (Ici 0) F)
      (G : ℝ → M → N) (h0 : G 0 = u) (hg : heatFlow g h (Ici 0) G) :=
    LocalMapHeat.uniqueness M N hc hn g h _ 0 ordConnected_Ici isLeast_Ici F G hf hg (hi.trans h0.symm)
  cases isEmpty_or_nonempty M with
  | inl hm =>
    let := hn.1
    obtain ⟨n,e,hs,he,hi⟩ := Support.existsEuclideanEmbedding N
    have hf : heatFlow g h (Ici 0) (fun _ => u) :=
      ⟨fun p _ => isEmptyElim p.2,fun _ _ x => isEmptyElim x⟩
    exact ⟨_,rfl,hf,unique _ rfl hf,Nat.cast,u,fun _ => Nat.cast_nonneg _,
      tendsto_natCast_atTop_atTop,⟨n,e,hs,he.isEmbedding,hi,fun x => isEmptyElim x⟩,
      ⟨hu,fun x => isEmptyElim x⟩,fun p => u p.2,hu.continuous.comp continuous_snd |>.continuousOn,
      fun _ => rfl,fun _ => rfl⟩
  | inr hm =>
    let := hm.map u
    obtain ⟨n,⟨D⟩⟩ := projectionExists N hn
    obtain ⟨F,hi,hf⟩ := globalFlow D hc hn g h curv u hu
    obtain ⟨P⟩ := chartPartition_exists hc
    let μ := riemannianVolume g P hc
    obtain ⟨t,ht,htop,hl⟩ := times hc hn g h P hf
    have ht' (j) : 0 ≤ t j := by linarith [ht j]
    have hs (j) := flow_slice g h hf (show t j ∈ Ici 0 from ht' j)
    obtain ⟨ρ,hρ,ha⟩ := aeSmall hc g h P μ (u := F ∘ t) hs hl
    obtain ⟨σ,hσ,v,hv,hL⟩ := compactSlices D hc hn g h curv hf (t ∘ ρ) (fun _ => ht _)
    let r := (t ∘ ρ) ∘ σ
    have hr (j) : 0 ≤ r j := ht' _
    refine ⟨F,hi,hf,unique _ hi hf,r,v,hr,(htop.comp hρ.tendsto_atTop).comp hσ.tendsto_atTop,
      ⟨n,D.emb,D.smooth,D.embedding,D.inj,hL⟩,?_,?_⟩
    · apply harmonicLimit D hc hn g h (u := F ∘ r) (fun j => hs _) hv hL μ
      filter_upwards [ha] with x hx
      exact hx.comp hσ.tendsto_atTop
    · rw [← hi]
      exact homotopy D hc hn g h hf hr hv hL

end IndexGeometry.GEO12.C0408
