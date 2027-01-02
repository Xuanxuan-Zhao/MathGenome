import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleProductSymbols
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftMeanKernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftMeanCoordinate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.KernelPairing
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

noncomputable section
open Set MeasureTheory JointExpansions.AN19 TopologicalSpace
open scoped Topology ContDiff Manifold
namespace IndexGeometry.GEO12.LiftMeanKernel
open Psi LiftBundleGeometry LocalCalculus BundleProductKernel BundleCalculus
variable {M : Manifold} {D T : SmoothBundle M ℂ} (C : Presentation D T)

/-- Realize a single source component by extension by zero. The coordinate formula
forces linearity even though the section is initially chosen by existence. -/
def injectTest (j : C.atlas.Index) (b : Fin D.rank) :
    TestSpace (patch C.atlas j) →ₗ[ℂ] D.sections := by
  classical
  choose s hs he using realizeTest C j b
  have eq (u) (x : M) : D.coord (C.center j) x ((s u).val x) =
      if C.base x ∈ (C.atlas.chart j).source then
        Pi.single b (u (C.atlas.chart j (C.base x))) else 0 := by
    split
    next h =>
      funext d
      rw [← he u x h d]
      by_cases e : d = b <;> simp [single,e]
    next h =>
      rw [show (s u).val x = 0 from by
        by_contra hn
        exact h (hs u (subset_closure hn)),map_zero]
  refine ⟨⟨s,?_⟩,?_⟩
  · intro u v
    apply Subtype.ext
    funext x
    apply (D.coord (C.center j) x).injective
    change _ = D.coord _ x ((s u).val x + (s v).val x)
    rw [map_add,eq,eq,eq]
    split <;> simp [Pi.single_add]
  · intro c u
    apply Subtype.ext
    funext x
    apply (D.coord (C.center j) x).injective
    change _ = D.coord _ x (c • (s u).val x)
    rw [map_smul,eq,eq]
    split <;> ext d <;> simp [Pi.single_apply]

lemma injectTest_spec (j : C.atlas.Index) (b : Fin D.rank) (u : TestSpace (patch C.atlas j)) :
    sectionSupport (injectTest C j b u) ⊆ C.base ⁻¹' (C.atlas.chart j).source ∧
    ∀ x, C.base x ∈ (C.atlas.chart j).source → ∀ d,
      single b u d (C.atlas.chart j (C.base x)) =
        D.coord (C.center j) x ((injectTest C j b u).val x) d :=
  (realizeTest C j b u).choose_spec

lemma outputSmooth (hM : Closed M) (i : C.atlas.Index) (s : T.sections) (a : Fin T.rank) :
    ContDiffOn ℝ ∞ (output C i s a) (patch C.atlas i) := by
  intro y hy
  exact ((SymbolRules.coordSmooth s (C.domain i _ (back_mem C i hy)).2 a).comp y
    (smoothBack C hM i hy)).contDiffAt.contDiffWithinAt

def readTest (i : C.atlas.Index) (a : Fin T.rank) (v : TestSpace (patch C.atlas i)) :
    T.sections →ₗ[ℂ] ℂ := pairSection C (fitsDst C) i (single a v)

lemma readTest_eq (i : C.atlas.Index) (a : Fin T.rank) (v : TestSpace (patch C.atlas i))
    (s : T.sections) : readTest C i a v s = testPairing (output C i s a) v := by
  change ∑ c, testPairing (output C i s c) (single a v c) = _
  rw [Fintype.sum_eq_single a]
  · simp [single]
  · intro c hc
    simp [single,hc,testPairing]

lemma read_distribution (hM : Closed M) (i : C.atlas.Index) (a : Fin T.rank)
    (s : T.sections) : ∃ L : DistributionSpace (patch C.atlas i),
      ∀ v, readTest C i a v s = L v := by
  refine ⟨TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) volume
    (output C i s a),fun v => ?_⟩
  rw [readTest_eq, TestFunction.integralAgainstBilinCLM_eq_integral
    ((outputSmooth C hM i s a).continuousOn.locallyIntegrableOn
      (patch C.atlas i).isOpen.measurableSet)]
  exact integral_congr_ae (.of_forall fun x => mul_comm _ _)

def forms (hM : Closed M) (R : Action D T) :
    KernelPairing.LocalForms (X := C.atlas) (Y := C.atlas) (p := T.rank) (q := D.rank) :=
  fun i j a b => {
    toFun := fun v => (readTest C i a v).comp (R.comp (injectTest C j b))
    map_add' := by
      intro v w
      apply LinearMap.ext
      intro u
      obtain ⟨L,h⟩ := read_distribution C hM i a (R (injectTest C j b u))
      exact (h (v+w)).trans ((map_add L v w).trans (congrArg₂ (· + ·) (h v).symm (h w).symm))
    map_smul' := by
      intro c v
      apply LinearMap.ext
      intro u
      obtain ⟨L,h⟩ := read_distribution C hM i a (R (injectTest C j b u))
      exact (h (c • v)).trans ((map_smul L c v).trans (congrArg (c • ·) (h v).symm)) }

lemma inject_inside (j : C.atlas.Index) (b : Fin D.rank) (u : TestSpace (patch C.atlas j))
    (x : M) (hx : C.base x ∈ (C.atlas.chart j).source) :
    D.coord (C.center j) x ((injectTest C j b u).val x) =
      Pi.single b (u (C.atlas.chart j (C.base x))) := by
  funext d
  rw [← (injectTest_spec C j b u).2 x hx d]
  by_cases e : d = b <;> simp [single,e]

lemma inject_outside (j : C.atlas.Index) (b : Fin D.rank) (u : TestSpace (patch C.atlas j))
    (x : M) (hx : C.base x ∉ (C.atlas.chart j).source) :
    (injectTest C j b u).val x = 0 := by
  by_contra hn
  exact hx ((injectTest_spec C j b u).1 (subset_closure hn))

lemma sum_inject (j : C.atlas.Index) (u : Tests C.atlas j D.rank)
    (s : D.sections)
    (hi : ∀ x, C.base x ∈ (C.atlas.chart j).source →
      ∀ b, u b (C.atlas.chart j (C.base x)) = D.coord (C.center j) x (s.val x) b)
    (ho : ∀ x, C.base x ∉ (C.atlas.chart j).source → s.val x = 0) :
    ∑ b, injectTest C j b (u b) = s := by
  apply Subtype.ext
  funext x
  rw [Submodule.coe_sum,Finset.sum_apply]
  by_cases hx : C.base x ∈ (C.atlas.chart j).source
  · apply (D.coord (C.center j) x).injective
    rw [map_sum]
    simp_rw [inject_inside C j _ _ x hx,hi x hx]
    ext d
    simp [Finset.sum_apply,Pi.single_apply]
  · rw [ho x hx]
    exact Finset.sum_eq_zero fun b _ => inject_outside C j b _ x hx

lemma compatible (hM : Closed M) (R : Action D T) :
    KernelPairing.Compatible C.src C.dst (forms C hM R) := by
  intro i j k l a b v u hv hu w t hw ht
  let s := injectTest C j b u
  have eq : ∑ d, injectTest C l d (t d) = s := by
    apply sum_inject
    · intro x hx d
      rw [ht d]
      by_cases hj : C.base x ∈ (C.atlas.chart j).source
      · have hm : C.atlas.chart l (C.base x) ∈ overlap C.atlas j l :=
          ⟨(C.atlas.chart l).map_source hx, by
            change (C.atlas.chart l).symm (C.atlas.chart l (C.base x)) ∈ (C.atlas.chart j).source
            rw [(C.atlas.chart l).left_inv hx]
            exact hj⟩
        rw [indicator_of_mem hm,← C.src_change l j x hx hj]
        unfold KernelPairing.inWeight transition s
        rw [(C.atlas.chart l).left_inv hx,inject_inside C j b u x hj]
        simp [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Pi.single_apply]
      · have hn : C.atlas.chart l (C.base x) ∉ overlap C.atlas j l := by
          intro h
          exact hj (by simpa only [mem_preimage,(C.atlas.chart l).left_inv hx] using h.2)
        rw [indicator_of_notMem hn,show s.val x = 0 from inject_outside C j b u x hj,map_zero]
        rfl
    · intro x hx
      by_cases hj : C.base x ∈ (C.atlas.chart j).source
      · have hz : u (C.atlas.chart j (C.base x)) = 0 := by
          by_contra hn
          have h := (hu (subset_tsupport u hn)).2
          rw [mem_preimage,(C.atlas.chart j).left_inv hj] at h
          exact hx h
        apply (D.coord (C.center j) x).injective
        rw [map_zero,inject_inside C j b u x hj,hz,Pi.single_zero]
      exact inject_outside C j b u x hj
  change readTest C i a v (R s) = ∑ c, ∑ d, readTest C k c (w c) (R (injectTest C l d (t d)))
  simp_rw [← map_sum,eq,readTest_eq]
  symm
  apply Differential.frame_pair (B := C.dst) hv hw _ (outputSmooth C hM k (R s))
  intro y hy _
  let x := backPoint C i y
  have e : C.base x = (C.atlas.chart i).symm y := C.base.apply_symm_apply _
  have hk : C.base x ∈ (C.atlas.chart k).source := e.symm ▸ hy.2
  rw [show transition C.atlas k i y = C.atlas.chart k (C.base x) from congrArg _ e.symm]
  change _ = T.coord (C.center i) x ((R s).val x) a
  unfold output
  dsimp only
  erw [(C.atlas.chart k).left_inv hk,C.base.symm_apply_apply]
  exact congrFun (C.dst_change i k x (back_mem C i hy.1) hk ((R s).val x)) a

lemma patch_forms (hM : Closed M) (R : Action D T)
    (h : ∀ i j a b v, Continuous (forms C hM R i j a b v)) :
    ∃ L : BundleKernel C.src C.dst, Acts C L R := by
  obtain ⟨L,e,_⟩ := (KernelPairing.patched C.src C.dst (forms C hM R)).mp
    ⟨fun i j a b => ⟨fun u => by
      obtain ⟨P,hP⟩ := read_distribution C hM i a (R (injectTest C j b u))
      exact P.continuous.congr fun v => (hP v).symm, h i j a b⟩, compatible C hM R⟩
  refine ⟨L,?_⟩
  intro i j s hs u hu v
  have eq := sum_inject C j u s hu fun x hx => by
    by_contra hn
    exact hx (hs (subset_closure hn))
  unfold bundleKernelAction
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [← e]
  change ∑ b, readTest C i a (v a) (R (injectTest C j b (u b))) = _
  rw [← map_sum,← map_sum,eq,readTest_eq]
  rfl

open P102.U4 (FixedSupport stageInclusion)
open private stage_space pairCLM pair_apply pair_ext from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

variable {n : ℕ} {A : Compacts (E n)}
local notation "X" => FixedSupport n ℂ A

lemma stage_eval (x : E n) : Continuous (fun f : X => f x) := by
  let L : X →L[ℂ] BoundedContinuousFunction (E n) ℂ :=
    ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℂ
  exact (continuous_eval_const (F := BoundedContinuousFunction (E n) ℂ) x).comp L.continuous

/-- On a fixed compact support stage, either point evaluations or test pairings
determine the graph of the cutoff output in another complete metrizable stage. -/
lemma cut_continuous (hM : Closed M) (P : X →ₗ[ℂ] T.sections) (i : C.atlas.Index)
    (a : Fin T.rank) (χ : TestSpace (patch C.atlas i))
    (h : (∀ y, Continuous fun f => output C i (P f) a y) ∨
      (∀ v, Continuous fun f => readTest C i a v (P f))) :
    Continuous (fun f => localPiece χ _ (outputSmooth C hM i (P f) a)) := by
  let B : Compacts (E M.dim) := ⟨tsupport χ,χ.hasCompactSupport⟩
  let j := stageInclusion ℂ (K := B) χ.tsupport_subset
  let L : X →ₗ[ℂ] FixedSupport M.dim ℂ B := {
    toFun := fun f => ⟨_, (localPiece χ _ (outputSmooth C hM i (P f) a)).contDiff,
      fun y hy => show χ y * output C i (P f) a y = 0 from by
        rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]⟩
    map_add' := by
      intro f g
      ext y
      change χ y * output C i (P (f+g)) a y =
        χ y * output C i (P f) a y + χ y * output C i (P g) a y
      simp [output,mul_add]
    map_smul' := by
      intro c f
      ext y
      change χ y * output C i (P (c • f)) a y = c • (χ y * output C i (P f) a y)
      simp [output,mul_left_comm] }
  suffices Continuous L from j.continuous.comp this
  apply ExpandedFA.P1.FspaceOpenGraph.closed_graph ℂ _ _ (stage_space A) (stage_space B)
  rcases h with h|h
  · have graph : {p : X × FixedSupport M.dim ℂ B | p.2 = L p.1} =
        ⋂ y : E M.dim, {p | p.2 y = χ y * output C i (P p.1) a y} := by
      ext p
      simp only [mem_ofPred_eq,mem_iInter]
      exact ⟨fun e y => by rw [e]; rfl,fun e => ContDiffMapSupportedIn.ext e⟩
    rw [graph]
    exact isClosed_iInter fun y => isClosed_eq ((stage_eval y).comp continuous_snd)
      (continuous_const.mul ((h y).comp continuous_fst))
  · have ev (v : TestSpace (patch C.atlas i)) (f : X) :
        pairCLM v (j (L f)) = readTest C i a (Local.cut χ v) (P f) := by
      rw [pair_apply,readTest_eq]
      apply integral_congr_ae
      filter_upwards with y
      change χ y * output C i (P f) a y * v y = output C i (P f) a y * (v y * χ y)
      ring
    have graph : {p : X × FixedSupport M.dim ℂ B | p.2 = L p.1} =
        ⋂ v : TestSpace (patch C.atlas i),
          {p | pairCLM v (j p.2) = readTest C i a (Local.cut χ v) (P p.1)} := by
      ext p
      simp only [mem_ofPred_eq,mem_iInter]
      refine ⟨fun e v => by rw [e,ev],fun e => ?_⟩
      have eq : j p.2 = j (L p.1) := pair_ext fun v => (e v).trans (ev v _).symm
      exact ContDiffMapSupportedIn.ext fun y => DFunLike.congr_fun eq y
    rw [graph]
    exact isClosed_iInter fun v => isClosed_eq
      ((pairCLM v).continuous.comp (j.continuous.comp continuous_snd))
      ((h _).comp continuous_fst)


def Pointwise {B : SmoothBundle M ℂ} (P : X →ₗ[ℂ] B.sections) : Prop :=
  ∀ b x, Continuous fun f => B.coord b x ((P f).val x)

lemma weak_of_point (hM : Closed M) (P : X →ₗ[ℂ] T.sections)
    (hp : Pointwise P) (i : C.atlas.Index) (a : Fin T.rank)
    (v : TestSpace (patch C.atlas i)) :
    Continuous fun f => readTest C i a v (P f) := by
  obtain ⟨χ,hχ⟩ := ProperAction.compact_cutoff v.hasCompactSupport v.tsupport_subset
  have h := cut_continuous C hM P i a χ (.inl fun y =>
    (continuous_apply a).comp (hp (C.center i) (backPoint C i y)))
  apply ((pairCLM v).continuous.comp h).congr
  intro f
  rw [Function.comp_apply,pair_apply,readTest_eq]
  apply integral_congr_ae
  filter_upwards with y
  change χ y * output C i (P f) a y * v y = _
  by_cases hy : y ∈ tsupport v
  · rw [(hχ y hy).self_of_nhds,one_mul]
  · simp [image_eq_zero_of_notMem_tsupport hy]

lemma point_of_weak (hM : Closed M) (P : X →ₗ[ℂ] T.sections)
    (hp : ∀ i a v, Continuous fun f => readTest C i a v (P f)) :
    Pointwise P := by
  intro b x
  obtain ⟨i,hi⟩ := C.atlas.cover (C.base x)
  let y := C.atlas.chart i (C.base x)
  have hy : y ∈ patch C.atlas i := (C.atlas.chart i).map_source hi
  obtain ⟨χ,hχ⟩ := ProperAction.compact_cutoff (isCompact_singleton (x := y))
    (singleton_subset_iff.mpr hy)
  let L := (T.coord b x).toLinearMap.comp (T.coord (C.center i) x).symm.toLinearMap
  have h : Continuous fun f => T.coord (C.center i) x ((P f).val x) := by
    apply continuous_pi
    intro a
    have hc := cut_continuous C hM P i a χ (.inr (hp i a))
    let E₁ : TestSpace (patch C.atlas i) →L[ℂ] BoundedContinuousFunction (E M.dim) ℂ :=
      TestFunction.toBoundedContinuousFunctionCLM ℂ
    apply ((continuous_eval_const (F := BoundedContinuousFunction (E M.dim) ℂ) y).comp
      (E₁.continuous.comp hc)).congr
    intro f
    change χ y * T.coord (C.center i) (backPoint C i y) ((P f).val (backPoint C i y)) a = _
    rw [(hχ y (mem_singleton y)).self_of_nhds,one_mul,back_chart C i hi]
  apply (L.continuous_of_finiteDimensional.comp h).congr
  intro f
  simp [L]

lemma point_kernel (hM : Closed M) {Q : Action D T} {L : BundleKernel C.src C.dst}
    (ha : Acts C L Q) (hd : DualRegular L) (P : X →ₗ[ℂ] D.sections)
    (hp : Pointwise P) : Pointwise (Q.comp P) := by
  apply point_of_weak C hM
  intro i a v
  obtain ⟨N,t,w,hw⟩ := hd i (single a v)
  let F := ∑ k, pairSection C (fitsSrc C) (t k) (w k)
  have eq (s : D.sections) : readTest C i a v (Q s) = F s := by
    obtain ⟨J,z,hz,_,e⟩ := section_decomposition C hM s
    rw [← e,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    obtain ⟨u,hu⟩ := input_tests C hM j.val (z j) (hz j)
    change pairSection C (fitsDst C) i (single a v) (Q (z j)) = _
    refine (ha i j.val (z j) (hz j) u hu (single a v)).symm.trans ?_
    unfold F
    rw [hw j.val u, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro d _
    exact testPairing_eq (w k d) fun _ h => components_eq C j.val _ (hz j) u hu (t k) h d
  simp only [LinearMap.comp_apply,eq,F,LinearMap.sum_apply]
  apply continuous_finsetSum
  intro k _
  change Continuous fun f => ∑ d, testPairing (output (reversePair C) (t k) (P f) d) (w k d)
  apply continuous_finsetSum
  intro d _
  exact (weak_of_point (reversePair C) hM P hp (t k) d (w k d)).congr
    fun f => readTest_eq _ _ _ _ _


variable {K : CompactGroup} {z : BaseAction K M}

lemma point_translate (U : LinearAction z D) (g : K.G) (S : Action D D)
    (hs : ∀ f, Translates U g f (S f)) (P : X →ₗ[ℂ] D.sections) (hp : Pointwise P) :
    Pointwise (S.comp P) := by
  intro b x
  obtain ⟨y,rfl⟩ : ∃ y, z.act g y = x :=
    ⟨z.act g⁻¹ x,by rw [← z.mul,mul_inv_cancel,z.one]⟩
  let L := ((D.coord b (z.act g y)).toLinearMap.comp (U.map g y).toLinearMap).comp
    (D.coord b y).symm.toLinearMap
  apply (L.continuous_of_finiteDimensional.comp (hp b y)).congr
  intro f
  simp [L,hs (P f) y]


variable [MeasurableSpace K.G] [BorelSpace K.G] (μ : Measure K.G) [IsProbabilityMeasure μ]

/-- The orbit of a scalar evaluation takes values in C(K.G, ℂ). Its graph is closed
by evaluation at each group element. Integration is bounded for the sup norm. -/
lemma integral_stage (F : K.G → X →ₗ[ℂ] ℂ) (h : ∀ g, Continuous (F g))
    (hc : ∀ f, Continuous fun g => F g f) :
    Continuous fun f => ∫ g, F g f ∂μ := by
  let L : X →ₗ[ℂ] C(K.G,ℂ) := {
    toFun := fun f => ⟨_,hc f⟩
    map_add' := by intro f g; ext x; exact map_add (F x) f g
    map_smul' := by intro c f; ext x; exact map_smul (F x) c f }
  have sp : ExpandedFA.P1.FSpace ℂ C(K.G,ℂ) := by
    refine ⟨inferInstance,inferInstance,inferInstance,?_⟩
    unfold ExpandedFA.P1.TranslationComplete
    rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  have cont : Continuous L := by
    apply ExpandedFA.P1.FspaceOpenGraph.closed_graph ℂ _ _ (stage_space A) sp
    have graph : {p : X × C(K.G,ℂ) | p.2 = L p.1} =
        ⋂ g : K.G, {p | p.2 g = F g p.1} := by
      ext p
      simp only [mem_ofPred_eq,mem_iInter]
      exact ⟨fun e g => by rw [e]; rfl,fun e => ContinuousMap.ext e⟩
    rw [graph]
    exact isClosed_iInter fun g => isClosed_eq ((continuous_eval_const g).comp continuous_snd)
      ((h g).comp continuous_fst)
  have hi (f : C(K.G,ℂ)) : Integrable f μ := f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)
  let I : C(K.G,ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun f => ∫ g, f g ∂μ
    map_add' := fun f g => integral_add (hi f) (hi g)
    map_smul' := fun c f => integral_smul c f }
  have hb (f : C(K.G,ℂ)) : ‖I f‖ ≤ μ.real univ * ‖f‖ := by
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (.of_forall (fun g => f.norm_coe_le_norm g))
  exact (I.mkContinuous _ hb).continuous.comp cont

lemma point_mean (H : K.G → X →ₗ[ℂ] T.sections) (hp : ∀ g, Pointwise (H g))
    (R : X →ₗ[ℂ] T.sections)
    (he : ∀ f x, T.coord x x ((R f).val x) = ∫ g, T.coord x x ((H g f).val x) ∂μ)
    (hc : ∀ f x i, Continuous fun g => T.coord x x ((H g f).val x) i) :
    Pointwise R := by
  intro b x
  let L := (T.coord b x).toLinearMap.comp (T.coord x x).symm.toLinearMap
  have h : Continuous fun f => T.coord x x ((R f).val x) := by
    apply continuous_pi
    intro i
    let F (g : K.G) : X →ₗ[ℂ] ℂ := {
      toFun := fun f => T.coord x x ((H g f).val x) i
      map_add' := by intro f t; simp
      map_smul' := by intro c f; simp }
    apply (integral_stage μ F (fun g => (continuous_apply i).comp (hp g x x))
      (fun f => hc f x i)).congr
    intro f
    have hi : Integrable (fun g => T.coord x x ((H g f).val x)) μ :=
      (continuous_pi (hc f x)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [he]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin T.rank => ℂ) i |>.integral_comp_comm hi)
  apply (L.continuous_of_finiteDimensional.comp h).congr
  intro f
  simp [L]

lemma point_input (j : C.atlas.Index) (b : Fin D.rank) {B : Compacts (E M.dim)}
    (hB : (B : Set (E M.dim)) ⊆ (patch C.atlas j : Set (E M.dim))) :
    Pointwise ((injectTest C j b).comp (stageInclusion ℂ (K := B) hB).toLinearMap) := by
  intro a x
  by_cases hx : C.base x ∈ (C.atlas.chart j).source
  · let L := ((D.coord a x).toLinearMap.comp (D.coord (C.center j) x).symm.toLinearMap).comp
      (LinearMap.single ℂ (fun _ : Fin D.rank => ℂ) b)
    apply (L.continuous_of_finiteDimensional.comp (stage_eval (A := B)
      (C.atlas.chart j (C.base x)))).congr
    intro f
    change L _ = D.coord a x ((injectTest C j b (stageInclusion ℂ (K := B) hB f)).val x)
    rw [← (D.coord (C.center j) x).symm_apply_apply ((injectTest C j b _).val x),
      inject_inside C j b _ x hx]
    rfl
  · apply (continuous_const (y := (0 : Fin D.rank → ℂ))).congr
    intro f
    change _ = D.coord a x ((injectTest C j b (stageInclusion ℂ (K := B) hB f)).val x)
    rw [inject_outside C j b _ x hx,map_zero]

/-- Construct the global distribution kernel. Dual regularity of Q supplies weak
continuity on each input stage. Pointwise continuity passes through translations
and averaging, then gives separate continuity of the local forms. -/
theorem meanKernel :
  ∀ {K : CompactGroup} {M : Manifold}, Closed M →
    ∀ {z : BaseAction K M} {D T : SmoothBundle M ℂ}
      (U : LinearAction z D) (V : LinearAction z T)
      (S : K.G → Action D D) (Y : K.G → Action T T),
    (∀ g f, Translates U g f (S g f)) →
    (∀ g t, Translates V g t (Y g t)) →
    ∀ (Q : Action D T) (a : Symbol D T), PrincipalSymbol 1 Q a →
    ∀ [MeasurableSpace K.G] [BorelSpace K.G] (μ : Measure K.G)
      [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] (R : Action D T),
    (∀ f x, T.coord x x ((R f).val x) =
      ∫ g, T.coord x x ((Y g (Q (S g⁻¹ f))).val x) ∂μ) →
    (∀ f b i, ContinuousOn (fun p : K.G × M =>
      T.coord b p.2 ((Y p.1 (Q (S p.1⁻¹ f))).val p.2) i) (univ ×ˢ T.patch b)) →
    ∀ C : Presentation D T, ∃ L : BundleKernel C.src C.dst,
      Acts C L R := by
  intro K M hM z D T U V S Y hs hy Q a hq mK bK μ hp _ R he hc C
  obtain ⟨F,L,_,ha,hL,_⟩ := hq
  obtain ⟨W⟩ := BundleCalculus.cutoffs F.atlas
  have hd := Local.dual_regular W (K := L) (m := 1)
    ⟨proper hM F L,hL.1,fun i a b => (hL.2 i a b).1⟩
  apply patch_forms C hM R
  intro i j c d v
  apply (TestFunction.continuous_iff_continuous_comp _).mpr
  intro B hB
  let P := (injectTest C j d).comp (stageInclusion ℂ (K := B) hB).toLinearMap
  let H := fun g : K.G => (Y g).comp (Q.comp ((S g⁻¹).comp P))
  have h (g) : Pointwise (H g) :=
    point_translate V g (Y g) (hy g) _ (point_kernel F hM ha hd _
      (point_translate U g⁻¹ _ (hs _) P (point_input C j d hB)))
  have hj (f x l) : Continuous fun g => T.coord x x ((H g f).val x) l :=
    (hc (P f) x l).comp_continuous (continuous_id.prodMk continuous_const)
      (fun _ => ⟨mem_univ _,T.covers x⟩)
  exact weak_of_point C hM (R.comp P) (point_mean μ H h _ (fun f => he (P f)) hj) i c v

open LiftAveraging.Parameter BundleProductSymbols
open private off off_open from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus

lemma test_mean {Z : Type} [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z]
    [BorelSpace Z] [SecondCountableTopology Z] {ν : Measure Z} [IsLocallyFiniteMeasure ν]
    [SigmaFinite ν] {W : Set Z} (ho : IsOpen W) {f : K.G → Z → ℂ}
    (h : ContinuousOn (Function.uncurry f) (univ ×ˢ W))
    {v : Z → ℂ} (hv : Continuous v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ W) :
    (∫ g, ∫ y, f g y * v y ∂ν ∂μ) = ∫ y, (∫ g, f g y ∂μ) * v y ∂ν := by
  have hi : Integrable (Function.uncurry (fun g y => f g y * v y)) (μ.prod ν) := by
    apply Continuous.integrable_of_hasCompactSupport
    · rw [continuous_iff_continuousAt]
      intro w
      by_cases hw : w.2 ∈ W
      · exact (h.continuousAt ((isOpen_univ.prod ho).mem_nhds
          (show w ∈ _ from ⟨trivial,hw⟩))).mul (hv.comp continuous_snd).continuousAt
      apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt (x := w)
        (notMem_tsupport_iff_eventuallyEq.mp (fun e => hw (hs e)))] with z hz
      change v z.2 = 0 at hz
      simp [Function.uncurry,hz]
    apply (isCompact_univ.prod hc).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_univ.prod (isClosed_tsupport _))
    intro w hw
    exact ⟨trivial,subset_tsupport v (right_ne_zero_of_mul hw)⟩
  exact (integral_integral_swap hi).trans (integral_congr_ae (.of_forall fun y =>
    integral_mul_const (v y) (fun g => f g y)))

def JointOutput (H : K.G → Action D T) : Prop :=
  ∀ f b i, ContinuousOn (fun p : K.G × M =>
    T.coord b p.2 ((H p.1 f).val p.2) i) (univ ×ˢ T.patch b)

def IsMean (H : K.G → Action D T) (R : Action D T) : Prop :=
  ∀ f x, T.coord x x ((R f).val x) = ∫ g, T.coord x x ((H g f).val x) ∂μ

lemma read_mean {H : K.G → Action D T} {R : Action D T} (he : IsMean μ H R)
    (hc : JointOutput H) (s : D.sections) (i : C.atlas.Index) (a : Fin T.rank)
    (v : TestSpace (patch C.atlas i)) :
    readTest C i a v (R s) = ∫ g, readTest C i a v (H g s) ∂μ := by
  have hj : ContinuousOn (Function.uncurry (fun g => output C i (H g s) a))
      (univ ×ˢ (patch C.atlas i : Set (E M.dim))) := by
    apply (hc s (C.center i) a).comp (continuousOn_fst.prodMk
      (C.base.symm.continuous.comp_continuousOn
        ((C.atlas.chart i).continuousOn_symm.comp continuousOn_snd (fun _ h => h.2))))
    exact fun p h => ⟨trivial,fitsDst C i _ (back_mem C i h.2)⟩
  simp_rw [readTest_eq,testPairing]
  unfold euclideanVolume
  rw [test_mean μ (patch C.atlas i).isOpen hj v.continuous v.hasCompactSupport v.tsupport_subset]
  apply integral_congr_ae
  filter_upwards with y
  apply congrArg (· * v y)
  let x := backPoint C i y
  let L := ((LinearMap.proj a).comp ((T.coord (C.center i) x).toLinearMap.comp
    (T.coord x x).symm.toLinearMap)).toContinuousLinearMap
  have hi : Integrable (fun g => T.coord x x ((H g s).val x)) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact continuous_pi fun b => (hc s x b).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨trivial,T.covers x⟩)
  have eq (t : T.sections) : output C i t a y = L (T.coord x x (t.val x)) := by
    change _ = T.coord (C.center i) x ((T.coord x x).symm (T.coord x x (t.val x))) a
    rw [LinearEquiv.symm_apply_apply]
    rfl
  simp_rw [eq,he s x]
  exact (L.integral_comp_comm hi).symm

def extendTest {U V : Opens (E n)} (h : U ≤ V) (v : TestSpace U) : TestSpace V :=
  ⟨v,v.contDiff,v.hasCompactSupport,v.tsupport_subset.trans h⟩

def LocalDensity (H : K.G → Action D T) (i j : C.atlas.Index) (a : Fin T.rank)
    (b : Fin D.rank) (p : E M.dim × E M.dim) : Prop :=
  ∃ (U V : Opens (E M.dim)) (hu : U ≤ patch C.atlas i) (hv : V ≤ patch C.atlas j)
    (f : K.G → E M.dim × E M.dim → ℂ),
    p ∈ rectangle U V ∧ SmoothFamily (rectangle U V : Set _) f ∧
    ∀ g (v : TestSpace U) (u : TestSpace V),
      readTest C i a (extendTest hu v) (H g (injectTest C j b (extendTest hv u))) =
        ∫ z, f g z * (v z.1 * u z.2) ∂(euclideanVolume M.dim).prod (euclideanVolume M.dim)

/-- Average local densities and extend the product identities to arbitrary tests
by rectangle density and gluing on the complement of the geometric diagonal. -/
lemma off_of_density {H : K.G → Action D T} {R : Action D T} (he : IsMean μ H R)
    (hc : JointOutput H) {L : BundleKernel C.src C.dst} (ha : Acts C L R)
    (hl : ∀ i j a b p, p ∈ off C.atlas (i,j) →
      LocalDensity C H i j a b p) : BundleSmoothOffDiagonal L := by
  intro i j a b
  apply BundleProductSymbols.glue (off_open C.atlas (i,j)) (fun _ h => h.1)
  rintro ⟨x,y⟩ h
  obtain ⟨U,V,hu,hv,f,hp,hf,eq⟩ := hl i j a b (x,y) h
  have sub : rectangle U V ≤ rectangle (patch C.atlas i) (patch C.atlas j) := prod_mono hu hv
  apply regular_of_products (show x ∈ U from hp.1) (show y ∈ V from hp.2) sub (mean_smooth μ hf)
  intro v u
  have e : (TestFunction.monoCLM ℂ (productTest v u) :
      RectangleTest (patch C.atlas i) (patch C.atlas j)) =
      productTest (extendTest hu v) (extendTest hv u) := by
    apply TestFunction.ext
    intro z
    rw [TestFunction.monoCLM_apply,ite_eq_left ⟨le_rfl,sub⟩]
    rfl
  rw [e,← action_single]
  obtain ⟨hs,es⟩ := injectTest_spec C j b (extendTest hv u)
  rw [ha i j _ hs _ es]
  change readTest C i a _ (R _) = _
  rw [read_mean C μ he hc]
  simp_rw [eq]
  unfold euclideanVolume
  exact test_mean μ (rectangle U V).isOpen (f := f) (hf.joint [])
    (productTest v u).continuous (productTest v u).hasCompactSupport (productTest v u).tsupport_subset

open Filter
open private localUnique from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleProductSymbols

section
variable {Z Y : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
def JointAt (f : K.G → Z → Y) (g : K.G) (x : Z) :=
  ContMDiffAt (K.G.model.prod 𝓘(ℝ,Z)) 𝓘(ℝ,Y) ∞ (Function.uncurry f) (g,x)

omit [MeasurableSpace K.G] [BorelSpace K.G] in
lemma JointAt.deriv {f : K.G → Z → Y} {g x} (h : JointAt f g x) :
    JointAt (fun k => fderiv ℝ (f k)) g x := by
  have hh : ContMDiffAt ((K.G.model.prod 𝓘(ℝ,Z)).prod 𝓘(ℝ,Z)) 𝓘(ℝ,Y) ∞
      (Function.uncurry (fun p : K.G × Z => f p.1)) ((g,x),x) :=
    h.comp (f := fun q : (K.G × Z) × Z => (q.1.1,q.2)) ((g,x),x) ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd)
  have e := ContMDiffAt.mfderiv (fun p : K.G × Z => f p.1) Prod.snd hh
    (contMDiffAt_snd (n := ∞)) (by simp)
  erw [inTangentCoordinates_model_space] at e
  simp only [mfderiv_eq_fderiv] at e
  exact e

omit [MeasurableSpace K.G] [BorelSpace K.G] in
lemma JointAt.toFamily {f : K.G → Z → ℂ} {W : Set Z} (ho : IsOpen W)
    (h : ∀ g x, x ∈ W → JointAt f g x) : SmoothFamily W f := by
  refine ⟨ho,fun g x hx => ?_,fun l p hp => ?_⟩
  · exact ((h g x hx).comp x (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt.contDiffWithinAt
  · have hd (l : List Z) : JointAt (fun g => partials l (f g)) p.1 p.2 := by
      induction l with
      | nil => exact h p.1 p.2 hp.2
      | cons v l ih =>
        exact ih.deriv.clm_apply contMDiffAt_const
    exact (hd l).continuousAt.continuousWithinAt
end

lemma density_unique {U V : Opens (E n)} {f g : E n × E n → ℂ}
    (hf : ContDiffOn ℝ ∞ f (rectangle U V)) (hg : ContDiffOn ℝ ∞ g (rectangle U V))
    (he : ∀ (v : TestSpace U) (u : TestSpace V),
      (∫ z, f z * (v z.1 * u z.2) ∂(euclideanVolume n).prod (euclideanVolume n)) =
      ∫ z, g z * (v z.1 * u z.2) ∂(euclideanVolume n).prod (euclideanVolume n)) :
    EqOn f g (rectangle U V) := by
  let L (k : E n × E n → ℂ) : RectangleTest U V →L[ℂ] ℂ :=
    TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) (volume.prod volume) k
  have ev {k : E n × E n → ℂ} (hk : ContDiffOn ℝ ∞ k (rectangle U V))
      (φ : RectangleTest U V) :
      L k φ = ∫ z, k z * φ z ∂(euclideanVolume n).prod (euclideanVolume n) := by
    unfold L
    rw [TestFunction.integralAgainstBilinCLM_eq_integral
      (hk.continuousOn.locallyIntegrableOn (rectangle U V).isOpen.measurableSet)]
    exact integral_congr_ae (.of_forall fun z => mul_comm (φ z) (k z))
  have eq : L f = L g := KernelPairing.rectangle_ext _ _ fun v u =>
    (ev hf (productTest v u)).trans ((he v u).trans (ev hg (productTest v u)).symm)
  apply localUnique (rectangle U V).isOpen (D := rectangle U V) le_rfl hf.continuousOn hg.continuousOn
  intro φ _
  rw [← ev hf,← ev hg,eq]

def Formula (H : K.G → Action D T) (i j : C.atlas.Index) (a : Fin T.rank) (b : Fin D.rank)
    (g : K.G) (U V : Opens (E M.dim)) (f : E M.dim × E M.dim → ℂ) : Prop :=
  ∀ (v : TestSpace (patch C.atlas i)) (u : TestSpace (patch C.atlas j)),
    tsupport v ⊆ U → tsupport u ⊆ V →
      readTest C i a v (H g (injectTest C j b u)) =
        ∫ z, f z * (v z.1 * u z.2) ∂(euclideanVolume M.dim).prod (euclideanVolume M.dim)

def Block (H : K.G → Action D T) (i j : C.atlas.Index) (a : Fin T.rank) (b : Fin D.rank)
    (p : E M.dim × E M.dim) (g : K.G) : Prop :=
  ∃ (O : Set K.G) (U V : Opens (E M.dim)) (f : K.G → E M.dim × E M.dim → ℂ),
    IsOpen O ∧ g ∈ O ∧ p ∈ rectangle U V ∧ U ≤ patch C.atlas i ∧ V ≤ patch C.atlas j ∧
    ∀ k ∈ O, (∀ t ∈ rectangle U V, JointAt f k t) ∧ Formula C H i j a b k U V (f k)

omit [MeasurableSpace K.G] [BorelSpace K.G] in
/-- Compactness gives a common spatial rectangle for a finite parameter cover.
For fixed g, uniqueness on this rectangle makes any choice of local density
agree with each available smooth formula on its open parameter neighborhood. -/
lemma density_of_blocks (H : K.G → Action D T) (i j : C.atlas.Index) (a : Fin T.rank)
    (b : Fin D.rank) (p : E M.dim × E M.dim) (h : ∀ g, Block C H i j a b p g) :
    LocalDensity C H i j a b p := by
  classical
  choose O U V f ho hg hp hu hv hf using h
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover O ho
    (fun g _ => mem_iUnion.mpr ⟨g,hg g⟩)
  choose r hr using fun g => mem_iUnion₂.mp (hJ (mem_univ g))
  let I : Opens (E M.dim) := ⟨⋂ k ∈ J, (U k : Set _), isOpen_biInter_finset fun k _ => (U k).isOpen⟩
  let B : Opens (E M.dim) := ⟨⋂ k ∈ J, (V k : Set _), isOpen_biInter_finset fun k _ => (V k).isOpen⟩
  have hi (k) (hk : k ∈ J) : I ≤ U k := fun _ ht => mem_iInter₂.mp ht k hk
  have hb (k) (hk : k ∈ J) : B ≤ V k := fun _ ht => mem_iInter₂.mp ht k hk
  have si := (hi _ (hr 1).1).trans (hu _)
  have sb := (hb _ (hr 1).1).trans (hv _)
  let F := fun g => f (r g) g
  have smooth (g k) (hk : k ∈ J) (hgk : g ∈ O k) :
      ContDiffOn ℝ ∞ (f k g) (rectangle I B) := by
    intro t ht
    have hj := (hf k g hgk).1 t ⟨hi k hk ht.1,hb k hk ht.2⟩
    exact (hj.comp t (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt.contDiffWithinAt
  have ev (g k) (hk : k ∈ J) (hgk : g ∈ O k) (v : TestSpace I) (u : TestSpace B) :=
    (hf k g hgk).2 (extendTest si v) (extendTest sb u)
      (v.tsupport_subset.trans (hi k hk)) (u.tsupport_subset.trans (hb k hk))
  refine ⟨I,B,si,sb,F,⟨mem_iInter₂.mpr (fun k _ => (hp k).1),
    mem_iInter₂.mpr (fun k _ => (hp k).2)⟩,JointAt.toFamily (rectangle I B).isOpen ?_,
    fun g v u => ev g _ (hr g).1 (hr g).2 v u⟩
  intro g t ht
  have hj := (hf _ g (hr g).2).1 t ⟨hi _ (hr g).1 ht.1,hb _ (hr g).1 ht.2⟩
  apply hj.congr_of_eventuallyEq
  filter_upwards [((ho (r g)).prod (rectangle I B).isOpen).mem_nhds
    (show (g,t) ∈ _ from ⟨(hr g).2,ht⟩)] with q hq
  exact density_unique (smooth q.1 _ (hr q.1).1 (hr q.1).2)
    (smooth q.1 _ (hr g).1 hq.1) (fun v u =>
      (ev q.1 _ (hr q.1).1 (hr q.1).2 v u).symm.trans (ev q.1 _ (hr g).1 hq.1 v u)) hq.2

open private chartEq lp from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalCalculus
omit [MeasurableSpace K.G] [BorelSpace K.G] in
lemma JointAt.slice {Z Y : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : K.G → Z → Y} {g x}
    (h : JointAt f g x) : ContDiffAt ℝ ∞ (f g) x :=
  (h.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt

section Motion
omit [MeasurableSpace K.G] [BorelSpace K.G]
variable (z : BaseAction K M) (F : Presentation D T)
  (i : C.atlas.Index) (k : F.atlas.Index)

def movedPoint (g : K.G) (x : E M.dim) := z.act g⁻¹ (backPoint C i x)
def shift (g : K.G) (x : E M.dim) := F.atlas.chart k (F.base (movedPoint C z i g x))
def Valid (g : K.G) (x : E M.dim) :=
  x ∈ patch C.atlas i ∧ F.base (movedPoint C z i g x) ∈ (F.atlas.chart k).source

lemma moved_smooth (hM : Closed M) {g : K.G} {x} (hx : x ∈ patch C.atlas i) :
    ContMDiffAt (K.G.model.prod 𝓘(ℝ,E M.dim)) M.model ∞
      (Function.uncurry (movedPoint C z i)) (g,x) :=
  (z.smooth _).comp (g,x) (((K.inv g).comp _ contMDiffAt_fst).prodMk
    ((smoothBack C hM i hx).comp _ contMDiffAt_snd))

lemma valid_open (hM : Closed M) :
    IsOpen {p : K.G × E M.dim | Valid C z F i k p.1 p.2} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p h
  exact inter_mem (continuous_snd.continuousAt ((patch C.atlas i).isOpen.mem_nhds h.1))
    ((F.base.continuous.continuousAt.comp (moved_smooth C z i hM (g := p.1) h.1).continuousAt)
      ((F.atlas.chart k).open_source.mem_nhds h.2))

lemma shift_smooth (hM : Closed M) {g x} (h : Valid C z F i k g x) :
    JointAt (shift C z F i k) g x := by
  have hc := (lp M).contDiff.contMDiff.contMDiffAt.comp _
    (SymbolRules.chartSmooth (F.domain k _ h.2).1.1)
  apply (hc.comp (g,x) (moved_smooth C z i hM h.1)).congr_of_eventuallyEq
  filter_upwards [(valid_open C z F i k hM).mem_nhds (show (g,x) ∈ _ from h)] with q hq
  exact chartEq F k _ hq.2

lemma moved_cancel (g : K.G) (x : E M.dim) :
    z.act g (movedPoint C z i g x) = backPoint C i x := by
  rw [movedPoint,← z.mul,mul_inv_cancel,z.one]

lemma shift_back {g x} (h : Valid C z F i k g x) :
    backPoint F k (shift C z F i k g x) = movedPoint C z i g x :=
  back_chart F k h.2

lemma unshift {g x} (h : Valid C z F i k g x) :
    movedPoint F z k g⁻¹ (shift C z F i k g x) = backPoint C i x := by
  unfold movedPoint
  rw [inv_inv,shift_back C z F i k h]
  exact moved_cancel C z i g x

lemma valid_reverse {g x} (h : Valid C z F i k g x) :
    Valid F z C k i g⁻¹ (shift C z F i k g x) :=
  ⟨(F.atlas.chart k).map_source h.2,by rw [unshift C z F i k h]; exact back_mem C i h.1⟩

lemma shift_inverse {g x} (h : Valid C z F i k g x) :
    shift F z C k i g⁻¹ (shift C z F i k g x) = x := by
  change C.atlas.chart i (C.base (movedPoint F z k g⁻¹ (shift C z F i k g x))) = x
  rw [unshift C z F i k h,chart_back C i h.1]

lemma shift_det (hM : Closed M) {g x} (h : Valid C z F i k g x) :
    (fderiv ℝ (shift C z F i k g) x).det ≠ 0 := by
  let A := shift C z F i k g
  let B := shift F z C k i g⁻¹
  have ha := ((shift_smooth C z F i k hM h).slice.differentiableAt (by simp)).hasFDerivAt
  have hb := ((shift_smooth F z C k i hM (valid_reverse C z F i k h)).slice.differentiableAt
    (by simp)).hasFDerivAt
  have he : B ∘ A =ᶠ[𝓝 x] id := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt
      ((valid_open C z F i k hM).mem_nhds (show (g,x) ∈ _ from h))] with t ht
    exact shift_inverse C z F i k ht
  have eq := ((hb.comp x ha).congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id x)
  have e : (fderiv ℝ B (A x)).toLinearMap.comp (fderiv ℝ A x).toLinearMap = LinearMap.id :=
    congrArg ContinuousLinearMap.toLinearMap eq
  have d := congrArg LinearMap.det e
  rw [LinearMap.det_comp,LinearMap.det_id] at d
  exact right_ne_zero_of_mul (d ▸ one_ne_zero)

lemma jac_smooth (hM : Closed M) {g x} (h : Valid C z F i k g x) :
    JointAt (fun r y => (|(fderiv ℝ (shift C z F i k r) y).det| : ℝ)) g x := by
  have hd : ContDiff ℝ ∞ (fun L : Coordinate.EndR M.dim => L.det) :=
    contDiffOn_univ.mp (Coordinate.det_smooth contDiffOn_id)
  have ha := hd.contDiffAt.abs (shift_det C z F i k hM h)
  exact ha.contMDiffAt.comp (f := Function.uncurry (fun r => fderiv ℝ (shift C z F i k r))) (g,x) (shift_smooth C z F i k hM h).deriv
end Motion

section Transport
omit [MeasurableSpace K.G] [BorelSpace K.G]
variable {C} {F : Presentation D T} {i : C.atlas.Index} {k : F.atlas.Index}
  {g : K.G} {U : Opens (E M.dim)}

/-- The inverse action sends the source chart region into the chosen chart of Q. -/
structure Window (C F : Presentation D T) (z : BaseAction K M) (g : K.G)
    (i : C.atlas.Index) (k : F.atlas.Index) (U : Opens (E M.dim)) : Prop where
  closed : Closed M
  valid : ∀ x ∈ U, Valid C z F i k g x

variable (w : Window C F z g i k U)

include w in
lemma Window.inj : InjOn (shift C z F i k g) U := by
  intro x hx y hy h
  rw [← shift_inverse C z F i k (w.valid x hx),h,shift_inverse C z F i k (w.valid y hy)]

include w in
lemma Window.test (v : TestSpace (patch C.atlas i)) (hv : tsupport v ⊆ U)
    (a : E M.dim → ℂ) (ha : ContDiffOn ℝ ∞ a U) :
    ∃ r : TestSpace (patch F.atlas k), tsupport r ⊆ shift C z F i k g '' (U : Set _) ∧
      ∀ x ∈ U, r (shift C z F i k g x) = a x * v x := by
  classical
  let A := shift C z F i k g
  let B := shift F z C k i g⁻¹
  let S := A '' (U : Set _)
  let f := S.indicator (fun t => a (B t) * v (B t))
  have inv (x) (hx : x ∈ U) : B (A x) = x := shift_inverse C z F i k (w.valid x hx)
  have ev (x) (hx : x ∈ U) : f (A x) = a x * v x := by
    unfold f
    rw [indicator_of_mem (show A x ∈ S from ⟨x,hx,rfl⟩),inv x hx]
  have hc := v.hasCompactSupport.image_of_continuousOn (f := A)
    (fun x hx => (shift_smooth C z F i k w.closed (w.valid x (hv hx))).slice.continuousAt.continuousWithinAt)
  have hs : tsupport f ⊆ A '' tsupport v := by
    apply closure_minimal _ hc.isClosed
    intro y hy
    change f y ≠ 0 at hy
    by_cases h : y ∈ S
    · obtain ⟨x,hx,rfl⟩ := h
      rw [ev x hx] at hy
      exact ⟨x,subset_tsupport v (right_ne_zero_of_mul hy),rfl⟩
    exact False.elim (hy (indicator_of_notMem h _))
  have sub := hs.trans (image_mono hv)
  refine ⟨⟨f,?_,hc.of_isClosed_subset (isClosed_tsupport _) hs,
    sub.trans (image_subset_iff.mpr fun x hx => (F.atlas.chart k).map_source (w.valid x hx).2)⟩,sub,ev⟩
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases h : y ∈ S
  · obtain ⟨x,hx,rfl⟩ := h
    have hr := valid_reverse C z F i k (w.valid x hx)
    have hb : ContDiffAt ℝ ∞ B (A x) := (shift_smooth F z C k i w.closed hr).slice
    have hm : B (A x) ∈ U := (inv x hx).symm ▸ hx
    apply (((ha.mul v.contDiff.contDiffOn).contDiffAt (U.isOpen.mem_nhds hm)).comp (A x) hb).congr_of_eventuallyEq
    filter_upwards [hb.continuousAt (U.isOpen.mem_nhds hm),
      (continuous_const.prodMk continuous_id).continuousAt
        ((valid_open F z C k i w.closed).mem_nhds (show (g⁻¹,A x) ∈ _ from hr))] with y hy h'
    have e := shift_inverse F z C k i (g := g⁻¹) (x := y) h'
    rw [inv_inv] at e
    exact indicator_of_mem (show y ∈ S from ⟨B y,hy,e⟩) _
  exact contDiffAt_const.congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (fun ht => h (sub ht)))

include w in
lemma Window.integral (r : TestSpace (patch F.atlas k))
    (hr : tsupport r ⊆ shift C z F i k g '' (U : Set _))
    (f : E M.dim → ℂ) :
    testPairing f r = ∫ x in (U : Set _),
      (|(fderiv ℝ (shift C z F i k g) x).det| : ℝ) •
        (f (shift C z F i k g x) * r (shift C z F i k g x)) := by
  unfold testPairing euclideanVolume
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := shift C z F i k g '' (U : Set _)) (by
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hr h)),mul_zero])]
  exact integral_image_eq_integral_abs_det_fderiv_smul volume U.isOpen.measurableSet
    (fun x hx => ((shift_smooth C z F i k w.closed (w.valid x hx)).slice.differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt) w.inj _
end Transport

section Frames
omit [MeasurableSpace K.G] [BorelSpace K.G]
variable (F : Presentation D T) (U : LinearAction z D) (V : LinearAction z T)
    (i : C.atlas.Index) (k : F.atlas.Index)

def srcEntry (b d : Fin D.rank) (g : K.G) (x : E M.dim) :=
  D.coord (F.center k) _ (U.map g⁻¹ (backPoint C i x)
    ((D.coord (C.center i) _).symm (Pi.single b 1))) d

def dstEntry (a c : Fin T.rank) (g : K.G) (x : E M.dim) :=
  T.coord (C.center i) _ (V.map g (movedPoint C z i g x)
    ((T.coord (F.center k) _).symm (Pi.single c 1))) a

lemma src_smooth (hM : Closed M) {g x} (h : Valid C z F i k g x) (b d) :
    JointAt (srcEntry C F U i k b d) g x := by
  have hh := ((K.inv g).comp (g,x) (contMDiffAt_fst (J := 𝓘(ℝ,E M.dim)))).prodMk
    ((smoothBack C hM i h.1).comp (g,x) contMDiffAt_snd)
  apply ((U.smooth (C.center i) (F.center k) (Pi.single b 1) d).contMDiffAt _).comp (g,x) hh
  exact inter_mem (continuous_snd.continuousAt ((D.opened _).mem_nhds
    (fitsSrc C i _ (back_mem C i h.1)))) (z.smooth.continuous.continuousAt
    ((D.opened _).mem_nhds (fitsSrc F k _ h.2)))

lemma dst_smooth (hM : Closed M) {g x} (h : Valid C z F i k g x) (a c) :
    JointAt (dstEntry C F V i k a c) g x := by
  have hh := (contMDiffAt_fst (I := K.G.model)).prodMk (moved_smooth C z i hM (g := g) h.1)
  apply ((V.smooth (F.center k) (C.center i) (Pi.single c 1) a).contMDiffAt _).comp (g,x) hh
  have hm : z.act g (movedPoint C z i g x) ∈ T.patch (C.center i) := by
    rw [moved_cancel]
    exact fitsDst C i _ (back_mem C i h.1)
  exact inter_mem (continuous_snd.continuousAt ((T.opened _).mem_nhds (fitsDst F k _ h.2)))
    (z.smooth.continuous.continuousAt ((T.opened _).mem_nhds hm))

variable {C F i k} {g : K.G} {W : Opens (E M.dim)}
  (w : Window C F z g i k W)

include w in
lemma input_change (S : Action D D) (hs : ∀ f, Translates U g⁻¹ f (S f))
    (b : Fin D.rank) (u : TestSpace (patch C.atlas i)) (hu : tsupport u ⊆ W) :
    ∃ t : Tests F.atlas k D.rank,
      (∀ d, tsupport (t d) ⊆ shift C z F i k g '' (W : Set _)) ∧
      (∀ d x, x ∈ W → t d (shift C z F i k g x) = srcEntry C F U i k b d g x * u x) ∧
      ∑ d, injectTest F k d (t d) = S (injectTest C i b u) := by
  choose t ht et using fun d => w.test u hu (srcEntry C F U i k b d g)
    (fun x hx => (src_smooth C F U i k w.closed (w.valid x hx) b d).slice.contDiffWithinAt)
  let s := injectTest C i b u
  have vanish (y : M) (hy : y ∉ movedPoint C z i g '' (W : Set _)) : (S s).val y = 0 := by
    let q := z.act g y
    have e : z.act g⁻¹ q = y := by unfold q; rw [← z.mul,inv_mul_cancel,z.one]
    have hz : s.val q = 0 := by
      by_cases hq : C.base q ∈ (C.atlas.chart i).source
      · have hn : C.atlas.chart i (C.base q) ∉ tsupport u := by
          intro hh
          apply hy
          refine ⟨_,hu hh,?_⟩
          rw [movedPoint,back_chart C i hq,e]
        apply (D.coord (C.center i) q).injective
        rw [map_zero,inject_inside C i b u q hq,image_eq_zero_of_notMem_tsupport hn,Pi.single_zero]
      exact inject_outside C i b u q hq
    have h := hs s q
    rw [hz,map_zero] at h
    exact (show ∀ p : M, p = y → (S s).val p = 0 → (S s).val y = 0 from
      fun p e => by rw [e]; exact id) _ e h
  refine ⟨t,ht,et,sum_inject F k t (S s) ?_ ?_⟩
  · intro y hy d
    by_cases hm : y ∈ movedPoint C z i g '' (W : Set _)
    · obtain ⟨x,hx,rfl⟩ := hm
      rw [show F.atlas.chart k _ = shift C z F i k g x from rfl,et d x hx]
      unfold movedPoint
      rw [hs s]
      have eq : s.val (backPoint C i x) =
          u x • (D.coord (C.center i) (backPoint C i x)).symm (Pi.single b 1) := by
        apply (D.coord (C.center i) _).injective
        rw [map_smul,LinearEquiv.apply_symm_apply,inject_inside C i b u _ (back_mem C i (w.valid x hx).1),
          chart_back C i (w.valid x hx).1]
        ext l
        simp [Pi.single_apply]
      rw [eq,map_smul,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
      rfl
    · have hn : F.atlas.chart k (F.base y) ∉ tsupport (t d) := by
        intro hh
        obtain ⟨x,hx,e⟩ := ht d hh
        exact hm ⟨x,hx,(shift_back C z F i k (w.valid x hx)).symm.trans
          ((congrArg (backPoint F k) e).trans (back_chart F k hy))⟩
      rw [image_eq_zero_of_notMem_tsupport hn,vanish y hm,map_zero]
      rfl
  · intro y hy
    apply vanish
    rintro ⟨x,hx,rfl⟩
    exact hy (w.valid x hx).2

def jacC (A : E n → E n) (x : E n) : ℂ := ↑|(fderiv ℝ A x).det|

include w in
lemma output_change (Y : Action T T) (hy : ∀ s, Translates V g s (Y s))
    (a : Fin T.rank) (v : TestSpace (patch C.atlas i)) (hv : tsupport v ⊆ W) :
    ∃ r : Tests F.atlas k T.rank,
      (∀ c, tsupport (r c) ⊆ shift C z F i k g '' (W : Set _)) ∧
      (∀ c x, x ∈ W → r c (shift C z F i k g x) =
        dstEntry C F V i k a c g x / jacC (shift C z F i k g) x * v x) ∧
      ∀ s, readTest C i a v (Y s) = ∑ c, readTest F k c (r c) s := by
  let A := shift C z F i k g
  let B := fun c => dstEntry C F V i k a c g
  have hn (x) (hx : x ∈ W) : jacC A x ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (shift_det C z F i k w.closed (w.valid x hx)))
  have hb (c) : ContDiffOn ℝ ∞ (B c) W :=
    fun x hx => (dst_smooth C F V i k w.closed (w.valid x hx) a c).slice.contDiffWithinAt
  have hj : ContDiffOn ℝ ∞ (jacC A) W := fun x hx =>
    (Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (jac_smooth C z F i k w.closed (w.valid x hx)).slice).contDiffWithinAt
  choose r hr er using fun c => w.test v hv (fun x => B c x / jacC A x) (by simp only [div_eq_mul_inv]; exact (hb c).mul (hj.inv hn))
  refine ⟨r,hr,er,fun s => ?_⟩
  let f := fun c x => B c x * output F k s c (A x)
  have eq (c) : readTest F k c (r c) s = testPairing (f c) v := by
    rw [readTest_eq,w.integral _ (hr c)]
    unfold testPairing euclideanVolume
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (W : Set _))
      (f := fun x => f c x * v x) (by
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hv h)),mul_zero])]
    apply setIntegral_congr_fun W.isOpen.measurableSet
    intro x hx
    dsimp only
    rw [Complex.real_smul,er c x hx]
    change jacC A x * (output F k s c (A x) * (B c x / jacC A x * v x)) = f c x * v x
    have := hn x hx
    unfold f
    field_simp
  have hf (c) : ContDiffOn ℝ ∞ (f c) W :=
    (hb c).mul ((outputSmooth F w.closed k s c).comp
      (fun x hx => (shift_smooth C z F i k w.closed (w.valid x hx)).slice.contDiffWithinAt)
      (fun x hx => (F.atlas.chart k).map_source (w.valid x hx).2))
  simp_rw [eq]
  rw [readTest_eq,Differential.sum_pair W.isOpen v hv f hf]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ W
  · apply congrArg (· * v x)
    let y := movedPoint C z i g x
    have he : backPoint F k (A x) = y := shift_back C z F i k (w.valid x hx)
    have el : output C i (Y s) a x =
        T.coord (C.center i) _ (V.map g y (s.val y)) a := by
      change T.coord (C.center i) (backPoint C i x) ((Y s).val (backPoint C i x)) a = _
      rw [← moved_cancel C z i g x,hy s]
    rw [el]
    let L := (T.coord (C.center i) _).toLinearMap.comp (V.map g y).toLinearMap
    have ex : s.val y = ∑ c, T.coord (F.center k) y (s.val y) c •
        (T.coord (F.center k) y).symm (Pi.single c 1) := by
      apply (T.coord (F.center k) y).injective
      ext l
      simp [map_sum,Finset.sum_apply,Pi.single_apply]
    change L (s.val y) a = _
    conv => lhs; rw [ex,map_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro c _
    rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
    change _ = B c x * T.coord (F.center k) (backPoint F k (A x)) (s.val (backPoint F k (A x))) c
    rw [he]
    rfl
  simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hv h))]
end Frames

lemma product_support {U V : Opens (E n)} (v : TestSpace U) (u : TestSpace V) :
    tsupport (productTest v u) ⊆ tsupport v ×ˢ tsupport u := by
  apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
  intro t ht
  change v t.1 * u t.2 ≠ 0 at ht
  exact ⟨subset_tsupport v (left_ne_zero_of_mul ht),subset_tsupport u (right_ne_zero_of_mul ht)⟩

def pullDensity (A B : E n → E n) (c d : E n → ℂ) (f : E n × E n → ℂ)
    (t : E n × E n) := c t.1 * d t.2 * jacC B t.2 * f (A t.1,B t.2)

section Pair
omit [MeasurableSpace K.G] [BorelSpace K.G]
variable {C} {F : Presentation D T} {i j : C.atlas.Index} {k l : F.atlas.Index}
  {g : K.G} {W Z : Opens (E M.dim)}

/- Changing both variables cancels the output Jacobian against the weight on
the output test. The input Jacobian remains in pullDensity. -/
set_option maxHeartbeats 800000 in
lemma pair_change (w : Window C F z g i k W) (q : Window C F z g j l Z)
    (v : TestSpace (patch C.atlas i)) (u : TestSpace (patch C.atlas j))
    (hv : tsupport v ⊆ W) (hu : tsupport u ⊆ Z)
    (r : TestSpace (patch F.atlas k)) (t : TestSpace (patch F.atlas l))
    (hr : tsupport r ⊆ shift C z F i k g '' (W : Set _))
    (ht : tsupport t ⊆ shift C z F j l g '' (Z : Set _))
    (c d : E M.dim → ℂ)
    (er : ∀ x ∈ W, r (shift C z F i k g x) = c x / jacC (shift C z F i k g) x * v x)
    (et : ∀ y ∈ Z, t (shift C z F j l g y) = d y * u y) (f : E M.dim × E M.dim → ℂ) :
    (∫ p, f p * (r p.1 * t p.2) ∂(euclideanVolume M.dim).prod (euclideanVolume M.dim)) =
    ∫ p, pullDensity (shift C z F i k g) (shift C z F j l g) c d f p *
      (v p.1 * u p.2) ∂(euclideanVolume M.dim).prod (euclideanVolume M.dim) := by
  let A := shift C z F i k g
  let B := shift C z F j l g
  let P := Prod.map A B
  let R := (rectangle W Z : Set (E M.dim × E M.dim))
  let L := fun p : E M.dim × E M.dim => (fderiv ℝ A p.1).prodMap (fderiv ℝ B p.2)
  have hd : ∀ p ∈ R, HasFDerivWithinAt P (L p) R p := by
    intro p h
    have h₁ := (shift_smooth C z F i k w.closed (w.valid _ h.1)).slice
    have h₂ := (shift_smooth C z F j l q.closed (q.valid _ h.2)).slice
    exact (HasFDerivAt.prodMap p (h₁.differentiableAt (by simp)).hasFDerivAt
      (h₂.differentiableAt (by simp)).hasFDerivAt).hasFDerivWithinAt
  have hin : InjOn P R := fun _ h _ h' e => Prod.ext
    (w.inj h.1 h'.1 (congrArg Prod.fst e)) (q.inj h.2 h'.2 (congrArg Prod.snd e))
  have hsub : tsupport (productTest r t) ⊆ P '' R := by
    intro p hp
    obtain ⟨x,hx,ex⟩ := hr (product_support r t hp).1
    obtain ⟨y,hy,ey⟩ := ht (product_support r t hp).2
    exact ⟨(x,y),⟨hx,hy⟩,Prod.ext ex ey⟩
  have hsub' : tsupport (productTest v u) ⊆ R := (product_support v u).trans (prod_mono hv hu)
  have m := (rectangle W Z).isOpen.measurableSet
  unfold euclideanVolume
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := P '' R) (by
    intro p hp
    exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (f := ⇑(productTest r t))
      (fun h => hp (hsub h)))),
    integral_image_eq_integral_abs_det_fderiv_smul _ m hd hin,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := R)
      (f := fun p => pullDensity A B c d f p * (v p.1 * u p.2)) (by
        intro p hp
        exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (f := ⇑(productTest v u))
          (fun h => hp (hsub' h))))]
  apply setIntegral_congr_fun m
  intro p hp
  have det : |(L p).det| = |(fderiv ℝ A p.1).det| * |(fderiv ℝ B p.2).det| := by
    change |LinearMap.det ((fderiv ℝ A p.1).toLinearMap.prodMap
      (fderiv ℝ B p.2).toLinearMap)| = _
    rw [LinearMap.det_prodMap,abs_mul]
  have hn : jacC A p.1 ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (shift_det C z F i k w.closed (w.valid _ hp.1)))
  dsimp only
  rw [det,Complex.real_smul,Complex.ofReal_mul]
  change jacC A p.1 * jacC B p.2 * (f (A p.1,B p.2) * (r (A p.1) * t (B p.2))) =
    pullDensity A B c d f p * _
  unfold pullDensity
  rw [er _ hp.1,et _ hp.2]
  unfold A at *
  field_simp
end Pair

open private smoothMul from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules
open private testInt from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleProductSymbols
section Density
omit [MeasurableSpace K.G] [BorelSpace K.G]
variable {C} {F : Presentation D T} {i j : C.atlas.Index} {k l : F.atlas.Index}
  {g : K.G} {W Z : Opens (E M.dim)}
  (U : LinearAction z D) (V : LinearAction z T)

def movedEntry (C F : Presentation D T) (U : LinearAction z D) (V : LinearAction z T)
    (i j : C.atlas.Index) (k l : F.atlas.Index) (a : Fin T.rank) (b : Fin D.rank)
    (c : Fin T.rank) (d : Fin D.rank) (f : E M.dim × E M.dim → ℂ) (g : K.G) :=
  pullDensity (shift C z F i k g) (shift C z F j l g)
    (dstEntry C F V i k a c g) (srcEntry C F U j l b d g) f

def Apart (C : Presentation D T) (i j : C.atlas.Index) (W Z : Opens (E M.dim)) :=
  ∀ x ∈ W, ∀ y ∈ Z, backPoint C i x ≠ backPoint C j y

lemma moved_off (w : Window C F z g i k W) (q : Window C F z g j l Z)
    (h : Apart C i j W Z) {x y} (hx : x ∈ W) (hy : y ∈ Z) :
    (shift C z F i k g x,shift C z F j l g y) ∈ off F.atlas (k,l) := by
  refine ⟨⟨(F.atlas.chart k).map_source (w.valid _ hx).2,
    (F.atlas.chart l).map_source (q.valid _ hy).2⟩,?_⟩
  intro e
  have eq : backPoint F k (shift C z F i k g x) = backPoint F l (shift C z F j l g y) :=
    congrArg F.base.symm e
  rw [shift_back C z F i k (w.valid _ hx),shift_back C z F j l (q.valid _ hy)] at eq
  apply h x hx y hy
  rw [← moved_cancel C z i g x,← moved_cancel C z j g y,eq]

lemma moved_smooth_entry (w : Window C F z g i k W) (q : Window C F z g j l Z)
    (h : Apart C i j W Z) (a b c d) {f : E M.dim × E M.dim → ℂ}
    (hf : ContDiffOn ℝ ∞ f (off F.atlas (k,l))) (p : E M.dim × E M.dim)
    (hp : p ∈ rectangle W Z) : JointAt (movedEntry C F U V i j k l a b c d f) g p := by
  let _ := smoothMul ℂ
  have h₁ : ContMDiffAt (K.G.model.prod 𝓘(ℝ,E M.dim × E M.dim))
      (K.G.model.prod 𝓘(ℝ,E M.dim)) ∞ (fun t => (t.1,t.2.1)) (g,p) :=
    contMDiffAt_fst.prodMk (contDiff_fst.contMDiff.contMDiffAt.comp _ contMDiffAt_snd)
  have h₂ : ContMDiffAt (K.G.model.prod 𝓘(ℝ,E M.dim × E M.dim))
      (K.G.model.prod 𝓘(ℝ,E M.dim)) ∞ (fun t => (t.1,t.2.2)) (g,p) :=
    contMDiffAt_fst.prodMk (contDiff_snd.contMDiff.contMDiffAt.comp _ contMDiffAt_snd)
  have hx := w.valid _ hp.1
  have hy := q.valid _ hp.2
  have hr := (dst_smooth C F V i k w.closed hx a c).comp (f := fun t : K.G × (E M.dim × E M.dim) => (t.1,t.2.1)) (g,p) h₁
  have ht := (src_smooth C F U j l q.closed hy b d).comp (f := fun t : K.G × (E M.dim × E M.dim) => (t.1,t.2.2)) (g,p) h₂
  have hj := (jac_smooth C z F j l q.closed hy).comp (f := fun t : K.G × (E M.dim × E M.dim) => (t.1,t.2.2)) (g,p) h₂
  have ha := (shift_smooth C z F i k w.closed hx).comp (f := fun t : K.G × (E M.dim × E M.dim) => (t.1,t.2.1)) (g,p) h₁
  have hb := (shift_smooth C z F j l q.closed hy).comp (f := fun t : K.G × (E M.dim × E M.dim) => (t.1,t.2.2)) (g,p) h₂
  have he := (hf.contDiffAt ((off_open F.atlas (k,l)).mem_nhds
    (moved_off w q h hp.1 hp.2))).contMDiffAt
  exact ((hr.mul ht).mul (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp _ hj)).mul
    (he.comp (g,p) (ha.prodMk_space hb))

lemma sum_density {n r s : ℕ} {U V : Opens (E n)} (v : TestSpace U) (u : TestSpace V)
    (W : Set (E n × E n)) (ho : IsOpen W) (hs : tsupport (productTest v u) ⊆ W)
    (f : Fin r → Fin s → E n × E n → ℂ) (hf : ∀ c d, ContinuousOn (f c d) W) :
    (∑ c, ∑ d, ∫ p, f c d p * (v p.1 * u p.2) ∂(euclideanVolume n).prod (euclideanVolume n)) =
      ∫ p, (∑ c, ∑ d, f c d p) * (v p.1 * u p.2) ∂(euclideanVolume n).prod (euclideanVolume n) := by
  have hi (c d) : Integrable (fun p => f c d p * (v p.1 * u p.2))
      ((euclideanVolume n).prod (euclideanVolume n)) :=
    testInt ho (hf c d) (productTest v u) hs
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ (fun d _ => hi c d))]
  exact Finset.sum_congr rfl fun c _ => (integral_finsetSum _ (fun d _ => hi c d)).symm

def conjugated (S : K.G → Action D D) (Y : K.G → Action T T) (Q : Action D T)
    (g : K.G) := (Y g).comp (Q.comp (S g⁻¹))

lemma read_entry {L : BundleKernel F.src F.dst} {Q : Action D T} (ha : Acts F L Q)
    (c d) (r : TestSpace (patch F.atlas k)) (t : TestSpace (patch F.atlas l)) :
    readTest F k c r (Q (injectTest F l d t)) = L.val k l c d (productTest r t) := by
  obtain ⟨hs,es⟩ := injectTest_spec F l d t
  rw [← action_single,ha k l _ hs _ es]
  rfl

set_option maxHeartbeats 800000 in
lemma formula_of_windows (w : Window C F z g i k W) (q : Window C F z g j l Z)
    (h : Apart C i j W Z) (a b)
    (S : K.G → Action D D) (Y : K.G → Action T T)
    (hs : ∀ g s, Translates U g s (S g s)) (hy : ∀ g t, Translates V g t (Y g t))
    {L : BundleKernel F.src F.dst} {Q : Action D T} (ha : Acts F L Q)
    (f : Fin T.rank → Fin D.rank → E M.dim × E M.dim → ℂ)
    (hf : ∀ c d, ContDiffOn ℝ ∞ (f c d) (off F.atlas (k,l)))
    (ef : ∀ c d (φ : RectangleTest (patch F.atlas k) (patch F.atlas l)),
      tsupport φ ⊆ off F.atlas (k,l) →
        L.val k l c d φ = ∫ p, f c d p * φ p ∂(euclideanVolume M.dim).prod (euclideanVolume M.dim)) :
    Formula C (conjugated S Y Q) i j a b g W Z
      (fun p => ∑ c, ∑ d, movedEntry C F U V i j k l a b c d (f c d) g p) := by
  intro v u hv hu
  obtain ⟨r,hr,er,ev⟩ := output_change V w (Y g) (hy g) a v hv
  obtain ⟨t,ht,et,eu⟩ := input_change U q (S g⁻¹) (hs _) b u hu
  let P := fun c d => movedEntry C F U V i j k l a b c d (f c d) g
  have sm (c d) : ContinuousOn (P c d) (rectangle W Z) := fun p hp =>
    (moved_smooth_entry U V w q h a b c d (hf c d) p hp).slice.continuousAt.continuousWithinAt
  refine Eq.trans ?_ (sum_density v u _ (rectangle W Z).isOpen
    ((product_support v u).trans (prod_mono hv hu)) P sm)
  change readTest C i a v (Y g (Q (S g⁻¹ (injectTest C j b u)))) = _
  rw [ev,← eu,map_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  have sub : tsupport (productTest (r c) (t d)) ⊆ off F.atlas (k,l) := by
    intro p hp
    obtain ⟨x,hx,ex⟩ := hr c (product_support _ _ hp).1
    obtain ⟨y,hy',ey⟩ := ht d (product_support _ _ hp).2
    exact (Prod.ext ex ey : (shift C z F i k g x,shift C z F j l g y) = p) ▸
      moved_off w q h hx hy'
  rw [read_entry ha,ef c d _ sub]
  exact pair_change w q v u hv hu (r c) (t d) (hr c) (ht d)
    (dstEntry C F V i k a c g) (srcEntry C F U j l b d g) (er c) (et d) (f c d)

lemma block_exists (hM : Closed M) (S : K.G → Action D D) (Y : K.G → Action T T)
    (hs : ∀ g s, Translates U g s (S g s)) (hy : ∀ g t, Translates V g t (Y g t))
    {L : BundleKernel F.src F.dst} {Q : Action D T} (ha : Acts F L Q)
    (hl : BundleSmoothOffDiagonal L) (a b) (x y : E M.dim)
    (hp : (x,y) ∈ off C.atlas (i,j)) (g : K.G) :
    Block C (conjugated S Y Q) i j a b (x,y) g := by
  obtain ⟨k,hk⟩ := F.atlas.cover (F.base (movedPoint C z i g x))
  obtain ⟨l,hl'⟩ := F.atlas.cover (F.base (movedPoint C z j g y))
  obtain ⟨A,B,hA,hB,hx,hy',hAB⟩ := isOpen_prod_iff.mp (off_open C.atlas (i,j)) x y hp
  obtain ⟨O,P,hO,hP,hg,hx',hOP⟩ := isOpen_prod_iff.mp (valid_open C z F i k hM) g x
    ⟨hp.1.1,hk⟩
  obtain ⟨O',P',hO',hP',hg',hy'',hOP'⟩ := isOpen_prod_iff.mp (valid_open C z F j l hM) g y
    ⟨hp.1.2,hl'⟩
  let W : Opens (E M.dim) := ⟨A ∩ P,hA.inter hP⟩
  let Z : Opens (E M.dim) := ⟨B ∩ P',hB.inter hP'⟩
  have sep : Apart C i j W Z := by
    intro r hr t ht e
    apply (hAB (show (r,t) ∈ A ×ˢ B from ⟨hr.1,ht.1⟩)).2
    exact C.base.symm.injective e
  have win (r : K.G) (hr : r ∈ O) : Window C F z r i k W :=
    ⟨hM,fun t ht => hOP (show (r,t) ∈ O ×ˢ P from ⟨hr,ht.2⟩)⟩
  have zin (r : K.G) (hr : r ∈ O') : Window C F z r j l Z :=
    ⟨hM,fun t ht => hOP' (show (r,t) ∈ O' ×ˢ P' from ⟨hr,ht.2⟩)⟩
  choose f hf ef using hl k l
  refine ⟨O ∩ O',W,Z,fun r p => ∑ c, ∑ d, movedEntry C F U V i j k l a b c d
    (f c d) r p,hO.inter hO',⟨hg,hg'⟩,⟨⟨hx,hx'⟩,⟨hy',hy''⟩⟩,
    fun t ht => ((win g hg).valid t ht).1,fun t ht => ((zin g hg').valid t ht).1,?_⟩
  intro r hr
  refine ⟨?_,formula_of_windows U V (win r hr.1) (zin r hr.2) sep a b S Y hs hy ha f hf ef⟩
  intro p hp'
  unfold JointAt Function.uncurry
  apply contMDiffAt_finsetSum
  intro c _
  apply contMDiffAt_finsetSum
  intro d _
  exact moved_smooth_entry U V (win r hr.1) (zin r hr.2) sep a b c d (hf c d) p hp'
end Density

theorem kernelOffDiagonal : Spec.kernelOffDiagonal := by
  intro K M hM z D T U V S Y hs hy Q a hq mK bK μ hprob hinv R he hc C
  obtain ⟨L,ha⟩ := meanKernel hM U V S Y hs hy Q a hq μ R he hc C
  refine ⟨L,ha,off_of_density C μ (H := conjugated S Y Q) he hc ha ?_⟩
  obtain ⟨F,N,_,hn,hcl,_⟩ := hq
  rintro i j c d ⟨x,y⟩ hp
  exact density_of_blocks C _ i j c d _ (block_exists U V hM S Y hs hy hn hcl.1 c d x y hp)

end IndexGeometry.GEO12.LiftMeanKernel
