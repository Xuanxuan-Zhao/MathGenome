import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ReactionBasis
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DirichletEmbedding
import MathGenome.Internal.LinearPDE.P201.Elliptic.Truncation
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

noncomputable section
namespace FourVolumes.EQ01.ReactionBasis
open P201 P201.Truncation Spec Set Filter MeasureTheory
open scoped ENNReal NNReal Topology ContDiff
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} (Ω : Domain n) (q : ℝ≥0∞) [Fact (1 ≤ q)]

open InnerProductSpace TopologicalSpace
open Submodule (span subset_span)

def testL : Test ℝ Ω →ₗ[ℝ] P201.Lp ℝ Ω 2 := P102.U4.testToDomainLp Ω 2

lemma testAE (φ : Test ℝ Ω) :
    ⇑(P102.U4.testToDomainLp Ω q φ) =ᵐ[domainMeasure Ω] ⇑φ :=
  (φ.continuous.memLp_of_hasCompactSupport (p := q) φ.hasCompactSupport).coeFn_toLp

lemma testEq (φ : Test ℝ Ω) : hUnderlying Ω 1 (testToH Ω φ) = testL Ω φ :=
  Lp.ext ((testToH_underlying Ω φ).trans (testAE Ω 2 φ).symm)

/-- The constant one cannot agree almost everywhere with a compact test. -/
lemma properTests (hn : 1 ≤ n) (hb : Bornology.IsBounded (Ω : Set (Space n)))
    (hne : (Ω : Set (Space n)).Nonempty) :
    (testL Ω).range ≠ ⊤ := by
  let : NeZero n := ⟨by omega⟩
  let : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  intro h
  have hc := memLp_const (μ := domainMeasure Ω) (p := 2) (1 : ℝ)
  obtain ⟨φ,hφ⟩ := LinearMap.range_eq_top.mp h (hc.toLp _)
  have he : (φ : Space n → ℝ) =ᵐ[domainMeasure Ω] fun _ => 1 := by
    refine (testAE Ω 2 φ).symm.trans ?_
    change ⇑(testL Ω φ) =ᵐ[_] _
    rw [hφ]
    exact hc.coeFn_toLp
  have heq := Measure.eqOn_open_of_ae_eq he Ω.isOpen φ.continuous.continuousOn
    continuous_const.continuousOn
  have ht : tsupport φ = (Ω : Set (Space n)) :=
    subset_antisymm φ.tsupport_subset fun x hx =>
      subset_closure (show φ x ≠ 0 by rw [heq hx]; exact one_ne_zero)
  have ho : IsClopen (Ω : Set (Space n)) := ⟨ht ▸ isClosed_tsupport φ, Ω.isOpen⟩
  rw [ho.eq_univ hne] at hb
  exact not_compactSpace_iff.mpr (inferInstance : NoncompactSpace (Space n)) (Metric.compactSpace_iff_isBounded_univ.mpr hb)

lemma orthogonalize {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ℕ → E) (hd : DenseRange v) (hp : span ℝ (range v) ≠ ⊤) :
    ∃ w : ℕ → E, Orthonormal ℝ w ∧ span ℝ (range w) = span ℝ (range v) := by
  let g := gramSchmidtNormed ℝ v
  let I := {i | g i ≠ 0}
  let f : I → E := fun i => g i
  have he : span ℝ (range f) = span ℝ (range v) := by
    rw [← span_gramSchmidt ℝ v, ← span_gramSchmidtNormed_range (𝕜 := ℝ) v]
    apply le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i,rfl⟩
      exact ⟨i.val,rfl⟩
    · rintro _ ⟨i,rfl⟩
      by_cases hi : g i = 0
      · change g i ∈ _
        rw [hi]
        exact Submodule.zero_mem _
      exact subset_span ⟨⟨i,hi⟩,rfl⟩
  have hi : I.Infinite := by
    intro hf
    have : Finite I := hf
    have := Module.Finite.span_of_finite ℝ (finite_range f)
    have hc := (span ℝ (range f)).closed_of_finiteDimensional
    rw [he] at hc
    exact hp (eq_top_iff.mpr fun x _ => closure_minimal subset_span hc (hd x))
  have : Infinite I := infinite_coe_iff.mpr hi
  let e : ℕ ≃ I := nonempty_equiv_of_countable.some
  refine ⟨f ∘ e, (gramSchmidtNormed_orthonormal' (𝕜 := ℝ) v).comp e e.injective, ?_⟩
  rw [e.surjective.range_comp, he]


def pairL : Test ℝ Ω →ₗ[ℝ] Pair Ω q where
  toFun := testPair Ω q
  map_add' a b := by
    apply Prod.ext
    · apply hilbertUnderlyingInjective Ω 1
      change hUnderlying Ω 1 (testToH Ω (a+b)) = hUnderlying Ω 1 (testToH Ω a + testToH Ω b)
      rw [map_add, testEq, testEq, testEq, map_add]
    · exact map_add (P102.U4.testToDomainLp Ω q) a b
  map_smul' c a := by
    apply Prod.ext
    · apply hilbertUnderlyingInjective Ω 1
      change hUnderlying Ω 1 (testToH Ω (c • a)) = hUnderlying Ω 1 (c • testToH Ω a)
      rw [map_smul, testEq, testEq, map_smul]
    · exact map_smul (P102.U4.testToDomainLp Ω q) c a

/-- Every finite combination is itself a compact test with matching representatives. -/
lemma span_inZ (e : ℕ → Test ℝ Ω) {u : Pair Ω q}
    (hu : u ∈ span ℝ (range (testPair Ω q ∘ e))) : InZ Ω q u := by
  have h : span ℝ (range (testPair Ω q ∘ e)) ≤ (pairL Ω q).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨e i,rfl⟩
  obtain ⟨φ,rfl⟩ := h hu
  refine ⟨?_,(testToH_underlying Ω φ).trans (testAE Ω q φ).symm⟩
  change testToH Ω φ ∈ (P201Specs.hZeroSubmodule ℝ Ω : Set (H ℝ Ω 1))
  rw [hZero_eq_closure_test]
  exact subset_closure (mem_range_self _)

lemma pairEq {a b : Test ℝ Ω} (h : testL Ω a = testL Ω b) :
    pairL Ω q a = pairL Ω q b := by
  apply Prod.ext
  · exact hilbertUnderlyingInjective Ω 1 ((testEq Ω a).trans (h.trans (testEq Ω b).symm))
  · apply Lp.ext
    refine (testAE Ω q a).trans ((testAE Ω 2 a).symm.trans ?_)
    change ⇑(testL Ω a) =ᵐ[_] _
    rw [h]
    exact (testAE Ω 2 b).trans (testAE Ω q b).symm

lemma testDense : DenseRange (testL Ω) := by
  obtain ⟨_,_,_,_,_,hd,_⟩ := DirichletEmbedding.embedding ℝ Ω
  intro y
  refine hd.induction_on (p := fun b => b ∈ closure (range (testL Ω))) y isClosed_closure ?_
  intro u
  have hu : u.val ∈ closure (range (testToH Ω)) := by
    rw [← hZero_eq_closure_test]
    exact u.property
  apply closure_mono _ (image_closure_subset_closure_image (hUnderlying Ω 1).continuous
    (mem_image_of_mem _ hu))
  rintro _ ⟨_,⟨φ,rfl⟩,rfl⟩
  exact ⟨φ,(testEq Ω φ).symm⟩

lemma denseTests (hq : q ≠ ⊤) :
    ∃ a : ℕ → Test ℝ Ω, range (pairL Ω q) ⊆ closure (range (pairL Ω q ∘ a)) ∧
      DenseRange (testL Ω ∘ a) := by
  let : Fact (q ≠ ⊤) := ⟨hq⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hqsc : SecondCountableTopology (P201.Lp ℝ Ω q) := MeasureTheory.Lp.SecondCountableTopology
  have h2sc : SecondCountableTopology (P201.Lp ℝ Ω 2) := MeasureTheory.Lp.SecondCountableTopology
  have hhsc : SecondCountableTopology (H ℝ Ω 1) := by
    change SecondCountableTopology ↥(P201Specs.hilbertSubmodule ℝ Ω 1)
    infer_instance
  have : SecondCountableTopology (Pair Ω q) := by
    unfold Pair
    infer_instance
  let S := (pairL Ω q).range
  let d := denseSeq S
  choose a ha using fun i => (d i).property
  have hd : range (pairL Ω q) ⊆ closure (range (pairL Ω q ∘ a)) := by
    rintro x ⟨φ,rfl⟩
    let y : S := ⟨pairL Ω q φ, φ,rfl⟩
    apply closure_mono _ (image_closure_subset_closure_image
      (continuous_subtype_val (p := fun x => x ∈ S)) (mem_image_of_mem _ (denseRange_denseSeq S y)))
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,ha i⟩
  refine ⟨a,hd,fun y => (testDense Ω).induction_on
    (p := fun b => b ∈ closure (range (testL Ω ∘ a))) y isClosed_closure ?_⟩
  intro φ
  have hc : Continuous (pivot Ω q) := (hUnderlying Ω 1).continuous.comp continuous_fst
  rw [← testEq]
  apply closure_mono _ (image_closure_subset_closure_image hc
    (mem_image_of_mem _ (hd (mem_range_self φ))))
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  exact ⟨i,(testEq Ω (a i)).symm⟩

lemma sumLimit {v : ℕ → Pair Ω q} {u : Pair Ω q} (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun i => sumNorm Ω q (v i - u)) atTop (𝓝 0) := by
  let G := (P102.U4.SlabPoincareProof.sobolevGradientCLM (𝕜 := ℝ) (Ω := Ω) (p := 2)).comp
    (hToW ℝ Ω 1).toContinuousLinearMap
  have he (w : Pair Ω q) : sumNorm Ω q w = ‖G w.1‖ + ‖w.2‖ := by
    unfold sumNorm
    rw [show G w.1 = hGradient w.1 from
      P102.U4.SlabPoincareProof.sobolevGradientCLM_apply (hToW ℝ Ω 1 w.1)]
  simp only [he]
  have h := hv.sub (tendsto_const_nhds (x := u))
  rw [sub_self] at h
  have h1 : Tendsto (fun i => G (v i - u).1) atTop (𝓝 (G 0)) := (G.continuous.tendsto 0).comp ((continuous_fst.tendsto (0 : Pair Ω q)).comp h)
  rw [map_zero] at h1
  have h2 : Tendsto (fun i => (v i - u).2) atTop (𝓝 0) := (continuous_snd.tendsto (0 : Pair Ω q)).comp h
  have ha := h1.norm.add h2.norm
  rw [norm_zero, norm_zero, add_zero] at ha
  exact ha

/-- Transfer the span equality in the pivot back to the space of pairs. -/
lemma basisOfClosure (hn : 1 ≤ n) (hb : Bornology.IsBounded (Ω : Set (Space n)))
    (hne : (Ω : Set (Space n)).Nonempty) (hq : q ≠ ⊤)
    (hd : ∀ u, InZ Ω q u → u ∈ closure (range (pairL Ω q))) :
    ∃ e : ℕ → Test ℝ Ω,
    let z := testPair Ω q ∘ e
    let h := pivot Ω q ∘ z
    Orthonormal ℝ h ∧ Dense (span ℝ (range h) : Set (P201.Lp ℝ Ω 2)) ∧
    ∀ u : Pair Ω q, InZ Ω q u → ∀ ε : ℝ, 0 < ε →
      ∃ v ∈ span ℝ (range z), sumNorm Ω q (v - u) < ε := by
  obtain ⟨a,ha,hv⟩ := denseTests Ω q hq
  have hp : span ℝ (range (testL Ω ∘ a)) ≤ (testL Ω).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨a i,rfl⟩
  obtain ⟨w,hw,hs⟩ := orthogonalize _ hv (fun h =>
    properTests Ω hn hb hne (top_unique (h ▸ hp)))
  choose e he using fun i => show ∃ φ, testL Ω φ = w i from
    hp (hs ▸ (show w i ∈ span ℝ (range w) from subset_span (mem_range_self i)))
  have ew : testL Ω ∘ e = w := funext he
  refine ⟨e,?_⟩
  dsimp only
  rw [show pivot Ω q ∘ (testPair Ω q ∘ e) = w from
    funext fun i => (testEq Ω (e i)).trans (he i)]
  refine ⟨hw,?_,?_⟩
  · rw [hs]
    exact fun x => closure_mono subset_span (hv x)
  intro u hu ε hε
  have inc : range (pairL Ω q ∘ a) ⊆ span ℝ (range (pairL Ω q ∘ e)) := by
    rintro _ ⟨i,rfl⟩
    have hm : testL Ω (a i) ∈ (span ℝ (range e)).map (testL Ω) := by
      rw [Submodule.map_span, ← range_comp, ew, hs]
      exact subset_span ⟨i,rfl⟩
    obtain ⟨φ,hφ,h⟩ := hm
    change pairL Ω q (a i) ∈ _
    rw [← pairEq Ω q h, range_comp, ← Submodule.map_span]
    exact ⟨φ,hφ,rfl⟩
  have hu' := closure_minimal (ha.trans (closure_mono inc)) isClosed_closure (hd u hu)
  obtain ⟨v,hv',hl⟩ := mem_closure_iff_seq_limit.mp hu'
  obtain ⟨i,hi⟩ := ((sumLimit Ω q hl).eventually (gt_mem_nhds hε)).exists
  exact ⟨v i,hv' i,hi⟩

/-- Dilating a single smooth compact cutoff keeps its derivative uniformly bounded. -/
lemma smoothClips :
    ∃ (F : ℕ → ℝ → ℝ) (C : ℝ≥0),
    (∀ k, ContDiff ℝ (⊤ : ℕ∞) (F k)) ∧ (∀ k, F k 0 = 0) ∧
    (∀ k, ∃ B : ℝ, ∀ t, ‖F k t‖ ≤ B) ∧
    (∀ k t, ‖deriv (F k) t‖ ≤ C) ∧
    ∀ t, ∀ᶠ k in atTop, F k t = t ∧ deriv (F k) t = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let f : ℝ → ℝ := fun t => b t * t
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := b.contDiff.mul contDiff_id
  have hc : HasCompactSupport f := b.hasCompactSupport.mul_right (f' := id)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨C,hC⟩ := hc.deriv.exists_bound_of_continuous (hf.continuous_deriv (by norm_num))
  let r (k : ℕ) := (k : ℝ) + 1
  have hr (k) : 0 < r k := by unfold r; positivity
  let F (k : ℕ) (t : ℝ) := r k * f (t / r k)
  refine ⟨F, ⟨C,(norm_nonneg _).trans (hC 0)⟩,
    fun k => contDiff_const.mul (hf.comp (contDiff_id.div_const _)),
    fun k => by simp [F,f], fun k => ⟨‖r k‖ * B,fun t => ?_⟩,?_,?_⟩
  · unfold F
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  · intro k t
    have hd : HasDerivAt (F k) (deriv f (t / r k)) t := by
      have h := (((hf.differentiable (by norm_num)) (t / r k)).hasDerivAt.comp t
        ((hasDerivAt_id t).div_const (r k))).const_mul (r k)
      convert h using 1
      · rfl
      field_simp [(hr k).ne']
    rw [hd.deriv]
    exact hC _
  · intro t
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖t‖)] with k hk
    have ht : ‖t‖ < r k := lt_trans hk (lt_add_one _)
    have he : F k =ᶠ[𝓝 t] id := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds ht)] with s hs
      have h : s / r k ∈ Metric.closedBall (0 : ℝ) b.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_div, Real.norm_of_nonneg (hr k).le]
        exact (div_le_one (hr k)).mpr hs.le
      simp [F,f,b.one_of_mem_closedBall h]
      field_simp [(hr k).ne']
    exact ⟨he.eq_of_nhds, ((hasDerivAt_id t).congr_of_eventuallyEq he).deriv⟩

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
local notation "L" => MeasureTheory.Lp ℝ 2 μ

lemma dominatedLp (hq : q ≠ ⊤) (v : ℕ → MeasureTheory.Lp ℝ q μ)
    (w : MeasureTheory.Lp ℝ q μ) {g : X → ℝ} (hg : MemLp g q μ)
    (hb : ∀ k, ∀ᵐ x ∂μ, ‖v k x‖ ≤ ‖g x‖)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun k => v k x) atTop (𝓝 (w x))) :
    Tendsto v atTop (𝓝 w) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  apply P102.U4.eLpNorm_tendsto_zero_of_dominated
    (one_pos.trans_le (Fact.out : 1 ≤ q)).ne' hq
    (fun k => (Lp.aestronglyMeasurable (v k)).sub (Lp.aestronglyMeasurable w))
    (hg.norm.add (Lp.memLp w).norm)
  · intro k
    filter_upwards [hb k] with x hx
    simp only [Pi.sub_apply, Pi.add_apply,Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (norm_sub_le _ _).trans (add_le_add_left hx _)
  · filter_upwards [hl] with x hx
    simpa only [sub_self, Pi.sub_apply] using hx.sub_const (w x)

/-- Separate the moving field error from dominated convergence on the fixed field. -/
lemma movingProduct (a : ℕ → X → ℝ) (b : X → ℝ) (C : ℝ≥0)
    (ha : ∀ k, AEStronglyMeasurable (a k) μ)
    (hb : ∀ k x, ‖a k x‖ ≤ C)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun k => a k x) atTop (𝓝 (b x)))
    (v g : ℕ → L) (w u : L) (hg : Tendsto g atTop (𝓝 u))
    (hv : ∀ k, ⇑(v k) =ᵐ[μ] fun x => a k x * g k x)
    (hw : ⇑w =ᵐ[μ] fun x => b x * u x) :
    Tendsto v atTop (𝓝 w) := by
  have hm (k) : MemLp (fun x => a k x * u x) 2 μ := by
    apply ((Lp.memLp u).const_mul (C : ℝ)).mono ((ha k).mul (Lp.aestronglyMeasurable u))
    filter_upwards [] with x
    simp only [Pi.mul_apply,norm_mul,Real.norm_of_nonneg C.coe_nonneg]
    exact mul_le_mul_of_nonneg_right (hb k x) (norm_nonneg (u x))
  let r k := (hm k).toLp _
  have hr (k) : ⇑(r k) =ᵐ[μ] fun x => a k x * u x := (hm k).coeFn_toLp
  have hf : Tendsto r atTop (𝓝 w) := by
    apply dominatedLp 2 (by norm_num) r w ((Lp.memLp u).const_mul (C : ℝ))
    · intro k
      filter_upwards [hr k] with x hx
      simp only [hx,norm_mul,Real.norm_of_nonneg C.coe_nonneg]
      exact mul_le_mul_of_nonneg_right (hb k x) (norm_nonneg (u x))
    · filter_upwards [ae_all_iff.mpr hr,hw,hl] with x hx he ht
      simp only [hx,he]
      exact ht.mul_const _
  have hs : Tendsto (fun k => v k - r k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun i =>
      show ‖v i - r i‖ ≤ (C : ℝ) * ‖g i - u‖ from ?_)
    · simpa using ((hg.sub (tendsto_const_nhds (x := u))).norm.const_mul (C : ℝ))
    · apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [Lp.coeFn_sub (v i) (r i),Lp.coeFn_sub (g i) u,hv i,hr i] with x h1 h2 h3 h4
      simp only [h1,h2,Pi.sub_apply,h3,h4,← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_right (hb i x) (norm_nonneg (g i x - u x))
  simpa using hs.add hf
end

lemma coordLimit {v : ℕ → H ℝ Ω 1} {w : H ℝ Ω 1}
    (h : Tendsto (fun i => hUnderlying Ω 1 (v i)) atTop (𝓝 (hUnderlying Ω 1 w)))
    (hd : ∀ j, Tendsto (fun i => hFirstDerivative (v i) j) atTop (𝓝 (hFirstDerivative w j))) :
    Tendsto v atTop (𝓝 w) := by
  apply Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr
  apply (PiLp.homeomorph 2 (fun _ : P102.U4.SobolevIndex n 1 => P201.Lp ℝ Ω 2)).isEmbedding.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro α
  by_cases hz : α.val = 0
  · have he : α = P102.U4.zeroSobolevIndex n 1 := Subtype.ext hz
    subst α
    exact h
  have hc : α.val.card = 1 := by
    have := α.property
    have hn := Multiset.card_eq_zero.not.mpr hz
    omega
  obtain ⟨j,hj⟩ := Multiset.card_eq_one.mp hc
  have he : α = ⟨{j},by simp⟩ := Subtype.ext hj
  subst α
  exact hd j

lemma chain (F : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) F) (hz : F 0 = 0)
    (C : ℝ≥0) (hc : ∀ t, ‖deriv F t‖ ≤ C) (u : H ℝ Ω 1) :
    ∃ w : H ℝ Ω 1, ⇑(hUnderlying Ω 1 w) =ᵐ[domainMeasure Ω]
        (fun x => F (hUnderlying Ω 1 u x)) ∧
      ∀ j, ⇑(hFirstDerivative w j) =ᵐ[domainMeasure Ω]
        fun x => deriv F (hUnderlying Ω 1 u x) * hFirstDerivative u j x := by
  have hb : ∃ K : ℝ≥0, ∀ t, ‖fderiv ℝ F t‖ ≤ K :=
    ⟨C,fun t => by rw [← norm_deriv_eq_norm_fderiv]; exact hc t⟩
  obtain ⟨w,hw,hd⟩ := P102.U4.chain_rule ℝ Ω 2 (hToW ℝ Ω 1 u) F
    (hf.of_le (by norm_num)) hb (Or.inl hz)
  refine ⟨(hToW ℝ Ω 1).symm w,?_,fun j => ?_⟩
  · change ⇑(P102.U4.sobolevUnderlying (hToW ℝ Ω 1 ((hToW ℝ Ω 1).symm w))) =ᵐ[_] _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hw
  · simpa only [P201.hFirstDerivative, P201Specs.hFirstDerivative,
      ContinuousLinearEquiv.apply_symm_apply, P102.U4.firstWeakDerivative,
      P102.U4.firstSobolevIndex, underlying_toW, fderiv_eq_deriv_mul] using hd j


lemma clipLip {F : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) F)
    {C : ℝ≥0} (hc : ∀ t, ‖deriv F t‖ ≤ C) : LipschitzWith C F := by
  apply lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by norm_num))
  intro t
  apply NNReal.coe_le_coe.mp
  change ‖fderiv ℝ F t‖ ≤ (C : ℝ)
  rw [← norm_deriv_eq_norm_fderiv]
  exact hc t

/-- Compose a subsequence of smooth approximants with a fixed bounded scalar cutoff. -/
lemma fixedClip [IsFiniteMeasure (domainMeasure Ω)] (hq : q ≠ ⊤)
    (u : H ℝ Ω 1) (hu : u ∈ P201Specs.hZeroSubmodule ℝ Ω)
    (F : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) F) (hz : F 0 = 0)
    (B : ℝ) (hb : ∀ t, ‖F t‖ ≤ B) (C : ℝ≥0) (hc : ∀ t, ‖deriv F t‖ ≤ C)
    (w : H ℝ Ω 1) (hw : ⇑(hUnderlying Ω 1 w) =ᵐ[domainMeasure Ω]
        fun x => F (hUnderlying Ω 1 u x))
    (hd : ∀ j, ⇑(hFirstDerivative w j) =ᵐ[domainMeasure Ω]
        fun x => deriv F (hUnderlying Ω 1 u x) * hFirstDerivative u j x)
    (z : P201.Lp ℝ Ω q) (he : ⇑z =ᵐ[domainMeasure Ω] fun x => F (hUnderlying Ω 1 u x)) :
    (w,z) ∈ closure (range (testPair Ω q)) := by
  have hm : u ∈ closure (range (testToH Ω)) := by rw [← hZero_eq_closure_test]; exact hu
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hm
  choose φ hφ using hv
  have ht0 : Tendsto (fun i => hUnderlying Ω 1 (v i)) atTop (𝓝 (hUnderlying Ω 1 u)) :=
    ((hUnderlying Ω 1).continuous.tendsto _).comp ht
  obtain ⟨s,hs,ha⟩ := (tendstoInMeasure_of_tendsto_Lp ht0).exists_seq_tendsto_ae
  let ψ (i : ℕ) : Test ℝ Ω :=
    ⟨F ∘ φ (s i),hf.comp (φ (s i)).contDiff,(φ (s i)).hasCompactSupport.comp_left hz,
      (tsupport_comp_subset hz _).trans (φ (s i)).tsupport_subset⟩
  have hψ (i) : ⇑(ψ i) =ᵐ[domainMeasure Ω] fun x => F (hUnderlying Ω 1 (v (s i)) x) := by
    rw [← hφ]
    exact ((testToH_underlying Ω (φ (s i))).fun_comp F).symm
  have h0 (i) := (testToH_underlying Ω (ψ i)).trans (hψ i)
  have h1 (i) (j : Fin n) : ⇑(hFirstDerivative (testToH Ω (ψ i)) j) =ᵐ[domainMeasure Ω]
      fun x => deriv F (hUnderlying Ω 1 (v (s i)) x) * hFirstDerivative (v (s i)) j x := by
    obtain ⟨y,hy,hy'⟩ := chain Ω F hf hz C hc (v (s i))
    rw [show testToH Ω (ψ i) = y from hilbertUnderlyingInjective Ω 1
      (Lp.ext ((h0 i).trans hy.symm))]
    exact hy' j
  apply mem_closure_of_tendsto (f := fun i => testPair Ω q (ψ i)) (b := atTop)
  · apply Tendsto.prodMk_nhds
    · apply coordLimit
      · have lip := clipLip hf hc
        have eq (i) : hUnderlying Ω 1 (testToH Ω (ψ i)) =
            lip.compLp hz (hUnderlying Ω 1 (v (s i))) :=
          Lp.ext ((h0 i).trans (lip.coeFn_compLp hz _).symm)
        change Tendsto (fun i => hUnderlying Ω 1 (testToH Ω (ψ i))) _ _
        simp only [eq]
        rw [show hUnderlying Ω 1 w = lip.compLp hz (hUnderlying Ω 1 u) from
          Lp.ext (hw.trans (lip.coeFn_compLp hz _).symm)]
        exact ((lip.continuous_compLp hz).tendsto _).comp (ht0.comp hs.tendsto_atTop)
      · intro j
        have hdc := hf.continuous_deriv (by norm_num)
        refine movingProduct (fun i x => deriv F (hUnderlying Ω 1 (v (s i)) x))
          (fun x => deriv F (hUnderlying Ω 1 u x)) C
          (fun i => hdc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
          (fun _ _ => hc _) ?_ _ (fun i => hFirstDerivative (v (s i)) j) _ _
          ?_ (fun i => h1 i j) (hd j)
        · filter_upwards [ha] with x hx
          exact (hdc.tendsto _).comp hx
        · exact (tendsto_derivative Ω ht (P102.U4.firstSobolevIndex j)).comp hs.tendsto_atTop
    · have hz' (i) : ⇑(P102.U4.testToDomainLp Ω q (ψ i)) =ᵐ[domainMeasure Ω]
          fun x => F (hUnderlying Ω 1 (v (s i)) x) :=
        ((ψ i).continuous.memLp_of_hasCompactSupport (p := q)
          (ψ i).hasCompactSupport).coeFn_toLp.trans (hψ i)
      apply dominatedLp q hq _ z (memLp_const B)
      · intro i
        filter_upwards [hz' i] with x hx
        rw [hx]
        exact (hb _).trans (le_abs_self _)
      · filter_upwards [ae_all_iff.mpr hz', ha,he] with x h hx he'
        simp only [h,he']
        exact (hf.continuous.tendsto _).comp hx
  · exact Eventually.of_forall fun i => mem_range_self _

lemma clipLimit (hq : q ≠ ⊤) (F : ℕ → ℝ → ℝ) (C : ℝ≥0)
    (hl : ∀ k, LipschitzWith C (F k)) (hz : ∀ k, F k 0 = 0)
    (ht : ∀ t, ∀ᶠ k in atTop, F k t = t ∧ deriv (F k) t = 1)
    (v : ℕ → P201.Lp ℝ Ω q) (w : P201.Lp ℝ Ω q)
    (hv : ∀ k, ⇑(v k) =ᵐ[domainMeasure Ω] fun x => F k (w x)) :
    Tendsto v atTop (𝓝 w) := by
  apply dominatedLp q hq v w ((Lp.memLp w).const_mul (C : ℝ))
  · intro k
    filter_upwards [hv k] with x hx
    rw [hx,norm_mul,Real.norm_of_nonneg C.coe_nonneg]
    exact (hl k).norm_le_mul (hz k) _
  · filter_upwards [ae_all_iff.mpr hv] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [ht (w x)] with k hk
    exact ((hx k).trans hk.1).symm

lemma simultaneousClosure (hb : Bornology.IsBounded (Ω : Set (Space n)))
    (hq : q ≠ ⊤) (u : Pair Ω q) (hu : InZ Ω q u) :
    u ∈ closure (range (testPair Ω q)) := by
  let : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨F,C,hf,hz,hB,hc,ht⟩ := smoothClips
  choose w hw hd using fun k => chain Ω (F k) (hf k) (hz k) C (hc k) u.1
  have hl (k) := clipLip (hf k) (hc k)
  let z (k) := (hl k).compLp (hz k) u.2
  have he (k) : ⇑(z k) =ᵐ[domainMeasure Ω] fun x => F k (u.2 x) :=
    (hl k).coeFn_compLp (hz k) _
  have hw' : Tendsto w atTop (𝓝 u.1) := by
    apply coordLimit
    · exact clipLimit Ω 2 (by norm_num) F C hl hz ht _ _ hw
    · intro j
      refine movingProduct (fun k x => deriv (F k) (hUnderlying Ω 1 u.1 x))
        (fun _ => 1) C
        (fun k => ((hf k).continuous_deriv (by norm_num)).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable _)) (fun k _ => hc k _) ?_ _
        (fun _ => hFirstDerivative u.1 j) _ _ tendsto_const_nhds (fun k => hd k j) ?_
      · filter_upwards [] with x
        apply tendsto_const_nhds.congr'
        filter_upwards [ht (hUnderlying Ω 1 u.1 x)] with i hi
        exact hi.2.symm
      · simp
  have hs := hw'.prodMk_nhds (clipLimit Ω q hq F C hl hz ht z u.2 he)
  apply isClosed_closure.mem_of_tendsto hs
  filter_upwards [] with k
  obtain ⟨B,hb'⟩ := hB k
  exact fixedClip Ω q hq u.1 hu.1 (F k) (hf k) (hz k) B hb' C (hc k)
    (w k) (hw k) (hd k) (z k) ((he k).trans (hu.2.symm.fun_comp (F k)))

theorem approximation : Spec.Approximation := by
  intro n _ Ω hb p _ q _ hq u hu
  have hfin : q ≠ ⊤ := by rw [hq]; finiteness
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (simultaneousClosure Ω q hb hfin u hu)
  choose φ hφ using hv
  refine ⟨φ,?_⟩
  simp only [hφ]
  exact sumLimit Ω q ht

theorem basis : Spec.Basis := by
  intro n hn Ω hb hne p _ q _ hq
  have hfin : q ≠ ⊤ := by rw [hq]; finiteness
  exact basisOfClosure Ω q hn hb hne hfin (simultaneousClosure Ω q hb hfin)

end FourVolumes.EQ01.ReactionBasis
