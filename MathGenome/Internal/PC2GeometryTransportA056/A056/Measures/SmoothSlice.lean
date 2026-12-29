import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SmoothSlice
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SliceData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentMeasure
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.TestApproximation
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open TopologicalSpace MeasureTheory Filter Topology Set
open scoped NNReal ENNReal ContDiff
namespace A056.SmoothSlice
variable {N : ℕ} {U : Opens (E N)} {m : ℤ} {K : ℝ≥0}
open private compactPre cast_support from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentMeasure
open private countable_selection from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.TestApproximation
private lemma polar (T : Current U m) (h : HasLocallyFiniteMass T) :
    IsLocallyFiniteMeasure (currentMeasure T h) ∧
    ∃ τ : U → ExteriorVector N m, (∀ᵐ x ∂currentMeasure T h, ‖τ x‖ = 1) ∧
      ∀ α : TestForm U m, Measurable (fun x : U => τ x (α x)) ∧
        Integrable (fun x : U => τ x (α x)) (currentMeasure T h) ∧
        T α = ∫ x : U, τ x (α x) ∂currentMeasure T h ∧
        ∀ (A : Set (E N)) (ha : MeasurableSet A), restrictCurrent T h A ha α =
          ∫ x in Subtype.val ⁻¹' A, τ x (α x) ∂currentMeasure T h := by
  obtain ⟨ν,ht⟩ := (CurrentMeasure.representation T h).1.exists
  rw [(CurrentMeasure.representation T h).2.1 ν ht]
  obtain ⟨hr,τ,hm,hu,hp,he⟩ := id ht
  have := hr.2.1
  have hn := hu
  simp only [massNorm_eq_norm] at hn
  refine ⟨inferInstance,τ,hn,fun α => ?_⟩
  let := borel (ExteriorVector N m)
  have : BorelSpace (ExteriorVector N m) := ⟨rfl⟩
  let := borel (Covector N m)
  have : BorelSpace (Covector N m) := ⟨rfl⟩
  have hc : Continuous (fun x : U => α x) := α.continuous.comp continuous_subtype_val
  have hb : Measurable (fun x : U => τ x (α x)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp (hm.prodMk hc.measurable)
  refine ⟨hb,?_,he α,fun _ ha => CurrentMeasure.restriction_apply h ht hm hu hp ha α⟩
  have hs : HasCompactSupport (fun x : U => α x) :=
    (compactPre α.hasCompactSupport α.tsupport_subset).of_isClosed_subset
      (isClosed_tsupport _) (tsupport_comp_subset_preimage α continuous_subtype_val)
  apply (hc.integrable_of_hasCompactSupport hs (μ := ν.variation)).norm.mono' hb.aestronglyMeasurable
  filter_upwards [hn] with x hx
  simpa only [hx,one_mul] using (τ x).le_opNorm (α x)

private def subEval (T : Current U m) (h : HasLocallyFiniteMass T)
    (f : U → ℝ) (hf : LipschitzWith K f) (α : TestForm U m) (t : ℝ) :=
  restrictCurrent T h (sliceSublevel f t) (sliceSublevel_measurable f hf t) α

private lemma subFormula (T : Current U m) (h : HasLocallyFiniteMass T)
    (f : U → ℝ) (hf : LipschitzWith K f) (α : TestForm U m) :
    IsLocallyFiniteMeasure (currentMeasure T h) ∧
    ∃ a : U → ℝ, Measurable a ∧ Integrable a (currentMeasure T h) ∧
    (∀ t, subEval T h f hf α t =
      ∫ x, (f ⁻¹' Iio t).indicator a x ∂currentMeasure T h) ∧
    ∀ (g : ℝ → ℝ) (γ : TestForm U m), (∀ x : U, γ x = g (f x) • α x) →
      T γ = ∫ x, g (f x) * a x ∂currentMeasure T h := by
  obtain ⟨hr,τ,_,ht⟩ := polar T h
  obtain ⟨hb,hi,_,ha⟩ := ht α
  refine ⟨hr,_,hb,hi,fun t => ?_,fun g γ hγ => ?_⟩
  · rw [subEval,ha,integral_indicator (hf.continuous.measurable measurableSet_Iio)]
    simp only [sliceSublevel,preimage_image_eq _ Subtype.val_injective]
  · rw [(ht γ).2.2.1]
    simp_rw [hγ,map_smul,smul_eq_mul]

private lemma subMeas (T : Current U m) (h : HasLocallyFiniteMass T)
    (f : U → ℝ) (hf : LipschitzWith K f) (α : TestForm U m) :
    Measurable (subEval T h f hf α) := by
  obtain ⟨hr,a,hb,_,he,_⟩ := subFormula T h f hf α
  have := U.isOpen.locallyCompactSpace
  rw [funext he]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  have hs : MeasurableSet {p : ℝ × U | f p.2 < p.1} :=
    measurableSet_lt (hf.continuous.measurable.comp measurable_snd) measurable_fst
  exact ((hb.comp measurable_snd).indicator hs).stronglyMeasurable

theorem evaluation : SmoothSliceSpec.evaluation := by
  intro N U m K T hT f hf β
  exact (subMeas T hT.1 f hf (boundaryD U m β)).sub (subMeas _ hT.2 f hf β)

private def tailInt (η : ℝ → ℝ) (s : ℝ) := ∫ t in Ioi s, η t

private lemma tail_smooth {η : ℝ → ℝ} (hd : ContDiff ℝ ∞ η) (hi : Integrable η) :
    ContDiff ℝ ∞ (tailInt η) ∧ ∀ s, HasDerivAt (tailInt η) (-η s) s := by
  have he : tailInt η = fun s => tailInt η 0 - ∫ t in (0:ℝ)..s, η t := by
    ext s
    unfold tailInt
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' hi.integrableOn hi.integrableOn,sub_sub_cancel]
  have hh (s : ℝ) : HasDerivAt (tailInt η) (-η s) s := by
    rw [he]
    exact (intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable)
      (hd.continuous.stronglyMeasurableAtFilter _ _)
      hd.continuous.continuousAt).const_sub _
  refine ⟨contDiff_infty_iff_deriv.mpr ⟨fun s => (hh s).differentiableAt,?_⟩,hh⟩
  rw [show deriv (tailInt η) = -η from funext fun s => (hh s).deriv]
  exact hd.neg

/-- Fubini turns the strict sublevel indicator into the tail integral of η. -/
private lemma weighted (T : Current U m) (h : HasLocallyFiniteMass T)
    (f : U → ℝ) (hf : LipschitzWith K f) (α γ : TestForm U m)
    {η : ℝ → ℝ} (hi : Integrable η)
    (hg : ∀ x : U, γ x = tailInt η (f x) • α x) :
    Integrable (fun t => η t * subEval T h f hf α t) ∧
    (∫ t, η t * subEval T h f hf α t) = T γ := by
  obtain ⟨hr,a,_,ha,he,ht⟩ := subFormula T h f hf α
  have := U.isOpen.locallyCompactSpace
  let b := fun t (x : U) => η t * (f ⁻¹' Iio t).indicator a x
  have hb : Integrable (Function.uncurry b) (volume.prod (currentMeasure T h)) := by
    have hs : MeasurableSet {p : ℝ × U | f p.2 < p.1} :=
      measurableSet_lt (hf.continuous.measurable.comp measurable_snd) measurable_fst
    refine ((hi.mul_prod ha).indicator hs).congr (Eventually.of_forall fun p => ?_)
    by_cases hp : f p.2 < p.1 <;> simp [Function.uncurry,b,indicator,hp]
  have e (t : ℝ) : η t * subEval T h f hf α t = ∫ x, b t x ∂currentMeasure T h := by
    rw [he,← integral_const_mul]
  simp_rw [e]
  refine ⟨hb.integral_prod_left,?_⟩
  rw [integral_integral_swap hb,ht _ γ hg]
  apply integral_congr_ae
  filter_upwards with x
  rw [tailInt,← integral_indicator measurableSet_Ioi,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  by_cases hx : f x < t <;> simp [b,indicator,hx]

private def scaleTest (α : TestForm U m) (g : E N → ℝ) (hg : ContDiffOn ℝ ∞ g U) :
    TestForm U m :=
  ⟨fun x => g x • α x,by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases h : x ∈ U
    · exact (hg.contDiffAt (U.isOpen.mem_nhds h)).smul α.contDiff.contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp
          (fun hx => h (α.tsupport_subset (tsupport_smul_subset_right g α hx)))),
   α.hasCompactSupport.mono' ((subset_tsupport _).trans (tsupport_smul_subset_right g α)),
   (tsupport_smul_subset_right g α).trans α.tsupport_subset⟩

open private wedgeEval evalHEq wedgeHEq wedgeArg from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ExteriorCalculus
/-- Separate the two degree casts so that the product rule reduces to natural arities. -/
private lemma productAux {q : ℤ} (hq : 0 ≤ q) (e : q+1=m) (e' : 1+q=m)
    (β : TestForm U q) (g : E N → ℝ) (hg : ContDiffOn ℝ ∞ g U)
    (x : E N) (hx : x ∈ U) (c : ℝ) (l : E N →L[ℝ] ℝ) (hl : fderiv ℝ g x = c • l) :
    let D := Eq.mp (congrArg (fun r => TestForm U q →L[ℝ] TestForm U r) e) (formD U q)
    D (scaleTest β g hg) x =
      c • (Eq.mp (congrArg (fun r => Covector N q →L[ℝ] Covector N r) e')
        (wedge (p := 1) (q := q) (oneCovector l))) (β x) + g x • D β x := by
  subst m
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, q = (k:ℤ) := ⟨q.toNat, by omega⟩
  dsimp only [Eq.mp]
  rw [formD_apply,formD_apply]
  change extDeriv (n := k) (fun y => g y • β y) x = _
  rw [extDeriv_product ((hg.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp))
    (β.contDiff.differentiable (by simp) x)]
  congr 1
  apply ContinuousAlternatingMap.ext
  intro v
  erw [ContinuousAlternatingMap.smul_apply]
  unfold wedgeDifferential wedgeOne
  rw [hl]
  let B : E N → Covector N (↑(k+1)-1) := by
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    exact ⇑β
  have hB : HEq B (⇑β) := by
    unfold B
    have aux {A B : Type} (h : A = B) (b : B) : HEq (Eq.mpr h b) b := by cases h; rfl
    exact (aux _ _).trans ((aux _ _).trans (aux _ _))
  have h1 := (wedgeHEq (m := ↑(k+1)) (q := ↑(k+1)-1) (by omega) (c • l)
    (B x)).trans (wedgeArg (k := k) (by omega) _ hB x)
  have h2 := wedgeHEq e' l (β x)
  erw [evalHEq (i := k+1) (j := 1+k) (Nat.add_comm k 1) h1 v,
    evalHEq (i := k+1) (j := 1+k) (Nat.add_comm k 1) h2 v, wedgeEval,wedgeEval]
  simp only [smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

theorem identity : SmoothSliceSpec.identity := by
  intro N U m K hm T hT f hf F hF ef β η hd hc
  have hi := hd.continuous.integrable_of_hasCompactSupport hc (μ := volume)
  obtain ⟨ht,hd'⟩ := tail_smooth hd hi
  let g := tailInt η ∘ F
  have hg : ContDiffOn ℝ ∞ g U := ht.comp_contDiffOn hF
  let γ := scaleTest β g hg
  let δ := scaleTest (boundaryD U m β) g hg
  obtain ⟨ha,ea⟩ := weighted T hT.1 f hf (boundaryD U m β) δ hi
    (fun x => by rw [← ef]; rfl)
  obtain ⟨hb,eb⟩ := weighted _ hT.2 f hf β γ hi
    (fun x => by rw [← ef]; rfl)
  change Integrable (fun t => η t * (subEval T hT.1 f hf (boundaryD U m β) t -
    subEval _ hT.2 f hf β t)) ∧ ∃ α : TestForm U m, _ ∧
    (∫ t, η t * (subEval T hT.1 f hf (boundaryD U m β) t - subEval _ hT.2 f hf β t)) = T α
  simp_rw [mul_sub]
  refine ⟨ha.sub hb,δ - boundaryD U m γ,fun x => ?_,?_⟩
  · change g x • boundaryD U m β x - boundaryD U m γ x = _
    by_cases hx : x ∈ U
    · have hl := ((hd' (F x)).comp_hasFDerivAt x
        ((hF.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt).fderiv
      have e := productAux (by omega) (sub_add_cancel m 1) (by omega) β g hg x hx _ _ hl
      change boundaryD U m γ x =
        -η (F x) • wedgeDifferential m F β x + g x • boundaryD U m β x at e
      erw [e,neg_smul (η (F x)) (wedgeDifferential m F β x)]
      abel
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx ((boundaryD U m β).tsupport_subset h)),
        image_eq_zero_of_notMem_tsupport (fun h => hx ((boundaryD U m γ).tsupport_subset h))]
      simp [wedgeDifferential,image_eq_zero_of_notMem_tsupport (fun h => hx (β.tsupport_subset h))]
  · rw [integral_sub ha hb,ea,eb,map_sub]; rfl

private lemma limitAction (T : Current U m) (h : HasLocallyFiniteMass T)
    {L : Set (E N)} (hc : IsCompact L) (hu : L ⊆ U)
    (α : TestForm U m) (b : ℕ → TestForm U m)
    (hs : ∀ n, tsupport (b n) ⊆ L)
    (hd : ∀ n, ∀ x ∈ L, dist (b n x) (α x) < 1)
    (hl : ∀ x, Tendsto (fun n => b n x) atTop (𝓝 (α x))) :
    Tendsto (fun n => T (b n)) atTop (𝓝 (T α)) := by
  obtain ⟨hr,τ,hn,ht⟩ := polar T h
  simp_rw [fun a => (ht a).2.2.1]
  let A := (Subtype.val : U → E N) ⁻¹' L
  have hA := compactPre hc hu
  apply tendsto_integral_of_dominated_convergence
    (fun x => A.indicator (fun _ => (1:ℝ)) x + ‖τ x (α x)‖)
    (fun n => (ht (b n)).2.1.aestronglyMeasurable)
  · apply Integrable.add _ (ht α).2.1.norm
    rw [integrable_indicator_iff hA.measurableSet]
    exact integrableOn_const hA.measure_lt_top.ne
  · intro n
    filter_upwards [hn] with x hx
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]
      apply (norm_le_norm_sub_add _ _).trans
      rw [← map_sub]
      apply add_le_add_left
      apply ((τ x).le_opNorm _).trans
      rw [hx,one_mul,← dist_eq_norm]
      exact (hd n x hxA).le
    · rw [indicator_of_notMem hxA,image_eq_zero_of_notMem_tsupport
        (fun h => hxA (hs n h)),map_zero,norm_zero]
      positivity
  · exact Eventually.of_forall fun x => ((τ x).continuous.tendsto _).comp (hl x)


def unitTests (U W : Opens (E N)) (m : ℤ) :=
  {β : TestForm U m | tsupport β ⊆ (W : Set (E N)) ∧ ∀ x, comass (β x) ≤ 1}

private lemma selectTriple {A X V W : Type} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [T2Space X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (a : A → C(X,V)) (b : A → C(X,W)) (d : A → C(X,E N →L[ℝ] V)) :
    ∃ s : Set A, s.Countable ∧ ∀ i ε, 0 < ε → ∃ j ∈ s, ∀ x,
      dist (a j x) (a i x) < ε ∧ dist (b j x) (b i x) < ε ∧ dist (d j x) (d i x) < ε := by
  obtain ⟨s,hs,h⟩ := countable_selection (fun i => (a i,b i,d i))
  refine ⟨s,hs,fun i ε he => ?_⟩
  obtain ⟨j,hj,hd⟩ := h i ε he
  simp only [Prod.dist_eq,max_lt_iff] at hd
  exact ⟨j,hj,fun x => ⟨(ContinuousMap.dist_apply_le_dist x).trans_lt hd.1,
    (ContinuousMap.dist_apply_le_dist x).trans_lt hd.2.1,
    (ContinuousMap.dist_apply_le_dist x).trans_lt hd.2.2⟩⟩

/-- Choose from the admissible tests themselves, recording both the full derivative and
the exterior derivative on the compact set. This preserves the comass bound exactly. -/
private lemma compactFamily (W : Opens (E N)) (L : Set (E N)) (hc : IsCompact L)
    (hu : L ⊆ U) (m : ℤ) :
    ∃ S : Set (TestForm U (m-1)), S.Countable ∧ S ⊆ unitTests U W (m-1) ∧
    ∀ β ∈ unitTests U W (m-1), tsupport β ⊆ L →
    ∃ b : ℕ → TestForm U (m-1), (∀ n, b n ∈ S) ∧
    ∀ (T : Current U m) (hT : IsLocallyNormal T) (f : U → ℝ) {K : ℝ≥0}
      (hf : LipschitzWith K f) (t : ℝ),
      Tendsto (fun n => currentSlice T hT f hf t (b n)) atTop (𝓝 (currentSlice T hT f hf t β)) := by
  let A := {β : TestForm U (m-1) // β ∈ unitTests U W (m-1) ∧ tsupport β ⊆ L}
  let _ := isCompact_iff_compactSpace.mp hc
  let j : A → C(↥L, Covector N (m-1)) × C(↥L, Covector N m) ×
      C(↥L, E N →L[ℝ] Covector N (m-1)) := fun a =>
    (⟨fun x => a.val x, a.val.continuous.comp continuous_subtype_val⟩,
     ⟨fun x => boundaryD U m a.val x, (boundaryD U m a.val).continuous.comp continuous_subtype_val⟩,
     ⟨fun x => fderiv ℝ a.val x,
       (a.val.contDiff.continuous_fderiv (by simp)).comp continuous_subtype_val⟩)
  obtain ⟨s,hs,ha⟩ := selectTriple (N := N) (fun i => (j i).1) (fun i => (j i).2.1)
    (fun i => (j i).2.2)
  refine ⟨Subtype.val '' s,hs.image _,?_,?_⟩
  · rintro _ ⟨a,_,rfl⟩
    exact a.property.1
  intro β hβ hL
  let a : A := ⟨β,hβ,hL⟩
  obtain ⟨u,_,hu',hl⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ) < 1 by norm_num)
  choose b hb hd using fun n => ha a (u n) (hu' n).1
  refine ⟨fun n => (b n).val,fun n => mem_image_of_mem _ (hb n),?_⟩
  intro T hT f K hf t
  have ed (n : ℕ) (x : E N) (hx : x ∈ L) :
      dist ((b n).val x) (β x) < u n ∧
      dist (boundaryD U m (b n).val x) (boundaryD U m β x) < u n := by
    have h := hd n ⟨x,hx⟩
    exact ⟨h.1,h.2.1⟩
  have cs (α : TestForm U (m-1)) : tsupport (boundaryD U m α) ⊆ tsupport α :=
    cast_support (sub_add_cancel m 1) α
  have bs (n : ℕ) := (b n).property.2
  have lim {i : ℤ} (α : TestForm U i) (c : ℕ → TestForm U i)
      (hs : tsupport α ⊆ L) (ht : ∀ n, tsupport (c n) ⊆ L)
      (hd : ∀ n, ∀ x ∈ L, dist (c n x) (α x) < u n) (x : E N) :
      Tendsto (fun n => c n x) atTop (𝓝 (α x)) := by
    by_cases hx : x ∈ L
    · exact Metric.tendsto_nhds.mpr fun ε he =>
        (hl.eventually (gt_mem_nhds he)).mono fun n hn => (hd n x hx).trans hn
    · simp only [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),
        fun n => image_eq_zero_of_notMem_tsupport (fun h => hx (ht n h)),tendsto_const_nhds]
  have hm := sliceSublevel_measurable f hf t
  obtain ⟨h1,_⟩ := (CurrentMeasure.restriction T hT.1 _ hm).2
  obtain ⟨h2,_⟩ := (CurrentMeasure.restriction _ hT.2 _ hm).2
  exact (limitAction _ h1 hc hu (boundaryD U m β) (fun n => boundaryD U m (b n).val)
    (fun n => (cs _).trans (bs n)) (fun n x hx => (ed n x hx).2.trans (hu' n).2)
    (lim _ _ ((cs _).trans hL) (fun n => (cs _).trans (bs n)) (fun n x hx => (ed n x hx).2))).sub
    (limitAction _ h2 hc hu β (fun n => (b n).val) bs
      (fun n x hx => (ed n x hx).1.trans (hu' n).2)
      (lim _ _ hL bs (fun n x hx => (ed n x hx).1)))

/-- One countable family suffices for every level, even before finiteness of slice mass. -/
theorem countableMass (U W : Opens (E N)) (m : ℤ) :
    ∃ S : Set (TestForm U (m-1)), S.Countable ∧ S ⊆ unitTests U W (m-1) ∧
    ∀ (T : Current U m) (hT : IsLocallyNormal T) (f : U → ℝ) {K : ℝ≥0}
      (hf : LipschitzWith K f) (t : ℝ),
      sliceMassOn T hT f hf t W = ⨆ β : S, ENNReal.ofReal (currentSlice T hT f hf t β.val) := by
  have := U.isOpen.locallyCompactSpace
  let C := CompactExhaustion.choice ↥U
  let L (n : ℕ) := Subtype.val '' C n
  choose S hs hu hd using fun n => compactFamily W (L n)
    ((C.isCompact n).image continuous_subtype_val) (Subtype.coe_image_subset _ _) m
  have hS : (⋃ n, S n) ⊆ unitTests U W (m-1) := iUnion_subset hu
  refine ⟨_,countable_iUnion hs,hS,?_⟩
  intro T hT f K hf t
  unfold sliceMassOn currentMassOn
  apply le_antisymm
  · refine iSup_le fun β => iSup_le fun hw => iSup_le fun hb => ?_
    obtain ⟨n,hn⟩ := C.exists_superset_of_isCompact
      (compactPre β.hasCompactSupport β.tsupport_subset)
    have hL : tsupport β ⊆ L n := fun x hx => ⟨⟨x,β.tsupport_subset hx⟩,hn hx,rfl⟩
    obtain ⟨b,hm,hl⟩ := hd n β ⟨hw,hb⟩ hL
    apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hl T hT f hf t))
    exact Eventually.of_forall fun i => le_iSup (fun a : (⋃ n, S n) =>
      ENNReal.ofReal (currentSlice T hT f hf t a.val)) ⟨b i,mem_iUnion.mpr ⟨n,hm i⟩⟩
  · refine iSup_le fun a => le_iSup_of_le a.val ?_
    exact le_iSup_of_le (hS a.property).1 (le_iSup_of_le (hS a.property).2 le_rfl)

theorem measurableMass : SmoothSliceSpec.measurableMass := by
  intro N U m K T hT f hf W
  obtain ⟨S,hs,_,he⟩ := countableMass U W m
  have := hs.to_subtype
  simp_rw [he T hT f hf]
  exact Measurable.iSup fun a => (evaluation T hT f hf a.val).ennreal_ofReal
open Metric

/-- The outer radii shrink to r while the entire closed ball stays in the plateau. -/
private lemma bumpLimit {μ : Measure ℝ} {q : ℝ → ℝ} (hq : LocallyIntegrable q μ)
    (x r : ℝ) (hr : 0 < r) (u : ℕ → ℝ) (hu : ∀ n, u n ∈ Ioo 0 1)
    (hl : Tendsto u atTop (𝓝 0)) :
    let b : ℕ → ContDiffBump x := fun n => ⟨r,r+u n,hr,lt_add_of_pos_right _ (hu n).1⟩
    Tendsto (fun n => ∫ y, b n y * q y ∂μ) atTop (𝓝 (∫ y in closedBall x r, q y ∂μ)) := by
  intro b
  rw [← integral_indicator measurableSet_closedBall]
  let A := closedBall x (r+1)
  apply tendsto_integral_of_dominated_convergence (A.indicator fun y => ‖q y‖)
    (fun n => (b n).continuous.aestronglyMeasurable.mul hq.aestronglyMeasurable)
  · rw [integrable_indicator_iff measurableSet_closedBall]
    exact (hq.integrableOn_isCompact (isCompact_closedBall _ _)).norm
  · intro n
    filter_upwards with y
    simp only [Pi.mul_apply]
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy,norm_mul,Real.norm_of_nonneg (b n).nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) (b n).le_one
    · have h : r+1 < dist y x := lt_of_not_ge hy
      rw [indicator_of_notMem hy,(b n).zero_of_le_dist
        ((add_lt_add_right (hu n).2 r).trans h).le, zero_mul,norm_zero]
  · filter_upwards with y
    simp only [Pi.mul_apply]
    by_cases hy : y ∈ closedBall x r
    · simp only [indicator_of_mem hy,fun n => (b n).one_of_mem_closedBall hy,one_mul,
        tendsto_const_nhds]
    · rw [indicator_of_notMem hy]
      have h : r < dist y x := lt_of_not_ge hy
      apply tendsto_const_nhds.congr'
      filter_upwards [hl.eventually (gt_mem_nhds (sub_pos.mpr h))] with n hn
      have hh : r + u n ≤ dist y x := by linarith
      rw [(b n).zero_of_le_dist hh,zero_mul]

/-- Differentiate the closed-ball bounds for q and ρ along the same radii. The
Radon–Nikodym limit automatically discards the singular part of ρ. -/
private lemma scalarDensity (ρ : Measure ℝ) [IsFiniteMeasure ρ] (q : ℝ → ℝ) (K : ℝ≥0)
    (h : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → (∀ x, 0 ≤ η x) →
      Integrable (fun t => η t * q t) ∧ (∫ t, η t * q t) ≤ K * ∫ t, η t ∂ρ) :
    ∀ᵐ x ∂(volume : Measure ℝ), ENNReal.ofReal (q x) ≤ K * ρ.rnDeriv volume x := by
  have hq : LocallyIntegrable q := by
    intro x
    let b : ContDiffBump x := ⟨1,2,by norm_num,by norm_num⟩
    refine ⟨closedBall x 1,closedBall_mem_nhds _ zero_lt_one,?_⟩
    apply (h b b.contDiff b.hasCompactSupport (fun _ => b.nonneg)).1.integrableOn.congr_fun
      _ measurableSet_closedBall
    intro y hy
    simp [b.one_of_mem_closedBall hy]
  have bound (x r : ℝ) (hr : 0 < r) :
      (∫ y in closedBall x r, q y) ≤ K * ρ.real (closedBall x r) := by
    obtain ⟨u,_,hu,hl⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ) < 1 by norm_num)
    let b : ℕ → ContDiffBump x := fun n => ⟨r,r+u n,hr,lt_add_of_pos_right _ (hu n).1⟩
    have hh := bumpLimit (integrable_const (μ := ρ) (1:ℝ)).locallyIntegrable x r hr u hu hl
    simp only [mul_one,setIntegral_const,smul_eq_mul] at hh
    exact le_of_tendsto_of_tendsto (bumpLimit hq x r hr u hu hl) (hh.const_mul (K:ℝ))
      (Eventually.of_forall fun n => (h (b n) (b n).contDiff (b n).hasCompactSupport
        (fun _ => (b n).nonneg)).2)
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure ℝ)).ae_tendsto_average hq,
    Besicovitch.ae_tendsto_rnDeriv ρ volume] with x hx hd
  apply le_of_tendsto_of_tendsto
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (hx.comp (Besicovitch.tendsto_filterAt volume x)))
    (ENNReal.Tendsto.const_mul hd (Or.inr ENNReal.coe_ne_top))
  filter_upwards [self_mem_nhdsWithin] with r hr
  change ENNReal.ofReal (⨍ y in closedBall x r, q y) ≤
    (K : ℝ≥0∞) * (ρ (closedBall x r) / volume (closedBall x r))
  have hp : 0 < volume.real (closedBall x r) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume x hr).ne'
      (isCompact_closedBall x r).measure_lt_top.ne
  rw [setAverage_eq,smul_eq_mul,mul_comm]
  apply (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (bound x r hr)
    (inv_nonneg.mpr hp.le))).trans
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos hp,
    ENNReal.ofReal_mul K.coe_nonneg,ENNReal.ofReal_coe_nnreal,measureReal_def,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (isCompact_closedBall x r).measure_lt_top.ne,div_eq_mul_inv,mul_assoc]

private lemma testBound (T : Current U m) (h : HasLocallyFiniteMass T)
    (f : U → ℝ) (hf : LipschitzWith K f) (F : E N → ℝ) (ef : ∀ x : U, F x = f x)
    (W : Opens (E N)) [IsFiniteMeasure ((currentMeasure T h).restrict
      (Subtype.val ⁻¹' (W : Set (E N))))]
    (β : TestForm U (m-1)) (hb : β ∈ unitTests U W (m-1))
    (η : ℝ → ℝ) (hd : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hn : ∀ x, 0 ≤ η x)
    (α : TestForm U m) (he : ∀ x, α x = η (F x) • wedgeDifferential m F β x) :
    T α ≤ K * ∫ t, η t ∂(((currentMeasure T h).restrict
      (Subtype.val ⁻¹' (W : Set (E N)))).map f) := by
  obtain ⟨_,τ,ht,hτ⟩ := polar T h
  let A := (Subtype.val : U → E N) ⁻¹' (W : Set (E N))
  let μ := (currentMeasure T h).restrict A
  have hα : T α = ∫ x, τ x (α x) ∂μ := by
    rw [(hτ α).2.2.1]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [he,wedgeDifferential,image_eq_zero_of_notMem_tsupport (fun h => hx (hb.1 h))]
  have hf' : LipschitzOnWith K F U := by
    rw [lipschitzOnWith_iff_restrict,show (U : Set (E N)).domRestrict F = f from funext ef]
    exact hf
  have hi := hd.continuous.integrable_of_hasCompactSupport hc (μ := μ.map f)
  rw [hα,integral_map hf.continuous.measurable.aemeasurable hd.continuous.aestronglyMeasurable,
    ← integral_const_mul]
  apply integral_mono_ae (hτ α).2.1.integrableOn
    (((integrable_map_measure hd.continuous.aestronglyMeasurable
      hf.continuous.measurable.aemeasurable).mp hi).const_mul (K:ℝ))
  filter_upwards [ae_restrict_of_ae (s := A) ht] with x hx
  apply (le_abs_self _).trans
  apply ((τ x).le_opNorm _).trans
  rw [hx,one_mul,he,norm_smul,Real.norm_of_nonneg (hn _),ef,mul_comm (K:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (hn _)
  rw [← comass_eq_norm]
  apply (wedge_bound m _ _).trans
  exact (mul_le_of_le_one_right (norm_nonneg _) (hb.2 x)).trans
    (norm_fderiv_le_of_lipschitzOn ℝ (U.isOpen.mem_nhds x.property) hf')

theorem density : SmoothSliceSpec.density := by
  intro N U m K hm T hT f hf F hF ef W hc hu
  let A := (Subtype.val : U → E N) ⁻¹' (W : Set (E N))
  let μ := (currentMeasure T hT.1).restrict A
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [show μ = (currentMeasure T hT.1).restrict A from rfl,Measure.restrict_apply_univ]
    rw [← (CurrentMeasure.representation T hT.1).2.2 W]
    exact hT.1 W hc hu
  obtain ⟨S,hs,hS,hMass⟩ := countableMass U W m
  have := hs.to_subtype
  have h (β : S) : ∀ᵐ t ∂(volume : Measure ℝ),
      ENNReal.ofReal (currentSlice T hT f hf t β.val) ≤ (K:ℝ≥0∞) * (μ.map f).rnDeriv volume t := by
    apply scalarDensity (μ.map f) (fun t => currentSlice T hT f hf t β.val) K
    intro η hd hc' hn
    obtain ⟨hi,α,he,ht⟩ := identity hm T hT f hf F hF ef β.val η hd hc'
    exact ⟨hi,ht.trans_le (testBound T hT.1 f hf F ef W β.val (hS β.property) η hd hc' hn α he)⟩
  filter_upwards [ae_all_iff.mpr h] with t ht
  rw [hMass T hT f hf t]
  exact iSup_le ht

end A056.SmoothSlice
