import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CoefficientMass
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.StrongCone
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PositiveMeasure

noncomputable section
open MeasureTheory TopologicalSpace Finset
open scoped ENNReal
namespace FourVolumes.AN05.CoefficientMass
open StrongCone
variable {n m p : ℕ} {Ω : Opens (Cn n)} {T : Current Ω}

lemma prodDegree (a : Word n m) : HasBidegree m m (prodForm a) := by
  induction m with
  | zero =>
    intro I J h
    simp [prodForm,elementaryProduct,wedgeProduct,unitForm,basisForm] at h
    simp [h]
  | succ m ih =>
    obtain ⟨⟨x,b⟩,rfl⟩ := Fin.consEquiv (fun _ : Fin (m+1) => Letter n) |>.surjective a
    change HasBidegree _ _ (prodForm (m := m+1) (Fin.cons x b))
    rw [prodCons]
    have hp : HasBidegree 1 1 (positivePair (letter x)) := by
      intro I J h
      contrapose! h
      rw [letter,expand]
      have he (i j : Fin n) : B i j I J = 0 := by
        have hh : ¬ (I = {i} ∧ J = {j}) := by rintro ⟨rfl,rfl⟩; simp at h
        simp [B,basisForm,hh]
      simp [he]
    intro I J h
    change wedgeWith (· * ·) (positivePair (letter x)) (prodForm b) I J ≠ 0 at h
    unfold wedgeWith at h
    obtain ⟨K,hK,h⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨L,hL,h⟩ := exists_ne_zero_of_sum_ne_zero h
    have hk := hp K L (fun e => h (by simp only [e,zero_mul,smul_zero]))
    have hl := ih b (I \ K) (J \ L) (fun e => h (by simp only [e,mul_zero,smul_zero]))
    rw [card_sdiff_of_subset (mem_powerset.mp hK),card_sdiff_of_subset (mem_powerset.mp hL)] at hl
    have := card_le_card (mem_powerset.mp hK)
    have := card_le_card (mem_powerset.mp hL)
    omega

def liftReal : SmoothTest Ω ℝ →L[ℝ] SmoothTest Ω ℂ :=
  TestFunction.postcompCLM Complex.ofRealCLM

def testMap (α : Form n) : SmoothTest Ω ℂ →L[ℂ] TestForm Ω where
  toFun := constantTest α
  map_add' f g := by funext i j; simp [constantTest,smul_add]
  map_smul' c f := by funext i j; simp [constantTest,smul_comm c]
  cont := continuous_pi fun i => continuous_pi fun j =>
    (TestFunction.postcompCLM (Ω := Ω) (n := ⊤) (ContinuousLinearMap.mul ℂ ℂ (α i j))).continuous

def pair (T : Current Ω) (α : Form n) : SmoothTest Ω ℝ →L[ℝ] ℂ :=
  ((T.comp (testMap α)).restrictScalars ℝ).comp liftReal

lemma pairPos (hT : PositiveCurrent p T) (a : Word n (n-p))
    (f : SmoothTest Ω ℝ) (hf : ∀ x, 0 ≤ f x) :
    (pair T (prodForm a) f).im = 0 ∧ 0 ≤ (pair T (prodForm a) f).re := by
  apply hT.2 (constantTest (prodForm a) (liftReal f))
  constructor
  · intro I J h
    exact prodDegree a I J (fun e => h (by simp [constantTest,e]))
  intro z _
  refine ⟨1,fun _ => f z,fun _ => letter ∘ a,fun _ => hf z,?_⟩
  funext I J
  simp only [Fintype.sum_unique,Pi.smul_apply]
  change prodForm a I J * (f z : ℂ) = (f z : ℂ) * prodForm a I J
  exact mul_comm _ _

lemma realTests {L : SmoothTest Ω ℝ →L[ℝ] ℂ} {P : ℂ → Prop}
    (sub : ∀ x y, P x → P y → P (x-y))
    (h : ∀ f, (∀ x, 0 ≤ f x) → P (L f)) (f : SmoothTest Ω ℝ) : P (L f) := by
  obtain ⟨χ,hχ,eχ⟩ := PositiveMeasure.cutoff f.hasCompactSupport f.tsupport_subset
  obtain ⟨C,hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  let g := |C| • χ
  have hg (x) : 0 ≤ g x := mul_nonneg (abs_nonneg _) (hχ x).1
  have hfg (x) : 0 ≤ (f+g) x := by
    change 0 ≤ f x + |C| * χ x
    by_cases hx : x ∈ tsupport f
    · rw [eχ x hx,mul_one]
      have hh := (abs_le.mp (show |f x| ≤ C from hC x)).1
      linarith [le_abs_self C]
    rw [image_eq_zero_of_notMem_tsupport hx,zero_add]
    exact hg x
  simpa using sub _ _ (h _ hfg) (h _ hg)

def action (T : Current Ω) (f : SmoothTest Ω ℂ) : Form n →ₗ[ℂ] ℂ where
  toFun α := T (constantTest α f)
  map_add' α β := by
    rw [← map_add]
    congr 1
    funext I J
    simp [constantTest,add_smul]
  map_smul' c α := by
    change _ = c • T _
    rw [← map_smul]
    congr 1
    funext I J
    simp [constantTest,mul_smul]

lemma splitTest (f : SmoothTest Ω ℂ) :
    f = liftReal (TestFunction.postcompCLM Complex.reCLM f) +
      Complex.I • liftReal (TestFunction.postcompCLM Complex.imCLM f) := by
  ext x
  simp [liftReal,mul_comm Complex.I]

lemma wordZero (hT : PositiveCurrent p T) (h : ∀ f, traceAction p T f = 0)
    (a : Word n (n-p)) (f : SmoothTest Ω ℂ) : action T f (prodForm a) = 0 := by
  have hr (g : SmoothTest Ω ℝ) : pair T (prodForm a) g = 0 := by
    apply realTests (P := (· = 0)) (fun x y hx hy => by simp [hx,hy]) _ g
    intro u hu
    have hs : ∑ b : Word n (n-p), (pair T (prodForm b) u).re = 0 := by
      change ∑ b : Word n (n-p), (action T (liftReal u) (prodForm b)).re = 0
      rw [← Complex.re_sum,← map_sum,prodSum,map_smul]
      change ((8 * n : ℂ)^(n-p) • traceAction p T (liftReal u)).re = 0
      rw [h,smul_zero,Complex.zero_re]
    exact Complex.ext ((sum_eq_zero_iff_of_nonneg (fun b _ => (pairPos hT b u hu).2)).mp hs a
      (mem_univ _)) (pairPos hT a u hu).1
  change (T.comp (testMap (prodForm a))) f = 0
  rw [splitTest f,map_add,map_smul]
  change pair T (prodForm a) _ + Complex.I • pair T (prodForm a) _ = 0
  rw [hr,hr,smul_zero,add_zero]

theorem zeroOfZeroTrace : Expected.zeroOfZeroTrace := by
  intro n _ Ω p T hT h
  apply ContinuousLinearMap.ext
  intro φ
  rw [hT.1.2.2]
  have decomp : typePart (n-p) (n-p) φ =
      ∑ I, ∑ J, constantTest (basisForm I J) (typePart (n-p) (n-p) φ I J) := by
    funext K L
    simp [Finset.sum_apply,constantTest,basisForm,ite_smul,ite_and]
  rw [decomp,map_sum]
  apply sum_eq_zero
  intro I _
  rw [map_sum]
  apply sum_eq_zero
  intro J _
  by_cases hd : I.card = n-p ∧ J.card = n-p
  · obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (basisMem I J hd.1 hd.2)
    change action T _ (basisForm I J) = 0
    rw [← hc,map_sum]
    simp [wordZero hT h]
  have ez : typePart (n-p) (n-p) φ I J = 0 := ite_eq_right hd
  rw [ez,show constantTest (basisForm I J) (0 : SmoothTest Ω ℂ) = 0 from
    by funext K L; simp [constantTest],map_zero]

lemma testIntegrable {μ : Measure (Cn n)} (h : RadonOn Ω μ) (f : SmoothTest Ω ℂ) :
    Integrable f μ := by
  have : IsFiniteMeasure (μ.restrict (tsupport f)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (h.2 _ f.hasCompactSupport f.tsupport_subset).1⟩
  exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).mp
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)

lemma wordMeasure (hT : PositiveCurrent p T) (a : Word n (n-p)) :
    ∃ μ : Measure (Cn n), RadonOn Ω μ ∧
      ∀ f : SmoothTest Ω ℂ, action T f (prodForm a) = ∫ z, f z ∂μ := by
  obtain ⟨ν,_,hν,h⟩ := PositiveMeasure.positiveMeasure
    (Complex.reCLM.comp (pair T (prodForm a))) (fun g hg => (pairPos hT a g hg).2)
  let μ := ν.map (Subtype.val : Ω → Cn n)
  have hm : RadonOn Ω μ := by
    constructor
    · apply Measure.restrict_eq_self_of_ae_mem
      exact (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet).ae_map_iff.mpr
        (Filter.Eventually.of_forall fun x => x.property)
    intro K hK hsub
    have hf : μ K < ∞ := by
      unfold μ
      rw [
        Measure.map_apply measurable_subtype_coe hK.measurableSet]
      apply IsCompact.measure_lt_top
      rw [Subtype.isCompact_iff,Set.image_preimage_eq_of_subset]
      · exact hK
      · rwa [Subtype.range_coe]
    have : IsFiniteMeasure (μ.restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact ⟨hf,inferInstance⟩
  refine ⟨μ,hm,fun f => ?_⟩
  have hr (g : SmoothTest Ω ℝ) : pair T (prodForm a) g = ∫ z, liftReal g z ∂μ := by
    have hi : (pair T (prodForm a) g).im = 0 :=
      realTests (P := fun z => z.im = 0) (fun x y hx hy => by simp [hx,hy])
        (fun u hu => (pairPos hT a u hu).1) g
    unfold μ
    refine Eq.trans ?_ ((MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet).integral_map (μ := ν) (fun z => liftReal g z)).symm
    change _ = ∫ z : Ω, (g z : ℂ) ∂ν
    rw [integral_complex_ofReal,h]
    exact Complex.ext rfl hi
  change (T.comp (testMap (prodForm a))) f = _
  rw [splitTest f,map_add,map_smul]
  let g := TestFunction.postcompCLM Complex.reCLM f
  let k := TestFunction.postcompCLM Complex.imCLM f
  change pair T (prodForm a) g + Complex.I • pair T (prodForm a) k =
    ∫ z, liftReal g z + Complex.I * liftReal k z ∂μ
  rw [hr,hr,integral_add (testIntegrable hm _) ((testIntegrable hm _).const_mul _),
    integral_const_mul,smul_eq_mul]

def scale (n m : ℕ) : ℝ := (8 * n : ℝ)^m

lemma scalePos (hn : 1 ≤ n) (m : ℕ) : 0 < scale n m := by
  unfold scale
  positivity

def sumTrace (ν : Word n m → Measure (Cn n)) :=
  ENNReal.ofReal (scale n m)⁻¹ • ∑ a, ν a

lemma sumTraceApply (hn : 1 ≤ n) (ν : Word n m → Measure (Cn n)) (E : Set (Cn n)) :
    ENNReal.ofReal (scale n m) * sumTrace ν E = ∑ a, ν a E := by
  unfold sumTrace
  rw [Measure.smul_apply,smul_eq_mul,← mul_assoc,← ENNReal.ofReal_mul (scalePos hn m).le,
    mul_inv_cancel₀ (scalePos hn m).ne',ENNReal.ofReal_one,one_mul,Measure.finsetSum_apply]

lemma traceOfWords (hn : 1 ≤ n) (ν : Word n (n-p) → Measure (Cn n))
    (hν : ∀ a, RadonOn Ω (ν a))
    (h : ∀ a, ∀ f : SmoothTest Ω ℂ, action T f (prodForm a) = ∫ z, f z ∂ν a) :
    IsTraceMeasure p T (sumTrace ν) := by
  constructor
  · constructor
    · ext E hE
      rw [Measure.restrict_apply hE]
      unfold sumTrace
      simp only [Measure.smul_apply,Measure.finsetSum_apply]
      congr 1
      apply sum_congr rfl
      intro a _
      rw [← Measure.restrict_apply hE,(hν a).1]
    intro K hK hsub
    have hf : sumTrace ν K < ∞ := by
      rw [sumTrace,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr
        fun a _ => (hν a |>.2 K hK hsub).1)
    have : IsFiniteMeasure ((sumTrace ν).restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact ⟨hf,inferInstance⟩
  intro f
  have eq : ∑ a, (∫ z, f z ∂ν a) = (scale n (n-p) : ℂ) • traceAction p T f := by
    simp_rw [← h]
    rw [← map_sum,prodSum,map_smul]
    simp [scale]
    exact Or.inl rfl
  rw [sumTrace,integral_smul_measure,integral_finsetSum_measure
    (fun a _ => testIntegrable (hν a) f),eq,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (scalePos hn _).le),Complex.real_smul,
    smul_eq_mul,← mul_assoc,Complex.ofReal_inv,inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (scalePos hn _).ne'),one_mul]

theorem existsTrace (hn : 1 ≤ n) (hT : PositiveCurrent p T) :
    ∃ τ, IsTraceMeasure p T τ := by
  choose ν hν h using wordMeasure hT
  exact ⟨_,traceOfWords hn ν hν h⟩

section Scalar
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (c : ℂ)

def scalarVec := μ.withDensityᵥ (fun _ => c)

lemma scalarVecApply {E : Set X} (hE : MeasurableSet E) :
    scalarVec μ c E = μ.real E • c := by
  rw [scalarVec,withDensityᵥ_apply (integrable_const _) hE,setIntegral_const]

lemma scalarBound : (scalarVec μ c).variation ≤ ‖c‖ₑ • μ := by
  apply VectorMeasure.variation_le_of_forall_enorm_le
  intro E hE
  rw [scalarVecApply μ c hE,Measure.smul_apply,smul_eq_mul,Complex.real_smul,
    enorm_mul,← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg,
    measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),mul_comm]

lemma scalarInt {f : X → ℂ} (hf : Integrable f μ) :
    (scalarVec μ c).Integrable f :=
  Integrable.of_measure_le_smul (by simp) (scalarBound μ c) hf

lemma scalarIntegral {f : X → ℂ} (hf : Integrable f μ) :
    (scalarVec μ c).integral f (ContinuousLinearMap.mul ℝ ℂ) = c * ∫ x, f x ∂μ := by
  let v := scalarVec μ c
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hv : IsFiniteMeasure v.variation := by
    constructor
    apply lt_of_le_of_lt (scalarBound μ c _)
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)
  apply hf.induction (P := fun g => v.integral g B = c * ∫ x, g x ∂μ)
  · intro z E hE _
    rw [VectorMeasure.integral_eq_setToFun,setToFun_indicator_const _ hE (measure_ne_top _ _),
      integral_indicator hE,setIntegral_const]
    change z * scalarVec μ c E = _
    rw [scalarVecApply μ c hE,Complex.real_smul,Complex.real_smul]
    ring
  · intro g k _ hg hk eg ek
    rw [VectorMeasure.integral_add (scalarInt μ c hg) (scalarInt μ c hk),
      integral_add' hg hk,eg,ek,mul_add]
  · refine isClosed_eq ?_ (continuous_const.mul continuous_integral)
    have e : (fun g : X →₁[μ] ℂ => v.integral g B) =
        fun g : X →₁[μ] ℂ => v.integral ((scalarInt μ c (L1.integrable_coeFn g)).toL1 g) B := by
      funext g
      exact VectorMeasure.integral_congr_ae (Integrable.coeFn_toL1 _).symm
    rw [e]
    exact VectorMeasure.continuous_integral.comp
      (continuous_L1_toL1 _ (by simp) (scalarBound μ c))
  · intro g k h _ he
    have hv' : g =ᵐ[v.variation] k :=
      (Measure.absolutelyContinuous_of_le_smul (scalarBound μ c)).ae_eq h
    rw [← VectorMeasure.integral_congr_ae hv',← integral_congr_ae h,he]
end Scalar

def localVec (ν : Word n m → Measure (Cn n)) (d : Word n m → ℂ) :
    ComplexRestrictions Ω :=
  fun U => ∑ a, scalarVec ((ν a).restrict (U.val : Set _)) (d a)

lemma localFinite {ν : Measure (Cn n)} (hν : RadonOn Ω ν) (U : LocalOpen Ω) :
    IsFiniteMeasure (ν.restrict (U.val : Set _)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact lt_of_le_of_lt (measure_mono subset_closure) (hν.2 _ U.property.1 U.property.2).1

variable {ν : Word n m → Measure (Cn n)}

lemma localBound (hν : ∀ a, RadonOn Ω (ν a)) (d : Word n m → ℂ) (U : LocalOpen Ω)
    (E : Set (Cn n)) (hE : MeasurableSet E) :
    (localVec ν d U).variation E ≤ ∑ a, ‖d a‖ₑ * ν a (E ∩ (U.val : Set _)) := by
  unfold localVec
  refine le_trans (VectorMeasure.variation_finsetSum_le _ _ E) ?_
  rw [Measure.finsetSum_apply]
  apply sum_le_sum
  intro a _
  have := localFinite (hν a) U
  refine le_trans (scalarBound _ _ E) ?_
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hE]

lemma localCompatible (hν : ∀ a, RadonOn Ω (ν a)) (d : Word n m → ℂ) :
    CompatibleRadon (Ω := Ω) (localVec ν d) := by
  constructor
  · intro U
    have hf : (localVec ν d U).variation Set.univ < ∞ := by
      refine lt_of_le_of_lt (localBound hν d U _ MeasurableSet.univ) ?_
      apply ENNReal.sum_lt_top.mpr
      intro a _
      rw [Set.univ_inter]
      exact ENNReal.mul_lt_top (by simp) (lt_of_le_of_lt (measure_mono subset_closure)
        ((hν a).2 _ U.property.1 U.property.2).1)
    have : IsFiniteMeasure (localVec ν d U).variation := ⟨hf⟩
    exact ⟨hf,inferInstance⟩
  intro U V huv
  ext E hE
  rw [VectorMeasure.restrict_apply _ U.val.isOpen.measurableSet hE]
  simp only [localVec,FunLike.coe_sum, Finset.sum_apply]
  apply sum_congr rfl
  intro a _
  have := localFinite (hν a) U
  have := localFinite (hν a) V
  rw [scalarVecApply _ _ (hE.inter U.val.isOpen.measurableSet),scalarVecApply _ _ hE,
    measureReal_restrict_apply (hE.inter U.val.isOpen.measurableSet),
    measureReal_restrict_apply hE,Set.inter_assoc,Set.inter_eq_self_of_subset_left huv]

lemma localIntegral (hν : ∀ a, RadonOn Ω (ν a)) (d : Word n m → ℂ) (U : LocalOpen Ω)
    (f : Cn n → ℂ) (hf : ∀ a, Integrable f (ν a)) (hs : Function.support f ⊆ (U.val : Set _)) :
    complexIntegral (localVec ν d U) f = ∑ a, d a * ∫ z, f z ∂ν a := by
  unfold complexIntegral localVec
  rw [VectorMeasure.integral_finsetSum_vectorMeasure]
  · apply sum_congr rfl
    intro a _
    have := localFinite (hν a) U
    rw [scalarIntegral _ _ (hf a).integrableOn,setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by_contra fun hn => hx (hs hn))]
  intro a _
  have := localFinite (hν a) U
  exact scalarInt _ _ (hf a).integrableOn

open scoped ComplexConjugate
abbrev Idx (n : ℕ) := Finset (Fin n)
theorem topCard (n : ℕ) : (univ : Idx n).card + (univ : Idx n).card = n * 2 := by
  simp [Nat.mul_two]

def frameMat (n : ℕ) : Matrix (Fin (n*2)) (Fin (n*2)) ℂ :=
  Matrix.of fun r c =>
    Fin.append (fun i => euclideanFrame n c ((univ : Idx n).orderEmbOfFin rfl i))
      (fun i => conj (euclideanFrame n c ((univ : Idx n).orderEmbOfFin rfl i)))
        (Fin.cast (topCard n).symm r)

lemma topEval (α : Form n) :
    topEvaluation α = (frameMat n).det * α univ univ := by
  unfold topEvaluation evalForm
  rw [sum_eq_single univ]
  · rw [sum_eq_single univ]
    · rw [dite_eq_left (topCard n)]; rfl
    · intro J _ hJ
      have := card_le_univ J
      have := mt (card_eq_iff_eq_univ J).mp hJ
      simp only [Fintype.card_fin] at *
      rw [dite_eq_right (by rw [card_univ,Fintype.card_fin]; omega)]
    · simp
  · intro I _ hI
    apply sum_eq_zero
    intro J _
    have := card_le_univ I
    have := card_le_univ J
    have := mt (card_eq_iff_eq_univ I).mp hI
    simp only [Fintype.card_fin] at *
    rw [dite_eq_right (by omega)]
  · simp

lemma frameRows (x : Fin (n*2) → ℂ) (j : Fin n) :
    ∃ r s, ((frameMat n).mulVec x) r =
        x (finProdFinEquiv (j,0)) + Complex.I * x (finProdFinEquiv (j,1)) ∧
      ((frameMat n).mulVec x) s =
        x (finProdFinEquiv (j,0)) + -Complex.I * x (finProdFinEquiv (j,1)) := by
  obtain ⟨i,_,hi⟩ := mem_image.mp (show j ∈ image ((univ : Idx n).orderEmbOfFin rfl) univ by
    rw [image_orderEmbOfFin_univ]; simp)
  refine ⟨Fin.cast (topCard n) (Fin.castAdd _ i),Fin.cast (topCard n) (Fin.natAdd _ i),?_,?_⟩
  all_goals
    rw [Matrix.mulVec,dotProduct,← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
    simp only [frameMat,Matrix.of_apply,Fin.cast_cast,Fin.cast_eq_self,Fin.append_left,
      Fin.append_right,hi,euclideanFrame,Equiv.symm_apply_apply,Fin.sum_univ_two]
    simp [Pi.single_apply,ite_mul,apply_ite (conj : ℂ → ℂ),sum_add_distrib]

lemma frameNonzero (n : ℕ) : (frameMat n).det ≠ 0 := by
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro x y he
  funext k
  obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨r,s,hr,hs⟩ := frameRows (x-y) j
  rw [Matrix.mulVec_sub,he,sub_self,Pi.zero_apply] at hr hs
  have hx : (x-y) (finProdFinEquiv (j,0)) = 0 := by
    apply (mul_eq_zero.mp (show (2:ℂ) * (x-y) (finProdFinEquiv (j,0)) = 0 by
      linear_combination -hr - hs)).resolve_left (by norm_num)
  rw [hx,zero_add] at hr
  have hy := (mul_eq_zero.mp hr.symm).resolve_left Complex.I_ne_zero
  fin_cases l
  · exact sub_eq_zero.mp hx
  · exact sub_eq_zero.mp hy

def sign (I J : Idx n) : ℂ :=
  (-1 : ℂ) ^ (formInversions I (univ \ I) + J.card * (univ \ I).card +
    formInversions J (univ \ J))

def factor (I J : Idx n) := (frameMat n).det * sign I J
lemma factorNe (I J : Idx n) : factor I J ≠ 0 := by
  simp [factor,sign,frameNonzero]

def weight (m : ℕ) (I J : Idx n) : Word n m → ℂ := by
  classical
  exact if h : I.card = m ∧ J.card = m then
    ((Submodule.mem_span_range_iff_exists_fun ℂ).mp (basisMem I J h.1 h.2)).choose
    else 0

lemma weightEq (hT : PositiveCurrent p T) (I J : Idx n) (f : SmoothTest Ω ℂ) :
    action T f (basisForm I J) =
    ∑ a, weight (n-p) I J a * action T f (prodForm a) := by
  unfold weight
  split
  next h =>
    have eq := ((Submodule.mem_span_range_iff_exists_fun ℂ).mp (basisMem I J h.1 h.2)).choose_spec
    conv => lhs; rw [← eq]
    rw [map_sum]
    simp
  next h =>
    have e : typePart (n-p) (n-p) (constantTest (basisForm I J) f) = 0 := by
      funext K L
      by_cases hk : K = I ∧ L = J
      · obtain ⟨rfl,rfl⟩ := hk
        simp [typePart,h]
      simp [typePart,constantTest,basisForm,hk]
    change T (constantTest (basisForm I J) f) = _
    rw [hT.1.2.2,e,map_zero]
    simp

def coeff (p : ℕ) (I J : Idx n) (a : Word n (n-p)) : ℂ :=
  (factor I J)⁻¹ * weight (n-p) Iᶜ Jᶜ a

def measures (ν : Word n (n-p) → Measure (Cn n)) :
    CoordForm n (ComplexRestrictions Ω) :=
  fun I J => localVec ν (coeff p I J)

lemma measuresDegree (hp : p ≤ n) (ν : Word n (n-p) → Measure (Cn n)) :
    HasBidegree p p (measures (Ω := Ω) (p := p) ν) := by
  intro I J h
  by_contra e
  have hc : ¬ (Iᶜ.card = n-p ∧ Jᶜ.card = n-p) := by
    rw [card_compl,card_compl,Fintype.card_fin]
    have hi : I.card ≤ n := by simpa using card_le_univ I
    have hj : J.card ≤ n := by simpa using card_le_univ J
    omega
  apply h
  funext U
  simp [measures,localVec,coeff,weight,hc,scalarVec]
  exact sum_eq_zero fun _ _ => withDensityᵥ_zero

def complement (n : ℕ) : Idx n ≃ Idx n :=
  ⟨(fun I => Iᶜ),(fun I => Iᶜ),compl_compl,compl_compl⟩

lemma evalWedge {E F : Type} (b : E → F → ℂ) (α : CoordForm n E) (φ : CoordForm n F) :
    topEvaluation (wedgeWith b α φ) =
      ∑ I, ∑ J, factor Iᶜ Jᶜ * b (α Iᶜ Jᶜ) (φ I J) := by
  rw [topEval]
  simp only [wedgeWith,powerset_univ,smul_eq_mul,mul_sum]
  rw [← Equiv.sum_comp (complement n)]
  apply sum_congr rfl
  intro I _
  rw [← Equiv.sum_comp (complement n)]
  apply sum_congr rfl
  intro J _
  change _ * (sign Iᶜ Jᶜ * b (α Iᶜ Jᶜ) (φ (univ \ Iᶜ) (univ \ Jᶜ))) = _
  rw [← mul_assoc,← Finset.compl_eq_univ_sdiff,← Finset.compl_eq_univ_sdiff,compl_compl,compl_compl]
  rfl

def expansion (p : ℕ) (ν : Word n (n-p) → Measure (Cn n)) (f : FunctionForm n) : ℂ :=
  ∑ I, ∑ J, ∑ a, weight (n-p) I J a * ∫ z, f I J z ∂ν a

lemma expansionTest (hT : PositiveCurrent p T) {ν : Word n (n-p) → Measure (Cn n)}
    (h : ∀ a, ∀ f : SmoothTest Ω ℂ, action T f (prodForm a) = ∫ z, f z ∂ν a)
    (φ : TestForm Ω) :
    T φ = expansion p ν (fun I J => φ I J) := by
  have decomp : φ = ∑ I, ∑ J, constantTest (basisForm I J) (φ I J) := by
    funext K L
    simp [Finset.sum_apply,constantTest,basisForm,ite_smul,ite_and]
  conv => lhs; rw [decomp]
  unfold expansion
  simp only [map_sum]
  apply sum_congr rfl
  intro I _
  apply sum_congr rfl
  intro J _
  exact (weightEq hT I J (φ I J)).trans (sum_congr rfl fun a _ => by rw [h])

lemma expansionWedge {ν : Word n (n-p) → Measure (Cn n)} (hν : ∀ a, RadonOn Ω (ν a))
    (U : LocalOpen Ω) (φ : TestForm Ω) (u : Cn n → ℂ)
    (hf : ∀ I J a, Integrable (fun z => u z * φ I J z) (ν a))
    (hs : ∀ I J, tsupport (φ I J) ⊆ (U.val : Set _)) :
    expansion p ν (fun I J z => u z * φ I J z) =
      topEvaluation (wedgeWith
        (fun (v : ComplexRestrictions Ω) (f : SmoothTest Ω ℂ) =>
          complexIntegral (v U) (fun z => u z * f z)) (measures (p := p) ν) φ) := by
  rw [evalWedge,expansion]
  apply sum_congr rfl
  intro I _
  apply sum_congr rfl
  intro J _
  have hsub : Function.support (fun z => u z * φ I J z) ⊆ (U.val : Set _) := by
    intro z hz
    apply hs I J
    apply subset_tsupport
    exact fun e => hz (by simp [e])
  unfold measures
  rw [localIntegral hν _ U _ (hf I J) hsub,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [coeff,compl_compl,compl_compl,← mul_assoc,← mul_assoc,mul_inv_cancel₀ (factorNe _ _),one_mul]

lemma represents (hT : PositiveCurrent p T) {ν : Word n (n-p) → Measure (Cn n)}
    (hν : ∀ a, RadonOn Ω (ν a))
    (h : ∀ a, ∀ f : SmoothTest Ω ℂ, action T f (prodForm a) = ∫ z, f z ∂ν a) :
    RepresentsCurrent (measures (p := p) ν) T := by
  refine ⟨fun I J => localCompatible hν _,fun U φ hs => ?_⟩
  rw [expansionTest hT h]
  simpa only [one_mul] using expansionWedge (p := p) hν U φ (fun _ => 1)
    (fun I J a => by simpa using testIntegrable (hν a) (φ I J)) hs

def size (n p : ℕ) := 1 + ∑ I : Idx n, ∑ J : Idx n, ∑ a, ‖coeff p I J a‖

lemma coeffLe (I J : Idx n) (a : Word n (n-p)) : ‖coeff p I J a‖ ≤ size n p := by
  unfold size
  apply le_add_of_nonneg_of_le zero_le_one
  refine le_trans ?_ (single_le_sum (f := fun I : Idx n => ∑ J, ∑ a, ‖coeff p I J a‖)
    (fun _ _ => by positivity) (mem_univ I))
  refine le_trans ?_ (single_le_sum (f := fun J => ∑ a, ‖coeff p I J a‖)
    (fun _ _ => by positivity) (mem_univ J))
  exact single_le_sum (f := fun a => ‖coeff p I J a‖) (fun _ _ => norm_nonneg _) (mem_univ a)

theorem coefficientMass : Expected.coefficientMass := by
  intro n hn p hp
  have hs : 0 < size n p := by unfold size; positivity
  refine ⟨size n p * scale n (n-p),mul_pos hs (scalePos hn _),?_⟩
  intro Ω T hT
  choose ν hν h using wordMeasure hT
  refine ⟨sumTrace ν,measures (p := p) ν,traceOfWords hn ν hν h,represents hT hν h,
    measuresDegree hp ν,?_⟩
  intro I J E hE
  suffices hb : ∀ U : LocalOpen Ω, (measures (p := p) ν I J U).variation E ≤
      ENNReal.ofReal (size n p * scale n (n-p)) * sumTrace ν (E ∩ (U.val : Set _)) from
    ⟨iSup_le fun U => (hb U).trans (mul_le_mul_right (measure_mono Set.inter_subset_left) _),hb⟩
  intro U
  refine (localBound hν (coeff p I J) U E hE).trans ?_
  rw [ENNReal.ofReal_mul hs.le,mul_assoc,sumTraceApply hn,mul_sum]
  apply sum_le_sum
  intro a _
  rw [← ofReal_norm]
  gcongr
  exact coeffLe I J a

variable {u : Cn n → ℂ}
open Filter
open scoped Topology ContDiff

lemma borelMeasurable {μ : Measure (Cn n)} (hμ : RadonOn Ω μ) (hu : LocallyBoundedBorel Ω u) :
    AEStronglyMeasurable u μ := by
  rw [← hμ.1]
  exact (aemeasurable_restrict_of_measurable_subtype Ω.isOpen.measurableSet hu.1).aestronglyMeasurable

lemma borelLocal {μ : Measure (Cn n)} (hμ : RadonOn Ω μ) (hu : LocallyBoundedBorel Ω u) :
    LocallyIntegrableOn u Ω μ := by
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro K hs hK
  obtain ⟨C,hC⟩ := hu.2 K hK hs
  exact Measure.integrableOn_of_bounded (hμ.2 K hK hs).1.ne (borelMeasurable hμ hu)
    ((ae_restrict_mem hK.measurableSet).mono hC)

lemma borelInt {μ : Measure (Cn n)} (hμ : RadonOn Ω μ) (hu : LocallyBoundedBorel Ω u)
    (f : SmoothTest Ω ℂ) : Integrable (fun z => u z * f z) μ := by
  have hs : Function.support (fun z => u z * f z) ⊆ tsupport f := by
    intro z hz
    exact subset_tsupport _ (show f z ≠ 0 from fun e => hz (by simp [e]))
  rw [← integrableOn_iff_integrable_of_support_subset hs]
  obtain ⟨C,hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  exact ((borelLocal hμ hu).integrableOn_compact_subset f.tsupport_subset f.hasCompactSupport).mul_bdd
    f.continuous.aestronglyMeasurable (Eventually.of_forall hC)

def proj (I J : Idx n) : TestForm Ω →L[ℂ] SmoothTest Ω ℂ where
  toFun φ := φ I J
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply J).comp (continuous_apply I)

def product (p : ℕ) (ν : Word n (n-p) → Measure (Cn n)) (u : Cn n → ℂ) : Current Ω :=
  ∑ I : Idx n, ∑ J : Idx n, ∑ a, weight (n-p) I J a •
    (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) (ν a) u).comp (proj I J)

lemma productEval {ν : Word n (n-p) → Measure (Cn n)} (hν : ∀ a, RadonOn Ω (ν a))
    (hu : LocallyBoundedBorel Ω u) (φ : TestForm Ω) :
    product p ν u φ = expansion p ν (fun I J z => u z * φ I J z) := by
  simp only [product,expansion,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,smul_eq_mul]
  refine sum_congr rfl fun I _ => sum_congr rfl fun J _ => sum_congr rfl fun a _ => ?_
  rw [TestFunction.integralAgainstBilinCLM_eq_integral (borelLocal (hν a) hu)]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun z => mul_comm _ _

lemma productDegree (hp : p ≤ n) (ν : Word n (n-p) → Measure (Cn n)) (u : Cn n → ℂ) :
    CurrentDegree p p (product (Ω := Ω) p ν u) := by
  refine ⟨hp,hp,fun φ => ?_⟩
  simp only [product,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply]
  refine sum_congr rfl fun I _ => sum_congr rfl fun J _ => sum_congr rfl fun a _ => ?_
  by_cases h : I.card = n-p ∧ J.card = n-p
  · rw [show proj I J (typePart (n-p) (n-p) φ) = proj I J φ from ite_eq_left h]
  simp [weight,h]


lemma smoothSequence (μ : Measure (Cn n)) [IsFiniteMeasure μ] {f : Cn n → ℝ}
    (hf : Integrable f μ) :
    ∃ g : ℕ → Cn n → ℝ, (∀ k, ContDiff ℝ ∞ (g k)) ∧
      ∀ᵐ x ∂μ, Tendsto (fun k => g k x) atTop (𝓝 (f x)) := by
  have hf' := memLp_one_iff_integrable.mpr hf
  obtain ⟨v,hv,hl⟩ := mem_closure_iff_seq_limit.mp
    (Lp.dense_hasCompactSupport_contDiff (μ := μ) (F := ℝ) (p := 1) ENNReal.one_ne_top (hf'.toLp f))
  change ∀ k, ∃ g : Cn n → ℝ, ⇑(v k) =ᵐ[μ] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g at hv
  choose g hg _ hd using hv
  obtain ⟨s,_,hs⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  refine ⟨fun k => g (s k),fun k => hd _,?_⟩
  have ha : ∀ᵐ x ∂μ, ∀ k, v k x = g k x := ae_all_iff.mpr hg
  filter_upwards [ha,hs,hf'.coeFn_toLp] with x hx hx' he
  simp only [hx,he] at hx'
  exact hx'

lemma nonnegSequence (μ : Measure (Cn n)) [IsFiniteMeasure μ]
    (hu : AEStronglyMeasurable u μ) (M : ℝ)
    (hb : ∀ᵐ z ∂μ, ‖u z‖ ≤ M ∧ (u z).im = 0 ∧ 0 ≤ (u z).re) :
    ∃ (g : ℕ → Cn n → ℝ) (C : ℝ), (∀ k, ContDiff ℝ ∞ (g k)) ∧
      (∀ k x, 0 ≤ g k x) ∧ (∀ k x, ‖g k x‖ ≤ C) ∧
      ∀ᵐ x ∂μ, Tendsto (fun k => (g k x : ℂ)) atTop (𝓝 (u x)) := by
  let f := fun x => Real.sqrt (u x).re
  have hfm : AEStronglyMeasurable f μ :=
    (Real.continuous_sqrt.comp Complex.continuous_re).comp_aestronglyMeasurable hu
  have hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ Real.sqrt M := by
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((Complex.re_le_norm _).trans hx.1)
  obtain ⟨v,hd,hv⟩ := smoothSequence μ (show Integrable f μ from
    (integrable_const (Real.sqrt M)).mono' hfm hf)
  let χ : ContDiffBump (0 : ℝ) :=
    ⟨Real.sqrt M + 1, Real.sqrt M + 2,by positivity,by linarith⟩
  let b := fun t : ℝ => χ t * t ^ 2
  have db : ContDiff ℝ ∞ b := χ.contDiff.mul (contDiff_id.pow 2)
  have hbc : HasCompactSupport b := χ.hasCompactSupport.mul_right (f' := fun t => t ^ 2)
  obtain ⟨C,hC⟩ := hbc.exists_bound_of_continuous db.continuous
  refine ⟨fun k => b ∘ v k,C,fun k => db.comp (hd k),
    fun k x => mul_nonneg χ.nonneg (sq_nonneg _),fun _ _ => hC _,?_⟩
  filter_upwards [hb,hv,hf] with x hx hlim hfx
  have e : (b (f x) : ℂ) = u x := by
    have hc : χ (f x) = 1 := χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hfx.trans (le_add_of_nonneg_right zero_le_one))
    unfold b
    rw [hc,one_mul,Real.sq_sqrt hx.2.2]
    exact Complex.ext rfl hx.2.1.symm
  rw [← e]
  exact (Complex.continuous_ofReal.tendsto _).comp ((db.continuous.tendsto _).comp hlim)

lemma smoothPos (hT : PositiveCurrent p T) {ν : Word n (n-p) → Measure (Cn n)}
    (h : ∀ a, ∀ f : SmoothTest Ω ℂ, action T f (prodForm a) = ∫ z, f z ∂ν a)
    {φ : TestForm Ω} (hφ : StronglyPositiveTest (n-p) φ)
    (g : Cn n → ℝ) (hd : ContDiff ℝ ∞ g) (hg : ∀ z, 0 ≤ g z) :
    let w := expansion p ν (fun I J z => (g z : ℂ) * φ I J z)
    w.im = 0 ∧ 0 ≤ w.re := by
  have dg : ContDiff ℝ ∞ (fun z => (g z : ℂ)) := Complex.ofRealCLM.contDiff.comp hd
  let ψ : TestForm Ω := fun I J =>
    TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) dg (φ I J)
  have he (I J : Idx n) (z) : ψ I J z = (g z : ℂ) * φ I J z := mul_comm _ _
  have hψ : StronglyPositiveTest (n-p) ψ := by
    constructor
    · intro I J hn
      exact hφ.1 I J (fun e => hn (by simp [ψ,e]))
    intro z hz
    obtain ⟨r,c,a,hc,ha⟩ := hφ.2 z hz
    refine ⟨r,fun k => g z * c k,a,fun k => mul_nonneg (hg z) (hc k),?_⟩
    have eq : (fun I J => ψ I J z) = (g z : ℂ) • (fun I J => φ I J z) := by
      funext I J; exact he _ _ _
    rw [eq,ha,smul_sum]
    simp only [smul_smul,Complex.ofReal_mul]
  have hw := hT.2 ψ hψ
  rw [expansionTest hT h ψ] at hw
  have e : (fun I J => ⇑(ψ I J)) = (fun I J z => (g z : ℂ) * φ I J z) := by
    funext I J z; exact he _ _ _
  rw [e] at hw
  exact hw

lemma expansionLimit {ν : Word n (n-p) → Measure (Cn n)} (hν : ∀ a, RadonOn Ω (ν a))
    (hu : LocallyBoundedBorel Ω u) (hu' : ∀ z ∈ Ω, (u z).im = 0 ∧ 0 ≤ (u z).re)
    (φ : TestForm Ω) :
    ∃ g : ℕ → Cn n → ℝ, (∀ k, ContDiff ℝ ∞ (g k)) ∧ (∀ k z, 0 ≤ g k z) ∧
      Tendsto (fun k => expansion p ν (fun I J z => (g k z : ℂ) * φ I J z))
        atTop (𝓝 (expansion p ν (fun I J z => u z * φ I J z))) := by
  let K := ⋃ I, ⋃ J, tsupport (φ I J)
  have hK : IsCompact K := isCompact_iUnion fun I => isCompact_iUnion fun J =>
    (φ I J).hasCompactSupport
  have hk : K ⊆ Ω := Set.iUnion_subset fun I => Set.iUnion_subset fun J =>
    (φ I J).tsupport_subset
  obtain ⟨M,hM⟩ := hu.2 K hK hk
  let μ := (∑ a, ν a).restrict K
  have : IsFiniteMeasure μ := by
    constructor
    rw [show μ = (∑ a, ν a).restrict K from rfl,Measure.restrict_apply_univ,Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun a _ => ((hν a).2 K hK hk).1
  have hm : AEStronglyMeasurable u μ := by
    have he : AEMeasurable u ((∑ a, ν a).restrict Ω) :=
      aemeasurable_restrict_of_measurable_subtype Ω.isOpen.measurableSet hu.1
    exact he.aestronglyMeasurable.mono_measure (Measure.restrict_mono hk le_rfl)
  obtain ⟨g,C,hd,hg,hC,hl⟩ := nonnegSequence μ hm M
    ((ae_restrict_mem hK.measurableSet).mono fun x hx => ⟨hM x hx,hu' x (hk hx)⟩)
  refine ⟨g,hd,hg,?_⟩
  unfold expansion
  refine tendsto_finsetSum _ fun I _ => tendsto_finsetSum _ fun J _ =>
    tendsto_finsetSum _ fun a _ => tendsto_const_nhds.mul ?_
  apply tendsto_integral_of_dominated_convergence (fun z => C * ‖φ I J z‖)
  · intro k
    exact ((Complex.continuous_ofReal.comp (hd k).continuous).mul
      (φ I J).continuous).aestronglyMeasurable
  · exact (testIntegrable (hν a) (φ I J)).norm.const_mul _
  · intro k
    refine Eventually.of_forall fun z => ?_
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hC k z) (norm_nonneg _)
  have hle : (ν a).restrict K ≤ μ := Measure.restrict_mono (Set.Subset.refl _)
    (single_le_sum (f := ν) (fun _ _ => bot_le) (mem_univ a))
  have hl' := (ae_restrict_iff' hK.measurableSet).mp (ae_mono hle hl)
  filter_upwards [hl'] with z hz
  by_cases h : z ∈ K
  · exact (hz h).mul tendsto_const_nhds
  have he : φ I J z = 0 := image_eq_zero_of_notMem_tsupport
    (fun he => h (Set.mem_iUnion.mpr ⟨I,Set.mem_iUnion.mpr ⟨J,he⟩⟩))
  simp [he]

theorem borelMultiplication : Expected.borelMultiplication := by
  intro n _ Ω p T hT u hu
  choose ν hν h using wordMeasure hT
  have deg := productDegree (Ω := Ω) hT.1.1 ν u
  refine ⟨product p ν u,⟨hu,measures (p := p) ν,represents hT hν h,?_⟩,deg,?_⟩
  · intro U φ hs
    rw [productEval hν hu]
    exact expansionWedge hν U φ u (fun I J a => borelInt (hν a) hu _) hs
  intro hu'
  refine ⟨deg,fun φ hφ => ?_⟩
  rw [productEval hν hu]
  obtain ⟨g,hd,hg,hl⟩ := expansionLimit (p := p) hν hu hu' φ
  have hp (k) := smoothPos hT h hφ (g k) (hd k) (hg k)
  exact ⟨tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hl)
    (tendsto_const_nhds.congr (fun k => (hp k).1.symm)),
    ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hl)
      (Eventually.of_forall fun k => (hp k).2)⟩

end FourVolumes.AN05.CoefficientMass
