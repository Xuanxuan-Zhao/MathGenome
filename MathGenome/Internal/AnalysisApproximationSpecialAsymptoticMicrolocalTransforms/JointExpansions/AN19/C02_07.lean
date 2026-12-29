import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_07
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ClosedDuality
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_06
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus
noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate
namespace JointExpansions.AN19.PositiveSquare
open BundleCalculus
variable {n : ℕ} {A : SmoothAtlas n} {B : FrameBundle A 1} {m : ℝ}
def rootField (a : Field A 1 1) : Field A 1 1 :=
  fun i z _ _ => Real.sqrt (a i z 0 0).re

lemma root_symbol (hs : IsScalarBundle B) {a : Field A 1 1}
    (ha : Symbol B B m a)
    (hp : ∀ i x, x ∈ patch A i → ∀ ξ, ξ ≠ 0 → 0 < (a i (x,ξ) 0 0).re) :
    Symbol B B (m/2) (rootField a) := by
  constructor
  · intro i
    constructor
    · intro u v x hx ξ hξ r hr
      dsimp [rootField]
      have eq := (ha.1 i).1 0 0 x hx ξ hξ r hr
      dsimp only at eq
      rw [eq, Complex.smul_re, smul_eq_mul,
        Real.sqrt_mul (Real.rpow_nonneg hr.le m), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hr.le, show m * (1/2) = m/2 by ring,
        Complex.ofReal_mul]
    · intro u v
      apply Complex.ofRealCLM.contDiff.comp_contDiffOn
      apply ContDiffOn.sqrt (Complex.reCLM.contDiff.comp_contDiffOn ((ha.1 i).2 0 0))
      exact fun z hz => (hp i z.1 hz.1 z.2 hz.2).ne'
  · intro i j t ht ξ hξ
    have e := ha.2 i j t ht ξ hξ
    rw [hs i j t ht, Matrix.mul_one, Matrix.one_mul] at e ⊢
    ext u v
    change (Real.sqrt (a i _ 0 0).re : ℂ) = (Real.sqrt (a j _ 0 0).re : ℂ)
    rw [e]

lemma root_product (G : HermitianMetric B) (a : Field A 1 1)
    (i : A.Index) (x : E n) (hx : x ∈ patch A i) (ξ : E n)
    (hp : (a i (x,ξ) 0 0).im = 0 ∧ 0 < (a i (x,ξ) 0 0).re) :
    star G G i (rootField a i) (x,ξ) * rootField a i (x,ξ) = a i (x,ξ) := by
  have e := Matrix.nonsing_inv_mul (G.gram i x) (ClosedDuality.gram_unit G i x hx)
  have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) e
  simp only [Matrix.mul_apply,Fin.sum_univ_one,Matrix.one_apply_eq] at h
  ext u v
  have hu : u = 0 := Subsingleton.elim _ _
  have hv : v = 0 := Subsingleton.elim _ _
  subst u v
  simp only [BundleCalculus.star,Matrix.mul_apply,Fin.sum_univ_one,Matrix.conjTranspose_apply,
    rootField,Complex.star_def,Complex.conj_ofReal]
  rw [mul_right_comm _ _ (G.gram i x 0 0),h,one_mul,← Complex.ofReal_mul,
    Real.mul_self_sqrt hp.2.le]
  exact Complex.ext rfl hp.1.symm

def difference (P M : BundleKernel B B) : BundleKernel B B where
  val i j a b := P.val i j a b - M.val i j a b
  glue := by
    intro i j k l a b φ hφ
    obtain ⟨ψ,hψ,e⟩ := P.glue i j k l a b φ hφ
    obtain ⟨θ,hθ,f⟩ := M.glue i j k l a b φ hφ
    have he : θ = ψ := by
      funext c d
      exact TestFunction.ext fun z => congrFun ((hθ c d).trans (hψ c d).symm) z
    subst θ
    exact ⟨ψ,hψ,by simp only [sub_apply,e,f,Finset.sum_sub_distrib]⟩

lemma tested {U V : Opens (E n)} {W : Set (E n × E n)} (hw : IsOpen W)
    {k : E n × E n → ℂ} (hk : ContDiffOn ℝ ∞ k W)
    {φ : RectangleTest U V} (hφ : tsupport φ ⊆ W) :
    Integrable (fun z => k z * φ z) ((euclideanVolume n).prod (euclideanVolume n)) := by
  unfold euclideanVolume
  apply Continuous.integrable_of_hasCompactSupport
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases h : z ∈ tsupport φ
    · exact (hk.continuousOn.continuousAt (hw.mem_nhds (hφ h))).mul
        φ.contDiff.continuous.continuousAt
    · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds h] with w hw
      simp [image_eq_zero_of_notMem_tsupport hw]
  · exact φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right

lemma off {P M : BundleKernel B B} (hP : BundleSmoothOffDiagonal P)
    (hM : BundleSmoothOffDiagonal M) : BundleSmoothOffDiagonal (difference P M) := by
  intro i j a b W
  have hw : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem ((rectangle (patch A i) (patch A j)).isOpen.mem_nhds hz.1)
      ((ContinuousAt.ne_iff_eventually_ne
        (((A.chart i).continuousAt_symm hz.1.1).comp (continuous_fst.continuousAt (x := z)))
        (((A.chart j).continuousAt_symm hz.1.2).comp (continuous_snd.continuousAt (x := z)))).mp hz.2)
  obtain ⟨f,hf,ef⟩ := hP i j a b
  obtain ⟨g,hg,eg⟩ := hM i j a b
  refine ⟨f-g,hf.sub hg,fun φ hφ => ?_⟩
  simp only [difference,sub_apply,ef φ hφ,eg φ hφ,
    ← integral_sub (tested hw hf hφ) (tested hw hg hφ),Pi.sub_apply,sub_mul]

open private local_partials from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_01 in
lemma symbol_congr {U : Opens (E n)} {a b : Sym n} (ha : IsSymbol U m a)
    (eq : ∀ x ∈ U, ∀ ξ, b (x,ξ) = a (x,ξ)) : IsSymbol U m b := by
  refine ⟨ha.1,ha.2.1.congr (fun z hz => eq _ hz.1 _),?_⟩
  intro C hu hc α β
  obtain ⟨D,hD,h⟩ := ha.2.2 C hu hc α β
  refine ⟨D,hD,fun x hx ξ => ?_⟩
  have he : b =ᶠ[𝓝 (x,ξ)] a := by
    filter_upwards [continuous_fst.continuousAt (U.isOpen.mem_nhds (hu hx))] with z hz
    exact eq _ hz _
  unfold mixed
  rw [local_partials he]
  exact h x hx ξ

/-- Use a common frequency cutoff so the leading terms cancel even at zero. -/
lemma cancel {U : Opens (E n)} {a b : Sym n} {χ ψ : E n → ℂ} {p q : ℕ → Sym n}
    (ha : ClassicalExpansion U m a χ p) (hb : ClassicalExpansion U m b ψ q)
    (he : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → p 0 (x,ξ) = q 0 (x,ξ)) :
    IsSymbol U (m-1) (a-b) := by
  have hb' := C01_01.change_cutoff hb ha.2.1
  have h := ProperCalculus.symbol_sub (ha.2.2.2 1 Nat.one_pos)
    (hb'.2.2.2 1 Nat.one_pos) le_rfl le_rfl
  rw [Nat.cast_one] at h
  apply symbol_congr h
  intro x hx ξ
  by_cases hξ : ξ = 0
  · subst ξ
    simp [remainderSym,ha.2.1.2.1.self_of_nhds]
  · simp [remainderSym,he x hx ξ hξ]

lemma order_drop {U : Opens (E n)} {K L : Kernel U} (hk : IsClassicalPsi m K)
    (hl : IsClassicalPsi m L)
    (he : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → ∀ c d, Change.PrincipalAt K m x ξ c →
      Change.PrincipalAt L m x ξ d → c = d) :
    IsPsi (m-1) (K-L) := by
  apply Change.psi_of_left
  · obtain ⟨f,hf,ef⟩ := hk.1.1
    obtain ⟨g,hg,eg⟩ := hl.1.1
    have hw : IsOpen {z : E n × E n | z ∈ kernelDomain U ∧ z.1 ≠ z.2} :=
      (kernelDomain U).isOpen.inter (isOpen_ne_fun continuous_fst continuous_snd)
    refine ⟨f-g,hf.sub hg,fun φ hφ => ?_⟩
    rw [sub_apply,ef φ hφ,eg φ hφ]
    unfold kernelPairing
    erw [← integral_sub (tested hw hf hφ) (tested hw hg hφ)]
    simp only [Pi.sub_apply,sub_mul]
    rfl
  intro x hx
  obtain ⟨V,hxv,a,hka,χ,p,ha⟩ := hk.2 x hx
  obtain ⟨W,hxw,b,hlb,ψ,q,hb⟩ := hl.2 x hx
  have lower := cancel (Change.expansion_mono ha (inf_le_left (b := W)))
    (Change.expansion_mono hb (inf_le_right (a := V))) (by
      intro y hy ξ hξ
      have hv : V ≤ U := by obtain ⟨_,⟨hv,_⟩,_⟩ := hka; exact hv
      exact he y (hv hy.1) ξ hξ _ _
        ⟨V,a,p 0,hy.1,hka,⟨χ,p,ha,fun _ _ _ _ => rfl⟩,rfl⟩
        ⟨W,b,q 0,hy.2,hlb,⟨ψ,q,hb,fun _ _ _ _ => rfl⟩,rfl⟩)
  obtain ⟨D,⟨hd,ed⟩,hd',X,hX,sX⟩ := Change.left_mono hka (inf_le_left (b := W))
  obtain ⟨F,⟨hf,ef⟩,hf',Y,hY,sY⟩ := Change.left_mono hlb (inf_le_right (a := V))
  refine ⟨V ⊓ W,a-b,⟨hxv,hxw⟩,D-F,⟨hd,fun φ => ?_⟩,lower,X-Y,?_,?_⟩
  · rw [sub_apply,ed,ef,sub_apply]
  · exact AmplitudeReduction.kernel_sub (KernelLimit.leftAmplitude hd')
      (KernelLimit.leftAmplitude hf') hX hY
  · rw [show D-F-(X-Y) = (D-X)-(F-Y) by abel]
    exact ProperCalculus.smoothing_sub sX sY

lemma forget_classical {K : BundleKernel B B} (hk : IsClassicalBundlePsi m K) :
    IsBundlePsi m K :=
  ⟨hk.1, fun i a b => (hk.2 i a b).1⟩

theorem factorization_conditional
    (quant : BundleCalculus.Expected.quantize)
    (adj : BundleCalculus.Expected.adjoint)
    (comp : BundleCalculus.Expected.composition) : Expected.factorization := by
  rintro n A _ B hs G μ m P _ hP ⟨a,ha,hp⟩
  obtain ⟨Q,hq,cq,pq⟩ := quant B B (m/2) (rootField a)
    (root_symbol hs ha.1 (fun i x hx ξ hξ => (hp i x hx ξ hξ).2))
  have q : Proper (m/2) Q := ⟨hq,forget_classical cq⟩
  obtain ⟨T,ht,pt,_,ct⟩ := adj G G μ q
  obtain ⟨tc,ts⟩ := ct cq
  obtain ⟨⟨M,hm⟩,prod⟩ := comp pt q
  obtain ⟨mc,ms⟩ := (prod M hm).2.2 tc cq
  have pm := ms _ _ (ts _ pq) pq
  rw [add_halves] at mc pm
  refine ⟨Q,T,M,difference P M,q.2,ht,hm,⟨off hP.1 mc.1,?_⟩,fun i j u v => ?_⟩
  · intro i u v
    apply order_drop (hP.2 i u v) (mc.2 i u v)
    intro x hx ξ hξ c d hc hd
    rw [(ha.2 i x hx ξ hξ u v c).mp hc,(pm.2 i x hx ξ hξ u v d).mp hd]
    exact (congrArg (fun N : Matrix (Fin 1) (Fin 1) ℂ => N u v)
      (root_product G a i x hx ξ (hp i x hx ξ hξ))).symm
  · simp [difference]


lemma dual_unique {G : HermitianMetric B} {μ : PositiveDensity A} {i : A.Index}
    {v w w' : Tests A i 1} (h : DualTest G μ i v w) (h' : DualTest G μ i v w') :
    w = w' := by
  funext b
  apply TestFunction.ext
  intro x
  by_cases hx : x ∈ patch A i
  · rw [h x hx b,h' x hx b]
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx ((w b).tsupport_subset h)),
      image_eq_zero_of_notMem_tsupport (fun h => hx ((w' b).tsupport_subset h))]

lemma real_form [CompactSpace A.Base] (L : FiniteLocalization A)
    {G : HermitianMetric B} {μ : PositiveDensity A} {P : BundleKernel B B}
    (hP : IsAdjoint G G μ P P) {u : BundleSection B} (hu : SmoothSection u) :
    ∃ z, Form L G μ P u z ∧ z.im = 0 := by
  let v : (k : Fin L.count) → Tests A (L.idx k) 1 :=
    fun k a => CoordinateSobolev.localMul (L.cut k) _
      (ClosedDuality.chart_smooth hu (L.idx k) a)
  have ex (k : Fin L.count) : ∃ w, DualTest G μ (L.idx k) (v k) w := by
    obtain ⟨w,_,hw,_⟩ := hP (L.idx k) (L.idx k) (v k) (v k)
    exact ⟨w,hw⟩
  choose w hw using ex
  let F (i j : Fin L.count) := bundleKernelAction P (L.idx i) (L.idx j) (v j) (w i)
  refine ⟨∑ i, ∑ j, F i j,⟨v,w,fun _ _ _ _ => rfl,hw,rfl⟩,?_⟩
  have e : (∑ i, ∑ j, F i j) = conj (∑ i, ∑ j, F i j) := by
    simp only [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨a,b,ha,hb,h⟩ := hP (L.idx i) (L.idx j) (v j) (v i)
    rw [dual_unique ha (hw j),dual_unique hb (hw i)] at h
    exact h
  have he := congrArg Complex.im e
  rw [Complex.conj_im] at he
  linarith

/-- Each compact chart localization of the scalar function is a test. -/
def Covered (f : A.Base → ℂ) : Prop :=
  ∀ i (χ : TestSpace (patch A i)), ∃ v : TestSpace (patch A i),
    ∀ x, v x = χ x * f ((A.chart i).symm x)

lemma covered_sum {ι : Type} [Fintype ι] {f : ι → A.Base → ℂ}
    (h : ∀ k, Covered (A := A) (f k)) : Covered (A := A) (fun p => ∑ k, f k p) := by
  intro i χ
  choose v hv using fun k => h k i χ
  refine ⟨∑ k, v k,fun x => ?_⟩
  let ev : TestSpace (patch A i) →+ ℂ := ⟨⟨fun φ => φ x,rfl⟩,fun _ _ => rfl⟩
  rw [Finset.mul_sum]
  exact (map_sum ev _ _).trans (Finset.sum_congr rfl (fun k _ => hv k x))

lemma covered_lift (j : A.Index) (u : TestSpace (patch A j)) :
    Covered (A := A) (liftCut A j u) := by
  intro i χ
  let q := ClosedDuality.crossCut χ u
  refine ⟨⟨q,q.contDiff,q.hasCompactSupport,q.tsupport_subset.trans (fun _ h => h.1)⟩,?_⟩
  intro x
  change ClosedDuality.crossCut χ u x = _
  rw [ClosedDuality.cross_apply]
  by_cases hx : x ∈ patch A i
  · by_cases hy : (A.chart i).symm x ∈ (A.chart j).source
    · rw [Set.indicator_of_mem (show x ∈ overlap A j i from ⟨hx,hy⟩),liftCut,
        Set.indicator_of_mem hy]
      rfl
    · rw [Set.indicator_of_notMem (show x ∉ overlap A j i from fun h => hy h.2),
        liftCut,Set.indicator_of_notMem hy,mul_zero]
  · rw [Set.indicator_of_notMem (show x ∉ overlap A j i from fun h => hx h.1),
      image_eq_zero_of_notMem_tsupport (show x ∉ tsupport χ from fun h => hx (χ.tsupport_subset h)),
      zero_mul]

lemma component_lift (hs : IsScalarBundle B) (i j : A.Index) (u : Tests A j 1)
    (x : E n) (hx : x ∈ patch A i) :
    components B i j u x 0 = liftCut A j (u 0) ((A.chart i).symm x) := by
  unfold components liftCut
  by_cases hy : (A.chart i).symm x ∈ (A.chart j).source
  · have h : x ∈ overlap A j i := ⟨hx,hy⟩
    rw [Set.indicator_of_mem h,Set.indicator_of_mem hy,
      hs _ _ _ (ClosedDuality.transition_mem _ _ h),Matrix.one_mulVec]
    rfl
  · rw [Set.indicator_of_notMem (show x ∉ overlap A j i from fun h => hy h.2),
      Set.indicator_of_notMem hy]
    rfl

def Acts (Q : BundleKernel B B) (j : A.Index) (v : Tests A j 1) (f : A.Base → ℂ) : Prop :=
  ∀ i w, bundleKernelAction Q i j v w =
    testPairing (fun x => f ((A.chart i).symm x)) (w 0)

lemma test_eq {U : Opens (E n)} {f g : E n → ℂ} (v : TestSpace U)
    (h : ∀ x ∈ U, f x = g x) : testPairing f v = testPairing g v := by
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport v
  · rw [h x (v.tsupport_subset hx)]
  · simp [image_eq_zero_of_notMem_tsupport hx]

lemma acts_of_product (hs : IsScalarBundle B) {Q T M : BundleKernel B B}
    (hm : Product T Q M) (j : A.Index) (v : Tests A j 1) :
    ∃ f, Covered (A := A) f ∧ Acts Q j v f := by
  obtain ⟨N,s,u,hu⟩ := (hm j v).1
  refine ⟨fun p => ∑ k, liftCut A (s k) (u k 0) p,
    covered_sum (fun k => covered_lift (s k) (u k 0)),fun i w => ?_⟩
  rw [hu i w,Fin.sum_univ_one]
  exact test_eq _ fun x hx => Finset.sum_congr rfl fun k _ => component_lift hs _ _ _ x hx

/-- Replace the product witness by the fixed partition before taking adjoints. -/
lemma repartition (hs : IsScalarBundle B) {Q : BundleKernel B B}
    {j : A.Index} {v : Tests A j 1} {f : A.Base → ℂ} (h : Acts Q j v f)
    (L : FiniteLocalization A) {u : (k : Fin L.count) → Tests A (L.idx k) 1}
    (hu : ∀ k x, u k 0 x = L.cut k x * f ((A.chart (L.idx k)).symm x)) :
    Output Q j v L.count L.idx u := by
  intro i w
  rw [h i w,Fin.sum_univ_one]
  apply test_eq
  intro x hx
  let p := (A.chart i).symm x
  conv_lhs => rw [← one_mul (f p),← L.unity p,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [component_lift hs _ _ _ x hx]
  unfold liftCut
  by_cases hp : p ∈ (A.chart (L.idx k)).source
  · simp only [p] at hp ⊢
    rw [Set.indicator_of_mem hp,Set.indicator_of_mem hp,hu,(A.chart (L.idx k)).left_inv hp]
  · simp only [p] at hp ⊢
    rw [Set.indicator_of_notMem hp,Set.indicator_of_notMem hp,zero_mul]

lemma Covered.integrable {f : A.Base → ℂ} (hf : Covered (A := A) f)
    (i : A.Index) (w : TestSpace (patch A i)) :
    Integrable (fun x => f ((A.chart i).symm x) * w x) (euclideanVolume n) := by
  obtain ⟨v,hv⟩ := hf i w
  have eq : (fun x => f ((A.chart i).symm x) * w x) = ⇑v := by
    funext x
    rw [hv,mul_comm]
  rw [eq]
  unfold euclideanVolume
  exact v.contDiff.continuous.integrable_of_hasCompactSupport v.hasCompactSupport

lemma point_positive (G : HermitianMetric B) (μ : PositiveDensity A)
    (i : A.Index) (x : E n) (hx : x ∈ patch A i) (z c : ℂ)
    (hc : c.im = 0 ∧ 0 ≤ c.re) :
    0 ≤ (z * ((μ.weight i x : ℂ) * conj (G.gram i x 0 0 * (c * z)))).re := by
  have h : 0 ≤ (conj z * (G.gram i x 0 0 * z)).re := by
    by_cases hz : z = 0
    · simp [hz]
    have hp := G.positive i x hx (fun _ => z) (fun h => hz (congrFun h 0))
    simpa [fiberPair,Matrix.mulVec,dotProduct] using hp.le
  have eq : z * ((μ.weight i x : ℂ) * conj (G.gram i x 0 0 * (c * z))) =
      (μ.weight i x : ℂ) * conj c * conj (conj z * (G.gram i x 0 0 * z)) := by
    simp only [map_mul,starRingEnd_self_apply]
    ring
  rw [eq]
  rw [Complex.mul_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    Complex.conj_re,Complex.conj_im,hc.1,neg_zero,mul_zero,zero_mul,sub_zero,add_zero,
    mul_zero,zero_mul,sub_zero,Complex.conj_re]
  exact mul_nonneg (mul_nonneg (μ.positive i x hx).le hc.2) h

lemma local_square {N : ℕ} (L : FiniteLocalization A) (k : Fin L.count)
    {G : HermitianMetric B} {μ : PositiveDensity A}
    {f : Fin N → A.Base → ℂ} (hf : ∀ j, Covered (A := A) (f j))
    (u w : Fin N → Tests A (L.idx k) 1)
    (hu : ∀ j x, u j 0 x = L.cut k x * f j ((A.chart (L.idx k)).symm x))
    (hw : ∀ j, DualTest G μ (L.idx k) (u j) (w j)) :
    0 ≤ (∑ i, ∑ j, testPairing (fun x => f i ((A.chart (L.idx k)).symm x)) (w j 0)).re := by
  let p := (A.chart (L.idx k)).symm
  let d (i j : Fin N) (x : E n) := f i (p x) * w j 0 x
  have hi (i j : Fin N) : Integrable (d i j) (euclideanVolume n) :=
    (hf i).integrable _ _
  have hi' (i : Fin N) : Integrable (fun x => ∑ j, d i j x) (euclideanVolume n) :=
    integrable_finsetSum _ fun j _ => hi i j
  change 0 ≤ (∑ i, ∑ j, ∫ x, d i j x ∂euclideanVolume n).re
  simp_rw [← integral_finsetSum _ (fun j _ => hi _ j)]
  rw [← integral_finsetSum _ (fun i _ => hi' i)]
  have hall : Integrable (fun x => ∑ i, ∑ j, d i j x) (euclideanVolume n) :=
    integrable_finsetSum _ fun i _ => hi' i
  rw [← Complex.reCLM_apply,← Complex.reCLM.integral_comp_comm hall]
  apply integral_nonneg
  intro x
  by_cases hx : x ∈ patch A (L.idx k)
  · have e (j : Fin N) : w j 0 x = (μ.weight (L.idx k) x : ℂ) *
        conj (G.gram (L.idx k) x 0 0 * (L.cut k x * f j (p x))) := by
      rw [hw j x hx 0]
      simp [Matrix.mulVec,dotProduct,hu,p]
    simp only [d,e,← Finset.mul_sum,← Finset.sum_mul,← map_sum]
    exact point_positive G μ _ x hx _ _ (L.nonneg k x)
  · have e (j : Fin N) : w j 0 x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx ((w j 0).tsupport_subset h)
    simp [d,e]

lemma square_nonneg (hs : IsScalarBundle B) (L : FiniteLocalization A)
    {G : HermitianMetric B} {μ : PositiveDensity A} {Q T M : BundleKernel B B}
    (ht : IsAdjoint G G μ Q T) (hm : Product T Q M)
    (v w : (i : Fin L.count) → Tests A (L.idx i) 1)
    (hw : ∀ i, DualTest G μ (L.idx i) (v i) (w i)) :
    0 ≤ (∑ i, ∑ j, bundleKernelAction M (L.idx i) (L.idx j) (v j) (w i)).re := by
  choose f hf ha using fun j => acts_of_product hs hm (L.idx j) (v j)
  choose a ea using fun j k => hf j (L.idx k) (L.cut k)
  let u (j k : Fin L.count) : Tests A (L.idx k) 1 := fun _ => a j k
  have hd (j k : Fin L.count) : ∃ b, DualTest G μ (L.idx k) (u j k) b := by
    obtain ⟨_,b,_,hb,_⟩ := ht (L.idx k) (L.idx j) (v j) (u j k)
    exact ⟨b,hb⟩
  choose b hb using hd
  let t (i j k : Fin L.count) :=
    testPairing (fun x => f i ((A.chart (L.idx k)).symm x)) (b j k 0)
  have e (i j : Fin L.count) :
      bundleKernelAction M (L.idx i) (L.idx j) (v j) (w i) = ∑ k, conj (t i j k) := by
    rw [(hm (L.idx j) (v j)).2 L.count L.idx (u j) (repartition hs (ha j) L (ea j))]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨c,d,hc,hd',eq⟩ := ht (L.idx k) (L.idx i) (v i) (u j k)
    rw [dual_unique hc (hw i),dual_unique hd' (hb j k),ha i] at eq
    simpa [t] using (congrArg (starRingEnd ℂ) eq).symm
  simp_rw [e]
  have swap (i : Fin L.count) : ∑ j, ∑ k, conj (t i j k) = ∑ k, ∑ j, conj (t i j k) :=
    Finset.sum_comm
  simp_rw [swap]
  rw [Finset.sum_comm,Complex.re_sum]
  apply Finset.sum_nonneg
  intro k _
  simp only [← map_sum,Complex.conj_re]
  exact local_square L k hf (fun j => u j k) (fun j => b j k) (fun j => ea j k) (fun j => hb j k)


open SobolevCore CoordinateSobolev
open private J norm_formula ae_J from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevDensity
open private norm_rep from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.LocalMapping
open private pos from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore

variable {s : ℝ} {U : Opens (E n)}
abbrev GlobalTest (n : ℕ) := TestSpace (⊤ : Opens (E n))

def asGlobal (u : TestSpace U) : GlobalTest n :=
  ⟨u,u.contDiff,u.hasCompactSupport,Set.subset_univ _⟩

def sch (u : TestSpace U) : SchwartzTests n :=
  u.hasCompactSupport.toSchwartzMap u.contDiff

lemma sch_norm (f : SchwartzTests n) (u : SobolevSpace n s)
    (hu : ∀ ψ, u.val ψ = testPairing f ψ) :
    sobolevNorm u = factor n * ‖J s f‖ := by
  obtain ⟨v,hv,hf⟩ := SobolevDensity.inclusion n s f
  have eq : v = u.val := by
    ext ψ
    exact (hv ψ).trans (hu ψ).symm
  rw [eq] at hf
  exact (norm_rep u hf).trans (norm_formula s _ _ (ae_J s f))

/-- Weighted mapping at order 2s and Fourier duality give the bilinear estimate. -/
lemma op_bound (s : ℝ) {a : Sym n} (ha : IsSymbol Set.univ (s+s) a)
    {K : Set (E n)} (hk : IsCompact K) (hs : ∀ x ∉ K, ∀ ξ, a (x,ξ) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : GlobalTest n) (v : SchwartzTests n),
      ‖testPairing (Op a u) (conjugate v)‖ ≤ C * ‖J s (sch u)‖ * ‖J s v‖ := by
  obtain ⟨N,C,hC,h⟩ := WeightedMapping.mapping n s (s+s) K hk
  obtain ⟨D,hD,bd⟩ := C01_02.finite_bounds (ha.2.2 K (Set.subset_univ _) hk) N
  obtain ⟨T,_,_,hb,he⟩ := h 0 a ha (fun x ξ hx => hs x (by simpa using hx) ξ)
  let t := ((2 * (Real.pi : ℂ)) ^ n)⁻¹
  refine ⟨‖t‖ * (C * D),by positivity,fun u v => ?_⟩
  obtain ⟨u',hu,hu'⟩ := SobolevDensity.inclusion n s (sch u)
  let w : SobolevSpace n s := ⟨u',_,hu'⟩
  have hc : HasCompactSupport (Op a u) := by
    apply HasCompactSupport.of_support_subset_isCompact hk
    intro x hx
    by_contra hnot
    apply hx
    simp [Op,inverseFourier,hs x hnot]
  let g := hc.toSchwartzMap (ProperAction.smooth_op ha u)
  have bound := hb D hD (by simpa using bd) w
  rw [sch_norm g _ (fun ψ => (he u w hu ψ).2),sch_norm (sch u) w hu,
    show s-(s+s) = -s by ring,mul_left_comm (C*D)] at bound
  have b := (mul_le_mul_iff_right₀ (pos n)).mp bound
  change ‖testPairing g (conjugate v)‖ ≤ _
  rw [dualPair,norm_mul]
  exact (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left b (norm_nonneg _))) (norm_nonneg _)).trans (by
      unfold t
      exact le_of_eq (by ring))

def times (χ : TestSpace U) (v : GlobalTest n) : TestSpace U :=
  P102.U4.coefficientTestProduct ⟨v,v.contDiff.contDiffOn⟩ χ

lemma rectangle_bound {K : Kernel U} (hk : IsPsi (s+s) K) (χ ψ : TestSpace U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : GlobalTest n,
      ‖kernelAction K (times ψ u) (times χ (conjugateCut v))‖ ≤
        C * ‖J s (sch u)‖ * ‖J s (sch v)‖ := by
  obtain ⟨p,M,hp,hm,e⟩ := ProperAction.local_rectangle hk χ ψ
  obtain ⟨a,ha,hs,h⟩ := ProperAction.localized_amplitude hp hm χ ψ
  obtain ⟨C,hC,b⟩ := op_bound s ha χ.hasCompactSupport hs
  refine ⟨C,hC,fun u v => ?_⟩
  unfold times
  rw [(e u (conjugateCut v)).1,h]
  exact b u (sch v)

/-- Bound an arbitrary chart localization by the norm for the chosen finite partition. -/
lemma local_norm [CompactSpace A.Base] (s : ℝ) (B : FrameBundle A 1)
    (L : FiniteLocalization A) (i : A.Index) (χ : TestSpace (patch A i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : BundleSection B), SmoothSection u →
      ∀ v : ClosedSobolev B s, RepresentsSection u v.val →
      ∀ f : GlobalTest n, (∀ x, f x = χ x * chartValue u i x 0) →
        ‖J s (sch f)‖ ≤ C * closedSobolevNorm L v := by
  let T : ClosedDuality.Ambient L 1 →L[ℝ] Hilbert n :=
    { toFun := ClosedDuality.reconstruct L s B 0 χ
      map_add' := by intro x y; simp [ClosedDuality.reconstruct,smul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp [ClosedDuality.reconstruct,smul_comm (factor n)⁻¹ c,Finset.smul_sum]
      cont := ClosedDuality.reconstruct_cont L s B 0 χ }
  refine ⟨‖T‖,norm_nonneg _,fun u hu v hv f hf => ?_⟩
  obtain ⟨g,hg,e⟩ := ClosedDuality.smooth_raw hu hv 0 χ
  have eq : sch f = g := by
    ext x
    exact (hf x).trans (hg x).symm
  rw [eq,← e,← ClosedDuality.reconstruct_coords L v 0 χ,← ClosedDuality.norm L v]
  exact T.le_opNorm _


abbrev SmoothInput (B : FrameBundle A 1) := {u : BundleSection B // SmoothSection u}

def piece (u : SmoothInput B) (i : A.Index) (χ : TestSpace (patch A i)) :
    TestSpace (patch A i) := localMul χ _ (ClosedDuality.chart_smooth u.property i 0)

lemma piece_apply (u : SmoothInput B) (i : A.Index) (χ : TestSpace (patch A i)) (x : E n) :
    piece u i χ x = χ x * chartValue u.val i x 0 := rfl

lemma piece_supp (u : SmoothInput B) (i : A.Index) (χ : TestSpace (patch A i)) :
    tsupport (piece u i χ) ⊆ tsupport χ := tsupport_mul_subset_left

def blockForm (R : BundleKernel B B) (i j : A.Index)
    (χ : TestSpace (patch A i)) (ψ : TestSpace (patch A j)) (u : SmoothInput B) :=
  R.val i j 0 0 (productTest (conjugateCut (piece u i χ)) (piece u j ψ))

def Controlled [CompactSpace A.Base] (L : FiniteLocalization A) (s : ℝ)
    (F : SmoothInput B → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SmoothInput B, ∀ v : ClosedSobolev B s,
    RepresentsSection u.val v.val → ‖F u‖ ≤ C * closedSobolevNorm L v ^ 2

lemma control [CompactSpace A.Base] (L : FiniteLocalization A) {K : Kernel U}
    (hk : IsPsi (s+s) K) (i j : A.Index)
    (χ : TestSpace (patch A i)) (ψ : TestSpace (patch A j))
    (α β : TestSpace U) (F : SmoothInput B → ℂ)
    (he : ∀ u, F u = kernelAction K (times β (asGlobal (piece u j ψ)))
      (times α (conjugateCut (asGlobal (piece u i χ))))) : Controlled L s F := by
  obtain ⟨C,hC,h⟩ := rectangle_bound hk α β
  obtain ⟨D,hD,d⟩ := local_norm s B L j ψ
  obtain ⟨E',hE,e⟩ := local_norm s B L i χ
  refine ⟨C*D*E',by positivity,fun u v hv => ?_⟩
  rw [he]
  have a := d u.val u.property v hv (asGlobal (piece u j ψ)) (fun _ => rfl)
  have b := e u.val u.property v hv (asGlobal (piece u i χ)) (fun _ => rfl)
  exact (h _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_left a hC) b (norm_nonneg _)
    (mul_nonneg hC ((norm_nonneg _).trans a))).trans (le_of_eq (by ring)))

lemma times_piece (u : SmoothInput B) (i : A.Index) (χ : TestSpace (patch A i))
    {α : TestSpace U} (h : ∀ x ∈ tsupport χ, α x = 1) (x : E n) :
    times α (asGlobal (piece u i χ)) x = piece u i χ x ∧
    times α (conjugateCut (asGlobal (piece u i χ))) x = conjugateCut (piece u i χ) x := by
  change piece u i χ x * α x = _ ∧ conj (piece u i χ x) * α x = conj (piece u i χ x)
  by_cases hx : x ∈ tsupport χ
  · simp [h x hx]
  · simp [piece_apply,image_eq_zero_of_notMem_tsupport hx]

lemma diagonal_bound [CompactSpace A.Base] (L : FiniteLocalization A)
    {R : BundleKernel B B} (hr : IsBundlePsi (s+s) R)
    (i : A.Index) (χ ψ : TestSpace (patch A i)) :
    Controlled L s (blockForm R i i χ ψ) := by
  apply control L (hr.2 i 0 0) i i χ ψ (ClosedDuality.larger χ) (ClosedDuality.larger ψ)
  intro u
  apply congrArg (R.val i i 0 0)
  apply TestFunction.ext
  intro z
  exact congrArg₂ (· * ·) (times_piece u i χ (ClosedDuality.larger_eq χ) z.1).2.symm
    (times_piece u i ψ (ClosedDuality.larger_eq ψ) z.2).1.symm

lemma product_supp (u : SmoothInput B) (i j : A.Index)
    (χ : TestSpace (patch A i)) (ψ : TestSpace (patch A j)) :
    tsupport (productTest (conjugateCut (piece u i χ)) (piece u j ψ)) ⊆
      tsupport χ ×ˢ tsupport ψ := by
  apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
  intro z hz
  change conj (piece u i χ z.1) * piece u j ψ z.2 ≠ 0 at hz
  exact ⟨piece_supp u i χ (subset_tsupport _ (fun e => hz (by simp [e]))),
    piece_supp u j ψ (subset_tsupport _ (right_ne_zero_of_mul hz))⟩

lemma extend_smooth {W D : Set (E n × E n)} (hw : IsOpen W) (hd : IsCompact D)
    (h : D ⊆ W) {f : E n × E n → ℂ} (hf : ContDiffOn ℝ ∞ f W) :
    ∃ g, ContDiff ℝ ∞ g ∧ Set.EqOn g f D := by
  obtain ⟨S,hs,hds,hsw⟩ := exists_compact_between hd hw h
  obtain ⟨b,hb,_,he,hb1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hd.isClosed hds
  refine ⟨fun z => (b z : ℂ) * f z,?_,fun z hz => by simp [(hb1 z).mp hz]⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ S
  · exact (Complex.ofRealCLM.contDiff.comp hb).contDiffAt.mul
      (hf.contDiffAt (hw.mem_nhds (hsw hz)))
  apply contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq
  filter_upwards [hs.isClosed.isOpen_compl.mem_nhds hz] with y hy
  have e : y ∉ Function.support b := by rw [he]; exact fun h => hy (interior_subset h)
  simp [not_not.mp (show ¬ b y ≠ 0 from e)]

lemma separate_bound [CompactSpace A.Base] (L : FiniteLocalization A)
    {R : BundleKernel B B} (hr : IsBundlePsi (s+s) R)
    (i j : A.Index) (χ : TestSpace (patch A i)) (ψ : TestSpace (patch A j))
    (h : ∀ x ∈ tsupport χ, ∀ y ∈ tsupport ψ, (A.chart i).symm x ≠ (A.chart j).symm y) :
    Controlled L s (blockForm R i j χ ψ) := by
  let W := {z : E n × E n | z ∈ rectangle (patch A i) (patch A j) ∧
      (A.chart i).symm z.1 ≠ (A.chart j).symm z.2}
  have hw : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem ((rectangle (patch A i) (patch A j)).isOpen.mem_nhds hz.1)
      ((ContinuousAt.ne_iff_eventually_ne
        (((A.chart i).continuousAt_symm hz.1.1).comp (continuous_fst.continuousAt (x := z)))
        (((A.chart j).continuousAt_symm hz.1.2).comp (continuous_snd.continuousAt (x := z)))).mp hz.2)
  have sub : tsupport χ ×ˢ tsupport ψ ⊆ W := fun z hz =>
    ⟨⟨χ.tsupport_subset hz.1,ψ.tsupport_subset hz.2⟩,h _ hz.1 _ hz.2⟩
  obtain ⟨f,hf,ef⟩ := hr.1 i j 0 0
  obtain ⟨g,hg,eg⟩ := extend_smooth hw (χ.hasCompactSupport.prod ψ.hasCompactSupport) sub hf
  let K := ProperCalculus.smoothKernel (⊤ : Opens (E n)) g
  have hk : IsSmoothingKernel K :=
    ⟨g,hg.contDiffOn,ProperCalculus.smoothKernel_apply hg.contDiffOn⟩
  apply control L (ProperCalculus.psi_of_smooth hk (s+s)) i j χ ψ
    (asGlobal (ClosedDuality.larger χ)) (asGlobal (ClosedDuality.larger ψ))
  intro u
  unfold blockForm kernelAction
  have hs := product_supp u i j χ ψ
  have ek : ∀ φ, K φ = kernelPairing g φ := ProperCalculus.smoothKernel_apply hg.contDiffOn
  rw [ef _ (hs.trans sub),ek]
  unfold kernelPairing
  apply integral_congr_ae
  filter_upwards with z
  have e := (times_piece (α := asGlobal (ClosedDuality.larger χ)) u i χ
    (ClosedDuality.larger_eq χ) z.1).2
  have d := (times_piece (α := asGlobal (ClosedDuality.larger ψ)) u j ψ
    (ClosedDuality.larger_eq ψ) z.2).1
  let φ := productTest (conjugateCut (piece u i χ)) (piece u j ψ)
  have eq : kernelTensor (times (asGlobal (ClosedDuality.larger χ))
      (conjugateCut (asGlobal (piece u i χ))))
      (times (asGlobal (ClosedDuality.larger ψ)) (asGlobal (piece u j ψ))) z = φ z :=
    congrArg₂ (· * ·) e d
  rw [eq]
  change f z * φ z = g z * φ z
  by_cases hz : z ∈ tsupport φ
  · rw [eg (hs hz)]
  · simp [image_eq_zero_of_notMem_tsupport hz]


def intersectCut {i j : A.Index} (χ : TestSpace (patch A i)) (ψ : TestSpace (patch A j)) :
    TestSpace (patch A i) :=
  let q := ClosedDuality.crossCut χ ψ
  ⟨q,q.contDiff,q.hasCompactSupport,q.tsupport_subset.trans (fun _ h => h.1)⟩

lemma inter_supp {i j : A.Index} (χ : TestSpace (patch A i)) (ψ : TestSpace (patch A j)) :
    tsupport (intersectCut χ ψ) ⊆ overlap A j i :=
  (ClosedDuality.crossCut χ ψ).tsupport_subset

lemma far_supp {i j : A.Index} (χ α : TestSpace (patch A i)) (ψ : TestSpace (patch A j))
    (hα : ∀ x ∈ tsupport χ, ∀ᶠ y in 𝓝 x, α y = 1) :
    ∀ x ∈ tsupport χ, ∀ y ∈ tsupport (ψ - intersectCut ψ α),
      (A.chart i).symm x ≠ (A.chart j).symm y := by
  intro x hx y hy he
  have hi := χ.tsupport_subset hx
  have hj := (ψ - intersectCut ψ α).tsupport_subset hy
  have ho : y ∈ overlap A i j := ⟨hj,show (A.chart j).symm y ∈ (A.chart i).source by rw [← he]; exact (A.chart i).map_target hi⟩
  have ht : transition A i j y = x := by
    unfold transition
    rw [← he,(A.chart i).right_inv hi]
  have hc : Tendsto (transition A i j) (𝓝 y) (𝓝 x) := by
    rw [← ht]
    exact (A.smooth i j).continuousOn.continuousAt
      ((ClosedDuality.domain A i j).isOpen.mem_nhds ho)
  have hz : ∀ᶠ z in 𝓝 y, (ψ - intersectCut ψ α) z = 0 := by
    filter_upwards [hc.eventually (hα x hx),
      (ClosedDuality.domain A i j).isOpen.mem_nhds ho] with z hz h
    change ψ z - ClosedDuality.crossCut ψ α z = 0
    rw [ClosedDuality.cross_apply,Set.indicator_of_mem (show z ∈ overlap A i j from h),
      hz,mul_one,sub_self]
  obtain ⟨z,hz',hne⟩ := (mem_closure_iff_nhds.mp hy) _ hz
  exact hne hz'

lemma move_piece (hs : IsScalarBundle B) (u : SmoothInput B)
    (i j : A.Index) (α : TestSpace (patch A i)) (ψ : TestSpace (patch A j))
    (y : E n) (hy : y ∈ overlap A j i) :
    piece u j (intersectCut ψ α) (transition A j i y) =
      piece u i (intersectCut α ψ) y := by
  have ht := ClosedDuality.transition_mem j i hy
  have eq : chartValue u.val j (transition A j i y) = chartValue u.val i y := by
    unfold chartValue
    rw [dite_eq_left (show transition A j i y ∈ patch A j from ht.1),
      dite_eq_left (show y ∈ patch A i from hy.1)]
    have e := u.val.glue j i ⟨y,hy.1⟩ ⟨transition A j i y,ht.1⟩ ((A.chart j).left_inv hy.2)
    rw [hs j i y hy,Matrix.one_mulVec] at e
    exact e
  rw [piece_apply,piece_apply,eq]
  change ClosedDuality.crossCut ψ α _ * _ = ClosedDuality.crossCut α ψ _ * _
  rw [ClosedDuality.cross_apply,ClosedDuality.cross_apply,
    Set.indicator_of_mem ht,Set.indicator_of_mem hy,ClosedDuality.transition_inv _ _ _ hy,
    mul_comm (ψ _)]

lemma near_eq (hs : IsScalarBundle B) (μ : PositiveDensity A)
    (R : BundleKernel B B) (i j : A.Index)
    (χ α : TestSpace (patch A i)) (ψ : TestSpace (patch A j)) (u : SmoothInput B) :
    blockForm R i j χ (intersectCut ψ α) u = blockForm R i i χ (intersectCut α ψ) u := by
  let φ := productTest (conjugateCut (piece u i χ)) (piece u j (intersectCut ψ α))
  let θ := productTest (conjugateCut (piece u i χ)) (piece u i (intersectCut α ψ))
  have self : (patch A i : Set _) ⊆ overlap A i i :=
    fun _ hx => ⟨hx,(A.chart i).map_target hx⟩
  have sub : tsupport φ ⊆ overlap A i i ×ˢ overlap A i j :=
    (product_supp u i j χ _).trans
      (Set.prod_mono (χ.tsupport_subset.trans self) (inter_supp ψ α))
  obtain ⟨ρ,hρ,e⟩ := R.glue i j i i 0 0 φ sub
  have eq : ρ 0 0 = θ := by
    apply TestFunction.ext
    rintro ⟨x,y⟩
    rw [show ρ 0 0 (x,y) = _ from congrFun (hρ 0 0) (x,y)]
    by_cases h : (x,y) ∈ overlap A i i ×ˢ overlap A j i
    · have hx : x ∈ overlap A i i := h.1
      have hy : y ∈ overlap A j i := h.2
      have ht : transition A i i x = x := (A.chart i).right_inv hx.1
      have hj := μ.glue i i x hx
      rw [ht] at hj
      have hd : absJacobian (transition A i i) x = 1 :=
        mul_left_cancel₀ (μ.positive i x hx.1).ne' (hj.symm.trans (mul_one _).symm)
      rw [Set.indicator_of_mem h]
      simp only [ht,hd,hs i i x hx,hs i j _ (ClosedDuality.transition_mem j i hy),
        Matrix.one_apply_eq,Complex.ofReal_one,one_mul,mul_one]
      exact congrArg (fun c => conjugateCut (piece u i χ) x * c) (move_piece hs u i j α ψ y hy)
    · rw [Set.indicator_of_notMem h]
      symm
      apply image_eq_zero_of_notMem_tsupport
      exact fun hz => h ((Set.prod_mono (χ.tsupport_subset.trans self)
        (inter_supp α ψ)) (product_supp u i i χ _ hz))
  rw [Fin.sum_univ_one,Fin.sum_univ_one,eq] at e
  exact e

/-- Split the input along the output chart. Transport the near part and use smoothness for the separated part. -/
lemma block_bound [CompactSpace A.Base] (hs : IsScalarBundle B) (μ : PositiveDensity A)
    (L : FiniteLocalization A) {R : BundleKernel B B} (hr : IsBundlePsi (s+s) R)
    (i j : A.Index) (χ : TestSpace (patch A i)) (ψ : TestSpace (patch A j)) :
    Controlled L s (blockForm R i j χ ψ) := by
  obtain ⟨α,hα⟩ := ProperAction.compact_cutoff χ.hasCompactSupport χ.tsupport_subset
  obtain ⟨C,hC,c⟩ := diagonal_bound L hr i χ (intersectCut α ψ)
  obtain ⟨D,hD,d⟩ := separate_bound L hr i j χ _ (far_supp χ α ψ hα)
  refine ⟨C+D,add_nonneg hC hD,fun u v hv => ?_⟩
  have e : blockForm R i j χ ψ u = blockForm R i j χ (intersectCut ψ α) u +
      blockForm R i j χ (ψ - intersectCut ψ α) u := by
    unfold blockForm
    rw [← map_add]
    apply congrArg (R.val i j 0 0)
    apply TestFunction.ext
    intro z
    let a := conjugateCut (piece u i χ) z.1
    let b := chartValue u.val j z.2 0
    let q := intersectCut ψ α
    change a * (ψ z.2 * b) = a * (q z.2 * b) + a * ((ψ z.2 - q z.2) * b)
    ring
  rw [e,near_eq hs μ,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (c u v hv) (d u v hv))


lemma controlled_sum [CompactSpace A.Base] {L : FiniteLocalization A}
    {ι : Type} [Fintype ι] {F : ι → SmoothInput B → ℂ}
    (h : ∀ i, Controlled L s (F i)) : Controlled L s (fun u => ∑ i, F i u) := by
  unfold Controlled at *
  choose C hc he using h
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hc i),fun u v hv => ?_⟩
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => he i u v hv)

lemma test_ext {v w : TestSpace U} (he : ∀ x ∈ U, v x = w x) : v = w := by
  apply TestFunction.ext
  intro x
  by_cases hx : x ∈ U
  · exact he x hx
  · rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport v from fun h => hx (v.tsupport_subset h)),
      image_eq_zero_of_notMem_tsupport (show x ∉ tsupport w from fun h => hx (w.tsupport_subset h))]

def remainderForm (L : FiniteLocalization A) (G : HermitianMetric B) (μ : PositiveDensity A)
    (R : BundleKernel B B) (u : SmoothInput B) :=
  ∑ i, ∑ j, blockForm R (L.idx i) (L.idx j) (ClosedDuality.metricCut G μ (L.cut i) 0 0)
    (L.cut j) u

lemma remainder_bound [CompactSpace A.Base] (hs : IsScalarBundle B) (L : FiniteLocalization A)
    (G : HermitianMetric B) (μ : PositiveDensity A)
    {R : BundleKernel B B} (hr : IsBundlePsi (s+s) R) :
    Controlled L s (remainderForm L G μ R) :=
  controlled_sum fun i => controlled_sum fun j =>
    block_bound hs μ L hr (L.idx i) (L.idx j)
      (ClosedDuality.metricCut G μ (L.cut i) 0 0) (L.cut j)

lemma compare_form (hs : IsScalarBundle B) (L : FiniteLocalization A)
    {G : HermitianMetric B} {μ : PositiveDensity A}
    {P Q T M R : BundleKernel B B} (ht : IsAdjoint G G μ Q T) (hm : Product T Q M)
    (he : ∀ i j a b, P.val i j a b = M.val i j a b + R.val i j a b)
    (u : SmoothInput B) {z : ℂ} (hz : Form L G μ P u.val z) :
    -‖remainderForm L G μ R u‖ ≤ z.re := by
  obtain ⟨v,w,hv,hw,rfl⟩ := hz
  have posM := square_nonneg hs L ht hm v w hw
  have eq (i j : Fin L.count) :
      bundleKernelAction P (L.idx i) (L.idx j) (v j) (w i) =
      bundleKernelAction M (L.idx i) (L.idx j) (v j) (w i) +
      blockForm R (L.idx i) (L.idx j) (ClosedDuality.metricCut G μ (L.cut i) 0 0)
        (L.cut j) u := by
    have ev : v j 0 = piece u (L.idx j) (L.cut j) :=
      test_ext fun x hx => hv j x hx 0
    have ew : w i 0 = conjugateCut (piece u (L.idx i)
        (ClosedDuality.metricCut G μ (L.cut i) 0 0)) := by
      apply test_ext
      intro x hx
      rw [hw i x hx 0]
      simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_one,hv i x hx]
      change _ = conj (L.cut i x * ((μ.weight (L.idx i) x : ℂ) * G.gram (L.idx i) x 0 0) *
        chartValue u.val (L.idx i) x 0)
      simp only [map_mul,Complex.conj_ofReal]
      ring
    simp only [bundleKernelAction,Fin.sum_univ_one,he,add_apply,ev,ew,blockForm]
  simp_rw [eq,Finset.sum_add_distrib]
  rw [Complex.add_re]
  exact (abs_le.mp (Complex.abs_re_le_norm (remainderForm L G μ R u))).1.trans (le_add_of_nonneg_left posM)

theorem lowerBound_conditional
    (quant : BundleCalculus.Expected.quantize)
    (adj : BundleCalculus.Expected.adjoint)
    (comp : BundleCalculus.Expected.composition) : Expected.lowerBound := by
  intro n A hA B hs G μ m P hP hc hp L
  obtain ⟨Q,T,M,R,_,ht,hm,hr,he⟩ :=
    factorization_conditional quant adj comp hs G μ m P hP hc hp
  have hr' : IsBundlePsi ((m-1)/2 + (m-1)/2) R := by rw [add_halves]; exact hr
  obtain ⟨C,hC,b⟩ := remainder_bound hs L G μ hr'
  refine ⟨C,hC,fun u hu => ?_⟩
  obtain ⟨v,hv⟩ := ClosedDuality.smooth_inclusion ((m-1)/2) u hu
  obtain ⟨z,hz,hreal⟩ := real_form L hP hu
  refine ⟨v,z,hv,hz,hreal,?_⟩
  rw [neg_mul]
  exact (neg_le_neg (b ⟨u,hu⟩ v hv)).trans (compare_form hs L ht hm he ⟨u,hu⟩ hz)

end JointExpansions.AN19.PositiveSquare

theorem _root_.«JointExpansions».«AN19».«PositiveSquare».«factorization» : _root_.«JointExpansions».«AN19».«PositiveSquare».«Expected».«factorization» :=
  @_root_.«JointExpansions».«AN19».«PositiveSquare».«factorization_conditional» (@_root_.«JointExpansions».«AN19».«BundleCalculus».«quantize») (@_root_.«JointExpansions».«AN19».«BundleCalculus».«adjoint») (@_root_.«JointExpansions».«AN19».«BundleCalculus».«composition»)
theorem _root_.«JointExpansions».«AN19».«PositiveSquare».«lowerBound» : _root_.«JointExpansions».«AN19».«PositiveSquare».«Expected».«lowerBound» :=
  @_root_.«JointExpansions».«AN19».«PositiveSquare».«lowerBound_conditional» (@_root_.«JointExpansions».«AN19».«BundleCalculus».«quantize») (@_root_.«JointExpansions».«AN19».«BundleCalculus».«adjoint») (@_root_.«JointExpansions».«AN19».«BundleCalculus».«composition»)
