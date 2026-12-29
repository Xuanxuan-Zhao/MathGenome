import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D04_PRODUCTS
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CollarIntegral

noncomputable section
open TopologicalSpace Filter MeasureTheory Finset
open scoped ContDiff Topology ENNReal
namespace FourVolumes.AN05.CollarIntegral
open Recursive FormCalculus FormCalculus.localRep CoefficientMass StrongCone
variable {n p : ℕ} {Ω : Opens (Cn n)} {T S M N : Current Ω}
  {a b : Cn n → ℝ} {μ ν : Measure (Cn n)} {U K : Set (Cn n)}

lemma factor (ha : BoundedPSH Ω a) (hs : ContDiffOn ℝ ∞ a Ω) :
    SmoothFactor Ω (hessianForm a) := by
  refine ⟨(smoothHessian hs).2,hessDegree a,fun z hz =>
    ⟨hessPositive ((smoothLevi Ω.isOpen (hs.of_le (by simp))).mp ha.1 z hz),?_⟩⟩
  let f := scalar (fun x => (a x : ℂ))
  have hf : SmoothFormOn Ω f :=
    (scalarFacts (Ω := Ω) (f := fun x => (a x : ℂ))
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hs)).1
  obtain ⟨V,t,hv,hr⟩ := localTests f hf z hz
  change localRep V f t at hr
  have h : localRep V (hessianForm a) (dd t) := by
    rw [(smoothHessian hs).1,ddDC,(identities _).2.1]
    unfold localRep
    rw [map_smul]
    exact fun I J x hx => congrArg (Complex.I • ·) (hr.bar.del I J hx)
  have e : D Ω (dd t) = 0 := by rw [ddDC,(identities _).1]
  have c : C Ω (dd t) = 0 := by
    rw [ddDC,(identities _).2.2,(complexIdentities testLine (fun v w x => test_comm w v x) t).2.2.2.1,
      map_zero,neg_zero]
  have x : P Ω (dd t) + B Ω (dd t) = 0 := e
  have y : B Ω (dd t) - P Ω (dd t) = 0 := by
    exact (smul_eq_zero.mp (show (Complex.I / 2) • (B Ω (dd t) - P Ω (dd t)) = 0 from c)).resolve_left
      (by simp)
  rw [sub_eq_zero.mp y] at x
  have hp := nil_of_anti _ (eq_neg_of_add_eq_zero_left x)
  exact ⟨funext fun I => funext fun J => h.del.vanish hp I J hv,
    funext fun I => funext fun J => h.bar.vanish ((sub_eq_zero.mp y).trans hp) I J hv⟩

lemma diffEval (ht : PositiveCurrent p T) (ha : BoundedPSH Ω a) (hb : BoundedPSH Ω b)
    (hm : PotentialProduct a T M) (hn : PotentialProduct b T N)
    (φ ψ : TestForm Ω) (he : ∀ z, a z = b z ∨ testAt φ z = testAt ψ z) :
    M φ - N φ = M ψ - N ψ := by
  choose ρ hρ hw using wordMeasure ht
  simp only [D04.potentialEval ht ha hm hρ hw,D04.potentialEval ht hb hn hρ hw,
    expansion,← sum_sub_distrib,← mul_sub]
  refine sum_congr rfl fun I _ => sum_congr rfl fun J _ => sum_congr rfl fun i _ => ?_
  rw [← integral_sub (borelInt (hρ i) (borel ha) _) (borelInt (hρ i) (borel hb) _),
      ← integral_sub (borelInt (hρ i) (borel ha) _) (borelInt (hρ i) (borel hb) _)]
  congr 2
  funext z
  rcases he z with e|e
  · simp [e]
  rw [show φ I J z = ψ I J z from congrFun (congrFun e I) J]

lemma locallyConstant {φ : TestForm Ω} {z : Cn n} {c : Form n}
    (h : ∀ᶠ y in 𝓝 z, testAt φ y = c) :
    testAt (P Ω φ) z = 0 ∧ testAt (B Ω φ) z = 0 ∧ testAt (P Ω (B Ω φ)) z = 0 := by
  obtain ⟨V,hv,ho,hz⟩ := mem_nhds_iff.mp h
  let F : FunctionForm n := fun I J _ => c I J
  have hr : localRep (⟨V,ho⟩ : Opens (Cn n)) F φ :=
    fun I J y hy => (congrFun (congrFun (show testAt φ y = c from hv hy) I) J).symm
  have ep : formDel F = 0 := by
    funext I J y
    simp [formDel,formDerivative,F,leftWedge,wedgeWith,partialZ,partialX,partialY,lineDeriv]
  have eb : formDelBar F = 0 := by
    funext I J y
    simp [formDelBar,formDerivative,F,leftWedge,wedgeWith,partialZBar,partialX,partialY,lineDeriv]
  have e2 : formDel (formDelBar F) = 0 := by
    rw [eb]
    funext I J y
    simp [formDel,formDerivative,leftWedge,wedgeWith,partialZ,partialX,partialY,lineDeriv]
  exact ⟨funext fun I => funext fun J => (hr.del I J hz).symm.trans (by rw [ep];rfl),
    funext fun I => funext fun J => (hr.bar I J hz).symm.trans (by rw [eb];rfl),
    funext fun I => funext fun J => (hr.bar.del I J hz).symm.trans (by rw [e2];rfl)⟩

def ev (Ω : Opens (Cn n)) (z : Cn n) : TestForm Ω →ₗ[ℂ] Form n where
  toFun φ := testAt φ z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma evZero {A : FunctionForm n} (ha : SmoothFormOn Ω A) {φ : TestForm Ω} {z : Cn n}
    (he : testAt φ z = 0) : ev Ω z (act A φ) = 0 := by
  change testAt _ _ = _
  rw [actAt ha,he]
  exact map_zero (w _)

lemma ddAt (hs : ContDiffOn ℝ ∞ a Ω) {φ : TestForm Ω} {z : Cn n} {c : Form n}
    (h : ∀ᶠ y in 𝓝 z, testAt φ y = c) :
    testAt (dd (act (scalar (fun x => ↑(a x))) φ)) z =
    testAt (act (hessianForm a) φ) z := by
  let f := fun x => (a x : ℂ)
  obtain ⟨hf,hd⟩ := scalarFacts (Ω := Ω) (f := f) (Complex.ofRealCLM.contDiff.comp_contDiffOn hs)
  obtain ⟨hp,hb,hpb⟩ := locallyConstant h
  have e := (allRules (testAction Ω) testLine test_line_rule (scalar f) φ 0 0 hf hd).2.2.1
  have g := (allRules (testAction Ω) testLine test_line_rule _ φ 0 1
    (smoothDeriv hf).2 (barDegree f)).2.1
  have i := (allRules (testAction Ω) testLine test_line_rule (scalar f) (B Ω φ) 0 0 hf hd).2.1
  change ev Ω z (dd (act (scalar f) φ)) = ev Ω z (wedgeBilin (testAction Ω) n (hessianForm a) φ)
  rw [ddDC,(identities _).2.1,show B Ω (act (scalar f) φ) = _ from e,
    map_add,map_smul,map_smul,show P Ω (act (formDelBar (scalar f)) φ) = _ from g,
    show P Ω (act (scalar f) (B Ω φ)) = _ from i,(smoothHessian hs).1,
    map_smul (wedgeBilin (testAction Ω) n),LinearMap.smul_apply]
  simp only [map_add,map_smul,evZero (smoothDeriv hf).2 hp,evZero (smoothDeriv hf).1 hb,
    evZero hf hpb,smul_zero,add_zero]
  rfl

lemma traceMul (ht : IsTraceMeasure p T μ) (ha : BoundedPSH Ω a)
    (hm : PotentialProduct a T M) (f : SmoothTest Ω ℂ) :
    traceAction p M f = ∫ z, (a z : ℂ) * f z ∂μ := by
  let θ := wedgePower (beta n) (n-p)
  let φ := constantTest θ f
  obtain ⟨g,hg,-⟩ := approx ((compactSupport φ).union f.hasCompactSupport)
    (Set.union_subset (supportSub _) f.tsupport_subset) ha
  let t (k) := testAction Ω (fun x => (g k x : ℂ)) f
  have et (k z) : t k z = (g k z : ℂ) * f z :=
    mult_apply (Complex.ofRealCLM.contDiff.comp (hg.1 k)).contDiffOn _ _
  have eq (k) : T (scaleTest (g k) (hg.1 k) φ) = ∫ z, t k z ∂μ := by
    rw [← ht.2]
    apply congrArg T
    funext I J
    apply TestFunction.ext
    intro z
    rw [scale_apply]
    change _ * (θ I J * f z) = θ I J * t k z
    rw [et]; ring
  obtain ⟨C,hC⟩ := hg.2.1
  apply tendsto_nhds_unique (hm.2 φ g (approxMono hg Set.subset_union_left))
  simp_rw [eq]
  refine tendsto_integral_of_dominated_convergence (fun z => C * ‖f z‖)
    (fun k => (t k).continuous.aestronglyMeasurable)
    ((testIntegrable ht.1 f).norm.const_mul _) ?_ ?_
  · intro k
    apply Eventually.of_forall
    intro z
    rw [et,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    by_cases h : f z = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_right (hC k z (Or.inr (subset_tsupport f h))) (norm_nonneg _)
  apply Eventually.of_forall
  intro z
  simp_rw [et]
  by_cases h : f z = 0
  · simp [h]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (hg.2.2 z (Or.inr (subset_tsupport f h)))).mul tendsto_const_nhds

lemma integrable (ho : IsOpen U) (hk : IsCompact (closure U)) (hu : closure U ⊆ Ω)
    (hr : RadonOn Ω μ) (ha : BoundedPSH Ω a) : IntegrableOn a U μ := by
  obtain ⟨C,hC⟩ := ha.2 _ hk hu
  have he : AEStronglyMeasurable a μ := Complex.continuous_re.comp_aestronglyMeasurable (borelMeasurable hr (borel ha))
  refine (integrableOn_const (lt_of_le_of_lt (measure_mono subset_closure)
    (hr.2 _ hk hu).1).ne (C := C)).mono' he.restrict ?_
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
  exact (Real.norm_eq_abs _).le.trans (hC z (subset_closure hz))

lemma cutoffs (ho : IsOpen U) (hu : U ⊆ Ω) (hk : IsCompact K) (hs : K ⊆ U) :
    ∃ χ : ℕ → SmoothTest Ω ℝ,
    (∀ k, (∀ z, χ k z ∈ Set.Icc (0 : ℝ) 1) ∧ tsupport (χ k) ⊆ U ∧
      ∀ z ∈ K, ∀ᶠ y in 𝓝 z, χ k y = 1) ∧
    ∀ z ∈ U, ∀ᶠ k in atTop, χ k z = 1 := by
  have := ho.locallyCompactSpace
  let L := CompactExhaustion.choice U
  obtain ⟨A,hA,hi,hsub⟩ := exists_compact_between hk ho hs
  let V : Opens (Cn n) := ⟨U,ho⟩
  have hV : V ≤ Ω := hu
  choose f hf he using fun k => PositiveMeasure.cutoff (U := V)
    (hA.union ((L.isCompact k).image continuous_subtype_val))
    (Set.union_subset hsub (Set.image_subset_iff.mpr fun z _ => z.property))
  refine ⟨fun k => D04.extend hV (f k),fun k => ⟨hf k,(f k).tsupport_subset,fun z hz => ?_⟩,
    fun z hz => ?_⟩
  · filter_upwards [mem_interior_iff_mem_nhds.mp (hi hz)] with y hy
    exact he k y (Or.inl hy)
  obtain ⟨j,hj⟩ := L.exists_mem ⟨z,hz⟩
  filter_upwards [eventually_ge_atTop j] with k hk'
  exact he k z (Or.inr ⟨⟨z,hz⟩,L.subset hk' hj,rfl⟩)

lemma cutoffLimit (ho : IsOpen U) (hk : IsCompact (closure U)) (hu : closure U ⊆ Ω)
    (ht : IsTraceMeasure p T μ) (ha : BoundedPSH Ω a) (hm : PotentialProduct a T M)
    {χ : ℕ → SmoothTest Ω ℝ}
    (hx : ∀ k, (∀ z, χ k z ∈ Set.Icc (0 : ℝ) 1) ∧ tsupport (χ k) ⊆ U ∧
      ∀ z ∈ K, ∀ᶠ y in 𝓝 z, χ k y = 1)
    (hl : ∀ z ∈ U, ∀ᶠ k in atTop, χ k z = 1) :
    Tendsto (fun k => traceAction p M (liftReal (χ k))) atTop
      (𝓝 (Complex.ofReal (∫ z in U, a z ∂μ))) := by
  have eq (k) : traceAction p M (liftReal (χ k)) =
      ∫ z in U, ((a z * χ k z : ℝ) : ℂ) ∂μ := by
    rw [traceMul ht ha hm]
    simp only [Complex.ofReal_mul]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have e : χ k z = 0 := by
      by_contra h
      exact hz ((hx k).2.1 (subset_tsupport _ h))
    simp [e]
  have eq2 (k) : traceAction p M (liftReal (χ k)) = Complex.ofReal (∫ z in U, a z * χ k z ∂μ) :=
    (eq k).trans (integral_ofReal (𝕜 := ℂ) (f := fun z => a z * χ k z))
  simp_rw [eq2]
  have hi := integrable ho hk hu ht.1 ha
  refine Complex.continuous_ofReal.continuousAt.tendsto.comp (f := fun k => ∫ z in U, a z * χ k z ∂μ) ?_
  refine tendsto_integral_of_dominated_convergence (fun z => ‖a z‖)
    (fun k => hi.aestronglyMeasurable.mul (χ k).continuous.aestronglyMeasurable)
    hi.norm ?_ ?_
  · intro k
    apply Eventually.of_forall
    intro z
    rw [norm_mul,Real.norm_eq_abs (χ k z),abs_of_nonneg ((hx k).1 z).1]
    exact mul_le_of_le_one_right (norm_nonneg _) ((hx k).1 z).2
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
  exact tendsto_const_nhds.congr' ((hl z hz).mono fun k e => by simp [e])

lemma scalarComm (hs : ContDiffOn ℝ ∞ a Ω) (φ : TestForm Ω) :
    act (hessianForm a) (act (scalar (fun x => ↑(a x))) φ) =
    act (scalar (fun x => ↑(a x))) (act (hessianForm a) φ) := by
  have e (ψ : TestForm Ω) (z : Cn n) :
      testAt (act (scalar (fun x => ↑(a x))) ψ) z = (a z : ℂ) • testAt ψ z := by
    funext I J
    unfold testAt
    rw [actScalar]
    exact mult_apply (Complex.ofRealCLM.contDiff.comp_contDiffOn hs) _ _
  funext I J
  apply TestFunction.ext
  intro z
  suffices h : testAt (act (hessianForm a) (act (scalar (fun x => ↑(a x))) φ)) z =
      testAt (act (scalar (fun x => ↑(a x))) (act (hessianForm a) φ)) z from
    congrFun (congrFun h I) J
  rw [actAt (smoothHessian hs).2,e,e,actAt (smoothHessian hs).2]
  exact map_smul (w _) _ _

lemma exchange {Q : Current Ω}
    (ho : IsOpen U) (hk : IsCompact (closure U)) (hu : closure U ⊆ Ω)
    (hK : IsCompact K) (hsub : K ⊆ U)
    (ht : PositiveCurrent p T) (hc : ClosedCurrent T)
    (ha : BoundedPSH Ω a) (hs : ContDiffOn ℝ ∞ a Ω) (hb : BoundedPSH Ω b)
    (he : Set.EqOn a b (U \ K))
    (hm : PotentialProduct b T M) (hd : ∀ φ, S φ = currentDDcAction M φ)
    (hq : ∀ φ, Q φ = T (act (hessianForm a) φ))
    (hS : PositiveCurrent (p+1) S) (hQ : PositiveCurrent (p+1) Q)
    (hμ : IsTraceMeasure (p+1) S μ) (hν : IsTraceMeasure (p+1) Q ν) :
    (∫ z in U, a z ∂μ) = ∫ z in U, b z ∂ν := by
  obtain ⟨A,hA⟩ := potential hS ha
  obtain ⟨N,hN⟩ := potential hQ hb
  obtain ⟨L,hL⟩ := potential ht ha
  obtain ⟨χ,hx,hl⟩ := cutoffs ho (subset_closure.trans hu) hK hsub
  apply Complex.ofReal_injective
  refine tendsto_nhds_unique (cutoffLimit ho hk hu hμ ha hA hx hl)
    ((cutoffLimit ho hk hu hν hb hN hx hl).congr fun k => ?_)
  let θ := wedgePower (beta n) (n-(p+1))
  let φ := constantTest θ (liftReal (χ k))
  let f := scalar (fun x => (a x : ℂ))
  change N φ = A φ
  rw [commutePotential (factor ha hs) hb hq hm hN,smoothPotential ha hs hA,hd]
  change _ = M (dd (act f φ))
  have e : L (dd (act f φ)) = L (act (hessianForm a) φ) := by
    rw [smoothPotential ha hs hL,smoothParts ht hc hs,scalarComm hs,smoothPotential ha hs hL]
  have d := diffEval ht ha hb hL hm (dd (act f φ)) (act (hessianForm a) φ)
  have aux (z) : a z = b z ∨ testAt (dd (act f φ)) z = testAt (act (hessianForm a) φ) z := by
    by_cases hz : z ∈ K
    · right
      apply ddAt hs (c := θ)
      filter_upwards [(hx k).2.2 z hz] with y hy
      funext I J
      change θ I J * (χ k y : ℂ) = θ I J
      simp [hy]
    by_cases hy : z ∈ U
    · exact Or.inl (he ⟨hy,hz⟩)
    right
    apply ddAt hs (c := 0)
    filter_upwards [(isClosed_tsupport (χ k)).isOpen_compl.mem_nhds
      (show z ∉ tsupport (χ k) from fun h => hy ((hx k).2.1 h))] with y h
    funext I J
    change θ I J * (χ k y : ℂ) = 0
    simp [image_eq_zero_of_notMem_tsupport h]
  specialize d aux
  rw [e] at d
  exact (sub_right_inj.mp d).symm

lemma reduceWeight {h : Cn n → ℝ} (ho : IsOpen U) (hk : IsCompact (closure U))
    (hu : closure U ⊆ Ω) (hm : RadonOn Ω μ) (hn : RadonOn Ω ν)
    (hp : CollarPair Ω U K h a b)
    (step : ∀ g, BoundedPSH Ω g → ContDiffOn ℝ ∞ g Ω → Set.EqOn g h (U \ K) →
      (∫ z in U, g z ∂μ) ≤ ∫ z in U, g z ∂ν) :
    (∫ z in U, a z ∂μ) ≤ ∫ z in U, b z ∂ν := by
  obtain ⟨ha,hb,_,_,hle,g,hg,hl⟩ := hp
  have lower (z) (hz : z ∈ U) (k) : b z ≤ g k z :=
    (hl z hz).1.le_of_tendsto (hl z hz).2 k
  have lim : Tendsto (fun k => ∫ z in U, g k z ∂ν) atTop (𝓝 (∫ z in U, b z ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖b z‖ + ‖g 0 z‖)
      (fun k => (integrable ho hk hu hn (hg k).1).aestronglyMeasurable)
      ((integrable ho hk hu hn hb).norm.add (integrable ho hk hu hn (hg 0).1).norm) ?_ ?_
    · intro k
      filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
      simp only [Real.norm_eq_abs]
      have hi : g k z ≤ g 0 z := (hl z hz).1 (Nat.zero_le k)
      rw [abs_le]
      constructor <;> linarith [lower z hz k,abs_nonneg (b z),abs_nonneg (g 0 z),
        le_abs_self (g 0 z),neg_le_abs (b z)]
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz using (hl z hz).2
  apply ge_of_tendsto' lim
  intro k
  refine le_trans ?_ (step _ (hg k).1 (hg k).2.1 (hg k).2.2)
  apply integral_mono_ae (integrable ho hk hu hm ha) (integrable ho hk hu hm (hg k).1)
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz using (hle z hz).trans (lower z hz k)

lemma move {R Q : Current Ω} {us : List (Cn n → ℝ)}
    (hn : 1 ≤ n) (ho : IsOpen U) (hk : IsCompact (closure U)) (hu : closure U ⊆ Ω)
    (hK : IsCompact K) (hsub : K ⊆ U)
    (ht : PositiveCurrent p T) (hc : ClosedCurrent T)
    (ha : BoundedPSH Ω a) (hs : ContDiffOn ℝ ∞ a Ω) (hb : BoundedPSH Ω b)
    (he : Set.EqOn a b (U \ K))
    (hp : p + 1 + us.length ≤ n) (hl : ∀ u ∈ us, BoundedPSH Ω u)
    (hr : PositiveCurrent (p+1) R) (hrc : ClosedCurrent R)
    (hw : ∀ φ, R φ = T (act (hessianForm a) φ))
    (hS : RecursiveProduct T (b :: us) S) (hQ : RecursiveProduct R us Q)
    (hμ : IsTraceMeasure (p + (b :: us).length) S μ)
    (hν : IsTraceMeasure (p + 1 + us.length) Q ν) :
    (∫ z in U, a z ∂μ) = ∫ z in U, b z ∂ν := by
  have pos := (recursiveExists hn ht hc (b :: us) (by simp; omega)
    (List.forall_mem_cons.mpr ⟨hb,hl⟩)).2 S hS
  have pq := (recursiveExists hn hr hrc us hp hl).2 Q hQ
  rw [RecursiveProduct] at hS
  obtain ⟨L,M,hL,hm,hd⟩ := hS
  obtain ⟨pl,cl⟩ := (recursiveExists hn ht hc us (by omega) hl).2 L hL
  rw [List.length_cons,← Nat.add_assoc] at pos hμ
  rw [show p + 1 + us.length = p + us.length + 1 by omega] at pq hν
  exact exchange ho hk hu hK hsub pl cl ha hs hb he hm hd
    (commuteList (factor ha hs) hw us hl L Q hL hQ) pos.1 pq.1 hμ hν

lemma bounds {h : Cn n → ℝ} {us vs : List (Cn n → ℝ)}
    (hl : List.Forall₂ (CollarPair Ω U K h) us vs) :
    (∀ x ∈ us, BoundedPSH Ω x) ∧ (∀ y ∈ vs, BoundedPSH Ω y) ∧ us.length = vs.length := by
  induction hl with
  | nil => simp
  | cons hxy _ ih =>
    exact ⟨List.forall_mem_cons.mpr ⟨hxy.1,ih.1⟩,
      List.forall_mem_cons.mpr ⟨hxy.2.1,ih.2.1⟩,by simp [ih.2.2]⟩

theorem _root_.FourVolumes.AN05.Collar.integral : Expected.collarIntegral := by
  intro n hn Ω p T ht hc U K ho hk hu hK hsub h u v huv us vs hl
  induction hl generalizing p T u v with
  | nil =>
    intro _ S Q hS hQ μ ν hμ hν
    rw [RecursiveProduct] at hS hQ
    subst S Q
    simp only [List.length_nil,Nat.add_zero] at hμ hν
    apply reduceWeight ho hk hu hμ.1 hν.1 huv
    intro a ha _ _
    obtain ⟨A,hA⟩ := potential ht ha
    obtain ⟨χ,hx,hl⟩ := cutoffs ho (subset_closure.trans hu) hK hsub
    exact le_of_eq (Complex.ofReal_injective (tendsto_nhds_unique
      (cutoffLimit ho hk hu hμ ha hA hx hl) (cutoffLimit ho hk hu hν ha hA hx hl)))
  | @cons b c us vs hbc hl ih =>
    intro hp S Q hS hQ μ ν hμ hν
    apply reduceWeight ho hk hu hμ.1 hν.1 huv
    intro a ha hs he
    obtain ⟨hu',hv',len⟩ := bounds hl
    rw [List.length_cons] at hp
    obtain ⟨⟨R,hR,_⟩,pr⟩ := recursiveExists hn ht hc [a] (by simp; omega) (by simpa using ha)
    have pos := pr R hR
    simp only [List.length_cons,List.length_nil,Nat.zero_add] at pos
    have hw (φ) : R φ = T (act (hessianForm a) φ) := by
      rw [RecursiveProduct] at hR
      obtain ⟨D,M,hD,hm,hd⟩ := hR
      rw [RecursiveProduct] at hD
      subst D
      rw [hd]
      exact (smoothPotential ha hs hm (dd φ)).trans (smoothParts ht hc hs φ)
    obtain ⟨⟨A,hA,_⟩,pa⟩ := recursiveExists hn pos.1 pos.2 us (by omega) hu'
    obtain ⟨⟨D,hD,_⟩,pd⟩ := recursiveExists hn pos.1 pos.2 vs (by omega) hv'
    obtain ⟨ρ,hρ⟩ := existsTrace hn (pa A hA).1
    obtain ⟨σ,hσ⟩ := existsTrace hn (pd D hD).1
    rw [move hn ho hk hu hK hsub ht hc ha hs hbc.1 (he.trans hbc.2.2.1.symm)
          (by omega) hu' pos.1 pos.2 hw hS hA hμ hρ,
        move hn ho hk hu hK hsub ht hc ha hs hbc.2.1 (he.trans hbc.2.2.2.1.symm)
          (by omega) hv' pos.1 pos.2 hw hQ hD hν hσ]
    exact ih pos.1 pos.2 b c hbc (by omega) A D hA hD ρ σ hρ hσ

/-- Data for applying the comparison on a Euclidean ball with an open collar W. -/
lemma ballData (x : Cn n) {r : ℝ} (hr : 0 < r) (hU : euclideanClosedBall x r ⊆ Ω)
    (W : Set (Cn n)) (hw : IsOpen W) (he : ∀ z, euclideanDist z x = r → z ∈ W) :
    IsOpen (euclideanBall x r) ∧ IsCompact (closure (euclideanBall x r)) ∧
    closure (euclideanBall x r) ⊆ Ω ∧
    ∃ K, IsCompact K ∧ K ⊆ euclideanBall x r ∧ euclideanBall x r \ K ⊆ W := by
  have hd : Continuous (fun z => euclideanDist z x) :=
    Radial.len_cont.comp (continuous_id.sub continuous_const)
  have hc := Radial.compact x hr.le
  have hs : closure (euclideanBall x r) ⊆ euclideanClosedBall x r :=
    closure_minimal (fun z h => le_of_lt (show euclideanDist z x < r from h)) hc.isClosed
  refine ⟨isOpen_lt hd continuous_const,hc.of_isClosed_subset isClosed_closure hs,
    hs.trans hU,euclideanClosedBall x r \ W,hc.diff hw,?_,?_⟩
  · exact fun z hz => lt_of_le_of_ne hz.1 (fun e => hz.2 (he z e))
  intro z hz
  by_contra h
  exact hz.2 ⟨le_of_lt (show euclideanDist z x < r from hz.1),h⟩

end FourVolumes.AN05.CollarIntegral
