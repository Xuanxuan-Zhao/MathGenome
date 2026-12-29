import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Maximal
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.FormCalculus
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory TopologicalSpace Filter
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Topology
namespace FourVolumes.AN05.Maximal
open private repZero dbZero from MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Weighted
variable {n q : ℕ} {Ω : Opens (Cn n)} {φ : Cn n → ℝ}

local notation "V" => lebesgueVolume n
local notation "W" => weightedMeasure Ω φ
local notation "ρ" => (fun x => ENNReal.ofReal (Real.exp (-φ x)))
variable (hφ : ContinuousOn φ Ω)
include hφ

lemma meas : AEMeasurable ρ ((V).restrict Ω) :=
  (ENNReal.continuous_ofReal.comp_continuousOn hφ.neg.rexp).aemeasurable Ω.isOpen.measurableSet

lemma aeW {p : Cn n → Prop} : (∀ᵐ x ∂W, p x) ↔ ∀ᵐ x ∂(V).restrict Ω, p x := by
  rw [weightedMeasure, ae_withDensity_iff' (meas hφ)]
  simp [Real.exp_pos]

lemma finiteK {K : Set (Cn n)} (hk : K ⊆ Ω) (hc : IsCompact K) :
    IsFiniteMeasure ((W).restrict K) := by
  rw [weightedMeasure, restrict_withDensity hc.measurableSet, Measure.restrict_restrict hc.measurableSet,
    Set.inter_eq_self_of_subset_left hk]
  apply isFiniteMeasure_withDensity
  have hi : IntegrableOn (fun x => Real.exp (-φ x)) K volume :=
    (hφ.neg.rexp.mono hk).integrableOn_compact hc
  exact (lintegral_ofReal_ne_top_iff_integrable hi.1 (ae_of_all _ fun _ => (Real.exp_pos _).le)).2 hi

lemma compactLp {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E]
    {f : Cn n → E} {K : Set (Cn n)} (hk : K ⊆ Ω) (hc : IsCompact K)
    (hf : ContinuousOn f K) (hs : Function.support f ⊆ K) : MemLp f 2 W := by
  have := finiteK hφ hk hc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf
  have hm : MemLp f 2 ((W).restrict K) := MemLp.of_bound
    (hf.aestronglyMeasurable hc.measurableSet) C
    (by filter_upwards [ae_restrict_mem hc.measurableSet] with x hx using hC x hx)
  rw [← Set.indicator_eq_self.2 hs]
  exact (memLp_indicator_iff_restrict hc.measurableSet.nullMeasurableSet).2 hm

lemma localW {f : Cn n → ℂ} (hf : MemLp f 2 W) : LocallyIntegrableOn f Ω W := by
  apply (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).2
  intro K hk hc
  have := finiteK hφ hk hc
  exact (hf.restrict K).integrable (by norm_num)

lemma localV {f : Cn n → ℂ} (hf : MemLp f 2 W) : LocallyIntegrableOn f Ω V := by
  apply (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).2
  intro K hk hc
  have hi := (localW hφ hf).integrableOn_compact_subset hk hc
  rw [IntegrableOn, weightedMeasure, restrict_withDensity hc.measurableSet,
    Measure.restrict_restrict hc.measurableSet, Set.inter_eq_self_of_subset_left hk,
    integrable_withDensity_iff_integrable_smul₀' (f := ρ)
      (((ENNReal.continuous_ofReal.comp_continuousOn hφ.neg.rexp).mono hk).aemeasurable hc.measurableSet)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  have hh := IntegrableOn.continuousOn_mul (g := fun x => (Real.exp (φ x) : ℂ))
    ((Complex.continuous_ofReal.comp_continuousOn hφ.rexp).mono hk) hi hc
  simpa only [Pi.neg_apply, ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul] using hh

/-- Test each coefficient against ordinary volume, independent of the weight. -/
def embed (h : ContinuousOn φ Ω) (u : Lp (AntiFiber n q) 2 W) : DistributionForm Ω :=
  fun I J => regularDistribution Ω _ (localV h ((antiCoord q I J).comp_memLp u))

variable (u : Lp (AntiFiber n q) 2 (weightedMeasure Ω φ))
lemma rep : RepresentsAnti Ω u (embed (q := q) (Ω := Ω) (φ := φ) hφ u) :=
  fun I J => ⟨(antiCoord q I J) ∘ u, localV hφ ((antiCoord q I J).comp_memLp u), EventuallyEq.rfl, rfl⟩

lemma evalEmbed (I J : Finset (Fin n)) (t : SmoothTest Ω ℂ) :
    embed (q := q) (Ω := Ω) (φ := φ) hφ u I J t = ∫ x in Ω, t x * antiCoord q I J (u x) ∂V := by
  rw [embed, regularDistribution, TestFunction.integralAgainstBilinCLM_eq_integral
    (localV hφ ((antiCoord q I J).comp_memLp u))]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [show t x = 0 from not_ne_iff.mp fun h => hx (t.tsupport_subset (subset_tsupport _ h)), zero_mul]

lemma uniqueRep {T : DistributionForm Ω}
    (ht : RepresentsAnti Ω u T) : T = embed (q := q) (Ω := Ω) (φ := φ) hφ u := by
  funext I J
  obtain ⟨f,hf,he,heq⟩ := ht I J
  ext t
  rw [heq, regularDistribution, TestFunction.integralAgainstBilinCLM_eq_integral hf, evalEmbed]
  refine Eq.trans ?_ (integral_congr_ae (μ := (V).restrict Ω)
    (f := fun x => t x * f x) (by
      filter_upwards [(aeW hφ).mp he] with x hx using congrArg (t x * ·) hx))
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [show t x = 0 from not_ne_iff.mp fun h => hx (t.tsupport_subset (subset_tsupport _ h)), zero_mul]

variable (v : Lp (AntiFiber n (q+1)) 2 (weightedMeasure Ω φ))
lemma graphIff :
    (u,v) ∈ maximalGraph Ω φ q ↔ embed (q := q+1) (Ω := Ω) (φ := φ) hφ v = distDelBar (embed (q := q) (Ω := Ω) (φ := φ) hφ u) := by
  constructor
  · rintro ⟨T,h,k⟩
    rw [← uniqueRep (q := q) hφ u h, ← uniqueRep (q := q+1) hφ v k]
  · intro h
    exact ⟨_, rep (q := q) hφ u, h ▸ rep (q := q+1) hφ v⟩

/-- The inverse density times a fixed test gives an L² vector representing evaluation. -/
lemma contEval (I J : Finset (Fin n)) (t : SmoothTest Ω ℂ) :
    Continuous fun v => embed (q := q) hφ v I J t := by
  let A := antiCoord q I J
  let g := fun x => A.adjoint (conj (t x) * (Real.exp (φ x) : ℂ))
  have hg : MemLp g 2 W := by
    apply compactLp hφ t.tsupport_subset t.hasCompactSupport
    · exact A.adjoint.continuous.comp_continuousOn
        ((continuous_star.comp t.continuous).continuousOn.mul
          ((Complex.continuous_ofReal.comp_continuousOn hφ.rexp).mono t.tsupport_subset))
    · intro x hx
      apply subset_tsupport
      intro e
      exact hx (by simp [g,e])
  have he : ∀ u, embed (q := q) hφ u I J t = inner ℂ (hg.toLp g) u := by
    intro u
    rw [evalEmbed, L2.inner_def]
    erw [integral_withDensity_eq_integral_toReal_smul₀ (meas hφ)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [(aeW hφ).mp hg.coeFn_toLp] with x hx
    rw [hx]
    simp only [g, ContinuousLinearMap.adjoint_inner_left, RCLike.inner_apply,
      map_mul, starRingEnd_self_apply, Complex.conj_ofReal, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Complex.real_smul, A]
    rw [Real.exp_neg, Complex.ofReal_inv]
    have hp : (Real.exp (φ x) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    field_simp
  simp_rw [he]
  exact continuous_const.inner continuous_id

omit hφ in
lemma testLI (t : SmoothTest Ω ℂ) : LocallyIntegrableOn t Ω (lebesgueVolume n) := by
  unfold lebesgueVolume
  exact (t.continuous.locallyIntegrable (μ := volume)).locallyIntegrableOn _

omit hφ in
lemma testInt (t s : SmoothTest Ω ℂ) :
    Integrable (fun x => t x * s x) (lebesgueVolume n) :=
  t.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) (testLI s)

def reg (Ω : Opens (Cn n)) : SmoothTest Ω ℂ →ₗ[ℂ] ScalarDistribution Ω ℂ where
  toFun f := regularDistribution Ω f (testLI f)
  map_add' f g := by
    ext t
    simp only [regularDistribution, TestFunction.integralAgainstBilinCLM_eq_integral (testLI _),
      add_apply, ContinuousLinearMap.mul_apply',
      mul_add, integral_add (testInt t f) (testInt t g)]
  map_smul' c f := by
    ext t
    simp only [regularDistribution, TestFunction.integralAgainstBilinCLM_eq_integral (testLI _),
      RingHom.id_apply, smul_apply,
      map_smul, integral_smul]

omit hφ in
lemma regApply (f t : SmoothTest Ω ℂ) :
    reg Ω f t = ∫ x, t x * f x ∂(lebesgueVolume n) :=
  TestFunction.integralAgainstBilinCLM_eq_integral (testLI f)

omit hφ in
lemma regDeriv (v : Cn n) (f : SmoothTest Ω ℂ) :
    reg Ω (TestFunction.lineDerivCLM ℂ v f) = distDeriv v (reg Ω f) := by
  have hd (t : SmoothTest Ω ℂ) (x : Cn n) := t.contDiff.differentiable (by simp) x
  have he (t : SmoothTest Ω ℂ) (x : Cn n) :
      (TestFunction.lineDerivCLM ℂ v t : SmoothTest Ω ℂ) x = fderiv ℝ t x v := by
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp), (hd t x).lineDeriv_eq_fderiv]
  ext t
  simp only [distDeriv, neg_apply, ContinuousLinearMap.comp_apply,
    regApply, he, lebesgueVolume]
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := ⇑t) (g := ⇑f) (v := v) _ _ (testInt t f)
    (fun x _ => hd t x) (fun x _ => hd f x)
  · simpa only [he, lebesgueVolume] using testInt (TestFunction.lineDerivCLM ℂ v t) f
  · simpa only [he, lebesgueVolume] using testInt t (TestFunction.lineDerivCLM ℂ v f)

omit hφ in
lemma regBar (j : Fin n) (f : SmoothTest Ω ℂ) :
    reg Ω (testZBar j f) = distZBar j (reg Ω f) := by
  simp only [testZBar, testX, testY, map_smul, map_add, regDeriv, distZBar, distX, distY]

def pack (a : AntiIndex n q → SmoothTest Ω ℂ) (x : Cn n) : AntiFiber n q :=
  WithLp.toLp 2 fun J => a J x

lemma packLp (a : AntiIndex n q → SmoothTest Ω ℂ) : MemLp (pack a) 2 W := by
  apply compactLp hφ (Set.iUnion_subset fun J => (a J).tsupport_subset)
    (isCompact_iUnion fun J => (a J).hasCompactSupport)
  · exact ((PiLp.continuous_toLp 2 (fun _ : AntiIndex n q => ℂ)).comp (continuous_pi fun J => (a J).continuous)).continuousOn
  · intro x hx
    by_contra h
    apply hx
    ext J
    exact not_ne_iff.mp fun he => h (Set.mem_iUnion.mpr ⟨J, subset_tsupport _ he⟩)

def spread (a : AntiIndex n q → SmoothTest Ω ℂ) : TestForm Ω :=
  fun I J => if h : I = ∅ ∧ J.card = q then a ⟨J,h.2⟩ else 0

lemma packRep (a : AntiIndex n q → SmoothTest Ω ℂ) :
    RepresentsAnti Ω (μ := W) (q := q) ((packLp hφ a).toLp _)
      (fun I J => reg Ω (spread a I J)) := by
  intro I J
  refine ⟨_, testLI (spread a I J), ?_, rfl⟩
  filter_upwards [(packLp hφ a).coeFn_toLp] with x hx
  rw [hx]
  unfold spread antiCoord
  split
  · rfl
  · simp

omit hφ in
lemma spreadDiff (a : AntiIndex n q → SmoothTest Ω ℂ) :
    spread (q := q+1) (fun J => testDelBar (spread a) ∅ J.val) = testDelBar (spread a) := by
  funext I J
  unfold spread
  split
  · next h => obtain ⟨rfl,_⟩ := h; rfl
  · next h =>
      symm
      simp only [testDelBar, formDerivative, Finset.sum_apply, FormCalculus.createBar]
      apply Finset.sum_eq_zero
      intro j _
      split
      · next hj =>
          have he : ¬(I = ∅ ∧ (J.erase j).card = q) := by
            rw [Finset.card_erase_of_mem hj]
            have := Finset.card_pos.mpr ⟨j,hj⟩
            exact fun e => h ⟨e.1, by omega⟩
          simp [he, testZBar, testX, testY]
      · rfl

/-- Every tuple of compactly supported smooth coefficients belongs to the domain. -/
lemma packDomain (a : AntiIndex n q → SmoothTest Ω ℂ) :
    (packLp hφ a).toLp _ ∈ (maximalGraph Ω φ q).map (LinearMap.fst ℂ _ _) := by
  let b : AntiIndex n (q+1) → SmoothTest Ω ℂ := fun J => testDelBar (spread a) ∅ J.val
  refine ⟨(_, (packLp hφ b).toLp _), ⟨_, packRep hφ a, ?_⟩, rfl⟩
  have h := packRep hφ b
  unfold b at h
  rw [spreadDiff] at h
  convert h using 1
  funext I J
  simp only [testDelBar, distDelBar, formDerivative, Finset.sum_apply,
    FormCalculus.createBar, map_sum, apply_ite (reg Ω), map_smul, regBar, map_zero]

omit hφ in
def realTest {g : Cn n → ℝ} (hd : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ Ω) : SmoothTest Ω ℂ :=
  ⟨fun x => (g x : ℂ), Complex.ofRealCLM.contDiff.comp hd,
    hc.comp_left (show (0 : ℝ) = (0 : ℂ) by simp),
    (tsupport_comp_subset (g := Complex.ofReal) (by simp) g).trans hs⟩

omit hφ in
lemma zeroOfCoords (hu : ∀ J : AntiIndex n q, ∀ᵐ x ∂W, u x J = 0) : u = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [ae_all_iff.mpr hu] with x hx
  ext J
  exact hx J

lemma embedZero (he : embed (q := q) hφ u = 0) : u = 0 := by
  apply zeroOfCoords u
  intro J
  apply (aeW hφ).2
  apply (ae_restrict_iff' Ω.isOpen.measurableSet).2
  have hl : LocallyIntegrableOn (fun x => u x J) Ω V :=
    localV hφ ((EuclideanSpace.proj (𝕜 := ℂ) J).comp_memLp u)
  apply Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl
  intro g hd hc hs
  let t := realTest hd hc hs
  have e := evalEmbed hφ u ∅ J.val t
  rw [he, Pi.zero_apply, Pi.zero_apply, zero_apply] at e
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set _))
    (fun x hx => by rw [show g x = 0 from not_ne_iff.mp fun hn => hx (hs (subset_tsupport _ hn)), zero_smul])]
  refine Eq.trans ?_ e.symm
  apply integral_congr_ae
  filter_upwards with x
  rw [Complex.real_smul, antiCoord, dite_eq_left ⟨rfl,J.property⟩]
  rfl

/-- Test orthogonality one coordinate at a time with the weighted measure itself. -/
lemma denseGraph (q : ℕ) :
    Dense (↑((maximalGraph Ω φ q).map (LinearMap.fst ℂ _ _)) : Set (WeightedL2 Ω φ q)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  apply (Submodule.eq_bot_iff _).2
  intro u hu
  apply zeroOfCoords u
  intro J
  have hl : LocallyIntegrableOn (fun x => u x J) Ω W :=
    localW hφ ((EuclideanSpace.proj (𝕜 := ℂ) J).comp_memLp u)
  have ho : ∀ᵐ x ∂W, x ∈ Ω := (aeW hφ).2 (ae_restrict_mem Ω.isOpen.measurableSet)
  suffices hh : ∀ᵐ x ∂W, x ∈ Ω → u x J = 0 by
    filter_upwards [hh,ho] with x hx hx' using hx hx'
  apply Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl
  intro g hd hc hs
  let t := realTest hd hc hs
  let a : AntiIndex n q → SmoothTest Ω ℂ := Pi.single J t
  have he := (Submodule.mem_orthogonal _ _).mp hu _ (packDomain hφ a)
  rw [L2.inner_def] at he
  rw [← he]
  apply integral_congr_ae
  filter_upwards [(packLp hφ a).coeFn_toLp] with x hx
  have e : pack a x = EuclideanSpace.single J (g x : ℂ) := by
    ext K
    by_cases h : K = J
    · subst K
      simp [pack, a, t, realTest]
      rfl
    · simp [pack, a, h]
  rw [hx, e, EuclideanSpace.inner_single_left, Complex.conj_ofReal, Complex.real_smul]

lemma closedGraph (q : ℕ) : IsClosed (maximalGraph Ω φ q :
    Set (WeightedL2 Ω φ q × WeightedL2 Ω φ (q+1))) := by
  let X := WeightedL2 Ω φ q × WeightedL2 Ω φ (q+1)
  have eq : (maximalGraph Ω φ q : Set X) =
      ⋂ I, ⋂ J, ⋂ t : SmoothTest Ω ℂ, {p : X |
        embed hφ p.2 I J t = distDelBar (embed hφ p.1) I J t} := by
    ext ⟨a,b⟩
    simp only [SetLike.mem_coe, graphIff hφ, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun e I J t => by rw [e], fun h => by ext I J t; exact h I J t⟩
  rw [eq]
  refine isClosed_iInter fun I => isClosed_iInter fun J => isClosed_iInter fun t => ?_
  apply isClosed_eq ((contEval (q := q+1) hφ I J t).comp continuous_snd)
  simp only [distDelBar, formDerivative, Finset.sum_apply, FormCalculus.createBar,
    sum_apply]
  apply continuous_finsetSum
  intro j _
  split
  · simp only [smul_apply, distZBar, distX, distY, distDeriv, add_apply, neg_apply,
      ContinuousLinearMap.comp_apply]
    have hh (s : SmoothTest Ω ℂ) : Continuous fun p : X => embed hφ p.1 I (J.erase j) s :=
      (contEval (q := q) hφ I (J.erase j) s).comp continuous_fst
    exact Continuous.smul (continuous_const (y := (-1 : ℂ)^I.card * FormCalculus.rankSign j J))
      (Continuous.smul (continuous_const (y := (2 : ℂ)⁻¹))
        ((hh (testX j t)).neg.add (Continuous.smul (continuous_const (y := Complex.I)) (hh (testY j t)).neg)))
  · exact continuous_const

lemma embed_zero (q : ℕ) : embed (q := q) hφ 0 = 0 :=
  (uniqueRep hφ _ (repZero (Ω := Ω) (μ := W) (q := q))).symm

lemma graphEq (q : ℕ) : (maximalDelBar Ω φ q).graph = maximalGraph Ω φ q := by
  unfold maximalDelBar
  split
  · next h =>
      subst q
      -- In top degree the target is trivial. Closedness extends the zero graph
      -- from its dense projection to the entire source space.
      have hz (b : WeightedL2 Ω φ (n+1)) : b = 0 := by
        apply zeroOfCoords
        intro J
        have hle := Finset.card_le_univ J.val
        rw [Fintype.card_fin, J.property] at hle
        omega
      ext ⟨a,b⟩
      constructor
      · intro _
        rw [hz b]
        have hs : (↑((maximalGraph Ω φ n).map (LinearMap.fst ℂ _ _)) : Set (WeightedL2 Ω φ n)) ⊆
            (fun x => (x, (0 : WeightedL2 Ω φ (n+1)))) ⁻¹' ↑(maximalGraph Ω φ n) := by
          intro z hz'
          obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Submodule.mem_map.mp hz'
          rw [hz y] at hxy
          exact hxy
        exact closure_minimal hs ((closedGraph hφ n).preimage
          (continuous_id.prodMk continuous_const)) (denseGraph hφ n a)
      · intro _
        rw [LinearPMap.mem_graph_iff]
        exact ⟨⟨a,Submodule.mem_top⟩,rfl,(hz b).symm⟩
  · apply Submodule.toLinearPMap_graph_eq
    rintro ⟨a,b⟩ h (ha : a = 0)
    subst a
    rw [graphIff hφ, embed_zero, dbZero] at h
    exact embedZero hφ b h

omit hφ in
theorem maximalProperties : Expected.maximalProperties := by
  intro n Ω φ hφ q
  refine ⟨graphEq hφ q, ?_, ?_, ?_⟩
  · rw [← LinearPMap.graph_map_fst_eq_domain, graphEq hφ]
    exact denseGraph hφ q
  · rw [graphEq hφ]
    exact closedGraph hφ q
  · intro x
    have h := (maximalDelBar Ω φ q).mem_graph x
    rw [graphEq hφ] at h
    obtain ⟨T,_,ht⟩ := h
    have hn : (maximalDelBar Ω φ q x, 0) ∈ (maximalDelBar Ω φ (q+1)).graph := by
      rw [graphEq hφ]
      refine ⟨_,ht,?_⟩
      rw [(FormCalculus.distributionIdentities T).2.2.2.1]
      exact repZero
    rw [LinearPMap.mem_graph_iff] at hn
    obtain ⟨y,hy,hz⟩ := hn
    exact LinearPMap.mem_ker_iff.2 ⟨y,hy.symm,hz⟩

end FourVolumes.AN05.Maximal
