import Mathlib.Analysis.Convex.Mul
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D04_GRADIENT
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GradientLimit
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D04_PRODUCTS

noncomputable section
open TopologicalSpace Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace FourVolumes.AN05.Gradient
open Recursive FormCalculus FormCalculus.localRep StrongCone
variable {n : ℕ} {Ω : Opens (Cn n)} {S : Current Ω} {a b : Rep n}
  {u : Cn n → ℝ} {K : Set (Cn n)} {φ : TestForm Ω}

lemma scaleMult (hu : ContDiff ℝ ∞ u) (ψ : TestForm Ω) :
    scaleTest u hu ψ = multTest u ψ := by
  funext I J
  apply TestFunction.ext
  intro z
  rw [scale_apply]
  exact (congrFun (congrFun (multAt hu.contDiffOn ψ z) I) J).symm

lemma outsideDD
    (hφ : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, testAt φ y = unitForm n) :
    Disjoint (testSupport (dd φ)) K := by
  apply Set.disjoint_left.mpr
  intro z hz h
  obtain ⟨I,J,hz⟩ := Set.mem_iUnion₂.mp hz
  apply (mem_closure_iff_frequently.mp hz)
  filter_upwards [eventually_eventually_nhds.mpr (hφ z h)] with y hy
  have e := (CollarIntegral.locallyConstant hy).2.2
  change ¬ (dd φ I J y ≠ 0)
  rw [ddDC,(identities _).2.1]
  change ¬ (Complex.I * testAt (P Ω (B Ω φ)) y I J ≠ 0)
  simp [e]

variable (hn : 1 ≤ n) (ht : PositiveCurrent (n-1) S) (hc : ClosedCurrent S)
include hn ht hc

lemma smoothExchange (ha : Valid Ω a) (hb : Valid Ω b)
    (hs : ContDiffOn ℝ ∞ (val a) Ω)
    (he : ∀ z ∈ Ω, z ∉ K → val a z = 0)
    (hφ : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, testAt φ y = unitForm n) :
    term S a b φ = term S b a φ := by
  have h (u) (hu : BoundedPSH Ω u) :=
    smoothWeight hs (weighted hn (singleFacts hn ht hc hu).1 (approxVal ha) (measurableVal ha)) φ
  have e : term S a b φ = weight (val b) S (dd (multTest (val a) φ)) := by
    simp only [term,sub_apply,h _ hb.1,h _ hb.2,diffAction hn ht hc hb]
  rw [e]
  let ψ := dd (multTest (val a) φ)
  obtain ⟨g,hg⟩ := approxVal hb _ ((compactSupport φ).union (compactSupport ψ))
    (Set.union_subset (supportSub _) (supportSub _))
  refine tendsto_nhds_unique ((valWeight hn ht hc hb).2 ψ g (approxMono hg Set.subset_union_right))
    ((termLimit hn ht hc hb ha φ (approxMono hg Set.subset_union_left)).congr fun k => ?_)
  rw [smoothWeight hs (valWeight hn ht hc ha),scaleMult,scaleMult]
  unfold ψ multTest
  rw [smoothParts ht hc (hg.1 k).contDiffOn]
  apply congrArg S
  apply testExt
  intro z
  rw [multAt hs,actAt (smoothHessian (hg.1 k).contDiffOn).2,multAt hs]
  change _ = w _ ((val a z : ℂ) • testAt φ z)
  rw [map_smul]
  by_cases hz : z ∈ K
  · rw [CollarIntegral.ddAt (hg.1 k).contDiffOn (hφ z hz),actAt (smoothHessian (hg.1 k).contDiffOn).2]
    rfl
  by_cases ho : z ∈ Ω
  · simp [he z ho hz]
  have out (θ : TestForm Ω) : testAt θ z = 0 :=
    funext fun I => funext fun J => outside (fun h => ho (supportSub θ h)) I J
  rw [out,out,map_zero]

lemma movingWeight {x : Path n} {y : PotentialSequence n}
    (hx : DecreasingPSH Ω x.1 ∧ DecreasingPSH Ω x.2)
    (hy : DecreasingPSH Ω y) :
    weakCurrentLimit (fun k => weight (val (stage x k)) (product S [y.1 k])) atTop
      (weight (val (limit x)) (product S [y.2])) := by
  obtain ⟨A,W,R,M,hA,hR,hW,hM,_,hl⟩ := BedfordTaylor.continuousWeights hn ht hc
    [y] (by simp; omega) (by simp [hy]) ![x.1,x.2]
    (by intro i; fin_cases i; exact hx.1; exact hx.2)
    (fun v => v 0 - v 1) (by fun_prop)
  have e (k) : product S [y.1 k] = A k :=
    prodEq hn ht hc (by simp; omega) (by simp [BedfordTaylor.term hy k]) (hA k)
  have l : product S [y.2] = R :=
    prodEq hn ht hc (by simp; omega) (by simp [hy.2.1]) hR
  have v (k) : Valid Ω (stage x k) :=
    ⟨BedfordTaylor.term hx.1 k,BedfordTaylor.term hx.2 k⟩
  have w : Valid Ω (limit x) := ⟨hx.1.2.1,hx.2.2.1⟩
  simp_rw [e,l,fun k => weightEq (approxVal (v k)) (hW k),weightEq (approxVal w) hM]
  exact hl

omit hn ht hc
theorem integrationByParts : IntegrationByParts := by
  intro n hn Ω S ht hc x b hx hb K hk hs he
  constructor
  · obtain ⟨χ,hχ,-⟩ := CollarIntegral.cutoffs Ω.isOpen (Set.Subset.refl _) hk hs
    refine ⟨constantTest (unitForm n) (CoefficientMass.liftReal (χ 0)),fun z hz => ?_⟩
    filter_upwards [(hχ 0).2.2 z hz] with y hy
    funext I J
    change unitForm n I J * (χ 0 y : ℂ) = _
    simp [hy]
  intro φ hφ
  have zero (k z) (hz : z ∈ Ω) (h : z ∉ K) : val (stage x k) z = 0 :=
    sub_eq_zero.mpr (he k ⟨hz,h⟩)
  have zlim (z) (hz : z ∈ Ω) (h : z ∉ K) : val (limit x) z = 0 :=
    tendsto_nhds_unique (((hx.1.1.2.2 z hz).2).sub ((hx.2.1.2.2 z hz).2))
      (tendsto_const_nhds.congr fun k => (zero k z hz h).symm)
  have d := zeroWeight ((construction hn ht hc).2 _ _ (limitValid hx) hb).2 (dd φ)
    (fun z hz => by simp [zlim z (supportSub _ hz) (Set.disjoint_left.mp (outsideDD hφ) hz)])
  let c (u : Cn n → ℝ) : PotentialSequence n := (fun _ => u,u)
  have h (u) (hu : BoundedPSH Ω u) : DecreasingPSH Ω (c u) :=
    ⟨fun _ => hu.1,hu,fun _ _ => ⟨antitone_const,tendsto_const_nhds⟩⟩
  let y : Path n := (c b.1,c b.2)
  have l (a b : Path n) (ha : DecreasingPSH Ω a.1 ∧ DecreasingPSH Ω a.2)
      (hb : DecreasingPSH Ω b.1 ∧ DecreasingPSH Ω b.2) :
      Tendsto (fun k => term S (stage a k) (stage b k) φ) atTop
        (𝓝 (term S (limit a) (limit b) φ)) :=
    (movingWeight hn ht hc ha hb.1 φ).sub (movingWeight hn ht hc ha hb.2 φ)
  have eq : term S (limit x) b φ = term S b (limit x) φ :=
    tendsto_nhds_unique (l x y ⟨hx.1.1,hx.2.1⟩ ⟨h _ hb.1,h _ hb.2⟩)
      ((l y x ⟨h _ hb.1,h _ hb.2⟩ ⟨hx.1.1,hx.2.1⟩).congr fun k =>
        (smoothExchange hn ht hc (stageValid hx k) hb
          ((hx.1.2 k).sub (hx.2.2 k)) (zero k) hφ).symm)
  rw [formula,currentDDcAction,show weight _ _ _ = _ from d,eq]
  ring

open private zeroPsh from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PSHClosure

lemma zeroBounded (Ω : Opens (Cn n)) : BoundedPSH Ω 0 :=
  ⟨by simpa using zeroPsh Ω.isOpen,fun _ _ _ => ⟨0,by simp⟩⟩

def posSquare (u : Cn n → ℝ) (z : Cn n) := max (u z) 0 ^ 2

lemma boundedSquare (hu : BoundedPSH Ω u) (hb : ∀ z ∈ Ω, u z ∈ Set.Icc (0 : ℝ) 1) :
    BoundedPSH Ω (posSquare u) ∧ ∀ K : Set (Cn n), K ⊆ Ω → compactSup K (posSquare u) ≤ 1 := by
  have h (z) (hz : z ∈ Ω) : |posSquare u z| ≤ 1 := by
    rw [posSquare,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (le_max_right _ _) (max_le (hb z hz).2 zero_le_one)
  refine ⟨⟨?_,fun K _ hs => ⟨1,fun z hz => h z (hs hz)⟩⟩,?_⟩
  · let f := fun x : Fin 1 → ℝ => max (x 0) 0
    have cv : ConvexOn ℝ Set.univ (fun x : Fin 1 → ℝ => x 0) :=
      ⟨convex_univ,fun _ _ _ _ _ _ _ _ _ => le_rfl⟩
    have cf : ConvexOn ℝ Set.univ f := cv.sup (convexOn_const 0 convex_univ)
    refine PSHComposition.pshConvexComposition (fun z (_ : Fin 1) => u z) (f ^ 2)
      Ω.isOpen (fun _ => hu.1) ?_ (cf.pow (fun _ _ => le_max_right _ _) _) ?_
    · intro z hz
      refine ⟨1,?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ =>
        (abs_of_nonneg (hb y hy).1).le.trans (hb y hy).2
    intro i x y hi _
    fin_cases i
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max hi le_rfl) _
  intro K hs
  rcases K.eq_empty_or_nonempty with rfl|hne
  · simp [compactSup,Real.sSup_empty]
  exact csSup_le (hne.image _) (by rintro _ ⟨z,hz,rfl⟩; exact h z (hs hz))

include hn ht hc in
lemma squareAction (hu : BoundedPSH Ω u) (hb : ∀ z ∈ Ω, u z ∈ Set.Icc (0 : ℝ) 1)
    (ψ : TestForm Ω) :
    weight (val (u,0) * val (u,0)) S ψ = weight (posSquare u) S ψ := by
  have hv : Valid Ω (u,0) := ⟨hu,zeroBounded Ω⟩
  have hs := (boundedSquare hu hb).1
  obtain ⟨g,hg,-⟩ := approx (compactSupport ψ) (supportSub ψ) hs
  have he : ApproxOn (testSupport ψ) (val (u,0) * val (u,0)) g := by
    refine ⟨hg.1,hg.2.1,fun z hz => ?_⟩
    simpa [val,posSquare,max_eq_left (hb z (supportSub ψ hz)).1,pow_two] using hg.2.2 z hz
  obtain ⟨M,hM⟩ := potential ht hs
  have hu' : PotentialProduct (posSquare u) S (weight (posSquare u) S) :=
    borelPotential (Classical.epsilon_spec ⟨M,hM.1⟩)
  exact tendsto_nhds_unique (((construction hn ht hc).2 _ _ hv hv).2.2 ψ g he)
    (hu'.2 ψ g hg)

open CoefficientMass in
include hn ht hc in
lemma termNonneg (hu : BoundedPSH Ω u) (hb : ∀ z ∈ Ω, u z ∈ Set.Icc (0 : ℝ) 1)
    (χ : SmoothTest Ω ℝ) (hχ : ∀ z, 0 ≤ χ z) :
    0 ≤ (traceAction n (term S (u,0) (u,0)) (liftReal χ)).re := by
  have hv : Valid Ω (u,0) := ⟨hu,zeroBounded Ω⟩
  have h0 : product S [0] = 0 := by
    apply ContinuousLinearMap.ext
    intro ψ
    rw [(singleFacts hn ht hc (zeroBounded Ω)).2.2]
    have H : PotentialProduct 0 S (Gradient.weight 0 S) := by
      simpa [val] using valWeight hn ht hc (a := (0,0)) ⟨hv.2,hv.2⟩
    exact zeroWeight H (dd ψ) (fun _ _ => rfl)
  have hw (v) (h : BoundedPSH Ω v) :=
    weighted hn (singleFacts hn ht hc h).1 (approxVal hv) (measurableVal hv)
  have hz := hw _ hv.2
  rw [h0] at hz
  have ez (ψ : TestForm Ω) : Gradient.weight (val (u,0)) 0 ψ = 0 := by
    obtain ⟨g,hg⟩ := approxVal hv _ (compactSupport ψ) (supportSub ψ)
    exact tendsto_nhds_unique (hz.2 ψ g hg) tendsto_const_nhds
  obtain ⟨μ,hμ⟩ := existsTrace hn (singleFacts hn ht hc hu).1
  have hvu : BoundedPSH Ω (val (u,0)) := by simpa [val] using hu
  unfold term traceAction
  rw [sub_apply,h0,ez,sub_zero]
  rw [show Gradient.weight _ _ _ = _ from CollarIntegral.traceMul hμ hvu (hw _ hu) (liftReal χ)]
  change 0 ≤ RCLike.re (∫ z, (val (u,0) z : ℂ) * liftReal χ z ∂μ)
  rw [← integral_re (borelInt hμ.1 (borel hvu) (liftReal χ))]
  apply integral_nonneg
  intro z
  change 0 ≤ ((val (u,0) z : ℂ) * (χ z : ℂ)).re
  rw [← Complex.ofReal_mul,Complex.ofReal_re]
  by_cases ho : z ∈ Ω
  · exact mul_nonneg (by simpa [val] using (hb z ho).1) (hχ z)
  simp [image_eq_zero_of_notMem_tsupport (fun h => ho (χ.tsupport_subset h))]

open CoefficientMass in
include hn ht hc in
lemma energyEstimate (hu : BoundedPSH Ω u) (hb : ∀ z ∈ Ω, u z ∈ Set.Icc (0 : ℝ) 1)
    (χ : SmoothTest Ω ℝ) (hχ : ∀ z, 0 ≤ χ z)
    {μ : Measure (Cn n)} (hμ : IsTraceMeasure n (grad S (u,0) (u,0)) μ) :
    ‖traceAction n (grad S (u,0) (u,0)) (liftReal χ)‖ ≤
    ‖Gradient.weight (posSquare u) S
      (dd (constantTest (wedgePower (beta n) (n-n)) (liftReal χ)))‖ := by
  have eq : traceAction n (grad S (u,0) (u,0)) (liftReal χ) =
      ((∫ z, χ z ∂μ : ℝ) : ℂ) := by
    rw [hμ.2,← integral_complex_ofReal]
    rfl
  have e : ‖traceAction n (grad S (u,0) (u,0)) (liftReal χ)‖ =
      (traceAction n (grad S (u,0) (u,0)) (liftReal χ)).re := by
    rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg hχ),
      Complex.ofReal_re]
  rw [e]
  have ht' := termNonneg hn ht hc hu hb χ hχ
  unfold traceAction at *
  rw [formula,currentDDcAction, show Gradient.weight _ _ _ = _ from squareAction hn ht hc hu hb
    (dd (constantTest (wedgePower (beta n) (n-n)) (liftReal χ)))]
  simp only [Complex.div_ofNat_re,Complex.sub_re]
  linarith [Complex.re_le_norm (Gradient.weight (posSquare u) S
    (dd (constantTest (wedgePower (beta n) (n-n)) (liftReal χ)))),
    norm_nonneg (Gradient.weight (posSquare u) S
    (dd (constantTest (wedgePower (beta n) (n-n)) (liftReal χ))))]

open CoefficientMass in
theorem localEnergy : LocalEnergy := by
  intro n hn Ω p q hp L K hl hk ho hi
  let V : Opens (Cn n) := ⟨interior K,isOpen_interior⟩
  have hv : V ≤ Ω := Set.Subset.trans interior_subset ho
  obtain ⟨χ,hχ,he⟩ := PositiveMeasure.cutoff (U := V) hl hi
  let θ := wedgePower (beta n) (n-n)
  let ψ := dd (constantTest θ (liftReal χ))
  let ξ := D04.extend hv χ
  let φ := dd (constantTest θ (liftReal ξ))
  have eq : ∀ z, testAt φ z = testAt ψ z := ddNatural (fun _ => rfl)
  have hs : testSupport ψ ⊆ interior K := supportSub ψ
  obtain ⟨C,hC,hbound⟩ := D04.testBound hn (n-1) hk ho ψ (hs.trans interior_subset)
  obtain ⟨D,hD,_,hmass⟩ := D04.mass hn p q (by omega) (testSupport ψ) K
    (compactSupport ψ).measurableSet hk ho (by rw [(compactSupport ψ).isClosed.closure_eq]; exact hs)
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro T S ht hc us len hus hr τ hτ b hb h
  have hs' := (recursiveExists hn ht hc us (by omega) hus).2 _ hr
  rw [show p + us.length = n-1 by omega] at hs'
  have hu : BoundedPSH Ω b := ⟨hb,fun _ _ sub => ⟨1,fun z hz => by
    rw [abs_of_nonneg (h z (sub hz)).1]; exact (h z (sub hz)).2⟩⟩
  have valB : Valid Ω (b,0) := ⟨hu,zeroBounded Ω⟩
  have pos := (laws hn hs'.1 hs'.2 _ _ valB valB).2.2.2.1
  refine ⟨pos,existsTrace hn pos,?_⟩
  intro μ hμ
  have low := D04.lower hμ hl.measurableSet (hμ.1.2 L hl (hi.trans hv)).1 ξ
    (fun z => (hχ z).1) he
  have est := energyEstimate hn hs'.1 hs'.2 hu h ξ (fun z => (hχ z).1) hμ
  obtain ⟨hsq,hsup⟩ := boundedSquare hu h
  obtain ⟨M,hM⟩ := potential hs'.1 hsq
  have hw : PotentialProduct (posSquare b) S (Gradient.weight (posSquare b) S) :=
    borelPotential (Classical.epsilon_spec ⟨M,hM.1⟩)
  obtain ⟨σ,hσ,bound⟩ := hbound hs'.1 hsq hw φ eq
  rw [show n-1 = p+q by omega] at hσ
  have mass := hmass ht hc us len hus hr τ σ hτ hσ
  refine low.trans (est.trans (bound.trans ?_))
  have c : C * compactSup K (posSquare b) ≤ C :=
    mul_le_of_le_one_right hC.le (hsup K ho)
  apply (mul_le_mul_of_nonneg_right c measureReal_nonneg).trans
  exact (mul_le_mul_of_nonneg_left mass hC.le).trans (le_of_eq (by ring))

theorem gradientProducts : GradientProducts :=
  ⟨construction,convergence,laws,integrationByParts,localEnergy⟩

end FourVolumes.AN05.Gradient
