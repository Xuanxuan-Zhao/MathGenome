import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D04_MAX
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Capacity
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D04_MONOTONE
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Batteries.Tactic.OpenPrivate

noncomputable section
open TopologicalSpace Filter MeasureTheory Finset
open scoped Topology ComplexConjugate ENNReal
namespace FourVolumes.AN05.BedfordTaylor
open Recursive FormCalculus StrongCone CoefficientMass
open private regularize localBound from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D04_MONOTONE
open private maxPsh from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PSHClosure
namespace MaxLocal
variable {n m : ℕ} {Ω V : Opens (Cn n)} {T S M : Current Ω} {u v : Cn n → ℝ}

-- Work with the top coefficient in complex coordinates. The fixed nonzero
-- conversion factor to the Euclidean frame cancels from both sides.
def phase : ℕ → ℂ
  | 0 => 1
  | k+1 => Complex.I * (-1)^k * phase k

lemma phase_ne (m : ℕ) : phase m ≠ 0 := by
  induction m with
  | zero => simp [phase]
  | succ m ih => simp [phase,ih,Complex.I_ne_zero]

lemma square (a : Fin m → Cn n) :
    ∃ d : Idx n → ℂ, ∀ I J : Idx n, I.card = m → J.card = m →
      elementaryProduct a I J = phase m * d I * conj (d J) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 1,fun I J hi hj => ?_⟩
    simp [card_eq_zero.mp hi,card_eq_zero.mp hj,elementaryProduct,wedgeProduct,
      unitForm,basisForm,phase]
  | succ m ih =>
    let b := fun i : Fin m => a i.succ
    obtain ⟨d,hd⟩ := ih b
    refine ⟨fun I => ∑ i ∈ I, a 0 i * rankSign i I * d (I.erase i),?_⟩
    intro I J hi hj
    have e : elementaryProduct a = w (positivePair (a 0)) (elementaryProduct b) := by
      simp [elementaryProduct,wedgeProduct,List.ofFn_succ,b]
      rfl
    have pair (i j : Fin n) (c : Form n) :
        w (w (dz i) (dzBar j)) c = leftWedge (dz i) (leftWedge (dzBar j) c) :=
      W_z1 (LinearMap.mul ℂ ℂ) (dzBar j) c i
    have pe : positivePair (a 0) = Complex.I • w (∑ i, a 0 i • dz i)
        (∑ j, conj (a 0 j) • dzBar j) := rfl
    rw [e,pe]
    simp only [map_smul,map_sum,LinearMap.sum_apply,LinearMap.smul_apply, pair,
      Pi.smul_apply,smul_eq_mul,Finset.sum_apply,createZ,createBar,map_mul]
    simp only [mul_ite,mul_zero,sum_ite_mem,univ_inter, mul_sum, sum_mul]
    refine (sum_subset (subset_univ J) (fun j _ hj => by simp [hj])).symm.trans ?_
    apply sum_congr rfl
    intro j hj'
    simp only [ite_eq_left hj']
    apply sum_congr rfl
    intro i hi'
    have ei : (I.erase i).card = m := by rw [card_erase_of_mem hi',hi]; omega
    have ej : (J.erase j).card = m := by rw [card_erase_of_mem hj',hj]; omega
    rw [hd _ _ ei ej,ei,phase]
    simp only [rankSign,map_pow,map_neg,map_one]
    ring

def integ (Ω : Opens (Cn n)) : ScalarDistribution Ω ℂ :=
  regularDistribution Ω (fun _ => 1) (by unfold lebesgueVolume; exact locallyIntegrableOn_const _)

lemma evalInteg (f : SmoothTest Ω ℂ) : integ Ω f = ∫ z, f z := by
  unfold integ regularDistribution
  rw [TestFunction.integralAgainstBilinCLM_eq_integral]
  simp [lebesgueVolume]
  unfold lebesgueVolume; exact locallyIntegrableOn_const _

def seed (Ω : Opens (Cn n)) : Current Ω :=
  (phase n)⁻¹ • (integ Ω).comp
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Idx n => SmoothTest Ω ℂ) univ).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Idx n => Idx n → SmoothTest Ω ℂ) univ))

lemma evalSeed (φ : TestForm Ω) :
    seed Ω φ = (phase n)⁻¹ * integ Ω (φ univ univ) := rfl

lemma positive (Ω : Opens (Cn n)) : PositiveCurrent 0 (seed Ω) := by
  refine ⟨⟨Nat.zero_le _,Nat.zero_le _,fun φ => by simp [evalSeed,typePart]⟩,?_⟩
  intro φ hφ
  simp only [Nat.sub_zero] at hφ
  let f := φ univ univ
  have h (z : Cn n) : ((phase n)⁻¹ * f z).im = 0 ∧ 0 ≤ ((phase n)⁻¹ * f z).re := by
    by_cases hz : z ∈ Ω
    · obtain ⟨k,c,a,hc,he⟩ := hφ.2 z hz
      have e := congrFun (congrFun he univ) univ
      change f z = _ at e
      rw [e]
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
      choose d hd using fun i => square (a i)
      have eq (i : Fin k) : (phase n)⁻¹ * ((c i : ℂ) * elementaryProduct (a i) univ univ) =
          ↑(c i * Complex.normSq (d i univ)) := by
        rw [hd i _ _ (by simp) (by simp), Complex.ofReal_mul,← Complex.mul_conj]
        field_simp [phase_ne]
      simp only [eq,Complex.im_sum,Complex.re_sum,Complex.ofReal_im,Complex.ofReal_re,sum_const_zero]
      exact ⟨trivial,sum_nonneg fun i _ => mul_nonneg (hc i) (Complex.normSq_nonneg _)⟩
    have e : f z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (f.tsupport_subset h))
    simp [e]
  rw [evalSeed,evalInteg,← integral_const_mul]
  have hi := (f.continuous.integrable_of_hasCompactSupport (μ := volume)
    f.hasCompactSupport).const_mul (phase n)⁻¹
  exact ⟨(integral_im hi).symm.trans (by change (∫ z, ((phase n)⁻¹ * f z).im) = 0; simp [fun z => (h z).1]),
    le_trans (integral_nonneg fun z => (h z).2) (integral_re hi).le⟩

lemma derivZero (v : Cn n) (f : SmoothTest Ω ℂ) :
    integ Ω (TestFunction.lineDerivCLM ℂ v f) = 0 := by
  let g : SmoothTest Ω ℂ := TestFunction.lineDerivCLM ℂ v f
  have e : ⇑g = fun z => fderiv ℝ f z v := by
    funext z
    rw [show g = _ from rfl, Distributions.testDeriv_apply,
      (f.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv]
  have hi := g.continuous.integrable_of_hasCompactSupport (μ := volume) g.hasCompactSupport
  rw [e] at hi
  rw [evalInteg, e]
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => (1:ℂ)) (g := ⇑f) (v := v)
    (by simp) (by simpa using hi)
    (by simpa using f.continuous.integrable_of_hasCompactSupport (μ := volume) f.hasCompactSupport)
    (fun _ _ => differentiableAt_const _) (fun z _ => f.contDiff.differentiable (by simp) z)

lemma closed (Ω : Opens (Cn n)) : ClosedCurrent (seed Ω) := by
  intro φ
  rw [← splitD,evalSeed]
  simp [testD,formDerivative,Finset.sum_apply,leftWedge,wedgeWith,testX,testY,derivZero]

def coeff (n : ℕ) := (frameMat n).det * phase n

lemma unitEval (φ : TestForm Ω) :
    unitCurrent Ω φ = coeff n * seed Ω φ := by
  rw [Capacity.unitCurrent_apply,evalSeed,evalInteg]
  have e (z : Cn n) : topEvaluation φ z = (frameMat n).det * φ univ univ z := by
    refine Eq.trans ?_ (topEval (testAt φ z))
    let L : SmoothTest Ω ℂ →ₗ[ℂ] ℂ := ⟨⟨fun f => f z,fun _ _ => rfl⟩,fun _ _ => rfl⟩
    change L (topEvaluation φ) = _
    unfold topEvaluation evalForm
    simp only [map_sum]
    apply sum_congr rfl; intro I _; apply sum_congr rfl; intro J _; split <;> rfl
  simp_rw [e]
  rw [integral_const_mul]
  unfold coeff lebesgueVolume
  field_simp [phase_ne]

lemma recCompare {R Q : Current V} {c : ℂ} {k : ℕ}
    (base : ∀ (φ : TestForm Ω) (ψ : TestForm V),
      (∀ z, testAt φ z = testAt ψ z) → T φ = c * R ψ)
    (hv : BoundedPSH V v) (he : Set.EqOn u v V)
    (hs : RecursiveProduct T (List.replicate k u) S)
    (hq : RecursiveProduct R (List.replicate k v) Q) :
    ∀ (φ : TestForm Ω) (ψ : TestForm V),
      (∀ z, testAt φ z = testAt ψ z) → S φ = c * Q ψ := by
  induction k generalizing S Q with
  | zero =>
    change S = T at hs
    change Q = R at hq
    rwa [hs,hq]
  | succ k ih =>
    rw [List.replicate_succ,RecursiveProduct] at hs hq
    obtain ⟨A,B,ha,hb,es⟩ := hs
    obtain ⟨D,E,hd,hf,eq⟩ := hq
    intro φ ψ e
    rw [es,eq]
    have de := ddNatural e
    obtain ⟨g,hg,-⟩ := approx (compactSupport (dd ψ)) (supportSub _) hv
    have hg' : ApproxOn (testSupport (dd φ)) u g := by
      rw [supportEq de]
      exact ⟨hg.1,hg.2.1,fun z hz => by rw [he (supportSub _ hz)]; exact hg.2.2 z hz⟩
    refine tendsto_nhds_unique (hb.2 (dd φ) g hg') (((hf.2 (dd ψ) g hg).const_mul c).congr ?_)
    intro i
    symm
    apply ih ha hd
    intro z
    funext I J
    simp only [testAt,scale_apply]
    rw [show dd φ I J z = dd ψ I J z from congrFun (congrFun (de z) I) J]

lemma seedEq (φ : TestForm Ω) (ψ : TestForm V) (e : ∀ z, testAt φ z = testAt ψ z) :
    seed Ω φ = seed V ψ := by
  rw [evalSeed,evalSeed,evalInteg,evalInteg]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun z => congrFun (congrFun (e z) univ) univ)

variable {μ ν : Measure (Cn n)}
lemma scaledTrace (h : V ≤ Ω) (hu : IsMongeAmpere Ω u μ) {R : Current V}
    (hr : RecursiveProduct (seed V) (List.replicate n u) R)
    (f : SmoothTest V ℂ) :
    coeff n * traceAction n R f = ∫ z, f z ∂μ := by
  obtain ⟨-,hb,S,hs,ht⟩ := hu
  let g : SmoothTest Ω ℂ := ⟨f,f.contDiff,f.hasCompactSupport,f.tsupport_subset.trans h⟩
  have e := recCompare (c := coeff n) (fun φ ψ he => by rw [unitEval,seedEq φ ψ he])
    (localBound hb h) (Set.eqOn_refl _ _) hs hr
  exact (e (constantTest (wedgePower (beta n) (n-n)) g)
    (constantTest (wedgePower (beta n) (n-n)) f) (fun _ => rfl)).symm.trans (ht.2 g)

def FiniteInside (Ω : Opens (Cn n)) (μ : Measure (Cn n)) :=
  ∀ K, IsCompact K → K ⊆ (Ω : Set _) → μ K < ∞

lemma onOpens (ho : IsOpen (Ω : Set (Cn n)))
    (h : ∀ U : Set (Cn n), IsOpen U → IsCompact (closure U) → closure U ⊆ Ω →
      μ.restrict U = ν.restrict U) : μ.restrict Ω = ν.restrict Ω := by
  have := ho.locallyCompactSpace
  let L := CompactExhaustion.choice (Ω : Set (Cn n))
  choose K hk hi hs using fun i =>
    exists_compact_between ((L.isCompact i).image continuous_subtype_val) ho
      (Set.image_subset_iff.mpr fun z _ => z.property)
  have e : (Ω : Set (Cn n)) = ⋃ i, interior (K i) := by
    apply Set.Subset.antisymm _ (Set.iUnion_subset fun i => interior_subset.trans (hs i))
    intro z hz
    obtain ⟨i,hi'⟩ := L.exists_mem ⟨z,hz⟩
    exact Set.mem_iUnion.mpr ⟨i,hi i ⟨⟨z,hz⟩,hi',rfl⟩⟩
  rw [e,Measure.restrict_iUnion_congr]
  intro i
  have hsub := closure_minimal interior_subset (hk i).isClosed
  exact h _ isOpen_interior ((hk i).of_isClosed_subset isClosed_closure hsub) (hsub.trans (hs i))

lemma smoothExt (hm : FiniteInside Ω μ) (hn : FiniteInside Ω ν)
    (e : ∀ f : SmoothTest Ω ℝ, (∫ z, f z ∂μ) = ∫ z, f z ∂ν) :
    μ.restrict Ω = ν.restrict Ω := by
  apply onOpens Ω.isOpen
  intro U ho hk hs
  have fin {ρ : Measure (Cn n)} (hr : FiniteInside Ω ρ) : ρ U < ∞ :=
    lt_of_le_of_lt (measure_mono subset_closure) (hr _ hk hs)
  apply Measure.ext_of_generateFrom_of_iUnion {s | IsOpen s} (fun _ => Set.univ)
    BorelSpace.measurable_eq isPiSystem_isOpen (by simp only [Set.iUnion_const]) (fun _ => isOpen_univ)
    (fun _ => by rw [Measure.restrict_apply_univ]; exact (fin hm).ne)
  intro s h
  change IsOpen s at h
  let A := s ∩ U
  have ha : IsOpen A := h.inter ho
  have sub : A ⊆ U := Set.inter_subset_right
  obtain ⟨χ,hχ,hl⟩ := CollarIntegral.cutoffs ha ((sub.trans subset_closure).trans hs)
    isCompact_empty (Set.empty_subset _)
  have lim {ρ : Measure (Cn n)} (hr : FiniteInside Ω ρ) :
      Tendsto (fun k => ∫ z, χ k z ∂ρ) atTop (𝓝 (ρ.real A)) := by
    have hi : IntegrableOn (fun _ => (1:ℝ)) A ρ :=
      integrableOn_const (lt_of_le_of_lt (measure_mono sub) (fin hr)).ne
    have eq (k) : (∫ z, χ k z ∂ρ) = ∫ z in A, χ k z ∂ρ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact by_contra fun he => hz ((hχ k).2.1 (subset_tsupport _ he))
    simp_rw [eq]
    rw [← setIntegral_one_eq_measureReal]
    refine tendsto_integral_of_dominated_convergence _ (fun k =>
      (χ k).continuous.aestronglyMeasurable) hi ?_ ?_
    · exact fun k => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs,abs_of_nonneg ((hχ k).1 z).1]
        exact ((hχ k).1 z).2
    filter_upwards [ae_restrict_mem ha.measurableSet] with z hz
    exact tendsto_const_nhds.congr' ((hl z hz).mono fun k he => he.symm)
  rw [Measure.restrict_apply h.measurableSet,Measure.restrict_apply h.measurableSet]
  exact (ENNReal.toReal_eq_toReal_iff'
    (lt_of_le_of_lt (measure_mono sub) (fin hm)).ne
    (lt_of_le_of_lt (measure_mono sub) (fin hn)).ne).mp
      (tendsto_nhds_unique ((lim hm).congr fun i => e (χ i)) (lim hn))

lemma radon (hu : IsMongeAmpere Ω u μ) : RadonOn Ω μ := by
  obtain ⟨-, -, _, -, ht⟩ := hu
  exact ht.1

lemma scaledWeight (h : V ≤ Ω) (hu : IsMongeAmpere Ω u μ) {R N : Current V}
    (hr : RecursiveProduct (seed V) (List.replicate n u) R)
    (hv : BoundedPSH V v) (hp : PotentialProduct v R N) (χ : SmoothTest V ℝ) :
    coeff n * traceAction n N (liftReal χ) = ↑(mass μ χ v) := by
  let f := liftReal χ
  let θ := wedgePower (beta n) (n-n)
  let φ := constantTest θ f
  obtain ⟨g,hg,-⟩ := approx ((compactSupport φ).union f.hasCompactSupport)
    (Set.union_subset (supportSub _) f.tsupport_subset) hv
  choose t ht using fun k => smoothTestMul (Ω := V) (hg.1 k).contDiffOn f
  have eq (k) : coeff n * R (scaleTest (g k) (hg.1 k) φ) = ∫ z, t k z ∂μ := by
    rw [← scaledTrace h hu hr]
    congr 1
    unfold traceAction
    apply congrArg R
    funext I J
    apply TestFunction.ext
    intro z
    rw [scale_apply]
    change _ * (θ I J * f z) = θ I J * t k z
    rw [ht]; ring
  have hl := (hp.2 φ g (approxMono hg Set.subset_union_left)).const_mul (coeff n)
  simp_rw [eq] at hl
  unfold mass
  rw [← integral_complex_ofReal]
  refine tendsto_nhds_unique hl ?_
  obtain ⟨C,hC⟩ := hg.2.1
  have hi : Integrable f μ := testIntegrable (radon hu) (liftReal (D04.extend h χ))
  refine tendsto_integral_of_dominated_convergence (fun z => C * ‖f z‖)
    (fun k => (t k).continuous.aestronglyMeasurable) (hi.norm.const_mul _) ?_ ?_
  · intro k
    refine Eventually.of_forall fun z => ?_
    rw [ht,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    by_cases hz : f z = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_right (hC k z (Or.inr (subset_tsupport _ hz))) (norm_nonneg _)
  refine Eventually.of_forall fun z => ?_
  simp_rw [ht]
  rw [mul_comm,Complex.ofReal_mul]
  by_cases hz : f z = 0
  · change Tendsto _ _ (𝓝 (_ * f z))
    simp [hz]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (hg.2.2 z (Or.inr (subset_tsupport _ hz)))).mul tendsto_const_nhds

def ProductTrace (Ω : Opens (Cn n)) (u : Cn n → ℝ) (μ : Measure (Cn n)) :=
  ∃ S, RecursiveProduct (seed Ω) (List.replicate n u) S ∧ IsTraceMeasure n S μ

lemma data (hn : 1 ≤ n) (hu : BoundedPSH Ω u) :
    (∃! S, RecursiveProduct (seed Ω) (List.replicate n u) S) ∧
    ∃ μ, ProductTrace Ω u μ := by
  obtain ⟨he,hp⟩ := recursiveExists hn (positive Ω) (closed Ω) (List.replicate n u)
    (by simp) (by intro b hb; obtain ⟨-,rfl⟩ := List.mem_replicate.mp hb; exact hu)
  refine ⟨he,?_⟩
  obtain ⟨S,hs,-⟩ := he
  have ht := (hp S hs).1
  simp only [List.length_replicate,zero_add] at ht
  obtain ⟨μ,hm⟩ := existsTrace hn ht
  exact ⟨μ,S,hs,hm⟩

lemma traceRadon (h : ProductTrace Ω u μ) : RadonOn Ω μ := by
  obtain ⟨_,_,ht⟩ := h
  exact ht.1

lemma localTrace (hn : 1 ≤ n) (h : V ≤ Ω) 
    (hv : BoundedPSH Ω v) (he : Set.EqOn u v V)
    (hm : ProductTrace Ω u μ) (hr : ProductTrace Ω v ν) :
    μ.restrict V = ν.restrict V := by
  refine smoothExt (fun K hk hs => ((traceRadon hm).2 K hk (hs.trans h)).1)
    (fun K hk hs => ((traceRadon hr).2 K hk (hs.trans h)).1) ?_
  obtain ⟨A,ha,ht⟩ := hm
  obtain ⟨B,hb,hs⟩ := hr
  have hv' := localBound hv h
  obtain ⟨R,hR,-⟩ := (data hn hv').1
  intro f
  let g := liftReal (D04.extend h f)
  let φ := constantTest (wedgePower (beta n) (n-n)) g
  let ψ := constantTest (wedgePower (beta n) (n-n)) (liftReal f)
  have base : ∀ (a : TestForm Ω) (b : TestForm V), (∀ z, testAt a z = testAt b z) →
      seed Ω a = 1 * seed V b := fun a b e => by rw [one_mul,seedEq a b e]
  have e : A φ = B φ :=
    (recCompare base hv' he ha hR φ ψ (fun _ => rfl)).trans
      (recCompare base hv' (Set.eqOn_refl _ _) hb hR φ ψ (fun _ => rfl)).symm
  have q := (ht.2 g).symm.trans (e.trans (hs.2 g))
  change (∫ z, (f z : ℂ) ∂μ) = ∫ z, (f z : ℂ) ∂ν at q
  rwa [integral_complex_ofReal,integral_complex_ofReal,Complex.ofReal_inj] at q

lemma convergence (h : V ≤ Ω) {a b : PotentialSequence n}
    (ha : DecreasingPSH V a) (hb : DecreasingPSH V b)
    (hm : IsMongeAmpere Ω a.2 μ) {τ : ℕ → Measure (Cn n)}
    (ht : ∀ k, ProductTrace V (a.1 k) (τ k)) (χ : SmoothTest V ℝ) :
    Tendsto (fun k => coeff n * (mass (τ k) χ (b.1 k) : ℂ))
      atTop (𝓝 (mass μ χ b.2 : ℂ)) := by
  obtain ⟨A,W,R,N,hA,hR,hW,hN,-,hl⟩ :=
    weightedConvergence hm.1 (positive V) (closed V) b (List.replicate n a)
      (by simp) hb (by intro x hx; obtain ⟨-,rfl⟩ := List.mem_replicate.mp hx; exact ha)
  simp only [List.map_replicate] at hA hR
  rw [← scaledWeight h hm hR hb.2.1 hN]
  refine ((hl (constantTest (wedgePower (beta n) (n-n)) (liftReal χ))).const_mul
    (coeff n)).congr ?_
  intro k
  obtain ⟨S,hs,hts⟩ := ht k
  have eq := (data hm.1 (term ha k)).1.unique hs (hA k)
  subst S
  change coeff n * traceAction n (W k) (liftReal χ) = _
  rw [CollarIntegral.traceMul hts (term hb k) (hW k)]
  unfold mass
  rw [← integral_complex_ofReal]
  simp [liftReal,mul_comm]

lemma maxBound (hu : BoundedPSH Ω u) (hv : BoundedPSH Ω v) :
    BoundedPSH Ω (fun z => max (u z) (v z)) := by
  constructor
  · have e (x y : ℝ) : (↑(max x y) : EReal) = max (x : EReal) (y : EReal) :=
      (show Monotone (fun t : ℝ => (t : EReal)) from
        fun _ _ h => EReal.coe_le_coe_iff.mpr h).map_max
    simp only [e]
    exact maxPsh hu.1 hv.1
  intro K hk hs
  obtain ⟨C,hC⟩ := hu.2 K hk hs
  obtain ⟨D,hD⟩ := hv.2 K hk hs
  refine ⟨max C D,fun z hz => ?_⟩
  dsimp only
  rcases le_total (u z) (v z) with h|h
  · rw [max_eq_right h]; exact (hD z hz).trans (le_max_right _ _)
  · rw [max_eq_left h]; exact (hC z hz).trans (le_max_left _ _)

def gap (u v : Cn n → ℝ) (z : Cn n) := ENNReal.ofReal (max (u z) (v z) - u z)

lemma gapMeas (hm : RadonOn Ω μ) (hu : BoundedPSH Ω u) (hv : BoundedPSH Ω v) :
    AEMeasurable (gap u v) μ := by
  have aux {w : Cn n → ℝ} (hw : BoundedPSH Ω w) : AEMeasurable w μ :=
    (Complex.continuous_re.comp_aestronglyMeasurable (borelMeasurable hm (borel hw))).aemeasurable
  exact ((aux (maxBound hu hv)).sub (aux hu)).ennreal_ofReal

lemma gapFinite (hm : RadonOn Ω μ) (hu : BoundedPSH Ω u) (hv : BoundedPSH Ω v) :
    FiniteInside Ω (μ.withDensity (gap u v)) := by
  intro K hk hs
  obtain ⟨C,hC⟩ := hu.2 K hk hs
  obtain ⟨D,hD⟩ := (maxBound hu hv).2 K hk hs
  rw [withDensity_apply _ hk.measurableSet]
  refine lt_of_le_of_lt (setLIntegral_mono' hk.measurableSet
    (g := fun _ => ENNReal.ofReal (D+C)) ?_) ?_
  · intro z hz
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (hC z hz)).1,(abs_le.mp (hD z hz)).2]
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hm.2 K hk hs).1

lemma gapEval (hm : RadonOn Ω μ) (hu : BoundedPSH Ω u) (hv : BoundedPSH Ω v)
    (χ : SmoothTest Ω ℝ) :
    (∫ z, χ z ∂μ.withDensity (gap u v)) =
      mass μ χ (fun z => max (u z) (v z)) - mass μ χ u := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ (gapMeas hm hu hv)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  unfold mass
  rw [← integral_sub (massInt hm (maxBound hu hv) χ) (massInt hm hu χ)]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [gap,ENNReal.toReal_ofReal (sub_nonneg.mpr (le_max_left (u z) (v z))),smul_eq_mul]
  ring

lemma cancelGap (hm : RadonOn Ω μ) (hu : BoundedPSH Ω u) (hv : BoundedPSH Ω v) :
    (μ.withDensity (gap u v)).withDensity (gap u v)⁻¹ =
      μ.restrict {z | z ∈ Ω ∧ u z < v z} := by
  have h := gapMeas hm hu hv
  have hs : MeasurableSet {z | z ∈ Ω ∧ u z < v z} := by
    have aux {w : Cn n → ℝ} (hw : BoundedPSH Ω w) :
        Measurable (fun z : (Ω : Set (Cn n)) => w z) :=
      Complex.continuous_re.measurable.comp (borel hw).1
    have he := (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet).measurableSet_image'
      (measurableSet_lt (aux hu) (aux hv))
    convert he using 1
    ext z
    simp [and_comm]
  rw [← withDensity_mul₀ (g := (gap u v)⁻¹) h h.fun_inv,← withDensity_indicator_one hs]
  apply withDensity_congr_ae
  have ha : ∀ᵐ z ∂μ, z ∈ Ω := by
    rw [← hm.1]; exact ae_restrict_mem Ω.isOpen.measurableSet
  filter_upwards [ha] with z hz
  by_cases he : u z < v z
  · rw [Set.indicator_of_mem (show z ∈ {z | z ∈ Ω ∧ u z < v z} from ⟨hz,he⟩)]
    exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr
      (sub_pos.mpr (lt_max_of_lt_right he))).ne' ENNReal.ofReal_ne_top
  simp [gap,hz,he,max_eq_left (le_of_not_gt he)]

lemma smoothGap (hn : 1 ≤ n) (hu : BoundedPSH Ω u) (hv : BoundedPSH Ω v)
    (cu : ContinuousOn u Ω) (cv : ContinuousOn v Ω)
    (hm : ProductTrace Ω (fun z => max (u z) (v z)) μ) (ht : ProductTrace Ω v ν)
    (χ : SmoothTest Ω ℝ) :
    mass μ χ (fun z => max (u z) (v z)) - mass μ χ u =
      mass ν χ (fun z => max (u z) (v z)) - mass ν χ u := by
  let V : Opens (Cn n) := ⟨{z | z ∈ Ω ∧ u z < v z},by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨hz,hz'⟩
    have h := Ω.isOpen.mem_nhds hz
    exact inter_mem h ((cu.continuousAt h).eventually_lt (cv.continuousAt h) hz')⟩
  have e := localTrace (V := V) hn (fun _ h => h.1) hv
    (fun z hz => max_eq_right hz.2.le) hm ht
  let F := fun z => χ z * max (u z) (v z) - χ z * u z
  have eq {ρ : Measure (Cn n)} (hr : RadonOn Ω ρ) :
      mass ρ χ (fun z => max (u z) (v z)) - mass ρ χ u = ∫ z in V, F z ∂ρ := by
    unfold mass
    rw [← integral_sub (massInt hr (maxBound hu hv) χ) (massInt hr hu χ)]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    by_cases h : z ∈ Ω
    · have he : v z ≤ u z := le_of_not_gt fun hlt => hz ⟨h,hlt⟩
      simp [F,max_eq_left he]
    have he : χ z = 0 := image_eq_zero_of_notMem_tsupport fun h' => h (χ.tsupport_subset h')
    simp [F,he]
  rw [eq (traceRadon hm),eq (traceRadon ht),e]

lemma maxSeq {a b : PotentialSequence n} (ha : DecreasingPSH V a) (hb : DecreasingPSH V b) :
    DecreasingPSH V ((fun k z => max (a.1 k z) (b.1 k z)),fun z => max (a.2 z) (b.2 z)) := by
  refine ⟨fun k => (maxBound (term ha k) (term hb k)).1, maxBound ha.2.1 hb.2.1,?_⟩
  intro z hz
  obtain ⟨d,e⟩ := ha.2.2 z hz
  obtain ⟨f,g⟩ := hb.2.2 z hz
  exact ⟨fun i j h => max_le_max (d h) (f h), e.max g⟩

lemma gapLimit (hu : BoundedPSH Ω u) (hv : IsMongeAmpere Ω v ν)
    (hw : IsMongeAmpere Ω (fun z => max (u z) (v z)) μ)
    (χ : SmoothTest Ω ℝ) :
    mass μ χ (fun z => max (u z) (v z)) - mass μ χ u =
      mass ν χ (fun z => max (u z) (v z)) - mass ν χ u := by
  obtain ⟨K,hk,hi,hs⟩ := exists_compact_between χ.hasCompactSupport Ω.isOpen χ.tsupport_subset
  let U : Opens (Cn n) := ⟨interior K,isOpen_interior⟩
  have sub : closure (U : Set (Cn n)) ⊆ K := closure_minimal interior_subset hk.isClosed
  have hc := hk.of_isClosed_subset isClosed_closure sub
  have h : U ≤ Ω := Set.Subset.trans interior_subset hs
  let f : SmoothTest U ℝ := ⟨χ,χ.contDiff,χ.hasCompactSupport,hi⟩
  obtain ⟨x,hx,cx⟩ := regularize (V := U) hc (sub.trans hs) hu
  obtain ⟨y,hy,cy⟩ := regularize (V := U) hc (sub.trans hs) hv.2.1
  let w : PotentialSequence n :=
    (fun k z => max (x k z) (y k z),fun z => max (u z) (v z))
  have hd : DecreasingPSH U w := maxSeq hx hy
  choose σ hσ using fun k => (data hv.1 (term hd k)).2
  choose τ hτ using fun k => (data hv.1 (term hy k)).2
  have L := (convergence h hd hd hw hσ f).sub (convergence h hd hx hw hσ f)
  have R := (convergence h hy hd hv hτ f).sub (convergence h hy hx hv hτ f)
  have e := tendsto_nhds_unique (L.congr (f₂ := fun k =>
      coeff n * (mass (τ k) f (w.1 k) : ℂ) - coeff n * (mass (τ k) f (x k) : ℂ))
      (fun k => by
        rw [← mul_sub,← mul_sub,← Complex.ofReal_sub,← Complex.ofReal_sub]
        exact congrArg (fun t : ℝ => coeff n * (t : ℂ))
          (smoothGap hv.1 (cx k).1 (cy k).1 (cx k).2.continuousOn (cy k).2.continuousOn
            (hσ k) (hτ k) f))) R
  rw [← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.ofReal_inj] at e
  exact e

lemma oneSide (hu : BoundedPSH Ω u) (hv : IsMongeAmpere Ω v ν)
    (hw : IsMongeAmpere Ω (fun z => max (u z) (v z)) μ) :
    μ.restrict {z | z ∈ Ω ∧ u z < v z} = ν.restrict {z | z ∈ Ω ∧ u z < v z} := by
  have hμ := radon hw
  have hν := radon hv
  have hb := hv.2.1
  have e := smoothExt (gapFinite hμ hu hb) (gapFinite hν hu hb) (fun χ => by
    rw [gapEval hμ hu hb,gapEval hν hu hb,gapLimit hu hv hw])
  rw [restrict_withDensity Ω.isOpen.measurableSet,restrict_withDensity Ω.isOpen.measurableSet,
    hμ.1,hν.1] at e
  rw [← cancelGap hμ hu hb,← cancelGap hν hu hb,e]

end MaxLocal

theorem strictMaxLocality_conditional : Expected.strictMaxLocality := by
  intro n Ω u v μ ν σ hu hv hw
  refine ⟨MaxLocal.oneSide hu.2.1 hv hw,MaxLocal.oneSide hv.2.1 hu ?_⟩
  simpa only [max_comm] using hw

end FourVolumes.AN05.BedfordTaylor

theorem _root_.«FourVolumes».«AN05».«BedfordTaylor».«strictMaxLocality» : _root_.«FourVolumes».«AN05».«Expected».«strictMaxLocality» :=
  @_root_.«FourVolumes».«AN05».«BedfordTaylor».«strictMaxLocality_conditional»
