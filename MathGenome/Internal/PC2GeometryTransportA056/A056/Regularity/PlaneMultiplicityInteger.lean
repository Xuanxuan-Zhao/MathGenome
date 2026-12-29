import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PlaneMultiplicityInteger
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.ProjectedMultiplicity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D03_CONSTANCY_IN_MEASURE
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FirstVariationData
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

noncomputable section
open MeasureTheory Filter Topology Metric Set
open scoped ENNReal ContDiff CompactlySupported RealInnerProductSpace
namespace A056.Projected
open LocalError Smoothing

variable {N m : ℕ} {U : ℕ → Set (E N)} {W : ∀ i, Varifold (U i) m}
  (P : G N m) (e : E m ≃ₗᵢ[ℝ] planeSubspace P) {b : ℝ}

/-- Obtain all scalar hypotheses on a fixed disk simultaneously on a tail. -/
lemma diskCounts (B : Disk m) (hi : ∀ i, (W i).IsIntegral)
    (hex : ∀ K : Set (E N), IsCompact K → ∀ᶠ i in atTop, K ⊆ U i)
    (hb : 0 ≤ b)
    (hv : VaguelyConverges atTop (fun i => ambient (W i)) (flat P e b)) :
    ∃ (n : ℕ) (f : ℕ → E m → ℝ) (C : ℝ),
      (∀ i, Integrable (f i)) ∧
      (∀ i, ∀ᵐ x ∂B.measure, ∃ z : ℤ, f i x = z) ∧
      (∀ i, (∫ x, ‖f i x‖) ≤ C) ∧
      (∀ i (φ : E m → ℝ), tsupport φ ⊆ B.domain →
        byFunction B.domain (f i) φ =
          ∫ x, φ x ∂projected P e 1 (ambient (W (i+n)))) ∧
      (∀ φ : E m → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ B.domain →
        Tendsto (fun i => byFunction B.domain (f i) φ) atTop (𝓝 (b * ∫ x, φ x))) := by
  let K := closedBall B.center B.radius
  have hk : IsCompact K := isCompact_closedBall _ _
  have hd : B.domain ⊆ K := ball_subset_closedBall
  obtain ⟨C,hC,hbnd⟩ := local_bound P e hex hv hk 1
  obtain ⟨n,hn⟩ := eventually_atTop.1 ((hex _ (compact_cylinder P e hk 1)).and hbnd)
  let ν := fun i : ℕ => projected P e 1 (ambient (W (i+n)))
  have hν (i : ℕ) : ∃ g : E m → ℝ≥0∞, AEMeasurable g volume ∧
      (∫⁻ x, g x) < ⊤ ∧ (∀ᵐ x ∂volume, ∃ k : ℕ, g x = k) ∧
      (ν i).restrict K = volume.withDensity g := by
    obtain ⟨M,θ,T,hw,ht⟩ := hi (i+n)
    exact ⟨_, projectionArea B.dim_pos _ hw ht P e K 1 hk one_pos (hn _ (Nat.le_add_left n i)).1⟩
  choose g hg hfin hint heq using hν
  let f := fun i x => (g i x).toReal
  have htop (i) := ae_lt_top' (hg i) (hfin i).ne
  have hpair (i) (φ : E m → ℝ) (hs : tsupport φ ⊆ B.domain) :
      byFunction B.domain (f i) φ = ∫ x, φ x ∂ν i := by
    have hz (x) (hx : x ∉ B.domain) : φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)
    unfold byFunction
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hz x hx,zero_smul]),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (μ := ν i)
        (f := φ) (fun x hx => hz x (mt (@hd x) hx)), heq,
      integral_withDensity_eq_integral_toReal_smul₀ (hg i) (htop i)]
    simp only [f, smul_eq_mul, mul_comm]
  refine ⟨n,f,C.toReal,fun i => integrable_toReal_of_lintegral_ne_top (hg i) (hfin i).ne,
    ?_, ?_, hpair, ?_⟩
  · intro i
    apply ae_restrict_of_ae
    filter_upwards [hint i] with x hx
    obtain ⟨k,hk⟩ := hx
    exact ⟨k, by simp [f,hk]⟩
  · intro i
    simp only [f, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    rw [integral_toReal (hg i) (htop i)]
    apply ENNReal.toReal_mono hC.ne
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← heq,
      Measure.restrict_apply_univ]
    exact (hn _ (Nat.le_add_left n i)).2
  · intro φ hc hcp hs
    have ht := weak_limit P e hex hv (h := 1) one_pos (⟨⟨φ,hc⟩,hcp⟩ : C_c(E m, ℝ))
    rw [integral_smul_measure, ENNReal.toReal_ofReal hb, smul_eq_mul] at ht
    exact (ht.comp (tendsto_add_atTop_nat n)).congr' (Eventually.of_forall fun i =>
      (hpair i φ hs).symm)

def projectedEquation (B : Disk m) (μ : Measure (E m))
    (g : LocalVectorMeasure B.domain (E m))
    (a : LocalVectorMeasure B.domain (Mat m)) : Prop :=
  ∀ (j : Fin m) (φ : E m → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ B.domain →
    (∫ y, -diff [axis j] φ y ∂μ) =
      byVector g φ j - ∑ k, byVector a (fun y => -diff [axis k] φ y) k j

lemma integerOfEquation (B : Disk m) (hi : ∀ i, (W i).IsIntegral)
    (hex : ∀ K : Set (E N), IsCompact K → ∀ᶠ i in atTop, K ⊆ U i)
    (hb : 0 ≤ b)
    (hv : VaguelyConverges atTop (fun i => ambient (W i)) (flat P e b))
    (g : ℕ → LocalVectorMeasure B.domain (E m))
    (a : ℕ → LocalVectorMeasure B.domain (Mat m))
    (hg : Small g) (ha : Small a)
    (he : ∀ᶠ i in atTop, projectedEquation B (projected P e 1 (ambient (W i))) (g i) (a i)) :
    ∃ z : ℤ, b = z := by
  obtain ⟨n,f,C,hf,hz,hC,hpair,hw⟩ := diskCounts P e B hi hex hb hv
  obtain ⟨l,hl⟩ := eventually_atTop.1 he
  let t := fun i : ℕ => i+l+n
  have ht : Tendsto t atTop atTop := (tendsto_add_atTop_nat n).comp (tendsto_add_atTop_nat l)
  have h : Data B.domain (fun i => f (i+l)) b (g ∘ t) (a ∘ t) := by
    refine ⟨fun i => (hf _).integrableOn.locallyIntegrableOn, ?_, ?_,
      fun K hk => (hg K hk).comp ht, fun K hk => (ha K hk).comp ht, ?_⟩
    · intro K _ _
      exact ⟨C,fun i => (setIntegral_le_integral (hf (i+l)).norm
        (ae_of_all _ fun x => norm_nonneg _)).trans (hC _)⟩
    · intro φ hc hcp hs
      exact (hw φ hc hcp hs).comp (tendsto_add_atTop_nat l)
    · intro i j φ hc hcp hs
      rw [hpair]
      · exact hl (i+l+n) (by omega) j φ hc hcp hs
      · exact (tsupport_comp_subset (g := fun x : ℝ => -x) neg_zero
          (fun y => fderiv ℝ φ y (axis j))).trans
          ((tsupport_fderiv_apply_subset ℝ (axis j)).trans hs)
  exact (constancy B h).2 fun i => hz _

def liftTest (χ : E N → ℝ) (φ : E m → ℝ) (j : Fin m) (x : E N) : E N :=
  (χ (perpProj P x) * φ (base P e x)) • (e (axis j) : E N)

lemma liftSupport {χ : E N → ℝ} {φ : E m → ℝ} (j : Fin m)
    (hχ : ∀ x, 2 ≤ ‖x‖ → χ x = 0) :
    tsupport (liftTest P e χ φ j) ⊆ closure (cylinder P e (tsupport φ) 2) := by
  apply closure_mono
  intro x hx
  constructor
  · apply subset_closure
    intro he
    exact hx (by simp [liftTest, show φ (base P e x) = 0 from he])
  · by_contra! hn
    exact hx (by simp [liftTest, hχ _ hn])

lemma divScalar {F : E N → ℝ} {x : E N} (hF : DifferentiableAt ℝ F x)
    (v : E N) (S : G N m) :
    tangentialDiv S (fun y => F y • v) x = fderiv ℝ F x (S.val v) := by
  unfold tangentialDiv
  rw [(hF.hasFDerivAt.smul_const v).fderiv]
  have he : (S.val.comp ((fderiv ℝ F x).smulRight v)).toLinearMap =
      (fderiv ℝ F x).toLinearMap.smulRight (S.val v) := by
    ext y
    simp
  rw [he,LinearMap.trace_smulRight]
  rfl

lemma axisExpansion (x : E m) : ∑ k, x k • axis k = x := by
  ext i
  simp [axis, Pi.single_apply, Finset.sum_apply]

lemma divLift {χ : E N → ℝ} {φ : E m → ℝ} (hχ : Differentiable ℝ χ)
    (hφ : Differentiable ℝ φ) (j : Fin m) (x : E N) (S : G N m) :
    tangentialDiv S (liftTest P e χ φ j) x =
      φ (base P e x) * fderiv ℝ χ (perpProj P x) (perpProj P (S.val (e (axis j)))) +
      ∑ k, diff [axis k] φ (base P e x) *
        (χ (perpProj P x) * base P e (S.val (e (axis j))) k) := by
  have h1 := (hχ _).hasFDerivAt.comp x (perpProj P).hasFDerivAt
  have h2 := (hφ _).hasFDerivAt.comp x (base P e).hasFDerivAt
  unfold liftTest
  change tangentialDiv S (fun y => ((χ ∘ perpProj P) * (φ ∘ base P e)) y • (e (axis j) : E N)) x = _
  rw [divScalar (h1.mul h2).differentiableAt, (h1.mul h2).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, Function.comp_apply, diff]
  have expand (L : E m →L[ℝ] ℝ) (v : E m) : L v = ∑ k, v k * L (axis k) := by
    calc
      _ = L (∑ k, v k • axis k) := by rw [axisExpansion]
      _ = _ := by simp [map_sum]
  rw [expand (fderiv ℝ φ (base P e x)), Finset.mul_sum]
  ring_nf
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

/-- The discarded part of a coefficient has small absolute integral, even
before pushforward. This includes coefficients with zero trace on the plane. -/
lemma coefficientError
    (hex : ∀ K : Set (E N), IsCompact K → ∀ᶠ i in atTop, K ⊆ U i)
    (hv : VaguelyConverges atTop (fun i => ambient (W i)) (flat P e b))
    {K : Set (Bundle N m)} (hk : IsCompact K)
    (F : Bundle N m → ℝ) (hF : Continuous F) (c : ℝ)
    (hc : ∀ x : E m, F ((e x : E N),P) = c) :
    let d := fun z => F z - w P 1 z * c
    (∀ᶠ i in atTop, IntegrableOn d K (ambient (W i))) ∧
    Tendsto (fun i => ∫ z in K, ‖d z‖ ∂ambient (W i)) atTop (𝓝 0) := by
  intro d
  have := plane_compact N m
  obtain ⟨ρ,hρ,hcomp,_,hb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    hk isOpen_univ (subset_univ _)
  let L := fun z : Bundle N m => |F z - J P z * c| + |J P z * c| * (‖perpProj P z.1‖ / 1)
  have hL : Continuous L := ((hF.sub ((j_cont P).mul continuous_const)).abs).add
    (((j_cont P).mul continuous_const).abs.mul
      (((perpProj P).continuous.comp continuous_fst).norm.div_const 1))
  let s : C_c(Bundle N m, ℝ) := ⟨⟨fun z => ρ z * L z, ρ.continuous.mul hL⟩,
    HasCompactSupport.mul_right (f := ⇑ρ) hcomp (f' := L)⟩
  have hs (z) : 0 ≤ s z := mul_nonneg (hb z).1 (by unfold L; positivity)
  have hu (z) (hz : z ∈ K) : ‖d z‖ ≤ s z := by
    change ‖d z‖ ≤ ρ z * L z
    rw [show ρ z = 1 from hρ hz, one_mul, Real.norm_eq_abs]
    exact discrepancy P 1 one_pos c F z
  have hm : Measurable d := hF.measurable.sub ((w_meas P 1).mul measurable_const)
  have ht := hv s
  have hz : (∫ z, s z ∂flat P e b) = 0 := by
    rw [flat_integral]
    have he : ∀ x : E m, s ((e x : E N),P) = 0 := by
      intro x
      change ρ ((e x : E N),P) * L ((e x : E N),P) = 0
      simp [L,hc,J,jac_self,normal_zero]
    simp [he]
  rw [hz] at ht
  have hi := eventual_integrable (V := W) hex s
  have hd : ∀ᶠ i in atTop, IntegrableOn d K (ambient (W i)) := by
    filter_upwards [hi] with i h
    exact h.integrableOn.mono' hm.aestronglyMeasurable
      ((ae_restrict_mem hk.measurableSet).mono hu)
  refine ⟨hd, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht (Eventually.of_forall fun i => integral_nonneg fun _ => norm_nonneg _) ?_⟩
  filter_upwards [hi,hd] with i h h'
  exact (integral_mono_ae h'.norm h.integrableOn
    ((ae_restrict_mem hk.measurableSet).mono hu)).trans
      (setIntegral_le_integral h (ae_of_all _ hs))

def cutoff (N : ℕ) : ContDiffBump (0 : E N) := ⟨1,2,one_pos,one_lt_two⟩

def normalTerm (j : Fin m) (z : Bundle N m) : ℝ :=
  fderiv ℝ (cutoff N) (perpProj P z.1) (perpProj P (z.2.val (e (axis j))))

def block (k j : Fin m) (z : Bundle N m) : ℝ :=
  cutoff N (perpProj P z.1) * base P e (z.2.val (e (axis j))) k

lemma normalContinuous (j : Fin m) : Continuous (normalTerm P e j) := by
  have hc : Continuous (fderiv ℝ (cutoff N)) :=
    (cutoff N).contDiff.continuous_fderiv (n := 1) one_ne_zero
  exact (hc.comp ((perpProj P).continuous.comp continuous_fst)).clm_apply
    ((perpProj P).continuous.comp
      ((continuous_subtype_val.comp continuous_snd).clm_apply continuous_const))

lemma blockContinuous (k j : Fin m) : Continuous (block P e k j) :=
  ((cutoff N).continuous.comp ((perpProj P).continuous.comp continuous_fst)).mul
    ((EuclideanSpace.proj k).continuous.comp ((base P e).continuous.comp
      ((continuous_subtype_val.comp continuous_snd).clm_apply continuous_const)))

lemma blockFlat (k j : Fin m) (x : E m) :
    block P e k j ((e x : E N),P) = axis j k := by
  simp only [block,normal_zero, (cutoff N).eventuallyEq_one.eq_of_nhds, Pi.one_apply,
    one_mul, ← base_apply P e, base_left]

lemma normalFlat (j : Fin m) (x : E m) :
    normalTerm P e j ((e x : E N),P) = 0 := by
  simp only [normalTerm, normal_zero, ← base_apply P e, base_left, map_zero]

def testRegion (B : Disk m) := closure (cylinder P e (closedBall B.center B.radius) 2)

lemma regionCompact (B : Disk m) : IsCompact (testRegion P e B) :=
  compact_cylinder P e (isCompact_closedBall _ _) _

lemma liftBound {B : Disk m} {φ : E m → ℝ} (hs : tsupport φ ⊆ B.domain) (j : Fin m) :
    tsupport (liftTest P e (cutoff N) φ j) ⊆ testRegion P e B := by
  refine (liftSupport P e j (fun x hx => (cutoff N).zero_of_le_dist
    (by rw [dist_zero_right]; exact hx))).trans (closure_mono ?_)
  intro x hx
  exact ⟨ball_subset_closedBall (hs hx.1),hx.2⟩

def liftField {D : Set (E N)} {B : Disk m} (hu : testRegion P e B ⊆ D)
    {φ : E m → ℝ} (hc : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ B.domain)
    (j : Fin m) : VariationTest D :=
  ⟨liftTest P e (cutoff N) φ j,
    (((cutoff N).contDiff.comp (perpProj P).contDiff).mul
      ((hc.of_le (by simp)).comp (base P e).contDiff)).smul contDiff_const,
    (regionCompact P e B).of_isClosed_subset (isClosed_tsupport _) (liftBound P e hs j),
    (liftBound P e hs j).trans hu⟩

def testBox (B : Disk m) : Set (Bundle N m) := testRegion P e B ×ˢ univ

lemma boxCompact (B : Disk m) : IsCompact (testBox P e B) := by
  have := plane_compact N m
  exact (regionCompact P e B).prod isCompact_univ

def evalBase (φ : E m → ℝ) (z : Bundle N m) := φ (base P e z.1)

lemma integralLift {D : Set (E N)} (V : Varifold D m) {B : Disk m}
    (hu : testRegion P e B ⊆ D) {φ : E m → ℝ}
    (hc : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ B.domain) (j : Fin m) :
    V.firstVariation (liftField P e hu hc hs j) =
      ∫ z in testBox P e B, evalBase P e φ z * normalTerm P e j z +
        ∑ k, evalBase P e (diff [axis k] φ) z * block P e k j z ∂ambient V := by
  let X := liftField P e hu hc hs j
  let F := fun z : Bundle N m => tangentialDiv z.2 X.val z.1
  have he : (fun z => evalBase P e φ z * normalTerm P e j z +
        ∑ k, evalBase P e (diff [axis k] φ) z * block P e k j z) = F :=
    funext fun z => (divLift P e ((cutoff N).contDiff.differentiable (n := 1) one_ne_zero)
      (hc.differentiable (by simp)) j z.1 z.2).symm
  rw [he,setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have hem := (MeasurableEmbedding.subtype_coe V.property.1.measurableSet).prodMap
      (show MeasurableEmbedding (id : G N m → G N m) from MeasurableEmbedding.id)
    rw [ambient,hem.integral_map]
    rfl
  · intro z hz
    have hn : z.1 ∉ tsupport X.val := fun h => hz ⟨liftBound P e hs j h,mem_univ _⟩
    have h0 := image_eq_zero_of_notMem_tsupport
      (f := fderiv ℝ X.val) (fun h => hn (tsupport_fderiv_subset ℝ h))
    simp [tangentialDiv,h0]

lemma evalContinuous {φ : E m → ℝ} (hc : Continuous φ) :
    Continuous (evalBase P e φ) :=
  hc.comp ((base P e).continuous.comp continuous_fst)

lemma equationOfPairings {D : Set (E N)} (V : Varifold D m) {B : Disk m}
    (hu : testRegion P e B ⊆ D)
    (g : LocalVectorMeasure B.domain (E m)) (a : LocalVectorMeasure B.domain (Mat m))
    (hg : ∀ (j : Fin m) (φ : E m → ℝ) (hc : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ B.domain),
      byVector g φ j =
        (∫ z in testBox P e B, evalBase P e φ z * normalTerm P e j z ∂ambient V) -
          V.firstVariation (liftField P e hu hc hs j))
    (ha : ∀ (k j : Fin m) (ψ : E m → ℝ), Continuous ψ → tsupport ψ ⊆ B.domain →
      byVector a ψ k j =
        (∫ z in testBox P e B, evalBase P e ψ z * block P e k j z ∂ambient V) -
          (∫ y, ψ y ∂projected P e 1 (ambient V)) * axis j k) :
    projectedEquation B (projected P e 1 (ambient V)) g a := by
  intro j φ hc _ hs
  let μ := (ambient V).restrict (testBox P e B)
  have hk := boxCompact P e B
  have : IsFiniteMeasure μ := ⟨by
    rw [show μ = (ambient V).restrict (testBox P e B) from rfl, Measure.restrict_apply_univ]
    simpa [testBox,Set.prod_univ] using compact_mass (regionCompact P e B) hu V⟩
  have int {F : Bundle N m → ℝ} (hF : Continuous F) : Integrable F μ := by
    have h := hF.continuousOn.integrableOn_compact (μ := μ) hk
    rwa [IntegrableOn,show μ = (ambient V).restrict (testBox P e B) from rfl,
      Measure.restrict_restrict hk.measurableSet,inter_self] at h
  let d := fun k => diff [axis k] φ
  have hd (k) : Continuous (d k) :=
    (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs' (k) : tsupport (fun y => -d k y) ⊆ B.domain :=
    (tsupport_comp_subset (g := fun x : ℝ => -x) neg_zero (d k)).trans
      ((tsupport_fderiv_apply_subset ℝ (axis k)).trans hs)
  let A := fun k => ∫ z, evalBase P e (d k) z * block P e k j z ∂μ
  have hA (k) : Integrable (fun z => evalBase P e (d k) z * block P e k j z) μ :=
    int ((evalContinuous P e (hd k)).mul (blockContinuous P e k j))
  have hG : byVector g φ j = -∑ k, A k := by
    rw [hg j φ hc hs, integralLift,
      integral_add (int (F := fun z => evalBase P e φ z * normalTerm P e j z) ((evalContinuous P e hc.continuous).mul (normalContinuous P e j)))
        (integrable_finsetSum _ fun k _ => hA k),
      integral_finsetSum _ (fun k _ => hA k)]
    simp [A,μ,d]
  let L := fun k => ∫ y, -d k y ∂projected P e 1 (ambient V)
  have H (k) : byVector a (fun y => -d k y) k j = -A k - L k * axis j k := by
    rw [ha k j (fun y => -d k y) (hd k).neg (hs' k)]
    simp only [evalBase,neg_mul,integral_neg,A,L,μ]
  change L j = byVector g φ j - ∑ k, byVector a (fun y => -d k y) k j
  simp_rw [H,hG,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  have hδ : ∑ k, L k * axis j k = L j := by simp [axis,Pi.single_apply]
  rw [hδ]
  ring

section Push
variable {X V : Type} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
open ContinuousLinearMap

def localize (B : Disk m) (ν : VectorMeasure B.domain V) [IsFiniteMeasure ν.variation] :
    LocalVectorMeasure B.domain V :=
  ⟨fun U => ν.restrict U.val, fun U => by dsimp; infer_instance,
    fun U W h => by
      rw [VectorMeasure.restrict_restrict _ U.property.1.measurableSet W.property.1.measurableSet,
        inter_eq_left.mpr h]⟩

lemma localize_le (B : Disk m) (ν : VectorMeasure B.domain V) [IsFiniteMeasure ν.variation] :
    (localize B ν).variation ≤ ν.variation := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [LocalVectorMeasure.variation_iSup _ _ hs]
  exact iSup_le fun U => (VectorMeasure.variation_restrict_le.trans Measure.restrict_le_self) s

lemma localize_pair (B : Disk m) (ν : VectorMeasure B.domain V) [IsFiniteMeasure ν.variation]
    (φ : E m → ℝ) (hs : tsupport φ ⊆ B.domain) :
    byVector (localize B ν) φ = ∫ᵛ y, φ y.val ∂[lsmul ℝ ℝ; ν] := by
  have hk : IsCompact (tsupport φ) := (isCompact_closedBall B.center B.radius).of_isClosed_subset
    (isClosed_tsupport _) (hs.trans ball_subset_closedBall)
  obtain ⟨U,hU⟩ := enclose (show IsOpen B.domain from isOpen_ball) hk hs
  rw [vector_eq _ _ U (hU φ Subset.rfl)]
  exact VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero
    U.property.1.measurableSet (fun y hy => image_eq_zero_of_notMem_tsupport
      (f := fun y : B.domain => φ y.val) (mt (@hU φ Subset.rfl y) hy))

lemma pushLocal (B : Disk m) (ν : VectorMeasure X V) [IsFiniteMeasure ν.variation]
    (p : X → E m) (hp : Measurable p) :
    ∃ L : LocalVectorMeasure B.domain V, L.variation univ ≤ ν.variation univ ∧
      ∀ φ : E m → ℝ, Continuous φ → tsupport φ ⊆ B.domain →
        byVector L φ = ∫ᵛ x, φ (p x) ∂[lsmul ℝ ℝ; ν] := by
  classical
  let s := p ⁻¹' B.domain
  have hs : MeasurableSet s := hp measurableSet_ball
  let q : X → B.domain := fun x => if h : p x ∈ B.domain then ⟨p x,h⟩
    else ⟨B.center,mem_ball_self B.radius_pos⟩
  have hq : Measurable q := by
    apply (MeasurableEmbedding.subtype_coe (show MeasurableSet B.domain from measurableSet_ball)).measurable_comp_iff.mp
    have he : Subtype.val ∘ q = s.piecewise p (fun _ => B.center) := by
      ext x
      by_cases hx : p x ∈ B.domain <;> simp [q,s,Set.piecewise,hx]
    rw [he]
    exact hp.piecewise hs measurable_const
  let τ := ν.restrict s
  refine ⟨localize B (τ.map q), (localize_le _ _ _).trans
    ((VectorMeasure.variation_map_le _).trans ?_), ?_⟩
  · rw [Measure.map_apply hq MeasurableSet.univ,preimage_univ]
    exact (VectorMeasure.variation_restrict_le.trans Measure.restrict_le_self) _
  intro φ hc hφ
  rw [localize_pair _ _ _ hφ]
  have hm := hc.measurable.comp (measurable_subtype_coe.comp hq)
  obtain ⟨C,hC⟩ := (isCompact_closedBall B.center B.radius).exists_bound_of_continuousOn
    hc.continuousOn
  have hi : Integrable (fun x => φ (q x).val) τ.variation :=
    Integrable.of_bound hm.aestronglyMeasurable C
      (ae_of_all _ fun x => hC _ (ball_subset_closedBall (q x).property))
  rw [VectorMeasure.integral_map (f := fun y : B.domain => φ y.val) hq
    (hc.measurable.comp measurable_subtype_coe).aestronglyMeasurable hi]
  refine Eq.trans (VectorMeasure.integral_congr_ae (g := fun x => φ (p x)) ?_)
    (VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero hs
      (fun x hx => image_eq_zero_of_notMem_tsupport (mt (@hφ (p x)) hx)))
  rw [show τ = ν.restrict s from rfl, VectorMeasure.variation_restrict hs]
  filter_upwards [ae_restrict_mem hs] with x hx
  simp [q,show p x ∈ B.domain from hx]
end Push

section Density
variable {X V : Type} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
open ContinuousLinearMap

lemma simplePair (ν : VectorMeasure X V) [IsFiniteMeasure ν.variation]
    (R : (X → ℝ) → V)
    (hind : ∀ c s, MeasurableSet s → R (s.indicator fun _ => c) = c • ν s)
    (hadd : ∀ f g : SimpleFunc X ℝ, R (fun x => f x + g x) = R f + R g)
    (f : SimpleFunc X ℝ) : (∫ᵛ x, f x ∂[lsmul ℝ ℝ; ν]) = R f := by
  have hi (g : SimpleFunc X ℝ) : ν.Integrable g := by
    obtain ⟨C,hC⟩ := g.exists_forall_norm_le
    exact Integrable.of_bound g.measurable.aestronglyMeasurable C (ae_of_all _ hC)
  induction f using SimpleFunc.induction with
  | @const c s hs =>
    have he : ⇑(SimpleFunc.piecewise s hs (SimpleFunc.const X c) (SimpleFunc.const X 0)) =
        s.indicator (fun _ => c) := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [he, hind _ _ hs, VectorMeasure.integral_indicator_const _ hs]
    rfl
  | @add f g _ ih ig =>
    change (∫ᵛ x, f x + g x ∂[lsmul ℝ ℝ; ν]) = R (fun x => f x + g x)
    rw [VectorMeasure.integral_fun_add (hi f) (hi g),ih,ig,hadd]

lemma densityPair {μ : Measure X} {u : X → V} (hu : Integrable u μ)
    {φ : X → ℝ} (hm : Measurable φ) {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, ‖φ x‖ ≤ C) :
    (∫ᵛ x, φ x ∂[lsmul ℝ ℝ; μ.withDensityᵥ u]) = ∫ x, φ x • u x ∂μ := by
  have : IsFiniteMeasure (μ.withDensityᵥ u).variation := by
    rw [Measure.variation_withDensityᵥ hu]
    exact ⟨by simpa using! hu.2⟩
  let f := hm.stronglyMeasurable.approxBounded C
  have hf : ∀ n x, ‖f n x‖ ≤ C := hm.stronglyMeasurable.norm_approxBounded_le hc
  have ht (x) : Tendsto (fun n => f n x) atTop (𝓝 (φ x)) :=
    hm.stronglyMeasurable.tendsto_approxBounded_of_norm_le (hb x)
  have hi (g : SimpleFunc X ℝ) : Integrable (fun x => g x • u x) μ := by
    obtain ⟨D,hD⟩ := g.exists_forall_norm_le
    exact hu.bdd_smul D g.measurable.aestronglyMeasurable (ae_of_all _ hD)
  have he (n) : (∫ᵛ x, f n x ∂[lsmul ℝ ℝ; μ.withDensityᵥ u]) = ∫ x, f n x • u x ∂μ := by
    apply simplePair _ (fun g => ∫ x, g x • u x ∂μ) _ _ (f n)
    · intro c s hs
      have he : (fun x => s.indicator (fun _ => c) x • u x) = s.indicator (fun x => c • u x) := by
        ext x
        by_cases hx : x ∈ s <;> simp [hx]
      rw [he,integral_indicator hs,withDensityᵥ_apply hu hs,integral_smul]
    · intro g h
      simp only [add_smul]
      exact integral_add (hi g) (hi h)
  have ht₁ : Tendsto (fun n => ∫ᵛ x, f n x ∂[lsmul ℝ ℝ; μ.withDensityᵥ u]) atTop
      (𝓝 (∫ᵛ x, φ x ∂[lsmul ℝ ℝ; μ.withDensityᵥ u])) := VectorMeasure.tendsto_integral_of_dominated_convergence
    (μ := μ.withDensityᵥ u) (B := lsmul ℝ ℝ) (fun _ => C)
    (fun n => (f n).measurable.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (hf n)) (ae_of_all _ ht)
  exact tendsto_nhds_unique (ht₁.congr he) (tendsto_integral_of_dominated_convergence
    (fun x => C * ‖u x‖) (fun n => (hi (f n)).aestronglyMeasurable)
    (hu.norm.const_mul C) (fun n => ae_of_all _ fun x => by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hf n x) (norm_nonneg _))
    (ae_of_all _ fun x => (ht x).smul tendsto_const_nhds))
end Density

section Errors
variable {X V : Type} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

def Vanishes (μ : ℕ → Measure X) (u : X → V) : Prop :=
  (∀ᶠ i in atTop, Integrable u (μ i)) ∧
  Tendsto (fun i => ∫ x, ‖u x‖ ∂μ i) atTop (𝓝 0)

lemma Vanishes.times {μ : ℕ → Measure X} {f : X → ℝ} (h : Vanishes μ f) (v : V) :
    Vanishes μ (fun x => f x • v) := by
  refine ⟨h.1.mono fun i hi => hi.smul_const v, ?_⟩
  simpa only [norm_smul,integral_mul_const,zero_mul] using h.2.mul_const ‖v‖

lemma vanishesSum {ι : Type} [Fintype ι] {μ : ℕ → Measure X} {u : ι → X → V}
    (h : ∀ j, Vanishes μ (u j)) : Vanishes μ (fun x => ∑ j, u j x) := by
  have hi := eventually_all.mpr fun j => (h j).1
  have ht := tendsto_finsetSum Finset.univ fun j _ => (h j).2
  simp only [Finset.sum_const_zero] at ht
  refine ⟨hi.mono fun i hi => integrable_finsetSum _ fun j _ => hi j,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_⟩
  filter_upwards [hi] with i hii
  rw [← integral_finsetSum _ (fun j _ => (hii j).norm)]
  exact integral_mono (integrable_finsetSum _ fun j _ => hii j).norm
    (integrable_finsetSum _ fun j _ => (hii j).norm) (fun x => norm_sum_le _ _)

lemma testBound (B : Disk m) {φ : E m → ℝ} (hc : Continuous φ)
    (hs : tsupport φ ⊆ B.domain) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall B.center B.radius).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun x => ?_⟩
  by_cases hx : x ∈ tsupport φ
  · exact (hC x (ball_subset_closedBall (hs hx))).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
    exact le_max_right _ _

lemma pushVanishes (B : Disk m) {μ : ℕ → Measure X} {u : X → V} (h : Vanishes μ u)
    (p : X → E m) (hp : Measurable p) :
    ∃ L : ℕ → LocalVectorMeasure B.domain V, Small L ∧
      ∀ᶠ i in atTop, ∀ φ : E m → ℝ, Continuous φ → tsupport φ ⊆ B.domain →
        byVector (L i) φ = ∫ x, φ (p x) • u x ∂μ i := by
  classical
  let v := fun i => (μ i).withDensityᵥ u
  have hv (i) : IsFiniteMeasure (v i).variation := by
    by_cases hi : Integrable u (μ i)
    · rw [show v i = (μ i).withDensityᵥ u from rfl, Measure.variation_withDensityᵥ hi]
      exact ⟨by simpa using! hi.2⟩
    · rw [show v i = 0 by simp [v,Measure.withDensityᵥ,hi]]
      simp; try infer_instance
  choose L hL hpair using fun i => pushLocal B (v i) p hp
  refine ⟨L,?_,?_⟩
  · intro K _
    have ht := ENNReal.tendsto_ofReal h.2
    rw [ENNReal.ofReal_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [h.1] with i hi
    refine (measure_mono (subset_univ K)).trans ((hL i).trans ?_)
    rw [ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ fun _ => norm_nonneg _)]
    simp [v,Measure.variation_withDensityᵥ hi,withDensity_apply]
  · filter_upwards [h.1] with i hi
    intro φ hc hs
    obtain ⟨C,hC,hb⟩ := testBound B hc hs
    exact (hpair i φ hc hs).trans (densityPair hi (hc.measurable.comp hp) hC (fun x => hb _))
end Errors

def boxMass (B : Disk m) {D : Set (E N)} (V : Varifold D m) :=
  (ambient V).restrict (testBox P e B)

def matrixError (z : Bundle N m) : Mat m :=
  ∑ k, ∑ j, (block P e k j z - w P 1 z * axis j k) •
    (Pi.single k (axis j) : Mat m)

lemma matrixEntry (k j : Fin m) (z : Bundle N m) :
    entry k j (matrixError P e z) = block P e k j z - w P 1 z * axis j k := by
  unfold matrixError
  rw [map_sum]
  have he (a b : Fin m) : entry k j (Pi.single a (axis b)) = if k = a then (if j = b then 1 else 0) else 0 := by
    change (Pi.single a (axis b) : Mat m) k j = _
    by_cases h : k = a <;> simp [h,axis,Pi.single_apply]
  simp only [map_sum,map_smul,he,smul_eq_mul,mul_ite,mul_zero,mul_one]
  simp

lemma projectedBox (B : Disk m) {D : Set (E N)} (V : Varifold D m)
    {φ : E m → ℝ} (hc : Continuous φ) (hs : tsupport φ ⊆ B.domain) :
    (∫ y, φ y ∂projected P e 1 (ambient V)) =
      ∫ z, evalBase P e φ z * w P 1 z ∂boxMass P e B V := by
  rw [projected_integral _ _ _ _ hc.measurable]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  exact outside P e ((subset_tsupport φ).trans (hs.trans ball_subset_closedBall))
    (h := 1) (fun z h => indicator_of_notMem
      (show z ∉ slab P 1 from not_lt.mpr (show (1 : ℝ) ≤ ‖perpProj P z.1‖ by linarith)) _)
    (by simpa [box,testBox,testRegion] using hz)

lemma matrixMeasure (B : Disk m)
    (hex : ∀ K : Set (E N), IsCompact K → ∀ᶠ i in atTop, K ⊆ U i)
    (hv : VaguelyConverges atTop (fun i => ambient (W i)) (flat P e b)) :
    ∃ a : ℕ → LocalVectorMeasure B.domain (Mat m), Small a ∧
      ∀ᶠ i in atTop, ∀ (k j : Fin m) (ψ : E m → ℝ), Continuous ψ → tsupport ψ ⊆ B.domain →
      byVector (a i) ψ k j =
        (∫ z in testBox P e B, evalBase P e ψ z * block P e k j z ∂ambient (W i)) -
          (∫ y, ψ y ∂projected P e 1 (ambient (W i))) * axis j k := by
  let μ := fun i => boxMass P e B (W i)
  have hm : Vanishes μ (matrixError P e) := by
    apply vanishesSum
    intro k
    apply vanishesSum
    intro j
    exact Vanishes.times (coefficientError P e hex hv (boxCompact P e B) _
      (blockContinuous P e k j) _ (blockFlat P e k j)) _
  obtain ⟨a,ha,hpair⟩ := pushVanishes B hm (base P e ∘ Prod.fst)
    ((base P e).continuous.measurable.comp measurable_fst)
  refine ⟨a,ha,?_⟩
  filter_upwards [hpair,hm.1,eventual_mass (V := W) hex (boxCompact P e B)] with i hi hmi hf
  intro k j ψ hc hs
  obtain ⟨C,hC,hb⟩ := testBound B hc hs
  have hu : Integrable (fun z => evalBase P e ψ z • matrixError P e z) (μ i) :=
    hmi.bdd_smul C (evalContinuous P e hc).aestronglyMeasurable (ae_of_all _ fun z => hb _)
  have hblock : Integrable (fun z => evalBase P e ψ z * block P e k j z) (μ i) := by
    have : IsFiniteMeasure (μ i) := ⟨by simpa [μ,boxMass] using hf⟩
    have h := ((evalContinuous P e hc).mul (blockContinuous P e k j)).continuousOn.integrableOn_compact
      (μ := μ i) (boxCompact P e B)
    rwa [IntegrableOn, show μ i = (ambient (W i)).restrict (testBox P e B) from rfl,
      Measure.restrict_restrict (boxCompact P e B).measurableSet,inter_self] at h
  rw [hi ψ hc hs, projectedBox P e B _ hc hs, ← integral_mul_const]
  change entry k j (∫ z, evalBase P e ψ z • matrixError P e z ∂μ i) = _
  rw [← (entry k j).integral_comp_comm hu]
  have he : (fun z => entry k j (evalBase P e ψ z • matrixError P e z)) =
      (fun z => evalBase P e ψ z * block P e k j z - evalBase P e ψ z * w P 1 z * axis j k) := by
    funext z
    rw [map_smul,matrixEntry,smul_eq_mul,mul_sub,mul_assoc]
  rw [he,integral_sub hblock]
  · rfl
  have h := (entry k j).integrable_comp hu
  change Integrable (fun z => entry k j (evalBase P e ψ z • matrixError P e z)) (μ i) at h
  rw [he] at h
  simpa only [Pi.sub_def,sub_sub_cancel] using hblock.sub h

def normalDensity (z : Bundle N m) : E m :=
  ∑ j, normalTerm P e j z • axis j

lemma normalMeasure (B : Disk m)
    (hex : ∀ K : Set (E N), IsCompact K → ∀ᶠ i in atTop, K ⊆ U i)
    (hv : VaguelyConverges atTop (fun i => ambient (W i)) (flat P e b)) :
    ∃ a : ℕ → LocalVectorMeasure B.domain (E m), Small a ∧
      ∀ᶠ i in atTop, ∀ (j : Fin m) (ψ : E m → ℝ), Continuous ψ → tsupport ψ ⊆ B.domain →
      byVector (a i) ψ j =
        ∫ z in testBox P e B, evalBase P e ψ z * normalTerm P e j z ∂ambient (W i) := by
  let μ := fun i => boxMass P e B (W i)
  have hm : Vanishes μ (normalDensity P e) := by
    apply vanishesSum
    intro j
    have h : Vanishes μ (normalTerm P e j) := by
      simpa only [mul_zero,sub_zero,Vanishes,μ,boxMass,IntegrableOn] using coefficientError P e hex hv (boxCompact P e B) _
        (normalContinuous P e j) _ (normalFlat P e j)
    exact h.times _
  obtain ⟨a,ha,hpair⟩ := pushVanishes B hm (base P e ∘ Prod.fst)
    ((base P e).continuous.measurable.comp measurable_fst)
  refine ⟨a,ha,?_⟩
  filter_upwards [hpair,hm.1] with i hi hmi
  intro j ψ hc hs
  obtain ⟨C,hC,hb⟩ := testBound B hc hs
  have hu : Integrable (fun z => evalBase P e ψ z • normalDensity P e z) (μ i) :=
    hmi.bdd_smul C (evalContinuous P e hc).aestronglyMeasurable (ae_of_all _ fun z => hb _)
  rw [hi ψ hc hs]
  change (EuclideanSpace.proj j : E m →L[ℝ] ℝ) (∫ z, evalBase P e ψ z • normalDensity P e z ∂μ i) = _
  rw [← (EuclideanSpace.proj j).integral_comp_comm hu]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by simp [normalDensity,axis]

section Variation
open ContinuousLinearMap
variable {X : Type} [MeasurableSpace X] (ν : VectorMeasure X (E N))
  [IsFiniteMeasure ν.variation] (Y : Fin m → X → E N)

def variationCoeffs : VectorMeasure X (E m) :=
  ∑ j, VectorMeasure.mapRangeL ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis j))
    (ν.withDensity (Y j) (innerSL ℝ))

lemma variationEntry (hi : ∀ j, ν.Integrable (Y j)) (s : Set X) (j : Fin m) :
    variationCoeffs ν Y s j = ∫ᵛ x in s, Y j x ∂[innerSL ℝ; ν] := by
  unfold variationCoeffs
  rw [FunLike.coe_sum,Finset.sum_apply]
  change (∑ k, ν.withDensity (Y k) (innerSL ℝ) s • axis k : E m) j = _
  simp [axis,Pi.single_apply,VectorMeasure.withDensity_apply (hi _)]

def varConstant (N m : ℕ) : ℝ :=
  ∑ j : Fin m, 1 * ‖(innerSL ℝ : E N →L[ℝ] E N →L[ℝ] ℝ)‖ * ‖axis j‖

lemma variationBound (hi : ∀ j, ν.Integrable (Y j)) (hb : ∀ j x, ‖Y j x‖ ≤ 1) :
    (variationCoeffs ν Y).variation ≤ ENNReal.ofReal (varConstant N m) • ν.variation := by
  apply VectorMeasure.variation_le_of_forall_enorm_le
  intro s hs
  have h : ‖variationCoeffs ν Y s‖ ≤ varConstant N m * ν.variation.real s := by
    calc
      _ = ‖∑ j, variationCoeffs ν Y s j • axis j‖ := by rw [axisExpansion]
      _ ≤ ∑ j, ‖variationCoeffs ν Y s j • axis j‖ := norm_sum_le _ _
      _ ≤ _ := by
        rw [varConstant, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul,variationEntry ν Y hi,mul_right_comm _ ‖axis j‖]
        exact mul_le_mul_of_nonneg_right (VectorMeasure.norm_setIntegral_le_of_norm_le_const
          (fun x _ => hb j x)) (norm_nonneg _)
  rw [← ofReal_norm,Measure.smul_apply,smul_eq_mul]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul (by unfold varConstant; positivity),measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma varFinite (hi : ∀ j, ν.Integrable (Y j)) (hb : ∀ j x, ‖Y j x‖ ≤ 1) :
    IsFiniteMeasure (variationCoeffs ν Y).variation := by
  refine ⟨((variationBound ν Y hi hb) univ).trans_lt ?_⟩
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

set_option maxHeartbeats 350000 in
lemma variationPair (hi : ∀ j, ν.Integrable (Y j)) (hb : ∀ j x, ‖Y j x‖ ≤ 1)
    {φ : X → ℝ} (hm : Measurable φ) {C : ℝ} (hc : 0 ≤ C) (hφ : ∀ x, ‖φ x‖ ≤ C)
    (j : Fin m) :
    (∫ᵛ x, φ x ∂[lsmul ℝ ℝ; variationCoeffs ν Y]) j =
      ∫ᵛ x, φ x • Y j x ∂[innerSL ℝ; ν] := by
  have : IsFiniteMeasure (variationCoeffs ν Y).variation :=
    varFinite ν Y hi hb
  let f := hm.stronglyMeasurable.approxBounded C
  have hf : ∀ n x, ‖f n x‖ ≤ C := hm.stronglyMeasurable.norm_approxBounded_le hc
  have ht (x) : Tendsto (fun n => f n x) atTop (𝓝 (φ x)) :=
    hm.stronglyMeasurable.tendsto_approxBounded_of_norm_le (hφ x)
  let R := fun g : X → ℝ => WithLp.toLp 2 (fun k => ∫ᵛ x, g x • Y k x ∂[innerSL ℝ; ν])
  have hind (c : ℝ) (s : Set X) (hs : MeasurableSet s) :
      R (s.indicator fun _ => c) = c • variationCoeffs ν Y s := by
    ext k
    change (∫ᵛ x, s.indicator (fun _ => c) x • Y k x ∂[innerSL ℝ; ν]) = c • variationCoeffs ν Y s k
    have he : (fun x => s.indicator (fun _ => c) x • Y k x) =
        s.indicator (fun x => c • Y k x) := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [he,VectorMeasure.integral_indicator hs,variationEntry ν Y hi,VectorMeasure.integral_fun_smul]
  have hgi (g : SimpleFunc X ℝ) (k) : ν.Integrable (fun x => g x • Y k x) := by
    obtain ⟨D,hD⟩ := g.exists_forall_norm_le
    refine Integrable.of_bound (g.measurable.aestronglyMeasurable.smul (hi k).aestronglyMeasurable) D ?_
    exact ae_of_all _ fun x => by
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hb k x)).trans (hD x)
  have hadd (g h : SimpleFunc X ℝ) : R (fun x => g x + h x) = R g + R h := by
    ext k
    simp only [R,PiLp.add_apply,WithLp.ofLp_toLp,add_smul]
    exact VectorMeasure.integral_fun_add (hgi g k) (hgi h k)
  have ht₁ : Tendsto (fun n => ∫ᵛ x, f n x ∂[lsmul ℝ ℝ; variationCoeffs ν Y]) atTop
      (𝓝 (∫ᵛ x, φ x ∂[lsmul ℝ ℝ; variationCoeffs ν Y])) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (f n).measurable.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hf n)) (ae_of_all _ ht)
  have ht₂ := (EuclideanSpace.proj j : E m →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp
    (ht₁.congr fun n => simplePair _ R hind hadd (f n))
  refine tendsto_nhds_unique ht₂ ?_
  change Tendsto (fun n => ∫ᵛ x, f n x • Y j x ∂[innerSL ℝ; ν]) atTop _
  apply VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C)
  · exact fun n => (hgi (f n) j).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => ae_of_all _ fun x => by
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hb j x)).trans (hf n x)
  · exact ae_of_all _ fun x => (ht x).smul tendsto_const_nhds
end Variation

section Difference
variable {B : Disk m}

def localDiff (a b : LocalVectorMeasure B.domain (E m)) :
    LocalVectorMeasure B.domain (E m) :=
  ⟨fun U => a.val U - b.val U, fun U => by
    have := a.property.1 U
    have := b.property.1 U
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le,
    fun U W h => by rw [VectorMeasure.restrict_sub,a.property.2 _ _ h,b.property.2 _ _ h]⟩

lemma smallDiff {a b : ℕ → LocalVectorMeasure B.domain (E m)}
    (ha : Small a) (hb : Small b) : Small (fun i => localDiff (a i) (b i)) := by
  intro K hk
  have ht := (ha K hk).add (hb K hk)
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
  intro i
  dsimp only
  rw [LocalVectorMeasure.variation_iSup _ K hk.measurableSet]
  refine iSup_le fun U => (VectorMeasure.variation_sub_le K).trans ?_
  rw [Measure.add_apply,← (a i).variation_restrict,← (b i).variation_restrict]
  exact add_le_add (Measure.restrict_le_self _) (Measure.restrict_le_self _)

lemma pairDiff (a b : LocalVectorMeasure B.domain (E m)) (φ : E m → ℝ)
    (hc : Continuous φ) (hs : tsupport φ ⊆ B.domain) :
    byVector (localDiff a b) φ = byVector a φ - byVector b φ := by
  have hk : IsCompact (tsupport φ) := (isCompact_closedBall B.center B.radius).of_isClosed_subset
    (isClosed_tsupport _) (hs.trans ball_subset_closedBall)
  obtain ⟨U,hU⟩ := enclose (show IsOpen B.domain from isOpen_ball) hk hs
  have hi (μ : LocalVectorMeasure B.domain (E m)) :
      (μ.val U).Integrable (fun x => φ x.val) := by
    have := μ.property.1 U
    obtain ⟨C,_,hC⟩ := testBound B hc hs
    exact Integrable.of_bound (hc.comp continuous_subtype_val).aestronglyMeasurable C
      (ae_of_all _ fun x => hC _)
  rw [vector_eq _ _ U (hU φ Subset.rfl),vector_eq a _ U (hU φ Subset.rfl),
    vector_eq b _ U (hU φ Subset.rfl)]
  exact VectorMeasure.integral_sub_vectorMeasure (hi a) (hi b)
end Difference

lemma firstOnDisk (B : Disk m) {D : Set (E N)} (V : Varifold D m)
    {σ : Measure D} (hσ : V.HasFirstVariationNorm σ) {R : ℝ}
    (hr : testRegion P e B ⊆ ball 0 R) (hd : closedBall 0 R ⊆ D) :
    ∃ L : LocalVectorMeasure B.domain (E m),
      L.variation univ ≤ ENNReal.ofReal (varConstant N m) * σ (Subtype.val ⁻¹' ball 0 R) ∧
      ∀ (j : Fin m) (φ : E m → ℝ) (hc : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ B.domain),
        byVector L φ j =
          V.firstVariation (liftField P e (hr.trans (ball_subset_closedBall.trans hd)) hc hs j) := by
  obtain ⟨δ,hδ,rfl⟩ := hσ
  let O : RCOpen D := ⟨Subtype.val ⁻¹' ball 0 R, isOpen_ball.preimage continuous_subtype_val,
    (compact_lift (isCompact_closedBall _ _) hd).of_isClosed_subset isClosed_closure
      (closure_minimal (preimage_mono ball_subset_closedBall)
        (isClosed_closedBall.preimage continuous_subtype_val))⟩
  let ν := δ.val O
  have : IsFiniteMeasure ν.variation := δ.property.1 O
  let Y := fun (j : Fin m) (x : D) => cutoff N (perpProj P x.val) • (e (axis j) : E N)
  have hb (j x) : ‖Y j x‖ ≤ 1 := by
    unfold Y
    rw [norm_smul,Submodule.norm_coe,e.norm_map,Real.norm_eq_abs,
      abs_of_nonneg ((cutoff N).nonneg)]
    simpa [axis] using (show cutoff N (perpProj P x.val) ≤ 1 from (cutoff N).le_one)
  have hi (j) : ν.Integrable (Y j) :=
    Integrable.of_bound (((cutoff N).continuous.comp
      ((perpProj P).continuous.comp continuous_subtype_val)).smul continuous_const).aestronglyMeasurable
        1 (ae_of_all _ (hb j))
  have := varFinite ν Y hi hb
  let p := fun x : D => base P e x.val
  have hp : Measurable p := (base P e).continuous.measurable.comp measurable_subtype_coe
  obtain ⟨L,hL,hpair⟩ := pushLocal B (variationCoeffs ν Y) p hp
  refine ⟨L,hL.trans (((variationBound ν Y hi hb) univ).trans ?_),?_⟩
  · rw [Measure.smul_apply,smul_eq_mul,show ν = δ.val O from rfl,
      ← δ.variation_restrict,Measure.restrict_apply_univ]
  intro j φ hc hs
  obtain ⟨C,hC,hφ⟩ := testBound B hc.continuous hs
  rw [hpair φ hc.continuous hs,variationPair (φ := fun x => φ (p x)) ν Y hi hb
    (hc.continuous.measurable.comp hp) hC (fun x => hφ _) j, hδ _ O]
  · apply VectorMeasure.integral_congr_ae
    exact ae_of_all _ fun x => by simp [Y,p,liftField,liftTest,smul_smul,mul_comm]
  · exact preimage_mono ((liftBound P e hs j).trans hr)

theorem planeMultiplicityInteger : planeMultiplicityIntegerSpec := by
  classical
  intro N m U hm W hint hex P e b hb hv σ hσ ht
  let B : Disk m := ⟨hm,0,1,one_pos⟩
  obtain ⟨a,ha,ha'⟩ := matrixMeasure P e B hex hv
  obtain ⟨g,hg,hg'⟩ := normalMeasure P e B hex hv
  obtain ⟨r,hr⟩ := (regionCompact P e B).isBounded.subset_ball (0 : E N)
  let R := max r 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hr' : testRegion P e B ⊆ ball 0 R := hr.trans (ball_subset_ball (le_max_left _ _))
  have hD := hex _ (isCompact_closedBall (0 : E N) R)
  let Q := fun i => closedBall (0 : E N) R ⊆ U i
  let L := fun i => if h : Q i then
    (firstOnDisk P e B (W i) (hσ i) hr' h).choose else g i
  have hL : Small L := by
    intro K _
    have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (varConstant N m)) (ht R hR)
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hD] with i hi
    simp only [L,dif_pos (show Q i from hi)]
    exact (measure_mono (subset_univ K)).trans
      (firstOnDisk P e B (W i) (hσ i) hr' hi).choose_spec.1
  refine integerOfEquation P e B hint hex hb hv _ a (smallDiff hg hL) ha ?_
  filter_upwards [hD,ha',hg'] with i hi hai hgi
  refine equationOfPairings P e (W i) (hr'.trans (ball_subset_closedBall.trans hi)) _ _ ?_ hai
  intro j φ hc hs
  rw [pairDiff _ _ _ hc.continuous hs,PiLp.sub_apply,hgi j φ hc.continuous hs]
  simp only [L,dif_pos (show Q i from hi)]
  rw [(firstOnDisk P e B (W i) (hσ i) hr' hi).choose_spec.2 j φ hc hs]

end A056.Projected
