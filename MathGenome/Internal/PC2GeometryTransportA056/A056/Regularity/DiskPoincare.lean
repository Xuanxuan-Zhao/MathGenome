import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.DiskPoincare
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BoxPoincare

noncomputable section
open MeasureTheory P102.U4 SlabPoincareData SlabPoincareProof Filter
open scoped InnerProductSpace
namespace A056.Disk
set_option maxHeartbeats 800000
variable {m q : ℕ} (D : Disk m)
private abbrev region := (⟨D.domain, Metric.isOpen_ball⟩ : TopologicalSpace.Opens (E m))

theorem tupleNorm : DiskPoincareSpec.tupleNorm := by
  intro m D v H
  rw [sobolev_one_norm]
  have h := sobolevGradient_norm_le_sum v
  constructor
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    apply le_trans (b := (‖sobolevUnderlying v‖ + ‖sobolevGradient v‖)^2)
    · nlinarith [mul_nonneg (norm_nonneg (sobolevUnderlying v)) (norm_nonneg (sobolevGradient v))]
    exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl h) 2
  · rw [add_mul, one_mul]
    apply add_le_add
    · exact Real.le_sqrt_of_sq_le (by simp)
    · exact (sum_sobolevFirstDerivative_norm_le v).trans
        (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by simp)) (by positivity))

private lemma weakEq (a b : DomainLp ℝ D.region 2) (i : Fin m)
    (φ : TestSpace ℝ D.region) :
    (lpTestPairing D.region 2 φ b = (-1 : ℝ) ^ (SlabPoincareData.firstSobolevIndex i).val.card *
      lpTestPairing D.region 2 (testPartialWord D.region
        ((SlabPoincareData.firstSobolevIndex i).val.sort (· ≤ ·)) φ) a) ↔
    (∫ x, a x * partialD φ i x ∂D.measure) = -(∫ x, b x * φ x ∂D.measure) := by
  rw [lpTestPairing_eq_integral, lpTestPairing_eq_integral, testPartialWord_coe]
  simp [SlabPoincareData.firstSobolevIndex, partialWord, coordinateVector, partialD, EuclideanSpace.basisFun_apply,
    region, measure, euclideanVolume]
  have aux (x y : ℝ) : x = -y ↔ y = -x := by constructor <;> intro h <;> linarith
  exact aux _ _

private lemma mulInt {a b : E m → ℝ} (h : a =ᵐ[D.measure] b) (g : E m → ℝ) :
    (∫ x, a x * g x ∂D.measure) = ∫ x, b x * g x ∂D.measure :=
  integral_congr_ae (h.mono fun x hx => congrArg (· * g x) hx)

private def entry (i : Fin m) (j : Fin q) : Jacobian m q →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).comp (PiLp.proj 2 _ i)

theorem weakRows : DiskPoincareSpec.weakRows := by
  intro m q D u
  constructor
  · intro hu j
    let a : DomainLp ℝ D.region 2 := (EuclideanSpace.proj (𝕜 := ℝ) j).compLp u.fst
    let b : Fin m → DomainLp ℝ D.region 2 := fun i => (entry i j).compLp u.snd
    have ha : a =ᵐ[D.measure] (fun x => u.fst x j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).coeFn_compLp u.fst
    have hb (i) : b i =ᵐ[D.measure] (fun x => u.snd x i j) :=
      (entry i j).coeFn_compLp u.snd
    let e := firstOrderIndexEquiv (d := m)
    let t : SobolevTuple ℝ D.region 1 2 := WithLp.toLp 1 (fun α => (e.symm α).elim a b)
    have ht (o) : t (e o) = o.elim a b := by
      change (e.symm (e o)).elim a b = _
      rw [e.symm_apply_apply]
    have hz : t (zeroSobolevIndex m 1) = a := ht none
    have hi (i) : t (SlabPoincareData.firstSobolevIndex i) = b i := ht (some i)
    have hm : t ∈ sobolevSubmodule ℝ D.region 1 2 := by
      apply (mem_sobolevSubmodule_iff _ _ _ _).mpr
      intro α φ
      obtain ⟨_|i,rfl⟩ := e.surjective α
      · change _ = (-1 : ℝ) ^ (0 : MultiIndex m).card *
          lpTestPairing _ _ (testPartialWord _ ((0 : MultiIndex m).sort (· ≤ ·)) φ) _
        simp
        rfl
      · apply (weakEq D _ _ i φ).mpr
        rw [hz, show t (e (some i)) = b i from hi i, mulInt D ha, mulInt D (hb i)]
        exact hu i j φ ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩
    let v : Sobolev ℝ D.region 1 2 := ⟨t, hm⟩
    refine ⟨v, ?_, (sobolevGradient_ae v).trans ?_⟩
    · change t (zeroSobolevIndex m 1) =ᵐ[D.measure] _
      rwa [hz]
    · have hall : ∀ᵐ x ∂D.measure, ∀ i, b i x = u.snd x i j := ae_all_iff.mpr hb
      filter_upwards [hall] with x hx
      ext i
      change t (SlabPoincareData.firstSobolevIndex i) x = u.snd x i j
      rw [hi, hx]
  · intro h i j φ hφ
    obtain ⟨v,ha,hb⟩ := h j
    let ψ : TestSpace ℝ D.region := ⟨φ,hφ.1,hφ.2.1,hφ.2.2⟩
    have he := (weakEq D (sobolevUnderlying v) (sobolevFirstDerivative v i) i ψ).mp
      ((mem_sobolevSubmodule_iff _ _ _ _).mp v.property _ ψ)
    have hi : sobolevFirstDerivative v i =ᵐ[D.measure] (fun x => u.snd x i j) :=
      ((sobolevGradient_ae v).symm.trans hb).mono fun x hx =>
        congrArg (fun z : E m => z i) hx
    rw [mulInt D ha, mulInt D hi] at he
    exact he

private abbrev row (g : E m → Jacobian m q) (j : Fin q) (x : E m) : E m :=
  WithLp.toLp 2 (fun i => g x i j)

private lemma splitEnergy {F G : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {f : E m → F} (hf : MemLp f 2 D.measure) (g : Fin q → E m → G)
    (hg : ∀ j, MemLp (g j) 2 D.measure)
    (h : ∀ x, ‖f x‖ ^ 2 = ∑ j, ‖g j x‖ ^ 2) :
    (eLpNorm f 2 D.measure).toReal ^ 2 =
      ∑ j, (eLpNorm (g j) 2 D.measure).toReal ^ 2 := by
  have aux {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      {v : E m → V} (hv : MemLp v 2 D.measure) :
      (eLpNorm v 2 D.measure).toReal ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂D.measure := by
    rw [← Lp.norm_toLp v hv, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  rw [aux hf]
  simp_rw [h, fun j => aux (hg j)]
  apply integral_finsetSum
  intro j _
  exact MemLp.integrable_norm_pow (p := 2) (by simpa using hg j) (by decide)

private lemma combineRows {f : E m → E q} (hf : MemLp f 2 D.measure)
    (g : Lp (Jacobian m q) 2 D.measure) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ j, (eLpNorm (fun x => f x j) 2 D.measure).toReal ≤
      C * (eLpNorm (row g j) 2 D.measure).toReal) :
    (eLpNorm f 2 D.measure).toReal ≤ C * ‖g‖ := by
  have hg (j : Fin q) : MemLp (row g j) 2 D.measure :=
    MemLp.of_eval_piLp fun i => (entry i j).comp_memLp g
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Lp.norm_def, splitEnergy D hf (fun j x => f x j)
    (fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hf) (fun x => EuclideanSpace.norm_sq_eq (f x)),
    splitEnergy D (Lp.memLp g) (row g) hg, Finset.mul_sum]
  · apply Finset.sum_le_sum
    intro j _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (h j) _
  · intro x
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_comm]

theorem meanPoincare : DiskPoincareSpec.meanPoincare := by
  intro m q D u hu
  let : IsFiniteMeasure D.measure :=
    ⟨by simp only [measure, domain, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        exact measure_ball_lt_top⟩
  have hr := D.radius_pos
  apply combineRows D ((Lp.memLp u.fst).sub (memLp_const _)) u.snd (by positivity)
  intro j
  obtain ⟨v,hv,hd⟩ := (weakRows D u).mp hu j
  have hav : (⨍ y, sobolevUnderlying v y ∂D.measure) = (⨍ y, u.fst y ∂D.measure) j := by
    rw [average_congr hv, average_eq, average_eq]
    let L : E q →L[ℝ] ℝ := EuclideanSpace.proj j
    exact (congrArg (fun z : ℝ => (D.measure.real Set.univ)⁻¹ • z)
      (L.integral_comp_comm ((Lp.memLp u.fst).integrable (by norm_num)))).trans
        (map_smul L _ _).symm
  have ho : (fun x => (u.fst x - ⨍ y, u.fst y ∂D.measure) j) =ᵐ[D.measure]
      (fun x => sobolevUnderlying v x - ⨍ y, sobolevUnderlying v y ∂D.measure) := by
    filter_upwards [hv] with x hx
    simp [hx,hav]
  simp only [Pi.sub_apply]
  change sobolevGradient v =ᵐ[D.measure] row u.snd j at hd
  rw [eLpNorm_congr_ae ho, ← eLpNorm_congr_ae hd]
  change _ ≤ _ * ‖sobolevGradient v‖
  refine (JointAnalysis.AN11.boxPoincare D.region Metric.isBounded_ball
    (convex_ball _ _) 2 (by norm_num) v).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left (Metric.diam_ball hr.le) (by positivity)).trans
    (by rw [show m + 2 = m + 1 + 1 from rfl, pow_succ _ (m+1), mul_assoc])

private lemma testBound (u : D.Pair q) (hu : u ∈ D.testPairs q) :
    ‖u.fst‖ ≤ 2 * D.radius * ‖u.snd‖ := by
  obtain ⟨φ,hφ,hf,hg⟩ := hu
  have hr := D.radius_pos
  rw [Lp.norm_def]
  apply combineRows D (Lp.memLp u.fst) u.snd (by positivity)
  intro j
  let i : Fin m := ⟨0,D.dim_pos⟩
  let e : E m := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  let L : E q →L[ℝ] ℝ := EuclideanSpace.proj j
  let f := L ∘ φ
  let g := fun x => fderiv ℝ f x e
  have h1 : ContDiff ℝ 1 f := L.contDiff.comp (hφ.1.of_le (by simp))
  have h2 : Continuous g := (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hs : tsupport f ⊆ D.domain := by
    apply Set.Subset.trans _ hφ.2.2
    apply closure_mono
    intro x hx
    change φ x ≠ 0
    intro h
    exact hx (by simp [f,h])
  have hsf := (subset_tsupport f).trans hs
  have hsg : Function.support g ⊆ D.domain :=
    (subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ e).trans hs)
  let c := ⟪D.center,e⟫_ℝ
  have slab : ∀ x, f x ≠ 0 → c - D.radius < ⟪x,e⟫_ℝ ∧ ⟪x,e⟫_ℝ < c + D.radius := by
    intro x hx
    have hd := Metric.mem_ball.mp (hsf hx)
    rw [dist_eq_norm] at hd
    have hi := abs_real_inner_le_norm (x - D.center) e
    rw [inner_sub_left, he, mul_one] at hi
    obtain ⟨a,b⟩ := abs_lt.mp (hi.trans_lt hd)
    unfold c
    constructor <;> linarith
  have hraw := eLpNorm_le_translation_integral h1.continuous.aestronglyMeasurable h2 e
    (sub_pos.mpr (show c - D.radius < c + D.radius by linarith))
    (show (1 : ENNReal) ≤ 2 by norm_num) (by norm_num)
    (slab_pointwise_bound h1 e he (by linarith) slab)
  rw [show c + D.radius - (c - D.radius) = 2 * D.radius by ring] at hraw
  have ha : (fun x => u.fst x j) =ᵐ[D.measure] f :=
    hf.mono fun x hx => congrArg L hx
  have hb : g =ᵐ[D.measure] (fun x => row u.snd j x i) := by
    filter_upwards [hg] with x hx
    unfold g f
    rw [fderiv_comp x L.differentiableAt (hφ.1.differentiable (by simp) x), hx]
    rw [L.fderiv]
    rfl
  have hm : MemLp (row u.snd j) 2 D.measure :=
    MemLp.of_eval_piLp fun k => (entry k j).comp_memLp u.snd
  rw [eLpNorm_congr_ae ha]
  have aux : eLpNorm f 2 D.measure ≤ ENNReal.ofReal (2 * D.radius) *
      eLpNorm g 2 D.measure := by
    unfold measure
    rw [eLpNorm_restrict_eq_of_support_subset h1.continuous.aestronglyMeasurable hsf,
      eLpNorm_restrict_eq_of_support_subset h2.aestronglyMeasurable hsg]
    exact hraw
  rw [eLpNorm_congr_ae hb] at aux
  have hmono : eLpNorm (fun x => row u.snd j x i) 2 D.measure ≤
      eLpNorm (row u.snd j) 2 D.measure :=
    eLpNorm_mono (h2.aestronglyMeasurable.congr hb) (fun x => PiLp.norm_apply_le (row u.snd j x) i)
  have hh := aux.trans (mul_le_mul_right hmono _)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ 2 * D.radius by positivity)]
    using ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.ne) hh

theorem zeroPoincare : DiskPoincareSpec.zeroPoincare := by
  intro m q D u hu
  have hc : IsClosed {v : D.Pair q | ‖v.fst‖ ≤ 2 * D.radius * ‖v.snd‖} :=
    isClosed_le (WithLp.continuous_fst _ _ _).norm
      (continuous_const.mul (WithLp.continuous_snd _ _ _).norm)
  exact closure_minimal (fun v hv => testBound D v hv) hc hu.2

end A056.Disk
