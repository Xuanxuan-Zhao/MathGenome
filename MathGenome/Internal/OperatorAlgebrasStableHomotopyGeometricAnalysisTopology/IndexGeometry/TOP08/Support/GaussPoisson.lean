import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.GaussPoisson
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

noncomputable section
open MeasureTheory Complex UnitAddTorus Set Filter
open scoped Real Matrix Topology RealInnerProductSpace
namespace IndexGeometry.TOP08.GaussPoisson
variable {n : ℕ}
private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev L (n : ℕ) := Fin n → ℤ
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private def inc (x : L n) : V n := fun i => x i

private def cube (z : L n) : Set (V n) := {x | ∀ i, ⌈x i⌉ = z i}

private lemma unfoldIntegral {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {g : V n → B} (hg : Integrable g) :
    HasSum (fun z : L n => ∫ x in cube 0, g (x + inc z)) (∫ x, g x) := by
  have hm (z : L n) : MeasurableSet (cube z) := by
    simp only [cube, Int.ceil_eq_iff, ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
        (measurableSet_le (measurable_pi_apply i) measurable_const)
  have hd : Pairwise (Function.onFun Disjoint (cube (n := n))) := by
    intro z w h
    exact disjoint_left.mpr fun x hx hy => h (funext fun i => (hx i).symm.trans (hy i))
  have hu : (⋃ z : L n, cube z) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨fun i => ⌈x i⌉, fun i => rfl⟩
  have hs := hasSum_integral_iUnion hm hd hg.integrableOn
  rw [hu, setIntegral_univ] at hs
  refine hs.congr_fun fun z => ?_
  have he : (fun x => x + inc z) ⁻¹' cube z = cube 0 := by
    ext x
    simp [cube, inc, Int.ceil_add_intCast]
  rw [← he]
  exact ((measurePreserving_add_right volume (inc z)).setIntegral_preimage_emb
    (Homeomorph.addRight (inc z)).measurableEmbedding g (cube z))

private lemma unfoldTsum {g : V n → ℂ} (hg : Integrable g) :
    (∫ x in cube 0, ∑' z : L n, g (x + inc z)) = ∫ x, g x := by
  rw [← (unfoldIntegral hg).tsum_eq]
  exact (integral_tsum_of_summable_integral_norm
    (F := fun z x => g (x + inc z)) (fun z => (hg.comp_add_right (inc z)).integrableOn)
    (unfoldIntegral hg.norm).summable).symm

private lemma sumGauss {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Summable (fun z : L n => Real.exp (-a * ‖lattice z‖ ^ 2)) := by
  have h : Summable fun z : ℤ => Real.exp (-a * (z : ℝ) ^ 2) := by
    have h' := summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ) < 2))
      ((isLittleO_exp_neg_mul_sq_cocompact (a := (a : ℂ)) (by simpa) (-2)).isBigO.comp_tendsto
        Int.tendsto_coe_cofinite)
    simpa [Function.comp_def, Complex.norm_exp, ← ofReal_pow] using h'.norm
  simp only [EuclideanSpace.real_norm_sq_eq, lattice]
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    rw [← (Fin.consEquiv (n := n) (fun _ => ℤ)).summable_iff]
    refine (h.mul_of_nonneg ih (fun i => (Real.exp_pos _).le)
      (fun i => (Real.exp_pos _).le)).congr ?_
    rintro ⟨i,z⟩
    simp [Fin.sum_univ_succ, Fin.consEquiv, mul_add, Real.exp_add]

private def proj (x : V n) : UnitAddTorus (Fin n) := fun i => x i

private lemma proj_add (x : V n) (z : L n) : proj (x + inc z) = proj x := by
  funext i
  change ((↑(x i + (z i : ℝ))) : AddCircle (1 : ℝ)) = ↑(x i)
  rw [AddCircle.coe_add, add_eq_left, AddCircle.coe_eq_zero_iff]
  exact ⟨z i, by simp⟩

private lemma descend {g : V n → ℂ} (hg : Continuous g)
    (hp : ∀ x z, g (x + inc z) = g x) :
    ∃ f : C(UnitAddTorus (Fin n), ℂ), ∀ x, f (proj x) = g x := by
  let q : C(V n, UnitAddTorus (Fin n)) :=
    ⟨proj, continuous_pi fun i => AddCircle.continuous_mk' _ |>.comp (continuous_apply i)⟩
  have hq : Topology.IsQuotientMap q := by
    have ho : IsOpenMap q :=
      IsOpenMap.piMap (f := fun _ : Fin n => fun x : ℝ => (x : AddCircle (1:ℝ)))
        (fun _ => QuotientAddGroup.isOpenMap_coe) (Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
    refine ho.isQuotientMap q.continuous fun x => ?_
    choose y hy using fun i => QuotientAddGroup.mk_surjective (x i)
    exact ⟨y, funext hy⟩
  let G : C(V n, ℂ) := ⟨g, hg⟩
  have ht : Function.FactorsThrough G q := by
    intro x y h
    have H (i : Fin n) : ∃ k : ℤ, (k : ℝ) = y i - x i := by
      have hi : (↑(y i - x i) : AddCircle (1 : ℝ)) = 0 := by
        rw [AddCircle.coe_sub, sub_eq_zero]
        exact (congrFun h i).symm
      simpa using (AddCircle.coe_eq_zero_iff _).mp hi
    choose z hz using H
    have e : y = x + inc z := funext fun i => by simp [inc, hz]
    rw [e]
    exact (hp x z).symm
  exact ⟨hq.lift G ht, fun x => DFunLike.congr_fun (hq.lift_comp G ht) x⟩

private lemma contPeriod {a : ℝ} (ha : 0 < a) {g : E n → ℂ} (hg : Continuous g)
    (hb : ∀ x, ‖g x‖ ≤ Real.exp (-a * ‖x‖ ^ 2)) :
    Continuous (fun x : E n => ∑' z : L n, g (x + lattice z)) := by
  rw [continuous_iff_continuousAt]
  intro x
  let r := ‖x‖ + 1
  have hx : x ∈ Metric.ball (0 : E n) r := by simp [r]
  refine ContinuousOn.continuousAt (continuousOn_tsum
    (f := fun z y => g (y + lattice z)) (fun z => (hg.comp
      (continuous_id.add continuous_const)).continuousOn)
    ((sumGauss (half_pos ha) n).mul_left (Real.exp (a * r ^ 2))) ?_)
    (Metric.isOpen_ball.mem_nhds hx)
  intro z y hy
  refine (hb _).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h : ‖lattice z‖ ≤ ‖y + lattice z‖ + ‖y‖ := by
    simpa using norm_sub_le (y + lattice z) y
  rw [Metric.mem_ball, dist_zero_right] at hy
  have k : ‖lattice z‖ ^ 2 ≤ 2 * ‖y + lattice z‖ ^ 2 + 2 * r ^ 2 := by
    nlinarith [sq_le_sq₀ (norm_nonneg (lattice z)) (by positivity) |>.mpr h,
      sq_nonneg (‖y + lattice z‖ - ‖y‖), norm_nonneg y]
  nlinarith [mul_le_mul_of_nonneg_left k ha.le]

private def wave (y : L n) (x : V n) := mFourier (-y) (proj x)

private lemma poisson {a : ℝ} (ha : 0 < a) {g : E n → ℂ} (hg : Continuous g)
    (hb : ∀ x, ‖g x‖ ≤ Real.exp (-a * ‖x‖ ^ 2))
    (hi : ∀ y : L n, Integrable (fun x : V n => wave y x * g (WithLp.toLp 2 x)))
    {d : L n → ℂ} (hd : Summable d)
    (ht : ∀ y : L n, (∫ x : V n, wave y x * g (WithLp.toLp 2 x)) = d y) :
    (∑' z : L n, g (lattice z)) = ∑' y, d y := by
  let G := fun x : V n => ∑' z : L n, g (WithLp.toLp 2 x + lattice z)
  have hc : Continuous G := (contPeriod ha hg hb).comp (PiLp.continuous_toLp 2 _)
  have hp (x : V n) (w : L n) : G (x + inc w) = G x := by
    refine Eq.trans ?_ ((Equiv.addLeft w).tsum_eq (fun z => g (WithLp.toLp 2 x + lattice z)))
    apply tsum_congr
    intro z
    congr 1
    ext i
    simp [inc, lattice, add_assoc]
  obtain ⟨f,hf⟩ := descend hc hp
  have he : mFourierCoeff f = d := by
    funext y
    rw [mFourierCoeff_eq_integral f y (fun _ => -1), ← ht, ← unfoldTsum (hi y)]
    have hs : {x : V n | ∀ i, x i ∈ Ioc (-1 : ℝ) (-1 + 1)} = cube 0 := by
      ext x
      simp [cube, Int.ceil_eq_iff]
    rw [hs]
    apply integral_congr_ae
    filter_upwards with x
    change wave y x * f (proj x) = _
    rw [hf]
    unfold G
    rw [← tsum_mul_left]
    apply tsum_congr
    intro z
    simp only [wave, proj_add]
    rfl
  have h := hasSum_mFourier_series_apply_of_summable (f := f) (he.symm ▸ hd) (proj 0)
  rw [he, hf] at h
  simpa [G, mFourier, proj] using h.tsum_eq.symm

private lemma wave_eq (y : L n) (x : V n) :
    wave y x = exp ((-2 * π * I) * (⟪lattice y, WithLp.toLp 2 x⟫ : ℂ)) := by
  simp only [wave, mFourier, proj, ContinuousMap.coe_mk, fourier_coe_apply, ← Complex.exp_sum,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ofReal_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [lattice]
  ring

private def gauss (e : E n ≃ₗᵢ[ℝ] E n) (b : Fin n → ℂ) (x : E n) :=
  exp (-∑ i, b i * (e x i : ℂ) ^ 2)

private lemma gauss_bound (e : E n ≃ₗᵢ[ℝ] E n) (b : Fin n → ℂ)
    {a : ℝ} (ha : ∀ i, a ≤ (b i).re) (x : E n) :
    ‖gauss e b x‖ ≤ Real.exp (-a * ‖x‖ ^ 2) := by
  rw [gauss, norm_exp, Real.exp_le_exp, neg_re, neg_mul, neg_le_neg_iff,
    ← e.norm_map x, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, re_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← ofReal_pow, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _)

private lemma gauss_sum (e : E n ≃ₗᵢ[ℝ] E n) (b : Fin n → ℂ)
    (hb : ∀ i, 0 < (b i).re) : Summable fun z : L n => gauss e b (lattice z) := by
  have ht : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ i, a < (b i).re :=
    eventually_all.mpr fun i => gt_mem_nhds (hb i)
  have hp : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,hh⟩ := (hp.and (ht.filter_mono nhdsWithin_le_nhds)).exists
  exact (sumGauss ha n).of_norm_bounded fun z => gauss_bound e b (fun i => (hh i).le) _

private lemma transform (e : E n ≃ₗᵢ[ℝ] E n) (b : Fin n → ℂ)
    (hb : ∀ i, 0 < (b i).re) (y : L n) :
    Integrable (fun x : V n => wave y x * gauss e b (WithLp.toLp 2 x)) ∧
    (∫ x : V n, wave y x * gauss e b (WithLp.toLp 2 x)) =
      ∏ i, ((π : ℂ) / b i) ^ (1/2 : ℂ) *
        exp ((-2 * π * I * e (lattice y) i) ^ 2 / (4 * b i)) := by
  let c : Fin n → ℂ := fun i => -2 * π * I * e (lattice y) i
  have mp := (PiLp.volume_preserving_ofLp (Fin n)).comp
    (e.symm.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin n)))
  have me := (MeasurableEquiv.toLp 2 (V n)).symm.measurableEmbedding.comp
    (e.symm.toHomeomorph.measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 (V n)).measurableEmbedding)
  have eq : (fun x : V n => wave y x * gauss e b (WithLp.toLp 2 x)) ∘
      (WithLp.ofLp ∘ (e.symm ∘ WithLp.toLp 2)) =
      fun v : V n => exp (-∑ i, b i * (v i : ℂ)^2 + ∑ i, c i * v i) := by
    funext v
    simp only [Function.comp_apply, wave_eq, gauss, WithLp.toLp_ofLp, e.apply_symm_apply,
      ← Complex.exp_add]
    rw [add_comm, ← e.inner_map_map (lattice y), e.apply_symm_apply]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ofReal_sum, ofReal_mul,
      Finset.mul_sum, c, mul_assoc]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← mp.integrable_comp_emb me, ← mp.integral_comp me, eq]
  refine ⟨GaussianFourier.integrable_cexp_neg_sum_mul_add hb c, ?_⟩
  exact (integral_congr_ae (Eventually.of_forall (fun v => congrFun eq v))).trans
    (GaussianFourier.integral_cexp_neg_sum_mul_add hb c)

variable (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : (A.map (Int.cast : ℤ → ℝ)).IsHermitian)

private lemma quadratic (z : L n) :
    (∑ i, hA.eigenvalues i * (hA.eigenvectorBasis.repr (lattice z) i)^2) =
      ((z ⬝ᵥ (A *ᵥ z) : ℤ) : ℝ) := by
  let M := A.map (Int.cast : ℤ → ℝ)
  let T := Matrix.toEuclideanLin M
  let e := hA.eigenvectorBasis
  have ht : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have he (i : Fin n) : T (e i) = hA.eigenvalues i • e i := by
    apply WithLp.ofLp_injective
    exact hA.mulVec_eigenvectorBasis i
  have hi (i : Fin n) : e.repr (T (lattice z)) i =
      hA.eigenvalues i * e.repr (lattice z) i := by
    rw [OrthonormalBasis.repr_apply_apply, ← ht, he, real_inner_smul_left,
      OrthonormalBasis.repr_apply_apply]
  trans ⟪lattice z, T (lattice z)⟫
  · rw [← e.repr.inner_map_map]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hi, sq, mul_assoc]
    rfl
  · simp [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
      M, lattice, dotProduct, Matrix.mulVec, mul_comm]

private def weights (ε : ℝ) (i : Fin n) := (π : ℂ) * coeff ε (hA.eigenvalues i)

private lemma cancelPhase (heven : ∀ x : L n, Even (x ⬝ᵥ (A *ᵥ x))) (ε : ℝ) (z : L n) :
    gauss hA.eigenvectorBasis.repr (weights A hA ε) (lattice z) = primal ε z := by
  obtain ⟨k,hk⟩ := heven z
  have hq := quadratic A hA z
  rw [hk] at hq
  have hn := EuclideanSpace.real_norm_sq_eq (hA.eigenvectorBasis.repr (lattice z))
  rw [LinearIsometryEquiv.norm_map] at hn
  unfold gauss primal
  conv_rhs => rw [← mul_one (exp _), ← exp_int_mul_two_pi_mul_I k, ← exp_add]
  congr 1
  have hq' := congrArg Complex.ofReal hq
  have hn' := congrArg Complex.ofReal hn
  push_cast at hn' hq'
  rw [hn']
  have hh : (k : ℂ) * (2 * π * I) =
      (π : ℂ) * I * ∑ i, (hA.eigenvalues i : ℂ) *
        (hA.eigenvectorBasis.repr (lattice z) i : ℂ)^2 := by
    rw [hq']
    ring
  rw [hh, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold weights coeff
  ring

private lemma coeff_pos {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 < (coeff ε t).re := by
  simpa [coeff] using hε

private lemma dual_eq (ε : ℝ) (y : L n) :
    dual A hA ε y = gauss hA.eigenvectorBasis.repr
      (fun i => (π : ℂ) / coeff ε (hA.eigenvalues i)) (lattice y) := by
  unfold dual gauss
  rw [neg_mul, Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma dual_sum {ε : ℝ} (hε : 0 < ε) : Summable (dual A hA ε) := by
  simp_rw [show dual A hA ε = _ from funext (dual_eq A hA ε)]
  apply gauss_sum
  intro i
  rw [div_eq_mul_inv, re_ofReal_mul, inv_re]
  have h := coeff_pos hε (hA.eigenvalues i)
  refine mul_pos Real.pi_pos (div_pos h (normSq_pos.mpr ?_))
  intro he
  simp [he] at h

private lemma dualTransform {ε : ℝ} (hε : 0 < ε) (y : L n) :
    (∏ i, ((π : ℂ) / weights A hA ε i) ^ (1/2 : ℂ) *
        exp ((-2 * π * I * hA.eigenvectorBasis.repr (lattice y) i) ^ 2 /
          (4 * weights A hA ε i))) = factor A hA ε * dual A hA ε y := by
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, factor, dual, Finset.mul_sum]
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    unfold weights
    rw [div_mul_eq_div_div, div_self hp, one_div]
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hn : coeff ε (hA.eigenvalues i) ≠ 0 := by
      intro he
      have h := coeff_pos hε (hA.eigenvalues i)
      simp [he] at h
    unfold weights
    field_simp
    ring_nf
    simp [I_sq]

/-- Lattice Poisson identity of TOP08-1.A12. Unimodularity is only needed
for the subsequent limit, so the identity holds for all even symmetric forms. -/
theorem identity (heven : ∀ x : Fin n → ℤ, Even (x ⬝ᵥ (A *ᵥ x)))
    (ε : ℝ) (hε : 0 < ε) :
    Summable (primal (n := n) ε) ∧ Summable (dual A hA ε) ∧
    (∑' x : Fin n → ℤ, primal ε x) = factor A hA ε * ∑' y, dual A hA ε y := by
  let e := hA.eigenvectorBasis.repr
  let b := weights A hA ε
  have ha := mul_pos Real.pi_pos hε
  have hr (i : Fin n) : (b i).re = π * ε := by simp [b, weights, coeff]
  have hb (i : Fin n) : 0 < (b i).re := (hr i).symm ▸ ha
  have hd := dual_sum A hA hε
  refine ⟨(gauss_sum e b hb).congr (cancelPhase A hA heven ε), hd, ?_⟩
  have hc : Continuous (gauss e b) := by unfold gauss; fun_prop
  have ht := transform e b hb
  rw [← tsum_mul_left]
  exact (tsum_congr (cancelPhase A hA heven ε)).symm.trans
    (poisson ha hc (gauss_bound e b (fun i => (hr i).ge))
      (fun y => (ht y).1) (hd.mul_left (factor A hA ε))
      (fun y => (ht y).2.trans (dualTransform A hA hε y)))

end IndexGeometry.TOP08.GaussPoisson
