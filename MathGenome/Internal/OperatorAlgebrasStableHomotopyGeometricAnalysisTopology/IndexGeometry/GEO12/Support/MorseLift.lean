import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MorseLift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletSpectrum
import Mathlib.Geometry.Manifold.BumpFunction
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Manifold ContDiff Topology
namespace IndexGeometry.GEO12.Morse
open Dirichlet Hypersurface Geometry WeakEmbedding
attribute [local instance] Dirichlet.baseMeas Dirichlet.borelSpace
open private smul_real from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletSpectrum
variable {M : Manifold}

/- Truncating in the value variable gives interior support even without a boundary collar. -/
private def bump : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
private def trim (n : ℕ) (t : ℝ) := t - t * bump (n * t)
private theorem ts (n : ℕ) : ContDiff ℝ ∞ (trim n) :=
  contDiff_id.sub (contDiff_id.mul (bump.contDiff.comp (contDiff_const.mul contDiff_id)))

private lemma near (n : ℕ) : trim n =ᶠ[𝓝 0] 0 := by
  have h : Tendsto (fun t : ℝ => n * t) (𝓝 0) (𝓝 0) := by
    have e : Tendsto (fun t : ℝ => n * t) (𝓝 0) (𝓝 ((n:ℝ)*0)) := (continuous_const.mul continuous_id : Continuous (fun t : ℝ => n * t)).tendsto 0
    rwa [mul_zero] at e
  filter_upwards [h.eventually bump.eventuallyEq_one] with t ht
  change bump (n * t) = 1 at ht
  simp [trim,ht]

private lemma far {t : ℝ} (ht : t ≠ 0) :
    ∀ᶠ n : ℕ in atTop, trim n =ᶠ[𝓝 t] id := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (bump.rOut / |t|))] with n hn
  have h : bump.rOut < dist ((n : ℝ) * t) 0 := by
    simpa [Real.dist_eq, abs_mul] using (div_lt_iff₀ (abs_pos.mpr ht)).mp hn
  filter_upwards [((continuous_const.mul continuous_id : Continuous (fun y : ℝ => n * y)).dist
    continuous_const).continuousAt.eventually (lt_mem_nhds h)] with y hy
  change bump.rOut < dist ((n:ℝ)*y) 0 at hy
  simp [trim,bump.zero_of_le_dist (le_of_lt hy)]

private def mask (t : ℝ) : ℝ := if t = 0 then 0 else 1

private lemma limits (t : ℝ) :
    (∀ᶠ n in atTop, trim n t = t) ∧ (∀ᶠ n in atTop, deriv (trim n) t = mask t) := by
  by_cases h : t = 0
  · subst t
    exact ⟨Eventually.of_forall fun n => (near n).eq_of_nhds,
      Eventually.of_forall fun n => by rw [(near n).deriv_eq]; simp [mask]⟩
  exact ⟨(far h).mono fun n hn => hn.eq_of_nhds, (far h).mono fun n hn => by
    rw [hn.deriv_eq]; simp [mask,h]⟩

private lemma bounds : ∃ C : ℝ, ∀ n t, |deriv (trim n) t| ≤ C := by
  have hs : ContDiff ℝ ∞ (fun t : ℝ => t * bump t) := contDiff_id.mul bump.contDiff
  obtain ⟨b,hb⟩ := (show HasCompactSupport (fun t : ℝ => t * bump t) from bump.hasCompactSupport.mul_left).deriv.exists_bound_of_continuous
    (hs.continuous_deriv (by simp))
  refine ⟨1+b, fun n t => ?_⟩
  have h := hb (n*t)
  have hd := (bump.contDiff (n := ⊤)).differentiable (by simp)
  have he := (hasDerivAt_id' t).sub ((hasDerivAt_id' t).mul
    ((hd (n*t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_mul (n : ℝ))))
  change ‖deriv ((fun x : ℝ => x) * ⇑bump) ((n:ℝ)*t)‖ ≤ b at h
  rw [Real.norm_eq_abs, ((hasDerivAt_id' ((n:ℝ)*t)).mul (hd _).hasDerivAt).deriv] at h
  change |deriv ((fun x : ℝ => x) - (fun x : ℝ => x) * (⇑bump ∘ HMul.hMul (n:ℝ))) t| ≤ _
  rw [he.deriv]
  refine (abs_sub _ _).trans (add_le_add (le_of_eq (abs_one : |(1:ℝ)| = 1)) ?_)
  simpa only [Function.comp_apply,mul_one,mul_assoc,mul_comm,mul_left_comm] using h

private lemma valBound (n : ℕ) (t : ℝ) : |trim n t| ≤ |t| := by
  unfold trim
  have h := bump.nonneg (x := n*t)
  have k := bump.le_one (x := n*t)
  rw [show t - t * bump (n*t) = t * (1 - bump (n*t)) by ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith))

private def approx (f : Test M) (n : ℕ) : Core M :=
  ⟨trim n ∘ f.val, (ts n).contMDiff.comp_contMDiffOn f.property.1, by
    intro x hx
    by_contra h
    have hb : x ∈ M.model.boundary M := by rw [← ModelWithCorners.compl_interior]; exact h
    have hc := (continuousOn_univ.mp f.property.1.continuousOn).tendsto x
    rw [f.property.2 x hb] at hc
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hc.eventually (near n))) hx⟩

private lemma grad_trim (g : RiemannianMetric M) (f : Test M) (n : ℕ) (x : M) :
    gradient g (approx f n).val x = deriv (trim n) (f.val x) • gradient g f.val x := by
  by_contra h
  apply (g.positive x _ (sub_ne_zero.mpr h)).ne'
  suffices ∀ v : Tangent M x, g.g x v (gradient g (approx f n).val x - deriv (trim n) (f.val x) • gradient g f.val x) = 0 from this _
  intro v
  rw [map_sub, gradient_pair, map_smul, gradient_pair, smul_eq_mul, sub_eq_zero]
  have he := mfderiv_comp_apply x (((ts n).contMDiff (f.val x)).mdifferentiableAt (by simp))
    ((contMDiffOn_univ.mp f.property.1 x).mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv] at he
  refine he.trans ?_
  change fderiv ℝ (trim n) (f.val x) (Geometry.d f.val x v) = _
  rw [fderiv_eq_deriv_mul]

private def G (g : RiemannianMetric M) (f h : Test M) (x : M) :=
  g.g x (gradient g f.val x) (gradient g h.val x)

private lemma gc (g : RiemannianMetric M) (f h : Test M) : Continuous (G g f h) := by
  refine continuous_iff_continuousAt.mpr fun a => ContinuousOn.continuousAt
    (s := (Sobolev.chart a).source) ?_ (extChartAt_source_mem_nhds a)
  suffices ScalarOn M (Sobolev.chart a).source (G g f h) from this.continuousOn
  let b := coordinateFrame a
  let A := fun x => gram g x (b x)
  have hm (i j) : ScalarOn M (Sobolev.chart a).source (fun x => A x i j) :=
    g.smooth _ (isOpen_extChartAt_source a) _ _ (coordinateFrame_smooth a i)
      (coordinateFrame_smooth a j)
  have hd (p : Test M) (i) : ScalarOn M (Sobolev.chart a).source
      (fun x => Geometry.d p.val x (b x i)) :=
    scalar_derivative_smooth p.val p.property.1 (coordinateFrame_smooth a i)
  have hs : ScalarOn M (Sobolev.chart a).source (fun x =>
      ∑ i, (∑ j, (A x)⁻¹ i j * Geometry.d f.val x (b x j)) * Geometry.d h.val x (b x i)) := by
    apply contMDiffOn_finsetSum
    intro i _
    apply smul_real _ (hd h i)
    apply contMDiffOn_finsetSum
    intro j _
    exact smul_real (smooth_inverse A hm (fun x _ => (gram_positive g x _).det_pos.ne') i j)
      (hd f j)
  apply hs.congr
  intro x _
  unfold G
  rw [gradient_pair, gradient_solve g f.val x (b x)]
  simp only [Geometry.d, solve, map_sum, map_smul, Matrix.mulVec, dotProduct, A]
  rfl

private lemma tc (f : Test M) : Continuous f.val := continuousOn_univ.mp f.property.1.continuousOn

variable [CompactSpace M] {D : PositiveDensity M} (ν : Sobolev.DensityMeasure D)
variable (g : RiemannianMetric M) (W : M → ℝ)

private def masked (f h : Test M) (x : M) :=
  mask (f.val x) * (mask (h.val x) * G g f h x) + W x * f.val x * h.val x

private def integrand (f h : Test M) (p : ℕ × ℕ) (x : M) :=
  deriv (trim p.1) (f.val x) * (deriv (trim p.2) (h.val x) * G g f h x) +
    W x * trim p.1 (f.val x) * trim p.2 (h.val x)

/- The two indices tend to infinity independently. This also controls mixed terms in the Cauchy criterion. -/
private lemma limInt (hw : Continuous W) (f h : Test M) :
    Tendsto (fun p => ∫ x, integrand g W f h p x ∂ν.μ) atTop
      (𝓝 (∫ x, masked g W f h x ∂ν.μ)) := by
  obtain ⟨C,hC⟩ := bounds
  have hp : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => C * (C * |G g f h x|) + |W x| * |f.val x| * |h.val x|)
  · apply Eventually.of_forall
    intro p
    exact (((((ts p.1).continuous_deriv (by simp)).comp (tc f)).mul
      ((((ts p.2).continuous_deriv (by simp)).comp (tc h)).mul (gc g f h))).add
        ((hw.mul ((ts p.1).continuous.comp (tc f))).mul
          ((ts p.2).continuous.comp (tc h)))).aestronglyMeasurable
  · refine Eventually.of_forall fun p => ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs]
    unfold integrand
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    gcongr ?_ * (?_ * _) + _ * ?_ * ?_ <;> first | apply hC | apply valBound
  · have := volume_finite ν
    exact int_of_cont ν ((continuous_const.mul (continuous_const.mul (gc g f h).abs)).add
      ((hw.abs.mul (tc f).abs).mul (tc h).abs))
  · refine ae_of_all _ fun x => tendsto_nhds_of_eventually_eq ?_
    rw [← prod_atTop_atTop_eq]
    filter_upwards [tendsto_fst.eventually (limits (f.val x)).1,
      tendsto_fst.eventually (limits (f.val x)).2,
      tendsto_snd.eventually (limits (h.val x)).1,
      tendsto_snd.eventually (limits (h.val x)).2] with p a b c d
    unfold integrand masked
    rw [a,b,c,d]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (J : H →L[ℝ] Lp ℝ 2 ν.μ) (L : Core M → H)

private lemma hilbertLimit (u : ℕ → H) {r : ℝ}
    (hu : Tendsto (fun p : ℕ × ℕ => inner ℝ (u p.1) (u p.2)) atTop (𝓝 r)) :
    ∃ v, Tendsto u atTop (𝓝 v) := by
  apply cauchySeq_tendsto_of_complete
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have hn : Tendsto (fun n => ‖u n‖^2) atTop (𝓝 r) := by
    simpa only [Function.comp_def, real_inner_self_eq_norm_sq] using hu.comp tendsto_atTop_diagonal
  rw [← prod_atTop_atTop_eq] at hu ⊢
  have he := ((hn.comp (tendsto_fst (g := atTop))).sub
    (hu.const_mul 2)).add (hn.comp tendsto_snd)
  have hr : r - 2*r + r = 0 := by ring
  rw [hr] at he
  simp only [dist_eq_norm]
  simpa only [Function.comp_def, ← norm_sub_sq_real, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_zero] using he.sqrt

private def asTest (b : Core M) : Test M :=
  ⟨b.val,b.property.1, fun x hx => by
    by_contra h
    have hi := b.property.2 (subset_closure (show x ∈ Function.support b.val from h))
    rw [← ModelWithCorners.compl_interior] at hx
    exact hx hi⟩

omit [CompactSpace M] in
private lemma repLimit (u : ℕ → Lp ℝ 2 ν.μ) (v : Lp ℝ 2 ν.μ) (f : M → ℝ)
    (hu : Tendsto u atTop (𝓝 v)) (ha : ∀ n, ⇑(u n) =ᵐ[ν.μ] trim n ∘ f) :
    ⇑v =ᵐ[ν.μ] f := by
  obtain ⟨s,hs,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  filter_upwards [hlim, ae_all_iff.mpr ha] with x hx hx'
  refine tendsto_nhds_unique hx (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [hs.tendsto_atTop.eventually (limits (f x)).1] with n hn
  exact (hx' (s n)).trans hn

omit [CompleteSpace H] in
private lemma innerLimit (u v : ℕ → H) (x y : H) (r : ℝ)
    (hx : Tendsto u atTop (𝓝 x)) (hy : Tendsto v atTop (𝓝 y))
    (hl : Tendsto (fun p : ℕ × ℕ => inner ℝ (u p.1) (v p.2)) atTop (𝓝 r)) :
    inner ℝ x y = r := by
  have e : Tendsto (fun n => inner ℝ (u n) (v n)) atTop (𝓝 (inner ℝ x y)) := hx.inner hy
  exact tendsto_nhds_unique e (hl.comp tendsto_atTop_diagonal)

private lemma maskedLift (hw : Continuous W) (hi : Function.Injective J) (hd : DenseRange L)
    (ha : ∀ b, ⇑(J (L b)) =ᵐ[ν.μ] b.val)
    (he : ∀ b k, inner ℝ (L b) (L k) = ∫ x, G g (asTest b) (asTest k) x +
      W x * b.val x * k.val x ∂ν.μ) :
    ∃ F : Test M → H, DenseRange F ∧ (∀ b, F (asTest b) = L b) ∧
      (∀ f, ⇑(J (F f)) =ᵐ[ν.μ] f.val) ∧
      ∀ f h, inner ℝ (F f) (F h) = ∫ x, masked g W f h x ∂ν.μ := by
  have hl (f h : Test M) : Tendsto (fun p : ℕ × ℕ =>
      inner ℝ (L (approx f p.1)) (L (approx h p.2))) atTop
        (𝓝 (∫ x, masked g W f h x ∂ν.μ)) := by
    refine (limInt ν g W hw f h).congr' (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [he]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    simp only [integrand, G, asTest, grad_trim, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [mul_left_comm (deriv (trim p.1) _)]
    rfl
  choose F hF using fun f => hilbertLimit (fun n => L (approx f n)) (hl f f)
  have hj (f : Test M) : ⇑(J (F f)) =ᵐ[ν.μ] f.val := by
    exact repLimit ν (fun n => J (L (approx f n))) (J (F f)) f.val
      ((J.continuous.tendsto _).comp (hF f)) (fun n => ha (approx f n))
  have hb (b : Core M) : F (asTest b) = L b :=
    hi (Lp.ext ((hj (asTest b)).trans (ha b).symm))
  refine ⟨F, fun y => closure_mono (s := range L) (t := range F) (fun z ⟨b,e⟩ => ⟨asTest b,(hb b).trans e⟩) (hd y),
    hb, hj, fun f h => ?_⟩
  exact innerLimit _ _ _ _ _ (hF f) (hF h) (hl f h)

/- Injectivity identifies the limiting lift on the core, so masking cannot remove any core energy. -/
private lemma coreZero (hw : Continuous W) (b : Core M)
    (he : (∫ x, masked g W (asTest b) (asTest b) x ∂ν.μ) =
      ∫ x, G g (asTest b) (asTest b) x + W x * b.val x * b.val x ∂ν.μ) :
    ∀ᵐ x ∂ν.μ, b.val x = 0 → gradient g b.val x = 0 := by
  have := volume_finite ν
  let f := asTest b
  let s := {x | f.val x = 0}
  have hs : MeasurableSet s := (isClosed_eq (tc f) continuous_const).measurableSet
  have hi := int_of_cont ν (gc g f f)
  have hk := int_of_cont ν ((hw.mul (tc f)).mul (tc f))
  have h : (∫ x, s.indicator (G g f f) x ∂ν.μ) = 0 := by
    have e : masked g W f f = fun x => (G g f f x + W x * f.val x * f.val x) -
        s.indicator (G g f f) x := by
      funext x
      by_cases hx : f.val x = 0 <;> simp [masked, mask, indicator, s,hx]
    change (∫ x, masked g W f f x ∂ν.μ) = ∫ x, G g f f x + W x * f.val x * f.val x ∂ν.μ at he
    rw [e, integral_sub (f := fun x => G g f f x + W x * f.val x * f.val x) (hi.add hk) (hi.indicator hs)] at he
    exact sub_eq_self.mp he
  have hn : 0 ≤ᵐ[ν.μ] s.indicator (G g f f) :=
    ae_of_all _ fun x => indicator_nonneg (fun y _ => metric_nonneg g y _) x
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn (hi.indicator hs)).mp h] with x hx
  intro hz
  rw [indicator_of_mem (show x ∈ s from hz)] at hx
  by_contra hne
  exact (g.positive x _ hne).ne' hx

/- Transfer the core result locally on the full-measure interior. -/
private lemma testZero
    (hb : ∀ b : Core M, ∀ᵐ x ∂ν.μ, b.val x = 0 → gradient g b.val x = 0)
    (f : Test M) : ∀ᵐ x ∂ν.μ, f.val x = 0 → gradient g f.val x = 0 := by
  let s := {x | x ∈ M.model.interior M ∧ f.val x = 0 ∧ gradient g f.val x ≠ 0}
  suffices sᶜ ∈ ae ν.μ by
    filter_upwards [this, volume_interior ν] with x hx hi
    exact fun hz => Classical.byContradiction fun h => hx ⟨hi,hz,h⟩
  apply (HereditarilyLindelofSpace.isLindelof s).compl_mem_sets_of_nhdsWithin
  intro x hx
  have ho : IsOpen (M.model.interior M) := M.model.isOpen_interior (n := ∞) (by simp)
  obtain ⟨b,_,hsub⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp
    (ho.mem_nhds hx.1)
  let k : Core M := ⟨⇑b * f.val, smul_real b.contMDiff.contMDiffOn f.property.1,
    (closure_mono (Function.support_mul_subset_left _ _)).trans hsub⟩
  let U := interior {y | k.val y = f.val y}
  have hu : x ∈ U := mem_interior_iff_mem_nhds.mpr (by
    filter_upwards [b.eventuallyEq_one] with y hy
    change b y = 1 at hy
    change b y * f.val y = f.val y
    rw [hy,one_mul])
  refine ⟨s ∩ U, inter_mem_nhdsWithin _ (isOpen_interior.mem_nhds hu), ?_⟩
  filter_upwards [hb k] with y hy
  rintro ⟨⟨_,hz,hn⟩,hu'⟩
  have he : k.val =ᶠ[𝓝 y] f.val := mem_interior_iff_mem_nhds.mp hu'
  apply hn
  have hd := hy (he.eq_of_nhds.trans hz)
  unfold Geometry.gradient Geometry.d at hd ⊢
  rwa [he.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ, ℝ))] at hd

omit [CompactSpace M] in
private lemma gradSub (f h : Test M) (x : M) :
    gradient g (f.val - h.val) x = gradient g f.val x - gradient g h.val x := by
  by_contra hh
  apply (g.positive x _ (sub_ne_zero.mpr hh)).ne'
  suffices ∀ v : Tangent M x, g.g x v (gradient g (f.val - h.val) x - (gradient g f.val x - gradient g h.val x)) = 0 from this _
  intro v
  rw [map_sub, map_sub, gradient_pair, gradient_pair, gradient_pair, sub_eq_zero]
  exact DFunLike.congr_fun (mvfderiv_sub
    ((contMDiffOn_univ.mp f.property.1 x).mdifferentiableAt (by simp))
    ((contMDiffOn_univ.mp h.property.1 x).mdifferentiableAt (by simp))) _

private def E (f h : Test M) (x : M) := G g f h x + W x * f.val x * h.val x

omit [CompactSpace M] in
private lemma ec (hw : Continuous W) (f h : Test M) : Continuous (E g W f h) :=
  (gc g f h).add ((hw.mul (tc f)).mul (tc h))

private lemma fullLift (hw : Continuous W) (hi : Function.Injective J) (hd : DenseRange L)
    (ha : ∀ b, ⇑(J (L b)) =ᵐ[ν.μ] b.val)
    (he : ∀ b k, inner ℝ (L b) (L k) = ∫ x, E g W (asTest b) (asTest k) x ∂ν.μ) :
    ∃ F : Test M → H, DenseRange F ∧ (∀ f, ⇑(J (F f)) =ᵐ[ν.μ] f.val) ∧
      ∀ f h, inner ℝ (F f) (F h) = ∫ x, E g W f h x ∂ν.μ := by
  obtain ⟨F,hF,hb,hj,hm⟩ := maskedLift ν g W J L hw hi hd ha he
  have hz := testZero ν g (fun b => coreZero ν g W hw b (by
    rw [← hm, hb]; exact he b b))
  refine ⟨F,hF,hj,fun f h => ?_⟩
  rw [hm]
  apply integral_congr_ae
  filter_upwards [hz f,hz h] with x hx hy
  by_cases a : f.val x = 0
  · simp [masked,E,G,mask,a,hx a]
  by_cases b : h.val x = 0
  · simp [masked,E,G,mask,b,hy b]
  simp [masked,E,mask,a,b]

private def diffTest (f h : Test M) : Test M :=
  ⟨f.val - h.val, f.property.1.sub h.property.1, fun x hx => by
    simp only [Pi.sub_apply,f.property.2 x hx,h.property.2 x hx,sub_self]⟩

omit [CompleteSpace H] in
private lemma distForm (hw : Continuous W) (F : Test M → H)
    (hf : ∀ f h, inner ℝ (F f) (F h) = ∫ x, E g W f h x ∂ν.μ)
    (f h : Test M) :
    dist (F f) (F h) ^ 2 = ∫ x, E g W (diffTest f h) (diffTest f h) x ∂ν.μ := by
  have := volume_finite ν
  have hi (u v) := int_of_cont ν (ec g W hw u v)
  rw [dist_eq_norm,norm_sub_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    hf,hf,hf,← integral_const_mul, ← integral_sub (hi f f) ((hi f h).const_mul 2),
    ← integral_add (f := fun x => E g W f f x - 2 * E g W f h x) ((hi f f).sub ((hi f h).const_mul 2)) (hi h h)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [E,G,diffTest,gradSub,Pi.sub_apply,map_sub,LinearMap.sub_apply]
  rw [g.symm x (gradient g h.val x) (gradient g f.val x)]
  ring

private lemma compare (hw : Continuous W) {C : ℝ} (hc : 1 ≤ C)
    (hw' : ∀ x, 1 ≤ W x ∧ W x ≤ C) (f : Test M) :
    (∫ x, f.val x ^ 2 + G g f f x ∂ν.μ) ≤ (∫ x, E g W f f x ∂ν.μ) ∧
    (∫ x, E g W f f x ∂ν.μ) ≤ C * ∫ x, f.val x ^ 2 + G g f f x ∂ν.μ := by
  have := volume_finite ν
  have hi : Integrable (fun x => f.val x ^ 2 + G g f f x) ν.μ :=
    int_of_cont ν (((tc f).pow 2).add (gc g f f))
  have hj := int_of_cont ν (ec g W hw f f)
  constructor
  · apply integral_mono hi hj
    intro x
    change f.val x ^ 2 + G g f f x ≤ G g f f x + W x * f.val x * f.val x
    rw [add_comm, mul_assoc, ← sq]
    exact add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) (hw' x).1)
  · rw [← integral_const_mul]
    apply integral_mono hj (hi.const_mul C)
    intro x
    change G g f f x + W x * f.val x * f.val x ≤ C * (f.val x ^ 2 + G g f f x)
    rw [mul_add, add_comm, mul_assoc, ← sq]
    exact add_le_add (mul_le_mul_of_nonneg_right (hw' x).2 (sq_nonneg _))
      (le_mul_of_one_le_left (metric_nonneg g x _) hc)

omit [CompleteSpace H] in
private lemma unshift (F : Test M → H) (hj : ∀ f, ⇑(J (F f)) =ᵐ[ν.μ] f.val)
    (V : M → ℝ) (hv : Continuous V) (c : ℝ)
    (he : ∀ f h, inner ℝ (F f) (F h) = ∫ x, E g (fun x => V x + c) f h x ∂ν.μ)
    (f h : Test M) :
    (∫ x, E g V f h x ∂ν.μ) = q J c (F f) (F h) := by
  have := volume_finite ν
  have hl : inner ℝ (J (F f)) (J (F h)) = ∫ x, f.val x * h.val x ∂ν.μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hj f,hj h] with x a b
    simp [a,b,mul_comm]
  have hk : Integrable (fun x => f.val x * h.val x) ν.μ :=
    int_of_cont ν ((tc f).mul (tc h))
  unfold q
  rw [he, hl, ← integral_const_mul, ← integral_sub
    (int_of_cont ν (ec g (fun x => V x + c) (hv.add continuous_const) f h)) (hk.const_mul c)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  unfold E
  ring

set_option maxHeartbeats 600000 in
theorem liftInput : LiftInput := by
  intro S N _ g A P d _ ν hvol hs B hB hv c hc H _ _ _ J hr
  obtain ⟨hi,_,_,L,hd,ha,he,_⟩ := hr
  let V := fun x => -A.potential x
  let W := fun x => V x + c
  have hV : Continuous V := continuousOn_univ.mp hs.continuousOn
  have hW : Continuous W := hV.add continuous_const
  obtain ⟨F,hF,hj,hform⟩ := fullLift ν A.induced W J L hW hi hd ha he
  refine ⟨F,hF,?_, B+c,by linarith,?_⟩
  · intro f h
    rw [← unshift ν A.induced J F hj V hV c hform]
    have e : (fun x => A.induced.g x (gradient A.induced f.val x) (gradient A.induced h.val x) -
        A.potential x * f.val x * h.val x) = E A.induced V f h := by
      funext x
      simp [E,G,V,sub_eq_add_neg]
    unfold smoothQ
    rw [e]
    exact hvol _ (ec A.induced V hV f h)
  · intro f h
    let u := diffTest f h
    have e : A.h1DistSq P f h = ∫ x, u.val x ^ 2 + G A.induced u u x ∂ν.μ :=
      hvol _ (((tc u).pow 2).add (gc A.induced u u))
    rw [e, distForm ν A.induced W hW F hform]
    apply compare ν A.induced W hW (by linarith) _ u
    intro x
    have hx : -B ≤ V x ∧ V x ≤ B := abs_le.mp (hv x)
    unfold W
    constructor <;> linarith

end IndexGeometry.GEO12.Morse
