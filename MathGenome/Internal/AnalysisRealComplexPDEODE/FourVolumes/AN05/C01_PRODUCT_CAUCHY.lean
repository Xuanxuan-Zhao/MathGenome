import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C01_PRODUCT_CAUCHY
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CauchyKernel
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PowerCalculus
import Mathlib.Analysis.Complex.Conformal

noncomputable section
open Complex Real Metric MeasureTheory Filter Finset
namespace FourVolumes.AN05
namespace Cauchy
variable {n : ℕ} {a z w : Cn n} {r : Polyradius n} {f : Cn n → ℂ}

lemma geom (q : Cn n) (hq : ∀ j, ‖q j‖ < 1) :
    HasSum (multiPow q) (∏ j, (1 - q j)⁻¹) := by
  induction n with
  | zero => simpa [multiPow] using (hasSum_fintype (multiPow q))
  | succ n ih =>
    have h := hasSum_geometric_of_norm_lt_one (hq 0)
    have k := ih (q ∘ Fin.succ) (fun j => hq j.succ)
    rw [Fin.prod_univ_succ]
    apply (Fin.consEquiv (n := n) (fun _ => ℕ)).hasSum_iff.mp
    apply (h.mul k (summable_mul_of_summable_norm h.summable.norm k.summable.norm)).congr_fun
    intro x
    change multiPow q (Fin.cons x.1 x.2) = _
    simp [multiPow, Fin.prod_univ_succ]

lemma boundary (a : Cn n) (r : Polyradius n) (θ : Fin n → ℝ) :
    torusMap a r.val θ ∈ distinguishedBoundary a r := by
  intro j
  rw [← dist_eq_norm]
  exact mem_sphere.mp (circleMap_mem_sphere (a j) (r.property j).le (θ j))

def term (f : Cn n → ℂ) (a : Cn n) (α : MultiIndex n) (w : Cn n) : ℂ :=
  cauchyIntegrand f a w / multiPow (w - a) α

lemma expand (hw : w ∈ distinguishedBoundary a r) (hz : z ∈ polydisc a r) :
    HasSum (fun α => multiPow (z - a) α * term f a α w) (cauchyIntegrand f z w) := by
  let q := fun j => (z j - a j) / (w j - a j)
  have hq (j) : ‖q j‖ < 1 := by
    rw [show q j = _ from rfl, norm_div, hw j]
    exact (div_lt_one (r.property j)).mpr (hz j)
  have he : cauchyIntegrand f z w = cauchyIntegrand f a w * ∏ j, (1 - q j)⁻¹ := by
    simp only [cauchyIntegrand, div_eq_mul_inv, mul_assoc, ← prod_inv_distrib,
      ← prod_mul_distrib]
    congr 1
    apply prod_congr rfl
    intro j _
    have hn : w j - a j ≠ 0 := norm_pos_iff.mp ((r.property j).trans_eq (hw j).symm)
    dsimp [q]
    rw [← mul_inv, mul_sub, mul_one, mul_div_cancel₀ _ hn]
    ring_nf
  rw [he]
  apply ((geom q hq).mul_left _).congr_fun
  intro α
  simp only [term, multiPow, q, div_pow, prod_div_distrib, Pi.sub_apply]
  ring

lemma normTerm (hw : w ∈ distinguishedBoundary a r) (α : MultiIndex n) :
    ‖term f a α w‖ = ‖f w‖ / (∏ j, r.val j) / radiusPow r α := by
  change ∀ j, ‖w j - a j‖ = r.val j at hw
  simp [term, cauchyIntegrand, multiPow, norm_prod, hw, radiusPow]

lemma termCont (hf : ContinuousOn f (closedPolydisc a r)) (α : MultiIndex n) :
    ContinuousOn (term f a α) (distinguishedBoundary a r) := by
  have ha : a ∈ polydisc a r := fun j => by simpa using r.property j
  refine (continuousOn_cauchyIntegrand hf ha).div ?_ ?_
  · unfold multiPow
    fun_prop
  · intro w hw
    exact prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (norm_pos_iff.mp
      (show 0 < ‖w j - a j‖ from (r.property j).trans_eq (hw j).symm))

lemma integrated (hf : ContinuousOn f (closedPolydisc a r)) (hz : z ∈ polydisc a r)
    {p : Cn n} (hp : p ∈ distinguishedBoundary a r)
    (hm : ∀ w ∈ distinguishedBoundary a r, ‖f w‖ ≤ ‖f p‖) :
    HasSum (fun α => multiPow (z - a) α * torusIntegral (term f a α) a r.val)
      (torusIntegral (cauchyIntegrand f z) a r.val) := by
  let G := fun α w => multiPow (z - a) α * term f a α w
  have hg (α) : TorusIntegrable (G α) a r.val :=
    torusIntegrable_of_boundary (continuousOn_const.mul (termCont hf α))
  have hu := ((expand (f := f) hp hz).summable.norm).mul_left (∏ j, |r.val j|)
  suffices HasSum (fun α => torusIntegral (G α) a r.val)
      (torusIntegral (cauchyIntegrand f z) a r.val) by
    simpa only [G, torusIntegral_const_mul] using this
  unfold torusIntegral
  refine hasSum_integral_of_dominated_convergence
    (fun α _ => (∏ j, |r.val j|) * ‖G α p‖)
    (fun α => (hg α).function_integrable.aestronglyMeasurable) ?_
    (Eventually.of_forall fun _ => hu) (integrableOn_const measure_Icc_lt_top.ne) ?_
  · intro α
    apply Eventually.of_forall
    intro θ
    simp only [norm_smul, norm_prod, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_exp_ofReal_mul_I, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [G, norm_mul, normTerm hp, normTerm (boundary a r θ)]
    have hr := r.property
    have hk : 0 < radiusPow r α := prod_pos fun i _ => pow_pos (hr i) _
    have hpR : 0 < ∏ j, r.val j := prod_pos fun i _ => hr i
    gcongr
    exact hm _ (boundary a r θ)
  · apply Eventually.of_forall
    intro θ
    exact (expand (f := f) (boundary a r θ) hz).const_smul _

def coeff (f : Cn n → ℂ) (a : Cn n) (r : Polyradius n) (α : MultiIndex n) : ℂ :=
  1 / (2 * π * I : ℂ)^n * torusIntegral (term f a α) a r.val

lemma estimate {M : ℝ} (hm : ∀ w ∈ distinguishedBoundary a r, ‖f w‖ ≤ M)
    (α : MultiIndex n) : ‖coeff f a r α‖ ≤ M / radiusPow r α := by
  have hr := r.property
  have h : 0 < ∏ j, r.val j := prod_pos fun i _ => hr i
  have hk : 0 < radiusPow r α := prod_pos fun i _ => pow_pos (hr i) _
  have H : ∀ θ, ‖term f a α (torusMap a r.val θ)‖ ≤ M / (∏ j, r.val j) / radiusPow r α := by
    intro θ
    rw [normTerm (boundary a r θ)]
    gcongr
    exact hm _ (boundary a r θ)
  rw [coeff, norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_torusIntegral_le_of_norm_le_const H)
    (norm_nonneg _)).trans ?_
  simp [norm_pow, abs_of_pos (hr _), abs_of_pos Real.pi_pos]
  apply le_of_eq
  field_simp

lemma compactBoundary (a : Cn n) (r : Polyradius n) :
    IsCompact (distinguishedBoundary a r) := by
  have he : distinguishedBoundary a r = Set.univ.pi (fun j => sphere (a j) (r.val j)) := by
    ext x
    simp [distinguishedBoundary, Set.mem_pi]
  rw [he]
  exact isCompact_univ_pi fun j => isCompact_sphere _ _

end Cauchy
open FourVolumes.AN05.Cauchy

theorem productCauchy :
  ∀ {n : ℕ} {a : Cn n} {r : Polyradius n} {U : Set (Cn n)} {f : Cn n → ℂ},
    closedPolydisc a r ⊆ U → ContinuousOn f U → SeparatelyHolomorphicOn f U →
    (∀ z ∈ polydisc a r,
      f z = 1 / (2 * π * I : ℂ)^n * orderedCircleIntegral a r.val (cauchyIntegrand f z)) ∧
    ∃ M : ℝ, IsGreatest ((fun w => ‖f w‖) '' distinguishedBoundary a r) M ∧
      ∃ c : MultiIndex n → ℂ, HasPolydiscSeries f c a r ∧
        (∀ α, c α = mixedDeriv α f a / (multiFactorial α : ℂ) ∧ ‖c α‖ ≤ M / radiusPow r α) ∧
        ∀ s : Polyradius n, (∀ j, s.val j < r.val j) →
          TendstoUniformlyOn (fun t : Finset (MultiIndex n) => fun z =>
            ∑ α ∈ t, c α * multiPow (z - a) α) f Filter.atTop (closedPolydisc a s) := by
  intro n a r U f hU hc hs
  have hf := hc.mono hU
  have hb : ContinuousOn f (distinguishedBoundary a r) :=
    hf.mono fun w hw j => (hw j).le
  obtain ⟨p, hp, hm⟩ := (compactBoundary a r).exists_isMaxOn
    ⟨_, boundary a r 0⟩ hb.norm
  have hm' : ∀ w ∈ distinguishedBoundary a r, ‖f w‖ ≤ ‖f p‖ :=
    fun _ hw => hm hw
  have H : HasPolydiscSeries f (coeff f a r) a r := by
    apply powerOfSum
    intro z hz
    obtain ⟨he, ht⟩ := productCauchyKernel hU hc hs hz
    rw [he, ht]
    apply ((integrated hf hz hp hm').mul_left _).congr_fun
    intro α
    unfold coeff
    ring
  refine ⟨fun _ hz => (productCauchyKernel hU hc hs hz).1, ‖f p‖,
    ⟨⟨p, hp, rfl⟩, ?_⟩, coeff f a r, H, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hm' w hw
  · intro α
    refine ⟨?_, estimate hm' α⟩
    have hn : multiFactorial α ≠ 0 :=
      prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
    rw [(powerMixed H α).2.2.2.2, mul_div_cancel_left₀ _ (by exact_mod_cast hn)]
  · intro s hs'
    obtain ⟨u, hu, hb'⟩ := (Power.base H).bound s hs'
    exact (tendstoUniformlyOn_tsum hu hb').congr_right fun z hz =>
      (H.2 z (fun j => (hz j).trans_lt (hs' j))).tsum_eq

theorem holomorphicOfSeparate :
  ∀ {n : ℕ} {U : Set (Cn n)} {f : Cn n → ℂ},
    ContinuousOn f U → SeparatelyHolomorphicOn f U → HolomorphicOn f U := by
  intro n U f hc hs a ha
  obtain ⟨ε, he, hε⟩ := nhds_basis_closedBall.mem_iff.mp (hs.1.mem_nhds ha)
  let r : Polyradius n := ⟨fun _ => ε, fun _ => he⟩
  have hr : closedPolydisc a r ⊆ U := by
    intro z hz
    apply hε
    rw [mem_closedBall, dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg he.le).mpr hz
  obtain ⟨_, _, c, H, _⟩ := (productCauchy hr hc hs).2
  exact ⟨r, fun _ hz => hr (fun j => (hz j).le), c, H⟩

theorem holomorphicIff :
  ∀ {n : ℕ} {U : Set (Cn n)} {f : Cn n → ℂ}, IsOpen U →
    (HolomorphicOn f U ↔ DifferentiableOn ℂ f U) := by
  intro n U f hU
  refine ⟨powerDifferentiable, fun h => holomorphicOfSeparate h.continuousOn ⟨hU, ?_⟩⟩
  intro z hz j
  have h' : DifferentiableAt ℂ f (Function.update z j (z j)) := by
    simpa using h.differentiableAt (hU.mem_nhds hz)
  exact h'.comp _ (hasDerivAt_update z j (z j)).differentiableAt

theorem holomorphicMapIff :
  ∀ {n m : ℕ} {U : Set (Cn n)} {F : Cn n → Cn m}, IsOpen U →
    (HolomorphicMapOn F U ↔ DifferentiableOn ℂ F U) := by
  intro n m U F hU
  simp only [HolomorphicMapOn, hU, true_and, holomorphicIff hU, differentiableOn_pi]

theorem regroupHolomorphic :
  ∀ {n m : ℕ} {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (e : E ≃L[ℂ] Cn n) (g : Cn m ≃L[ℂ] G)
    {U : Set (Cn n)} {F : Cn n → Cn m}, IsOpen U →
    (HolomorphicMapOn F U ↔ DifferentiableOn ℂ (g ∘ F ∘ e) (e ⁻¹' U)) := by
  intro n m E G _ _ _ _ e g U F hU
  rw [holomorphicMapIff hU]
  constructor
  · intro h
    exact g.differentiable.comp_differentiableOn
      (h.comp e.differentiable.differentiableOn fun _ hx => hx)
  · intro h
    have hm : Set.MapsTo e.symm U (e ⁻¹' U) := by
      intro z hz
      simpa using hz
    have H := g.symm.differentiable.comp_differentiableOn
      (h.comp e.symm.differentiable.differentiableOn hm)
    simpa [Function.comp_def] using H

theorem holomorphicOfCR :
  ∀ {n : ℕ} {U : Set (Cn n)} {f : Cn n → ℂ}, IsOpen U → ContDiffOn ℝ 1 f U →
    (∀ z ∈ U, ∀ j, partialZBar j f z = 0) → HolomorphicOn f U := by
  intro n U f hU hc hz
  refine holomorphicOfSeparate hc.continuousOn ⟨hU, ?_⟩
  intro z hu j
  have hd := (hc.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hu)
  have hf : HasFDerivAt f (fderiv ℝ f z) (Function.update z j (z j)) := by
    simpa using hd.hasFDerivAt
  have hs := hf.comp (z j) (hasFDerivAt_update (𝕜 := ℝ) z (i := j) (z j))
  refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hs.differentiableAt, ?_⟩
  have he (v : ℂ) : (ContinuousLinearMap.pi
      (Pi.single j (ContinuousLinearMap.id ℝ ℂ) : Fin n → ℂ →L[ℝ] ℂ)) v = Pi.single j v := by
    ext k
    by_cases hk : k = j <;> simp [hk]
  have h := hz z hu j
  rw [partialZBar, partialX, partialY, hd.lineDeriv_eq_fderiv,
    hd.lineDeriv_eq_fderiv, div_eq_zero_iff] at h
  have h' := h.resolve_right (by norm_num)
  change (fderiv ℝ (f ∘ Function.update z j) (z j)) I =
    I • (fderiv ℝ (f ∘ Function.update z j) (z j)) 1
  rw [hs.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    he, he, smul_eq_mul, (eq_neg_of_add_eq_zero_left h')]
  rw [mul_neg, ← mul_assoc, I_mul_I, neg_one_mul, neg_neg]
end FourVolumes.AN05
