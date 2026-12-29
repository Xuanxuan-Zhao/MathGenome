import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D01_08
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BMultiplier
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory AN06.Fourier Complex Filter
open scoped Topology
namespace JointExpansions.AN19.BModel
open private dominant hatSmul from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BMultiplier
variable {q : ℕ}

theorem symbols : Expected.symbols := by
  intro q c _
  constructor
  · intro t η
    unfold principal
    push_cast
    simp only [mul_pow, I_sq, neg_one_mul, Finset.sum_neg_distrib]
    ring
  constructor
  · intro t η h
    unfold principal
    by_contra! he
    have hn : 0 ≤ ∑ j, η j ^ 2 := by positivity
    apply h
    refine Prod.ext (show t = 0 by nlinarith) (funext fun j => ?_)
    change η j = 0
    have := Finset.single_le_sum (f := fun j => η j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith
  intro z v s y
  have d (a : ℂ) (r : ℝ) :
      deriv (fun t : ℝ => exp (z * t) * a) r = exp (z * r) * (z * a) := by
    have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 r := by
      exact ofRealCLM.hasDerivAt
    simpa [mul_assoc] using (((h.const_mul z).cexp).mul_const a).deriv
  unfold classicalP lap
  rw [show (deriv fun r : ℝ => exp (z * r) * v y) =
    fun r : ℝ => exp (z * r) * (z * v y) from funext (d _), d]
  simp only [deriv_const_mul_field', ← Finset.mul_sum]
  ring

private lemma bound {a b : Modes q} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ k, ∀ᵐ x : ℝ, ‖hat b k x‖ ≤ C * ‖hat a k x‖) :
    ‖b‖ ≤ C * ‖a‖ := by
  rw [← Complex.norm_of_nonneg hc, ← norm_smul, ← (transform q).norm_map b,
    ← (transform q).norm_map ((C:ℂ) • a)]
  apply lp.norm_mono (by simp)
  intro k
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h k, hatSmul (C:ℂ) a k] with x hx he
  change ‖hat b k x‖ ≤ ‖hat ((C:ℂ) • a) k x‖
  rwa [he, norm_mul, Complex.norm_of_nonneg hc]

private lemma realize (m : Frequency q → ℝ → ℂ) (hm : ∀ k, Continuous (m k))
    (C : ℝ) (hc : 0 ≤ C) (hb : ∀ k x, ‖m k x‖ ≤ C) :
    ∃ T : Modes q →L[ℂ] Modes q, ∀ a, Product m a (T a) := by
  have ex (a : Modes q) := dominant m hm a ((C:ℂ) • a) (by
    intro k
    filter_upwards [hatSmul (C:ℂ) a k] with x hx
    rw [hx, norm_mul, norm_mul, Complex.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right (hb k x) (norm_nonneg _))
  choose T ht using ex
  have add (a b : Modes q) (k : Frequency q) :
      ∀ᵐ x : ℝ, hat (a+b) k x = hat a k x + hat b k x := by
    change ⇑(transform q (a+b) k) =ᵐ[volume] _
    rw [map_add]
    exact Lp.coeFn_add _ _
  let A : Modes q →ₗ[ℂ] Modes q := {
    toFun := T
    map_add' := by
      intro a b
      apply (ht _).unique
      intro k
      filter_upwards [add a b k, add (T a) (T b) k, ht a k, ht b k] with x h i j l
      rw [i,j,l,h,mul_add]
    map_smul' := by
      intro r a
      change T (r • a) = r • T a
      apply (ht _).unique
      intro k
      filter_upwards [hatSmul r a k, hatSmul r (T a) k, ht a k] with x h i j
      rw [i,j,h,mul_left_comm] }
  refine ⟨A.mkContinuous C (fun a => bound hc ?_), ht⟩
  intro k
  filter_upwards [ht a k] with x h
  change ‖hat (T a) k x‖ ≤ _
  rw [h,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb k x) (norm_nonneg _)

private lemma wp (k : Frequency q) (x : ℝ) : 1 ≤ weight k x := by
  unfold weight principal
  exact le_add_of_nonneg_right (by positivity)

private lemma wn (k : Frequency q) (x : ℝ) : (weight k x : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr (by linarith [wp k x])

private def ratio (c δ : ℝ) (k : Frequency q) (x : ℝ) :=
  multiplier c δ k x / (weight k x : ℂ)

private lemma rc (c δ : ℝ) (k : Frequency q) : Continuous (ratio c δ k) := by
  unfold ratio
  apply Continuous.div _ _ (wn k)
  · unfold multiplier principal tau; fun_prop
  · simp only [weight, principal, tau]; fun_prop

private def energy (k : Frequency q) : ℝ := ∑ j, (k j : ℝ)^2

private lemma en (k : Frequency q) : 0 ≤ energy k := by unfold energy; positivity

private lemma parts (c δ : ℝ) (k : Frequency q) (x : ℝ) :
    (multiplier c δ k x).re = tau x ^ 2 + energy k + c^2 - δ^2 ∧
    (multiplier c δ k x).im = -(2 * δ * tau x) := by
  simp only [multiplier, sub_re, ofReal_re, sub_im, ofReal_im, mul_re, mul_im, I_re, I_im, principal, energy]
  simp

private lemma rn (c δ : ℝ) (k : Frequency q) (x : ℝ) :
    ‖ratio c δ k x‖ = ‖multiplier c δ k x‖ / weight k x := by
  rw [ratio,norm_div,Complex.norm_of_nonneg (by linarith [wp k x] : 0 ≤ weight k x)]

private lemma upper (c δ : ℝ) (k : Frequency q) (x : ℝ) :
    ‖ratio c δ k x‖ ≤ 2 + c^2 + 2*δ^2 := by
  rw [rn,div_le_iff₀ (by linarith [wp k x] : 0 < weight k x)]
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [(parts c δ k x).1,(parts c δ k x).2]
  have h := en k
  have a : |tau x ^ 2 + energy k + c^2 - δ^2| ≤ weight k x + c^2 + δ^2 := by
    change _ ≤ 1 + (tau x ^ 2 + energy k) + c^2 + δ^2
    rw [abs_le]; constructor <;> nlinarith
  have b : |-(2*δ*tau x)| ≤ weight k x + δ^2 := by
    change _ ≤ 1 + (tau x ^ 2 + energy k) + δ^2
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (δ + tau x), sq_nonneg (δ - tau x)]
  nlinarith [wp k x, mul_le_mul_of_nonneg_left (wp k x) (sq_nonneg c),
    mul_le_mul_of_nonneg_left (wp k x) (sq_nonneg δ)]

private lemma nz {c δ : ℝ} (hc : 0 < c) (k : Frequency q) {x : ℝ} (hx : x ≠ 0) :
    ratio c δ k x ≠ 0 := by
  apply div_ne_zero _ (wn k x)
  intro h
  obtain ⟨a,b⟩ := parts c δ k x
  rw [h,zero_re] at a
  rw [h,zero_im] at b
  have ht : tau x ≠ 0 := by unfold tau; exact mul_ne_zero (by positivity) hx
  have : δ = 0 := by simpa [ht] using b.symm
  subst δ
  nlinarith [en k]

private lemma gap {c δ : ℝ} (h : ¬critical q c δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : Frequency q, r ≤ |energy k + c^2 - δ^2| := by
  let n := fun k : Frequency q => ∑ j, k j ^ 2
  have cast (k) : (n k : ℝ) = energy k := by simp [n,energy]
  have closed := Real.isClosedEmbedding_intCast.isClosedMap _ (isClosed_discrete (Set.range n))
  have out : δ^2 - c^2 ∈ (((↑) : ℤ → ℝ) '' Set.range n)ᶜ := by
    rintro ⟨_,⟨k,rfl⟩,e⟩
    rw [cast] at e
    apply h
    refine ⟨k, ?_⟩
    change δ = √(c^2 + energy k) ∨ δ = -√(c^2 + energy k)
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [Real.sq_sqrt (by have := en k; positivity)]
    linarith
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp closed.isOpen_compl _ out
  refine ⟨r,hr,fun k => ?_⟩
  by_contra! he
  apply sub (show energy k ∈ Metric.ball (δ^2 - c^2) r by
    rw [Metric.mem_ball,Real.dist_eq,show energy k - (δ^2-c^2) = energy k+c^2-δ^2 by ring]
    exact he)
  exact ⟨n k,⟨k,rfl⟩,cast k⟩

private lemma lower {c δ : ℝ} (h : ¬critical q c δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Frequency q, ∀ x, 1 ≤ C * ‖ratio c δ k x‖ := by
  obtain ⟨r,hr,g⟩ := gap h
  refine ⟨1 + (1+δ^2)/r, by positivity, fun k x => ?_⟩
  let m := multiplier c δ k x
  have h1 : r ≤ ‖m‖ := by
    apply (g k).trans
    apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    rw [sq_abs, Complex.sq_norm, normSq_apply,(parts c δ k x).1,(parts c δ k x).2]
    have hn := en k
    nlinarith [show 0 ≤ (tau x)^2 * ((tau x)^2 + 2*energy k + 2*c^2 + 2*δ^2) by positivity]
  have h2 := Complex.re_le_norm m
  rw [(parts c δ k x).1] at h2
  rw [rn,← mul_div_assoc,le_div_iff₀ (by linarith [wp k x] : 0 < weight k x)]
  change 1 * (1 + (tau x ^ 2 + energy k)) ≤ _ * ‖m‖
  have aux := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1+δ^2)/r)
  rw [div_mul_cancel₀ _ hr.ne'] at aux
  nlinarith

private lemma small {m : Frequency q → ℝ → ℂ} {T : Modes q →L[ℂ] Modes q}
    (ht : ∀ a, Product m a (T a)) (k : Frequency q) (hm : Continuous (m k))
    (hz : m k 0 = 0) (ε : ℝ) (he : 0 < ε) :
    ∃ a, a ≠ 0 ∧ ‖T a‖ ≤ ε * ‖a‖ := by
  classical
  obtain ⟨r,hr,sub⟩ := Metric.eventually_nhds_iff.mp
    (hm.norm.continuousAt.eventually (gt_mem_nhds (show ‖m k 0‖ < ε by rwa [hz,norm_zero])))
  let S := Metric.ball (0:ℝ) r
  have hs : MeasurableSet S := measurableSet_ball
  have hf : volume S ≠ ⊤ := measure_ball_lt_top.ne
  let v : Line := indicatorConstLp 2 hs hf (1:ℂ)
  have hv : v ≠ 0 := by
    have p : 0 < volume.real S := ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne' hf
    apply norm_pos_iff.mp
    unfold v
    rw [norm_indicatorConstLp (by simp) (by simp)]
    exact mul_pos (norm_pos_iff.mpr one_ne_zero) (Real.rpow_pos_of_pos p _)
  let w : Modes q := lp.single 2 k v
  let a := (transform q).symm w
  have ha (j) : hat a j = w j := by
    change transform q ((transform q).symm w) j = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  refine ⟨a, ?_, bound he.le ?_⟩
  · intro h
    have e : transform q a = w := (transform q).apply_symm_apply _
    rw [h,map_zero] at e
    have e' := congrArg (fun u : Modes q => u k) e
    exact hv (by simpa [w] using e'.symm)
  intro j
  have van : ∀ᵐ x : ℝ, hat a j x ≠ 0 → ‖m j x‖ ≤ ε := by
    rw [ha]
    by_cases hj : j = k
    · subst j
      unfold w
      rw [lp.single_apply_self]
      have ev : ⇑v =ᵐ[volume] S.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
      filter_upwards [ev] with x hx
      intro ne
      exact (sub (show x ∈ S from by
        by_contra h
        exact ne (hx.trans (Set.indicator_of_notMem h _)))).le
    · unfold w
      rw [lp.single_apply_ne _ _ _ hj]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx
      exact fun h => (h hx).elim
  filter_upwards [van,ht a j] with x hx hy
  rw [hy,norm_mul]
  by_cases h : hat a j x = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_right (hx h) (norm_nonneg _)

private lemma nonclosed {c δ : ℝ} {T : Modes q →L[ℂ] Modes q}
    (ht : ∀ a, Product (ratio c δ) a (T a)) (hi : Function.Injective T)
    (h : critical q c δ) : ¬ IsClosed (Set.range T) := by
  intro cl
  obtain ⟨K,hK⟩ := T.antilipschitz_of_injective_of_isClosed_range hi cl
  obtain ⟨k,hk⟩ := h
  have hz : ratio c δ k 0 = 0 := by
    have e : δ^2 = c^2 + ∑ j, (k j : ℝ)^2 := by
      rcases hk with rfl|rfl <;> simp only [neg_sq,Real.sq_sqrt (by positivity :
        0 ≤ c^2 + ∑ j, (k j : ℝ)^2)]
    have g : principal (tau 0) (fun j => (k j : ℝ)) + c^2 - δ^2 = 0 := by
      simp only [principal,tau,mul_zero,e]
      ring
    rw [ratio,multiplier,g]
    simp [tau]
  obtain ⟨a,ha,le⟩ := small ht k (rc c δ k) hz (1 / ((K:ℝ)+1)) (by positivity)
  have b := hK.le_mul_dist a 0
  rw [map_zero,dist_zero_right,dist_zero_right] at b
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < K+1)] at le
  have hp : 0 < ‖T a‖ := norm_pos_iff.mpr (fun e => ha (hi (e.trans (map_zero T).symm)))
  nlinarith

private lemma cancelProduct {m : Frequency q → ℝ → ℂ} {a b g : Modes q}
    (ha : Product m a g) (hb : Product m b g)
    (hn : ∀ k, ∀ᵐ x : ℝ, m k x ≠ 0) : a = b := by
  apply (transform q).injective
  apply lp.ext
  funext k
  apply Lp.ext
  filter_upwards [ha k,hb k,hn k] with x h i j
  exact mul_left_cancel₀ j (h.symm.trans i)

private lemma iso {c δ : ℝ} {T : Modes q →L[ℂ] Modes q}
    (ht : ∀ a, Product (ratio c δ) a (T a)) (hi : Function.Injective T)
    (h : ¬critical q c δ) : ∃ e : Modes q ≃L[ℂ] Modes q, ∀ a, e a = T a := by
  obtain ⟨C,hC,hb⟩ := lower h
  have ne (k : Frequency q) (x : ℝ) : ratio c δ k x ≠ 0 := by
    intro e
    have := hb k x
    simp [e] at this
    exact one_pos.not_ge this
  obtain ⟨S,hS⟩ := realize (fun (k : Frequency q) x => (ratio c δ k x)⁻¹)
    (fun k => (rc c δ k).inv₀ (ne k)) C hC.le (by
      intro k x
      rw [norm_inv, ← one_div, div_le_iff₀ (norm_pos_iff.mpr (ne k x))]
      exact hb k x)
  have surj : Function.Surjective T := by
    intro b
    refine ⟨S b, (ht _).unique ?_⟩
    intro k
    filter_upwards [hS b k] with x hx
    rw [hx,mul_inv_cancel_left₀ (ne k x)]
  exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr surj), fun _ => rfl⟩

theorem indicial : Expected.indicial := by
  intro q c δ hc
  obtain ⟨J,hJ⟩ := realize (fun (k : Frequency q) x => (weight k x : ℂ)⁻¹)
    (fun k => Continuous.inv₀ (by unfold weight principal tau; fun_prop) (wn k))
    1 zero_le_one (by
      intro k x
      rw [norm_inv,Complex.norm_of_nonneg (by linarith [wp k x] : 0 ≤ weight k x)]
      exact inv_le_one_of_one_le₀ (wp k x))
  obtain ⟨T,ht⟩ := realize (fun (k : Frequency q) => ratio c δ k)
    (rc c δ) (2+c^2+2*δ^2) (by positivity) (upper c δ)
  have jw (a) : Product (fun k x => (weight k x : ℂ)) (J a) a := by
    intro k
    filter_upwards [hJ a k] with x hx
    rw [hx,mul_inv_cancel_left₀ (wn k x)]
  have hj (a) := (domain q (J a)).mpr ⟨a,jw a⟩
  have prod (a) : Product (multiplier c δ) (J a) (T a) := by
    intro k
    filter_upwards [ht a k,hJ a k] with x hx hy
    rw [hx,hy,ratio,div_eq_mul_inv,mul_assoc]
  have graph (a g) : Graph c δ (J a) g ↔ T a = g := by
    rw [operator]
    exact ⟨fun h => (prod a).unique h.2, fun e => ⟨hj a,e ▸ prod a⟩⟩
  have hi : Function.Injective T := by
    intro a b h
    apply cancelProduct (ht a) (show Product (ratio c δ) b (T a) by rw [h]; exact ht b)
    intro k
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    exact nz hc k hx
  refine ⟨J,T,?_,?_,jw,graph,?_,hi,⟨?_,iso ht hi⟩,nonclosed ht hi⟩
  · intro a b e
    exact (jw a).unique (by rw [e]; exact jw b)
  · ext f
    constructor
    · rintro ⟨a,rfl⟩
      exact hj a
    · intro hf
      obtain ⟨a,ha⟩ := (domain q f).mp hf
      exact ⟨a,cancelProduct (jw a) ha (fun k => Eventually.of_forall (wn k))⟩
  · intro u v a g hu hv
    have d := (weighted_domain hu).mpr ⟨a,jw a⟩
    refine ⟨d,?_⟩
    rw [weighted_operator c hu hv,← graph,operator]
    simp only [d,hj,true_and]
  · rintro ⟨e,he⟩ h
    apply nonclosed ht hi h
    have surj : Function.Surjective T := fun b => ⟨e.symm b, by rw [← he,e.apply_symm_apply]⟩
    rw [Set.range_eq_univ.mpr surj]
    exact isClosed_univ

end JointExpansions.AN19.BModel
