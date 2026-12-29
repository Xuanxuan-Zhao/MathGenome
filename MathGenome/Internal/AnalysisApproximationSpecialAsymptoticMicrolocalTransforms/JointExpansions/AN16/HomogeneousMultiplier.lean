import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.KernelLimit
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactTransform
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.HomogeneousMultiplier
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.FieldSimp

noncomputable section
open JointExpansions.AN19 MeasureTheory Filter Topology
open P102.Specs.U3.TemperedFourier
open scoped ContDiff FourierTransform
namespace JointExpansions.AN16.HomogeneousMultiplier
variable {n : ℕ} {m : ℝ} {b χ : E n → ℂ}

private def Hom (s : ℝ) (f : E n → ℂ) :=
  ∀ x : E n, x ≠ 0 → ∀ r : ℝ, 0 < r → f (r • x) = (r ^ s : ℝ) • f x

private lemma homogeneous (m : ℝ) (b : E n → ℂ) : Hom m (mult m b) := by
  intro x hx r hr
  unfold mult angular
  rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg _),
    smul_smul, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

private lemma smooth (hb : SmoothAngular b) (m : ℝ) :
    ContDiffOn ℝ ∞ (mult m b) {x | x ≠ 0} := by
  refine ContDiffOn.smul (f := fun x : E n => ‖x‖ ^ m) ?_ hb
  intro x hx
  exact ((Real.contDiffAt_rpow_const_of_ne (p := m) (norm_ne_zero_iff.mpr hx)).comp x
    (contDiffAt_id.norm ℝ hx)).contDiffWithinAt

private lemma bound {f : E n → ℂ} (hf : Hom m f)
    (hs : ContinuousOn f {x | x ≠ 0}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≠ 0, ‖f x‖ ≤ C * ‖x‖ ^ m := by
  obtain ⟨C,h⟩ := (isCompact_sphere (0 : E n) 1).exists_bound_of_continuousOn
    (hs.mono (by
      intro x hx
      exact norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hx).trans_ne one_ne_zero)))
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have hp := norm_pos_iff.mpr hx
  have he : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
  have e := hf (‖x‖⁻¹ • x) (norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)) ‖x‖ hp
  rw [smul_inv_smul₀ hp.ne'] at e
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right ((h _ (mem_sphere_zero_iff_norm.mpr he)).trans
    (le_max_left _ _)) (by positivity)

theorem growth : Expected.growth := by
  intro n _ m b hm hb
  obtain ⟨C,hC,h⟩ := bound (homogeneous m b) (smooth hb m).continuousOn
  obtain ⟨k,hk⟩ := exists_nat_gt m
  constructor
  · refine locallyIntegrable_of_norm_le_rpow (C := C) (α := -m) ?_ ?_ ?_ ?_
    · simpa [E] using Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    · simp [E]; linarith
    · filter_upwards [Measure.ae_ne (volume : Measure (E n)) 0] with x hx
      rw [neg_neg]; exact h x hx
    · exact (measurable_of_measurable_on_compl_singleton 0
        (smooth hb m).continuousOn.domRestrict.measurable).aestronglyMeasurable
  · refine ⟨k,C,fun x hx => (h x (norm_pos_iff.mp (by linarith))).trans ?_⟩
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hx hk.le).trans_eq
      (Real.rpow_natCast _ _)) hC

open KernelLimit
private lemma homPart {f : E n → ℂ} (hf : Hom m f)
    (hs : ContDiffOn ℝ ∞ f {x | x ≠ 0}) (ds : List (E n)) :
    Hom (m - ds.length) (partials ds f) := by
  induction ds with
  | nil => simpa [partials] using hf
  | cons v ds ih =>
    intro x hx r hr
    let g := partials ds f
    let L := r • ContinuousLinearMap.id ℝ (E n)
    have hs' := smooth_partials isOpen_ne hs ds
    have d (y) (hy : y ≠ 0) := (hs'.contDiffAt
      (isOpen_ne.mem_nhds hy)).differentiableAt (by simp)
    have e : g ∘ L =ᶠ[𝓝 x] (r ^ (m - ds.length) : ℝ) • g :=
      (isOpen_ne.eventually_mem hx).mono fun y hy => ih y hy r hr
    have h := ((d (L x) (smul_ne_zero hr.ne' hx)).hasFDerivAt.comp x
      L.hasFDerivAt).congr_of_eventuallyEq e.symm
    have eq := DFunLike.congr_fun (h.unique ((d x hx).hasFDerivAt.const_smul
      (r ^ (m - ds.length) : ℝ))) v
    change fderiv ℝ g (r • x) (r • v) = _ at eq
    rw [map_smul] at eq
    change fderiv ℝ g (r • x) v = _ • fderiv ℝ g x v
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, ← sub_sub, Real.rpow_sub_one hr.ne',
      div_eq_inv_mul, mul_smul, ← show r • fderiv ℝ g (r • x) v =
        (r ^ (m - ds.length) : ℝ) • fderiv ℝ g x v from eq, inv_smul_smul₀ hr.ne']

private lemma smoothHigh (hb : SmoothAngular b) (hc : Cut χ) (m : ℝ) :
    ContDiff ℝ ∞ (χ * mult m b) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x = 0
  · subst x
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hc.2.1] with y hy
    simp [hy]
  exact hc.1.contDiffAt.mul ((smooth hb m).contDiffAt (isOpen_ne.mem_nhds h))

private lemma rhoUpper (x : E n) : rho x ≤ 1 + ‖x‖ := by
  unfold rho
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg x]⟩

private lemma estimate (hb : SmoothAngular b) (hc : Cut χ) (m : ℝ) (ds : List (E n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖partials ds (χ * mult m b) x‖ ≤ C * rho x ^ (m - ds.length) := by
  let s := m - ds.length
  obtain ⟨C,hC,h⟩ := bound (homPart (homogeneous m b) (smooth hb m) ds)
    (smooth_partials isOpen_ne (smooth hb m) ds).continuousOn
  have hw : Continuous (fun x : E n => rho x ^ s) := by
    have t : Continuous (@rho n) := by unfold rho; fun_prop
    exact t.rpow_const fun x => Or.inl (rho_pos x).ne'
  have ht := (smooth_partials isOpen_univ (smoothHigh hb hc m).contDiffOn ds).continuousOn
  obtain ⟨D,hd⟩ := (isCompact_closedBall (0 : E n) 2).exists_bound_of_continuousOn
    ((ht.norm.div hw.continuousOn (fun x _ => (Real.rpow_pos_of_pos (rho_pos x) s).ne')).mono
      (Set.subset_univ _))
  let A := max 1 ((2:ℝ)⁻¹ ^ s)
  have hA : 0 ≤ A := le_trans zero_le_one (le_max_left _ _)
  refine ⟨max (C*A) D, le_max_of_le_left (by positivity), fun x => ?_⟩
  by_cases hx : 2 < ‖x‖
  · have hp : 0 < ‖x‖ := by linarith
    have eq (l : List (E n)) : partials l (χ * mult m b) =ᶠ[𝓝 x] partials l (mult m b) := by
      induction l with
      | nil =>
        filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds hx)] with y hy
        exact show χ y * mult m b y = mult m b y by rw [hc.2.2 y (le_of_lt hy), one_mul]
      | cons v l ih => exact (ih.fderiv (𝕜 := ℝ)).mono fun y hy =>
          DFunLike.congr_fun hy v
    rw [(eq ds).eq_of_nhds]
    have he : ‖x‖ ^ s ≤ A * rho x ^ s := by
      rcases le_total 0 s with hs|hs
      · exact (Real.rpow_le_rpow hp.le (show ‖x‖ ≤ rho x from
          Real.le_sqrt_of_sq_le (by linarith)) hs).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg (rho_pos x).le _) (le_max_left _ _))
      · have e : (2:ℝ)⁻¹ * rho x ≤ ‖x‖ := by linarith [rhoUpper x]
        have t := Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) (rho_pos x)) e hs
        rw [Real.mul_rpow (by norm_num) (rho_pos x).le] at t
        exact t.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (rho_pos x).le _))
    apply (h x (norm_ne_zero_iff.mp hp.ne')).trans
    exact (mul_le_mul_of_nonneg_left he hC).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (rho_pos x).le _))
  · rw [← div_le_iff₀ (Real.rpow_pos_of_pos (rho_pos x) _)]
    exact le_max_of_le_right ((le_abs_self _).trans (hd x (by
      simpa [Metric.mem_closedBall] using le_of_not_gt hx)))

private lemma mixedLift {f : E n → ℂ} (hf : ContDiff ℝ ∞ f)
    (α β : MI n) (x ξ : E n) :
    mixed α β (liftSym f) (x,ξ) =
      partials ((coords α).map (fun _ => 0) ++ coords β) f ξ := by
  let L := ContinuousLinearMap.snd ℝ (E n) (E n)
  unfold mixed
  change partials _ (f ∘ L) _ = _
  rw [pull_partials isOpen_univ hf.contDiffOn L _ _ (Set.mem_univ _)]
  simp [L, List.map_append, Function.comp_def]

private lemma symbol (hb : SmoothAngular b) (hc : Cut χ) (m : ℝ) :
    IsSymbol Set.univ m (liftSym (χ * mult m b)) := by
  have hs := smoothHigh hb hc m
  refine ⟨isOpen_univ,(hs.comp contDiff_snd).contDiffOn,?_⟩
  intro K _ _ α β
  by_cases h : coords α = []
  · obtain ⟨C,hC,hb'⟩ := estimate hb hc m (coords β)
    have len : (coords β).length = ∑ i, β i := by
      simp [coords,List.length_flatMap,← List.sum_toFinset _ (List.nodup_finRange _)]
    rw [len] at hb'
    refine ⟨C,hC,fun x _ ξ => ?_⟩
    rw [mixedLift hs,h]
    exact hb' ξ
  · refine ⟨0,le_rfl,fun x _ ξ => ?_⟩
    rw [mixedLift hs,partials_zero_dir _ _ (by
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ h
      exact List.mem_append_left _ (List.mem_map_of_mem hv))]
    simp

theorem high : Expected.high := by
  intro n _ m b χ hb hc
  let p : ℕ → Sym n := fun j => if j = 0 then liftSym (mult m b) else 0
  refine ⟨χ,p,⟨symbol hb hc m,⟨hc.1,hc.2.1,2,fun ξ h => hc.2.2 ξ h.le⟩,?_,?_⟩,
    fun _ _ _ _ => rfl⟩
  · intro j
    by_cases hj : j = 0
    · subst j
      simp only [p,ite_true,Nat.cast_zero,sub_zero]
      exact ⟨fun _ _ ξ h => homogeneous m b ξ h,
        (smooth hb m).comp contDiffOn_snd (fun _ h => h.2)⟩
    · simp only [p,ite_eq_right_of_eq_false _ _ (eq_false hj)]
      exact ⟨fun _ _ _ _ _ _ => by simp,contDiffOn_const⟩
  · intro N hN
    have he : remainderSym (liftSym (χ * mult m b)) χ p N = 0 := by
      funext z
      unfold remainderSym
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hN)
        (fun j _ hj => by simp [p,hj])]
      simp [p,liftSym]
    rw [he]
    refine ⟨isOpen_univ,contDiffOn_const,?_⟩
    intro K _ _ α β
    have hz (ds : List (E n × E n)) : partials ds (0 : Sym n) = 0 := by
      induction ds with
      | nil => rfl
      | cons v ds ih =>
        change (fun x => fderiv ℝ (partials ds (0 : Sym n)) x v) = 0
        rw [ih]
        ext; simp
    exact ⟨0,le_rfl,fun _ _ _ => by simp [mixed,hz]⟩

open VectorFourier
private lemma lowSmooth {l : E n → ℂ} (hi : Integrable l)
    (hm : ∀ j : ℕ, Integrable (fun x => ‖x‖ ^ j * ‖l x‖)) :
    ContDiff ℝ ∞ (inverseFourier l) ∧
    ∀ j : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j (inverseFourier l) x‖ ≤ C := by
  let B : E n →L[ℝ] E n →L[ℝ] ℝ := (-(2 * Real.pi)⁻¹) • innerSL ℝ
  let A : ℂ →L[ℝ] ℂ := ((2 * (Real.pi : ℂ)) ^ n)⁻¹ • ContinuousLinearMap.id ℝ ℂ
  have he : inverseFourier l = A ∘ fourierIntegral 𝐞 volume B.toLinearMap₁₂ l := by
    funext x
    apply congrArg (fun t => ((2 * (Real.pi : ℂ)) ^ n)⁻¹ * t)
    apply integral_congr_ae
    filter_upwards with ξ
    change Complex.exp _ * l ξ = (𝐞 (-( -(2 * Real.pi)⁻¹ * inner ℝ ξ x))) • l ξ
    rw [Circle.smul_def,Real.fourierChar_apply,smul_eq_mul,dot,real_inner_comm x ξ]
    congr 2
    have h : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  rw [he]
  have hs := contDiff_fourierIntegral (N := ⊤) B (f := l) (μ := volume) (fun j _ => hm j)
  refine ⟨A.contDiff.comp hs,fun j => ?_⟩
  refine ⟨‖A‖ * ∫ ξ, ‖fourierPowSMulRight B l ξ j‖,fun x => ?_⟩
  apply (A.norm_iteratedFDeriv_comp_left hs.contDiffAt (by simp)).trans
  rw [iteratedFDeriv_fourierIntegral (N := ⊤) B (fun j _ => hm j) hi.aestronglyMeasurable
    (n := j) le_top]
  exact mul_le_mul_of_nonneg_left (norm_fourierIntegral_le_integral_norm _ _ _ _ _) (norm_nonneg _)


open P102.U4 (partialWord partialWord_contDiff coordinateVector)
private lemma temperate {f : E n → ℂ} (hf : ContDiff ℝ ∞ f) (M : ℕ)
    (h : ∀ l : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖partialWord f l x‖ ≤ C * rho x ^ M) : f.HasTemperateGrowth := by
  have aux (j : ℕ) (l : List (Fin n)) : ∃ C : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ j (partialWord f l) x‖ ≤ C * (1 + ‖x‖) ^ M := by
    induction j generalizing l with
    | zero =>
      obtain ⟨C,hC,hb⟩ := h l
      refine ⟨C,fun x => ?_⟩
      rw [norm_iteratedFDeriv_zero]
      exact (hb x).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (rho_pos x).le (rhoUpper x) M) hC)
    | succ j ih =>
      choose C hC using fun i => ih (i::l)
      refine ⟨∑ i, C i, fun x => ?_⟩
      apply (coord_norm (U := ⊤) (partialWord_contDiff hf l).contDiffOn
        (x := x) (Set.mem_univ _) j).trans
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      simpa only [partialWord, coordinateVector, EuclideanSpace.basisFun_apply, axis] using hC i x
  exact ⟨hf,fun j => ⟨M,aux j []⟩⟩

private lemma highGrowth (hb : SmoothAngular b) (hc : Cut χ) (m : ℝ) :
    (χ * mult m b).HasTemperateGrowth := by
  obtain ⟨M,hM⟩ := exists_nat_gt m
  apply temperate (smoothHigh hb hc m) M
  intro l
  obtain ⟨C,hC,h⟩ := estimate hb hc m (l.map (coordinateVector n))
  have he (ds : List (Fin n)) : partialWord (χ * mult m b) ds =
      partials (ds.map (coordinateVector n)) (χ * mult m b) := by
    induction ds with
    | nil => rfl
    | cons i ds ih => rw [partialWord,ih]; rfl
  rw [he]
  refine ⟨C,hC,fun x => (h x).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le
  · exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
  · exact (sub_le_self _ (by positivity)).trans hM.le

private lemma inducesHigh {a : E n → ℂ} (ha : a.HasTemperateGrowth) :
    ∃ A : Tempered n, Induces A a := by
  refine ⟨(SchwartzMap.integralCLM ℂ volume).comp (SchwartzMap.smulLeftCLM ℂ a),fun φ => ?_⟩
  have he : (fun x => a x * φ x) = ⇑(SchwartzMap.smulLeftCLM ℂ a φ) := by
    funext x
    rw [SchwartzMap.smulLeftCLM_apply_apply ha,smul_eq_mul]
  rw [he]
  exact ⟨SchwartzMap.integrable _,rfl⟩

private lemma modulate (z : E n) (p : SchwartzTests n) :
    ∃ q : SchwartzTests n, (∀ ξ, q ξ = Complex.exp (-Complex.I * (dot z ξ : ℂ)) * p ξ) ∧
    ∀ y, fourier q y = fourier p (z+y) := by
  let L : E n →L[ℝ] ℝ := -(innerSL ℝ z)
  let w := (fun t : ℝ => Complex.exp (t * Complex.I)) ∘ L
  have hw : w.HasTemperateGrowth := Complex.hasTemperateGrowth_exp_mul_I.comp L.hasTemperateGrowth
  let q := SchwartzMap.smulLeftCLM ℂ w p
  have he (ξ) : q ξ = Complex.exp (-Complex.I * (dot z ξ : ℂ)) * p ξ := by
    rw [show q = _ from rfl,SchwartzMap.smulLeftCLM_apply_apply hw]
    change Complex.exp (↑(-dot z ξ) * Complex.I) * p ξ = _
    rw [Complex.ofReal_neg,neg_mul, mul_comm _ Complex.I,neg_mul]
  refine ⟨q,he,fun y => ?_⟩
  apply integral_congr_ae
  filter_upwards with ξ
  rw [he,← mul_assoc,← Complex.exp_add,dot,dot,dot,real_inner_comm y ξ,
    real_inner_comm (z+y) ξ,inner_add_left,Complex.ofReal_add,mul_add,add_comm]

private lemma action {a F : E n → ℂ} {K T : Tempered n} (ha : Induces (fourierDual K) a)
    (hF : Induces (fourierDual T) F) (hg : F.HasTemperateGrowth) :
    ∃ v : Tempered n, Induces (fourierDual v) (a * F) ∧
      ∀ φ : SchwartzTests n, ∃ g : SchwartzTests n,
        (∀ z, ∃ ψ : SchwartzTests n, (∀ y, ψ y = φ (z + y)) ∧ g z = T ψ) ∧ v φ = K g := by
  let M := SchwartzMap.smulLeftCLM ℂ F
  let V := (fourierDual K).comp M
  refine ⟨inverseFourierDual V,?_,fun φ => ?_⟩
  · rw [((TemperedTransform.dual n).2.2 V).2]
    intro φ
    have e : (fun x => (a * F) x * φ x) = fun x => a x * M φ x := by
      funext x
      simp [M,SchwartzMap.smulLeftCLM_apply_apply hg,mul_assoc]
    rw [e]
    exact ha (M φ)
  · let p := inverseFourierSchwartz n φ
    refine ⟨fourierSchwartz n (M p),fun z => ?_,rfl⟩
    obtain ⟨q,hq,he⟩ := modulate z p
    refine ⟨fourierSchwartz n q,fun y => ?_,?_⟩
    · rw [TemperedTransform.forward_apply,he,show ⇑p = inverseFourier φ from
        TemperedTransform.inverse_apply φ,(FourierScale.schwartz φ).2.2.2.1]
    · change _ = fourierDual T q
      rw [(hF q).2,TemperedTransform.forward_apply]
      apply integral_congr_ae
      filter_upwards with ξ
      rw [hq,dot,real_inner_comm z ξ]
      simp only [M,SchwartzMap.smulLeftCLM_apply_apply hg,smul_eq_mul,dot]
      ring

private lemma actsOf {a : E n → ℂ} {K : Tempered n} (ha : Induces (fourierDual K) a) :
    Acts a K := by
  refine ⟨ha,?_,?_⟩
  · intro f
    obtain ⟨hf,hF,_⟩ := TemperedTransform.l1 f f.integrable
    have hg : Function.HasTemperateGrowth (fourier f) := by
      rw [← TemperedTransform.forward_apply]
      exact SchwartzMap.hasTemperateGrowth _
    obtain ⟨v,hv,eq⟩ := action ha hF hg
    refine ⟨v,hv,fun φ => ?_⟩
    obtain ⟨g,hg',he⟩ := eq φ
    refine ⟨g,fun z => ?_,he⟩
    obtain ⟨ψ,hψ,hh⟩ := hg' z
    rw [hh,(hf ψ).2]
    simp_rw [hψ]
  · intro u h
    obtain ⟨T,_,ht,hF,_,hs,M,hM⟩ := CompactTransform.compact u h
    obtain ⟨v,hv,eq⟩ := action ha hF (temperate hs M hM)
    refine ⟨v,hv,fun φ => ?_⟩
    obtain ⟨g,hg,he⟩ := eq φ
    refine ⟨g,fun z => ?_,he⟩
    obtain ⟨ψ,hψ,hh⟩ := hg z
    exact ⟨ψ,hψ,hh.trans (ht ψ)⟩

theorem kernels : Expected.kernels := by
  intro n _ m b χ hm hb hc
  let a := mult m b
  let c := (1 : E n → ℂ) - χ
  let l := c * a
  have ha : LocallyIntegrable a volume := (growth hm hb).1
  have hcc : Continuous c := continuous_const.sub hc.1.continuous
  have hcs : HasCompactSupport c := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E n) 2)
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! h
    exact hx (by simp [c,hc.2.2 x h.le])
  have hi : Integrable l := ha.integrable_smul_left_of_hasCompactSupport hcc hcs
  have hmoment (j : ℕ) : Integrable (fun x => ‖x‖ ^ j * ‖l x‖) := by
    have hcont : Continuous (fun x : E n => ‖x‖ ^ j • c x) :=
      (continuous_norm.pow j).smul hcc
    have hs : HasCompactSupport (fun x : E n => ‖x‖ ^ j • c x) := by
      apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport c) from hcs)
      intro x hx
      apply subset_tsupport c
      intro hz
      exact hx (by simp [hz])
    have t := (ha.integrable_smul_left_of_hasCompactSupport hcont hs).norm
    simpa only [l,Pi.mul_apply,smul_eq_mul,norm_mul,norm_smul,
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) j),mul_assoc] using t
  obtain ⟨hs,hd⟩ := lowSmooth hi hmoment
  obtain ⟨A,hA⟩ := inducesHigh (highGrowth hb hc m)
  let B := regularLp_value (memLp_one_iff_integrable.mpr hi).toLp
  obtain ⟨hB,_,hl⟩ := TemperedTransform.l1 l hi
  have hH : Induces (fourierDual (inverseFourierDual A)) (χ * a) := by
    rw [((TemperedTransform.dual n).2.2 A).2]; exact hA
  have hL : Induces (fourierDual (inverseFourierDual B)) l := by
    rw [((TemperedTransform.dual n).2.2 B).2]; exact hB
  refine ⟨hi,hs,hd,inverseFourierDual A,inverseFourierDual B,hl,actsOf hH,actsOf hL,
    actsOf ?_⟩
  intro φ
  have e : (fun x => a x * φ x) =
      (fun x => (χ * a) x * φ x) + (fun x => l x * φ x) := by
    funext x
    simp [l,c]
    ring
  change Integrable (fun x => a x * φ x) ∧
    fourierDual (inverseFourierDual A) φ + fourierDual (inverseFourierDual B) φ =
      ∫ x, a x * φ x
  rw [e,(hH φ).2,(hL φ).2]
  exact ⟨(hH φ).1.add (hL φ).1,(integral_add (hH φ).1 (hL φ).1).symm⟩

end JointExpansions.AN16.HomogeneousMultiplier
