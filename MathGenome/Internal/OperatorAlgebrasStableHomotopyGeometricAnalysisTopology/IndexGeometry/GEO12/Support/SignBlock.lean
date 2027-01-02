import Mathlib.Analysis.Normed.Group.Tannery
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.BottKoszul
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignBlock
noncomputable section
namespace IndexGeometry.GEO12.SignBlock
open Equivariant ExpandedFA.Fredholm Complex
open scoped ContDiff Real ENNReal

private lemma cayley (x : ℝ) :
    twist (2 * Real.arctan x) * (x - I) = x + I := by
  let a : ℂ := Real.arctan x
  have hs : sin a = x * cos a := by
    have t := Real.tan_arctan x
    rw [Real.tan_eq_sin_div_cos, div_eq_iff (Real.cos_arctan_pos x).ne'] at t
    simpa [a] using congrArg Complex.ofReal t
  unfold twist
  rw [ofReal_mul, ofReal_ofNat, show -(2 * a) * I = -a * I - a * I by ring,
    exp_sub, ← neg_div, div_mul_eq_mul_div, div_eq_iff (exp_ne_zero _),
    exp_mul_I, exp_mul_I, cos_neg, sin_neg, hs]
  linear_combination (-(x : ℂ) * cos a * 2) * I_sq

private lemma geom (x : ℝ) :
    let θ := 2 * Real.arctan x
    Real.tan (θ / 2) = x ∧ (x : ℂ) - I ≠ 0 ∧
    twist θ * (-(x : ℂ) - I)⁻¹ = -((x : ℂ) - I)⁻¹ ∧
    ∀ η : ℝ, η = 1 ∨ η = -1 →
      principal θ η = ((x : ℂ) + I * (η : ℂ)) / ((x : ℂ) - I) := by
  have hm : (x : ℂ) - I ≠ 0 := by intro h; simpa using congrArg im h
  have hp : (x : ℂ) + I ≠ 0 := by intro h; simpa using congrArg im h
  have h := (eq_div_iff hm).mpr (cayley x)
  dsimp
  refine ⟨by simp [Real.tan_arctan], hm, ?_, ?_⟩
  · rw [h, show -(x : ℂ) - I = -(x + I : ℂ) by ring, inv_neg]
    field_simp
  · rintro η (rfl|rfl)
    · simp [principal, h]
    · simp [principal, ← sub_eq_add_neg, div_self hm]

private def perm (e : Equiv.Perm ℤ) : H ≃ₗᵢ[ℂ] H where
  toFun u := ⟨fun i => u (e i), memℓp_gen ((e.summable_iff).mpr
    ((lp.memℓp u).summable (by norm_num)))⟩
  invFun u := ⟨fun i => u (e.symm i), memℓp_gen ((e.symm.summable_iff).mpr
    ((lp.memℓp u).summable (by norm_num)))⟩
  left_inv u := lp.ext (funext fun i => show u (e (e.symm i)) = u i by simp)
  right_inv u := lp.ext (funext fun i => show u (e.symm (e i)) = u i by simp)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num) u]
    exact congrArg (fun x : ℝ => x ^ (1 / (2 : ℝ≥0∞).toReal))
      (e.tsum_eq (fun i => ‖u i‖ ^ (2 : ℝ≥0∞).toReal))

private def act (s : H ≃ₗᵢ[ℂ] H) (h : Function.Involutive s) : Action G H where
  toFun g := if g = 1 then 1 else s
  map_one' := by simp
  map_mul' g k := by
    have hs : s * s = 1 := LinearIsometryEquiv.ext h
    rcases Int.units_eq_one_or g with rfl|rfl <;>
      rcases Int.units_eq_one_or k with rfl|rfl <;> simp [hs]

theorem extensionResult : extension := by
  refine ⟨?_, by unfold twist; exact (((Complex.ofRealCLM.contDiff.neg.mul contDiff_const).cexp).neg), ?_, ?_, geom⟩
  · intro V _ _ e v η
    rw [BottKoszul.factorsResult.1 e v η]
    simp [Vertical.z]
  · simp [twist, neg_mul, exp_neg, exp_pi_mul_I]
  · simp [twist, exp_pi_mul_I]

private def R := act (perm (Equiv.neg ℤ)) (by
  intro u
  exact lp.ext (funext fun n => show u (- -n) = u n by simp))

private def T := act ((perm (Function.Involutive.toPerm (fun n : ℤ => -n-1)
    (by intro n; dsimp; omega))).trans (LinearIsometryEquiv.neg ℂ)) (by
  intro u
  exact lp.ext (funext fun n => show - -u (-(-n-1)-1) = u n by
    rw [neg_neg, show -(-n-1)-1 = n by omega]))

private lemma rapply (u : H) (n : ℤ) : R (-1) u n = u (-n) := rfl
private lemma tapply (u : H) (n : ℤ) : T (-1) u n = -u (-n-1) := rfl

private def cut (p : ℤ → Prop) [DecidablePred p] : Op :=
  LinearMap.mkContinuous
    ({ toFun := fun u : H => (⟨fun i => if p i then u i else 0,
        (lp.memℓp u).mono' (by intro i; dsimp; split <;> simp)⟩ : H)
       map_add' := by
         intro u v
         apply lp.ext; funext i
         change (if p i then u i + v i else 0) = (if p i then u i else 0) + (if p i then v i else 0)
         split <;> simp
       map_smul' := by
         intro c u
         apply lp.ext; funext i
         change (if p i then c * u i else 0) = c * (if p i then u i else 0)
         split <;> simp } : H →ₗ[ℂ] H) 1 (by
      intro u; rw [one_mul]
      apply lp.norm_mono (by norm_num)
      intro i
      change ‖if p i then u i else 0‖ ≤ ‖u i‖
      split <;> simp)

private def P := cut (0 < ·)
private def Q : Op :=
  -((perm (Equiv.addRight 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp P)
    + ContinuousLinearMap.id ℂ H - P
private def A : Op := (2⁻¹ : ℂ) • (Q +
  (T (-1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Q.comp (R (-1)).toContinuousLinearEquiv.toContinuousLinearMap))
private lemma qapply (u : H) (i : ℤ) : Q u i = -P u (i+1) + u i - P u i := rfl
private lemma papply (u : H) (i : ℤ) : P u i = if 0 < i then u i else 0 := rfl

private lemma quant : Quantizes P Q := by
  refine ⟨Real.smoothTransition, Real.smoothTransition.contDiff,
    fun _ h => Real.smoothTransition.zero_of_nonpos h,
    fun _ h => Real.smoothTransition.one_of_one_le h, ?_, ?_⟩
  · intro θ ξ h
    rcases le_abs.mp h with h|h
    · simp [principal, Real.smoothTransition.one_of_one_le h, show 0 < ξ by linarith]
    · simp [principal, Real.smoothTransition.zero_of_nonpos (show ξ ≤ 0 by linarith),
        show ¬0 < ξ by linarith]
  · intro u n
    refine ⟨?_, qapply u n⟩
    rw [papply]
    split
    · simp [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))]
    · simp [Real.smoothTransition.zero_of_nonpos (show (n : ℝ) ≤ 0 by exact_mod_cast (show n ≤ 0 by omega))]

private lemma avg (u : H) : A u = (2⁻¹ : ℂ) • (Q u + T (-1) (Q (R (-1) u))) := rfl

private lemma aapply (u : H) (i : ℤ) :
    A u i = (if i < 0 then u i else -u (i+1)) +
      (if i = 0 then u 0 / 2 else if i = -1 then -(u 0 / 2) else 0) := by
  rw [avg, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_add, Pi.add_apply, tapply]
  simp only [qapply, papply, rapply, show -i-1+1 = -i by omega, neg_neg,
    show -(-i-1) = i+1 by omega]
  by_cases a : i = 0
  · subst i; norm_num; ring
  by_cases b : i = -1
  · subst i; norm_num; ring
  split_ifs <;> first | omega | ring

private lemma agrees (u : H) (h : u 0 = 0) : A u = Q u := by
  apply lp.ext; funext i
  rw [aapply,qapply,papply,papply,h]
  by_cases a : i = 0
  · subst i; simp [h]
  split_ifs <;> first | omega | ring

private lemma onto : Function.Surjective A := by
  intro y
  let u := cut (· < 0) y - P (perm (Equiv.addRight (-1)) y)
  have val (n : ℤ) : u n = (if n < 0 then y n else 0) -
      (if 0 < n then y (n + -1) else 0) := rfl
  refine ⟨u, ?_⟩
  apply lp.ext; funext i
  rw [aapply, val, val, val]
  simp only [lt_self_iff_false, ite_false, sub_zero, zero_div, neg_zero,
    ite_self, add_zero, show i+1 + -1 = i by omega]
  split_ifs <;> first | omega | ring

private lemma gval (n : ℤ) : generator n = (if n = 0 then 1 else 0) +
    (2⁻¹ : ℂ) * ((if n = 1 then 1 else 0) + (if n = -1 then 1 else 0)) := by
  simp only [generator, mode, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]

private lemma gne : generator ≠ 0 := by
  intro h
  have := gval 0
  rw [h] at this
  norm_num at this

private lemma fixed (g : G) : R g generator = generator := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp
  apply lp.ext; funext i
  simp only [rapply,gval,neg_eq_iff_eq_neg,neg_neg,neg_zero]
  ring

private lemma killed : A generator = 0 := by
  apply lp.ext; funext i
  rw [aapply, gval, gval, gval]
  change _ = (0 : ℂ)
  norm_num
  split_ifs <;> first | omega | ring

private lemma kernel : A.ker = Submodule.span ℂ {generator} := by
  apply le_antisymm
  · intro u hu
    change A u = 0 at hu
    have inj (v : H) (hv : A v = 0) (hz : v 0 = 0) : v = 0 := by
      apply lp.ext; funext i
      change v i = 0
      have e (n : ℤ) := aapply v n
      simp only [hv, lp.coeFn_zero, Pi.zero_apply, hz, zero_div, neg_zero, ite_self, add_zero] at e
      rcases lt_trichotomy i 0 with h|h|h
      · simpa [h] using (e i).symm
      · exact h.symm ▸ hz
      · simpa [show ¬ i-1 < 0 by omega] using (e (i-1)).symm
    apply Submodule.mem_span_singleton.mpr
    refine ⟨u 0, sub_eq_zero.mp (inj _ (by rw [map_sub,map_smul,killed,hu]; simp) ?_)⟩
    change u 0 * generator 0 - u 0 = 0
    simp [gval]
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr killed)

private lemma intertwine : Intertwines R T A := by
  intro g u
  rcases Int.units_eq_one_or g with rfl|rfl
  · simp
  have sq (S : Action G H) (v : H) : S (-1) (S (-1) v) = v := by
    change (S (-1) * S (-1)) v = v
    rw [← map_mul]; simp
  rw [avg, avg, map_smul, map_add, sq R, sq T, add_comm]

private lemma full : A.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr onto

private lemma fred : IsFredholm A := by
  unfold IsFredholm
  rw [full, kernel]
  exact ⟨by simp, inferInstance, inferInstance⟩

private lemma noCoker (g : G) (z : ℂ) : multiplicity A.adjoint (T g) z = 0 := by
  have h : A.adjoint.toLinearMap.ker = ⊥ := by
    rw [← ContinuousLinearMap.orthogonal_range, full]; simp
  have k : (A.adjoint.comp (weight (T g) z).subtypeL).ker = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    exact (LinearMap.ker_eq_bot.mp h).comp (Subtype.val_injective)
  unfold Equivariant.multiplicity
  rw [k]
  simp

private lemma count (g : G) (z : ℂ) :
    multiplicity A (R g) z = if z = 1 then 1 else 0 := by
  let W := weight (R g) z
  let K := (A.comp W.subtypeL).ker
  have mem (x : W) : x ∈ K ↔ ∃ c : ℂ, c • generator = (x : H) := by
    change (x : H) ∈ A.ker ↔ _
    rw [kernel, Submodule.mem_span_singleton]
  change (Module.finrank ℂ K : ℤ) = _
  split
  next hz =>
    have hv : generator ∈ W := by
      change R g generator - z • generator = 0
      rw [fixed, hz, one_smul, sub_self]
    let v : W := ⟨generator,hv⟩
    have ne : v ≠ 0 := fun e => gne (congrArg Subtype.val e)
    have he : K = Submodule.span ℂ {v} := by
      ext x
      rw [mem, Submodule.mem_span_singleton]
      exact exists_congr fun c => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [he, finrank_span_singleton ne]; simp
  next hz =>
    have he : K = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      obtain ⟨c,hc⟩ := (mem x).mp hx
      have e : R g (x : H) - z • (x : H) = 0 := x.property
      rw [← hc, map_smul, fixed, ← one_smul ℂ (c • generator), smul_smul z,
        mul_one, ← sub_smul] at e
      have h0 := (smul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (Ne.symm hz))
      exact Subtype.ext (hc.symm.trans h0)
    rw [he]; simp

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

theorem computationResult : computation := by
  refine ⟨?_, P,Q,A,R,T,quant, fun u n => ⟨rapply u n,tapply u n⟩,
    avg, agrees, onto, kernel, gne, fixed, fred, intertwine, ?_⟩
  · intro n
    rw [← coe_fourierBasis, HilbertBasis.repr_self]
    rfl
  · intro g z
    simp [index, count, noCoker]

/-- The shift in the coefficient formula for Q and T is multiplication by
the same twist as in the stereographic formula. -/
lemma twistMode (θ : ℝ) (n : ℤ) :
    twist θ * fourier n (θ : AddCircle (2 * π)) =
      -fourier (n-1) (θ : AddCircle (2 * π)) := by
  have h : twist θ = -fourier (-1) (θ : AddCircle (2 * π)) := by
    rw [twist, fourier_coe_apply]
    congr 2
    push_cast
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  rw [h, show n-1 = -1+n by omega, fourier_add, neg_mul]

lemma reflectionMode (θ : AddCircle (2 * π)) (n : ℤ) :
    fourier n (-θ) = fourier (-n) θ := by
  rw [fourier_apply, fourier_apply, smul_neg, neg_smul]

/-- The two signs give all real orthogonal transformations of a line. -/
theorem signModel :
    ∃ ι : G ≃* (ℝ ≃ₗᵢ[ℝ] ℝ), ∀ x, ι (-1) x = -x := by
  let s : ℝ ≃ₗᵢ[ℝ] ℝ := LinearIsometryEquiv.neg ℝ
  let f : G →* (ℝ ≃ₗᵢ[ℝ] ℝ) := {
    toFun := fun g => if g = 1 then 1 else s
    map_one' := by simp
    map_mul' := by
      intro g k
      have hs : s * s = 1 := LinearIsometryEquiv.ext fun x => neg_neg x
      rcases Int.units_eq_one_or g with rfl|rfl <;>
        rcases Int.units_eq_one_or k with rfl|rfl <;> simp [hs] }
  have h₁ : f 1 = 1 := map_one _
  have h₂ : f (-1) = s := rfl
  have hn : s ≠ 1 := by
    intro h
    have e : (-1 : ℝ) = 1 := DFunLike.congr_fun h 1
    norm_num at e
  have hi : Function.Injective f := by
    intro g k
    rcases Int.units_eq_one_or g with rfl|rfl <;>
      rcases Int.units_eq_one_or k with rfl|rfl <;> simp [h₂, hn, Ne.symm hn]
  have ho : Function.Surjective f := by
    intro a
    have h : |a 1| = 1 := by simpa only [Real.norm_eq_abs, abs_one] using a.norm_map 1
    have ha (x : ℝ) : a x = x * a 1 := by
      simpa using a.map_smul x (1 : ℝ)
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with e|e
    · refine ⟨1, h₁.trans (LinearIsometryEquiv.ext fun x => ?_)⟩
      exact (show a x = x by rw [ha, e, mul_one]).symm
    · refine ⟨-1, h₂.trans (LinearIsometryEquiv.ext fun x => ?_)⟩
      exact (show a x = -x by rw [ha, e, mul_neg, mul_one]).symm
  exact ⟨MulEquiv.ofBijective f ⟨hi,ho⟩, fun _ => rfl⟩


theorem relativeExtensionResult : relativeExtension := by
  obtain ⟨_, ht, hπ, hmπ, _⟩ := extensionResult
  refine ⟨extensionResult, ?_, ?_, ?_, ?_⟩
  · unfold disk
    have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2 : ℂ)) := ofRealCLM.contDiff.comp contDiff_snd
    fun_prop
  · intro θ η
    have per : twist (θ + 2*π) = twist θ := by
      unfold twist
      push_cast
      rw [neg_add, add_mul, exp_add, neg_mul (2 * _), exp_neg, exp_two_pi_mul_I]
      simp
    have inv : twist θ * twist (-θ) = 1 := by
      rw [twist,twist,ofReal_neg,neg_neg,neg_mul_neg,← exp_add,neg_mul,neg_add_cancel,exp_zero]
    refine ⟨by rw [disk, disk, per], ?_, ?_⟩
    · unfold disk
      push_cast
      linear_combination (1/2 - (η : ℂ)/2) * inv
    · rintro (rfl|rfl)
      · have he : disk θ 1 = twist θ := by simp [disk]; ring
        rw [he]; exact ⟨by simp [principal], neg_ne_zero.mpr (exp_ne_zero _)⟩
      · have he : disk θ (-1) = 1 := by simp [disk]; ring
        rw [he]; exact ⟨by norm_num [principal], one_ne_zero⟩
  · intro η
    simp [disk,hπ,hmπ]
  · intro x η
    have hm := (geom x).2.1
    have h := (eq_div_iff hm).mpr (cayley x)
    have e : disk (2 * Real.arctan x) η = ((x : ℂ) + I * (η : ℂ)) / ((x : ℂ) - I) := by
      rw [disk,h]
      field_simp
      ring
    refine ⟨e, ?_⟩
    rw [e, div_eq_zero_iff]
    simp [hm, Complex.ext_iff]

open Filter MeasureTheory Topology

private lemma rayProof : rayComparison := by
  let L := dslope exp 0
  have l0 : L 0 = 1 := by simp [L, dslope_same, Complex.deriv_exp]
  have l (z : ℂ) : z * L z = exp z - 1 := by
    simpa [L] using sub_smul_dslope exp 0 z
  have d (f : ℂ → ℂ) (h : Differentiable ℂ f) : Differentiable ℂ (dslope f 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr h.differentiableOn)
  have dl := d exp Complex.differentiable_exp
  have dd := d L dl
  refine ⟨fun z => (exp z - 1)⁻¹, fun z => -dslope L 0 z / L z, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact ((Complex.differentiable_exp.analyticAt z).sub analyticAt_const).inv (sub_ne_zero.mpr hz)
  · intro z hz
    apply (dd.analyticAt z).neg.div (dl.analyticAt z)
    change L z ≠ 0
    rcases hz with rfl|h
    · rw [l0]; exact one_ne_zero
    · intro he
      exact sub_ne_zero.mpr h (by rw [← l,he,mul_zero])
  · intro z hz
    have zn : z ≠ 0 := by intro h; simp [h] at hz
    have en : exp z - 1 ≠ 0 := sub_ne_zero.mpr (by
      intro h
      have := congrArg norm h
      rw [norm_exp,norm_one] at this
      exact (Real.one_lt_exp_iff.mpr hz).ne' this)
    have ln : L z ≠ 0 := fun h => en (by rw [← l,h,mul_zero])
    constructor
    · have hn : ‖exp (-z)‖ < 1 := by rw [norm_exp,neg_re,Real.exp_lt_one_iff]; linarith
      have hs := (hasSum_geometric_of_norm_lt_one hn).mul_right (exp (-z))
      simp only [pow_succ]
      convert hs using 1
      rw [exp_neg]
      have he := exp_ne_zero z
      rw [show 1 - (exp z)⁻¹ = (exp z - 1) / exp z by field_simp, inv_div]
      field_simp
    · dsimp only; rw [integral_exp_mul_complex_Ioi (by simp [hz]), ofReal_zero, mul_zero, exp_zero, ← l]
      have h : z * dslope L 0 z = L z - 1 := by
        simpa [l0] using sub_smul_dslope L 0 z
      field_simp
      linear_combination h
  · intro a ha
    apply tendsto_tsum_of_dominated_convergence ha.norm
    · intro n
      have h : Continuous (fun s : ℝ => exp (-(s : ℂ)) ^ (n+1) * a n) := by fun_prop
      simpa using (h.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with s hs
      intro n
      have h : ‖exp (-(s : ℂ))‖ ≤ 1 := by
        simpa [norm_exp, Real.exp_le_one_iff] using (show 0 ≤ s from le_of_lt hs)
      rw [norm_mul,norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h)
private lemma modes : Rays P 1 0 0 0 0 ∧ Rays Q 0 1 1 1 0 ∧ Rays A 0 1 1 (1/2) (1/2) := by
  simp only [Rays,one_smul,zero_smul,sub_zero,zero_sub]
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals
    try intro n hn
  all_goals
    apply lp.ext
    funext i
    simp only [aapply,qapply,papply,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,
      smul_eq_mul,lp.coeFn_neg,Pi.neg_apply,lp.coeFn_zero,Pi.zero_apply,mode,
      lp.single_apply,Pi.single_apply]
    split_ifs <;> first | omega | ring

private lemma synthPair (θ : ℝ) (a b : ℂ) (n : ℤ) :
    synth (a • mode n - b • mode (n-1)) θ = (a + b * twist θ) * wave θ n := by
  have h (c : ℂ) (m : ℤ) :
      HasSum (fun j => (c • mode m : H) j * wave θ j) (c * wave θ m) := by
    have H : HasSum (fun j => (c • mode m : H) j * wave θ j) ((c • mode m : H) m * wave θ m) := by
      apply hasSum_single m
      intro j hj
      simp [mode,lp.single_apply,hj]
    simpa [mode,lp.single_apply] using H
  have e := (h a n).sub (h b (n-1))
  simp only [synth,lp.coeFn_sub,Pi.sub_apply,sub_mul]
  rw [e.tsum_eq, add_mul, mul_assoc b, show twist θ * wave θ n = -wave θ (n-1) from twistMode θ n]
  ring

private lemma waveExp (θ : ℝ) (n : ℤ) :
    wave θ n = exp (I * n * θ) := by
  rw [wave,fourier_coe_apply]
  congr 1
  push_cast
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

private lemma chartOf {B : Op} {a b c d e : ℂ} (h : Rays B a b c d e) :
    Chart B (fun θ => a + b * twist θ) (fun _ => c) (fun θ => d + e * twist θ) := by
  obtain ⟨K,D,_,hd,hk,_⟩ := rayProof
  refine ⟨?_,D,hd,?_⟩
  · intro θ
    rw [h.2.2, ← zero_sub (1 : ℤ), synthPair θ d e 0]
    simp [wave, fourier_zero]
  intro θ φ s hs σ hσ z
  have hz : 0 < z.re := by simp [z,hs]
  rw [← (hk z hz).2]
  apply HasSum.congr_fun ((hk z hz).1.mul_left _)
  intro k
  let n := σ * ((k : ℤ) + 1)
  have e' : synth (B (mode n)) θ =
      (if σ = 1 then a + b * twist θ else c) * wave θ n := by
    rcases hσ with rfl|rfl
    · rw [h.1 n (by simp [n]),synthPair, if_pos rfl]
    · rw [h.2.1 n (by simp [n]; omega)]
      simpa using synthPair θ c 0 n
  dsimp only
  rw [e',waveExp,waveExp,← exp_nat_mul,← exp_nat_mul]
  have he : exp (↑(k+1) * -z) =
      exp (↑(k+1) * -(s : ℂ)) * exp (I * n * θ) * exp (I * (-n : ℤ) * φ) := by
    rw [← exp_add,← exp_add]
    congr 1
    unfold z n
    push_cast
    ring
  rw [he]
  ring

private lemma charts :
    Chart P (fun _ => 1) (fun _ => 0) (fun _ => 0) ∧
    Chart Q twist (fun _ => 1) (fun _ => 1) ∧
    Chart A twist (fun _ => 1) (fun θ => (1 + twist θ)/2) := by
  refine ⟨by simpa using chartOf modes.1, by simpa using chartOf modes.2.1, ?_⟩
  have h : (fun θ => 1/2 + 1/2 * twist θ) = (fun θ => (1 + twist θ)/2) := by
    funext θ; ring
  simpa only [one_mul,zero_add,h] using chartOf modes.2.2

theorem compactIndexResult : compactIndex := by
  refine ⟨relativeExtensionResult, rayProof, twistMode, reflectionMode, signModel,
    computationResult.1, P,Q,A,R,T,quant,modes.1,modes.2.1,modes.2.2,
    charts.1,charts.2.1,charts.2.2,
    fun u n => ⟨rapply u n,tapply u n⟩, avg, onto, kernel, gne, fixed, fred, intertwine, ?_⟩
  intro g z
  simp [index, count, noCoker]
end IndexGeometry.GEO12.SignBlock
