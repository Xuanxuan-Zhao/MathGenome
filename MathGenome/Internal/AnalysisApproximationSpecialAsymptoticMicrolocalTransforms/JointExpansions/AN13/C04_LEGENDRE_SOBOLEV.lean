import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C04_LEGENDRE_SOBOLEV
import Mathlib.Analysis.Normed.Module.HahnBanach
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.LegendreEnergy
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C04_RODRIGUES
import Mathlib.Topology.ContinuousMap.Weierstrass
import Batteries.Tactic.OpenPrivate
noncomputable section
open MeasureTheory Set Polynomial
open scoped InnerProductSpace
namespace JointExpansions.AN13
local notation "D" => Icc (-1 : ℝ) 1
open Specs.JointExpansions.AN13 (legendreCoeff legendreTerm legendreLNorm legendreL)
open private orth from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.LegendreEnergy

private lemma hab : (-1:ℝ) ≤ 1 := by norm_num
local notation "Mvol" => (volume.comap (Subtype.val : D → ℝ))
private instance : IsFiniteMeasure Mvol := by
  constructor
  rw [MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtype_coe measurableSet_Icc)]
  rw [image_univ, Subtype.range_val]
  exact isCompact_Icc.measure_lt_top

local notation "T" => (ContinuousMap.toLp 2 Mvol ℝ (E := ℝ))
private def res (f : ℝ → ℝ) (hf : ContinuousOn f D) : C(D, ℝ) :=
  ⟨fun x => f x.val, hf.domRestrict⟩

private lemma ip (f g : ℝ → ℝ) (hf : ContinuousOn f D) (hg : ContinuousOn g D) :
    ⟪T (res f hf), T (res g hg)⟫_ℝ = ∫ x in (-1:ℝ)..1, f x * g x := by
  rw [ContinuousMap.inner_toLp, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, ← integral_subtype_comap measurableSet_Icc]
  simp [res, mul_comm]
  rfl

private lemma size (f : ℝ → ℝ) (hf : ContinuousOn f D) :
    ‖T (res f hf)‖ = Real.sqrt (∫ x in (-1:ℝ)..1, f x ^ 2) := by
  simp only [pow_two, ← ip f f hf hf]
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma unique (u : C(D, ℝ))
    (h : ∀ j, ⟪T ((legendre j).toContinuousMapOn D), T u⟫_ℝ = 0) : u = 0 := by
  have hp (p : ℝ[X]) : ⟪T (p.toContinuousMapOn D), T u⟫_ℝ = 0 := by
    let P : Polynomial.Sequence ℝ := ⟨legendre, fun n => jacobiDegree 0 0 n (by norm_num) (by norm_num)⟩
    have mem : p ∈ Submodule.span ℝ (Set.range P) := by
      apply Submodule.span_mono (image_subset_range P (Iio (p.natDegree+1)))
      rw [P.span_degreeLT (fun i _ => isUnit_iff_ne_zero.mpr
        (leadingCoeff_ne_zero.mpr (P.ne_zero i))), mem_degreeLT]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    change ⟪T (toContinuousMapOnAlgHom D p), T u⟫_ℝ = 0
    induction mem using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact h i
    | zero => rw [map_zero, map_zero, inner_zero_left]
    | add x y _ _ hx hy => rw [map_add, map_add, inner_add_left, hx, hy, add_zero]
    | smul k x _ hx => rw [map_smul, map_smul, real_inner_smul_left, hx, mul_zero]
  have hz : ⟪T u, T u⟫_ℝ = 0 := by
    have hc : IsClosed {v : C(D, ℝ) | ⟪T v, T u⟫_ℝ = 0} :=
      isClosed_eq ((T).continuous.inner continuous_const) continuous_const
    apply closure_minimal _ hc (show u ∈ closure (polynomialFunctions D : Set C(D, ℝ)) from
      continuousMap_mem_polynomialFunctions_closure _ _ u)
    rintro _ ⟨p,_,rfl⟩
    exact hp p
  let v := IccExtend hab u
  have hv : Continuous v := u.continuous.Icc_extend'
  have he : res v hv.continuousOn = u := by
    ext x
    exact IccExtend_of_mem hab u x.property
  rw [← he, ip] at hz
  ext x
  change u x = 0
  rw [← show v x.val = u x from IccExtend_of_mem hab u x.property]
  by_contra hn
  exact (intervalIntegral.integral_pos (by norm_num : (-1:ℝ) < 1)
    (hv.mul hv).continuousOn (fun y _ => mul_self_nonneg _)
    ⟨x.val,x.property,mul_self_pos.mpr hn⟩).ne' hz

private lemma gram (j i : ℕ) :
    ⟪T ((legendre j).toContinuousMapOn D), T ((legendre i).toContinuousMapOn D)⟫_ℝ =
      if i = j then 2 / (2*(j:ℝ)+1) else 0 := by
  refine (ip (fun x => (legendre j).eval x) (fun x => (legendre i).eval x)
    (legendre j).continuous.continuousOn (legendre i).continuous.continuousOn).trans ?_
  split
  · subst i
    simpa only [pow_two] using legendreNorm j
  · rename_i hn
    rcases lt_or_gt_of_ne hn with h | h
    · simp_rw [mul_comm ((legendre j).eval _)]
      exact orth j _ (by rw [show (legendre i).degree = i from
        jacobiDegree 0 0 i (by norm_num) (by norm_num)]; exact_mod_cast h)
    · exact orth i _ (by rw [show (legendre j).degree = j from
        jacobiDegree 0 0 j (by norm_num) (by norm_num)]; exact_mod_cast h)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) (hf : ContDiffOn ℝ 2 f D)

include hf in
private lemma identify (u : C(D,E)) (hu : HasSum (legendreTerm f) u) :
    u = (⟨fun x => f x.val, hf.continuousOn.domRestrict⟩ : C(D,E)) := by
  ext x
  change u x = f x.val
  obtain ⟨l,_,hl⟩ := exists_dual_vector'' ℝ (u x - f x.val)
  let A := ContinuousLinearMap.compLeftContinuous ℝ D l
  let g := fun t => l (f t)
  have hg : ContinuousOn g D := l.continuous.comp_continuousOn hf.continuousOn
  have he : A u - res g hg = 0 := by
    apply unique
    intro j
    let B := (innerSL ℝ (T ((legendre j).toContinuousMapOn D))).comp ((T).comp A)
    let a := ∫ t in (-1:ℝ)..1, (legendre j).eval t * g t
    have hs : HasSum (fun i => B (legendreTerm f i)) a := by
      convert hasSum_ite_eq j a using 1
      funext i
      have et : A (legendreTerm f i) = l (legendreCoeff f i) • (legendre i).toContinuousMapOn D := by
        ext y
        change l ((legendre i).eval y.val • legendreCoeff f i) =
          l (legendreCoeff f i) * (legendre i).eval y.val
        rw [map_smul, smul_eq_mul, mul_comm]
      change ⟪T ((legendre j).toContinuousMapOn D), T (A (legendreTerm f i))⟫_ℝ = _
      rw [et, map_smul, real_inner_smul_right, gram]
      split
      · subst i
        have hi : IntervalIntegrable (fun t => (Specs.JointExpansions.AN13.legendre j).eval t • f t) volume (-1) 1 := ((legendre j).continuous.continuousOn.smul hf.continuousOn).intervalIntegrable_of_Icc
          (μ := volume) hab
        rw [legendreCoeff, map_smul, ← l.intervalIntegral_comp_comm hi]
        simp only [map_smul, smul_eq_mul]
        unfold a g
        field_simp
      · simp
    rw [map_sub, inner_sub_right, sub_eq_zero]
    exact ((B.hasSum hu).unique hs).trans
      (ip _ _ (legendre j).continuous.continuousOn hg).symm
  have eq : l (u x) = l (f x.val) := DFunLike.congr_fun (sub_eq_zero.mp he) x
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  simpa [map_sub, eq] using hl.symm

include hf in
private lemma cs (j : ℕ) :
    ‖∫ t in (-1:ℝ)..1, (legendre j).eval t • legendreL f t‖ ≤
      Real.sqrt (2 / (2*(j:ℝ)+1)) * legendreLNorm f := by
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_Icc (by norm_num)
  have hd : ContDiffOn ℝ 1 (derivWithin f D) D := hf.derivWithin hu le_rfl
  have hg : ContDiffOn ℝ 1 (fun t : ℝ => (1-t^2) • derivWithin f D t) D :=
    (show ContDiff ℝ 1 (fun t : ℝ => 1-t^2) by fun_prop).contDiffOn.smul hd
  have hl : ContinuousOn (legendreL f) D := (hg.continuousOn_derivWithin hu le_rfl).neg
  have hp := (legendre j).continuous.continuousOn (s := D)
  have h := real_inner_le_norm (T (res _ hp.norm)) (T (res _ hl.norm))
  rw [ip, size, size] at h
  simp only [Real.norm_eq_abs, sq_abs, legendreNorm] at h
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  simp only [norm_smul, Real.norm_eq_abs]
  exact h

include hf in
theorem legendreCoeff_bound (j : ℕ) (hj : 0 < j) :
    ‖legendreCoeff f j‖ ≤ Real.sqrt ((2*(j:ℝ)+1)/2) * legendreLNorm f / (j*(j+1:ℝ)) := by
  have h := cs f hf j
  rw [legendreTransfer j f hf, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  let b := (2*(j:ℝ)+1)/2
  have hb : 0 < b := by unfold b; positivity
  have he : b * Real.sqrt (2 / (2*(j:ℝ)+1)) = Real.sqrt b := by
    rw [show 2 / (2*(j:ℝ)+1) = b⁻¹ by simp [b], Real.sqrt_inv]
    exact mul_inv_eq_iff_eq_mul₀ (by positivity : Real.sqrt b ≠ 0) |>.mpr
      (Real.mul_self_sqrt hb.le).symm
  rw [legendreCoeff, norm_smul, Real.norm_eq_abs, abs_of_pos hb, le_div_iff₀ (by positivity)]
  rw [mul_assoc, mul_comm _ ((j:ℝ)*(j+1))]
  exact (mul_le_mul_of_nonneg_left h hb.le).trans_eq (by rw [← mul_assoc, he])

private lemma step (x : ℝ) (hx : 1 ≤ x) :
    Real.sqrt ((2*x+1)/2) / (x*(x+1)) ≤ 4 / Real.sqrt x - 4 / Real.sqrt (x+1) := by
  have hx' : 0 < x := by linarith
  set a := Real.sqrt x
  set b := Real.sqrt (x+1)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have ea : a^2 = x := Real.sq_sqrt hx'.le
  have eb : b^2 = x+1 := Real.sq_sqrt (by positivity)
  have h : b ≤ 2*a := by nlinarith
  have hs : 1 ≤ 4*a*(b-a) := by
    apply le_of_mul_le_mul_right _ (show 0 < b+a by positivity)
    rw [mul_assoc (4*a), show (b-a)*(b+a) = 1 by nlinarith]
    linarith
  refine (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (show (2*x+1)/2 ≤ x+1 by linarith))
    (by positivity : 0 ≤ x*(x+1))).trans ?_
  change b / (x*(x+1)) ≤ _
  rw [← eb, ← ea]
  field_simp
  nlinarith

private def tail (n : ℕ) := 4 / Real.sqrt (n:ℝ) * legendreLNorm f

include hf in
private lemma partialBound (k : ℕ) (hk : 0 < k) (m : ℕ) :
    (∑ i ∈ Finset.range m, ‖legendreTerm f (i+k)‖) ≤ tail f k := by
  have hn : 0 ≤ legendreLNorm f := Real.sqrt_nonneg _
  have h (j : ℕ) (hj : 0 < j) : ‖legendreTerm f j‖ ≤ tail f j - tail f (j+1) := by
    have he : ‖legendreTerm f j‖ ≤ ‖legendreCoeff f j‖ := by
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro x
      change ‖(legendre j).eval x.val • legendreCoeff f j‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (legendreBound j _ x.property)
    refine (he.trans (legendreCoeff_bound f hf j hj)).trans ?_
    unfold tail
    push_cast
    rw [← sub_mul, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (step j (by exact_mod_cast hj)) hn
  have e := Finset.sum_range_sub (fun i => -tail f (i+k)) m
  simp only [neg_sub_neg, show ∀ i : ℕ, i+1+k = i+k+1 by intros; omega, zero_add] at e
  refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.range m) => h (i+k) (by omega))).trans ?_
  rw [e]
  exact sub_le_self _ (by unfold tail; positivity)

theorem legendreSobolev : Specs.JointExpansions.AN13.legendreSobolev := by
  refine ⟨4, by norm_num, ?_⟩
  intro F _ _ _ g hg u
  have hs : Summable (fun j => ‖legendreTerm g j‖) :=
    (summable_nat_add_iff 1).mp (summable_of_sum_range_le (fun _ => norm_nonneg _)
      (partialBound g hg 1 (by decide)))
  have hu : HasSum (legendreTerm g) u := by
    have h := hs.of_norm.hasSum
    have he : (∑' j, legendreTerm g j) = u := identify g hg _ h
    rw [← he]
    exact h
  refine ⟨hs, hu, fun n => ?_⟩
  have ht := ((hasSum_nat_add_iff' (n+1)).mpr hu).tendsto_sum_nat.norm
  apply le_of_tendsto ht
  apply Filter.Eventually.of_forall
  intro m
  refine (norm_sum_le _ _).trans ((partialBound g hg (n+1) (by omega) m).trans_eq ?_)
  simp [tail]

end JointExpansions.AN13
