import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.FaceBasis
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

noncomputable section
open MeasureTheory Set Real
open scoped ContDiff
namespace FourVolumes.EQ01.FaceBasis
open Spatial.Spec
variable {D : ℕ} {A : Fin D → ℝ}

def box (A : Fin D → ℝ) : Set (Space D) := {x | ∀ i, x i ∈ Icc 0 (A i)}

lemma face_subset : face A ⊆ box A := fun _ h i => Ioo_subset_Icc_self (h i)

lemma compact_box : IsCompact (box A) := by
  have e : box A = WithLp.toLp 2 '' (Icc (0 : Fin D → ℝ) A) := by
    ext x
    constructor
    · intro h
      exact ⟨x.ofLp, ⟨fun i => (h i).1, fun i => (h i).2⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩ i
      exact ⟨hx.1 i, hx.2 i⟩
  rw [e]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)

lemma open_face : IsOpen (face A) := by
  simp only [face, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

instance finite_face : IsFiniteMeasure (measure A) :=
  ⟨by rw [measure, Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono face_subset) compact_box.measure_lt_top⟩

lemma ae_face : ∀ᵐ x ∂measure A, x ∈ face A := ae_restrict_mem open_face.measurableSet

lemma continuous_mem {E : Type} [NormedAddCommGroup E] {f : Space D → E}
    (h : Continuous f) : MemLp f 2 (measure A) := by
  obtain ⟨C,hC⟩ := (compact_box (A := A)).exists_bound_of_continuousOn h.continuousOn
  refine (memLp_const (μ := measure A) C).mono h.aestronglyMeasurable ?_
  filter_upwards [ae_face] with x hx
  exact (hC x (face_subset hx)).trans (le_abs_self C)

lemma smooth_wave (p : Mode D) : ContDiff ℝ ∞ (wave A p) := by
  unfold wave factor
  fun_prop

private lemma cos_integral {a : ℝ} (ha : 0 < a) (k : ℤ) :
    (∫ t in (0:ℝ)..a, cos ((k : ℝ) * π / a * t)) = if k = 0 then a else 0 := by
  split_ifs with hk
  · simp [hk]
  have hn : (k : ℝ) * π / a ≠ 0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hk) pi_pos.ne') ha.ne'
  rw [intervalIntegral.integral_comp_mul_left cos hn, integral_cos,
    div_mul_cancel₀ _ ha.ne', sin_int_mul_pi]
  simp

lemma factor_integral {a : ℝ} (ha : 0 < a) (p q : ℕ+) :
    (∫ t in Ioo 0 a, factor a p t * factor a q t) = if p = q then 1 else 0 := by
  let F := fun (k : ℤ) (t : ℝ) => cos ((k : ℝ) * π / a * t)
  have e : (fun t => factor a p t * factor a q t) =
      fun t => a⁻¹ * (F (p.val - (q.val : ℤ)) t - F (p.val + (q.val : ℤ)) t) := by
    funext t
    unfold factor F
    push_cast
    rw [show ((p : ℝ) - q) * π / a * t = p * π / a * t - q * π / a * t by ring,
        show ((p : ℝ) + q) * π / a * t = p * π / a * t + q * π / a * t by ring,
        cos_sub, cos_add]
    linear_combination sin (p * π / a * t) * sin (q * π / a * t) *
      (Real.sq_sqrt (show 0 ≤ 2 / a by positivity))
  have hc (k : ℤ) : IntervalIntegrable (F k) volume 0 a :=
    (by unfold F; fun_prop : Continuous (F k)).intervalIntegrable _ _
  rw [e, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hc _) (hc _)]
  unfold F
  rw [cos_integral ha, cos_integral ha, ite_eq_right (by positivity : (p.val : ℤ) + q.val ≠ 0)]
  simp [sub_eq_zero, ha.ne']

theorem orthogonality : Spec.orthogonality := by
  intro D _ A hA p q
  refine ⟨continuous_mem (smooth_wave p).continuous, ?_⟩
  let e := MeasurableEquiv.toLp 2 (Fin D → ℝ)
  have h := (PiLp.volume_preserving_toLp (Fin D)).restrict_preimage_emb
    e.measurableEmbedding (face A)
  have he : WithLp.toLp 2 ⁻¹' face A = univ.pi (fun i => Ioo 0 (A i)) := by
    ext x
    simp [face, Set.mem_pi]
  rw [he, show (volume : Measure (Fin D → ℝ)) = Measure.pi (fun _ => volume) from rfl,
    Measure.restrict_pi_pi] at h
  unfold coeff measure
  rw [← h.integral_comp e.measurableEmbedding]
  simp only [wave, smul_eq_mul, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i t => factor (A i) (p i) t * factor (A i) (q i) t)]
  simp_rw [factor_integral (hA _)]
  split_ifs with hp
  · simp [hp]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

variable {𝕜 : Type} [RCLike 𝕜] {d : Space D → 𝕜}

lemma int_smul (hd : Integrable d (measure A)) {g : Space D → ℝ} (hg : Continuous g) :
    Integrable (fun x => g x • d x) (measure A) := by
  obtain ⟨C,hC⟩ := (compact_box (A := A)).exists_bound_of_continuousOn hg.continuousOn
  refine hd.bdd_smul C hg.aestronglyMeasurable ?_
  filter_upwards [ae_face] with x hx
  exact hC x (face_subset hx)

def cosine (A : Fin D → ℝ) (i : Fin D) : C(Space D, ℝ) :=
  ⟨fun x => cos (π / A i * x i), by fun_prop⟩

lemma cosine_preserves (hd : Integrable d (measure A)) (hz : ∀ p, coeff A p d = 0)
    (i : Fin D) (p : Mode D) : coeff A p (fun x => cosine A i x • d x) = 0 := by
  let w := fun (k : ℕ) (x : Space D) =>
    (√(2 / A i) * sin (k * π / A i * x i)) *
      ∏ j ∈ Finset.univ.erase i, factor (A j) (p j) (x j)
  have hw (k) : (∫ x, w k x • d x ∂measure A) = 0 := by
    cases k with
    | zero => simp [w]
    | succ n =>
      let q : Mode D := Function.update p i ⟨n+1, Nat.succ_pos n⟩
      have eq : w (n+1) = wave A q := by
        funext x
        unfold wave
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        unfold w
        congr 1
        · rw [show q i = ⟨n+1, Nat.succ_pos n⟩ from Function.update_self ..]
          rfl
        · exact Finset.prod_congr rfl fun j hj => by
            rw [show q j = p j from Function.update_of_ne (Finset.mem_erase.mp hj).1 ..]
      rw [eq]
      exact hz q
  have hi (k) := int_smul hd (show Continuous (w k) by unfold w factor; fun_prop)
  let n := (p i).val
  have he (x : Space D) : wave A p x * cosine A i x =
      (2:ℝ)⁻¹ * (w (n+1) x + w (n-1) x) := by
    unfold wave
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [w, cosine, ContinuousMap.coe_mk, factor, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub (show 1 ≤ n from (p i).pos)]
    rw [show ((n : ℝ)+1)*π/A i*x i = n*π/A i*x i + π/A i*x i by ring,
        show ((n : ℝ)-1)*π/A i*x i = n*π/A i*x i - π/A i*x i by ring, sin_add, sin_sub]
    unfold n
    ring
  unfold coeff
  simp_rw [← mul_smul, he, mul_smul, add_smul]
  rw [integral_smul, integral_add (hi _) (hi _), hw, hw, add_zero, smul_zero]

def trig (A : Fin D → ℝ) := Algebra.adjoin ℝ (Set.range (cosine A))

lemma trig_preserves {f : C(Space D, ℝ)} (hf : f ∈ trig A)
    (hd : Integrable d (measure A)) (hz : ∀ p, coeff A p d = 0)
    (p : Mode D) : coeff A p (fun x => f x • d x) = 0 := by
  unfold trig at hf
  induction hf using Algebra.adjoin_induction generalizing d p with
  | mem f h =>
    obtain ⟨i,rfl⟩ := h
    exact cosine_preserves hd hz i p
  | algebraMap r =>
    change (∫ x, wave A p x • r • d x ∂measure A) = 0
    simp_rw [smul_comm (wave A p _) r]
    rw [integral_smul, show (∫ x, wave A p x • d x ∂measure A) = 0 from hz p, smul_zero]
  | add f g _ _ ih jh =>
    unfold coeff at *
    simp only [ContinuousMap.add_apply, add_smul, smul_add]
    rw [integral_add (int_smul (int_smul hd f.continuous) (smooth_wave p).continuous)
      (int_smul (int_smul hd g.continuous) (smooth_wave p).continuous), ih hd hz p, jh hd hz p, add_zero]
  | mul f g _ _ ih jh =>
    simp only [ContinuousMap.mul_apply, mul_smul]
    exact ih (int_smul hd g.continuous) (fun q => jh hd hz q) p

lemma angle_mem {a t : ℝ} (ha : 0 < a) (ht : t ∈ Icc 0 a) :
    π / a * t ∈ Icc 0 π :=
  ⟨mul_nonneg (by positivity) ht.1,
    (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ π / a)).trans_eq (div_mul_cancel₀ _ ha.ne')⟩

lemma approx_trig (hA : ∀ i, 0 < A i) {g : Space D → ℝ} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) : ∃ f ∈ trig A, ∀ x ∈ box A, ‖f x - g x‖ < ε := by
  let _ : CompactSpace (box A) := isCompact_iff_compactSpace.mp compact_box
  let R : C(Space D, ℝ) →⋆ₐ[ℝ] C(box A, ℝ) :=
    ContinuousMap.compStarAlgHom' ℝ ℝ ⟨Subtype.val, continuous_subtype_val⟩
  have hs : ((trig A).map R.toAlgHom).SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ : ∃ i, x.val i ≠ y.val i := by
      by_contra! e
      exact hxy (Subtype.ext (PiLp.ext e))
    refine ⟨_, ⟨R (cosine A i), Subalgebra.mem_map.mpr
      ⟨cosine A i, Algebra.subset_adjoin (mem_range_self i), rfl⟩, rfl⟩, ?_⟩
    exact fun h => hi (mul_left_cancel₀ (div_ne_zero pi_pos.ne' (hA i).ne')
      (strictAntiOn_cos.injOn (angle_mem (hA i) (x.property i))
        (angle_mem (hA i) (y.property i)) h))
  obtain ⟨⟨_,hf⟩,he⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    _ hs (fun x => g x.val) (hg.comp continuous_subtype_val) ε hε
  obtain ⟨f,hf',rfl⟩ := Subalgebra.mem_map.mp hf
  exact ⟨f,hf',fun x hx => he ⟨x,hx⟩⟩

open Filter Topology

lemma fundamental_pos (hA : ∀ i, 0 < A i) {x : Space D} (hx : x ∈ face A) :
    0 < wave A 1 x := by
  apply Finset.prod_pos
  intro i _
  have ha := hA i
  have ht := hx i
  simp only [factor, Pi.one_apply, PNat.val_ofNat, Nat.cast_one, one_mul]
  exact mul_pos (by positivity) (sin_pos_of_pos_of_lt_pi
    (mul_pos (by positivity) ht.1)
    ((mul_lt_mul_of_pos_left ht.2 (by positivity : 0 < π / A i)).trans_eq
      (div_mul_cancel₀ _ ha.ne')))

theorem completeness : Spec.completeness := by
  intro D _ A hA 𝕜 _ d h2 hz
  have hd := h2.integrable (by norm_num)
  let u := fun x => wave A 1 x • d x
  have hu : Integrable u (measure A) := int_smul hd (smooth_wave 1).continuous
  have zero : ∀ᵐ x ∂measure A, u x = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hu.locallyIntegrable
    intro g hg _
    apply norm_le_zero_iff.mp
    have lim : Tendsto (fun ε : ℝ => ε * ∫ x, ‖u x‖ ∂measure A) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_id.continuousAt (x := (0:ℝ))) (s := Ioi 0)).mul_const
          (∫ x, ‖u x‖ ∂measure A)
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨f,hf,he⟩ := approx_trig hA hg.continuous (ε := ε) hε
    have z : (∫ x, f x • u x ∂measure A) = 0 := by
      unfold u
      simp_rw [smul_comm (f _) (wave A 1 _)]
      exact trig_preserves hf hd hz 1
    rw [← sub_zero (∫ x, g x • u x ∂measure A), ← z,
      ← integral_sub (int_smul hu hg.continuous) (int_smul hu f.continuous),
      ← integral_const_mul]
    apply norm_integral_le_of_norm_le (hu.norm.const_mul ε)
    filter_upwards [ae_face] with x hx
    rw [← sub_smul, norm_smul, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right (he x (face_subset hx)).le (norm_nonneg _)
  filter_upwards [ae_face, zero] with x hx hz'
  exact (smul_eq_zero.mp hz').resolve_left (fundamental_pos hA hx).ne'

open P102.U4 (coordinateVector)

def part (i : Fin D) (f : Space D → 𝕜) (x : Space D) :=
  fderiv ℝ f x (coordinateVector D i)

lemma smooth_part (i : Fin D) (hd : ContDiff ℝ ∞ d) : ContDiff ℝ ∞ (part i d) :=
  (hd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma part_support (i : Fin D) : tsupport (part i d) ⊆ tsupport d :=
  tsupport_fderiv_apply_subset ℝ _

lemma lap_eq (d : Space D → 𝕜) :
    negLap d = fun x => -(∑ i, part i (part i d) x) := by
  funext x
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  have h : Multiset.sort ({i,i} : Multiset (Fin D)) (· ≤ ·) = [i,i] := by
    change (i ::ₘ i ::ₘ (0 : Multiset (Fin D))).sort _ = _
    rw [Multiset.sort_cons _ _ _ (by simp), Multiset.sort_cons _ _ _ (by simp)]
    simp
  change P102.U4.partialWord d (Multiset.sort ({i,i} : Multiset (Fin D)) (· ≤ ·)) x = _
  rw [h]
  rfl

lemma lap_support : tsupport (negLap d) ⊆ tsupport d := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  apply hx
  rw [lap_eq]
  simp only [neg_eq_zero]
  exact Finset.sum_eq_zero fun i _ => image_eq_zero_of_notMem_tsupport
    (fun hx => h (part_support i (part_support i hx)))

lemma smooth_lap (hd : ContDiff ℝ ∞ d) : ContDiff ℝ ∞ (negLap d) := by
  rw [lap_eq]
  exact (ContDiff.sum fun i _ => smooth_part i (smooth_part i hd)).neg

def separated (A : Fin D → ℝ) (p : Mode D) (i : Fin D) (g : ℝ → ℝ) (x : Space D) :=
  g (x i) * ∏ j ∈ Finset.univ.erase i, factor (A j) (p j) (x j)

lemma part_separated (p : Mode D) (i : Fin D) {g g' : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) :
    part i (separated A p i g) = separated A p i g' := by
  have hgd : Differentiable ℝ g := fun t => (hg t).differentiableAt
  have hf : Differentiable ℝ (separated A p i g) := by
    unfold separated factor
    fun_prop
  funext x
  apply ((hf x).hasFDerivAt.hasLineDerivAt (coordinateVector D i)).unique
  change HasDerivAt (fun t : ℝ => separated A p i g (x + t • coordinateVector D i)) _ 0
  have he : (fun t : ℝ => separated A p i g (x + t • coordinateVector D i)) =
      fun t => g (x i + t) * ∏ j ∈ Finset.univ.erase i, factor (A j) (p j) (x j) := by
    funext t
    unfold separated
    congr 1
    · simp [coordinateVector]
    · apply Finset.prod_congr rfl
      intro j hj
      have h := Finset.mem_erase.mp hj |>.1
      simp [coordinateVector, h]
  rw [he]
  have H := (hg (x i + 0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add (x i))
  simpa [separated, Function.comp_def] using H.mul_const
    (∏ j ∈ Finset.univ.erase i, factor (A j) (p j) (x j))


lemma part_twice_wave (p : Mode D) (i : Fin D) (x : Space D) :
    part i (part i (wave A p)) x = -((p i : ℝ) * π / A i)^2 * wave A p x := by
  let c := (p i : ℝ) * π / A i
  let b := √(2 / A i)
  let g := fun t => b * (cos (c*t) * c)
  let h := fun t => b * (-sin (c*t) * c * c)
  have d1 (t : ℝ) : HasDerivAt (factor (A i) (p i)) (g t) t := by
    unfold factor
    simpa only [g, mul_one, b, c] using (((hasDerivAt_id' t).const_mul c).sin.const_mul b)
  have d2 (t : ℝ) : HasDerivAt g (h t) t := by
    simpa [g, h] using ((((hasDerivAt_id' t).const_mul c).cos.mul_const c).const_mul b)
  have e : wave A p = separated A p i (factor (A i) (p i)) := by
    funext y
    exact (Finset.mul_prod_erase _ (fun j => factor (A j) (p j) (y j))
      (Finset.mem_univ i)).symm
  rw [e, part_separated p i d1, part_separated p i d2]
  unfold separated h b c factor
  ring

lemma compact_smul_int {f : Space D → ℝ} (hf : Continuous f)
    (hd : Continuous d) (hc : HasCompactSupport d) :
    Integrable (fun x => f x • d x) :=
  (hf.smul hd).integrable_of_hasCompactSupport (hc.smul_left (f := f))

lemma parts {f : Space D → ℝ} (hf : ContDiff ℝ ∞ f) (hd : ContDiff ℝ ∞ d)
    (hc : HasCompactSupport d) (i : Fin D) :
    (∫ x, f x • part i d x) = -∫ x, part i f x • d x :=
  integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (compact_smul_int (smooth_part i hf).continuous hd.continuous hc)
    (compact_smul_int hf.continuous (smooth_part i hd).continuous (hc.fderiv_apply ℝ _))
    (compact_smul_int hf.continuous hd.continuous hc)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hd.differentiable (by simp) x)

lemma coeff_full (hs : tsupport d ⊆ face A) (p : Mode D) :
    coeff A p d = ∫ x, wave A p x • d x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport d from fun h => hx (hs h)), smul_zero]

lemma coeff_lap (hd : ContDiff ℝ ∞ d) (hc : HasCompactSupport d)
    (hs : tsupport d ⊆ face A) (p : Mode D) :
    coeff A p (negLap d) = frequency A p ^ 2 • coeff A p d := by
  have hw : ContDiff ℝ ∞ (wave A p) := smooth_wave p
  rw [coeff_full (lap_support.trans hs), coeff_full hs, lap_eq]
  simp_rw [smul_neg, Finset.smul_sum]
  rw [integral_neg, integral_finsetSum, frequency, Real.sq_sqrt (by positivity),
    Finset.sum_smul, ← Finset.sum_neg_distrib]
  · apply Finset.sum_congr rfl
    intro i _
    rw [parts hw (smooth_part i hd) (hc.fderiv_apply ℝ _) i,
      parts (smooth_part i hw) hd hc i, neg_neg]
    simp_rw [part_twice_wave, mul_smul, neg_smul, integral_neg, neg_neg, integral_smul]
  · intro i _
    exact compact_smul_int hw.continuous (smooth_part i (smooth_part i hd)).continuous
      ((hc.fderiv_apply ℝ _).fderiv_apply ℝ _)

lemma coeff_bound (hD : 1 ≤ D) (hA : ∀ i, 0 < A i) (p : Mode D)
    (hd : MemLp d 2 (measure A)) : ‖coeff A p d‖ ≤ lpNorm d 2 (measure A) := by
  obtain ⟨hw,he⟩ := orthogonality hD A hA p p
  have hn : (∫ x, ‖wave A p x‖ ^ (2:ℝ) ∂measure A) = 1 := by
    simpa [coeff, sq] using he
  unfold coeff
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [norm_smul]
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun x => norm_nonneg (wave A p x)) (ae_of_all _ fun x => norm_nonneg (d x))
    (by norm_num; exact hw.norm : MemLp _ _ (measure A))
    (by norm_num; exact hd.norm)
  rw [hn, Real.one_rpow, one_mul] at H
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hd.aestronglyMeasurable]
  simpa [one_div] using H

lemma frequency_pos (hD : 1 ≤ D) (hA : ∀ i, 0 < A i) (p : Mode D) :
    0 < frequency A p := by
  apply Real.sqrt_pos.mpr
  apply Finset.sum_pos
  · intro i _
    have ha := hA i
    positivity
  · exact ⟨⟨0,hD⟩, Finset.mem_univ _⟩

lemma coeff_iterate (hd : ContDiff ℝ ∞ d) (hc : HasCompactSupport d)
    (hs : tsupport d ⊆ face A) (p : Mode D) (N : ℕ) :
    ContDiff ℝ ∞ (negLap^[N] d) ∧ tsupport (negLap^[N] d) ⊆ tsupport d ∧
    coeff A p (negLap^[N] d) = frequency A p ^ (2 * N) • coeff A p d := by
  induction N with
  | zero => simp [hd]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hc' : HasCompactSupport (negLap^[n] d) :=
      hc.of_isClosed_subset (isClosed_tsupport _) ih.2.1
    refine ⟨smooth_lap ih.1, lap_support.trans ih.2.1, ?_⟩
    rw [coeff_lap ih.1 hc' (ih.2.1.trans hs), ih.2.2, ← mul_smul,
      Nat.mul_succ, pow_add, mul_comm]

theorem decay : Spec.decay := by
  intro D hD A hA 𝕜 _ d hd hc hs p N
  obtain ⟨h,_,e⟩ := coeff_iterate hd hc hs p N
  have H := coeff_bound hD hA p (continuous_mem h.continuous)
  have hp := pow_pos (frequency_pos hD hA p) (2*N)
  rw [e, norm_smul, Real.norm_of_nonneg hp.le] at H
  exact (le_inv_mul_iff₀ hp).mpr H

end FourVolumes.EQ01.FaceBasis
