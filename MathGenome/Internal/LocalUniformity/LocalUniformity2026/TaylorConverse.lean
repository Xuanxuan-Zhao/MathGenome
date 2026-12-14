import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.TaylorConverse
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.ZMod

open MeasureTheory Filter
open scoped BigOperators Topology

namespace LocalUniformity.TaylorConverse

noncomputable section

private theorem phase_norm (t : ℝ) : ‖additivePhase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem phase_add (s t : ℝ) :
    additivePhase (s + t) = additivePhase s * additivePhase t := by
  simp only [additivePhase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_of_twist (τ : ℝ) (n : ℕ) :
    archimedeanTwist τ n = additivePhase (τ / (2 * Real.pi) * Real.log n) := by
  have hp : 2 * Real.pi ≠ 0 := by positivity
  unfold additivePhase archimedeanTwist
  congr 1
  rw [show 2 * Real.pi * (τ / (2 * Real.pi) * Real.log n) = τ * Real.log n by
    field_simp]
  push_cast
  ring

private theorem phase_dist (s t : ℝ) :
    ‖additivePhase s - additivePhase t‖ ≤ 2 * Real.pi * |s - t| := by
  have hs := phase_add (s - t) t
  rw [sub_add_cancel] at hs
  rw [hs, ← sub_one_mul, norm_mul, phase_norm, mul_one]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (s - t))
  rw [mul_comm Complex.I] at h
  simpa only [additivePhase, Real.norm_eq_abs, abs_mul (2 * Real.pi), abs_of_pos
    (show 0 < 2 * Real.pi by positivity)] using h

private theorem phase_taylor (j : ℕ) (hj : 2 ≤ j)
    (C δ X H τ : ℝ) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hH : 0 < H) (hHX : H ≤ X) (hτ : |τ| ≤ C * (X / H) ^ j)
    (x : ℝ) (hx : X ≤ x) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ j - 1 ∧
      ∀ n : ℕ, x ≤ (n : ℝ) → (n : ℝ) ≤ x + δ * H →
        ‖archimedeanTwist τ n - additivePhase (P.eval (n : ℝ))‖ ≤ 2 * C * δ ^ j := by
  have hX : 0 < X := hH.trans_le hHX
  have hx' : 0 < x := hX.trans_le hx
  let U : Polynomial ℝ := (Polynomial.C x - Polynomial.X) * Polynomial.C x⁻¹
  let P : Polynomial ℝ := Polynomial.C (τ / (2 * Real.pi)) *
    (Polynomial.C (Real.log x) -
      ∑ i ∈ Finset.range (j - 1), U ^ (i + 1) * Polynomial.C ((i : ℝ) + 1)⁻¹)
  have hU : U.natDegree ≤ 1 := by
    apply (Polynomial.natDegree_mul_le ..).trans
    simp only [Polynomial.natDegree_C, add_zero]
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  refine ⟨P, ?_, fun n hn hn' => ?_⟩
  · apply (Polynomial.natDegree_mul_le ..).trans
    simp only [Polynomial.natDegree_C, zero_add]
    apply (Polynomial.natDegree_sub_le _ _).trans
    refine max_le (by simp) (Polynomial.natDegree_sum_le_of_forall_le _ _ ?_)
    intro i hi
    apply (Polynomial.natDegree_mul_le ..).trans
    simp only [Polynomial.natDegree_C, add_zero, Polynomial.natDegree_pow]
    have hi' := Finset.mem_range.mp hi
    simpa using (Nat.mul_le_mul_left (i + 1) hU).trans (show (i + 1) * 1 ≤ j - 1 by omega)
  let u : ℝ := (x - (n : ℝ)) / x
  have hu : |u| ≤ δ * (H / X) := by
    rw [abs_div, abs_of_pos hx', abs_of_nonpos (sub_nonpos.mpr hn)]
    apply (div_le_div_of_nonneg_right (show -(x - (n : ℝ)) ≤ δ * H by linarith) hx'.le).trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hH.le hX hx) hδ
  have hu' : |u| ≤ 1 / 2 := hu.trans
    ((mul_le_of_le_one_right hδ ((div_le_one hX).mpr hHX)).trans hδ')
  have hlog := Real.abs_log_sub_add_sum_range_le (show |u| < 1 by linarith) (j - 1)
  rw [show j - 1 + 1 = j by omega] at hlog
  have hnx : (n : ℝ) = x * (1 - u) := by dsimp [u]; field_simp; ring
  have hlog' : Real.log (n : ℝ) = Real.log x + Real.log (1 - u) := by
    rw [hnx, Real.log_mul hx'.ne' (by linarith [le_abs_self u])]
  have hEval : P.eval (n : ℝ) = τ / (2 * Real.pi) *
      (Real.log x - ∑ i ∈ Finset.range (j - 1), u ^ (i + 1) / (i + 1)) := by
    simp [P, U, u, Polynomial.eval_finsetSum, div_eq_mul_inv]
  rw [phase_of_twist, hEval]
  apply (phase_dist ..).trans
  have hp : 0 < 2 * Real.pi := by positivity
  rw [hlog']
  rw [show τ / (2 * Real.pi) * (Real.log x + Real.log (1 - u)) -
      τ / (2 * Real.pi) * (Real.log x - ∑ i ∈ Finset.range (j - 1), u ^ (i + 1) / (i + 1)) =
      τ / (2 * Real.pi) *
        ((∑ i ∈ Finset.range (j - 1), u ^ (i + 1) / (i + 1)) + Real.log (1 - u)) by ring,
    abs_mul, abs_div, abs_of_pos hp, ← mul_assoc, show 2 * Real.pi * (|τ| / (2 * Real.pi)) = |τ| by field_simp]
  have hrem : |(∑ i ∈ Finset.range (j - 1), u ^ (i + 1) / (i + 1)) + Real.log (1 - u)| ≤
      2 * (δ * (H / X)) ^ j := by
    apply hlog.trans
    rw [div_le_iff₀ (by linarith)]
    have ha := pow_le_pow_left₀ (abs_nonneg u) hu j
    have hb := pow_nonneg (mul_nonneg hδ (div_nonneg hH.le hX.le)) j
    nlinarith [mul_nonneg hb (show 0 ≤ 1 - 2 * |u| by linarith)]
  calc
    _ ≤ (C * (X / H) ^ j) * (2 * (δ * (H / X)) ^ j) :=
      mul_le_mul hτ hrem (abs_nonneg _) (mul_nonneg hC (pow_nonneg (by positivity) _))
    _ = 2 * C * δ ^ j := by rw [mul_pow, div_pow, div_pow]; field_simp

private theorem window_mem {a L : ℝ} {n : ℤ} :
    n ∈ (ShortInterval.mk a L).integers ↔ a < (n : ℝ) ∧ (n : ℝ) ≤ a + L :=
  ⟨fun h => ⟨Int.floor_lt.mp (Finset.mem_Ioc.mp h).1,
    Int.le_floor.mp (Finset.mem_Ioc.mp h).2⟩,
   fun h => Finset.mem_Ioc.mpr ⟨Int.floor_lt.mpr h.1, Int.le_floor.mpr h.2⟩⟩

private theorem window_card {a L : ℝ} (hL : 0 ≤ L) :
    ((ShortInterval.mk a L).integers.card : ℝ) ≤ L + 1 := by
  have h := Int.card_Ioc_of_le _ _ (Int.floor_mono (show a ≤ a + L by linarith))
  change (((Finset.Ioc ⌊a⌋ ⌊a + L⌋).card : ℕ) : ℝ) ≤ L + 1
  have hc := congrArg (fun z : ℤ => (z : ℝ)) h
  push_cast at hc
  linarith [Int.floor_le (a + L), Int.lt_floor_add_one a]

private theorem seq_norm {f : ArithmeticSequence} (hf : OneBounded f) (n : ℤ) :
    ‖zeroExtend f n‖ ≤ 1 := by
  unfold zeroExtend
  split_ifs with hn
  · exact hf _ (Int.pos_iff_toNat_pos.mp hn)
  · simp

private theorem char_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖conjugate (characterSequence χ n)‖ ≤ 1 := by
  simpa [conjugate, characterSequence] using χ.norm_le_one (n : ZMod q)

private theorem twist_norm (τ : ℝ) (n : ℕ) : ‖archimedeanTwist τ n‖ = 1 := by
  rw [phase_of_twist, phase_norm]

private def tent (δ u : ℝ) : ℝ := max 0 (δ / 2 - |u - δ / 2|)

private theorem tent_continuous (δ : ℝ) : Continuous (tent δ) := by
  unfold tent
  fun_prop

private theorem tent_nonneg (δ u : ℝ) : 0 ≤ tent δ u := le_max_left _ _

private theorem tent_le {δ : ℝ} (hδ : 0 ≤ δ) (u : ℝ) : tent δ u ≤ δ / 2 :=
  max_le (by positivity) (by linarith [abs_nonneg (u - δ / 2)])

private theorem tent_zero {δ u : ℝ} (hu : u ≤ 0 ∨ δ ≤ u) : tent δ u = 0 := by
  apply max_eq_left
  rcases hu with hu | hu
  · linarith [neg_le_abs (u - δ / 2)]
  · linarith [le_abs_self (u - δ / 2)]

private theorem tent_fourier (δ ε : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hε : 0 < ε) :
    ∃ (s : Finset ℤ) (a : ℤ → ℂ), ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      ‖(tent δ u : ℂ) - ∑ k ∈ s, a k * additivePhase ((k : ℝ) * u / 2)‖ ≤ ε := by
  let _ : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  let F : C(AddCircle (2 : ℝ), ℂ) :=
    ⟨fun z => (max 0 (δ / 2 - ‖z - ((δ / 2 : ℝ) : AddCircle (2 : ℝ))‖) : ℝ), by
      fun_prop⟩
  have hc : F ∈ closure (↑(Submodule.span ℂ (Set.range (@fourier (2 : ℝ)))) :
      Set C(AddCircle (2 : ℝ), ℂ)) := by
    change F ∈ (Submodule.span ℂ (Set.range (@fourier (2 : ℝ)))).topologicalClosure
    rw [span_fourier_closure_eq_top]
    trivial
  obtain ⟨G, hG, hd⟩ := Metric.mem_closure_iff.mp hc ε hε
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hG
  refine ⟨a.support, a, fun u hu hu' => ?_⟩
  have hFu : F (u : AddCircle (2 : ℝ)) = (tent δ u : ℂ) := by
    change (↑(max 0 (δ / 2 - ‖(u : AddCircle (2 : ℝ)) -
      ↑(δ / 2)‖)) : ℂ) = _
    rw [← QuotientAddGroup.mk_sub, (AddCircle.norm_coe_eq_abs_iff 2 (by norm_num)).mpr
      (by rw [abs_le]; constructor <;> linarith)]
    rfl
  have hGu : G (u : AddCircle (2 : ℝ)) =
      ∑ k ∈ a.support, a k * additivePhase ((k : ℝ) * u / 2) := by
    rw [← ha]
    unfold Finsupp.sum
    rw [ContinuousMap.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [ContinuousMap.smul_apply, smul_eq_mul, fourier_coe_apply]
    congr 1
    unfold additivePhase
    congr 1
    push_cast
    ring
  rw [← hFu, ← hGu]
  exact (ContinuousMap.norm_coe_le_norm (F - G) _).trans
    (by simpa [dist_eq_norm] using hd.le)

open scoped ZMod in
private theorem char_fourier {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ a : ZMod q → ℂ, (∀ k, ‖a k‖ ≤ 1) ∧
      ∀ n : ℕ, conjugate (characterSequence χ n) =
        ∑ k : ZMod q, a k * additivePhase ((k.val : ℝ) / (q : ℝ) * n) := by
  let b : ZMod q → ℂ := fun k => conjugate (χ k)
  let a : ZMod q → ℂ := fun k => (q : ℂ)⁻¹ * ZMod.dft b k
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  refine ⟨a, fun k => ?_, fun n => ?_⟩
  · rw [show a k = _ by rfl, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div, div_le_one hq]
    rw [ZMod.dft_apply]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : ZMod q, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [smul_eq_mul, norm_mul]
        simpa [ZMod.stdAddChar_apply, b, conjugate] using χ.norm_le_one i
      _ = q := by simp
  · change b (n : ZMod q) = _
    rw [← congrFun (ZMod.dft.symm_apply_apply b) (n : ZMod q), ZMod.invDFT_apply]
    simp only [smul_eq_mul, Finset.mul_sum, a]
    apply Finset.sum_congr rfl
    intro k _
    have he : ZMod.stdAddChar (k * (n : ZMod q)) =
        additivePhase ((k.val : ℝ) / (q : ℝ) * n) := by
      calc
        _ = ZMod.stdAddChar (((k.val * n : ℕ) : ℤ) : ZMod q) := by
          simp [Nat.cast_mul]
        _ = _ := by
          rw [ZMod.stdAddChar_coe]
          unfold additivePhase
          congr 1
          push_cast
          ring
    rw [he]
    ring

private theorem local_sup_bound (j : ℕ) (f : ArithmeticSequence) (hf : OneBounded f)
    (x H : ℝ) (P : Polynomial ℝ) (hP : P.natDegree ≤ j - 1) :
    ‖∑ n ∈ (ShortInterval.mk x H).integers, zeroExtend f n * additivePhase (P.eval (n : ℝ))‖ ≤
      CircleSpec.localPolynomialCorrelation j f x H := by
  unfold CircleSpec.localPolynomialCorrelation
  refine le_ciSup (f := fun Q : {Q : Polynomial ℝ // Q.natDegree ≤ j - 1} =>
    ‖∑ n ∈ (ShortInterval.mk x H).integers,
      zeroExtend f n * additivePhase (Q.val.eval (n : ℝ))‖) ?_ ⟨P, hP⟩
  refine ⟨((ShortInterval.mk x H).integers.card : ℝ), ?_⟩
  rintro _ ⟨Q, rfl⟩
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ (ShortInterval.mk x H).integers, (1 : ℝ) :=
      Finset.sum_le_sum fun n _ => by simpa [norm_mul, phase_norm] using seq_norm hf n
    _ = _ := by simp

private theorem local_sup_nonneg (j : ℕ) (f : ArithmeticSequence) (x H : ℝ) :
    0 ≤ CircleSpec.localPolynomialCorrelation j f x H :=
  Real.iSup_nonneg (fun _ => norm_nonneg _)

private theorem linear_phase_sum_le (j : ℕ) (hj : 2 ≤ j) (f : ArithmeticSequence)
    (hf : OneBounded f) (x H : ℝ) (P : Polynomial ℝ) (hP : P.natDegree ≤ j - 1)
    (a b : ℝ) :
    ‖∑ n ∈ (ShortInterval.mk x H).integers, zeroExtend f n *
      additivePhase (P.eval (n : ℝ) + (a * (n : ℝ) + b))‖ ≤
        CircleSpec.localPolynomialCorrelation j f x H := by
  let R := P + (Polynomial.C a * Polynomial.X + Polynomial.C b)
  have hR : R.natDegree ≤ j - 1 := by
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le hP
    apply (Polynomial.natDegree_add_le _ _).trans
    have hd := @Polynomial.natDegree_mul_le ℝ _ (Polynomial.C a) Polynomial.X
    simp only [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add] at hd
    simp only [Polynomial.natDegree_C, Nat.max_zero]
    exact hd.trans (by omega)
  simpa [R] using local_sup_bound j f hf x H R hR

private def tentMass (δ : ℝ) : ℝ := ∫ u in (0 : ℝ)..δ, tent δ u

private theorem tentMass_lower {δ : ℝ} (hδ : 0 < δ) :
    δ ^ 2 / 8 ≤ tentMass δ := by
  have hab : δ / 4 ≤ 3 * δ / 4 := by linarith
  have hi := (tent_continuous δ).intervalIntegrable (μ := volume)
  have h₁ : (∫ u in δ / 4..3 * δ / 4, (δ / 4 : ℝ)) ≤
      ∫ u in δ / 4..3 * δ / 4, tent δ u := by
    apply intervalIntegral.integral_mono_on hab intervalIntegrable_const (hi _ _)
    intro u hu
    apply le_trans _ (le_max_right _ _)
    have hu' : |u - δ / 2| ≤ δ / 4 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    linarith
  have h₂ : (∫ u in δ / 4..3 * δ / 4, tent δ u) ≤ tentMass δ := by
    apply intervalIntegral.integral_mono_interval (by positivity) hab (by linarith)
      (Eventually.of_forall (tent_nonneg δ)) (hi _ _)
  apply le_trans _ (h₁.trans h₂)
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring_nf
  exact le_rfl

private def translatedTent (δ H t x : ℝ) : ℝ := tent δ ((t - x) / H)

private theorem translatedTent_cont (δ H t : ℝ) : Continuous (translatedTent δ H t) :=
  (tent_continuous δ).comp (by fun_prop)

private theorem translatedTent_zero {δ H t x : ℝ} (hH : 0 < H)
    (hx : x ≤ t - δ * H ∨ t ≤ x) : translatedTent δ H t x = 0 := by
  apply tent_zero
  rcases hx with hx | hx
  · right
    exact (le_div_iff₀ hH).mpr (by linarith)
  · left
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hH.le

private theorem translatedTent_integrable {δ H t : ℝ} (hH : 0 < H) :
    Integrable (translatedTent δ H t) := by
  apply (translatedTent_cont δ H t).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := t - δ * H) (b := t))
  intro x hx
  by_contra hn
  exact hx (translatedTent_zero hH (by
    rcases not_and_or.mp hn with h | h
    · exact Or.inl (le_of_lt (lt_of_not_ge h))
    · exact Or.inr (le_of_lt (lt_of_not_ge h))))

private theorem translatedTent_integral {δ H t : ℝ} (hδ : 0 ≤ δ) (hH : 0 < H) :
    ∫ x, translatedTent δ H t x = H * tentMass δ := by
  have hle : t - δ * H ≤ t := by nlinarith
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (t - δ * H) t)
    (f := translatedTent δ H t) (fun x hx => translatedTent_zero hH (by
      rcases not_and_or.mp hx with h | h
      · exact Or.inl (le_of_not_gt h)
      · exact Or.inr (le_of_lt (lt_of_not_ge h)))),
    ← intervalIntegral.integral_of_le hle]
  simp only [translatedTent, sub_div]
  rw [intervalIntegral.integral_comp_sub_div _ hH.ne',
    sub_self, show t / H - (t - δ * H) / H = δ by field_simp; ring]
  rfl

private theorem integrate_window (b : ℤ → ℂ) (hb : ∀ n, ‖b n‖ ≤ 1)
    {δ X H : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hH : 0 < H) (hHX : H ≤ X) :
    ∃ W : ℝ → ℂ, IntegrableOn W (Set.Icc X (2 * X)) ∧
      (∀ x ∈ Set.Icc X (2 * X), W x = ∑ n ∈ (ShortInterval.mk x H).integers,
        (translatedTent δ H n x : ℂ) * b n) ∧
      ‖(∫ x in Set.Icc X (2 * X), W x) -
        (↑(H * tentMass δ) : ℂ) * ∑ n ∈ (ShortInterval.mk X X).integers, b n‖ ≤
          (2 * (δ * H + 1)) * (H * tentMass δ) := by
  have hX : 0 < X := hH.trans_le hHX
  let s := (ShortInterval.mk X (X + δ * H)).integers
  let s₀ := (ShortInterval.mk X X).integers
  let left := (ShortInterval.mk X (δ * H)).integers
  let right := (ShortInterval.mk (2 * X) (δ * H)).integers
  let W (x : ℝ) := ∑ n ∈ s, (translatedTent δ H n x : ℂ) * b n
  have hcont (n : ℤ) : Continuous fun x => (translatedTent δ H n x : ℂ) * b n :=
    (Complex.continuous_ofReal.comp (translatedTent_cont δ H n)).mul continuous_const
  have hI (n : ℤ) : IntegrableOn (fun x => (translatedTent δ H n x : ℂ) * b n)
      (Set.Icc X (2 * X)) := (hcont n).continuousOn.integrableOn_compact isCompact_Icc
  refine ⟨W, integrable_finsetSum s (fun n _ => hI n), ?_, ?_⟩
  · intro x hx
    unfold W
    have hz (n : ℤ) (hn₀ : n ∈ s) (hn : n ∉ (ShortInterval.mk x H).integers) :
        (translatedTent δ H n x : ℂ) * b n = 0 := by
      have hm : ¬ (x < (n : ℝ) ∧ (n : ℝ) ≤ x + H) := fun h => hn (window_mem.mpr h)
      have hz' : x ≤ (n : ℝ) - δ * H ∨ (n : ℝ) ≤ x := by
        rcases not_and_or.mp hm with h | h
        · exact Or.inr (le_of_not_gt h)
        · exact Or.inl (by linarith [mul_le_of_le_one_left hH.le hδ', lt_of_not_ge h])
      simp [translatedTent_zero hH hz']
    have hz' (n : ℤ) (hn : n ∈ (ShortInterval.mk x H).integers) (hn₀ : n ∉ s) :
        (translatedTent δ H n x : ℂ) * b n = 0 := by
      have hm := window_mem.mp hn
      have hlarge : X + (X + δ * H) < (n : ℝ) :=
        lt_of_not_ge (fun h => hn₀ (window_mem.mpr ⟨hx.1.trans_lt hm.1, h⟩))
      have hzero : translatedTent δ H (n : ℝ) x = 0 :=
        translatedTent_zero hH (Or.inl (by linarith [hx.2]))
      simp [hzero]
    exact Finset.sum_bij_ne_zero (fun n hn _ => n)
      (fun n hn hz₀ => not_not.mp (fun h => hz₀ (hz n hn h)))
      (fun _ _ _ _ _ _ h => h)
      (fun n hn hz₀ => ⟨n, not_not.mp (fun h => hz₀ (hz' n hn h)), hz₀, rfl⟩)
      (fun _ _ _ => rfl)
  · let M := H * tentMass δ
    let m (n : ℤ) := ∫ x in Set.Icc X (2 * X), translatedTent δ H n x
    have hm (n : ℤ) : 0 ≤ m n ∧ m n ≤ M :=
      ⟨integral_nonneg (fun _ => tent_nonneg _ _), by
        dsimp only [m, M]
        rw [← translatedTent_integral hδ.le hH (t := (n : ℝ))]
        exact setIntegral_le_integral (translatedTent_integrable hH)
          (Eventually.of_forall (fun _ => tent_nonneg _ _))⟩
    have hmass : 0 ≤ M := (hm 0).1.trans (hm 0).2
    have hmain (n : ℤ) (hn : X + δ * H ≤ (n : ℝ)) (hn' : (n : ℝ) ≤ 2 * X) :
        m n = M := by
      dsimp only [m, M]
      rw [← translatedTent_integral hδ.le hH (t := (n : ℝ))]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      apply translatedTent_zero hH
      rcases not_and_or.mp hx with h | h
      · exact Or.inl (by linarith [lt_of_not_ge h])
      · exact Or.inr (hn'.trans (le_of_lt (lt_of_not_ge h)))
    have hsub : s₀ ⊆ s := by
      intro n hn
      have hn' := window_mem.mp hn
      exact window_mem.mpr ⟨hn'.1, by linarith [mul_nonneg hδ.le hH.le, hn'.2]⟩
    have hi : (∫ x in Set.Icc X (2 * X), W x) = ∑ n ∈ s, (m n : ℂ) * b n := by
      unfold W
      rw [integral_finsetSum s (fun n _ => hI n)]
      apply Finset.sum_congr rfl
      intro n _
      rw [integral_mul_const]
      congr 1
      exact integral_ofReal (𝕜 := ℂ) (f := translatedTent δ H n)
    have hi' : (M : ℂ) * ∑ n ∈ s₀, b n =
        ∑ n ∈ s, ((if n ∈ s₀ then M else 0 : ℝ) : ℂ) * b n := by
      rw [Finset.mul_sum]
      calc
        _ = ∑ n ∈ s₀, ((if n ∈ s₀ then M else 0 : ℝ) : ℂ) * b n := by
          exact Finset.sum_congr rfl (fun n hn => by simp [hn])
        _ = _ := Finset.sum_subset hsub (fun n _ hn => by simp [hn])
    change ‖_ - (M : ℂ) * ∑ n ∈ s₀, b n‖ ≤ _
    rw [hi, hi', ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    have hsmall (n : ℤ) : ‖(m n : ℂ) * b n -
          ((if n ∈ s₀ then M else 0 : ℝ) : ℂ) * b n‖ ≤ M := by
      rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real]
      apply (mul_le_mul_of_nonneg_left (hb n) (abs_nonneg _)).trans
      rw [mul_one, abs_le]
      have h := hm n
      split_ifs <;> constructor <;> linarith
    have hzero (n : ℤ) (hn : n ∈ s) (hn' : n ∉ left ∪ right) :
        (m n : ℂ) * b n - ((if n ∈ s₀ then M else 0 : ℝ) : ℂ) * b n = 0 := by
      have hs := window_mem.mp hn
      have hl : n ∉ left := fun h => hn' (Finset.mem_union_left _ h)
      have hr : n ∉ right := fun h => hn' (Finset.mem_union_right _ h)
      have h₁ : X + δ * H < (n : ℝ) :=
        lt_of_not_ge (fun h => hl (window_mem.mpr ⟨hs.1, h⟩))
      have h₂ : (n : ℝ) ≤ 2 * X := le_of_not_gt
        (fun h => hr (window_mem.mpr ⟨h, by linarith [hs.2]⟩))
      have hn₀ : n ∈ s₀ := window_mem.mpr ⟨hs.1, by linarith⟩
      simp [hmain n h₁.le h₂, hn₀]
    calc
      _ ≤ ∑ n ∈ s, if n ∈ left ∪ right then M else 0 := by
        apply Finset.sum_le_sum
        intro n hn
        by_cases hside : n ∈ left ∪ right
        · simpa only [ite_eq_left hside] using hsmall n
        · rw [ite_eq_right hside, hzero n hn hside, norm_zero]
      _ = ((s ∩ (left ∪ right)).card : ℝ) * M := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
        simp [nsmul_eq_mul]
      _ ≤ (2 * (δ * H + 1)) * M := by
        apply mul_le_mul_of_nonneg_right _ hmass
        have hcount := (Finset.card_le_card (Finset.inter_subset_right (s₁ := s)
          (s₂ := left ∪ right))).trans (Finset.card_union_le left right)
        have hcount' : ((s ∩ (left ∪ right)).card : ℝ) ≤ (left.card : ℝ) + right.card := by
          exact_mod_cast hcount
        linarith [window_card (a := X) (mul_nonneg hδ.le hH.le),
          window_card (a := 2 * X) (mul_nonneg hδ.le hH.le)]

private theorem weighted_window_bound
    (j : ℕ) (hj : 2 ≤ j) (f : ArithmeticSequence) (hf : OneBounded f)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (C δ X H τ x ε : ℝ)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hH : 1 ≤ H) (hHX : H ≤ X) (hτ : |τ| ≤ C * (X / H) ^ j)
    (hx : X ≤ x) (hε : 0 ≤ ε) (s : Finset ℤ) (a : ℤ → ℂ)
    (ha : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      ‖(tent δ u : ℂ) - ∑ k ∈ s, a k * additivePhase ((k : ℝ) * u / 2)‖ ≤ ε) :
    ‖∑ n ∈ (ShortInterval.mk x H).integers, (translatedTent δ H n x : ℂ) *
      (zeroExtend f n * conjugate (characterSequence χ n.toNat) * archimedeanTwist τ n.toNat)‖ ≤
      (∑ k ∈ s, ‖a k‖) * (q : ℝ) * CircleSpec.localPolynomialCorrelation j f x H +
        (C * δ ^ (j + 1) + ε) * (H + 1) := by
  have hH' : 0 < H := by linarith
  obtain ⟨P, hP, hphase⟩ := phase_taylor j hj C δ X H τ hC hδ hδ' hH' hHX hτ x hx
  obtain ⟨d, hd, hchar⟩ := char_fourier χ
  let w := (ShortInterval.mk x H).integers
  let u (n : ℤ) := ((n : ℝ) - x) / H
  let A (n : ℤ) := ∑ k ∈ s, a k * additivePhase ((k : ℝ) * u n / 2)
  let E (n : ℤ) := additivePhase (P.eval (n : ℝ))
  let g (n : ℤ) := zeroExtend f n * conjugate (characterSequence χ n.toNat)
  let S := ∑ n ∈ w, A n * (g n * E n)
  let T := ∑ n ∈ w, (translatedTent δ H n x : ℂ) * (g n * archimedeanTwist τ n.toNat)
  have hnat (n : ℤ) (hn : n ∈ w) : (n.toNat : ℝ) = (n : ℝ) := by
    have hpos : 0 < (n : ℝ) := hH'.trans_le (hHX.trans hx) |>.trans (window_mem.mp hn).1
    exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast hpos.le)
  have hE :
      ‖T - S‖ ≤ (C * δ ^ (j + 1) + ε) * (H + 1) := by
    dsimp only [T, S]
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ w, (C * δ ^ (j + 1) + ε) := by
        apply Finset.sum_le_sum
        intro n hn
        let K : ℂ := translatedTent δ H n x
        let L := archimedeanTwist τ n.toNat
        have hgn : ‖g n‖ ≤ 1 := by
          rw [show g n = _ by rfl, norm_mul]
          exact (mul_le_mul (seq_norm hf n) (char_norm χ _) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul 1)
        have hmid : ‖K * (L - E n)‖ ≤ C * δ ^ (j + 1) := by
          by_cases hn' : (n : ℝ) ≤ x + δ * H
          · rw [norm_mul]
            have hp := hphase n.toNat (by rw [hnat n hn]; exact (window_mem.mp hn).1.le)
              (by rwa [hnat n hn])
            have hK : ‖K‖ ≤ δ / 2 := by
              change ‖(tent δ (u n) : ℂ)‖ ≤ _
              rw [Complex.norm_real, Real.norm_of_nonneg (tent_nonneg _ _)]
              exact tent_le hδ _
            exact (mul_le_mul hK (by simpa only [L, E, hnat n hn] using hp)
              (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_succ]; ring)
          · have hk : K = 0 := by
              have hz := translatedTent_zero hH' (δ := δ) (t := (n : ℝ)) (x := x)
                (Or.inl (by linarith [lt_of_not_ge hn']))
              simp [K, hz]
            rw [hk, zero_mul, norm_zero]
            positivity
        have hu : 0 ≤ u n ∧ u n ≤ 1 := by
          have hh := window_mem.mp hn
          exact ⟨div_nonneg (by linarith [hh.1]) hH'.le,
            (div_le_iff₀ hH').mpr (by linarith [hh.2])⟩
        have hK : ‖K - A n‖ ≤ ε := ha (u n) hu.1 hu.2
        change ‖K * (g n * L) - A n * (g n * E n)‖ ≤ _
        rw [show K * (g n * L) - A n * (g n * E n) =
            g n * (K * (L - E n) + (K - A n) * E n) by ring, norm_mul]
        apply (mul_le_mul_of_nonneg_right hgn (norm_nonneg _)).trans
        rw [one_mul]
        apply (norm_add_le _ _).trans
        rw [norm_mul (K - A n), show ‖E n‖ = 1 from phase_norm _, mul_one]
        exact add_le_add hmid hK
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm (C * δ ^ (j + 1) + ε)]
        exact mul_le_mul_of_nonneg_right (window_card hH'.le) (by positivity)
  have hS :
      S = ∑ k ∈ s, ∑ r : ZMod q, (a k * d r) *
        ∑ n ∈ w, zeroExtend f n * additivePhase
          (P.eval (n : ℝ) + (((k : ℝ) / (2 * H) + (r.val : ℝ) / q) * n -
              (k : ℝ) * x / (2 * H))) := by
    dsimp only [S, A, g]
    simp_rw [hchar, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro n hn
    have hp : P.eval (n : ℝ) + (((k : ℝ) / (2 * H) + (r.val : ℝ) / q) * n -
        (k : ℝ) * x / (2 * H)) =
        ((k : ℝ) * u n / 2) + (((r.val : ℝ) / q) * (n : ℝ) + P.eval (n : ℝ)) := by
      dsimp only [u]
      ring
    rw [hp, phase_add, phase_add]
    simp only [E, hnat n hn]
    ring
  have hS' : ‖S‖ ≤ (∑ k ∈ s, ‖a k‖) * (q : ℝ) *
      CircleSpec.localPolynomialCorrelation j f x H := by
    rw [hS, Finset.sum_mul, Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro k _
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : ZMod q, ‖a k‖ * CircleSpec.localPolynomialCorrelation j f x H := by
        apply Finset.sum_le_sum
        intro r _
        rw [norm_mul, norm_mul, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply (mul_le_mul_of_nonneg_right (hd r) (norm_nonneg _)).trans
        rw [one_mul]
        simpa only [sub_eq_add_neg] using
          linear_phase_sum_le j hj f hf x H P hP
            ((k : ℝ) / (2 * H) + (r.val : ℝ) / q) (-((k : ℝ) * x / (2 * H)))
      _ = _ := by simp [mul_assoc, mul_comm]
  change ‖T‖ ≤ _
  exact (norm_le_norm_sub_add T S).trans (by linarith)

theorem taylorConverse : TaylorConverseSpec.taylorConverseStatement := by
  intro j hj c C Q hc hC hQ
  have hC' : 0 < C := by linarith
  let δ : ℝ := min (1 / 2) (c / (512 * C))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ' : δ ≤ 1 / 2 := min_le_left _ _
  have hδC : δ * C ≤ c / 512 := by
    have h := (le_div_iff₀ (show 0 < 512 * C by positivity)).mp (min_le_right (1 / 2) (c / (512 * C)))
    linarith
  have hδc : δ ≤ c / 512 := (le_mul_of_one_le_right hδ.le hC).trans hδC
  let ε := c * δ ^ 2 / 512
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨s, a, ha⟩ := tent_fourier δ ε hδ.le (by linarith) hε
  let B := 1 + (∑ k ∈ s, ‖a k‖) * Q
  have hsum : 0 ≤ ∑ k ∈ s, ‖a k‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hB : 0 < B := by
    dsimp only [B]
    linarith [mul_nonneg hsum (show 0 ≤ Q by linarith)]
  let H₀ := max 1 (16 / c)
  refine ⟨c * δ ^ 2 / (32 * B), H₀, by positivity, le_max_left _ _, ?_⟩
  intro X H hHH hHX f hf q inst hq χ τ hτ hlong
  have hH : 1 ≤ H := (le_max_left (1 : ℝ) (16 / c)).trans hHH
  have hH' : 0 < H := by linarith
  have hX : 0 < X := hH'.trans_le hHX
  have hct : 16 ≤ H * c := (div_le_iff₀ hc).mp ((le_max_right (1 : ℝ) (16 / c)).trans hHH)
  let b (n : ℤ) := zeroExtend f n * conjugate (characterSequence χ n.toNat) *
    archimedeanTwist (-τ) n.toNat
  have hb (n : ℤ) : ‖b n‖ ≤ 1 := by
    simp only [b, norm_mul, twist_norm, mul_one]
    exact (mul_le_mul (seq_norm hf n) (char_norm χ _) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  obtain ⟨W, hWI, hW, hboundary⟩ := integrate_window b hb hδ (by linarith) hH' hHX
  let M := H * tentMass δ
  have hmass := tentMass_lower hδ
  have hM : 0 ≤ M := mul_nonneg hH'.le (by linarith [sq_nonneg δ])
  have hstrip : 2 * (δ * H + 1) ≤ c * X / 2 := by
    have h₁ := mul_le_mul_of_nonneg_right hδc hH'.le
    have h₂ := mul_le_mul_of_nonneg_left hHX hc.le
    linarith
  have hlower : c * δ ^ 2 / 16 * (X * H) ≤ ‖∫ x in Set.Icc X (2 * X), W x‖ := by
    let Z := ∫ x in Set.Icc X (2 * X), W x
    let L := ∑ n ∈ (ShortInterval.mk X X).integers, b n
    have hmain : M * (c * X) ≤ ‖(M : ℂ) * L‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hM]
      exact mul_le_mul_of_nonneg_left hlong hM
    have hdiff : ‖Z - (M : ℂ) * L‖ ≤ (c * X / 2) * M :=
      hboundary.trans (mul_le_mul_of_nonneg_right hstrip hM)
    have htri := norm_le_norm_sub_add ((M : ℂ) * L) Z
    rw [norm_sub_rev] at htri
    have hm' : (δ ^ 2 / 8) * H ≤ M := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hmass hH'.le
    have hmul := mul_le_mul_of_nonneg_right hm' (show 0 ≤ c * X / 2 by positivity)
    change _ ≤ ‖Z‖
    linarith only [hmain, hdiff, htri, hmul]
  have hj' : 3 ≤ j + 1 := by omega
  have hpow : δ ^ (j + 1) ≤ δ ^ 3 := pow_le_pow_of_le_one hδ.le (by linarith) hj'
  have herr : (C * δ ^ (j + 1) + ε) * (H + 1) ≤ (c * δ ^ 2 / 128) * H := by
    have hs₁ : C * δ ^ (j + 1) ≤ c * δ ^ 2 / 512 := by
      apply (mul_le_mul_of_nonneg_left hpow hC'.le).trans
      calc
        _ = (δ * C) * δ ^ 2 := by ring
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hδC (sq_nonneg δ)]
    calc
      _ ≤ (c * δ ^ 2 / 256) * (H + 1) :=
        mul_le_mul_of_nonneg_right (by dsimp [ε]; linarith) (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_left (show H + 1 ≤ 2 * H by linarith)
        (show 0 ≤ c * δ ^ 2 / 256 by positivity)).trans_eq (by ring)
  let F := fun x => CircleSpec.localPolynomialCorrelation j f x H
  obtain ⟨_, _, _, _, hI⟩ := Circle.polynomialCircle j hj
  have hFI : IntegrableOn F (Set.Icc X (2 * X)) := ((hI f).2.2 X H hH' hHX).1
  have hconst : IntegrableOn (fun _ : ℝ => c * δ ^ 2 / 128 * H) (Set.Icc X (2 * X)) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hup : ‖∫ x in Set.Icc X (2 * X), W x‖ ≤
      B * (∫ x in Set.Icc X (2 * X), F x) + c * δ ^ 2 / 128 * (X * H) := by
    apply (norm_integral_le_integral_norm W).trans
    calc
      _ ≤ ∫ x in Set.Icc X (2 * X), (B * F x + c * δ ^ 2 / 128 * H) := by
        apply setIntegral_mono_on hWI.norm ((hFI.const_mul B).add hconst) measurableSet_Icc
        intro x hx
        rw [hW x hx]
        have hw := weighted_window_bound j hj f hf χ C δ X H (-τ) x ε hC'.le hδ.le hδ'
          hH hHX (by simpa only [abs_neg] using hτ) hx.1 hε.le s a ha
        apply hw.trans
        apply add_le_add _ herr
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hq hsum).trans (by dsimp [B]; linarith))
          (local_sup_nonneg j f x H)
      _ = _ := by
        rw [integral_add (hFI.const_mul B) hconst, integral_const_mul, setIntegral_const]
        rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        rw [smul_eq_mul]
        ring
  have hbnd : c * δ ^ 2 / 32 * (X * H) ≤
      B * (∫ x in Set.Icc X (2 * X), F x) := by
    linarith only [hlower, hup, show 0 ≤ c * δ ^ 2 * (X * H) by positivity]
  have hB' : 0 < 32 * B := by positivity
  have hXH : 0 < X * H := by positivity
  unfold CircleSpec.polynomialCorrelation
  change _ ≤ (1 / (X * H)) * ∫ x in Set.Icc X (2 * X), F x
  rw [one_div, inv_mul_eq_div, div_le_div_iff₀ hB' hXH]
  linarith only [hbnd]

end

end LocalUniformity.TaylorConverse
