import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.FarTwists
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ModelData
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Ordinary
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Separate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rough
namespace LocalUniformity.FarTwists

open Filter Set RoughSpec ModelSpec
open scoped Topology

noncomputable section

private def window (X : ℝ) : ℝ := modelLog X ^ (1 / 50 : ℝ)

private def meanError (X : ℝ) : ℝ :=
  1 / window X + (Real.log (modelCutoff X) + Real.log (modelLog X)) / modelLog X

private theorem log_atTop : Tendsto modelLog atTop atTop := Real.tendsto_log_atTop

private theorem logLog_atTop : Tendsto modelLogLog atTop atTop := log_atTop.comp log_atTop

private theorem window_ge_one {X : ℝ} (hL : 1 ≤ modelLog X) : 1 ≤ window X :=
  Real.one_le_rpow hL (by norm_num)

private theorem window_le_half {X : ℝ}
    (hL : 1 ≤ modelLog X) (hP : 2 ≤ modelLog X ^ (49 / 50 : ℝ)) :
    window X ≤ modelLog X / 2 := by
  have hT : 0 < window X := Real.rpow_pos_of_pos (by linarith) _
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc
    window X * 2 ≤ window X * modelLog X ^ (49 / 50 : ℝ) :=
      mul_le_mul_of_nonneg_left hP hT.le
    _ = modelLog X := by
      rw [window, ← Real.rpow_add (by linarith), show (1/50 : ℝ) + 49/50 = 1 by norm_num,
        Real.rpow_one]

private theorem logLog_sq_bound :
    ∀ᶠ X : ℝ in atTop, modelLogLog X ^ 2 ≤ modelLog X ^ (1 / 100 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (s := 1 / 100) 2 (by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  apply log_atTop.eventually (p := fun y => Real.log y ^ 2 ≤ y ^ (1 / 100 : ℝ))
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with y hy hy0
  simpa only [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _), one_mul] using hy

private theorem meanError_le {X : ℝ} (hL : 1 ≤ modelLog X) (hl : 1 ≤ modelLogLog X)
    (hsmall : modelLogLog X ^ 2 ≤ modelLog X ^ (1 / 100 : ℝ)) :
    meanError X ≤ 3 * modelLog X ^ (-(1 / 50 : ℝ)) := by
  have hL0 : 0 < modelLog X := by linarith
  have hl' : modelLogLog X ≤ modelLogLog X ^ 2 := by nlinarith
  have herr : (modelLogLog X ^ 2 + modelLogLog X) / modelLog X ≤
      2 * modelLog X ^ (-(1 / 50 : ℝ)) := by
    calc
      _ ≤ (2 * modelLog X ^ (1 / 100 : ℝ)) / modelLog X :=
        div_le_div_of_nonneg_right (by linarith) hL0.le
      _ = 2 * modelLog X ^ ((1 / 100 : ℝ) - 1) := by
        rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hL0]
        rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by norm_num)
  unfold meanError window
  rw [one_div, ← Real.rpow_neg hL0.le, modelCutoff, Real.log_exp]
  change modelLog X ^ (-(1 / 50 : ℝ)) +
    (modelLogLog X ^ 2 + modelLogLog X) / modelLog X ≤ _
  linarith

private theorem standardScales :
    ∀ᶠ X : ℝ in atTop, 2 ≤ X ∧ 1 ≤ modelLog X ∧ 1 ≤ modelLogLog X ∧
      1 ≤ window X ∧ window X ≤ modelLog X / 2 ∧
      modelLogLog X ^ 2 ≤ modelLog X ^ (1 / 100 : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), log_atTop.eventually_ge_atTop 1,
    logLog_atTop.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (show (0 : ℝ) < 49 / 50 by norm_num)).comp log_atTop).eventually_ge_atTop 2,
    logLog_sq_bound] with X hX hL hl hP hs
  exact ⟨hX, hL, hl, window_ge_one hL, window_le_half hL hP, hs⟩

private theorem sqrt_cutoff (X : ℝ) :
    Real.sqrt (modelCutoff X) = (modelCutoff X) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _

private theorem roughDistance_congr {q : ℕ} [NeZero q] (X R : ℝ)
    (b b' : ArithmeticSequence) (ψ : DirichletCharacter ℂ q) (v : ℝ)
    (h : ∀ p : ℕ, p.Prime → R < (p : ℝ) → b p = b' p) :
    roughDistanceSq X R b ψ v = roughDistanceSq X R b' ψ v := by
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  rw [h p ((mem_primesUpTo X p).mp hp'.1).1 hp'.2]

private theorem distance_extension {q : ℕ} [NeZero q] (X : ℝ)
    (f : ArithmeticSequence) (ψ : DirichletCharacter ℂ q) (v : ℝ) :
    roughDistanceSq X (modelCutoff X) (completeExtension f) ψ v =
      roughDistanceSq X (modelCutoff X) f ψ v :=
  roughDistance_congr _ _ _ _ _ _ (fun p hp _ => ModelData.completeExtension_prime f p hp)

private theorem distance_model (X : ℝ) (f : ArithmeticSequence) (a : ModelPair)
    (hf : ¬ ZeroOnPositive f) (ψ : ModelCharacter) (v : ℝ) :
    roughDistanceSq X (modelCutoff X) (complete f X a) ψ.character v =
      roughDistanceSq X (modelCutoff X) (characterTwist a.xi.character a.tau) ψ.character v := by
  rw [complete, ite_eq_right hf]
  apply roughDistance_congr
  intro p hp hR
  calc
    _ = modelSequence (modelCutoff X) f a.xi.character a.tau p :=
      ModelData.completeExtension_prime _ _ hp
    _ = _ := by
      simpa only [pow_one, ite_eq_right hR.not_ge] using
        ModelData.model_prime_pow (modelCutoff X) f a.xi.character a.tau p 1 hp Nat.one_pos

private theorem distance_of_maximal {U V D₁ D₂ B K : ℝ}
    (hV : 0 < V) (hUV : V ≤ U)
    (h₁ : |Real.log U - (B - D₁)| ≤ K)
    (h₂ : |Real.log V - (B - D₂)| ≤ K) :
    D₁ ≤ D₂ + 2 * K := by
  have hlog := Real.log_le_log hV hUV
  linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1]

private theorem distance_bound (H : roughLogStatement) :
    ∃ K X₀ : ℝ, 0 < K ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ (f : ArithmeticSequence) (a : ModelPair),
        OneBounded f → IsMaximizer f X a → ∀ (ψ : ModelCharacter) (v : ℝ),
          AdmissiblePair X ⟨ψ, v⟩ →
          roughDistanceSq X (modelCutoff X) f a.xi.character a.tau ≤
            roughDistanceSq X (modelCutoff X) f ψ.character v + 2 * K := by
  obtain ⟨K, X₀, hK, _, hlog⟩ := H
  refine ⟨K, X₀, hK, ?_⟩
  intro X hX f a hf ha ψ v hv
  have hlog' (χ : ModelCharacter) (u : ℝ)
      (hq : (χ.character.conductor : ℝ) ≤ Real.sqrt (modelCutoff X)) :
      0 < objective f X χ u ∧
        |Real.log (objective f X χ u) -
          (Real.log (modelUpperLog X * roughDensity (modelCutoff X)) -
            roughDistanceSq X (modelCutoff X) f χ.character u)| ≤ K := by
    rw [sqrt_cutoff] at hq
    obtain ⟨hnz, hb⟩ := hlog X hX (completeExtension f)
      (ModelData.completeExtension_one_bounded f hf) (ModelData.completeExtension_multiplicative f)
      (ModelData.completeExtension_one f) χ.character χ.primitive hq u
    rw [distance_extension] at hb
    exact ⟨norm_pos_iff.mpr hnz, hb⟩
  obtain ⟨_, h₁⟩ := hlog' a.xi a.tau ha.1.1
  obtain ⟨hpos, h₂⟩ := hlog' ψ v hv.1
  exact distance_of_maximal hpos (ha.2 ⟨ψ, v⟩ hv) h₁ h₂

private theorem minimum_ge {q : ℕ} [NeZero q] (X R : ℝ) (b : ArithmeticSequence)
    (ψ : DirichletCharacter ℂ q) (v T d : ℝ) (hT : 0 ≤ T)
    (h : ∀ β ∈ Icc (-T) T, d ≤ roughDistanceSq X R b ψ (v + β)) :
    d ≤ minimumDistance X R b ψ v T := by
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT⟩
  exact le_csInf (Set.Nonempty.image _ ⟨0, h0⟩) (by rintro _ ⟨β, hβ, rfl⟩; exact h β hβ)

private theorem norm_coefficient {X : ℝ} {f : ArithmeticSequence} {a : ModelPair}
    (hf : ¬ ZeroOnPositive f) (ha : |a.tau| ≤ modelHeight X / 2)
    (hZ : 0 < modelUpper X) (hδ : 0 < roughDensity (modelCutoff X)) :
    ‖coefficient f X a‖ =
      (‖twistedRoughSum (modelCutoff X) (modelUpper X) (completeExtension f)
        a.xi.character a.tau‖ / modelUpper X) / roughDensity (modelCutoff X) := by
  rw [coefficient, ite_eq_left ⟨hf, ha⟩, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (mul_pos hZ hδ).le, ← div_div]
  congr 2
  classical
  unfold twistedRoughSum roughCoefficients
  rw [Finset.sum_filter]
  apply congrArg norm
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> simp

private theorem height_growth {X A : ℝ} (hX : 2 ≤ X) (hA : 1 ≤ A)
    (hl : A + 1 ≤ modelLogLog X) (hT : window X ≤ modelLog X / 2) :
    window X ≤ X ^ A ∧ 2 * X ^ A ≤ modelHeight X := by
  have hX0 : 0 < X := by linarith
  have hXA : X ≤ X ^ A := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) hA
  have hlog : modelLog X ≤ X - 1 := Real.log_le_sub_one_of_pos hX0
  refine ⟨(show window X ≤ X by linarith).trans hXA, ?_⟩
  calc
    2 * X ^ A ≤ X ^ A * X := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left hX (Real.rpow_nonneg hX0.le _)
    _ = X ^ (A + 1) := by rw [Real.rpow_add hX0, Real.rpow_one]
    _ ≤ modelHeight X := Real.rpow_le_rpow_of_exponent_le (by linarith) hl

theorem coefficient_bound_conditional
    (halasz : roughHalaszStatement) (eulerLog : roughLogStatement) :
    FarTwistsSpec.coefficientBoundStatement := by
  obtain ⟨H, Xh, hH, _, hhal⟩ := halasz
  obtain ⟨B, Xb, _, hdist⟩ := distance_bound eulerLog
  obtain ⟨c, C, hc, _, hprod⟩ := Ordinary.primeProduct
  refine ⟨H * Real.exp B, by positivity, ?_⟩
  intro ε hε
  have herror := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 100 by norm_num)).comp
    log_atTop).eventually_lt_const (show 0 < ε / (H * (3 / c)) by positivity)
  have hcut : ∀ᶠ X : ℝ in atTop, 2 ≤ modelCutoff X := by
    filter_upwards [ModelData.cutoff_eventually_gt 1, log_atTop.eventually_ge_atTop 2] with X h hL
    change modelLog X ^ (1 : ℝ) < modelCutoff X at h
    rw [Real.rpow_one] at h
    exact hL.trans h.le
  filter_upwards [standardScales, logLog_atTop.eventually_ge_atTop 2, herror, hcut,
    eventually_ge_atTop Xh, eventually_ge_atTop Xb] with X hscale hl₂ he hR hXh hXb
  rcases hscale with ⟨hX, hL, hl, hT₁, hT₂, hs⟩
  intro f a hf _ hfn ha
  by_cases ht : |a.tau| ≤ modelHeight X / 2
  · have hZ : 0 < modelUpper X := mul_pos (by linarith) (Real.exp_pos _)
    have hZmem : modelUpper X ∈ Icc (modelLower X) (modelUpper X) := by
      refine ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith), le_rfl⟩
      have hl5 : 0 ≤ modelLogLog X ^ 5 := pow_nonneg (by linarith) _
      linarith
    have hδlower : c / modelLogLog X ^ 2 ≤ roughDensity (modelCutoff X) := by
      simpa only [one_div, roughDensity, modelCutoff, Real.log_exp] using (hprod _ hR).1
    have hδ : 0 < roughDensity (modelCutoff X) :=
      (div_pos hc (pow_pos (by linarith) _)).trans_le hδlower
    have hT : window X ≤ modelHeight X / 2 := by
      obtain ⟨hTX, hHeight⟩ := height_growth hX (le_rfl : (1 : ℝ) ≤ 1)
        (by linarith : (1 : ℝ) + 1 ≤ modelLogLog X) hT₂
      linarith
    let D := roughDistanceSq X (modelCutoff X) f a.xi.character a.tau
    have hmin : D - 2 * B ≤
        minimumDistance X (modelCutoff X) (completeExtension f) a.xi.character a.tau (window X) := by
      apply minimum_ge _ _ _ _ _ _ _ (by linarith)
      intro β hβ
      rw [distance_extension]
      apply sub_le_iff_le_add.mpr
      apply hdist X hXb f a hf ha a.xi (a.tau + β)
      exact ⟨ha.1.1, (abs_add_le _ _).trans (by linarith [abs_le.mpr hβ])⟩
    have hExp : Real.exp (-minimumDistance X (modelCutoff X) (completeExtension f)
        a.xi.character a.tau (window X) / 2) ≤ Real.exp B * Real.exp (-D / 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    have hmean := hhal X hXh (completeExtension f) (ModelData.completeExtension_one_bounded f hf)
      (ModelData.completeExtension_multiplicative f) (Or.inl (ModelData.completeExtension_one f))
      a.xi.character a.xi.primitive (by simpa only [← sqrt_cutoff] using ha.1.1)
      (modelUpper X) a.tau (window X) hZmem hT₁ hT₂
    have hδinv : (roughDensity (modelCutoff X))⁻¹ ≤ modelLog X ^ (1 / 100 : ℝ) / c := by
      calc
        _ ≤ (c / modelLogLog X ^ 2)⁻¹ :=
          (inv_le_inv₀ hδ (div_pos hc (pow_pos (by linarith) _))).mpr hδlower
        _ = modelLogLog X ^ 2 / c := inv_div _ _
        _ ≤ _ := div_le_div_of_nonneg_right hs hc.le
    have herr : meanError X / roughDensity (modelCutoff X) ≤
        (3 / c) * modelLog X ^ (-(1 / 100 : ℝ)) := by
      rw [div_eq_mul_inv]
      calc
        _ ≤ (3 * modelLog X ^ (-(1 / 50 : ℝ))) * (modelLog X ^ (1 / 100 : ℝ) / c) :=
          mul_le_mul (meanError_le hL hl hs) hδinv (by positivity) (by positivity)
        _ = _ := by
          rw [show (3 * modelLog X ^ (-(1 / 50 : ℝ))) *
                (modelLog X ^ (1 / 100 : ℝ) / c) =
              (3 / c) * (modelLog X ^ (-(1 / 50 : ℝ)) * modelLog X ^ (1 / 100 : ℝ)) by ring,
            ← Real.rpow_add (by linarith), show -(1 / 50 : ℝ) + 1 / 100 = -(1 / 100) by norm_num]
    rw [norm_coefficient hfn ht hZ hδ]
    change _ ≤ H * Real.exp B * Real.exp (-D / 2) + ε
    have hbound := div_le_div_of_nonneg_right hmean hδ.le
    rw [add_assoc, ← meanError, mul_div_assoc, add_div, mul_div_cancel_left₀ _ hδ.ne'] at hbound
    have he' : H * ((3 / c) * modelLog X ^ (-(1 / 100 : ℝ))) ≤ ε := by
      change modelLog X ^ (-(1 / 100 : ℝ)) < _ at he
      have hh := (lt_div_iff₀ (show 0 < H * (3 / c) by positivity)).mp he
      linarith only [show H * ((3 / c) * modelLog X ^ (-(1 / 100 : ℝ))) =
        modelLog X ^ (-(1 / 100 : ℝ)) * (H * (3 / c)) by ring, hh]
    calc
      _ ≤ _ := hbound
      _ ≤ _ := by
        have hh := add_le_add hExp herr
        calc
          _ ≤ H * (Real.exp B * Real.exp (-D / 2) +
              (3 / c) * modelLog X ^ (-(1 / 100 : ℝ))) := mul_le_mul_of_nonneg_left hh hH.le
          _ ≤ _ := by rw [mul_add, ← mul_assoc]; exact add_le_add_right he' _
  · rw [coefficient, ite_eq_right (fun h => ht h.2), norm_zero]
    positivity

private theorem density_le_one (R : ℝ) : roughDensity R ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro p hp
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast ((mem_primesUpTo R p).mp hp).1.two_le
    have h := div_le_one (show (0 : ℝ) < p by linarith) |>.mpr (show (1 : ℝ) ≤ p by linarith)
    linarith
  · intro p _
    have h : 0 ≤ 1 / (p : ℝ) := by positivity
    linarith

private theorem admissible_test {X A C v β : ℝ} (ψ : ModelCharacter)
    (hq : (ψ.character.conductor : ℝ) ≤ modelLog X ^ C) (hv : |v| ≤ X ^ A)
    (hβ : β ∈ Icc (-window X) (window X)) (hL : 1 ≤ modelLog X)
    (hR : modelLog X ^ (2 * C) < modelCutoff X)
    (hTX : window X ≤ X ^ A) (hheight : 2 * X ^ A ≤ modelHeight X) :
    AdmissiblePair X ⟨ψ, v + β⟩ := by
  refine ⟨hq.trans ?_, (abs_add_le _ _).trans (by linarith [abs_le.mpr hβ])⟩
  apply (Real.le_sqrt (Real.rpow_nonneg (by linarith) _) (Real.exp_nonneg _)).mpr
  calc
    (modelLog X ^ C) ^ 2 = modelLog X ^ (2 * C) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Nat.cast_ofNat, mul_comm C]
    _ ≤ _ := hR.le

theorem far_twists_conditional (halasz : roughHalaszStatement) (eulerLog : roughLogStatement) :
    FarTwistsSpec.farTwistsStatement := by
  obtain ⟨γ, hγ, hγmax, hsep⟩ := Separate.separation
  obtain ⟨H, Xh, hH, _, hhal⟩ := halasz
  obtain ⟨B, Xb, _, hdist⟩ := distance_bound eulerLog
  let κ : ℝ := min (γ / 2) (1 / 50)
  have hκ : 0 < κ := lt_min (by positivity) (by norm_num)
  refine ⟨γ, κ, hγ, hγmax, hsep, hκ, ?_⟩
  intro A C hA _
  refine ⟨4 * H, by positivity, ?_⟩
  filter_upwards [standardScales, hsep, logLog_atTop.eventually_ge_atTop (A + 1),
    logLog_atTop.eventually_ge_atTop (2 * B / γ), ModelData.cutoff_eventually_gt (2 * C),
    eventually_ge_atTop Xb, eventually_ge_atTop Xh] with X hscale hXsep hlA hlB hR hXb hXh
  rcases hscale with ⟨hX, hL, hl, hT₁, hT₂, hs⟩
  have hcost : 2 * B ≤ γ * modelLogLog X := by
    have := (div_le_iff₀ hγ).mp hlB
    linarith only [this, mul_comm (modelLogLog X) γ]
  obtain ⟨hTX, hheight⟩ := height_growth hX hA hlA hT₂
  intro f a hf hfm hfn ha ψ hq v hv
  dsimp only
  intro hfar b hb
  change (⟨(ψ.level : ℕ), ψ.character⟩ : Σ q : ℕ, DirichletCharacter ℂ q) ≠
    ⟨(a.xi.level : ℕ), a.xi.character⟩ ∨ 2 * window X < |v - a.tau| at hfar
  have hadm := admissible_test ψ hq hv (show (0 : ℝ) ∈ Icc (-window X) (window X) from
    ⟨by linarith, by linarith⟩) hL hR hTX hheight
  have hqψ : (ψ.character.conductor : ℝ) ≤ Real.sqrt (modelCutoff X) := hadm.1
  have sep_at (β : ℝ) (hβ : β ∈ Icc (-window X) (window X)) :=
    hXsep (a.xi.level : ℕ) (ψ.level : ℕ) a.xi.character ψ.character
      a.xi.primitive ψ.primitive ha.1.1 hqψ a.tau (v + β) ha.1.2
      (admissible_test ψ hq hv hβ hL hR hTX hheight).2
  have far_at (β : ℝ) (hβ : β ∈ Icc (-window X) (window X)) :
      (⟨(a.xi.level : ℕ), a.xi.character⟩ : Σ q : ℕ, DirichletCharacter ℂ q) ≠
        ⟨(ψ.level : ℕ), ψ.character⟩ ∨ 1 ≤ |a.tau - (v + β)| := by
    rcases hfar with hne | hvfar
    · exact Or.inl (Ne.symm hne)
    · right
      have hh := abs_add_le (v + β - a.tau) (-β)
      rw [show v + β - a.tau + -β = v - a.tau by ring, abs_neg,
        ← abs_sub_comm a.tau (v + β)] at hh
      linarith [(abs_le.mpr hβ : |β| ≤ window X)]
  have hdistb : ∀ β ∈ Icc (-window X) (window X),
      γ * modelLogLog X < roughDistanceSq X (modelCutoff X) b ψ.character (v + β) := by
    intro β hβ
    rcases hb with rfl | rfl
    · rw [distance_extension]
      by_contra! hsmall
      have hm := hdist X hXb f a hf ha ψ (v + β) (admissible_test ψ hq hv hβ hL hR hTX hheight)
      have heq := (sep_at β hβ).2 f hf hfm (by linarith) (by linarith [mul_pos hγ (show 0 < modelLogLog X by linarith)])
      exact (far_at β hβ).elim (fun h => h heq.1) (fun h => (not_le_of_gt heq.2) h)
    · rw [distance_model X f a hfn]
      have hm := (sep_at β hβ).1 (far_at β hβ)
      linarith [mul_pos hγ (show 0 < modelLogLog X by linarith)]
  refine ⟨hdistb, ?_⟩
  have hbnd : OneBounded b ∧ CompletelyMultiplicative b ∧ b 1 = 1 := by
    rcases hb with rfl | rfl
    · exact ⟨ModelData.completeExtension_one_bounded f hf, ModelData.completeExtension_multiplicative f,
        ModelData.completeExtension_one f⟩
    · rw [complete, ite_eq_right hfn]
      exact ⟨ModelData.completeModel_one_bounded _ _ _ _ hf,
        ModelData.completeModel_multiplicative _ _ _ _,
        ModelData.completeModel_one _ _ _ _⟩
  intro Z hZ
  have hZpos : 0 < Z :=
    (mul_pos (by linarith : 0 < X) (Real.exp_pos _)).trans_le hZ.1
  have hmin := minimum_ge X (modelCutoff X) b ψ.character v (window X) _ (by linarith)
    (fun β hβ => (hdistb β hβ).le)
  have hExp : Real.exp (-minimumDistance X (modelCutoff X) b ψ.character v (window X) / 2) ≤
      modelLog X ^ (-κ) := by
    calc
      _ ≤ Real.exp (-(γ * modelLogLog X) / 2) := Real.exp_le_exp.mpr (by linarith)
      _ = modelLog X ^ (-(γ / 2)) := by
        rw [Real.rpow_def_of_pos (by linarith)]
        change Real.exp (-(γ * modelLogLog X) / 2) = Real.exp (modelLogLog X * -(γ / 2))
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_left _ _))
  have hmul : roughDensity (modelCutoff X) *
      Real.exp (-minimumDistance X (modelCutoff X) b ψ.character v (window X) / 2) ≤
      modelLog X ^ (-κ) := by
    simpa only [one_mul] using mul_le_mul (density_le_one _) hExp (Real.exp_nonneg _) zero_le_one
  have herr := (meanError_le hL hl hs).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_right (γ / 2) (1 / 50)))) (by norm_num))
  have hh := hhal X hXh b hbnd.1 hbnd.2.1 (Or.inl hbnd.2.2) ψ.character ψ.primitive
    (by simpa only [← sqrt_cutoff] using hqψ) Z v (window X) hZ hT₁ hT₂
  have hsum : ‖twistedRoughSum (modelCutoff X) Z b ψ.character v‖ / Z ≤
      H * (4 * modelLog X ^ (-κ)) := by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hH.le
    rw [add_assoc, ← meanError]
    linarith
  have h := (div_le_iff₀ hZpos).mp hsum
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

end

end LocalUniformity.FarTwists

theorem _root_.«LocalUniformity».«FarTwists».«coefficient_bound» : _root_.«LocalUniformity».«FarTwistsSpec».«coefficientBoundStatement» :=
  @_root_.«LocalUniformity».«FarTwists».«coefficient_bound_conditional» (@_root_.«LocalUniformity».«Rough».«rough_halasz») (@_root_.«LocalUniformity».«Rough».«rough_log»)
theorem _root_.«LocalUniformity».«FarTwists».«far_twists» : _root_.«LocalUniformity».«FarTwistsSpec».«farTwistsStatement» :=
  @_root_.«LocalUniformity».«FarTwists».«far_twists_conditional» (@_root_.«LocalUniformity».«Rough».«rough_halasz») (@_root_.«LocalUniformity».«Rough».«rough_log»)
