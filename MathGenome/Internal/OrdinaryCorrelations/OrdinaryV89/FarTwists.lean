import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FarTwists
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.Separation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.RoughMean
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ModelData
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Separation
namespace OrdinaryV89.FarTwists

open LocalUniformity ModelSpec RoughSpec Filter Set

noncomputable section

private def window (X : ℝ) : ℝ := modelLog X ^ (1 / 50 : ℝ)

private theorem logLog_tendsto : Tendsto modelLogLog atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private theorem windowBounds :
    ∀ᶠ X : ℝ in atTop, 1 ≤ window X ∧ window X ≤ modelLog X / 2 := by
  have hp := ((tendsto_rpow_atTop (show (0 : ℝ) < 49 / 50 by norm_num)).comp
    Real.tendsto_log_atTop).eventually_ge_atTop 2
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1, hp] with X hL hp
  change 1 ≤ modelLog X at hL
  change 2 ≤ modelLog X ^ (49 / 50 : ℝ) at hp
  have hLpos : 0 < modelLog X := zero_lt_one.trans_le hL
  refine ⟨Real.one_le_rpow hL (by norm_num), (le_div_iff₀ (by norm_num)).mpr ?_⟩
  calc
    window X * 2 ≤ window X * modelLog X ^ (49 / 50 : ℝ) :=
      mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hLpos.le _)
    _ = modelLog X := by
      rw [window, ← Real.rpow_add hLpos, show (1 / 50 : ℝ) + 49 / 50 = 1 by norm_num, Real.rpow_one]

private theorem logSquareBound :
    ∀ᶠ X : ℝ in atTop, modelLogLog X ^ 2 ≤ modelLog X ^ (1 / 100 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (s := 1 / 100) 2 (by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  apply Real.tendsto_log_atTop.eventually (p := fun y => Real.log y ^ 2 ≤ y ^ (1 / 100 : ℝ))
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with y hy hy0
  simpa only [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _), one_mul] using hy

private theorem testAdmissible {A C X v β : ℝ} (ψ : ModelCharacter)
    (hA : 1 ≤ A) (hX : 2 ≤ X) (hL : 1 ≤ modelLog X)
    (hl : A + 1 ≤ modelLogLog X) (hR : modelLog X ^ (2 * C) < modelCutoff X)
    (hT : window X ≤ modelLog X / 2)
    (hq : (ψ.character.conductor : ℝ) ≤ modelLog X ^ C)
    (hv : |v| ≤ X ^ A) (hβ : |β| ≤ window X) :
    AdmissiblePair X ⟨ψ, v + β⟩ := by
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < modelLog X := zero_lt_one.trans_le hL
  refine ⟨hq.trans ?_, ?_⟩
  · apply (Real.le_sqrt (Real.rpow_nonneg hLpos.le _) (Real.exp_nonneg _)).mpr
    calc
      (modelLog X ^ C) ^ 2 = modelLog X ^ (2 * C) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
        norm_num [mul_comm]
      _ ≤ _ := hR.le
  · have hXA : X ≤ X ^ A := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) hA
    have hlog : modelLog X ≤ X - 1 := Real.log_le_sub_one_of_pos hXpos
    have hshift : |β| ≤ X ^ A := (hβ.trans (by linarith)).trans hXA
    change |v + β| ≤ modelHeight X
    calc
      |v + β| ≤ |v| + |β| := abs_add_le _ _
      _ ≤ X ^ A + X ^ A := add_le_add hv hshift
      _ ≤ X ^ A * X := by nlinarith [mul_nonneg (Real.rpow_nonneg hXpos.le A) (sub_nonneg.mpr hX)]
      _ = X ^ (A + 1) := by rw [Real.rpow_add hXpos, Real.rpow_one]
      _ ≤ modelHeight X := Real.rpow_le_rpow_of_exponent_le (by linarith) hl

private theorem distanceCongr {q : ℕ} [NeZero q] {X R : ℝ}
    {b b' : ArithmeticSequence} {ψ : DirichletCharacter ℂ q} {v : ℝ}
    (h : ∀ p : ℕ, p.Prime → R < (p : ℝ) → b p = b' p) :
    roughDistanceSq X R b ψ v = roughDistanceSq X R b' ψ v := by
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hp, hpR⟩ := Finset.mem_filter.mp hp
  rw [h p ((mem_primesUpTo X p).mp hp).1 hpR]

private theorem distanceExtension {q : ℕ} [NeZero q] (X : ℝ)
    (f : ArithmeticSequence) (ψ : DirichletCharacter ℂ q) (v : ℝ) :
    roughDistanceSq X (modelCutoff X) (completeExtension f) ψ v =
      roughDistanceSq X (modelCutoff X) f ψ v :=
  distanceCongr (fun p hp _ => ModelData.completeExtension_prime f p hp)

private theorem distanceComplete (X : ℝ) (f : ArithmeticSequence) (a : ModelPair)
    (hf : ¬ ModelSpec.ZeroOnPositive f) (ψ : ModelCharacter) (v : ℝ) :
    roughDistanceSq X (modelCutoff X) (complete f X a) ψ.character v =
      roughDistanceSq X (modelCutoff X) (characterTwist a.xi.character a.tau) ψ.character v := by
  rw [complete, ite_eq_right hf]
  apply distanceCongr
  intro p hp hpR
  calc
    _ = modelSequence (modelCutoff X) f a.xi.character a.tau p := by
      simpa only [pow_one] using ModelData.completeModel_prime_pow
        (modelCutoff X) f a.xi.character a.tau p 1 hp
    _ = _ := by
      simpa only [pow_one, ite_eq_right hpR.not_ge] using ModelData.model_prime_pow
        (modelCutoff X) f a.xi.character a.tau p 1 hp Nat.one_pos

private theorem maximizerDistance :
    ∃ B X₀ : ℝ, 0 < B ∧ ∀ X : ℝ, X₀ ≤ X → ∀ f : ArithmeticSequence,
      OneBounded f → ∀ a t : ModelPair, IsMaximizer f X a → AdmissiblePair X t →
        roughDistanceSq X (modelCutoff X) f a.xi.character a.tau ≤
          roughDistanceSq X (modelCutoff X) f t.xi.character t.tau + 2 * B := by
  obtain ⟨B, X₀, hB, _, hlog⟩ := OrdinaryV89.RoughMean.roughLog
  refine ⟨B, X₀, hB, ?_⟩
  intro X hX f hf a t ha ht
  have objectiveLog (s : ModelPair) (hs : AdmissiblePair X s) :
      0 < objective f X s.xi s.tau ∧
        |Real.log (objective f X s.xi s.tau) -
          (Real.log (modelUpperLog X * roughDensity (modelCutoff X)) -
            roughDistanceSq X (modelCutoff X) f s.xi.character s.tau)| ≤ B := by
    obtain ⟨hnz, hb⟩ := hlog X hX (completeExtension f)
      (ModelData.completeExtension_one_bounded f hf) (ModelData.completeExtension_multiplicative f)
      (ModelData.completeExtension_one f) s.xi.character s.xi.primitive
      (by simpa only [← Real.sqrt_eq_rpow] using hs.1) s.tau
    rw [distanceExtension] at hb
    exact ⟨norm_pos_iff.mpr hnz, hb⟩
  obtain ⟨_, haLog⟩ := objectiveLog a ha.1
  obtain ⟨htPos, htLog⟩ := objectiveLog t ht
  linarith [Real.log_le_log htPos (ha.2 t ht), (abs_le.mp haLog).2, (abs_le.mp htLog).1]

private theorem densityLeOne (R : ℝ) : roughDensity R ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro p hp
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast ((mem_primesUpTo R p).mp hp).1.two_le
    have h : 1 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  · intro p _
    have h : 0 ≤ 1 / (p : ℝ) := by positivity
    linarith

private theorem roughErrorBound {X : ℝ} (hL : 1 ≤ modelLog X) (hl : 1 ≤ modelLogLog X)
    (hs : modelLogLog X ^ 2 ≤ modelLog X ^ (1 / 100 : ℝ)) :
    1 / window X + (Real.log (modelCutoff X) + Real.log (modelLog X)) / modelLog X ≤
      3 * modelLog X ^ (-(1 / 50 : ℝ)) := by
  have hLpos : 0 < modelLog X := zero_lt_one.trans_le hL
  have hl₂ : modelLogLog X ≤ modelLogLog X ^ 2 := by nlinarith
  have herr : (modelLogLog X ^ 2 + modelLogLog X) / modelLog X ≤
      2 * modelLog X ^ (-(1 / 50 : ℝ)) := calc
    _ ≤ (2 * modelLog X ^ (1 / 100 : ℝ)) / modelLog X :=
      div_le_div_of_nonneg_right (by linarith) hLpos.le
    _ = 2 * modelLog X ^ ((1 / 100 : ℝ) - 1) := by
      rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hLpos]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by norm_num)
  rw [window, one_div, ← Real.rpow_neg hLpos.le, modelCutoff, Real.log_exp]
  change modelLog X ^ (-(1 / 50 : ℝ)) +
    (modelLogLog X ^ 2 + modelLogLog X) / modelLog X ≤ _
  linarith

theorem farTwists_conditional (separation : SeparationSpec.companionSeparationStatement) :
    OrdinaryV89.FarTwistsSpec.farTwistsStatement := by
  obtain ⟨γ, hγ, hγmax, hsep⟩ := separation
  obtain ⟨H, Xh, hH, _, hhal⟩ := OrdinaryV89.RoughMean.roughHalasz
  obtain ⟨B, Xb, _, hmaxDist⟩ := maximizerDistance
  let κ : ℝ := γ / 2
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκT : κ ≤ 1 / 50 := by dsimp [κ]; linarith
  refine ⟨γ, κ, hγ, hγmax, hsep, hκ, ?_⟩
  intro A C hA _
  refine ⟨4 * H, by positivity, ?_⟩
  have hLlarge : ∀ᶠ X : ℝ in atTop, 1 ≤ modelLog X :=
    Real.tendsto_log_atTop.eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop (2 : ℝ), hLlarge, windowBounds, logSquareBound,
    hsep, logLog_tendsto.eventually_ge_atTop (A + 1),
    logLog_tendsto.eventually_ge_atTop (2 * B / γ),
    ModelData.cutoff_eventually_gt (2 * C), eventually_ge_atTop Xb, eventually_ge_atTop Xh]
    with X hX hL hT hs hXsep hlA hlB hR hXb hXh
  have hl : 1 ≤ modelLogLog X := by linarith
  have hpositive : 0 < γ * modelLogLog X := mul_pos hγ (zero_lt_one.trans_le hl)
  have hcost : 2 * B ≤ γ * modelLogLog X := by
    simpa only [mul_comm (modelLogLog X) γ] using (div_le_iff₀ hγ).mp hlB
  intro f a hf hfm hfn ha ψ hq v hv
  dsimp only
  intro hfar b hb
  have hadm (β : ℝ) (hβ : β ∈ Icc (-window X) (window X)) :
      AdmissiblePair X ⟨ψ, v + β⟩ :=
    testAdmissible ψ hA hX hL hlA hR hT.2 hq hv (abs_le.mpr hβ)
  have hTnonneg : 0 ≤ window X := zero_le_one.trans hT.1
  have hqψ : (ψ.character.conductor : ℝ) ≤ Real.sqrt (modelCutoff X) :=
    (hadm 0 ⟨neg_nonpos.mpr hTnonneg, hTnonneg⟩).1
  obtain ⟨β, hβ, hβeq, _⟩ := OrdinaryV89.RoughMean.minimumDistanceAttained
    X (modelCutoff X) b ψ.character v (window X) hTnonneg
  have hfar' :
      (⟨(a.xi.level : ℕ), a.xi.character⟩ : Σ q : ℕ, DirichletCharacter ℂ q) ≠
        ⟨(ψ.level : ℕ), ψ.character⟩ ∨ 1 ≤ |a.tau - (v + β)| := by
    rcases hfar with hne | hvfar
    · exact Or.inl hne.symm
    · right
      change 2 * window X < |v - a.tau| at hvfar
      have htriangle := abs_add_le (v + β - a.tau) (-β)
      rw [show v + β - a.tau + -β = v - a.tau by ring, abs_neg,
        ← abs_sub_comm a.tau (v + β)] at htriangle
      linarith only [htriangle, hvfar, hT.1, (abs_le.mpr hβ : |β| ≤ window X)]
  have hsepAt := hXsep (a.xi.level : ℕ) (ψ.level : ℕ) a.xi.character ψ.character
    a.xi.primitive ψ.primitive ha.1.1 hqψ a.tau (v + β) ha.1.2 (hadm β hβ).2
  have hmin : γ * modelLogLog X < minimumDistance X (modelCutoff X) b ψ.character v (window X) := by
    rw [hβeq]
    rcases hb with rfl | rfl
    · rw [distanceExtension]
      by_contra! hsmall
      have hm := hmaxDist X hXb f hf a ⟨ψ, v + β⟩ ha (hadm β hβ)
      obtain ⟨heq, hclose⟩ := hsepAt.2 f hf hfm (by linarith) (by linarith)
      exact hfar'.elim (fun h => h heq) (fun h => (not_le_of_gt hclose) h)
    · rw [distanceComplete X f a hfn]
      linarith [hsepAt.1 hfar']
  refine ⟨hmin, ?_⟩
  have hbnd : OneBounded b ∧ LocalUniformity.CompletelyMultiplicative b ∧ b 1 = 1 := by
    rcases hb with rfl | rfl
    · exact ⟨ModelData.completeExtension_one_bounded f hf,
        ModelData.completeExtension_multiplicative f, ModelData.completeExtension_one f⟩
    · rw [complete, ite_eq_right hfn]
      exact ⟨ModelData.completeModel_one_bounded _ _ _ _ hf,
        ModelData.completeModel_multiplicative _ _ _ _, ModelData.completeModel_one _ _ _ _⟩
  intro Z hZ
  have hExp : Real.exp (-minimumDistance X (modelCutoff X) b ψ.character v (window X) / 2) ≤
      modelLog X ^ (-κ) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hL)]
    apply Real.exp_le_exp.mpr
    change -minimumDistance X (modelCutoff X) b ψ.character v (window X) / 2 ≤
      modelLogLog X * -(γ / 2)
    linarith only [hmin, show modelLogLog X * -(γ / 2) = -(γ * modelLogLog X) / 2 by ring]
  have hmain : roughDensity (modelCutoff X) *
      Real.exp (-minimumDistance X (modelCutoff X) b ψ.character v (window X) / 2) ≤
      modelLog X ^ (-κ) := by
    simpa only [one_mul] using mul_le_mul (densityLeOne _) hExp (Real.exp_nonneg _) zero_le_one
  have herr := (roughErrorBound hL hl hs).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg hκT)) (by norm_num))
  have hmean := hhal X hXh b hbnd.1 hbnd.2.1 (Or.inl hbnd.2.2) ψ.character ψ.primitive
    (by simpa only [← Real.sqrt_eq_rpow] using hqψ) Z v (window X) hZ hT.1 hT.2
  refine hmean.trans ?_
  rw [mul_comm 4 H, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hH.le

theorem companionFarTwists_conditional (separation : SeparationSpec.companionSeparationStatement) :
    OrdinaryV89.FarTwistsSpec.companionFarTwistsStatement := by
  obtain ⟨γ, κ, hγ, hγmax, hsep, hκ, hfar⟩ := farTwists_conditional separation
  refine ⟨γ, κ, hγ, hγmax, hsep, hκ, ?_⟩
  intro A C hA hC
  obtain ⟨K, hK, hbound⟩ := hfar A C hA hC
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), windowBounds, hbound] with X hX hT hbound
  intro f a hf hfm hfn ha ψ hq v hv
  dsimp only
  intro hfar b hb
  obtain ⟨hmin, hsum⟩ := hbound f a hf hfm hfn ha ψ hq v hv hfar b hb
  refine ⟨?_, ?_⟩
  · obtain ⟨β, _, hβeq, hβmin⟩ := OrdinaryV89.RoughMean.minimumDistanceAttained
      X (modelCutoff X) b ψ.character v (window X) (zero_le_one.trans hT.1)
    change γ * modelLogLog X < minimumDistance X (modelCutoff X) b ψ.character v (window X) at hmin
    rw [hβeq] at hmin
    exact fun t ht => hmin.trans_le (hβmin t ht)
  · intro Z hZ
    have hZpos : 0 < Z :=
      (mul_pos (by linarith : 0 < X) (Real.exp_pos _)).trans_le hZ.1
    have h := (div_le_iff₀ hZpos).mp (hsum Z hZ)
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h

end

end OrdinaryV89.FarTwists

theorem _root_.«OrdinaryV89».«FarTwists».«companionFarTwists» : _root_.«OrdinaryV89».«FarTwistsSpec».«companionFarTwistsStatement» :=
  @_root_.«OrdinaryV89».«FarTwists».«companionFarTwists_conditional» (@_root_.«OrdinaryV89».«Separation».«companionSeparation»)
theorem _root_.«OrdinaryV89».«FarTwists».«farTwists» : _root_.«OrdinaryV89».«FarTwistsSpec».«farTwistsStatement» :=
  @_root_.«OrdinaryV89».«FarTwists».«farTwists_conditional» (@_root_.«OrdinaryV89».«Separation».«companionSeparation»)
