import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.NonzeroModel
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseRules
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Simultaneous
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Separation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ModelDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CharacterDefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Batteries.Tactic.OpenPrivate

open Filter LocalUniformity
open scoped Topology ComplexConjugate

namespace ShiftLimits.NonzeroModel

open NonzeroModelSpec (scale retained)
open LocalUniformity.ModelSpec (zeroPair)

noncomputable section

open private rough_defect_triangle from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Separation
open private zeroPair_admissible from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.Model

private theorem phase_multiplicative (f : Phase) :
    OrdinaryV89.Multiplicative f.toArithmeticSequence := by
  obtain ⟨⟨h₁, hmul⟩, _, _⟩ := f.arithmeticSequence_properties
  exact ⟨h₁, fun m n hm hn _ ↦ hmul m n hm hn⟩

private theorem tendsto_scale {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {α : ℝ}
    (hα : 0 < α) : Tendsto (fun j ↦ scale α (N j)) atTop atTop :=
  tendsto_nat_floor_atTop.comp <|
    (tendsto_const_mul_atTop_of_pos hα).2 (tendsto_natCast_atTop_atTop.comp hN)

private theorem prime_term_le (f : Phase) (p : ℕ) :
    ‖(f p : ℂ) - ((1 : Phase) p : ℂ)‖ ^ 2 / (p : ℝ) ≤ 4 / (p : ℝ) := by
  have h := norm_sub_le (f p : ℂ) ((1 : Phase) p : ℂ)
  rw [Circle.norm_coe, Circle.norm_coe] at h
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  calc
    _ ≤ (1 + 1 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = 4 := by norm_num

private theorem delta_scale_le (N : ℕ) (hN : 0 < N) (α : ℝ) (hα : 0 < α) (f : Phase) :
    Phase.delta (scale α N) f 1 ≤ Phase.delta N f 1 + 4 * α := by
  let s := (Finset.Icc 1 N).filter Nat.Prime
  let t := (Finset.Icc 1 (scale α N)).filter Nat.Prime
  let term := fun p : ℕ ↦ ‖(f p : ℂ) - ((1 : Phase) p : ℂ)‖ ^ 2 / (p : ℝ)
  change t.sum term ≤ s.sum term + 4 * α
  rw [← Finset.sum_inter_add_sum_sdiff t s]
  apply add_le_add
  · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun _ _ _ ↦ by dsimp [term]; positivity)
  · have htail : t \ s ⊆ Finset.Icc 1 (scale α N) :=
      Finset.sdiff_subset.trans (Finset.filter_subset _ _)
    calc
      (t \ s).sum term ≤ (t \ s).sum (fun _ ↦ 4 / (N : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpt, hps⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨hpI, hprime⟩ := Finset.mem_filter.mp hpt
        have hNp : N ≤ p := by
          by_contra! h
          exact hps (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpI).1, h.le⟩, hprime⟩)
        exact (prime_term_le f p).trans
          (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hN)
            (by exact_mod_cast hNp))
      _ = ((t \ s).card : ℝ) * (4 / (N : ℝ)) := by simp
      _ ≤ (scale α N : ℝ) * (4 / (N : ℝ)) := by
        gcongr
        simpa using Finset.card_le_card htail
      _ ≤ (α * (N : ℝ)) * (4 / (N : ℝ)) := by
        gcongr
        exact Nat.floor_le (by positivity)
      _ = 4 * α := by field_simp

theorem bounded_at_scale : NonzeroModelSpec.boundedAtScale := by
  intro N f α hα h
  obtain ⟨C, hC⟩ := h.2.2.2
  exact ⟨C + 4 * α, fun j ↦ (delta_scale_le (N j) (h.1 j) α hα (f j)).trans
    (add_le_add_left (hC j) _)⟩

private def roughPrimes (X : ℝ) : Finset ℕ :=
  (primesUpTo X).filter (fun p : ℕ ↦ modelCutoff X < (p : ℝ))

private theorem rough_distance_eq (X : ℝ) (f : Phase) (a : ModelPair)
    (ha : ModelSpec.AdmissiblePair X a) :
    2 * roughDistanceSq X (modelCutoff X) f.toArithmeticSequence a.xi.character a.tau =
      ∑ p ∈ roughPrimes X, ‖(f p : ℂ) -
        ((Phase.characterStar a.xi * Phase.twist a.tau) p : ℂ)‖ ^ 2 / (p : ℝ) := by
  unfold roughDistanceSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hpX, hRp⟩ := Finset.mem_filter.mp hp
  have hprime := ((mem_primesUpTo X p).mp hpX).1
  have hR : 1 ≤ modelCutoff X := Real.one_le_exp (sq_nonneg _)
  have hqp : a.xi.character.conductor < p := by
    exact_mod_cast (ha.1.trans (Real.sqrt_le_self_iff.mpr (Or.inr hR))).trans_lt hRp
  have hqpos : 0 < a.xi.character.conductor := a.xi.primitive.symm ▸ a.xi.level.pos
  have hnd : ¬ p ∣ a.xi.character.conductor :=
    fun h ↦ (not_le_of_gt hqp) (Nat.le_of_dvd hqpos h)
  rw [Phase.prime_term_off_conductor f a.xi a.tau p hprime hnd,
    OrdinaryV89.conjugate_characterTwist, ← mul_assoc]
  rfl

private theorem rough_to_zero_le (X : ℕ) (f : Phase)
    (hz : ModelSpec.AdmissiblePair (X : ℝ) zeroPair) :
    roughDistanceSq X (modelCutoff X) f.toArithmeticSequence
      zeroPair.xi.character zeroPair.tau ≤ Phase.delta X f 1 / 2 := by
  have hc : zeroPair.xi.character.conductor = 1 := DirichletCharacter.conductor_one
  have ht : Phase.twist zeroPair.tau = 1 := by
    apply Phase.ext
    intro n
    change Circle.exp (0 * Real.log (n : ℝ)) = 1
    simp
  have he := rough_distance_eq X f zeroPair hz
  rw [Phase.characterStar_of_conductor_one _ hc, ht, one_mul] at he
  have hsub : roughPrimes X ⊆ (Finset.Icc 1 X).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp', _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprime, hle⟩ := (mem_primesUpTo (X : ℝ) p).mp hp'
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hprime.pos, by exact_mod_cast hle⟩, hprime⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun p ↦ ‖(f p : ℂ) - ((1 : Phase) p : ℂ)‖ ^ 2 / (p : ℝ))
    (fun _ _ _ ↦ by positivity)
  change _ ≤ Phase.delta X f 1 at hsum
  linarith

private theorem zero_twist_eq_one :
    OrdinaryV89.characterTwist zeroPair.xi.character zeroPair.tau = (1 : ArithmeticSequence) := by
  funext n
  change OrdinaryV89.characterSequence (1 : DirichletCharacter ℂ 1) n * archimedeanTwist 0 n = 1
  rw [OrdinaryV89.characterSequence_mod_one]
  simp [archimedeanTwist]

private theorem twist_nat_mul (b : ℕ) (t : ℝ) (p : ℕ) :
    Phase.twist ((b : ℝ) * t) p = Phase.twist t p ^ (b : ℤ) := by
  change Circle.exp ((b : ℝ) * t * Real.log (p : ℝ)) =
    Circle.exp (t * Real.log (p : ℝ)) ^ (b : ℤ)
  rw [mul_assoc, Circle.exp_natCast_mul, zpow_natCast]

private theorem rough_trivial_mul_le (X t : ℝ) (b : ℕ)
    (ha : ModelSpec.AdmissiblePair X { zeroPair with tau := t })
    (hb : ModelSpec.AdmissiblePair X { zeroPair with tau := (b : ℝ) * t }) :
    roughDistanceSq X (modelCutoff X) 1 zeroPair.xi.character ((b : ℝ) * t) ≤
      (b : ℝ) ^ 2 * roughDistanceSq X (modelCutoff X) 1 zeroPair.xi.character t := by
  have hc : zeroPair.xi.character.conductor = 1 := DirichletCharacter.conductor_one
  have fone : (1 : Phase).toArithmeticSequence = (1 : ArithmeticSequence) := by
    funext n
    simp
  have h₁ := rough_distance_eq X 1 _ ha
  have h₂ := rough_distance_eq X 1 _ hb
  simp only [fone, Phase.characterStar_of_conductor_one _ hc, one_mul] at h₁ h₂
  have hsum : (∑ p ∈ roughPrimes X,
      ‖(1 : ℂ) - (Phase.twist ((b : ℝ) * t) p : ℂ)‖ ^ 2 / (p : ℝ)) ≤
      (b : ℝ) ^ 2 * ∑ p ∈ roughPrimes X, ‖(1 : ℂ) -
        (Phase.twist t p : ℂ)‖ ^ 2 / (p : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    rw [twist_nat_mul, ← mul_div_assoc, ← mul_pow]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    simpa using Phase.norm_one_sub_zpow (Phase.twist t p) (b : ℤ)
  simp only [Phase.one_eval, Circle.coe_one] at h₁ h₂
  rw [← h₂, ← h₁] at hsum
  linarith

private theorem tendsto_loglog : Tendsto modelLogLog atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private theorem height_eventually_ge (b : ℝ) : ∀ᶠ X : ℝ in atTop, b ≤ modelHeight X := by
  filter_upwards [eventually_ge_atTop (max 1 b), tendsto_loglog.eventually_ge_atTop 1]
    with X hX hlog
  have hx : 1 ≤ X := (le_max_left _ _).trans hX
  have h := Real.rpow_le_rpow_of_exponent_le hx hlog
  rw [Real.rpow_one] at h
  exact ((le_max_right _ _).trans hX).trans h

private theorem small_frequency {X : ℕ → ℕ} {f : ℕ → Phase} {a : ℕ → ModelPair}
    (hX : Tendsto (fun j ↦ (X j : ℝ)) atTop atTop)
    (hbound : Phase.BoundedPrimeDistance X f)
    (hchoice : ∀ᶠ j in atTop, ModelSpec.IsChoice (f j).toArithmeticSequence (X j : ℝ) (a j))
    (hcoeff : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop,
      δ ≤ ‖ModelSpec.coefficient (f j).toArithmeticSequence (X j : ℝ) (a j)‖) :
    (∀ᶠ j in atTop, (a j).xi = zeroPair.xi) ∧
      Tendsto (fun j ↦ (a j).tau) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨δ, hδ, hδc⟩ := hcoeff
  have hup : SimultaneousModelSpec.simultaneousApproximationStatement :=
    OrdinaryV89.Simultaneous.simultaneousApproximation
  obtain ⟨K, _, hK⟩ := hup.2.2.2 δ hδ
  obtain ⟨γ, hγ, _, hsep⟩ := OrdinaryV89.Separation.separation
  have hlog : Tendsto (fun j ↦ modelLogLog (X j : ℝ)) atTop atTop := tendsto_loglog.comp hX
  have hclose : ∀ᶠ j in atTop, ModelSpec.AdmissiblePair (X j : ℝ) (a j) ∧
      ModelSpec.AdmissiblePair (X j : ℝ) zeroPair ∧
      roughDistanceSq (X j : ℝ) (modelCutoff (X j : ℝ)) (f j).toArithmeticSequence
        (a j).xi.character (a j).tau ≤ K ∧
      roughDistanceSq (X j : ℝ) (modelCutoff (X j : ℝ)) (f j).toArithmeticSequence
        zeroPair.xi.character zeroPair.tau ≤ C / 2 := by
    filter_upwards [hchoice, hδc, hX.eventually hK, hX.eventually_ge_atTop (Real.exp 1)]
      with j hj hδj hKj hXj
    have hm := phase_multiplicative (f j)
    have hf := (f j).arithmeticSequence_properties.2.1
    have ha := (OrdinaryV89.ModelDefs.is_choice_iff_maximizer _ _ _ hm).mp hj
    have hz := zeroPair_admissible hXj
    exact ⟨ha.1, hz, hKj _ _ hf hm.2 hj hδj,
      (rough_to_zero_le (X j) (f j) hz).trans (by linarith [hC j])⟩
  have hnear : ∀ᶠ j in atTop, (a j).xi = zeroPair.xi ∧ |(a j).tau| < 1 := by
    filter_upwards [hclose, hX.eventually hsep,
      hlog.eventually_ge_atTop (max K (C / 2) / (2 * γ))] with j hc hs hl
    obtain ⟨ha, hz, hfa, hfz⟩ := hc
    have hh : max K (C / 2) ≤ 2 * γ * modelLogLog (X j : ℝ) := by
      have := (div_le_iff₀ (show 0 < 2 * γ by positivity)).mp hl
      linarith
    obtain ⟨_, hξ, hτ⟩ := (hs _ _ ha hz).2 _ (f j).arithmeticSequence_properties.2.1
      (hfa.trans ((le_max_left _ _).trans hh)) (hfz.trans ((le_max_right _ _).trans hh))
    exact ⟨hξ, by simpa [show zeroPair.tau = 0 from rfl] using hτ⟩
  refine ⟨hnear.mono (fun _ h ↦ h.1), Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨b, hb⟩ := exists_nat_ge (1 / ε)
  have hbε : 1 ≤ (b : ℝ) * ε := (div_le_iff₀ hε).mp hb
  let Cb : ℝ := (b : ℝ) ^ 2 * (2 * (C / 2 + K))
  filter_upwards [hclose, hnear, hX.eventually hsep, hX.eventually (height_eventually_ge b),
    hlog.eventually_gt_atTop (Cb / (20 * γ))] with j hc hn hs hh hl
  rw [Real.dist_eq, sub_zero]
  by_contra! hbad
  obtain ⟨ha, hz, hfa, hfz⟩ := hc
  let bpair : ModelPair := {zeroPair with tau := (b : ℝ) * (a j).tau}
  have hb_abs : |bpair.tau| = (b : ℝ) * |(a j).tau| := by
    simp [bpair, abs_mul, abs_of_nonneg (Nat.cast_nonneg b : 0 ≤ (b : ℝ))]
  have hbpair : ModelSpec.AdmissiblePair (X j : ℝ) bpair := by
    refine ⟨hz.1, ?_⟩
    rw [hb_abs]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg b) hn.2.le).trans hh
  have hfreq : 1 ≤ |zeroPair.tau - bpair.tau| := by
    change 1 ≤ |0 - bpair.tau|
    rw [zero_sub, abs_neg, hb_abs]
    exact hbε.trans (mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg b))
  have hlower := (hs zeroPair bpair hz hbpair).1 (Or.inr hfreq)
  rw [zero_twist_eq_one] at hlower
  have hupper := rough_defect_triangle hz ha (f j).arithmeticSequence_properties.2.1
  have hdist (F : ArithmeticSequence) :
      roughDistanceSq (X j : ℝ) (modelCutoff (X j : ℝ)) F (a j).xi.character (a j).tau =
      roughDistanceSq (X j : ℝ) (modelCutoff (X j : ℝ)) F zeroPair.xi.character (a j).tau :=
    congrArg (fun χ : ModelCharacter ↦
      roughDistanceSq (X j : ℝ) (modelCutoff (X j : ℝ)) F χ.character (a j).tau) hn.1
  simp only [zero_twist_eq_one, hdist] at hupper
  have htriv : ModelSpec.AdmissiblePair (X j : ℝ) {zeroPair with tau := (a j).tau} :=
    ⟨hz.1, ha.2⟩
  have hpow := rough_trivial_mul_le (X j : ℝ) (a j).tau b htriv hbpair
  rw [hdist] at hfa
  have hbound' : roughDistanceSq (X j : ℝ) (modelCutoff (X j : ℝ)) 1
        bpair.xi.character bpair.tau ≤ Cb :=
    hpow.trans (mul_le_mul_of_nonneg_left
      (hupper.trans (by linarith [hfa, hfz])) (sq_nonneg _))
  have hlt := (div_lt_iff₀ (show 0 < 20 * γ by positivity)).mp hl
  nlinarith [hlower.trans hbound']

private theorem retained_at_prime (f : Phase) (X : ℕ) (t : ℝ) (p : ℕ) (hp : p.Prime) :
    retained f X t p =
      if (p : ℝ) ≤ modelCutoff (X : ℝ) then f p * Phase.twist (-t) p else 1 :=
  Phase.ofPrimeValues_apply_prime _ p hp

private theorem twist_mul_twist_neg (t : ℝ) (p : ℕ) :
    Phase.twist t p * Phase.twist (-t) p = 1 := by
  change Circle.exp (t * Real.log (p : ℝ)) * Circle.exp (-t * Real.log (p : ℝ)) = 1
  rw [neg_mul, Circle.exp_neg, mul_inv_cancel]

private theorem phase_prime_product (f : Phase) (n : ℕ) :
    f.toArithmeticSequence n = ∏ p ∈ n.primeFactors, (f p : ℂ) ^ n.factorization p := by
  have h : Phase.ofPrimeValues (fun p ↦ f p) = f :=
    Phase.ext_on_primes (Phase.ofPrimeValues_apply_prime _)
  have he := congrArg (fun g : Phase ↦ g.toArithmeticSequence n) h
  rw [← he]
  change Circle.coeHom (n.factorization.prod (fun p k ↦ f p ^ k)) = _
  simp [Finsupp.prod, map_prod]
  rfl

private theorem model_factor (f : Phase) (X : ℕ) (a : ModelPair)
    (hξ : a.xi = zeroPair.xi) (n : ℕ) :
    ModelSpec.model f.toArithmeticSequence X a n =
      (Phase.twist a.tau * retained f X a.tau).toArithmeticSequence n := by
  have hf : ¬ ModelSpec.ZeroOnPositive f.toArithmeticSequence := by
    intro h
    simpa using h 1 one_pos
  rw [ModelSpec.model, ite_eq_right hf, phase_prime_product]
  unfold modelSequence
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have heval : f.toArithmeticSequence (p ^ n.factorization p) =
      (f p : ℂ) ^ n.factorization p := by
    induction n.factorization p with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Phase.toArithmeticSequence_apply, f.map_mul (pow_pos hprime.pos k)
        hprime.pos, Circle.coe_mul]
      exact congrArg (· * (f p : ℂ)) ih
  rw [Phase.mul_eval, retained_at_prime f X a.tau p hprime]
  split_ifs with h
  · have hcancel : Phase.twist a.tau p * (f p * Phase.twist (-a.tau) p) = f p := by
      rw [mul_left_comm, twist_mul_twist_neg, mul_one]
    rw [hcancel, heval]
  · rw [mul_one]
    have he : characterTwist a.xi.character a.tau p =
        characterTwist zeroPair.xi.character a.tau p :=
      congrArg (fun χ : ModelCharacter ↦ characterTwist χ.character a.tau p) hξ
    rw [he]
    change (OrdinaryV89.characterSequence (1 : DirichletCharacter ℂ 1) p *
      archimedeanTwist a.tau p) ^ _ = _
    rw [OrdinaryV89.characterSequence_mod_one, one_mul,
      ← Phase.twist_toArithmeticSequence _ _ hprime.pos]
    rfl

private theorem retained_prime_convergence {X : ℕ → ℕ} {f : ℕ → Phase} {a : ℕ → ModelPair}
    (hX : Tendsto (fun j ↦ (X j : ℝ)) atTop atTop) (hf : Phase.PrimeConvergence f)
    (ht : Tendsto (fun j ↦ (a j).tau) atTop (𝓝 0)) :
    Phase.PrimeConvergence (fun j ↦ retained (f j) (X j) (a j).tau) := by
  intro p hp
  have hcut : Tendsto modelCutoff atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_loglog)
  have ht' : Tendsto (fun j ↦ Phase.twist (-(a j).tau) p) atTop (𝓝 1) := by
    have hcont : Continuous (fun x : ℝ ↦ Circle.exp (x * Real.log (p : ℝ))) :=
      Circle.exp.continuous.comp (continuous_id.mul continuous_const)
    change Tendsto (fun j ↦ Circle.exp (-(a j).tau * Real.log (p : ℝ))) atTop (𝓝 1)
    simpa only [neg_zero, zero_mul, Circle.exp_zero, Function.comp_def] using
      (hcont.continuousAt.tendsto.comp ht.neg)
  have hmul := (hf p hp).mul ht'
  rw [mul_one] at hmul
  apply hmul.congr'
  filter_upwards [(hcut.comp hX).eventually_ge_atTop (p : ℝ)] with j hj
  change (p : ℝ) ≤ modelCutoff (X j : ℝ) at hj
  rw [retained_at_prime _ _ _ p hp, ite_eq_left hj]

private theorem annulus_twist_bound {X n : ℕ} (hX : 0 < X) (hn : X < n)
    (hn3 : n ≤ 3 * X) (t : ℝ) (z : Circle) :
    ‖(Phase.twist t n : ℂ) * (z : ℂ) - (Phase.twist t X : ℂ) * (z : ℂ)‖ ≤
      |t| * Real.log 3 := by
  have hX' : 0 < (X : ℝ) := by exact_mod_cast hX
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hX.trans hn
  let d := Real.log ((n : ℝ) / (X : ℝ))
  have hd : 0 ≤ d := Real.log_nonneg ((le_div_iff₀ hX').mpr (by simpa only [one_mul] using (show (X : ℝ) ≤ (n : ℝ) by exact_mod_cast hn.le)))
  have hd3 : d ≤ Real.log 3 :=
    Real.log_le_log (div_pos hn' hX') ((div_le_iff₀ hX').mpr (by exact_mod_cast hn3))
  rw [← sub_mul, norm_mul, Circle.norm_coe, mul_one]
  have he : Phase.twist t n = Phase.twist t X * Circle.exp (t * d) := by
    change Circle.exp (t * Real.log (n : ℝ)) =
      Circle.exp (t * Real.log (X : ℝ)) * Circle.exp (t * d)
    rw [← Circle.exp_add, ← mul_add]
    dsimp [d]
    rw [Real.log_div hn'.ne' hX'.ne']
    ring_nf
  rw [he, Circle.coe_mul, ← mul_sub_one, norm_mul, Circle.norm_coe, one_mul, Circle.coe_exp,
    mul_comm _ Complex.I]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * d)).trans
    (by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd]; gcongr)

theorem nonzero_model : NonzeroModelSpec.nonzeroModel := by
  intro N f α a hα hf X g w ha hc
  have hX := tendsto_scale hf.2.1 hα
  have hXr : Tendsto (fun j ↦ (X j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hX
  obtain ⟨hξ, ht⟩ := small_frequency hXr (bounded_at_scale N f α hα hf) ha hc
  have hg : ∀ᶠ j in atTop, ∀ n : ℕ, 0 < n →
      g j n = (Phase.twist (a j).tau * w j).toArithmeticSequence n :=
    hξ.mono (fun j hj n _ ↦ model_factor (f j) (X j) (a j) hj n)
  refine ⟨hξ, ht, ?_, retained_prime_convergence hXr hf.2.2.1 ht, hg, ?_⟩
  · intro j p hp hR
    exact (retained_at_prime _ _ _ p hp).trans (ite_eq_right (not_le_of_gt hR))
  · intro ε hε
    have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hsmall := Metric.tendsto_nhds.mp ht (ε / Real.log 3) (div_pos hε hlog)
    filter_upwards [hg, hX.eventually_gt_atTop 0, hsmall] with j hj hXj hs n hn hn3
    rw [hj n (hXj.trans hn), Phase.toArithmeticSequence_apply, Phase.mul_eval, Circle.coe_mul]
    apply (annulus_twist_bound hXj hn hn3 (a j).tau (w j n)).trans_lt
    rw [Real.dist_eq, sub_zero] at hs
    exact (lt_div_iff₀ hlog).mp hs

end
end ShiftLimits.NonzeroModel
