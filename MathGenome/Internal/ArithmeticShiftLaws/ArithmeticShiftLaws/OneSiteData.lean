import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.OneSiteData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.LocalTests
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoverDilates
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LocalFactors
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.EulerMeans
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PAClosure
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LocalTests
open Filter MeasureTheory
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.OneSiteData

open CoreSpec PhaseClassSpec EulerMeansSpec LocalTestsSpec

open private pa_const pa_eventual phaseSum meanError meanError_le_tail error_limsup_le
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PAClosure
open private primePart_pos factorization_primePart from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeParts
open private ae_prefix_mem from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SmallPrimePart

noncomputable section
universe u

private theorem pa_finset_sum {ι : Type*} (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    (s : Finset ι) (T : ι → ℕ → ℕ → ℂ)
    (hT : ∀ i ∈ s, IsPhaseApproximable N (T i)) :
    IsPhaseApproximable N (fun j n => ∑ i ∈ s, T i j n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pa_const N 0
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      phaseApproximable_add N hN (T i) (fun j n => ∑ a ∈ s, T a j n)
        (hT i (Finset.mem_insert_self _ _))
        (ih fun a ha => hT a (Finset.mem_insert_of_mem ha))

private theorem pa_finset_prod {ι : Type*} (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    (s : Finset ι) (T : ι → ℕ → ℕ → ℂ)
    (hT : ∀ i ∈ s, IsPhaseApproximable N (T i)) :
    IsPhaseApproximable N (fun j n => ∏ i ∈ s, T i j n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pa_const N 1
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using
      phaseApproximable_mul N hN (T i) (fun j n => ∏ a ∈ s, T a j n)
        (hT i (Finset.mem_insert_self _ _))
        (ih fun a ha => hT a (Finset.mem_insert_of_mem ha))

/-- One sign character suffices to read a fixed valuation, including valuation zero. -/
private def valuationSign (p a : ℕ) : Phase :=
  fun n => if (n.factorization p = a) ↔ 0 = a then 1 else -1

private theorem valuationSign_multiplicative {p : ℕ} (hp : p.Prime) (a : ℕ) :
    IsMultiplicative (valuationSign p a) := by
  refine ⟨by simp [valuationSign], ?_⟩
  intro m n hm hn hcop
  have hz : m.factorization p = 0 ∨ n.factorization p = 0 := by
    by_cases hd : p ∣ m
    · exact Or.inr (Nat.factorization_eq_zero_of_not_dvd
        (fun hn' => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hd, hn'⟩) hcop))
    · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hd)
  rcases hz with h | h
  · simp [valuationSign, Nat.factorization_mul hm.ne' hn.ne', h]
  · simp [valuationSign, Nat.factorization_mul hm.ne' hn.ne', h]

private theorem pa_valuation (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    IsPhaseApproximable N (fun _ n => if n.factorization p = a then (1 : ℂ) else 0) := by
  let v := valuationSign p a
  have hv : IsPhaseApproximable N (fun _ n => (v n : ℂ)) := by
    refine ⟨⟨1, fun j n _ => (Circle.norm_coe _).le⟩, fun ε hε => ?_⟩
    refine ⟨1, fun _ _ => 1, fun _ _ => v, by simp,
      fun _ _ => valuationSign_multiplicative hp a, ?_⟩
    simpa [prefixAverage, CoreSpec.prefixAverage] using hε
  let c : ℂ := if a = 0 then 1 / 2 else -(1 / 2)
  have h := phaseApproximable_add N hN (fun _ _ => (1 / 2 : ℂ))
    (fun _ n => c * (v n : ℂ)) (pa_const N _)
    (phaseApproximable_smul N hN c _ hv)
  have he (n : ℕ) :
      (if n.factorization p = a then (1 : ℂ) else 0) = 1 / 2 + c * (v n : ℂ) := by
    by_cases ha : a = 0
    · subst a
      by_cases hn : n.factorization p = 0 <;> norm_num [c, v, valuationSign, hn]
    · have ha' : ¬ 0 = a := Ne.symm ha
      by_cases hn : n.factorization p = a <;> norm_num [c, v, valuationSign, ha, ha', hn]
  simpa only [he] using h

private theorem pa_prime_part_indicator (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    (Q : Finset ℕ) (hQ : IsPrimeSet Q) (s : ℕ) (hs : 0 < s)
    (hsQ : SupportedOnPrimes s Q) :
    IsPhaseApproximable N (fun _ n => if primePart Q n = s then (1 : ℂ) else 0) := by
  classical
  have he (n : ℕ) : primePart Q n = s ↔ ∀ p ∈ Q, n.factorization p = s.factorization p := by
    constructor
    · intro h p hp
      rw [← h, factorization_primePart Q hQ n p, ite_eq_left hp]
    · intro h
      apply Nat.eq_of_factorization_eq (primePart_pos Q hQ n).ne' hs.ne'
      intro p
      by_cases hp : p ∈ Q
      · simpa [factorization_primePart Q hQ n p, hp] using h p hp
      · rw [factorization_primePart Q hQ n p, ite_eq_right hp]
        by_contra hz
        have hf : s.factorization p ≠ 0 := Ne.symm hz
        exact hp (hsQ p (Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hf))
          (Nat.dvd_of_factorization_pos hf))
  have he' (n : ℕ) :
      (if primePart Q n = s then (1 : ℂ) else 0) =
        ∏ p ∈ Q, if n.factorization p = s.factorization p then 1 else 0 := by
    by_cases h : primePart Q n = s
    · rw [ite_eq_left h, Finset.prod_congr rfl (fun p hp => ite_eq_left ((he n).mp h p hp))]
      simp
    · obtain ⟨p, hp, hv⟩ : ∃ p ∈ Q, n.factorization p ≠ s.factorization p := by
        simpa only [he n, not_forall, not_imp, exists_prop] using h
      rw [ite_eq_right h]
      exact (Finset.prod_eq_zero hp (ite_eq_right hv)).symm
  simpa only [he'] using pa_finset_prod N hN Q _
    (fun p hp => pa_valuation N hN (hQ p hp) (s.factorization p))

/-- At a fixed valuation-table entry all summands are tight on the original prefix,
including when their values are extended to integers outside that entry. -/
private theorem fixed_entry_tests
    (uniform : uniformLocalTestsStatement.{u})
    {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A) (hV : IsMultiplicative V)
    (N : ℕ → ℕ) (hN : IsCutoffSequence N) (L : ℕ → A →ₗ[ℂ] ℂ)
    (hT : IsTight N hN (fun j n => L j (V n)))
    (Q : Finset ℕ) (hQ : StableSpanSpec.IsStablePrimeSet V Q)
    (W : Subalgebra ℂ A) (hW : W.toSubmodule = StableSpanSpec.primeAvoidingSpan V Q)
    (G : ℕ → W) (hG : IsMultiplicative G)
    (hLift : ∀ n, 0 < n → (G n : A) = StableSpanSpec.primeReducedMap V Q n)
    (D : LocalFactorDecomposition W) (s : ℕ) (hs : 0 < s) (hsQ : SupportedOnPrimes s Q) :
    PhaseApproximationTests N (fun j n => L j (V s * (G n : A))) := by
  classical
  let F (i : Fin D.count) : ℕ → (D.factor i).Carrier := fun n => D.project i (G n)
  let l (i : Fin D.count) (j : ℕ) : (D.factor i).Carrier →ₗ[ℂ] ℂ :=
    L j ∘ₗ LinearMap.mulLeft ℂ (V s) ∘ₗ W.val.toLinearMap ∘ₗ
      D.equiv.symm.toLinearMap ∘ₗ LinearMap.single ℂ (fun i => (D.factor i).Carrier) i
  have hEval (i : Fin D.count) (j n : ℕ) :
      l i j (F i n) = L j (V s * (D.idempotent i : A) * (G n : A)) := by
    change L j (V s * ((D.equiv.symm (Pi.single i (D.equiv (G n) i)) : W) : A)) = _
    rw [D.include_project, Subalgebra.coe_mul, mul_assoc]
  have hComp (i : Fin D.count) :
      InPhaseApproximationClass N hN (fun j n => l i j (F i n)) := by
    have hSurj : Function.Surjective (D.project i).toLinearMap := by
      intro x
      refine ⟨D.equiv.symm (Pi.single i x), ?_⟩
      change D.equiv (D.equiv.symm (Pi.single i x)) i = x
      simp
    let : FiniteDimensional ℂ (D.factor i).Carrier :=
      Module.Finite.of_surjective (D.project i).toLinearMap hSurj
    have hMul : IsMultiplicative (F i) := by
      refine ⟨by simp [F, hG.1], fun a b ha hb hab => ?_⟩
      simp [F, hG.2 a b ha hb hab]
    have hTight := recoverDilates_originalPrefix V hV Q hQ W hW N hN L hT s hs hsQ
      (D.idempotent i)
    have hLocal : IsTight N hN (fun j n => l i j (F i n)) := by
      intro ε hε
      obtain ⟨K, hK⟩ := hTight ε hε
      refine ⟨K, fun j => (?_ : _ ≤ _).trans_lt (hK j)⟩
      apply measure_mono_ae
      filter_upwards [ae_prefix_mem (N j) (hN.1 j)] with n hn
      change K < ‖l i j (F i n)‖ → K < ‖L j (V s * (D.idempotent i : A) *
        StableSpanSpec.primeReducedMap V Q n)‖
      rw [hEval, hLift n hn.1]
      exact id
    refine ⟨hLocal, phaseApproximationTests_of_onePoint N hN _ hLocal (fun φ => ?_)⟩
    refine ⟨⟨‖φ‖, fun j n _ => φ.norm_coe_le_norm _⟩, fun ε hε => ?_⟩
    obtain ⟨M, N₀, _, huv⟩ := uniform (D.factor i).scalar D.exponent D.exponent_pos
      (by rw [← (D.factor i).ideal_eq_ker]; exact D.ideal_pow_eq_bot i)
      (F i) hMul φ (ε / 2) (by positivity)
    have huv' (j : ℕ) :
        ∃ (c : Fin M → ℂ) (v : Fin M → Phase),
          (∀ a, ‖c a‖ ≤ (M : ℝ)) ∧ (∀ a, IsMultiplicative (v a)) ∧
          (N₀ ≤ N j → prefixAverage (N j) (fun n =>
            ‖φ (l i j (F i n) : OnePoint ℂ) - ∑ a, c a * (v a n : ℂ)‖) < ε / 2) := by
      by_cases hj : N₀ ≤ N j
      · obtain ⟨c, v, hc, hv, h⟩ := huv (N j) hj (l i j)
        exact ⟨c, v, hc, hv, fun _ => h⟩
      · exact ⟨fun _ => 0, fun _ _ => 1, by simp, fun _ => ⟨rfl, by simp⟩,
          fun h => (hj h).elim⟩
    choose c v hc hv he using huv'
    refine ⟨M, c, v, hc, hv, ?_⟩
    exact (error_limsup_le N _ (phaseSum c v) (a := ε / 2)
      (by filter_upwards [hN.2.eventually_ge_atTop N₀] with j hj using (he j hj).le)).trans_lt
      (by linarith)
  intro ψ
  let sumCoordinates : C((Fin D.count → ℂ), ℂ) :=
    ⟨fun z => ∑ i, z i, continuous_finsetSum _ (fun i _ => continuous_apply i)⟩
  have hsum (j n : ℕ) : ∑ i, l i j (F i n) = L j (V s * (G n : A)) := by
    have hid : ∑ i, (D.idempotent i : A) = 1 := by
      have h := congrArg W.val D.sum_idempotent
      simpa only [map_sum, map_one, Subalgebra.val_apply] using h
    simp only [hEval, mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, hid, one_mul]
  simpa only [BoundedContinuousFunction.compContinuous_apply, sumCoordinates,
    ContinuousMap.coe_mk, hsum] using
    phaseApproximationTests_pi N hN D.count _ hComp (ψ.compContinuous sumCoordinates)

private theorem scalar_tests (uniform : uniformLocalTestsStatement.{u})
    {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A) (hV : IsMultiplicative V)
    (N : ℕ → ℕ) (hN : IsCutoffSequence N) (L : ℕ → A →ₗ[ℂ] ℂ)
    (hT : IsTight N hN (fun j n => L j (V n))) :
    PhaseApproximationTests N (fun j n => L j (V n)) := by
  classical
  intro ψ
  cases subsingleton_or_nontrivial A with
  | inl hA =>
    have he (n : ℕ) : V n = 0 := Subsingleton.elim _ _
    simpa only [he, map_zero] using pa_const N (ψ 0)
  | inr hA =>
    obtain ⟨Q, W, hQ, hW⟩ := stableRecoverySpan V hV
    obtain ⟨G, hG, hLift, hSplit⟩ := primeReducedMap_lift V Q hV hQ W hW Q hQ.1
      (Finset.Subset.refl Q)
    obtain ⟨D⟩ := localFactors W (Module.finrank_pos)
    refine phaseApproximable_of_meanApprox N hN _ ⟨‖ψ‖, fun j n _ => ψ.norm_coe_le_norm _⟩
      (fun ε hε => ?_)
    let B : ℝ := 2 * ‖ψ‖
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hη : 0 < ε / 2 / (B + 1) := by positivity
    obtain ⟨K, hK⟩ := prime_part_tight N hN Q hQ.1 _ hη
    let table := (Finset.Icc 1 ⌈K⌉₊).filter (fun s => SupportedOnPrimes s Q)
    let S (j n : ℕ) :=
      if primePart Q n ∈ table then ψ (L j (V (primePart Q n) * (G n : A))) else 0
    refine ⟨S, ?_, ?_⟩
    · have hS (j n : ℕ) : S j n = ∑ s ∈ table,
          (if primePart Q n = s then (1 : ℂ) else 0) * ψ (L j (V s * (G n : A))) := by
        by_cases hn : primePart Q n ∈ table
        · rw [Finset.sum_eq_single_of_mem _ hn]
          · simp [S, hn]
          · intro b hb hne
            simp [Ne.symm hne]
        · rw [show S j n = 0 by simp [S, hn]]
          symm
          apply Finset.sum_eq_zero
          intro s hs
          have he : primePart Q n ≠ s := fun e => hn (e.symm ▸ hs)
          rw [ite_eq_right he, zero_mul]
      rw [show S = _ from funext (fun j => funext (hS j))]
      apply pa_finset_sum N hN
      intro s hs
      obtain ⟨hsI, hsQ⟩ := Finset.mem_filter.mp hs
      have hpos := (Finset.mem_Icc.mp hsI).1
      exact phaseApproximable_mul N hN _ _
        (pa_prime_part_indicator N hN Q hQ.1 s hpos hsQ)
        (fixed_entry_tests uniform V hV N hN L hT Q hQ W hW G hG hLift D s hpos hsQ ψ)
    · apply (error_limsup_le N _ S (a := ε / 2) (Eventually.of_forall fun j => ?_)).trans_lt
        (by linarith)
      let bad : Set ℕ := {n | n = 0 ∨ K < ‖(primePart Q n : ℝ)‖}
      let μ : Measure ℕ := uniformPrefix (N j) (hN.1 j)
      have hbad : μ bad ≤ μ {n | K < ‖(primePart Q n : ℝ)‖} := by
        apply measure_mono_ae
        filter_upwards [ae_prefix_mem (N j) (hN.1 j)] with n hn
        exact fun (h : n = 0 ∨ _) => h.resolve_left (Nat.ne_of_gt hn.1)
      have htail : μ.real bad ≤ ε / 2 / (B + 1) := by
        apply ENNReal.toReal_le_of_le_ofReal hη.le
        exact hbad.trans (hK j).le
      calc
        _ ≤ B * μ.real bad := by
          apply meanError_le_tail N hN _ S j bad B
          · intro n
            have hS : ‖S j n‖ ≤ ‖ψ‖ := by
              by_cases hn : primePart Q n ∈ table
              · simpa only [S, ite_eq_left hn] using ψ.norm_coe_le_norm (L j (V (primePart Q n) * (G n : A)))
              · simp [S, hn]
            exact (norm_sub_le _ _).trans (by
              dsimp [B]
              linarith [ψ.norm_coe_le_norm (L j (V n))])
          · intro n hn
            have hn' : 0 < n := Nat.pos_of_ne_zero (fun h => hn (Or.inl h))
            have hle : (primePart Q n : ℝ) ≤ K := by
              simpa using le_of_not_gt (fun h => hn (Or.inr h))
            have hle' : primePart Q n ≤ ⌈K⌉₊ :=
              by exact_mod_cast hle.trans (Nat.le_ceil K)
            obtain ⟨hpos, _, hsupp, _⟩ := primeParts_spec Q n hQ.1 hn'
            have ht : primePart Q n ∈ table :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle'⟩, hsupp⟩
            simp only [S, ite_eq_left ht, ← hSplit n hn']
        _ ≤ B * (ε / 2 / (B + 1)) := mul_le_mul_of_nonneg_left htail hB
        _ ≤ ε / 2 := by
          rw [← mul_div_assoc, div_le_iff₀ (show 0 < B + 1 by positivity)]
          nlinarith

private theorem norm_sub_prefixAverage_le (m : ℕ) (f g : ℕ → ℂ) :
    ‖prefixAverage m f - prefixAverage m g‖ ≤
      prefixAverage m (fun n => ‖f n - g n‖) := by
  unfold prefixAverage CoreSpec.prefixAverage
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

private theorem prefixAverage_phaseSum {M : ℕ} (m : ℕ) (c : Fin M → ℂ) (v : Fin M → Phase) :
    prefixAverage m (fun n => ∑ a, c a * (v a n : ℂ)) =
      ∑ a, c a * prefixAverage m (fun n => (v a n : ℂ)) := by
  unfold prefixAverage CoreSpec.prefixAverage
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum, mul_div_assoc]

private theorem phase_means (N : ℕ → ℕ) (hN : IsCutoffSequence N) (T : ℕ → ℕ → ℂ)
    (hT : IsPhaseApproximable N T) (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : ℕ) (δ : ℝ) (w : ℝ → ℝ)
      (c : ℕ → Fin M → ℂ) (v : ℕ → Fin M → Phase),
      0 < δ ∧ δ < 1 / 4 ∧ IsWindow δ w ∧
      (∀ j a, ‖c j a‖ ≤ (M : ℝ)) ∧ (∀ j a, IsMultiplicative (v j a)) ∧
      limsup (fun j => prefixAverage (N j) (fun n =>
        ‖T j n - ∑ a, c j a * (v j a n : ℂ)‖)) atTop < ε ∧
      limsup (fun j => ‖prefixAverage (N j) (T j) -
        ∑ a, c j a * truncatedMean (N j) (v j a) w‖) atTop < ε := by
  obtain ⟨M, c, v, hc, hv, hphase⟩ := pa_eventual hN hT (ε / 4) (by positivity)
  obtain ⟨A, hA, hEuler⟩ := EulerMeans.euler_mean
  let K : ℝ := (M : ℝ) * M
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let δ : ℝ := min (1 / 8) (ε / 4 / (K * A + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ' : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨w, hw⟩ := EulerMeans.exists_window δ hδ hδ'
  obtain ⟨B, hB, hEuler⟩ := hEuler w
  have hδbound : K * A * δ ≤ ε / 4 := by
    have := mul_le_mul_of_nonneg_left (min_le_right (1 / 8 : ℝ) (ε / 4 / (K * A + 1)))
      (mul_nonneg hK hA)
    dsimp [δ]
    refine this.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (show 0 < K * A + 1 by positivity)]
    nlinarith
  have hNreal : Tendsto (fun j => (N j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN.2
  have hlog : Tendsto (fun j => Real.log (2 * (N j : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr
      hNreal)
  have htail : Tendsto (fun j => K * A * (N j : ℝ)⁻¹ + K * B / Real.log (2 * (N j : ℝ)))
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (((tendsto_inv_atTop_zero.comp hNreal).const_mul (K * A)).add
        ((tendsto_inv_atTop_zero.comp hlog).const_mul (K * B)))
  refine ⟨M, δ, w, c, v, hδ, hδ', hw, hc, hv, ?_, ?_⟩
  · exact (error_limsup_le N T (phaseSum c v) (hphase.mono fun j hj => hj.le)).trans_lt
      (show ε / 4 < ε by linarith)
  apply (limsup_le_of_le (a := ε * 3 / 4)
    (isCoboundedUnder_le_of_le atTop (fun _ => norm_nonneg _)) ?_).trans_lt (by linarith)
  filter_upwards [hphase, htail.eventually_lt_const (show 0 < ε / 4 by positivity)]
    with j hj hj'
  let E := A * (δ + (N j : ℝ)⁻¹) + B / Real.log (2 * (N j : ℝ))
  have hE (a : Fin M) :
      ‖prefixAverage (N j) (fun n => (v j a n : ℂ)) -
          truncatedMean (N j) (v j a) w‖ ≤ E :=
    hEuler δ hδ hδ' hw (N j) (v j a) (hN.1 j) (hv j a)
  have heuler :
      ‖prefixAverage (N j) (phaseSum c v j) -
        ∑ a, c j a * truncatedMean (N j) (v j a) w‖ ≤ K * E := by
    change ‖prefixAverage (N j) (fun n => ∑ a, c j a * (v j a n : ℂ)) - _‖ ≤ _
    rw [prefixAverage_phaseSum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ a, ‖c j a * (prefixAverage (N j) (fun n => (v j a n : ℂ)) -
          truncatedMean (N j) (v j a) w)‖ := by simp_rw [← mul_sub]; exact norm_sum_le _ _
      _ ≤ ∑ _a : Fin M, (M : ℝ) * E := by
        apply Finset.sum_le_sum
        intro a _
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hc j a) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hE a) (Nat.cast_nonneg _))
      _ = K * E := by simp [K, mul_assoc]
  have htest := norm_sub_prefixAverage_le (N j) (T j) (phaseSum c v j)
  change meanError N T (phaseSum c v) j < ε / 4 at hj
  have htotal := (norm_sub_le_norm_sub_add_norm_sub (prefixAverage (N j) (T j))
    (prefixAverage (N j) (phaseSum c v j)) (∑ a, c j a * truncatedMean (N j) (v j a) w))
  have hexpand : K * E = K * A * δ +
      (K * A * (N j : ℝ)⁻¹ + K * B / Real.log (2 * (N j : ℝ))) := by
    dsimp [E]
    ring
  rw [hexpand] at heuler
  change ‖prefixAverage (N j) (T j) - ∑ a, c j a * truncatedMean (N j) (v j a) w‖ ≤ _
  change ‖prefixAverage (N j) (T j) - prefixAverage (N j) (phaseSum c v j)‖ ≤ _ at htest
  change _ ≤ meanError N T (phaseSum c v) j at htest
  linarith

open OneSiteDataSpec in
theorem oneSiteData_conditional (uniform : uniformLocalTestsStatement.{u}) :
    oneSiteDataStatement.{u} := by
  intro k A _ _ _ V hV N hN L hT ψ ε hε
  have hJoint := phaseApproximationTests_pi N hN k (fun i j n => L i j (V i n))
    (fun i => ⟨hT i, scalar_tests uniform (V i) (hV i) N hN (L i) (hT i)⟩) ψ
  exact phase_means N hN _ hJoint ε hε

end
end ArithmeticShiftLaws.OneSiteData

universe v8_closure_1513d5fc17794315_u0
theorem _root_.«ArithmeticShiftLaws».«OneSiteData».«oneSiteData» : _root_.«ArithmeticShiftLaws».«OneSiteDataSpec».«oneSiteDataStatement».{v8_closure_1513d5fc17794315_u0} :=
  @_root_.«ArithmeticShiftLaws».«OneSiteData».«oneSiteData_conditional».{v8_closure_1513d5fc17794315_u0} (@_root_.«ArithmeticShiftLaws».«LocalTests».«uniformLocalTests».{v8_closure_1513d5fc17794315_u0})
