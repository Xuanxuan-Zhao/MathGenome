import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ApproxB
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.LocalTests
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoverDilates
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LocalFactors
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PAClosure
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.AdditiveTests
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LocalTests
open Filter MeasureTheory
open scoped BigOperators

namespace ArithmeticShiftLaws.ApproxB

open CoreSpec PhaseClassSpec
open private factorization_primePart from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeParts
open private ae_prefix_mem from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SmallPrimePart
open private error_limsup_le pa_const from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PAClosure

universe u

noncomputable section

private theorem part_eq_iff {Q : Finset ℕ} (hQ : IsPrimeSet Q)
    {s n : ℕ} (hs : 0 < s) (hsQ : SupportedOnPrimes s Q) :
    primePart Q n = s ↔ ∀ p ∈ Q, primeExponent p n = primeExponent p s := by
  constructor
  · intro he p hp
    have h := factorization_primePart Q hQ n p
    rw [ite_eq_left hp, he] at h
    exact h.symm
  · intro h
    have hnpos : 0 < primePart Q n := Finset.prod_pos fun p hp => pow_pos (hQ p hp).pos _
    apply Nat.eq_of_factorization_eq hnpos.ne' hs.ne'
    intro p
    rw [factorization_primePart Q hQ n p]
    by_cases hp : p ∈ Q
    · exact (ite_eq_left hp).trans (h p hp)
    · rw [ite_eq_right hp]
      by_contra hne
      have hm : p ∈ s.primeFactors := Finsupp.mem_support_iff.mpr (Ne.symm hne)
      exact hp (hsQ p (Nat.prime_of_mem_primeFactors hm) (Nat.dvd_of_mem_primeFactors hm))

private theorem partIndicator_pa (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    {Q : Finset ℕ} (hQ : IsPrimeSet Q) {s : ℕ} (hs : 0 < s)
    (hsQ : SupportedOnPrimes s Q) :
    IsPhaseApproximable N (fun _ n => if primePart Q n = s then (1 : ℂ) else 0) := by
  classical
  let e : Fin (Fintype.card Q) ≃ Q := (Fintype.equivFin Q).symm
  have h := valuationPatternPhaseApproximable N hN (Fintype.card Q)
    (fun i => (e i).val) (fun i => {primeExponent (e i).val s})
    (fun i => hQ _ (e i).property)
  convert h using 1
  ext j n
  have he : (∀ i, primeExponent (e i).val n ∈ ({primeExponent (e i).val s} : Set ℕ)) ↔
      primePart Q n = s := by
    simp only [Set.mem_singleton_iff]
    rw [part_eq_iff hQ hs hsQ]
    exact ⟨fun h p hp => by simpa using h (e.symm ⟨p, hp⟩),
      fun h i => h _ (e i).property⟩
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, he]

/-- Collect finitely many tight scalar observations before applying a joint test. -/
private theorem sumTests {ι : Type} [Fintype ι] {r : ℕ}
    (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    (X : ι → Fin r → ℕ → ℕ → ℂ)
    (hX : ∀ i a, InPhaseApproximationClass N hN (X i a)) :
    PhaseApproximationTests N (fun j n a => ∑ i, X i a j n) := by
  classical
  let e := Fintype.equivFin (ι × Fin r)
  have hp := phaseApproximationTests_pi N hN _ (fun k => X (e.symm k).1 (e.symm k).2)
    (fun k => hX _ _)
  let f : C((Fin (Fintype.card (ι × Fin r)) → ℂ), (Fin r → ℂ)) :=
    ⟨fun z a => ∑ i, z (e (i, a)), continuous_pi fun a =>
      continuous_finsetSum _ fun i _ => continuous_apply (e (i, a))⟩
  intro ψ
  simpa [f] using hp (ψ.compContinuous f)

private theorem reassemble {r : ℕ}
    (N : ℕ → ℕ) (hN : IsCutoffSequence N) (Q : Finset ℕ) (hQ : IsPrimeSet Q)
    (F : ℕ → ℕ → (Fin r → ℂ)) (Y : ℕ → ℕ → ℕ → (Fin r → ℂ))
    (hY : ∀ s, 0 < s → SupportedOnPrimes s Q → PhaseApproximationTests N (Y s))
    (hFY : ∀ j n, 0 < n → F j n = Y (primePart Q n) j n) :
    PhaseApproximationTests N F := by
  classical
  intro ψ
  let B := ‖ψ‖
  have hB : 0 ≤ B := norm_nonneg _
  refine phaseApproximable_of_meanApprox N hN _
    ⟨B, fun j n _ => ψ.norm_coe_le_norm _⟩ fun ε hε => ?_
  let δ := ε / 2 / (B + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, hK⟩ := prime_part_tight N hN Q hQ δ hδ
  let S := (Finset.Icc 1 ⌈K⌉₊).filter (fun s => SupportedOnPrimes s Q)
  let T (j n : ℕ) : ℂ := ∑ s ∈ S, if primePart Q n = s then ψ (Y s j n) else 0
  refine ⟨T, ?_, ?_⟩
  · let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
    have hterm (s : S) :
        IsPhaseApproximable N (fun j n => if primePart Q n = s.val then ψ (Y s j n) else 0) := by
      have hs : 1 ≤ s.val := (Finset.mem_Icc.mp (Finset.mem_filter.mp s.property).1).1
      have hsQ := (Finset.mem_filter.mp s.property).2
      have h := phaseApproximable_mul N hN _ _ (partIndicator_pa N hN hQ hs hsQ)
        (hY s hs hsQ ψ)
      simpa only [ite_mul, one_mul, zero_mul] using h
    have h := phaseApproximable_linearCombination N hN (Fintype.card S) (fun _ => 1)
      (fun i j n => if primePart Q n = (e i).val then ψ (Y (e i).val j n) else 0)
      (fun i => hterm (e i))
    convert h using 1
    ext j n
    simp only [one_mul, T]
    let f (s : ℕ) := if primePart Q n = s then ψ (Y s j n) else 0
    change (∑ s ∈ S, f s) = ∑ i, f (e i).val
    rw [← Finset.sum_coe_sort S f]
    exact (e.sum_comp (fun s => f s.val)).symm
  · have hT (j n : ℕ) :
        T j n = if primePart Q n ∈ S then ψ (Y (primePart Q n) j n) else 0 := by
      simp only [T, eq_comm (a := primePart Q n)]
      rw [Finset.sum_ite_eq']
    apply (error_limsup_le N _ T (a := ε / 2) (Eventually.of_forall fun j => ?_)).trans_lt
      (by linarith)
    let μ : Measure ℕ := uniformPrefix (N j) (hN.1 j)
    let E : Set ℕ := {n | K < ‖(primePart Q n : ℝ)‖}
    have htail : μ.real E ≤ δ := (ENNReal.toReal_ofReal hδ.le) ▸
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK j).le
    change prefixAverage (N j) (fun n => ‖ψ (F j n) - T j n‖) ≤ _
    rw [ArithmeticShiftLaws.prefixAverage_eq_integral (N j) (hN.1 j)]
    calc
      _ ≤ ∫ n, E.indicator (fun _ => B) n ∂μ := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((integrable_const B).indicator MeasurableSet.of_discrete)
        filter_upwards [ae_prefix_mem (N j) (hN.1 j)] with n hn
        have hnpos : 0 < n := hn.1
        rw [hT]
        by_cases hS : primePart Q n ∈ S
        · simp only [ite_eq_left hS, hFY j n hnpos, sub_self, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => hB) _
        · have hnE : n ∈ E := by
            by_contra hne
            obtain ⟨hs, _, hsQ, _⟩ := primeParts_spec Q n hQ hnpos
            apply hS
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs, ?_⟩, hsQ⟩
            have hle : (primePart Q n : ℝ) ≤ K := by
              have hle : ‖(primePart Q n : ℝ)‖ ≤ K := le_of_not_gt hne
              simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hle
            exact_mod_cast hle.trans (Nat.le_ceil K)
          simpa only [ite_eq_right hS, sub_zero, Set.indicator_of_mem hnE] using
            ψ.norm_coe_le_norm (F j n)
      _ = μ.real E * B := by rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul]
      _ ≤ δ * B := mul_le_mul_of_nonneg_right htail hB
      _ ≤ ε / 2 := by
        dsimp [δ]
        rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < B + 1 by positivity)]
        nlinarith

/-- Theorem B, conditional on the local tight-test theorem. -/
theorem phaseApproximation_conditional :
    LocalTestsSpec.tightLocalTestsStatement.{u} →
      ApproxBSpec.phaseApproximationStatement.{u} := by
  classical
  intro localTests A _ _ _ V hV r N hN L hF
  obtain ⟨Q, W, hQ, hW⟩ := stableRecoverySpan V hV
  by_cases hdim : 0 < Module.finrank ℂ W
  · obtain ⟨D⟩ := localFactors W hdim
    obtain ⟨G, hG, hred, hsplit⟩ := primeReducedMap_lift V Q hV hQ W hW Q hQ.1 (by intro p hp; exact hp)
    let Y (s j n : ℕ) : Fin r → ℂ := L j (V s * (G n : A))
    refine reassemble N hN Q hQ.1 (fun j => observe V (L j)) Y ?_ ?_
    · intro s hs hsQ
      let X (i : Fin D.count) (a : Fin r) (j n : ℕ) : ℂ :=
        L j (V s * (D.idempotent i : A) * (G n : A)) a
      have hX (i : Fin D.count) (a : Fin r) : InPhaseApproximationClass N hN (X i a) := by
        let proj := D.project i
        let incl : (D.factor i).Carrier →ₗ[ℂ] W :=
          D.equiv.symm.toLinearMap.comp (LinearMap.single ℂ (fun i => (D.factor i).Carrier) i)
        have hincl (w : W) : incl (proj w) = D.idempotent i * w :=
          D.include_project i w
        have hsurj : Function.Surjective proj.toLinearMap := by
          intro x
          refine ⟨incl x, ?_⟩
          change D.equiv (D.equiv.symm (Pi.single i x)) i = x
          simp
        let _ : FiniteDimensional ℂ (D.factor i).Carrier :=
          FiniteDimensional.of_surjective proj.toLinearMap hsurj
        let L' (j : ℕ) : (D.factor i).Carrier →ₗ[ℂ] ℂ :=
          (LinearMap.proj a).comp ((L j).comp
            ((LinearMap.mulLeft ℂ (V s)).comp (W.val.toLinearMap.comp incl)))
        have heq (j n : ℕ) : L' j (proj (G n)) = X i a j n := by
          change L j (V s * (incl (proj (G n)) : A)) a = _
          rw [hincl]
          simp [X, mul_assoc]
        have hrec := recoverDilates_originalPrefix V hV Q hQ W hW N hN L hF s hs hsQ
          (D.idempotent i)
        have htight : IsTight N hN (X i a) := by
          intro ε hε
          obtain ⟨K, hK⟩ := hrec ε hε
          refine ⟨K, fun j => lt_of_le_of_lt (measure_mono_ae ?_) (hK j)⟩
          filter_upwards [ae_prefix_mem (N j) (hN.1 j)] with n hn h
          change K < ‖L j (V s * (D.idempotent i : A) * primeReducedMap V Q n)‖
          rw [← hred n (show 0 < n from hn.1)]
          exact h.trans_le (norm_le_pi_norm _ a)
        refine ⟨htight, ?_⟩
        have hker := D.ideal_pow_eq_bot i
        rw [(D.factor i).ideal_eq_ker] at hker
        simpa only [heq] using localTests (D.factor i).scalar D.exponent D.exponent_pos
          hker (fun n => proj (G n))
          ⟨by simp only [hG.1, map_one], fun m n hm hn hmn => by
            simp only [hG.2 m n hm hn hmn, map_mul]⟩
          N hN L' (by simpa only [heq] using htight)
      have hsum (j n : ℕ) (a : Fin r) : (∑ i, X i a j n) = Y s j n a := by
        let f := (LinearMap.proj a).comp (L j)
        change (∑ i, f (V s * (D.idempotent i : A) * (G n : A))) = f (V s * (G n : A))
        rw [← map_sum, ← Finset.sum_mul, ← Finset.mul_sum]
        have hid : (∑ i, (D.idempotent i : A)) = 1 := by
          exact (map_sum W.val _ _).symm.trans (by rw [D.sum_idempotent, map_one])
        rw [hid, mul_one]
      simpa only [hsum] using sumTests N hN X hX
    · intro j n hn
      exact congrArg (L j) (hsplit n hn)
  · have hz : (1 : W) = 0 :=
      finrank_zero_iff_forall_zero.mp (Nat.eq_zero_of_not_pos hdim) 1
    have hA : (0 : A) = 1 := (congrArg Subtype.val hz).symm
    let _ : Subsingleton A := subsingleton_of_zero_eq_one hA
    intro ψ
    have hzero (j n : ℕ) : observe V (L j) n = 0 := by
      change L j (V n) = 0
      rw [Subsingleton.elim (V n) 0, map_zero]
    simpa only [hzero] using pa_const N (ψ 0)

/-- A finite list of fixed multiplicative maps can be treated in its product algebra. -/
theorem phaseApproximation_finiteProduct_conditional
    (localTests : LocalTestsSpec.tightLocalTestsStatement.{u})
    {ι : Type u} [Fintype ι] {A : ι → Type u}
    [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)] [∀ i, FiniteDimensional ℂ (A i)]
    (V : ∀ i, ℕ → A i) (hV : ∀ i, IsMultiplicative (V i))
    (r : ℕ) (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    (L : ℕ → (∀ i, A i) →ₗ[ℂ] (Fin r → ℂ))
    (hF : IsTight N hN (fun j n => L j (fun i => V i n))) :
    PhaseApproximationTests N (fun j n => L j (fun i => V i n)) := by
  refine phaseApproximation_conditional localTests (fun n i => V i n) ⟨?_, ?_⟩
    r N hN L hF
  · exact funext fun i => (hV i).1
  · intro m n hm hn hmn
    exact funext fun i => (hV i).2 m n hm hn hmn

/-- Affine observations are linear observations after adjoining the constant one. -/
theorem phaseApproximation_affine_conditional
    (localTests : LocalTestsSpec.tightLocalTestsStatement.{u})
    {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A) (hV : IsMultiplicative V)
    (r : ℕ) (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (b : ℕ → Fin r → ℂ)
    (hF : IsTight N hN (fun j n => L j (V n) + b j)) :
    PhaseApproximationTests N (fun j n => L j (V n) + b j) := by
  let V' : ℕ → A × ℂ := fun n => (V n, 1)
  have hV' : IsMultiplicative V' := by
    refine ⟨Prod.ext hV.1 rfl, fun m n hm hn hmn => Prod.ext (hV.2 m n hm hn hmn) ?_⟩
    exact (one_mul (1 : ℂ)).symm
  let L' (j : ℕ) : A × ℂ →ₗ[ℂ] (Fin r → ℂ) :=
    (L j).comp (LinearMap.fst ℂ A ℂ) +
      (LinearMap.id.smulRight (b j)).comp (LinearMap.snd ℂ A ℂ)
  have heq (j n : ℕ) : observe V' (L' j) n = L j (V n) + b j := by
    change L j (V n) + (1 : ℂ) • b j = _
    rw [one_smul]
  have hrows : (fun j => observe V' (L' j)) = fun j n => L j (V n) + b j :=
    funext fun j => funext (heq j)
  have htight : IsTight N hN (fun j => observe V' (L' j)) := hrows.symm ▸ hF
  exact hrows ▸ phaseApproximation_conditional localTests V' hV' r N hN L' htight

end
end ArithmeticShiftLaws.ApproxB

universe v8_closure_5a68e7ce8ca8a365_u0
theorem _root_.«ArithmeticShiftLaws».«ApproxB».«phaseApproximation» : _root_.«ArithmeticShiftLaws».«ApproxBSpec».«phaseApproximationStatement».{v8_closure_5a68e7ce8ca8a365_u0} :=
  @_root_.«ArithmeticShiftLaws».«ApproxB».«phaseApproximation_conditional».{v8_closure_5a68e7ce8ca8a365_u0} (@_root_.«ArithmeticShiftLaws».«LocalTests».«tightLocalTests».{v8_closure_5a68e7ce8ca8a365_u0})
