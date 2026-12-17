import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleTight
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleTables
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoverDilates
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace ArithmeticShiftLaws

open RecoverDilatesSpec ScaleTightSpec RetainedModule
open ScaleTablesSpec (tailEvent removedFactor)
open ResidueSpecs ResidueQuotientSpec

open private finite_family_tight from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoverDilates
open private ae_prefix_mem from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SmallPrimePart
open private factorization_primePart from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeParts
open private e_mul_mem from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RetainedModule
open private tailWeightTendsto primesThrough mem_primesThrough multiplicativeProd
  highValuations highWeight highBound highWeightTendsto prefixPowBound residueNatDvd
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleTables

noncomputable section

variable {A : Type*} [CommRing A] [Algebra ℂ A] {W : Subalgebra ℂ A}
  (D : LocalFactorDecomposition W) (G : ℕ → W) {V : ℕ → A}

/-- On the good sample, every prime in the cofactor has a trivial removed label. -/
private theorem removed_eq_one_on_cofactor (hG : IsMultiplicative G) {y n : ℕ}
    (hn : 0 < n) (hbad : (n : profiniteIntValue) ∉ tailEvent D G y) :
    R D G (primeFreePart ((primesThrough y).image (fun p : Nat.Primes => p.val)) n) = 1 := by
  classical
  let P := (primesThrough y).image (fun p : Nat.Primes => p.val)
  have hP : IsPrimeSet P := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.property
  obtain ⟨hs, ht, _, ha, _, he⟩ := primeParts_spec P n hP hn
  change RetainedModuleSpec.R D G (primeFreePart P n) = 1
  rw [multiplicativeProd _ (RetainedModule.split W D G hG).2.1 ht]
  apply Finset.prod_eq_one
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpP : p ∉ P := fun hpP => ha p hpP (Nat.dvd_of_mem_primeFactors hp)
  let q : Nat.Primes := ⟨p, hprime⟩
  have hy : y < p := by
    by_contra! h
    exact hpP (Finset.mem_image.mpr ⟨q, (mem_primesThrough q y).mpr h, rfl⟩)
  have hv := congrArg (fun t : ℕ => t.factorization p) he
  rw [Nat.factorization_mul hs.ne' ht.ne', Finsupp.add_apply,
    factorization_primePart P hP, ite_eq_right hpP, zero_add] at hv
  have h : removedFactor D G (n : profiniteIntValue) q = 1 := by
    by_contra h
    exact hbad ⟨q, hy, h⟩
  unfold removedFactor at h
  have hvq : valuationValue q (n : profiniteIntValue) = n.factorization p :=
    ComplexShiftLimits.ResidueSampling.valuationNatCast q n
  rw [hvq] at h
  rw [hv]
  exact h

private theorem primePart_le_of_lowValuations {n y k : ℕ} (hn : 0 < n)
    (hlow : (n : profiniteIntValue) ∉ highValuations (primesThrough y) k) :
    primePart ((primesThrough y).image (fun p : Nat.Primes => p.val)) n ≤
      ∏ p ∈ (primesThrough y).image (fun p : Nat.Primes => p.val), p ^ k := by
  classical
  apply Finset.prod_le_prod
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  apply Nat.pow_le_pow_right q.property.pos
  apply le_of_lt
  apply lt_of_not_ge
  intro hk
  apply hlow
  have : NeZero (q.val ^ k) := ⟨pow_ne_zero _ q.property.ne_zero⟩
  exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, (residueNatDvd _ n).mpr
    ((q.property.pow_dvd_iff_le_factorization hn.ne').mpr hk)⟩

private theorem xi_eq_on_good_sample (Q : Finset ℕ) (hQ : IsPrimeSet Q)
    (hG : IsMultiplicative G)
    (hGV : ∀ n : ℕ, 0 < n → (G n : A) = primeReducedMap V Q n)
    {y n : ℕ} (hn : 0 < n) (hbad : (n : profiniteIntValue) ∉ tailEvent D G y)
    (hQP : Q ⊆ (primesThrough y).image (fun p : Nat.Primes => p.val)) {r : ℕ}
    (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (j : ℕ) (x : M D G V) :
    let P := (primesThrough y).image (fun p : Nat.Primes => p.val)
    xi D G V L j n x =
      L j ((x : A) * (embed D G (H D G (primePart P n)) : A) * primeReducedMap V P n) := by
  classical
  let P := (primesThrough y).image (fun p : Nat.Primes => p.val)
  have hP : IsPrimeSet P := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.property
  obtain ⟨hs, ht, _, ha, hc, he⟩ := primeParts_spec P n hP hn
  have hsplit := RetainedModule.split W D G hG
  have hr : RetainedModuleSpec.R D G (primeFreePart P n) = 1 :=
    removed_eq_one_on_cofactor D G hG hn hbad
  have hu := hsplit.2.2.2.1 (primeFreePart P n) ht
  rw [hr, mul_one] at hu
  have hGq : (G (primeFreePart P n) : A) = primeReducedMap V P n := by
    rw [hGV _ ht]
    exact primeReducedMap_of_avoids V Q _ hQ ht (fun p hp => ha p (hQP hp))
  change L j ((x : A) * (embed D G (RetainedModuleSpec.H D G n) : A)) =
    L j ((x : A) * (embed D G (RetainedModuleSpec.H D G (primePart P n)) : A) *
      primeReducedMap V P n)
  have hh := hsplit.1.2 _ _ hs ht hc
  rw [he] at hh
  rw [hh, embed_mul, ← hu, embed_project]
  push_cast
  apply congrArg (L j)
  calc
    _ = ((e D G : A) * (x : A)) * (embed D G (H D G (primePart P n)) : A) *
        (G (primeFreePart P n) : A) := by ac_rfl
    _ = _ := by rw [e_mul_mem, hGq]

/-- Tightness for the recovered generators extends to their complex span. -/
private theorem tight_module_multipliers [FiniteDimensional ℂ A]
    (hV : IsMultiplicative V) {Q P : Finset ℕ}
    (hQ : IsStablePrimeSet V Q) (hW : W.toSubmodule = primeAvoidingSpan V Q)
    (hP : IsPrimeSet P) (hQP : Q ⊆ P) {r : ℕ}
    (N : ℕ → ℕ) (hN : IsCutoffSequence N) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (hF : IsTight N hN (fun j => observe V (L j)))
    (C : ℝ) (hC : 1 ≤ C) (x : M D G V) :
    IsTight _ (enlargedCutoff N hN C hC) (fun j n => L j ((x : A) * primeReducedMap V P n)) := by
  let T (j : ℕ) := ⌊C * (N j : ℝ)⌋₊
  let hT := enlargedCutoff N hN C hC
  let μ (j : ℕ) : Measure ℕ := uniformPrefix (T j) (hT.1 j)
  let X (a : A) (j n : ℕ) := L j (a * primeReducedMap V P n)
  let U : Submodule ℂ A :=
    { carrier := {a | IsTight T hT (X a)}
      zero_mem' := by
        intro ε hε
        exact ⟨0, fun j => by simpa [X] using ENNReal.ofReal_pos.mpr hε⟩
      add_mem' := by
        intro a b ha hb ε hε
        obtain ⟨K, hK⟩ := ha (ε / 2) (by positivity)
        obtain ⟨J, hJ⟩ := hb (ε / 2) (by positivity)
        refine ⟨K + J, fun j => ?_⟩
        have hsub : {n | K + J < ‖X (a + b) j n‖} ⊆
            {n | K < ‖X a j n‖} ∪ {n | J < ‖X b j n‖} := by
          intro n hn
          by_contra h
          have ha' : ‖X a j n‖ ≤ K := le_of_not_gt (fun h' => h (Or.inl h'))
          have hb' : ‖X b j n‖ ≤ J := le_of_not_gt (fun h' => h (Or.inr h'))
          have hn' : K + J < ‖X (a + b) j n‖ := hn
          apply (not_lt_of_ge ((norm_add_le _ _).trans (add_le_add ha' hb')))
          simpa only [X, add_mul, map_add] using hn'
        calc
          _ ≤ μ j ({n | K < ‖X a j n‖} ∪ {n | J < ‖X b j n‖}) := measure_mono hsub
          _ ≤ _ := measure_union_le _ _
          _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
            ENNReal.add_lt_add (hK j) (hJ j)
          _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      smul_mem' := by
        intro c a ha ε hε
        obtain ⟨K, hK⟩ := ha ε hε
        refine ⟨‖c‖ * K, fun j => lt_of_le_of_lt (measure_mono ?_) (hK j)⟩
        intro n hn
        change ‖c‖ * K < ‖X (c • a) j n‖ at hn
        simp only [X, smul_mul_assoc, map_smul, norm_smul] at hn
        exact lt_of_not_ge fun h => (not_lt_of_ge (mul_le_mul_of_nonneg_left h (norm_nonneg c))) hn }
  have hMU : M D G V ≤ U := by
    change RetainedModuleSpec.M D G V ≤ U
    rw [RetainedModule.span V Q W D G hV hQ hW]
    apply Submodule.span_le.mpr
    rintro _ ⟨s, w, hs, hsQ, rfl⟩
    change IsTight T hT (fun j n => L j ((e D G : A) * V s * (w : A) * primeReducedMap V P n))
    convert recoverDilates V hV Q hQ W hW N hN L hF P hP hQP s hs
        (fun p hp hd => hQP (hsQ p hp hd)) (e D G * w) C hC using 3
    simp only [Subalgebra.coe_mul]
    congr 1
    ac_rfl
  exact hMU x.property

private theorem tight_evaluation [FiniteDimensional ℂ A]
    (hV : IsMultiplicative V) {Q : Finset ℕ}
    (hQ : IsStablePrimeSet V Q) (hW : W.toSubmodule = primeAvoidingSpan V Q)
    (hG : IsMultiplicative G)
    (hGV : ∀ n : ℕ, 0 < n → (G n : A) = primeReducedMap V Q n) {r : ℕ}
    (N : ℕ → ℕ) (hN : IsCutoffSequence N) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (hF : IsTight N hN (fun j => observe V (L j)))
    (C : ℝ) (hC : 1 ≤ C) (x : M D G V) :
    IsTight _ (enlargedCutoff N hN C hC) (fun j n => xi D G V L j n x) := by
  classical
  intro ε hε
  let T (j : ℕ) := ⌊C * (N j : ℝ)⌋₊
  have hT := enlargedCutoff N hN C hC
  let μ (j : ℕ) : Measure ℕ := uniformPrefix (T j) (hT.1 j)
  have hε₁ : 0 < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp ((tailWeightTendsto D G).eventually_lt_const hε₁)
  let y := max y₀ (Q.sup id)
  let P := (primesThrough y).image (fun p : Nat.Primes => p.val)
  have hQP : Q ⊆ P := by
    intro p hp
    exact Finset.mem_image.mpr ⟨⟨p, hQ.1 p hp⟩, (mem_primesThrough _ _).mpr
      ((Finset.le_sup (f := id) hp).trans (le_max_right _ _)), rfl⟩
  have hP : IsPrimeSet P := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.property
  obtain ⟨k, hk⟩ := ((highWeightTendsto (primesThrough y)).eventually_lt_const hε₁).exists
  let B₀ := ∏ p ∈ P, p ^ k
  let X (s j n : ℕ) := L j ((action D G V Q hV hQ hW (H D G s) x : A) *
    primeReducedMap V P n)
  obtain ⟨K, hK⟩ := finite_family_tight hT (Finset.Icc 1 B₀) X
    (fun s _ => tight_module_multipliers D G hV hQ hW hP hQP N hN L hF C hC
      (action D G V Q hV hQ hW (H D G s) x)) (ε / 2) (by positivity)
  refine ⟨K, fun j => ?_⟩
  let z (n : ℕ) : profiniteIntValue := n
  -- The three exceptional sets concern removed labels, large prime powers, and recovered tails.
  let S₁ := z ⁻¹' tailEvent D G y
  let S₂ := z ⁻¹' highValuations (primesThrough y) k
  let S₃ := {n | ∃ s ∈ Finset.Icc 1 B₀, K < ‖X s j n‖}
  have h₁ : μ j S₁ < ENNReal.ofReal (ε / 4) :=
    ((ScaleTables.tailBound D G hG y).2 (T j) (hT.1 j)).trans_lt (hy₀ y (le_max_left _ _))
  have h₂ : μ j S₂ < ENNReal.ofReal (ε / 4) :=
    (highBound (μ j) z (primesThrough y) k (fun p => prefixPowBound (T j) (hT.1 j) p k)).trans_lt hk
  have hsub : {n | K < ‖xi D G V L j n x‖} ≤ᵐ[μ j] (S₁ ∪ S₂) ∪ S₃ := by
    filter_upwards [ae_prefix_mem (T j) (hT.1 j)] with n hn hlarge
    by_cases h₁n : n ∈ S₁
    · exact Or.inl (Or.inl h₁n)
    by_cases h₂n : n ∈ S₂
    · exact Or.inl (Or.inr h₂n)
    right
    have hs := (primeParts_spec P n hP hn.1).1
    have hsB := primePart_le_of_lowValuations hn.1 h₂n
    refine ⟨primePart P n, Finset.mem_Icc.mpr ⟨hs, hsB⟩, ?_⟩
    change K < ‖L j ((x : A) * (embed D G (H D G (primePart P n)) : A) *
      primeReducedMap V P n)‖
    rwa [← xi_eq_on_good_sample D G Q hQ.1 hG hGV hn.1 h₁n hQP L j x]
  calc
    _ ≤ μ j ((S₁ ∪ S₂) ∪ S₃) := measure_mono_ae hsub
    _ ≤ μ j (S₁ ∪ S₂) + μ j S₃ := measure_union_le _ _
    _ ≤ μ j S₁ + μ j S₂ + μ j S₃ := add_le_add_left (measure_union_le _ _) _
    _ < ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 2) :=
      ENNReal.add_lt_add (ENNReal.add_lt_add h₁ h₂) (hK j)
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

theorem scaleTight : scaleTightStatement := by
  classical
  intro A _ _ _ V hV Q hQ W hW D G hG hGV r N hN L hF C hC m b ε hε
  have hT := enlargedCutoff N hN C hC
  obtain ⟨K, hK⟩ := finite_family_tight hT (Finset.univ : Finset (Fin m))
    (fun i j n => xi D G V L j n (b i))
    (fun i _ => tight_evaluation D G hV hQ hW hG hGV N hN L hF C hC (b i)) ε hε
  refine ⟨max K 0, fun j => lt_of_le_of_lt (measure_mono ?_) (hK j)⟩
  intro n hn
  by_contra h
  have hb (i : Fin m) : ‖xi D G V L j n (b i)‖ ≤ max K 0 :=
    (le_of_not_gt fun hi => h ⟨i, Finset.mem_univ _, hi⟩).trans (le_max_left _ _)
  exact (not_lt_of_ge
    ((pi_norm_le_iff_of_nonneg (le_max_right K 0)).mpr hb)) hn

end
end ArithmeticShiftLaws
