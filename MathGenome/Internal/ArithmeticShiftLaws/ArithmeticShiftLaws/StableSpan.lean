import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.StableSpan
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeParts

namespace ArithmeticShiftLaws

noncomputable section

abbrev primeAvoidingSpan := @StableSpanSpec.primeAvoidingSpan
abbrev IsStablePrimeSet := @StableSpanSpec.IsStablePrimeSet
abbrev primeReducedMap := @StableSpanSpec.primeReducedMap

variable {A : Type*} [CommRing A] [Algebra ℂ A]

private theorem value_mem_primeAvoidingSpan (V : ℕ → A) {P : Finset ℕ} {n : ℕ}
    (hn : 0 < n) (ha : Avoids n P) : V n ∈ primeAvoidingSpan V P :=
  Submodule.subset_span ⟨n, hn, ha, rfl⟩

private theorem primeAvoidingSpan_antitone (V : ℕ → A) {Q P : Finset ℕ}
    (hQP : Q ⊆ P) : primeAvoidingSpan V P ≤ primeAvoidingSpan V Q :=
  Submodule.span_le.mpr (by
    rintro _ ⟨n, hn, ha, rfl⟩
    exact value_mem_primeAvoidingSpan V hn (fun p hp => ha p (hQP hp)))

theorem exists_minimal_stablePrimeSet [FiniteDimensional ℂ A] (V : ℕ → A) :
    ∃ Q : Finset ℕ, IsStablePrimeSet V Q ∧
      ∀ P : Finset ℕ, IsPrimeSet P →
        Module.finrank ℂ (primeAvoidingSpan V Q) ≤ Module.finrank ℂ (primeAvoidingSpan V P) := by
  classical
  let HasDimension (d : ℕ) : Prop :=
    ∃ Q : Finset ℕ, IsPrimeSet Q ∧ Module.finrank ℂ (primeAvoidingSpan V Q) = d
  have hex : ∃ d, HasDimension d :=
    ⟨_, ∅, by simp [IsPrimeSet, CoreSpec.IsPrimeSet], rfl⟩
  obtain ⟨Q, hQ, hd⟩ := Nat.find_spec hex
  have hmin (P : Finset ℕ) (hP : IsPrimeSet P) :
      Module.finrank ℂ (primeAvoidingSpan V Q) ≤ Module.finrank ℂ (primeAvoidingSpan V P) :=
    hd.symm ▸ Nat.find_min' hex (show HasDimension _ from ⟨P, hP, rfl⟩)
  exact ⟨Q, ⟨hQ, fun P hP hQP =>
    Submodule.eq_of_le_of_finrank_le (primeAvoidingSpan_antitone V hQP) (hmin P hP)⟩, hmin⟩

theorem isStablePrimeSet_mono (V : ℕ → A) (Q P : Finset ℕ)
    (hQ : IsStablePrimeSet V Q) (hP : IsPrimeSet P) (hQP : Q ⊆ P) :
    IsStablePrimeSet V P ∧ primeAvoidingSpan V P = primeAvoidingSpan V Q := by
  have h := hQ.2 P hP hQP
  refine ⟨⟨hP, fun R hR hPR => ?_⟩, h⟩
  exact (hQ.2 R hR (hQP.trans hPR)).trans h.symm

private theorem avoids_one {P : Finset ℕ} (hP : IsPrimeSet P) : Avoids 1 P :=
  fun p hp => (hP p hp).not_dvd_one

theorem exists_stableSubalgebra (V : ℕ → A) (Q : Finset ℕ)
    (hV : IsMultiplicative V) (hQ : IsStablePrimeSet V Q) :
    ∃ W : Subalgebra ℂ A, W.toSubmodule = primeAvoidingSpan V Q := by
  classical
  let U := primeAvoidingSpan V Q
  have hmul_gen (u : ℕ) (hu : 0 < u) (hua : Avoids u Q) (y : A) (hy : y ∈ U) :
      V u * y ∈ U := by
    let P := Q ∪ u.primeFactors
    have hQP : Q ⊆ P := Finset.subset_union_left
    have hP : IsPrimeSet P := by
      intro p hp
      exact (Finset.mem_union.mp hp).elim (hQ.1 p) Nat.prime_of_mem_primeFactors
    have hspan : primeAvoidingSpan V P = U := hQ.2 P hP hQP
    have hle : primeAvoidingSpan V P ≤ U.comap (LinearMap.mulLeft ℂ (V u)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, hva, rfl⟩
      have huv : u.Coprime v := by
        by_contra h
        obtain ⟨p, hp, hpu, hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
        exact hva p (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpu, hu.ne'⟩)) hpv
      change V u * V v ∈ U
      rw [← hV.2 u v hu hv huv]
      apply value_mem_primeAvoidingSpan V (Nat.mul_pos hu hv)
      intro p hp hd
      exact ((hQ.1 p hp).dvd_mul.mp hd).elim (hua p hp) (hva p (hQP hp))
    exact hle (hspan.symm ▸ hy)
  have hmul {x y : A} (hx : x ∈ U) (hy : y ∈ U) : x * y ∈ U := by
    have hle : U ≤ U.comap (LinearMap.mulRight ℂ y) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u, hu, hua, rfl⟩
      exact hmul_gen u hu hua y hy
    exact hle hx
  have hone : (1 : A) ∈ U := by
    rw [← hV.1]
    exact value_mem_primeAvoidingSpan V Nat.one_pos (avoids_one hQ.1)
  let W : Subalgebra ℂ A :=
    { carrier := U
      mul_mem' := hmul
      one_mem' := hone
      add_mem' := U.add_mem
      zero_mem' := U.zero_mem
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact U.smul_mem c hone }
  exact ⟨W, rfl⟩

private theorem primeFreePart_eq_of_avoids {P : Finset ℕ} {n : ℕ}
    (hP : IsPrimeSet P) (hn : 0 < n) (ha : Avoids n P) : primeFreePart P n = n :=
  (primeParts_unique P n 1 n hP hn (one_mul n)
    (fun _ hp hd => (hp.not_dvd_one hd).elim) ha).2.symm

omit [CommRing A] [Algebra ℂ A] in
theorem primeReducedMap_of_avoids (V : ℕ → A) (P : Finset ℕ) (n : ℕ)
    (hP : IsPrimeSet P) (hn : 0 < n) (ha : Avoids n P) : primeReducedMap V P n = V n :=
  congrArg V (primeFreePart_eq_of_avoids hP hn ha)

theorem primeReducedMap_lift (V : ℕ → A) (Q : Finset ℕ)
    (hV : IsMultiplicative V) (hQ : IsStablePrimeSet V Q)
    (W : Subalgebra ℂ A) (hW : W.toSubmodule = primeAvoidingSpan V Q)
    (P : Finset ℕ) (hP : IsPrimeSet P) (hQP : Q ⊆ P) :
    ∃ G : ℕ → W, IsMultiplicative G ∧
      (∀ n : ℕ, 0 < n → (G n : A) = primeReducedMap V P n) ∧
      (∀ n : ℕ, 0 < n → V n = V (primePart P n) * (G n : A)) := by
  have hspan : W.toSubmodule = primeAvoidingSpan V P :=
    hW.trans (hQ.2 P hP hQP).symm
  have hmem (n : ℕ) (hn : 0 < n) : primeReducedMap V P n ∈ W := by
    obtain ⟨_, hv, _, ha, _, _⟩ := primeParts_spec P n hP hn
    apply W.mem_toSubmodule.mp
    rw [hspan]
    exact value_mem_primeAvoidingSpan V hv ha
  let G (n : ℕ) : W := if hn : 0 < n then ⟨primeReducedMap V P n, hmem n hn⟩ else 1
  have hG (n : ℕ) (hn : 0 < n) : (G n : A) = primeReducedMap V P n := by
    simp [G, hn]
  refine ⟨G, ⟨?_, ?_⟩, hG, ?_⟩
  · apply Subtype.ext
    change (G 1 : A) = 1
    rw [hG 1 Nat.one_pos, primeReducedMap_of_avoids V P 1 hP Nat.one_pos (avoids_one hP), hV.1]
  · intro m n hm hn hcop
    obtain ⟨_, hm', _, _, _, hms⟩ := primeParts_spec P m hP hm
    obtain ⟨_, hn', _, _, _, hns⟩ := primeParts_spec P n hP hn
    have hdiv (k : ℕ) (hk : primePart P k * primeFreePart P k = k) :
        primeFreePart P k ∣ k :=
      ⟨primePart P k, hk.symm.trans (Nat.mul_comm _ _)⟩
    have hcop' := (hcop.of_dvd_left (hdiv m hms)).of_dvd_right (hdiv n hns)
    apply Subtype.ext
    change (G (m * n) : A) = (G m : A) * (G n : A)
    rw [hG _ (Nat.mul_pos hm hn), hG m hm, hG n hn]
    change V (primeFreePart P (m * n)) = V (primeFreePart P m) * V (primeFreePart P n)
    rw [(primeParts_mul P m n hP hm hn).2, hV.2 _ _ hm' hn' hcop']
  · intro n hn
    obtain ⟨hs, hv, _, _, hc, hsplit⟩ := primeParts_spec P n hP hn
    rw [hG n hn]
    exact (congrArg V hsplit).symm.trans (hV.2 _ _ hs hv hc)

end

end ArithmeticShiftLaws
