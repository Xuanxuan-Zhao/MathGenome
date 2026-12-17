import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.StableSpan
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.StableIdeal
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace ArithmeticShiftLaws

noncomputable section

abbrev stableForm := @StableIdealSpec.stableForm
abbrev stableIdeal := @StableIdealSpec.stableIdeal
abbrev stableQuotientForm := @StableIdealSpec.stableQuotientForm
abbrev stableQuotientMap := @StableIdealSpec.stableQuotientMap
abbrev stableQuotientRow := @StableIdealSpec.stableQuotientRow

theorem mem_stableIdeal :
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A]
    (V : ℕ → A) (L : A →ₗ[ℂ] ℂ) (Q : Finset ℕ) (W : Subalgebra ℂ A) (w : W),
    w ∈ stableIdeal V L Q W ↔
      ∀ s : ℕ, 0 < s → SupportedOnPrimes s Q → ∀ x : W, L (V s * ↑(x * w)) = 0 := by
  intro A _ _ V L Q W w
  rfl

theorem stableQuotientForm_mk :
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A]
    (V : ℕ → A) (L : A →ₗ[ℂ] ℂ) (Q : Finset ℕ) (W : Subalgebra ℂ A)
    (s : ℕ) (hs : 0 < s) (hsa : SupportedOnPrimes s Q) (x : W),
    stableQuotientForm V L Q W s hs hsa (Ideal.Quotient.mkₐ ℂ (stableIdeal V L Q W) x) =
      L (V s * (x : A)) := by
  intro A _ _ V L Q W s hs hsa x
  rfl

theorem stableQuotientMap_of_avoids :
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A]
    (V : ℕ → A) (L : A →ₗ[ℂ] ℂ) (Q : Finset ℕ) (W : Subalgebra ℂ A)
    (hW : W.toSubmodule = primeAvoidingSpan V Q) (v : ℕ) (_hv : 0 < v) (_hva : Avoids v Q)
    (x : W), (x : A) = V v →
    stableQuotientMap V L Q W hW v = Ideal.Quotient.mkₐ ℂ (stableIdeal V L Q W) x := by
  intro A _ _ V L Q W hW v hv hva x hx
  unfold stableQuotientMap StableIdealSpec.stableQuotientMap
  rw [dite_eq_left ⟨hv, hva⟩]
  exact congrArg _ (Subtype.ext hx.symm)

private theorem value_mem_subalgebra {A : Type*} [CommRing A] [Algebra ℂ A]
    (V : ℕ → A) {P : Finset ℕ} {W : Subalgebra ℂ A}
    (hW : W.toSubmodule = primeAvoidingSpan V P) {v : ℕ}
    (hv : 0 < v) (hva : Avoids v P) : V v ∈ W := by
  apply W.mem_toSubmodule.mp
  rw [hW]
  exact Submodule.subset_span ⟨v, hv, hva, rfl⟩

theorem stableQuotientMap_span :
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A]
    (V : ℕ → A) (L : A →ₗ[ℂ] ℂ) (Q : Finset ℕ) (W : Subalgebra ℂ A)
    (hW : W.toSubmodule = primeAvoidingSpan V Q),
    IsStablePrimeSet V Q → ∀ P : Finset ℕ, IsPrimeSet P → Q ⊆ P →
      primeAvoidingSpan (stableQuotientMap V L Q W hW) P = ⊤ := by
  intro A _ _ V L Q W hW hQ P hP hQP
  let π := Ideal.Quotient.mkₐ ℂ (stableIdeal V L Q W)
  let M := primeAvoidingSpan (stableQuotientMap V L Q W hW) P
  let U := M.comap π.toLinearMap
  have hWP : W.toSubmodule = primeAvoidingSpan V P := hW.trans (hQ.2 P hP hQP).symm
  have hle : W.toSubmodule ≤ U.map W.val.toLinearMap := by
    rw [hWP]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, hva, rfl⟩
    let x : W := ⟨V v, value_mem_subalgebra V hWP hv hva⟩
    refine ⟨x, ?_, rfl⟩
    change π x ∈ M
    rw [← stableQuotientMap_of_avoids V L Q W hW v hv (fun p hp => hva p (hQP hp)) x rfl]
    exact Submodule.subset_span ⟨v, hv, hva, rfl⟩
  apply top_unique
  intro z _
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (stableIdeal V L Q W) z
  have hx : (x : A) ∈ W.toSubmodule := x.property
  obtain ⟨y, hy, hyx⟩ := hle hx
  have h : y = x := Subtype.ext hyx
  exact h ▸ hy

theorem stableQuotientRow_span :
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A) (L : A →ₗ[ℂ] ℂ) (Q : Finset ℕ) (W : Subalgebra ℂ A)
    (hW : W.toSubmodule = primeAvoidingSpan V Q),
    IsStablePrimeSet V Q → ∀ P : Finset ℕ, IsPrimeSet P → Q ⊆ P →
      Submodule.span ℂ {f | ∃ (s : ℕ) (hs : 0 < s) (hsa : SupportedOnPrimes s Q)
        (u : ℕ), 0 < u ∧ Avoids u P ∧ stableQuotientRow V L Q W hW s hs hsa u = f} = ⊤ := by
  intro A _ _ _ V L Q W hW hQ P hP hQP
  let π := Ideal.Quotient.mkₐ ℂ (stableIdeal V L Q W)
  let G := stableQuotientMap V L Q W hW
  let B := W ⧸ stableIdeal V L Q W
  have : FiniteDimensional ℂ W :=
    FiniteDimensional.of_injective W.val.toLinearMap Subtype.val_injective
  have : FiniteDimensional ℂ B := FiniteDimensional.of_surjective π.toLinearMap
    (Ideal.Quotient.mkₐ_surjective ℂ _)
  let R : Set (Module.Dual ℂ B) :=
    {f | ∃ (s : ℕ) (hs : 0 < s) (hsa : SupportedOnPrimes s Q) (u : ℕ),
      0 < u ∧ Avoids u P ∧ stableQuotientRow V L Q W hW s hs hsa u = f}
  have hker : (Submodule.span ℂ R).dualCoannihilator = ⊥ := by
    apply le_antisymm _ bot_le
    intro z hz
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (stableIdeal V L Q W) z
    have hz' : ∀ f ∈ Submodule.span ℂ R, f (π w) = 0 :=
      (Submodule.mem_dualCoannihilator _).mp hz
    change π w = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (mem_stableIdeal V L Q W w).mpr
    intro s hs hsa x
    let ell := stableQuotientForm V L Q W s hs hsa
    let f : B →ₗ[ℂ] ℂ := ell.comp (LinearMap.mulRight ℂ (π w))
    have hf : primeAvoidingSpan G P ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u, hu, hua, rfl⟩
      exact LinearMap.mem_ker.mpr (hz' _ (Submodule.subset_span ⟨s, hs, hsa, u, hu, hua, rfl⟩))
    rw [stableQuotientMap_span V L Q W hW hQ P hP hQP] at hf
    have hx : f (π x) = 0 := LinearMap.mem_ker.mp (hf Submodule.mem_top)
    change ell (π x * π w) = 0 at hx
    rw [← map_mul π, stableQuotientForm_mk V L Q W s hs hsa] at hx
    exact hx
  change Submodule.span ℂ R = ⊤
  calc
    Submodule.span ℂ R = (Submodule.span ℂ R).dualCoannihilator.dualAnnihilator :=
      Subspace.dualCoannihilator_dualAnnihilator_eq.symm
    _ = ⊤ := by rw [hker, Submodule.dualAnnihilator_bot]

theorem stableQuotientForm_apply :
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A]
    (V : ℕ → A) (L : A →ₗ[ℂ] ℂ) (Q : Finset ℕ) (W : Subalgebra ℂ A)
    (hW : W.toSubmodule = primeAvoidingSpan V Q), IsMultiplicative V →
    ∀ (s : ℕ) (hs : 0 < s) (hsa : SupportedOnPrimes s Q)
      (v : ℕ), 0 < v → Avoids v Q →
      stableQuotientForm V L Q W s hs hsa (stableQuotientMap V L Q W hW v) =
        L (V (s * v)) := by
  intro A _ _ V L Q W hW hV s hs hsa v hv hva
  have hcop : s.Coprime v := by
    by_contra h
    obtain ⟨p, hp, hps, hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact hva p (hsa p hp hps) hpv
  let x : W := ⟨V v, value_mem_subalgebra V hW hv hva⟩
  rw [stableQuotientMap_of_avoids V L Q W hW v hv hva x rfl,
    stableQuotientForm_mk V L Q W s hs hsa, hV.2 s v hs hv hcop]

theorem stableIdeal_ne_top :
  ∀ {A : Type} [CommRing A] [Algebra ℂ A]
    (F : ℕ → ℂ) (V : ℕ → A) (L : A →ₗ[ℂ] ℂ)
    (Q : Finset ℕ) (W : Subalgebra ℂ A),
    W.toSubmodule = primeAvoidingSpan V Q → IsPrimeSet Q →
    IsRepresentation F V L → (∃ n : ℕ, 0 < n ∧ F n ≠ 0) →
    stableIdeal V L Q W ≠ ⊤ := by
  intro A _ _ F V L Q W hW hQ hrepr hF htop
  obtain ⟨n, hn, hne⟩ := hF
  obtain ⟨hs, hv, hsa, hva, _, hsplit⟩ := primeParts_spec Q n hQ hn
  let x : W := ⟨V (primeFreePart Q n), value_mem_subalgebra V hW hv hva⟩
  have hx : x ∈ stableIdeal V L Q W := htop.symm ▸ Submodule.mem_top
  have hzero : stableQuotientMap V L Q W hW (primeFreePart Q n) = 0 := by
    rw [stableQuotientMap_of_avoids V L Q W hW _ hv hva x rfl]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have h := stableQuotientForm_apply V L Q W hW hrepr.1 _ hs hsa _ hv hva
  rw [hzero, map_zero, hsplit] at h
  exact hne ((hrepr.2 n hn).trans h.symm)

end
end ArithmeticShiftLaws
