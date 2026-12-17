import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FiniteCoordinates
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeSpaces
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.TensorProduct.Finite

namespace ArithmeticShiftLaws

open scoped BigOperators TensorProduct Nat
open Module

noncomputable section

/-- Split off a vector whose distinguished coordinate is one. The kernel of
the coordinate map becomes the square-zero ideal. -/
private def pointedSquareZeroEquiv {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : E →ₗ[ℂ] ℂ) (e : E) (he : c e = 1) :
    E ≃ₗ[ℂ] TrivSqZeroExt ℂ c.ker where
  toFun x := (c x, ⟨x - c x • e, by simp [LinearMap.mem_ker, he]⟩)
  invFun y := y.fst • e + y.snd.val
  left_inv x := by
    change c x • e + (x - c x • e) = x
    abel
  right_inv y := by
    have hz : c y.snd.val = 0 := y.snd.property
    have h : c (y.fst • e + y.snd.val) = y.fst := by simp [hz, he]
    apply TrivSqZeroExt.ext
    · exact h
    · apply Subtype.ext
      change y.fst • e + y.snd.val - c (y.fst • e + y.snd.val) • e = y.snd.val
      rw [h]
      abel
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add c x y
    · apply Subtype.ext
      change x + y - c (x + y) • e = (x - c x • e) + (y - c y • e)
      rw [map_add, add_smul]
      abel
  map_smul' a x := by
    apply TrivSqZeroExt.ext
    · exact map_smul c a x
    · apply Subtype.ext
      change a • x - c (a • x) • e = a • (x - c x • e)
      rw [map_smul, smul_sub, smul_smul]
      rfl

private theorem pointedSquareZeroEquiv_unit {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : E →ₗ[ℂ] ℂ) (e : E) (he : c e = 1) :
    pointedSquareZeroEquiv c e he e = 1 := by
  apply TrivSqZeroExt.ext
  · exact he
  · apply Subtype.ext
    change e - c e • e = 0
    simp [he]

private def HasTable {W : Type} [CommRing W] [Algebra ℂ W]
    (F : ℕ → ℂ) (Q : Finset ℕ) (T : ℕ → W) (forms : ℕ → W →ₗ[ℂ] ℂ) : Prop :=
  T 1 = 1 ∧
  (∀ m n : ℕ, 0 < m → 0 < n → Avoids m Q → Avoids n Q →
    m.Coprime n → T (m * n) = T m * T n) ∧
  ∀ s v : ℕ, 0 < s → 0 < v → SupportedOnPrimes s Q → Avoids v Q →
    F (s * v) = forms s (T v)

/-- Absorb one exceptional prime into the coefficient algebra. -/
private theorem absorbPrime (F : ℕ → ℂ) (r p : ℕ) (Q : Finset ℕ)
    (hp : p.Prime) (hpQ : p ∉ Q)
    (hr : coprimeRank F ≤ (r : ℕ∞))
    (W : Type) [CommRing W] [Algebra ℂ W] [FiniteDimensional ℂ W]
    (T : ℕ → W) (forms : ℕ → W →ₗ[ℂ] ℂ)
    (ht : HasTable F (insert p Q) T forms) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (_ : FiniteDimensional ℂ A),
      finrank ℂ A = finrank ℂ W * finrank ℂ (PrimeSpace F p) ∧
      ∃ (U : ℕ → A) (newForms : ℕ → A →ₗ[ℂ] ℂ), HasTable F Q U newForms := by
  classical
  let := primeSpace_finite F p r hp hr
  obtain ⟨S, b, h0, hb⟩ := exists_primeSpace_basis F p
  let i0 : S := ⟨0, h0⟩
  let c := b.coord i0
  have hc : c (primeSpaceUnit F p) = 1 := by
    change c (primeSpaceLabel F p 0) = 1
    rw [← hb i0]
    simp [c]
  let E := TrivSqZeroExt ℂ c.ker
  let e : PrimeSpace F p ≃ₗ[ℂ] E :=
    pointedSquareZeroEquiv c (primeSpaceUnit F p) hc
  have e0 : e (primeSpaceLabel F p 0) = 1 := pointedSquareZeroEquiv_unit _ _ _
  let : FiniteDimensional ℂ E := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  let : Module.Free ℂ E := Module.Free.of_basis (b.map e)
  let A := W ⊗[ℂ] E
  have hdim : finrank ℂ A = finrank ℂ W * finrank ℂ (PrimeSpace F p) := by
    change finrank ℂ (W ⊗[ℂ] E) = _
    rw [Module.finrank_tensorProduct, ← e.finrank_eq]
  let U : ℕ → A := fun v => T (ordCompl[p] v) ⊗ₜ[ℂ] e (primeSpaceLabel F p (v.factorization p))
  let extension (s : ℕ) : PrimeSpace F p →ₗ[ℂ] (W →ₗ[ℂ] ℂ) :=
    b.constr ℂ (fun i => forms (s * p ^ (i : ℕ)))
  let newForms (s : ℕ) : A →ₗ[ℂ] ℂ :=
    TensorProduct.lift ((extension s).comp e.symm.toLinearMap).flip
  have avoidCompl (v : ℕ) (hv : 0 < v) (hav : Avoids v Q) :
      Avoids (ordCompl[p] v) (insert p Q) := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Nat.not_dvd_ordCompl hp hv.ne'
    · exact fun hd => hav q hq (hd.trans (Nat.ordCompl_dvd _ _))
  refine ⟨A, inferInstance, inferInstance, inferInstance, hdim, U, newForms, ?_, ?_, ?_⟩
  · change T (ordCompl[p] 1) ⊗ₜ[ℂ] e (primeSpaceLabel F p ((1 : ℕ).factorization p)) = 1
    simp [e0, ht.1, Algebra.TensorProduct.one_def]
  · intro m n hm hn ham han hmn
    change T (ordCompl[p] (m * n)) ⊗ₜ[ℂ] e (primeSpaceLabel F p ((m * n).factorization p))
      = (T (ordCompl[p] m) ⊗ₜ[ℂ] e (primeSpaceLabel F p (m.factorization p))) *
        (T (ordCompl[p] n) ⊗ₜ[ℂ] e (primeSpaceLabel F p (n.factorization p)))
    have hm' := Nat.ordCompl_pos p hm.ne'
    have hn' := Nat.ordCompl_pos p hn.ne'
    have hco := (hmn.of_dvd_left (Nat.ordCompl_dvd m p)).of_dvd_right (Nat.ordCompl_dvd n p)
    have tmul_mul (B : Type) [CommRing B] [Algebra ℂ B] (a₁ a₂ : W) (b₁ b₂ : B) :
        (a₁ ⊗ₜ[ℂ] b₁) * (a₂ ⊗ₜ[ℂ] b₂) = (a₁ * a₂) ⊗ₜ[ℂ] (b₁ * b₂) :=
      Algebra.TensorProduct.tmul_mul_tmul _ _ _ _
    rw [Nat.ordCompl_mul, ht.2.1 _ _ hm' hn' (avoidCompl _ hm ham) (avoidCompl _ hn han) hco,
      tmul_mul E, Nat.factorization_mul hm.ne' hn.ne', Finsupp.add_apply]
    by_cases hpm : p ∣ m
    · have hpn : ¬p ∣ n := fun hd => hp.not_dvd_one (hmn.gcd_eq_one ▸ Nat.dvd_gcd hpm hd)
      rw [Nat.factorization_eq_zero_of_not_dvd hpn, add_zero, e0, mul_one]
    · rw [Nat.factorization_eq_zero_of_not_dvd hpm, zero_add, e0, one_mul]
  · intro s v hs hv hsup hav
    let w := ordCompl[p] v
    have hw : 0 < w := Nat.ordCompl_pos p hv.ne'
    have hsnp : ¬p ∣ s := fun hd => hpQ (hsup p hp hd)
    let x : PrimeSliceIndex p :=
      ⟨⟨s * w, Nat.mul_pos hs hw⟩, fun hd =>
        (hp.dvd_mul.mp hd).elim hsnp (Nat.not_dvd_ordCompl hp hv.ne')⟩
    have eval_eq :
        (LinearMap.applyₗ (R := ℂ) (T w)).comp (extension s) =
          (LinearMap.proj x).comp (primeSpaceToSlice F p) := by
      apply b.ext
      intro i
      have hsupport : SupportedOnPrimes (s * p ^ (i : ℕ)) (insert p Q) := by
        intro q hq hd
        rcases hq.dvd_mul.mp hd with hd | hd
        · exact Finset.mem_insert_of_mem (hsup q hq hd)
        · exact Finset.mem_insert.mpr (Or.inl (Nat.prime_eq_prime_of_dvd_pow hq hp hd))
      have h := ht.2.2 _ _ (Nat.mul_pos hs (pow_pos hp.pos _)) hw hsupport (avoidCompl _ hv hav)
      change ((extension s) (b i)) (T w) = primeSpaceToSlice F p (b i) x
      have hform : extension s (b i) = forms (s * p ^ (i : ℕ)) :=
        b.constr_basis ℂ _ _
      rw [hform, hb, primeSpaceToSlice_label]
      simpa [PrimeSpacesSpec.primeSlice, x, mul_left_comm, mul_assoc] using h.symm
    have h := LinearMap.congr_fun eval_eq (primeSpaceLabel F p (v.factorization p))
    change extension s (primeSpaceLabel F p (v.factorization p)) (T w) =
      primeSpaceToSlice F p (primeSpaceLabel F p (v.factorization p)) x at h
    change F (s * v) =
      extension s (e.symm (e (primeSpaceLabel F p (v.factorization p)))) (T w)
    rw [e.symm_apply_apply, h, primeSpaceToSlice_label]
    change F (s * v) = F (p ^ v.factorization p * (s * w))
    rw [← mul_left_comm, Nat.ordProj_mul_ordCompl_eq_self]

theorem finiteExceptionalCoordinates : FiniteCoordinatesSpec.finiteExceptionalCoordinatesStatement := by
  classical
  intro F r Q
  induction Q using Finset.induction_on with
  | empty =>
    intro W _ _ _ hF _ _ T forms hT hmul htab
    have hrep : IsRepresentation F T (forms 1) := by
      refine ⟨⟨hT, fun m n hm hn => hmul m n hm hn (by simp [CoreSpec.Avoids])
        (by simp [CoreSpec.Avoids])⟩, ?_⟩
      intro n hn
      simpa [observe, CoreSpec.observe] using htab 1 n (by decide) hn
        (fun p hp hd => (hp.not_dvd_one hd).elim)
        (by simp [CoreSpec.Avoids])
    obtain ⟨n, hn, hFn⟩ := hF
    have hne : T n ≠ 0 := by
      intro hz
      apply hFn
      have h := hrep.2 n hn
      change F n = forms 1 (T n) at h
      rw [h, hz, map_zero]
    let : Nontrivial W := ⟨⟨T n, 0, hne⟩⟩
    exact ⟨finrank ℂ W, finrank_pos, by simp, W, ‹CommRing W›, ‹Algebra ℂ W›,
      ‹FiniteDimensional ℂ W›, rfl, T, forms 1, hrep⟩
  | insert p Q hpQ ih =>
    intro W _ _ _ hF hr hQ T forms hone hmul htab
    have hp := hQ p (Finset.mem_insert_self p Q)
    have hQ' : IsPrimeSet Q := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    obtain ⟨A, _, _, _, hdim, U, newForms, hU, hUmul, hUtab⟩ :=
      absorbPrime F r p Q hp hpQ hr W T forms ⟨hone, hmul, htab⟩
    obtain ⟨k, hk, hkle, hrep⟩ := ih A hF hr hQ' U newForms hU hUmul hUtab
    refine ⟨k, hk, ?_, hrep⟩
    simpa [hdim, Finset.prod_insert hpQ, mul_assoc] using hkle

end

end ArithmeticShiftLaws
