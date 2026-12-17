import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.LocalFactors
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

namespace ArithmeticShiftLaws

universe u

/-- The factor's image in the original algebra is exactly the summand `eⱼ W`. -/
theorem LocalFactorDecomposition.range_embed {W : Type u} [CommRing W] [Algebra ℂ W]
    (D : LocalFactorDecomposition W) (j : Fin D.count) :
    Set.range (D.embed j) = Set.range (fun w => D.idempotent j * w) := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    have hp : D.equiv (D.embed j x) j = x := by
      simp [LocalFactorDecomposition.embed]
    refine ⟨D.embed j x, ?_⟩
    change D.idempotent j * D.embed j x = D.embed j x
    rw [← D.include_project, hp]
    rfl
  · rintro ⟨v, rfl⟩
    exact ⟨D.equiv v j, D.include_project j v⟩

variable {W : Type u} [CommRing W]

/-- Until the powers reach zero, a nilpotent ideal has strictly descending powers. -/
private theorem pow_lt_of_isNilpotent (I : Ideal W) (hI : IsNilpotent I) (n : ℕ)
    (hn : I ^ n ≠ ⊥) : I ^ (n + 1) < I ^ n := by
  refine lt_of_le_of_ne (Ideal.pow_le_pow_right n.le_succ) ?_
  intro h
  have stable : ∀ k : ℕ, I ^ (n + k) = I ^ n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.add_succ, pow_succ, ih, ← pow_succ, h]
  obtain ⟨m, hm⟩ := hI
  apply hn
  rw [← stable m, pow_add, hm, mul_zero]
  rfl

variable [Algebra ℂ W] [FiniteDimensional ℂ W]

/-- Each strict drop uses at least one complex dimension. -/
private theorem ideal_pow_finrank_eq_bot (I : Ideal W) (hI : IsNilpotent I) :
    I ^ Module.finrank ℂ W = ⊥ := by
  let d := Module.finrank ℂ W
  let S (n : ℕ) : Submodule ℂ W := (I ^ n : Ideal W).restrictScalars ℂ
  by_contra hn
  have drop : ∀ n < d, Module.finrank ℂ (S (n + 1)) < Module.finrank ℂ (S n) := by
    intro n hnd
    apply Submodule.finrank_lt_finrank_of_lt
    apply (Submodule.restrictScalars_lt ℂ).2
    apply pow_lt_of_isNilpotent I hI n
    intro hz
    apply hn
    exact le_bot_iff.mp (hz ▸ Ideal.pow_le_pow_right hnd.le)
  have bound : ∀ n ≤ d, Module.finrank ℂ (S n) + n ≤ d := by
    intro n
    induction n with
    | zero => simpa using (Submodule.finrank_le (S 0))
    | succ n ih =>
      intro hn
      have h₁ := ih (Nat.le_of_succ_le hn)
      have h₂ := drop n (Nat.lt_of_succ_le hn)
      omega
  have hd := bound d le_rfl
  have hzero : Module.finrank ℂ (S d) = 0 := by omega
  apply hn
  apply Submodule.restrictScalars_injective ℂ W W
  rw [Submodule.restrictScalars_bot]
  exact Submodule.finrank_eq_zero.mp hzero

/-- The residue map of a maximal-ideal-power quotient, with residue field identified with ℂ. -/
private noncomputable def factorAt (m : MaximalSpectrum W) (b : ℕ) (hb : 0 < b) :
    LocalFactor.{u} := by
  let M := m.asIdeal
  letI : M.IsMaximal := m.isMaximal
  letI : Field (W ⧸ M) := Ideal.Quotient.field M
  let q : W ⧸ M ^ b →ₐ[ℂ] W ⧸ M :=
    Ideal.Quotient.factorₐ ℂ (Ideal.pow_le_self hb.ne')
  let residue : ℂ ≃ₐ[ℂ] W ⧸ M :=
    AlgEquiv.ofBijective (Algebra.ofId ℂ _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let χ := residue.symm.toAlgHom.comp q
  have hker : M.map (Ideal.Quotient.mk (M ^ b)) = RingHom.ker χ.toRingHom := by
    change _ = RingHom.ker (residue.symm.toRingHom.comp q.toRingHom)
    rw [RingHom.ker_equiv_comp]
    exact (Ideal.Quotient.factor_ker (Ideal.pow_le_self hb.ne' : M ^ b ≤ M)).symm
  refine {
    Carrier := W ⧸ M ^ b
    scalar := χ
    ideal := M.map (Ideal.Quotient.mk (M ^ b))
    ideal_eq_ker := hker
    scalar_split := ?_ }
  intro x
  refine ⟨χ x, ?_, ?_⟩
  · rw [hker]
    change χ (x - algebraMap ℂ _ (χ x)) = 0
    simp
  · intro z hz
    rw [hker] at hz
    change χ (x - algebraMap ℂ _ z) = 0 at hz
    rw [map_sub, χ.commutes] at hz
    exact (sub_eq_zero.mp hz).symm

private theorem factorAt_ideal_pow_eq_bot (m : MaximalSpectrum W) (b : ℕ) (hb : 0 < b) :
    (factorAt m b hb).ideal ^ b = ⊥ := by
  change (m.asIdeal.map (Ideal.Quotient.mk (m.asIdeal ^ b))) ^ b = ⊥
  rw [← Ideal.map_pow, Ideal.map_quotient_self]

/-- Lemma 8.3 (local factors), using the Chinese remainder decomposition of an Artinian ring. -/
theorem localFactors : LocalFactorsSpec.LocalFactors.{u} := by
  intro W _ _ _ hb
  classical
  let b := Module.finrank ℂ W
  let : IsArtinianRing W := IsArtinianRing.of_finite ℂ W
  let : Fintype (MaximalSpectrum W) := Fintype.ofFinite _
  let idx := (Fintype.equivFin (MaximalSpectrum W)).symm
  let A (m : MaximalSpectrum W) : LocalFactor.{u} := factorAt m b hb
  have hrad : nilradical W ^ b = ⊥ :=
    ideal_pow_finrank_eq_bot _ IsArtinianRing.isNilpotent_nilradical
  let equiv : W ≃ₐ[ℂ] (∀ j, (A (idx j)).Carrier) :=
    (AlgEquiv.quotientBot ℂ W).symm.trans
      ((Ideal.quotientEquivAlgOfEq ℂ hrad.symm).trans
        (((IsArtinianRing.quotNilradicalPowEquivPi W b).restrictScalars ℂ).trans
          (AlgEquiv.piCongrLeft ℂ (fun m => (A m).Carrier) idx).symm))
  let e (j : Fin (Fintype.card (MaximalSpectrum W))) := equiv.symm (Pi.single j 1)
  have hcoord (j k : Fin (Fintype.card (MaximalSpectrum W))) :
      equiv (e j) k = if k = j then 1 else 0 := by
    by_cases h : k = j
    · subst k
      simp [e]
    · simp [e, h]
  refine ⟨{
    count := Fintype.card (MaximalSpectrum W)
    factor := fun j => A (idx j)
    equiv := equiv
    idempotent := e
    idempotent_coord := hcoord
    idempotent_mul_self := ?_
    idempotent_mul_of_ne := ?_
    sum_idempotent := ?_
    include_project := ?_
    exponent := b
    exponent_pos := hb
    exponent_le := le_rfl
    ideal_pow_eq_bot := fun j => factorAt_ideal_pow_eq_bot (idx j) b hb }⟩
  · intro j
    apply equiv.injective
    funext k
    rw [map_mul]
    change equiv (e j) k * equiv (e j) k = equiv (e j) k
    by_cases h : k = j <;> simp [hcoord, h]
  · intro j k hjk
    apply equiv.injective
    funext l
    rw [map_mul, map_zero]
    change equiv (e j) l * equiv (e k) l = 0
    by_cases h : l = j
    · subst l
      simp [hcoord, hjk]
    · simp [hcoord, h]
  · apply equiv.injective
    funext k
    rw [map_sum, map_one, Finset.sum_apply]
    simp [hcoord]
  · intro j w
    apply equiv.injective
    funext k
    rw [equiv.apply_symm_apply, map_mul]
    change Pi.single (M := fun l => (A (idx l)).Carrier) j (equiv w j) k = equiv (e j) k * equiv w k
    by_cases h : k = j
    · subst k
      simp [hcoord]
    · simp [hcoord, h]

end ArithmeticShiftLaws
