import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.NilpotentIdempotentLift
import Mathlib.RingTheory.Idempotents

namespace KTheoryFoundations

private theorem matrix_pow_entry_mem_ideal_pow {R : Type*} [Ring R]
    {I : Ideal R} {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : ∀ i j, A i j ∈ I) (k : ℕ) : ∀ i j, (A ^ k) i j ∈ I ^ k := by
  induction k with
  | zero =>
      intro i j
      rw [Submodule.pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
  | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply, Submodule.pow_succ]
      exact Submodule.sum_mem _ fun l _ => Ideal.mul_mem_mul (ih i l) (hA l j)

/-- Every idempotent matrix over a quotient by a nilpotent two-sided ideal
is the entrywise reduction of an idempotent matrix over the original ring. -/
theorem exists_matrix_idempotent_lift {R : Type*} [Ring R] (I : Ideal R)
    [I.IsTwoSided] (hI : IsNilpotent I) (n : ℕ)
    (e : Matrix (Fin n) (Fin n) (R ⧸ I)) (he : IsIdempotentElem e) :
    ∃ E : Matrix (Fin n) (Fin n) R,
      IsIdempotentElem E ∧ (Ideal.Quotient.mk I).mapMatrix E = e := by
  let f : Matrix (Fin n) (Fin n) R →+* Matrix (Fin n) (Fin n) (R ⧸ I) :=
    (Ideal.Quotient.mk I).mapMatrix
  change ∃ E, IsIdempotentElem E ∧ f E = e
  apply exists_isIdempotentElem_eq_of_ker_isNilpotent f _ e _ he
  · intro A hA
    have hentries (i j : Fin n) : A i j ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.mp
        (congrArg (fun M : Matrix (Fin n) (Fin n) (R ⧸ I) => M i j)
          (RingHom.mem_ker.mp hA))
    obtain ⟨k, hk⟩ := hI
    refine ⟨k, Matrix.ext fun i j => ?_⟩
    have h := matrix_pow_entry_mem_ideal_pow hentries k i j
    rw [hk] at h
    exact Ideal.mem_bot.mp h
  · refine ⟨fun i j => Quotient.out (e i j), Matrix.ext fun i j => ?_⟩
    exact Ideal.Quotient.mk_out (e i j)

end KTheoryFoundations
