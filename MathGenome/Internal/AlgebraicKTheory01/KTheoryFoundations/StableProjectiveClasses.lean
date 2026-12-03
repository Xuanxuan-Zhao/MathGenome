import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ProjectiveSummands
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ProjectiveKZero
import Mathlib.Logic.Equiv.Fin.Basic

/-! Free representatives and stable isomorphism in the projective Grothendieck group. -/

universe u v w

namespace KTheoryFoundations.KZero

open MulOpposite
open FiniteProjective (freeColumns directSum)

variable {R : Type u} [Ring R]

private theorem exists_free_complement (P : FiniteProjective.{u,u} R) :
    ∃ (n : ℕ) (Q : FiniteProjective.{u,u} R),
      ProjectiveClass.of P + ProjectiveClass.of Q = ProjectiveClass.of (freeColumns R n) := by
  obtain ⟨n, Q, hPQ⟩ := (projective_iff_exists_finiteProjective_summand R P.obj).mp P.property.2
  refine ⟨n, Q, ?_⟩
  rw [← ProjectiveClass.of_directSum]
  exact (ProjectiveClass.of_eq_iff _ _).2 hPQ

/-- Every element of `KZero R` is a projective class minus a finite free class. -/
theorem exists_sub_free (R : Type u) [Ring R] (x : KZero R) :
    ∃ (P : FiniteProjective.{u,u} R) (n : ℕ), x = of P - of (freeColumns R n) := by
  obtain ⟨a, b, hx⟩ := MonoidCompletion.exists_mk x
  obtain ⟨P, rfl⟩ := ProjectiveClass.of_surjective a
  obtain ⟨Q, rfl⟩ := ProjectiveClass.of_surjective b
  obtain ⟨n, Q', hQ⟩ := exists_free_complement Q
  have hfree : of Q + of Q' = of (freeColumns R n) := by
    simpa only [of, map_add] using congrArg (ofClass (R := R)) hQ
  refine ⟨directSum P Q', n, ?_⟩
  rw [hx, MonoidCompletion.mk_eq_sub, of_directSum, ← hfree]
  change of P - of Q = of P + of Q' - (of Q + of Q')
  rw [add_sub_add_right_eq_sub]

private theorem add_class_eq_iff (P : FiniteProjective.{u,v} R) (Q : FiniteProjective.{u,w} R)
    (T : FiniteProjective.{u,u} R) :
    ProjectiveClass.of P + ProjectiveClass.of T = ProjectiveClass.of Q + ProjectiveClass.of T ↔
      Nonempty ((P.obj × T.obj) ≃ₗ[Rᵐᵒᵖ] (Q.obj × T.obj)) := by
  obtain ⟨P', hP⟩ := ProjectiveClass.of_surjective (ProjectiveClass.of P)
  obtain ⟨Q', hQ⟩ := ProjectiveClass.of_surjective (ProjectiveClass.of Q)
  obtain ⟨eP⟩ := (ProjectiveClass.of_eq_iff _ _).1 hP
  obtain ⟨eQ⟩ := (ProjectiveClass.of_eq_iff _ _).1 hQ
  let p := eP.prodCongr (LinearEquiv.refl Rᵐᵒᵖ T.obj)
  let q := eQ.prodCongr (LinearEquiv.refl Rᵐᵒᵖ T.obj)
  rw [← hP, ← hQ, ← ProjectiveClass.of_directSum, ← ProjectiveClass.of_directSum,
    ProjectiveClass.of_eq_iff]
  exact ⟨fun ⟨e⟩ => ⟨p.symm.trans (e.trans q)⟩, fun ⟨e⟩ => ⟨p.trans (e.trans q.symm)⟩⟩

/-- Two finite projectives have equal classes exactly when they become isomorphic
after adding the same finite free module. -/
theorem of_eq_iff_stable_iso (P : FiniteProjective.{u,v} R) (Q : FiniteProjective.{u,w} R) :
    of P = of Q ↔ ∃ m : ℕ, Nonempty ((P.obj × (Fin m → R)) ≃ₗ[Rᵐᵒᵖ] (Q.obj × (Fin m → R))) := by
  change MonoidCompletion.of (ProjectiveClass.of P) = MonoidCompletion.of (ProjectiveClass.of Q) ↔ _
  rw [MonoidCompletion.of_eq_of_iff]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨T, rfl⟩ := ProjectiveClass.of_surjective t
    obtain ⟨m, U, hTU⟩ := exists_free_complement T
    refine ⟨m, (add_class_eq_iff P Q (freeColumns R m)).1 ?_⟩
    simpa only [add_assoc, hTU] using congrArg (· + ProjectiveClass.of U) ht
  · rintro ⟨m, e⟩
    exact ⟨ProjectiveClass.of (freeColumns R m), (add_class_eq_iff P Q (freeColumns R m)).2 e⟩

private def freeColumns_add_equiv (R : Type u) [Ring R] (i j : ℕ) :
    ((Fin i → R) × (Fin j → R)) ≃ₗ[Rᵐᵒᵖ] (Fin (i + j) → R) :=
  (LinearEquiv.sumPiEquivProdPi Rᵐᵒᵖ (Fin i) (Fin j) (fun _ => R)).symm.trans
    (LinearEquiv.piCongrLeft' Rᵐᵒᵖ (fun _ => R) finSumFinEquiv)

private theorem of_freeColumns_add (R : Type u) [Ring R] (i j : ℕ) :
    of (freeColumns R (i + j)) = of (freeColumns R i) + of (freeColumns R j) := by
  rw [← of_directSum]
  apply congrArg (ofClass (R := R))
  exact (ProjectiveClass.of_eq_iff _ _).2 ⟨(freeColumns_add_equiv R i j).symm⟩

private theorem freeClassHom_natCast (R : Type u) [Ring R] (n : ℕ) :
    freeClassHom R (n : ℤ) = of (freeColumns R n) := by
  induction n with
  | zero =>
      rw [Nat.cast_zero, map_zero, ← of_zero.{u,u} R]
      apply congrArg (ofClass (R := R))
      exact (ProjectiveClass.of_eq_iff _ _).2 ⟨LinearEquiv.ofSubsingleton _ _⟩
  | succ n ih =>
      rw [Nat.cast_succ, map_add, ih, freeClassHom_one, of_freeColumns_add]
      rfl

/-- The integer multiples of the free class are distinct exactly when finite free
right modules have invariant basis number. -/
theorem freeClassHom_injective_iff (R : Type u) [Ring R] :
    Function.Injective (freeClassHom R) ↔
      ∀ i j : ℕ, ((Fin i → R) ≃ₗ[Rᵐᵒᵖ] (Fin j → R)) → i = j := by
  constructor
  · intro hinj i j e
    apply Int.ofNat.inj
    apply hinj
    change freeClassHom R (i : ℤ) = freeClassHom R (j : ℤ)
    rw [freeClassHom_natCast, freeClassHom_natCast]
    exact congrArg (ofClass (R := R)) ((ProjectiveClass.of_eq_iff _ _).2 ⟨e⟩)
  · intro hIBN
    refine (injective_iff_map_eq_zero (freeClassHom R)).2 ?_
    intro z hz
    let i := z.toNat
    let j := (-z).toNat
    have hz' : (i : ℤ) - (j : ℤ) = z := Int.toNat_sub_toNat_neg z
    have hij : freeClassHom R (i : ℤ) = freeClassHom R (j : ℤ) := by
      apply sub_eq_zero.mp
      rw [← map_sub, hz', hz]
    rw [freeClassHom_natCast, freeClassHom_natCast] at hij
    obtain ⟨m, ⟨e⟩⟩ := (of_eq_iff_stable_iso _ _).1 hij
    have hsum := hIBN (i + m) (j + m)
      ((freeColumns_add_equiv R i m).symm.trans (e.trans (freeColumns_add_equiv R j m)))
    have h : i = j := Nat.add_right_cancel hsum
    rw [← hz', h, sub_self]

end KTheoryFoundations.KZero
