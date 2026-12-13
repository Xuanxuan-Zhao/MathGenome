import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Moving
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowIntersectionRing
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory SchemeFoundations
open scoped TensorProduct
open Specs.SchemeFoundations.ChowIntersectionRing (GradedChow)
open private moveAgainstTests from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowIntersectionRing

universe u
noncomputable section
namespace GeoVolumeTwo.Moving
open Specs.GeoVolumeTwo.Moving

theorem invariance : invarianceType.{u} :=
  RationalInvarianceOfProperProducts.rationalInvariance

theorem moving : movingType.{u} := by
  intro k _ _ X _ p _ hp n hn
  obtain ⟨hX, _⟩ := invariance p hp n hn
  refine ⟨hX, ?_⟩
  intro ι _ T d a
  exact moveAgainstTests ChowMovingLemma.movingLemma p hp hn T a

/-- Clear the denominators simultaneously, without requiring torsion freeness. -/
theorem singleFraction {A : Type u} [AddCommGroup A] (x : ℚ ⊗[ℤ] A) :
    ∃ (q : ℚ) (a : A), x = q ⊗ₜ[ℤ] a := by
  induction x using TensorProduct.inductionOn with
  | tmul q a => exact ⟨q, a, rfl⟩
  | add x y hx hy =>
    obtain ⟨q, a, rfl⟩ := hx
    obtain ⟨t, b, rfl⟩ := hy
    by_cases ht : t = 0
    · exact ⟨q, a, by simp [ht]⟩
    let r := q / t
    have hd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have h₁ : r.num • (t / r.den) = q := by
      rw [zsmul_eq_mul, ← mul_div_assoc, mul_comm, mul_div_assoc, Rat.num_div_den]
      exact mul_div_cancel₀ q ht
    have h₂ : (r.den : ℤ) • (t / r.den) = t := by
      rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hd]
    refine ⟨t / r.den, r.num • a + (r.den : ℤ) • b, ?_⟩
    rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      h₁, h₂]

theorem movingQ : movingQType.{u} := by
  intro k _ _ X _ p _ hp n hn
  obtain ⟨hX, h⟩ := moving p hp n hn
  refine ⟨hX, ?_⟩
  intro ι _ T d x
  obtain ⟨q, a, rfl⟩ := singleFraction x
  obtain ⟨b, hb, he⟩ := h T d a
  exact ⟨q, b, hb, by rw [he]; rfl⟩

variable {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def rationalPairing (f : A →+ B →+ C) :
    ℚ ⊗[ℤ] A →ₗ[ℚ] ℚ ⊗[ℤ] B →ₗ[ℚ] ℚ ⊗[ℤ] C :=
  let g : A →+ (B →ₗ[ℤ] C) :=
    { toFun := fun a => (f a).toIntLinearMap
      map_zero' := by rw [map_zero]; rfl
      map_add' := by intro x y; rw [map_add]; rfl }
  ((LinearMap.baseChangeHom ℤ ℚ B C).comp g.toIntLinearMap).liftBaseChange ℚ

theorem rationalPairing_tmul (f : A →+ B →+ C) (q t : ℚ) (a : A) (b : B) :
    rationalPairing f (q ⊗ₜ[ℤ] a) (t ⊗ₜ[ℤ] b) = (q*t) ⊗ₜ[ℤ] f a b := by
  change q • (t ⊗ₜ[ℤ] f a b) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul]

theorem invarianceQ : invarianceQType.{u} := by
  intro k _ _ X _ p _ hp n hn
  obtain ⟨hX, R, hR⟩ := ChowIntersectionRing.intersectionRing p hp n hn
  refine ⟨hX, ?_⟩
  intro i j
  let f := DirectSum.gMulHom (GradedChow X n) (i := i) (j := j)
  refine ⟨rationalPairing f, ?_⟩
  intro q t a b hab
  rw [rationalPairing_tmul]
  exact congrArg (fun c => (q*t) ⊗ₜ[ℤ] c) (hR.1 i j a b hab)

end GeoVolumeTwo.Moving
