import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCharacter
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
open KTheoryFoundations
open scoped MonoidAlgebra
namespace JointTopology.Surgery.SCharacter

universe u
variable {G : Type u} [Group G]

private def modulus : ℂˣ →* {r : ℝ // 0 < r} where
  toFun z := ⟨‖z.val‖, norm_pos_iff.mpr z.ne_zero⟩
  map_one' := Subtype.ext (norm_one (α := ℂ))
  map_mul' z w := Subtype.ext (norm_mul z.val w.val)

private def absDet (f : ℤ[G] →+* ℂ) :=
  modulus.comp ((KOne.det ℂ).comp (KOne.map f))

private theorem onMatrix (f : ℤ[G] →+* ℂ) {n : ℕ} (A : FiniteGL ℤ[G] n) :
    (absDet f (KOne.of (StableGL.ofFinite n A))).val = ‖(A.val.map f).det‖ := by
  change ‖(KOne.det ℂ (KOne.map f (KOne.of (StableGL.ofFinite n A)))).val‖ = _
  rw [KOne.map_ofFinite, KOne.det_of, StableGL.det_ofFinite, FiniteGL.det_val]
  rfl

private theorem onUnit (f : ℤ[G] →+* ℂ) (a : (ℤ[G])ˣ) :
    (absDet f (KOne.of (StableGL.ofUnit ℤ[G] a))).val = ‖f a.val‖ := by
  rw [← StableGL.ofFinite_unitDiagonal (show 1 ≤ 1 from le_rfl) a, onMatrix,
    Matrix.det_fin_one, Matrix.map_apply, FiniteGL.unitDiagonal_val, Matrix.diagonal_apply_eq]
  rfl

theorem exists_character : Expected.Character.{u} := by
  intro G inst t hcard ht
  let z : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 5))
    (Complex.exp_ne_zero _)
  have hz : orderOf z ∣ orderOf t := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ht, hcard, orderOf_dvd_iff_pow_eq_one]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    simpa [z] using (Complex.isPrimitiveRoot_exp 5 (by decide)).pow_eq_one
  let ρ := monoidHomOfForallMemZpowers ht hz
  let ψ := (Units.coeHom ℂ).comp ρ
  let f := (MonoidAlgebra.lift ℤ ℂ G ψ).toRingHom
  have hf (g : G) (a : ℤ) : f (MonoidAlgebra.single g a) = (a : ℂ) * (ρ g).val := by
    change MonoidAlgebra.lift ℤ ℂ G ψ (MonoidAlgebra.single g a) = _
    rw [MonoidAlgebra.lift_single, zsmul_eq_mul]
    rfl
  have hnorm (g : G) : ‖(ρ g).val‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one (n := Nat.card G) _ (by rw [hcard]; decide)
    change ψ g ^ Nat.card G = 1
    rw [← map_pow, pow_card_eq_one', map_one]
  have hs : ∀ a, absDet f (WhiteheadGroup.signedClass G a) = 1 := by
    rintro ⟨s, g⟩
    apply Subtype.ext
    change (absDet f (KOne.of (StableGL.ofUnit ℤ[G]
      (WhiteheadGroup.signedUnit G (s, g))))).val = 1
    rw [onUnit, WhiteheadGroup.signedUnit_val, hf, norm_mul, hnorm]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  obtain ⟨χ, hχ, _⟩ := WhiteheadGroup.factorsThrough G _ (absDet f) hs
  have hproj (x) : χ (WhiteheadGroup.mk G x) = absDet f x := DFunLike.congr_fun hχ x
  refine ⟨ρ, f, absDet f, χ, ?_, hf, fun _ => rfl, hs, hχ, ?_, ?_, ?_⟩
  · exact congrArg Units.val (monoidHomOfForallMemZpowers_apply_gen ht hz)
  · intro n A
    rw [Whitehead.matrixClass, hproj, onMatrix]
  · intro n m h A
    rw [← onMatrix, ← onMatrix, StableGL.ofFinite_blockGL]
  · intro a
    rw [hproj, onUnit]

end JointTopology.Surgery.SCharacter
