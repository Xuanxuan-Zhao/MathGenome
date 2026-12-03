import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.DeterminantCalculations
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.DualNumbers
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.DualNumberKOne

/-! The determinant calculation for the dual numbers over a field. -/

universe u

namespace KTheoryFoundations.DualNumberKOne

open DualNumbers (Dual eps)
open TrivSqZeroExt (inl)

variable (k : Type u) [Field k]

private noncomputable def unitFromCoefficients (p : kˣ × Multiplicative k) : (Dual k)ˣ :=
  let x : Dual k := (↑p.1, ↑p.1 * p.2.toAdd)
  have hx : IsUnit x := (TrivSqZeroExt.isUnit_iff_isUnit_fst (x := x)).2 p.1.isUnit
  hx.unit

private theorem unitFromCoefficients_val (p : kˣ × Multiplicative k) :
    (unitFromCoefficients k p : Dual k) = (↑p.1, ↑p.1 * p.2.toAdd) :=
  IsUnit.unit_spec _

private def constantUnit (z : (Dual k)ˣ) : kˣ :=
  Units.map (DualNumbers.constantTerm k).toMonoidHom z

private noncomputable def fromCoefficients : (kˣ × Multiplicative k) ≃* (Dual k)ˣ where
  toFun := unitFromCoefficients k
  invFun z := (constantUnit k z,
    Multiplicative.ofAdd ((↑(constantUnit k z)⁻¹ : k) * (z : Dual k).snd))
  left_inv p := by
    have hconst : constantUnit k (unitFromCoefficients k p) = p.1 := by
      apply Units.ext
      change (unitFromCoefficients k p : Dual k).fst = ↑p.1
      rw [unitFromCoefficients_val]
      rfl
    apply Prod.ext hconst
    change Multiplicative.ofAdd ((↑(constantUnit k (unitFromCoefficients k p))⁻¹ : k) *
      (unitFromCoefficients k p : Dual k).snd) = p.2
    rw [hconst, unitFromCoefficients_val, TrivSqZeroExt.snd_mk, ← mul_assoc]
    simp
  right_inv z := by
    apply Units.ext
    rw [unitFromCoefficients_val]
    apply TrivSqZeroExt.ext
    · rfl
    · change (↑(constantUnit k z) : k) *
        ((↑(constantUnit k z)⁻¹ : k) * (z : Dual k).snd) = (z : Dual k).snd
      simp
  map_mul' p q := by
    apply Units.ext
    simp only [unitFromCoefficients_val, Units.val_mul]
    apply TrivSqZeroExt.ext
    · rfl
    · change ((↑p.1 : k) * ↑q.1) * (p.2.toAdd + q.2.toAdd) =
        ↑p.1 * (↑q.1 * q.2.toAdd) + (↑p.1 * p.2.toAdd) * ↑q.1
      rw [mul_add]
      ac_rfl

theorem calculation : Specs.DualNumberKOne.Calculation := by
  intro k _
  obtain ⟨detEquiv, hdet, _⟩ := DeterminantCalculations.semilocalDeterminantEquivalence (Dual k)
  let units := (fromCoefficients k).symm
  refine ⟨units, detEquiv.trans units, ?_, ?_⟩
  · intro a b
    change (unitFromCoefficients k (a, Multiplicative.ofAdd b) : Dual k) =
      inl (a : k) * (1 + inl b * eps k)
    rw [unitFromCoefficients_val]
    apply TrivSqZeroExt.ext <;>
      simp only [TrivSqZeroExt.fst_mul, DualNumber.snd_mul, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, DualNumber.fst_eps, DualNumber.snd_eps,
        TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk, toAdd_ofAdd, mul_zero, mul_one, add_zero, zero_add]
  · intro x
    exact congrArg units (hdet x)

end KTheoryFoundations.DualNumberKOne
