import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C03_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Hilbert17
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Motzkin

namespace JointGeometry.GEO13_C03_01

open MvPolynomial
open Specs.JointGeometry.GEO13 (sumOfSquares weightedSquares)
open scoped BigOperators

theorem weightedRepresentation.{u, v} :
    Specs.JointGeometry.GEO13_C03_01.WeightedRepresentation.{u, v} :=
  GEO13_Hilbert17.hilbert17.{u, v}

theorem unweightedRepresentation : Specs.JointGeometry.GEO13_C03_01.UnweightedRepresentation := by
  intro F _ _ _ _ n f
  let P := MvPolynomial (Fin n) F
  let K := FractionRing P
  let fK := algebraMap P K f
  have hclosure : Specs.JointGeometry.GEO13_RCF.IsRealClosure F F := by
    refine ⟨inferInstance, ?_, ?_⟩
    · intro a b hab
      simpa only [Algebra.algebraMap_self_apply] using hab
    · exact ⟨fun b => by simpa using (isAlgebraic_algebraMap (R := F) (A := F) b)⟩
  have hweighted : (∀ x : Fin n → F, 0 ≤ eval x f) ↔ fK ∈ weightedSquares F K := by
    simpa only [Algebra.algebraMap_self, eval₂_id] using
      (weightedRepresentation hclosure f)
  rw [hweighted]
  change fK ∈ weightedSquares F K ↔ fK ∈ sumOfSquares K
  constructor
  · rintro ⟨m, c, r, hc, he⟩
    have hs (j : Fin m) : ∃ b : F, c j = b ^ 2 :=
      IsRealClosed.exists_eq_pow_of_nonneg (hc j) (by decide : (2 : ℕ) ≠ 0)
    choose b hb using hs
    refine ⟨m, fun j => algebraMap F K (b j) * r j, he.trans ?_⟩
    apply Finset.sum_congr rfl
    intro j _
    rw [hb j, map_pow, mul_pow]
  · rintro ⟨m, r, he⟩
    exact ⟨m, fun _ => 1, r, fun _ => zero_le_one, by simpa using he⟩

theorem motzkinObstruction : Specs.JointGeometry.GEO13_C03_01.MotzkinObstruction := by
  intro R _ _ _ _
  exact ⟨GEO13_Motzkin.motzkin_nonneg, GEO13_Motzkin.motzkin_not_sumOfSquares R⟩

end JointGeometry.GEO13_C03_01
