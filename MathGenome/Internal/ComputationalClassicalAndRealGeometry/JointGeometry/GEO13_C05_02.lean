import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C05_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Comparison
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PolynomialGrowth
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Pure

namespace JointGeometry.GEO13_C05_02

open Set OrderedRing
open Specs.JointGeometry.GEO13_OMin

private theorem pure_isPolynomiallyBounded
    (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] :
    IsPolynomiallyBounded (pureExpansion F) := by
  intro q hq
  let S : Set (Fin 1 → F) := {x | x 0 ∈ Ioi (0 : F)}
  let f : S → F := fun x => q (x.val 0)
  have hsemi := (GEO13_Pure.definableIffSemialgebraic
    {z : Fin 2 → F | q (z 0) = z 1}).mp hq
  obtain ⟨φ, hφ, hreal⟩ := hsemi
  have hf : IsSemialgebraicMap (fun x (_ : Fin 1) => f x) := by
    refine ⟨.conj (.atom .positive (.var 0)) φ, ?_, ?_⟩
    · simpa [Formula.IsQF, Formula.isQF] using hφ
    · intro z
      change (∃ x : S, Fin.append x.val (fun _ : Fin 1 => f x) = z) ↔
        0 < z 0 ∧ φ.realize (RingHom.id F) z
      rw [← hreal z]
      change _ ↔ 0 < z 0 ∧ q (z 0) = z 1
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.property, rfl⟩
      · rintro ⟨hz, he⟩
        refine ⟨⟨fun _ => z 0, hz⟩, ?_⟩
        funext i
        fin_cases i
        · rfl
        · exact he
  obtain ⟨N, hN, b, hb, hbound⟩ :=
    GEO13_PolynomialGrowth.semialgebraic_polynomial_growth (0 : F) f hf
  refine ⟨N, hN, b, ?_⟩
  intro t ht
  exact hbound ⟨fun _ => t, hb.trans_lt ht⟩ ht

theorem semialgebraic_power_inequality : Specs.JointGeometry.GEO13_C05_02.PowerInequality := by
  classical
  intro F _ _ _ _ n X f g hclosed hbounded hX hf hg hcf hcg hzero
  by_cases hne : X.Nonempty
  · exact GEO13.definable_power_comparison (pureExpansion F) (GEO13_Pure.pureIsOMinimal F)
      (pure_isPolynomiallyBounded F)
      ⟨(GEO13_Pure.definableIffSemialgebraic X).mpr hX, hclosed, hne, hbounded,
        (GEO13_Pure.definableMapIffSemialgebraicMap _).mpr hf,
        (GEO13_Pure.definableMapIffSemialgebraicMap _).mpr hg,
        hcf, hcg, hzero⟩
  · exact ⟨1, 1, Nat.zero_lt_one, zero_lt_one, fun x => (hne ⟨x.val, x.property⟩).elim⟩

end JointGeometry.GEO13_C05_02
