import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Realize

namespace LocalUniformity.LastCSSpec

open InvMultidegreeDataSpec InvRankDataSpec InvSizeSpec RealizeSpec

/-- With the ambient ordinary degree bounded in advance, the correlation
gives one coordinate of a single controlled diagonal unit vector. -/
def statement : Prop :=
  ∀ t k C : ℕ, 1 ≤ t → ∃ D length : ℕ,
    ∀ (A : ℝ) (N : ℕ) (f : IntegerSequence) (H : Finset ℕ) (φ : ShiftTest.{0,0} t),
      2 ≤ A → LongEnough A length N → φ.ambientDegree ≤ k →
      PostReductionOn A C N f H φ →
      ∃ (G : NilpotentLieGroup.{0,0}) (M : FilteredNilmanifold G (t + 1))
        (d m : ℕ) (B : AdaptedIntegralBasis M d) (q : M.AdaptedPolynomial)
        (F : M.Quotient → EuclideanSpace ℂ (Fin m)) (a : Fin m),
        ControlledCount A D d ∧ B.structureConstantsHeightAtMost (Q A D) ∧
        ControlledVectorObservable B A D F ∧ IsUnitVectorObservable F ∧
        precision A D ≤ CubeSpec.intervalGowers (t + 1) ⟨0, (N : ℝ)⟩
          (fun n => f n * F (QuotientGroup.mk (q.eval M (n : ℝ))) a)

end LocalUniformity.LastCSSpec
