import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CechDescent

open CategoryTheory TopologicalSpace
universe u
namespace FourVolumes.AN05.Cech.Lifting

def liftType : Prop :=
  ∀ {X : TopCat.{u}} [CompactSpace X] [MetrizableSpace X] {A B : AbSheaf X}
    (f : A ⟶ B), abEpi f → ∀ (U : Cover X) (k : ℕ) (a : Raw U B), Good k a → 0 < k →
      ∃ (V : Cover X) (r : Refinement V U) (b : Raw V A),
        Good k b ∧ Agree (push f b) (pull r a)

end FourVolumes.AN05.Cech.Lifting
