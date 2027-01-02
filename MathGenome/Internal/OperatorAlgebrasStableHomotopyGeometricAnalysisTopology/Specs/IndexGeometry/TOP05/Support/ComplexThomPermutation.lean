import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomRing

open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.ComplexThomPermutationSpec
open ThomLevels

/-- The two fields of ThomRing.Action, expanded so that the specification
does not depend on the implementation of ThomRing. -/
def result : Prop :=
  ∀ (A : Utower) (n : ℕ) (e : Equiv.Perm (Fin n))
    (act : BasedMap (A.level n) (A.level n)),
    (∀ {N M : ℕ} {a : Frame ℂ n N} {b : Frame ℂ n M},
      (∀ v d (i : Fin n), b.eval v ((e i).val+n*d) = a.eval (v ∘ e) (i.val+n*d)) →
      ∀ v, act (A.rep a v) = A.rep b (v ∘ e.symm)) →
    act.hom.HomotopicRel (BasedMap.id (A.level n)).hom {(A.level n).point}

end IndexGeometry.TOP05.ComplexThomPermutationSpec
