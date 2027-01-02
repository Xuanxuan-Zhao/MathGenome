import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Banach
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.ContinuousMap.Compact

namespace Specs.IndexGeometry.AN10.DeletedCharacter
open Banach
open scoped ZeroAtInfty
universe u

def extension : Prop :=
  ∀ (A : Type u) [NonUnitalNormedCommRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A],
    letI := characterTopology A
    letI := characterTopology (forcedUnitization A)
    CompactSpace (Character (forcedUnitization A)) ∧
    T2Space (Character (forcedUnitization A)) ∧
    ∃ p : Character (forcedUnitization A),
      (∀ x, p.val x = augmentation A x) ∧
      IsOpen {ψ | ψ ≠ p} ∧
      ∃ e : Character A ≃ₜ {ψ // ψ ≠ p},
        (∀ χ x, (e χ).val.val x = χ.val (WithLp.ofLp x).snd + augmentation A x) ∧
        (∀ ψ a, (e.symm ψ).val a = ψ.val.val (inclusion A a))

def restriction : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] (p : X),
    ∃ E : {f : C(X, ℂ) // f p = 0} ≃ᵢ C₀({x // x ≠ p}, ℂ),
      (∀ f x, E f x = f.val x.val) ∧
      (∀ g x (h : x ≠ p), (E.symm g).val x = g ⟨x, h⟩) ∧
      (∀ g, (E.symm g).val p = 0) ∧
      (∀ f, ‖E f‖ = ‖f.val‖)

end Specs.IndexGeometry.AN10.DeletedCharacter
