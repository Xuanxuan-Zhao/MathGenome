import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Stein
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SectionTopology
import Mathlib.Topology.GDelta.Basic

open TopologicalSpace
namespace FourVolumes.AN05.Expected

/-- The discrete-fiber map itself supplies the dimension bound. The topology
on global functions uses the entire structure sheaf, including nilpotents. -/
def pairSeparation : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X), IsStein A →
    ∀ {n q : ℕ} (F : Fin n → GlobalHolomorphic A),
    (∀ z : Cn n, IsDiscrete {x : X | (fun i => globalValue A (F i) x) = z}) →
    n + 1 ≤ q →
    letI : TopologicalSpace (GlobalHolomorphic A) :=
      SectionTopology.canonical A (SheafOfModules.unit A.ring) ⊤
    {H : Fin q → GlobalHolomorphic A | ∀ x y : X, x ≠ y →
      (∀ i, globalValue A (F i) x = globalValue A (F i) y) →
      ∃ j, globalValue A (H j) x ≠ globalValue A (H j) y} ∈
        residual (Fin q → GlobalHolomorphic A)

end FourVolumes.AN05.Expected
