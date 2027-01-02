import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorLeftPersistentAnalysis

open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec

def relative_double_iff_spec : Prop :=
  ∀ (B : BU) (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H],
    let G := connectedFamily B
    ∀ x : ∀ i : ℕ, Values M G i,
      (∀ i, Coherent M G (x i) ∧ Lifts M F w G (x i)) →
      ∀ (a : Vertex B)
        (p : ∀ i : ℕ, Entry M a i),
        (∀ i, Realized M F w G a i (p i)) →
        defect M F w (G a).base = 0 →
        ∀ i : ℕ, defect M F w (Double.vertex i a).val.base = 0 ↔
          p i ≫ Layers.quotient M a (i+1) = 0

def relative_corrections_iff_spec : Prop :=
  ∀ (B : BU) (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H],
    let G := connectedFamily B
    ∀ x : ∀ i : ℕ, Values M G i,
      (∀ i, Coherent M G (x i) ∧ Lifts M F w G (x i)) →
      ∀ (a : Vertex B)
        (p : ∀ i : ℕ, Entry M a i),
        (∀ i, Realized M F w G a i (p i)) →
        defect M F w (G a).base = 0 →
        ((∀ i, ∃ v : Values M G i, Coherent M G v ∧ Lifts M F w G v ∧ v a = 0) ↔
          ∀ i, p i ∈ Persistent.group M a i)

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
