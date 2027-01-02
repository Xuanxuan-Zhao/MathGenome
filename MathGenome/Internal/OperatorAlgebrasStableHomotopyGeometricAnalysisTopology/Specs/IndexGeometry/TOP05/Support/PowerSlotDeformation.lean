import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PowerAssembly

open JointGeometry.Spectra.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.PowerSpec

def slotDeformation : Prop :=
  ∀ d n : ℕ,
    let B := sphere (d+1)
    let Y := fun _ : Fin n => B
    let Z := Config (wedgeSpace Y)
    UCompactlyGeneratedSpace.{0} Z ∧ T2Space Z ∧
    ∀ S : Fin n → Prop,
      let D := fun c : Z => ∃ i, S i ∧ ∀ x : B, x ≠ B.point →
        atLabel c (wedgeInclusion Y i x) = ⊥
      ∃ (u : C(Z,I)) (H : C(I × Z,Z)), (∀ c, u c = 0 ↔ D c) ∧
        (∀ c, H (0,c) = c) ∧ (∀ t c, D c → H (t,c) = c) ∧
        ∀ c, u c < 1 → D (H (1,c))

end IndexGeometry.TOP05.PowerSpec
