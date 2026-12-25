import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Characteristic_SmallDescent

namespace JointGeometry.Characteristic.UniverseComparisonSpecs

open SmoothManifolds (ModelKind)
open JointGeometry.Smooth (Manifold IsClosedManifold)
open JointGeometry.Characteristic.Specs (characteristicNumber)
open JointGeometry.Characteristic.SmallDescentSpecs (representativeNumber_value)
open _root_.Specs.JointGeometry.GEO13_Bordism (Representative onePiece)

universe u

/-- The number of a coded representative equals the number of any closed
smooth manifold identified with it, in the universe of that manifold. -/
def representativeNumber_eq_characteristicNumber_universe_type : Prop :=
  ∀ {d : ℕ} {a : ModelKind} {Y : Type u} [TopologicalSpace Y]
    (T : Manifold d a Y) (hT : IsClosedManifold T) (A : Representative d)
    (_D : (onePiece T).Diffeomorph A.manifold) (lam : Nat.Partition d),
    representativeNumber_value lam A = characteristicNumber T hT lam

end JointGeometry.Characteristic.UniverseComparisonSpecs
