import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomHomology

namespace IndexGeometry.TOP05.ThomHomologySuspensionSpec
open ThomHomologySpec ThomLevels JointTopology.Bundles JointGeometry.Spectra.Specs

def collapse : Prop :=
  ∀ (A : Utower) (R : ThomRingSpec.Ring A) (d : StructureMaps A),
  RankOneSpec.Stage A R d → ∀ (e : LineSpaces.CP ≃ₜ Sphere) (r : ℕ),
  ∃ q : C(LineSpaces.CP × A.level r, suspension (suspension (A.level r))),
    quotientChart e (A.level r) q ∧
    Continuous (Y := Spaces.product (A.level 1) (A.level r))
      (fun z : LineSpaces.CP × A.level r => (R.η 1 (e z.1), z.2)) ∧
    ∀ p y, d r (q (p,y)) =
      R.act (finCongr (Nat.add_comm 1 r)) (R.mul 1 r (R.η 1 (e p)) y)

end IndexGeometry.TOP05.ThomHomologySuspensionSpec
