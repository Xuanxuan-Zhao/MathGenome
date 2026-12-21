import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.QuaternionAction
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CoverLoops
import Mathlib.Data.ZMod.Basic

open scoped ContDiff Manifold Matrix unitInterval

namespace Specs.GeoEleven.SpinCover

open QuaternionAction QuaternionMatrices MatrixModels
open GeoElevenSpecs.D02

set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- Quaternion conjugation gives the universal smooth cover. The loop is sent
to zero or one according to the endpoint of its lift from the identity. -/
def spinCoverType : Prop :=
  ∃ c : ChartedSpace SU2Model SU₂, ∃ d : ChartedSpace SO3Model SO₃,
    letI := c
    letI := d
    IsManifold 𝓘(ℝ, SU2Model) ∞ SU₂ ∧ LieGroup 𝓘(ℝ, SU2Model) ∞ SU₂ ∧
    IsManifold 𝓘(ℝ, SO3Model) ∞ SO₃ ∧ LieGroup 𝓘(ℝ, SO3Model) ∞ SO₃ ∧
    ∃ f : SU₂ →* SO₃,
      (∀ U, subgroupMatrixValValue SO₃ (f U) =
        conjugationMatrix (matrixQuaternionValue (subgroupMatrixValValue SU₂ U))) ∧
      ContMDiff 𝓘(ℝ, SU2Model) 𝓘(ℝ, SO3Model) ∞ f ∧
      IsLocalDiffeomorph 𝓘(ℝ, SU2Model) 𝓘(ℝ, SO3Model) ∞ f ∧
      BasedUniversalCover f (1 : SU₂) (1 : SO₃) ∧
      (∃ z : SU₂, subgroupMatrixValValue SU₂ z = -1 ∧ z ≠ 1 ∧
        ∀ U, f U = 1 ↔ U = 1 ∨ U = z) ∧
      (∃ (hf : IsCoveringMap f) (e : Pi1 SO₃ (1 : SO₃) ≃* Multiplicative (ZMod 2)),
        ∀ a : Path (1 : SO₃) 1,
          (e (P202Specs.Topology.loopClass a)).toAdd =
            if hf.liftPath a 1 (a.source.trans f.map_one.symm) 1 = 1 then 0 else 1) ∧
      ¬ ∃ ρ : SO₃ →* (Module.End ℂ (Fin 2 → ℂ))ˣ,
        ∀ (U : SU₂) (v : Fin 2 → ℂ),
          (ρ (f U)).val v = subgroupMatrixValValue SU₂ U *ᵥ v

end Specs.GeoEleven.SpinCover
