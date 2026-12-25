import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathLayers

/-! The normalized disk coordinates and convergence for the based path filtration. -/

noncomputable section

open CategoryTheory
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs

universe u

namespace JointGeometry.PathLayerCoordinates.Specs.Expected

/-- In each layer the cohomology is a product of the shifted fiber groups.
The coordinates are fixed by evaluation on the characteristic disk products. -/
def exists_cohomologyRowCoordinates : Prop :=
  ∀ (B : BasedCW.{u}) [PathConnectedSpace B.toBasedSpace] (p : ℕ),
    ∃ (g : HR F₂ (disk p) p)
      (b : Module.Basis (Cell B p) F₂ (HR F₂ (layer (𝟙 B.space) p) p))
      (l : ∀ i : Cell B p, diskProduct B p ⟶ layer (endpoint B) p)
      (e : ∀ q : ℕ, HCR F₂ (layer (endpoint B) p) ((p + q : ℕ) : ℤ) ≃ₗ[F₂]
        (Cell B p → HC F₂ (fiber B) q)),
      g ≠ 0 ∧
      (∀ i, b i = (relativeHomologyFunctor F₂ p).map (characteristic B p i) g) ∧
      (∀ i, IsDiskLift B p i (l i)) ∧
      ∀ q x i z, fiberEval B q (e q x i) z =
        layerEval (layer (endpoint B) p) ((p + q : ℕ) : ℤ) x
          (cellProbe B p q g (l i) z)

/-- The layer contributes no cohomology below its cell dimension. -/
def pathLayerCohomology_zero : Prop :=
  ∀ (B : BasedCW.{u}) [PathConnectedSpace B.toBasedSpace] (p : ℕ) (k : ℤ),
    k < p → Limits.IsZero (HCR F₂ (layer (endpoint B) p) k)

def transportCore : Prop := JointGeometry.PathLayers.Specs.Expected.transport.{u}

def convergenceCore : Prop := JointGeometry.PathLayers.Specs.Expected.convergence.{u}

end JointGeometry.PathLayerCoordinates.Specs.Expected
