import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathLayerCoordinates
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathLayerDualDifferential

noncomputable section

open CategoryTheory
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂ HasHomotopyGroups)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs
open P202Specs.ChainLES

universe u

namespace JointGeometry.PathLayers.IncidenceSpecs

/-- The homological differential on the actual path-layer probes, expressed
in the ordinary cellular incidence coefficients of the base. -/
def ProbeBoundary (B : BasedCW.{u})
    (g : ∀ p : ℕ, HR F₂ (disk p) p)
    (b : ∀ p : ℕ, Module.Basis (Cell B p) F₂ (HR F₂ (layer (𝟙 B.space) p) p))
    (l : ∀ (p : ℕ) (_i : Cell B p), diskProduct B p ⟶ layer (endpoint B) p) : Prop :=
  ∀ (p q : ℕ) (hb : DegreewiseShortExact (tripleChains (𝟙 B.space) p))
    (hp : DegreewiseShortExact (tripleChains (endpoint B) p))
    (i : Cell B (p + 1)) (z : H F₂ (fiber B) q),
    let a := (b p).repr (layerBoundary (𝟙 B.space) p hb (b (p + 1) i))
    JointGeometry.PathLayers.Expected.pathLayerBoundary (endpoint B) p q hp
        (cellProbe B (p + 1) q (g (p + 1)) (l (p + 1) i) z) =
      a.sum (fun j c => c • cellProbe B p q (g p) (l p j) z)

/-- Choose the disk coordinates simultaneously, with their prescribed
normalizations and the cellular differential on their homological probes. -/
def exists_incidenceCoordinates : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (B : BasedCW.{u}), HasHomotopyGroups (n + 1) B →
    ∃ (g : ∀ p : ℕ, HR F₂ (disk p) p)
      (b : ∀ p : ℕ, Module.Basis (Cell B p) F₂ (HR F₂ (layer (𝟙 B.space) p) p))
      (l : ∀ (p : ℕ) (_i : Cell B p), diskProduct B p ⟶ layer (endpoint B) p)
      (e : ∀ p q : ℕ, HCR F₂ (layer (endpoint B) p) ((p + q : ℕ) : ℤ) ≃ₗ[F₂]
        (Cell B p → HC F₂ (fiber B) q)),
      (∀ p, g p ≠ 0) ∧
      (∀ p i, b p i = (relativeHomologyFunctor F₂ p).map (characteristic B p i) (g p)) ∧
      (∀ p i, IsDiskLift B p i (l p i)) ∧
      (∀ p q x i z, fiberEval B q (e p q x i) z =
        layerEval (layer (endpoint B) p) ((p + q : ℕ) : ℤ) x
          (cellProbe B p q (g p) (l p i) z)) ∧
      ProbeBoundary B g b l

end JointGeometry.PathLayers.IncidenceSpecs
