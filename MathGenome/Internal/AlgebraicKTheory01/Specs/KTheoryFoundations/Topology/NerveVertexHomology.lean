import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Topology.Homotopy.Contractible

/-! The constant-coefficient chain comparison at a vertex of a contractible nerve. -/

open CategoryTheory

universe u

namespace KTheoryFoundations.NerveVertexHomologySpec

noncomputable abbrev vertexChains {D : Type u} [Category.{u} D]
    (d : D) (M : ModuleCat.{u} ℤ) :
    (ChainComplex.single₀ (ModuleCat.{u} ℤ)).obj M ⟶ (nerve D).chainComplex M :=
  (ChainComplex.fromSingle₀Equiv _ _).symm
    (SSet.ιChainComplex (nerve D) (ComposableArrows.mk₀ d))

def vertexChains_quasiIso : Prop :=
  ∀ {D : Type u} [Category.{u} D],
    ContractibleSpace (TopologyModelSpec.realization.obj (nerve D)) →
      ∀ (d : D) (M : ModuleCat.{u} ℤ), QuasiIso (vertexChains d M)

end KTheoryFoundations.NerveVertexHomologySpec
