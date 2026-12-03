import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models

/-! The fixed-base fiber comparison and the fiber of a product projection. -/

open Topology
universe u

namespace KTheoryFoundations.ProductPathFibersSpec
open TopologyModelSpec

/-- The first coordinate on the compactly generated product. -/
def productFst (X B : TopCat.{u}) : C(compactlyGeneratedProduct X B, X) :=
  ⟨Prod.fst, @continuous_from_compactlyGenerated.{u} (X × B) X inferInstance X.str Prod.fst
    (fun _ p ↦ continuous_fst.comp p.continuous)⟩

/-- The second coordinate on the compactly generated product. -/
def productSnd (X B : TopCat.{u}) : C(compactlyGeneratedProduct X B, B) :=
  ⟨Prod.snd, @continuous_from_compactlyGenerated.{u} (X × B) B inferInstance B.str Prod.snd
    (fun _ p ↦ continuous_snd.comp p.continuous)⟩

def productFstType := type_of% (@productFst)
def productSndType := type_of% (@productSnd)

def fiberMap_weak : Prop :=
  ∀ {E P B : TopCat.{u}} (a : C(E, P))
    (_ : P202Specs.Topology.HasHomotopyInverse a)
    {f : C(E, B)} {g : C(P, B)} (h : (ContinuousMap.id B).comp f = g.comp a)
    (b : B), IsWeakEquivalence (fiberMap a (ContinuousMap.id B) h b)

def productFiberProjection_weak : Prop :=
  ∀ (X B : TopCat.{u}) (b : B),
    IsWeakEquivalence ((productFst X B).comp (fiberProjection (productSnd X B) b))

end KTheoryFoundations.ProductPathFibersSpec
