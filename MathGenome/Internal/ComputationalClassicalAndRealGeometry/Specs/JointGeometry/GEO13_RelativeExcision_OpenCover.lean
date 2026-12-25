import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RelativeExcision

open JointGeometry.Spectra.Specs
open KTheoryFoundations.TopologyModelSpec (piSuccMap)
open Set

universe u

namespace JointGeometry.RelativeExcision.OpenCover.Specs

open JointGeometry.RelativeExcision.Specs

/-- A subspace containing the distinguished point, based at that point. -/
def basedSubset (W : BasedSpace.{u}) (S : Set W) (h : W.point ∈ S) : BasedSpace.{u} :=
  based S ⟨W.point, h⟩

/-- The based inclusion of one designated subspace into another. -/
def subsetInclusion {W : BasedSpace.{u}} {S T : Set W}
    {hs : W.point ∈ S} {ht : W.point ∈ T} (h : S ⊆ T) :
    BasedMap (basedSubset W S hs) (basedSubset W T ht) :=
  ⟨⟨fun x => ⟨x.val, h x.property⟩, continuous_subtype_val.subtype_mk _⟩, rfl⟩

/-- The based inclusion of a designated subspace into the whole space. -/
def intoSpace {W : BasedSpace.{u}} {S : Set W} (h : W.point ∈ S) :
    BasedMap (basedSubset W S h) W :=
  ⟨⟨Subtype.val, continuous_subtype_val⟩, rfl⟩

/-- Postcompose the paths in the source fiber with the ambient map of the square. -/
def mapFiber {A B X Y : BasedSpace.{u}} {j : BasedMap A X} {k : BasedMap B Y}
    (a : BasedMap A B) (b : BasedMap X Y) (h : ∀ x, b (j x) = k (a x)) :
    BasedMap (fiber j) (fiber k) where
  hom := ⟨fun p => ⟨(a p.val.1, b.hom.comp p.val.2),
        (congrArg b p.property.1).trans (h p.val.1),
        (congrArg b p.property.2).trans b.point_eq⟩,
    (((a.hom.continuous.comp continuous_fst).prodMk
      ((ContinuousMap.continuous_postcomp b.hom).comp continuous_snd)).comp
      continuous_subtype_val).subtype_mk _⟩
  point_eq := by
    apply Subtype.ext
    apply Prod.ext
    · exact a.point_eq
    · apply ContinuousMap.ext
      intro t
      exact b.point_eq

/-- The actual map of pairs from `(U,U ∩ V)` to `(W,V)` in relative
degree `n + 2`. -/
def inclusionPi {W : BasedSpace.{u}} {U V : Set W} (hU : W.point ∈ U)
    (hV : W.point ∈ V) (n : ℕ) :
    relativePi (subsetInclusion (hs := show W.point ∈ U ∩ V from ⟨hU, hV⟩)
        (ht := hU) inter_subset_left) n →*
      relativePi (intoSpace hV) n :=
  piSuccMap n (pointedMap (mapFiber (subsetInclusion inter_subset_right) (intoSpace hU)
    (fun _ => rfl)))

namespace Expected

def openCoverExcision : Prop :=
  ∀ (W : BasedSpace.{u}) (U V : Set W) (hU : W.point ∈ U) (hV : W.point ∈ V)
    (r s : ℕ), IsOpen U → IsOpen V → U ∪ V = univ →
    PathConnectedSpace (basedSubset W (U ∩ V) ⟨hU, hV⟩) →
    1 ≤ r → 1 ≤ s →
    PairConnectedThrough
      (subsetInclusion (hs := show W.point ∈ U ∩ V from ⟨hU, hV⟩)
        (ht := hU) inter_subset_left) r →
    PairConnectedThrough
      (subsetInclusion (hs := show W.point ∈ U ∩ V from ⟨hU, hV⟩)
        (ht := hV) inter_subset_right) s →
    (∀ n : ℕ, n + 2 < r + s → Function.Bijective (inclusionPi hU hV n)) ∧
    (∀ n : ℕ, n + 2 = r + s → Function.Surjective (inclusionPi hU hV n))

end Expected
end JointGeometry.RelativeExcision.OpenCover.Specs
