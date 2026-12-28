import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCG

noncomputable section
universe u v

namespace JointTopology.Homotopy.HCG

abbrev Generated := @Spec.Generated

abbrev kTopology := @Spec.kTopology

abbrev kProd := @Spec.kProd

abbrev kSubspace := @Spec.kSubspace

abbrev kPullback := @Spec.kPullback

abbrev kLimit := @Spec.kLimit.{u,v}

abbrev quotientTopology := @Spec.quotientTopology

abbrev mappingSpace := @Spec.mappingSpace

abbrev pathSpace := @Spec.pathSpace

abbrev basedMap := @Spec.basedMap

abbrev basedMappingSpace := @Spec.basedMappingSpace

abbrev basedSetoid := @Spec.basedSetoid

abbrev basedClasses := @Spec.basedClasses

abbrev vertex := @Spec.vertex

abbrev basedCWPoint := @Spec.basedCWPoint

abbrev relativeSkeleton := @Spec.relativeSkeleton

abbrev prismOrientation := @Spec.prismOrientation

abbrev prismEnds := @Spec.prismEnds


/-- Each summand of the final-topology presentation is a compact Hausdorff
probe. Thus compact generation passes to the coinduced topology. -/
instance generatedK (X : Type u) [TopologicalSpace X] : CompactlyGeneratedSpace (K X) := by
  let ev : (Σ i : (S : CompHaus.{u}) × C(S, X), i.1) → K X :=
    fun p => forgetK.symm (p.1.2 p.2)
  exact uCompactlyGeneratedSpace_of_coinduced (f := ev) continuous_coinduced_rng rfl

theorem quotientTopology_eq {X : Type u} [TopologicalSpace X] (r : Setoid X) :
    quotientTopology r = (inferInstance : TopologicalSpace (Quotient r)) := rfl

end JointTopology.Homotopy.HCG
