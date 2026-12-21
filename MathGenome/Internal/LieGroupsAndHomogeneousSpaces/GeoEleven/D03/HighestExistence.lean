import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.HighestExistence
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.HighestWeightClassification
import Batteries.Tactic.OpenPrivate

namespace GeoEleven.D03.HighestExistence

open Specs.GeoEleven.D03.HighestExistence (exists_simple_highest_weight_type)
open Specs.LieAlgebrasAndRepresentations.VermaModules
open Specs.LieAlgebrasAndRepresentations.VermaWeightsUniversal (inducedLieRingModule inducedLieModule)
open Specs.LieAlgebrasAndRepresentations.SimpleHighestWeightQuotient
open Specs.LieAlgebrasAndRepresentations.IntegrableHighestWeightQuotient (IsDominant)
open LieAlgebrasAndRepresentations.HighestWeightClassification (dominant_has_simple_quotient)
open LieAlgebrasAndRepresentations.SimpleHighestWeightQuotient
  (simple_quotient highest_weight_iff_positive)

open private exists_raisingVectors from
  MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.SimpleHighestWeightQuotient

universe u

theorem exists_simple_highest_weight : exists_simple_highest_weight_type.{u} := by
  intro L _ _ _ hss H _ φ hφ lam hcoroot
  have hd : IsDominant H φ lam := hcoroot
  obtain ⟨χ, hχ, hfinite, hsimple⟩ := dominant_has_simple_quotient hss H φ hφ lam hd
  obtain ⟨e, he⟩ := exists_raisingVectors H φ
  have hv := (simple_quotient hss H φ hφ lam χ hχ e he).2
  let := inducedLieRingModule H φ χ
  let := inducedLieModule H φ χ
  let V := simpleQuotient_value H φ χ
  let v : V := quotientHighestVector H φ χ
  obtain ⟨hne, hweight, hkill, _⟩ :=
    (highest_weight_iff_positive hss H φ e he V lam v).mp hv
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance,
    hfinite, hsimple, v, hne, hweight, ?_⟩
  intro α hα x hx
  have hmem : x ∈ positive_value H φ :=
    LieSubalgebra.subset_lieSpan ⟨α, hα.2, hx⟩
  exact hkill ⟨x, hmem⟩

end GeoEleven.D03.HighestExistence
