import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiFundamental

open CategoryTheory AlgebraicGeometry Topology
open P202Specs P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open GeoVolumeTwo.Analytification
namespace GeoVolumeTwo.Betti.Fundamental

def orientationGerm : Prop :=
  ∀ (X U : Variety) (j : U ⟶ X) (P Q : Pair.{0}) (M : Model X P) (N : Model U Q)
    (d : ℕ), IntegralDim X d → IntegralDim U d → IsOpenImmersion j.left →
    ∀ z w, Positive M d z → Positive N d w →
    ∃ hf : IsOpenEmbedding (M.incl ∘ Analytification.push j),
    ∀ y : Points U, ∃ v : H (localPair (Points U) y) (2*d : ℕ),
      Betti.push (localMap _ hf y) (2*d : ℕ) v = valueAt M d z (Analytification.push j y) ∧
      Betti.push (localMap _ N.embedding y) (2*d : ℕ) v = valueAt N d w y

end GeoVolumeTwo.Betti.Fundamental
