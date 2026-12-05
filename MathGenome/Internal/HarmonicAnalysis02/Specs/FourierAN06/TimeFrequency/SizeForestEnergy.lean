import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.Tiles

/-! The synthesis estimate for the witness forest in the proof of size stopping. -/

open MeasureTheory Set

set_option autoImplicit false

namespace Specs.FourierAN06.TimeFrequency

/-- The synthesis energy of an upper forest with the separation furnished by
the ordered size selection is bounded by size squared times total top length. -/
def SizeForestEnergy : Prop :=
  ∀ (φ : SchwartzMap ℝ ℂ), AdmissibleProfile φ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset Tile) (f : ℝ → ℂ), MemLp f 2 volume →
        ∀ (ι : Type) (J : Finset ι) (U : ι → Finset Tile) (Q : ι → Tile),
          (∀ j ∈ J, U j ⊆ P) →
          (∀ j ∈ J, IsUpperTree (U j) (Q j)) →
          (↑J : Set ι).PairwiseDisjoint U →
          let T := J.biUnion U
          (∀ j ∈ J, ∀ p ∈ U j, ∀ r ∈ T,
            p.frequency.carrier ⊆ r.frequency.left.carrier →
              Disjoint r.time.carrier (Q j).time.carrier) →
          (∀ p ∈ T,
            {r : Tile | r ∈ T ∧ p.frequency.carrier ⊆ r.frequency.left.carrier}.PairwiseDisjoint
              (fun r => r.time.carrier)) →
          (eLpNorm (fun x => ∑ p ∈ T, coefficient φ f p * packet φ p x)
            2 volume).toReal ^ 2 ≤
              C * size P φ f ^ 2 * ∑ j ∈ J, (Q j).length

end Specs.FourierAN06.TimeFrequency
