import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D02_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.NetCoverage
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CompactExamples

namespace PC2D1.FND05.D02_04
open MetricNames CompactData CompactExamples RationalCodes
attribute [local instance] PiNat.metricSpace
universe u

theorem effectiveCompactness : effectiveCompactnessSpec.{u} := NetCoverage.equivalence

private theorem consequences {X : Type u} [MetricSpace X] {a : ℕ → X}
    (h : ComputablyCompact a) : CompactAndEnumerable a ∧ SemidecidableCoverage a := by
  obtain ⟨ha, hc, hn⟩ := h
  obtain ⟨he, hs⟩ := effectiveCompactness a ha
  exact ⟨he.mp hn, hs.mp hn⟩

theorem examples : examplesSpec := by
  obtain ⟨hi, si⟩ := consequences intervalTheorem
  obtain ⟨hc, sc⟩ := consequences cantorTheorem.1
  exact ⟨intervalTheorem, hi, si, cantorTheorem, hc, sc, conversionTheorem⟩

private theorem intPresentation : Presentation integer := by
  refine ⟨fun z => subset_closure ⟨zCode z, integer_code z⟩,
    fun p => code (↑(integer p.1 - integer p.2.1).natAbs), ?_, ?_⟩
  · exact (Q.nat ((Z.read Primrec.fst).sub (Z.read (Primrec.fst.comp Primrec.snd))).mag).encode.to_comp
  · intro i j n
    rw [rat_code, Int.dist_eq']
    rw [Int.abs_eq_natAbs, Int.cast_natCast, Rat.cast_natCast, sub_self, abs_zero]
    unfold MetricNames.error
    positivity

private theorem noCover (c : ℕ → ℤ) (r : ℕ → ℝ) (l : List ℕ) :
    ¬ ∀ x : ℤ, ∃ i ∈ l, x ∈ Metric.ball (c i) (r i) := by
  intro h
  have hf : (⋃ i ∈ (↑l.toFinset : Set ℕ), Metric.ball (c i) (r i)).Finite :=
    l.toFinset.finite_toSet.biUnion fun i _ => by
      rw [Int.ball_eq_Ioo]
      exact Set.finite_Ioo _ _
  apply Set.infinite_univ (α := ℤ)
  apply hf.subset
  intro x _
  obtain ⟨i, hi, hx⟩ := h x
  exact Set.mem_iUnion₂.mpr ⟨i, List.mem_toFinset.mpr hi, hx⟩

theorem integers : integersSpec := by
  have hb : ∀ l, ¬ BasicCover integer l :=
    noCover (fun i => integer i.unpair.1) (fun i => radius i.unpair.2)
  have hn : ∀ l, ¬ IsNet integer 0 l := noCover integer (fun _ => MetricNames.error 0)
  have hnn : ¬ HasNets integer := fun ⟨f, _, h⟩ => hn _ (h 0)
  have hp : ∀ l, BasicCover integer l ↔ ∃ _t : ℕ, (none : Option (List ℕ)) = some l :=
    fun l => by simp [hb l]
  have he : EnumerableCovers integer := ⟨fun _ => none, Computable.const _, hp⟩
  exact ⟨Int.dist_eq, fun z => ⟨zCode z, integer_code z⟩, (Z.read Primrec.id).encode.to_comp,
    intPresentation, inferInstance, hb, ⟨fun _ => none, Computable.const _, fun _ => rfl, hp⟩,
    he, fun hc => hnn ((effectiveCompactness integer intPresentation).1.mpr ⟨hc, he⟩), hn, hnn⟩

end PC2D1.FND05.D02_04
