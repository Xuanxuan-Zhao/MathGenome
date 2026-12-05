import MathGenome.Internal.HarmonicAnalysis01.AN06.Hardy.AtomicBanach
import MathGenome.Internal.HarmonicAnalysis01.AN06.Hardy.TwoAtoms
import MathGenome.Internal.HarmonicAnalysis01.AN06.Hardy.RadialMaximal
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.AtomicAndRadial

/-! The atomic model and radial maximal recovery on Euclidean space. -/

namespace AN06.Hardy

/-- The complete atomic model has the two-atom and fixed radial maximal
characterizations with equivalent norms. -/
theorem atomic_and_radial : Specs.AN06.Hardy.atomicAndRadialType := by
  intro d hd
  refine ⟨hardy_complete d, embedding_injective d, atomic_series_iff,
    fun h => ⟨embedding_norm_le h, integral_zero h, atomic_norm_eq_inf h⟩,
    finite_atomic_sums_dense d, two_atomic_equivalence d hd, ?_⟩
  intro Φ hΦ
  exact ⟨fun f => measurable_radial Φ f hΦ (MeasureTheory.L1.integrable_coeFn f),
    radial_characterization hd Φ hΦ⟩

end AN06.Hardy
