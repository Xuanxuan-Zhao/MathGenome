import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C03_01
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch19.ContinuationUniqueOperations
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch19.HomotopyInvariance
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch19.Monodromy

namespace FourVolumeAnalysis.AN04.C03_01
open Specs.FourVolumeAnalysis.AN04.C03_01

theorem continuation_unique : continuation_unique_type :=
  D12Complex.ContinuationOperations.continuation_unique Set.univ

theorem homotopy_invariance : homotopy_invariance_type := by
  intro a b H hH
  have plane : D12Complex.IsDomain Set.univ :=
    ⟨Set.univ_nonempty, isOpen_univ, isPreconnected_univ⟩
  exact D12Complex.HomotopyInvariance.homotopy_invariance Set.univ a b H plane hH
    (fun _ => Set.mem_univ _)

theorem monodromy : monodromy_type := by
  intro Ω a hΩ ha hsc φ hpaths
  obtain ⟨f, hf, hbase, _, hunique⟩ :=
    D12Complex.Monodromy.monodromy Ω a hΩ ha hsc φ hpaths
  exact ⟨f, hf, hbase, hunique⟩

end FourVolumeAnalysis.AN04.C03_01
