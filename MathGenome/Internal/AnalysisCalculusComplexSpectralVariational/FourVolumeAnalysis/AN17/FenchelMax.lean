import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.FenchelMax
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Convex
import MathGenome.Internal.VariationalMethods.VariationalNotes.Ch04.BanachFenchel
import MathGenome.Internal.VariationalMethods.VariationalNotes.Ch04.FiniteFenchel

namespace FourVolumeAnalysis.AN17

universe u v

theorem fenchelMaxBanach : Specs.fenchelMaxBanach.{u,v} := by
  intro X Y _ _ _ _ _ _ A f g hf hfc hg hgc hqual p hp
  obtain ⟨⟨q, hq, _⟩, hsup⟩ :=
    VariationalNotes.Ch04.banach_fenchel A f g hf hfc hg hgc hqual p hp
  exact ⟨⟨q, hq⟩, hsup⟩

theorem fenchelMaxFinite : Specs.fenchelMaxFinite.{u,v} := by
  intro X Y _ _ _ _ _ _ _ _ A f g hf hfc hg hgc hqual p hp
  obtain ⟨q, hq, hsup⟩ :=
    VariationalNotes.Ch04.finite_fenchel A.toLinearMap f g hf hfc hg hgc hqual p hp
  -- The continuous representative agrees with A, including in the adjoint.
  have hA : A.toLinearMap.toContinuousLinearMap = A := by ext x; rfl
  rw [hA] at hq hsup
  exact ⟨⟨q, hq.symm⟩, hsup⟩

end FourVolumeAnalysis.AN17
