import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.LocalDecomposition
import MathGenome.Internal.RealAnalysis.D11.Ch13.RegularMeasureDifferentiation

noncomputable section
open Set MeasureTheory
open D11.Ch03 D11.Ch13.RegularMeasureDifferentiation
open D11.Ch14.ExtendedSignedVariant D11.Ch15.LebesgueRNSigmaFiniteSigned
namespace JointAnalysis.AN03.LocalDecomposition

theorem positive : Specs.JointAnalysis.AN03.LocalDecomposition.positive :=
  positive_differentiation

theorem signed : Specs.JointAnalysis.AN03.LocalDecomposition.signed :=
  signed_differentiation

theorem complex : Specs.JointAnalysis.AN03.LocalDecomposition.complex :=
  complex_differentiation

theorem signed_given : Specs.JointAnalysis.AN03.LocalDecomposition.signed_given := by
  intro n _ ν a s hν _ heq ha hs f g hf hg hfg
  have : IsFiniteMeasureOnCompacts (variation ν) := hν
  obtain ⟨Z, hZ, hmZ, hsZ⟩ := hs.symm
  have hp := parts_from_null_support (volume : Measure (Point n)) ν a s Z hZ hmZ hsZ heq ha
  have ia : IsFiniteMeasureOnCompacts (variation a) := by
    rw [hp.1, restrict_variation]
    infer_instance
  have is : IsFiniteMeasureOnCompacts (variation s) := by
    rw [hp.2, restrict_variation]
    infer_instance
  have hd : Specs.D11.Ch15.LebesgueRNSigmaFiniteSigned.Decomposition ν volume a s := by
    refine ⟨inferInstanceAs (SigmaFinite (variation a)), inferInstanceAs (SigmaFinite (variation s)),
      ?_, heq, ha, Z, hZ, hsZ, hmZ⟩
    rw [hp.1, hp.2]
    intro E
    rcases ν.omitsInfinity with ht | hb
    · exact ⟨Or.inl (ht ⟨E.1 ∩ Zᶜ, E.2.inter hZ.compl⟩), Or.inr (ht ⟨E.1 ∩ Z, E.2.inter hZ⟩)⟩
    · exact ⟨Or.inr (hb ⟨E.1 ∩ Z, E.2.inter hZ⟩), Or.inl (hb ⟨E.1 ∩ Zᶜ, E.2.inter hZ.compl⟩)⟩
  have hloc := D11.Ch13.AveragesMaximalDefinition.locallyIntegrable_iff (n := n) (𝕜 := ℝ)
  have hi := (hloc f).mp (signed_density_locallyIntegrable a f hf)
  have hgi := (hloc g).mpr ⟨hg, fun K hK =>
    (hi.2 K hK).congr (ae_restrict_of_ae hfg)⟩
  refine ⟨ia, is, hgi, signed_given_decomposition ν a s hd g hgi ?_⟩
  intro x r E hE hEB
  exact (signed_density_value a f hf x r E hE hEB).trans
    (integral_congr_ae (ae_restrict_of_ae hfg))

theorem complex_given : Specs.JointAnalysis.AN03.LocalDecomposition.complex_given := by
  intro n _ ν a s hν ho heq ha hs g hg hi hval
  have : IsFiniteMeasureOnCompacts (Specs.D11.Ch14.TotalVariation.totalVariation_value ν) := hν
  have : Measure.OuterRegular (Specs.D11.Ch14.TotalVariation.totalVariation_value ν) := ho
  obtain ⟨b, t, _, hd, _⟩ := complex_differentiation ν
  obtain ⟨Z, hZ, hmZ, hsZ⟩ := hs.symm
  obtain ⟨rfl, rfl⟩ := hd.2.2.2.2.2 a s heq ha
    ⟨Z, hZ, (D11.Ch14.TotalVariation.totalVariation_apply s Zᶜ hZ.compl).symm.trans hsZ, hmZ⟩
  have hgi := D11.Ch13.MaximalWeak11.locallyIntegrable_of_integrable g hg hi
  exact ⟨hd.2.1, hgi, complex_given_decomposition ν a s hd g hgi
    (fun _ _ E hE _ => hval E hE)⟩

end JointAnalysis.AN03.LocalDecomposition
