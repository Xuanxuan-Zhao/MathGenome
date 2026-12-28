import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C02_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.CycleDefs
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch09.Rouche

open D12Complex
namespace FourVolumeAnalysis.AN04.C02_04

theorem argumentPrinciple : Specs.FourVolumeAnalysis.AN04.C02_04.argumentPrinciple_type := by
  intro Ω F Γ hF htrace hoff hcomp hav
  obtain ⟨hord, hfin, hsum⟩ := ArgumentPrinciple.argument_principle Ω F Γ hF htrace hav
    hoff (fun a ha hi => hcomp a ha (Or.inr hi))
  have inside (a : ℂ) (hi : Γ.index a ≠ 0) : a ∈ Ω :=
    Classical.byContradiction fun h => hi (hoff a h)
  obtain ⟨p, hp, Δ, hΔ, havoid, himage⟩ :=
    ArgumentPrinciple.image_index Ω F Γ hF htrace hav
  refine ⟨fun a hi => hord a (inside a hi) hi, hfin, ?_, p, hp, Δ, hΔ, havoid,
    himage.symm, hsum⟩
  intro a
  change Γ.index a * (((scalarSignedOrder F a).getD 0 : ℤ) : ℂ) ≠ 0 ↔ _
  by_cases hi : Γ.index a = 0
  · simp [hi]
  have ha := inside a hi
  obtain ⟨m, hm⟩ := hord a ha hi
  obtain ⟨hz, hpole, _⟩ := ArgumentPrinciple.order_classification Ω F hF a ha m hm
  rw [hm, hz, hpole, or_comm, lt_or_lt_iff_ne]
  simp [hi]

theorem roucheCycle : Specs.FourVolumeAnalysis.AN04.C02_04.roucheCycle_type :=
  Rouche.cycle

theorem roucheCircle : Specs.FourVolumeAnalysis.AN04.C02_04.roucheCircle_type :=
  Rouche.circle

end FourVolumeAnalysis.AN04.C02_04
