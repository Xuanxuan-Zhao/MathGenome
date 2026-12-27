import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C05_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C01_06
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

open Set Metric MeasureTheory D11.Ch03

namespace JointAnalysis.AN03.C05_02

theorem vitaliSelection : Specs.JointAnalysis.AN03.C05_02.vitaliSelection := by
  intro d hd E admissible hf
  have fine : ∀ x ∈ E, ∀ δ > 0, (admissible x ∩ Ioo 0 δ).Nonempty := by
    intro x hx δ hδ
    obtain ⟨r, hr, hpos, hle⟩ := hf x hx (δ / 2) (half_pos hδ)
    exact ⟨r, hr, hpos, hle.trans_lt (half_lt_self hδ)⟩
  obtain ⟨S, r, hcount, hsub, hr, hnull, hdisj⟩ :=
    Besicovitch.exists_disjoint_closedBall_covering_ae volume admissible E fine
      (fun _ => 1) (fun _ _ => zero_lt_one)
  refine ⟨S, r, hcount, hsub, fun x hx => ⟨(hr x hx).1, (hr x hx).2.1⟩, hdisj, ?_⟩
  rw [← (C01_06.completion d).2]
  exact hnull

end JointAnalysis.AN03.C05_02
