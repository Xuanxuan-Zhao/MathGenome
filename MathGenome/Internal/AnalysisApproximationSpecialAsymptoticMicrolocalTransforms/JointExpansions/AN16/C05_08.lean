import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C05_08
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.ProjectionSmooth
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointExpansions.AN19
open JointExpansions.AN16.ProjectionFamily
open private radial from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_02

namespace JointExpansions.AN16.C05_08

def pairing : Expected.pairingType := @familyPairing

theorem distribution : Expected.distribution := by
  intro n _ T h
  obtain ⟨D, hd, hb⟩ := ProjectionFamily.family T h
  exact ⟨D, hd, hb, ProjectionSmooth.smooth T h D hd⟩

theorem transpose : Expected.transpose := by
  intro n hn T h D hd g hg
  exact ProjectionSmooth.interchange hn T h D hd g hg

theorem injectivity : Expected.injectivity := by
  intro n hn T U h k D ht hu
  have hf : compactFourier T h = compactFourier U k := by
    funext ξ
    obtain ⟨ω, σ, rfl⟩ := radial hn ξ
    obtain ⟨_, _, _, st⟩ := ht ω
    obtain ⟨_, _, _, su⟩ := hu ω
    exact (st σ).symm.trans (su σ)
  obtain ⟨t, et, _, ft, _⟩ := CompactTransform.compact T h
  obtain ⟨u, eu, _, fu, _⟩ := CompactTransform.compact U k
  have he : fourierDual t = fourierDual u := by
    ext φ
    rw [(ft φ).2, (fu φ).2, hf]
  have inv := (TemperedTransform.dual n).2.2
  have eq : t = u :=
    (inv t).1.symm.trans ((congrArg inverseFourierDual he).trans (inv u).1)
  ext φ
  rw [← et φ, ← eu φ, eq]

end JointExpansions.AN16.C05_08
