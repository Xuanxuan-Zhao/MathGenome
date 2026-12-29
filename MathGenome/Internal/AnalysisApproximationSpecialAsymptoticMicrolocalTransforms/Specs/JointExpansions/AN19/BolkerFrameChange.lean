import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_06

open TopologicalSpace
namespace JointExpansions.AN19.Bolker.FrameChange

def Expected.nonzero_iff : Prop :=
  ∀ {l n r : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
    {F : Family Y X r} {C : Set (Rel l n)} {m : ℝ}
    {c : Rel l n} {A B : SplitBase l n} {a b : ℂ},
    Hyp F C m → c ∈ relevant F → Total F A c a → Total F B c b →
      (a ≠ 0 ↔ b ≠ 0)

end JointExpansions.AN19.Bolker.FrameChange
