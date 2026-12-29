import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_06

open TopologicalSpace
namespace JointExpansions.AN19.Bolker.FiberAtlas

def Expected.exists_integral : Prop :=
  ∀ {l n r : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
    {F : Family Y X r} {C : Set (Rel l n)} {m : ℝ},
    Hyp F C m → ∀ z : E n × E n, z.1 ∈ X → z.2 ≠ 0 →
      ∃ v : ℝ, FiberIntegral F C z v

end JointExpansions.AN19.Bolker.FiberAtlas
