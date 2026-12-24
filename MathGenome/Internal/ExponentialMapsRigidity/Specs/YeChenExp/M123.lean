import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MTransverseSides

namespace Specs.YeChenExp.M123

open Limits MCompactSetup

/-- Lemma 12.3. In one fixed rescaling, any two displacements of
translation limits at affine times are linearly dependent over the reals. -/
def translation_vectors_collinear_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}
    (d : CompactData c μ) (s : Rescaling ultra) (j k : ℕ → ℤ) (a b : ℂ),
    HasAffineLimit d s j 1 a → HasAffineLimit d s k 1 b →
    ¬ LinearIndependent ℝ ![a, b]

end Specs.YeChenExp.M123
