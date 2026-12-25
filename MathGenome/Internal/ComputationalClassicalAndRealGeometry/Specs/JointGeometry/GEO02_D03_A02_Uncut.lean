import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_CIChart
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Induction
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Choose

namespace Specs.JointGeometry.GEO02.Uncut

open _root_.Specs.JointGeometry.Residual

universe u

/-- With no discarded multiplicity before the last cut, the prefix is a
complete intersection, and one further form gives the required power. -/
def uncutPowerType : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {n d : ℕ}
    {V : Submodule K (S K n)} {G : List (S K n)},
    2 ≤ n → 3 ≤ d → NoChartZero V → Admissible d V G → G.length = n →
    ∀ (s : ∀ j : Fin G.length, Finset (Ideal (B G j))) (ks : ℕ → ℕ),
      (∀ j : Fin G.length, IsDecomposition (cutIdeal G j) (s j)) →
      (∀ j : Fin G.length, ks (j.val + 1) = k (cutIdeal G j) (s j)) →
      (∀ i, 0 < i → i < n → ks i = 0) →
      (∀ i < n, I G i = J G i) ∧
      RingTheory.Sequence.IsRegular (S K n) G ∧
      ∃ g ∈ V, t K n ^ (d ^ n) ∈ J G n ⊔ Ideal.span {g}

end Specs.JointGeometry.GEO02.Uncut
