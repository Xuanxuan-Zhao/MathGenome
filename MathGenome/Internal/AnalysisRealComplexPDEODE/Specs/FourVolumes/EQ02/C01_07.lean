import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.PicardMap
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Overlap

open Set Filter FourVolumes.EQ02
open scoped Topology Nat
namespace Specs.FourVolumes.EQ02

def picardFactorial : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {s a : ℝ} {c : E} {b M L h : ℝ}
    (hf : BoxBound f s a c b M) (_ : BoxLipschitz f s a c b L)
    (hh : 0 < h) (_ : h ≤ a) (_ : M * h ≤ b),
    let J := Icc (s - h) (s + h)
    let S : J := ⟨s, sub_le_self _ hh.le, le_add_of_nonneg_right hh.le⟩
    let ξ : ↥(Metric.closedBall c b) := ⟨c, Metric.mem_closedBall_self hf.2.1.le⟩
    ∃ H : PicardPreserves f S ξ,
      (∀ z w : BallPath J c b, ∀ n : ℕ, ∀ t : J,
        dist (picardIterate f S ξ H z n t) (picardIterate f S ξ H w n t) ≤
          (L * |t.val - s|)^n / n ! * ballPathDist z w) ∧
      ∃ p : BallPath J c b, picardMap f S ξ H p = p ∧
        ClassicalIVP (ClosedBox s a c b) f J (ballPathFun p) s c ∧
        (∀ y, ClassicalIVP (ClosedBox s a c b) f J y s c → EqOn y (ballPathFun p) J) ∧
        ∀ z : BallPath J c b, Tendsto (picardIterate f S ξ H z) atTop (𝓝 p) ∧
          ∀ j : ℕ, ballPathDist (picardIterate f S ξ H z j) p ≤
            ballPathDist (picardMap f S ξ H z) z * ∑' m : ℕ, (L*h)^(j+m) / (j+m)!

def picardWindow : Prop :=
  ∀ {a b M : ℝ}, 0 < a → 0 < b → 0 ≤ M →
    let h := if M = 0 then a else min a (b / M)
    0 < h ∧ h ≤ a ∧ M * h ≤ b

def picardOverlap.{u} : Prop := OverlapTypes.LocalStateLipschitzOnTime.eqOn_overlap.{u}

end Specs.FourVolumes.EQ02
