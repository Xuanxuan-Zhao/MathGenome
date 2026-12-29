import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Barrier

open Set
namespace FourVolumes.EQ02.MovingBox
local notation "V" n:max => Fin n → ℝ

def Hyp {n : ℕ} (T : Set ℝ) (U : Set (ℝ × (V n))) (f : ℝ → (V n) → (V n))
    (B : Set ℝ) (v w : ℝ → (V n)) : Prop :=
  BarrierField T U f ∧ LocalStateLipschitzOnTime T U f ∧
  OrdConnected B ∧ DifferentiableOn ℝ v B ∧ DifferentiableOn ℝ w B ∧
  ∀ t ∈ B, v t ≤ w t ∧ ∀ z ∈ Icc (v t) (w t), (t,z) ∈ U ∧
    ∀ i, (z i = v t i → derivWithin v B t i ≤ f t z i) ∧
      (z i = w t i → f t z i ≤ derivWithin w B t i)

def movingBoxes : Prop :=
  ∀ {n : ℕ} {T : Set ℝ} {U : Set (ℝ × (V n))} {f : ℝ → (V n) → (V n)}
    {B : Set ℝ} {v w : ℝ → (V n)} {I : Set ℝ} {x : ℝ → (V n)} {s : ℝ},
    Hyp T U f B v w → ClassicalSolution U f I x →
    s ∈ I → s ∈ B → x s ∈ Icc (v s) (w s) →
    (∀ t ∈ I, t ∈ B → s ≤ t → x t ∈ Icc (v t) (w t)) ∧
    ∃ J y, MaximalClassicalSolution U f J y ∧ ExtendsCurve I x J y ∧
      ∀ t ∈ B, s ≤ t → t ∈ J ∧ y t ∈ Icc (v t) (w t)

def squareExample : Prop :=
  let f : ℝ → (ℝ × ℝ) → ℝ × ℝ := fun _ z => (-z.2 * (1-z.2), 0)
  let x : ℝ → ℝ × ℝ := fun t => (-t/4, 1/2)
  BarrierField univ univ f ∧ LocalStateLipschitzOnTime univ univ f ∧
  (∀ t, f t (0,0) = 0 ∧ f t (1,1) = 0 ∧ (f t (0,1/2)).1 < 0) ∧
  ClassicalIVP univ f univ x 0 (0,1/2) ∧
  x 0 ∈ Icc (0,0) (1,1) ∧ ∀ t > 0, x t ∉ Icc (0,0) (1,1)

end FourVolumes.EQ02.MovingBox
