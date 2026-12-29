import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves
import Mathlib.Topology.ContinuousMap.Compact

/-! Closed boxes and Picard iteration. Compactness gives the uniform metric.
The integral uses a total representative equal to the path on J.
For an interval J, values outside J never enter a segment from s to t in J.
The raw transform is separate from its restriction to a self-map. -/

open Set
noncomputable section
namespace FourVolumes.EQ02
universe u
open scoped Classical

def ClosedBox {E : Type u} [NormedAddCommGroup E] (s₀ a : ℝ) (c : E) (b : ℝ) : Set (ℝ × E) :=
  Icc (s₀ - a) (s₀ + a) ×ˢ Metric.closedBall c b

def BoxBound {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : ℝ → E → E) (s₀ a : ℝ) (c : E) (b M : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 ≤ M ∧
  ContinuousOn (Function.uncurry f) (ClosedBox s₀ a c b) ∧
  ∀ p ∈ ClosedBox s₀ a c b, ‖f p.1 p.2‖ ≤ M

def BoxLipschitz {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : ℝ → E → E) (s₀ a : ℝ) (c : E) (b L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ t ∈ Icc (s₀ - a) (s₀ + a), ∀ x ∈ Metric.closedBall c b,
    ∀ y ∈ Metric.closedBall c b, ‖f t x - f t y‖ ≤ L * ‖x - y‖

abbrev BallPath {E : Type u} [NormedAddCommGroup E] (J : Set ℝ) (c : E) (b : ℝ) : Type u :=
  C(↥J, ↥(Metric.closedBall c b))

def ballPathDist {E : Type u} [NormedAddCommGroup E] {J : Set ℝ} {c : E} {b : ℝ} [CompactSpace ↥J] (z : BallPath J c b) (w : BallPath J c b) : ℝ :=
  dist z w

def ballPathFun {E : Type u} [NormedAddCommGroup E] {J : Set ℝ} {c : E} {b : ℝ} (z : BallPath J c b) : ℝ → E :=
  fun t => if ht : t ∈ J then (z ⟨t, ht⟩ : E) else c

def constantBallPath {E : Type u} [NormedAddCommGroup E] (J : Set ℝ) {c : E} {b : ℝ} (ξ : ↥(Metric.closedBall c b)) : BallPath J c b :=
  ContinuousMap.const _ ξ

def picardValue {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {J : Set ℝ} {c : E} {b : ℝ} (f : ℝ → E → E) (s : J) (ξ : ↥(Metric.closedBall c b)) (z : BallPath J c b) : ℝ → E :=
  fun t => (ξ : E) + ∫ r in (s : ℝ)..t, f r (ballPathFun z r)

def PicardPreserves {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {J : Set ℝ} {c : E} {b : ℝ} (f : ℝ → E → E) (s : J) (ξ : ↥(Metric.closedBall c b)) : Prop :=
  ∀ z : BallPath J c b, ContinuousOn (picardValue f s ξ z) J ∧
    MapsTo (picardValue f s ξ z) J (Metric.closedBall c b)

def picardMap {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {J : Set ℝ} {c : E} {b : ℝ} (f : ℝ → E → E) (s : J) (ξ : ↥(Metric.closedBall c b)) (H : PicardPreserves f s ξ) (z : BallPath J c b) : BallPath J c b :=
  ⟨fun t => ⟨picardValue f s ξ z t, (H z).2 t.property⟩,
    (continuousOn_iff_continuous_domRestrict.mp (H z).1).subtype_mk _⟩

def picardIterate {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {J : Set ℝ} {c : E} {b : ℝ} (f : ℝ → E → E) (s : J) (ξ : ↥(Metric.closedBall c b)) (H : PicardPreserves f s ξ) (z : BallPath J c b) (n : ℕ) : BallPath J c b :=
  (picardMap f s ξ H)^[n] z

def picardFromInitial {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {J : Set ℝ} {c : E} {b : ℝ} (f : ℝ → E → E) (s : J) (ξ : ↥(Metric.closedBall c b)) (H : PicardPreserves f s ξ) (n : ℕ) : BallPath J c b :=
  picardIterate f s ξ H (constantBallPath J ξ) n

namespace BoxTypes
set_option linter.unusedVariables false

def ClosedBox := ∀ {E : Type u} [NormedAddCommGroup E] (s₀ a : ℝ) (c : E) (b : ℝ), Set (ℝ × E)

def BoxBound := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : ℝ → E → E) (s₀ a : ℝ) (c : E) (b M : ℝ), Prop

def BoxLipschitz := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : ℝ → E → E) (s₀ a : ℝ) (c : E) (b L : ℝ), Prop

def BallPath := ∀ {E : Type u} [NormedAddCommGroup E] (J : Set ℝ) (c : E) (b : ℝ), Type u

def ballPathDist := ∀ {E : Type u} [NormedAddCommGroup E] {J : Set ℝ} {c : E} {b : ℝ} [CompactSpace ↥J] (z : FourVolumes.EQ02.BallPath J c b) (w : FourVolumes.EQ02.BallPath J c b), ℝ

def ballPathFun := ∀ {E : Type u} [NormedAddCommGroup E] {J : Set ℝ} {c : E} {b : ℝ} (z : FourVolumes.EQ02.BallPath J c b), ℝ → E

def constantBallPath := ∀ {E : Type u} [NormedAddCommGroup E] (J : Set ℝ) {c : E} {b : ℝ} (ξ : ↥(Metric.closedBall c b)), FourVolumes.EQ02.BallPath J c b

def picardValue := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {J : Set ℝ} {c : E} {b : ℝ} (f : ℝ → E → E) (s : J) (ξ : ↥(Metric.closedBall c b)) (z : FourVolumes.EQ02.BallPath J c b), ℝ → E

def PicardPreserves := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {J : Set ℝ} {c : E} {b : ℝ} (f : ℝ → E → E) (s : J) (ξ : ↥(Metric.closedBall c b)), Prop

def picardMap := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {J : Set ℝ} {c : E} {b : ℝ} (f : ℝ → E → E) (s : J) (ξ : ↥(Metric.closedBall c b)) (H : FourVolumes.EQ02.PicardPreserves f s ξ) (z : FourVolumes.EQ02.BallPath J c b), FourVolumes.EQ02.BallPath J c b

def picardIterate := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {J : Set ℝ} {c : E} {b : ℝ} (f : ℝ → E → E) (s : J) (ξ : ↥(Metric.closedBall c b)) (H : FourVolumes.EQ02.PicardPreserves f s ξ) (z : FourVolumes.EQ02.BallPath J c b) (n : ℕ), FourVolumes.EQ02.BallPath J c b

def picardFromInitial := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {J : Set ℝ} {c : E} {b : ℝ} (f : ℝ → E → E) (s : J) (ξ : ↥(Metric.closedBall c b)) (H : FourVolumes.EQ02.PicardPreserves f s ξ) (n : ℕ), FourVolumes.EQ02.BallPath J c b

end BoxTypes
end FourVolumes.EQ02
