import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualRimIsotopy
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualSharpCollars
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.IsLocalHomeomorph

noncomputable section
namespace JointTopology.RelativeTrace.Graph
open HandleData SurgeryData Topology Set Filter SmoothManifolds SmoothManifolds.ModelData
open scoped ContDiff
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q}

/-- A two-stage time change. Only the first stage needs the piecewise path.
The second varies the interpolation fraction at the globally smooth endpoint. -/
def firstTime (t : ℝ) := Real.smoothTransition (3*t)

/-- Local conditions on a time-dependent end map. The reverse implication
only tests continuous germs, since continuity of the inverse follows globally. -/
structure LocalTrack (M : Closed.{u} d) (f : ℝ → M.X → M.X) (u : ℝ × M.X) : Prop where
  model : ∃ j : OpenPartialHomeomorph (ℝ × M.X) (ℝ × M.X), u ∈ j.source ∧
    ∀ᶠ y in 𝓝 u, (y.1,f y.1 y.2) = j y
  plots : ∀ {m : ℕ} {s : Set (ModelData.Euclidean m)} (t : s → ℝ) (p : s → M.X) (x : s),
    (t x,p x) = u → ambient id s t x → ContinuousAt p x →
      (charts M.smooth s p x ↔ charts M.smooth s (fun y => f (t y) (p y)) x)

namespace Strip
abbrev Tang (k q : ℕ) := ℝ × V k × V q
abbrev Total (k q : ℕ) := Tang k q × ℝ

def pack {r : ℝ} (t : ℝ) (p : Edge k q r) : Total k q :=
  ((t,p.1.1.val,p.1.2.val),p.2.val)

/-- A smooth ambient change of coordinates preserving the packed strip
and representing the time-dependent map in seam coordinates locally. -/
def Model (R : Replacement a M) (f : ℝ → M.X → M.X) (t : ℝ)
    (p : Edge k q R.width) : Prop :=
  ∃ j : OpenPartialHomeomorph (Total k q) (Total k q),
    pack t p ∈ j.source ∧ ContDiffOn ℝ ∞ j j.source ∧ ContDiffOn ℝ ∞ j.symm j.target ∧
    j.IsImage (range (fun w : ℝ × Edge k q R.width => pack w.1 w.2))
      (range (fun w : ℝ × Edge k q R.width => pack w.1 w.2)) ∧
    ∀ᶠ w in 𝓝 (t,p), ∃ y : Edge k q R.width,
      j (pack w.1 w.2) = pack w.1 y ∧ f w.1 (R.seam w.2) = R.seam y

end Strip

def smoothOfStripType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q} {R : Replacement a M}
    (B : Sharp.Motion R) (ρ : ℝ) (hp : 0 < ρ) (hr : ρ < R.width)
    (f : ℝ → M.X → M.X)
    (start : ∀ x, f 0 x = x) (finish : ∀ x, f 1 x = B.path 1 x)
    (inside : ∀ t (p : Edge k q R.width), |p.2.val| ≤ ρ → LocalTrack M f (t,R.seam p))
    (outside : ∀ t x, x ∉ R.seam '' {p | |p.2.val| ≤ ρ} → f t x = B.path (firstTime t) x),
    ∃ I : EndIsotopy M, ∀ x, I.path 1 x = B.path 1 x

def alignmentOfSmoothingType : Prop :=
  (∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q}
      {R : Replacement a M}, (B : Sharp.Motion R) →
      (∀ x, matchesAt (charts M.smooth) (charts M.smooth) (B.path 1) x) →
      ∃ I : EndIsotopy M, ∀ x, I.path 1 x = B.path 1 x) →
    alignCorrectedType.{u}

end JointTopology.RelativeTrace.Graph
