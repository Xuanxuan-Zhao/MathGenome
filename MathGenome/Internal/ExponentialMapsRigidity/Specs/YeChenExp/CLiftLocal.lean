import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CLiftDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Specs.YeChenExp.CLiftLocal

open CLiftDef

universe u v

/-- The radial map in the disk coordinate. -/
def radialStretch (M : ℝ) (z : ℂ) : ℂ :=
  z * (‖z‖ ^ (M - 1) : ℝ)

/-- The lift acts by this real-linear stretch in the chart coordinate. -/
def horizontalStretch (M : ℝ) (z : ℂ) : ℂ :=
  (M * z.re : ℝ) + Complex.I * (z.im : ℂ)

def chart_endpoint_unique_type : Prop :=
  ∀ {M : ℝ} {U : Set ℂ} {G : ℂ → ℂ} {x : ℂ},
    1 < M → D12Complex.HolomorphicOn U G →
    ∀ c c' : CLiftChart M U G x, c.J (M : ℂ) = c'.J (M : ℂ)

def endpoint_recovery_type : Prop :=
  ∀ {M : ℝ} {L : Type u} [Countable L] (d : CLiftData M L) {x y : d.A},
    d.label x = d.label y → endpoint d x = endpoint d y → x = y

def radialStretch_inverse_type : Prop :=
  ∀ {M : ℝ}, 0 < M → ∀ z : ℂ, z ≠ 0 →
    radialStretch M⁻¹ (radialStretch M z) = z

def endpoint_radial_type : Prop :=
  ∀ {M : ℝ} {L : Type u} [Countable L] (d : CLiftData M L) (x : d.A),
    d.G (d.label x) (endpoint d x) = radialStretch M (d.G (d.label x) x)

def endpoint_cubic_type : Prop :=
  ∀ {L : Type u} [Countable L] (d : CLiftData 3 L) (x : d.A),
    d.G (d.label x) (endpoint d x) = d.G (d.label x) x * (‖d.G (d.label x) x‖ ^ 2 : ℝ)

/-- Two chart conjugates for the same label agree wherever their horizontal
segments are defined and start at the same point. -/
def conjugates_compatible_type : Prop :=
  ∀ {M : ℝ} {U : Set ℂ} {G : ℂ → ℂ} {x y : ℂ},
    1 < M → D12Complex.HolomorphicOn U G →
    ∀ (c : CLiftChart M U G x) (c' : CLiftChart M U G y) (z w : ℂ),
      0 < z.re → 0 < w.re →
      (∀ t ∈ Icc (1 : ℝ) M, horizontalStretch t z ∈ c.domain) →
      (∀ t ∈ Icc (1 : ℝ) M, horizontalStretch t w ∈ c'.domain) →
      c.J z = c'.J w →
      c.J (horizontalStretch M z) = c'.J (horizontalStretch M w)

/-- An ambient smooth representative gives a Jacobian even on a label
whose fiber has empty interior. The inverse is taken on the open image of
the restricted chart. -/
def local_stretch_type : Prop :=
  ∀ {M : ℝ} {L : Type u} [Countable L] (d : CLiftData M L) (x : d.A)
    (c : CLiftChart M (d.U (d.label x)) (d.G (d.label x)) x),
    ∃ (V : Set ℂ) (K : ℂ → ℂ),
      IsOpen V ∧ (1 : ℂ) ∈ V ∧ V ⊆ c.domain ∧
      (∀ z ∈ V, 0 < z.re ∧ ∀ t ∈ Icc (1 : ℝ) M, horizontalStretch t z ∈ c.domain) ∧
      D12Complex.BiholomorphicPair V (c.J '' V) c.J K ∧
      let F := fun y => c.J (horizontalStretch M (K y))
      ContDiffOn ℝ ∞ F (c.J '' V) ∧
      (∀ y : d.A, (y : ℂ) ∈ c.J '' V → d.label y = d.label x → endpoint d y = F y) ∧
      Base.Jac F x = M * ‖deriv c.J (M : ℂ) / deriv c.J 1‖ ^ 2

/-- When the chart derivative ratios tend to one, the Jacobians of the
local smooth representatives for the cubic radial stretch tend to three. -/
def threefold_jacobian_limit_type : Prop :=
  ∀ {ι : Type v} {L : Type u} [Countable L] (l : Filter ι)
    (d : ι → CLiftData 3 L) (x : ∀ i, (d i).A),
    Tendsto (fun i => ‖deriv ((d i).chart (x i)).J 3 / deriv ((d i).chart (x i)).J 1‖)
      l (𝓝 1) →
    ∃ F : ι → ℂ → ℂ,
      (∀ i, ∃ W : Set ℂ, IsOpen W ∧ (x i : ℂ) ∈ W ∧ ContDiffOn ℝ ∞ (F i) W ∧
        ∀ y : (d i).A, (y : ℂ) ∈ W → (d i).label y = (d i).label (x i) →
          endpoint (d i) y = F i y) ∧
      Tendsto (fun i => Base.Jac (F i) (x i)) l (𝓝 3)

end Specs.YeChenExp.CLiftLocal
