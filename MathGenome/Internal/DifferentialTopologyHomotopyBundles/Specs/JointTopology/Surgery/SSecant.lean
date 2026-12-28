import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SPlanes
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace JointTopology.Whitney.SecantContracts
open Filter Topology Asymptotics ContDiff
local notation "E" n:max => EuclideanSpace ℝ (Fin n)

def secantExpansionType : Prop :=
  ∀ {n m : ℕ} {g : E n → E m} {a : E n} {u v : ℕ → E n},
    ContDiffAt ℝ ∞ g a → Tendsto u atTop (𝓝 a) → Tendsto v atTop (𝓝 a) →
    (fun i => g (u i) - g (v i) - fderiv ℝ g a (u i - v i)) =o[atTop]
      (fun i => ‖u i - v i‖)

def secantTransportType : Prop :=
  ∀ {n : ℕ} {g : E n → E n} {a : E n} {u v : ℕ → E n} {L : Plane n},
    ContDiffAt ℝ ∞ g a → Tendsto u atTop (𝓝 a) → Tendsto v atTop (𝓝 a) →
    PlaneLimit (fun i => Submodule.span ℝ {u i - v i}) L →
    Function.Bijective (fderiv ℝ g a) →
    PlaneLimit (fun i => Submodule.span ℝ {g (u i) - g (v i)})
      (L.map (fderiv ℝ g a).toLinearMap)

def secantKernelType : Prop :=
  ∀ {n m : ℕ} {g : E n → E m} {a : E n} {u v : ℕ → E n} {L : Plane n},
    ContDiffAt ℝ ∞ g a → Tendsto u atTop (𝓝 a) → Tendsto v atTop (𝓝 a) →
    PlaneLimit (fun i => Submodule.span ℝ {u i - v i}) L →
    (∀ᶠ i in atTop, g (u i) = g (v i)) →
    L ≤ LinearMap.ker (fderiv ℝ g a).toLinearMap

end JointTopology.Whitney.SecantContracts
