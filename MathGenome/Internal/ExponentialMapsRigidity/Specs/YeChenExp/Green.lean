import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Harmonic

noncomputable section

open Set Filter D12Complex
open scoped ENNReal Topology

namespace Specs.YeChenExp.Green

open Base (unitDisk disk)
open Geometry (IsRiemannComponent normalizedRiemannPair conformalRadius)

abbrev planeGreenExtended_type := Geometry.green_type

/-- The shared Green kernel, with an infinite value at an interior pole. -/
def planeGreenExtended : planeGreenExtended_type := Geometry.green

abbrev planeGreen_type := Set ℂ → ℂ → ℂ → ℝ

/-- The real representative gives the finite height off the pole and uses
`ENNReal.toReal`'s zero convention at the pole. -/
def planeGreen : planeGreen_type :=
  fun U x y => (planeGreenExtended U x y).toReal

def planeGreen_eq_riemann_type : Prop :=
  ∀ {U : Set ℂ} {x y : ℂ} {ψ φ : ℂ → ℂ},
    IsRiemannComponent U x →
    BiholomorphicPair unitDisk (connectedComponentIn U x) ψ φ →
    ψ 0 = x → y ∈ connectedComponentIn U x → y ≠ x →
    planeGreen U x y = -Real.log ‖φ y‖

def planeGreenExtended_eq_riemann_type : Prop :=
  ∀ {U : Set ℂ} {x y : ℂ} {ψ φ : ℂ → ℂ},
    IsRiemannComponent U x →
    BiholomorphicPair unitDisk (connectedComponentIn U x) ψ φ →
    ψ 0 = x → y ∈ connectedComponentIn U x → y ≠ x →
    Geometry.green U x y = ENNReal.ofReal (-Real.log ‖φ y‖)

def planeGreen_zero_type : Prop :=
  ∀ {U : Set ℂ} {x y : ℂ}, y ∉ connectedComponentIn U x → planeGreen U x y = 0

def planeGreenExtended_pole_type : Prop :=
  ∀ {U : Set ℂ} {x : ℂ}, x ∈ U → planeGreenExtended U x x = ⊤

def planeGreenExtended_of_ne_type : Prop :=
  ∀ {U : Set ℂ} {x y : ℂ}, y ≠ x →
    planeGreenExtended U x y = ENNReal.ofReal (planeGreen U x y)

def planeGreenExtended_zero_type : Prop :=
  ∀ {U : Set ℂ} {x y : ℂ}, y ∉ connectedComponentIn U x → planeGreenExtended U x y = 0

def planeGreen_pos_type : Prop :=
  ∀ {U : Set ℂ} {x y : ℂ}, IsRiemannComponent U x →
    y ∈ connectedComponentIn U x → y ≠ x → 0 < planeGreen U x y

def planeGreen_symm_type : Prop :=
  ∀ {U : Set ℂ} {x y : ℂ}, IsRiemannComponent U x →
    y ∈ connectedComponentIn U x → planeGreen U x y = planeGreen U y x

def planeGreenExtended_symm_type : Prop :=
  ∀ {U : Set ℂ} {x y : ℂ}, IsRiemannComponent U x →
    y ∈ connectedComponentIn U x → Geometry.green U x y = Geometry.green U y x

def planeGreen_biholomorphic_type : Prop :=
  ∀ {U V : Set ℂ} {x y : ℂ} {f : ℂ → ℂ},
    IsRiemannComponent U x → IsRiemannComponent V (f x) →
    IsBiholomorphism (connectedComponentIn U x) (connectedComponentIn V (f x)) f →
    y ∈ connectedComponentIn U x → planeGreen V (f x) (f y) = planeGreen U x y

def planeGreenExtended_biholomorphic_type : Prop :=
  ∀ {U V : Set ℂ} {x y : ℂ} {f : ℂ → ℂ},
    IsRiemannComponent U x → IsRiemannComponent V (f x) →
    IsBiholomorphism (connectedComponentIn U x) (connectedComponentIn V (f x)) f →
    y ∈ connectedComponentIn U x →
    planeGreenExtended V (f x) (f y) = planeGreenExtended U x y

def planeGreen_harmonic_type : Prop :=
  ∀ {U : Set ℂ} {x : ℂ}, IsRiemannComponent U x →
    HarmonicOn (connectedComponentIn U x \ {x}) (planeGreen U x)

def planeGreen_regular_part_type : Prop :=
  ∀ {U : Set ℂ} {x : ℂ}, IsRiemannComponent U x →
    HarmonicOn (connectedComponentIn U x) (fun y =>
      if y = x then Real.log (conformalRadius U x)
      else planeGreen U x y + Real.log ‖y - x‖)

def planeGreen_regular_limit_type : Prop :=
  ∀ {U : Set ℂ} {x : ℂ}, IsRiemannComponent U x →
    Tendsto (fun y => planeGreen U x y + Real.log ‖y - x‖)
      (𝓝[≠] x) (𝓝 (Real.log (conformalRadius U x)))

def planeGreen_boundary_type : Prop :=
  ∀ {U : Set ℂ} {x b : ℂ}, IsRiemannComponent U x →
    b ∉ connectedComponentIn U x → Tendsto (planeGreen U x) (𝓝 b) (𝓝 0)

def planeGreen_infinity_type : Prop :=
  ∀ {U : Set ℂ} {x : ℂ}, IsRiemannComponent U x →
    Tendsto (planeGreen U x) (cocompact ℂ) (𝓝 0)

def planeGreen_mono_type : Prop :=
  ∀ {U V : Set ℂ} {x y : ℂ}, IsRiemannComponent U x → IsRiemannComponent V x →
    U ⊆ V → planeGreen U x y ≤ planeGreen V x y

def planeGreenExtended_mono_type : Prop :=
  ∀ {U V : Set ℂ} {x y : ℂ}, IsRiemannComponent U x → IsRiemannComponent V x →
    U ⊆ V → planeGreenExtended U x y ≤ planeGreenExtended V x y

def planeGreen_unitDisk_type : Prop :=
  ∀ {a z : ℂ}, a ∈ unitDisk → z ∈ unitDisk →
    planeGreen unitDisk a z = -Real.log ‖(z - a) / (1 - star a * z)‖

def planeGreen_disk_type : Prop :=
  ∀ {c a z : ℂ} {r : ℝ}, 0 < r → a ∈ disk c r → z ∈ disk c r →
    let A := (a - c) / (r : ℂ)
    let Z := (z - c) / (r : ℂ)
    planeGreen (disk c r) a z = -Real.log ‖(Z - A) / (1 - star A * Z)‖

end Specs.YeChenExp.Green
