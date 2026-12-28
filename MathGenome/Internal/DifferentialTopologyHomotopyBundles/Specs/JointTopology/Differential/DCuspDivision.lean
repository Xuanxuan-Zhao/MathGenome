import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DGerms

namespace JointTopology.SurfaceGerm.Cusp
open Filter Topology Set
noncomputable section

abbrev Space := ℝ × Plane
abbrev Scalar := Plane → ℝ

def X (g : Scalar) (p : Plane) := deriv (fun x => g (x,p.2)) p.1
def Y (g : Scalar) (p : Plane) := deriv (fun y => g (p.1,y)) p.2

def Hyp (g : Scalar) : Prop :=
  SmoothNear g 0 ∧ Y g 0 = 0 ∧ Y (Y g) 0 = 0 ∧
    X (Y g) 0 ≠ 0 ∧ Y (Y (Y g)) 0 ≠ 0

def Normal (g : Scalar) : Prop :=
  SmoothNear g 0 ∧ (∀ x : ℝ, g (x,0) = 0) ∧ Y g 0 = 0 ∧
    Y (Y g) 0 = 0 ∧ X (Y g) 0 = 1 ∧ Y (Y (Y g)) 0 = 6

def model (p : Plane) := p.1 * p.2 + p.2 ^ 3
def rem (g : Scalar) (p : Plane) := g p - model p
def path (g : Scalar) (s : ℝ) (p : Plane) := model p + s * rem g p

def doubleZero (A : Scalar) (s : ℝ) : Prop :=
  A (s,0) = 0 ∧ Y A (s,0) = 0

/-- v and y are mutually inverse local parameters. -/
def Curve (g v y : Scalar) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 1, SmoothNear v (s,0) ∧ SmoothNear y (s,0) ∧
    v (s,0) = 0 ∧ y (s,0) = 0 ∧ Y y (s,0) = 1 ∧
    (∀ᶠ p in 𝓝 (s,(0:ℝ)), v (p.1,y p) = p.2 ∧ y (p.1,v p) = p.2) ∧
    ∀ᶠ p : Space in 𝓝 (s,0), Y (path g p.1) p.2 = 0 ↔
      p.2.1 = -3 * v (p.1,p.2.2)^2

def Restrictions (g y we wo re ro : Scalar) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 1, SmoothNear we (s,0) ∧ SmoothNear wo (s,0) ∧
    SmoothNear re (s,0) ∧ SmoothNear ro (s,0) ∧ wo (s,0) = 1 ∧
    doubleZero re s ∧ doubleZero ro s ∧
    ∀ᶠ p in 𝓝 (s,(0:ℝ)),
      X (path g p.1) (-3*p.2^2,y p) = we (p.1,p.2^2) + p.2 * wo (p.1,p.2^2) ∧
      rem g (-3*p.2^2,y p) = re (p.1,p.2^2) + p.2 * ro (p.1,p.2^2)

def Identity (g A B : Scalar) (C : Space → ℝ) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 1, SmoothNear A (s,0) ∧ SmoothNear B (s,0) ∧
    SmoothNear C (s,0) ∧ doubleZero A s ∧ doubleZero B s ∧ C (s,0) = 0 ∧
    ∀ᶠ p : Space in 𝓝 (s,0),
      rem g p.2 = A (p.1,p.2.1) + B (p.1,p.2.1) * X (path g p.1) p.2 +
        C p * Y (path g p.1) p.2

namespace Contracts
def normalize : Prop :=
  ∀ g : Scalar, Hyp g → ∃ h : Scalar, Normal h ∧ RightLeft (GraphMap g) 0 (GraphMap h) 0

def division : Prop :=
  ∀ g : Scalar, Normal g → ∃ v y we wo re ro A B : Scalar, ∃ C : Space → ℝ,
    Curve g v y ∧ Restrictions g y we wo re ro ∧ Identity g A B C
end Contracts
end
end JointTopology.SurfaceGerm.Cusp
