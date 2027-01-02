import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RotationBlock

noncomputable section
namespace IndexGeometry.GEO12.RotationPlane
open RotationBlock Vertical Complex Equivariant Equivariant.Relative
open scoped ComplexConjugate _root_.Manifold ContDiff
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

def block (x η : ℂ) (v : Pair) : Pair :=
  ((x.re + I * η.re) * v.1 - (x.im - I * η.im) * v.2,
   (x.im + I * η.im) * v.1 + (x.re - I * η.re) * v.2)

def plus (v : Pair) : ℂ := v.1 + I * v.2
def minus (v : Pair) : ℂ := v.1 - I * v.2

namespace Spec
def block_bott : Prop := ∀ (x η : ℂ) (v : Pair),
    odd (block x η v) = bott orthonormalBasisOneI x η (even v)

def plus_block : Prop := ∀ (x η : ℂ) (v : Pair),
    plus (block x η v) = I * η * minus v + x * plus v

def minus_block : Prop := ∀ (x η : ℂ) (v : Pair),
    minus (block x η v) = conj x * minus v + I * conj η * plus v

def block_equivariant : Prop := ∀ (g : Circle) (x η : ℂ) (v : Pair),
    block (g * x) (g * η) v = rotate g (block x η v)

def result : Prop :=
  ∃ (U : Manifold) (_ : MulAction Circle U) (_ : ContMDiffSMul (𝓡 1) U.model ∞ Circle U)
    (D T : Psi.Summand U) (a : SummandAction (G := Circle) (𝓡 1) D)
    (b : SummandAction (G := Circle) (𝓡 1) T) (p : Seam a b),
    Plane p

end Spec
end IndexGeometry.GEO12.RotationPlane
