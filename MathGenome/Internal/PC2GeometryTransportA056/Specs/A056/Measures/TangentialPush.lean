import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.NormalPush
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.OrientedSuperposition
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C02_AREA

noncomputable section
open MeasureTheory TopologicalSpace
open scoped NNReal ENNReal
namespace A056.TangentialPush

structure Piece (d N : ℕ) where
  domain : Set (E d)
  compact : IsCompact domain
  parametrization : E d → E N
  lip : ∃ C, LipschitzWith C parametrization
  lower : ∃ B : ℝ≥0, ∀ x ∈ domain, ∀ y ∈ domain,
    dist x y ≤ B * dist (parametrization x) (parametrization y)
  weight : E d → ℝ
  integrable : IntegrableOn weight domain
  integer : ∀ᵐ x ∂volume.restrict domain, ∃ z : ℤ, weight x = z

variable {d N q : ℕ}

def Piece.cost (p : Piece d N) :=
  ∫⁻ x in p.domain, ENNReal.ofReal |p.weight x| * columnJacobianAtENNReal p.parametrization x

def pull (α : AmbientTest q d) (F : E d → E q) (x : E d) : ℝ :=
  α (F x) (fun i => fderiv ℝ F x (EuclideanSpace.basisFun (Fin d) ℝ i))

def Piece.term (p : Piece d N) (f : E N → E q) (α : AmbientTest q d) (x : E d) :=
  p.weight x * pull α (f ∘ p.parametrization) x

namespace Spec

def pairing : Prop :=
  ∀ {d N : ℕ} {T : AmbientCurrent N d}, CompactNormal T → IsIntegerRectifiable T →
    ∃ p : ℕ → Piece d N,
      (∀ i, Set.MapsTo (p i).parametrization (p i).domain (currentSupport T)) ∧
      (∑' i, (p i).cost) ≤ currentMass T ∧
      ∀ {q : ℕ} {f : E N → E q} {L : ℝ≥0} {S : AmbientCurrent q d},
        LipschitzWith L f → IsPushLimit T f S → ∀ α : AmbientTest q d,
        (∀ i, IntegrableOn ((p i).term f α) (p i).domain ∧
          (∫⁻ x in (p i).domain, ‖(p i).term f α x‖ₑ) ≤
            ENNReal.ofReal (SmoothHomotopySpec.testNorm α * (L : ℝ)^d) * (p i).cost) ∧
        HasSum (fun i => ∫ x in (p i).domain, (p i).term f α x) (S α)

def product : Prop :=
  ∀ {N : ℕ} {m : ℤ} {T : AmbientCurrent N m} {P : AmbientCurrent (N+1) (m+1)},
    CompactNormal T → IsIntegerRectifiable T → IsIntervalProduct T P →
    IsIntegerRectifiable P

end Spec
end A056.TangentialPush
