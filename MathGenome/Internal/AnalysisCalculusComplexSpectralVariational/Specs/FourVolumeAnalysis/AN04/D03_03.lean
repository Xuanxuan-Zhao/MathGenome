import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.LocalQuotientsArithmetic
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.Analysis.SpecialFunctions.Integrability.PosLog
import Mathlib.MeasureTheory.Integral.CircleAverage

noncomputable section
open Set D12Complex D12Complex.LocalQuotientsArithmetic
open scoped Classical
namespace FourVolumeAnalysis.Nevanlinna
abbrev Map := ℂ → RiemannSphere

/- AN04-D03-03. The real formulas are totalized for ease of composition.
The source uses r ≥ 1 and nonconstant plane meromorphic maps, extending
zero and pole counts and T to NonzeroMap, and proximity also to zero. -/
namespace Expected

def NonconstantMap_type := Map → Prop
def NonconstantMap : NonconstantMap_type := fun F => ScalarMeromorphicOn univ F ∧ ∃ z w, F z ≠ F w

def NonzeroMap_type := Map → Prop
def NonzeroMap : NonzeroMap_type := fun F => ScalarMeromorphicOn univ F ∧ ∃ z, F z ≠ sphereFinite 0

def order_type := Map → ℂ → WithTop ℤ
def order : order_type := fun F => meromorphicOrderAt (scalarFinitePart F)

def multiplicity_type := Map → RiemannSphere → ℂ → ℕ
def multiplicity : multiplicity_type := fun F a z =>
  if F z = a then
    if a = sphereInfty then (-(order F z).untop₀).toNat
    else (meromorphicOrderAt (fun w => scalarFinitePart F w - finiteCoordinate a) z).untop₀.toNat
  else 0

def weight_type := ℝ → ℂ → ℝ
def weight : weight_type := fun r z =>
  if z = 0 then Real.log r else if ‖z‖ ≤ r then Real.log (r / ‖z‖) else 0

def counting_type := Map → RiemannSphere → ℝ → ℝ
def counting : counting_type := fun F a r =>
  ∑ᶠ z : ℂ, (multiplicity F a z : ℕ) * weight r z

def reducedCounting_type := Map → RiemannSphere → ℝ → ℝ
def reducedCounting : reducedCounting_type := fun F a r =>
  ∑ᶠ z : ℂ, (min 1 (multiplicity F a z) : ℕ) * weight r z

def proximity_type := Map → ℝ → ℝ
def proximity : proximity_type := fun F r =>
  Real.circleAverage (fun z => Real.posLog ‖scalarFinitePart F z‖) 0 r

def characteristic_type := Map → ℝ → ℝ
def characteristic : characteristic_type := fun F r => proximity F r + counting F sphereInfty r

def leading_type := {F : Map // NonzeroMap F} → ℂ
def leading : leading_type := fun F => meromorphicTrailingCoeffAt (scalarFinitePart F.val) 0

def derivative_type := Map → Map
def derivative : derivative_type := fun F => fill (deriv (scalarFinitePart F))

def meromorphicAdd_type := Map → Map → Map
def meromorphicAdd : meromorphicAdd_type := D12Complex.LocalQuotientsArithmetic.add

def meromorphicSub_type := Map → Map → Map
def meromorphicSub : meromorphicSub_type := D12Complex.LocalQuotientsArithmetic.sub

def meromorphicMul_type := Map → Map → Map
def meromorphicMul : meromorphicMul_type := D12Complex.LocalQuotientsArithmetic.mul

def meromorphicDiv_type := Map → Map → Map
def meromorphicDiv : meromorphicDiv_type := D12Complex.LocalQuotientsArithmetic.div

def meromorphicInv_type := Map → Map
def meromorphicInv : meromorphicInv_type := D12Complex.LocalQuotientsArithmetic.inv

def meromorphicNeg_type := Map → Map
def meromorphicNeg : meromorphicNeg_type := D12Complex.LocalQuotientsArithmetic.neg

def finiteMultiplicity_type : Prop := ∀ (F : Map), ScalarMeromorphicOn univ F → ∀ (a : RiemannSphere) (r : ℝ),
    {z : ℂ | ‖z‖ ≤ r ∧ multiplicity F a z ≠ 0}.Finite

def integrable_type : Prop := ∀ (F : Map), ScalarMeromorphicOn univ F → ∀ r : ℝ,
    CircleIntegrable (fun z => Real.log ‖scalarFinitePart F z‖) 0 r ∧
    CircleIntegrable (fun z => Real.posLog ‖scalarFinitePart F z‖) 0 r

def weight_boundary_type : Prop := ∀ (r : ℝ), 1 ≤ r → ∀ z : ℂ, ‖z‖ = r → weight r z = 0

def weight_nonneg_type : Prop := ∀ (r : ℝ), 1 ≤ r → ∀ z : ℂ, 0 ≤ weight r z

def leading_ne_zero_type : Prop := ∀ F, leading F ≠ 0

def proximity_zero_type : Prop := ∀ r : ℝ, proximity (fun _ => sphereFinite 0) r = 0

end Expected
end FourVolumeAnalysis.Nevanlinna
