import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U059.Objects
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! R057-P2-01-060. Complex Dirichlet spectral data, with index i for
the (i+1)-st mode. The coefficient and energy identity also serve 061. -/
noncomputable section
open P201 P201Specs.Dirichlet P201.Elliptic Filter
open Specs.NotesR057.P201.U059
namespace Specs.NotesR057.P201.U060

abbrev coeffCType := {n : ℕ} → (Ω : Domain n) →
  HilbertBasis ℕ ℂ (Hℂ Ω) → ℕ → Hℂ Ω → ℂ
abbrev coeffC : coeffCType := fun _Ω e i x => inner ℂ (e i) x

abbrev EnergyIdentityCType := {n : ℕ} → (Ω : Domain n) → MatrixField n →
  HilbertBasis ℕ ℂ (Hℂ Ω) → (ℕ → ℝ) → Prop
def EnergyIdentityC : EnergyIdentityCType := fun Ω A e ev =>
  ∀ u : Vℂ Ω, HasSum (fun i => ev i * ‖coeffC Ω e i (Jℂ Ω u)‖ ^ 2)
    (B Ω A u u).re

abbrev operatorEigenspaceCType := {n : ℕ} → (Ω : Domain n) →
  DenseForm ℂ (Hℂ Ω) → ℝ → Submodule ℂ (Hℂ Ω)
def operatorEigenspaceC : operatorEigenspaceCType := fun Ω a r =>
  (L Ω a).graph.comap
    ((LinearMap.id : Hℂ Ω →ₗ[ℂ] Hℂ Ω).prod (r • LinearMap.id))

abbrev OperatorDataCType := {n : ℕ} → (Ω : Domain n) → DenseForm ℂ (Hℂ Ω) →
  HilbertBasis ℕ ℂ (Hℂ Ω) → (ℕ → ℝ) → (ℕ → Vℂ Ω) → Prop
def OperatorDataC : OperatorDataCType := fun Ω a e ev v =>
  (∀ i, 0 < ev i) ∧ Monotone ev ∧ Tendsto ev atTop atTop ∧
  (∀ i, Jℂ Ω (v i) = e i ∧ (e i, ev i • e i) ∈ (L Ω a).graph) ∧
  (∀ r : ℝ, 0 < r → {i | ev i = r}.Finite ∧
    operatorEigenspaceC Ω a r = Submodule.span ℂ (e '' {i | ev i = r}) ∧
    Module.finrank ℂ (operatorEigenspaceC Ω a r) = {i | ev i = r}.ncard) ∧
  (∀ x : Hℂ Ω, x ∈ (L Ω a).domain ↔
    Summable (fun i => ev i ^ 2 * ‖coeffC Ω e i x‖ ^ 2)) ∧
  (∀ x : (L Ω a).domain,
    HasSum (fun i => ((ev i : ℂ) * coeffC Ω e i x.val) • e i) (L Ω a x))

abbrev FormDataCType := {n : ℕ} → (Ω : Domain n) → MatrixField n →
  HilbertBasis ℕ ℂ (Hℂ Ω) → (ℕ → ℝ) → (ℕ → Vℂ Ω) → Prop
def FormDataC : FormDataCType := fun Ω A e ev v =>
  (let w : ℕ → Vℂ Ω := fun i => (Real.sqrt (ev i))⁻¹ • v i
   (∀ i j, B Ω A (w i) (w j) = if i = j then 1 else 0) ∧
   (Submodule.span ℂ (Set.range w)).topologicalClosure = ⊤) ∧
  EnergyIdentityC Ω A e ev ∧
  (∀ x : Hℂ Ω, x ∈ (Jℂ Ω).range ↔
    Summable (fun i => ev i * ‖coeffC Ω e i x‖ ^ 2))

end Specs.NotesR057.P201.U060
