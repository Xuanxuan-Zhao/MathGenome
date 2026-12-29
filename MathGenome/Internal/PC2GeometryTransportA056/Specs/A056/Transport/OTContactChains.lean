import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTCycles
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

noncomputable section
namespace A056.OTContactChains
universe u v
variable {X : Type u} {Y : Type v} {Γ : Set (X × Y)}

/-- The tuple is in reverse chronological order, ending with the fixed anchor. -/
def value (c : X × Y → ℝ) {n : ℕ} (z : Fin (n+1) → Γ) (x : X) : ℝ :=
  (∑ i : Fin n, c ((z i.castSucc).val.1, (z i.succ).val.2)) +
    c (x, (z 0).val.2) - ∑ i, c (z i).val

def potential (c : X × Y → ℝ) (a : Γ) (x : X) : EReal :=
  ⨅ n : ℕ, ⨅ z : Fin (n+1) → Γ, ⨅ _ : z (Fin.last n) = a, (value c z x : EReal)

def transform (c : X × Y → ℝ) (f : X → EReal) (y : Y) : EReal :=
  ⨅ x : X, ⨅ r : ℝ, ⨅ _ : f x = (r : EReal), ((c (x,y) - r : ℝ) : EReal)

def contactType : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {c : X × Y → ℝ} {Γ : Set (X × Y)}, Continuous c →
    CostCyclicallyMonotone (fun p => (c p : EReal)) Γ → ∀ a : Γ,
    let f := potential c a
    let g := transform c f
    UpperSemicontinuous f ∧ UpperSemicontinuous g ∧
    f a.val.1 = 0 ∧
    (∀ x, f x ≤ ((c (x,a.val.2) - c a.val : ℝ) : EReal)) ∧
    (∀ y, g y ≤ (c (a.val.1,y) : EReal)) ∧
    (∀ x y (r s : ℝ), f x = r → g y = s → r + s ≤ c (x,y)) ∧
    (∀ p ∈ Γ, ∃ r s : ℝ, f p.1 = r ∧ g p.2 = s ∧ r + s = c p)

end A056.OTContactChains
