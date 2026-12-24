import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia

open D12Complex Function Set
open D12Complex.SphericalCompleteness

namespace Specs.YeChenExp.JuliaLaws

def fatou_isOpen_type : Prop :=
  ∀ c : ℂ, IsOpen (Julia.Fatou c)

def julia_isClosed_type : Prop :=
  ∀ c : ℂ, IsClosed (Julia.J c)

def preimage_fatou_type : Prop :=
  ∀ c : ℂ, c ≠ 0 → Exp.f c ⁻¹' Julia.Fatou c = Julia.Fatou c

def preimage_julia_type : Prop :=
  ∀ c : ℂ, c ≠ 0 → Exp.f c ⁻¹' Julia.J c = Julia.J c

def normal_on_fatouComponent_type : Prop :=
  ∀ c z : ℂ, z ∈ Julia.Fatou c →
    SphericallyNormal (Julia.fatouComponent c z) (Julia.iterateFamily c)

def repelling_mem_julia_type : Prop :=
  ∀ (c : ℂ), c ≠ 0 → ∀ (p : ℕ) (z : ℂ), Exp.Repelling c p z → z ∈ Julia.J c

/-- The union of all strictly positive forward images of a disk meeting the Julia set. -/
def forward_images_disk_eq_punctured_type : Prop :=
  ∀ (c : ℂ), c ≠ 0 → ∀ (w : ℂ) (r : ℝ),
    (Base.disk w r ∩ Julia.J c).Nonempty →
    (⋃ n : ℕ, (Exp.f c)^[n + 1] '' Base.disk w r) = ({0} : Set ℂ)ᶜ

end Specs.YeChenExp.JuliaLaws
