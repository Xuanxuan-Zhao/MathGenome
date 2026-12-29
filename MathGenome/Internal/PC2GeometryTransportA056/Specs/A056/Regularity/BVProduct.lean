import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimizerData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SmoothConvolution
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace A056.BVProduct

abbrev Whole (n : ℕ) := ↥(univ : Set (E n))

variable {n k : ℕ} (L : Submodule ℝ (E n)) (J : E k ≃ₗᵢ[ℝ] ↥Lᗮ)

def assemble (p : L × E k) : E n := p.1.val + (J p.2).val

def liftPoint (p : L × Whole k) : Whole n :=
  ⟨assemble L J (p.1, p.2.val), mem_univ _⟩

def projection (x : E n) : E k := J.symm (Lᗮ.orthogonalProjectionOnto x)

/-- The polar identities give the vector derivative on all relatively compact
restrictions. The two graph measures give the unit boundary varifolds. -/
def ProductBoundary (s : Set (E n)) (t : Set (E k)) : Prop :=
  ∃ (μ : Measure (Whole k)) (ν : Whole k → E k),
    let ρ := (volume : Measure L).prod μ
    let m := ρ.map (liftPoint L J)
    let N := fun x : Whole n => (J (ν ⟨projection L J x.val, mem_univ _⟩)).val
    IsOutwardPolar t μ ν ∧ IsOutwardPolar s m N ∧
    (k = 0 → (t = ∅ ∨ t = univ) ∧ μ = 0 ∧ m = 0 ∧ reducedBoundary μ ν = ∅) ∧
    (0 < k → ∃ (V : Varifold (univ : Set (E k)) (k-1))
        (W : Varifold (univ : Set (E n)) (n-1))
        (T : Whole k → G k (k-1)) (P : Whole n → G n (n-1)),
      V.IsUnitBoundary t ∧ W.IsUnitBoundary s ∧
      V.weight = μ ∧ W.weight = m ∧ AEMeasurable T μ ∧ AEMeasurable P m ∧
      V.val = μ.map (fun x => (x, T x)) ∧
      W.val = ρ.map (fun p => (liftPoint L J p, P (liftPoint L J p))) ∧
      (∀ᵐ x ∂μ, ∀ v, (T x).val v = v - ⟪ν x, v⟫ • ν x) ∧
      ∀ᵐ p ∂ρ, ∀ (u : L) (v : E k),
        (P (liftPoint L J p)).val (assemble L J (u,v)) =
          assemble L J (u, (T p.2).val v))

def spec : Prop :=
  ∀ {n k : ℕ} (L : Submodule ℝ (E n)) (J : E k ≃ₗᵢ[ℝ] ↥Lᗮ)
    (s : Set (E n)), HasLocallyFinitePerimeter univ s →
    (∀ v ∈ L, Smoothing.weak univ [v] (Smoothing.byFunction univ (characteristic s)) 0) →
    ∃ t : Set (E k), HasLocallyFinitePerimeter univ t ∧
      characteristic s =ᵐ[volume] characteristic t ∘ projection L J ∧
      (IsSetCone s → IsSetCone t) ∧ ProductBoundary L J s t

end A056.BVProduct
