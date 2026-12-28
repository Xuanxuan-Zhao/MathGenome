import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch22.WeierstrassDegreeBranching

open Set D12Complex D12Complex.TorusSurface
open scoped Classical
namespace Specs.FourVolumeAnalysis.AN04.Branching
open Specs.D12Complex.Ch22.WeierstrassSeries (weierstrassP)

/-- Half-period representatives are indexed without choosing an orientation.
Local orders are tested in every lifted disk atlas, including at infinity. -/
def properties (L : Submodule ℤ ℂ) (p : ℂ →+ ℂ ⧸ L.toAddSubgroup) (f : ℂ → ℂ) : Prop :=
  ∃ (h : Fin 3 → ℂ) (F : ℂ ⧸ L.toAddSubgroup → RiemannSphere),
    let m := fun q : ℂ ⧸ L.toAddSubgroup =>
      if q ∈ ({0} ∪ range (fun i => p (h i))) then (2 : ℕ) else 1
    Function.Injective (fun i => p (h i)) ∧
    (∀ i, h i ∉ L) ∧
    (∀ q, (q ≠ 0 ∧ (2 : ℕ) • q = 0) ↔ ∃ i, q = p (h i)) ∧
    (∀ z ∉ L, deriv f z = 0 ↔ ∃ i, p z = p (h i)) ∧
    (∀ z ∉ L, deriv f z = 0 → meromorphicOrderAt (deriv f) z = 1) ∧
    Function.Injective (fun i => f (h i)) ∧
    (∀ z ∉ L, F (p z) = sphereFinite (f z)) ∧
    (∀ q, F q = sphereInfty ↔ q = 0) ∧
    Function.Surjective F ∧
    (∀ q₁ q₂, F q₁ = F q₂ ↔ q₂ = q₁ ∨ q₂ = -q₁) ∧
    (∀ b : RiemannSphere, ∃ D : ℂ ⧸ L.toAddSubgroup →₀ ℕ,
      (∀ q, D q ≠ 0 ↔ F q = b) ∧
      (∀ q, F q = b → D q = m q) ∧ D.sum (fun _ n => n) = 2) ∧
    (∀ d : ℝ, (0 < d ∧ ∀ l ∈ L, l ≠ 0 → d ≤ ‖l‖) →
      ∀ S : Surfaces.RiemannSurface (ℂ ⧸ L.toAddSubgroup),
      S.atlas = {e | ∃ a : ℂ, ∃ r : ℝ, 0 < r ∧ r < d / 3 ∧
        e.val.target = Metric.ball a r ∧ EqOn e.val.symm p (Metric.ball a r)} →
      Surfaces.SphereValuedHolomorphic S F ∧
      ∀ e ∈ S.atlas, ∀ q ∈ e.val.source,
        (F q ≠ sphereInfty →
          analyticOrderAt (fun z => finiteCoordinate (F (e.val.symm z)) -
            finiteCoordinate (F q)) (e.val q) = (m q : ℕ∞)) ∧
        (F q = sphereInfty →
          analyticOrderAt (fun z => infinityCoordinate (F (e.val.symm z)))
            (e.val q) = 2))

def branching : Prop :=
  ∀ a b : ℂ, LinearIndependent ℝ ![a, b] →
    properties (lattice a b) (projection a b) (weierstrassP a b)

end Specs.FourVolumeAnalysis.AN04.Branching
