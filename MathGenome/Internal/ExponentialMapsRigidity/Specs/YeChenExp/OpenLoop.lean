import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Cover
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.PolygonLoops

open Set D12Complex
open scoped unitInterval

namespace Specs.YeChenExp.OpenLoop

/-- Three distinct points are omitted from the domain. -/
def HasThreeOmissions (U : Set Base.Sphere) : Prop :=
  ∃ a b c : Base.Sphere, a ∉ U ∧ b ∉ U ∧ c ∉ U ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- A finite tower with compatible path lifts and distinct endpoints at its top.
The constructors build the tower from the top toward the base. -/
inductive SeparatesByCoverTower : (U : Set Base.Sphere) → C(I, U) → Prop
  | opened {U : Set Base.Sphere} {γ : C(I, U)}
      (hU : IsOpen U) (hc : IsConnected U) (ho : HasThreeOmissions U)
      (hend : γ 0 ≠ γ 1) : SeparatesByCoverTower U γ
  | lift {U V : Set Base.Sphere} {γ : C(I, U)} {δ : C(I, V)} (f : Base.Sphere → Base.Sphere)
      (hU : IsOpen U) (hc : IsConnected U) (ho : HasThreeOmissions U)
      (hf : Geometry.SphereHolomorphicCover V U f)
      (hδ : ∀ t, f (δ t).val = (γ t).val)
      (htop : SeparatesByCoverTower V δ) : SeparatesByCoverTower U γ

/-- A noncontractible polygon loop in general position opens in a finite
tower of holomorphic covers by connected open sphere domains with at least
three omissions. The polygon is read in a Möbius chart at an omitted point. -/
def openPolygonLoop_type : Prop :=
  ∀ (U : Set Base.Sphere), IsOpen U → IsConnected U → HasThreeOmissions U →
    ∀ (a : Base.Sphere), a ∉ U →
    ∀ (M : Mobius.Coefficients), Mobius.Regular M →
      Mobius.mobiusMap M a = sphereInfty →
    ∀ (x : U) (p : Path x x), ¬ p.Homotopic (Path.refl x) →
    ∀ (y : PolygonLoops.chartImage M U) (r : Path y y) (n : ℕ)
      (v : Fin (n + 1) → ℂ),
      (∀ t, sphereFinite (r t).val = Mobius.mobiusMap M (p t).val) →
      3 ≤ n → PolygonLoops.IsPolygon r v → PolygonLoops.InGeneralPosition v →
      SeparatesByCoverTower U p.toContinuousMap

end Specs.YeChenExp.OpenLoop
