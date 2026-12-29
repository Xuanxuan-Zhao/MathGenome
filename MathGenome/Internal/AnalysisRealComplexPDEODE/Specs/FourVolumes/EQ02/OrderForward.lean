import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Barrier

open Set
namespace FourVolumes.EQ02

local notation "V" n:max => EuclideanSpace ℝ (Fin n)

/-- The field inequality at ordered states sharing a coordinate. -/
def QuasimonotoneField {n : ℕ} (U : Set (ℝ × V n)) (f : ℝ → V n → V n) : Prop :=
  ∀ t y z, (t,y) ∈ U → (t,z) ∈ U → ComponentLE y z →
    ∀ i, y i = z i → f t y i ≤ f t z i

namespace OrderForwardSpec

def strictForward : Prop :=
  ∀ {n : ℕ} {T : Set ℝ} {U : Set (ℝ × V n)} {f : ℝ → V n → V n}
    {I J : Set ℝ} {u v : ℝ → V n} {s t : ℝ},
    BarrierField T U f → QuasimonotoneField U f →
    BarrierCurve U I u → BarrierCurve U J v →
    s ∈ I → s ∈ J → t ∈ I → t ∈ J → s ≤ t →
    ComponentLT (u s) (v s) →
    (∀ r ∈ Icc s t, ComponentLT (barrierResidual f I u r) (barrierResidual f J v r)) →
    ComponentLT (u t) (v t)

def weakForward : Prop :=
  ∀ {n : ℕ} {T : Set ℝ} {U : Set (ℝ × V n)} {f : ℝ → V n → V n}
    {I J : Set ℝ} {u v : ℝ → V n} {s t : ℝ},
    BarrierField T U f → QuasimonotoneField U f → LocalStateLipschitzOnTime T U f →
    BarrierCurve U I u → BarrierCurve U J v →
    s ∈ I → s ∈ J → t ∈ I → t ∈ J → s ≤ t →
    ComponentLE (u s) (v s) →
    (∀ r ∈ Icc s t, ComponentLE (barrierResidual f I u r) (barrierResidual f J v r)) →
    ComponentLE (u t) (v t)

end OrderForwardSpec
end FourVolumes.EQ02
