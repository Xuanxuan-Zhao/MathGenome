import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.IsolationDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.GeomDistortion

open Filter Set
open scoped Topology

namespace YeChenII.IsolatedShrinkSpec

open DiskSpec DegreeDefsSpec RatdefsSpec LimitSpec IsolationSpec
open D12Complex (SphereCoordinate)

noncomputable section

/-- A single fixed rational map along the filter. The uniform error threshold
is chosen before the filter, the return times, and the physical charts. -/
def physicalShrink_type : Prop :=
  ∀ (R r δ η : ℝ),
    0 < δ → δ ≤ r → r < R → 0 < η →
    ∃ a b e : ℝ, 0 < b ∧ b < a ∧ a < δ ∧ 0 < e ∧
      ∀ {d : ℕ} (f : Rat d),
        (∃ p ∈ criticalSet univ f.val, ∃ q ∈ criticalSet univ f.val,
          η ≤ sphericalDist p q) →
      ∀ {ι : Type} (L : Filter ι) (h : ι → ℕ) (P : ι → ℂ → S) (M : ι → ℂ → ℂ),
        Tendsto h L atTop →
        (∀ᶠ n in L,
          PlaneSphereUnivalentOn (disk 0 R) (P n) ∧
          ChartReturnOn f.val (h n) (P n) (M n) (disk 0 R) (disk 0 r) ∧
          IsolatedUpTo f.val (h n) (P n '' disk 0 δ) ∧
          Set.InjOn (M n) (disk 0 a) ∧ dist (M n 0) 0 < e ∧
          MapsTo (M n) (disk 0 b) (disk 0 δ)) →
        (∀ᶠ n in L, ∀ i < h n,
          physicalPrefix f.val (P n) i ∈ GeomDistortionSpec.family (disk 0 a) η) ∧
        PrefixDiametersShrink L (fun _ => f.val) h P (disk 0 b) ∧
        Tendsto (fun n => planeSphericalDeriv (P n) 0) L (𝓝 0)

def fixedShrink_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (h : ℕ → ℕ) (c : ℕ → SphereCoordinate)
    (phase : ℕ → UnitPhase) (y : ℕ → S) (s : ℕ → ℝ) (R δ : ℝ),
    FixedIsolatedReturn f h c phase y s R δ →
    Tendsto h ordinaryFilter atTop →
    ∃ b : ℝ, b ≤ δ ∧ FixedNormalizedReturn f h c phase y s R b

def jointShrink_type : Prop :=
  ∀ (d : ℕ → ℕ) (f : ∀ l, Rat (d l)) (outer inner : FreeUltrafilter)
    (h : ℕ × ℕ → ℕ) (P : ℕ × ℕ → ℂ → S) (M : ℕ × ℕ → ℂ → ℂ)
    (R r δ : ℝ),
    JointIsolatedReturn d f outer inner h P M R r δ →
    ∃ b : ℝ, 0 < b ∧ b < δ ∧
      (∀ᶠ l in freeFilter outer,
        PrefixDiametersShrink (freeFilter inner) (fun _ => (f l).val)
          (fun n => h (l, n)) (fun n => P (l, n)) (disk 0 b)) ∧
      ∃ (c : ℕ × ℕ → SphereCoordinate) (phase : ℕ × ℕ → UnitPhase) (R' δ' : ℝ),
        JointNormalizedReturn d f outer inner h c phase (fun a => P a 0)
          (fun a => planeSphericalDeriv (P a) 0) R' δ'

end
end YeChenII.IsolatedShrinkSpec
