import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.IsolationDefs

open Filter Set
open scoped Topology

namespace YeChenII.IsolatedMinSpec

open DiskSpec IsolationSpec LimitSpec
open D12Complex (SphereCoordinate)

/-- The new center is on the strict orbit and its scale is the least strict
prefix derivative measured from the old plane to the sphere. -/
def MinimizingStart {ι : Type} (l : Filter ι) (f : ι → S → S) (h : ι → ℕ)
    (P : ι → ℂ → S) (t : ι → ℕ) (y' : ι → S) (s' : ι → ℝ) : Prop :=
  ∀ᶠ a in l, t a < h a ∧
    y' a = physicalPrefix (f a) (P a) (t a) 0 ∧
    s' a = planeSphericalDeriv (physicalPrefix (f a) (P a) (t a)) 0 ∧
    ∀ i < h a, s' a ≤ planeSphericalDeriv (physicalPrefix (f a) (P a) i) 0

def UniformDerivativeEstimate {ι : Type} (l : Filter ι) (f : ι → S → S)
    (h : ι → ℕ) (Q : ι → ℂ → S) (s' : ι → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ a in l, ∀ i < h a,
    (1 - ε) * s' a ≤ planeSphericalDeriv (physicalPrefix (f a) (Q a) i) 0

/-- Extending the new coordinate identity return to plane compacta extends
the old coordinate identity return to plane compacta in the same limit. -/
def TransfersExtension {ι : Type} (l : Filter ι) (f : ι → S → S)
    (h : ι → ℕ) (P Q : ι → ℂ → S) : Prop :=
  ChartIdentityLimit l f h Q (fun _ => univ) univ →
  ChartIdentityLimit l f h P (fun _ => univ) univ

def isolatedMinFixed_type : Prop :=
  ∀ {d : ℕ} (f : RatdefsSpec.Rat d) (h : ℕ → ℕ) (c : ℕ → SphereCoordinate)
    (phase : ℕ → UnitPhase) (y : ℕ → S) (s : ℕ → ℝ) (R δ : ℝ),
    FixedNormalizedReturn f h c phase y s R δ →
    ∃ (t : ℕ → ℕ) (c' : ℕ → SphereCoordinate) (phase' : ℕ → UnitPhase)
      (y' : ℕ → S) (s' : ℕ → ℝ) (R' δ' : ℝ),
      let F := fun _ : ℕ => f.val
      let P := fun n => A (c n) (phase n) (y n) (s n)
      let Q := fun n => A (c' n) (phase' n) (y' n) (s' n)
      MinimizingStart ordinaryFilter F h P t y' s' ∧
      FixedMinimizedReturn f h c' phase' y' s' R' δ' ∧
      UniformDerivativeEstimate ordinaryFilter F h Q s' ∧
      TransfersExtension ordinaryFilter F h P Q

def isolatedMinJoint_type : Prop :=
  ∀ (d : ℕ → ℕ) (f : ∀ a, RatdefsSpec.Rat (d a)) (outer inner : FreeUltrafilter)
    (h : ℕ × ℕ → ℕ) (c : ℕ × ℕ → SphereCoordinate) (phase : ℕ × ℕ → UnitPhase)
    (y : ℕ × ℕ → S) (s : ℕ × ℕ → ℝ) (R δ : ℝ),
    JointNormalizedReturn d f outer inner h c phase y s R δ →
    ∃ (t : ℕ × ℕ → ℕ) (c' : ℕ × ℕ → SphereCoordinate) (phase' : ℕ × ℕ → UnitPhase)
      (y' : ℕ × ℕ → S) (s' : ℕ × ℕ → ℝ) (R' δ' : ℝ),
      let l := jointFilter (freeFilter outer) (freeFilter inner)
      let F := fun a : ℕ × ℕ => (f a.1).val
      let P := fun a => A (c a) (phase a) (y a) (s a)
      let Q := fun a => A (c' a) (phase' a) (y' a) (s' a)
      MinimizingStart l F h P t y' s' ∧
      JointMinimizedReturn d f outer inner h c' phase' y' s' R' δ' ∧
      UniformDerivativeEstimate l F h Q s' ∧
      TransfersExtension l F h P Q

end YeChenII.IsolatedMinSpec
