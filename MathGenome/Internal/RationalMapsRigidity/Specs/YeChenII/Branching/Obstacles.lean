import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.IsolationDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Cycles

open Set Filter D12Complex
open scoped Topology

namespace YeChenII.ObstaclesSpec

open DiskSpec RatdefsSpec IsolationSpec LimitSpec CyclesSpec DegreeDefsSpec

noncomputable section

/-- A disk with a conformal parametrization univalent across its boundary.
The radius-one circle parametrizes the boundary. -/
def AnalyticDisk (D : Set ℂ) : Prop :=
  ∃ (g : ℂ → ℂ) (r : ℝ), 1 < r ∧ UnivalentOn (disk 0 r) g ∧
    D = g '' unitDisk ∧ frontier D = g '' unitCircle

/-- Critical values computed in the sphere charts, including at infinity. -/
def criticalValues (f : S → S) : Set S :=
  f '' criticalSet univ f

/-- The physical version of the test that the finite-coordinate prefix of
the smaller closed disk meets the closed unit neighborhood of the segment. -/
def nearbyPrefixes (f : S → S) (h : ℕ) (P : ℂ → S) (ρ : ℝ) (w : ℂ) : Set ℕ :=
  {j | j < h ∧ ¬ Disjoint (physicalPrefix f P j '' Metric.closedBall 0 ρ)
    (P '' {z | Metric.infDist z (segment ℝ (0 : ℂ) w) ≤ 1})}

/-- Fixed obstacles for one segment. The label maps enumerate exactly the
nearby strict prefixes eventually. The larger obstacle disk leaves room
for composing a prefix with the return. -/
def SegmentObstacles {ι : Type} (l : Filter ι) (f : ι → S → S) (h : ι → ℕ)
    (P : ι → ℂ → S) (δ : ℝ) (w : ℂ) (B D : Set ℂ) : Prop :=
  ∃ (ρ : ℝ) (N : ℕ) (idx : ι → Fin N → ℕ) (G : Fin N → ℂ → ℂ)
    (b : ℂ) (r r' : ℝ),
    0 < ρ ∧ ρ < δ ∧ 0 < r ∧ r < r' ∧
    B = Metric.closedBall b r ∧ (0 : ℂ) ∉ Metric.closedBall b r' ∧
    Metric.closedBall b r' ⊆ disk 0 ρ ∧
    (∀ j, UnivalentOn (disk 0 ρ) (G j) ∧
      Disjoint (G j '' Metric.closedBall b r') (segment ℝ (0 : ℂ) w)) ∧
    (∀ᶠ a in l, Function.Injective (idx a) ∧
      range (idx a) = nearbyPrefixes (f a) (h a) (P a) ρ w) ∧
    (∀ j, TendstoLocallyUniformlyOn l dist
      (fun a => chartPrefixDomain (f a) (P a) univ (idx a j))
      (fun a => chartPrefix (f a) (P a) univ (idx a j)) (disk 0 ρ) (G j)) ∧
    segment ℝ (0 : ℂ) w ⊆ D ∧ AnalyticDisk D ∧
    ∀ᶠ a in l,
      (∀ i, 1 ≤ i → i ≤ h a →
        Disjoint (frontier (P a '' D)) (criticalValues ((f a)^[i]))) ∧
      ∀ j < h a,
        Disjoint (physicalPrefix (f a) (P a) j '' B) (P a '' D) ∧
        Disjoint (physicalPrefix (f a) (P a) j ''
          (chartPrefix (f a) (P a) univ (h a) '' B)) (P a '' D) ∧
        ∀ i ≤ h a, Disjoint ((f a)^[i] '' (physicalPrefix (f a) (P a) j '' B))
          (P a '' D)

/-- The periodic omission set is a finite union of cycles with at least
three points. -/
def PeriodicOmission {d : ℕ} (f : Rat d) (E : Set S) : Prop :=
  ∃ C : Finset (Cycle f), E = ⋃ c ∈ C, c.val ∧ 3 ≤ E.ncard

def periodicOmission_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → ∀ (x : S),
    ∃ E : Set S, PeriodicOmission f E ∧ E.Finite ∧ x ∉ E ∧
      MapsTo f.val E E

def fixedSegmentObstacles_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (h : ℕ → ℕ) (c : ℕ → SphereCoordinate)
    (phase : ℕ → UnitPhase) (y : ℕ → S) (s : ℕ → ℝ) (R δ : ℝ),
    FixedMinimizedReturn f h c phase y s R δ →
    ∀ (u : FreeUltrafilter) (w : ℂ), ∃ B D : Set ℂ,
      SegmentObstacles (freeFilter u) (fun _ => f.val) h
        (fun a => A (c a) (phase a) (y a) (s a)) δ w B D ∧
      ∃ x E, Tendsto y (freeFilter u) (𝓝 x) ∧ PeriodicOmission f E ∧ x ∉ E ∧
        (∀ᶠ a in freeFilter u, Disjoint (A (c a) (phase a) (y a) (s a) '' D) E)

def jointSegmentObstacles_type : Prop :=
  ∀ (d : ℕ → ℕ) (f : ∀ a, Rat (d a)) (outer inner : FreeUltrafilter)
    (h : ℕ × ℕ → ℕ) (c : ℕ × ℕ → SphereCoordinate)
    (phase : ℕ × ℕ → UnitPhase) (y : ℕ × ℕ → S) (s : ℕ × ℕ → ℝ) (R δ : ℝ),
    JointMinimizedReturn d f outer inner h c phase y s R δ →
    ∀ w : ℂ, ∃ B D : Set ℂ,
      SegmentObstacles (jointFilter (freeFilter outer) (freeFilter inner))
        (fun a => (f a.1).val) h (fun a => A (c a) (phase a) (y a) (s a)) δ w B D ∧
      ∀ᶠ a in freeFilter outer, ∃ x E,
        Tendsto (fun n => y (a,n)) (freeFilter inner) (𝓝 x) ∧
        PeriodicOmission (f a) E ∧ x ∉ E ∧
        (∀ᶠ n in freeFilter inner,
          Disjoint (A (c (a,n)) (phase (a,n)) (y (a,n)) (s (a,n)) '' D) E)

end
end YeChenII.ObstaclesSpec
