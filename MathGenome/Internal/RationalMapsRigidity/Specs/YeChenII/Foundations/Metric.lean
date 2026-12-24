import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Radius
import Mathlib.Analysis.InnerProductSpace.Laplacian

noncomputable section

namespace YeChenII.MetricSpec

open Set MeasureTheory GermSpec RadiusSpec DiskSpec CoverdefsSpec SchwarzSpec
open scoped Laplacian ENNReal ContDiff BigOperators unitInterval

def chartDensity {M : Model} (U : Set M.Point) (c : M.Chart) : ℂ → ℝ :=
  match M with
  | .plane => planeHyperbolicDensity U
  | .sphere => hyperbolicDensityIn c U

def chartRegion {M : Model} (U : Set M.Point) (c : M.Chart) : Set ℂ :=
  (chart c).target ∩ (chart c).symm ⁻¹' U

abbrev domainDistance : {M : Model} → Set M.Point → M.Point → M.Point → ℝ≥0∞
  | .plane => planeHyperbolicDistance
  | .sphere => hyperbolicDistance

def density_regularity_type : Prop :=
  ∀ {M : Model} {U : Set M.Point}, Hyperbolic U → ∀ c : M.Chart,
    ContDiffOn ℝ ∞ (chartDensity U c) (chartRegion U c) ∧
      ∀ z ∈ chartRegion U c,
        0 < chartDensity U c z ∧
          Δ (fun w => Real.log (chartDensity U c w)) z = (chartDensity U c z) ^ 2

/-- The established conformal path distance equals the distance to a nearest lift. -/
def distance_lift_type : Prop :=
  ∀ {M : Model} {U : Set M.Point} {x : M.Point} {p : ℂ → M.Point},
    PointedDiskCover U x p → ∀ a ∈ unitDisk, ∀ y ∈ connectedComponentIn U x,
      IsLeast {r : ℝ | ∃ b ∈ unitDisk, p b = y ∧ r = diskDistance a b}
        (domainDistance U (p a) y).toReal ∧ domainDistance U (p a) y ≠ ⊤

def distance_complete_type : Prop :=
  ∀ {M : Model} {U : Set M.Point}, Hyperbolic U → ∀ x ∈ U,
    let C := connectedComponentIn U x
    ∃ m : MetricSpace C,
      (∀ a b : C, ENNReal.ofReal (@dist C m.toDist a b) = domainDistance U a b) ∧
      m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace C) ∧
      @CompleteSpace C m.toUniformSpace ∧ @ProperSpace C m.toPseudoMetricSpace

def distance_contract_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {V : Set N.Point} {f : M.Point → N.Point},
    Hyperbolic U → Hyperbolic V → Holomorphic U f → MapsTo f U V →
      ∀ x ∈ U, ∀ y ∈ U, domainDistance V (f x) (f y) ≤ domainDistance U x y

/-- A single chart arc's conformal length. Summing over a finite subdivision gives
the length of a piecewise C¹ path. -/
def arcLength (ρ : ℂ → ℝ) (γ : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (ρ (γ t) * ‖derivWithin γ (Icc 0 1) t‖)

def length_contract_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {V : Set N.Point} {f : M.Point → N.Point},
    Hyperbolic U → Hyperbolic V → Holomorphic U f → MapsTo f U V →
      ∀ (c : M.Chart) (d : N.Chart) (γ : ℝ → ℂ),
        ContDiffOn ℝ 1 γ (Icc 0 1) → MapsTo γ (Icc 0 1) (chartRegion U c) →
        MapsTo (coordinateMap c d f ∘ γ) (Icc 0 1) (chartRegion V d) →
        MapsTo (f ∘ (chart c).symm ∘ γ) (Icc 0 1) (chart d).source →
        arcLength (chartDensity V d) (coordinateMap c d f ∘ γ) ≤
          arcLength (chartDensity U c) γ

/-- Length of a parametrized path for the induced distance, by ordered partitions
of the parameter interval. -/
abbrev metricPathLength_type := {M : Model} → Set M.Point → (ℝ → M.Point) → ℝ≥0∞

def metricPathLength : metricPathLength_type := fun {M} U γ =>
  sSup {L | ∃ (n : ℕ) (t : Fin (n + 1) → Icc (0 : ℝ) 1),
    Monotone t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
      L = ∑ i : Fin n, domainDistance U (γ (t i.castSucc)) (γ (t i.succ))}

def path_length_contract_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {V : Set N.Point} {f : M.Point → N.Point},
    Hyperbolic U → Hyperbolic V → Holomorphic U f → MapsTo f U V →
      ∀ γ : ℝ → M.Point, MapsTo γ (Icc 0 1) U →
        metricPathLength V (f ∘ γ) ≤ metricPathLength U γ

def pointedCover_balls_type : Prop :=
  ∀ {M : Model} {U : Set M.Point} {x : M.Point} {p : ℂ → M.Point},
    PointedDiskCover U x p → ∀ r : ℝ, 0 ≤ r →
      p '' {z ∈ unitDisk | diskDistance 0 z < r} =
        {y ∈ connectedComponentIn U x | (domainDistance U x y).toReal < r} ∧
      p '' {z ∈ unitDisk | diskDistance 0 z ≤ r} =
        {y ∈ connectedComponentIn U x | (domainDistance U x y).toReal ≤ r}

def pointedCover_localIsometry_type : Prop :=
  ∀ {M : Model} {U : Set M.Point} {x : M.Point} {p : ℂ → M.Point},
    PointedDiskCover U x p → ∃ ε : ℝ, 0 < ε ∧
      ∀ a ∈ unitDisk, ∀ b ∈ unitDisk,
        diskDistance 0 a < ε → diskDistance 0 b < ε →
          domainDistance U (p a) (p b) = ENNReal.ofReal (diskDistance a b)

end YeChenII.MetricSpec
