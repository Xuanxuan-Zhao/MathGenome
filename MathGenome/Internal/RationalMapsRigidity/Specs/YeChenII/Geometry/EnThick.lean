import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Thickness
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Metric

noncomputable section

namespace YeChenII.EnThickSpec

open Set DiskSpec CoverdefsSpec
open scoped ENNReal

/-- The open ball in the hyperbolic metric of the component containing its center. -/
def hyperbolicBall (U : Set S) (x : S) (r : ℝ) : Set S :=
  {y ∈ connectedComponentIn U x | hyperbolicDistance U x y < ENNReal.ofReal r}

def thick_logDistance_type : Prop :=
  ∀ {𝒰 : Set (Set S)}, IsUniformlyThick 𝒰 →
    ∃ c : ℝ, 0 < c ∧ ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ connectedComponentIn U x,
      ENNReal.ofReal (c * Real.log
        (1 + sphericalDist x y / min (boundaryDistance U x) (boundaryDistance U y))) ≤
        hyperbolicDistance U x y

def thick_radiusComparable_type : Prop :=
  ∀ {𝒰 : Set (Set S)}, IsUniformlyThick 𝒰 → ∀ L : ℝ, 0 ≤ L →
    ∃ C : ℝ, 0 < C ∧ ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U,
      hyperbolicDistance U x y ≤ ENNReal.ofReal L →
        coveringRadius U x ≤ C * coveringRadius U y ∧
        coveringRadius U y ≤ C * coveringRadius U x

def thick_smallBall_type : Prop :=
  ∀ {𝒰 : Set (Set S)}, IsUniformlyThick 𝒰 →
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧ ∀ U ∈ 𝒰, ∀ x ∈ U,
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        let B := sphericalDisk x (κ * coveringRadius U x)
        B ⊆ connectedComponentIn U x ∧
          ∀ y ∈ B, ∀ z ∈ B, hyperbolicDistance U y z ≤ ENNReal.ofReal (C * κ)

def thick_coverUnivalent_type : Prop :=
  ∀ {𝒰 : Set (Set S)}, IsUniformlyThick 𝒰 →
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ U ∈ 𝒰, ∀ x : S, ∀ p : ℂ → S,
      IsPointedDiskCover U x p → PlaneSphereUnivalentOn (disk 0 r) p

def thick_hyperbolicBallArea_type : Prop :=
  ∀ {𝒰 : Set (Set S)}, IsUniformlyThick 𝒰 →
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Ioo 0 r₀,
      ∃ a : ℝ, 0 < a ∧ ∀ U ∈ 𝒰, ∀ x ∈ U,
        ENNReal.ofReal a ≤ hyperbolicArea U (hyperbolicBall U x r)

end YeChenII.EnThickSpec
