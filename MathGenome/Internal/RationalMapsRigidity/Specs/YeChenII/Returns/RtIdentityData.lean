import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.GoodCenters

open Filter

noncomputable section

namespace YeChenII.RtIdentityDataSpec

open DiskSpec (S disk PlaneSphereUnivalentOn)
open RatdefsSpec (Rat ratIterate)
open CoefficientSpec (PlaneCoefficient SphereCoefficient PlaneCoefficientRegular
  CoefficientTendstoLocallyL1 planeSphereBeltramiPull)
open FieldsSpec (NormalizedJuliaField)
open GoodCentersSpec (IsGoodCenter)
open LimitSpec (chartInverse chartInverseDomain compDomain TendstoLocallyUniformlyOn)

abbrev identityReturnMap_type := {degree : ℕ} → Rat degree → Set ℂ → (ℂ → S) → ℕ → ℂ → ℂ

/-- The conjugated iterate (M_j), evaluated on `identityReturnDomain`. -/
def identityReturnMap : identityReturnMap_type := fun f U Y j z =>
  chartInverse U Y (ratIterate f j (Y z))

abbrev identityReturnDomain_type := {degree : ℕ} → Rat degree → Set ℂ → (ℂ → S) → ℕ → Set ℂ

/-- Both the input and the iterated image belong to the respective chart domains. -/
def identityReturnDomain : identityReturnDomain_type := fun f U Y j =>
  compDomain U (ratIterate f j ∘ Y) (chartInverseDomain U Y)

abbrev LocalIdentityReturn_type :=
  {degree : ℕ} → (hd : 2 ≤ degree) → Rat degree → SphereCoefficient Set.univ →
    Filter ℕ → (ℕ → Set ℂ) → (ℕ → ℂ → S) → (ℕ → ℕ) →
    (V : Set ℂ) → PlaneCoefficient V → Prop

/-- The hypothetical local identity limit of §12. Use `atTop` for the
ordinary sequence in Theorem 12.1, or the chosen free filter in the
subsequent compact selections. The rational map and Julia field are fixed. -/
def LocalIdentityReturn : LocalIdentityReturn_type := fun hd f μ l U Y h V ν =>
  NormalizedJuliaField hd f μ ∧
  (∃ c : ℂ, ∃ r > 0, V = disk c r) ∧
  (∀ n, PlaneSphereUnivalentOn (U n) (Y n)) ∧
  PlaneCoefficientRegular ν ∧
  CoefficientTendstoLocallyL1 l U (fun n => planeSphereBeltramiPull (Y n) μ) V ν ∧
  (∀ n, 0 < h n) ∧
  TendstoLocallyUniformlyOn l dist (fun n => identityReturnDomain f (U n) (Y n) (h n))
    (fun n => identityReturnMap f (U n) (Y n) (h n)) V id

abbrev IsIdentityReturnDisk_type := Set ℂ → ℂ → ℝ → Prop

/-- The closed disk of the displacement and derivative estimates lies inside the limit disk. -/
def IsIdentityReturnDisk : IsIdentityReturnDisk_type := fun V c r =>
  0 < r ∧ Metric.closedBall c r ⊆ V

abbrev IsIdentityReturnCenter_type :=
  {degree : ℕ} → Rat degree → SphereCoefficient Set.univ → (ℂ → S) →
    (ℂ → ℂ) → ℝ → ℂ → ℝ → ℂ → Prop

/-- Goodness for the pullback error on the open disk, with the marked point
in the concentric half disk. Here `ω` is the representative used for the
regular limit and `tol` is the good-center error tolerance. -/
def IsIdentityReturnCenter : IsIdentityReturnCenter_type := fun f μ Y ω tol c r z₀ =>
  z₀ ∈ disk c (r / 2) ∧ IsGoodCenter f μ (disk c r) Y ω tol z₀

abbrev identityReturnTimes_type :=
  {degree : ℕ} → Rat degree → (ℂ → S) → Set ℂ → ℂ → ℕ → Set ℕ

/-- The candidate times for the marked physical point `x = Y z₀`
whose iterates land in the chart image of the smaller closed disk `D`. -/
def identityReturnTimes : identityReturnTimes_type := fun f Y D z₀ h =>
  {j | 1 ≤ j ∧ j ≤ h ∧ ratIterate f j (Y z₀) ∈ Y '' D}

abbrev identityReturnDisplacement_type :=
  {degree : ℕ} → Rat degree → Set ℂ → (ℂ → S) → ℂ → ℕ → ℂ

/-- The displacement at time `j`. At time `h` it is (D_h), and at
a minimizing time `p` it is (d). -/
def identityReturnDisplacement : identityReturnDisplacement_type := fun f U Y z₀ j =>
  identityReturnMap f U Y j z₀ - z₀

abbrev IsMinimizingIdentityReturn_type :=
  {degree : ℕ} → Rat degree → Set ℂ → (ℂ → S) → Set ℂ → ℂ → ℕ → ℕ → Prop

/-- Any minimizing candidate time is admissible. The smaller disk `D`
is taken inside the chart domain `U`. -/
def IsMinimizingIdentityReturn : IsMinimizingIdentityReturn_type := fun f U Y D z₀ h p =>
  z₀ ∈ U ∧ D ⊆ U ∧ p ∈ identityReturnTimes f Y D z₀ h ∧
    ∀ j ∈ identityReturnTimes f Y D z₀ h,
      ‖identityReturnDisplacement f U Y z₀ p‖ ≤ ‖identityReturnDisplacement f U Y z₀ j‖

abbrev identityReturnEpsilon_type :=
  {degree : ℕ} → Rat degree → Set ℂ → (ℂ → S) → Set ℂ → ℂ → ℕ → ℝ

/-- The scale parameter `ε`. The derivative supremum is used on the
smaller closed disk `D` when the return is holomorphic on a neighborhood. -/
def identityReturnEpsilon : identityReturnEpsilon_type := fun f U Y D z₀ h =>
  max (Real.sqrt ‖identityReturnDisplacement f U Y z₀ h‖)
    (sSup ((fun z => ‖deriv (identityReturnMap f U Y h) z - 1‖) '' D))

abbrev identityReturnScale_type :=
  {degree : ℕ} → Rat degree → Set ℂ → (ℂ → S) → Set ℂ → ℂ → ℕ → ℕ → ℝ

/-- The shrinking scale `ρ` defined by the displacement at a minimizing time `p`. -/
def identityReturnScale : identityReturnScale_type := fun f U Y D z₀ h p =>
  ‖identityReturnDisplacement f U Y z₀ p‖ / Real.sqrt (identityReturnEpsilon f U Y D z₀ h)

end YeChenII.RtIdentityDataSpec
