import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Disk
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch06.SchwarzPick

noncomputable section

namespace Specs.YeChenExp.DiskAut

open Set _root_.D12Complex
local notation "𝔻" => Base.unitDisk

def diskDistance_type := ℂ → ℂ → ℝ

/-- The curvature −1 distance in disk coordinates, for arguments in the unit disk. -/
def diskDistance : diskDistance_type := fun a z =>
  Real.log ((1 + ‖DiskPhi a z‖) / (1 - ‖DiskPhi a z‖))

def riemannDistance_type := Set ℂ → ℂ → ℂ → ℝ

/-- The disk-coordinate distance on the proper simply connected component of the first mark. -/
def riemannDistance : riemannDistance_type := fun U a z =>
  diskDistance 0 ((Geometry.normalizedRiemannPair U a).2 z)

def schwarzPick_disk_distance_type : Prop :=
  ∀ {f : ℂ → ℂ} {a z : ℂ}, HolomorphicOn 𝔻 f → MapsTo f 𝔻 𝔻 →
    a ∈ 𝔻 → z ∈ 𝔻 → diskDistance (f a) (f z) ≤ diskDistance a z

def schwarzPick_disk_distance_eq_type : Prop :=
  ∀ {f : ℂ → ℂ} {a z : ℂ}, HolomorphicOn 𝔻 f → MapsTo f 𝔻 𝔻 →
    a ∈ 𝔻 → z ∈ 𝔻 → z ≠ a →
    (diskDistance (f a) (f z) = diskDistance a z ↔ IsBiholomorphism 𝔻 𝔻 f)

def schwarzPick_disk_deriv_type : Prop :=
  _root_.Specs.D12Complex.Ch06.SchwarzPick.derivative_le_type

def schwarzPick_disk_deriv_eq_type : Prop :=
  _root_.Specs.D12Complex.Ch06.SchwarzPick.derivative_eq_iff_type

def riemannDistance_chart_type : Prop :=
  ∀ {U : Set ℂ} {a z : ℂ} {p q : ℂ → ℂ},
    Geometry.IsRiemannComponent U a → z ∈ connectedComponentIn U a →
    BiholomorphicPair 𝔻 (connectedComponentIn U a) p q →
    riemannDistance U a z = diskDistance (q a) (q z)

def schwarzPick_riemann_distance_type : Prop :=
  ∀ {U V : Set ℂ} {f : ℂ → ℂ} {a z : ℂ},
    Geometry.IsRiemannComponent U a → Geometry.IsRiemannComponent V (f a) →
    HolomorphicOn (connectedComponentIn U a) f →
    MapsTo f (connectedComponentIn U a) (connectedComponentIn V (f a)) →
    z ∈ connectedComponentIn U a →
    riemannDistance V (f a) (f z) ≤ riemannDistance U a z

def schwarzPick_riemann_distance_eq_type : Prop :=
  ∀ {U V : Set ℂ} {f : ℂ → ℂ} {a z : ℂ},
    Geometry.IsRiemannComponent U a → Geometry.IsRiemannComponent V (f a) →
    HolomorphicOn (connectedComponentIn U a) f →
    MapsTo f (connectedComponentIn U a) (connectedComponentIn V (f a)) →
    z ∈ connectedComponentIn U a → z ≠ a →
    (riemannDistance V (f a) (f z) = riemannDistance U a z ↔
      IsBiholomorphism (connectedComponentIn U a) (connectedComponentIn V (f a)) f)

def schwarzPick_riemann_deriv_type : Prop :=
  Disk.conformalRadius_comp_le_type

def schwarzPick_riemann_deriv_eq_type : Prop :=
  Disk.conformalRadius_comp_eq_iff_type

/-- The parabolic and hyperbolic coordinates have domains `Re z > 0` and
`0 < Re z < π`, respectively, with vertical translations in both cases. -/
def automorphism_normal_forms_type : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ}, IsOpen U → IsSimplyConnected U → U ≠ univ →
    IsBiholomorphism U U f → ¬ EqOn f id U →
    ((∃ x ∈ U, f x = x) ∧
      ∃ (p q : ℂ → ℂ) (c : ℂ),
        BiholomorphicPair U 𝔻 p q ∧ ‖c‖ = 1 ∧ c ≠ 1 ∧
        EqOn (p ∘ f) (fun z => c * p z) U) ∨
    (¬ (∃ x ∈ U, f x = x) ∧
      ((∃ (p q : ℂ → ℂ) (b : ℝ),
        BiholomorphicPair U {z : ℂ | 0 < z.re} p q ∧ b ≠ 0 ∧
        EqOn (p ∘ f) (fun z => p z + (b : ℂ) * Complex.I) U) ∨
      (∃ (p q : ℂ → ℂ) (b : ℝ),
        BiholomorphicPair U {z : ℂ | 0 < z.re ∧ z.re < Real.pi} p q ∧ b ≠ 0 ∧
        EqOn (p ∘ f) (fun z => p z + (b : ℂ) * Complex.I) U)))

def automorphism_orbit_no_interior_accumulation_type : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ}, IsOpen U → IsSimplyConnected U → U ≠ univ →
    IsBiholomorphism U U f → (¬ ∃ x ∈ U, f x = x) →
    ∀ x ∈ U, ∀ y ∈ U, ¬ MapClusterPt y Filter.atTop (fun n : ℕ => f^[n] x)

end Specs.YeChenExp.DiskAut
