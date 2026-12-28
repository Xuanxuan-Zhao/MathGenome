import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STubeShrink
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Flow

namespace JointTopology.NoEscape
open SmoothManifolds ModelData BundleData Bundle TubeData Filter Set IntegralCurveData TangentBundleData VectorFieldData
open scoped Topology
noncomputable section
universe u v w z
variable {n m r : ℕ} {a b : ModelKind} {A : Type u} {M : Type v}
  [TopologicalSpace A] [TopologicalSpace M] {S : Manifold n a A} {T : Manifold m b M}
  {ι : Type w} {E : A → Type z}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {g : BundleMetricData.SmoothFiberMetric B}
  {i : A → M} (t : Tube S T i g)

/-- Only values in the open tube enter the differential equations. -/
def proj (p : A) (y : M) : A := by
  classical
  exact if h : y ∈ t.domain then t.pi ⟨y,h⟩ else p

def rad (y : M) : ℝ := by
  classical
  exact if h : y ∈ t.domain then t.rho ⟨y,h⟩ else 0

def subdisk (K : Set A) (c : ℝ) : Set M :=
  Subtype.val '' {y : t.domain | t.pi y ∈ K ∧ t.rho y ≤ c^2}

variable {k : ℕ} {L : Manifold k .euclidean A} {D : TangentBundleStructure L}
  (X : SmoothField D) (V : Set M) (I : Set ℝ) (γ : ℝ → M)

/-- Pathwise control. Test dπ on the velocity of the upper trajectory
in each lower chart and dρ by the ordinary real derivative. The lower
flow atlas may be chosen independently of the bundle presentation. -/
def Controlled (p : A) : Prop :=
  ContinuousOn γ I ∧ ∀ s ∈ I, γ s ∈ V → (γ s ∈ t.domain) →
    HasDerivAt (rad t ∘ γ) 0 s ∧
    ∀ e, ∀ he : e ∈ L.smoothStructure.val, ∀ h : proj t p (γ s) ∈ e.source,
      ContDiffAt ℝ (⊤ : ℕ∞) (fun u => (e (proj t p (γ u))).val) s ∧
      HasDerivAt (fun u => (e (proj t p (γ u))).val)
        (D.fiberCoordinates.equiv e he _ h
          (X.val (proj t p (γ s)))) s

def trapping : Prop :=
  ∀ {n m r : ℕ} {a b : ModelKind} {A : Type u} {M : Type v}
  [TopologicalSpace A] [TopologicalSpace M] {S : Manifold n a A} {T : Manifold m b M}
  {ι : Type w} {E : A → Type z}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {g : BundleMetricData.SmoothFiberMetric B}
  {i : A → M} (t : Tube S T i g)
  {k : ℕ} {L : Manifold k .euclidean A} {D : TangentBundleStructure L}
  (X : SmoothField D) (V : Set M) (I : Set ℝ) (γ : ℝ → M) (p : A), IsOpen V → IsOpen I →
    Controlled t X V I γ p →
    ∀ (K : Set A) (c : ℝ), IsCompact K → 0 < c →
    IsCompact (subdisk t K c) → (subdisk t K c ⊆ V) →
    ∀ (J : D13Unified.OpenTimeInterval) (η : ℝ → A),
    IsIntegralCurveOn X J.carrier η →
    ∀ H : Set ℝ, IsPreconnected H → (H ⊆ I) → (H ⊆ J.carrier) →
    MapsTo η H (interior K) →
    ∀ s ∈ H, (γ s ∈ t.domain) → proj t p (γ s) = η s → rad t (γ s) < c^2 →
    ∀ u ∈ H, γ u ∈ subdisk t K c ∧ proj t p (γ u) = η u ∧ rad t (γ u) = rad t (γ s)

def exclusion : Prop :=
  ∀ {n m r : ℕ} {a b : ModelKind} {A : Type u} {M : Type v}
  [TopologicalSpace A] [TopologicalSpace M] {S : Manifold n a A} {T : Manifold m b M}
  {ι : Type w} {E : A → Type z}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {g : BundleMetricData.SmoothFiberMetric B}
  {i : A → M} (t : Tube S T i g)
  {k : ℕ} {L : Manifold k .euclidean A} {D : TangentBundleStructure L}
  (X : SmoothField D) (V : Set M) (I : Set ℝ) (γ : ℝ → M) (p : A), IsOpen V → (range i ⊆ V) → IsOpen I → OrdConnected I →
    Controlled t X V I γ p → (∀ s ∈ I, γ s ∉ range i) →
    ∀ (τ : ℝ) (s : ℕ → ℝ), (∀ j, s j ∈ I) → Tendsto s atTop (𝓝 τ) →
      ¬ Tendsto (γ ∘ s) atTop (𝓝 (i p))

end
end JointTopology.NoEscape
