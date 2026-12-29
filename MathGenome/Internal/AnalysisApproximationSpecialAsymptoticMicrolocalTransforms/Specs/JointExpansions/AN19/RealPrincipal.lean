import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ManifoldData
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section
open Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.RealPrincipal.Geometry

def puncturedChart : {n : ℕ} → Set (E n) → Set (E n × E n) :=
  fun U => U ×ˢ {ξ | ξ ≠ 0}

def Expected.puncturedChartType := {n : ℕ} → Set (E n) → Set (E n × E n)

/-- Smooth real scalar symbols on a conic open set W. -/
def RealHomogeneousOn : {n : ℕ} → Set (E n × E n) → ℝ → ((E n × E n) → ℝ) → Prop :=
  fun W m p => ContDiffOn ℝ ∞ p W ∧
    ∀ z ∈ W, ∀ r : ℝ, 0 < r → p (z.1, r • z.2) = r ^ m * p z

def Expected.RealHomogeneousOnType := {n : ℕ} → Set (E n × E n) → ℝ → ((E n × E n) → ℝ) → Prop

def characteristicSet : {n : ℕ} → Set (E n) → ((E n × E n) → ℝ) → Set (E n × E n) :=
  fun U p => {z | z ∈ puncturedChart U ∧ p z = 0}

def Expected.characteristicSetType := {n : ℕ} → Set (E n) → ((E n × E n) → ℝ) → Set (E n × E n)

def principalHamiltonField : {n : ℕ} → ((E n × E n) → ℝ) → (E n × E n) → (E n × E n) :=
  fun p z => (gradient (fun ξ => p (z.1, ξ)) z.2,
    -gradient (fun x => p (x, z.2)) z.1)

def Expected.principalHamiltonFieldType := {n : ℕ} → ((E n × E n) → ℝ) → (E n × E n) → (E n × E n)

/-- Directional derivative with the sign convention of AN19 C06. -/
def hamiltonAction : {n : ℕ} → ((E n × E n) → ℝ) → ((E n × E n) → ℝ) → (E n × E n) → ℝ :=
  fun p b z => fderiv ℝ b z (principalHamiltonField p z)

def Expected.hamiltonActionType := {n : ℕ} → ((E n × E n) → ℝ) → ((E n × E n) → ℝ) → (E n × E n) → ℝ

def NonradialAt : {n : ℕ} → ((E n × E n) → ℝ) → (E n × E n) → Prop :=
  fun p z => ¬ ∃ c : ℝ, principalHamiltonField p z = (0, c • z.2)

def Expected.NonradialAtType := {n : ℕ} → ((E n × E n) → ℝ) → (E n × E n) → Prop

def ConicPhaseOpen : {n : ℕ} → Set (E n) → Set (E n × E n) → Prop :=
  fun U W => IsOpen W ∧ W ⊆ puncturedChart U ∧
    ∀ z ∈ W, ∀ r : ℝ, 0 < r → (z.1, r • z.2) ∈ W

def Expected.ConicPhaseOpenType := {n : ℕ} → Set (E n) → Set (E n × E n) → Prop

/-- Pointwise condition on the indicated region of a chart U. -/
def RealPrincipalTypeOn : {n : ℕ} → Set (E n) → ℝ → ((E n × E n) → ℝ) → Set (E n × E n) → Prop :=
  fun U m p W => RealHomogeneousOn (puncturedChart U) m p ∧
    ∀ z ∈ W, z ∈ characteristicSet U p → NonradialAt p z

def Expected.RealPrincipalTypeOnType := {n : ℕ} → Set (E n) → ℝ → ((E n × E n) → ℝ) → Set (E n × E n) → Prop

def HamiltonCurveOn : {n : ℕ} → Set (E n) → ((E n × E n) → ℝ) → (ℝ → (E n × E n)) → Set ℝ → Prop :=
  fun U p γ I => ∀ t ∈ I, γ t ∈ puncturedChart U ∧
    HasDerivWithinAt γ (principalHamiltonField p (γ t)) I t

def Expected.HamiltonCurveOnType := {n : ℕ} → Set (E n) → ((E n × E n) → ℝ) → (ℝ → (E n × E n)) → Set ℝ → Prop

def BicharacteristicSegment : {n : ℕ} → Set (E n) → ((E n × E n) → ℝ) → (ℝ → (E n × E n)) → ℝ → ℝ → Prop :=
  fun U p γ a b => a ≤ b ∧ HamiltonCurveOn U p γ (Set.Icc a b) ∧
    Set.MapsTo γ (Set.Icc a b) (characteristicSet U p)

def Expected.BicharacteristicSegmentType := {n : ℕ} → Set (E n) → ((E n × E n) → ℝ) → (ℝ → (E n × E n)) → ℝ → ℝ → Prop

/-- Local representative of a positive ray, defined for nonzero covectors. -/
def cosphereProjection : {n : ℕ} → (E n × E n) → (E n × E n) :=
  fun z => (z.1, ‖z.2‖⁻¹ • z.2)

def Expected.cosphereProjectionType := {n : ℕ} → (E n × E n) → (E n × E n)

/-- Pushforward at the lift z. For degree one q this gives the field on rays. -/
def projectedHamiltonField : {n : ℕ} → ((E n × E n) → ℝ) → (E n × E n) → (E n × E n) :=
  fun q z => fderiv ℝ cosphereProjection z (principalHamiltonField q z)

def Expected.projectedHamiltonFieldType := {n : ℕ} → ((E n × E n) → ℝ) → (E n × E n) → (E n × E n)

def ProjectedHamiltonCurveOn : {n : ℕ} → Set (E n) → ((E n × E n) → ℝ) → (ℝ → (E n × E n)) → Set ℝ → Prop :=
  fun U q γ I => RealHomogeneousOn (puncturedChart U) 1 q ∧
    ∀ t ∈ I, (γ t).1 ∈ U ∧ ‖(γ t).2‖ = 1 ∧
      HasDerivWithinAt γ (projectedHamiltonField q (γ t)) I t

def Expected.ProjectedHamiltonCurveOnType := {n : ℕ} → Set (E n) → ((E n × E n) → ℝ) → (ℝ → (E n × E n)) → Set ℝ → Prop

/-- Degree-zero time and transverse coordinates with smooth inverse on the unit slice. -/
def HamiltonFlowBox : {n : ℕ} → Set (E n) → ((E n × E n) → ℝ) → Set (E n × E n) → Set (ℝ × E (2 * n - 2)) → ((E n × E n) → (ℝ × E (2 * n - 2))) → Prop :=
  fun {n} U q W V F => ConicPhaseOpen U W ∧ IsOpen V ∧
    RealHomogeneousOn W 1 q ∧ ContDiffOn ℝ ∞ F W ∧ Set.MapsTo F W V ∧
    (∀ z ∈ W, ∀ r : ℝ, 0 < r → F (z.1, r • z.2) = F z) ∧
    (∀ z ∈ W, fderiv ℝ F z (principalHamiltonField q z) = (1, 0)) ∧
    ∃ G : ℝ × E (2 * n - 2) → E n × E n, ContDiffOn ℝ ∞ G V ∧
      (∀ v ∈ V, G v ∈ W ∧ ‖(G v).2‖ = 1 ∧ F (G v) = v) ∧
      ∀ z ∈ W, G (F z) = cosphereProjection z

def Expected.HamiltonFlowBoxType := {n : ℕ} → Set (E n) → ((E n × E n) → ℝ) → Set (E n × E n) → Set (ℝ × E (2 * n - 2)) → ((E n × E n) → (ℝ × E (2 * n - 2))) → Prop

def AtlasRealSymbol : {n : ℕ} → (A : SmoothAtlas n) → ℝ → (A.Index → ((E n × E n) → ℝ)) → Prop :=
  fun A m p => (∀ i, RealHomogeneousOn (puncturedChart (patch A i)) m (p i)) ∧
    ∀ i j x, x ∈ overlap A i j → ∀ ξ, ξ ≠ 0 →
      p i (transition A i j x, cotangentTransition A i j x ξ) = p j (x, ξ)

def Expected.AtlasRealSymbolType := {n : ℕ} → (A : SmoothAtlas n) → ℝ → (A.Index → ((E n × E n) → ℝ)) → Prop

/-- Used only above the source of i. -/
def atlasPhaseCoord : {n : ℕ} → (A : SmoothAtlas n) → (i : A.Index) → (Σ x : A.Base, AtlasCovector A x) → (E n × E n) :=
  fun A i z => by
    classical
    exact (A.chart i z.1, if h : z.1 ∈ (A.chart i).source then z.2.coord i h else 0)

def Expected.atlasPhaseCoordType := {n : ℕ} → (A : SmoothAtlas n) → (i : A.Index) → (Σ x : A.Base, AtlasCovector A x) → (E n × E n)

def atlasCharacteristicSet : {n : ℕ} → (A : SmoothAtlas n) → (A.Index → ((E n × E n) → ℝ)) → Set (Σ x : A.Base, AtlasCovector A x) :=
  fun A p => {z | ∀ i, z.1 ∈ (A.chart i).source →
    atlasPhaseCoord A i z ∈ characteristicSet (patch A i) (p i)}

def Expected.atlasCharacteristicSetType := {n : ℕ} → (A : SmoothAtlas n) → (A.Index → ((E n × E n) → ℝ)) → Set (Σ x : A.Base, AtlasCovector A x)

def AtlasRealPrincipalTypeOn : {n : ℕ} → (A : SmoothAtlas n) → ℝ → (A.Index → ((E n × E n) → ℝ)) → Set (Σ x : A.Base, AtlasCovector A x) → Prop :=
  fun A m p W => AtlasRealSymbol A m p ∧
    ∀ z ∈ W, z ∈ atlasCharacteristicSet A p → ∀ i, z.1 ∈ (A.chart i).source →
      NonradialAt (p i) (atlasPhaseCoord A i z)

def Expected.AtlasRealPrincipalTypeOnType := {n : ℕ} → (A : SmoothAtlas n) → ℝ → (A.Index → ((E n × E n) → ℝ)) → Set (Σ x : A.Base, AtlasCovector A x) → Prop

def AtlasHamiltonCurveOn : {n : ℕ} → (A : SmoothAtlas n) → (A.Index → ((E n × E n) → ℝ)) → (ℝ → (Σ x : A.Base, AtlasCovector A x)) → Set ℝ → Prop :=
  fun A p γ I => ∀ t ∈ I, ∀ i, (γ t).1 ∈ (A.chart i).source →
    (∀ᶠ s in 𝓝[I] t, (γ s).1 ∈ (A.chart i).source) ∧
    atlasPhaseCoord A i (γ t) ∈ puncturedChart (patch A i) ∧
    HasDerivWithinAt (atlasPhaseCoord A i ∘ γ)
      (principalHamiltonField (p i) (atlasPhaseCoord A i (γ t))) I t

def Expected.AtlasHamiltonCurveOnType := {n : ℕ} → (A : SmoothAtlas n) → (A.Index → ((E n × E n) → ℝ)) → (ℝ → (Σ x : A.Base, AtlasCovector A x)) → Set ℝ → Prop

def AtlasBicharacteristicSegment : {n : ℕ} → (A : SmoothAtlas n) → (A.Index → ((E n × E n) → ℝ)) → (ℝ → (Σ x : A.Base, AtlasCovector A x)) → ℝ → ℝ → Prop :=
  fun A p γ a b => a ≤ b ∧ AtlasHamiltonCurveOn A p γ (Set.Icc a b) ∧
    Set.MapsTo γ (Set.Icc a b) (atlasCharacteristicSet A p)

def Expected.AtlasBicharacteristicSegmentType := {n : ℕ} → (A : SmoothAtlas n) → (A.Index → ((E n × E n) → ℝ)) → (ℝ → (Σ x : A.Base, AtlasCovector A x)) → ℝ → ℝ → Prop

end JointExpansions.AN19.RealPrincipal.Geometry
