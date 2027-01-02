import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Sobolev
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.SchauderRegularity
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.Hopf

noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff
open P201Specs P201Specs.Elliptic
open P201Specs.Elliptic.NewtonHessian P201Specs.Elliptic.PoissonSchauder
open P201Specs.Elliptic.VariableSchauder P201Specs.Elliptic.SchauderRegularity
namespace IndexGeometry.GEO12.EllipticHolder

abbrev Principal (n : ℕ) := Space n → Matrix (Fin n) (Fin n) ℝ

/-- Uncut real bundle coordinates in the Euclidean norm used by P201. -/
def localField {M : Manifold} (E : SmoothBundle M ℝ) (p : M)
    (v : Sobolev.Field E) (i : Fin E.rank) (y : Space M.dim) : ℝ :=
  let x := (Sobolev.chart p).symm y.ofLp
  E.coord p x (v x) i

def chartEstimateType : Prop :=
  ∀ {M : Manifold}, 1 ≤ M.dim → ∀ α : ℝ, 0 < α → α < 1 →
  ∀ Ω V W : Domain M.dim, Bornology.IsBounded (V : Set (Space M.dim)) →
  closure (V : Set (Space M.dim)) ⊆ (W : Set (Space M.dim)) → W ≤ Ω →
  ∀ ell K : ℝ, 0 < ell → 0 ≤ K →
  ∃ C : ℝ, 0 < C ∧ ∀ (E : SmoothBundle M ℝ) (p : M) (U : Set M),
    (∀ y ∈ Ω, y.ofLp ∈ Sobolev.domain E p U) →
    ∀ (a : Principal M.dim) (b : Space M.dim → Space M.dim) (c : Space M.dim → ℝ),
    UniformlyEllipticOn ell a Ω → CoefficientsHolderLoc α a b c Ω →
    CoefficientsHolderOn α a b c W → coefficientNormOn α a b c W ≤ K →
    ∀ (v : Sobolev.Field E) (f : Fin E.rank → Space M.dim → ℝ),
    let u := localField E p v
    (∀ i, ContDiffOn ℝ 2 (u i) Ω) → (∀ i, IsHolderLoc α (f i) Ω) →
    (∀ i, ∀ x ∈ Ω, nondivergenceOperator a b c (u i) x = f i x) →
    (∀ i, IsBoundedOn (u i) W) → (∀ i, IsHolderOn α (f i) W) →
    (∀ i, IsC2HolderOn α (u i) V) ∧
    (∑ i, c2HolderNormOn α (u i) V) ≤
      C * ((∑ i, supNormOn (u i) W) + ∑ i, holderNormOn α (f i) W)

def strongMinimumType : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n), IsPreconnected (Ω : Set (Space n)) →
  ∀ (a : Principal n) (b : Space n → Space n) (c u : Space n → ℝ),
  EllipticCoefficients Ω a b c → (∀ x ∈ Ω, c x ≤ 0) →
  ContDiffOn ℝ 2 u Ω → (∀ x ∈ Ω, nondivergenceOperator a b c u x ≤ 0) →
  (∀ x ∈ Ω, 0 ≤ u x) → (∀ x ∈ Ω, 0 < u x) ∨ (∀ x ∈ Ω, u x = 0)

def hopfType : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n) (a : Principal n) (b : Space n → Space n)
    (c u : Space n → ℝ) (y z : Space n) (R : ℝ),
  0 < R → ball y R ⊆ (Ω : Set _) → z ∈ frontier (Ω : Set _) → z ∈ sphere y R →
  LocalHopfCoefficients Ω a b c y z R → (∀ x ∈ Ω, c x ≤ 0) →
  ContDiffOn ℝ 2 u Ω → ContinuousOn u (closure (Ω : Set _)) →
  (∀ x ∈ Ω, nondivergenceOperator a b c u x ≤ 0) →
  (∀ x ∈ ball y R, 0 < u x) → u z = 0 →
  HopfConclusion (fun t => -u t) z (outwardRadial y z R) ∧
  ∀ d : ℝ, Tendsto (boundaryQuotient u z (outwardRadial y z R)) (𝓝[>] 0) (𝓝 d) → d < 0

variable {n m : ℕ}

def C1Holder (α : ℝ) (u : Space n → ℝ) (Ω : Domain n) :=
  ContDiffOn ℝ 1 u Ω ∧ ∀ j, IsHolderLoc α (firstPartial u j) Ω

/-- Distributional aᵢⱼ ∂ᵢ∂ⱼ u = f, integrating once. -/
def WeakEquation (Ω : Domain n) (a : Principal n) (u f : Space n → ℝ) :=
  ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ (Ω : Set _) →
    (∫ x, f x * φ x) =
      -(∑ i, ∑ j, ∫ x, firstPartial u j x * firstPartial (fun t => a t i j * φ t) i x)

def weakRegularityType : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ α : ℝ, 0 < α → α < 1 →
  ∀ (Ω : Domain n) (a : Principal n) (u f : Space n → ℝ),
  LocallyUniformlyEllipticOn a Ω → (∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω) →
  C1Holder α u Ω → IsHolderLoc α f Ω → WeakEquation Ω a u f →
  IsC2HolderLocOn α u Ω ∧ ∀ x ∈ Ω, nondivergenceOperator a 0 0 u x = f x

abbrev Jet (n m : ℕ) := Space n × (Fin m → ℝ) × (Fin m → Fin n → ℝ)
def jet (u : Fin m → Space n → ℝ) (x : Space n) : Jet n m :=
  (x, fun i => u i x, fun i j => firstPartial (u i) j x)

/-- Smooth coupled lower terms may depend on every value and first derivative. -/
def bootstrapType : Prop :=
  ∀ {n m : ℕ}, 1 ≤ n → ∀ α : ℝ, 0 < α → α < 1 →
  ∀ (Ω : Domain n) (a : Principal n) (u : Fin m → Space n → ℝ)
    (F : Fin m → Jet n m → ℝ),
  LocallyUniformlyEllipticOn a Ω → (∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω) →
  (∀ i, ∀ x ∈ Ω, ContDiffAt ℝ ∞ (F i) (jet u x)) →
  (∀ i, C1Holder α (u i) Ω) →
  (∀ i, WeakEquation Ω a (u i) (F i ∘ jet u)) →
  ∀ i, ContDiffOn ℝ ∞ (u i) Ω

end IndexGeometry.GEO12.EllipticHolder
