import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Forms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Integration

noncomputable section
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Exterior
open Geometry Forms
variable {M : Manifold} {x : M} {K : Type} [RCLike K]

def normSq (g : RiemannianMetric M) (ξ : Tangent M x →ₗ[ℝ] K) : K :=
  ∑ i, ∑ j, (RCLike.ofReal ((gram g x (basis x))⁻¹ i j) * star (ξ (basis x j))) *
    ξ (basis x i)

variable {E : SmoothBundle M ℂ} {p q : ℕ}

def StarGraph (g : RiemannianMetric M) (o : Orientation M) (e : q+p=M.dim)
    (α : BundleForm E q) (β : BundleForm E p) :=
  SmoothForm β ∧ ∀ x, @hodgeStar M g o x (E.fiber x) _
    (Module.restrictScalars ℝ ℂ (E.fiber x)) q p e (α x) (β x)

def L2 (g : RiemannianMetric M) (h : E.Metric) (P : ChartPartition M)
    (b : ∀ x : M, Frame M x) (α β : BundleForm E q) : ℂ :=
  ∑' i : P.indices,
    let a := P.center i
    let c := extChartAt M.model a
    ∫ z in c '' P.piece i,
      let y := c.symm z
      (Integration.weight g a y : ℂ) * (q.factorial : ℂ)⁻¹ *
        ∑ t : Fin q → Fin M.dim, h.h y (α y (b y ∘ t)) (β y (b y ∘ t))

def Phase (f : M → ℂ) (ξ : Cotangent M x) : Prop :=
  ScalarOn M Set.univ f ∧ f x = 0 ∧ ∀ v,
    @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) f x v) = Complex.I * ξ v

end IndexGeometry.GEO12.Exterior

namespace Specs.IndexGeometry.GEO12.Exterior
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Forms
open _root_.IndexGeometry.GEO12.Geometry _root_.IndexGeometry.GEO12.Exterior

def anticommutation : Prop :=
  ∀ {M : Manifold} {x : M} {K : Type} [RCLike K] {V : Type} [AddCommGroup V] [Module K V]
    (g : RiemannianMetric M) (ξ : Tangent M x →ₗ[ℝ] K),
    (∀ (α : Alt K V x 0) (β : Alt K V x 1) (γ : Alt K V x 0),
      ExteriorMultiply ξ α β → AdjointContraction g ξ β γ →
      ∀ v, γ v = normSq g ξ • (@id V (α v))) ∧
    ∀ (q : ℕ) (α : Alt K V x (q+1)) (β : Alt K V x (q+2)) (γ : Alt K V x (q+1))
      (δ : Alt K V x q) (η : Alt K V x (q+1)),
      ExteriorMultiply ξ α β → AdjointContraction g ξ β γ →
      AdjointContraction g ξ α δ → ExteriorMultiply ξ δ η →
      ∀ v, γ v + η v = normSq g ξ • (@id V (α v))

def starSquare : Prop :=
  ∀ {M : Manifold} (g : RiemannianMetric M) (o : Orientation M) (x : M)
    {V : Type} [AddCommGroup V] [Module ℝ V] {q p : ℕ} (e : q+p=M.dim)
    (α : FormAt x V q), (∃! β : FormAt x V p, hodgeStar g o x e α β) ∧
    ∀ β, hodgeStar g o x e α β →
      hodgeStar g o x (Nat.add_comm p q |>.trans e) β (((-1:ℝ)^(q*p)) • α)

def parallelFrames : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} (D : E.Connection) (h : E.Metric),
    Flat D → Integration.Compatible D h → ∀ a : M, ∃ U : Set M, IsOpen U ∧ a ∈ U ∧
    ∃ s : Fin E.rank → Sec E, (∀ i, E.SectionOn U (s i)) ∧
      ∀ x ∈ U, (∀ i v, covD D (s i) x v = 0) ∧
        (∀ i j, h.h x (s i x) (s j x) = if i=j then 1 else 0) ∧
        (∃ b : Module.Basis (Fin E.rank) ℂ (E.fiber x), ∀ i, b i = s i x)

def starAdjoint : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (g : RiemannianMetric M) (o : Orientation M)
    {E : SmoothBundle M ℂ} (D : E.Connection) (h : E.Metric),
    Flat D → Integration.Compatible D h → ∀ {q p : ℕ} (e : q+1+p=M.dim)
      (α : BundleForm E (q+1)), SmoothForm α →
    ∃ (β : BundleForm E p) (γ : BundleForm E (p+1)) (δ : BundleForm E q),
      StarGraph g o e α β ∧ CovariantExterior D β γ ∧ StarGraph g o (by omega) γ δ ∧
      ∀ (P : ChartPartition M) (b : ∀ x : M, Frame M x), (∀ x, orthonormal g x (b x)) →
      ∀ (u : BundleForm E q) (v : BundleForm E (q+1)), CovariantExterior D u v →
        L2 g h P b v α = (-1:ℂ)^(M.dim*(q+2)+1) * L2 g h P b u δ

def scalarSquare : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {K : Type} [RCLike K] {q : ℕ} (α : ScalarForm M K q),
    SmoothScalar α → ∃! β, DeRham α β ∧ DeRham β 0

def flatSquare : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {K : Type} [RCLike K] {E : SmoothBundle M K}
    (D : E.Connection), Flat D → ∀ {q : ℕ} (α : BundleForm E q),
    SmoothForm α → ∃! β, CovariantExterior D α β ∧ CovariantExterior D β 0

def dolbeaultSquare : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {A : ComplexAtlas M} {E : SmoothBundle M ℂ}
    (H : HolomorphicBundle A E) {p q : ℕ} (α : BiForm E p q),
    SmoothBiForm A α → ∃! β, Dolbeault H α β ∧ Dolbeault H β 0

def phases : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (x : M) (ξ : Cotangent M x), ∃ f, Phase f ξ

def scalarSymbol : Prop :=
  ∀ {M : Manifold} {x : M} {ξ : Cotangent M x} {f : M → ℂ}, Phase f ξ →
    ∀ {q : ℕ} (α : ScalarForm M ℂ q) (β : ScalarForm M ℂ (q+1)),
    DeRham (fun y => f y • α y) β → SmoothScalar α →
    ExteriorMultiply (Complex.I • (Complex.ofRealCLM.toLinearMap.comp ξ)) (α x) (β x)

def flatSymbol : Prop :=
  ∀ {M : Manifold} {x : M} {ξ : Cotangent M x} {f : M → ℂ}, Phase f ξ →
    ∀ {E : SmoothBundle M ℂ} (D : E.Connection) {q : ℕ}
      (α : BundleForm E q) (β : BundleForm E (q+1)),
    CovariantExterior D (fun y => f y • α y) β → SmoothForm α →
    ExteriorMultiply (Complex.I • (Complex.ofRealCLM.toLinearMap.comp ξ)) (α x) (β x)

def dolbeaultSymbol : Prop :=
  ∀ {M : Manifold} {x : M} {ξ : Cotangent M x} {f : M → ℂ}, Phase f ξ →
    ∀ {A : ComplexAtlas M} {E : SmoothBundle M ℂ} (H : HolomorphicBundle A E)
      {p q : ℕ} (α : BiForm E p q) (β : BiForm E p (q+1)),
    Dolbeault H (fun y => f y • α y) β → SmoothBiForm A α →
    ∀ v u, β x v u = ∑ i : Fin (q+1),
      ((-1:ℂ)^i.val * (Complex.I * antiPart A ξ (v i))) •
        (@id (E.fiber x) (α x (fun j => v (i.succAbove j)) u))

end Specs.IndexGeometry.GEO12.Exterior
