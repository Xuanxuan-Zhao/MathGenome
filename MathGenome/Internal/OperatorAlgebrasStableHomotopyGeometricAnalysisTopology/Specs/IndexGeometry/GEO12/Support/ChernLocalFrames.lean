import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Characteristic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Integration

noncomputable section
open scoped Manifold Matrix
namespace IndexGeometry.GEO12.ChernLocalFrames
open Geometry Characteristic
variable {M : Manifold} {E : SmoothBundle M ℂ} {U V : Set M}

/-- Values outside U are arbitrary, as for the original bundle charts. -/
structure FrameOn (E : SmoothBundle M ℂ) (U : Set M) where
  opened : IsOpen U
  coord : ∀ x, E.fiber x ≃ₗ[ℂ] (Fin E.rank → ℂ)
  smooth : ∀ j, E.SectionOn U (fun x => (coord x).symm (Pi.single j 1))
  inverse : ∀ V : Set M, IsOpen V → V ⊆ U → ∀ s, E.SectionOn V s →
    ∀ i, ScalarOn M V (fun x => coord x (s x) i)

def original (E : SmoothBundle M ℂ) (a : M) : FrameOn E (E.patch a) where
  opened := E.opened a
  coord := E.coord a
  smooth j p i := (E.transition p a (Pi.single j 1) i).mono (fun _ h => ⟨h.2,h.1⟩)
  inverse _ _ h _ hs i := (hs a i).mono (fun _ hy => ⟨hy,h hy⟩)

variable (D : E.Connection) (b : FrameOn E U) (c : FrameOn E V)
def col (j : Fin E.rank) : Sec E := fun x => (b.coord x).symm (Pi.single j 1)
def change (x : M) : Mat E.rank := Matrix.of fun i j => b.coord x (col c j x) i
def A (x : M) (v : Tangent M x) : Mat E.rank :=
  Matrix.of fun i j => b.coord x (covD D (col b j) x v) i

def diff (f : M → ℂ) (x : M) (v : Tangent M x) : ℂ :=
  mfderiv M.model 𝓘(ℝ,ℂ) f x v

def dm {r : ℕ} (f : M → Mat r) (x : M) (v : Tangent M x) : Mat r :=
  Matrix.of fun i j => diff (fun y => f y i j) x v

def dA (x : M) (u v : Tangent M x) : Mat E.rank :=
  dm (fun y => A D b y (extend x v y)) x u -
  dm (fun y => A D b y (extend x u y)) x v

def F (x : M) (u v : Tangent M x) : Mat E.rank :=
  dA D b x u v + (A D b x u * A D b x v - A D b x v * A D b x u)

structure Laws : Prop where
  linear : ∀ x ∈ U, ∀ (u v : Tangent M x) (r : ℝ),
    A D b x (u + r • v) = A D b x u + r • A D b x v
  smooth : ∀ V : Set M, IsOpen V → V ⊆ U → ∀ X, VectorFieldOn M V X →
    ∀ i j, ScalarOn M V (fun y => A D b y (X y) i j)
  derivative : ∀ V : Set M, IsOpen V → V ⊆ U → ∀ s, E.SectionOn V s →
    ∀ x ∈ V, ∀ v i, b.coord x (covD D s x v) i =
      diff (fun y => b.coord y (s y) i) x v + (A D b x v *ᵥ b.coord x (s x)) i
  overlap : ∀ {V : Set M} (c : FrameOn E V) (x : M), x ∈ U → x ∈ V →
    let g := change b c x
    g * change c b x = 1 ∧ change c b x * g = 1 ∧
    (∀ v, A D c x v = change c b x * A D b x v * g + change c b x * dm (change b c) x v) ∧
    ∀ u v, F D c x u v = change c b x * F D b x u v * g
  skew : ∀ h : E.Metric, Integration.Compatible D h →
    (∀ x ∈ U, ∀ i j, h.h x (col b i x) (col b j x) = if i = j then 1 else 0) →
    ∀ x ∈ U, ∀ v, (A D b x v)ᴴ = -A D b x v
  exterior : ∀ V : Set M, IsOpen V → V ⊆ U → ∀ X Y,
    VectorFieldOn M V X → VectorFieldOn M V Y → ∀ x ∈ V,
    dA D b x (X x) (Y x) =
      dm (fun y => A D b y (Y y)) x (X x) - dm (fun y => A D b y (X y)) x (Y x) -
        A D b x (bracket X Y x)
  tensor : ∀ x ∈ U, ∀ (u v w : Tangent M x) (r : ℝ),
    F D b x (u + r • v) w = F D b x u w + r • F D b x v w ∧
    F D b x u v = -F D b x v u
  curvature : ∀ V : Set M, IsOpen V → V ⊆ U → ∀ X Y,
    VectorFieldOn M V X → VectorFieldOn M V Y → ∀ s, E.SectionOn V s →
    ∀ x ∈ V, b.coord x (bundleCurvature D X Y s x) =
      F D b x (X x) (Y x) *ᵥ b.coord x (s x)
  comparison : ∀ x ∈ U, ∀ u v,
    bundleMatrix D x u v = change (original E x) b x * F D b x u v * change b (original E x) x

def frameLawsType : Prop := ∀ {M : Manifold} {E : SmoothBundle M ℂ} {U : Set M}
    (D : E.Connection) (b : FrameOn E U), Laws D b
end IndexGeometry.GEO12.ChernLocalFrames
