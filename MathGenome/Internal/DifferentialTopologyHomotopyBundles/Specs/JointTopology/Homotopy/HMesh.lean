import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.SimplicialApproximation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
open Set P202.Cellular P202.Cellular.AbstractSimplicialComplex
namespace JointTopology.HMesh
universe u v
variable {V : Type u} (K : AbstractSimplicialComplex V)

/-- The union of closed simplices meeting the closed simplex s.
This also controls the smaller union of cofaces of s. -/
def star (s : K.Simplex) : Set K.Realization :=
  {x | ∃ t : K.Simplex, x ∈ range (K.simplexChart t) ∧
    (range (K.simplexChart t) ∩ range (K.simplexChart s)).Nonempty}

def Fine (d : MetricSpace K.Realization) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ s : (K.Subdivision n).Simplex, ∀ x ∈ star (K.Subdivision n) s,
    ∀ y ∈ star (K.Subdivision n) s,
    D10Topology.Ch09.distance d.toPseudoMetricSpace (K.iteratedSubdivisionMap n x)
      (K.iteratedSubdivisionMap n y) < ε

def meshSpec : Prop :=
  ∀ {W : Type u} (L : AbstractSimplicialComplex W), L.IsFinite →
    ∀ d : MetricSpace L.Realization,
    D10Topology.Ch09.metricTopology d.toPseudoMetricSpace = L.realizationTopology →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    (L.Subdivision n).IsFinite ∧
    (∃ h : (L.Subdivision n).Realization ≃ₜ L.Realization, ⇑h = L.iteratedSubdivisionMap n) ∧
    Fine L d n ε

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

def corner (s : K.Simplex) (i : s.val) : K.Realization :=
  K.simplexChart s (.single i)

def Interpolates (f g : K.Realization → E) : Prop :=
  Continuous g ∧ ∀ (s : K.Simplex) (p : K.GeometricSimplex s),
    g (K.simplexChart s p) = ∑ i : s.val, p.weights i • f (corner K s i)

def interpolationSpec : Prop :=
  ∀ {W : Type u} (L : AbstractSimplicialComplex W), L.IsFinite →
  ∀ {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C U : Set L.Realization), IsCompact C → IsOpen U → C ⊆ U →
    ∀ f : L.Realization → F, ContinuousOn f U →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∃ g : (L.Subdivision n).Realization → F,
      Interpolates (L.Subdivision n) (f ∘ L.iteratedSubdivisionMap n) g ∧
      ∀ s : (L.Subdivision n).Simplex,
        (L.iteratedSubdivisionMap n '' range ((L.Subdivision n).simplexChart s) ∩ C).Nonempty →
        ∀ x ∈ star (L.Subdivision n) s, L.iteratedSubdivisionMap n x ∈ U ∧
          dist (g x) (f (L.iteratedSubdivisionMap n x)) < ε

/-- Homogeneous coordinates. Full affine rank means surjectivity including
the mass coordinate. -/
def augmented {I : Type u} [Fintype I] (a : I → E) : (I → ℝ) →ₗ[ℝ] ℝ × E where
  toFun w := ∑ i, w i • ((1 : ℝ), a i)
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum, mul_smul]

/-- The bounded polyhedron cut out by the simplex inequalities, unit mass
and the affine fiber equations. -/
def slice {I : Type u} [Fintype I] (a : I → E) (y : E) : Set (I → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ augmented a w = (1, y)}

def regularSpec : Prop :=
  ∀ {W : Type u} (L : AbstractSimplicialComplex W), L.IsFinite →
  ∀ {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (a : (s : L.Simplex) → s.val → F),
    Dense {y : F | ∀ s : L.Simplex, (1, y) ∈ LinearMap.range (augmented (a s)) →
      Function.Surjective (augmented (a s)) ∧
      Module.finrank ℝ (LinearMap.ker (augmented (a s))) + Module.finrank ℝ F + 1 = s.val.card ∧
      ∀ w ∈ slice (a s) y, ∀ z ∈ slice (a s) y, w - z ∈ LinearMap.ker (augmented (a s))}

def fiberSpec : Prop :=
  ∀ {W : Type u} (L : AbstractSimplicialComplex W)
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : L.Simplex) (a : s.val → F) (g : L.Realization → F),
    (∀ p : L.GeometricSimplex s, g (L.simplexChart s p) = ∑ i : s.val, p.weights i • a i) →
    ∀ y : F, (fun p : L.GeometricSimplex s => fun i => p.weights i) ''
      {p | g (L.simplexChart s p) = y} = slice a y
end JointTopology.HMesh
