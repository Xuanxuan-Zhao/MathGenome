import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveSmooth
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Tangent

noncomputable section
namespace JointTopology.Bundles.Projective.CP
open SmoothManifolds.TangentBundleData SmoothManifolds.TangentData
open scoped ContDiff
variable {m : ℕ}
abbrev V (m : ℕ) := Fin (m+1) → ℂ
abbrev Z (m : ℕ) := Fin m → ℂ
abbrev X (m : ℕ) := Lines ℂ m

def inc (p : X m) : p.space →ₗ[ℂ] V m where
  toFun x j := x.val j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev L (p : X m) := LinearMap.range (inc p)
abbrev H (p : X m) := p.space →ₗ[ℂ] (V m ⧸ L p)
abbrev D (p : X m) := Fin (m+1) → (p.space →ₗ[ℂ] ℂ)

def ev {p : X m} (a : D p) (x : p.space) : V m := fun j => a j x
def scalar (p : X m) (c : ℂ) : D p :=
  fun j => c • ((LinearMap.proj j).comp (inc p))

/-- In the graph chart with pivot i, subtract the radial component of a
velocity before dropping the pivot. This is the derivative of normalization
at x with x_i = 1. -/
def graph (i : Fin (m+1)) (x w : V m) : Z m :=
  fun k => w (i.succAbove k) - x (i.succAbove k) * w i

/-- Bundle isomorphisms in local trivializations. Q evaluates a Hom on the
normalized frame, writing its quotient value in the pivot-zero complement.
The intrinsic tangent has these same coordinates via E, which thus transports
the complex structure. S splits the quotient map with the scalar endomorphisms
as the other summand. F and R express S and its inverse in each patch. -/
def stableType : Prop := ∀ m : ℕ,
  ∃ (G : Geometry ℂ m (m*2)) (B : TangentBundleStructure G.model)
    (E : ∀ p, TangentSpace G.model p ≃ₗ[ℝ] H p)
    (S : ∀ p : X m, D p ≃ₗ[ℂ] H p × ℂ),
    (∀ p a x, (S p a).1 x = (L p).mkQ (ev a x)) ∧
    (∀ p c, S p (scalar p c) = (0,c)) ∧
    ∀ i : Fin (m+1),
    ∃ (F : Z m × V m → Z m × ℂ) (R : Z m × (Z m × ℂ) → V m),
      ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ R ∧
      ∀ (p : X m) (hp : p ∈ (G.chart i).source),
      ∃ Q : H p ≃ₗ[ℂ] Z m,
        (∀ v, Q (E p v) = G.coords.symm
          (B.fiberCoordinates.equiv _ (G.smooth i) p hp v)) ∧
        ∀ x : p.space, inc p x i = 1 →
          (∀ (a : H p) (w : V m), a x = (L p).mkQ w →
            Q a = graph i (inc p x) w) ∧
          let z := G.coords.symm (G.chart i p).val
          (∀ a, F (z, ev a x) = (Q (S p a).1, (S p a).2)) ∧
          (∀ b, R (z, Q b.1, b.2) = ev ((S p).symm b) x)
end JointTopology.Bundles.Projective.CP
