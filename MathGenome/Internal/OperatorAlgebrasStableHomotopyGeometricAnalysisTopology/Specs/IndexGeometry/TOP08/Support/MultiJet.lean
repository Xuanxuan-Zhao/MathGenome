import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.RelativePosition
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12 IndexGeometry.TOP08.Geometry
namespace IndexGeometry.TOP08.JetSpec

abbrev E (P : Space) := Fin P.dim → ℝ
/-- The zero-dimensional cube gives ordinary maps. The one-dimensional cube
gives movies, with just one time coordinate shared by all branches. -/
abbrev Time (b : Bool) := Fin b.toNat → ℝ
def cube (b : Bool) : Set (Time b) := Icc 0 (fun _ => 1)
abbrev MapsAt {n : ℕ} (P : Fin n → Space) (M : Space) (b : Bool) :=
  ∀ i, Time b × P i → M
variable {n : ℕ} {P : Fin n → Space} {M : Space} {b : Bool}

def Admissible (f : MapsAt P M b) : Prop :=
  ∀ i, ContMDiffOn ((𝓘(ℝ,Time b)).prod (P i).model) M.model ∞ (f i)
    (cube b ×ˢ univ) ∧ ∀ t ∈ cube b, Smooth (P i) M (fun x => f i (t,x)) ∧
      ∀ x, f i (t,x) ∈ M.model.interior M

abbrev Fixed (P : Fin n → Space) (b : Bool) := ∀ i, Set (Time b × P i)

def Relative (C : Fixed P b) : Prop :=
  ∀ i, IsClosed (C i) ∧ ∀ t ∈ cube b, ∀ x : P i,
    (x ∈ (P i).model.boundary (P i) ∨ t ∈ frontier (cube b)) → (t,x) ∈ C i

abbrev spatial (f : MapsAt P M b) (t : Time b) (i : Fin n) (x : P i) :
    E (P i) →ₗ[ℝ] E M :=
  (mfderiv (P i).model M.model (fun z => f i (t,z)) x).toLinearMap

abbrev Normal {X Y : Space} (A : E X →ₗ[ℝ] E Y) :=
  ↥(LinearMap.ker A) →ₗ[ℝ] (E Y ⧸ LinearMap.range A)

/-- Differentiate the spatial matrix in *fixed* source and target charts,
then restrict to the kernel and project to the cokernel. -/
def rankD (f : MapsAt P M b) (t : Time b) (i : Fin n) (x : P i) :
    (Time b × E (P i)) →ₗ[ℝ] Normal (X := P i) (Y := M) (spatial f t i x) :=
  let e := extChartAt (P i).model x
  let d := extChartAt M.model (f i (t,x))
  let A := spatial f t i x
  let G := fun p : Time b × E (P i) =>
    fderivWithin ℝ (fun z => d (f i (p.1,e.symm z))) (range (P i).model) p.2
  let D := fderivWithin ℝ G (cube b ×ˢ range (P i).model) (t,e x)
  { toFun := fun v => (LinearMap.range A).mkQ.comp
      ((D v).toLinearMap.comp (LinearMap.ker A).subtype)
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }

def velocity (f : MapsAt P M b) (t : Time b) (i : Fin n) (x : P i)
    (u : Time b) (v : E (P i)) : E M :=
  @id (E M) (mfderivWithin 𝓘(ℝ,Time b) M.model (fun s => f i (s,x)) (cube b) t u) +
    spatial f t i x v

/-- Solve arbitrary normal data at a coincidence. The common translation w
accounts for the tangent to the small diagonal. R marks the slots where
the spatial rank stratum is tested jointly with the coincidence. -/
def Onto (f : MapsAt P M b) (t : Time b) {q : ℕ} (i : Fin q → Fin n)
    (x : ∀ j, P (i j)) (R J : Set (Fin q)) : Prop :=
  ∀ (a : Fin q → E M)
    (h : ∀ j, Normal (X := P (i j)) (Y := M) (spatial f t (i j) (x j))),
    ∃ (u : Time b) (w : E M) (v : ∀ j, E (P (i j))), ∀ j ∈ J,
      velocity f t (i j) (x j) u (v j) = a j + w ∧
      (j ∈ R → rankD f t (i j) (x j) (u,v j) = h j)

def General (C : Fixed P b) (qmax : ℕ) (f : MapsAt P M b) : Prop :=
  ∀ t ∈ cube b, ∀ q ≤ qmax, ∀ (i : Fin q → Fin n) (x : ∀ j, P (i j)),
    Function.Injective (fun j => (⟨i j,x j⟩ : Σ k, P k)) →
    (∀ j k, f (i j) (t,x j) = f (i k) (t,x k)) →
    ∀ R, Onto f t i x R {j | (t,x j) ∈ C (i j)} → Onto f t i x R univ

def Sheets (C : Fixed P b) {r : ℕ} (s : Fin r → PositionSpec.Stratum M)
    (f : MapsAt P M b) : Prop :=
  ∀ i t, t ∈ cube b → ∀ x, (t,x) ∉ C i → ∀ j (y : (s j).domain),
    f i (t,x) = (s j).incl y → ∀ a : E M, ∃ u v, ∃ (w : E (s j).domain),
      velocity f t i x u v + @id (E M) (mfderiv (s j).domain.model M.model (s j).incl y w) = a

def Stationary (C : Fixed P b) (f g : MapsAt P M b) : Prop :=
  ∀ i, EqOn (g i) (f i) (C i) ∧ ∀ t ∈ cube b, ∀ x, (t,x) ∈ C i →
    spatial g t i x = spatial f t i x ∧ velocity g t i x = velocity f t i x ∧
      HEq (rankD g t i x) (rankD f t i x)

/-- Arbitrarily small in all smooth orders via a smooth variation through
the original family. In particular this supplies the relative homotopy. -/
def perturbation : Prop :=
  ∀ (n : ℕ) (P : Fin n → Space) [∀ i, CompactSpace (P i)] (M : Space)
    (b : Bool) (f : MapsAt P M b) (C : Fixed P b), Admissible f → Relative C →
    ∀ (qmax r : ℕ) (s : Fin r → PositionSpec.Stratum M),
    ∃ H : ℝ → MapsAt P M b, H 0 = f ∧
      (∀ i, ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓘(ℝ,Time b).prod (P i).model)) M.model ∞
        (fun p => H p.1 i p.2) (univ ×ˢ (cube b ×ˢ univ))) ∧
      (∀ a, Admissible (H a) ∧ Stationary C f (H a)) ∧
      ∃ᶠ a in 𝓝[>] (0 : ℝ), General C qmax (H a) ∧ Sheets C s (H a)

def embedding : Prop :=
  ∀ (n : ℕ) (P : Fin n → Space) [∀ i, CompactSpace (P i)] (M : Space)
    (g : MapsAt P M false) (C : Fixed P false), Admissible g → General C 2 g →
    (∀ i, 2 * (P i).dim < M.dim) →
    (∀ i x, (0,x) ∈ C i → Function.Injective (spatial g 0 i x)) →
    Set.InjOn (fun p : Σ i, P i => g p.1 (0,p.2)) {p | (0,p.2) ∈ C p.1} →
    (∀ i, Embedding (P i) M (fun x => g i (0,x))) ∧
      Function.Injective (fun p : Σ i, P i => g p.1 (0,p.2))

end IndexGeometry.TOP08.JetSpec
