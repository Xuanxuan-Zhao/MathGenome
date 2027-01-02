import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Grassmann

noncomputable section
namespace IndexGeometry.TOP05.StableGrass
open BundleKSpec BundleGroup GrassSpec JointTopology.Bundles.Grass P202.Cellular
universe u
abbrev Tower := GrassSpec.Union (fun r => Plane ℂ r ⊤)
abbrev Target (U : Tower) := ℤ × U.space
variable {X : Type u} [TopologicalSpace X]

structure Emb (E : PlaneBundle ℂ X) (N : ℕ) where
  i : ∀ x, E.Fiber x →ₗ[ℂ] (Fin N → ℂ)
  inj : ∀ x, Function.Injective (i x)
  cont : Continuous fun p : E.Total => i (E.proj p) (E.vector p)

def Displays (U : Tower) {E : PlaneBundle ℂ X} {N : ℕ} (j : Emb E N)
    (s : ℕ) (f : C(X,Target U)) : Prop :=
  ∀ x, (f x).1 = (E.rank x : ℤ) - s ∧
    ∃ w : Plane ℂ (E.rank x) ⊤, (f x).2 = U.inc _ w ∧
      (w.space : Set (ℕ → ℂ)) = Set.range (fun v => pad (j.i x v))

def diff (E : PlaneBundle ℂ X) (s : ℕ) :=
  ofBundle E - ofBundle (.trivial ℂ X s)

def Represents (U : Tower) (a : BundleKSpec.Group ℂ X) (f : C(X,Target U)) : Prop :=
  ∃ E s, a = diff E s ∧ ∃ N, ∃ j : Emb E N, ∃ g, Displays U j s g ∧ f.Homotopic g

def FinCW (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ c : CWStructure X, letI := c
                      Finite (Σ n, Cell X n)

def Vertex (x : X) : Prop :=
  ∃ c : CWStructure X, letI := c
                      Finite (Σ n, Cell X n) ∧ ∃ e : Cell X 0, x ∈ openCell X 0 e

/-- A bijection stated on representatives. The second conjunct gives its exact fibers.
Addition uses the classifying plane of the direct sum, allowing any embedding,
in particular the orthogonal block embedding. -/
def Classification (U : Tower) (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : Prop :=
  (∀ a : K0 X, ∃ f, Represents U a f) ∧
  (∀ f : C(X,Target U), ∃ a, Represents U a f) ∧
  (∀ a b : K0 X, ∀ f g, Represents U a f → Represents U b g →
    (a = b ↔ f.Homotopic g)) ∧
  (∀ a : K0 X, ∀ f, Represents U a f → ∀ x, (f x).1 = rankAt ℂ x a) ∧
  (∀ E F : PlaneBundle ℂ X, ∀ s t N (j : Emb (E.sum F) N) f,
    Displays U j (s+t) f → Represents U (diff E s + diff F t) f) ∧
  (∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y], FinCW Y →
    ∀ (h : C(Y,X)) p, Pulls h p → ∀ a f, Represents U a f → Represents U (p a) (f.comp h))

def Based (U : Tower) (x : X) (w : Plane ℂ 0 ⊤) : Prop :=
  (∀ a : (evaluation ℂ x).ker, ∃ f : C(X,Target U),
    f x = (0,U.inc 0 w) ∧ Represents U a.val f) ∧
  (∀ f : C(X,Target U), f x = (0,U.inc 0 w) →
    ∃ a : (evaluation ℂ x).ker, Represents U a.val f) ∧
  ∀ a b : (evaluation ℂ x).ker, ∀ f g : C(X,Target U),
    f x = (0,U.inc 0 w) → g x = (0,U.inc 0 w) →
    Represents U a.val f → Represents U b.val g →
    (a = b ↔ f.HomotopicRel g {x})

def representationType : Prop :=
  ∃ (U : Tower) (w : Plane ℂ 0 ⊤), ordinaryTower.{u} ℂ U ∧
    ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X], FinCW X →
      Classification U X ∧ ∀ x : X, Vertex x → Based U x w
end IndexGeometry.TOP05.StableGrass
