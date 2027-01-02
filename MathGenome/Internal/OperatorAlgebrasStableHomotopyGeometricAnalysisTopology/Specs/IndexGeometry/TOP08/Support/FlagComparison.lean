import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DualCells

noncomputable section
open Classical P202Specs.SingularChains SmoothManifolds.ModelData
namespace IndexGeometry.TOP08.FlagComparison
open DualCells LocalSpec Structures
universe v
variable {X V : Type} [TopologicalSpace X] {K : Structures.Complex V}
  (h : Triangulation K X) {n : ℕ}

def simplex (s : S X n) : Prop :=
  ∃ f : Fin (n+1) → Finset V, StrictMono f ∧
    (∀ i, f i ∈ K.faces ∧ (f i).Nonempty) ∧
    ∀ t v, (h.symm (eval s t)).val v =
      ∑ i, t.weights i * (if v ∈ f i then ((f i).card : ℝ)⁻¹ else 0)

def chains {L : System.{0,v} X} (y : Cn L n) : Prop :=
  ∀ s, ¬ simplex h s → y s = 0

variable (L : System.{0,v} X) (A : Set X)

def flagBounds (y : Cn L n) : Prop :=
  ∃ w, chains h w ∧ onSet L A (y - d L n w)

def flagCocycle (a : Co L n) : Prop :=
  (∀ s, simplex h s → inside A s → a s = 0) ∧
  ∀ s, simplex h s → δ L a s = 0

def flagExact : ∀ {k}, Co L k → Prop
  | 0, a => ∀ s, simplex h s → a s = 0
  | k+1, a => ∃ b : Co L k, (∀ s, simplex h s → inside A s → b s = 0) ∧
      ∀ s, simplex h s → δ L b s = a s

def closureStatement : Prop :=
  ∀ {X V : Type} [TopologicalSpace X] {K : Structures.Complex V} (h : Triangulation K X),
    (∀ {n} (s : S X (n+1)), simplex h s → ∀ i, simplex h (face i s)) ∧
    ∀ {n p q : ℕ} (e : p+q=n) (s : S X n), flag h s →
      simplex h (front e s) ∧ simplex h (back e s)

def comparisonStatement : Prop :=
  ∀ (M : PLManifold) [CompactSpace M] {V : Type} (K : Structures.Complex V),
  K.faces.Finite → ∀ h : Triangulation K M, PLTriangulation (patches M.data.atlas) K h →
  ∀ (L : System.{0,v} M) (A : Set M), A = ∅ ∨ A = bd M →
  ∀ n : ℕ,
    (∀ y : Cn L n, cycle L A y → ∃ z : Cn L n,
      chains h z ∧ cycle L A z ∧ bounds L A (y - z)) ∧
    (∀ y : Cn L n, chains h y → cycle L A y → bounds L A y → flagBounds h L A y) ∧
    (∀ a : Co L n, cocycle L A a → flagExact h L A a → exactCo L A a) ∧
    (∀ a : Co L n, flagCocycle h L A a → ∃ b : Co L n,
      cocycle L A b ∧ ∀ s, simplex h s → b s = a s) ∧
    (M.dim < n → ∀ y : Cn L n, cycle L A y → bounds L A y) ∧
    (M.dim < n → ∀ a : Co L n, cocycle L A a → exactCo L A a)

end IndexGeometry.TOP08.FlagComparison
