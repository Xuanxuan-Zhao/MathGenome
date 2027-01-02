import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ProjectiveCellCharts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.IntegralProjectiveMonomials

noncomputable section
namespace IndexGeometry.TOP05.ProjectiveDiagonalMatrix
open P202.Cellular P202Specs.CellularChains P202Specs.CupProduct
open IncidenceSpec FinitePowersSpec IndexGeometry.TOP05.Multiplicative ProjectiveCellCharts
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def Models : Prop := ∀ {r : ℕ}, 0 < r → ∀ n : Exp r, ∃ X : FinCW.{0}, Nonempty (Chart n X)

def EvenCells (X : FinCW.{0}) := ∀ s, Cell X.X s → (s : ℤ) % 2 = 0
abbrev Vec (X : FinCW.{0}) (s : ℕ) := Cell X.X s →₀ ℤ
abbrev Coh (X : FinCW.{0}) (s : ℕ) := H ℤ (TopCat.of X.X) s

def matrix (X Y : FinCW.{0}) (f : CellularMap X.X Y.X) (s : ℕ) : Vec X s →ₗ[ℤ] Vec Y s :=
  (Chains.cellCoordinates Y.X s).toLinearMap.comp ((cellularDegreeMap ℤ ℤ f s).hom.comp
    (Chains.cellCoordinates X.X s).symm.toLinearMap)

structure Evaluation where
  ev : ∀ X : FinCW.{0}, EvenCells X → ∀ s, Coh X s →ₗ[ℤ] (Vec X s →ₗ[ℤ] ℤ)
  onto : ∀ X h s, Function.Surjective (ev X h s)
  natural : ∀ (X Y : FinCW.{0}) h k (f : CellularMap X.X Y.X) s (a : Coh Y s) (z : Vec X s),
    ev X h s (hPullback ℤ (TopCat.ofHom f.map) s a) z = ev Y k s a (matrix X Y f s z)
  cell : ∀ (X Y : FinCW.{0}) (f : CellularMap X.X Y.X) s (i : Cell X.X s) (j : Cell Y.X s),
    Set.BijOn f.map (openCell X.X s i) (openCell Y.X s j) →
    ∃ u : ℤˣ, matrix X Y f s (Finsupp.single i 1) = Finsupp.single j (u : ℤ)

def law : Prop :=
  Models → Evaluation → ∀ {r : ℕ}, 0 < r → ∀ {n : Exp r} {X : FinCW.{0}}
    (A : Chart n X) (δ : Diagonal X), Rectangles δ →
    ∀ (p : ℕ) (i : Cell X.X 2) (j : Cell X.X p) (b : Cell δ.W.X (p+2)),
    openCell δ.W.X (p+2) b = region δ i j →
    let a := A.l 2 i + A.l p j
    a ≤ n → ∃ u : ℤˣ, ∀ k : Cell X.X (p+2),
      matrix X δ.W δ.f (p+2) (Finsupp.single k 1) b =
        if A.l (p+2) k = a then (u : ℤ) else 0
end IndexGeometry.TOP05.ProjectiveDiagonalMatrix
