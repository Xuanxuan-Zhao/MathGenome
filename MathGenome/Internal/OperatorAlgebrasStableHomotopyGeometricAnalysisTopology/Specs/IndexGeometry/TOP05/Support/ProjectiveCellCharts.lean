import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.FinitePowers

noncomputable section
namespace IndexGeometry.TOP05.ProjectiveCellCharts
open JointTopology.Bundles Projective P202.Cellular P202Specs.CellularChains
open IncidenceSpec FinitePowersSpec IndexGeometry.TOP05.Multiplicative ComplexProjectiveSpec

variable {r : ℕ} {n m : Exp r} {X Y : FinCW.{0}}

def Pivot (w : LineSpaces.Infinite ℂ) (k : ℕ) : Prop :=
  ∃ a, Grass.Schubert.pivots a w ∧ a 0 = k

structure Chart (n : Exp r) (X : FinCW.{0}) where
  c : Fin r → C(X.X, LineSpaces.Infinite ℂ)
  l : ∀ s, Cell X.X s → Exp r
  bound : ∀ s i, l s i ≤ n
  degree : ∀ s i, weight (l s i) = s
  inj : ∀ s, Function.Injective (l s)
  mem : ∀ s i z, z ∈ openCell X.X s i ↔ ∀ j, Pivot (c j z) (l s i j)
  e : X.X ≃ₜ ((j : Fin r) → Lines ℂ (n j))
  coord : ∀ j z, c j z = stage (n j) (e z j)

def region (δ : Diagonal X) {p q : ℕ} (i : Cell X.X p) (j : Cell X.X q) : Set δ.W.X :=
  {z | (δ.e z).1 ∈ openCell X.X p i ∧ (δ.e z).2 ∈ openCell X.X q j}

def Rectangles (δ : Diagonal X) : Prop :=
  ∀ s (k : Cell δ.W.X s), ∃ (p q : ℕ) (i : Cell X.X p) (j : Cell X.X q),
    s = p + q ∧ openCell δ.W.X s k = region δ i j

def pairCoord (A : Chart n X) (δ : Diagonal X) : Fin (r+r) → C(δ.W.X, LineSpaces.Infinite ℂ) :=
  Fin.append (fun j => (A.c j).comp ⟨fun z => (δ.e z).1, δ.e.continuous.fst⟩)
    (fun j => (A.c j).comp ⟨fun z => (δ.e z).2, δ.e.continuous.snd⟩)

namespace Spec
def construct : Prop :=
  ∀ {r : ℕ} {n : Exp r} {X : FinCW.{0}}
    (e : X.X ≃ₜ ((j : Fin r) → Lines ℂ (n j))) (l : ∀ s, Cell X.X s → Exp r),
    (∀ s i, weight (l s i) = s) →
    (∀ s i z, z ∈ openCell X.X s i ↔ ∀ j, Pivot (stage (n j) (e z j)) (l s i j)) →
    ∃ A : Chart n X, A.e = e ∧ A.l = l

def inclusion : Prop :=
  ∀ {r : ℕ} {n m : Exp r} {X Y : FinCW.{0}} (A : Chart n X) (B : Chart m Y),
    n ≤ m → ∃ f : CellularMap X.X Y.X, (∀ j z, B.c j (f.map z) = A.c j z) ∧
      ∀ s (i : Cell X.X s), ∃ k : Cell Y.X s, B.l s k = A.l s i ∧
        Set.BijOn f.map (openCell X.X s i) (openCell Y.X s k)

def topCell : Prop :=
  ∀ {r : ℕ} {n : Exp r} {X : FinCW.{0}} (A : Chart n X) (s : ℕ),
    weight n = s → ∃ i : Cell X.X s, A.l s i = n

def equalStage : Prop :=
  ∀ {r N : ℕ} {X : FinCW.{0}} (A : Chart (r := r) (fun _ => N) X),
    ∃ e : X.X ≃ₜ (Fin r → Lines ℂ N), ∀ j z, A.c j z = stage N (e z j)

def rectangles : Prop :=
  ∀ {r : ℕ} {n : Exp r} {X : FinCW.{0}} (A : Chart n X) (δ : Diagonal X),
    Rectangles δ → ∃ B : Chart (Fin.append n n) δ.W, B.c = pairCoord A δ ∧
      ∀ s (k : Cell δ.W.X s) p q (i : Cell X.X p) (j : Cell X.X q),
        openCell δ.W.X s k = region δ i j → B.l s k = Fin.append (A.l p i) (A.l q j)
end Spec
end IndexGeometry.TOP05.ProjectiveCellCharts
