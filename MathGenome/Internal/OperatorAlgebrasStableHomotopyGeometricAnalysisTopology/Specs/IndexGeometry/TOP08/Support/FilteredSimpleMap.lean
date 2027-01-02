import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LiftRealization

noncomputable section
namespace IndexGeometry.TOP08.FilteredSimpleMap
open SimpleMaps
open scoped MonoidAlgebra
variable {G : Type} [Group G] {C D : Chains G}

/-- Support strictly below j. Use j+1 for support at most j. -/
def Low {n : ℕ} (l : Fin n → ℕ) (j : ℕ) (x : Fin n → ℤ[G]) : Prop :=
  ∀ k, j ≤ l k → x k = 0

abbrev Levels (C : Chains G) := ∀ i, Fin (C.r i) → ℕ
abbrev Weights (C : Chains G) := ∀ i, Fin (C.r i) → Transport.Weight G

def Integral (u v : Transport.Weight G) (e : ℤ[G]) : Prop :=
  ∃ z : ℤ[Unit], Transport.unit u * e =
    MonoidAlgebra.mapDomainRingHom ℤ (1 : Unit →* G) z * Transport.unit v

structure Criteria (a : SimpleMaps.Map C D) (l : Levels C) (m : Levels D)
    (u : Weights C) (v : Weights D) : Prop where
  bound : ∃ N, (∀ i k, l i k ≤ N) ∧ ∀ i k, m i k ≤ N
  strict : ∀ i b k, l (i+1) b ≤ l i k → C.d i (Pi.single b 1) k = 0
  weak : ∀ i b k, m (i+1) b < m i k → D.d i (Pi.single b 1) k = 0
  filtered : ∀ i b k, l i b < m i k → a.app i (Pi.single b 1) k = 0
  diffEntry : ∀ i b k, m (i+1) b = m i k →
    Integral (v (i+1) b) (v i k) (D.d i (Pi.single b 1) k)
  mapEntry : ∀ i b k, l i b = m i k →
    Integral (u i b) (v i k) (a.app i (Pi.single b 1) k)
  onto : ∀ (i : ℤ) (j : ℕ) (x : D.V (i+1)), Low (m (i+1)) (j+1) x →
    Low (m i) j (D.d i x) →
    ∃ (c : C.V (i+1)) (w : D.V (i+1+1)), Low (l (i+1)) (j+1) c ∧
      Low (m (i+1+1)) (j+1) w ∧ Low (m (i+1)) j (x - a.app (i+1) c - D.d (i+1) w)
  faithful : ∀ (i : ℤ) (j : ℕ) (c : C.V i) (w : D.V (i+1)),
    Low (l i) (j+1) c → Low (m (i+1)) (j+1) w →
    Low (m i) j (a.app i c - D.d i w) → Low (l i) j c

def comparisonSpec : Prop :=
  ∀ {G : Type} [Group G] {C D : Chains G} (a : SimpleMaps.Map C D)
    {l : Levels C} {m : Levels D} {u : Weights C} {v : Weights D},
    Criteria a l m u v → SimpleMaps.torsion a 0

end IndexGeometry.TOP08.FilteredSimpleMap
