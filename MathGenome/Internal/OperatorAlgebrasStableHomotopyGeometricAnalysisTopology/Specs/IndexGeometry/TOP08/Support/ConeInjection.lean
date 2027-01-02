import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SmoothPD

noncomputable section
namespace IndexGeometry.TOP08.ConeInjectionSpec
open DualCells LocalSpec SmoothPDSpec P202.Cellular P202Specs.SingularChains
variable {X V : Type} [TopologicalSpace X] [TopologicalSpace V]

/-- Relative cohomology comparison, with uniqueness modulo relative coboundaries. -/
def uniqueLift : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] (L : System.{0,0} X) (B Q : Set X),
     IsClosed B → Q.Finite → Disjoint B Q →
    ∀ k ≥ 2, ∀ a : Co L k, cocycle L B a →
      ∃ c : Co L k, cocycle L (B ∪ Q) c ∧ exactCo L B (a-c) ∧
        ∀ t : Co L k, cocycle L (B ∪ Q) t → exactCo L B (a-t) →
          exactCo L (B ∪ Q) (c-t)

abbrev send (f : C(V,X)) (i : ℕ) : ZChain V i →ₗ[ℤ] ZChain X i := push f i

abbrev bd (X : Type) [TopologicalSpace X] (i : ℕ) : ZChain X (i+1) →ₗ[ℤ] ZChain X i :=
  boundary ℤ ℤ (TopCat.of X) i

/-- Both statements on representatives. The second says every shifted cone
cycle whose source coordinate bounds is itself a shifted cone boundary. -/
def Conclusion (f : C(V,X)) (k : ℕ) : Prop :=
  (∀ z : ZChain X (k+1), bd X k z = 0 →
    ∃ u : ZChain V (k+1), bd V k u = 0 ∧
      ∃ w : ZChain X (k+1+1), z - send f (k+1) u = bd X (k+1) w) ∧
  (∀ (y : ZChain X (k+1)) (x : ZChain V k),
    bd X k y + send f k x = 0 → (∃ u, bd V k u = x) →
    ∃ w u, -(bd X (k+1) w + send f (k+1) u) = y ∧ bd V k u = x)

/-- B is the old boundary. The relative degree identity is taken modulo B ∪ Q.
Only the target cap duality and the exterior relative cycle are needed. -/
def onCovers : Prop :=
  ∀ {X V : Type} [TopologicalSpace X] [TopologicalSpace V] [CWStructure X]
    [ConnectedSpace X] (f : C(V,X)) (b : X) (B Q : Set X) (A : Set V),
    IsClosed B → Q.Finite → Disjoint B Q → Set.MapsTo f A (B ∪ Q) →
    ∀ k ≥ 2, ∀ (z : ZChain X (2*k+1)) (v : ZChain V (2*k+1)),
      relCycle B z → relCycle A v → relZero (B ∪ Q) (send f _ v - z) →
      PDSpec.capDuality (X := TopCat.of X) (regular b) B ∅ z →
      Conclusion (Framed.liftMap b (ContinuousMap.id X) f) k
end IndexGeometry.TOP08.ConeInjectionSpec
