import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DualCells
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PD
import Mathlib.Topology.Homotopy.Equiv

noncomputable section
namespace IndexGeometry.TOP08.ThickCap
open Classical LocalSpec DualCells Structures ContinuousMap P202Specs.SingularChains
universe v
variable {N X : Type} [TopologicalSpace N] [TopologicalSpace X] {n k j q p : ℕ}

abbrev integers (N : Type) [TopologicalSpace N] : System.{0,0} N where
  F _ := ℤ
  ab _ := inferInstance
  transport _ := AddEquiv.refl _
  refl _ _ := rfl
  comp _ _ _ := rfl

abbrev mapped (f : C(N,X)) (s : S N n) : S X n :=
  (simplexEquiv (TopCat.of X) n).symm (f.comp (eval s))

def integralImage (f : C(N,X)) (e : k+n=j) (U : Co (integers N) k)
    (z : ZChain N j) : ZChain X n :=
  z.sum fun s m => Finsupp.single (mapped f (back e s)) (m * U (front e s))

def normalized (f : C(N,X)) (B : Set N) (e : k+n=j) (z : ZChain N j)
    (x : ZChain X n) (U : Co (integers N) k) :=
  cocycle (integers N) B U ∧ relZero ∅ (integralImage f e U z - x)

/-- Front cap followed by pushforward. The coefficient at vertex zero
travels to vertex k inside the parameter simplex before projection. -/
def project (f : C(N,X)) (L : System.{0,v} X) (e : k+q=j) (U : Co (integers N) k) :
    Cn (pull f L) j →ₗ[ℤ] Cn L q :=
  DirectSum.toModule ℤ _ _ fun s =>
    (U (front e s) : ℤ) • ((incl L (mapped f (back e s))).comp
      (move (pull f L) s (base j)
        ((SimplexCategory.toTop₀.map
          (P202Specs.AlexanderWhitney.intervalInclusion k q j e.le)).hom
            (base q))).toAddMonoidHom.toIntLinearMap)

def shiftedIso (f : C(N,X)) (B : Set N) (U : Co (integers N) k)
    (L : System.{0,v} X) :=
  (∀ j q (e : k+q=j),
    (∀ y : Cn (pull f L) j, cycle (pull f L) B y →
      cycle L ∅ (project f L e U y) ∧
        (bounds L ∅ (project f L e U y) ↔ bounds (pull f L) B y)) ∧
    ∀ t : Cn L q, cycle L ∅ t → ∃ y : Cn (pull f L) j,
      cycle (pull f L) B y ∧ bounds L ∅ (t - project f L e U y)) ∧
  ∀ j < k, ∀ y : Cn (pull f L) j, cycle (pull f L) B y → bounds (pull f L) B y

/-- Any compact triangulated oriented PL thickening with its fundamental
cycle. The base need only have the stated duality. For the cover take
free abelian groups on paths from b modulo endpoint-fixed homotopy,
pulled back along r on the entire pair. -/
def statement : Prop :=
  ∀ (M : PLManifold) [CompactSpace M] {V : Type} (K : Structures.Complex V),
  K.faces.Finite → ∀ h : Triangulation K M, PLTriangulation (patches M.data.atlas) K h →
  ∀ z : ZChain M M.dim, fundamental (bd M) z →
  ∀ (X : Type) [TopologicalSpace X] (r : HomotopyEquiv M X)
    (n k : ℕ) (e : k+n=M.dim) (x : PDSpec.cycles (X := TopCat.of X) ∅ n),
    PDSpec.orientedSpace.{0,v} (TopCat.of X) n (PDSpec.cls x) →
    PDSpec.orientedSpace.{0,0} (TopCat.of X) n (PDSpec.cls x) →
    (∃ U, normalized r.toFun (bd M) e z x.val U) ∧
    ∀ U, normalized r.toFun (bd M) e z x.val U →
      (∀ U', normalized r.toFun (bd M) e z x.val U' →
        exactCo (integers M) (bd M) (U'-U)) ∧
      (∀ L : System.{0,v} X, shiftedIso r.toFun (bd M) U L) ∧
      ∀ b : X, shiftedIso r.toFun (bd M) U (regular b)


/-- The sign compensates for swapping the two front factors. -/
def signedPull (f : C(N,X)) (L : System.{0,v} X) (k : ℕ) (a : Co L p) :
    Co (pull f L) p := fun s => (-1 : ℤ)^(k*p) • a (mapped f s)

def pullComparison : Prop :=
  ∀ {N X : Type} [TopologicalSpace N] [TopologicalSpace X] (r : HomotopyEquiv N X)
    (L : System.{0,v} X) (k p : ℕ),
    (∀ a : Co L p, cocycle L ∅ a →
      cocycle (pull r.toFun L) ∅ (signedPull r.toFun L k a) ∧
      (exactCo (pull r.toFun L) ∅ (signedPull r.toFun L k a) ↔ exactCo L ∅ a)) ∧
    ∀ b : Co (pull r.toFun L) p, cocycle (pull r.toFun L) ∅ b →
      ∃ a : Co L p, cocycle L ∅ a ∧
        exactCo (pull r.toFun L) ∅ (b - signedPull r.toFun L k a)

def capComparison : Prop :=
  ∀ {N X : Type} [TopologicalSpace N] [TopologicalSpace X] (f : C(N,X))
    (L : System.{0,v} X) (B : Set N) {m n k p j q : ℕ}
    (e : k+n=m) (u : k+q=j) (v : p+j=m) (w : p+q=n)
    (z : ZChain N m) (x : ZChain X n) (U : Co (integers N) k),
    relCycle B z → normalized f B e z x U → ∀ a : Co L p, cocycle L ∅ a →
    bounds L ∅ (project f L u U (cap (pull f L) v (signedPull f L k a) z) - cap L w a x)

def projectDescent : Prop :=
  ∀ {N X : Type} [TopologicalSpace N] [TopologicalSpace X] (f : C(N,X))
    (L : System.{0,v} X) (B : Set N) {k j q : ℕ} (e : k+q=j)
    (U : Co (integers N) k), cocycle (integers N) B U →
    ∀ y : Cn (pull f L) j,
      (cycle (pull f L) B y → cycle L ∅ (project f L e U y)) ∧
      (bounds (pull f L) B y → bounds L ∅ (project f L e U y))

def normalization : Prop :=
  ∀ {N X : Type} [TopologicalSpace N] [TopologicalSpace X] (r : HomotopyEquiv N X)
    (B : Set N) {m n k : ℕ} (e : k+n=m) (z : ZChain N m)
    (x : PDSpec.cycles (X := TopCat.of X) ∅ n), duality (integers N) B ∅ z →
    (∃ U, normalized r.toFun B e z x.val U) ∧
    ∀ U, normalized r.toFun B e z x.val U →
      ∀ U', normalized r.toFun B e z x.val U' → exactCo (integers N) B (U'-U)

end IndexGeometry.TOP08.ThickCap
