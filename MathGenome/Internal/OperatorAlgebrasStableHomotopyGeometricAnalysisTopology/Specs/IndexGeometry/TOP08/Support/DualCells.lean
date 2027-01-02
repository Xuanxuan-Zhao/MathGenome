import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LocalCoefficients
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Refine
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result1_2

noncomputable section
open Classical P202Specs.SingularChains P202Specs.AlexanderWhitney
open SmoothManifolds.ModelData
namespace IndexGeometry.TOP08.DualCells
open LocalSpec Structures
universe v
variable {X : Type} [TopologicalSpace X] {n p q : ℕ}
abbrev S (X : Type) [TopologicalSpace X] := Simplex (TopCat.of X)
abbrev D (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n+1))
abbrev base (n : ℕ) : D n := .single 0
abbrev eval (s : S X n) := simplexEquiv (TopCat.of X) n s
abbrev pt (s : S X n) : X := eval s (base n)
def move (L : System.{0,v} X) (s : S X n) (a b : D n) :=
  L.transport ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a b)).map (eval s))

variable (L : System.{0,v} X)
abbrev Cn (n : ℕ) := FibreChains L (@pt X _ n)
abbrev Co (n : ℕ) := ∀ s : S X n, L.F (pt s)
abbrev incl (s : S X n) := insertCoeff L (@pt X _ n) s
def edge (s : S X (n+1)) (i : Fin (n+2)) : L.F (pt s) ≃+ L.F (pt (face i s)) :=
  move L s (base _) (faceInclusion i (base n))

def d (n : ℕ) : Cn L (n+1) →ₗ[ℤ] Cn L n :=
  DirectSum.toModule ℤ _ _ fun s =>
    ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
      ((incl L (face i s)).comp (edge L s i).toAddMonoidHom.toIntLinearMap)

def δ (a : Co L n) : Co L (n+1) := fun s =>
  ∑ i : Fin (n+2), (-1 : ℤ)^i.val • (edge L s i).symm (a (face i s))

def inside (A : Set X) (s : S X n) := ∀ x, eval s x ∈ A
def onSet (A : Set X) (z : Cn L n) := ∀ s, ¬inside A s → z s = 0
def vanishes (A : Set X) (a : Co L n) := ∀ s, inside A s → a s = 0
def cycle (A : Set X) : ∀ {n}, Cn L n → Prop
  | 0, _ => True
  | n+1, z => onSet L A (d L n z)
def bounds (A : Set X) (z : Cn L n) := ∃ w, onSet L A (z - d L n w)
def exactCo (A : Set X) : ∀ {n}, Co L n → Prop
  | 0, a => a = 0
  | _+1, a => ∃ b, vanishes L A b ∧ δ L b = a

abbrev front (e : p+q=n) (s : S X n) := interval s 0 p (by omega)
abbrev back (e : p+q=n) (s : S X n) := interval s p q e.le
def term (e : p+q=n) (a : Co L p) (s : S X n) : Cn L q :=
  incl L (back e s) (move L s
    ((SimplexCategory.toTop₀.map (intervalInclusion 0 p n (by omega))).hom (base p))
    ((SimplexCategory.toTop₀.map (intervalInclusion p q n e.le)).hom (base q))
    (a (front e s)))
abbrev ZChain (X : Type) [TopologicalSpace X] := Chains ℤ (TopCat.of X)
def cap (e : p+q=n) (a : Co L p) (z : ZChain X n) : Cn L q :=
  z.sum fun s m => m • term L e a s

def supported (A : Set X) (z : ZChain X n) := ∀ s ∈ z.support, inside A s
def relCycle (A : Set X) : ∀ {n}, ZChain X n → Prop
  | 0, _ => True
  | n+1, z => supported A (boundary ℤ ℤ (TopCat.of X) n z)
def relZero (A : Set X) (z : ZChain X n) :=
  ∃ w, supported A (z - (show ZChain X n from boundary ℤ ℤ (TopCat.of X) n w))

/-- The class restricts to an integral basis at every interior point. -/
def fundamental (B : Set X) (z : ZChain X n) :=
  relCycle B z ∧ ∀ x ∉ B, ∀ y : ZChain X n, relCycle {x}ᶜ y →
    ∃! m : ℤ, relZero {x}ᶜ (y - m • z)

def bd (M : PLManifold) : Set M :=
  {x | ∃ c ∈ M.data.atlas, x ∈ c.source ∧ (c x).val ∉ interior (modelSet M.dim M.kind)}

variable {V : Type} {K : Structures.Complex V}
def flag (h : Triangulation K X) (s : S X n) :=
  ∃ f : Fin (n+1) → Finset V, StrictMono f ∧
    (∀ i, f i ∈ K.faces ∧ (f i).card = i.val + 1) ∧
    ∀ t v, (h.symm (eval s t)).val v =
      ∑ i, t.weights i * (if v ∈ f i then ((f i).card : ℝ)⁻¹ else 0)

def oriented (h : Triangulation K X) (z : ZChain X n) :=
  (∀ s, s ∈ z.support ↔ flag h s) ∧ ∀ s ∈ z.support, z s = 1 ∨ z s = -1

def cocycle (A : Set X) (a : Co L p) := vanishes L A a ∧ δ L a = 0

/-- Descent, reflection of zero and surjectivity, stated on representatives.
The final two clauses encode the degrees outside [0,n]. -/
def duality (A B : Set X) (z : ZChain X n) :=
  (∀ p q (e : p+q=n),
    (∀ a : Co L p, cocycle L A a →
      cycle L B (cap L e a z) ∧ (bounds L B (cap L e a z) ↔ exactCo L A a)) ∧
    (∀ y : Cn L q, cycle L B y → ∃ a : Co L p, cocycle L A a ∧
      bounds L B (y - cap L e a z))) ∧
  (∀ p > n, ∀ a : Co L p, cocycle L A a → exactCo L A a) ∧
  (∀ q > n, ∀ y : Cn L q, cycle L B y → bounds L B y)

open P202Specs.Topology SubgroupCover JointTopology.Homotopy.HCover.Spec
def lifted (b : X) (B : Set X) :=
  ∃ E : ∀ k, Cn (regular b) k ≃+ ZChain (Total b) k,
    (∀ k y, E k (d (regular b) k y) = boundary ℤ ℤ (TopCat.of (Total b)) k (E (k+1) y)) ∧
    (∀ k y, onSet (regular b) B y ↔ supported (endpoint ⊥ ⁻¹' B) (E k y)) ∧
    ∀ k (s : S X k) (a : PathClass b (pt s)), ∃ t : S (Total b) k,
      (∀ u, endpoint ⊥ (eval t u) = eval s u) ∧ pt t = mkClass ⊥ a ∧
      E k (incl (regular b) s (Finsupp.single a 1)) = Finsupp.single t 1

def statement : Prop :=
  ∀ (M : PLManifold) [CompactSpace M] {V : Type} (K : Structures.Complex V),
  K.faces.Finite → ∀ h : Triangulation K M, PLTriangulation (patches M.data.atlas) K h →
  (∀ b : M, lifted b (bd M)) ∧
  ∀ z : ZChain M M.dim, fundamental (bd M) z →
  ∃ w : ZChain M M.dim, oriented h w ∧ relCycle (bd M) w ∧ relZero (bd M) (w-z) ∧
    ∃ U : Set M, IsOpen U ∧ bd M ⊆ U ∧
    (∃ c : (↥(bd M) × ↥(Set.Ico (0 : ℝ) 1)) ≃ₜ ↥U,
      ∀ x, (c (x, ⟨0, le_rfl, zero_lt_one⟩)).val = x.val) ∧
    ∀ L : System.{0,v} M,
      (∀ k y, d L k (d L (k+1) y) = 0) ∧ (∀ k (a : Co L k), δ L (δ L a) = 0) ∧
      duality L (bd M) ∅ z ∧ duality L ∅ (bd M) z ∧
      (∀ p q (e : p+q=M.dim) (a : Co L p), vanishes L (bd M) a →
        onSet L Uᶜ (cap L e a w)) ∧
      ∀ A B : Set M, (A = bd M ∧ B = ∅ ∨ A = ∅ ∧ B = bd M) →
      (∀ p q (e : p+q=M.dim) (a : Co L p), cocycle L A a →
        bounds L B (cap L e a w - cap L e a z)) ∧
      ∀ p q (e : p+(q+1)=M.dim) (a : Co L p),
        vanishes L A a → onSet L B
          (d L q (cap L e a w) - (-1 : ℤ)^(p+1) • cap L (q := q) (by omega) (δ L a) w)

end IndexGeometry.TOP08.DualCells
