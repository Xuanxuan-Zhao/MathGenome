import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LocalCoefficients
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

noncomputable section
namespace IndexGeometry.TOP08.PDSpec
open LocalSpec P202Specs.Topology P202Specs.SingularChains P202Specs.AlexanderWhitney
open CategoryTheory
open scoped Simplicial Classical
universe u v
variable {X : TopCat.{u}} {n : ℕ}

abbrev point (s : Simplex X n) : X := simplexEquiv X n s (.single 0)

abbrev restrictFace {k : ℕ} (s : Simplex X n) (i : ⦋k⦌ ⟶ ⦋n⦌) : Simplex X k :=
  (TopCat.toSSet.obj X).map i.op s

/-- Transport from vertex zero into a face along a path inside the parameter simplex. -/
def intoFace {k : ℕ} (s : Simplex X n) (i : ⦋k⦌ ⟶ ⦋n⦌) :
    Path.Homotopic.Quotient (point s) (point (restrictFace s i)) :=
  (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath
    (Convexity.StdSimplex.single (0 : Fin (n+1)))
    ((SimplexCategory.toTop₀.map i).hom (.single 0)))).map (simplexEquiv X n s)

variable (L : System.{u,v} X)
abbrev Cn (n : ℕ) := FibreChains L (@point X n)
abbrev Co (n : ℕ) := ∀ s : Simplex X n, L.F (point s)

def d (n : ℕ) : Cn L (n+1) →ₗ[ℤ] Cn L n :=
  DirectSum.toModule ℤ _ _ fun s =>
    ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
      (insertCoeff L (@point X n) (face i s)).comp
        (L.transport (intoFace s (SimplexCategory.δ i))).toAddMonoidHom.toIntLinearMap

def delta (n : ℕ) (a : Co L n) : Co L (n+1) := fun s =>
  ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
    (L.transport (intoFace s (SimplexCategory.δ i))).symm (a (face i s))

def cap {p q : ℕ} (e : p+q=n) (a : Co L p) : Chains ℤ X n →ₗ[ℤ] Cn L q :=
  Finsupp.llift (Cn L q) ℤ ℤ _ fun s =>
    insertCoeff L (@point X q) (interval s p q e.le)
      (L.transport (intoFace s (intervalInclusion p q n e.le))
        ((L.transport (intoFace s (intervalInclusion 0 p n (by omega)))).symm
          (a (interval s 0 p (by omega)))))

def inside (A : Set X) (s : Simplex X n) : Prop :=
  ∀ x, simplexEquiv X n s x ∈ A

def supported (A : Set X) (c : Cn L n) : Prop :=
  ∀ s, ¬ inside A s → c s = 0

def vanishes (A : Set X) (a : Co L n) : Prop :=
  ∀ s, inside A s → a s = 0

def cycle (A : Set X) (k : ℕ) (c : Cn L k) : Prop := match k, c with
  | 0, _ => True
  | k+1, c => supported L A (d L k c)

def bounds (A : Set X) (c : Cn L n) : Prop :=
  ∃ b : Cn L (n+1), supported L A (c - d L n b)

def cobounds (A : Set X) (k : ℕ) (a : Co L k) : Prop := match k, a with
  | 0, a => a = 0
  | k+1, a => ∃ b : Co L k, vanishes L A b ∧ delta L k b = a

def cocycle (A : Set X) (a : Co L n) : Prop := vanishes L A a ∧ delta L n a = 0

/-- Bijectivity on classes, expanded on representatives. Degrees outside [0,n]
are included by requiring vanishing opposite the zero groups. -/
def capDuality (A B : Set X) (z : Chains ℤ X n) : Prop :=
  (∀ p q (e : p+q=n),
    (∀ a : Co L p, cocycle L A a →
      cycle L B q (cap L e a z) ∧ (bounds L B (cap L e a z) ↔ cobounds L A p a)) ∧
    (∀ c : Cn L q, cycle L B q c →
      ∃ a : Co L p, cocycle L A a ∧ bounds L B (c - cap L e a z))) ∧
  ∀ k, n < k → (∀ a : Co L k, cocycle L A a → cobounds L A k a) ∧
    (∀ c : Cn L k, cycle L B k c → bounds L B c)

def cycles (A : Set X) (k : ℕ) : Submodule ℤ (Chains ℤ X k) := match k with
  | 0 => ⊤
  | k+1 => LinearMap.ker ((Singular.π X A k).comp (boundary ℤ ℤ X k))

def nullCycles (A : Set X) (k : ℕ) : Submodule ℤ (cycles A k) :=
  (LinearMap.range (Singular.diff X A k)).comap
    ((Singular.π X A k).comp (cycles A k).subtype)

abbrev H (A : Set X) (k : ℕ) := (cycles A k) ⧸ nullCycles A k
abbrev cls {A : Set X} (z : cycles A n) : H A n := (nullCycles A n).mkQ z

open P202.Cellular

abbrev Absolute (X : TopCat.{u}) (n : ℕ) := H (X := X) ∅ n

def bothCaps (A : Set X) (z : H A n) : Prop :=
  ∀ c : cycles A n, cls c = z → ∀ F : System.{u,v} X,
    capDuality F A ∅ c.val ∧ capDuality F ∅ A c.val

def orientedSpace (X : TopCat.{u}) (n : ℕ) (z : Absolute X n) : Prop :=
  bothCaps.{u,v} (X := X) ∅ z

abbrev inclusion (A : Set X) : TopCat.of A ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The connecting map is computed by taking the ordinary boundary of a lift. -/
def inducedBoundary (A : Set X) (z : H A (n+1)) (w : Absolute (TopCat.of A) n) : Prop :=
  ∃ (c : cycles A (n+1)) (b : cycles (X := TopCat.of A) ∅ n),
    cls c = z ∧ cls b = w ∧
      boundary ℤ ℤ X n c.val = ((chainMap ℤ ℤ (inclusion A)).f n).hom b.val

def boundaryOrientation (A : Set X) (k : ℕ) (z : H A k) : Prop :=
  match k, z with
  | 0, _ => A = ∅
  | m+1, c => ∃ w : Absolute (TopCat.of A) m,
      inducedBoundary A c w ∧ orientedSpace.{u,v} (TopCat.of A) m w

def orientedPair (A : Set X) (n : ℕ) (z : H A n) : Prop :=
  bothCaps.{u,v} A z ∧ boundaryOrientation.{u,v} A n z

def finiteComplex (X : TopCat.{u}) [CWStructure X] (n : ℕ) (z : Absolute X n) : Prop :=
  Finite (Σ k, Cell X k) ∧ orientedSpace.{u,v} X n z

def finitePair [CWStructure X] (A : Subcomplex X) (n : ℕ) (z : H A.carrier n) : Prop :=
  Finite (Σ k, Cell X k) ∧ orientedPair.{u,v} A.carrier n z

variable {Y : TopCat.{u}}

/-- Equality after pushforward, with the target cycle chosen as the image.
The input classes carry the orientations, including all source components. -/
def pairDegreeOne {A : Set X} {B : Set Y} (f : X ⟶ Y) (z : H A n) (w : H B n) : Prop :=
  Set.MapsTo f A B ∧ ∃ (c : cycles A n) (b : cycles B n),
    cls c = z ∧ cls b = w ∧ ((chainMap ℤ ℤ f).f n).hom c.val = b.val

def degreeOne (f : X ⟶ Y) (z : Absolute X n) (w : Absolute Y n) : Prop :=
  pairDegreeOne (A := ∅) (B := ∅) f z w

/-- Integer specialization of front cap in the ordinary singular basis. -/
def integerCap (p q : ℕ) (a : P202Specs.CupProduct.Cochain ℤ X p) :
    Chains ℤ X (p+q) →ₗ[ℤ] Chains ℤ X q :=
  Finsupp.llift (Chains ℤ X q) ℤ ℤ _ fun s =>
    Finsupp.single (interval s p q le_rfl)
      (a (Finsupp.single (interval s 0 p (by omega)) 1))

/-- Graph of (x,y) ↦ ⟨PD⁻¹ x,y⟩. The same formula on integral classes
is used before passage to the free quotient in 4.3. -/
def middleValue (z : Absolute X (n+n)) (x y : Absolute X n) (r : ℤ) : Prop :=
  ∃ (c : cycles (X := X) ∅ (n+n)) (a : P202Specs.CupProduct.Cochain ℤ X n)
    (b t : cycles (X := X) ∅ n),
    cls c = z ∧ P202Specs.CupProduct.delta ℤ X n a = 0 ∧
    integerCap n n a c.val = b.val ∧ cls b = x ∧ cls t = y ∧ a t.val = r

def middleIntersection (z : Absolute X (n+n)) (_hz : orientedSpace.{u,v} X (n+n) z)
    (x y : Absolute X n) : ℤ :=
  Classical.epsilon (middleValue z x y)

abbrev capDualityType := {X : TopCat.{u}} → {n : ℕ} → System.{u,v} X →
  Set X → Set X → Chains ℤ X n → Prop
abbrev bothCapsType := {X : TopCat.{u}} → {n : ℕ} → (A : Set X) → H A n → Prop
abbrev orientedSpaceType := (X : TopCat.{u}) → (n : ℕ) → Absolute X n → Prop
abbrev inducedBoundaryType := {X : TopCat.{u}} → {n : ℕ} → (A : Set X) →
  H A (n+1) → Absolute (TopCat.of A) n → Prop
abbrev orientedPairType := {X : TopCat.{u}} → (A : Set X) → (n : ℕ) → H A n → Prop
abbrev finiteComplexType := (X : TopCat.{u}) → [CWStructure X] → (n : ℕ) → Absolute X n → Prop
abbrev finitePairType := {X : TopCat.{u}} → [CWStructure X] → (A : Subcomplex X) →
  (n : ℕ) → H A.carrier n → Prop
abbrev pairDegreeOneType := {X : TopCat.{u}} → {n : ℕ} → {Y : TopCat.{u}} →
  {A : Set X} → {B : Set Y} → (X ⟶ Y) → H A n → H B n → Prop
abbrev degreeOneType := {X : TopCat.{u}} → {n : ℕ} → {Y : TopCat.{u}} →
  (X ⟶ Y) → Absolute X n → Absolute Y n → Prop
abbrev middleValueType := {X : TopCat.{u}} → {n : ℕ} →
  Absolute X (n+n) → Absolute X n → Absolute X n → ℤ → Prop
abbrev middleIntersectionType := {X : TopCat.{u}} → {n : ℕ} → (z : Absolute X (n+n)) →
  orientedSpace.{u,v} X (n+n) z → Absolute X n → Absolute X n → ℤ

end IndexGeometry.TOP08.PDSpec
