import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StableUnitary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomRing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_2

noncomputable section
namespace IndexGeometry.TOP05.BottSpaceSpec
open ThomTowerSpec ThomTowerSpec.Bott StableUnitarySpec StableGrass
open JointTopology.Bundles.Grass BundleKSpec
open scoped unitInterval

/-- A stable Grassmannian with the fixed-line inclusions of the Schubert tower. -/
structure BU where
  tower : Tower
  stages : GrassSpec.ordinaryTower.{0} ℂ tower
  zero : Plane ℂ 0 ⊤

abbrev BU.Space (B : BU) := B.tower.space
def BU.pt (B : BU) : B.Space := B.tower.inc 0 B.zero

variable {X : Type} [TopologicalSpace X] (B : BU)
def liftMap (f : C(X,B.Space)) : C(X,Target B.tower) :=
  ⟨fun x => (0,f x), continuous_const.prodMk f.continuous⟩

def Classifies (a : BundleKSpec.Group ℂ X) (f : C(X,B.Space)) :=
  Represents B.tower a (liftMap B f)

def GrassClassification : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y],
    Classification B.tower Y ∧ (∀ y : Y, Vertex y → Based B.tower y B.zero) ∧
    ∀ f : C(Y,B.Space), Realization B f
where
  Realization (D : BU) {Y : Type} [TopologicalSpace Y] (f : C(Y,D.Space)) : Prop :=
    ∃ (E : PlaneBundle ℂ Y) (s N : ℕ), ∃ j : Emb E N, Displays D.tower j s (liftMap D f)

/-- The same finite bases as the total spaces ThomLevels.Utotal r N. -/
def FiniteStages : Prop :=
  ∃ j : ∀ r N : ℕ, C(Plane ℂ r ↑N,B.Space),
    (∀ r N w, j r N w = B.tower.inc r (extendPlane le_top w)) ∧
    ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (f : C(Y,B.Space)),
      ∃ (r N : ℕ) (g : C(Y,Plane ℂ r ↑N)), (j r N).comp g = f

def CompactComparison : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (y : Y), Vertex y →
    (∀ f : Family y, ∃ g : C(Y,B.Space), g y = B.pt ∧
      ∀ a, SUIndex f.map a ↔ Classifies B a g) ∧
    (∀ g : C(Y,B.Space), g y = B.pt → ∃ f : Family y,
      ∀ a, SUIndex f.map a ↔ Classifies B a g) ∧
    ∀ (f h : Family y) (g l : C(Y,B.Space)), g y = B.pt → l y = B.pt →
      (∀ a, SUIndex f.map a ↔ Classifies B a g) →
      (∀ a, SUIndex h.map a ↔ Classifies B a l) →
      (cls f = cls h ↔ g.HomotopicRel l {y})

def Pad {k : ℕ} (a : Loops k) (b : Loops (k+1)) :=
  ∀ t, (b t).val.val = ClassicalGroups.block (a t).val 1

def Product {k : ℕ} (a b c : Loops k) :=
  ∀ t, (c t).val = (a t).val * (b t).val

structure BottMaps where
  map : ∀ k : ℕ, C(Loops k,B.Space)
  unit : ∀ k, map k (Path.refl _) = B.pt
  stable : ∀ k a b, Pad (k := k) a b → map (k+1) b = map k a
  positive : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (k : ℕ) (f : C(Y,Loops k)) a, SUIndex f a ↔ Classifies B a ((map k).comp f)

def Weak (F : BottMaps B) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (y : Y), Vertex y →
    (∀ g : C(Y,B.Space), g y = B.pt → ∃ f : Family y,
      ((F.map f.k).comp f.map).HomotopicRel g {y}) ∧
    ∀ f h : Family y, cls f = cls h ↔
      ((F.map f.k).comp f.map).HomotopicRel ((F.map h.k).comp h.map) {y}

/-- Multiplication in the based homotopy category, with product homotopies
compatible along the entire directed system, including their unit traces. -/
structure BottSystem extends BottMaps B where
  grass : GrassClassification B
  finite : FiniteStages B
  weak : Weak B toBottMaps
  sum : C(B.Space × B.Space,B.Space)
  add : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (f g : C(Y,B.Space)) a b, Classifies B a f → Classifies B b g →
      Classifies B (a+b) ⟨fun y => sum (f y,g y),sum.continuous.comp
        (f.continuous.prodMk g.continuous)⟩
  left : C(I × B.Space,B.Space)
  right : C(I × B.Space,B.Space)
  units : (∀ z, left (0,z) = sum (B.pt,z) ∧ right (0,z) = sum (z,B.pt) ∧
    left (1,z) = z ∧ right (1,z) = z) ∧ ∀ t, left (t,B.pt) = B.pt ∧ right (t,B.pt) = B.pt
  associator : C(I × B.Space × B.Space × B.Space,B.Space)
  assoc : (∀ x y z, associator (0,x,y,z) = sum (sum (x,y),z) ∧
    associator (1,x,y,z) = sum (x,sum (y,z))) ∧ ∀ t, associator (t,B.pt,B.pt,B.pt) = B.pt
  mul : ∀ k : ℕ, C(Loops k × Loops k,Loops k)
  pointwise : ∀ k a b, Product a b (mul k (a,b))
  H : ∀ k : ℕ, C(I × Loops k × Loops k,B.Space)
  product : ∀ k a b, H k (0,a,b) = sum (map k a,map k b) ∧
    H k (1,a,b) = map k (mul k (a,b))
  traces : ∀ k a t, H k (t,Path.refl _,a) = left (t,map k a) ∧
    H k (t,a,Path.refl _) = right (t,map k a)
  coherent : ∀ k a b c d, Pad (k := k) a c → Pad b d → ∀ t,
    H (k+1) (t,c,d) = H k (t,a,b)
  /-- The two composites of the product homotopy agree up to the associator.
  The first square starts at the associator. The second ends at the triple product. -/
  fill : ∀ k : ℕ, Bool → C(I × I × Loops k × Loops k × Loops k,B.Space)
  faces : ∀ k a b c t,
    fill k false (t,0,a,b,c) = associator (t,map k a,map k b,map k c) ∧
    fill k false (0,t,a,b,c) = sum (H k (t,a,b),map k c) ∧
    fill k false (1,t,a,b,c) = sum (map k a,H k (t,b,c)) ∧
    fill k false (t,1,a,b,c) = fill k true (t,0,a,b,c) ∧
    fill k true (0,t,a,b,c) = H k (t,mul k (a,b),c) ∧
    fill k true (1,t,a,b,c) = H k (t,a,mul k (b,c)) ∧
    fill k true (t,1,a,b,c) = map k (mul k (mul k (a,b),c))
  fillStable : ∀ k a b c d e f, Pad (k := k) a d → Pad b e → Pad c f → ∀ i t u,
    fill (k+1) i (t,u,d,e,f) = fill k i (t,u,a,b,c)

def Premises (P : Prop) := first → columns → loopFiber → loopLifts →
  Bott.classification → naturality → composition → P

def stagesResult := ∀ D : BU, FiniteStages D

def testMaps := Premises (∀ D : BU,
  ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (k : ℕ) (f : C(Y,Loops k)), ∃ g : C(Y,D.Space),
      (∀ a, SUIndex f a ↔ Classifies D a g) ∧
      ∀ l : C(Y,D.Space), (∀ a, SUIndex f a ↔ Classifies D a l) ↔ g.Homotopic l)

def existence := Premises (∃ D : BU, Nonempty (BottSystem D))
def compactResult := Premises (∀ D : BU, GrassClassification D ∧ CompactComparison D)
def weakResult := Premises (∀ D : BU, ∀ F : BottMaps D, Weak D F)
def grassExists := Nonempty BU
def BUType := BundleSpec.signature BU
def systemType := BundleSpec.signature BottSystem

/-- Values of the two structure aliases in the implementation. -/
def BUValue := BU
def systemValue := BottSystem

/-- Adding the first coordinate in the universal complex Thom tower preserves
the image of a tautological base plane in BU. -/
def lineCompatibility : Prop :=
  ∀ (D : BU) {r N : ℕ} (a : ThomLevels.Frame ℂ r N)
    (b : ThomLevels.Frame ℂ (r+1) (N+1)), ThomLevels.addsLine a b →
    D.tower.inc (r+1) (extendPlane le_top (spanMap b)) =
      D.tower.inc r (extendPlane le_top (spanMap a))

open scoped ContinuousMap

/-- Multiplication and its comparison homotopy on the compactly generated
product of loop spaces, with the given restrictions at all finite ranks. -/
def LoopProduct {D : BU} (T : BottSystem D) {X : Type} [TopologicalSpace X]
    (L : X → D.Space) (j : ∀ k, Loops k → X) : Prop :=
  letI : TopologicalSpace (X × X) := TopologicalSpace.compactlyGenerated.{0} (X × X)
  ∃ (m : C(X × X,X)) (H : C(I × X × X,D.Space)),
    (∀ k a b, m (j k a,j k b) = j k (T.mul k (a,b))) ∧
    (∀ k t a b, H (t,j k a,j k b) = T.H k (t,a,b)) ∧
    ∀ x y, H (0,x,y) = T.sum (L x,L y) ∧ H (1,x,y) = L (m (x,y))

/-- The stable group is the Hausdorff union of SU(k) with the final topology.
Its loop space has the compactly generated compact-open topology. The same
comparison restricts to the prescribed maps in every rank. -/
def LoopComparison {D : BU} (F : BottSystem D) : Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S) (e : S) (i : ∀ k, G k → S),
    T2Space S ∧ (∀ k, Topology.IsEmbedding (i k)) ∧
    (∀ x, ∃ k, x ∈ Set.range (i k)) ∧
    (∀ A : Set S, IsClosed A ↔ ∀ k, IsClosed (i k ⁻¹' A)) ∧
    (∀ k, i k (base k) = e) ∧
    (∀ k (a : G k), ∃ b : G (k+1), b.val.val = ClassicalGroups.block a.val 1 ∧
      i (k+1) b = i k a) ∧
    (letI : TopologicalSpace (Path e e) := TopologicalSpace.compactlyGenerated.{0} (Path e e)
     ∃ (E : Path e e ≃ₕ D.Space) (j : ∀ k, C(Loops k,Path e e)),
       (∀ k a t, j k a t = i k (a t)) ∧ (∀ k a, E (j k a) = F.map k a) ∧
       LoopProduct F E (fun k => j k) ∧
       E (Path.refl e) = D.pt ∧ E.invFun D.pt = Path.refl e ∧
       (E.invFun.comp E.toFun).HomotopicRel (.id _) {Path.refl e} ∧
       (E.toFun.comp E.invFun).HomotopicRel (.id _) {D.pt})

def stableRealization := Premises (∀ D : BU, ∃ T : BottSystem D, LoopComparison T)
end IndexGeometry.TOP05.BottSpaceSpec
