import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Assembly
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_5

noncomputable section
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open CategoryTheory.Limits
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.ConnectiveSpec
open OrthogonalSpec ConfigurationSpec ConvolutionSpec AssemblySpec
open StableGrass BundleKSpec

/-- Positive omega model for the derived space. -/
abbrev D := loops (level 1)
abbrev Test := ∀ (X : Type) [TopologicalSpace X], BundleKSpec.Group ℂ X → C(X,D) → Prop

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Single {E : PlaneBundle ℂ X} {N : ℕ} (j : Emb E N) (g : C(X,PowerSpec.M)) : Prop :=
  ∀ x, (PowerSpec.atLabel (X := PowerSpec.sphere 0) (g x) true : Set PowerSpec.Vec) =
    Set.range (fun v => GrassSpec.pad (j.i x v))

def label (t : I) : OnePoint (V 1) := (circle 0 t).map fun p => p.vec

open Classical in
def Chart (e : ℕ ≃ Exps 1) (h : PowerSpec.L ≃ₜ D)
    (f : PowerSpec.Assembly (PowerSpec.sphere 0)) : Prop :=
  h PowerSpec.L.point = D.point ∧
  ∀ c t x, (atLabel (asPath (h (f c)) t) x).map (coords e) =
    if label t = OnePoint.some x then PowerSpec.atLabel (X := PowerSpec.sphere 0) c true else ⊥

def Classifies (R : Test) (d : C(PowerSpec.M,D)) (X : Type)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] : Prop :=
  (∀ a, ∃ g, R X a g) ∧ (∀ g, ∃ a, R X a g) ∧
  (∀ a b g k, R X a g → R X b k → (a = b ↔ g.Homotopic k)) ∧
  (∀ a g k, R X a g → g.Homotopic k → R X a k) ∧
  (∀ (E : PlaneBundle ℂ X), (∃ N, ∃ j : Emb E N, ∃ g, Single j g) ∧
    ∀ N (j : Emb E N), (∃ g, Single j g) ∧ ∀ g, Single j g → R X (ofBundle E) (d.comp g)) ∧
  (∀ a b g k, R X a g → R X b k → ∀ l : C(X,D),
    (∀ x, asPath (l x) = (asPath (g x)).trans (asPath (k x))) → R X (a+b) l) ∧
  (∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y], FinCW Y →
    ∀ (p : C(Y,X)) q, BundleGroup.Pulls p q → ∀ a g, R X a g → R Y (q a) (g.comp p)) ∧
  ∀ x : X, Vertex x →
    (∀ a : (evaluation ℂ x).ker, ∃ g, R X a.val g ∧ g x = D.point) ∧
    (∀ a g, R X a g → g x = D.point → evaluation ℂ x a = 0) ∧
    ∀ a b g k, R X a g → R X b k → g x = D.point → k x = D.point →
      (a = b ↔ g.HomotopicRel k {x})

def Comparison (R : Test) : Prop :=
  ∃ (U : Tower) (w : JointTopology.Bundles.Grass.Plane ℂ 0 ⊤)
    (f : PowerSpec.Assembly (PowerSpec.sphere 0)) (e : ℕ ≃ Exps 1) (h : PowerSpec.L ≃ₜ D),
    GrassSpec.ordinaryTower.{0} ℂ U ∧ PowerSpec.IsAssembly f ∧ PowerSpec.Completes.{0} f ∧
    Chart e h f ∧ ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X], FinCW X →
      Classification U X ∧ (∀ x : X, Vertex x → Based U x w) ∧
      Classifies R ((⟨h,h.continuous⟩ : C(PowerSpec.L,D)).comp f.hom) X

variable (a : Action) (v : IsSpectrum (diagram a))
abbrev spectrum := restrict ⟨diagram a,v⟩
abbrev Mult := Pairing ⟨diagram a,v⟩ ⟨diagram a,v⟩ ⟨diagram a,v⟩

/-- First coordinate of V₂ is the new suspension coordinate. -/
def Pairs (m : Mult a v) (g : C(X,D)) (k : C(Y,D)) (l : C(X × Y,D))
    (B : Set (X × Y)) : Prop :=
  ∃ p q : C((X × Y) × I × I,level 2),
    (∀ x y s t, p ((x,y),s,t) = m.pair 1 1 (asPath (g x) s) (asPath (k y) t)) ∧
    (∀ z s t, q (z,s,t) = a (circle 1 s) (asPath (l z) t)) ∧
    p.HomotopicRel q {z | z.1 ∈ B ∨ z.2.1 = 0 ∨ z.2.1 = 1 ∨ z.2.2 = 0 ∨ z.2.2 = 1}

def External (m : Mult a v) (R : Test) (t : Products.Binary.{0}) : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y], FinCW X → FinCW Y →
    ∀ p q, BundleGroup.Pulls (ContinuousMap.fst : C(X × Y,X)) p →
      BundleGroup.Pulls (ContinuousMap.snd : C(X × Y,Y)) q →
    ∀ b c g k, R X b g → R Y c k →
      (∃ l, R (X × Y) (t _ (p b) (q c)) l ∧ Pairs a v m g k l ∅) ∧
      ∀ x y, Vertex x → Vertex y → g x = D.point → k y = D.point →
        ∃ l, R (X × Y) (t _ (p b) (q c)) l ∧
          (∀ z : X × Y, z.1 = x ∨ z.2 = y → l z = D.point) ∧
          Pairs a v m g k l {z | z.1 = x ∨ z.2 = y}

abbrev PiK (j : ℤ) := ↥(Sequential.stableGroup (spectrum a v) j)

/-- The canonical colimit inclusion at spectrum level 2. -/
def Stage (n : ℕ) (g : CubicalLoop (n+2) (level 2)) (z : PiK a v n) : Prop :=
  let E := (spectrum a v).obj
  let i := excessDegree n
  let r := 2 - tailStart n
  ∃ b : CubicalLoop (i+r+2) (E.stage (tailStart n+r)), HEq g b ∧
    colimit.ι (stablePiDiagram E n) r (Additive.ofMul (Quotient.mk' b)) = z

abbrev Rep (n : ℕ) := CubicalLoop (n+1) (level 1)
def Lift (n : ℕ) (g : Rep n) (z : PiK a v n) : Prop :=
  ∃ b : CubicalLoop (n+2) (level 2), Stage a v n b z ∧
    ∀ w, b w = a (circle 1 (w (Fin.last _))) (g (Fin.init w))

def square (s t : I) : BottSpec.S2 :=
  match label s, label t with
  | .some x, .some y => OnePoint.some ((x 0 : ℂ) + (y 0 : ℂ) * Complex.I)
  | _, _ => ∞

/-- Degreewise coordinates for the polynomial ring. Multiplication is
checked on every pair of representatives, with level coordinates in
reverse order because the structure maps prepend a coordinate. -/
def Polynomial (m : Mult a v) (R : Test) : Prop :=
  (∀ j : ℤ, j < 0 → Subsingleton (PiK a v j)) ∧
  ∃ c : ∀ n : ℕ, PiK a v n →+ ℤ,
    (∀ n, Function.Injective (c n) ∧ ∀ z, z ∈ Set.range (c n) ↔ Even n ∨ z = 0) ∧
    (∀ n z, ∃ g, Lift a v n g z) ∧
    (∀ n g, ∃! z, Lift a v n g z) ∧
    (∃ g : C(BottSpec.S2,D), R _ BottSpec.beta g ∧ g ∞ = D.point ∧
      ∃ (u : PiK a v 2) (b : Rep 2), Lift a v 2 b u ∧ c 2 u = 1 ∧
        ∀ w, b w = asPath (g (square (w 0) (w 1))) (w 2)) ∧
    ∀ i j g k x y, Lift a v i g x → Lift a v j k y →
      ∃ (b : CubicalLoop (i+j+2) (level 2)), ∃ z, Stage a v (i+j) b z ∧
        c (i+j) z = c i x * c j y ∧
        ∀ w : Fin (i+j) → I, ∀ s t : I,
          b (Fin.snoc (Fin.snoc w t) s) = m.pair 1 1
            (g (Fin.snoc (fun r => w (Fin.castAdd j r)) s))
            (k (Fin.snoc (fun r => w (Fin.natAdd i r)) t))

def result : Prop :=
  ∃ (a : Action) (v : IsSpectrum (diagram a)) (m : Mult a v),
    Models a ∧ (∀ i j x y, atLabel (m.pair i j x y) = productAt x y) ∧
    (∀ n, 0 < n → JointTopology.Homotopy.HPi.Spec.weakEquivalence
      (adjoint ((spectrum a v).obj.structureMap n)).hom) ∧
    ∃ R t, Products.TensorRing t ∧ Comparison R ∧ External a v m R t ∧ Polynomial a v m R
end IndexGeometry.TOP05.ConnectiveSpec
