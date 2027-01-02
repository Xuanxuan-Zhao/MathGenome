import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CentralLocalization
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CWReplacement_LoopTelescope

noncomputable section
open JointGeometry.CWReplacement.Specs
open JointGeometry.StableModels.Specs (suspensionSpectrumExtension)
open CategoryTheory JointGeometry.Spectra.Specs
open JointGeometry.CWReplacement.LoopTelescopeModel (loopMap)
namespace IndexGeometry.TOP05.PeriodicSpec
open CentralSpec.Periodic ConnectiveSpec OrthogonalSpec BundleKSpec TriangleSpec
open ConnectedLiftSpec (post)
set_option maxHeartbeats 800000

abbrev zeroModel (E : Seq.{0}) := loops (E.obj.stage 1)
abbrev onZero {E F : Seq.{0}} (f : E ⟶ F) := loopMap (f.hom.level 1)

variable {K : Connective} (U : Inversion K)

/-- Compare the positive loop model of ku to the derived zeroth space of
the localization by the actual evaluation and localization morphisms. -/
structure Bridge where
  Q : Seq.{0} ⥤ Seq.{0}
  η : 𝟭 _ ⟶ Q
  omega : ∀ E, Sequential.isOmegaSpectrum (Q.obj E)
  stable : ∀ E, Sequential.stableEquivalences (η.app E)
  h : K.Y ⟶ spectrum K.a K.v
  eval : Evaluation K h
  first : P202Specs.Topology.IsWeakHomotopyEquivalence (onZero (η.app (spectrum K.a K.v))).hom
  back : P202Specs.Topology.IsWeakHomotopyEquivalence (onZero (Q.map h)).hom
  forward : P202Specs.Topology.IsWeakHomotopyEquivalence (onZero (Q.map U.j)).hom

variable {U} (B : Bridge U)
abbrev target := zeroModel (B.Q.obj U.Z)

/-- A finite based CW space models a pair by its quotient, with a
disjoint point for the empty subspace. -/
abbrev FiniteBased (X : BasedSpace.{0}) := CompactSpace X ∧ Nonempty (Spaces.basedCells X)

def Identifies (X : BasedSpace.{0}) (e : reduced ℂ X ≃ Spaces.Classes X (target B)) : Prop :=
  (∀ a (g : BasedMap X D), K.B X a.val g.hom →
    ∀ b : Spaces.Classes X (zeroModel (B.Q.obj K.Y)),
      post (onZero (B.Q.map B.h)) X b =
        post (onZero (B.η.app (spectrum K.a K.v))) X ⟦g⟧ →
      e a = post (onZero (B.Q.map U.j)) X b) ∧
  ∀ a b (g k l : BasedMap X (target B)), e a = ⟦g⟧ → e b = ⟦k⟧ →
    (∀ x, asPath (l x) = (asPath (g x)).trans (asPath (k x))) → e (a+b) = ⟦l⟧

/-- Stable realization of the loop classes. -/
def Stable (X : BasedSpace.{0}) : Prop :=
  ∃ hx : IsCGWH X, ∃ e : Spaces.Classes X (target B) ≃
      (L.obj (Sequential.suspensionSpectrumOf ⟨X,hx⟩) ⟶ L.obj U.Z),
    ∀ g : BasedMap X ((B.Q.obj U.Z).obj.stage 0),
      e (post (adjoint ((B.Q.obj U.Z).obj.structureMap 0)) X ⟦g⟧) ≫ L.map (B.η.app U.Z) =
        L.map ⟨suspensionSpectrumExtension g⟩

/-- Take any nonpositive representative q-2j of the requested degree.
The standard reducedKU choice is j = max(q,0). Products at these stages
use the external pairing and transport by the same invertible class. -/
def Degrees : Prop :=
  ∀ X : BasedSpace.{0}, FiniteBased X → ∀ (q : ℤ) (j n : ℕ), q + n = 2 * (j : ℤ) →
    let Y := suspended n X
    Stable B Y ∧ ∃ e : reduced ℂ Y ≃ Spaces.Classes Y (target B), Identifies B Y e

/-- Comparison with the ordinary integer-indexed represented groups,
including the passage from degree q to the suspended degree-zero model. -/
def Regrading [Preadditive CentralSpec.Periodic.Cat] (Z : Seq.{0}) : Prop :=
  ∀ (X : BasedSpace.{0}) (hx : IsCGWH X) (q : ℤ) (j n : ℕ), q + n = 2 * (j : ℤ) →
    ∃ hy : IsCGWH (suspended n X), Nonempty (
      (L.obj (Sequential.suspensionSpectrumOf ⟨X,hx⟩) ⟶ L.obj (convenientShift q Z)) ≃+
      (L.obj (Sequential.suspensionSpectrumOf ⟨suspended n X,hy⟩) ⟶ L.obj Z))

/-- The suspension model carries the actual preadditive group law of
stable maps into the degree shift of the localized spectrum. -/
def Groups [Preadditive CentralSpec.Periodic.Cat] (Z : Seq.{0}) : Prop :=
  ∀ (X : BasedSpace.{0}), FiniteBased X → ∀ (q : ℤ) (j n : ℕ), q + n = 2 * (j : ℤ) →
    ∃ hx : IsCGWH X, Nonempty (reduced ℂ (suspended n X) ≃+
      (L.obj (Sequential.suspensionSpectrumOf ⟨X,hx⟩) ⟶ L.obj (convenientShift q Z)))

def result : Prop :=
  ∃ p : Preadditive CentralSpec.Periodic.Cat, letI := p
    ∃ (K : Connective) (U : Inversion K) (cl : Classes) (P : Period)
      (y : StageCube K.Y 2 2) (f : Fourth.obj K.Y ⟶ Second.obj K.Y)
      (a : L.obj K.Y ⟶ P.R.functor.obj (L.obj K.Y))
      (F : Idx ⥤ CentralSpec.Periodic.Cat) (w : ∀ i, F.obj i ⟶ L.obj U.Z) (B : Bridge U)
      (t : Products.Binary.{0}),
      Canonical cl ∧ Bott (K := K) P cl y f a ∧ U.f = K.b ∧ Laurent U cl 1 ∧
      CentralSpec.Periodic.Comparison P U cl 1 y f a F w ∧
      Products.TensorRing t ∧ External K.a K.v K.m.toPairing K.B t ∧
      BottProductSpec.reducedFormula t ∧ Degrees B ∧ Regrading U.Z ∧ Groups U.Z ∧
      ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [P202.Cellular.CWStructure X]
        (A : P202.Cellular.Subcomplex X) (h : IsClosed A.carrier), FiniteBased (pairSpace A.carrier h)

open scoped unitInterval
open BottSpec (S2 beta)
open CofiberSpec (cls)

def tower (X : BasedSpace.{0}) : ℕ → BasedSpace.{0}
  | 0 => X
  | n+1 => suspension (tower X n)

def upMap {X Y : BasedSpace.{0}} (g : BasedMap X Y) :
    ∀ n, BasedMap (tower X n) (tower Y n)
  | 0 => g
  | n+1 => suspMap (upMap g n)

def Pull {X Y : BasedSpace.{0}} (g : BasedMap X Y) (b : reduced ℂ Y) (a : reduced ℂ X) :=
  ∃ p : BundleKSpec.Group ℂ Y →+ BundleKSpec.Group ℂ X,
    (∀ E, p (ofBundle E) = ofBundle (E.pullback g.hom)) ∧ p b.val = a.val

abbrev twice (X : BasedSpace.{0}) := suspension (suspension X)
abbrev Step := ∀ X : BasedSpace.{0}, FiniteBased X → reduced ℂ X ≃+ reduced ℂ (twice X)

/-- The two outer intervals use precisely the chart fixing the sign of K.b. -/
def Normal (t : Products.Binary.{0}) (d : Step) : Prop :=
  ∀ X (h : FiniteBased X), letI := h.1
    ∀ [T2Space X], ∃ c : C(X × S2,twice X),
      (∀ x s u, c (x,square s u) = suspMk _ s (suspMk X u x)) ∧
      ∀ p r (w : BundleKSpec.Group ℂ (twice X) →+ K0 (X × S2)),
        BundleGroup.Pulls ContinuousMap.fst p → BundleGroup.Pulls ContinuousMap.snd r →
        (∀ E, w (ofBundle E) = ofBundle (E.pullback c)) →
        ∀ a, w (d X h a).val = t _ (p a.val) (r beta)

abbrev Free (X : BasedSpace.{0}) (h : IsCGWH X) := Sequential.suspensionSpectrumOf ⟨X,h⟩
abbrev Maps (Z : Seq.{0}) (X : BasedSpace.{0}) (h : IsCGWH X) (q : ℤ) :=
  L.obj (Free X h) ⟶ L.obj (convenientShift q Z)

variable [Preadditive CentralSpec.Periodic.Cat]

abbrev Family (Z : Seq.{0}) := ∀ (q : ℤ) (j n : ℕ), q + n = 2 * (j : ℤ) →
  ∀ X : BasedSpace.{0}, FiniteBased X → ∀ h : IsCGWH X, reduced ℂ (tower X n) ≃+ Maps Z X h q

def Natural {Z : Seq.{0}} (R : Family Z) : Prop :=
  ∀ q j n e X Y hx hy cx cy (g : BasedMap X Y) b a, Pull (upMap g n) b a →
    R q j n e X hx cx a =
      L.map (freeMap (X := ⟨X,cx⟩) (Y := ⟨Y,cy⟩) g) ≫ R q j n e Y hy cy b

def Transition {Z : Seq.{0}} (R : Family Z) (d : Step) : Prop :=
  ∀ q j n (e : q + (n : ℕ) = 2 * ((j : ℕ) : ℤ)) X hx cx (h : FiniteBased (tower X n)) a,
    R q (j+1) (n+2) (by omega) X hx cx (d _ h a) = R q j n e X hx cx a

def Realizes (R : Family U.Z) : Prop :=
  ∀ X hx cx, ∃ e : reduced ℂ X ≃ Spaces.Classes X (target B), Identifies B X e ∧
    ∀ a (g : BasedMap X ((B.Q.obj U.Z).obj.stage 0)),
      e a = post (adjoint ((B.Q.obj U.Z).obj.structureMap 0)) X (cls g) →
      R 0 0 0 rfl X hx cx a ≫ L.map (B.η.app U.Z) = L.map ⟨suspensionSpectrumExtension g⟩

/-- Positive representatives, before and after localization. -/
def Displays {X : BasedSpace.{0}} (a : reduced ℂ X) (g : BasedMap X (zeroModel K.Y)) : Prop :=
  K.B X a.val ((onZero B.h).comp g).hom

def image (U : Inversion K) {X : BasedSpace.{0}} (g : BasedMap X (zeroModel K.Y)) :=
  (onZero U.j).comp g

/-- External product on actual representatives in levels 1 and 2 of Z.
The homotopy is relative to both axes and the boundary of the parameter square. -/
def Tensor (t : Products.Binary.{0}) : Prop :=
  ∃ p : PairingOn U.Z, OnCharts U p ∧
    (∀ X : BasedSpace.{0}, FiniteBased X → ∀ a, ∃ g : BasedMap X (zeroModel K.Y), Displays B a g) ∧
    ∀ X Y : BasedSpace.{0}, FiniteBased X → FiniteBased Y →
    ∀ [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] r w,
      BundleGroup.Pulls (ContinuousMap.fst : C(X × Y,X)) r →
      BundleGroup.Pulls (ContinuousMap.snd : C(X × Y,Y)) w →
    ∀ a b (g : BasedMap X (zeroModel K.Y)) (k : BasedMap Y (zeroModel K.Y)),
      Displays B a g → Displays B b k →
      ∃ l : C(X × Y,zeroModel K.Y),
        K.B _ (t _ (r a.val) (w b.val)) ((onZero B.h).hom.comp l) ∧
        (∀ z, z.1 = X.point ∨ z.2 = Y.point → l z = (zeroModel K.Y).point) ∧
        ∃ P Q : C((X × Y) × I × I,U.Z.obj.stage 2),
          (∀ x y s u, P ((x,y),s,u) =
            p 1 1 (asPath (image U g x) s) (asPath (image U k y) u)) ∧
          (∀ z s u, Q (z,s,u) = U.Z.obj.structureMap 1
            (suspMk _ s (asPath (onZero U.j (l z)) u))) ∧
          P.HomotopicRel Q {z | (z.1.1 = X.point ∨ z.1.2 = Y.point) ∨
            z.2.1 = 0 ∨ z.2.1 = 1 ∨ z.2.2 = 0 ∨ z.2.2 = 1}

/-- Regrade a represented class at any nonpositive stage. The same
regrading sends the positive representatives used by Tensor to their
actual suspension-spectrum extensions, via the unit of spectrification. -/
def AtStages (R : Family U.Z) : Prop :=
  ∀ q j n e X hx cx, ∃ cy : IsCGWH (tower X n),
    ∃ s : Maps U.Z X cx q ≃+ Maps U.Z (tower X n) cy 0,
      ∃ hy : FiniteBased (tower X n),
        (∀ a, s (R q j n e X hx cx a) = R 0 0 0 rfl _ hy cy a) ∧
        ∀ a (g : BasedMap (tower X n) (zeroModel K.Y)), Displays B a g →
          ∃ k : BasedMap (tower X n) ((B.Q.obj U.Z).obj.stage 0),
            post (adjoint ((B.Q.obj U.Z).obj.structureMap 0)) _ (cls k) =
              post (onZero (B.η.app U.Z)) _ (cls (image U g)) ∧
            s (R q j n e X hx cx a) ≫ L.map (B.η.app U.Z) = L.map ⟨suspensionSpectrumExtension k⟩

def compatible : Prop :=
  ∃ p : Preadditive CentralSpec.Periodic.Cat, letI := p
    ∃ (K : Connective) (U : Inversion K) (cl : Classes) (P : Period)
      (y : StageCube K.Y 2 2) (f : Fourth.obj K.Y ⟶ Second.obj K.Y)
      (a : L.obj K.Y ⟶ P.R.functor.obj (L.obj K.Y))
      (F : Idx ⥤ CentralSpec.Periodic.Cat) (w : ∀ i, F.obj i ⟶ L.obj U.Z) (B : Bridge U)
      (t : Products.Binary.{0}),
      Canonical cl ∧ Bott (K := K) P cl y f a ∧ U.f = K.b ∧ Laurent U cl 1 ∧
      CentralSpec.Periodic.Comparison P U cl 1 y f a F w ∧
      Products.TensorRing t ∧ External K.a K.v K.m.toPairing K.B t ∧
      BottProductSpec.reducedFormula t ∧
      (∃ (R : Family U.Z) (d : Step), Natural R ∧ Transition R d ∧ Realizes B R ∧
        AtStages B R ∧ Normal t d ∧ Tensor B t) ∧
      (∀ X n, tower X n = suspended n X) ∧ Degrees B ∧ Regrading U.Z ∧ Groups U.Z ∧
      ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [P202.Cellular.CWStructure X]
        (A : P202.Cellular.Subcomplex X) (h : IsClosed A.carrier), FiniteBased (pairSpace A.carrier h)
end IndexGeometry.TOP05.PeriodicSpec
