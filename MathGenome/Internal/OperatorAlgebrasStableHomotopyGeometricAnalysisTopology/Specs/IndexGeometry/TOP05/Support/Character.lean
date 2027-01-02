import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_6
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Chern

noncomputable section
open JointTopology Characteristic ProjectiveFormula P202Specs.CupProduct
open JointGeometry.Spectra.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.CharacterSpec
open ChernSpec Products ProductSpec PeriodicSpec PeriodicTheory BundleKSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

abbrev Q (X : Type) [TopologicalSpace X] := HStar ℚ (TopCat.of X)
abbrev FinCW (X : Type) [TopologicalSpace X] :=
  CompactSpace X ∧ T2Space X ∧ Nonempty (P202.Cellular.CWStructure X)

def pb (ν : QRing) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (x : Q Y) : Q X := ν.pullback (TopCat.ofHom f) x

def times (ν : QRing) {X : Type} [TopologicalSpace X] (a b : Q X) : Q X :=
  letI := (ν.ring (TopCat.of X)).gradedRing
  a * b

/-- In total degree q, coordinate n has Laurent exponent (n-q)/2.
The direct sum has finite support and ordinary negative groups vanish. -/
def Range (ν : QRing) (X : B) (q : ℤ) (a : Q X) : Prop :=
  pb ν (ContinuousMap.const Unit X.point) a = 0 ∧
  ∀ n, ¬ Valid q n → a n = 0

def Change (_ν : QRing) {X : Type} [TopologicalSpace X]
    (a : HStar ℤ (TopCat.of X)) (b : Q X) : Prop :=
  ∀ n f, Rep (a n) f → Rep (b n) (fun s => (f s : ℚ))

abbrev Absolute := ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
  Nonempty (P202.Cellular.CWStructure X) → K0 X →+ Q X

/-- Test every rank stratum on every splitting pullback, degree by degree,
so the test space need not be finite dimensional. -/
def Roots (μ : ZRing) (ν : QRing) (a : Absolute) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] h
    (E : PlaneBundle ℂ X) i {Y : Type} [TopologicalSpace Y]
    (p : C(Y,Level E.rank i)) L, LineSplitting ((E.part i).pullback p) L →
    letI := (ν.ring (TopCat.of Y)).gradedRing
    letI := (ν.ring (TopCat.of Y)).algebra
    ∃ x : Fin ((E.part i).pullback p).rank → Q Y,
      (∀ j, Change ν (root μ (L j)) (x j)) ∧
      ∀ k : ℕ, DirectSum.of (P202Specs.CupProduct.H ℚ (TopCat.of Y)) (2*k)
        (pb ν ((inclusion E.rank i).comp p) (a X h (ofBundle E)) (2*k)) =
        (k.factorial : ℚ)⁻¹ • ∑ j, (x j)^k

def AbsoluteLaws (μ : ZRing) (ν : QRing) (t : Binary.{0}) (a : Absolute) : Prop :=
  Roots μ ν a ∧
  (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] h,
    letI := (ν.ring (TopCat.of X)).gradedRing
    a X h (Products.line X) = 1 ∧
    (∀ z (n : ℕ), ¬ Even n → a X h z n = 0) ∧
    ∀ z w, a X h (t X z w) = times ν (a X h z) (a X h w)) ∧
  (∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] h k (f : C(X,Y)) r,
    BundleGroup.Pulls f r → ∀ z, a X h (r z) = pb ν f (a Y k z)) ∧
  ∃ h, Change ν (root μ BottSpec.line.dual) (a BottSpec.S2 h BottSpec.beta)

abbrev Loop := suspension S0
def Positive (u : Q Loop) : Prop :=
  ∃ v f s, u = DirectSum.of (P202Specs.CupProduct.H ℚ (TopCat.of Loop)) 1 v ∧ Rep v f ∧
    (∀ t : I, P202Specs.SingularChains.simplexEquiv (TopCat.of Loop) 1 s
      (Convexity.StdSimplex.homeomorphI.symm t) = suspMk S0 t (Sum.inl ())) ∧ f s = 1

def box (ν : QRing) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x : Q X) (y : Q Y) : Q (X × Y) :=
  times ν (pb ν ContinuousMap.fst x) (pb ν ContinuousMap.snd y)

def Suspends (ν : QRing) (u : Q Loop) (X : B) (x : Q X) (y : Q (suspension X)) : Prop :=
  ∃ f : C(Loop × X,suspension X),
    (∀ t z, f (suspMk S0 t (Sum.inl ()),z) = suspMk X t z) ∧
    (∀ z, f (Loop.point,z) = (suspension X).point) ∧ pb ν f y = box ν u x

abbrev Family := ∀ (q : ℤ) (X : B), Nice X → FiniteBased X → PeriodicTheory.H q X →+ Q X

structure Stable (ν : QRing) (a : Absolute) (u : Q Loop) (c : Chart) (p : Pulls)
    (s : Shift) (ch : Family) : Prop where
  positive : Positive u
  range : ∀ q X h k z, Range ν X q (ch q X h k z)
  zero : ∀ (X : B) (h : Nice X) k, letI : CompactSpace X := h.1; letI : T2Space X := h.2
    ∀ l z, ch 0 X h k z = a X l z.val
  natural : ∀ q {X Y} h k l m (f : BasedMap X Y) z,
    ch q X h l (p q h k f z) = pb ν f.hom (ch q Y k m z)
  period : ∀ q X h k n v w z,
    ch (q-2) X h k (c X h (q-2) n w z) = ch q X h k (c X h q n v z)
  /-- Taking f to be a Puppe collapse gives the connecting map. -/
  boundary : ∀ q X h k z, ∃ l m,
    Suspends ν u X (ch q X h k z) (ch (q+1) _ l m (s q X h z)) ∧
    ∀ Y i j (f : BasedMap Y (suspension X)),
      ch (q+1) Y i j (p (q+1) i l f (s q X h z)) =
        pb ν f.hom (ch (q+1) _ l m (s q X h z))
  bott : let P := absolute Unit
    ∃ h k, ∀ z : G 0 (space P), rankAt ℂ (GluingSpec.collapse P.sub P.closed ()) z.val = 1 →
      letI := (ν.ring (TopCat.of P.space)).gradedRing
      pb ν (GluingSpec.collapse P.sub P.closed)
        (ch (-2) _ h k (c _ h (-2) 0 (by unfold Valid; decide) z)) = 1

def Multiplicative (ν : QRing) (ch : Family) (h : PairNice) (d : Internal) (e : Exterior) : Prop :=
  (∀ P k q r x y, ch (q+r) _ (h P) k (d P q r x y) =
    times ν (ch q _ (h P) k x) (ch r _ (h P) k y)) ∧
  ∀ P Q' k l m, ∃ f : C(space P × space Q',space (prod P Q')),
    (∀ x y, f (GluingSpec.collapse P.sub P.closed x,GluingSpec.collapse Q'.sub Q'.closed y) =
      GluingSpec.collapse (prod P Q').sub (prod P Q').closed (x,y)) ∧
    (∀ x, f (x,(space Q').point) = (space (prod P Q')).point) ∧
    (∀ y, f ((space P).point,y) = (space (prod P Q')).point) ∧
    ∀ q r x y, pb ν f (ch (q+r) _ (h (prod P Q')) m (e P Q' q r x y)) =
      box ν (ch q _ (h P) k x) (ch r _ (h Q') l y)

def result : Prop :=
  ∃ (μ : ZRing) (ν : QRing), ∃ t b c p s a u ch,
    TensorRing t ∧ Extension t b c p s ∧ Pairs p s ∧ Spheres b ∧ Realized t ∧ Periodic c p s ∧
    AbsoluteLaws μ ν t a ∧ Stable ν a u c p s ch ∧
    ∃ (h : PairNice) (e : Compare.{0}) (r : ProductSpec.Pull.{0}) (m : Product.{0}) (d : Internal) (w : Exterior),
      Laws m r ∧ Graded e r m t ∧ PairMaps p h e r ∧ Coefficients c h d ∧
      Multiplicative ν ch h d w ∧
      (∀ P Q' q v i j (l : Valid q i) (k : Valid v j) (o : Valid (q+v) (i+j)) x y,
        w P Q' q v (c _ (h P) q i l x) (c _ (h Q') v j k y) =
          c _ (h (prod P Q')) _ _ o (Products.ext e r m P Q' i j x y)) ∧
      ∀ P q v i j (l : Valid q i) (k : Valid v j) (o : Valid (q+v) (i+j)) x y,
        d P q v (c _ (h P) q i l x) (c _ (h P) v j k y) =
          c _ (h P) _ _ o (Products.cup e r m P i j x y)
end IndexGeometry.TOP05.CharacterSpec
