import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PageProducts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.IncidenceBoundary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SpaceBridge

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs P202.Cellular
open scoped unitInterval
universe u
namespace IndexGeometry.TOP05.Multiplicative
open Cohomology Couples IncidenceSpec PageProducts SpaceBridge
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
variable {T : Theory.{u}} {X W : FinCW.{u}} {G : Geometry X} {P : CW.{u}}

abbrev Test (D A B : CW.{u}) := BasedMap D.val (smash A.val B.val)

def Coords {Y : FinCW.{u}} {e : W.X ≃ₜ X.X × Y.X}
    {A : Rel X} {B : Rel Y} {C : Rel W} (h : Fits e A B C)
    (f : Test C.piece.obj A.piece.obj B.piece.obj) : Prop :=
  ∀ z : C.hi,
    ((e z.val).1 ∈ A.lo ∨ (e z.val).2 ∈ B.lo →
      f (C.piece.atPt z) = (smash A.piece.obj.val B.piece.obj.val).point) ∧
    ∀ (a : (e z.val).1 ∉ A.lo) (b : (e z.val).2 ∉ B.lo),
      f (C.piece.atPt z) = smashPoint _ _
        (A.piece.atPt ⟨_,(h.2 _ z.property a b).1⟩) (B.piece.atPt ⟨_,(h.2 _ z.property a b).2⟩)

/-- Reduced external multiplication evaluated on maps to the smash.
The iterated tests in associativity represent the same map to the triple smash. -/
structure RingData (T : Theory.{u}) (hp : IsObject pt.{u}) extends External T where
  one : T.H 0 ⟨pt,hp⟩
  prod : ∀ {D A B : CW.{u}}, Test D A B → ∀ {n m l : ℤ}, l = n+m →
    T.H n A →+ T.H m B →+ T.H l D
  relative : ∀ {X Y W : FinCW.{u}} {e : W.X ≃ₜ X.X × Y.X}
    {A : Rel X} {B : Rel Y} {C : Rel W} (h : Fits e A B C),
    ∃ f, Coords h f ∧ ∀ {n m l : ℤ} (d : l = n+m), mul h d =
      prod (D := C.piece.obj) (A := A.piece.obj) (B := B.piece.obj) f d
  natural : ∀ {D A B D' A' B' : CW.{u}} (f : Test D A B) (g : Test D' A' B')
    (a : BasedMap A.val A'.val) (b : BasedMap B.val B'.val) (c : BasedMap D.val D'.val),
    (∀ z x y, f z = smashPoint _ _ x y → g (c z) = smashPoint _ _ (a x) (b y)) →
    ∀ {n m l : ℤ} (d : l = n+m) (x : T.H n A') (y : T.H m B'),
    T.pull l c (prod g d x y) = prod f d (T.pull n a x) (T.pull m b y)
  homotopy : ∀ {D A B : CW.{u}} (f g : Test D A B),
    f.hom.HomotopicRel g.hom {D.val.point} → ∀ {n m l : ℤ} (d : l = n+m),
    prod (D := D) (A := A) (B := B) f d = prod g d
  leftUnit : ∀ {A : CW.{u}} (f : Test A ⟨pt,hp⟩ A),
    (∀ z, f z = smashPoint pt A.val (.inl PUnit.unit) z) →
    ∀ n (x : T.H n A), prod f (show n = 0+n by omega) one x = x
  rightUnit : ∀ {A : CW.{u}} (f : Test A A ⟨pt,hp⟩),
    (∀ z, f z = smashPoint A.val pt z (.inl PUnit.unit)) →
    ∀ n (x : T.H n A), prod f (show n = n+0 by omega) x one = x
  assoc : ∀ {A B C D E F : CW.{u}} (f : Test D A B) (g : Test E B C)
    (i : Test F D C) (j : Test F A E),
    (∀ t, (∃ a b c d e, i t = smashPoint _ _ d c ∧ j t = smashPoint _ _ a e ∧
      f d = smashPoint _ _ a b ∧ g e = smashPoint _ _ b c) ∨
      ((∀ d c, i t = smashPoint _ _ d c → f d = (smash A.val B.val).point ∨ c = C.val.point) ∧
       (∀ a e, j t = smashPoint _ _ a e → a = A.val.point ∨ g e = (smash B.val C.val).point))) →
    ∀ {n m r l : ℤ} (w : l = n+m+r) (x : T.H n A) (y : T.H m B) (z : T.H r C),
    prod i w (prod f rfl x y) z = prod j (show l = n+(m+r) by omega) x (prod g rfl y z)
  suspendLeft : ∀ {D A B : CW.{u}} (f : Test D A B) (s a)
    (g : Test (Susp D s) (Susp A a) B),
    (∀ z x y, f z = smashPoint _ _ x y → ∀ t : I,
      g (suspMk D.val t z) = smashPoint _ _ (suspMk A.val t x) y) →
    ∀ {n m : ℤ} (x : T.H n A) (y : T.H m B),
    prod g (show n+m+1 = n+1+m by omega) (T.shift n A a x) y =
      T.shift (n+m) D s (prod f rfl x y)
  suspendRight : ∀ {D A B : CW.{u}} (f : Test D A B) (s b)
    (g : Test (Susp D s) A (Susp B b)),
    (∀ z x y, f z = smashPoint _ _ x y → ∀ t : I,
      g (suspMk D.val t z) = smashPoint _ _ x (suspMk B.val t y)) →
    ∀ {n m : ℤ} (x : T.H n A) (y : T.H m B),
    prod g (show n+m+1 = n+(m+1) by omega) x (T.shift m B b y) =
      sign n (T.shift (n+m) D s (prod f rfl x y))

variable {hp : IsObject pt.{u}} (R : RingData T hp)

structure Diagonal (X : FinCW.{u}) where
  W : FinCW.{u}
  e : W.X ≃ₜ X.X × X.X
  filt : Filtered X X W e
  f : CellularMap X.X W.X
  hom : f.map.Homotopic ⟨fun x => e.symm (x,x), e.symm.continuous.comp
    (continuous_id.prodMk continuous_id)⟩

def Internal (D : ∀ X : FinCW.{u}, Geometry X)
    (A : ∀ X, CoPage ⟨pt,hp⟩ T (D X)) (δ : Diagonal X)
    (μ : Pairing (A X).C (A X).C (A X).C) : Prop :=
  ∃ (L : Layers (D X)) (K : Layers (D δ.W))
    (a : Induced (D X) (D δ.W) δ.f), CoNatural a (A X) (A δ.W) ∧
    ∀ {p q k n m l : ℤ} (d : k = p+q) (w : l = n+m) (x : (A X).C.E p n) (y : (A X).C.E q m),
    ∃ (h : Fits δ.e (L.L p) (L.L q) (K.L k))
      (x' : H T (L.L p) n) (y' : H T (L.L q) m) (z : T.H l ((D δ.W).L k).obj),
      HEq x' ((A X).b p n x) ∧ HEq y' ((A X).b q m y) ∧ HEq (R.mul h w x' y') z ∧
      (A X).b k l (μ d w x y) =
        T.pull l (X := ((D X).L k).obj) (Y := ((D δ.W).L k).obj) (a.l k) z

section Algebra
variable {C : Couple.{u}} (μ ν : Pairing C C C)

def Agree : Prop :=
  ∀ (t : ℕ), 1 ≤ t → ∀ {p q k n m l : ℤ} (d : k = p+q) (w : l = n+m) x y,
    Z C t p n x → Z C t q m y → Couples.B C t k l (μ d w x y - ν d w x y)

def Laws (e : C.E 0 0) : Prop :=
  (∀ t, Z C t 0 0 e) ∧
  (∀ (t : ℕ), 1 ≤ t → ∀ p n x, Z C t p n x →
    Couples.B C t p n (μ (show p = 0+p by omega) (show n = 0+n by omega) e x - x) ∧
    Couples.B C t p n (μ (show p = p+0 by omega) (show n = n+0 by omega) x e - x)) ∧
  ∀ (t : ℕ), 1 ≤ t → ∀ {p q s n m r : ℤ} (x : C.E p n) (y : C.E q m) (z : C.E s r),
    Z C t p n x → Z C t q m y → Z C t s r z →
    Couples.B C t (p+q+s) (n+m+r)
      (μ rfl rfl (μ rfl rfl x y) z -
        μ (add_assoc p q s) (add_assoc n m r) x (μ rfl rfl y z))
end Algebra

open IncidenceIntegral (sphStage diskSphere LayerComparison IntegralSuspension Rmap)
open P202Specs.SingularChains HomologicalComplex P202.Homology P202Specs.CellularChains

/-- Convert the library's independent disk orientations to coherent cellular
orientations. The minus is the cone boundary convention of signedBoundary.
It cancels between the source and target in every diagonal coefficient. -/
def Oriented (ε : ℕ → ℤˣ) : Prop :=
  ∃ (B : LayerComparison.{u}) (S : IntegralSuspension.{u})
    (h : ∀ n, IsObject (sphStage.{u} n)), ε 0 = 1 ∧
    ∀ n, (ε (n+1) : ℤ) = -((B.gen (n+1)).symm
      (S.σ n ⟨_,h n⟩ (B.gen n 1))) * (ε n : ℤ)

structure CellMaps (G : Geometry X) where
  ins : ∀ {n : ℕ}, Cell X.X n → BasedMap (sphStage n) (G.L n).obj.val
  out : ∀ {n : ℕ}, Cell X.X n → BasedMap (G.L n).obj.val (sphStage n)
  disk : ∀ {n} (i : Cell X.X n) z, ins i (diskSphere n z) =
    (IncidenceIntegral.layerPair G n).map
      ((P202Specs.CellularChains.characteristicPairMap n i).map ⟨z⟩)
  same : ∀ {n} (i : Cell X.X n) z, out i (ins i z) = z
  other : ∀ {n} (i j : Cell X.X n), j ≠ i → ∀ z, out i (ins j z) = (sphStage n).point

/-- Sphere coordinates in factor order. Stripping the outer suspension
of the first factor leaves the second sphere when p reaches zero. -/
structure Splitting where
  cut : ∀ p q : ℕ, BasedMap (sphStage.{u} (q+p)) (smash (sphStage p) (sphStage q))
  inverse : ∀ p q : ℕ, BasedMap (smash (sphStage p) (sphStage q)) (sphStage (q+p))
  left : ∀ p q z, inverse p q (cut p q z) = z
  right : ∀ p q z, cut p q (inverse p q z) = z
  zero : ∀ q z, cut 0 q z = smashPoint _ _ (ULift.up true) z
  succ : ∀ p q z a b, cut p q z = smashPoint _ _ a b → ∀ t : I,
    cut (p+1) q (suspMk _ t z) = smashPoint _ _ (suspMk (sphStage p) t a) b

abbrev coords (X : FinCW.{u}) (s : ℕ) :=
  ((cellularComplex X.X ℤ ℤ).extendXIso (degreeEmbedding 0)
    (i := s) (show (0 : ℤ) + s = s from zero_add _)).toLinearEquiv.trans
      (Chains.cellCoordinates X.X s)

abbrev value {s : ℕ} (i : Cell X.X s) {M : Type u} [AddCommGroup M]
    (x : (Chains.cellularCochains X.X M).X s) :=
  (show (Chains.cellularIntegral X.X).X s →ₗ[ℤ] M from x)
    ((coords X s).symm (Finsupp.single i 1))

/-- Projection to one product of cells, after pulling the external quotient
back along the cellular diagonal. Both coordinates are zero off the layers. -/
def face (G : Geometry X) (p : ℤ) (x : X.X) : (G.L p).obj.val :=
  if h : x ∈ sk X p then (G.L p).atPt ⟨x,h⟩ else (G.L p).obj.val.point

def Entry (C : CellMaps G) (δ : Diagonal X) (S : Splitting.{u}) {p q : ℕ}
    (i : Cell X.X p) (j : Cell X.X q) (a : Cell X.X (q+p)) (d : ℤ) : Prop :=
  ∃ F : BasedMap (G.L (↑(q+p : ℕ))).obj.val (sphStage (q+p)),
    (∀ z, F ((G.L (↑(q+p : ℕ))).atPt z) =
      S.inverse p q (smashPoint _ _
        (C.out i (face G p (δ.e (δ.f.map z.val)).1))
        (C.out j (face G q (δ.e (δ.f.map z.val)).2)))) ∧
    ∀ x, Rmap (q+p) (F.comp (C.ins a)) x = d • x

/-- The cellular diagonal formula on elementary cochains determines the
entire bilinear operation. We include the expansion in these generators.
The degree is measured on integral homology, independently of T. -/
def Ordinary (A : CoPage ⟨pt,hp⟩ T G) (μ : Pairing A.C A.C A.C) (δ : Diagonal X)
    (b : Test ⟨pt,hp⟩ ⟨pt,hp⟩ ⟨pt,hp⟩) (ε : ℕ → ℤˣ) (S : Splitting.{u}) : Prop :=
  ∃ (C : CellMaps G) (single : ∀ {p : ℕ} {n t : ℤ}, n = p+t → Cell X.X p →
      T.H t ⟨pt,hp⟩ → A.C.E p n),
    (∀ {p : ℕ} {n t : ℤ} (h : n = p+t) i x j,
      value (X := X) (M := T.H t ⟨pt,hp⟩) j (A.e p n t h (single h i x)) =
        (Finsupp.single i (1 : ℤ) j) • x) ∧
    (∀ {p : ℕ} {n t : ℤ} (h : n = p+t) (x : A.C.E p n),
      ∃ J : Finset (Cell X.X p), x = ∑ i ∈ J, single h i
        (value (X := X) (M := T.H t ⟨pt,hp⟩) i (A.e p n t h x))) ∧
    ∀ {p q : ℕ} (i : Cell X.X p) (j : Cell X.X q) (a : Cell X.X (q+p)),
    ∃ d : ℤ, Entry C δ S i j a d ∧
      ∀ {t v n m : ℤ} (h : n = p+t) (g : m = q+v)
        (x : T.H t ⟨pt,hp⟩) (y : T.H v ⟨pt,hp⟩),
      value (X := X) (M := T.H (t+v) ⟨pt,hp⟩) a
        (A.e (↑(q+p : ℕ)) (n+m) (t+v) (by omega)
          (μ (by omega) rfl (single h i x) (single g j y))) =
      (ε (q+p) : ℤ) • (d • sign (t*q) (R.prod b rfl ((ε p : ℤ) • x) ((ε q : ℤ) • y)))

abbrev forgetRel (A : CoPage P T G) (p n : ℤ) (x : A.C.D p n) :=
  T.pull n (X := AHSS.whole G) (Y := (G.Q p).obj) (AHSS.projection G p) (A.a p n x)

/-- On permanent representatives the product lifts and restricts to the product
of layer representatives. CoLimit and convergence identify these classes with gr. -/
def Limit (A : CoPage ⟨pt,hp⟩ T G) (μ : Pairing A.C A.C A.C) : Prop :=
  ∃ f : Test (AHSS.whole G) (AHSS.whole G) (AHSS.whole G),
    (∀ z, f z = smashPoint _ _ z z) ∧
    ∀ {p q k n m l : ℤ} (d : k = p+q) (w : l = n+m) (x : A.C.D p n) (y : A.C.D q m),
    ∃ z : A.C.D k l,
      forgetRel A k l z = R.prod f w (forgetRel A p n x) (forgetRel A q m y) ∧
      Couples.j A.C k l z = μ d w (Couples.j A.C p n x) (Couples.j A.C q m y)

def Unital (A : CoPage ⟨pt,hp⟩ T G) (μ : Pairing A.C A.C A.C) : Prop :=
  ∃ x : A.C.D 0 0, forgetRel A 0 0 x =
    T.pull 0 (X := AHSS.whole G) (Y := ⟨pt,hp⟩)
      (TheoriesSpec.plusMap (A := TopCat.of X.X) (X := TopCat.of (PUnit : Type u))
        (ContinuousMap.const _ PUnit.unit)) R.one ∧ Laws μ (Couples.j A.C 0 0 x)

def multiplicative : Prop :=
  Couples.convergence.{u} ∧ ∀ (T : Theory.{u}) (hp : IsObject pt.{u}) (R : RingData T hp),
  ∃ (D : ∀ X : FinCW.{u}, Geometry X) (A : ∀ X, CoPage ⟨pt,hp⟩ T (D X))
    (ε : ℕ → ℤˣ) (S : Splitting.{u}) (b : Test ⟨pt,hp⟩ ⟨pt,hp⟩ ⟨pt,hp⟩),
    Oriented.{u} ε ∧ (∀ z, b z = smashPoint _ _ z z) ∧
    (∀ X Y (f : CellularMap X.X Y.X), ∃ m : Induced (D X) (D Y) f, CoNatural m (A X) (A Y)) ∧
    ∀ X, Nonempty (Sequence (A X).C) ∧ AHSS.CoSecond (A X) ∧
    AHSS.CoLimit (A X) ∧ AHSS.CoPairs (A X) ∧ Nonempty (Diagonal X) ∧
    ∃ μ : Diagonal X → Pairing (A X).C (A X).C (A X).C,
      (∀ δ, Internal R D A δ (μ δ) ∧ (∀ S, Nonempty (Descent (μ δ) S S S)) ∧
        Ordinary R (A X) (μ δ) δ b ε S ∧ Unital R (A X) (μ δ) ∧ Limit R (A X) (μ δ)) ∧
      ∀ δ δ', Agree (μ δ) (μ δ')

end IndexGeometry.TOP05.Multiplicative
