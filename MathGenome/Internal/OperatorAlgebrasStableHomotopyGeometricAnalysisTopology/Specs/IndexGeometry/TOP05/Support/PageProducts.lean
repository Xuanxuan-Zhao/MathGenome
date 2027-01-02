import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result6_1

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs P202.Cellular
universe u
namespace IndexGeometry.TOP05.PageProducts
open Cohomology Couples IncidenceSpec
set_option maxHeartbeats 1000000

variable {X Y W : FinCW.{u}} {T : Theory.{u}}

def Sub (X : FinCW) (A : Set X.X) := ∃ D : Subcomplex X.X, D.carrier = A

structure Rel (X : FinCW.{u}) where
  hi : Set X.X
  lo : Set X.X
  le : lo ⊆ hi
  upper : Sub X hi
  lower : Sub X lo
  piece : Piece hi lo

abbrev H (T : Theory.{u}) (A : Rel X) (n : ℤ) := T.H n A.piece.obj

structure Inc (A B : Rel X) where
  incl : A.hi ⊆ B.hi
  same : A.lo = B.lo
  f : BasedMap A.piece.obj.val B.piece.obj.val
  eq : ∀ x, f (A.piece.atPt x) = B.piece.atPt ⟨x.val,incl x.property⟩

abbrev res {A B : Rel X} (T : Theory.{u}) (n : ℤ) (i : Inc A B) :=
  T.pull n (X := A.piece.obj) (Y := B.piece.obj) i.f

/-- Connecting homomorphism for D ⊆ A ⊆ B, computed into X/A and
then restricted to B/A. The two relative pairs are (A,D) and (B,A). -/
structure Step (A B : Rel X) where
  seam : A.hi = B.lo
  Q : Piece Set.univ A.lo
  R : Piece Set.univ B.lo
  v : Triangle A.piece.obj Q.obj R.obj
  vf : ∀ x, v.f (A.piece.atPt x) = Q.atPt ⟨x.val,trivial⟩
  vg : ∀ x, v.g (Q.atPt x) = R.atPt x
  f : BasedMap B.piece.obj.val R.obj.val
  eq : ∀ x, f (B.piece.atPt x) = R.atPt ⟨x.val,trivial⟩

def delta {A B : Rel X} (T : Theory.{u}) (n : ℤ) (s : Step A B) :
    H T A n →+ H T B (n+1) :=
  (T.pull (n+1) (X := B.piece.obj) (Y := s.R.obj) s.f).comp
    (boundary T.toGradedFunctor n s.v.cone s.v.sus)

/-- The map from C to the smash of the relative quotients, given by
the coordinates on the rectangle and by the basepoint on the two
closed strips. These conditions ensure that it descends and glues. -/
def Fits (e : W.X ≃ₜ X.X × Y.X) (A : Rel X) (B : Rel Y) (C : Rel W) : Prop :=
  (∀ z ∈ C.lo, (e z).1 ∈ A.lo ∨ (e z).2 ∈ B.lo) ∧
  ∀ z ∈ C.hi, (e z).1 ∉ A.lo → (e z).2 ∉ B.lo →
    (e z).1 ∈ A.hi ∧ (e z).2 ∈ B.hi

def sign {G : Type u} [AddCommGroup G] (n : ℤ) (x : G) : G :=
  if n % 2 = 0 then x else -x

/-- A probe of a relative quotient whose non-basepoint image lies in P. -/
def Supported (C : Rel W) {D : CW.{u}} (f : BasedMap D.val C.piece.obj.val)
    (P : W.X → Prop) : Prop :=
  ∀ z, f z = C.piece.obj.val.point ∨ ∃ w : C.hi, f z = C.piece.atPt w ∧ P w.val

abbrev probe (T : Theory.{u}) (l : ℤ) (C : Rel W) {D : CW.{u}}
    (f : BasedMap D.val C.piece.obj.val) :=
  T.pull l (X := D) (Y := C.piece.obj) f

/-- Relative external products in pullback form. We use only naturality
for restrictions, vanishing on the collapsed strips, and compatibility
with the connecting homomorphism in ONE variable while the other
class is defined throughout the corresponding face. The right suspension
passes the first class of total degree n. There is no two-term Leibniz
law in these hypotheses. -/
structure External (T : Theory.{u}) where
  mul : ∀ {X Y W : FinCW.{u}} {e : W.X ≃ₜ X.X × Y.X}
    {A : Rel X} {B : Rel Y} {C : Rel W}, Fits e A B C →
    ∀ {n m l : ℤ}, l = n+m → H T A n →+ H T B m →+ H T C l
  restrict : ∀ {X Y W : FinCW.{u}} {e : W.X ≃ₜ X.X × Y.X}
    {A A' : Rel X} {B B' : Rel Y} {C C' : Rel W}
    (a : Inc A A') (b : Inc B B') (c : Inc C C')
    (h : Fits e A B C) (h' : Fits e A' B' C')
    {n m l : ℤ} (d : l = n+m) (x : H T A' n) (y : H T B' m),
    res T l c (mul h' d x y) = mul h d (res T n a x) (res T m b y)
  vanish : ∀ {X Y W : FinCW.{u}} {e : W.X ≃ₜ X.X × Y.X}
    {A : Rel X} {B : Rel Y} {C : Rel W} (h : Fits e A B C)
    {n m l : ℤ} (d : l = n+m) (x : H T A n) (y : H T B m)
    {D : CW.{u}} (f : BasedMap D.val C.piece.obj.val),
    Supported C (D := D) f (fun z => (e z).1 ∈ A.lo ∨ (e z).2 ∈ B.lo) →
    probe T l C (D := D) f (mul h d x y) = 0
  first : ∀ {X Y W : FinCW.{u}} {e : W.X ≃ₜ X.X × Y.X}
    {A A' : Rel X} {B : Rel Y} {C C' : Rel W}
    (a : Step A A') (c : Step C C') (h : Fits e A B C) (i : Fits e A' B C')
    {n m l : ℤ} (d : l = n+m) (x : H T A n) (y : H T B m)
    {D : CW.{u}} (f : BasedMap D.val C'.piece.obj.val),
    Supported C' (D := D) f (fun z => (e z).2 ∈ B.hi) →
    probe T (l+1) C' (D := D) f (delta T l c (mul h d x y)) =
      probe T (l+1) C' (D := D) f (mul i (show l+1 = n+1+m by omega) (delta T n a x) y)
  second : ∀ {X Y W : FinCW.{u}} {e : W.X ≃ₜ X.X × Y.X}
    {A : Rel X} {B B' : Rel Y} {C C' : Rel W}
    (b : Step B B') (c : Step C C') (h : Fits e A B C) (j : Fits e A B' C')
    {n m l : ℤ} (d : l = n+m) (x : H T A n) (y : H T B m)
    {D : CW.{u}} (f : BasedMap D.val C'.piece.obj.val),
    Supported C' (D := D) f (fun z => (e z).1 ∈ A.hi) →
    probe T (l+1) C' (D := D) f (delta T l c (mul h d x y)) =
      sign n (probe T (l+1) C' (D := D) f
        (mul j (show l+1 = n+(m+1) by omega) x (delta T m b y)))

def Filtered (X Y W : FinCW.{u}) (e : W.X ≃ₜ X.X × Y.X) : Prop :=
  ∀ z k, z ∈ sk W k ↔ ∃ i j : ℤ, i+j ≤ k ∧ (e z).1 ∈ sk X i ∧ (e z).2 ∈ sk Y j

structure Layers (G : Geometry X) where
  L : ℤ → Rel X
  hi : ∀ p, (L p).hi = sk X p
  lo : ∀ p, (L p).lo = sk X (p-1)
  piece : ∀ p, HEq (L p).piece (G.L p)

abbrev Pairing (A B C : Couple.{u}) :=
  ∀ {p q k n m l : ℤ}, k = p+q → l = n+m → A.E p n →+ B.E q m →+ C.E k l

variable {A B C : Couple.{u}}

structure Descent (μ : Pairing A B C) (S : Sequence A) (R : Sequence B) (U : Sequence C) where
  cycles : ∀ (t : ℕ) {p q k n m l : ℤ} (d : k = p+q) (w : l = n+m)
    {x : A.E p n} {y : B.E q m}, Z A t p n x → Z B t q m y → Z C t k l (μ d w x y)
  left : ∀ (t : ℕ) {p q k n m l : ℤ} (d : k = p+q) (w : l = n+m)
    {x : A.E p n} {y : B.E q m}, Couples.B A t p n x → Z B t q m y → Couples.B C t k l (μ d w x y)
  right : ∀ (t : ℕ) {p q k n m l : ℤ} (d : k = p+q) (w : l = n+m)
    {x : A.E p n} {y : B.E q m}, Z A t p n x → Couples.B B t q m y → Couples.B C t k l (μ d w x y)
  op : ∀ (t : ℕ) {p q k n m l : ℤ}, k = p+q → l = n+m →
    (S.page t p n).G →+ (R.page t q m).G →+ (U.page t k l).G
  formula : ∀ t {p q k n m l : ℤ} (d : k = p+q) (w : l = n+m) x y hx hy,
    op t d w ((S.page t p n).cls x hx) ((R.page t q m).cls y hy) =
      (U.page t k l).cls (μ d w x y) (cycles t d w hx hy)
  leibniz : ∀ t {p q k n m l a b c : ℤ} (d : k = p+q) (w : l = n+m)
    (i : a = p+1+(t : ℕ)) (j : b = q+1+t) (h : c = k+1+t) x y,
    U.d t k c l h (op t d w x y) =
      op t (show c = a+q by omega) (show l+1 = n+1+m by omega) (S.d t p a n i x) y +
      sign n (op t (show c = p+b by omega) (show l+1 = n+(m+1) by omega) x (R.d t q b m j y))

def products : Prop :=
  (∀ X Y : FinCW.{u}, ∃ (W : FinCW.{u}) (e : W.X ≃ₜ X.X × Y.X), Filtered X Y W e) ∧
  ∀ T : Theory.{u}, ∀ E : External T,
  ∃ (h : IsObject pt.{u}) (G : ∀ X : FinCW.{u}, Geometry X)
    (D : ∀ X, Layers (G X)) (A : ∀ X, CoPage ⟨pt,h⟩ T (G X)),
    (∀ X, Nonempty (Sequence (A X).C) ∧ AHSS.CoSecond (A X) ∧
      AHSS.CoLimit (A X) ∧ AHSS.CoPairs (A X)) ∧
    (∀ X Y (f : CellularMap X.X Y.X), ∃ m : Induced (G X) (G Y) f, CoNatural m (A X) (A Y)) ∧
    ∀ (X Y W : FinCW.{u}) (e : W.X ≃ₜ X.X × Y.X), Filtered X Y W e →
    ∃ μ : Pairing (A X).C (A Y).C (A W).C,
      (∀ {p q k n m l : ℤ} (d : k = p+q) (w : l = n+m) (x : (A X).C.E p n) (y : (A Y).C.E q m),
        ∃ (f : Fits e ((D X).L p) ((D Y).L q) ((D W).L k))
          (x' : H T ((D X).L p) n) (y' : H T ((D Y).L q) m),
          HEq x' ((A X).b p n x) ∧ HEq y' ((A Y).b q m y) ∧
          HEq (E.mul f w x' y') ((A W).b k l (μ d w x y))) ∧
      ∀ S R U, Nonempty (Descent μ S R U)

end IndexGeometry.TOP05.PageProducts
