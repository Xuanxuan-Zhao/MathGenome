import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Incidence

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs P202.Cellular
universe u
namespace IndexGeometry.TOP05.AHSS
open Cohomology Couples IncidenceSpec

variable {X : FinCW.{u}} {G : Geometry X} {P : CW.{u}}
  {T : Theory.{u}} {U : Homology.Theory.{u}}

/-- E₂ in the cycles modulo boundaries presentation of ordinary cellular
cohomology. The page quotient and its addition are given by Sequence.page. -/
def CoSecond (A : CoPage P T G) : Prop :=
  ∀ p n t h x,
    (Z A.C 1 p n x ↔ (CC P T X t).d p (p+1) (A.e p n t h x) = 0) ∧
    (Couples.B A.C 1 p n x ↔ ∃ y, (CC P T X t).d (p-1) p y = A.e p n t h x)

def HoSecond (A : HoPage P U G) : Prop :=
  ∀ p n t h x,
    (Z A.C 1 p n x ↔ (HC P U X t).d (-p) (-(p+1)) (A.e p n t h x) = 0) ∧
    (Couples.B A.C 1 p n x ↔ ∃ y, (HC P U X t).d (-(p-1)) (-p) y = A.e p n t h x)

abbrev whole (G : Geometry X) : CW := ⟨_,G.whole⟩
abbrev projection (G : Geometry X) (p : ℤ) :=
  (G.rel p).fromCone.comp (coneInclusion (incl X p))

def CoLimit (A : CoPage P T G) : Prop :=
  ∃ F : ∀ p n, A.C.D p n →+ T.H n (whole G),
    (∀ p n x, F p n x = T.pull n (X := whole G) (Y := (G.Q p).obj)
      (projection G p) (A.a p n x)) ∧
    (∀ p n, (F p n).range =
      (T.pull n (X := ⟨_,G.sub p⟩) (Y := whole G) (incl X p)).ker) ∧
    ∃ L : Target A.C, HEq L.f F ∧ L.A = fun n => T.H n (whole G)

def HoLimit (A : HoPage P U G) : Prop :=
  ∃ a : ∀ p, BasedMap (G.S p).obj.val (whole G).val,
    (∀ p x, a p ((G.S p).atPt x) = .inl x.val) ∧
    ∃ F : ∀ p n, A.C.D p n →+ U.H (-n) (whole G),
      (∀ p n x, F p n x = U.push (-n) (X := (G.S p).obj) (Y := whole G)
        (a p) (A.a p n x)) ∧
      ∃ L : Target A.C, HEq L.f F ∧ L.A = fun n => U.H (-n) (whole G)

/-- For b = p+r, restrict a class on the longer pair to the layer at p.
The other endpoint describes boundaries on page r+1 at b. -/
def CoPairs (A : CoPage P T G) : Prop :=
  ∀ (p b : ℤ) (t : ℕ), b = p+1+t →
    ∃ (R : Piece (sk X (b-1)) (sk X (p-1)))
      (v : Triangle R.obj (G.Q p).obj (G.Q b).obj)
      (a : BasedMap (G.L p).obj.val R.obj.val),
      (∀ x, v.f (R.atPt x) = (G.Q p).atPt ⟨x.val,trivial⟩) ∧
      (∀ x, v.g ((G.Q p).atPt x) = (G.Q b).atPt x) ∧
      (∀ x : sk X p, ∃ y : sk X (b-1), y.val = x.val ∧ a ((G.L p).atPt x) = R.atPt y) ∧
      ∀ n,
      (∀ x, Z A.C t p n x ↔ ∃ y, T.pull n (X := (G.L p).obj) (Y := R.obj) a y =
        A.b p n x) ∧
      ∀ z, Couples.B A.C (t+1) b (n+1) z ↔ ∃ y,
        (coDiagram G T).j b (n+1) (boundary T.toGradedFunctor n v.cone v.sus y) =
          A.b b (n+1) z

def HoPairs (A : HoPage P U G) : Prop :=
  ∀ (p b : ℤ) (t : ℕ), b = p+1+t →
    ∃ (R : Piece (sk X (-p)) (sk X (-b)))
      (v : Triangle (G.S b).obj (G.S p).obj R.obj)
      (a : BasedMap R.obj.val (G.L (-p)).obj.val),
      (∀ x : sk X (-b), ∃ y : sk X (-p), y.val = x.val ∧ v.f ((G.S b).atPt x) = (G.S p).atPt y) ∧
      (∀ x, v.g ((G.S p).atPt x) = R.atPt x) ∧
      (∀ x, a (R.atPt x) = (G.L (-p)).atPt x) ∧
      ∀ n,
      (∀ x, Z A.C t p n x ↔ ∃ y, U.push (-n) (X := R.obj) (Y := (G.L (-p)).obj) a y =
        A.b p n x) ∧
      ∀ z, Couples.B A.C (t+1) b (n+1) z ↔ ∃ y,
        (hoDiagram G U).j b (n+1) (lower U v (-n) (-(n+1)) (by omega) y) =
          A.b b (n+1) z

/-- Coordinates are (column,total degree) and their negatives in homology.
Naturality and convergence apply to every choice of the page presentations. -/
def finite : Prop :=
  ExactSpec.cohomological.{u} ∧ ExactSpec.homological.{u} ∧
  Couples.naturality.{u} ∧ Couples.convergence.{u} ∧ Couples.homological.{u} ∧
  ∃ (h : IsObject pt.{u}) (D : ∀ X : FinCW.{u}, Geometry X),
    ∀ (T : Theory.{u}) (U : Homology.Theory.{u}),
    ∃ (A : ∀ X, CoPage ⟨pt,h⟩ T (D X)) (H : ∀ X, HoPage ⟨pt,h⟩ U (D X)),
      (∀ X, Nonempty (Sequence (A X).C) ∧ Nonempty (Sequence (H X).C) ∧
        CoSecond (A X) ∧ HoSecond (H X) ∧ CoLimit (A X) ∧ HoLimit (H X) ∧
        CoPairs (A X) ∧ HoPairs (H X)) ∧
      ∀ (X Y : FinCW.{u}) (f : CellularMap X.X Y.X),
        ∃ m : Induced (D X) (D Y) f, CoNatural m (A X) (A Y) ∧ HoNatural m (H X) (H Y)
end IndexGeometry.TOP05.AHSS
