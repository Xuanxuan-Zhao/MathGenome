import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_9
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Ordinary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ExactCouple

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs P202.Cellular P202.Homology
open P202Specs.SingularChains HomologicalComplex
universe u
namespace IndexGeometry.TOP05.IncidenceSpec
open Cohomology Couples

structure FinCW where
  X : Type u
  [top : TopologicalSpace X]
  [cw : CWStructure X]
  fin : Finite (Σ n, Cell X n)
attribute [instance] FinCW.top FinCW.cw

abbrev sk (B : FinCW) (s : ℤ) := skeletonLT B.X (s+1).toNat

/-- The based quotient of U with A collapsed, adjoining a disjoint basepoint
even when A is empty. -/
structure Piece {X : Type u} [TopologicalSpace X] (U A : Set X) where
  obj : CW.{u}
  q : BasedMap (Spaces.plus (TopCat.of ↥U)) obj.val
  quot : Topology.IsQuotientMap q
  base : ∀ x : U, q (.inl x) = obj.val.point ↔ x.val ∈ A
  sep : ∀ x y : U, q (.inl x) = q (.inl y) → x = y ∨ x.val ∈ A

abbrev Piece.atPt {X : Type u} [TopologicalSpace X] {U A : Set X}
    (V : Piece U A) (x : U) := V.q (.inl x)

structure Triangle (A B C : CW.{u}) where
  f : BasedMap A.val B.val
  cone : ConeModel (A := A) (X := B) f C
  sus : IsObject (suspension A.val)
  kill : ∀ z, cone.fromCone (coneCylinder f z) = C.val.point

abbrev Triangle.g {A B C : CW} (t : Triangle A B C) :=
  t.cone.fromCone.comp (coneInclusion t.f)

abbrev incl (B : FinCW.{u}) (p : ℤ) :=
  TheoriesSpec.plusMap (A := TopCat.of ↥(sk B (p-1))) (X := TopCat.of B.X)
    ⟨Subtype.val,continuous_subtype_val⟩

structure Geometry (B : FinCW.{u}) where
  Q : ∀ p : ℤ, Piece (Set.univ : Set B.X) (sk B (p-1))
  whole : IsObject (Spaces.plus (TopCat.of B.X))
  sub : ∀ p : ℤ, IsObject (Spaces.plus (TopCat.of ↥(sk B (p-1))))
  rel : ∀ p, ConeModel (A := ⟨_,sub p⟩) (X := ⟨_,whole⟩) (incl B p) (Q p).obj
  killRel : ∀ p z, (rel p).fromCone (coneCylinder (incl B p) z) = (Q p).obj.val.point
  proj : ∀ p (x : B.X), (rel p).fromCone (coneInclusion (incl B p) (.inl x)) =
    (Q p).atPt ⟨x,trivial⟩
  S : ∀ p : ℤ, Piece (sk B (-p)) ∅
  L : ∀ s : ℤ, Piece (sk B s) (sk B (s-1))
  co : ∀ p, Triangle (L p).obj (Q p).obj (Q (p+1)).obj
  ho : ∀ p, Triangle (S (p+1)).obj (S p).obj (L (-p)).obj
  cf : ∀ p x, (co p).f ((L p).atPt x) = (Q p).atPt ⟨x.val,trivial⟩
  cg : ∀ p x, (co p).g ((Q p).atPt x) = (Q (p+1)).atPt x
  hf : ∀ p (x : sk B (-(p+1))), ∃ y : sk B (-p), y.val = x.val ∧ (ho p).f ((S (p+1)).atPt x) = (S p).atPt y
  hg : ∀ p x, (ho p).g ((S p).atPt x) = (L (-p)).atPt x

structure Diagram where
  D : ℤ → ℤ → Ab.{u}
  E : ℤ → ℤ → Ab.{u}
  i : ∀ p n, D (p+1) n →+ D p n
  j : ∀ p n, D p n →+ E p n
  k : ∀ p n, E p n →+ D (p+1) (n+1)

def coDiagram {B : FinCW.{u}} (G : Geometry B) (T : Theory.{u}) : Diagram.{u} where
  D p n := T.H n (G.Q p).obj
  E p n := T.H n (G.L p).obj
  i p n := T.pull n (X := (G.Q p).obj) (Y := (G.Q (p+1)).obj) (G.co p).g
  j p n := T.pull n (X := (G.L p).obj) (Y := (G.Q p).obj) (G.co p).f
  k p n := boundary T.toGradedFunctor n (G.co p).cone (G.co p).sus

def lower (T : Homology.Theory.{u}) {A B C : CW.{u}} (t : Triangle A B C)
    (n m : ℤ) (h : n = m+1) : T.H n C →+ T.H m A :=
  h.symm ▸ Homology.boundary T.toGradedFunctor m t.cone t.sus

def hoDiagram {B : FinCW.{u}} (G : Geometry B) (T : Homology.Theory.{u}) : Diagram.{u} where
  D p n := T.H (-n) (G.S p).obj
  E p n := T.H (-n) (G.L (-p)).obj
  i p n := T.push (-n) (X := (G.S (p+1)).obj) (Y := (G.S p).obj) (G.ho p).f
  j p n := T.push (-n) (X := (G.S p).obj) (Y := (G.L (-p)).obj) (G.ho p).g
  k p n := lower T (G.ho p) (-n) (-(n+1)) (by omega)

structure Realization (R : Diagram.{u}) where
  C : Couple.{u}
  a : ∀ p n, C.D p n ≃+ R.D p n
  b : ∀ p n, C.E p n ≃+ R.E p n
  ci : ∀ p n x, a p n (i C p n x) = R.i p n (a (p+1) n x)
  cj : ∀ p n x, b p n (j C p n x) = R.j p n (a p n x)
  ck : ∀ p n x, a (p+1) (n+1) (k C p n x) = R.k p n (b p n x)

abbrev pt := Spaces.plus (TopCat.of (PUnit : Type u))
abbrev cellMap {B F : FinCW.{u}} (f : CellularMap B.X F.X) :=
  extendMap (cellularChainMap ℤ ℤ f) (degreeEmbedding 0)

variable {B F : FinCW.{u}}

structure Induced (G : Geometry B) (K : Geometry F) (f : CellularMap B.X F.X) where
  q : ∀ p, BasedMap (G.Q p).obj.val (K.Q p).obj.val
  s : ∀ p, BasedMap (G.S p).obj.val (K.S p).obj.val
  l : ∀ p, BasedMap (G.L p).obj.val (K.L p).obj.val
  eqQ : ∀ p x, q p ((G.Q p).atPt x) = (K.Q p).atPt ⟨f.map x.val,trivial⟩
  eqS : ∀ p x, s p ((G.S p).atPt x) =
    (K.S p).atPt ⟨f.map x.val,f.skeletal _ x.property⟩
  eqL : ∀ p x, l p ((G.L p).atPt x) =
    (K.L p).atPt ⟨f.map x.val,f.skeletal _ x.property⟩

variable (P : CW.{u}) (T : Theory.{u}) (U : Homology.Theory.{u})
abbrev CC (B : FinCW.{u}) (t : ℤ) := Chains.cellularCochains B.X (T.H t P)
abbrev HC (B : FinCW.{u}) (t : ℤ) := Chains.cellularChains B.X (U.H t P)

structure CoPage (G : Geometry B) extends Realization (coDiagram G T) where
  e : ∀ p n t : ℤ, n = p+t → C.E p n ≃+ (CC P T B t).X p
  d : ∀ p n t h x, e (p+1) (n+1) t (by omega) (j C (p+1) (n+1) (k C p n x)) =
    (CC P T B t).d p (p+1) (e p n t h x)

structure HoPage (G : Geometry B) extends Realization (hoDiagram G U) where
  e : ∀ p n t : ℤ, -n = -p+t → C.E p n ≃+ (HC P U B t).X (-p)
  d : ∀ p n t h x, e (p+1) (n+1) t (by omega) (j C (p+1) (n+1) (k C p n x)) =
    (HC P U B t).d (-p) (-(p+1)) (e p n t h x)

variable {P T U} {G : Geometry B} {K : Geometry F} {f : CellularMap B.X F.X}

def CoNatural (m : Induced G K f) (A : CoPage P T G) (Z : CoPage P T K) : Prop :=
  ∃ M : Couples.Comparison Z.C A.C,
    (∀ p n x, A.a p n (M.f p n x) =
      T.pull n (X := (G.Q p).obj) (Y := (K.Q p).obj) (m.q p) (Z.a p n x)) ∧
    (∀ p n x, A.b p n (M.g p n x) =
      T.pull n (X := (G.L p).obj) (Y := (K.L p).obj) (m.l p) (Z.b p n x)) ∧
    ∀ p n t h x, A.e p n t h (M.g p n x) =
      (Z.e p n t h x).comp (((cellMap (B := B) (F := F) f).f p).hom)

def HoNatural (m : Induced G K f) (A : HoPage P U G) (Z : HoPage P U K) : Prop :=
  ∃ M : Couples.Comparison A.C Z.C,
    (∀ p n x, Z.a p n (M.f p n x) =
      U.push (-n) (X := (G.S p).obj) (Y := (K.S p).obj) (m.s p) (A.a p n x)) ∧
    (∀ p n x, Z.b p n (M.g p n x) =
      U.push (-n) (X := (G.L (-p)).obj) (Y := (K.L (-p)).obj) (m.l (-p)) (A.b p n x)) ∧
    ∀ p n t h x, Z.e p n t h (M.g p n x) =
      (((cellMap (B := B) (F := F) f).f (-p)).hom.rTensor (U.H t P)) (A.e p n t h x)

def incidence : Prop :=
  ExactSpec.cohomological.{u} ∧ ExactSpec.homological.{u} ∧
  ∃ (h : IsObject pt.{u}) (G : ∀ B : FinCW.{u}, Geometry B),
    ∀ (T : Theory.{u}) (U : Homology.Theory.{u}),
    ∃ (A : ∀ B, CoPage ⟨pt,h⟩ T (G B)) (Z : ∀ B, HoPage ⟨pt,h⟩ U (G B)),
      ∀ (B F : FinCW.{u}) (f : CellularMap B.X F.X),
        ∃ m : Induced (G B) (G F) f, CoNatural m (A B) (A F) ∧ HoNatural m (Z B) (Z F)
end IndexGeometry.TOP05.IncidenceSpec
