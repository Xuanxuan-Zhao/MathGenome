import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Gluing
import Mathlib.Analysis.InnerProductSpace.TensorProduct

noncomputable section
namespace IndexGeometry.TOP05.ProductSpec
open RelativeKSpec
open scoped TensorProduct
universe u
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Set X} {B : Set Y} {C : Set Z}

def boundary (A : Set X) (B : Set Y) : Set (X × Y) := {p | p.1 ∈ A ∨ p.2 ∈ B}

def box (E : PlaneBundle ℂ X) (G : PlaneBundle ℂ Y) : PlaneBundle ℂ (X × Y) :=
  (E.pullback ⟨Prod.fst,continuous_fst⟩).tensor (G.pullback ⟨Prod.snd,continuous_snd⟩)

def coord (E : PlaneBundle ℂ X) (G : PlaneBundle ℂ Y) (p : X × Y) :
    E.Fiber p.1 ⊗[ℂ] G.Fiber p.2 ≃ₗ[ℂ] (box E G).Fiber p :=
  (E.pullback ⟨Prod.fst,continuous_fst⟩).tensorEquiv
    (G.pullback ⟨Prod.snd,continuous_snd⟩) p

variable {E F : PlaneBundle ℂ X} {G H : PlaneBundle ℂ Y}

def even (E F : PlaneBundle ℂ X) (G H : PlaneBundle ℂ Y) :=
  whitney (single (box E G)) (single (box F H))
def odd (E F : PlaneBundle ℂ X) (G H : PlaneBundle ℂ Y) :=
  whitney (single (box F G)) (single (box E H))

/-- Even-to-odd block of D ⊗ 1 + parity ⊗ D'. -/
def up (d : OddFamily E F) (k : OddFamily G H) (p : X × Y)
    (v : (even E F G H).V p) : (odd E F G H).V p :=
  let a := (coord E G p).symm v.1
  let b := (coord F H p).symm v.2
  (coord F G p (TensorProduct.map (show E.Fiber p.1 →ₗ[ℂ] F.Fiber p.1 from d.up.linear p.1) LinearMap.id a -
     TensorProduct.map LinearMap.id (show H.Fiber p.2 →ₗ[ℂ] G.Fiber p.2 from k.down.linear p.2) b),
   coord E H p (TensorProduct.map LinearMap.id (show G.Fiber p.2 →ₗ[ℂ] H.Fiber p.2 from k.up.linear p.2) a +
     TensorProduct.map (show F.Fiber p.1 →ₗ[ℂ] E.Fiber p.1 from d.down.linear p.1) LinearMap.id b))

def Extends (a : Triple A) (d : OddFamily E F) : Prop :=
  ∃ (l : Identification a.E (single E) (ContinuousMap.id X) (ContinuousMap.id X))
    (r : Identification a.F (single F) (ContinuousMap.id X) (ContinuousMap.id X)),
    ∀ (x : A) v, d.up.linear x.val (l.e x.val v) = r.e x.val (a.seam.e x v)

def Seam (A : Set X) (B : Set Y) (d : OddFamily E F) (k : OddFamily G H) :=
  {s : Identification (even E F G H) (odd E F G H)
      (inc (boundary A B)) (inc (boundary A B)) //
    ∀ p v, s.e p v = up d k p.val v}

def triple (d : OddFamily E F) (k : OddFamily G H) (s : Seam A B d k) :
    Triple (boundary A B) :=
  ⟨_,_,.sum (.atom _) (.atom _),.sum (.atom _) (.atom _),s.val⟩

def invertibleType : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {E F : PlaneBundle ℂ X} {G H : PlaneBundle ℂ Y}
    (d : OddFamily E F) (k : OddFamily G H) (p : X × Y),
    Function.Bijective (operator d p.1) ∨ Function.Bijective (operator k p.2) →
    Function.Bijective (up d k p)

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
  [CompactSpace Z] [T2Space Z]

structure Pair where
  space : Type u
  [top : TopologicalSpace space]
  [compact : CompactSpace space]
  [haus : T2Space space]
  sub : Set space
  closed : IsClosed sub

attribute [instance] Pair.top Pair.compact Pair.haus

def prod (P Q : Pair) : Pair where
  space := P.space × Q.space
  sub := boundary P.sub Q.sub
  closed := (P.closed.preimage continuous_fst).union (Q.closed.preimage continuous_snd)

abbrev K (P : Pair) := Classes P.sub
abbrev Product := ∀ P Q : Pair.{u}, K P → K Q → K (prod P Q)
abbrev Pull := ∀ P Q : Pair.{u}, (f : C(P.space,Q.space)) →
  Set.MapsTo f P.sub Q.sub → K Q → K P

structure Laws (m : Product.{u}) (r : Pull.{u}) : Prop where
  extension : ∀ (P : Pair.{u}) (a : Triple P.sub),
    ∃ (E F : PlaneBundle ℂ P.space) (d : OddFamily E F), Extends a d
  computes : ∀ (P Q : Pair.{u}) (a : Triple P.sub) (b : Triple Q.sub)
    {E F : PlaneBundle ℂ P.space} {G H : PlaneBundle ℂ Q.space}
    (d : OddFamily E F) (k : OddFamily G H), Extends a d → Extends b k →
    Nonempty (Seam P.sub Q.sub d k) ∧
    ∀ s : Seam P.sub Q.sub d k, m P Q (mk a) (mk b) = mk (triple d k s)
  pull : ∀ P Q f h (b : Triple Q.sub) (z : K P),
    r P Q f h (mk b) = z ↔ ∃ a, IsRestriction a b f h ∧ mk a = z
  left : ∀ P Q a b c, m P Q (add a b) c = add (m P Q a c) (m P Q b c)
  right : ∀ P Q a b c, m P Q a (add b c) = add (m P Q a b) (m P Q a c)
  natural : ∀ P Q R S f h g l a b,
    m P Q (r P R f h a) (r Q S g l b) =
    r (prod P Q) (prod R S) (f.prodMap g)
      (fun _ i => Or.imp (fun j => h j) (fun j => l j) i) (m R S a b)
  swap : ∀ P Q a b, m P Q a b =
    r (prod P Q) (prod Q P) ⟨Prod.swap,continuous_swap⟩
      (fun _ i => Or.symm i) (m Q P b a)
  assoc : ∀ P Q R a b c, m (prod P Q) R (m P Q a b) c =
    r (prod (prod P Q) R) (prod P (prod Q R))
      ⟨fun p => (p.1.1,p.1.2,p.2), by fun_prop⟩
      (fun _ i => or_assoc.mp i) (m P (prod Q R) a (m Q R b c))
  forget : ∃ t : ∀ P : Pair.{u}, K P → BundleKSpec.K0 P.space,
    (∀ P (a : Triple P.sub) E F, GluingSpec.Represents a.E E → GluingSpec.Represents a.F F →
      t P (mk a) = BundleKSpec.ofBundle E - BundleKSpec.ofBundle F) ∧
    ∀ P Q (a : Triple P.sub) (b : Triple Q.sub) E F G H,
      GluingSpec.Represents a.E E → GluingSpec.Represents a.F F →
      GluingSpec.Represents b.E G → GluingSpec.Represents b.F H →
      t (prod P Q) (m P Q (mk a) (mk b)) =
        (BundleKSpec.ofBundle (box E G) + BundleKSpec.ofBundle (box F H)) -
        (BundleKSpec.ofBundle (box F G) + BundleKSpec.ofBundle (box E H))

def productType : Prop := ∃ m r, Laws.{u} m r
end IndexGeometry.TOP05.ProductSpec
