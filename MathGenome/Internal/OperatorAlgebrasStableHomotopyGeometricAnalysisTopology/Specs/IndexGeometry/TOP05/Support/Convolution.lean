import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Enriched
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Adjunction.Basic

noncomputable section
open JointGeometry.Spectra.Specs CategoryTheory Topology
open scoped OnePoint MonoidalCategory
namespace IndexGeometry.TOP05.ConvolutionSpec
open OrthogonalSpec SpaceBridge
universe u
abbrev Sp := OrthogonalSpectrum.{u}
variable (X Y Z : Sp.{u})

@[ext] structure SectionMap (v : ℕ) (A B : Sp.{u}) where
  app : ∀ n, BasedMap (A.val.level n) (B.val.level (v+n))
  comm : ∀ {m n} (j : J m n) x,
    app n (A.val.act j x) = B.val.act (directSum (unit v) j) (app m x)

def components (v : ℕ) (s : SectionMap v X Z) :
    ∀ n, C(X.val.level n,Z.val.level (v+n)) := fun n => (s.app n).hom

def endLevel (v : ℕ) : BasedSpace.{u} :=
  let t := TopologicalSpace.induced (components X Z v) inferInstance
  letI := @TopologicalSpace.compactlyGenerated.{u} _ t
  based (SectionMap v X Z) ⟨fun _ => BasedMap.const _ _, fun _ _ => (Z.property.based _).symm⟩

structure EndData (A B : Sp.{u}) where
  diagram : Diagram.{u}
  valid : IsSpectrum diagram
  equiv : ∀ v, diagram.level v ≃ₜ endLevel A B v
  base : ∀ v, equiv v (diagram.level v).point = (endLevel A B v).point
  action : ∀ {v w} (j : J v w) s n x,
    (show SectionMap w A B from equiv w (diagram.act j s)).app n x =
      B.val.act (directSum j (unit n)) ((show SectionMap v A B from equiv v s).app n x)

def endExists : Prop := ∀ A B : Sp.{u}, Nonempty (EndData A B)

abbrev Terms (n : ℕ) := Σ a b, J (a+b) n × Spaces.product (X.val.level a) (Y.val.level b)

def deg (n : ℕ) (p : Terms X Y n) : Prop :=
  p.2.2.1 = ∞ ∨ p.2.2.2.1 = (X.val.level p.1).point ∨
    p.2.2.2.2 = (Y.val.level p.2.1).point

inductive Rel (A B : Sp.{u}) (n : ℕ) : Terms A B n → Terms A B n → Prop
  | collapse (p q) : deg A B n p → deg A B n q → Rel A B n p q
  | balance {a b c d} (i : J a c) (j : J b d) (k : J (c+d) n) x y :
      Rel A B n ⟨a,b,compose k (directSum i j),x,y⟩ ⟨c,d,k,A.val.act i x,B.val.act j y⟩

def raw (n : ℕ) : BasedSpace.{u} :=
  based (Quot (Rel X Y n)) (Quot.mk _ ⟨0,0,∞,(X.val.level 0).point,(Y.val.level 0).point⟩)

def inj (n : ℕ) (p : Terms X Y n) : weakHausdorffReflection (raw X Y n) :=
  Quotient.mk _ (Quot.mk (Rel X Y n) p)

structure Day (A B D : Sp.{u}) where
  equiv : ∀ n, weakHausdorffReflection (raw A B n) ≃ₜ D.val.level n
  base : ∀ n, equiv n (weakHausdorffReflection (raw A B n)).point = (D.val.level n).point
  action : ∀ {a b m n} (j : J m n) (k : J (a+b) m) x y,
    D.val.act j (equiv m (inj A B m ⟨a,b,k,x,y⟩)) =
      equiv n (inj A B n ⟨a,b,compose j k,x,y⟩)

def dayExists : Prop := ∀ A B : Sp.{u}, ∃ D, Nonempty (Day A B D)

structure Pairing (A B D : Sp.{u}) where
  pair : ∀ a b, A.val.level a → B.val.level b → D.val.level (a+b)
  cont : ∀ a b, Continuous (X := Spaces.product (A.val.level a) (B.val.level b))
    (fun p => pair a b p.1 p.2)
  left : ∀ a b y, pair a b (A.val.level a).point y = (D.val.level (a+b)).point
  right : ∀ a b x, pair a b x (B.val.level b).point = (D.val.level (a+b)).point
  nat : ∀ {a b c d} (i : J a c) (j : J b d) x y,
    pair c d (A.val.act i x) (B.val.act j y) = D.val.act (directSum i j) (pair a b x y)

def universal : Prop := ∀ (A B D : Sp.{u}) (d : Day A B D) (C : Sp.{u}),
  ∃ e : Map D C ≃ Pairing A B C, ∀ f a b x y,
    (e f).pair a b x y = f.level _ (d.equiv _ (inj A B _ ⟨a,b,unit _,x,y⟩))

def closed : Prop := ∀ (A B C : Sp.{u}) (h : EndData B C),
  ∃ e : Map A ⟨h.diagram,h.valid⟩ ≃ Pairing A B C, ∀ f a b x y,
    (e f).pair a b x y =
      (show SectionMap a B C from h.equiv a (f.level a x)).app b y

variable {X Y Z}
def Day.p (d : Day X Y Z) (a b : ℕ) (x : X.val.level a) (y : Y.val.level b) :=
  d.equiv _ (inj X Y _ ⟨a,b,unit _,x,y⟩)

def joinV {m n : ℕ} (x : V m) (y : V n) : V (m+n) :=
  (split m n).symm (WithLp.toLp 2 (x,y))

def realizes {a b : ℕ} (j : J a b) (x : V a) (y : V b) : Prop :=
  ∃ p : Total a b, j = OnePoint.some p ∧ p.vec = 0 ∧ p.emb x = y

open MonoidalCategory
def coherent : Prop :=
  ∃ (_ : MonoidalCategory Sp.{u}) (_ : SymmetricCategory Sp.{u})
    (d : ∀ A B : Sp.{u}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{u} 0 n ≃ₜ (𝟙_ Sp.{u}).val.level n),
    (∀ n, s n ⟨∞⟩ = ((𝟙_ Sp.{u}).val.level n).point) ∧
    (∀ m n (j : J m n) k, (𝟙_ Sp.{u}).val.act j (s m ⟨k⟩) = s n ⟨compose j k⟩) ∧
    (∀ (A B C D : Sp.{u}) (f : Map A C) (g : Map B D) a b x y,
      (show Map _ _ from (show A ⟶ C from f) ⊗ₘ (show B ⟶ D from g)).level _ ((d A B).p a b x y) =
        (d C D).p a b (f.level a x) (g.level b y)) ∧
    (∀ a b c, ∃ j : J (a+(b+c)) (a+b+c),
      (∀ (x : V a) (y : V b) (z : V c), realizes j (joinV x (joinV y z)) (joinV (joinV x y) z)) ∧
      ∀ (A B C : Sp.{u}) x y z,
        (show Map _ _ from (α_ A B C).hom).level _
          ((d (A ⊗ B) C).p _ c ((d A B).p a b x y) z) =
          (A ⊗ B ⊗ C).val.act j ((d A (B ⊗ C)).p a _ x ((d B C).p b c y z))) ∧
    (∀ a b, ∃ j : J (b+a) (a+b), (∀ (x : V b) (y : V a), realizes j (joinV x y) (joinV y x)) ∧
      ∀ (A B : Sp.{u}) x y,
        (show Map _ _ from (β_ A B).hom).level _ ((d A B).p a b x y) =
          (B ⊗ A).val.act j ((d B A).p b a y x)) ∧
    (∀ a, ∃ l : J a (0+a), ∃ r : J a (a+0),
      (∀ x, realizes l x (joinV (0 : V 0) x) ∧ realizes r x (joinV x (0 : V 0))) ∧
      ∀ (A : Sp.{u}) x,
        (show Map _ _ from (λ_ A).hom).level _ ((d _ A).p 0 a (s 0 ⟨unit 0⟩) x) = A.val.act l x ∧
        (show Map _ _ from (ρ_ A).hom).level _ ((d A _).p a 0 x (s 0 ⟨unit 0⟩)) = A.val.act r x) ∧
    ∀ B : Sp.{u}, ∃ (R : Sp.{u} ⥤ Sp.{u}) (adj : tensorRight B ⊣ R)
      (h : ∀ C, EndData B C) (e : ∀ C, R.obj C ≅ ⟨(h C).diagram,(h C).valid⟩),
      ∀ A C (f : Map (A ⊗ B) C) a b x y,
        (show SectionMap a B C from (h C).equiv a
          ((show Map _ _ from adj.homEquiv A C f ≫ (e C).hom).level a x)).app b y =
          f.level _ ((d A B).p a b x y)

def freeSmash : Prop :=
  ∀ (a b : ℕ) (K L : Spaces.Objects.{u}),
  ∃ (i : IsSpectrum (free a K)) (j : IsSpectrum (free b L))
    (M : Spaces.Objects.{u}) (_ : M.val = smash K.val L.val) (k : IsSpectrum (free (a+b) M)),
    ∀ D : Sp.{u}, Day ⟨free a K,i⟩ ⟨free b L,j⟩ D → Nonempty (D ≅ ⟨free (a+b) M,k⟩)

def tensor : Prop :=
  ∀ (A : Sp.{u}) (K : Spaces.Objects.{u}), ∃ i : IsSpectrum (free 0 K),
    ∀ (D : Sp.{u}) (d : Day A ⟨free 0 K,i⟩ D),
    ∃ e : ∀ n, smash (A.val.level n) K.val ≃ₜ D.val.level n,
      ∀ n x y, e n (smashPoint _ _ x y) = d.p n 0 x (EnrichedSpec.gen 0 K y)

end IndexGeometry.TOP05.ConvolutionSpec
