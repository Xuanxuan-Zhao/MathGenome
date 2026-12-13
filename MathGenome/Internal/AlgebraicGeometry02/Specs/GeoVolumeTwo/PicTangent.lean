import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RigidPic
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD06
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Av
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZCoh
import Mathlib.RingTheory.Artinian.Ring

open AlgebraicGeometry CategoryTheory
open GeoVolumeTwo GeoVolumeTwo.Rigid
open SchemeFoundations.LineBundles (unit trivialLineBundle)
open scoped TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.PicDeformation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

abbrev test (k : Type u) [Field k] (B : Type u) [CommRing B] [Algebra k B] :
    SchemeOverRing k := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B)))

def arrow {B R : Type u} [CommRing B] [CommRing R] [Algebra k B] [Algebra k R]
    (p : B →ₐ[k] R) : test k R ⟶ test k B :=
  Over.homMk (Spec.map (CommRingCat.ofHom p.toRingHom)) (by
    dsimp only [test, Over.mk_hom]
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact p.commutes x)

/-- A presentation of the kernel by its residue vector space, including
the action of every element of B. No coefficient field in B is needed. -/
structure Layer (k F : Type u) [Field k] [Field F] [Algebra k F] where
  B : Type u
  R : Type u
  [bRing : CommRing B]
  [rRing : CommRing R]
  [bAlg : Algebra k B]
  [rAlg : Algebra k R]
  [art : IsArtinianRing B]
  [localB : IsLocalRing B]
  q : B →ₐ[k] R
  res : R →ₐ[k] F
  onto : Function.Surjective q
  residue : Function.Surjective res
  I : Type u
  [add : AddCommGroup I]
  [modI : Module F I]
  inc : I →+ B
  inj : Function.Injective inc
  ker : ∀ b, q b = 0 ↔ ∃ i, inc i = b
  action : ∀ b i, b * inc i = inc (res (q b) • i)

attribute [instance] Layer.bRing Layer.rRing Layer.bAlg Layer.rAlg Layer.art
  Layer.localB Layer.add Layer.modI

variable (D E : Layer k F)

structure Change where
  top : D.B →ₐ[k] E.B
  bot : D.R →ₐ[k] E.R
  lin : D.I →ₗ[F] E.I
  square : ∀ b, E.q (top b) = bot (D.q b)
  closed : ∀ r, E.res (bot r) = D.res r
  kernel : ∀ i, top (D.inc i) = E.inc (lin i)

variable (A : SchemeOverRing k) [GrpObj A]
abbrev P (T : SchemeOverRing k) := PicRigid (groupUnit A) T
def origin (T : SchemeOverRing k) : P A T :=
  lineClass (groupUnit A) T (trivialLineBundle _)

abbrev Fiber (a : P A (test k D.R)) :=
  {b : P A (test k D.B) // pull (arrow D.q) b = a}

abbrev H (X : SchemeOverRing F) :=
  (baseCohomology X.hom ⊤ 1).obj (unit X.left)

variable (X : SchemeOverRing F)
abbrev Delta := ∀ (D : Layer k F) (a : P A (test k D.R)),
  Fiber D A a → Fiber D A a → H X ⊗[F] D.I

def Principal (d : Delta A X) : Prop :=
  ∀ D a (x : Fiber D A a), Function.Bijective (d D a x) ∧
    ∀ y z, d D a x y + d D a y z = d D a x z

def Natural (d : Delta A X) : Prop :=
  ∀ D E (f : Change D E) a b (x y : Fiber D A a) (x' y' : Fiber E A b),
    pull (arrow f.top) x.val = x'.val → pull (arrow f.top) y.val = y'.val →
    d E b x' y' = TensorProduct.map LinearMap.id f.lin (d D a x y)

/-- The tangent functor on split square-zero algebras. In rank one,
compose with TensorProduct.rid. Multiplication is tensor product and
scalar maps are included in Natural. -/
def Tangent (d : Delta A X) : Prop :=
  ∀ D : Layer k F, Function.Bijective D.res →
    ∀ s : D.R →ₐ[k] D.B, Function.RightInverse s D.q →
    ∃ o : Fiber D A (origin A (test k D.R)), o.val = origin A (test k D.B) ∧
      ∀ x y z : Fiber D A (origin A (test k D.R)),
        product x.val y.val = z.val →
        d D _ o z = d D _ o x + d D _ o y

/-- A joint test point on the doubled extension. On functions, the
difference of its two B-values is the infinitesimal part of its split
value transported along l. -/
def Variation (G : SchemeOverRing k) (s : E.R →ₐ[k] E.B) (l : E.I ≃ₗ[F] D.I)
    (x y : test k D.B ⟶ G) (v : test k E.B ⟶ G) : Prop :=
  ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C)
    (p r : C →ₐ[k] D.B) (t : C →ₐ[k] E.B) (w : test k C ⟶ G),
    arrow p ≫ w = x ∧ arrow r ≫ w = y ∧ arrow t ≫ w = v ∧
    ∀ c, D.res (D.q (p c)) = E.res (E.q (t c)) ∧
      ∃ i, t c - s (E.q (t c)) = E.inc i ∧ r c - p c = D.inc (l i)

/-- Evaluate the transformation at the translated tangent vector and
subtract its value at the constant vector. -/
def Differential (d : Delta A X) : Prop :=
  ∀ (D E : Layer k F) (s : E.R →ₐ[k] E.B), Function.RightInverse s E.q →
    Function.Bijective E.res → ∀ (l : E.I ≃ₗ[F] D.I)
    (G : SchemeOverRing k) [GrpObj G] [Smooth G.hom]
    (j : ∀ T : SchemeOverRing k, (T ⟶ G) → P A T),
    (∀ {T U} (f : U ⟶ T) g, j U (f ≫ g) = pull f (j T g)) →
    ∀ (x : test k D.B ⟶ G) (v : test k E.B ⟶ G) (b : test k E.R ⟶ G),
    arrow E.q ≫ v = b →
    arrow (D.res.comp D.q) ≫ x = arrow E.res ≫ b →
    (∃! y : test k D.B ⟶ G, Variation D E G s l x y v) ∧
    ∀ y, Variation D E G s l x y v →
      arrow D.q ≫ y = arrow D.q ≫ x ∧
      ∃ (a : P A (test k D.R)) (c : P A (test k E.R))
        (m n : Fiber D A a) (u w : Fiber E A c),
        m.val = j _ x ∧ n.val = j _ y ∧
        u.val = j _ (arrow s ≫ b) ∧ w.val = j _ v ∧
        d D a m n = TensorProduct.map LinearMap.id l.toLinearMap (d E c u w)

def Markings : Prop :=
  let i := testMap A (arrow D.q)
  ∃ (hc : IsClosedImmersion i) (hs : i.ker ^ 2 = ⊥),
    ∀ L : LineBundle (space A (test k D.R)),
    let Y : LineLifting.Thickening := ⟨_, _, i, hc, hs⟩
    ∃ e : Y.LiftClasses L ≃ Fiber D A (lineClass (groupUnit A) _ L),
      ∀ M : Y.Lift L, (e (LineLifting.Thickening.liftClass M)).val =
        lineClass (groupUnit A) _ M.line

end GeoVolumeTwo.PicDeformation

namespace Specs.GeoVolumeTwo.PicTangent
open _root_.GeoVolumeTwo.PicDeformation
def markings : Prop :=
  ∀ {k F : Type u} [Field k] [Field F] [Algebra k F] (D : Layer k F)
    (A : SchemeOverRing k) [GrpObj A], IsAbelianVariety A → Markings D A

def deformation : Prop :=
  ∀ {k F : Type u} [Field k] [Field F] [Algebra k F]
    (A : SchemeOverRing k) [GrpObj A], IsAbelianVariety A →
    ∀ (X : SchemeOverRing F) (p : X.left ⟶ A.left),
    IsPullback p X.hom A.hom (test k F).hom →
    ∃ d : Delta A X, Principal A X d ∧ Natural A X d ∧ Tangent A X d ∧ Differential A X d
end Specs.GeoVolumeTwo.PicTangent
