import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaHomParam

open AlgebraicGeometry CategoryTheory GeoVolumeTwo
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open Specs.GeoVolumeTwo.EtaHomParam
universe u
noncomputable section
namespace GeoVolumeTwo.EtaParamChartMaps
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {R : CommRingCat.{u}}
abbrev Charts (R : CommRingCat.{u}) := StandardCharts (Spec R) 1

structure Test (C : Charts R) (Y : Over (Spec R)) where
  V : Scheme.{u}
  affine : IsAffine V
  p : V ⟶ (line (Spec R)).left
  i : Fin 2
  inside : ⊤ ≤ p ⁻¹ᵁ C.opens i
  t : V ⟶ Y.left
  w : p ≫ (line (Spec R)).hom = t ≫ Y.hom

variable {C : Charts R} {Y : Over (Spec R)} {D E G : Test C Y}
abbrev Test.ring (D : Test C Y) := ↥Γ(D.V, ⊤)

structure Arrow (E D : Test C Y) where
  f : E.V ⟶ D.V
  p : f ≫ D.p = E.p
  t : f ≫ D.t = E.t

def Arrow.id (D : Test C Y) : Arrow D D := ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩
def Arrow.comp (g : Arrow G E) (f : Arrow E D) : Arrow G D :=
  ⟨g.f ≫ f.f, by rw [Category.assoc, f.p, g.p], by rw [Category.assoc, f.t, g.t]⟩

structure System (C : Charts R) (Y : Over (Spec R)) where
  obj (D : Test C Y) : ModuleCat.{u} D.ring
  finite (D : Test C Y) : Module.Finite D.ring (obj D)
  proj (D : Test C Y) : Module.Projective D.ring (obj D)
  tr {E D : Test C Y} (a : Arrow E D) :
    letI := a.f.appTop.hom.toAlgebra
    letI : Module D.ring (obj E) := Module.compHom (obj E) a.f.appTop.hom
    obj D →ₗ[D.ring] obj E
  bc {E D : Test C Y} (a : Arrow E D) :
    letI := a.f.appTop.hom.toAlgebra
    letI : Module D.ring (obj E) := Module.compHom (obj E) a.f.appTop.hom
    letI : IsScalarTower D.ring E.ring (obj E) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    IsBaseChange E.ring (tr a)
  identity (D : Test C Y) (x : obj D) : tr (Arrow.id D) x = x
  compose {G E D : Test C Y} (g : Arrow G E) (f : Arrow E D) (x : obj D) :
    tr (g.comp f) x = tr g (tr f x)

variable {T U : Over Y.left}
abbrev Lift (D : Test C Y) (T : Over Y.left) := {l : D.V ⟶ T.left // l ≫ T.hom = D.t}

def post (f : T ⟶ U) (l : Lift D T) : Lift D U :=
  ⟨l.val ≫ f.left, by rw [Category.assoc, Over.w, l.property]⟩

variable (A B : System C Y)

structure Family (T : Over Y.left) where
  val (D : Test C Y) : Lift D T → (A.obj D →ₗ[D.ring] B.obj D)
  compat {E D : Test C Y} (a : Arrow E D) (l : Lift D T) (k : Lift E T)
    (h : a.f ≫ l.val = k.val) (x : A.obj D) :
    B.tr a (val D l x) = val E k (A.tr a x)

def Curried (D : Test C Y) : List (System C Y) → ModuleCat.{u} D.ring
  | [] => B.obj D
  | A :: L => ModuleCat.of D.ring (A.obj D →ₗ[D.ring] Curried D L)

def Compatible (a : Arrow E D) : (L : List (System C Y)) →
    Curried B D L → Curried B E L → Prop
  | [], x, y => B.tr a x = y
  | A :: L, x, y => ∀ z : A.obj D, Compatible a L
      ((show A.obj D →ₗ[D.ring] Curried B D L from x) z)
      ((show A.obj E →ₗ[E.ring] Curried B E L from y) (A.tr a z))

structure Multi (L : List (System C Y)) (T : Over Y.left) where
  val (D : Test C Y) : Lift D T → Curried B D L
  compat {E D : Test C Y} (a : Arrow E D) (l : Lift D T) (k : Lift E T)
    (h : a.f ≫ l.val = k.val) : Compatible B a L (val D l) (val E k)

abbrev Bundle (Y : Over (Spec R)) :=
  {M : (line Y.left).left.Modules // IsFiniteLocallyFree M}

def Comparison (M N : Bundle Y) : Prop :=
  ∃ e : ∀ T : Over Y.left, Maps M.val N.val T ≃ Family A B T,
    ∀ {T U : Over Y.left} (f : T ⟶ U) (m : Maps M.val N.val U)
      (D : Test C Y) (l : Lift D T),
      (e T (specialize f m)).val D l = (e U m).val D (post f l)

def MultiComparison (L : List (System C Y)) (M N : Bundle Y) : Prop :=
  ∃ e : ∀ T : Over Y.left, Maps M.val N.val T ≃ Multi B L T,
    ∀ {T U : Over Y.left} (f : T ⟶ U) (m : Maps M.val N.val U)
      (D : Test C Y) (l : Lift D T),
      (e T (specialize f m)).val D l = (e U m).val D (post f l)

end GeoVolumeTwo.EtaParamChartMaps
namespace Specs.GeoVolumeTwo.EtaParamChartMaps
open _root_.GeoVolumeTwo.EtaParamChartMaps

def statement : Prop :=
  ∀ {R : CommRingCat.{u}} [IsNoetherianRing R] [IsLocalRing R]
    (C : Charts R) (Y : Over (Spec R)), LocallyOfFiniteType Y.hom → QuasiCompact Y.hom →
    ∃ b : System C Y → Bundle Y,
      (∀ A B, Comparison A B (b A) (b B)) ∧
      ∀ L : List (System C Y), ∃ M : Bundle Y, ∀ B, MultiComparison B L M (b B)

end Specs.GeoVolumeTwo.EtaParamChartMaps
