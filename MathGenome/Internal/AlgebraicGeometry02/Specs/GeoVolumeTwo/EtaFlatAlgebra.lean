import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTorsorParam
import Mathlib.RingTheory.Henselian

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open scoped AlgebraicGeometry
open Specs.GeoVolumeTwo.EtaTorsorParam
open GeoVolumeTwo.EtaTorsor GeoVolumeTwo.EtaBundleMatrix
open Specs.SchemeFoundations.RepresentableProjectivePoints
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFlatLift
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {R : Type u} [CommRing R]
  {C : Charts (.of R)} {Z : Over (P (.of R)).left}
  {M : Type u} [Group M] {e : ℤ} {r s : ℕ}
  {T U : SchemeOverRing R}

abbrev Valid (e : ℤ) (a : Coeff r s T.left) (d : Values C Z M r s T) :=
  Rank C T a ∧ Raw e T a d ∧ Equations d ∧ Good d

abbrev test (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] : SchemeOverRing R :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))

def along {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (q : A →ₐ[R] B) : test R B ⟶ test R A :=
  Over.homMk (Spec.map (CommRingCat.ofHom q.toRingHom)) (by
    change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      Spec.map (CommRingCat.ofHom (algebraMap R B))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact q.commutes x)

abbrev base (R : Type u) [CommRing R] : SchemeOverRing R :=
  Over.mk (𝟙 (Spec (.of R)))

def special (R : Type u) [CommRing R] [IsLocalRing R] :
    test R (ResidueField R) ⟶ base R :=
  Over.homMk _ (Category.comp_id _)

abbrev total (Z : Over (P (.of R)).left) (T : SchemeOverRing R) :=
  pullback (Z.hom ≫ (P (.of R)).hom) T.hom

variable {D F : Probe C}

def onProbe (Z : Over (P (.of R)).left) (t : D.overBase ⟶ T) :
    pullback Z.hom D.p ⟶ total Z T :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ t.left) (by
    rw [← Category.assoc,pullback.condition,Category.assoc,Category.assoc,Over.w]; rfl)

abbrev localSpace (Y : (total Z T).Etale) (t : D.overBase ⟶ T) :=
  pullback Y.hom (onProbe Z t)
abbrev sections (Y : (total Z T).Etale) (t : D.overBase ⟶ T) :=
  Γ(localSpace Y t, ⊤)
abbrev inclusion (Y : (total Z T).Etale) (t : D.overBase ⟶ T) :=
  (pullback.snd Y.hom (onProbe Z t)).appTop

def transition (Y : (total Z T).Etale) (t : D.overBase ⟶ T) (v : F.overBase ⟶ T)
    (f : F.V ⟶ D.V) (h : f ≫ D.p = F.p) (k : f ≫ t.left = v.left) :
    localSpace Y v ⟶ localSpace Y t :=
  let p := pullback.lift (pullback.fst Z.hom F.p) (pullback.snd Z.hom F.p ≫ f)
    (show pullback.fst Z.hom F.p ≫ Z.hom = _ by rw [Category.assoc,h,pullback.condition])
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ p) (by
    rw [pullback.condition,Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp [onProbe,p,k])

/-- Ordered quotient maps, with the transition for the untwisting exponent e. -/
structure Quotients (Y : (total Z T).Etale) (e : ℤ) (a : Coeff r s T.left) (C : Charts (.of R)) where
  rank : Rank C T a
  b (D : Probe C) (t : D.overBase ⟶ T) : D.E (coeffPull t.left a) ≃+ sections Y t
  scalar (D : Probe C) (t : D.overBase ⟶ T) (c : D.ring) x :
    b D t (c • x) = inclusion Y t ((pullback.snd Z.hom D.p).appTop c) * b D t x
  natural (D F : Probe C) (t : D.overBase ⟶ T) (v : F.overBase ⟶ T)
      (f : F.V ⟶ D.V) (h : f ≫ D.p = F.p) (k : f ≫ t.left = v.left) :
    ∃ u : F.ringˣ, (u : F.ring) = F.coord D.i ∧ ∀ w : Fin r → D.ring,
      (transition Y t v f h k).appTop (b D t (Submodule.Quotient.mk w)) =
        b F v (Submodule.Quotient.mk (fun j => (↑(u ^ e) : F.ring) * f.appTop (w j)))

variable {Y : (total Z T).Etale} {a : Coeff r s T.left}

abbrev translate (t : D.overBase ⟶ T) (g : Y ⟶ Y) :=
  ((Etale.change (onProbe Z t)).map g).left.appTop

def Carries (t : D.overBase ⟶ T) (ρ : M → (Y ⟶ Y)) {c : Coeff r s D.V}
    (b : D.E c ≃+ sections Y t) (d : Data Z M r s D) : Prop :=
  ∃ h : d.a = c, let l : D.E d.a ≃+ sections Y t := h.symm ▸ b
                 (∀ x y, l (d.mul x y) = l x * l y) ∧ l d.one = 1 ∧
                 (∀ z, l (d.str z) = inclusion Y t z) ∧
                 ∀ m x, l (d.act m x) = translate t (ρ m) (l x)

def Matches (ρ : M → (Y ⟶ Y)) (Q : Quotients Y e a C) (d : Values C Z M r s T) : Prop :=
  ∀ D t, Carries t ρ (Q.b D t) (d D t)

def Realizes (ρ : M → (Y ⟶ Y)) (e : ℤ) (a : Coeff r s T.left)
    (d : Values C Z M r s T) : Prop :=
  SchemeTorsor Y ρ ∧ ∃ Q : Quotients Y e a C, Matches ρ Q d

def changeTotal (Z : Over (P (.of R)).left) (f : U ⟶ T) : total Z U ⟶ total Z T :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ f.left)
    (by rw [Category.assoc,Over.w,pullback.condition])

def Equivalent {X : Scheme.{u}} {Y W : X.Etale} (ρ : M → (Y ⟶ Y)) (σ : M → (W ⟶ W)) :=
  ∃ i : Y ≅ W, ∀ m, ρ m ≫ i.hom = i.hom ≫ σ m

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

structure Geometry (C : Charts (.of R)) (A : Type u) [CommRing A] [Algebra R A] where
  p : (P (.of A)).left ⟶ (P (.of R)).left
  pb : IsPullback p (P (.of A)).hom (P (.of R)).hom (test R A).hom
  q : Tuple (P (.of A)).left 1
  coordinates : Coordinates (.of A) q
  charts : HasChartCoordinates C q (T := Over.mk ((P (.of A)).hom ≫ (test R A).hom))
    (Over.homMk p pb.w)

variable (G : Geometry C A) (W : (total Z (test R A)).Etale)
def toLine : W.left ⟶ (P (.of A)).left :=
  W.hom ≫ G.pb.lift (pullback.fst _ _ ≫ Z.hom) (pullback.snd _ _)
    (by rw [Category.assoc,pullback.condition])

abbrev pushed := (Scheme.Modules.pushforward (toLine G W)).obj
  (SheafOfModules.unit W.left.ringCatSheaf)
abbrev twisted (e : ℤ) := tensor (pushed G W) (intPower G.q.line.val (-e))

abbrev pencil (a : Coeff r s (test R A).left) : Pencil (.of A) r s :=
  fun i j k => (Scheme.ΓSpecIso (.of A)).hom (a i j k)

/-- Reading ordered sections in the local frames of the twist. -/
structure Reading (G : Geometry C A) (W : (total Z (test R A)).Etale) (e : ℤ) where
  read (D : Probe C) (t : D.overBase ⟶ test R A) : Γ(twisted G W e, ⊤) →+ sections W t
  presents {r s : ℕ} (a : Coeff r s (test R A).left) (v : Fin r → Γ(twisted G W e, ⊤)) :
    Presents (P (.of A)).hom G.q v (pencil (R := R) a) ↔
      ∃ Q : Quotients W e a C, ∀ D t j,
        Q.b D t (Submodule.Quotient.mk (Pi.single j 1)) = read D t (v j)
  complete {r s : ℕ} (a : Coeff r s (test R A).left) (Q : Quotients W e a C) :
    ∃! v : Fin r → Γ(twisted G W e, ⊤), ∀ D t j,
      Q.b D t (Submodule.Quotient.mk (Pi.single j 1)) = read D t (v j)

def localChange {W : (total Z (test R A)).Etale}
    {V : (total Z (test R B)).Etale} (q : A →ₐ[R] B)
    (g : V.left ⟶ W.left) (h : IsPullback g V.hom W.hom (changeTotal Z (along q)))
    (t : D.overBase ⟶ test R B) :
    localSpace V t ⟶ localSpace W (t ≫ along q) :=
  pullback.lift (pullback.fst _ _ ≫ g) (pullback.snd _ _) (by
    rw [Category.assoc,h.w,← Category.assoc,pullback.condition,Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp [onProbe,changeTotal])

/-- Simultaneous comparison over all affine bases, including pullback of the
ordered sections along every cartesian square of finite étale covers. -/
structure Atlas (C : Charts (.of R)) (Z : Over (P (.of R)).left) where
  geom (A : Type u) [CommRing A] [Algebra R A] : Geometry C A
  finite {A : Type u} [CommRing A] [Algebra R A] (W : (total Z (test R A)).Etale)
    [IsFinite W.hom] : IsFiniteLocallyFree (pushed (geom A) W)
  bundle {A : Type u} [CommRing A] [Algebra R A] (W : (total Z (test R A)).Etale)
    [IsFinite W.hom] (e : ℤ) : IsFiniteLocallyFree (twisted (geom A) W e)
  view {A : Type u} [CommRing A] [Algebra R A] (W : (total Z (test R A)).Etale)
    [IsFinite W.hom] (e : ℤ) : Reading (geom A) W e
  compare {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (q : A →ₐ[R] B) (W : (total Z (test R A)).Etale) [IsFinite W.hom]
    (V : (total Z (test R B)).Etale) [IsFinite V.hom]
    (g : V.left ⟶ W.left) (h : IsPullback g V.hom W.hom (changeTotal Z (along q))) :
    ∃ p : (P (.of B)).left ⟶ (P (.of A)).left,
      IsPullback p (P (.of B)).hom (P (.of A)).hom (along q).left ∧
      p ≫ (geom A).p = (geom B).p ∧ IsPulledBack p (geom A).q (geom B).q ∧
      IsPullback g (toLine (geom B) V) (toLine (geom A) W) p ∧
      Nonempty ((Scheme.Modules.pullback p).obj (pushed (geom A) W) ≅ pushed (geom B) V) ∧
      ∀ e : ℤ, ∃ i : (Scheme.Modules.pullback p).obj (twisted (geom A) W e) ≅ twisted (geom B) V e,
        ∀ (D : Probe C) (t : D.overBase ⟶ test R B) x,
          (view V e).read D t (i.hom.app ⊤ (pullSection p x)) =
            (localChange q g h t).appTop ((view W e).read D (t ≫ along q) x)

end GeoVolumeTwo.EtaFlatLift

namespace Specs.GeoVolumeTwo.EtaFlatAlgebra
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.EtaFlatLift
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def comparison : Prop :=
  ∀ {R : Type u} [CommRing R] [HenselianLocalRing R] [IsNoetherianRing R]
    (C : Charts (.of R)) (Z : Over (P (.of R)).left),
    IsFinite Z.hom → Flat Z.hom → LocallyOfFinitePresentation Z.hom → Nonempty (Atlas C Z)

def encode : Prop :=
  ∀ {R : Type u} [CommRing R] [HenselianLocalRing R] [IsNoetherianRing R]
    {C : Charts (.of R)} {Z : Over (P (.of R)).left},
    IsFinite Z.hom → Flat Z.hom → LocallyOfFinitePresentation Z.hom →
    ∀ {M : Type u} [Group M] [Finite M] {T : SchemeOverRing R} [IsAffine T.left]
      {e : ℤ} {r s : ℕ} {a : Coeff r s T.left} {Y : (total Z T).Etale}
      (ρ : M → (Y ⟶ Y)), SchemeTorsor Y ρ → ∀ Q : Quotients Y e a C,
      ∃! d : Values C Z M r s T, Valid e a d ∧ Matches ρ Q d

def decode : Prop :=
  ∀ {R : Type u} [CommRing R] [HenselianLocalRing R] [IsNoetherianRing R]
    {C : Charts (.of R)} {Z : Over (P (.of R)).left},
    IsFinite Z.hom → Flat Z.hom → LocallyOfFinitePresentation Z.hom →
    ∀ {M : Type u} [Group M] [Finite M] {T : SchemeOverRing R} [IsAffine T.left]
      {e : ℤ} {r s : ℕ} {a : Coeff r s T.left} {d : Values C Z M r s T},
      Valid e a d → ∃ (Y : (total Z T).Etale) (ρ : M → (Y ⟶ Y)), Realizes ρ e a d

def uniqueness : Prop :=
  ∀ {R : Type u} [CommRing R] [HenselianLocalRing R] [IsNoetherianRing R]
    {C : Charts (.of R)} {Z : Over (P (.of R)).left},
    IsFinite Z.hom → Flat Z.hom → LocallyOfFinitePresentation Z.hom →
    ∀ {M : Type u} [Group M] [Finite M] {T : SchemeOverRing R} [IsAffine T.left]
      {e : ℤ} {r s : ℕ} {a : Coeff r s T.left} {d : Values C Z M r s T},
      Valid e a d → ∀ {Y W : (total Z T).Etale} (ρ : M → (Y ⟶ Y)) (σ : M → (W ⟶ W)),
      Realizes ρ e a d → Realizes σ e a d → Equivalent ρ σ

def restriction : Prop :=
  ∀ {R : Type u} [CommRing R] [HenselianLocalRing R] [IsNoetherianRing R]
    {C : Charts (.of R)} {Z : Over (P (.of R)).left},
    IsFinite Z.hom → Flat Z.hom → LocallyOfFinitePresentation Z.hom →
    ∀ {M : Type u} [Group M] [Finite M] {T U : SchemeOverRing R} [IsAffine T.left]
      [IsAffine U.left] (f : U ⟶ T) {e : ℤ} {r s : ℕ} {a : Coeff r s T.left}
      {d : Values C Z M r s T}, Valid e a d →
      Valid e (coeffPull f.left a) (restrict d f) ∧
      ∀ {Y : (total Z T).Etale} (ρ : M → (Y ⟶ Y)), Realizes ρ e a d →
        Realizes (Y := (Etale.change (changeTotal Z f)).obj Y)
          (fun m => (Etale.change (changeTotal Z f)).map (ρ m))
          e (coeffPull f.left a) (restrict d f)
end Specs.GeoVolumeTwo.EtaFlatAlgebra
