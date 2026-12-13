import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaStrict
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Limits
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
universe u v
noncomputable section
namespace GeoVolumeTwo.EtaHenselStages

variable {R H : Type u} [CommRing R] [IsLocalRing R] [CommRing H] [HenselianLocalRing H]

def Ordinary (f : R →+* H) [IsLocalHom f] : Prop :=
  EtaStrict.Universal f ∧ Function.Bijective (ResidueField.map f)

variable (A : Type u) [CommRing A] [HenselianLocalRing A]

abbrev sub (i : Finset A) := Algebra.adjoin ℤ (i : Set A)
abbrev prime (i : Finset A) := (maximalIdeal A).comap (sub A i).val.toRingHom
abbrev loc (i : Finset A) := Localization.AtPrime (prime A i)
abbrev inc (i : Finset A) := algebraMap (sub A i) (loc A i)

structure Stage (i : Finset A) where
  B : CommRingCat.{u}
  [hens : HenselianLocalRing B]
  [noeth : IsNoetherianRing B]
  unit : loc A i →+* B
  [localUnit : IsLocalHom unit]
  ordinary : Ordinary unit
  leg : B →+* A
  [localLeg : IsLocalHom leg]
  extendsSub : ∀ x : sub A i, leg (unit (inc A i x)) = x.val

attribute [instance] Stage.hens Stage.noeth Stage.localUnit Stage.localLeg

/-- Elementwise filtered colimit criteria for both rings and residue fields. -/
structure System where
  obj : ∀ i, Stage A i
  map : ∀ {i j}, i ≤ j → (obj i).B →+* (obj j).B
  [localMap : ∀ {i j} (h : i ≤ j), IsLocalHom (map h)]
  identity : ∀ i, map (le_refl i) = RingHom.id _
  composition : ∀ {i j k} (h : i ≤ j) (g : j ≤ k), (map g).comp (map h) = map (h.trans g)
  natural : ∀ {i j} (h : i ≤ j) (x : sub A i) (y : sub A j), x.val = y.val →
    map h ((obj i).unit (inc A i x)) = (obj j).unit (inc A j y)
  comm : ∀ {i j} (h : i ≤ j), (obj j).leg.comp (map h) = (obj i).leg
  onto : ∀ a : A, ∃ i x, (obj i).leg x = a
  eventual : ∀ i x y, (obj i).leg x = (obj i).leg y → ∃ j, ∃ (h : i ≤ j), map h x = map h y
  resComm : ∀ {i j} (h : i ≤ j),
    (ResidueField.map (obj j).leg).comp (ResidueField.map (map h)) = ResidueField.map (obj i).leg
  resOnto : ∀ a : ResidueField A, ∃ i x, ResidueField.map (obj i).leg x = a
  resEventual : ∀ i x y, ResidueField.map (obj i).leg x = ResidueField.map (obj i).leg y →
    ∃ j, ∃ (h : i ≤ j), ResidueField.map (map h) x = ResidueField.map (map h) y

attribute [instance] System.localMap

abbrev line (D : Type u) [CommRing D] := projectiveSpace (Spec (.of D)) 1
abbrev closed (D : Type u) [CommRing D] [IsLocalRing D] :=
  Spec.map (CommRingCat.ofHom (residue D))
abbrev special {D : Type u} [CommRing D] [IsLocalRing D] {Y : Scheme.{u}}
    (f : Y ⟶ (line D).left) := pullback (f ≫ (line D).hom) (closed D)

structure Cover (S : Scheme.{u}) (M : Type v) [Group M] where
  X : Scheme.{u}
  p : X ⟶ S
  finite : IsFinite p
  etale : Etale p
  act : M → (X ⟶ X)
  over : ∀ m, act m ≫ p = p
  one : act 1 = 𝟙 _
  mul : ∀ m n, act (m * n) = act m ≫ act n

variable {M : Type v} [Group M] {S T : Scheme.{u}}

def Cover.Torsor (E : Cover S M) : Prop :=
  Surjective E.p ∧ ∀ (K : Type u) [Field K] (x y : Spec (.of K) ⟶ E.X),
    x ≫ E.p = y ≫ E.p → ∃! m, x ≫ E.act m = y

def Cover.Descends (E : Cover S M) (F : Cover T M) (r : S ⟶ T) : Prop :=
  (E.Torsor → F.Torsor) ∧ ∃ t : E.X ⟶ F.X, IsPullback t E.p F.p r ∧
    ∀ m, E.act m ≫ t = t ≫ F.act m

set_option maxHeartbeats 800000 in
def Descent (D : System A) : Prop :=
  ∀ {Y : Scheme.{u}} (f : Y ⟶ (line A).left) [IsFinite f] [LocallyOfFinitePresentation f]
    (M : Type v) [Group M] [Finite M] (E : Cover (special (D := A) f) M),
    ∃ (i : Finset A) (Z : Scheme.{u}) (g : Z ⟶ (line (D.obj i).B).left)
      (l : (line A).left ⟶ (line (D.obj i).B).left) (q : Y ⟶ Z)
      (r : special (D := A) f ⟶ special (D := (D.obj i).B) g)
      (F : Cover (special (D := (D.obj i).B) g) M),
      IsFinite g ∧ LocallyOfFinitePresentation g ∧
      IsPullback l (line A).hom (line (D.obj i).B).hom (Spec.map (CommRingCat.ofHom (D.obj i).leg)) ∧
      IsPullback q f g l ∧
      r ≫ pullback.fst _ _ = pullback.fst _ _ ≫ q ∧
      IsPullback r (pullback.snd _ _) (pullback.snd _ _)
        (Spec.map (CommRingCat.ofHom (ResidueField.map (D.obj i).leg))) ∧ E.Descends F r

end GeoVolumeTwo.EtaHenselStages
namespace Specs.GeoVolumeTwo.EtaHenselStages
open _root_.GeoVolumeTwo.EtaHenselStages

def noetherian : Prop :=
  ∀ (R H : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing H] [HenselianLocalRing H] (f : R →+* H) [IsLocalHom f],
    Ordinary f → IsNoetherianRing H

def stages : Prop :=
  ∀ (A : Type u) [CommRing A] [HenselianLocalRing A], Nonempty (System A)

def models : Prop :=
  ∀ (A : Type u) [CommRing A] [HenselianLocalRing A] (D : System A)
    {Y : Scheme.{u}} (f : Y ⟶ (line A).left) [IsFinite f] [LocallyOfFinitePresentation f],
    ∃ (i : Finset A) (Z : Scheme.{u}) (g : Z ⟶ (line (D.obj i).B).left)
      (l : (line A).left ⟶ (line (D.obj i).B).left) (q : Y ⟶ Z),
      IsFinite g ∧ LocallyOfFinitePresentation g ∧
      IsPullback l (line A).hom (line (D.obj i).B).hom (Spec.map (CommRingCat.ofHom (D.obj i).leg)) ∧
      IsPullback q f g l

def descent : Prop :=
  ∀ (A : Type u) [CommRing A] [HenselianLocalRing A] (D : System A), Descent.{u,v} A D

end Specs.GeoVolumeTwo.EtaHenselStages
