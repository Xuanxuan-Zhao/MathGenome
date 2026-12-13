import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaLimitAcyclic

open CategoryTheory Limits AlgebraicGeometry Opposite DerivedCategory.Plus
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice GeoVolumeTwo.FiniteSite
universe u
noncomputable section
namespace GeoVolumeTwo.Continuity
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

variable {A : Type (u+1)} [Category.{u} A] [Abelian A]
  [∀ X : Scheme.{u}, HasSheafify X.smallEtaleTopology A]
  [∀ X : Scheme.{u}, EnoughInjectives (Sh X A)]
  {X Y : Scheme.{u}} {d : continuousChange.{u}}

def boundary {S : ShortComplex (Sh X A)} (s : S.ShortExact) (n : ℕ) :
    (classes A X n).obj S.X₃ ⟶ (classes A X (n+1)).obj S.X₁ :=
  (homologyFunctor _ 0).homologySequenceδ
    ((Derived.derive (inclusion A X)).mapTriangle.obj (Derived.triangle s))
    n (n+1 : ℤ) rfl

/-- The maps from inverse-image transitions are specified by their degree-zero
normalization and compatibility with the derived connecting homomorphisms. -/
structure Pull (A : Type (u+1)) [Category.{u} A] [Abelian A]
    [∀ X : Scheme.{u}, HasSheafify X.smallEtaleTopology A]
    [∀ X : Scheme.{u}, EnoughInjectives (Sh X A)] (d : continuousChange.{u}) where
  zero (X : Scheme.{u}) : classes A X 0 ≅ inclusion A X
  map {X Y : Scheme.{u}} {p : Y ⟶ X} {F : Sh X A} {G : Sh Y A}
    (a : F ⟶ (direct A d p).obj G) (n : ℕ) :
    (classes A X n).obj F ⟶ (change p).op ⋙ (classes A Y n).obj G
  base {X Y : Scheme.{u}} {p : Y ⟶ X} {F : Sh X A} {G : Sh Y A}
    (a : F ⟶ (direct A d p).obj G) :
    map a 0 ≫ Functor.whiskerLeft (change p).op ((zero Y).hom.app G) =
      (zero X).hom.app F ≫ a.hom
  natural {X Y : Scheme.{u}} {p : Y ⟶ X} {F F' : Sh X A} {G G' : Sh Y A}
    (a : F ⟶ (direct A d p).obj G) (b : F' ⟶ (direct A d p).obj G')
    (f : F ⟶ F') (g : G ⟶ G') (w : f ≫ b = a ≫ (direct A d p).map g) (n : ℕ) :
    (classes A X n).map f ≫ map b n =
      map a n ≫ Functor.whiskerLeft (change p).op ((classes A Y n).map g)
  delta {X Y : Scheme.{u}} {p : Y ⟶ X} {S : ShortComplex (Sh X A)}
    {T : ShortComplex (Sh Y A)} (s : S.ShortExact) (t : T.ShortExact)
    (f : S ⟶ T.map (direct A d p)) (n : ℕ) :
    boundary s n ≫ map f.τ₁ (n+1) =
      map f.τ₃ n ≫ Functor.whiskerLeft (change p).op (boundary t n)

def Universal {J : Type u} [Category.{u} J] (V : J → A) {L : A}
    (f : ∀ {j k : J}, (k ⟶ j) → (V j ⟶ V k)) (l : ∀ j, V j ⟶ L) : Prop :=
  (∀ j, f (𝟙 j) = 𝟙 _) ∧
  (∀ {j k r : J} (a : k ⟶ j) (b : r ⟶ k), f (b ≫ a) = f a ≫ f b) ∧
  (∀ {j k : J} (a : k ⟶ j), f a ≫ l k = l j) ∧
  ∀ (B : A) (m : ∀ j, V j ⟶ B), (∀ {j k : J} (a : k ⟶ j), f a ≫ m k = m j) →
    ∃! g : L ⟶ B, ∀ j, l j ≫ g = m j

variable {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}}
  (P : Pull A d) (S : System D A d) (c : Cone D) {G : Sh c.pt A} (l : Legs S c G)

abbrev groupAt (F : Sh X A) (U : X.Etale) (n : ℕ) := ((classes A X n).obj F).obj (op U)

def along {p : Y ⟶ X} {F : Sh X A} {H : Sh Y A}
    (a : F ⟶ (direct A d p).obj H) (U : X.Etale) {V : Y.Etale}
    (e : V ⟶ (change p).obj U) (n : ℕ) : groupAt F U n ⟶ groupAt H V n :=
  (P.map a n).app (op U) ≫ ((classes A Y n).obj H).map e.op

def onObject (i : I) (U : (D.obj i).Etale) (n : ℕ) : Prop :=
  Universal (J := Over i) (L := groupAt G ((change (c.π.app i)).obj U) n) (fun j : Over i => groupAt (S.F j.left) ((change (D.map j.hom)).obj U) n)
    (fun {j k : Over i} (a : k ⟶ j) => along P (S.tr a.left) _ ((MorphismProperty.Over.pullbackComp
      (P := @AlgebraicGeometry.Etale) (Q := ⊤) (D.map a.left) (D.map j.hom)
      (D.map k.hom) (by rw [← D.map_comp, Over.w])).hom.app U) n)
    (fun j => along P (l j.left) _ ((MorphismProperty.Over.pullbackComp
      (P := @AlgebraicGeometry.Etale) (Q := ⊤) _ _ _ (c.w j.hom).symm).hom.app U) n)

def global (n : ℕ) : Prop :=
  Universal (J := I) (L := groupAt G (identityObject _) n) (fun i => groupAt (S.F i) (identityObject _) n)
    (fun {_ _} a => along P (S.tr a) _ (overIdentity (D.map a)).inv n)
    (fun i => along P (l i) _ (overIdentity (c.π.app i)).inv n)

def statement (A : Type (u+1)) [Category.{u} A] [Abelian A]
    [∀ X : Scheme.{u}, HasSheafify X.smallEtaleTopology A]
    [∀ X : Scheme.{u}, EnoughInjectives (Sh X A)] : Prop :=
  ∀ d : continuousChange.{u}, ∃ P : Pull A d,
    ∀ {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
      [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
      [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
      (c : Cone D), IsLimit c → ∀ (S : System D A d),
      (∃ (G : Sh c.pt A) (l : Legs S c G), ColimitSheaf S c l) ∧
      ∀ (G : Sh c.pt A) (l : Legs S c G), ColimitSheaf S c l →
      ∀ n : ℕ, global P S c l n ∧ ∀ (i : I) (U : (D.obj i).Etale),
        qcqs _ U → onObject P S c l i U n
end GeoVolumeTwo.Continuity

namespace Specs.GeoVolumeTwo.ETAA08
open _root_.GeoVolumeTwo.Continuity
def groups : Prop := statement AddCommGrpCat.{u}
def modules : Prop := ∀ (R : Type u) [CommRing R], statement (ModuleCat.{u} R)
end Specs.GeoVolumeTwo.ETAA08
