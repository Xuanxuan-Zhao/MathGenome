import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCup
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCech
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Cup HomologicalComplex AlgebraicTopology SimplexCategory
open scoped Simplicial
open Functor.OplaxMonoidal Opposite
universe u
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory

namespace GeoVolumeTwo.Etale.CechCup
section
variable {D : Type*} [Category* D] [Abelian D]
abbrev S (A : D) (i : ℤ) := (CochainComplex.singleFunctor D i).obj A
abbrev ix (n : ℕ) : ℤ := -(n : ℤ)
abbrev Closed (P : ChainComplex D ℕ) (n : ℕ) {A : D} (x : P.X n ⟶ A) :=
  P.d (n+1) n ≫ x = 0

def realize (P : ChainComplex D ℕ) (n : ℕ) {A : D} (x : P.X n ⟶ A) (hx : Closed P n x) :
    P.extend ComplexShape.embeddingDownNat ⟶ S A (ix n) :=
  extendMap (mkHomToSingle x (by intro i hi; change n+1 = i at hi; subst i; exact hx))
    ComplexShape.embeddingDownNat ≫ (extendSingleIso _ A n (ix n) rfl).hom

open CochainComplex in
/-- The boundary roof in degrees -(n+1), -n is [A → B] with its
quotient map to C and projection to A. We use the positive projection,
matching the differential of lifts convention. -/
def Boundary (E : ShortComplex D) (n : ℕ)
    (d : DerivedCategory.Q.obj (S E.X₃ (ix n)) ⟶ DerivedCategory.Q.obj (S E.X₁ (ix (n+1)))) : Prop :=
  let J := E.map (CochainComplex.singleFunctor D (ix n))
  ∃ p : mappingCone J.f ⟶ S E.X₁ (ix (n+1)),
    p.f (ix (n+1)) = (mappingCone.fst J.f).1.v (ix (n+1)) (ix n) (by unfold ix; omega) ≫
      (singleObjXSelf (.up ℤ) (ix n) E.X₁).hom ≫
      (singleObjXSelf (.up ℤ) (ix (n+1)) E.X₁).inv ∧
    DerivedCategory.Q.map (mappingCone.descShortComplex J) ≫ d = DerivedCategory.Q.map p

variable [MonoidalCategory D] [MonoidalPreadditive D] [HasCoproducts.{0} D]
def insertPair (A B : D) (p q n : ℕ) (h : p+q=n) :
    S (A ⊗ B) (ix n) ⟶ HomologicalComplex.tensorObj (S A (ix p)) (S B (ix q)) :=
  mkHomFromSingle (((singleObjXSelf (.up ℤ) (ix p) A).inv ⊗ₘ
    (singleObjXSelf (.up ℤ) (ix q) B).inv) ≫
    ιTensorObj _ _ (ix p) (ix q) (ix n) (by unfold ix; omega)) (by
      intro k hk
      change ix n + 1 = k at hk
      subst k
      rw [Category.assoc, Cup.ι_diff]
      simp [S, CochainComplex.singleFunctor])

open DerivedCategory.Plus in
def targetMap (T : Descent D) (A B : D) (p q n : ℕ) (h : p+q=n) :
    Q.obj (singlePlus (A ⊗ B) (ix n)) ⟶
    T.derived.obj (Q.obj (singlePlus A (ix p)), Q.obj (singlePlus B (ix q))) :=
  let Z := (singlePlus A (ix p), singlePlus B (ix q))
  Q.map (X := singlePlus (A ⊗ B) (ix n)) (Y := T.bounded.obj Z)
    (ObjectProperty.homMk (insertPair A B p q n h ≫ T.total.inv.app Z)) ≫ T.comparison.inv.app Z
end

def front (p q n : ℕ) (h : p+q=n) : ⦋p⦌ ⟶ ⦋n⦌ :=
  mkHom ⟨fun i => ⟨i.val, by omega⟩, fun _ _ e => e⟩
def back (p q n : ℕ) (h : p+q=n) : ⦋q⦌ ⟶ ⦋n⦌ :=
  mkHom ⟨fun i => ⟨p+i.val, by omega⟩, fun _ _ e => Nat.add_le_add_left e p⟩

variable {X : Scheme.{u}} (R : Type u) [Field R] {U : X.Etale}
  {ι : Type u} (V : ι → Over U)
local notation "D" => ModSheaf X R
abbrev lin (X : Scheme.{u}) := (Functor.whiskeringRight X.Etaleᵒᵖ _ _).obj (ModuleCat.free R) ⋙
  presheafToSheaf X.smallEtaleTopology _
attribute [local instance] Cech.coproducts
abbrev N := Cech.chains V (ModuleCat.free R)
abbrev P := (alternatingFaceMapComplex _).obj (N R V).left

def copySimplex (n : ℕ) : (P R V).X n ⟶ (P R V).X n ⊗ (P R V).X n :=
  Sigma.desc fun a =>
    let Y := yoneda.obj (Cech.intersection V n a)
    let j := Sigma.ι (fun b => (lin R X).obj (yoneda.obj (Cech.intersection V n b))) a
    (lin R X).map (CartesianMonoidalCategory.lift (𝟙 Y) (𝟙 Y)) ≫
      Functor.OplaxMonoidal.δ (lin R X) Y Y ≫ (j ⊗ₘ j)

def aw {A B : D} (p q n : ℕ) (h : p+q=n)
    (x : (P R V).X p ⟶ A) (y : (P R V).X q ⟶ B) : (P R V).X n ⟶ A ⊗ B :=
  copySimplex R V n ≫ (((N R V).left.map (front p q n h).op ≫ x) ⊗ₘ
    ((N R V).left.map (back p q n h).op ≫ y))

def aug : (P R V).extend ComplexShape.embeddingDownNat ⟶ S (𝟙_ D) 0 :=
  extendMap (AlternatingFaceMapComplex.ε.app (N R V)) ComplexShape.embeddingDownNat ≫
    (extendSingleIso ComplexShape.embeddingDownNat _ 0 0 (by simp)).hom ≫
    (CochainComplex.singleFunctor D 0).map
      ((lin R X).map (CartesianMonoidalCategory.toUnit (yoneda.obj U)) ≫ η (lin R X))

open DerivedCategory.Plus
abbrev Class (A : D) (n : ℕ) := gen D 0 ⟶ Q.obj (singlePlus A (ix n))
def Represents (n : ℕ) {A : D} (x : (P R V).X n ⟶ A) (hx : Closed (P R V) n x)
    (a : Class R A n) : Prop :=
  DerivedCategory.Q.map (aug R V) ≫ a.hom = DerivedCategory.Q.map (realize (P R V) n x hx)

/-- Move the shift to the source generator. The sign has successive ratio
(-1)^(n+1) for the negative cone projection and product ratio (-1)^(pq)
for moving the two shifts through the tensor product. -/
def signedClass {A : D} {n : ℕ} (a : Class R A n) :
    gen D n ⟶ (singleFunctor D 0).obj A :=
  (((n * (n + 1) / 2 : ℕ) : ℤ).negOnePow) •
    (((singleFunctors D).shiftIso (ix n) (n : ℤ) 0 (by unfold ix; omega)).inv.app (𝟙_ D) ≫
      a⟦ix n⟧' ≫ ((singleFunctors D).shiftIso (ix n) 0 (ix n) (add_zero _)).hom.app A)

variable [EnoughInjectives (ModuleCat.{u} R)] [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]
  [(constantMod X R).Additive]
  (b : Derived.derive (constantMod X R) ⊣ Derived.RGamma (ModuleCat.{u} R) X)
  (s : ∀ i, gen (ModSheaf X R) i ≅ (Derived.derive (constantMod X R)).obj (generator R i))

def globalHom {A : D} {n : ℕ} (a : Class R A n) :
    generator R n ⟶ (Derived.RGamma (ModuleCat.{u} R) X).obj ((singleFunctor D 0).obj A) :=
  b.homEquiv _ _ ((s n).inv ≫ signedClass R a)

/-- Apply the normalized adjunction and evaluate at 1 in degree n. -/
def globalClass {A : D} {n : ℕ} (a : Class R A n) : (Derived.H (ModuleCat.{u} R) X n).obj A :=
  evalPlus R n (globalHom R b s a)

end GeoVolumeTwo.Etale.CechCup

namespace Specs.GeoVolumeTwo.EtaCechCup
open _root_.GeoVolumeTwo.Etale.CechCup
open DerivedCategory.Plus
variable (X : Scheme.{u}) (R : Type u) [Field R] [Finite R]
  {U : X.Etale} {ι : Type u} (V : ι → Over U)
local notation "D" => ModSheaf X R

def comparison : Prop :=
  QuasiIso (aug R V) ∧
  (∀ n : ℕ, PreservesFiniteLimits (tensorLeft ((P R V).X n)) ∧
    PreservesFiniteLimits (tensorRight ((P R V).X n))) ∧
  ∀ (n : ℕ) (A : D) (x : (P R V).X n ⟶ A) (hx : Closed (P R V) n x),
    (∃! a, Represents R V n x hx a) ∧
    ∀ (a : Class R A n), Represents R V n x hx a → ∀ (B : D) (f : A ⟶ B),
      ∃ h, Represents R V n (x ≫ f) h (a ≫ Q.map (X := singlePlus A (ix n))
        (Y := singlePlus B (ix n)) (ObjectProperty.homMk ((CochainComplex.singleFunctor D (ix n)).map f)))

def connecting : Prop :=
  ∀ (E : ShortComplex D), E.ShortExact → ∀ (n : ℕ),
    (∃! d, Boundary E n d) ∧
    ∀ d, Boundary E n d → ∀ (x : (P R V).X n ⟶ E.X₃) (hx : Closed (P R V) n x)
      (a : Class R E.X₃ n), Represents R V n x hx a →
      ∀ y : (P R V).X n ⟶ E.X₂, y ≫ E.g = x →
      ∃ (z : (P R V).X (n+1) ⟶ E.X₁) (hz : Closed (P R V) (n+1) z),
        z ≫ E.f = (P R V).d (n+1) n ≫ y ∧
        Represents R V (n+1) z hz (ObjectProperty.homMk (a.hom ≫ d))

def product [MonoidalPreadditive D] [HasCoproducts.{0} D] (T : Descent D) : Prop :=
  ∀ (p q n : ℕ) (h : p+q=n) (A B : D)
    (x : (P R V).X p ⟶ A) (y : (P R V).X q ⟶ B)
    (hx : Closed (P R V) p x) (hy : Closed (P R V) q y)
    (a : Class R A p) (b : Class R B q),
    Represents R V p x hx a → Represents R V q y hy b →
    ∃ (hz : Closed (P R V) n (aw R V p q n h x y)) (c : Class R (A ⊗ B) n),
      Represents R V n _ hz c ∧ c ≫ targetMap T A B p q n h = Classes.multiply T a b

section
variable [EnoughInjectives (ModuleCat.{u} R)] [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]
  [MonoidalPreadditive (ModSheaf X R)] [HasCoproducts.{0} (ModSheaf X R)]
  (S : Descent (ModuleCat.{u} R)) (T : Descent (ModSheaf X R)) [(constantMod X R).Additive]
  (b : Derived.derive (constantMod X R) ⊣ Derived.RGamma (ModuleCat.{u} R) X)
  (e : (Derived.derive (constantMod X R)).prod (Derived.derive (constantMod X R)) ⋙
    T.derived ≅ S.derived ⋙ Derived.derive (constantMod X R))
  (s : ∀ i, gen (ModSheaf X R) i ≅ (Derived.derive (constantMod X R)).obj (generator R i))

def globalNatural : Prop :=
  ∀ (n : ℕ) (A B : D) (f : A ⟶ B) (a : Class R A n),
    ((Derived.H (ModuleCat.{u} R) X n).map f).hom (globalClass R b s a) =
      globalClass R b s (A := B) (n := n) (a ≫ (singleFunctor D (ix n)).map f)

/-- The positive roof from the lift calculation acts by the connecting
map of the actual short exact sequence after applying RΓ. -/
def globalConnecting : Prop :=
  ∀ (E : ShortComplex D) (h : E.ShortExact) (n : ℕ) d, Boundary E n d →
    ∀ a : Class R E.X₃ n,
      (((H R 0).homologySequenceδ
        ((Derived.RGamma (ModuleCat.{u} R) X).mapTriangle.obj (Derived.triangle h))
        n (n+1 : ℤ) rfl).hom (globalClass R b s a)) =
      globalClass R b s (A := E.X₁) (n := n+1) (ObjectProperty.homMk (a.hom ≫ d))

/-- Identify the output via the tensor comparison for two sheaves in
degree zero. The two inputs of the counit cup have degrees p and q. -/
def globalProduct : Prop :=
  ∀ A B : D, IsIso (targetMap T A B 0 0 0 rfl) ∧
    ∀ (p q : ℕ) (a : Class R A p) (a' : Class R B q) (c : Class R (A ⊗ B) (p+q)),
      c ≫ targetMap T A B p q (p+q) rfl = Classes.multiply T a a' →
      ((H R (↑(p+q) : ℤ)).map
        ((Derived.RGamma (ModuleCat.{u} R) X).map (targetMap T A B 0 0 0 rfl))).hom
          (globalClass R b s c) =
        Classes.recast R (Nat.cast_add (R := ℤ) p q)
          (K := (Derived.RGamma (ModuleCat.{u} R) X).obj
            (T.derived.obj ((singleFunctor D 0).obj A, (singleFunctor D 0).obj B)))
          (evalPlus R (p+q : ℤ) (cupHom R S (pair b e b.counit b.counit) p q
            (globalHom R b s a) (globalHom R b s a')))
end

/-- Use the same realization in every degree and in both comparisons.
Existence of the normalized data is the cupExists assertion of EtaCup. -/
def derivedComparison : Prop :=
  ∀ [EnoughInjectives (ModuleCat.{u} R)] [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]
    [MonoidalPreadditive D] [HasCoproducts.{0} D]
    (S : Descent (ModuleCat.{u} R)) (T : Descent D) [(constantMod X R).Additive]
    (b : Derived.derive (constantMod X R) ⊣ Derived.RGamma (ModuleCat.{u} R) X)
    (e : (Derived.derive (constantMod X R)).prod (Derived.derive (constantMod X R)) ⋙
      T.derived ≅ S.derived ⋙ Derived.derive (constantMod X R))
    (s : ∀ i, gen D i ≅ (Derived.derive (constantMod X R)).obj (generator R i))
    (w : generator R 0 ⟶ (Derived.RGamma (ModuleCat.{u} R) X).obj (gen D 0)),
    Normalized X R S T b e s → SectionOne X R w → Laws R S T b e s w →
      globalNatural X R b s ∧ globalConnecting X R b s ∧ globalProduct X R S T b e s

def roofs : Prop := ∀ (X : Scheme.{u}) (R : Type u) [Field R] [Finite R]
    {U : X.Etale} (_ : IsTerminal U) {ι : Type u} (V : ι → Over U), Cech.Covers V →
    comparison X R V ∧ connecting X R V ∧
    ∀ [MonoidalPreadditive (ModSheaf X R)] [HasCoproducts.{0} (ModSheaf X R)]
      (T : Descent (ModSheaf X R)), product X R V T

def cechCup : Prop :=
  roofs.{u} ∧ ∀ (X : Scheme.{u}) (R : Type u) [Field R] [Finite R], derivedComparison X R
end Specs.GeoVolumeTwo.EtaCechCup
