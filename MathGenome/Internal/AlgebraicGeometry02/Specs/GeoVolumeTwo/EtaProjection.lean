import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCup
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETA05
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETA02
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaForget

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory DerivedCategory.Plus
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Cup
universe u
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory

namespace GeoVolumeTwo.Etale.Projection
section
variable {C D : Type*} [Category* C] [Category* D]
  {L : C ⥤ D} {U : D ⥤ C} (a : L ⊣ U)
  {S : C × C ⥤ C} {T : D × D ⥤ D} (e : L.prod L ⋙ T ≅ S ⋙ L)

def map (K : D) (G : C) : S.obj (U.obj K,G) ⟶ U.obj (T.obj (K,L.obj G)) :=
  a.homEquiv _ _ (e.inv.app (U.obj K,G) ≫
    T.map (X := (L.obj (U.obj K),L.obj G)) (Y := (K,L.obj G)) (a.counit.app K,𝟙 _))

def Copies {I : Type} {V W : C} (i : I → (V ⟶ W)) : Prop :=
  Nonempty (IsColimit (Cofan.mk W (fun j => i j)))
end

variable (R : Type u) [Field R] [∀ X : Scheme.{u}, EnoughInjectives (ModSheaf X R)]
  {c : continuousChange.{u}} (s : System (ModuleCat.{u} R) c)
  {Z Y : Scheme.{u}} (q : Z ⟶ Y)
  [MonoidalPreadditive (ModSheaf Y R)] [HasCoproducts.{0} (ModSheaf Y R)]
  [MonoidalPreadditive (ModSheaf Z R)] [HasCoproducts.{0} (ModSheaf Z R)]
  (T : Descent (ModSheaf Y R)) (U : Descent (ModSheaf Z R))

def TensorPull (e : (s.pull q).prod (s.pull q) ⋙ U.derived ≅ T.derived ⋙ s.pull q) : Prop :=
  let F := inverseImage (ModuleCat.{u} R) q
  letI := s.add q
  ∃ (_ : F.Monoidal) (r : Q ⋙ s.pull q ≅ F.mapCochainComplexPlus ⋙ Q),
    r.inv = F.rightDerivedFunctorPlusUnit ∧ Induced F T U (Functor.LaxMonoidal.μ F) r e

/-- The basis vector v gives a map of constant sheaves from the tensor unit. -/
def vector (Y : Scheme.{u}) (W : ModuleCat.{u} R) (v : W) :
    Low.one (𝟙_ (ModSheaf Y R)) ⟶ Low.one ((constantMod Y R).obj W) :=
  (singleFunctor _ 0).map ((constantMod Y R).map
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R W v)))

def Leg {Y : Scheme.{u}} [MonoidalPreadditive (ModSheaf Y R)]
    [HasCoproducts.{0} (ModSheaf Y R)] (D : Descent (ModSheaf Y R))
    (M : DerivedCategory.Plus (ModSheaf Y R)) (W : ModuleCat.{u} R)
    (N : DerivedCategory.Plus (ModSheaf Y R)) (i : W → (M ⟶ N)) : Prop :=
  ∃ (unit : M ≅ D.derived.obj (M,Low.one (𝟙_ (ModSheaf Y R))))
    (t : D.derived.obj (M,Low.one ((constantMod Y R).obj W)) ≅ N),
    ∀ v, i v = unit.hom ≫ D.derived.map (X := (M,_)) (Y := (M,_))
      (𝟙 M,vector R Y W v) ≫ t.hom

/-- On the point and its fibre, exhibit tensor descriptions of both sums.
For each basis the base-changed projection takes each inclusion to the
pushforward of the corresponding inclusion, via proper comparison. -/
def Fibre (e : (s.pull q).prod (s.pull q) ⋙ U.derived ≅ T.derived ⋙ s.pull q)
    (K : DerivedCategory.Plus (ModSheaf Z R)) (G : ModSheaf Y R)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {B : Scheme.{u}}
    {y : Spec (.of Ω) ⟶ Y} {r : B ⟶ Z} {f : B ⟶ Spec (.of Ω)}
    (h : IsPullback r f q y) : Prop :=
  let W := (stalkMod y R).obj G
  let V := (push (ModuleCat.{u} R) c q).obj K
  let A := T.derived.obj (V,Low.one G)
  let H := U.derived.obj (K,(s.pull q).obj (Low.one G))
  let P := push (ModuleCat.{u} R) c f
  FiniteDimensional R W ∧
  Nonempty ((s.pull y).obj (Low.one G) ≅ Low.one ((constantMod _ R).obj W)) ∧
  Nonempty ((s.pull r).obj ((s.pull q).obj (Low.one G)) ≅ Low.one ((constantMod _ R).obj W)) ∧
  IsIso ((s.bc h.w).app K) ∧ IsIso ((s.bc h.w).app H) ∧
  ∃ (_ : MonoidalPreadditive (ModSheaf (Spec (.of Ω)) R))
    (_ : HasCoproducts.{0} (ModSheaf (Spec (.of Ω)) R))
    (_ : MonoidalPreadditive (ModSheaf B R)) (_ : HasCoproducts.{0} (ModSheaf B R))
    (D : Descent (ModSheaf (Spec (.of Ω)) R)) (E : Descent (ModSheaf B R))
    (i : W → ((s.pull y).obj V ⟶ (s.pull y).obj A))
    (j : W → ((s.pull r).obj K ⟶ (s.pull r).obj H)),
    Leg R D _ W _ i ∧ Leg R E _ W _ j ∧
    (∀ (n : ℕ) (b : Module.Basis (Fin n) R W),
      Copies (fun l => i (b l)) ∧ Copies (fun l => j (b l)) ∧
      Copies (fun l => P.map (j (b l)))) ∧
    ∀ v, i v ≫ (s.pull y).map (map (s.derivedAdj q) e K (Low.one G)) ≫
      (s.bc h.w).app H = (s.bc h.w).app K ≫ P.map (j v)
end GeoVolumeTwo.Etale.Projection

namespace Specs.GeoVolumeTwo.EtaProjection
open _root_.GeoVolumeTwo.Etale.Projection

def moduleComparison : Prop :=
  ∀ (R : Type u) [Field R] [Finite R] [∀ X : Scheme.{u}, EnoughInjectives (ModSheaf X R)]
    (c : continuousChange.{u}) (s : System (ModuleCat.{u} R) c)
    {X S Z Y : Scheme.{u}} {a : X ⟶ S} [IsProper a]
    {p : Z ⟶ X} {q : Z ⟶ Y} {b : Y ⟶ S}
    (h : IsPullback p q a b) (F : ModSheaf X R),
    IsIso ((s.bc h.w).app (Low.one F))

/-- Base change written directly via the pulled counit, for the same choices
of sections isomorphisms as in exteriorCup. -/
def constantComparison : Prop :=
  ∀ (R : Type u) [Field R] [Finite R] [EnoughInjectives (ModuleCat.{u} R)]
    [∀ X : Scheme.{u}, EnoughInjectives (ModSheaf X R)]
    (c : continuousChange.{u}) (s : System (ModuleCat.{u} R) c)
    (k : Type u) [Field k] [IsAlgClosed k]
    {X Y Z : Scheme.{u}} {a : X ⟶ Spec (.of k)} [IsProper a]
    {b : Y ⟶ Spec (.of k)} {p : Z ⟶ X} {q : Z ⟶ Y}
    (_ : IsPullback p q a b)
    [(constantMod X R).Additive] [(constantMod Y R).Additive] [(constantMod Z R).Additive]
    (A : derive (constantMod X R) ⊣ RGamma (ModuleCat.{u} R) X)
    (B : derive (constantMod Y R) ⊣ RGamma (ModuleCat.{u} R) Y)
    (D : derive (constantMod Z R) ⊣ RGamma (ModuleCat.{u} R) Z)
    (i : direct (ModuleCat.{u} R) c p ⋙ sections (ModuleCat.{u} R) X ≅ sections (ModuleCat.{u} R) Z)
    (j : direct (ModuleCat.{u} R) c q ⋙ sections (ModuleCat.{u} R) Y ≅ sections (ModuleCat.{u} R) Z)
    [IsIso (comparison i)] [IsIso (comparison j)],
    OnSections p R c i → OnSections q R c j →
    ∀ F : ModSheaf X R,
    let l := (conjugateIsoEquiv (A.comp (s.derivedAdj p)) D).symm (asIso (comparison i)).symm
    let r := (conjugateIsoEquiv (B.comp (s.derivedAdj q)) D).symm (asIso (comparison j)).symm
    let V := (RGamma (ModuleCat.{u} R) X).obj (Low.one F)
    IsIso ((s.derivedAdj q).homEquiv ((derive (constantMod Y R)).obj V)
      ((s.pull p).obj (Low.one F)) (r.inv.app V ≫ (pulledCounit A l).app (Low.one F)))

def projection : Prop :=
  ∀ (R : Type u) [Field R] [Finite R] [∀ X : Scheme.{u}, EnoughInjectives (ModSheaf X R)]
    (c : continuousChange.{u}) (s : System (ModuleCat.{u} R) c)
    {Z Y : Scheme.{u}} (q : Z ⟶ Y) [IsProper q]
    [MonoidalPreadditive (ModSheaf Y R)] [HasCoproducts.{0} (ModSheaf Y R)]
    [MonoidalPreadditive (ModSheaf Z R)] [HasCoproducts.{0} (ModSheaf Z R)]
    (T : Descent (ModSheaf Y R)) (U : Descent (ModSheaf Z R)),
    ∃ e : (s.pull q).prod (s.pull q) ⋙ U.derived ≅ T.derived ⋙ s.pull q,
    TensorPull R s q T U e ∧
    ∀ {X : Scheme.{u}} (p : Z ⟶ X) (F : ModSheaf X R) (G : ModSheaf Y R), constructibleMod G →
    let K := (s.pull p).obj (Low.one F)
    IsIso (Projection.map (s.derivedAdj q) e K (Low.one G)) ∧
    ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] {B : Scheme.{u}}
      {y : Spec (.of Ω) ⟶ Y} {r : B ⟶ Z} {f : B ⟶ Spec (.of Ω)}
      (h : IsPullback r f q y), Fibre R s q T U e K G h
end Specs.GeoVolumeTwo.EtaProjection
