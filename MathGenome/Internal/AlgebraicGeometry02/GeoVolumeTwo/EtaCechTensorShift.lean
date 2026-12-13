import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.CategoryTheory.Localization.Prod
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCechTensorShift
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Cup HomologicalComplex
open Functor.OplaxMonoidal Opposite
universe u
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory
namespace GeoVolumeTwo.EtaCechTensorShift
open Category DerivedCategory.Plus
variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D]
  [MonoidalPreadditive D] [HasCoproducts.{0} D]
local notation "CC" => CochainComplex D ℤ
local notation "CP" => CochainComplex.Plus D
local notation "DP" => DerivedCategory.Plus D
local notation "F" => curriedTensor D
abbrev tens (D : Type*) [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D] [HasCoproducts.{0} D] := Functor.uncurry.obj (curriedTensor D).map₂CochainComplex
local notation "U" => tens D
section
variable (x y z : ℤ) (e : y + x = z)
/- Move both shifts outside the total tensor, shifting the first input out first. -/
open CochainComplex in
def move (K L : CC) (e : y+x=z) :
    HomologicalComplex.tensorObj (K⟦x⟧) (L⟦y⟧) ≅ (HomologicalComplex.tensorObj K L)⟦z⟧ :=
  mapBifunctorShift₁Iso K (L⟦y⟧) F x ≪≫
    (CategoryTheory.shiftFunctor _ x).mapIso (mapBifunctorShift₂Iso K L F y) ≪≫
    (CategoryTheory.shiftFunctorAdd' _ y x z e).symm.app _

lemma tensorMap {K L K' L' : CC} (f : K ⟶ K') (g : L ⟶ L') (i j n : ℤ) (h : i+j=n) :
    ιTensorObj K L i j n h ≫ ((U).map (X := (K,L)) (Y := (K',L')) (f,g)).f n =
      (f.f i ⊗ₘ g.f j) ≫ ιTensorObj K' L' i j n h := by
  change ιTensorObj K L i j n h ≫ (HomologicalComplex.tensorHom f (𝟙 L) ≫ HomologicalComplex.tensorHom (𝟙 K') g).f n = _
  unfold ιTensorObj HomologicalComplex.tensorHom
  rw [comp_f, ι_mapBifunctorMap_assoc, ι_mapBifunctorMap, id_f, id_f,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app, id_comp, id_comp,
    tensorHom_def, assoc]
  rfl

include e in
lemma formula (K L : CC) (i j n : ℤ) (h : i+j=n) :
    ιTensorObj (K⟦x⟧) (L⟦y⟧) i j n h ≫ (move x y z K L e).hom.f n =
      ((i+x)*y).negOnePow • (ιTensorObj K L (i+x) (j+y) (n+z) (by omega)) := by
  open CochainComplex in
    unfold move ιTensorObj
    simp only [Iso.trans_hom, comp_f, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom,
      shiftFunctor_map_f', shiftFunctorAdd'_inv_app_f']
    erw [ι_mapBifunctorShift₁Iso_hom_f_assoc _ _ _ _ _ _ _ _ (i+x) (n+x) rfl rfl]
    simp only [shiftFunctorObjXIso, XIsoOfEq, eqToIso.hom, eqToIso.inv, eqToHom_refl,
      id_comp]
    erw [ι_mapBifunctorShift₂Iso_hom_f_assoc _ _ _ _ _ _ _ _ (j+y) (n+z) rfl (by omega)]
    simp [shiftFunctorObjXIso, XIsoOfEq, Linear.units_smul_comp]

include e in
lemma move_nat {K L K' L' : CC} (f : K ⟶ K') (g : L ⟶ L') :
    (U).map (X := (K⟦x⟧,L⟦y⟧)) (Y := (K'⟦x⟧,L'⟦y⟧)) (f⟦x⟧',g⟦y⟧') ≫ (move x y z K' L' e).hom =
    (move x y z K L e).hom ≫ ((U).map (X := (K,L)) (Y := (K',L')) (f,g))⟦z⟧' := by
  ext n : 1
  rw [comp_f, comp_f, CochainComplex.shiftFunctor_map_f']
  apply mapBifunctor.hom_ext
  intro i j h
  change i+j=n at h
  erw [← assoc, tensorMap, assoc, formula]
  conv_rhs => erw [← assoc, formula, Linear.units_smul_comp, tensorMap]
  rw [Linear.comp_units_smul]
  rfl

local notation "J" => CochainComplex.singleFunctor D
local notation "I" => singleObjXSelf (ComplexShape.up ℤ)
abbrev backShift (A : D) (i m : ℤ) (hi : x+i=m) :=
  ((CochainComplex.singleFunctors D).shiftIso x i m hi).inv.app A

omit [MonoidalCategory D] [MonoidalPreadditive D] [HasCoproducts.{0} D] in
lemma single_back (A : D) (i m : ℤ) (hi : x+i=m) (r : ℤˣ) :
    (I i A).inv ≫ (r • backShift x A i m hi).f i =
      r • ((I m A).inv ≫ (CochainComplex.shiftFunctorObjXIso ((J m).obj A) x i m
        (by rw [add_comm, hi])).inv) := by
  simp [backShift, singleObjXSelf, singleObjXIsoOfEq, CochainComplex.shiftFunctorObjXIso,
    XIsoOfEq, CochainComplex.singleFunctors, units_smul_f_apply, Linear.comp_units_smul]

omit [HasCoproducts.{0} D] in
lemma weights {A B C E : D} (f : A ⟶ B) (g : C ⟶ E) (r s : ℤˣ) :
    ((r • f) ⊗ₘ (s • g)) = (r*s) • (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def]
  change (tensorRight C).map (r • f) ≫ (tensorLeft B).map (s • g) = _
  rw [Functor.map_units_smul, Functor.map_units_smul, Linear.units_smul_comp, Linear.comp_units_smul, mul_smul]
  rfl
include e in
lemma singles {A B C : D} (d : C ⟶ A ⊗ B)
    (i j n m l k : ℤ) (h : i+j=n) (h' : m+l=k)
    (hi : x+i=m) (hj : y+j=l) (hn : z+n=k)
    (r s t : ℤˣ) (ht : r*s*(m*y).negOnePow = t)
    (f : (J k).obj C ⟶ HomologicalComplex.tensorObj ((J m).obj A) ((J l).obj B))
    (g : (J n).obj C ⟶ HomologicalComplex.tensorObj ((J i).obj A) ((J j).obj B))
    (hf : (I k C).inv ≫ f.f k = d ≫ ((I m A).inv ⊗ₘ (I l B).inv) ≫ ιTensorObj _ _ m l k h')
    (hg : (I n C).inv ≫ g.f n = d ≫ ((I i A).inv ⊗ₘ (I j B).inv) ≫ ιTensorObj _ _ i j n h) :
    g ≫ (U).map (X := ((J i).obj A,(J j).obj B))
      (Y := (((J m).obj A)⟦x⟧,((J l).obj B)⟦y⟧))
      (r • backShift x A i m hi,s • backShift y B j l hj) ≫
        (move x y z ((J m).obj A) ((J l).obj B) e).hom =
    (t • backShift z C n k hn) ≫ f⟦z⟧' := by
  obtain rfl : m = i+x := by omega
  obtain rfl : l = j+y := by omega
  obtain rfl : k = n+z := by omega
  apply from_single_hom_ext
  rw [← cancel_epi (I n C).inv, comp_f, comp_f, comp_f, ← assoc, hg,
    assoc, assoc, ← assoc (ιTensorObj ..), tensorMap, assoc]
  erw [formula x y z e ((J (i+x)).obj A) ((J (j+y)).obj B),
    tensorHom_comp_tensorHom_assoc, single_back, single_back, ← assoc (I n C).inv, single_back]
  simp only [CochainComplex.shiftFunctorObjXIso, XIsoOfEq, eqToIso.inv, eqToHom_refl,
    comp_id, CochainComplex.shiftFunctor_map_f', Linear.units_smul_comp, hf, ← ht,
    weights, Linear.comp_units_smul, mul_smul]
  rw [smul_comm _ r, smul_comm _ s]

attribute [local semireducible] ObjectProperty.hasShift ObjectProperty.commShiftι
variable (T : Descent D)
abbrev sh (K : CP × CP) := (K.1⟦x⟧, K.2⟦y⟧)
/-- The tensor shift comparison lifted back to bounded-below complexes. -/
def bm (e : y+x=z) (K : CP × CP) :
    T.bounded.obj (sh x y K) ≅ (T.bounded.obj K)⟦z⟧ :=
  (CochainComplex.Plus.fullyFaithfulι D).preimageIso
    (T.total.app (sh x y K) ≪≫ move x y z K.1.obj K.2.obj e ≪≫
      (shiftFunctor _ z).mapIso (T.total.symm.app K))

include e in
lemma bm_hom (K : CP × CP) :
    ((bm x y z T e K).hom).hom =
      T.total.hom.app (sh x y K) ≫ (move x y z K.1.obj K.2.obj e).hom ≫
        (T.total.inv.app K)⟦z⟧' :=
  (CochainComplex.Plus.fullyFaithfulι D).map_preimage
    (X := T.bounded.obj (sh x y K)) (Y := (T.bounded.obj K)⟦z⟧)
    (T.total.app (sh x y K) ≪≫ move x y z K.1.obj K.2.obj e ≪≫
      (shiftFunctor _ z).mapIso (T.total.symm.app K)).hom

include e in
lemma bm_nat {K L : CP × CP} (f : K ⟶ L) :
    T.bounded.map (X := sh x y K) (Y := sh x y L) (f.1⟦x⟧',f.2⟦y⟧') ≫
      (bm x y z T e L).hom = (bm x y z T e K).hom ≫ (T.bounded.map f)⟦z⟧' := by
  apply ObjectProperty.hom_ext
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    bm_hom, bm_hom, assoc, assoc]
  erw [T.total.hom.naturality_assoc, ← assoc ((totalTensor D).map _), move_nat x y z e f.1.hom f.2.hom, assoc,
    ← Functor.map_comp]
  change _ = _ ≫ _ ≫ _ ≫ (shiftFunctor CC z).map ((T.bounded ⋙ CochainComplex.Plus.ι D).map f)
  erw [← Functor.map_comp, T.total.inv.naturality f]

local notation "P" => Functor.prod (Q (C := D)) (Q (C := D))
local notation "H" => Functor.prod (shiftFunctor (DerivedCategory.Plus D) x) (shiftFunctor (DerivedCategory.Plus D) y)
abbrev twist (K : CP × CP) :
    (H).obj ((P).obj K) ⟶ (P).obj (sh x y K) :=
  ((Q.commShiftIso x).inv.app K.1, (Q.commShiftIso y).inv.app K.2)

/-- Shift comparison on a pair of localized complexes. -/
def dm (e : y+x=z) (K : CP × CP) :
    ((H) ⋙ T.derived).obj ((P).obj K) ⟶ (T.derived ⋙ shiftFunctor _ z).obj ((P).obj K) :=
  T.derived.map (twist x y K) ≫ T.comparison.hom.app (sh x y K) ≫
    Q.map (bm x y z T e K).hom ≫ (Q.commShiftIso z).hom.app (T.bounded.obj K) ≫
      (T.comparison.inv.app K)⟦z⟧'

include e in
lemma dm_nat {K L : CP × CP} (f : K ⟶ L) :
    ((H) ⋙ T.derived).map ((P).map f) ≫ dm x y z T e L =
      dm x y z T e K ≫ (T.derived ⋙ shiftFunctor _ z).map ((P).map f) := by
  let g : sh x y K ⟶ sh x y L := (f.1⟦x⟧', f.2⟦y⟧')
  have hg : (H).map ((P).map f) ≫ twist x y L = twist x y K ≫ (P).map g := by
    exact Prod.ext ((Q.commShiftIso x).inv.naturality f.1) ((Q.commShiftIso y).inv.naturality f.2)
  unfold dm
  rw [Functor.comp_map, Functor.comp_map, ← Functor.map_comp_assoc, hg, Functor.map_comp, assoc]
  erw [T.comparison.hom.naturality_assoc g]
  rw [Functor.comp_map, ← Functor.map_comp_assoc, bm_nat x y z e T f, Functor.map_comp, assoc]
  erw [Functor.commShiftIso_hom_naturality_assoc]
  simp only [assoc]
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun a => _ ≫ _ ≫ _ ≫ _ ≫ (shiftFunctor DP z).map a) (T.comparison.inv.naturality f)

include e in
/- Full faithfulness of precomposition with the product localization extends
    the comparison to arbitrary derived morphisms between these objects. -/
lemma natural {K L : CP × CP} (f : (P).obj K ⟶ (P).obj L) :
    ((H) ⋙ T.derived).map f ≫ dm x y z T e L =
      dm x y z T e K ≫ (T.derived ⋙ shiftFunctor _ z).map f := by
  let W := CochainComplex.Plus.quasiIso D
  have : W.ContainsIdentities := by unfold W CochainComplex.Plus.quasiIso; infer_instance
  let A := Localization.fullyFaithfulWhiskeringLeft (P) (W.prod W) DP
  let a : (P) ⋙ ((H) ⋙ T.derived) ⟶ (P) ⋙ (T.derived ⋙ shiftFunctor _ z) :=
    { app := dm x y z T e
      naturality := fun _ _ g => dm_nat x y z e T g }
  let b := A.preimage (X := (H) ⋙ T.derived) (Y := T.derived ⋙ shiftFunctor _ z) a
  have hb (X : CP × CP) : b.app ((P).obj X) = dm x y z T e X :=
    NatTrans.congr_app (A.map_preimage (X := (H) ⋙ T.derived)
      (Y := T.derived ⋙ shiftFunctor _ z) a) X
  rw [← hb, ← hb, b.naturality]

include e in
lemma dm_iso (K : CP × CP) : IsIso (dm x y z T e K) := by
  have : IsIso (twist x y K) := by
    refine ⟨⟨((Q.commShiftIso x).hom.app K.1,(Q.commShiftIso y).hom.app K.2), ?_, ?_⟩⟩
    · exact Prod.ext (Iso.inv_hom_id_app _ _) (Iso.inv_hom_id_app _ _)
    · exact Prod.ext (Iso.hom_inv_id_app _ _) (Iso.hom_inv_id_app _ _)
  unfold dm
  infer_instance
open GeoVolumeTwo.Etale.CechCup
abbrev bs (A : D) (i m : ℤ) (hi : x+i=m) (r : ℤˣ) :
    singlePlus A i ⟶ (singlePlus A m)⟦x⟧ :=
  ObjectProperty.homMk (r • backShift x A i m hi)

abbrev ds (A : D) (i m : ℤ) (hi : x+i=m) (r : ℤˣ) :
    Q.obj (singlePlus A i) ⟶ (Q.obj (singlePlus A m))⟦x⟧ :=
  r • ((singleFunctors D).shiftIso x i m hi).inv.app A

omit [MonoidalCategory D] [MonoidalPreadditive D] [HasCoproducts.{0} D] in
lemma ds_eq (A : D) (i m : ℤ) (hi : x+i=m) (r : ℤˣ) :
    ds x A i m hi r = Q.map (bs x A i m hi r) ≫ (Q.commShiftIso x).hom.app (singlePlus A m) := by
  have h := NatTrans.shift_app_comm (QCompιIso D).hom x (singlePlus A m)
  simp only [Functor.commShiftIso_comp_hom_app, QCompιIso_hom_app] at h
  erw [CategoryTheory.Functor.map_id, comp_id, id_comp] at h
  apply ι.map_injective
  rw [ds, Functor.map_units_smul, Functor.map_comp, ← cancel_mono ((ι.commShiftIso x).hom.app _),
    assoc, h, Linear.units_smul_comp]
  have hiι : ( (CochainComplex.Plus.ι D).commShiftIso x).hom.app (singlePlus A m) =
      𝟙 ((singlePlus A m).obj⟦x⟧) := rfl
  have hiD : (ι.commShiftIso x).hom.app (Q.obj (singlePlus A m)) =
      𝟙 ((Q.obj (singlePlus A m)).obj⟦x⟧) := rfl
  erw [hiι, CategoryTheory.Functor.map_id, id_comp, hiD, comp_id]
  change _ = DerivedCategory.Q.map (r • backShift x A i m hi) ≫ _
  rw [Functor.map_units_smul, Linear.units_smul_comp]
  congr 1
  rw [← cancel_epi (ι.map (((singleFunctors D).shiftIso x i m hi).hom.app A)),
    ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  unfold singleFunctors
  rw [SingleFunctors.map_lift_shiftIso_hom_app]
  erw [hiD, id_comp, CategoryTheory.Functor.map_id, id_comp, comp_id]
  let w := (CochainComplex.singleFunctors D).shiftIso x i m hi
  change _ = (𝟙 _ ≫ (DerivedCategory.Q.commShiftIso x).inv.app ((J m).obj A) ≫
    𝟙 _ ≫ DerivedCategory.Q.map (w.hom.app A)) ≫ DerivedCategory.Q.map (w.inv.app A) ≫
      (DerivedCategory.Q.commShiftIso x).hom.app ((J m).obj A)
  erw [id_comp, id_comp, assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, id_comp, Iso.inv_hom_id_app]
  rfl

def put {K : CP × CP} {M : CP} (f : M.obj ⟶ (totalTensor D).obj K) : M ⟶ T.bounded.obj K :=
  ObjectProperty.homMk (f ≫ T.total.inv.app K)

include e in
lemma put_nat {K L : CP × CP} {M N : CP}
    (f : M.obj ⟶ (totalTensor D).obj K) (g : N.obj ⟶ (totalTensor D).obj L)
    (a : L ⟶ sh x y K) (b : N ⟶ M⟦z⟧)
    (h : g ≫ (totalTensor D).map a ≫ (move x y z K.1.obj K.2.obj e).hom = b.hom ≫ f⟦z⟧') :
    put T g ≫ T.bounded.map a ≫ (bm x y z T e K).hom = b ≫ (put T f)⟦z⟧' := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, put, ObjectProperty.homMk_hom, bm_hom, assoc]
  erw [T.total.hom.naturality_assoc, Iso.inv_hom_id_app_assoc, ← assoc ((totalTensor D).map a), ← assoc g, h]
  rw [assoc, ← Functor.map_comp]
  rfl

def entry (K : CP × CP) (M : CP) (f : M.obj ⟶ (totalTensor D).obj K) :
    Q.obj M ⟶ T.derived.obj ((P).obj K) :=
  Q.map (put T (K := K) (M := M) f) ≫ T.comparison.inv.app K

include e in
lemma entry_nat {K L : CP × CP} {M N : CP}
    (f : M.obj ⟶ (totalTensor D).obj K) (g : N.obj ⟶ (totalTensor D).obj L)
    (a : L ⟶ sh x y K) (b : N ⟶ M⟦z⟧)
    (h : g ≫ (totalTensor D).map a ≫ (move x y z K.1.obj K.2.obj e).hom = b.hom ≫ f⟦z⟧')
    (u : (P).obj L ⟶ (H).obj ((P).obj K)) (hu : u ≫ twist x y K = (P).map a) :
    entry T L N g ≫ T.derived.map u ≫ dm x y z T e K =
      (Q.map b ≫ (Q.commShiftIso z).hom.app M) ≫ (entry T K M f)⟦z⟧' := by
  unfold entry dm
  rw [assoc, ← Functor.map_comp_assoc, hu]
  erw [T.comparison.hom.naturality_assoc a, Iso.inv_hom_id_app_assoc]
  rw [Functor.comp_map, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    assoc, put_nat x y z e T f g a b h, Functor.map_comp, assoc, Functor.commShiftIso_hom_naturality_assoc,
    assoc, Functor.map_comp]
include e in
lemma entry_single {A B C : D} (d : C ⟶ A ⊗ B)
    (i j n m l k : ℤ) (h : i+j=n) (h' : m+l=k)
    (hi : x+i=m) (hj : y+j=l) (hn : z+n=k)
    (r s t : ℤˣ) (ht : r*s*(m*y).negOnePow = t)
    (f : (J k).obj C ⟶ HomologicalComplex.tensorObj ((J m).obj A) ((J l).obj B))
    (g : (J n).obj C ⟶ HomologicalComplex.tensorObj ((J i).obj A) ((J j).obj B))
    (hf : (I k C).inv ≫ f.f k = d ≫ ((I m A).inv ⊗ₘ (I l B).inv) ≫ ιTensorObj _ _ m l k h')
    (hg : (I n C).inv ≫ g.f n = d ≫ ((I i A).inv ⊗ₘ (I j B).inv) ≫ ιTensorObj _ _ i j n h) :
    entry T (singlePlus A i, singlePlus B j) (singlePlus C n) g ≫
      T.derived.map (X := (Q.obj (singlePlus A i), Q.obj (singlePlus B j)))
        (Y := ((Q.obj (singlePlus A m))⟦x⟧,(Q.obj (singlePlus B l))⟦y⟧))
        (ds x A i m hi r, ds y B j l hj s) ≫
      dm x y z T e (singlePlus A m,singlePlus B l) =
    ds z C n k hn t ≫ (entry T (singlePlus A m,singlePlus B l) (singlePlus C k) f)⟦z⟧' := by
  rw [ds_eq z]
  refine entry_nat x y z e T (K := (singlePlus A m,singlePlus B l))
    (L := (singlePlus A i,singlePlus B j)) (M := singlePlus C k) (N := singlePlus C n)
    f g (bs x A i m hi r,bs y B j l hj s) (bs z C n k hn t) ?_ (ds x A i m hi r, ds y B j l hj s) ?_
  · exact singles x y z e d i j n m l k h h' hi hj hn r s t ht f g hf hg
  · apply Prod.ext
    · change ds x A i m hi r ≫ (Q.commShiftIso x).inv.app (singlePlus A m) = Q.map _
      erw [ds_eq, assoc, Iso.hom_inv_id_app, comp_id]
    · change ds y B j l hj s ≫ (Q.commShiftIso y).inv.app (singlePlus B l) = Q.map _
      erw [ds_eq, assoc, Iso.hom_inv_id_app, comp_id]
end
variable (T : Descent D)
open GeoVolumeTwo.Etale.CechCup
local notation "P" => Functor.prod (Q (C := D)) (Q (C := D))
def sign (n : ℕ) : ℤˣ := ((n * (n+1) / 2 : ℕ) : ℤ).negOnePow

lemma sign_succ (n : ℕ) : sign (n+1) = sign n * (-(n : ℤ).negOnePow) := by
  have h : (n+1)*(n+1+1) = n*(n+1) + 2*(n+1) := by ring
  unfold sign
  rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.cast_add, Nat.cast_add,
    Nat.cast_one, Int.negOnePow_add, Int.negOnePow_succ]

lemma sign_add (p q : ℕ) :
    sign (p+q) = sign p * sign q * ((p : ℤ) * q).negOnePow := by
  induction q with
  | zero => simp [sign]
  | succ q ih =>
    rw [← Nat.add_assoc, sign_succ, ih, sign_succ q, Nat.cast_add, Int.negOnePow_add,
      Nat.cast_succ, mul_add, mul_one, Int.negOnePow_add]
    simp only [neg_mul, mul_neg]
    congr 1
    ac_rfl

abbrev origin (D : Type*) [Category* D] [Abelian D] [MonoidalCategory D] (p : ℕ) :=
  ds (ix p) (𝟙_ D) p 0 (by unfold ix; omega) 1

abbrev endpoint (A : D) (p : ℕ) :=
  ds (ix p) A 0 (ix p) (add_zero _) (sign p)

omit [MonoidalCategory D] [MonoidalPreadditive D] [HasCoproducts.{0} D] in
lemma endpoint_iso (A : D) (p : ℕ) : IsIso (endpoint A p) := by
  let w := (singleFunctors D).shiftIso (ix p) 0 (ix p) (add_zero _)
  refine ⟨⟨(sign p)⁻¹ • w.hom.app A, ?_, ?_⟩⟩
  · change (sign p • w.inv.app A) ≫ _ = _
    rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_inv_smul, Iso.inv_hom_id_app]
    rfl
  · change _ ≫ (sign p • w.inv.app A) = _
    rw [Linear.units_smul_comp, Linear.comp_units_smul, inv_smul_smul, Iso.hom_inv_id_app]
    rfl

lemma diag (p q : ℕ) (e : ix q + ix p = ix (p+q)) :
    delta D T p q ≫ T.derived.map (X := (gen D p,gen D q))
        (Y := ((gen D 0)⟦ix p⟧,(gen D 0)⟦ix q⟧)) (origin D p,origin D q) ≫
      dm (ix p) (ix q) (ix (p+q)) T e (singlePlus (𝟙_ D) 0,singlePlus (𝟙_ D) 0) =
    ds (ix (p+q)) (𝟙_ D) (p+q : ℤ) 0 (by unfold ix; omega) 1 ≫
      (delta D T 0 0)⟦ix (p+q)⟧' := by
  exact entry_single _ _ _ e T (λ_ (𝟙_ D)).inv p q (p+q : ℤ) 0 0 0 rfl rfl
    (by unfold ix; omega) (by unfold ix; omega) (by unfold ix; omega)
    1 1 1 (by simp) (Cup.insert D 0 0) (Cup.insert D p q)
    (by erw [Cup.insert, mkHomFromSingle_f, Iso.inv_hom_id_assoc]; rfl)
    (by erw [Cup.insert, mkHomFromSingle_f, Iso.inv_hom_id_assoc])

lemma pair (A B : D) (p q : ℕ) (e : ix q + ix p = ix (p+q)) :
    targetMap T A B 0 0 0 rfl ≫ T.derived.map
        (X := (Q.obj (singlePlus A 0),Q.obj (singlePlus B 0)))
        (Y := ((Q.obj (singlePlus A (ix p)))⟦ix p⟧,(Q.obj (singlePlus B (ix q)))⟦ix q⟧))
        (endpoint A p,endpoint B q) ≫
      dm (ix p) (ix q) (ix (p+q)) T e (singlePlus A (ix p),singlePlus B (ix q)) =
    endpoint (A ⊗ B) (p+q) ≫ (targetMap T A B p q (p+q) rfl)⟦ix (p+q)⟧' := by
  exact entry_single _ _ _ e T (𝟙 (A ⊗ B)) 0 0 0 (ix p) (ix q) (ix (p+q)) rfl
    (by omega) (add_zero _) (add_zero _) (add_zero _)
    (sign p) (sign q) (sign (p+q)) (by rw [sign_add]; simp [ix])
    (insertPair A B p q (p+q) rfl) (insertPair A B 0 0 0 rfl)
    (by erw [insertPair, mkHomFromSingle_f, Iso.inv_hom_id_assoc, id_comp])
    (by erw [insertPair, mkHomFromSingle_f, Iso.inv_hom_id_assoc, id_comp]; rfl)

section
variable (x y z : ℤ) (e : y+x=z)
local notation "H" => Functor.prod (shiftFunctor (DerivedCategory.Plus D) x) (shiftFunctor (DerivedCategory.Plus D) y)
include e in
lemma transport {K L : CP × CP} {E G : DP × DP} {M N R S : DP}
    (a : (P).obj K ⟶ (P).obj L) (a' : E ⟶ G)
    (b : M ⟶ N) (b' : R ⟶ S)
    (d : M ⟶ T.derived.obj ((P).obj K)) (g : N ⟶ T.derived.obj ((P).obj L))
    (d' : R ⟶ T.derived.obj E) (g' : S ⟶ T.derived.obj G)
    (u : E ⟶ (H).obj ((P).obj K)) (v : G ⟶ (H).obj ((P).obj L)) [IsIso v]
    (r : R ⟶ M⟦z⟧) (s : S ⟶ N⟦z⟧)
    (ha : a' ≫ v = u ≫ (H).map a) (hb : b' ≫ s = r ≫ b⟦z⟧')
    (hd : d' ≫ T.derived.map u ≫ dm x y z T e K = r ≫ d⟦z⟧')
    (hg : g' ≫ T.derived.map v ≫ dm x y z T e L = s ≫ g⟦z⟧')
    (hc : b ≫ g = d ≫ T.derived.map a) :
    b' ≫ g' = d' ≫ T.derived.map a' := by
  have := dm_iso x y z e T L
  rw [← cancel_mono (T.derived.map v), ← cancel_mono (dm x y z T e L)]
  simp only [assoc]
  rw [hg, ← assoc, hb, assoc, ← Functor.map_comp, hc, Functor.map_comp,
    ← Functor.map_comp_assoc, ha, Functor.map_comp, assoc]
  erw [natural x y z e T a, ← assoc (T.derived.map u), ← assoc d', hd, assoc]
  rfl
end

omit [MonoidalPreadditive D] [HasCoproducts.{0} D] in
lemma cast_origin (p q : ℕ) :
    eqToHom (congrArg (gen D) (Nat.cast_add (R := ℤ) p q)) ≫
      ds (ix (p+q)) (𝟙_ D) (p+q : ℤ) 0 (by unfold ix; omega) 1 = origin D (p+q) := by
  have aux (i j : ℤ) (h : i = j) (w : ℤ) (hw : w+i=0) :
      eqToHom (congrArg (gen D) h) ≫ ds w (𝟙_ D) j 0 (by omega) 1 =
        ds w (𝟙_ D) i 0 hw 1 := by
    subst j
    rw [eqToHom_refl, id_comp]
  exact aux _ _ (Nat.cast_add (R := ℤ) p q) _ (neg_add_cancel _)

abbrev Cl (A : D) (n : ℕ) := gen D 0 ⟶ Q.obj (singlePlus A (ix n))
def rotate {A : D} {n : ℕ} (a : Cl A n) : gen D n ⟶ Q.obj (singlePlus A 0) :=
  sign n • (((singleFunctors D).shiftIso (ix n) n 0 (neg_add_cancel _)).inv.app (𝟙_ D) ≫
      a⟦ix n⟧' ≫ ((singleFunctors D).shiftIso (ix n) 0 (ix n) (add_zero _)).hom.app A)

omit [MonoidalPreadditive D] [HasCoproducts.{0} D] in
lemma rotate_eq {A : D} {n : ℕ} (a : Cl A n) :
    rotate a ≫ endpoint A n = origin D n ≫ a⟦ix n⟧' := by
  unfold rotate endpoint origin ds
  erw [one_smul, Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
    Int.units_mul_self, one_smul, assoc, assoc, Iso.hom_inv_id_app, comp_id]

lemma product {A B : D} (p q : ℕ) (a : Cl A p) (b : Cl B q) (c : Cl (A ⊗ B) (p+q))
    (hc : c ≫ targetMap T A B p q (p+q) rfl = Classes.multiply T a b) :
    rotate c ≫ targetMap T A B 0 0 0 rfl =
      eqToHom (congrArg (gen D) (Nat.cast_add (R := ℤ) p q)) ≫
        Classes.multiply T (rotate a) (rotate b) := by
  have e : ix q + ix p = ix (p+q) := by unfold ix; omega
  have hv : IsIso (show (Q.obj (singlePlus A 0),Q.obj (singlePlus B 0)) ⟶
      ((Q.obj (singlePlus A (ix p)))⟦ix p⟧,(Q.obj (singlePlus B (ix q)))⟦ix q⟧)
      from (endpoint A p,endpoint B q)) :=
    (isIso_prod_iff _ _).mpr ⟨endpoint_iso A p,endpoint_iso B q⟩
  unfold Classes.multiply
  rw [← assoc]
  refine transport T _ _ _ e
    (K := (singlePlus (𝟙_ D) 0,singlePlus (𝟙_ D) 0))
    (L := (singlePlus A (ix p),singlePlus B (ix q)))
    (E := (gen D p,gen D q)) (G := (Q.obj (singlePlus A 0),Q.obj (singlePlus B 0)))
    (M := gen D 0) (N := Q.obj (singlePlus (A ⊗ B) (ix (p+q))))
    (R := gen D (↑(p+q : ℕ))) (S := Q.obj (singlePlus (A ⊗ B) 0))
    (a,b) (rotate a,rotate b) c (rotate c) (delta D T 0 0) (targetMap T A B p q (p+q) rfl)
    (eqToHom (congrArg (gen D) (Nat.cast_add (R := ℤ) p q)) ≫ delta D T p q)
    (targetMap T A B 0 0 0 rfl)
    (origin D p,origin D q) (endpoint A p,endpoint B q)
    (origin D (p+q)) (endpoint (A ⊗ B) (p+q))
    (Prod.ext (rotate_eq a) (rotate_eq b)) (rotate_eq c) ?_ (pair T A B p q e) hc
  rw [assoc, diag T p q e, ← assoc, cast_origin]

theorem signedProduct : Specs.GeoVolumeTwo.EtaCechTensorShift.signedProduct.{u} := by
  intro X R _ _ _ _ T A B p q a b c hc
  exact product T (A := A) (B := B) p q a b c hc

end GeoVolumeTwo.EtaCechTensorShift
