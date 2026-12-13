import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaForget
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaDerived
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCech

open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice GeoVolumeTwo.Etale.Derived
universe u
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

open GeoVolumeTwo.Etale.Coefficients GeoVolumeTwo.Etale.Cech
namespace GeoVolumeTwo.EtaForget

section
variable (R : Type u) [CommRing R] (X : Scheme.{u})
open EtaImages

lemma stalks : JointlyReflectIsomorphisms (fun s : Geom X => EtaImages.fiber AddCommGrpCat.{u} s) := by
  refine ⟨?_⟩
  intro F G f h
  exact (EtaStalk.isoAb X f).mpr fun K _ _ s => h ⟨K,s⟩

instance dropLex : PreservesFiniteLimits (drop R X) := by
  have hc (s : Geom X) : PreservesFiniteLimits (drop R X ⋙ EtaImages.fiber AddCommGrpCat.{u} s) :=
    preservesFiniteLimits_of_natIso
      ((Scheme.pointSmallEtale s.pt).sheafFiberCompIso (underlying R)).symm
  refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} h => ⟨?_⟩⟩⟩⟩
  exact (stalks X).jointlyReflectsLimit (fun s =>
    isLimitOfPreserves (drop R X ⋙ EtaImages.fiber AddCommGrpCat.{u} s) h)

instance dropRex : PreservesFiniteColimits (drop R X) := by
  have hc (s : Geom X) : PreservesFiniteColimits (drop R X ⋙ EtaImages.fiber AddCommGrpCat.{u} s) :=
    preservesFiniteColimits_of_natIso
      ((Scheme.pointSmallEtale s.pt).sheafFiberCompIso (underlying R)).symm
  refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} h => ⟨?_⟩⟩⟩⟩
  exact (stalks X).jointlyReflectsColimit (fun s =>
    isColimitOfPreserves (drop R X ⋙ EtaImages.fiber AddCommGrpCat.{u} s) h)

theorem exactForget : Specs.GeoVolumeTwo.EtaForget.exactForget.{u} :=
  fun R _ => ⟨EtaDerived.exactUnit (underlying R), fun X => EtaDerived.exactUnit (drop R X)⟩

end

open DerivedCategory.Plus

section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
  {F : C ⥤ D} {G : D ⥤ E} {J : C ⥤ E} [F.Additive] [G.Additive] [J.Additive]

lemma compareOnInjectives (e : F ⋙ G ≅ J)
    (h : ∀ K : CochainComplex.Plus C, (∀ i, Injective (K.obj.X i)) →
      IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K))) :
    IsIso (comparison e) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  obtain ⟨n, hn⟩ := X.property
  have := (X.isGE_ι_obj_iff n).mp hn
  obtain ⟨L, _, ⟨i⟩⟩ := exists_injective_nonempty_iso X n
  rw [← NatTrans.isIso_app_iff_of_iso _ i]
  let K := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  have hK (j : ℤ) : Injective (K.obj.X j) := (L.obj.X j).property
  unfold comparison
  apply Functor.isIso_natTransOfIsRightDerivedFunctorComp_app
  · exact EtaDerived.unitIso J K
  · exact EtaDerived.unitIso F K
  · exact h K hK

lemma compareExact (e : F ⋙ G ≅ J) (h : IsIso G.rightDerivedFunctorPlusUnit) :
    IsIso (comparison e) :=
  compareOnInjectives e fun K _ => by infer_instance
end

theorem afterSectionsIso (R : Type u) [CommRing R] (X : Scheme.{u}) :
    IsIso (afterSections R X) :=
  compareExact _ (exactForget R).1

theorem afterPushIso (R : Type u) [CommRing R] (c : continuousChange.{u})
    {X Y : Scheme.{u}} (f : X ⟶ Y) : IsIso (afterPush R c f) :=
  compareExact _ ((exactForget R).2 Y)

section
open AlgebraicTopology Preadditive
open scoped Simplicial
variable {R : Type u} [CommRing R] {X : Scheme.{u}} {U : X.Etale}
  {ι : Type u} (V : ι → Over U) (F : ModSheaf X R)

private abbrev factors (n : ℕ) :=
  fun a : Fin (n+1) → ι => F.obj.obj (op (intersection V n a))

private abbrev nerve {A : Type (u+1)} [Category.{u} A] [HasProducts.{u} A]
    (P : X.Etaleᵒᵖ ⥤ A) :=
  (FormalCoproduct.cosimplicialObjectFunctor
    (FormalCoproduct.mk _ V).cech).obj ((Over.forget U).op ⋙ P)

lemma cofaceCompatibility {m n : SimplexCategory} (f : m ⟶ n) :
    piComparison (underlying R) (factors V F m.len) ≫
      (nerve V ((drop R X).obj F).obj).map f =
    (underlying R).map ((nerve V F.obj).map f) ≫
      piComparison (underlying R) (factors V F n.len) := by
  apply Pi.hom_ext
  intro a
  erw [Category.assoc, Category.assoc, piComparison_comp_π, ← Functor.map_comp]
  dsimp only [nerve,FormalCoproduct.cosimplicialObjectFunctor]
  erw [Pi.lift_comp_π, Pi.lift_comp_π, piComparison_comp_π_assoc, Functor.map_comp]
  rfl

def cochainIso : ((underlying R).mapHomologicalComplex (.up ℕ)).obj (cochains V F.obj) ≅
    cochains V ((drop R X).obj F).obj := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n => asIso (piComparison (underlying R) (factors V F n))) ?_
  rintro i j (h : i + 1 = j)
  subst j
  change piComparison (underlying R) (factors V F i) ≫
    (AlternatingCofaceMapComplex.obj (nerve V ((drop R X).obj F).obj)).d i (i+1) =
    (underlying R).map ((AlternatingCofaceMapComplex.obj (nerve V F.obj)).d i (i+1)) ≫ _
  simp only [AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
    AlternatingCofaceMapComplex.objD, Functor.map_sum, comp_sum, sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  rw [comp_zsmul, Functor.map_zsmul, zsmul_comp]
  exact congrArg (fun z => (-1 : ℤ) ^ (a : ℕ) • z)
    (cofaceCompatibility V F (SimplexCategory.δ a))

lemma rowExact (n : ℕ) (h : (cochains V F.obj).ExactAt n) :
    (cochains V ((drop R X).obj F).obj).ExactAt n := by
  apply (exactAt_iff_of_quasiIsoAt (cochainIso V F).hom n).mp
  exact ShortComplex.Exact.map h (underlying R)

end

lemma allBasis (X : Scheme.{u}) : basis (fun _ : X.Etale => True) false := by
  intro U _ S hS
  obtain ⟨ι, V, g, rfl⟩ := S.exists_eq_ofArrows
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff] at hS
  have h (x : U.left) : ∃ i, x ∈ Set.range (g i).left :=
    Set.mem_iUnion.mp (hS.ge (Set.mem_univ x))
  choose i hi using h
  refine ⟨U.left, fun x => Over.mk (g (i x)), ?_, by simp, ?_,
    fun _ => trivial, fun _ _ => trivial⟩
  · apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
    exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x,hi x⟩
  · intro x
    exact (Sieve.mem_ofArrows_iff ..).mpr ⟨i x, 𝟙 _, by simp⟩

theorem acyclic : Specs.GeoVolumeTwo.EtaForget.acyclic.{u} := by
  intro R _ X F _ U n hn
  refine EtaCech.acyclicAb X ((drop R X).obj F) _ false (allBasis X) ?_ U trivial n hn
  intro W _ ι V hV _ _ _ q hq
  exact rowExact V F q (EtaCech.rowsMod R X F V hV q hq)

section
variable (R : Type u) [CommRing R] {X Y : Scheme.{u}} (F : ModSheaf X R) [Injective F]

lemma sectionsAcyclic (n : ℕ) (hn : 0 < n) :
    IsZero ((H AddCommGrpCat.{u} X n).obj ((drop R X).obj F)) := by
  let U : X.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X) (by infer_instance)
  exact (acyclic R X F U n hn).of_iso
    ((EtaSlice.higherPost (inclusion AddCommGrpCat.{u} X) (atObject _ U) n).app _)

lemma pushAcyclic (c : continuousChange.{u}) (f : X ⟶ Y) (n : ℕ) (hn : 0 < n) :
    IsZero ((Rq (A := AddCommGrpCat.{u}) c f n).obj ((drop R X).obj F)) := by
  have hz : IsZero ((relative AddCommGrpCat.{u} f n).obj ((drop R X).obj F)) :=
    (Functor.isZero_iff _).mpr fun V => acyclic R X F ((change f).obj V.unop) n hn
  exact ((presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map_isZero hz).of_iso
    ((EtaSlice.sheafIso AddCommGrpCat.{u} c f n).app _).symm
end

section
variable (R : Type u) [CommRing R] {c : continuousChange.{u}}
    (m : System (ModuleCat.{u} R) c) (a : System AddCommGrpCat.{u} c)
    (e : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
      push (ModuleCat.{u} R) c f ⋙ forgetD R Y ≅ forgetD R X ⋙ push AddCommGrpCat.{u} c f)
    (he : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
      afterPush R c f ≫ (e f).hom = beforePush R c f)
    {W X Y Z : Scheme.{u}}

include he in
lemma pushComposition (p : W ⟶ X) (f : X ⟶ Z) (k : W ⟶ Z) (w : k = p ≫ f)
    (K : DerivedCategory.Plus (ModSheaf W R)) :
    (forgetD R Z).map ((m.comp p f k w).inv.app K) ≫
      (e f).hom.app ((push (ModuleCat.{u} R) c p).obj K) ≫
      (push AddCommGrpCat.{u} c f).map ((e p).hom.app K) =
    (e k).hom.app K ≫ (a.comp p f k w).inv.app ((forgetD R W).obj K) := by
  let P := direct (ModuleCat.{u} R) c p
  let F := direct (ModuleCat.{u} R) c f
  let B := direct AddCommGrpCat.{u} c f
  let A := direct AddCommGrpCat.{u} c p
  let D := direct AddCommGrpCat.{u} c k
  let M := drop R W ⋙ D
  let b := directComp (ModuleCat.{u} R) c p f k w
  let d := directComp AddCommGrpCat.{u} c p f k w
  let i : P ⋙ (drop R X ⋙ B) ≅ M := Functor.isoWhiskerLeft (drop R W) d
  let j : (drop R W ⋙ A) ⋙ B ≅ M := Functor.isoWhiskerLeft (drop R W) d
  have h₁ := EtaDerived.comparison_assoc b
    (show F ⋙ drop R Z ≅ drop R X ⋙ B from Iso.refl _)
    (show direct (ModuleCat.{u} R) c k ⋙ drop R Z ≅ M from Iso.refl _) i
    (by intro T; erw [Iso.refl_inv, NatTrans.id_app, Category.id_comp]) K
  have h₂ := EtaDerived.comparison_assoc
    (show P ⋙ drop R X ≅ drop R W ⋙ A from Iso.refl _)
    (Iso.refl (drop R X ⋙ B)) j i
    (by intro T; simp; erw [B.map_id, Category.comp_id]) K
  have h₃ := EtaDerived.comparison_assoc
    (Iso.refl (drop R W ⋙ A)) d j (Iso.refl M)
    (by intro T; simp [j]) K
  have hk := NatTrans.congr_app (he k) K
  have hp := NatTrans.congr_app (he p) K
  have hf := NatTrans.congr_app (he f) ((derive P).obj K)
  simp only [NatTrans.comp_app] at hp hk hf
  have := afterPushIso R c k
  apply (cancel_epi ((afterPush R c k).app K)).mp
  erw [reassoc_of% h₁, reassoc_of% hk, reassoc_of% hf, ← reassoc_of% h₂,
    ← (derive B).map_comp, hp]
  exact h₃

open TwoSquare Functor
def pullMap (f : X ⟶ Y) : forgetD R Y ⋙ a.pull f ⟶ m.pull f ⋙ forgetD R X :=
  (mateEquiv (m.derivedAdj f) (a.derivedAdj f)).symm (e f).hom

include he in
lemma baseChangeCompatibility {p : W ⟶ X} {q : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (w : p ≫ f = q ≫ g) :
    TwoSquare.whiskerTop (TwoSquare.whiskerBottom
      (m.bc w ≫ₕ pullMap R m a e g) (e q).hom) (𝟙 _) =
    TwoSquare.whiskerTop (TwoSquare.whiskerBottom
      (pullMap R m a e p ≫ₕ a.bc w) (𝟙 _)) (e f).hom := by
  apply (mateEquiv (m.derivedAdj p) (a.derivedAdj g)).injective
  unfold System.bc pullMap
  rw [EtaImages.mateSides, EtaImages.mateSides, mateEquiv_vcomp, mateEquiv_vcomp,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  apply NatTrans.ext
  funext K
  simp only [TwoSquare.vComp, TwoSquare.whiskerLeft, TwoSquare.whiskerRight,
    NatTrans.comp_app, associator_hom_app, associator_inv_app, NatTrans.id_app,
    Category.id_comp, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.map_comp, CategoryTheory.Functor.map_id, Category.assoc]
  have h₁ := pushComposition R m a e he p f _ rfl K
  have h₂ := pushComposition R m a e he q g _ w K
  erw [Category.id_comp, Category.comp_id, h₂]
  apply (cancel_epi ((forgetD R Z).map ((m.comp p f _ rfl).inv.app K))).mp
  erw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, reassoc_of% h₁, Iso.inv_hom_id_app_assoc]
end

section
variable (R : Type u) [CommRing R] (c : continuousChange.{u})
    (hi : Specs.GeoVolumeTwo.EtaForget.images.{u})

include hi in
def pushIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    push (ModuleCat.{u} R) c f ⋙ forgetD R Y ≅ forgetD R X ⋙ push AddCommGrpCat.{u} c f :=
  letI := (hi R c f).1
  letI := (hi R c f).2
  (asIso (afterPush R c f)).symm ≪≫ asIso (beforePush R c f)

lemma pushIso_fac {X Y : Scheme.{u}} (f : X ⟶ Y) :
    afterPush R c f ≫ (pushIso R c hi f).hom = beforePush R c f := by
  have := (hi R c f).1
  have := (hi R c f).2
  simp [pushIso]
end

lemma squaresOfPull (hi : Specs.GeoVolumeTwo.EtaForget.images.{u})
    (hl : ∀ (R : Type u) [CommRing R] (c : continuousChange.{u})
      (m : System (ModuleCat.{u} R) c) (a : System AddCommGrpCat.{u} c)
      {X Y : Scheme.{u}} (f : X ⟶ Y),
      IsIso (pullMap R m a (pushIso R c hi) f)) :
    Specs.GeoVolumeTwo.EtaForget.squares.{u} := by
  intro R _ c m a
  refine ⟨pushIso R c hi, pushIso_fac R c hi,
    fun f => letI := hl R c m a f; asIso (pullMap R m a (pushIso R c hi) f),
    fun _ => rfl, ?_⟩
  intro W X Y Z p q f g w K
  have h := NatTrans.congr_app (baseChangeCompatibility R m a (pushIso R c hi)
    (pushIso_fac R c hi) w) K
  simp only [TwoSquare.hComp, TwoSquare.whiskerTop, TwoSquare.whiskerBottom,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    NatTrans.id_app, Category.id_comp, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, CategoryTheory.Functor.map_id, Category.assoc] at h
  erw [Category.id_comp, Category.comp_id] at h
  exact h

section
variable (R : Type u) [CommRing R]

instance coeffLeft : (underlying R).IsLeftAdjoint := by
  let t := (ModuleCat.restrictCoextendScalarsAdj.{u} (algebraMap ℤ R)).comp
    (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).asEquivalence.toAdjunction
  exact t.isLeftAdjoint

abbrev coind := (underlying R).rightAdjoint
abbrev coeffAdj := Adjunction.ofIsLeftAdjoint (underlying R)

variable (X : Scheme.{u})
abbrev coindSh := sheafCompose X.smallEtaleTopology (coind R)

def adj : drop R X ⊣ coindSh R X where
  unit := {
    app := fun F => ObjectProperty.homMk (Functor.whiskerLeft F.obj (coeffAdj R).unit)
    naturality := by
      intro F G t
      ext U : 3
      exact (coeffAdj R).unit.naturality (t.hom.app U)
  }
  counit := {
    app := fun F => ObjectProperty.homMk (Functor.whiskerLeft F.obj (coeffAdj R).counit)
    naturality := by
      intro F G t
      ext U : 3
      exact (coeffAdj R).counit.naturality (t.hom.app U)
  }
  left_triangle_components F := by
    ext U : 3
    exact (coeffAdj R).left_triangle_components (F.obj.obj U)
  right_triangle_components F := by
    ext U : 3
    exact (coeffAdj R).right_triangle_components (F.obj.obj U)

variable {X Y : Scheme.{u}} (c : continuousChange.{u}) (f : X ⟶ Y)

abbrev ordinaryIso : direct (ModuleCat.{u} R) c f ⋙ drop R Y ≅
    drop R X ⋙ direct AddCommGrpCat.{u} c f := Iso.refl _

lemma ordinaryPull (m : System (ModuleCat.{u} R) c) (a : System AddCommGrpCat.{u} c) :
    IsIso ((mateEquiv (m.adj f) (a.adj f)).symm
      ((ordinaryIso R c f).hom ≫ (Iso.refl _).inv)) := by
  refine @conjugateEquiv_of_iso _ _ _ _ _ _ _ _ ((m.adj f).comp (adj R X)) ((adj R Y).comp (a.adj f)) _ ?_
  rw [← iterated_mateEquiv_conjugateEquiv, Equiv.apply_symm_apply]
  let i : coindSh R X ⋙ direct (ModuleCat.{u} R) c f ≅
      direct AddCommGrpCat.{u} c f ⋙ coindSh R Y := Iso.refl _
  suffices mateEquiv (adj R X) (adj R Y) ((ordinaryIso R c f).hom ≫ (Iso.refl _).inv) =
      i.hom by rw [this]; infer_instance
  apply NatTrans.ext
  funext F
  simp only [mateEquiv, Equiv.coe_fn_mk, NatTrans.comp_app, Functor.leftUnitor_hom_app,
    Functor.rightUnitor_inv_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.comp_id, Category.id_comp,
    ordinaryIso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, CategoryTheory.Functor.map_id]
  ext U : 3
  exact (coeffAdj R).right_triangle_components (F.obj.obj ((change f).op.obj U))
end

section
variable {B C D E : Type*} [Category* B] [Category* C] [Category* D] [Category* E]
    [Abelian B] [Abelian C] [Abelian D] [Abelian E]
    [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]
    {L : B ⥤ C} {M : D ⥤ E} {R : C ⥤ B} {S : E ⥤ D}
    {G : B ⥤ D} {J : C ⥤ E}
    [L.Additive] [M.Additive] [R.Additive] [S.Additive] [G.Additive] [J.Additive]
lemma exactMate (a : L ⊣ R) (b : M ⊣ S) (a' : derive L ⊣ derive R) (b' : derive M ⊣ derive S)
    (ha : compatible a a') (hb : compatible b b')
    (i : R ⋙ G ≅ J ⋙ S) (hg : IsIso G.rightDerivedFunctorPlusUnit)
    (hj : IsIso J.rightDerivedFunctorPlusUnit)
    (hβ : IsIso ((mateEquiv a b).symm (i.hom ≫ (Iso.refl _).inv)))
    [IsIso (comparison i)] :
    IsIso ((mateEquiv a' b').symm (CategoryTheory.inv (comparison i) ≫
      comparison (F := J) (G := S) (Iso.refl _))) := by
  have := ha.1
  have := hb.1
  let j := Iso.refl (J ⋙ S)
  have h := EtaSlice.derivedMate_unit a b a' b' ha hb (i.hom ≫ j.inv) _
    (EtaSlice.squareLaw i (J := J) (S := S) j)
  rw [NatTrans.isIso_iff_isIso_app]
  intro T
  have := Localization.essSurj (Q (C := B)) (CochainComplex.Plus.quasiIso B)
  let K := Q.objPreimage T
  rw [← NatTrans.isIso_app_iff_of_iso _ (Q.objObjPreimageIso T)]
  let β := (mateEquiv a b).symm (i.hom ≫ j.inv)
  have : IsIso β := hβ
  have ht : IsIso (β.mapCochainComplexPlus.app K) := by
    refine ⟨(CategoryTheory.inv β).mapCochainComplexPlus.app K, ?_, ?_⟩ <;>
      rw [← NatTrans.comp_app, ← NatTrans.mapCochainComplexPlus_comp] <;>
      simp only [IsIso.hom_inv_id, IsIso.inv_hom_id, NatTrans.mapCochainComplexPlus_id, NatTrans.id_app]
  rw [← (IsIso.inv_comp_eq _).mpr (h K).symm]
  infer_instance
end
lemma squaresOfImages (hi : Specs.GeoVolumeTwo.EtaForget.images.{u}) :
    Specs.GeoVolumeTwo.EtaForget.squares.{u} := by
  apply squaresOfPull hi
  intro R _ c m a X Y f
  have := m.add f
  have := a.add f
  have := (hi R c f).1
  exact exactMate (m.adj f) (a.adj f) (m.derivedAdj f) (a.derivedAdj f)
    (m.law f) (a.law f) (ordinaryIso R c f)
    ((exactForget R).2 Y) ((exactForget R).2 X) (ordinaryPull R c f m a)

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [EnoughInjectives C] (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]

omit [EnoughInjectives C] in
lemma mapAtZero {K L : CochainComplex C ℤ} (f : K ⟶ L)
    [K.IsStrictlyGE 0] [L.IsStrictlyGE 0] [QuasiIso f] :
    IsIso (HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map f) 0) := by
  have pres (M : CochainComplex C ℤ) [M.IsStrictlyGE 0] :
      G.PreservesLeftHomologyOf (M.sc 0) :=
    G.preservesLeftHomology_of_zero_f _ ((M.isZero_of_isStrictlyGE 0 ((ComplexShape.up ℤ).prev 0) (by simp)).eq_of_src _ _)
  have := pres K
  have := pres L
  let t := (HomologicalComplex.shortComplexFunctor C (.up ℤ) 0).map f
  have ht : IsIso (ShortComplex.homologyMap t) :=
    inferInstanceAs (IsIso (HomologicalComplex.homologyMap f 0))
  have h := ShortComplex.mapHomologyIso_hom_naturality t G
  refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ ((L.sc 0).mapHomologyIso G).hom
    inferInstance ?_
  erw [h]; infer_instance

lemma unitAtZero (X : C) :
    IsIso ((homologyFunctor D 0).map
      (G.rightDerivedFunctorPlusUnit.app ((EtaSlice.singleC C).obj X))) := by
  let K := (EtaSlice.singleC C).obj X
  have : K.obj.IsStrictlyGE 0 :=
    inferInstanceAs (((CochainComplex.singleFunctor C 0).obj X).IsStrictlyGE 0)
  obtain ⟨L, hL, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K 0
  let I := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  have hI (j : ℤ) : Injective (I.obj.X j) := (L.obj.X j).property
  have := EtaDerived.unitIso G I
  have hq := Localization.inverts Q (CochainComplex.Plus.quasiIso C) i hi
  rw [CochainComplex.Plus.quasiIso_iff] at hi
  have hm : IsIso ((homologyFunctor D 0).map (Q.map (G.mapCochainComplexPlus.map i))) := by
    apply (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors D 0)
      (G.mapCochainComplexPlus.map i).hom).mpr
    have : I.obj.IsStrictlyGE 0 :=
      (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff L.obj (InjectiveObject.ι C) 0).mpr hL
    exact mapAtZero G i.hom
  have h := G.rightDerivedFunctorPlusUnit.naturality i
  simp only [Functor.comp_map] at h
  refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ ((homologyFunctor D 0).map ((derive G).map (Q.map i))) inferInstance ?_
  rw [← Functor.map_comp, ← h, Functor.map_comp]
  infer_instance

def higherZero : higher G 0 ≅ G := by
  let t : EtaSlice.singleC C ⋙ G.mapCochainComplexPlus ≅ G ⋙ EtaSlice.singleC D :=
    ((Functor.whiskeringRight _ _ _).obj (CochainComplex.Plus.ι D)).preimageIso
      (HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0)
  let u := Functor.whiskerRight
    (Functor.whiskerLeft (EtaSlice.singleC C) G.rightDerivedFunctorPlusUnit) (homologyFunctor D 0)
  have : IsIso u := (NatTrans.isIso_iff_isIso_app _).mpr (unitAtZero G)
  exact Functor.isoWhiskerRight (EtaSlice.singleIso C) _ ≪≫ (asIso u).symm ≪≫
    Functor.isoWhiskerRight t (Q ⋙ homologyFunctor D 0) ≪≫
    Functor.isoWhiskerLeft G (Functor.isoWhiskerRight (EtaSlice.singleIso D).symm
      (homologyFunctor D 0) ≪≫ DerivedCategory.singleFunctorCompHomologyFunctorIso D 0)

def Vanishes (X : C) : Prop := ∀ n : ℕ, 0 < n → IsZero ((higher G n).obj X)

open Pretriangulated
lemma advance {S : ShortComplex C} (s : S.ShortExact) (h : Vanishes G S.X₁)
    (h' : Vanishes G S.X₂) : Vanishes G S.X₃ ∧ (S.map G).ShortExact := by
  have hd : triangle s ∈ distTriang _ := by
    change ι.mapTriangle.obj (triangle s) ∈ distTriang _
    rw [EtaDerived.triangle_eq]
    exact s.singleTriangle_distinguished
  have t := (derive G).map_distinguished _ hd
  have ex := (homologyFunctor D 0).homologySequence_exact₃ _ t
  constructor
  · intro n hn
    exact (ex n (n+1) rfl).isZero_X₂ ((h' n hn).eq_of_src _ _)
      ((h (n+1) (by omega)).eq_of_tgt _ _)
  · have he : Epi ((higher G 0).map S.g) :=
      (ex 0 1 rfl).epi_f_iff.mpr ((h 1 (by decide)).eq_of_tgt _ _)
    have := s.mono_f
    have hep : Epi (G.map S.g) := by
      have he' : Epi ((higherZero G).hom.app S.X₂ ≫ G.map S.g) := by
        rw [← (higherZero G).hom.naturality]
        infer_instance
      exact epi_of_epi ((higherZero G).hom.app S.X₂) _
    exact { exact := s.exact.map_of_mono_of_preservesKernel G s.mono_f inferInstance
            mono_f := inferInstanceAs (Mono (G.map S.f))
            epi_g := hep }

variable (K : CochainComplex C ℤ)
omit [EnoughInjectives C] in
lemma cycleSeq (h : K.Acyclic) (i : ℤ) :
    (ShortComplex.mk (K.iCycles i) (K.toCycles i (i+1))
      (by rw [← cancel_mono (K.iCycles (i+1)), Category.assoc, K.toCycles_i,
        K.iCycles_d, zero_comp])).ShortExact := by
  let S := ShortComplex.mk (K.iCycles i) (K.toCycles i (i+1))
    (by rw [← cancel_mono (K.iCycles (i+1)), Category.assoc, K.toCycles_i,
      K.iCycles_d, zero_comp])
  let T := ShortComplex.mk (K.iCycles i) (K.d i (i+1)) (K.iCycles_d _ _)
  let φ : S ⟶ T := ShortComplex.homMk (𝟙 _) (𝟙 _) (K.iCycles (i+1)) (by simp [S,T])
    (by simp [S,T])
  have hφ : Mono φ.τ₃ := inferInstanceAs (Mono (K.iCycles (i+1)))
  have h₁ : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 (K.cycles i)))
  have h₂ : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 (K.X i)))
  refine { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr
             (T.exact_of_f_is_kernel (K.cyclesIsKernel i (i+1) (by simp)))
           mono_f := inferInstanceAs (Mono (K.iCycles i))
           epi_g := ?_ }
  change Epi (K.toCycles i (i+1))
  have hz := (K.exactAt_iff_isZero_homology _).mp (h (i+1))
  have hc := K.homologyIsCokernel i (i+1) (by simp)
  apply Preadditive.epi_of_cokernel_zero
  have he := hc.fac (CokernelCofork.ofπ _ (cokernel.condition (K.toCycles i (i+1))))
    WalkingParallelPair.one
  exact he.symm.trans (by change K.homologyπ (i+1) ≫ _ = 0; generalize hc.desc _ = l; rw [hz.eq_of_tgt (K.homologyπ (i+1)) 0, zero_comp])

lemma allCycles (h : K.Acyclic) (hc : ∀ i, Vanishes G (K.X i)) (b : ℤ) [K.IsStrictlyGE b]
    (i : ℤ) : Vanishes G (K.cycles i) := by
  suffices ∀ n : ℕ, ∀ j : ℤ, j < b + n → Vanishes G (K.cycles j) from
    this (i-b+1).toNat i (by omega)
  intro n
  induction n with
  | zero =>
    intro j hj
    have hz : IsZero (K.cycles j) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_mono (K.iCycles j)]
      exact (K.isZero_of_isStrictlyGE b j (by omega)).eq_of_tgt _ _
    exact fun n _ => (higher G n).map_isZero hz
  | succ n ih =>
    intro j hj
    have hh : Vanishes G (K.cycles (j-1+1)) :=
      (advance G (cycleSeq K h (j-1)) (ih _ (by omega)) (hc _)).1
    simpa using hh

lemma mapAcyclic (h : K.Acyclic) (hc : ∀ i, Vanishes G (K.X i)) (b : ℤ) [K.IsStrictlyGE b] :
    ((G.mapHomologicalComplex _).obj K).Acyclic := by
  intro j
  let i := j-1
  have he : Epi (G.map (K.toCycles i j)) := by
    have hh : Epi (G.map (K.toCycles i (i+1))) :=
      (advance G (cycleSeq K h i) (allCycles G K h hc b i) (hc i)).2.epi_g
    exact (show ∀ l, l = i+1 → Epi (G.map (K.toCycles i l)) from fun l e => e.symm ▸ hh) j (by simp [i])
  let S := ShortComplex.mk (K.iCycles j) (K.d j (j+1)) (K.iCycles_d _ _)
  have hs := S.exact_of_f_is_kernel (K.cyclesIsKernel j (j+1) (by simp))
  let T := ((G.mapHomologicalComplex _).obj K).sc' i j (j+1)
  let φ : T ⟶ S.map G := ShortComplex.homMk (G.map (K.toCycles i j)) (𝟙 _) (𝟙 _)
    (by symm; change G.map (K.d i j) ≫ 𝟙 _ = _ ≫ G.map (K.iCycles j)
        rw [Category.comp_id, ← G.map_comp, K.toCycles_i])
    (by symm; change G.map (K.d j (j+1)) ≫ 𝟙 _ = 𝟙 _ ≫ G.map (K.d j (j+1)); simp)
  have : Epi φ.τ₁ := he
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 (G.obj (K.X j))))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 (G.obj (K.X (j+1)))))
  rw [HomologicalComplex.exactAt_iff' _ i _ (j+1) (by simp [i]) (by simp)]
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr
    (hs.map_of_mono_of_preservesKernel G (inferInstanceAs (Mono (K.iCycles j))) inferInstance)

omit [EnoughInjectives C] in
lemma quasiOfCokernel {S : ShortComplex (CochainComplex C ℤ)} (s : S.ShortExact)
    (h : S.X₃.Acyclic) : QuasiIso S.f := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hz j := (S.X₃.exactAt_iff_isZero_homology j).mp (h j)
  have hm : Mono (HomologicalComplex.homologyMap S.f i) :=
    (s.homology_exact₁ (i-1) i (by simp)).mono_g_iff.mpr ((hz _).eq_of_src _ _)
  have he : Epi (HomologicalComplex.homologyMap S.f i) :=
    (s.homology_exact₂ i).epi_f_iff.mpr ((hz _).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

omit [PreservesFiniteLimits G] in
lemma vanishInj (X : C) [Injective X] : Vanishes G X := by
  intro n hn
  let I := (EtaSlice.singleC C).obj X
  have h (i : ℤ) : Injective (I.obj.X i) := by
    by_cases hi : i = 0
    · subst i
      exact Injective.of_iso ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).symm) inferInstance
    · exact Injective.of_iso (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).isoZero.symm inferInstance
  have := EtaDerived.unitIso G I
  let j : G.mapCochainComplexPlus.obj I ≅ (EtaSlice.singleC D).obj (G.obj X) :=
    ObjectProperty.isoMk _ ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).app X)
  exact (isZero_homology_of_isLE ((singleFunctor D 0).obj (G.obj X)) 0 n (by omega)).of_iso
    ((homologyFunctor D n).mapIso ((derive G).mapIso ((EtaSlice.singleIso C).app X) ≪≫
      (asIso (G.rightDerivedFunctorPlusUnit.app I)).symm ≪≫ Q.mapIso j ≪≫
      ((EtaSlice.singleIso D).app _).symm))

lemma mapResolution (hc : ∀ i, Vanishes G (K.X i)) {I : CochainComplex C ℤ}
    (f : K ⟶ I) [Mono f] [QuasiIso f] (hinj : ∀ i, Injective (I.X i))
    (b : ℤ) [I.IsStrictlyGE b] :
    QuasiIso ((G.mapHomologicalComplex _).map f) := by
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hs : S.ShortExact :=
    { exact := S.exact_of_g_is_cokernel (cokernelIsCokernel f)
      mono_f := inferInstanceAs (Mono f)
      epi_g := inferInstanceAs (Epi (cokernel.π f)) }
  have h i := advance G ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hs i)
    (hc i) (vanishInj G (I.X i))
  have hl : S.X₃.IsStrictlyGE b := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    have he : Epi (S.g.f i) :=
      ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hs i).epi_g
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (S.g.f i)]
    exact (I.isZero_of_isStrictlyGE b i hi).eq_of_src _ _
  have ht : (S.map (G.mapHomologicalComplex _)).ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mpr fun i => (h i).2
  exact quasiOfCokernel ht (mapAcyclic G S.X₃ (hs.acyclic_X₃ (inferInstanceAs (QuasiIso f)))
    (fun i => (h i).1) b)

lemma unitOfAcyclicTerms (T : CochainComplex.Plus C) (hc : ∀ i, Vanishes G (T.obj.X i)) :
    IsIso (G.rightDerivedFunctorPlusUnit.app T) := by
  obtain ⟨b,hb⟩ := T.property
  obtain ⟨I,f,_,_,hi,hI⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_mono_quasiIso_injective T.obj (b-1) b
  let L : CochainComplex.Plus C := ⟨I,b-1,hI⟩
  let g : T ⟶ L := ObjectProperty.homMk f
  have h₁ : IsIso (Q.map g) := by
    apply Localization.inverts Q (CochainComplex.Plus.quasiIso C)
    rw [CochainComplex.Plus.quasiIso_iff]
    exact inferInstanceAs (QuasiIso f)
  have h₂ : IsIso (Q.map (G.mapCochainComplexPlus.map g)) := by
    apply Localization.inverts Q (CochainComplex.Plus.quasiIso D)
    rw [CochainComplex.Plus.quasiIso_iff]
    exact mapResolution G T.obj hc f hi (b-1)
  have := EtaDerived.unitIso G L
  refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ ((derive G).map (Q.map g)) inferInstance ?_
  have h := G.rightDerivedFunctorPlusUnit.naturality g
  simp only [Functor.comp_map] at h
  rw [← h]
  infer_instance
end

theorem global : Specs.GeoVolumeTwo.EtaForget.global.{u} := by
  intro R _ X
  refine ⟨afterSectionsIso R X, compareOnInjectives _ ?_⟩
  intro K hK
  apply unitOfAcyclicTerms
  intro i
  exact sectionsAcyclic R (K.obj.X i)

theorem images : Specs.GeoVolumeTwo.EtaForget.images.{u} := by
  intro R _ c X Y f
  refine ⟨afterPushIso R c f, compareOnInjectives _ ?_⟩
  intro K hK
  obtain ⟨a⟩ := (EtaDerived.systems.2.2.2 c).1
  have := (a.adj f).isRightAdjoint
  apply unitOfAcyclicTerms
  intro i
  exact pushAcyclic R (K.obj.X i) c f

theorem squares : Specs.GeoVolumeTwo.EtaForget.squares.{u} := squaresOfImages images

end GeoVolumeTwo.EtaForget
