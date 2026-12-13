import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BundleTranspose
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteFrameDualPullback
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DeterminantExactSequence
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Opposite
open SchemeFoundations SchemeFoundations.LineBundleSpecs
open SchemeFoundations.LineBundles (homRestrictIso internalHomIso pullbackSection)
open SchemeFoundations.FiniteLocallyFreeDualTensorSpecs
open Specs.GeoVolumeTwo.BundleTranspose
open private exists_local_lift freeProductIso frameOfTrivialization from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DeterminantExactSequence
open private isIso_sectionMap_iff sectionMap_app isIso_of_locally_app pullbackSection_map pullbackSection_comp from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private homOn_ext from MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles
open private dualComparison dualComparison_section pullFunctional pullFunctional_apply
  pullLocal_ext dualSection asFunctional dualSection_asFunctional asFunctional_dualSection
  coordinatesOfFrame Coordinates.coord Coordinates.dual Coordinates.pull Coordinates.isIso_app_of_vectors
  within preimageOver restrictTo_smul atOpen dualCoordinate topValue restrictTo restrictTo_comp restrictTo_self topOver value
  asFunctional_restrict dualSection_restrict from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteFrameDualPullback

universe u
noncomputable section
namespace GeoVolumeTwo.BundleTranspose
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {X Y S : Scheme.{u}} {M N P : X.Modules}

theorem finiteDual : Specs.GeoVolumeTwo.BundleTranspose.finiteDual.{u} := by
  intro X M h x
  obtain ⟨U,hx,n,⟨e⟩⟩ := h x
  obtain ⟨p,_⟩ := FiniteLocallyFreeDualTensor.freeFrameComparison U.toScheme n
  exact ⟨U,hx,n,⟨homRestrictIso U.ι M (unit X) ≪≫
    internalHomIso e (Scheme.Modules.restrictUnitIso U.ι) ≪≫
    p (unit U.toScheme) ≪≫ (freeProductIso U.toScheme n).symm⟩⟩

/-- The rank used in the frame comparison may vary with the point. -/
lemma comparisonIso (f : Y ⟶ X) (h : IsFiniteLocallyFree M) :
    IsIso (dualComparison f M) := by
  apply isIso_of_locally_app
  intro y
  obtain ⟨U,hy,n,⟨e⟩⟩ := h (f y)
  let b := coordinatesOfFrame (frameOfTrivialization e)
  refine ⟨f ⁻¹ᵁ U, hy, ?_⟩
  intro V hV
  exact Coordinates.isIso_app_of_vectors (Coordinates.pull (Coordinates.dual b) f) (Coordinates.dual (Coordinates.pull b f))
    (dualComparison f M) (fun k ↦ dualComparison_section f (Coordinates.coord b k)) (within hV)

def D (i : M ⟶ N) : dual N ⟶ dual M := mapInternalHom i (𝟙 (unit X))

lemma D_app (i : M ⟶ N) {U : X.Opens} (a : HomOn N (unit X) U) :
    (D i).app U (dualSection a) = dualSection (mapLocalHom i (𝟙 _) a) :=
  FiniteLocallyFreeDualTensor.mapInternalHom_section _ _ _ _

lemma dual_ext {a b : dual M ⟶ N}
    (h : ∀ U (s : HomOn M (unit X) U), a.app U (dualSection s) = b.app U (dualSection s)) :
    a = b := by
  ext U s
  simpa only [dualSection_asFunctional] using h U (asFunctional s)

lemma D_comp (i : M ⟶ N) (j : N ⟶ P) : D (i ≫ j) = D j ≫ D i := by
  apply dual_ext
  intro U s
  change _ = (D i).app U ((D j).app U _)
  rw [D_app, D_app, D_app]
  exact congrArg dualSection (homOn_ext _ _ fun _ _ => rfl)

lemma D_id (M : X.Modules) : D (𝟙 M) = 𝟙 _ := by
  apply dual_ext
  intro U s
  rw [D_app]
  exact congrArg dualSection (homOn_ext _ _ fun _ _ => rfl)

def DI (e : M ≅ N) : dual N ≅ dual M where
  hom := D e.hom
  inv := D e.inv
  hom_inv_id := by rw [← D_comp, e.inv_hom_id, D_id]
  inv_hom_id := by rw [← D_comp, e.hom_inv_id, D_id]

lemma coord_add {U : X.Opens} (s t : Γ(M,U)) :
    dualCoordinate (s+t) = dualCoordinate s + dualCoordinate t := by
  apply homOn_ext
  intro V a
  change atOpen (asFunctional a) (topOver _) (restrictTo (leOfHom V.hom) (s+t)) =
    atOpen (asFunctional a) (topOver _) (restrictTo (leOfHom V.hom) s) +
    atOpen (asFunctional a) (topOver _) (restrictTo (leOfHom V.hom) t)
  erw [show restrictTo (leOfHom V.hom) (s+t) = _ + _ from
    (M.presheaf.map V.hom.op).hom.map_add s t, map_add]
  rfl

lemma coord_smul {U : X.Opens} (r : Γ(X,U)) (s : Γ(M,U)) :
    dualCoordinate (r • s) = r • dualCoordinate s := by
  apply homOn_ext
  intro V a
  change atOpen (asFunctional a) (topOver _) (restrictTo (leOfHom V.hom) (r • s)) =
    (show Γ(X,(topOver V.left).left) from X.presheaf.map V.hom.op r) • atOpen (asFunctional a) (topOver _) (restrictTo (leOfHom V.hom) s)
  erw [restrictTo_smul, map_smul]
  rfl

lemma coord_res {U V : X.Opens} (i : V ⟶ U) (s : Γ(M,U)) :
    (dualCoordinate s).restrict i = dualCoordinate (restrictTo (leOfHom i) s) := by
  apply homOn_ext
  intro W a
  change _ = topValue (asFunctional a) (restrictTo (leOfHom W.hom) (restrictTo (leOfHom i) s))
  rw [restrictTo_comp]
  rfl

/-- The evaluation map sends a section to evaluation on its restrictions. -/
def bid (M : X.Modules) : M ⟶ dual (dual M) := ⟨{
  app U := ModuleCat.ofHom (X := M.val.obj U)
    (Y := (dual (dual M)).val.obj U)
    { toFun := fun a => dualSection (dualCoordinate (show Γ(M,U.unop) from a))
      map_add' := fun a b => by rw [coord_add]; exact map_add _ _ _
      map_smul' := fun r a => by
        rw [coord_smul]
        exact ((homToSheaf _ _).app U).hom.map_smul _ _ }
  naturality := by
    intro U V i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact (congrArg dualSection (coord_res i.unop (show Γ(M,U.unop) from a))).symm.trans
      (dualSection_restrict i.unop _) }⟩

lemma bid_nat (i : M ⟶ N) : i ≫ bid N = bid M ≫ D (D i) := by
  ext U s
  change dualSection (dualCoordinate (i.app U s)) =
    (D (D i)).app U (dualSection (dualCoordinate s))
  rw [D_app]
  apply congrArg dualSection
  apply homOn_ext
  intro V a
  change topValue (asFunctional a) (restrictTo (leOfHom V.hom) (i.app U s)) =
    topValue (asFunctional ((D i).app V.left a)) (restrictTo (leOfHom V.hom) s)
  obtain ⟨b,rfl⟩ : ∃ b, dualSection b = a := ⟨_, dualSection_asFunctional a⟩
  rw [D_app, asFunctional_dualSection, asFunctional_dualSection]
  exact congrArg (topValue b) (congr($(i.mapPresheaf.naturality V.hom.op) s)).symm

lemma bid_iso (h : IsFiniteLocallyFree M) : IsIso (bid M) := by
  apply isIso_of_locally_app
  intro x
  obtain ⟨U,hx,n,⟨e⟩⟩ := h x
  let b := coordinatesOfFrame (frameOfTrivialization e)
  exact ⟨U,hx,fun V hV => Coordinates.isIso_app_of_vectors b
    (Coordinates.dual (Coordinates.dual b)) (bid M) (fun _ => rfl) (within hV)⟩

open Limits in
lemma line_finite (h : IsLineBundle M) : IsFiniteLocallyFree M := by
  intro x
  obtain ⟨U,hx,⟨e⟩⟩ := h x
  let F := fun _ : ULift.{u} (Fin 1) => unit U.toScheme
  let a : unit U.toScheme ≅ ∏ᶜ F :=
    { hom := Pi.lift (fun _ => 𝟙 _)
      inv := Pi.π F default
      hom_inv_id := Pi.lift_comp_π _ _
      inv_hom_id := by
        apply Pi.hom_ext
        intro j
        rw [Category.assoc, Pi.lift_comp_π, Category.comp_id, Category.id_comp]
        rw [Subsingleton.elim j default] }
  exact ⟨U,hx,1,⟨e ≪≫ a ≪≫ (freeProductIso _ _).symm⟩⟩

open Scheme.Modules in
lemma pull_finite (f : Y ⟶ X) (h : IsFiniteLocallyFree M) :
    IsFiniteLocallyFree ((modulePullback f).obj M) := by
  intro y
  obtain ⟨U,hy,n,⟨e⟩⟩ := h (f y)
  let V := f ⁻¹ᵁ U
  let g := f.resLE U V le_rfl
  refine ⟨V,hy,n,⟨(restrictFunctorIsoPullback V.ι).app _ ≪≫
    (pullbackComp V.ι f).app M ≪≫ (pullbackCongr (f.resLE_comp_ι (U := U) le_rfl).symm).app M ≪≫
    ((pullbackComp g U.ι).app M).symm ≪≫
    (modulePullback g).mapIso (((restrictFunctorIsoPullback U.ι).app M).symm ≪≫ e) ≪≫ ?_⟩⟩
  exact SheafOfModules.pullbackObjFreeIso g.toRingCatSheafHom _

lemma pull_ext (f : Y ⟶ X) {A : Y.Modules}
    {a b : (modulePullback f).obj (dual M) ⟶ A}
    (h : ∀ U (s : HomOn M (unit X) U),
      a.app _ (pullbackSection f (dualSection s)) =
      b.app _ (pullbackSection f (dualSection s))) : a = b := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact dual_ext h

/-- Pulled sections determine the adjoint, and the local lift of each functional
is unique. This recovers the equality of sheaf morphisms from the section test. -/
lemma transpose_iff (f : Y ⟶ X) {K L : Y.Modules}
    (q : (modulePullback f).obj (dual M) ⟶ L) (i : K ⟶ (modulePullback f).obj M) :
    Transpose M f q i ↔ ∃ d : L ≅ dual K, q ≫ d.hom = dualComparison f M ≫ D i := by
  constructor
  · rintro ⟨d,h⟩
    refine ⟨d,pull_ext f ?_⟩
    intro U a
    obtain ⟨b,hb,c,hc,he⟩ := h U a
    have eq : b = pullFunctional f a := by
      apply pullLocal_ext
      intro V s
      exact (hb V.left (leOfHom V.hom) s).trans (pullFunctional_apply f a V s).symm
    subst b
    have ec : c = mapLocalHom i (𝟙 _) (pullFunctional f a) := homOn_ext _ _ hc
    subst c
    rw [Adjunction.homEquiv_unit] at he
    refine he.trans ?_
    change dualSection _ = (D i).app _ ((dualComparison f M).app _ (pullbackSection f (dualSection a)))
    rw [dualComparison_section, D_app]
  · rintro ⟨d,h⟩
    refine ⟨d, fun U a => ⟨pullFunctional f a, fun V hv s =>
      pullFunctional_apply f a (within hv) s, mapLocalHom i (𝟙 _) (pullFunctional f a),
      fun _ _ => rfl, ?_⟩⟩
    rw [Adjunction.homEquiv_unit]
    change (q ≫ d.hom).app _ (pullbackSection f (dualSection a)) = dualSection _
    rw [h]
    change (D i).app _ ((dualComparison f M).app _ (pullbackSection f (dualSection a))) = _
    rw [dualComparison_section, D_app]

lemma compare_nat (f : Y ⟶ X) (i : M ⟶ N) :
    (modulePullback f).map (D i) ≫ dualComparison f M =
    dualComparison f N ≫ D ((modulePullback f).map i) := by
  apply pull_ext
  intro U a
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, pullbackSection_map,
    D_app, dualComparison_section]
  apply congrArg dualSection
  apply pullLocal_ext
  intro V s
  refine (pullFunctional_apply f _ V s).trans ?_
  change f.app V.left (value a V (i.app V.left s)) =
    value (pullFunctional f a) (preimageOver f V)
      (((modulePullback f).map i).app _ (pullbackSection f s))
  erw [pullbackSection_map, pullFunctional_apply]

lemma bid_triangle (M : X.Modules) : bid (dual M) ≫ D (bid M) = 𝟙 _ := by
  apply dual_ext
  intro U a
  change (D (bid M)).app U (dualSection (dualCoordinate (dualSection a))) = dualSection a
  rw [D_app]
  apply congrArg dualSection
  apply homOn_ext
  intro V s
  change topValue (asFunctional (dualSection (dualCoordinate s)))
    (restrictTo (leOfHom V.hom) (dualSection a)) = _
  rw [asFunctional_dualSection, ← dualSection_restrict V.hom]
  change topValue (asFunctional (dualSection (a.restrict V.hom))) (restrictTo le_rfl s) = _
  rw [asFunctional_dualSection, restrictTo_self]
  rfl

lemma D_inj (h : IsFiniteLocallyFree N) {i j : M ⟶ N} (e : D i = D j) : i = j := by
  have := bid_iso h
  apply (cancel_mono (bid N)).mp
  rw [bid_nat, bid_nat, e]

/-- Recover a morphism by dualizing and using evaluation on the target. -/
lemma D_full (h : IsFiniteLocallyFree N) (r : dual N ⟶ dual M) :
    ∃ i : M ⟶ N, D i = r := by
  have := bid_iso h
  have := bid_iso (finiteDual N h)
  have t : D (bid N) = inv (bid (dual N)) :=
    IsIso.eq_inv_of_hom_inv_id (bid_triangle N)
  refine ⟨bid M ≫ D r ≫ inv (bid N), ?_⟩
  have a : D (inv (bid N)) = bid (dual N) := by
    apply (cancel_mono (inv (bid (dual N)))).mp
    rw [← t, ← D_comp, IsIso.hom_inv_id, D_id, bid_triangle]
  rw [D_comp, D_comp, a, ← bid_nat, Category.assoc, bid_triangle, Category.comp_id]


lemma dual_split (hm : IsFiniteLocallyFree M) (i : M ⟶ N) :
    IsSplitMono i ↔ IsSplitEpi (D i) := by
  constructor
  · intro h
    exact IsSplitEpi.mk' ⟨D (retraction i), by rw [← D_comp, IsSplitMono.id, D_id]⟩
  · intro h
    obtain ⟨r,hr⟩ := D_full hm (section_ (D i))
    exact IsSplitMono.mk' ⟨r,D_inj hm (by rw [D_comp, hr, IsSplitEpi.id, D_id])⟩

lemma iso_split {A B : X.Modules} (a : M ≅ A) (b : N ≅ B) (i : M ⟶ N) (j : A ⟶ B)
    (h : i ≫ b.hom = a.hom ≫ j) : IsSplitMono i ↔ IsSplitMono j := by
  constructor
  · intro hi
    rw [show j = a.inv ≫ i ≫ b.hom by rw [h, Iso.inv_hom_id_assoc]]
    infer_instance
  · intro hj
    rw [show i = a.hom ≫ j ≫ b.inv by rw [← Category.assoc, ← h, Category.assoc, b.hom_inv_id, Category.comp_id]]
    infer_instance

lemma iso_epi {A B : X.Modules} (a : M ≅ A) (b : N ≅ B) (i : M ⟶ N) (j : A ⟶ B)
    (h : i ≫ b.hom = a.hom ≫ j) : IsSplitEpi i ↔ IsSplitEpi j := by
  constructor
  · intro hi
    rw [show j = a.inv ≫ i ≫ b.hom by rw [h, Iso.inv_hom_id_assoc]]
    infer_instance
  · intro hj
    rw [show i = a.hom ≫ j ≫ b.inv by rw [← Category.assoc, ← h, Category.assoc, b.hom_inv_id, Category.comp_id]]
    infer_instance

open Scheme.Modules in
lemma restrict_dual (hm : IsFiniteLocallyFree M) (hn : IsFiniteLocallyFree N)
    (i : M ⟶ N) (U : X.Opens) :
    IsSplitMono ((restrictFunctor U.ι).map i) ↔
      IsSplitEpi ((restrictFunctor U.ι).map (D i)) := by
  have := comparisonIso U.ι hm
  have := comparisonIso U.ι hn
  let e := restrictFunctorIsoPullback U.ι
  exact (iso_split (e.app _) (e.app _) _ _ (e.hom.naturality i)).trans
    ((dual_split (pull_finite U.ι hm) _).trans
      ((iso_epi (e.app _) (e.app _) _ _ (e.hom.naturality (D i))).trans
        (iso_epi (asIso (dualComparison U.ι N)) (asIso (dualComparison U.ι M))
          _ _ (compare_nat U.ι i))).symm)

lemma epi_of_local (q : M ⟶ N)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Epi ((Scheme.Modules.restrictFunctor U.ι).map q)) :
    Epi q := by
  constructor
  intro B a b he
  ext V s
  apply B.isSheaf.section_ext
  intro x hx
  obtain ⟨U,hxU,hu⟩ := h x
  let F := Scheme.Modules.restrictFunctor U.ι
  have hh : F.map a = F.map b := (cancel_epi (F.map q)).mp (by rw [← F.map_comp, he, F.map_comp])
  have heq (W : X.Opens) (hw : W ≤ U) : a.app W = b.app W := by
    have e : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
      simp [inf_eq_right.mpr hw]
    exact e ▸ (show a.app (U.ι ''ᵁ (U.ι ⁻¹ᵁ W)) = b.app (U.ι ''ᵁ (U.ι ⁻¹ᵁ W)) from
      congr($(hh).app (U.ι ⁻¹ᵁ W)))
  let j : V ⊓ U ⟶ V := homOfLE inf_le_left
  refine ⟨V ⊓ U,inf_le_left,⟨hx,hxU⟩,?_⟩
  exact (congr($(a.mapPresheaf.naturality j.op) s)).symm.trans
    ((congr($(heq (V ⊓ U) inf_le_right) (N.presheaf.map j.op s))).trans
      (congr($(b.mapPresheaf.naturality j.op) s)))

lemma local_of_epi (q : M ⟶ N) [Epi q] (hn : IsLineBundle N) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ IsSplitEpi ((Scheme.Modules.restrictFunctor U.ι).map q) := by
  obtain ⟨U,hx,⟨e⟩⟩ := hn x
  let s := (LineBundles.sectionEquiv N U).symm e.inv
  have hs : IsIso (sectionMap s) := by
    change IsIso (LineBundles.sectionEquiv N U ((LineBundles.sectionEquiv N U).symm e.inv))
    rw [Equiv.apply_symm_apply]
    infer_instance
  obtain ⟨V,hv,hxv,t,ht⟩ := exists_local_lift q U s x hx
  let p := (Scheme.Modules.restrictFunctor V.ι).map q
  have h : IsIso (sectionMap t ≫ p) := by
    have hp : sectionMap t ≫ p = sectionMap (q.app V t) := by
      ext W r
      change q.app (V.ι ''ᵁ W) ((M.restrictAppIso V.ι W).hom ((sectionMap t).app W r)) =
        (N.restrictAppIso V.ι W).hom ((sectionMap (q.app V t)).app W r)
      rw [sectionMap_app, sectionMap_app, Scheme.Modules.Hom.app_smul]
      exact congrArg (fun z : Γ(N,V.ι ''ᵁ W) => (V.ι.appIso W).inv r • z)
        (congr($(q.mapPresheaf.naturality (homOfLE (V.ι_image_le W)).op) t))
    rw [hp, ht]
    apply (isIso_sectionMap_iff _).mpr
    intro W hw
    change Function.Bijective (fun r : Γ(X,W) => r • restrictTo hw (restrictTo hv s))
    simp_rw [restrictTo_comp]
    exact (isIso_sectionMap_iff s).mp hs _ _
  exact ⟨V,hxv,IsSplitEpi.mk' ⟨inv (sectionMap t ≫ p) ≫ sectionMap t,
    by rw [Category.assoc]; exact IsIso.inv_hom_id _⟩⟩

/-- An epimorphism onto the dual line splits locally by lifting a local generator. -/
lemma split_iff (hm : IsLineBundle M) (hn : IsFiniteLocallyFree N) (i : M ⟶ N) :
    LocalSplit i ↔ Epi (D i) := by
  constructor
  · intro h
    apply epi_of_local
    intro x
    obtain ⟨U,hx,hu⟩ := h x
    have := (restrict_dual (line_finite hm) hn i U).mp hu
    exact ⟨U,hx,inferInstance⟩
  · intro h x
    obtain ⟨U,hx,hu⟩ := local_of_epi (D i) (LineBundles.dualIsLineBundle _ _ hm) x
    exact ⟨U,hx,(restrict_dual (line_finite hm) hn i U).mpr hu⟩

/-- Two successive lifts of a functional agree with the lift along the composite. -/
lemma compare_comp (g : Y ⟶ X) (f : X ⟶ S) (E : S.Modules) :
    (Scheme.Modules.pullbackComp g f).inv.app (dual E) ≫
      (modulePullback g).map (dualComparison f E) ≫
      dualComparison g ((modulePullback f).obj E) ≫
      D ((Scheme.Modules.pullbackComp g f).inv.app E) =
    dualComparison (g ≫ f) E := by
  apply pull_ext
  intro U a
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, pullbackSection_comp,
    dualComparison_section]
  erw [pullbackSection_map g (dualComparison f E) (f ⁻¹ᵁ U), dualComparison_section f a,
    dualComparison_section g (pullFunctional f a), D_app]
  apply congrArg dualSection
  apply pullLocal_ext
  intro V s
  change value (pullFunctional g (pullFunctional f a)) (preimageOver g (preimageOver f V))
    (((Scheme.Modules.pullbackComp g f).inv.app E).app ((g ≫ f) ⁻¹ᵁ V.left)
      (pullbackSection (g ≫ f) s)) = _
  rw [pullbackSection_comp]
  erw [pullFunctional_apply g _ (preimageOver f V), pullFunctional_apply f _ V]
  exact (pullFunctional_apply (g ≫ f) a V s).symm

lemma compare_triangle (g : Y ⟶ X) (f : X ⟶ S) (h : Y ⟶ S) (w : g ≫ f = h) (E : S.Modules) :
    (triangle (dual E) w).hom ≫ (modulePullback g).map (dualComparison f E) ≫
      dualComparison g ((modulePullback f).obj E) =
    dualComparison h E ≫ D (triangle E w).inv := by
  apply (cancel_mono (DI (triangle E w)).hom).mp
  change _ ≫ D (triangle E w).hom = (_ ≫ D (triangle E w).inv) ≫ D (triangle E w).hom
  simp only [Category.assoc, ← D_comp, Iso.hom_inv_id, D_id, Category.comp_id]
  subst h
  simpa only [triangle, Iso.trans_hom, Scheme.Modules.pullbackCongr, eqToIso_refl,
    Iso.refl_hom, NatTrans.id_app, Category.id_comp, Iso.app_hom, Iso.symm_hom] using
    compare_comp g f E

lemma lift_iso (hm : IsFiniteLocallyFree M) (hn : IsFiniteLocallyFree N)
    (e : dual N ≅ dual M) : ∃ a : M ≅ N, D a.hom = e.hom := by
  obtain ⟨i,hi⟩ := D_full hn e.hom
  obtain ⟨j,hj⟩ := D_full hm e.inv
  exact ⟨⟨i,j,D_inj hm (by rw [D_comp,hi,hj,e.inv_hom_id,D_id]),
    D_inj hn (by rw [D_comp,hi,hj,e.hom_inv_id,D_id])⟩,hi⟩

variable {E : S.Modules} {f : X ⟶ S} {K L : X.Modules}
  {q : (modulePullback f).obj (dual E) ⟶ L} {i : K ⟶ (modulePullback f).obj E}

lemma split_transpose (he : IsFiniteLocallyFree E) (hk : IsLineBundle K) [Epi q]
    (ht : Transpose E f q i) : LocalSplit i := by
  obtain ⟨d,hd⟩ := (transpose_iff f q i).mp ht
  apply (split_iff hk (pull_finite f he) i).mpr
  have : Epi (dualComparison f E ≫ D i) := hd ▸ (inferInstance : Epi (q ≫ d.hom))
  exact epi_of_epi (dualComparison f E) _

lemma transpose_pull (hk : IsLineBundle K) (ht : Transpose E f q i)
    (g : Y ⟶ X) (h : Y ⟶ S) (w : g ≫ f = h) :
    Transpose E h ((triangle (dual E) w).hom ≫ (modulePullback g).map q)
      ((modulePullback g).map i ≫ (triangle E w).inv) := by
  obtain ⟨d,hd⟩ := (transpose_iff f q i).mp ht
  have := comparisonIso g (line_finite hk)
  apply (transpose_iff h _ _).mpr
  refine ⟨(modulePullback g).mapIso d ≪≫ asIso (dualComparison g K),?_⟩
  simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Category.assoc, D_comp]
  rw [← Category.assoc ((modulePullback g).map q), ← Functor.map_comp, hd,
    Functor.map_comp, Category.assoc, compare_nat]
  simp only [← Category.assoc]
  exact congrArg (fun z => z ≫ D ((modulePullback g).map i))
    ((Category.assoc _ _ _).trans (compare_triangle g f h w E))

lemma sub_unique (he : IsFiniteLocallyFree E) (hk : IsLineBundle K)
    (ht : Transpose E f q i) {K' : X.Modules} (hk' : IsLineBundle K')
    (j : K' ⟶ (modulePullback f).obj E) :
    Transpose E f q j ↔ ∃ a : K ≅ K', a.hom ≫ j = i := by
  obtain ⟨d,hd⟩ := (transpose_iff f q i).mp ht
  rw [transpose_iff]
  constructor
  · rintro ⟨e,heq⟩
    obtain ⟨a,ha⟩ := lift_iso (line_finite hk) (line_finite hk') (e.symm ≪≫ d)
    refine ⟨a,D_inj (pull_finite f he) ?_⟩
    have := comparisonIso f he
    apply (cancel_epi (dualComparison f E)).mp
    rw [D_comp, ha, ← Category.assoc, ← heq, ← hd, Iso.trans_hom, Iso.symm_hom,
      Category.assoc, Iso.hom_inv_id_assoc]
  · rintro ⟨a,rfl⟩
    refine ⟨d ≪≫ (DI a).symm,?_⟩
    change q ≫ d.hom ≫ D a.inv = _
    rw [← Category.assoc,hd,Category.assoc,← D_comp,Iso.inv_hom_id_assoc]

lemma quot_unique (ht : Transpose E f q i) {L' : X.Modules}
    (r : (modulePullback f).obj (dual E) ⟶ L') :
    Transpose E f r i ↔ ∃ a : L ≅ L', q ≫ a.hom = r := by
  obtain ⟨d,hd⟩ := (transpose_iff f q i).mp ht
  rw [transpose_iff]
  constructor
  · rintro ⟨e,he⟩
    exact ⟨d ≪≫ e.symm,by rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
      hd, ← he, Category.assoc, e.hom_inv_id, Category.comp_id]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a.symm ≪≫ d,by rw [Iso.trans_hom,Iso.symm_hom,Category.assoc,
      Iso.hom_inv_id_assoc,hd]⟩

theorem correspondence : Specs.GeoVolumeTwo.BundleTranspose.correspondence.{u} := by
  intro S X E he f
  have := comparisonIso f he
  have hf := pull_finite f he
  refine ⟨?_,?_,?_⟩
  · intro L q hq
    have hb := bid_iso (line_finite L.property)
    obtain ⟨i,hi⟩ := D_full hf (inv (dualComparison f E) ≫ q ≫ bid L.val)
    have ht : Transpose E f q i := by
      apply (transpose_iff f q i).mpr
      exact ⟨asIso (bid L.val), by rw [hi,IsIso.hom_inv_id_assoc]; rfl⟩
    have hk := LineBundles.dualIsLineBundle _ _ L.property
    exact ⟨⟨_,hk⟩,i,split_transpose he hk ht,ht⟩
  · intro K i hi
    have := (split_iff K.property hf i).mp hi
    exact ⟨⟨_,LineBundles.dualIsLineBundle _ _ K.property⟩,
      dualComparison f E ≫ D i, inferInstance,
      (transpose_iff f _ _).mpr ⟨Iso.refl _,Category.comp_id _⟩⟩
  · intro L K q i hq _ ht
    refine ⟨fun K' j _ => sub_unique he K.property ht K'.property j,
      fun _ r _ => quot_unique ht r,?_⟩
    intro Y g h w
    have ht' := transpose_pull K.property ht g h w
    have hp : Epi ((triangle (dual E) w).hom ≫ (modulePullback g).map q) := by
      unfold modulePullback
      infer_instance
    exact ⟨hp,split_transpose he (LineBundles.pullbackIsLineBundle g _ K.property) ht',ht'⟩

end GeoVolumeTwo.BundleTranspose
