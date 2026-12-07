import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHomResolutions
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.AcyclicTermComparison
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject
open CochainComplex.HomComplex
open Specs.SchemeFoundations.DerivedSheafHomResolutions

universe u

namespace SchemeFoundations.DerivedSheafHom.Resolutions

open LineBundleSpecs (internalHom homToSheaf HomOn IsFiniteLocallyFree unit)
open private homOn_ext mapHomOn homPresheafMap restrictPresheaf
  restrictHomPresheafIso homPresheafUnitIso isIso_of_locally_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

set_option maxRecDepth 1024
set_option linter.style.haveILetI false
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}}

private lemma map_on_section (H : InternalMaps.{u}) {A A' B B' : X.Modules}
    (a : A' ⟶ A) (b : B ⟶ B') (U : X.Opens) (v : HomOn A B U) :
    (H.map a b).app U ((homToSheaf A B).app (op U) v) =
      (homToSheaf A' B').app (op U) (mapHomOn a b v) := by
  obtain ⟨w, hw, h⟩ := H.app a b U v
  have he : w = mapHomOn a b v := homOn_ext fun V s => h V s
  rwa [he] at hw

private lemma hom_ext_sections {A B T : X.Modules} {f g : internalHom A B ⟶ T}
    (h : ∀ (U : X.Opens) (v : HomOn A B U),
      f.app U ((homToSheaf A B).app (op U) v) =
        g.app U ((homToSheaf A B).app (op U) v)) : f = g := by
  letI : IsIso (homToSheaf A B) := LineBundles.homSections X A B
  ext U s
  let E := PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)
  let e := E.mapIso (asIso (homToSheaf A B))
  obtain ⟨v, hv⟩ := e.toLinearEquiv.surjective s
  exact hv ▸ h U v

@[simp] private lemma hom_map_id (H : InternalMaps.{u}) (A B : X.Modules) :
    H.map (𝟙 A) (𝟙 B) = 𝟙 _ := by
  apply hom_ext_sections
  intro U v
  rw [map_on_section]
  exact congrArg (fun v : HomOn A B U => (homToSheaf A B).app (op U) v)
    (homOn_ext fun _ _ => rfl)

@[reassoc] private lemma hom_map_comp (H : InternalMaps.{u})
    {A A' A'' B B' B'' : X.Modules}
    (a : A' ⟶ A) (a' : A'' ⟶ A') (b : B ⟶ B') (b' : B' ⟶ B'') :
    H.map a b ≫ H.map a' b' = H.map (a' ≫ a) (b ≫ b') := by
  apply hom_ext_sections
  intro U v
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, map_on_section]
  exact congrArg (fun v : HomOn A'' B'' U => (homToSheaf A'' B'').app (op U) v)
    (homOn_ext fun _ _ => rfl)

@[simp] private lemma hom_map_zero_left (H : InternalMaps.{u})
    {A A' B B' : X.Modules} (b : B ⟶ B') :
    H.map (0 : A' ⟶ A) b = 0 := by
  apply hom_ext_sections
  intro U v
  rw [map_on_section]
  have h : mapHomOn (0 : A' ⟶ A) b v = 0 := by
    apply homOn_ext
    intro V s
    change b.app V.left ((v.val.app (op V)) (0 : Γ(A, V.left))) = 0
    rw [map_zero, map_zero]
  rw [h, map_zero]
  rfl

@[simp] private lemma hom_map_zero_right (H : InternalMaps.{u})
    {A A' B B' : X.Modules} (a : A' ⟶ A) :
    H.map a (0 : B ⟶ B') = 0 := by
  apply hom_ext_sections
  intro U v
  rw [map_on_section]
  have h : mapHomOn a (0 : B ⟶ B') v = 0 := homOn_ext fun _ _ => rfl
  rw [h, map_zero]
  rfl

private lemma hom_map_add_left (H : InternalMaps.{u})
    {A A' B B' : X.Modules} (a a' : A' ⟶ A) (b : B ⟶ B') :
    H.map (a + a') b = H.map a b + H.map a' b := by
  apply hom_ext_sections
  intro U v
  change _ = (H.map a b).app U _ + (H.map a' b).app U _
  rw [map_on_section, map_on_section, map_on_section, ← ((homToSheaf A' B').app (op U)).hom.map_add]
  apply congrArg (fun w : HomOn A' B' U => (homToSheaf A' B').app (op U) w)
  apply homOn_ext
  intro V s
  change b.app V.left ((v.val.app (op V)) (a.app V.left s + a'.app V.left s)) =
    b.app V.left ((v.val.app (op V)) (a.app V.left s)) +
      b.app V.left ((v.val.app (op V)) (a'.app V.left s))
  rw [map_add, map_add]

private lemma hom_map_add_right (H : InternalMaps.{u})
    {A A' B B' : X.Modules} (a : A' ⟶ A) (b b' : B ⟶ B') :
    H.map a (b + b') = H.map a b + H.map a b' := by
  apply hom_ext_sections
  intro U v
  change _ = (H.map a b).app U _ + (H.map a b').app U _
  rw [map_on_section, map_on_section, map_on_section, ← ((homToSheaf A' B').app (op U)).hom.map_add]
  apply congrArg (fun w : HomOn A' B' U => (homToSheaf A' B').app (op U) w)
  exact homOn_ext fun _ _ => rfl

private abbrev coefficient (H : InternalMaps.{u}) (A : X.Modules) : X.Modules ⥤ X.Modules where
  obj B := internalHom A B
  map b := H.map (𝟙 A) b
  map_id B := hom_map_id H A B
  map_comp b b' := by rw [hom_map_comp, Category.comp_id]

private instance (H : InternalMaps.{u}) (A : X.Modules) : (coefficient H A).Additive where
  map_add := hom_map_add_right H (𝟙 A) _ _

private def coefficientCongr (H : InternalMaps.{u}) {A A' : X.Modules} (e : A ≅ A') :
    coefficient H A ≅ coefficient H A' :=
  NatIso.ofComponents (fun B => {
    hom := H.map e.inv (𝟙 B)
    inv := H.map e.hom (𝟙 B)
    hom_inv_id := by rw [hom_map_comp, e.hom_inv_id, Category.comp_id, hom_map_id]
    inv_hom_id := by rw [hom_map_comp, e.inv_hom_id, Category.comp_id, hom_map_id] })
    (fun b => by
      change H.map _ b ≫ H.map _ (𝟙 _) = H.map _ (𝟙 _) ≫ H.map _ b
      simp only [hom_map_comp, Category.id_comp, Category.comp_id])

private lemma hom_zero_source (H : InternalMaps.{u}) {A : X.Modules}
    (hA : IsZero A) (B : X.Modules) : IsZero (internalHom A B) := by
  apply (IsZero.iff_id_eq_zero _).2
  rw [← hom_map_id H A B, hA.eq_of_src (𝟙 A) 0, hom_map_zero_left]

private lemma presheaf_map (H : InternalMaps.{u}) {A A' B B' : X.Modules}
    (a : A' ⟶ A) (b : B ⟶ B') :
    homToSheaf A B ≫ (H.map a b).val =
      homPresheafMap a b ≫ homToSheaf A' B' := by
  ext U v
  exact map_on_section H a b U.unop v

private def unitComparison (H : InternalMaps.{u}) (X : Scheme.{u}) :
    coefficient H (unit X) ≅ 𝟭 X.Modules := by
  let e (B : X.Modules) : internalHom (unit X) B ≅ B := by
    letI := LineBundles.homSections X (unit X) B
    exact (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).preimageIso
      ((asIso (homToSheaf (unit X) B)).symm ≪≫ homPresheafUnitIso B)
  refine NatIso.ofComponents e ?_
  intro B B' b
  apply (SheafOfModules.forget X.ringCatSheaf).map_injective
  letI := LineBundles.homSections X (unit X) B
  letI := LineBundles.homSections X (unit X) B'
  apply (cancel_epi (homToSheaf (unit X) B)).mp
  change homToSheaf (unit X) B ≫ (H.map (𝟙 _) b).val ≫
      (asIso (homToSheaf (unit X) B')).inv ≫ (homPresheafUnitIso B').hom =
    homToSheaf (unit X) B ≫ (asIso (homToSheaf (unit X) B)).inv ≫
      (homPresheafUnitIso B).hom ≫ b.val
  rw [← Category.assoc, presheaf_map, Category.assoc]
  have h₁ := (asIso (homToSheaf (unit X) B')).hom_inv_id_assoc (homPresheafUnitIso B').hom
  have h₂ := (asIso (homToSheaf (unit X) B)).hom_inv_id_assoc
    ((homPresheafUnitIso B).hom ≫ b.val)
  erw [h₁, h₂]
  ext U v
  rfl

private def restrictionComparison (H : InternalMaps.{u}) (f : Y ⟶ X)
    [IsOpenImmersion f] (A : X.Modules) :
    coefficient H A ⋙ Scheme.Modules.restrictFunctor f ≅
      Scheme.Modules.restrictFunctor f ⋙ coefficient H (A.restrict f) := by
  let R := restrictPresheaf f
  let J := Scheme.Modules.restrictFunctor f
  let e (B : X.Modules) : (internalHom A B).restrict f ≅
      internalHom (A.restrict f) (B.restrict f) := by
    letI := LineBundles.homSections X A B
    letI := LineBundles.homSections Y (A.restrict f) (B.restrict f)
    exact (SheafOfModules.fullyFaithfulForget Y.ringCatSheaf).preimageIso
      ((R.mapIso (asIso (homToSheaf A B))).symm ≪≫
        restrictHomPresheafIso f A B ≪≫ asIso (homToSheaf (A.restrict f) (B.restrict f)))
  refine NatIso.ofComponents e ?_
  intro B B' b
  apply (SheafOfModules.forget Y.ringCatSheaf).map_injective
  letI := LineBundles.homSections X A B
  letI := LineBundles.homSections X A B'
  letI := LineBundles.homSections Y (A.restrict f) (B.restrict f)
  letI := LineBundles.homSections Y (A.restrict f) (B'.restrict f)
  apply (cancel_epi (R.map (homToSheaf A B))).mp
  change R.map (homToSheaf A B) ≫ R.map (H.map (𝟙 _) b).val ≫
      R.map (inv (homToSheaf A B')) ≫ (restrictHomPresheafIso f A B').hom ≫ _ =
    R.map (homToSheaf A B) ≫ R.map (inv (homToSheaf A B)) ≫
      (restrictHomPresheafIso f A B).hom ≫
      homToSheaf (A.restrict f) (B.restrict f) ≫ (H.map (𝟙 _) (J.map b)).val
  have hL : (R.map (homToSheaf A B) ≫ R.map (H.map (𝟙 A) b).val) ≫
      R.map (inv (homToSheaf A B')) = R.map (homPresheafMap (𝟙 A) b) := by
    rw [← R.map_comp, presheaf_map, ← R.map_comp, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  have hR : R.map (homToSheaf A B) ≫ R.map (inv (homToSheaf A B)) = 𝟙 _ := by
    rw [← R.map_comp, IsIso.hom_inv_id, R.map_id]
  rw [← Category.assoc, ← Category.assoc (R.map (homToSheaf A B)), ← Category.assoc,
    hL, hR, Category.id_comp]
  have hB := presheaf_map H (𝟙 (A.restrict f)) (J.map b)
  rw [← Category.assoc (restrictHomPresheafIso f A B).hom, Category.assoc, hB]
  have h : R.map (homPresheafMap (𝟙 A) b) ≫ (restrictHomPresheafIso f A B').hom =
      (restrictHomPresheafIso f A B).hom ≫ homPresheafMap (𝟙 (A.restrict f)) (J.map b) := by
    ext U v
    apply homOn_ext
    intro V s
    rfl
  rw [reassoc_of% h]
  rfl

private def freeBiproduct (X : Scheme.{u}) (ι : Type u) [Finite ι] :
    SheafOfModules.free (R := X.ringCatSheaf) ι ≅ ⨁ (fun _ : ι => unit X) :=
  (SheafOfModules.isColimitFreeCofan ι).coconePointUniqueUpToIso (biproduct.isColimit (fun _ : ι => unit X))

-- Precomposing with the unit summand inclusions yields the product coordinates.
private def biproductComparison (H : InternalMaps.{u}) (X : Scheme.{u})
    (ι : Type u) [Fintype ι] :
    coefficient H (⨁ (fun _ : ι => unit X)) ≅
      (Functor.const (Discrete ι) : X.Modules ⥤ _) ⋙ lim := by
  classical
  let A := ⨁ (fun _ : ι => unit X)
  let e := unitComparison H X
  let j (i : ι) : unit X ⟶ A := biproduct.ι (fun _ : ι => unit X) i
  let p (i : ι) : A ⟶ unit X := biproduct.π (fun _ : ι => unit X) i
  let D := (Functor.const (Discrete ι) : X.Modules ⥤ _)
  let cone (B : X.Modules) : Cone (D.obj B) :=
    Fan.mk (internalHom A B) (fun i => H.map (j i) (𝟙 B) ≫ e.hom.app B)
  have proj (B : X.Modules) (i : ι) :
      limit.lift (D.obj B) (cone B) ≫ limit.π (D.obj B) (Discrete.mk i) =
        H.map (j i) (𝟙 B) ≫ e.hom.app B :=
    limit.lift_π (cone B) (Discrete.mk i)
  have projMap {B B' : X.Modules} (b : B ⟶ B') (i : ι) :
      lim.map (D.map b) ≫ limit.π (D.obj B') (Discrete.mk i) =
        limit.π (D.obj B) (Discrete.mk i) ≫ b :=
    limMap_π (D.map b) (Discrete.mk i)
  let eB (B : X.Modules) : internalHom A B ≅ limit (D.obj B) := {
    hom := limit.lift _ (cone B)
    inv := ∑ i : ι, limit.π (D.obj B) (Discrete.mk i) ≫ e.inv.app B ≫ H.map (p i) (𝟙 B)
    hom_inv_id := by
      simp only [Preadditive.comp_sum, reassoc_of% (proj B _)]
      have hh : e.hom.app B ≫ e.inv.app B = 𝟙 (internalHom (unit X) B) :=
        (e.app B).hom_inv_id
      simp only [reassoc_of% hh, hom_map_comp, Category.comp_id]
      let m : (A ⟶ A) →+ (internalHom A B ⟶ internalHom A B) := {
        toFun := fun a => H.map a (𝟙 B)
        map_zero' := hom_map_zero_left H _
        map_add' := fun _ _ => hom_map_add_left H _ _ _ }
      change (∑ i, m (p i ≫ j i)) = _
      rw [← map_sum, biproduct.total]
      exact hom_map_id H A B
    inv_hom_id := by
      apply limit.hom_ext
      rintro ⟨i⟩
      simp only [Preadditive.sum_comp, Category.assoc, proj B, hom_map_comp_assoc,
        Category.comp_id, Category.id_comp]
      rw [Finset.sum_eq_single i]
      · simp [j, p]
        exact Category.comp_id _
      · intro k _ hk
        simp [j, p, Ne.symm hk]
      · simp }
  refine NatIso.ofComponents eB ?_
  intro B B' b
  apply limit.hom_ext
  rintro ⟨i⟩
  change (H.map (𝟙 A) b ≫ limit.lift _ (cone B')) ≫ limit.π (D.obj B') ⟨i⟩ =
    (limit.lift _ (cone B) ≫ lim.map (D.map b)) ≫ limit.π (D.obj B') ⟨i⟩
  rw [Category.assoc, proj B', Category.assoc, projMap b, reassoc_of% (proj B i)]
  have h := e.hom.naturality b
  change H.map (𝟙 (unit X)) b ≫ e.hom.app B' = e.hom.app B ≫ b at h
  rw [← h]
  simp only [hom_map_comp_assoc, Category.id_comp, Category.comp_id]

private lemma free_coefficient_exact (H : InternalMaps.{u}) (X : Scheme.{u})
    (ι : Type u) [Fintype ι] :
    (coefficient H (SheafOfModules.free (R := X.ringCatSheaf) ι)).PreservesHomology := by
  let F : X.Modules ⥤ X.Modules := (Functor.const (Discrete ι) : X.Modules ⥤ _) ⋙ lim
  let e : coefficient H (SheafOfModules.free ι) ≅ F :=
    coefficientCongr H (freeBiproduct X ι) ≪≫ biproductComparison H X ι
  letI : PreservesFiniteLimits F := inferInstanceAs (PreservesFiniteLimits (_ ⋙ lim))
  letI : PreservesFiniteColimits F := inferInstanceAs (PreservesFiniteColimits (_ ⋙ lim))
  letI : PreservesFiniteLimits (coefficient H (SheafOfModules.free (R := X.ringCatSheaf) ι)) :=
    preservesFiniteLimits_of_natIso e.symm
  letI : PreservesFiniteColimits (coefficient H (SheafOfModules.free (R := X.ringCatSheaf) ι)) :=
    preservesFiniteColimits_of_natIso e.symm
  let G := coefficient H (SheafOfModules.free (R := X.ringCatSheaf) ι)
  have h : PreservesFiniteLimits G ∧ PreservesFiniteColimits G := ⟨inferInstance, inferInstance⟩
  exact (G.exact_tfae.out 4 3).mp h

-- Exactness is checked after restricting to a free trivialization at each point.
private lemma coefficient_exact (H : InternalMaps.{u}) (A : X.Modules)
    (hA : IsFiniteLocallyFree A) : (coefficient H A).PreservesHomology := by
  apply ((coefficient H A).exact_tfae.out 2 3).mp
  intro K hK
  let L := K.map (coefficient H A)
  change L.Exact
  rw [L.exact_iff_isZero_homology]
  let g : L.homology ⟶ 0 := 0
  have hg : IsIso g := by
    apply isIso_of_locally_app
    intro x
    obtain ⟨U, hx, n, ⟨frame⟩⟩ := hA x
    let J := Scheme.Modules.restrictFunctor U.ι
    letI : PreservesFiniteLimits J := DerivedSchemeSections.openRestrictionPreservesFiniteLimits U
    letI : PreservesFiniteColimits J := inferInstanceAs
      (PreservesFiniteColimits (Scheme.Modules.restrictFunctor U.ι))
    letI : J.Additive := Functor.additive_of_preserves_binary_products J
    have hJ : PreservesFiniteLimits J ∧ PreservesFiniteColimits J := ⟨inferInstance, inferInstance⟩
    letI : J.PreservesHomology := (J.exact_tfae.out 4 3).mp hJ
    let F := coefficient H (SheafOfModules.free (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin n)))
    letI : F.PreservesHomology := free_coefficient_exact H U.toScheme (ULift.{u} (Fin n))
    let e : coefficient H A ⋙ J ≅ J ⋙ F :=
      restrictionComparison H U.ι A ≪≫ Functor.isoWhiskerLeft J (coefficientCongr H frame)
    have h₁ : ((K.map J).map F).Exact := (hK.map J).map F
    have h₂ : (L.map J).Exact := by
      apply ShortComplex.exact_of_iso (K.mapNatIso e).symm
      exact h₁
    have hz : IsZero (J.obj L.homology) :=
      ((L.map J).exact_iff_isZero_homology.mp h₂).of_iso (L.mapHomologyIso J).symm
    have hz' : IsZero (J.obj (0 : X.Modules)) := J.map_isZero (isZero_zero _)
    letI : IsIso (J.map g) := isIso_of_source_target_iso_zero _ hz.isoZero hz'.isoZero
    refine ⟨U, hx, ?_⟩
    intro V hV
    let W := U.ι ⁻¹ᵁ V
    have hW : U.ι ''ᵁ W = V := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, U.opensRange_ι, inf_eq_right.mpr hV]
    rw [← hW]
    have hi := (Scheme.Modules.Hom.isIso_iff_isIso_app (φ := J.map g)).mp inferInstance W
    exact hi
  exact (isZero_zero _).of_iso (asIso g)

private lemma coefficient_quasiIso (H : InternalMaps.{u}) (A : X.Modules)
    (hA : IsFiniteLocallyFree A ∨ IsZero A) {N I : Complex X} (b : N ⟶ I) [QuasiIso b] :
    QuasiIso (((coefficient H A).mapHomologicalComplex (.up ℤ)).map b) := by
  rcases hA with hA | hA
  · letI := coefficient_exact H A hA
    infer_instance
  · let F := coefficient H A
    have hz (B : Complex X) : IsZero ((F.mapHomologicalComplex (.up ℤ)).obj B) := by
      apply (IsZero.iff_id_eq_zero _).2
      apply HomologicalComplex.hom_ext
      intro p
      exact (hom_zero_source H hA (B.X p)).eq_of_src _ _
    letI : IsIso ((F.mapHomologicalComplex (.up ℤ)).map b) :=
      isIso_of_source_target_iso_zero _ (hz N).isoZero (hz I).isoZero
    infer_instance

section Filtration

variable {H : InternalMaps.{u}} (S : SignedModel H)

private abbrev total (A B : Complex X) : Complex X := (S.total X).obj (op A, B)

private abbrev totalMap {A A' B B' : Complex X} (a : A' ⟶ A) (b : B ⟶ B') :
    total S A B ⟶ total S A' B' :=
  (S.total X).map (X := (op A, B)) (Y := (op A', B')) (a.op, b)

private def projection (A B : Complex X) (r : ℤ) (t : Triplet r) :
    (total S A B).X r ⟶ internalHom (A.X t.p) (B.X t.q) :=
  (S.degreeIso A B r).hom ≫ Pi.π _ t

private lemma projection_ext {T : X.Modules} (A B : Complex X) (r : ℤ)
    (a b : T ⟶ (total S A B).X r)
    (h : ∀ t : Triplet r, a ≫ projection S A B r t = b ≫ projection S A B r t) :
    a = b := by
  apply (cancel_mono (S.degreeIso A B r).hom).mp
  apply Pi.hom_ext
  intro t
  simpa only [projection, Category.assoc] using h t

private def liftDegree {T : X.Modules} (A B : Complex X) (r : ℤ)
    (f : ∀ t : Triplet r, T ⟶ internalHom (A.X t.p) (B.X t.q)) :
    T ⟶ (total S A B).X r := Pi.lift f ≫ (S.degreeIso A B r).inv

@[reassoc (attr := simp)] private lemma liftDegree_projection {T : X.Modules}
    (A B : Complex X) (r : ℤ)
    (f : ∀ t : Triplet r, T ⟶ internalHom (A.X t.p) (B.X t.q)) (t : Triplet r) :
    liftDegree S A B r f ≫ projection S A B r t = f t := by
  simp [liftDegree, projection]

@[reassoc] private lemma totalMap_projection {A A' B B' : Complex X}
    (a : A' ⟶ A) (b : B ⟶ B') (r : ℤ) (t : Triplet r) :
    (totalMap S a b).f r ≫ projection S A' B' r t =
      projection S A B r t ≫ H.map (a.f t.p) (b.f t.q) := by
  simpa only [projection, Category.assoc] using S.map_degree a b r t

private lemma totalMap_comp {A A' A'' B B' B'' : Complex X}
    (a : A' ⟶ A) (a' : A'' ⟶ A') (b : B ⟶ B') (b' : B' ⟶ B'') :
    totalMap S a b ≫ totalMap S a' b' = totalMap S (a' ≫ a) (b ≫ b') :=
  ((S.total X).map_comp (X := (op A, B)) (Y := (op A', B')) (Z := (op A'', B''))
    (a.op, b) (a'.op, b')).symm

private lemma totalMap_zero_left {A A' B B' : Complex X} (b : B ⟶ B') :
    totalMap S (0 : A' ⟶ A) b = 0 := by
  apply HomologicalComplex.hom_ext
  intro r
  apply projection_ext S
  intro t
  rw [totalMap_projection]
  simp

private def totalSequence (K : ShortComplex (Complex X)) (B : Complex X) :
    ShortComplex (Complex X) :=
  ShortComplex.mk (totalMap S K.g (𝟙 B)) (totalMap S K.f (𝟙 B)) (by
    rw [totalMap_comp, K.zero, totalMap_zero_left])

-- Each product of the degreewise split sequences inherits its splitting.
private lemma totalSequence_shortExact (K : ShortComplex (Complex X)) (B : Complex X)
    (split : ∀ p, (K.map (HomologicalComplex.eval _ _ p)).Splitting) :
    (totalSequence S K B).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro r
  let Q := (totalSequence S K B).map (HomologicalComplex.eval _ _ r)
  let tr (t : Triplet r) := split t.p
  let p := liftDegree S K.X₃ B r (fun t =>
    projection S K.X₂ B r t ≫ H.map (tr t).s (𝟙 (B.X t.q)))
  let j := liftDegree S K.X₂ B r (fun t =>
    projection S K.X₁ B r t ≫ H.map (tr t).r (𝟙 (B.X t.q)))
  have hg (t : Triplet r) : (tr t).s ≫ K.g.f t.p = 𝟙 (K.X₃.X t.p) := (tr t).s_g
  have hf (t : Triplet r) : K.f.f t.p ≫ (tr t).r = 𝟙 _ := (tr t).f_r
  have ht (t : Triplet r) :
      (show K.X₂.X t.p ⟶ K.X₂.X t.p from K.g.f t.p ≫ (tr t).s) +
      (show K.X₂.X t.p ⟶ K.X₂.X t.p from (tr t).r ≫ K.f.f t.p) = 𝟙 _ := by
    rw [add_comm]
    exact (tr t).id
  have hQ : Q.Splitting := {
    r := p
    s := j
    f_r := by
      apply projection_ext S
      intro t
      change (totalMap S K.g (𝟙 B)).f r ≫ p ≫ projection S K.X₃ B r t = _
      rw [show p ≫ projection S K.X₃ B r t = _ from liftDegree_projection S _ _ _ _ _,
        totalMap_projection_assoc]
      simp only [HomologicalComplex.id_f, hom_map_comp, Category.comp_id, hg, hom_map_id, Category.id_comp]
    s_g := by
      apply projection_ext S
      intro t
      change j ≫ (totalMap S K.f (𝟙 B)).f r ≫ projection S K.X₁ B r t = _
      rw [totalMap_projection, ← Category.assoc j,
        show j ≫ projection S K.X₂ B r t = _ from liftDegree_projection S _ _ _ _ _]
      simp only [Category.assoc, HomologicalComplex.id_f, hom_map_comp, Category.comp_id,
        hf, hom_map_id, Category.id_comp]
    id := by
      apply projection_ext S
      intro t
      change (p ≫ (totalMap S K.g (𝟙 B)).f r + (totalMap S K.f (𝟙 B)).f r ≫ j) ≫
        projection S K.X₂ B r t = _
      simp only [Preadditive.add_comp, Category.assoc, totalMap_projection, p, j,
        liftDegree_projection_assoc, liftDegree_projection, totalMap_projection_assoc,
        HomologicalComplex.id_f, hom_map_comp, Category.comp_id, ← Preadditive.comp_add,
        ← hom_map_add_left, ht, hom_map_id, Category.id_comp] }
  exact hQ.shortExact

private def totalSequenceMap (K : ShortComplex (Complex X)) {B B' : Complex X}
    (b : B ⟶ B') : totalSequence S K B ⟶ totalSequence S K B' where
  τ₁ := totalMap S (𝟙 K.X₃) b
  τ₂ := totalMap S (𝟙 K.X₂) b
  τ₃ := totalMap S (𝟙 K.X₁) b
  comm₁₂ := by
    change totalMap S _ _ ≫ totalMap S _ _ = totalMap S _ _ ≫ totalMap S _ _
    simp only [totalMap_comp, Category.comp_id, Category.id_comp]
  comm₂₃ := by
    change totalMap S _ _ ≫ totalMap S _ _ = totalMap S _ _ ≫ totalMap S _ _
    simp only [totalMap_comp, Category.comp_id, Category.id_comp]

private lemma quasiIso_middle {K L : ShortComplex (Complex X)} (f : K ⟶ L)
    (hK : K.ShortExact) (hL : L.ShortExact) (h₁ : QuasiIso f.τ₁) (h₃ : QuasiIso f.τ₃) :
    QuasiIso f.τ₂ := by
  rw [quasiIso_iff]
  intro r
  rw [quasiIsoAt_iff_isIso_homologyMap]
  open HomologicalComplex HomologicalComplex.HomologySequence ComposableArrows in
  let α := mapComposableArrows₅ f hK hL (r - 1) r (by change r - 1 + 1 = r; omega)
  open HomologicalComplex HomologicalComplex.HomologySequence ComposableArrows in
  let β := mapComposableArrows₅ f hK hL r (r + 1) rfl
  -- Only the central five terms of the long exact sequence are needed.
  open HomologicalComplex HomologicalComplex.HomologySequence ComposableArrows in
  have h (D : ShortComplex (Complex X)) (hD : D.ShortExact) :
      (mk₄ (hD.δ (r - 1) r (by change r - 1 + 1 = r; omega)) (homologyMap D.f r) (homologyMap D.g r)
        (hD.δ r (r + 1) rfl)).Exact :=
    exact_of_δ₀ (hD.homology_exact₁ (r - 1) r (by change r - 1 + 1 = r; omega)).exact_toComposableArrows
      (exact_of_δ₀ (hD.homology_exact₂ r).exact_toComposableArrows
        (hD.homology_exact₃ r (r + 1) rfl).exact_toComposableArrows)
  open HomologicalComplex HomologicalComplex.HomologySequence ComposableArrows in
  let γ : _ ⟶ _ :=
    homMk₄ (f := mk₄ (hK.δ (r - 1) r (by change r - 1 + 1 = r; omega))
      (homologyMap K.f r) (homologyMap K.g r) (hK.δ r (r + 1) rfl))
      (g := mk₄ (hL.δ (r - 1) r (by change r - 1 + 1 = r; omega))
      (homologyMap L.f r) (homologyMap L.g r) (hL.δ r (r + 1) rfl))
      (homologyMap f.τ₃ (r - 1)) (homologyMap f.τ₁ r) (homologyMap f.τ₂ r)
      (homologyMap f.τ₃ r) (homologyMap f.τ₁ (r + 1))
      (naturality' α 2 3) (naturality' β 0 1) (naturality' β 1 2) (naturality' β 2 3)
  exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono (h K hK) (h L hL) γ
    (by dsimp [γ]; infer_instance) (by dsimp [γ]; infer_instance)
    (by dsimp [γ]; infer_instance) (by dsimp [γ]; infer_instance)

-- For a source supported in one degree, only one product factor can be nonzero.
private def singleDegreeIso (A B : Complex X) (a : ℤ)
    (hA : ∀ p, p ≠ a → IsZero (A.X p)) (r : ℤ) :
    (total S A B).X r ≅ internalHom (A.X a) (B.X (a + r)) := by
  classical
  let t₀ : Triplet r := ⟨a, a + r, rfl⟩
  have ht (t : Triplet r) (h : t.p = a) : t₀ = t := by
    obtain ⟨p, q, hpq⟩ := t
    change p = a at h
    subst p q
    rfl
  let i := liftDegree S A B r (fun t =>
    if h : t.p = a then eqToHom (congrArg (fun t : Triplet r =>
      internalHom (A.X t.p) (B.X t.q)) (ht t h)) else 0)
  refine ⟨projection S A B r t₀, i, ?_, ?_⟩
  · apply projection_ext S
    intro t
    by_cases h : t.p = a
    · rw [← ht t h]
      simp [i, t₀]
    · exact (hom_zero_source H (hA t.p h) (B.X t.q)).eq_of_tgt _ _
  · simp [i, t₀]

private def translateDegree (a : ℤ) : (ComplexShape.up ℤ).Embedding (.up ℤ) :=
  ComplexShape.Embedding.mk' _ _ (a + ·) (fun _ _ h => Int.add_left_cancel h)
    (fun i j => by change i + 1 = j ↔ (a + i) + 1 = a + j; omega)

private instance (a : ℤ) : (translateDegree a).IsRelIff := by
  unfold translateDegree
  infer_instance

private lemma translate_quasiIso (a : ℤ) {N I : Complex X} (b : N ⟶ I) [QuasiIso b] :
    QuasiIso (HomologicalComplex.restrictionMap b (translateDegree a)) := by
  rw [quasiIso_iff]
  intro r
  let e := translateDegree a
  have hp : (ComplexShape.up ℤ).prev r = r - 1 :=
    (ComplexShape.up ℤ).prev_eq' (show r - 1 + 1 = r by omega)
  have hq : (ComplexShape.up ℤ).next r = r + 1 := (ComplexShape.up ℤ).next_eq' rfl
  rw [quasiIsoAt_iff' _ (r - 1) r (r + 1) hp hq]
  have hp' : (ComplexShape.up ℤ).prev (e.f r) = e.f (r - 1) :=
    (ComplexShape.up ℤ).prev_eq' (e.rel (show r - 1 + 1 = r by omega))
  have hq' : (ComplexShape.up ℤ).next (e.f r) = e.f (r + 1) :=
    (ComplexShape.up ℤ).next_eq' (e.rel (show r + 1 = r + 1 from rfl))
  exact (quasiIsoAt_iff' b _ _ _ hp' hq').mp (inferInstance : QuasiIsoAt b (e.f r))

private lemma single_quasiIso (A : Complex X) (a : ℤ)
    (hA : ∀ p, p ≠ a → IsZero (A.X p))
    (ha : IsFiniteLocallyFree (A.X a) ∨ IsZero (A.X a))
    {N I : Complex X} (b : N ⟶ I) [QuasiIso b] :
    QuasiIso (totalMap S (𝟙 A) b) := by
  let F := (coefficient H (A.X a)).mapHomologicalComplex (.up ℤ)
  let e (B : Complex X) : total S A B ≅ (F.obj B).restriction (translateDegree a) := by
    refine HomologicalComplex.Hom.isoOfComponents (singleDegreeIso S A B a hA) ?_
    intro r s hrs
    have h : r + 1 = s := hrs
    change projection S A B r ⟨a, a + r, rfl⟩ ≫ H.map (𝟙 _) (B.d (a + r) (a + s)) =
      (total S A B).d r s ≫ projection S A B s ⟨a, a + s, rfl⟩
    have hd := S.differential A B r s h a (a + s) rfl
    change (total S A B).d r s ≫ projection S A B s ⟨a, a + s, rfl⟩ =
      projection S A B r ⟨a, a + r, rfl⟩ ≫ H.map (𝟙 _) (B.d (a + r) (a + s)) +
      s.negOnePow • (projection S A B r ⟨a + 1, a + s, by omega⟩ ≫ H.map (A.d a (a + 1)) (𝟙 _))
      at hd
    rw [hd, (hA (a + 1) (by omega)).eq_of_tgt (A.d a (a + 1)) 0]
    simp
  have he : totalMap S (𝟙 A) b ≫ (e I).hom =
      (e N).hom ≫ HomologicalComplex.restrictionMap (F.map b) (translateDegree a) := by
    apply HomologicalComplex.hom_ext
    intro r
    exact totalMap_projection S (𝟙 A) b r ⟨a, a + r, rfl⟩
  letI : QuasiIso (F.map b) := coefficient_quasiIso H (A.X a) ha b
  letI := translate_quasiIso a (F.map b)
  exact (quasiIso_iff_of_arrow_mk_iso (totalMap S (𝟙 A) b)
    (HomologicalComplex.restrictionMap (F.map b) (translateDegree a))
    (Arrow.isoMk (e N) (e I) he.symm)).2 inferInstance

open AdvancedHomologicalAlgebra.AcyclicTermComparison in
private lemma bounded_quasiIso (n : ℕ) (a : ℤ) (A : Complex X)
    [A.IsStrictlyGE a] [A.IsStrictlyLE (a + n)]
    (hA : ∀ p, IsFiniteLocallyFree (A.X p) ∨ IsZero (A.X p))
    {N I : Complex X} (b : N ⟶ I) [QuasiIso b] :
    QuasiIso (totalMap S (𝟙 A) b) := by
  induction n generalizing a A with
  | zero =>
    apply single_quasiIso S A a ?_ (hA a) b
    intro p hp
    rcases lt_or_gt_of_ne hp with h | h
    · exact A.isZero_of_isStrictlyGE a p h
    · exact A.isZero_of_isStrictlyLE (a + (0 : ℕ)) p (by omega)
  | succ n ih =>
    classical
    let K := brutalCutSequence A (a + 1)
    let U := brutalCut A (fun p => a + 1 ≤ p)
    let L := brutalCut A (fun p => p < a + 1)
    have hc (P : ℤ → Prop) [DecidablePred P] (p : ℤ) :
        IsFiniteLocallyFree ((brutalCut A P).X p) ∨ IsZero ((brutalCut A P).X p) := by
      by_cases hp : P p
      · let e := brutalCutXIso A P p hp
        rcases hA p with h | h
        · left
          intro x
          obtain ⟨V, hx, r, ⟨frame⟩⟩ := h x
          exact ⟨V, hx, r, ⟨(Scheme.Modules.restrictFunctor V.ι).mapIso e ≪≫ frame⟩⟩
        · exact Or.inr (h.of_iso e)
      · exact Or.inr (brutalCut_isZero_X A P p hp)
    letI : U.IsStrictlyGE (a + 1) := inferInstanceAs
      ((brutalCut A (fun p => a + 1 ≤ p)).IsStrictlyGE (a + 1))
    letI : U.IsStrictlyLE (a + 1 + n) := by
      have eq : a + 1 + (n : ℤ) = a + (n.succ : ℕ) := by omega
      rw [eq]
      exact inferInstanceAs ((brutalCut A (fun p => a + 1 ≤ p)).IsStrictlyLE (a + n.succ))
    have hU : QuasiIso (totalMap S (𝟙 U) b) := ih (a + 1) U (hc _)
    have hL : QuasiIso (totalMap S (𝟙 L) b) := by
      apply single_quasiIso S L a ?_ (hc _ a) b
      intro p hp
      by_cases h : p < a + 1
      · exact (A.isZero_of_isStrictlyGE a p (by omega)).of_iso
          (brutalCutXIso A (fun p => p < a + 1) p h)
      · exact brutalCut_isZero_X A (fun p => p < a + 1) p h
    exact quasiIso_middle (totalSequenceMap S K b)
      (totalSequence_shortExact S K N (brutalCutSplitting A (a + 1)))
      (totalSequence_shortExact S K I (brutalCutSplitting A (a + 1))) hL hU

/-- A bounded finite locally free source preserves coefficient quasi-isomorphisms
in any presentation of the signed sheaf Hom complex. -/
theorem locallyFreePostcomposition : LocallyFreePostcomposition.{u} := by
  intro H S X B N I f hlow hhigh hB hf
  obtain ⟨a, ha⟩ := hlow
  obtain ⟨h, hh⟩ := hhigh
  let n := (h - a).toNat
  letI : B.IsStrictlyLE (a + n) := B.isStrictlyLE_of_le h (a + n) (by dsimp [n]; omega)
  exact bounded_quasiIso S n a B (fun p => Or.inl (hB p)) f

end Filtration

end SchemeFoundations.DerivedSheafHom.Resolutions
