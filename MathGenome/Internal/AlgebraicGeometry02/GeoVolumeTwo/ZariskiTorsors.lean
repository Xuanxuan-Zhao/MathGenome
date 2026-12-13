import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.CategoryTheory.Sites.LeftExact
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZariskiTorsors
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZCoh
import Mathlib.Algebra.Category.Grp.Adjunctions

open AlgebraicGeometry CategoryTheory Opposite
open GeoVolumeTwo.Zariski
universe u
noncomputable section
namespace GeoVolumeTwo.ZariskiTorsors

theorem comparison : Specs.GeoVolumeTwo.ZariskiTorsors.comparison.{u} :=
  ZCoh.boundaries.2

def unitsFunctor : CommRingCat.{u} ⥤ AddCommGrpCat.{u} where
  obj R := AddCommGrpCat.of (Additive Rˣ)
  map f := AddCommGrpCat.ofHom (Units.map f.hom.toMonoidHom).toAdditive
  map_id _ := AddCommGrpCat.ext fun _ => congrArg Additive.ofMul (Units.ext rfl)
  map_comp _ _ := AddCommGrpCat.ext fun _ => congrArg Additive.ofMul (Units.ext rfl)

def unitSheaf (X : Scheme.{u}) : UnitSheaf X where
  group := ⟨X.presheaf ⋙ unitsFunctor, by
    apply (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)).mpr
    have h := Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat CommMonCat ⋙ forget₂ CommMonCat MonCat) X.sheaf.property
    have h' := Presheaf.isSheaf_comp_of_isSheaf _ _ MonCat.units h
    exact Presheaf.isSheaf_comp_of_isSheaf _ _ (forget GrpCat) h'⟩
  units _ := AddEquiv.refl _
  natural _ _ := rfl

variable {X : Scheme.{u}} {F G : Ab X}

def trivialTorsor (F : Ab X) : Torsor F where
  sheaf := ⟨F.obj ⋙ forget AddCommGrpCat,
    Presheaf.isSheaf_comp_of_isSheaf _ _ _ F.property⟩
  act U a t := a + (show Sec F U from t)
  zero_act U t := zero_add (show Sec F U from t)
  add_act U a b t := add_assoc a b (show Sec F U from t)
  regular U t := (Equiv.addRight (show Sec F U from t)).bijective
  res_act i a t := map_add (F.obj.map i.op).hom a t
  inhabited_locally x := ⟨⊤, by simp, ⟨(0 : Sec F ⊤)⟩⟩

theorem trivial_iff (P : Torsor F) :
    Isomorphic (trivialTorsor F) P ↔ Nonempty (P.S ⊤) := by
  constructor
  · rintro ⟨e, -⟩
    exact ⟨e ⊤ (0 : Sec F ⊤)⟩
  · rintro ⟨s⟩
    let t (U : X.Opens) := P.res (homOfLE (le_top : U ≤ ⊤)) s
    refine ⟨fun U => Equiv.ofBijective _ (P.regular U (t U)), ?_, ?_⟩
    · intro U V i a
      change P.act V (F.obj.map i.op a) (t V) = P.sheaf.obj.map i.op (P.act U a (t U))
      refine Eq.trans ?_ (P.res_act i a (t U)).symm
      apply congrArg (P.act V (F.obj.map i.op a))
      unfold t Torsor.res
      erw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    · intro U a b
      exact P.add_act U a b (t U)

theorem change_id_iff (P Q : Torsor F) :
    Change (𝟙 F) P Q ↔ Isomorphic P Q := by
  constructor
  · rintro ⟨e, hn, ha⟩
    have act : ∀ U a t, e U (P.act U a t) = Q.act U a (e U t) := ha
    have hinj (U : X.Opens) : Function.Injective (e U) := by
      intro s t h
      obtain ⟨a, rfl⟩ := (P.regular U s).2 t
      rw [act] at h
      have ha0 := (Q.regular U (e U s)).1 ((Q.zero_act U _).trans h)
      rw [← ha0]
      exact (P.zero_act U s).symm
    let m : P.sheaf ⟶ Q.sheaf := ⟨{
      app := fun U => ↾(e U.unop)
      naturality := fun U V i => ConcreteCategory.hom_ext _ _ (hn i.unop) }⟩
    have hm : Mono m := by
      constructor
      intro R f g h
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      apply ConcreteCategory.hom_ext
      intro x
      apply hinj U.unop
      exact congrArg (fun k : R ⟶ Q.sheaf => k.hom.app U x) h
    have hs : Sheaf.IsLocallySurjective m := by
      constructor
      intro U t x hx
      obtain ⟨V, hxV, ⟨s⟩⟩ := P.inhabited_locally x
      let i : U ⊓ V ⟶ U := homOfLE inf_le_left
      let r := P.res (homOfLE (inf_le_right : U ⊓ V ≤ V)) s
      obtain ⟨a, ha'⟩ := (Q.regular _ (e _ r)).2 (Q.res i t)
      exact ⟨U ⊓ V, i, ⟨P.act _ a r, (act _ a r).trans ha'⟩, hx, hxV⟩
    have : Balanced (TopCat.Sheaf (Type u) X.toTopCat) := SheafOfTypes.balanced
    have hepi : Epi m := Sheaf.epi_of_isLocallySurjective m
    have hiso : IsIso m := isIso_of_mono_of_epi _
    have hb (U : X.Opens) : Function.Bijective (e U) := by
      let j := (sheafToPresheaf (Opens.grothendieckTopology X.toTopCat) (Type u)).mapIso (@asIso _ _ _ _ m hiso)
      exact (isIso_iff_bijective (j.app (op U)).hom).mp (j.app (op U)).isIso_hom
    exact ⟨fun U => Equiv.ofBijective _ (hb U), hn, act⟩
  · rintro ⟨e, hn, ha⟩
    exact ⟨fun U => e U, hn, ha⟩

open Limits

private theorem extend {C : Type*} [Category* C] [Abelian C]
    {A B I : C} [Injective I] (d : A ⟶ B) (g : A ⟶ I)
    (h : ∀ {Z : C} (z : Z ⟶ A), z ≫ d = 0 → z ≫ g = 0) :
    ∃ l : B ⟶ I, d ≫ l = g := by
  have hk := h (kernel.ι (factorThruImage d)) (by
    conv => lhs; rhs; rw [← image.fac d]
    rw [← Category.assoc, kernel.condition, zero_comp])
  let w := Abelian.epiDesc (factorThruImage d) g hk
  refine ⟨Injective.factorThru w (image.ι d), ?_⟩
  calc
    _ = factorThruImage d ≫ image.ι d ≫ Injective.factorThru w (image.ι d) := by
      rw [← Category.assoc, image.fac]
    _ = g := by rw [Injective.comp_factorThru]; exact Abelian.comp_epiDesc _ _ _

private def freeLift {C : Type u} [SmallCategory C] (A : C ⥤ Type u)
    (B : C ⥤ AddCommGrpCat.{u}) (f : ∀ U, A.obj U → B.obj U)
    (h : ∀ {U V} (i : U ⟶ V) x, f V (A.map i x) = B.map i (f U x)) :
    A ⋙ AddCommGrpCat.free ⟶ B where
  app U := AddCommGrpCat.ofHom (FreeAbelianGroup.lift (f U))
  naturality U V i := by
    apply AddCommGrpCat.hom_ext
    change (FreeAbelianGroup.lift (f V)).comp (FreeAbelianGroup.map (A.map i)) =
      (B.map i).hom.comp (FreeAbelianGroup.lift (f U))
    ext x
    simp [h]

private def pairs (P : Torsor F) : X.Opensᵒᵖ ⥤ Type u where
  obj U := (F.obj.obj U) × (P.sheaf.obj.obj U)
  map i := ↾(fun p => (F.obj.map i p.1, P.sheaf.obj.map i p.2))
  map_id U := by ext x <;> simp
  map_comp i j := by ext x <;> simp

open FreeAbelianGroup in
private def relations (P : Torsor F) :
    pairs P ⋙ AddCommGrpCat.free ⟶ P.sheaf.obj ⋙ AddCommGrpCat.free :=
  freeLift _ _ (fun U p => @of (P.sheaf.obj.obj U) (P.act U.unop p.1 p.2) - of p.2) (by
    intro U V i p
    change @of (P.sheaf.obj.obj V) (P.act V.unop (F.obj.map i p.1) (P.sheaf.obj.map i p.2)) -
      of (P.sheaf.obj.map i p.2) = FreeAbelianGroup.map (P.sheaf.obj.map i)
        (@of (P.sheaf.obj.obj U) (P.act U.unop p.1 p.2) - of p.2)
    erw [map_sub, map_of_apply, map_of_apply, P.res_act i.unop]; rfl)

private def weights (P : Torsor F) :
    pairs P ⋙ AddCommGrpCat.free ⟶ F.obj :=
  freeLift _ _ (fun _ p => p.1) (by intros; rfl)

private theorem coordinates (P : Torsor F) (U : X.Opens) :
    ∃ b : P.S U → Sec F U, ∀ a t, b (P.act U a t) - b t = a := by
  by_cases h : Nonempty (P.S U)
  · let e : Sec F U ≃ P.S U := Equiv.ofBijective _ (P.regular U h.some)
    refine ⟨e.symm, fun a t => ?_⟩
    obtain ⟨b, rfl⟩ := e.surjective t
    have he : P.act U a (e b) = e (a+b) := (P.add_act _ _ _ _).symm
    rw [he, e.symm_apply_apply, e.symm_apply_apply, add_sub_cancel_right]
  · exact ⟨fun _ => 0, fun _ t => (h ⟨t⟩).elim⟩

private theorem weights_factor (P : Torsor F) (U : X.Opens) :
    ∃ b : (P.sheaf.obj ⋙ AddCommGrpCat.free).obj (op U) ⟶ F.obj.obj (op U),
      (relations P).app (op U) ≫ b = (weights P).app (op U) := by
  obtain ⟨b, hb⟩ := coordinates P U
  refine ⟨AddCommGrpCat.ofHom (FreeAbelianGroup.lift b), ?_⟩
  apply AddCommGrpCat.hom_ext
  change (FreeAbelianGroup.lift b).comp
    (FreeAbelianGroup.lift (fun p : Sec F U × P.S U =>
      FreeAbelianGroup.of (P.act U p.1 p.2) - FreeAbelianGroup.of p.2)) =
    FreeAbelianGroup.lift Prod.fst
  ext p
  simp [hb]

theorem injective_coordinates (P : Torsor F) [Injective G] (f : F ⟶ G) :
    Change f P (trivialTorsor G) := by
  have hi : Injective G.obj :=
    (sheafificationAdjunction (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat).map_injective G inferInstance
  obtain ⟨l, hl⟩ := extend (relations P) (weights P ≫ f.hom) (by
    intro Z z hz
    apply NatTrans.ext
    funext U
    obtain ⟨b, hb⟩ := weights_factor P U.unop
    have he : z.app U ≫ (relations P).app U = 0 := congrArg (fun k => k.app U) hz
    change z.app U ≫ (weights P).app U ≫ f.hom.app U = 0
    erw [← hb, ← Category.assoc, ← Category.assoc, he, zero_comp, zero_comp])
  refine ⟨fun U t => l.app (op U) (FreeAbelianGroup.of t), ?_, ?_⟩
  · intro U V i t
    have h := ConcreteCategory.congr_hom (l.naturality i.op) (FreeAbelianGroup.of t)
    change l.app (op V) (FreeAbelianGroup.map (P.sheaf.obj.map i.op) (FreeAbelianGroup.of t)) =
      G.obj.map i.op (l.app (op U) (FreeAbelianGroup.of t)) at h
    rw [FreeAbelianGroup.map_of_apply] at h
    exact h
  · intro U a t
    have he : (relations P).app (op U) ≫ l.app (op U) = (weights P).app (op U) ≫ f.hom.app (op U) := congrArg (fun k => k.app (op U)) hl
    have h := ConcreteCategory.congr_hom he (FreeAbelianGroup.of (a,t))
    change (l.app (op U)).hom (FreeAbelianGroup.lift (fun p : Sec F U × P.S U =>
      FreeAbelianGroup.of (P.act U p.1 p.2) - FreeAbelianGroup.of p.2)
      (FreeAbelianGroup.of (a,t))) = f.hom.app (op U)
        (FreeAbelianGroup.lift Prod.fst (FreeAbelianGroup.of (a,t))) at h
    erw [FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, map_sub] at h
    have hh := sub_eq_iff_eq_add.mp h
    exact hh

theorem injective_trivial (P : Torsor F) [Injective F] :
    Isomorphic P (trivialTorsor F) :=
  (change_id_iff _ _).mp (injective_coordinates P (𝟙 F))


open AdvancedHomologicalAlgebra.SheafTheory
open AdvancedHomologicalAlgebra.UniversalDeltaFunctors
open Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors
open Specs.SchemeFoundations.DerivedSchemeSections (transportSystem)
open private transportIsCohomological from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections

set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard

abbrev I (F : Ab X) := Injective.under F
abbrev Q (F : Ab X) := (injectiveSequence F).X₃
abbrev inc (F : Ab X) : F ⟶ I F := Injective.ι F
abbrev proj (F : Ab X) : I F ⟶ Q F := (injectiveSequence F).g
abbrev ev (X : Scheme.{u}) (U : X.Opens) := abelianSections X.toTopCat U

private def degrees (X : Scheme.{u}) (U : X.Opens) : ℕ → Ab X ⥤ AddCommGrpCat.{u}
  | 0 => ev X U
  | n+1 => H X U (n+1)

private def systemIso (X : Scheme.{u}) (U : X.Opens) :
    ∀ n, (rightSystem (ev X U)).value n ≅ degrees X U n
  | 0 => AdvancedHomologicalAlgebra.CechToCohomology.natRightDerivedIso (ev X U) 0 ≪≫
      (ev X U).rightDerivedZeroIsoSelf
  | n+1 => AdvancedHomologicalAlgebra.CechToCohomology.natRightDerivedIso (ev X U) (n+1)

private def system (X : Scheme.{u}) (U : X.Opens) :=
  transportSystem (rightSystem (ev X U)) (degrees X U) (systemIso X U)

private theorem system_exact (X : Scheme.{u}) (U : X.Opens) :
    IsCohomological (system X U) :=
  transportIsCohomological _ (rightDelta _ _ (ev X U)) _ _

def boundary (F : Ab X) : Sec (Q F) ⊤ ⟶ (H X ⊤ 1).obj F :=
  (system X ⊤).δ (injectiveSequence_shortExact F) 0

theorem boundary_surjective (F : Ab X) : Function.Surjective (boundary F) := by
  apply (AddCommGrpCat.epi_iff_surjective _).mp
  exact dimensionShift_epi _ (system_exact X ⊤)
    (fun J _ n => (ev X ⊤).isZero_rightDerived_obj_injective_succ n J) F 0

theorem boundary_eq (x y : Sec (Q F) ⊤) :
    boundary F x = boundary F y ↔ ∃ z : Sec (I F) ⊤, (proj F).hom.app (op ⊤) z = x - y := by
  have h := (system_exact X ⊤).exact₃ (injectiveSequence_shortExact F) 0
  rw [← sub_eq_zero, ← map_sub (boundary F).hom]
  constructor
  · exact (ShortComplex.ab_exact_iff _).mp h.exact (x-y)
  · rintro ⟨z, hz⟩
    rw [← hz]
    exact ConcreteCategory.congr_hom h.zero z

theorem boundary_natural (f : F ⟶ G) (x : Sec (Q F) ⊤) :
    boundary G ((injectiveSequenceMap f).τ₃.hom.app (op ⊤) x) =
      (H X ⊤ 1).map f (boundary F x) :=
  ConcreteCategory.congr_hom ((system_exact X ⊤).naturality
    (injectiveSequence_shortExact F) (injectiveSequence_shortExact G) (injectiveSequenceMap f) 0) x

theorem inc_injective (F : Ab X) (U : X.Opens) :
    Function.Injective ((inc F).hom.app (op U)) :=
  (AddCommGrpCat.mono_iff_injective _).mp
    ((system_exact X U).mono_zero (injectiveSequence_shortExact F))

theorem proj_kernel (U : X.Opens) (x : Sec (I F) U)
    (hx : (proj F).hom.app (op U) x = 0) : ∃ a : Sec F U, (inc F).hom.app (op U) a = x :=
  (ShortComplex.ab_exact_iff _).mp ((system_exact X U).exact₂
    (injectiveSequence_shortExact F) 0).exact x hx


abbrev topRes (F : Ab X) (U : X.Opens) : Sec F ⊤ →+ Sec F U :=
  (F.obj.map (homOfLE (le_top : U ≤ ⊤)).op).hom

theorem topRes_res (F : Ab X) {U V : X.Opens} (i : V ⟶ U) (x : Sec F ⊤) :
    F.obj.map i.op (topRes F U x) = topRes F V x := by
  unfold topRes
  erw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem natural {U V : X.Opens} (i : V ⟶ U) (f : F ⟶ G) (x : Sec F U) :
    f.hom.app (op V) (F.obj.map i.op x) = G.obj.map i.op (f.hom.app (op U) x) :=
  ConcreteCategory.congr_hom (f.hom.naturality i.op) x

theorem types_sheaf (F : Ab X) :
    Presieve.IsSheaf (Opens.grothendieckTopology X.toTopCat) (F.obj ⋙ forget AddCommGrpCat) :=
  (isSheaf_iff_isSheaf_of_type _ _).mp (Presheaf.isSheaf_comp_of_isSheaf _ _ _ F.property)

structure LocalFamily (X : Scheme.{u}) where
  S : X.Opens → Type u
  res : ∀ {U V}, (V ⟶ U) → S U → S V
  cover : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (S U)

def LocalFamily.sieve (A : LocalFamily X) : Sieve (⊤ : X.Opens) where
  arrows U _ := Nonempty (A.S U)
  downward_closed := fun h i => h.map (A.res i)

theorem LocalFamily.covers (A : LocalFamily X) :
    A.sieve ∈ Opens.grothendieckTopology X.toTopCat ⊤ := by
  intro x _
  obtain ⟨U,hx,h⟩ := A.cover x
  exact ⟨U, homOfLE le_top, h, hx⟩

theorem LocalFamily.descend (A : LocalFamily X) (b : ∀ U, A.S U → Sec F U)
    (hn : ∀ {U V} (i : V ⟶ U) t, b V (A.res i t) = F.obj.map i.op (b U t))
    (hc : ∀ U s t, b U s = b U t) :
    ∃ q : Sec F ⊤, ∀ U t, topRes F U q = b U t := by
  let z : Presieve.FamilyOfElements (F.obj ⋙ forget AddCommGrpCat) A.sieve.arrows :=
    fun {U} _ h => b U (Classical.choice h)
  have hz : z.Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible (S := A.sieve) z).mpr
    intro U V i j h
    exact (hc V _ (A.res j (Classical.choice h))).trans (hn j _)
  obtain ⟨q,hq,-⟩ := types_sheaf F _ A.covers z hz
  exact ⟨q, fun U t => (hq (homOfLE (le_top : U ≤ ⊤)) ⟨t⟩).trans (hc U _ _)⟩

theorem LocalFamily.ext (A : LocalFamily X) {x y : Sec F ⊤}
    (h : ∀ U, A.S U → topRes F U x = topRes F U y) : x = y := by
  apply ((types_sheaf F).isSeparated _ A.covers).ext
  intro U i hi
  exact h U (Classical.choice hi)

abbrev app (f : F ⟶ G) (U : X.Opens) : Sec F U →+ Sec G U := (f.hom.app (op U)).hom
abbrev restrict (F : Ab X) {U V : X.Opens} (i : V ⟶ U) : Sec F U →+ Sec F V :=
  (F.obj.map i.op).hom

theorem app_res (f : F ⟶ G) {U V : X.Opens} (i : V ⟶ U) (x : Sec F U) :
    app f V (restrict F i x) = restrict G i (app f U x) := natural i f x

theorem app_top (f : F ⟶ G) (U : X.Opens) (x : Sec F ⊤) :
    app f U (topRes F U x) = topRes G U (app f ⊤ x) := natural _ f x

theorem proj_inc (U : X.Opens) (a : Sec F U) :
    app (proj F) U (app (inc F) U a) = 0 :=
  ConcreteCategory.congr_hom (congrArg (fun k : F ⟶ Q F => k.hom.app (op U))
    (injectiveSequence F).zero) a

def liftSub (q : Sec (Q F) ⊤) : Subfunctor ((I F).obj ⋙ forget AddCommGrpCat) where
  obj U := {s | app (proj F) U.unop s = topRes (Q F) U.unop q}
  map {_U _V} i s hs := (app_res (proj F) i.unop s).trans
    ((congrArg (restrict (Q F) i.unop) hs).trans (topRes_res _ _ _))

def liftSheaf (q : Sec (Q F) ⊤) : TopCat.Sheaf (Type u) X.toTopCat :=
  ⟨(liftSub q).toFunctor, by
    apply (isSheaf_iff_isSheaf_of_type _ _).mpr
    apply ((liftSub q).isSheaf_iff (types_sheaf (I F))).mpr
    intro U s hs
    apply ((types_sheaf (Q F)).isSeparated _ hs).ext
    intro V i hi
    exact (app_res (proj F) i s).symm.trans ((show
      app (proj F) V (restrict (I F) i s) = topRes (Q F) V q from hi).trans
        (topRes_res _ i q).symm)⟩

def lifts (q : Sec (Q F) ⊤) : Torsor F where
  sheaf := liftSheaf q
  act U a t := ⟨app (inc F) U a + (show Sec (I F) U from t.val), by
    change app (proj F) U _ = _
    rw [map_add, proj_inc, zero_add]
    exact t.property⟩
  zero_act U t := Subtype.ext (by dsimp only; rw [map_zero, zero_add])
  add_act U a b t := Subtype.ext (by dsimp only; rw [map_add, add_assoc])
  regular U t := by
    constructor
    · intro a b h
      exact inc_injective F U (add_right_cancel (congrArg Subtype.val h))
    · intro s
      obtain ⟨a,ha⟩ := proj_kernel (F := F) U ((show Sec (I F) U from s.val) - (show Sec (I F) U from t.val)) (by
        change app (proj F) U _ = 0
        rw [map_sub]
        exact sub_eq_zero.mpr (s.property.trans t.property.symm))
      exact ⟨a, Subtype.ext (sub_eq_iff_eq_add.mp ha.symm).symm⟩
  res_act {U V} i a t := by
    apply Subtype.ext
    change restrict (I F) i (app (inc F) U a + (show Sec (I F) U from t.val)) =
      app (inc F) V (restrict F i a) + restrict (I F) i t.val
    rw [map_add, app_res]
  inhabited_locally x := by
    have h := (TopCat.Sheaf.isLocallySurjective_iff_epi (proj F)).mpr
      (injectiveSequence_shortExact F).epi_g
    obtain ⟨U,i,⟨s, hs⟩,hx⟩ := h.imageSieve_mem q x (by trivial)
    exact ⟨U, hx, ⟨⟨s,hs⟩⟩⟩

def single (P : Torsor F) : LocalFamily X := ⟨P.S, P.res, P.inhabited_locally⟩

def double (P R : Torsor F) : LocalFamily X where
  S U := P.S U × R.S U
  res i t := (P.res i t.1, R.res i t.2)
  cover x := by
    obtain ⟨U,hx,⟨s⟩⟩ := P.inhabited_locally x
    obtain ⟨V,hy,⟨t⟩⟩ := R.inhabited_locally x
    exact ⟨U ⊓ V, ⟨hx,hy⟩, ⟨P.res (homOfLE inf_le_left) s, R.res (homOfLE inf_le_right) t⟩⟩

structure Model (P : Torsor F) where
  q : Sec (Q F) ⊤
  e : ∀ U, P.S U ≃ (lifts q).S U
  nat : ∀ {U V} (i : V ⟶ U) t, e V (P.res i t) = (lifts q).res i (e U t)
  act : ∀ U a t, e U (P.act U a t) = (lifts q).act U a (e U t)

theorem hasModel (P : Torsor F) : Nonempty (Model P) := by
  obtain ⟨b,hn,ha⟩ := injective_coordinates P (inc F)
  let c : ∀ U, P.S U → Sec (I F) U := b
  have hc : ∀ U a t, c U (P.act U a t) = app (inc F) U a + c U t := ha
  obtain ⟨q,hq⟩ := (single P).descend (F := Q F) (fun U t => app (proj F) U (c U t))
    (by
      intro U V i t
      exact (congrArg (app (proj F) V) (hn i t)).trans (app_res _ i _)) (by
      intro U s t
      obtain ⟨a,rfl⟩ := (P.regular U s).2 t
      dsimp only
      rw [hc, map_add, proj_inc, zero_add])
  have h : Change (𝟙 F) P (lifts q) := by
    refine ⟨fun U t => ⟨c U t,(hq U t).symm⟩, ?_, ?_⟩
    · intro U V i t
      exact Subtype.ext (hn i t)
    · intro U a t
      exact Subtype.ext (hc U a t)
  obtain ⟨e,he,he'⟩ := (change_id_iff _ _).mp h
  exact ⟨⟨q,e,he,he'⟩⟩

def model (P : Torsor F) := Classical.choice (hasModel P)

variable {P : Torsor F}

def Model.coord (M : Model P) (U : X.Opens) (t : P.S U) : Sec (I F) U := (M.e U t).val

theorem Model.injective (M : Model P) (U : X.Opens) : Function.Injective (M.coord U) :=
  fun _ _ h => (M.e U).injective (Subtype.ext h)

theorem Model.project (M : Model P) (U : X.Opens) (t : P.S U) :
    app (proj F) U (M.coord U t) = topRes (Q F) U M.q := (M.e U t).property

theorem Model.res (M : Model P) {U V} (i : V ⟶ U) (t : P.S U) :
    M.coord V (P.res i t) = restrict (I F) i (M.coord U t) :=
  congrArg Subtype.val (M.nat i t)

theorem Model.translate (M : Model P) (U : X.Opens) (a : Sec F U) (t : P.S U) :
    M.coord U (P.act U a t) = app (inc F) U a + M.coord U t :=
  congrArg Subtype.val (M.act U a t)

theorem equal_boundary_iff (A : LocalFamily X) (q : Sec (Q F) ⊤)
    (b : ∀ U, A.S U → Sec (I F) U)
    (bn : ∀ {U V} (i : V ⟶ U) t, b V (A.res i t) = restrict (I F) i (b U t))
    (bp : ∀ U t, app (proj F) U (b U t) = topRes (Q F) U q) (M : Model P) :
    boundary F q = boundary F M.q ↔
      ∃ e : ∀ U, A.S U → P.S U,
        (∀ {U V} (i : V ⟶ U) t, e V (A.res i t) = P.res i (e U t)) ∧
        ∀ U s t, b U s - M.coord U (e U s) = b U t - M.coord U (e U t) := by
  rw [boundary_eq]
  constructor
  · rintro ⟨z,hz⟩
    change app (proj F) ⊤ z = q - M.q at hz
    have h (U : X.Opens) (s : A.S U) : ∃ t, M.coord U t = b U s - topRes (I F) U z := by
      have hp : app (proj F) U (b U s - topRes (I F) U z) = topRes (Q F) U M.q := by
        rw [map_sub, bp, app_top, hz, map_sub, sub_sub_cancel]
      obtain ⟨t,ht⟩ := (M.e U).surjective ⟨_,hp⟩
      exact ⟨t,congrArg Subtype.val ht⟩
    choose e he using h
    refine ⟨e, ?_, ?_⟩
    · intro U V i t
      apply M.injective
      rw [he, M.res, he, bn, map_sub]
      exact congrArg (_ - ·) (topRes_res _ i z).symm
    · intro U s t
      rw [he, he, sub_sub_cancel, sub_sub_cancel]
  · rintro ⟨e,hn,hc⟩
    obtain ⟨z,hz⟩ := A.descend (F := I F) (fun U s => b U s - M.coord U (e U s))
      (by
        intro U V i s
        change b V (A.res i s) - M.coord V (e V (A.res i s)) =
          restrict (I F) i (b U s - M.coord U (e U s))
        rw [hn, bn, M.res, map_sub]) hc
    refine ⟨z, A.ext ?_⟩
    intro U s
    change topRes (Q F) U (app (proj F) ⊤ z) = _
    rw [← app_top, hz U s, map_sub, bp, M.project, map_sub]

theorem model_surjective (F : Ab X) :
    Function.Surjective (fun P : Torsor F => boundary F (model P).q) := by
  intro x
  obtain ⟨q,rfl⟩ := boundary_surjective F x
  refine ⟨lifts q, Eq.symm ?_⟩
  let b : ∀ U, (lifts q).S U → Sec (I F) U := fun _ t => t.val
  apply (equal_boundary_iff (single (lifts q)) q b (by intros; rfl)
    (fun _ t => t.property) (model (lifts q))).mpr
  refine ⟨fun _ t => t, by intros; rfl, ?_⟩
  intro U s t
  obtain ⟨a,rfl⟩ := ((lifts q).regular U s).2 t
  have hb : b U ((lifts q).act U a s) = app (inc F) U a + b U s := rfl
  dsimp only
  rw [hb, Model.translate, add_sub_add_left_eq_sub]

theorem change_boundary (f : F ⟶ G) (P : Torsor F) (R : Torsor G) :
    (H X ⊤ 1).map f (boundary F (model P).q) = boundary G (model R).q ↔ Change f P R := by
  let g : I F ⟶ I G := (injectiveSequenceMap f).τ₂
  let j : Q F ⟶ Q G := (injectiveSequenceMap f).τ₃
  have hg (U : X.Opens) (a : Sec F U) :
      app g U (app (inc F) U a) = app (inc G) U (app f U a) :=
    ConcreteCategory.congr_hom (congrArg (fun k : F ⟶ I G => k.hom.app (op U))
      (injectiveSequenceMap f).comm₁₂.symm) a
  have hj (U : X.Opens) (a : Sec (I F) U) :
      app (proj G) U (app g U a) = app j U (app (proj F) U a) :=
    ConcreteCategory.congr_hom (congrArg (fun k : I F ⟶ Q G => k.hom.app (op U))
      (injectiveSequenceMap f).comm₂₃) a
  let b : ∀ U, P.S U → Sec (I G) U := fun U t => app g U ((model P).coord U t)
  have hb U a t : b U (P.act U a t) = app (inc G) U (app f U a) + b U t := by
    unfold b
    rw [Model.translate, map_add, hg]
  rw [← boundary_natural]
  refine (equal_boundary_iff (single P) (app j ⊤ (model P).q) b ?_ ?_ (model R)).trans ?_
  · intro U V i t
    exact (congrArg (app g V) ((model P).res i t)).trans (app_res g i _)
  · intro U t
    exact (hj U _).trans (by rw [Model.project, app_top])
  · constructor
    · rintro ⟨e,hn,hc⟩
      refine ⟨e,hn,fun U a t => ?_⟩
      apply (model R).injective
      have h := hc U (P.act U a t) t
      rw [hb] at h
      rw [Model.translate]
      exact sub_right_inj.mp (h.trans (add_sub_add_left_eq_sub _ _ _).symm)
    · rintro ⟨e,hn,ha⟩
      refine ⟨e,hn,fun U s t => ?_⟩
      obtain ⟨a,rfl⟩ := (P.regular U s).2 t
      rw [hb, ha, Model.translate]
      exact (add_sub_add_left_eq_sub _ _ _).symm

theorem product_boundary (P R T : Torsor F) :
    boundary F (model P).q + boundary F (model R).q = boundary F (model T).q ↔
      Product P R T := by
  let b : ∀ U, P.S U × R.S U → Sec (I F) U :=
    fun U t => (model P).coord U t.1 + (model R).coord U t.2
  have hb U a c s t : b U (P.act U a s, R.act U c t) =
      app (inc F) U (a+c) + b U (s,t) := by
    dsimp only [b]
    rw [Model.translate, Model.translate, map_add, add_add_add_comm]
  change (boundary F).hom _ + (boundary F).hom _ = _ ↔ _
  rw [← map_add]
  refine (equal_boundary_iff (double P R) ((model P).q + (model R).q) b ?_ ?_ (model T)).trans ?_
  · intro U V i t
    exact (congrArg₂ (· + ·) ((model P).res i t.1) ((model R).res i t.2)).trans
      (map_add (restrict (I F) i) _ _).symm
  · intro U t
    unfold b
    rw [map_add, Model.project, Model.project, map_add]
  · constructor
    · rintro ⟨e,hn,hc⟩
      refine ⟨fun U s t => e U (s,t), fun i s t => hn i (s,t), fun U a c s t => ?_⟩
      apply (model T).injective
      have h := hc U (P.act U a s, R.act U c t) (s,t)
      rw [hb] at h
      rw [Model.translate]
      exact sub_right_inj.mp (h.trans (add_sub_add_left_eq_sub _ _ _).symm)
    · rintro ⟨e,hn,ha⟩
      refine ⟨fun U t => e U t.1 t.2, fun i t => hn i t.1 t.2, ?_⟩
      rintro U ⟨s,t⟩ ⟨s',t'⟩
      obtain ⟨a,rfl⟩ := (P.regular U s).2 s'
      obtain ⟨c,rfl⟩ := (R.regular U t).2 t'
      dsimp only
      rw [hb, ha, Model.translate, map_add]
      exact (add_sub_add_left_eq_sub _ _ _).symm

theorem classification : Specs.GeoVolumeTwo.ZariskiTorsors.classification.{u} := by
  intro X
  refine ⟨fun F P => boundary F (model P).q, model_surjective, ?_, @change_boundary X, @product_boundary X⟩
  intro F P R
  have h := change_boundary (𝟙 F) P R
  rw [CategoryTheory.Functor.map_id, change_id_iff] at h
  exact h

open SchemeFoundations.LineBundles (sectionMap restrictSection restrictSection_self
  restrictSection_comp nonvanishing nonvanishingTrivializes nonvanishingLe sectionsAsMaps)
open private isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

variable {M N : X.Modules} {U V : X.Opens}

abbrev Frame (M : X.Modules) (U : X.Opens) :=
  {s : Γ(M,U) // IsIso (sectionMap (M := M) s)}

theorem frame_res (i : V ⟶ U) {s : Γ(M,U)} (h : IsIso (sectionMap (M := M) s)) :
    IsIso (sectionMap (M := M) (restrictSection i s)) := by
  apply (isIso_sectionMap_iff _).mpr
  intro W hW
  rw [restrictSection_comp]
  exact (isIso_sectionMap_iff s).mp h W (hW.trans (leOfHom i))

theorem frame_basis (s : Frame M U) : Function.Bijective (fun r : Γ(X,U) => r • s.val) := by
  simpa only [restrictSection_self] using (isIso_sectionMap_iff _).mp s.property U le_rfl

theorem frame_mul (a : Γ(X,U)ˣ) (s : Frame M U) :
    IsIso (sectionMap (M := M) (a.val • s.val)) := by
  apply (isIso_sectionMap_iff _).mpr
  intro W h
  let i : W ⟶ U := homOfLE h
  let b := Units.map (X.presheaf.map i.op).hom.toMonoidHom a
  have he : restrictSection i (a.val • s.val) = b.val • restrictSection i s.val :=
    M.map_smul i _ _
  rw [he]
  simp only [smul_smul]
  exact ((isIso_sectionMap_iff s.val).mp s.property W h).comp
    (show Function.Bijective (fun r : Γ(X,W) => r * b.val) from
      Function.bijective_iff_has_inverse.mpr ⟨fun r => r * (↑b⁻¹ : Γ(X,W)),
        fun r => by simp [mul_assoc], fun r => by simp [mul_assoc]⟩)

theorem frame_regular (s : Frame M U) :
    Function.Bijective (fun a : Γ(X,U)ˣ => (⟨_,frame_mul a s⟩ : Frame M U)) := by
  constructor
  · intro a b h
    exact Units.ext ((frame_basis s).1 (congrArg Subtype.val h))
  · intro t
    obtain ⟨a,ha⟩ := (frame_basis s).2 t.val
    obtain ⟨b,hb⟩ := (frame_basis t).2 s.val
    dsimp only at ha hb
    have hab : a * b = 1 := (frame_basis t).1 (by
      dsimp only
      rw [mul_smul, hb, ha, one_smul])
    exact ⟨⟨a,b,hab,(mul_comm b a).trans hab⟩,Subtype.ext ha⟩

def frameSub (M : X.Modules) : Subfunctor (M.presheaf ⋙ forget AddCommGrpCat) where
  obj U := {s | IsIso (sectionMap (M := M) (U := U.unop) s)}
  map i _ h := frame_res i.unop h

theorem frame_of_cover {s : Γ(M,U)} (h : U ≤ nonvanishing (M := M) s) :
    IsIso (sectionMap (M := M) s) := by
  have he := le_antisymm (nonvanishingLe X M U s) h
  have hh := nonvanishingTrivializes X M U s (nonvanishingLe X M U s)
  have aux (W : X.Opens) (i : W ≤ U) (e : W = U)
      (hh : IsIso (sectionMap (M := M) (restrictSection (homOfLE i) s))) :
      IsIso (sectionMap (M := M) s) := by
    subst W
    simpa only [restrictSection_self] using hh
  exact aux _ _ he hh

def frameSheaf (M : X.Modules) : TopCat.Sheaf (Type u) X.toTopCat :=
  ⟨(frameSub M).toFunctor, by
    apply (isSheaf_iff_isSheaf_of_type _ _).mpr
    apply ((frameSub M).isSheaf_iff (types_sheaf ((SheafOfModules.toSheaf X.ringCatSheaf).obj M))).mpr
    intro U s hs
    apply frame_of_cover (M := M) (U := U.unop) (s := s)
    intro x hx
    obtain ⟨V,i,hi,hxV⟩ := hs x hx
    exact TopologicalSpace.Opens.mem_sSup.mpr ⟨V, ⟨leOfHom i,hi⟩,hxV⟩⟩

theorem line_frame (L : LineBundle X) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ Nonempty (Frame L.val U) := by
  obtain ⟨U,hx,⟨e⟩⟩ := L.property x
  obtain ⟨s,hs⟩ := (sectionsAsMaps X L.val U).2 e.inv
  exact ⟨U,hx,⟨⟨s, by change IsIso (SchemeFoundations.LineBundleSpecs.sectionMap s)
                      rw [hs]; infer_instance⟩⟩⟩

def frameTorsor (D : UnitSheaf X) (L : LineBundle X) : Torsor D.group where
  sheaf := frameSheaf L.val
  act U a t := ⟨_,frame_mul (D.units U a).toMul (show Frame L.val U from t)⟩
  zero_act U t := by
    apply Subtype.ext
    change (D.units U 0).toMul.val • (show Γ(L.val,U) from t.val) = _
    rw [map_zero]
    exact one_smul _ _
  add_act U a b t := by
    apply Subtype.ext
    change (D.units U (a+b)).toMul.val • (show Γ(L.val,U) from t.val) = _
    rw [map_add]
    exact mul_smul (D.units U a).toMul.val (D.units U b).toMul.val _
  regular U t := (frame_regular (show Frame L.val U from t)).comp
    ((show Additive (Γ(X,U)ˣ) ≃ Γ(X,U)ˣ from Additive.toMul).bijective.comp
      (D.units U).bijective)
  res_act {U V} i a t := by
    apply Subtype.ext
    change L.val.presheaf.map i.op ((D.units U a).toMul.val •
      (show Γ(L.val,U) from t.val)) = (D.units V (D.group.obj.map i.op a)).toMul.val •
        L.val.presheaf.map i.op (show Γ(L.val,U) from t.val)
    rw [D.natural, L.val.map_smul]
  inhabited_locally := line_frame L

theorem frameTorsor_frames (D : UnitSheaf X) (L : LineBundle X) :
    Frames D L (frameTorsor D L) :=
  ⟨fun _ => Equiv.refl _, by intros; rfl, by intros; rfl⟩

namespace Associated

variable {D : UnitSheaf X} (T : Torsor D.group)

abbrev rr (i : V ⟶ U) : Γ(X,U) →+* Γ(X,V) := (X.presheaf.map i.op).hom
abbrev uval (D : UnitSheaf X) (a : Sec D.group U) : Γ(X,U) := (D.units U a).toMul.val

lemma rr_comp {W : X.Opens} (i : V ⟶ U) (j : W ⟶ V) (x : Γ(X,U)) :
    rr j (rr i x) = rr (j ≫ i) x := by
  unfold rr
  erw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
  rfl

def coeffGroup (U : X.Opens) :
    AddSubgroup (∀ V : X.Opens, (V ⟶ U) → T.S V → Γ(X,V)) where
  carrier := {b |
    (∀ {V W} (i : V ⟶ U) (j : W ⟶ V) t, b W (j ≫ i) (T.res j t) = rr j (b V i t)) ∧
    ∀ V (i : V ⟶ U) a t, uval D a * b V i (T.act V a t) = b V i t}
  zero_mem' := ⟨fun _ j _ => (map_zero (rr j)).symm, fun _ _ _ _ => mul_zero _⟩
  add_mem' {x y} hx hy := by
    constructor
    · intro V W i j t
      exact (congrArg₂ (· + ·) (hx.1 i j t) (hy.1 i j t)).trans (map_add (rr j) _ _).symm
    · intro V i a t
      exact (mul_add _ _ _).trans (congrArg₂ (· + ·) (hx.2 V i a t) (hy.2 V i a t))
  neg_mem' {x} hx := by
    constructor
    · intro V W i j t
      exact (congrArg Neg.neg (hx.1 i j t)).trans (map_neg (rr j) _).symm
    · intro V i a t
      exact (mul_neg _ _).trans (congrArg Neg.neg (hx.2 V i a t))

abbrev Coeff (U : X.Opens) := ↥(coeffGroup T U)

variable {T}
lemma coeff_ext {x y : Coeff T U} (h : ∀ V i t, x.val V i t = y.val V i t) : x = y :=
  Subtype.ext (funext fun V => funext fun i => funext (h V i))

def scale (r : Γ(X,U)) (x : Coeff T U) : Coeff T U :=
  ⟨fun V i t => rr i r * x.val V i t, by
    constructor
    · intro V W i j t
      dsimp only
      rw [map_mul, rr_comp, x.property.1]
    · intro V i a t
      rw [mul_left_comm, x.property.2]⟩

instance : Module Γ(X,U) (Coeff T U) where
  smul := scale
  one_smul x := coeff_ext fun V i t => by
    change rr i 1 * x.val V i t = _
    rw [map_one, one_mul]
  mul_smul r s x := coeff_ext fun V i t => by
    change rr i (r*s) * x.val V i t = rr i r * (rr i s * x.val V i t)
    rw [map_mul, mul_assoc]
  smul_zero r := coeff_ext fun V i _ => mul_zero (rr i r)
  smul_add r x y := coeff_ext fun V i t => mul_add (rr i r) (x.val V i t) (y.val V i t)
  add_smul r s x := coeff_ext fun V i t => by
    change rr i (r+s) * x.val V i t = rr i r * x.val V i t + rr i s * x.val V i t
    rw [map_add, add_mul]
  zero_smul x := coeff_ext fun V i t => by
    change rr i 0 * x.val V i t = 0
    rw [map_zero, zero_mul]

def cut (i : V ⟶ U) (x : Coeff T U) : Coeff T V :=
  ⟨fun W j => x.val W (j ≫ i), fun j k => x.property.1 (j ≫ i) k,
    fun W j => x.property.2 W (j ≫ i)⟩

variable (T)
def underlying : TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat where
  obj U := AddCommGrpCat.of (Coeff T U.unop)
  map i := AddCommGrpCat.ofHom
    { toFun := cut i.unop
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := AddCommGrpCat.ext fun _ => rfl
  map_comp _ _ := AddCommGrpCat.ext fun _ => rfl

def modulePresheaf : X.PresheafOfModules :=
  letI (U : X.Opensᵒᵖ) : Module (X.ringCatSheaf.obj.obj U) ((underlying T).obj U) :=
    (inferInstance : Module Γ(X,U.unop) (Coeff T U.unop))
  PresheafOfModules.ofPresheaf (underlying T) (by
    intro U V i r x
    apply coeff_ext
    intro W j t
    exact congrArg (· * (show Coeff T U.unop from x).val W (j ≫ i.unop) t)
      (rr_comp i.unop j r).symm)

lemma res_comp {W : X.Opens} (i : V ⟶ U) (j : W ⟶ V) (t : T.S U) :
    T.res j (T.res i t) = T.res (j ≫ i) t := by
  unfold Torsor.res
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
  rfl

lemma res_id (t : T.S U) : T.res (𝟙 U) t = t := by
  unfold Torsor.res
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

lemma rr_id (x : Γ(X,U)) : rr (𝟙 U) x = x := by
  unfold rr
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

abbrev J (X : Scheme.{u}) := Opens.grothendieckTopology X.toTopCat
lemma ringSheaf (X : Scheme.{u}) : Presieve.IsSheaf (J X) (X.presheaf ⋙ forget CommRingCat) :=
  (isSheaf_iff_isSheaf_of_type _ _).mp (Presheaf.isSheaf_comp_of_isSheaf _ _ _ X.sheaf.property)

lemma coeffSheaf : Presieve.IsSheaf (J X) (underlying T ⋙ forget AddCommGrpCat) := by
  intro U S hS z hz
  let a : ∀ {V : X.Opens} (i : V ⟶ U), S i → Coeff T V := fun i hi => z i hi
  have ha {V W : X.Opens} (i : V ⟶ U) (j : W ⟶ V) (hi : S i) :
      a (j ≫ i) (S.downward_closed hi j) = cut j (a i hi) :=
    hz.to_sieveCompatible i j hi
  have hloc (V : X.Opens) (i : V ⟶ U) (t : T.S V) :
      ∃ b : Γ(X,V), ∀ {W : X.Opens} (j : W ⟶ V) (hj : S (j ≫ i)),
        rr j b = (a (j ≫ i) hj).val W (𝟙 W) (T.res j t) := by
    let y : Presieve.FamilyOfElements (X.presheaf ⋙ forget CommRingCat) (S.pullback i).arrows :=
      fun {W} j hj => (a (j ≫ i) hj).val W (𝟙 W) (T.res j t)
    have hy : y.Compatible := by
      apply (Presieve.compatible_iff_sieveCompatible (S := S.pullback i) y).mpr
      intro W Z j k hj
      change (a (k ≫ j ≫ i) _).val Z (𝟙 Z) (T.res (k ≫ j) t) =
        rr k ((a (j ≫ i) hj).val W (𝟙 W) (T.res j t))
      rw [ha (j ≫ i) k hj, ← res_comp, ← (a (j ≫ i) hj).property.1]
      rfl
    obtain ⟨b,hb,-⟩ := ringSheaf X _ ((J X).pullback_stable i hS) y hy
    exact ⟨b,fun j hj => hb j hj⟩
  choose b hb using hloc
  have hcoeff : b ∈ coeffGroup T U := by
    constructor
    · intro V W i j t
      apply ((ringSheaf X).isSeparated _ ((J X).pullback_stable (j ≫ i) hS)).ext
      intro Z k hk
      change rr k (b W _ _) = rr k (rr j _)
      rw [hb W _ _ k hk, rr_comp, hb V i t (k ≫ j) hk, res_comp]
      rfl
    · intro V i c t
      apply ((ringSheaf X).isSeparated _ ((J X).pullback_stable i hS)).ext
      intro W j hj
      change rr j (_ * _) = rr j _
      rw [map_mul, hb V i _ j hj, hb V i t j hj]
      have hn : rr j (uval D c) = uval D (D.group.obj.map j.op c) := (D.natural j c).symm
      rw [hn, show T.res j (T.act V c t) = _ from T.res_act j c t]
      exact (a (j ≫ i) hj).property.2 W (𝟙 W) _ _
  refine ⟨⟨b,hcoeff⟩, ?_, ?_⟩
  · intro V i hi
    apply coeff_ext
    intro W j t
    have h := hb W (j ≫ i) t (𝟙 W) (S.downward_closed hi j)
    rw [rr_id, res_id, Category.id_comp, ha i j hi] at h
    exact h
  · intro w hw
    let c : Coeff T U := w
    apply coeff_ext
    intro V i t
    apply ((ringSheaf X).isSeparated _ ((J X).pullback_stable i hS)).ext
    intro W j hj
    change rr j (c.val V i t) = rr j (b V i t)
    rw [← c.property.1, hb V i t j hj]
    have h : cut (j ≫ i) c = a (j ≫ i) hj := hw _ hj
    exact congrArg (fun d : Coeff T W => d.val W (𝟙 W) (T.res j t)) h

def bundle : X.Modules :=
  ⟨modulePresheaf T, (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)).mpr
    ((isSheaf_iff_isSheaf_of_type _ _).mpr (coeffSheaf T))⟩

lemma uval_add (a b : Sec D.group U) : uval D (a+b) = uval D a * uval D b := by
  unfold uval
  rw [map_add]
  rfl

lemma uval_zero : uval D (0 : Sec D.group U) = 1 := by
  unfold uval
  rw [map_zero]
  rfl

def diff (s t : T.S U) : Sec D.group U := Classical.choose ((T.regular U t).2 s)

lemma diff_spec (s t : T.S U) : T.act U (diff T s t) t = s :=
  Classical.choose_spec ((T.regular U t).2 s)

def basis (s : T.S U) : Coeff T U :=
  ⟨fun V i t => uval D (diff T (T.res i s) t), by
    constructor
    · intro V W i j t
      dsimp only
      have he : diff T (T.res (j ≫ i) s) (T.res j t) =
          D.group.obj.map j.op (diff T (T.res i s) t) := by
        apply (T.regular W (T.res j t)).1
        dsimp only
        rw [diff_spec, ← show T.res j (T.act V _ t) = T.act W _ (T.res j t) from
          T.res_act j (diff T (T.res i s) t) t, diff_spec, res_comp]
      rw [he]
      exact D.natural j _
    · intro V i a t
      dsimp only
      rw [← uval_add]
      apply congrArg (uval D)
      apply (T.regular V t).1
      dsimp only
      rw [add_comm, T.add_act, diff_spec, diff_spec]⟩

lemma basis_self (s : T.S U) : (basis T s).val U (𝟙 U) s = 1 := by
  change uval D (diff T (T.res (𝟙 U) s) s) = 1
  rw [res_id, show diff T s s = 0 from (T.regular U s).1
    ((diff_spec T s s).trans (T.zero_act U s).symm), uval_zero]

lemma coeff_by_value (s : T.S U) (x y : Coeff T U)
    (h : x.val U (𝟙 U) s = y.val U (𝟙 U) s) : x = y := by
  apply coeff_ext
  intro V i t
  obtain ⟨a,rfl⟩ := (T.regular V (T.res i s)).2 t
  apply (D.units V a).toMul.isUnit.mul_right_inj.mp
  rw [x.property.2, y.property.2]
  exact (x.property.1 (𝟙 U) i s).trans ((congrArg (rr i) h).trans
    (y.property.1 (𝟙 U) i s).symm)

lemma basis_res (i : V ⟶ U) (s : T.S U) : cut i (basis T s) = basis T (T.res i s) := by
  apply coeff_ext
  intro W j t
  change uval D (diff T (T.res (j ≫ i) s) t) = uval D (diff T (T.res j (T.res i s)) t)
  rw [res_comp]

lemma basis_smul (s : T.S U) (a : Sec D.group U) :
    basis T (T.act U a s) = uval D a • basis T s := by
  apply coeff_by_value T s
  change uval D (diff T (T.res (𝟙 U) (T.act U a s)) s) =
    rr (𝟙 U) (uval D a) * (basis T s).val U (𝟙 U) s
  rw [basis_self, mul_one, rr_id, res_id]
  exact congrArg (uval D) ((T.regular U s).1 (diff_spec T _ _))

lemma basis_bijective (s : T.S U) :
    Function.Bijective (fun r : Γ(X,U) => r • basis T s) := by
  have hv (r : Γ(X,U)) : (r • basis T s : Coeff T U).val U (𝟙 U) s = r := by
    change rr (𝟙 U) r * (basis T s).val U (𝟙 U) s = r
    rw [rr_id,basis_self,mul_one]
  constructor
  · intro a b h
    exact (hv a).symm.trans ((congrArg (fun x : Coeff T U => x.val U (𝟙 U) s) h).trans (hv b))
  · intro x
    exact ⟨_,coeff_by_value T s _ x (hv _)⟩

def generator (s : T.S U) : Γ(bundle T,U) := basis T s

lemma generator_frame (s : T.S U) : IsIso (sectionMap (M := bundle T) (generator T s)) := by
  apply (isIso_sectionMap_iff _).mpr
  intro V h
  change Function.Bijective (fun r : Γ(X,V) => r • cut (homOfLE h) (basis T s))
  rw [basis_res]
  exact basis_bijective _ _

def line : LineBundle X :=
  ⟨bundle T, fun x => by
    obtain ⟨U,hx,⟨s⟩⟩ := T.inhabited_locally x
    have := generator_frame T s
    exact ⟨U,hx,⟨(asIso (sectionMap (M := bundle T) (generator T s))).symm⟩⟩⟩

theorem change_frame : Change (𝟙 D.group) T (frameTorsor D (line T)) := by
  refine ⟨fun U s => ⟨generator T s,generator_frame T s⟩, ?_, ?_⟩
  · intro U V i s
    exact Subtype.ext (basis_res T i s).symm
  · intro U a s
    exact Subtype.ext (basis_smul T s a)

variable {T}

def coefficient (s : Frame M U) : Γ(M,U) ≃ₗ[Γ(X,U)] Γ(X,U) :=
  (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton Γ(X,U) Γ(M,U) s.val) (frame_basis s)).symm

lemma coefficient_spec (s : Frame M U) (x : Γ(M,U)) :
    coefficient s x • s.val = x := (coefficient s).symm_apply_apply x

structure Triv (T : Torsor D.group) (M : X.Modules) where
  e : ∀ U, T.S U → Frame M U
  nat : ∀ {U V} (i : V ⟶ U) s, (e V (T.res i s)).val = restrictSection i (e U s).val
  act : ∀ U a s, (e U (T.act U a s)).val = uval D a • (e U s).val

variable (B : Triv T M)

def Triv.coordinates (x : Γ(M,U)) : Coeff T U :=
  ⟨fun V i t => coefficient (B.e V t) (restrictSection i x), by
    constructor
    · intro V W i j t
      apply (frame_basis (B.e W (T.res j t))).1
      dsimp only
      rw [coefficient_spec, B.nat]
      rw [← restrictSection_comp]
      exact (congrArg (restrictSection j) (coefficient_spec (B.e V t) (restrictSection i x))).symm.trans (M.map_smul j _ _)
    · intro V i a t
      apply (frame_basis (B.e V t)).1
      dsimp only
      rw [mul_comm, mul_smul, ← B.act, coefficient_spec, coefficient_spec]⟩

def Triv.linear (U : X.Opens) : Γ(M,U) →ₗ[Γ(X,U)] Coeff T U where
  toFun := B.coordinates
  map_add' x y := by
    apply coeff_ext
    intro V i t
    change coefficient (B.e V t) (M.presheaf.map i.op (x+y)) =
      coefficient (B.e V t) (restrictSection i x) + coefficient (B.e V t) (restrictSection i y)
    rw [map_add (M.presheaf.map i.op).hom, map_add]
    rfl
  map_smul' r x := by
    apply coeff_ext
    intro V i t
    change coefficient (B.e V t) (M.presheaf.map i.op (r • x)) =
      rr i r * coefficient (B.e V t) (restrictSection i x)
    rw [M.map_smul, map_smul]
    rfl

def Triv.hom : M ⟶ bundle T :=
  ⟨{ app := fun U => (show ModuleCat.of Γ(X,U.unop) Γ(M,U.unop) ⟶ ModuleCat.of Γ(X,U.unop) (Coeff T U.unop) from ModuleCat.ofHom (B.linear U.unop))
     naturality := by
       intro U V i
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro x
       apply coeff_ext
       intro W j t
       exact congrArg (coefficient (B.e W t)) (restrictSection_comp (M := M) j i.unop x) }⟩

open private isIso_of_locally_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

theorem Triv.bijective (s : T.S U) : Function.Bijective (B.linear U) := by
  have h (x : Γ(M,U)) : (B.linear U x).val U (𝟙 U) s = coefficient (B.e U s) x :=
    congrArg (coefficient (B.e U s)) (restrictSection_self x)
  constructor
  · intro x y he
    apply (coefficient (B.e U s)).injective
    rw [← h, ← h, he]
  · intro y
    obtain ⟨x,hx⟩ := (coefficient (B.e U s)).surjective (y.val U (𝟙 U) s)
    exact ⟨x,coeff_by_value T s _ y ((h x).trans hx)⟩

def Triv.iso : M ≅ bundle T := by
  have hi : IsIso B.hom := by
    apply isIso_of_locally_app
    intro x
    obtain ⟨U,hx,⟨s⟩⟩ := T.inhabited_locally x
    refine ⟨U,hx,fun V h => ?_⟩
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (B.bijective (T.res (homOfLE h) s))
  exact asIso B.hom

end Associated

theorem map_frame (e : M ≅ N) (s : Frame M U) :
    IsIso (sectionMap (M := N) (e.hom.app U s.val)) := by
  apply (isIso_sectionMap_iff _).mpr
  intro V h
  let i := homOfLE h
  have hn : e.hom.app V (restrictSection i s.val) = restrictSection i (e.hom.app U s.val) :=
    ConcreteCategory.congr_hom (e.hom.mapPresheaf.naturality i.op) s.val
  have hi : IsIso (e.hom.app V) := (Scheme.Modules.Hom.isIso_iff_isIso_app.mp e.isIso_hom) V
  have he : (fun r : Γ(X,V) => r • restrictSection i (e.hom.app U s.val)) =
      (fun x => e.hom.app V x) ∘ (fun r : Γ(X,V) => r • restrictSection i s.val) := by
    funext r
    dsimp only [Function.comp_apply]
    rw [e.hom.app_smul, hn]
  rw [he]
  exact (ConcreteCategory.bijective_of_isIso (e.hom.app V)).comp
    ((isIso_sectionMap_iff s.val).mp s.property V h)

theorem change_line (D : UnitSheaf X) {L K : LineBundle X} (e : L.val ≅ K.val) :
    Change (𝟙 D.group) (frameTorsor D L) (frameTorsor D K) := by
  refine ⟨fun U s => ⟨_,map_frame e (show Frame L.val U from s)⟩, ?_, ?_⟩
  · intro U V i s
    exact Subtype.ext (ConcreteCategory.congr_hom (e.hom.mapPresheaf.naturality i.op) s.val)
  · intro U a s
    exact Subtype.ext (e.hom.app_smul (D.units U a).toMul.val s.val)

theorem iso_symm {P R : Torsor F} (h : Isomorphic P R) : Isomorphic R P := by
  obtain ⟨e,hn,ha⟩ := h
  refine ⟨fun U => (e U).symm, ?_, ?_⟩
  · intro U V i t
    apply (e V).injective
    rw [Equiv.apply_symm_apply, hn, Equiv.apply_symm_apply]
  · intro U a t
    apply (e U).injective
    rw [Equiv.apply_symm_apply, ha, Equiv.apply_symm_apply]

theorem iso_trans {P R T : Torsor F} (h : Isomorphic P R) (k : Isomorphic R T) :
    Isomorphic P T := by
  obtain ⟨e,hn,ha⟩ := h
  obtain ⟨d,kn,ka⟩ := k
  refine ⟨fun U => (e U).trans (d U), ?_, ?_⟩
  · intro U V i t
    simp only [Equiv.trans_apply, hn, kn]
  · intro U a t
    simp only [Equiv.trans_apply, ha, ka]

theorem line_iso_of_frames {D : UnitSheaf X} {L K : LineBundle X}
    (h : Isomorphic (frameTorsor D L) (frameTorsor D K)) : Nonempty (L.val ≅ K.val) := by
  obtain ⟨e,hn,ha⟩ := h
  let B : Associated.Triv (frameTorsor D L) L.val :=
    ⟨fun _ t => t, by intros; rfl, by intros; rfl⟩
  let C : Associated.Triv (frameTorsor D L) K.val :=
    ⟨fun U t => e U t, fun i t => congrArg Subtype.val (hn i t),
      fun U a t => congrArg Subtype.val (ha U a t)⟩
  exact ⟨B.iso ≪≫ C.iso.symm⟩

def representative (p : Pic X) : LineBundle X :=
  Quotient.out (s := SchemeFoundations.LineBundleSpecs.lineBundleIso X) p

theorem rep_class (p : Pic X) : picClass (representative p) = p :=
  Quotient.out_eq (s := SchemeFoundations.LineBundleSpecs.lineBundleIso X) p

theorem rep_iso (D : UnitSheaf X) (L : LineBundle X) :
    Isomorphic (frameTorsor D (representative (picClass L))) (frameTorsor D L) := by
  have h : Nonempty ((representative (picClass L)).val ≅ L.val) :=
    Quotient.exact (s := SchemeFoundations.LineBundleSpecs.lineBundleIso X) (rep_class (picClass L))
  exact (change_id_iff _ _).mp (change_line D h.some)

theorem frames : Specs.GeoVolumeTwo.ZariskiTorsors.frames.{u} := by
  intro X
  refine ⟨⟨unitSheaf X⟩, fun D => ⟨fun p => frameTorsor D (representative p), ?_, ?_, ?_⟩⟩
  · intro L
    obtain ⟨e,hn,ha⟩ := rep_iso D L
    exact ⟨e,fun i t => congrArg Subtype.val (hn i t),
      fun U a t => congrArg Subtype.val (ha U a t)⟩
  · intro T
    exact ⟨picClass (Associated.line T), iso_trans (rep_iso D _)
      (iso_symm ((change_id_iff _ _).mp (Associated.change_frame T)))⟩
  · intro p q h
    have he : picClass (representative p) = picClass (representative q) :=
      Quotient.sound (s := SchemeFoundations.LineBundleSpecs.lineBundleIso X)
        (line_iso_of_frames h)
    exact (rep_class p).symm.trans (he.trans (rep_class q))
end GeoVolumeTwo.ZariskiTorsors
