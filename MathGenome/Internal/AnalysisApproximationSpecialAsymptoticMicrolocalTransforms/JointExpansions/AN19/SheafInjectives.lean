import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SheafInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
Enough injectives follows from the Grothendieck abelian category theorem.
For restriction we work first with presheaves, since exact sheafification
makes the underlying presheaf of an injective sheaf injective. We only need
the monomorphism and lifting properties of extension by zero (Stacks, 009Z).
-/

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05 Opposite CategoryTheory.Limits
universe u
namespace JointExpansions.AN19
open SheafSpec

local instance vecFiltered : PreservesFilteredColimits (forget (ModuleCat.{u} ℂ)) :=
  inferInstanceAs (PreservesFilteredColimits (forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u} ⋙ forget _))

theorem enoughInjectivesModules {X : TopCat.{u}} (R : Rings X) :
    EnoughInjectives (LeftModules R) := by infer_instance

theorem enoughInjectivesVectors (X : TopCat.{u}) :
    EnoughInjectives (VectorSheaf X) := by
  let : IsGrothendieckAbelian.{u} (ModuleCat.{u} ℂ) := {
    ab5OfSize := ⟨fun J _ _ => HasExactColimitsOfShape.domain_of_functor J
      (forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u})⟩ }
  infer_instance

variable {X : TopCat.{u}} (U : Opens X)

private lemma imageClosed {A : (Opens ((Opens.toTopCat X).obj U))ᵒᵖ}
    {B : (Opens X)ᵒᵖ} (f : U.isOpenEmbedding.functor.op.obj A ⟶ B) :
    ∃ V, U.isOpenEmbedding.functor.op.obj V = B := by
  refine ⟨op ((Opens.map U.inclusion').obj B.unop), congrArg op ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    obtain ⟨y, _, rfl⟩ := f.unop.le hx
    exact ⟨y, hx, rfl⟩

-- The pointwise left Kan extension is zero off the image, since there
-- the indexing category is empty. On the image its unit is invertible.
private lemma lanMono {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) [F.Full] [F.Faithful]
    (closed : ∀ {A B}, (F.obj A ⟶ B) → ∃ V, F.obj V = B) :
    (F.lan (H := ModuleCat.{u} ℂ)).PreservesMonomorphisms where
  preserves {M N} f _ := by
    refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ ?_
    intro B
    by_cases h : ∃ V, F.obj V = B
    · obtain ⟨V, rfl⟩ := h
      have e := NatTrans.congr_app (F.lanUnit.naturality f) V
      change f.app V ≫ (F.lanUnit.app N).app V =
        (F.lanUnit.app M).app V ≫ (F.lan.map f).app (F.obj V) at e
      rw [← mono_comp_iff_of_isIso ((F.lanUnit.app M).app V), ← e]
      infer_instance
    · have hz : IsZero ((F.leftKanExtension M).obj B) := by
        apply IsZero.of_iso _ (F.leftKanExtensionObjIsoColimit M B)
        apply (IsZero.iff_id_eq_zero _).mpr
        apply colimit.hom_ext
        intro j
        exact (h (closed j.hom)).elim
      exact hz.mono _


theorem restrictVectors_preservesInjectives (X : TopCat.{u}) (U : Opens X) :
    (restrictVectors X U).PreservesInjectiveObjects where
  injective_obj {I} h := by
    have : Mono U.inclusion' := (TopCat.mono_iff_injective _).mpr U.isOpenEmbedding.injective
    let F := U.isOpenEmbedding.functor.op
    have : (F.lan (H := ModuleCat.{u} ℂ)).PreservesMonomorphisms :=
      lanMono F (imageClosed U)
    apply (sheafToPresheaf _ _).injective_of_map_injective
    exact (F.lanAdjunction (ModuleCat.{u} ℂ)).map_injective I.obj
      ((sheafificationAdjunction _ _).map_injective I h)

/- For variable rings, build the extension section by section. The image
of the open embedding is closed under passage to smaller opens. Thus
every restriction map with nonzero source is defined inside the image. -/
namespace OpenExtension
open ZeroObject
open PresheafOfModules
variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  (F : C ⥤ D) [F.Full] [F.Faithful]
  (inj : Function.Injective F.op.obj)
  (closed : ∀ {A B}, (F.op.obj A ⟶ B) → ∃ V, F.op.obj V = B)
  (R : Dᵒᵖ ⥤ RingCat.{u})

private theorem extend {A B : Type*} {P : B → Sort*} {i : A → B}
    (hi : Function.Injective i) (g : ∀ a, P (i a)) (d : ∀ b, P b) :
    ∃ k : ∀ b, P b, (∀ a, k (i a) = g a) ∧ ∀ b, (¬ ∃ a, i a = b) → k b = d b := by
  have h : ∀ b, ∃ y : P b, (∀ a (e : i a = b), y = e ▸ g a) ∧
      ((¬ ∃ a, i a = b) → y = d b) := by
    intro b
    by_cases hb : ∃ a, i a = b
    · obtain ⟨a, rfl⟩ := hb
      refine ⟨g a, ?_, fun h => (h ⟨a,rfl⟩).elim⟩
      intro a' e
      obtain rfl := hi e
      rfl
    · exact ⟨d b, fun a e => (hb ⟨a,e⟩).elim, fun _ => rfl⟩
  choose k hk using h
  exact ⟨k, fun a => (hk _).1 a rfl, fun b => (hk b).2⟩

include inj closed in
private theorem existsExtension (M : PresheafOfModules.{u} (F.op ⋙ R)) :
    ∃ E : PresheafOfModules.{u} R, Nonempty (M ≅ (pushforward₀ F R).obj E) ∧
      ∀ B, (¬ ∃ A, F.op.obj A = B) → IsZero (E.obj B) := by
  obtain ⟨P,hP,h0⟩ := extend (P := fun B => ModuleCat.{u} (R.obj B)) inj M.obj (fun _ => 0)
  let e (A : Cᵒᵖ) : M.obj A ≅ P (F.op.obj A) := eqToIso (hP A).symm
  have z (B) (h : ¬ ∃ A, F.op.obj A = B) : IsZero (P B) := by
    rw [h0 B h]
    exact isZero_zero _
  let T (B B' : Dᵒᵖ) := ∀ f : B ⟶ B', P B ⟶ (ModuleCat.restrictScalars (R.map f).hom).obj (P B')
  have aux (A A' : Cᵒᵖ) : ∃ t : T (F.op.obj A) (F.op.obj A'), ∀ f : A ⟶ A',
      t (F.op.map f) = (e A).inv ≫ M.map f ≫
        (ModuleCat.restrictScalars (R.map (F.op.map f)).hom).map (e A').hom := by
    obtain ⟨k,hk,_⟩ := extend
      (P := fun f : F.op.obj A ⟶ F.op.obj A' => P (F.op.obj A) ⟶
        (ModuleCat.restrictScalars (R.map f).hom).obj (P (F.op.obj A')))
      (i := fun f : A ⟶ A' => F.op.map f) F.op.map_injective
      (fun f => (e A).inv ≫ M.map f ≫
        (ModuleCat.restrictScalars (R.map (F.op.map f)).hom).map (e A').hom)
      (fun _ => 0)
    exact ⟨k,hk⟩
  choose t ht using aux
  choose s hs _ using fun A => extend (P := T (F.op.obj A)) inj (t A) (fun _ _ => 0)
  obtain ⟨m,hm,_⟩ := extend (P := fun B => ∀ B', T B B') inj s (fun _ _ _ => 0)
  have eq {A A' : Cᵒᵖ} (f : A ⟶ A') :
      m _ _ (F.op.map f) = (e A).inv ≫ M.map f ≫
        (ModuleCat.restrictScalars (R.map (F.op.map f)).hom).map (e A').hom := by
    rw [hm, hs, ht]
  have ma {B B' : Dᵒᵖ} {f g : B ⟶ B'} (h : f = g) (x : P B) :
      m _ _ f x = m _ _ g x := by subst g; rfl
  have mid (B : Dᵒᵖ) (x : P B) : m B B (𝟙 B) x = x := by
    by_cases h : ∃ A, F.op.obj A = B
    · obtain ⟨A,rfl⟩ := h
      refine (ma (F.op.map_id A).symm x).trans ?_
      rw [eq, M.map_id]
      exact congr($((e A).inv_hom_id) x)
    · have a := (z B h).eq_of_src (m B B (𝟙 B))
        (ModuleCat.restrictScalarsId' (R.map (𝟙 B)).hom
          (congrArg RingCat.Hom.hom (R.map_id B)) |>.inv.app _)
      rw [a]
      rfl
  have mc {B B' B'' : Dᵒᵖ} (f : B ⟶ B') (g : B' ⟶ B'') (x : P B) :
      m _ _ (f ≫ g) x = m _ _ g (m _ _ f x) := by
    by_cases h : ∃ A, F.op.obj A = B
    · obtain ⟨A,rfl⟩ := h
      obtain ⟨A',rfl⟩ := closed f
      obtain ⟨A'',rfl⟩ := closed g
      obtain ⟨i,rfl⟩ := F.op.map_surjective f
      obtain ⟨j,rfl⟩ := F.op.map_surjective g
      refine (ma (F.op.map_comp i j).symm x).trans ?_
      rw [eq, eq i, eq j]
      let y := M.map i ((e A).inv x)
      have hy : (e A').inv ((e A').hom y) = y := congr($((e A').hom_inv_id) y)
      change (e A'').hom (M.map (i ≫ j) ((e A).inv x)) =
        (e A'').hom (M.map j ((e A').inv ((e A').hom y)))
      rw [hy, M.map_comp_apply]
    · have a := (z B h).eq_of_src (𝟙 _) 0
      have hx : x = 0 := congr($a x)
      simp [hx]
      exact (map_zero (m _ _ g).hom).symm
  let E : PresheafOfModules.{u} R := {
    obj := P
    map := m _ _
    map_id := fun B => by ext x; exact mid B x
    map_comp := fun f g => by ext x; exact mc f g x }
  refine ⟨E, ⟨isoMk e ?_⟩, z⟩
  intro A A' f
  change _ = (e A).hom ≫ m _ _ (F.op.map f)
  rw [eq, Iso.hom_inv_id_assoc]
  rfl

include inj closed in
omit [F.Faithful] in
private theorem lift {E I : PresheafOfModules.{u} R}
    (z : ∀ B, (¬ ∃ A, F.op.obj A = B) → IsZero (E.obj B))
    (f : (pushforward₀ F R).obj E ⟶ (pushforward₀ F R).obj I) :
    ∃ g : E ⟶ I, (pushforward₀ F R).map g = f := by
  obtain ⟨k,hk,_⟩ := extend (P := fun B => E.obj B ⟶ I.obj B) inj f.app (fun _ => 0)
  refine ⟨{ app := k, naturality := ?_ }, hom_ext hk⟩
  intro B B' i
  by_cases h : ∃ A, F.op.obj A = B
  · obtain ⟨A,rfl⟩ := h
    obtain ⟨A',rfl⟩ := closed i
    obtain ⟨j,rfl⟩ := F.op.map_surjective i
    rw [hk, hk]
    exact f.naturality j
  · exact (z B h).eq_of_src _ _

include inj closed in
/-- Restrict an injective presheaf by extending both objects in a lifting
problem by zero and solving the resulting problem on the ambient site. -/
theorem preserve (I : PresheafOfModules.{u} R) (hI : Injective I) :
    Injective ((pushforward₀ F R).obj I) where
  factors {M N} g f _ := by
    let G := pushforward₀.{u} F R
    obtain ⟨E,⟨e⟩,z⟩ := existsExtension F inj closed R M
    obtain ⟨D',⟨d⟩,_⟩ := existsExtension F inj closed R N
    obtain ⟨a,ha⟩ := lift F inj closed R z (e.inv ≫ f ≫ d.hom)
    obtain ⟨b,hb⟩ := lift F inj closed R z (e.inv ≫ g)
    have h : Mono (G.map a) := by
      rw [show G.map a = _ from ha]
      infer_instance
    have : Mono a := by
      apply mono_of_injective
      intro B
      by_cases hh : ∃ A, F.op.obj A = B
      · obtain ⟨A,rfl⟩ := hh
        exact injective_of_mono (G.map a) A
      · rw [← ModuleCat.mono_iff_injective]
        exact (z B hh).mono _
    obtain ⟨c,hc⟩ := Injective.factors b a
    refine ⟨d.hom ≫ G.map c, ?_⟩
    have he := G.congr_map hc
    rw [Functor.map_comp, show G.map a = _ from ha, show G.map b = _ from hb] at he
    simpa using congrArg (fun t => e.hom ≫ t) he

end OpenExtension

theorem restrictModules_preservesInjectives {X : TopCat.{u}} (R : Rings X) (U : Opens X) :
    (restrictModules R U).PreservesInjectiveObjects where
  injective_obj {I} h := by
    have : Mono U.inclusion' := (TopCat.mono_iff_injective _).mpr U.isOpenEmbedding.injective
    have hi : Function.Injective U.isOpenEmbedding.functor.op.obj := by
      intro A B e
      exact congrArg op (U.isOpenEmbedding.functor_obj_injective (congrArg unop e))
    have hI : Injective I.val := by
      have hh := (PresheafOfModules.sheafificationAdjunction (R := R) (𝟙 R.obj)).map_injective I h
      exact Injective.of_iso (PresheafOfModules.isoMk (fun _ => Iso.refl _) (by
        intro A B i
        rw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])) hh
    apply (SheafOfModules.forget.{u} (ringOn R U)).injective_of_map_injective
    have hr := OpenExtension.preserve U.isOpenEmbedding.functor hi (imageClosed U) R.obj I.val hI
    exact Injective.of_iso (PresheafOfModules.isoMk (fun _ => Iso.refl _) (by
      intro A B i
      rw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])) hr

end JointExpansions.AN19
