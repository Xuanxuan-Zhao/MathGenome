import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C06_04
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Sites.Limits

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf
open CategoryTheory.GrothendieckTopology

namespace JointFoundations.FND08
universe u v w

theorem stalkGerms : Specs.JointFoundations.FND08.stalkGerms.{u} := by
  intro X F x
  refine ⟨inferInstance, rfl, fun t => F.exists_germ_eq t, ?_⟩
  intro U V h k s t
  refine ⟨F.germ_eq x h k s t, ?_⟩
  rintro ⟨W, hw, i, j, e⟩
  exact F.germ_ext W hw i j e

theorem stalkFiniteLimits : Specs.JointFoundations.FND08.stalkFiniteLimits.{u} := by
  intro X x
  have : PreservesFiniteLimits (stalkFunctor (Type u) x) := by
    have : PreservesFiniteLimits (colim : ((OpenNhds x)ᵒᵖ ⥤ Type u) ⥤ _) := by infer_instance
    have : PreservesFiniteLimits ((Functor.whiskeringLeft _ _ (Type u)).obj (OpenNhds.inclusion x).op) := by infer_instance
    unfold stalkFunctor
    infer_instance
  exact ⟨this, inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
private theorem localEquality {X : TopCat.{u}} (F : X.Presheaf (Type u))
    {U : Opens X} (x : X) (hx : x ∈ U) (s t : F.obj (op U))
    (h : ((Opens.grothendieckTopology X).toPlus F).app (op U) s =
      ((Opens.grothendieckTopology X).toPlus F).app (op U) t) :
    F.germ U x hx s = F.germ U x hx t := by
  simp only [Plus.toPlus_eq_mk] at h
  obtain ⟨S, i, j, e⟩ := (Plus.eq_mk_iff_exists _ _).mp h
  obtain ⟨V, f, hf, hv⟩ := S.property x hx
  apply F.germ_ext V hv f f
  exact congrArg (fun a : Meq F S => a ⟨V, f, hf⟩) e

set_option backward.isDefEq.respectTransparency false in
theorem stalkPlusBijective : Specs.JointFoundations.FND08.stalkPlusBijective.{u} := by
  intro X F x
  let J := Opens.grothendieckTopology X
  let G : X.Presheaf (Type u) := J.plusObj F
  let η : F ⟶ G := J.toPlus F
  constructor
  · intro a b h
    obtain ⟨U, hu, s, rfl⟩ := F.exists_germ_eq (x := x) a
    obtain ⟨V, hv, t, rfl⟩ := F.exists_germ_eq (x := x) b
    rw [stalkFunctor_map_germ_apply, stalkFunctor_map_germ_apply] at h
    obtain ⟨W, hw, i, j, e⟩ := G.germ_eq x hu hv _ _ h
    rw [← F.germ_res_apply i x hw, ← F.germ_res_apply j x hw]
    apply localEquality
    exact (η.naturality_apply i.op s).trans (e.trans (η.naturality_apply j.op t).symm)
  · intro b
    obtain ⟨U, hu, z, rfl⟩ := G.exists_germ_eq (x := x) b
    obtain ⟨S, a, rfl⟩ := Plus.exists_rep (J := J) (P := F) z
    obtain ⟨V, f, hf, hv⟩ := S.property x hu
    let i : S.Arrow := ⟨V, f, hf⟩
    refine ⟨F.germ V x hv (a i), ?_⟩
    rw [stalkFunctor_map_germ_apply]
    exact (congrArg (fun z => G.germ V x hv z) (Plus.toPlus_apply S a i)).trans
      (G.germ_res_apply f x hv _)

theorem stalkSheafificationBijective :
    Specs.JointFoundations.FND08.stalkSheafificationBijective.{u} := by
  intro X F x
  dsimp only
  rw [Functor.map_comp]
  exact (stalkPlusBijective _ x).comp (stalkPlusBijective F x)

theorem stalkDetection : Specs.JointFoundations.FND08.stalkDetection.{u} := by
  intro X F G f h
  refine ⟨fun U => app_bijective_of_stalkFunctor_map_bijective f U (fun x _ => h x), ?_⟩
  have : ∀ x : X, IsIso ((stalkFunctor (Type u) x).map f.hom) :=
    fun x => (isIso_iff_bijective _).2 (h x)
  exact isIso_of_stalkFunctor_map_iso f

theorem conservativeDetection : Specs.JointFoundations.FND08.conservativeDetection.{u,v,w} := by
  intro C _ J P
  constructor
  · intro Fm F G f h
    apply (Fm.jointlyReflectIsomorphisms_type.isIso_iff f).mpr
    exact fun p => (isIso_iff_bijective _).2 (h p)
  · intro h
    constructor
    constructor
    intro F G f hf
    exact h f fun p => (isIso_iff_bijective _).1 (hf p)

end JointFoundations.FND08
