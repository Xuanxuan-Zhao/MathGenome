import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CoverDescent
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.SubmersionSections
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieFunctor

open scoped ContDiff Manifold
open Specs.GeoEleven.CoverDescent

namespace GeoEleven.D02

theorem coverDescent : coverDescentType := by
  intro E L F G P H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    p u hcover hp hu
  have hsurj : Function.Surjective p := hcover.2.1
  constructor
  · intro hker
    have hfiber (x y : L) (hxy : p x = p y) : u x = u y := by
      have h : x / y ∈ p.ker := by
        change p (x / y) = 1
        rw [map_div, hxy, div_self']
      have h' : u (x / y) = 1 := hker h
      rwa [map_div, div_eq_one] at h'
    have hsub : SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) p :=
      ⟨hp.contMDiff, fun x => ((hp x).mfderivToContinuousLinearEquiv (by simp)).surjective⟩
    obtain ⟨g, ⟨hg, hcomp⟩, _⟩ := surjectiveSubmersion_descend hsub hsurj u hu hfiber
    have hg_apply (x : L) : g (p x) = u x := congrFun hcomp x
    let f : G →* H :=
      { toFun := g
        map_one' := by simpa using hg_apply 1
        map_mul' := by
          intro a b
          obtain ⟨x, rfl⟩ := hsurj a
          obtain ⟨y, rfl⟩ := hsurj b
          rw [← map_mul p, hg_apply, hg_apply, hg_apply, map_mul] }
    have hfactor : f.comp p = u := MonoidHom.ext hg_apply
    refine ⟨f, ⟨hg, hfactor⟩, ?_⟩
    intro f' hf'
    ext y
    obtain ⟨x, rfl⟩ := hsurj y
    exact DFunLike.congr_fun (hf'.2.trans hfactor.symm) x
  · rintro ⟨f, ⟨_, hfactor⟩, _⟩ x hx
    change p x = 1 at hx
    change u x = 1
    rw [← hfactor, MonoidHom.comp_apply, hx, map_one]

theorem coverDescentDifferential : coverDescentDifferentialType := by
  intro E L F G P H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    p u _ hp _
  let D := ((hp 1).mfderivToContinuousLinearEquiv (by simp)).trans
    (tangentSpaceCast 𝓘(ℝ, F) (p 1) (1 : G))
  have hD : D.toContinuousLinearMap = groupHomDifferential (E := E) (F := F) p := by
    ext v
    rw [groupHomDifferential_apply]
    rfl
  refine ⟨D, hD, ?_⟩
  intro f hf hfactor
  change groupHomDifferential (E := F) (F := P) f =
    (groupHomDifferential (E := E) (F := P) u).comp D.symm.toContinuousLinearMap
  have hchain := groupHomDifferential_comp p f hp.contMDiff hf
  change groupHomDifferential (E := E) (F := P) (f.comp p) =
    (groupHomDifferential (E := F) (F := P) f).comp
      (groupHomDifferential (E := E) (F := F) p) at hchain
  rw [hfactor, ← hD] at hchain
  rw [hchain]
  ext v
  change groupHomDifferential (E := F) (F := P) f v =
    groupHomDifferential (E := F) (F := P) f (D (D.symm v))
  rw [D.apply_symm_apply]

end GeoEleven.D02
