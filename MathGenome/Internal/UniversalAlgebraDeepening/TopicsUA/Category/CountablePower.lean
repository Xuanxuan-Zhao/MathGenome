import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.CountablePower
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.RegularFilteredLimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.Set.Finite.Lattice

open CategoryTheory CategoryTheory.Limits
open scoped Cardinal

universe u i v w

namespace TopicsUA

/-- Countable power on sets, acting by postcomposition. -/
def countablePower : Type u ⥤ Type u :=
  Specs.countablePowerValue

/-- The stages are `Fin n`, including the empty initial stage `Fin 0`. -/
def finiteInitialSegments : ℕ ⥤ Type :=
  Specs.finiteInitialSegmentsValue

/-- The cocone given by the inclusions into `ℕ`. -/
def finiteInitialSegmentsCocone : Cocone finiteInitialSegments :=
  Specs.finiteInitialSegmentsCoconeValue

theorem finiteInitialSegmentsCoconeIsColimit :
    Nonempty (IsColimit finiteInitialSegmentsCocone) := by
  refine ⟨{
    desc := fun s => ↾fun n => s.ι.app n.succ ⟨n, Nat.lt_succ_self n⟩
    fac := ?_
    uniq := ?_
  }⟩
  · intro s n
    ext x
    let y : Fin x.val.succ := ⟨x.val, Nat.lt_succ_self x.val⟩
    let f : x.val.succ ⟶ n := homOfLE (Nat.succ_le_of_lt x.isLt)
    exact (ConcreteCategory.congr_hom (s.w f) y).symm
  · intro s m hm
    ext n
    exact ConcreteCategory.congr_hom (hm n.succ) (⟨n, Nat.lt_succ_self n⟩ : Fin n.succ)

/-- The comparison from the colimit of stagewise powers to the power of the colimit. -/
noncomputable def finiteInitialSegmentsComparison :
    colimit (finiteInitialSegments ⋙ countablePower) ⟶ (ℕ → ℕ) :=
  colimit.desc _ (countablePower.mapCocone finiteInitialSegmentsCocone)

private theorem finiteInitialSegmentsComparison_ι (n : ℕ) (g : ℕ → Fin n) :
    finiteInitialSegmentsComparison (colimit.ι (finiteInitialSegments ⋙ countablePower) n g) =
      Fin.val ∘ g :=
  ConcreteCategory.congr_hom
    (colimit.ι_desc (countablePower.mapCocone finiteInitialSegmentsCocone) n) g

theorem range_finiteInitialSegmentsComparison :
    Set.range (finiteInitialSegmentsComparison : _ → (ℕ → ℕ)) =
      {f | (Set.range f).Finite} := by
  ext f
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨n, g, rfl⟩ := Types.jointly_surjective' x
    have hg : (Set.range (Fin.val ∘ (g : ℕ → Fin n))).Finite :=
      (Set.finite_range Fin.val).subset (Set.range_comp_subset_range _ _)
    exact (finiteInitialSegmentsComparison_ι n g).symm ▸ hg
  · intro hf
    obtain ⟨n, hn⟩ := (show (Set.range f).Finite from hf).bddAbove
    let g : ℕ → Fin n.succ := fun k => ⟨f k, Nat.lt_succ_of_le (hn ⟨k, rfl⟩)⟩
    refine ⟨colimit.ι (finiteInitialSegments ⋙ countablePower) n.succ g, ?_⟩
    exact finiteInitialSegmentsComparison_ι n.succ g

theorem id_not_mem_range_finiteInitialSegmentsComparison :
    (id : ℕ → ℕ) ∉ Set.range (finiteInitialSegmentsComparison : _ → (ℕ → ℕ)) := by
  rw [range_finiteInitialSegmentsComparison]
  simpa using (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)

theorem countablePowerDoesNotPreserveFiniteInitialSegments :
    ¬ PreservesColimit finiteInitialSegments countablePower := by
  intro h
  obtain ⟨hc⟩ := finiteInitialSegmentsCoconeIsColimit
  obtain ⟨n, g, hg⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves countablePower hc) (id : ℕ → ℕ)
  apply id_not_mem_range_finiteInitialSegmentsComparison
  refine ⟨colimit.ι (finiteInitialSegments ⋙ countablePower) n g, ?_⟩
  exact (finiteInitialSegmentsComparison_ι n g).trans hg

theorem countablePowerDoesNotPreserveFilteredColimits :
    ¬ PreservesFilteredColimits countablePower.{0} := by
  intro h
  exact countablePowerDoesNotPreserveFiniteInitialSegments inferInstance

private theorem discreteNatHasCardinalLT :
    HasCardinalLT (Arrow (Discrete ℕ)) (Cardinal.aleph.{w} 1) := by
  have h : HasCardinalLT ℕ (Cardinal.aleph.{w} 1) := by
    simp [HasCardinalLT]
  refine h.of_surjective (fun n => Arrow.mk (𝟙 (Discrete.mk n))) ?_
  intro a
  obtain ⟨⟨m⟩, ⟨n⟩, f, rfl⟩ := a.mk_surjective
  have hmn : m = n := Discrete.eq_of_hom f
  subst n
  exact ⟨m, congrArg Arrow.mk (Subsingleton.elim _ _)⟩

private noncomputable def countablePowerIso :
    countablePower.{u} ≅ Functor.const (Discrete ℕ) ⋙ lim := by
  refine NatIso.ofComponents (fun X => ?_) ?_
  · let c : Cone ((Functor.const (Discrete ℕ)).obj X) :=
      { pt := ℕ → X
        π := Discrete.natTrans (fun n => ↾fun g => g n.as) }
    let hc : IsLimit c :=
      { lift := fun s => ↾fun x n => s.π.app ⟨n⟩ x
        uniq := fun s m hm => by
          ext x n
          exact ConcreteCategory.congr_hom (hm ⟨n⟩) x }
    exact hc.conePointUniqueUpToIso (limit.isLimit _)
  · intro X Y f
    apply limit.hom_ext
    intro n
    simp [Category.assoc, countablePower, Specs.countablePowerValue]
    rfl

local instance : Fact (Cardinal.aleph.{w} 1).IsRegular :=
  ⟨Cardinal.isRegular_aleph_one⟩

theorem countablePowerPreservesAlephOneFilteredColimits
    (I : Type i) [Category.{v} I] [Small.{u} I]
    [IsCardinalFiltered I (Cardinal.aleph.{w} 1)] :
    PreservesColimitsOfShape I countablePower.{u} := by
  let B := Discrete ℕ
  refine ⟨fun {F} => ?_⟩
  let G := (F ⋙ Functor.const B).flip
  have hComparison : IsIso (colimitLimitToLimitColimit (Functor.uncurry.obj G)) :=
    isIsoRegularFilteredColimitLimit (Cardinal.aleph.{w} 1) discreteNatHasCardinalLT
      (CategoryTheory.Prod.swap I B ⋙ Functor.uncurry.obj G)
  have hCone : IsIso (colimitLimitToLimitColimitCone G).hom := by
    rw [colimitLimitToLimitColimitCone_hom]
    infer_instance
  have hLimit : PreservesLimit G (colim : (I ⥤ Type u) ⥤ _) := by
    let comparison := colimitLimitToLimitColimitCone G
    have : IsIso comparison := Cone.cone_iso_of_hom_iso comparison
    exact preservesLimit_of_preserves_limit_cone (limit.isLimit G)
      ((limit.isLimit (G ⋙ colim)).ofIsoLimit (asIso comparison).symm)
  have hLim : PreservesColimit (F ⋙ Functor.const B) (lim : (B ⥤ Type u) ⥤ _) :=
    (preservesColimit_lim_iff_preservesLimit_colim _).mpr hLimit
  exact preservesColimit_of_natIso F countablePowerIso.symm

end TopicsUA
