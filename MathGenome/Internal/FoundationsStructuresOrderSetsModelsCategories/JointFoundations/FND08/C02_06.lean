import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C02_06
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.FilteredElements

open CategoryTheory CategoryTheory.Limits
namespace JointFoundations.FND08

universe u w

theorem filteredRepresentativeEquality {I : Type u} [SmallCategory I] [IsFiltered I]
    (X : I ⥤ Type u) {i j : I} (x : X.obj i) (y : X.obj j) :
    colimit.ι X i x = colimit.ι X j y ↔
      ∃ (k : I) (f : i ⟶ k) (g : j ⟶ k), X.map f x = X.map g y :=
  filteredColimit_eq_iff X x y

variable {I J : Type u} [SmallCategory I] [SmallCategory J]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]

private theorem simultaneous {A : Type u} (hA : HasCardinalLT A κ)
    (D : A → I ⥤ Type u) (i : I) (x y : ∀ a, (D a).obj i)
    (h : ∀ a, colimit.ι (D a) i (x a) = colimit.ι (D a) i (y a)) :
    ∃ (k : I) (f : i ⟶ k), ∀ a, (D a).map f (x a) = (D a).map f (y a) := by
  let := isFiltered_of_isCardinalFiltered I κ
  choose k g hg using fun a =>
    (filteredColimit_eq_iff_sameStage (D a) (x a) (y a)).mp (h a)
  obtain ⟨m, p, f, hf⟩ := IsCardinalFiltered.wideSpan g hA
  refine ⟨m, f, fun a => ?_⟩
  rw [← hf a, Functor.map_comp, comp_apply, comp_apply, hg]

variable (F : J ⥤ I ⥤ Type u)

private lemma comparison_apply (i : I) (x : limit (F.flip.obj i)) (j : J) :
    limit.π (F ⋙ colim) j (colimitLimToLimitColim F (colimit.ι (F.flip ⋙ lim) i x)) =
    colimit.ι (F.obj j) i (limit.π (F.flip.obj i) j x) :=
  ConcreteCategory.congr_hom (ι_colimitToLimit_π F j i) x

private theorem comparison_injective (hJ : HasCardinalLT J κ) :
    Function.Injective (colimitLimToLimitColim F) := by
  let := isFiltered_of_isCardinalFiltered I κ
  intro x y h
  obtain ⟨i, a, b, rfl, rfl⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂
    (colimit.isColimit (F.flip ⋙ lim)) x y
  change colimitLimToLimitColim F (colimit.ι (F.flip ⋙ lim) i a) =
    colimitLimToLimitColim F (colimit.ι (F.flip ⋙ lim) i b) at h
  obtain ⟨k, g, hg⟩ := simultaneous hJ F.obj i
    (fun j => limit.π (F.flip.obj i) j a) (fun j => limit.π (F.flip.obj i) j b)
    (fun j => (comparison_apply F i a j).symm.trans
      ((congrArg (limit.π (F ⋙ colim) j) h).trans (comparison_apply F i b j)))
  apply (filteredColimit_eq_iff_sameStage (F.flip ⋙ lim) a b).mpr
  refine ⟨k, g, Types.limit_ext (F.flip.obj k) _ _ (fun j => ?_)⟩
  exact (limMap_π_apply (F.flip.map g) j a).trans
    ((hg j).trans (limMap_π_apply (F.flip.map g) j b).symm)

private theorem comparison_surjective (hJ : HasCardinalLT (Arrow J) κ) :
    Function.Surjective (colimitLimToLimitColim F) := by
  let := isFiltered_of_isCardinalFiltered I κ
  intro x
  choose i z hz using fun j => filteredColimit_representative (F.obj j)
    (limit.π (F ⋙ colim) j x)
  obtain ⟨s, ⟨p⟩⟩ := cardinalFiltered_commonTarget i (hasCardinalLT_of_hasCardinalLT_arrow hJ)
  let y (j : J) := (F.obj j).map (p j) (z j)
  have hy (j : J) : colimit.ι (F.obj j) s (y j) = limit.π (F ⋙ colim) j x :=
    (colimit.w_apply (F.obj j) (p j) (z j)).trans (hz j)
  have hw (a : Arrow J) :
      colimit.ι (F.obj a.right) s ((F.map a.hom).app s (y a.left)) =
      colimit.ι (F.obj a.right) s (y a.right) := by
    rw [hy, ← limit.w_apply (F ⋙ colim) a.hom, ← hy]
    exact (ConcreteCategory.congr_hom (ι_colimMap (F.map a.hom) s) (y a.left)).symm
  obtain ⟨k, g, hg⟩ := simultaneous hJ (fun a => F.obj a.right) s
    (fun a => (F.map a.hom).app s (y a.left)) (fun a => y a.right) hw
  let t (j : J) := (F.obj j).map g (y j)
  have ht (j j' : J) (f : j ⟶ j') : (F.flip.obj k).map f (t j) = t j' :=
    (NatTrans.naturality_apply (F.map f) g (y j)).trans (hg (Arrow.mk f))
  refine ⟨colimit.ι (F.flip ⋙ lim) k (Types.Limit.mk (F.flip.obj k) t ht),
    Types.limit_ext (F ⋙ colim) _ _ (fun j => ?_)⟩
  rw [comparison_apply, Types.Limit.π_mk]
  exact (colimit.w_apply (F.obj j) g (y j)).trans (hy j)

theorem cardinalFilteredComparison (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (hJ : HasCardinalLT (Arrow J) κ) (Y : I × J ⥤ Type u) :
    Function.Bijective (colimitLimToLimitColim (Functor.curry.obj Y).flip) :=
  ⟨comparison_injective _ (hasCardinalLT_of_hasCardinalLT_arrow hJ),
    comparison_surjective _ hJ⟩

attribute [local instance] Cardinal.fact_isRegular_aleph0

theorem filteredFiniteComparison [IsFiltered I] [Finite (Arrow J)] (Y : I × J ⥤ Type u) :
    Function.Bijective (colimitLimToLimitColim (Functor.curry.obj Y).flip) := by
  have : IsCardinalFiltered I Cardinal.aleph0.{u} := (cardinalFiltered_aleph0_iff I).mpr ‹_›
  exact cardinalFilteredComparison Cardinal.aleph0.{u} (by
    rw [hasCardinalLT_aleph0_iff]
    infer_instance) Y

end JointFoundations.FND08
