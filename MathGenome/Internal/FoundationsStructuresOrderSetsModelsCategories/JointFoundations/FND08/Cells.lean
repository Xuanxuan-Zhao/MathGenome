import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Cells
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Simplicial
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped Simplicial
open SSet SSet.relativeCellComplexOfMono
namespace JointFoundations.FND08
universe u
noncomputable section
set_option backward.defeqAttrib.useBackward true

theorem uniqueDecomposition : Specs.JointFoundations.FND08.uniqueDecompositionType.{u} := by
  intro X n x
  obtain ⟨m,f,hf,y,hy⟩ := X.exists_nonDegenerate x
  refine ⟨⟨m,f,y⟩, ⟨hf,hy⟩, ?_⟩
  rintro ⟨k,g,z⟩ ⟨hg,hz⟩
  change Epi g at hg
  obtain rfl := X.unique_nonDegenerate_dim x f y hy g z hz
  have h₁ := X.unique_nonDegenerate_simplex x f y hy g z hz
  have h₂ := X.unique_nonDegenerate_map x f y hy g z hz
  simp [h₁,h₂]

theorem boundaryStages : Specs.JointFoundations.FND08.boundaryStagesType.{u} := by
  intro X Y i _
  exact ⟨skeletonOfMono_zero i, iSup_skeletonOfMono i, isPushout i⟩

theorem liftsAllMonos : Specs.JointFoundations.FND08.liftsAllMonosType.{u} := by
  intro X Y p hp A B i hi
  have h : (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact hp n
  exact h i hi

variable {X Y : SSet.{u}}

private def ends (X : SSet.{u}) : SSet.{u} where
  obj n := X.obj n ⊕ X.obj n
  map f := ↾(Sum.map (X.map f) (X.map f))
  map_id := by intro n; ext x; cases x <;> simp
  map_comp := by intro n m k f g; ext x; cases x <;> simp

private def pairEnds (f g : X ⟶ Y) : ends X ⟶ Y where
  app n := ↾(Sum.elim (f.app n) (g.app n))
  naturality := by
    intro n m a
    ext x
    cases x with
    | inl x => exact congr($(f.naturality a) x)
    | inr x => exact congr($(g.naturality a) x)

private theorem ends_mono (X : SSet.{u}) :
    Mono (pairEnds (ι₀ : X ⟶ _) ι₁) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  rintro ⟨⟨n⟩⟩
  apply (mono_iff_injective _).mpr
  rintro (x|x) (y|y) h
  · exact congrArg Sum.inl (congrArg Prod.fst h)
  · have he : (0 : Fin 2) = 1 := congrArg (fun z => z.2 0) h
    contradiction
  · have he : (1 : Fin 2) = 0 := congrArg (fun z => z.2 0) h
    contradiction
  · exact congrArg Sum.inr (congrArg Prod.fst h)

theorem sectionHomotopy : Specs.JointFoundations.FND08.sectionHomotopyType.{u} := by
  intro X Y p hp
  let j := (⊥ : Y.Subcomplex).ι
  have := liftsAllMonos p hp j
  let sq : CommSq (Subcomplex.isInitialBot.to X) j p (𝟙 Y) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  let s := sq.lift
  have hs : s ≫ p = 𝟙 Y := sq.fac_right
  have := ends_mono X
  have := liftsAllMonos p hp (pairEnds (ι₀ : X ⟶ _) ι₁)
  have cyl : CommSq (pairEnds (p ≫ s) (𝟙 X)) (pairEnds ι₀ ι₁) p (fst _ _ ≫ p) := by
    constructor
    ext n x
    cases x with
    | inl x => exact congr($(hs).app n (p.app n x))
    | inr x => rfl
  refine ⟨s, hs, cyl.lift, ?_, ?_, cyl.fac_right⟩
  · ext n x
    exact congr($(cyl.fac_left).app n (Sum.inl x))
  · ext n x
    exact congr($(cyl.fac_left).app n (Sum.inr x))

private def step (i : X ⟶ Y) (n : ℕ) (A B : Y.Subcomplex) : Prop :=
  ∃ (c : Cell i n) (_ : c.simplex ∉ A.obj _) (h : A ≤ B)
    (f : (∂Δ[n] : SSet) ⟶ A) (g : Δ[n] ⟶ B),
    g ≫ B.ι = c.map ∧ IsPushout f ∂Δ[n].ι (Subcomplex.homOfLE h) g

private lemma attachOne {i : X ⟶ Y} {n : ℕ} (c : Cell i n)
    (A : Y.Subcomplex) (ha : skeletonOfMono i n ≤ A) (hc : c.simplex ∉ A.obj _) :
    step i n A (A ⊔ Subcomplex.range c.map) := by
  have pre : A.preimage c.map = ∂Δ[n] := by
    rw [stdSimplex.eq_boundary_iff]
    refine ⟨c.preimage_map ▸ Subcomplex.preimage_monotone c.map ha, fun h => hc ?_⟩
    have hh := h.symm.le _ (show stdSimplex.objEquiv.symm (𝟙 ⦋n⦌) ∈ _ by simp)
    simpa [Subcomplex.preimage_obj, Cell.map] using hh
  let B := A ⊔ Subcomplex.range c.map
  let f : (∂Δ[n] : SSet) ⟶ A := Subcomplex.lift (∂Δ[n].ι ≫ c.map)
    (by simp [Subcomplex.range_comp, Subcomplex.image_le_iff, pre])
  let g : Δ[n] ⟶ B := Subcomplex.lift c.map le_sup_right
  let j : (A : SSet) ⟶ B := Subcomplex.homOfLE le_sup_left
  have w : f ≫ j = ∂Δ[n].ι ≫ g := rfl
  have pb : IsPullback f ∂Δ[n].ι j g := by
    refine ⟨⟨w⟩, ⟨evaluationJointlyReflectsLimits _ (fun ⟨⟨k⟩⟩ => ?_)⟩⟩
    refine (isLimitMapConePullbackConeEquiv _ _).2 (IsPullback.isLimit ?_)
    dsimp
    rw [Types.isPullback_iff]
    refine ⟨congr($(w).app _), fun x y h => Subtype.ext h.2, ?_⟩
    rintro ⟨x,hx⟩ y h
    rw [Subtype.ext_iff] at h
    change x = c.map.app _ y at h
    subst x
    have hy : y ∈ (A.preimage c.map).obj _ := hx
    rw [pre] at hy
    exact ⟨⟨y,hy⟩,rfl,rfl⟩
  refine ⟨c,hc,le_sup_left,f,g,rfl,⟨w⟩,⟨evaluationJointlyReflectsColimits _
    (fun ⟨⟨k⟩⟩ => ?_)⟩⟩
  refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
  refine Types.isPushout_of_isPullback_of_mono' (pb.map ((evaluation _ _).obj _)) ?_ ?_
  · ext ⟨x,hx⟩
    refine iff_of_true ?_ trivial
    rcases hx with hx | ⟨y,rfl⟩
    · exact Or.inl ⟨⟨x,hx⟩,rfl⟩
    · exact Or.inr ⟨y,rfl⟩
  · dsimp
    intro x y hx hy h
    have epi (z : Δ[n] _⦋k⦌) (hz : z ∉ Set.range (∂Δ[n].ι.app _)) :
        Epi (stdSimplex.objEquiv z) := by
      have hh : z ∉ ∂Δ[n].obj _ := fun he => hz ⟨⟨z,he⟩,rfl⟩
      simpa [SimplexCategory.epi_iff_surjective, boundary] using! hh
    have := epi x hx
    have he : c.map.app _ x = c.map.app _ y := congrArg Subtype.val h
    have he' : Y.map (stdSimplex.objEquiv x).op c.simplex =
        Y.map (stdSimplex.objEquiv y).op c.simplex := by
      rw [← yonedaEquiv_symm_app_objEquiv_symm, ← yonedaEquiv_symm_app_objEquiv_symm]
      simpa using he
    exact stdSimplex.objEquiv.injective (Y.unique_nonDegenerate_map _
      _ ⟨_,c.nonDegenerate⟩ rfl _ ⟨_,c.nonDegenerate⟩ he')

private lemma attachFinite (i : X ⟶ Y) (n : ℕ) (s : Finset (Cell i n)) :
    Relation.ReflTransGen (step i n) (skeletonOfMono i n)
      (skeletonOfMono i n ⊔ ⨆ c ∈ s, Subcomplex.range c.map) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sup_eq_left.mpr (iSup₂_le fun c hc => (Finset.notMem_empty c hc).elim)]
  | @insert c s _ ih =>
    rw [Finset.iSup_insert, ← sup_assoc, sup_right_comm]
    let A := skeletonOfMono i n ⊔ ⨆ a ∈ s, Subcomplex.range a.map
    by_cases hc : c.simplex ∈ A.obj _
    · have h : Subcomplex.range c.map ≤ A := by
        simpa [Cell.map, Subcomplex.range_eq_ofSimplex] using hc
      rw [sup_eq_left.mpr h]
      exact ih
    · exact ih.tail (attachOne c A le_sup_left hc)

theorem finiteBoundaryStages : Specs.JointFoundations.FND08.finiteBoundaryStagesType.{u} := by
  classical
  intro X Y i _ _
  obtain ⟨D,hD⟩ := Y.hasDimensionLT_of_finite
  refine ⟨D, ?_, ?_⟩
  · rw [← top_le_iff, Subcomplex.le_iff_contains_nonDegenerate]
    intro n x _
    rw [mem_skeletonOfMono_obj_iff_of_nonDegenerate]
    exact Or.inr (Y.dim_lt_of_nonDegenerate x D)
  intro n _
  have : Finite (Cell i n) := Finite.of_injective
    (fun c : Cell i n => (⟨c.simplex,c.nonDegenerate⟩ : Y.nonDegenerate n))
    (fun a b h => Cell.ext (congrArg Subtype.val h))
  let := Fintype.ofFinite (Cell i n)
  have e : skeletonOfMono i (n+1) =
      skeletonOfMono i n ⊔ ⨆ c ∈ (Finset.univ : Finset (Cell i n)), Subcomplex.range c.map := by
    rw [skeletonOfMono_succ]
    congr 1
    simp only [Finset.mem_univ, iSup_pos, Cell.map, Subcomplex.range_eq_ofSimplex,
      Equiv.apply_symm_apply]
    apply le_antisymm
    · refine iSup_le fun x => iSup_le fun hx => ?_
      exact le_iSup (fun c : Cell i n => Subcomplex.ofSimplex c.simplex)
        ⟨x.val,x.property,hx⟩
    · refine iSup_le fun c => ?_
      exact le_iSup₂_of_le (⟨c.simplex,c.nonDegenerate⟩ : Y.nonDegenerate n) c.notMem le_rfl
  rw [e]
  exact attachFinite i n Finset.univ

end
end JointFoundations.FND08
