import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.IntervalNerve
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.ExactStructure
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Finsupp.Order
import Mathlib.CategoryTheory.Functor.KanExtension.Dense
import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
open CategoryTheory CategoryTheory.Limits Opposite Convexity
open scoped Simplicial

noncomputable section

universe u v

namespace KTheoryFoundations

abbrev pairedOrdinal := IntervalNerveSpec.pairedOrdinal
abbrev pairedSubdivision := IntervalNerveSpec.pairedSubdivision
abbrev horizontalPairedSubdivision := IntervalNerveSpec.horizontalPairedSubdivision
abbrev AdmissibleMonomorphisms := @IntervalNerveSpec.AdmissibleMonomorphisms
abbrev Interval := @IntervalNerveSpec.Interval
abbrev AdmissibleInterval := @IntervalNerveSpec.AdmissibleInterval

namespace IntervalNerve

open IntervalNerveSpec hiding pairedOrdinal pairedSubdivision horizontalPairedSubdivision
  AdmissibleMonomorphisms Interval AdmissibleInterval
open IntervalNerveSpec.Interval (Nesting)

private abbrev Positions (n : SimplexCategory) :=
  Fin (n.len + 1) ⊕ Fin (n.len + 1)

/-- Interpret the disjoint union of the two sets of endpoints in linear order. -/
private def endpointEquiv (n : SimplexCategory) :
    Positions n ≃ Fin ((doubled n).len + 1) :=
  (Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (by simp; omega)))

@[simp] private theorem endpointEquiv_left (n : SimplexCategory) (i : Fin (n.len + 1)) :
    endpointEquiv n (.inl i) = leftEnd n i := rfl

@[simp] private theorem endpointEquiv_right (n : SimplexCategory) (i : Fin (n.len + 1)) :
    endpointEquiv n (.inr i) = rightEnd n i := rfl

private theorem leftEnd_le_leftEnd {n : SimplexCategory} {i j : Fin (n.len + 1)} :
    leftEnd n i ≤ leftEnd n j ↔ j ≤ i :=
  Fin.rev_le_rev

private theorem rightEnd_le_rightEnd {n : SimplexCategory} {i j : Fin (n.len + 1)} :
    rightEnd n i ≤ rightEnd n j ↔ i ≤ j := by
  change n.len + 1 + i.val ≤ n.len + 1 + j.val ↔ _
  simp

private theorem not_rightEnd_le_leftEnd (n : SimplexCategory) (i j : Fin (n.len + 1)) :
    ¬ rightEnd n i ≤ leftEnd n j := by
  change ¬ n.len + 1 + i.val ≤ j.rev.val
  omega

variable {C : Type u} [Category.{v} C]

private abbrev chainObject {n : SimplexCategory} (x : Fin (n.len + 1) ⥤ Interval C) :
    Positions n → C := Sum.elim (fun i ↦ (x.obj i).left) (fun i ↦ (x.obj i).right)

private def chainArrow {n : SimplexCategory} (x : Fin (n.len + 1) ⥤ Interval C) :
    {i j : Positions n} → endpointEquiv n i ≤ endpointEquiv n j →
      (chainObject x i ⟶ chainObject x j) := fun {i j} h ↦ match i, j, h with
  | .inl _i, .inl _j, h => (x.map (homOfLE (leftEnd_le_leftEnd.mp h))).leftLeg
  | .inl i, .inr j, _ => (x.map (homOfLE (Fin.zero_le i))).leftLeg ≫
      (x.obj 0).arrow ≫ (x.map (homOfLE (Fin.zero_le j))).rightLeg
  | .inr i, .inl j, h => (not_rightEnd_le_leftEnd n i j h).elim
  | .inr _i, .inr _j, h => (x.map (homOfLE (rightEnd_le_rightEnd.mp h))).rightLeg

@[simp] private theorem nesting_id_left (I : Interval C) :
    Nesting.leftLeg (𝟙 I) = 𝟙 I.left := rfl

@[simp] private theorem nesting_id_right (I : Interval C) :
    Nesting.rightLeg (𝟙 I) = 𝟙 I.right := rfl

private theorem nesting_comp_left {I J K : Interval C} (f : I ⟶ J) (g : J ⟶ K) :
    Nesting.leftLeg (f ≫ g) = g.leftLeg ≫ f.leftLeg := rfl

private theorem nesting_comp_right {I J K : Interval C} (f : I ⟶ J) (g : J ⟶ K) :
    Nesting.rightLeg (f ≫ g) = f.rightLeg ≫ g.rightLeg := rfl

private theorem chainArrow_id {n : SimplexCategory} (x : Fin (n.len + 1) ⥤ Interval C)
    (i : Positions n) : chainArrow x (i := i) (j := i) le_rfl = 𝟙 _ := by
  cases i with
  | inl i =>
    change (x.map (𝟙 i)).leftLeg = _
    simp
  | inr i =>
    change (x.map (𝟙 i)).rightLeg = _
    simp

set_option backward.isDefEq.respectTransparency false in
private theorem chainArrow_comp {n : SimplexCategory} (x : Fin (n.len + 1) ⥤ Interval C)
    {i j k : Positions n} (h : endpointEquiv n i ≤ endpointEquiv n j)
    (h' : endpointEquiv n j ≤ endpointEquiv n k) :
    chainArrow x (h.trans h') = chainArrow x h ≫ chainArrow x h' := by
  cases i <;> cases j <;> cases k <;>
    first
    | exfalso; exact not_rightEnd_le_leftEnd n _ _ h
    | exfalso; exact not_rightEnd_le_leftEnd n _ _ h'
    | simp only [chainArrow, Sum.elim_inl, Sum.elim_inr]
  · rw [← nesting_comp_left, ← x.map_comp, homOfLE_comp]
  · rw [← Category.assoc, ← Category.assoc, ← nesting_comp_left, ← x.map_comp]
    simp only [Category.assoc, homOfLE_comp]
  · rw [Category.assoc, Category.assoc, ← nesting_comp_right, ← x.map_comp, homOfLE_comp]
  · rw [← nesting_comp_right, ← x.map_comp, homOfLE_comp]

private def expandIntervals {n : SimplexCategory} (x : Fin (n.len + 1) ⥤ Interval C) :
    Fin ((doubled n).len + 1) ⥤ C where
  obj i := chainObject x ((endpointEquiv n).symm i)
  map {i j} f := chainArrow x (by simpa using leOfHom f)
  map_id i := chainArrow_id x _
  map_comp f g := chainArrow_comp x (by simpa using leOfHom f) (by simpa using leOfHom g)

private def collectIntervals (n : SimplexCategory) (x : Fin ((doubled n).len + 1) ⥤ C) :
    Fin (n.len + 1) ⥤ Interval C :=
  pairedIntervals n ⋙ IntervalNerveSpec.Interval.map x

@[simp] private lemma endpointEquiv_symm_left (n : SimplexCategory) (i : Fin (n.len + 1)) :
    (endpointEquiv n).symm (leftEnd n i) = Sum.inl i :=
  (endpointEquiv n).symm_apply_apply (.inl i)

@[simp] private lemma endpointEquiv_symm_right (n : SimplexCategory) (i : Fin (n.len + 1)) :
    (endpointEquiv n).symm (rightEnd n i) = Sum.inr i :=
  (endpointEquiv n).symm_apply_apply (.inr i)

private theorem expand_obj_left {n : SimplexCategory} (x : Fin (n.len + 1) ⥤ Interval C)
    (i : Fin (n.len + 1)) : (expandIntervals x).obj (leftEnd n i) = (x.obj i).left := by
  simp [expandIntervals, chainObject]

private theorem expand_obj_right {n : SimplexCategory} (x : Fin (n.len + 1) ⥤ Interval C)
    (i : Fin (n.len + 1)) : (expandIntervals x).obj (rightEnd n i) = (x.obj i).right := by
  simp [expandIntervals, chainObject]

private theorem expand_map_heq {n : SimplexCategory} (x : Fin (n.len + 1) ⥤ Interval C)
    {i j : Fin ((doubled n).len + 1)} (f : i ⟶ j) {a b : Positions n}
    (ha : (endpointEquiv n).symm i = a) (hb : (endpointEquiv n).symm j = b)
    (h : endpointEquiv n a ≤ endpointEquiv n b) :
    (expandIntervals x).map f ≍ chainArrow x h := by
  subst a
  subst b
  rfl

private theorem nesting_heq {I J I' J' : Interval C}
    (eI : I = I') (eJ : J = J') (f : I ⟶ J) (g : I' ⟶ J')
    (hl : f.leftLeg ≍ g.leftLeg) (hr : f.rightLeg ≍ g.rightLeg) : f ≍ g := by
  subst I'
  subst J'
  exact heq_of_eq (Nesting.ext (eq_of_heq hl) (eq_of_heq hr))

private theorem collect_expand_obj {n : SimplexCategory} (x : Fin (n.len + 1) ⥤ Interval C)
    (i : Fin (n.len + 1)) : (collectIntervals n (expandIntervals x)).obj i = x.obj i := by
  apply IntervalNerveSpec.Interval.ext (expand_obj_left x i) (expand_obj_right x i)
  exact (expand_map_heq x (homOfLE (leftEnd_le_rightEnd n i i))
    (endpointEquiv_symm_left n i) (endpointEquiv_symm_right n i)
    (leftEnd_le_rightEnd n i i)).trans
    (heq_of_eq (x.map (homOfLE (Fin.zero_le i))).factors)

private theorem collect_expand {n : SimplexCategory} (x : Fin (n.len + 1) ⥤ Interval C) :
    collectIntervals n (expandIntervals x) = x := by
  refine CategoryTheory.Functor.hext (collect_expand_obj x) (fun i j f ↦ ?_)
  apply nesting_heq (collect_expand_obj x i) (collect_expand_obj x j)
  · exact expand_map_heq x (homOfLE (leftEnd_antitone n (leOfHom f)))
      (endpointEquiv_symm_left n j) (endpointEquiv_symm_left n i)
      (leftEnd_antitone n (leOfHom f))
  · exact expand_map_heq x (homOfLE (rightEnd_monotone n (leOfHom f)))
      (endpointEquiv_symm_right n i) (endpointEquiv_symm_right n j)
      (rightEnd_monotone n (leOfHom f))

private theorem expand_collect {n : SimplexCategory} (x : Fin ((doubled n).len + 1) ⥤ C) :
    expandIntervals (collectIntervals n x) = x := by
  refine CategoryTheory.Functor.hext (fun i ↦ ?_) ?_
  · rcases paired_ends_cover n i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact expand_obj_left _ _
    · exact expand_obj_right _ _
  · intro i j f
    rcases paired_ends_cover n i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases paired_ends_cover n j with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact expand_map_heq _ f (endpointEquiv_symm_left n i)
        (endpointEquiv_symm_left n j) (leOfHom f)
    · refine (expand_map_heq _ f (endpointEquiv_symm_left n i)
        (endpointEquiv_symm_right n j) (leOfHom f)).trans (heq_of_eq ?_)
      change x.map (homOfLE (leftEnd_antitone n (Fin.zero_le i))) ≫
        x.map (homOfLE (leftEnd_le_rightEnd n 0 0)) ≫
        x.map (homOfLE (rightEnd_monotone n (Fin.zero_le j))) = x.map f
      rw [← x.map_comp, ← x.map_comp]
      exact congrArg x.map (Subsingleton.elim _ _)
    · exact (not_rightEnd_le_leftEnd n i j (leOfHom f)).elim
    · exact expand_map_heq _ f (endpointEquiv_symm_right n i)
        (endpointEquiv_symm_right n j) (leOfHom f)

private theorem map_fin_heq {k : ℕ} (x : Fin k ⥤ C)
    {i j i' j' : Fin k} (f : i ⟶ j) (g : i' ⟶ j') (hi : i = i') (hj : j = j') :
    x.map f ≍ x.map g := by
  subst i'
  subst j'
  rw [Subsingleton.elim f g]

private theorem collect_naturality {n m : SimplexCategory} (f : n ⟶ m)
    (x : Fin ((doubled m).len + 1) ⥤ C) :
    collectIntervals n ((SimplexCategory.toCat.map (pairedOrdinal.map f)).toFunctor ⋙ x) =
      (SimplexCategory.toCat.map f).toFunctor ⋙ collectIntervals m x := by
  have hl (i) := pairedOrdinal_map_left f i
  have hr (i) := pairedOrdinal_map_right f i
  have ho (i : Fin (n.len + 1)) : (collectIntervals n
      ((SimplexCategory.toCat.map (pairedOrdinal.map f)).toFunctor ⋙ x)).obj i =
      ((SimplexCategory.toCat.map f).toFunctor ⋙ collectIntervals m x).obj i :=
    IntervalNerveSpec.Interval.ext (congrArg x.obj (hl i)) (congrArg x.obj (hr i))
      (map_fin_heq x _ _ (hl i) (hr i))
  refine CategoryTheory.Functor.hext ho (fun i j g ↦ ?_)
  exact nesting_heq (ho i) (ho j) _ _
    (map_fin_heq x _ _ (hl j) (hl i)) (map_fin_heq x _ _ (hr i) (hr j))

private def collectNerve (C : Type u) [Category.{v} C] :
    pairedSubdivision.obj (nerve C) ⟶ nerve (Interval C) where
  app n := ↾fun x ↦ collectIntervals n.unop x
  naturality := by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro x
    exact collect_naturality f.unop x

private theorem collectNerve_isIso (C : Type u) [Category.{v} C] :
    IsIso (collectNerve C) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro n
  apply (CategoryTheory.isIso_iff_bijective _).mpr
  exact ⟨Function.LeftInverse.injective expand_collect,
    Function.RightInverse.surjective collect_expand⟩

end IntervalNerve

open IntervalNerveSpec hiding pairedOrdinal pairedSubdivision horizontalPairedSubdivision
  AdmissibleMonomorphisms Interval AdmissibleInterval
open IntervalNerveSpec.Interval (Nesting)

theorem pairedIntervalNerve : PairedIntervalNerve.{u,v} := by
  intro C _
  let := IntervalNerve.collectNerve_isIso C
  exact ⟨asIso (IntervalNerve.collectNerve C), fun _ _ ↦ rfl⟩

theorem isInitialAdmissibleZero : IsInitialAdmissibleZero.{u,v} := by
  intro E _ _ _ A
  let z := Specs.C01.zeroObjectValue A
  have hz : IsZero z := ExactStructure.isZero_zeroObject A
  have admissible (X : E) :
      ExactStructureData.IsFirstLeg A.IsConflation (0 : z ⟶ X) := by
    have hW : (0 : z ⟶ X) ≫ 𝟙 X = 0 := zero_comp
    let S := ShortComplex.mk (0 : z ⟶ X) (𝟙 X) hW
    have hK : IsLimit (KernelFork.ofι S.f S.zero) :=
      KernelFork.IsLimit.ofMonoOfIsZero _ (inferInstanceAs (Mono (𝟙 X))) hz
    have hS : A.IsConflation S :=
      ExactStructure.conflation_of_isKernel A (A.admissibleEpi_id X) hK
    exact ⟨X, 𝟙 X, hW, hS⟩
  refine ⟨IsInitial.ofUniqueHom (fun X ↦ ⟨0, admissible X.obj⟩) ?_⟩
  intro X f
  exact WideSubcategory.hom_ext _ (hz.eq_of_src _ _)

namespace IntervalNerve

variable {C : Type u} [Category.{v} C] {z : C}

/-- Enlarge an interval to one whose left endpoint is the initial object. -/
private def extendToInitial (h : IsInitial z) : Interval C ⥤ Interval C where
  obj I := ⟨z, I.right, h.to I.right⟩
  map f := ⟨𝟙 z, f.rightLeg, h.hom_ext _ _⟩
  map_id _ := Nesting.ext rfl rfl
  map_comp _ _ := Nesting.ext (by change 𝟙 z = 𝟙 z ≫ 𝟙 z; simp) rfl

private def toInitialIntervals (h : IsInitial z) :
    𝟭 (Interval C) ⟶ extendToInitial h where
  app I := ⟨h.to I.left, 𝟙 I.right, h.hom_ext _ _⟩
  naturality := by
    intro I J f
    apply Nesting.ext
    · exact h.hom_ext _ _
    · change f.rightLeg ≫ 𝟙 J.right = 𝟙 I.right ≫ f.rightLeg
      simp

private def zeroInterval (z : C) : Interval C := ⟨z, z, 𝟙 z⟩

private def fromZeroInterval (h : IsInitial z) :
    (CategoryTheory.Functor.const _).obj (zeroInterval z) ⟶ extendToInitial h where
  app I := ⟨𝟙 z, h.to I.right, h.hom_ext _ _⟩
  naturality := by
    intro I J f
    exact Nesting.ext (h.hom_ext _ _) (h.hom_ext _ _)

open private classifyingMap classifyingMap_id classifyingMap_const from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem intervalInitialContraction (h : IsInitial z) :
    (ContinuousMap.id (Topology.classifyingSpace.obj (Cat.of (Interval C)))).Homotopic
      (ContinuousMap.const _ (Topology.classifyingVertex (zeroInterval z))) := by
  have h₁ := Topology.classifyingNatTrans (toInitialIntervals h)
  have h₂ := Topology.classifyingNatTrans (fromZeroInterval h)
  have H := h₁.trans h₂.symm
  change (classifyingMap (𝟭 (Interval C))).Homotopic
    (classifyingMap ((CategoryTheory.Functor.const _).obj (zeroInterval z))) at H
  rw [classifyingMap_id, classifyingMap_const] at H
  exact H

end IntervalNerve

theorem intervalContractions : IntervalContractions.{u,v} := by
  intro E _ _ _ A
  let h := (isInitialAdmissibleZero A).some
  exact ⟨Topology.classifyingInitialContraction h, IntervalNerve.intervalInitialContraction h⟩

namespace IntervalNerve

open KTheoryFoundations.Topology

open private realizationChart realizationChart_map realizationChart_naturality
  realizationChart_continuous_iff realizationLift realizationLift_chart
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem pairedCoordinates_map {n m : SimplexCategory} (f : n ⟶ m)
    (t : StdSimplex ℝ (Fin (n.len + 1))) :
    pairedCoordinates m (t.map f.toOrderHom) =
      (pairedCoordinates n t).map (pairedOrdinal.map f).toOrderHom := by
  let F : Fin (n.len + 1) → Fin (m.len + 1) := f.toOrderHom
  let G : Fin ((doubled n).len + 1) → Fin ((doubled m).len + 1) :=
    (pairedOrdinal.map f).toOrderHom
  change pairedCoordinates m (t.map F) = (pairedCoordinates n t).map G
  have hl : leftEnd m ∘ F = G ∘ leftEnd n :=
    funext fun i ↦ (pairedOrdinal_map_left f i).symm
  have hr : rightEnd m ∘ F = G ∘ rightEnd n :=
    funext fun i ↦ (pairedOrdinal_map_right f i).symm
  classical
  apply StdSimplex.ext
  simp only [pairedCoordinates, StdSimplex.weights_convexCombPair, StdSimplex.weights_map,
    Finsupp.mapDomain_add, Finsupp.mapDomain_smul, ← Finsupp.mapDomain_comp, hl, hr]

private theorem continuous_pairedCoordinates (n : SimplexCategory) :
    Continuous (pairedCoordinates n) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
  apply continuous_pi
  intro i
  change Continuous (fun t ↦ (pairedCoordinates n t).weights i)
  simp only [pairedCoordinates, StdSimplex.weights_convexCombPair, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul]
  exact ((continuous_const.mul ((StdSimplex.continuous_weights_apply ℝ i).comp
    (StdSimplex.continuous_map ℝ (leftEnd n)))).add
    (continuous_const.mul ((StdSimplex.continuous_weights_apply ℝ i).comp
    (StdSimplex.continuous_map ℝ (rightEnd n)))))

private def pairedRealizationFunction (X : SSet.{u}) :
    realization.obj (pairedSubdivision.obj X) → realization.obj X :=
  realizationLift (pairedSubdivision.obj X)
    (fun {n} x t ↦ realizationChart (n := doubled n) x (pairedCoordinates n t))
    (by
      intro n m f x t
      change realizationChart (n := doubled m) (X.map (pairedOrdinal.map f).op x)
          (pairedCoordinates m t) =
        realizationChart (n := doubled n) x (pairedCoordinates n (t.map f.toOrderHom))
      exact (realizationChart_map (pairedOrdinal.map f) x (pairedCoordinates m t)).trans
        (congrArg (realizationChart (n := doubled n) x) (pairedCoordinates_map f t).symm))

private theorem pairedRealizationFunction_chart (X : SSet.{u}) (n : SimplexCategory)
    (x : X.obj (op (doubled n))) (t : StdSimplex ℝ (Fin (n.len + 1))) :
    pairedRealizationFunction X (realizationChart (X := pairedSubdivision.obj X) x t) =
      realizationChart x (pairedCoordinates n t) :=
  realizationLift_chart (X := pairedSubdivision.obj X) _ _ (n := n) x t

private def midpointComparison (X : SSet.{u}) :
    realization.obj (pairedSubdivision.obj X) ⟶ realization.obj X :=
  TopCat.ofHom ⟨pairedRealizationFunction X, by
    refine (realizationChart_continuous_iff _ _).2 (fun n x ↦ ?_)
    change Continuous (fun t ↦ pairedRealizationFunction X (realizationChart x t))
    have he : (fun t ↦ pairedRealizationFunction X (realizationChart x t)) =
        fun t ↦ realizationChart (n := doubled n) x (pairedCoordinates n t) :=
      funext (pairedRealizationFunction_chart X n x)
    rw [he]
    exact (realizationChart (n := doubled n) x).continuous.comp (continuous_pairedCoordinates n)⟩

private theorem midpointComparison_chart (X : SSet.{u}) (n : SimplexCategory)
    (x : X.obj (op (doubled n))) (t : StdSimplex ℝ (Fin (n.len + 1))) :
    midpointComparison X (realizationChart (X := pairedSubdivision.obj X) x t) =
      realizationChart x (pairedCoordinates n t) :=
  pairedRealizationFunction_chart X n x t

private def midpointTransformation :
    pairedSubdivision.{u} ⋙ realization ⟶ realization where
  app := midpointComparison
  naturality := by
    intro X Y f
    apply ConcreteCategory.hom_ext
    intro p
    obtain ⟨n, x, ⟨t⟩, rfl⟩ := exists_simplexMap_eq (pairedSubdivision.obj X) p
    change midpointComparison Y (realization.map (pairedSubdivision.map f)
      (realizationChart x t)) =
        realization.map f (midpointComparison X (realizationChart x t))
    refine (congrArg (midpointComparison Y)
      (realizationChart_naturality (pairedSubdivision.map f) x t)).trans ?_
    calc
      _ = realizationChart (f.app (op (doubled n)) x) (pairedCoordinates n t) :=
        midpointComparison_chart Y n (f.app (op (doubled n)) x) t
      _ = realization.map f (realizationChart (n := doubled n) x (pairedCoordinates n t)) :=
        (realizationChart_naturality (n := doubled n) f x _).symm
      _ = _ := congrArg (realization.map f) (midpointComparison_chart X n x t).symm

open scoped BigOperators

private theorem sum_simplex_weights {ι : Type*} [Fintype ι] (x : StdSimplex ℝ ι) :
    (∑ i, x.weights i) = 1 := by
  classical
  have h := x.total
  rw [Finsupp.sum_fintype x.weights (fun _ t ↦ t) (fun _ ↦ rfl)] at h
  exact h

private def simplexOfWeights {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (nonneg : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) : StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg := fun i ↦ nonneg i
  total := by
    classical
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ show (0 : ℝ) = 0 from rfl)]
    simpa using total

private abbrev halfAverage {ι : Type*} (a b : StdSimplex ℝ ι) : StdSimplex ℝ ι :=
  convexCombPair (1 / 2 : ℝ) (1 / 2) (by norm_num) (by norm_num) (by norm_num) a b

private theorem halfAverage_weight {ι : Type*} (a b : StdSimplex ℝ ι) (i : ι) :
    (halfAverage a b).weights i = (a.weights i + b.weights i) / 2 := by
  simp only [halfAverage, StdSimplex.weights_convexCombPair, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul]
  ring

private def OrderedSupports {ι : Type*} [LE ι] (a b : StdSimplex ℝ ι) : Prop :=
  ∀ i j, 0 < a.weights i → 0 < b.weights j → i ≤ j

private theorem halfAverage_unique {ι : Type*} [Fintype ι] [LinearOrder ι]
    {a b c d : StdSimplex ℝ ι} (hab : OrderedSupports a b) (hcd : OrderedSupports c d)
    (he : halfAverage a b = halfAverage c d) : a = c ∧ b = d := by
  classical
  have pointwise (i : ι) : a.weights i + b.weights i = c.weights i + d.weights i := by
    have h := congrArg (fun t : StdSimplex ℝ ι ↦ t.weights i) he
    rw [halfAverage_weight, halfAverage_weight] at h
    linarith
  have aux {a b c d : StdSimplex ℝ ι} (hab : OrderedSupports a b)
      (hcd : OrderedSupports c d)
      (pointwise : ∀ i, a.weights i + b.weights i = c.weights i + d.weights i) :
      ∀ i, a.weights i ≤ c.weights i := by
    intro i
    by_contra! hi
    have hj : ∃ j, a.weights j < c.weights j := by
      by_contra! hh
      have hsum := Finset.sum_lt_sum (s := (Finset.univ : Finset ι))
        (fun j _ ↦ hh j) ⟨i, Finset.mem_univ i, hi⟩
      rw [sum_simplex_weights, sum_simplex_weights] at hsum
      exact (lt_irrefl _ hsum)
    obtain ⟨j, hj⟩ := hj
    have hai : 0 < a.weights i := (c.nonneg i).trans_lt hi
    have hbj : 0 < b.weights j := by linarith [pointwise j, (show 0 ≤ d.weights j from d.nonneg j)]
    have hcj : 0 < c.weights j := (a.nonneg j).trans_lt hj
    have hdi : 0 < d.weights i := by linarith [pointwise i, (show 0 ≤ b.weights i from b.nonneg i)]
    have hij := le_antisymm (hab i j hai hbj) (hcd j i hcj hdi)
    subst j
    exact lt_asymm hi hj
  have hac : a = c := StdSimplex.ext (Finsupp.ext fun i ↦
    le_antisymm (aux hab hcd pointwise i) (aux hcd hab (fun j ↦ (pointwise j).symm) i))
  exact ⟨hac, StdSimplex.ext (Finsupp.ext fun i ↦ by
    have h := pointwise i
    rw [hac] at h
    linarith)⟩

/-- Split a barycentric distribution at its median, including a possible split atom. -/
private theorem halfAverage_exists {k : ℕ} (w : StdSimplex ℝ (Fin (k + 1))) :
    ∃ a b, OrderedSupports a b ∧ halfAverage a b = w := by
  classical
  let s : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun i ↦ (1 / 2 : ℝ) ≤ ∑ j ∈ Finset.Iic i, w.weights j
  have hs : s.Nonempty := ⟨⊤, by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.Iic_top,
      sum_simplex_weights]
    norm_num⟩
  let m := s.min' hs
  have hm : (1 / 2 : ℝ) ≤ ∑ j ∈ Finset.Iic m, w.weights j :=
    (Finset.mem_filter.mp (s.min'_mem hs)).2
  have hbefore : (∑ j ∈ Finset.Iio m, w.weights j) ≤ 1 / 2 := by
    by_cases hm0 : IsMin m
    · have he : Finset.Iio m = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦
          (not_lt_of_ge (hm0 (Finset.mem_Iio.mp hj).le)) (Finset.mem_Iio.mp hj)
      rw [he, Finset.sum_empty]
      norm_num
    · rw [← Finset.Iic_pred_eq_Iio_of_not_isMin hm0]
      have hpred : Order.pred m < m := Order.pred_lt_of_not_isMin hm0
      by_contra! hhalf
      have hp : Order.pred m ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhalf.le⟩
      exact (not_le_of_gt hpred) (s.min'_le _ hp)
  let q := (1 : ℝ) - 2 * ∑ j ∈ Finset.Iio m, w.weights j
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q ≤ 2 * w.weights m := by
    rw [← Finset.Iio_insert, Finset.sum_insert (by simp)] at hm
    dsimp [q]
    linarith
  let a (j : Fin (k + 1)) := (if j < m then 2 * w.weights j else 0) + if j = m then q else 0
  let b (j : Fin (k + 1)) := 2 * w.weights j - a j
  have ha0 (j) : 0 ≤ a j := by
    have hw := w.nonneg j
    exact add_nonneg (ite_nonneg (mul_nonneg (by norm_num) hw) le_rfl)
      (ite_nonneg hq0 le_rfl)
  have hb0 (j) : 0 ≤ b j := by
    rcases lt_trichotomy j m with hlt | rfl | hgt
    · simp [b, a, hlt, hlt.ne]
    · simpa [b, a] using sub_nonneg.mpr hq1
    · simp [b, a, not_lt_of_ge hgt.le, hgt.ne']
  have hat : ∑ j, a j = 1 := by
    dsimp only [a]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    have hlt : Finset.univ.filter (· < m) = Finset.Iio m := by ext; simp
    have heq : Finset.univ.filter (· = m) = {m} := by ext; simp
    rw [hlt, heq, Finset.sum_singleton, ← Finset.mul_sum]
    dsimp [q]
    ring
  have hbt : ∑ j, b j = 1 := by
    dsimp only [b]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_simplex_weights, hat]
    norm_num
  refine ⟨simplexOfWeights a ha0 hat, simplexOfWeights b hb0 hbt, ?_, ?_⟩
  · intro i j hi hj
    change 0 < a i at hi
    change 0 < b j at hj
    have hi' : i ≤ m := by
      by_contra! h
      simp [a, not_lt_of_ge h.le, h.ne'] at hi
    have hj' : m ≤ j := by
      by_contra! h
      simp [b, a, h, h.ne] at hj
    exact hi'.trans hj'
  · apply StdSimplex.ext
    ext i
    rw [halfAverage_weight]
    change (a i + b i) / 2 = w.weights i
    dsimp [b]
    ring

open CartesianMonoidalCategory MonoidalCategory

private def reversedLeft {n m : SimplexCategory} (f : doubled n ⟶ m) : n ⟶ m :=
  SimplexCategory.Hom.mk
    ⟨fun i ↦ (f.toOrderHom (leftEnd n i)).rev, fun _ _ h ↦
      Fin.rev_le_rev.mpr (f.toOrderHom.monotone (leftEnd_antitone n h))⟩

private def forwardRight {n m : SimplexCategory} (f : doubled n ⟶ m) : n ⟶ m :=
  SimplexCategory.Hom.mk
    ⟨fun i ↦ f.toOrderHom (rightEnd n i), f.toOrderHom.monotone.comp (rightEnd_monotone n)⟩

private theorem reversedLeft_comp {n m k : SimplexCategory} (f : n ⟶ m)
    (g : doubled m ⟶ k) :
    reversedLeft (pairedOrdinal.map f ≫ g) = f ≫ reversedLeft g := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change (g.toOrderHom ((pairedOrdinal.map f).toOrderHom (leftEnd n i))).rev =
    (g.toOrderHom (leftEnd m (f.toOrderHom i))).rev
  exact congrArg (Fin.rev ∘ g.toOrderHom) (pairedOrdinal_map_left f i)

private theorem forwardRight_comp {n m k : SimplexCategory} (f : n ⟶ m)
    (g : doubled m ⟶ k) :
    forwardRight (pairedOrdinal.map f ≫ g) = f ≫ forwardRight g := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change g.toOrderHom ((pairedOrdinal.map f).toOrderHom (rightEnd n i)) =
    g.toOrderHom (rightEnd m (f.toOrderHom i))
  exact congrArg (fun j ↦ g.toOrderHom j) (pairedOrdinal_map_right f i)

/-- Chains of paired endpoints are chains in the product of two ordinals,
with the first ordinal reversed. -/
private def endpointProduct (k : ℕ) :
    pairedSubdivision.obj (Δ[k] : SSet.{u}) ⟶ (Δ[k] ⊗ Δ[k] : SSet.{u}) where
  app n := ↾fun x ↦ (SSet.stdSimplex.objEquiv.symm (reversedLeft (n := n.unop)
    (SSet.stdSimplex.objEquiv x)),
      SSet.stdSimplex.objEquiv.symm (forwardRight (n := n.unop) (SSet.stdSimplex.objEquiv x)))
  naturality := by
    intro m n f
    apply ConcreteCategory.hom_ext
    intro x
    let g : doubled m.unop ⟶ ⦋k⦌ := SSet.stdSimplex.objEquiv x
    change (SSet.stdSimplex.objEquiv.symm (reversedLeft (pairedOrdinal.map f.unop ≫ g)),
        SSet.stdSimplex.objEquiv.symm (forwardRight (pairedOrdinal.map f.unop ≫ g))) =
      (SSet.stdSimplex.objEquiv.symm (f.unop ≫ reversedLeft g),
        SSet.stdSimplex.objEquiv.symm (f.unop ≫ forwardRight g))
    rw [reversedLeft_comp, forwardRight_comp]

private instance (k : ℕ) : Mono (endpointProduct.{u} k) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro n
  apply (CategoryTheory.mono_iff_injective _).mpr
  intro x y h
  let f : doubled n.unop ⟶ ⦋k⦌ := SSet.stdSimplex.objEquiv x
  let g : doubled n.unop ⟶ ⦋k⦌ := SSet.stdSimplex.objEquiv y
  have hl : reversedLeft f = reversedLeft g :=
    SSet.stdSimplex.objEquiv.symm.injective (congrArg Prod.fst h)
  have hr : forwardRight f = forwardRight g :=
    SSet.stdSimplex.objEquiv.symm.injective (congrArg Prod.snd h)
  apply SSet.stdSimplex.objEquiv.injective
  change f = g
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  rcases paired_ends_cover n.unop i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have he := congrArg (fun a : n.unop ⟶ ⦋k⦌ ↦ a.toOrderHom j) hl
    exact Fin.rev_injective he
  · exact congrArg (fun a : n.unop ⟶ ⦋k⦌ ↦ a.toOrderHom j) hr

private theorem realization_closedEmbedding_of_mono {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    _root_.Topology.IsClosedEmbedding (realization.map f) := by
  rw [← SSet.Subcomplex.toRange_ι f, realization.map_comp]
  exact (realizationSubcomplexClosedEmbedding (SSet.Subcomplex.range f)).comp
    (TopCat.homeoOfIso (realization.mapIso (asIso (SSet.Subcomplex.toRange f)))).isClosedEmbedding

/-- Combine two ordered endpoint lists whenever all the left positions
precede all the right positions. -/
private def joinEndpoints {n m : SimplexCategory} (a b : n ⟶ m)
    (h : ∀ i j, (a.toOrderHom i).rev ≤ b.toOrderHom j) : doubled n ⟶ m :=
  SimplexCategory.Hom.mk
    ⟨fun i ↦ Sum.elim (fun j ↦ (a.toOrderHom j).rev) b.toOrderHom ((endpointEquiv n).symm i),
      by
        intro i j hij
        let e := endpointEquiv n
        obtain ⟨i, rfl⟩ := e.surjective i
        obtain ⟨j, rfl⟩ := e.surjective j
        cases i <;> cases j <;> simp only [e, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
        · exact Fin.rev_le_rev.mpr (a.toOrderHom.monotone (leftEnd_le_leftEnd.mp hij))
        · exact h _ _
        · exact (not_rightEnd_le_leftEnd n _ _ hij).elim
        · exact b.toOrderHom.monotone (rightEnd_le_rightEnd.mp hij)⟩

private theorem reversedLeft_join {n m : SimplexCategory} (a b : n ⟶ m) (h) :
    reversedLeft (joinEndpoints a b h) = a := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change (Sum.elim (fun j ↦ (a.toOrderHom j).rev) b.toOrderHom
    ((endpointEquiv n).symm (leftEnd n i))).rev = _
  simp

private theorem forwardRight_join {n m : SimplexCategory} (a b : n ⟶ m) (h) :
    forwardRight (joinEndpoints a b h) = b := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change Sum.elim (fun j ↦ (a.toOrderHom j).rev) b.toOrderHom
    ((endpointEquiv n).symm (rightEnd n i)) = _
  simp

open private standardProductMap standardProductHomeomorph standardProductHomeomorph_apply
  standardSimplex_chart exists_support_face Positive from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem halfAverage_map {ι κ : Type*} (a b : StdSimplex ℝ ι) (f : ι → κ) :
    (halfAverage a b).map f = halfAverage (a.map f) (b.map f) := by
  classical
  apply StdSimplex.ext
  simp only [halfAverage, StdSimplex.weights_convexCombPair, StdSimplex.weights_map,
    Finsupp.mapDomain_add, Finsupp.mapDomain_smul]

set_option backward.isDefEq.respectTransparency false in
private theorem endpointProduct_chart {m k : ℕ} (x : (Δ[k] : SSet.{u}).obj (op (doubled ⦋m⦌)))
    (t : StdSimplex ℝ (Fin (m + 1))) :
    standardProductMap k k
      (realization.map (endpointProduct k)
        (realizationChart (X := pairedSubdivision.obj Δ[k]) (n := ⦋m⦌) x t)) =
      (t.map (reversedLeft (n := ⦋m⦌) (SSet.stdSimplex.objEquiv x)).toOrderHom,
        t.map (forwardRight (n := ⦋m⦌) (SSet.stdSimplex.objEquiv x)).toOrderHom) := by
  rw [realizationChart_naturality (endpointProduct k) (n := ⦋m⦌)]
  apply Prod.ext
  · change SimplexCategory.toTopHomeo ⦋k⦌
      (realization.map (fst Δ[k] Δ[k]) (realizationChart ((endpointProduct k).app _ x) t)) = _
    rw [realizationChart_naturality, standardSimplex_chart]
    rfl
  · change SimplexCategory.toTopHomeo ⦋k⦌
      (realization.map (snd Δ[k] Δ[k]) (realizationChart ((endpointProduct k).app _ x) t)) = _
    rw [realizationChart_naturality, standardSimplex_chart]
    rfl

private def standardEndpointMap (k : ℕ)
    (z : realization.obj (pairedSubdivision.obj (Δ[k] : SSet.{u}))) :
    StdSimplex ℝ (Fin (k + 1)) × StdSimplex ℝ (Fin (k + 1)) :=
  let p := standardProductMap k k (realization.map (endpointProduct k) z)
  (p.1.map Fin.rev, p.2)

private theorem standardEndpointMap_chart {m k : ℕ}
    (x : (Δ[k] : SSet.{u}).obj (op (doubled ⦋m⦌))) (t : StdSimplex ℝ (Fin (m + 1))) :
    standardEndpointMap k
      (realizationChart (X := pairedSubdivision.obj Δ[k]) (n := ⦋m⦌) x t) =
    (t.map (fun i ↦ (SSet.stdSimplex.objEquiv x).toOrderHom (leftEnd ⦋m⦌ i)),
     t.map (fun i ↦ (SSet.stdSimplex.objEquiv x).toOrderHom (rightEnd ⦋m⦌ i))) := by
  unfold standardEndpointMap
  rw [endpointProduct_chart]
  apply Prod.ext
  · change (t.map _).map Fin.rev = t.map _
    rw [← StdSimplex.map_comp]
    congr 1
    funext i
    exact Fin.rev_rev _
  · rfl

private theorem rev_comp_rev (k : ℕ) :
    (Fin.rev : Fin k → Fin k) ∘ Fin.rev = id := funext Fin.rev_rev

private theorem standardEndpointMap_injective (k : ℕ) :
    Function.Injective (standardEndpointMap.{u} k) := by
  intro v w h
  apply (realization_closedEmbedding_of_mono (endpointProduct k)).injective
  apply (standardProductHomeomorph k k).injective
  rw [standardProductHomeomorph_apply, standardProductHomeomorph_apply]
  apply Prod.ext
  · have he := congrArg (fun x : StdSimplex ℝ (Fin (k + 1)) × _ ↦ x.1.map Fin.rev) h
    simpa only [standardEndpointMap, ← StdSimplex.map_comp, rev_comp_rev, StdSimplex.map_id] using he
  · have he := congrArg Prod.snd h
    exact he

private theorem standardEndpointMap_ordered (k : ℕ)
    (z : realization.obj (pairedSubdivision.obj (Δ[k] : SSet.{u}))) :
    OrderedSupports (standardEndpointMap k z).1 (standardEndpointMap k z).2 := by
  obtain ⟨⟨m⟩, x, ⟨t⟩, rfl⟩ := exists_simplexMap_eq (pairedSubdivision.obj Δ[k]) z
  change OrderedSupports (standardEndpointMap k (realizationChart x t)).1
    (standardEndpointMap k (realizationChart x t)).2
  rw [standardEndpointMap_chart x t]
  intro i j hi hj
  classical
  have hi' := Finsupp.mem_support_iff.mpr (ne_of_gt hi)
  have hj' := Finsupp.mem_support_iff.mpr (ne_of_gt hj)
  rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg t.nonneg] at hi' hj'
  obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hi'
  obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hj'
  exact (SSet.stdSimplex.objEquiv x).toOrderHom.monotone (leftEnd_le_rightEnd _ _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem midpoint_standard_average (k : ℕ)
    (z : realization.obj (pairedSubdivision.obj (Δ[k] : SSet.{u}))) :
    SimplexCategory.toTopHomeo ⦋k⦌ (midpointComparison Δ[k] z) =
      halfAverage (standardEndpointMap k z).1 (standardEndpointMap k z).2 := by
  obtain ⟨⟨m⟩, x, ⟨t⟩, rfl⟩ := exists_simplexMap_eq (pairedSubdivision.obj Δ[k]) z
  change SimplexCategory.toTopHomeo ⦋k⦌ (midpointComparison Δ[k] (realizationChart x t)) =
    halfAverage (standardEndpointMap k (realizationChart x t)).1
      (standardEndpointMap k (realizationChart x t)).2
  rw [midpointComparison_chart (Δ[k] : SSet.{u}) ⦋m⦌
    (show (Δ[k] : SSet.{u}).obj (op (doubled ⦋m⦌)) from x) t,
    standardSimplex_chart, standardEndpointMap_chart x t]
  let f : Fin ((doubled ⦋m⦌).len + 1) → Fin (k + 1) :=
    (SSet.stdSimplex.objEquiv x).toOrderHom
  change (halfAverage (t.map (leftEnd ⦋m⦌)) (t.map (rightEnd ⦋m⦌))).map f = _
  rw [halfAverage_map, ← StdSimplex.map_comp, ← StdSimplex.map_comp]
  rfl

private theorem exists_positive_chart (X : SSet.{u}) (z : realization.obj X) :
    ∃ (n : ℕ) (x : X _⦋n⦌) (t : StdSimplex ℝ (Fin (n + 1))),
      (∀ i, 0 < t.weights i) ∧ realizationChart x t = z := by
  obtain ⟨⟨m⟩, x, ⟨t⟩, rfl⟩ := exists_simplexMap_eq X z
  obtain ⟨⟨n⟩, a, _, s, hs, hsa⟩ := exists_support_face t
  exact ⟨n, X.map a.op x, s, hs,
    (realizationChart_map a x s).trans (congrArg (realizationChart x) hsa)⟩

private theorem product_chart_values {n k : ℕ} (x : (Δ[k] ⊗ Δ[k] : SSet.{u}) _⦋n⦌)
    (t : StdSimplex ℝ (Fin (n + 1))) :
    standardProductMap k k (realizationChart x t) =
      (t.map (SSet.stdSimplex.objEquiv x.1).toOrderHom,
        t.map (SSet.stdSimplex.objEquiv x.2).toOrderHom) := by
  apply Prod.ext
  · change SimplexCategory.toTopHomeo ⦋k⦌
      (realization.map (fst Δ[k] Δ[k]) (realizationChart x t)) = _
    rw [realizationChart_naturality, standardSimplex_chart]
    rfl
  · change SimplexCategory.toTopHomeo ⦋k⦌
      (realization.map (snd Δ[k] Δ[k]) (realizationChart x t)) = _
    rw [realizationChart_naturality, standardSimplex_chart]
    rfl

private theorem positive_map_apply {ι κ : Type*} (t : StdSimplex ℝ ι) (f : ι → κ)
    (i : ι) (hi : 0 < t.weights i) : 0 < (t.map f).weights (f i) := by
  classical
  apply lt_of_le_of_ne ((t.map f).nonneg _)
  symm
  apply Finsupp.mem_support_iff.mp
  rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg t.nonneg]
  exact Finset.mem_image.mpr ⟨i, Finsupp.mem_support_iff.mpr hi.ne', rfl⟩

private theorem standardEndpointMap_exists {k : ℕ}
    {a b : StdSimplex ℝ (Fin (k + 1))} (hab : OrderedSupports a b) :
    ∃ z, standardEndpointMap.{u} k z = (a, b) := by
  let e := standardProductHomeomorph.{u} k k
  let p := e.symm (a.map Fin.rev, b)
  obtain ⟨n, x, t, ht, hxt⟩ := exists_positive_chart _ p
  have hp : standardProductMap k k (realizationChart x t) = (a.map Fin.rev, b) := by
    rw [hxt, ← standardProductHomeomorph_apply]
    exact e.apply_symm_apply _
  let l : ⦋n⦌ ⟶ ⦋k⦌ := SSet.stdSimplex.objEquiv x.1
  let r : ⦋n⦌ ⟶ ⦋k⦌ := SSet.stdSimplex.objEquiv x.2
  have he : (t.map l.toOrderHom, t.map r.toOrderHom) = (a.map Fin.rev, b) :=
    (product_chart_values x t).symm.trans hp
  have hl : t.map (Fin.rev ∘ l.toOrderHom) = a := by
    rw [StdSimplex.map_comp, show t.map l.toOrderHom = a.map Fin.rev from congrArg Prod.fst he,
      ← StdSimplex.map_comp]
    rw [rev_comp_rev, StdSimplex.map_id]
  have hr : t.map r.toOrderHom = b := congrArg Prod.snd he
  have H (i j : Fin (n + 1)) : (l.toOrderHom i).rev ≤ r.toOrderHom j := by
    apply hab
    · rw [← hl]
      exact positive_map_apply t _ i (ht i)
    · rw [← hr]
      exact positive_map_apply t _ j (ht j)
  let g : doubled ⦋n⦌ ⟶ ⦋k⦌ := joinEndpoints l r H
  let y : (Δ[k] : SSet.{u}).obj (op (doubled ⦋n⦌)) := SSet.stdSimplex.objEquiv.symm g
  refine ⟨realizationChart (X := pairedSubdivision.obj Δ[k]) (n := ⦋n⦌) y t, ?_⟩
  rw [standardEndpointMap_chart y t]
  apply Prod.ext
  · change t.map (fun i ↦ (SSet.stdSimplex.objEquiv y).toOrderHom (leftEnd ⦋n⦌ i)) = a
    rw [← hl]
    congr 1
    funext i
    change g.toOrderHom (leftEnd ⦋n⦌ i) = (l.toOrderHom i).rev
    have h := congrArg (fun f : ⦋n⦌ ⟶ ⦋k⦌ ↦ (f.toOrderHom i).rev)
      (reversedLeft_join l r H)
    change ((g.toOrderHom (leftEnd ⦋n⦌ i)).rev).rev = (l.toOrderHom i).rev at h
    simpa only [Fin.rev_rev] using h
  · change t.map (fun i ↦ (SSet.stdSimplex.objEquiv y).toOrderHom (rightEnd ⦋n⦌ i)) = b
    rw [← hr]
    congr 1
    funext i
    exact congrArg (fun f : ⦋n⦌ ⟶ ⦋k⦌ ↦ f.toOrderHom i) (forwardRight_join l r H)

private theorem midpoint_standard_isIso (k : ℕ) :
    IsIso (midpointComparison (Δ[k] : SSet.{u})) := by
  let c : realization.obj (pairedSubdivision.obj (Δ[k] : SSet.{u})) →
      realization.obj (Δ[k] : SSet.{u}) := midpointComparison Δ[k]
  have hc : Function.Bijective c := by
    constructor
    · intro z w he
      apply standardEndpointMap_injective k
      have h := congrArg (SimplexCategory.toTopHomeo ⦋k⦌) he
      rw [midpoint_standard_average, midpoint_standard_average] at h
      exact Prod.ext (halfAverage_unique (standardEndpointMap_ordered k z)
        (standardEndpointMap_ordered k w) h).1
        (halfAverage_unique (standardEndpointMap_ordered k z)
        (standardEndpointMap_ordered k w) h).2
    · intro z
      obtain ⟨a, b, hab, h⟩ := halfAverage_exists (SimplexCategory.toTopHomeo ⦋k⦌ z)
      obtain ⟨w, hw⟩ := standardEndpointMap_exists hab
      refine ⟨w, (SimplexCategory.toTopHomeo ⦋k⦌).injective ?_⟩
      rw [show c w = midpointComparison Δ[k] w from rfl, midpoint_standard_average, hw]
      exact h
  let : CompactSpace (realization.obj (Δ[k] : SSet.{u})) :=
    (SimplexCategory.toTopHomeo ⦋k⦌).symm.compactSpace
  let : CompactSpace (realization.obj (Δ[k] ⊗ Δ[k] : SSet.{u})) :=
    (standardProductHomeomorph k k).symm.compactSpace
  let : CompactSpace (realization.obj (pairedSubdivision.obj (Δ[k] : SSet.{u}))) :=
    (realization_closedEmbedding_of_mono (endpointProduct k)).compactSpace
  let : T2Space (StdSimplex ℝ (Fin (⦋k⦌.len + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let : T2Space (realization.obj (Δ[k] : SSet.{u})) :=
    (SimplexCategory.toTopHomeo ⦋k⦌).isEmbedding.t2Space
  exact (TopCat.isIso_iff_isHomeomorph _).mpr
    ((midpointComparison (Δ[k] : SSet.{u})).hom.continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective c hc)).isHomeomorph

private theorem preservedDenseExtension
    {J A B : Type*} [Category J] [Category A] [Category B]
    (L : J ⥤ A) [L.IsDense] (F : A ⥤ B)
    [F.PreservesLeftKanExtension L L] :
    F.IsLeftKanExtension (𝟙 (L ⋙ F)) := by
  have H := CategoryTheory.Functor.PreservesLeftKanExtension.preserves
    (G := F) (𝟭 A) L.rightUnitor.inv
  have h : CategoryTheory.Functor.whiskerRight L.rightUnitor.inv F ≫
      (L.associator (𝟭 A) F).hom =
      (𝟙 (L ⋙ F) : L ⋙ F ⟶ L ⋙ (𝟭 A ⋙ F)) := by
    ext i
    simp
  rw [h] at H
  exact H

private def extendIsoFromDense
    {J A B : Type*} [Category J] [Category A] [Category B]
    (L : J ⥤ A) [L.IsDense] {F G : A ⥤ B}
    [F.PreservesLeftKanExtension L L] [G.PreservesLeftKanExtension L L]
    (e : L ⋙ F ≅ L ⋙ G) : F ≅ G :=
  letI := preservedDenseExtension L F
  letI := preservedDenseExtension L G
  F.leftKanExtensionUniqueOfIso (𝟙 _) e G (𝟙 _)

private theorem extendIsoFromDense_hom
    {J A B : Type*} [Category J] [Category A] [Category B]
    (L : J ⥤ A) [L.IsDense] {F G : A ⥤ B}
    [F.PreservesLeftKanExtension L L] [G.PreservesLeftKanExtension L L]
    (e : L ⋙ F ≅ L ⋙ G) (α : F ⟶ G) (h : L.whiskerLeft α = e.hom) :
    (extendIsoFromDense L e).hom = α := by
  let := preservedDenseExtension L F
  let := preservedDenseExtension L G
  apply F.hom_ext_of_isLeftKanExtension (𝟙 (L ⋙ F))
  simp only [Category.id_comp]
  rw [h]
  have H := F.descOfIsLeftKanExtension_fac (𝟙 (L ⋙ F)) G (e.hom ≫ 𝟙 _)
  simpa only [extendIsoFromDense, Category.id_comp, Category.comp_id,
    CategoryTheory.Functor.leftKanExtensionUniqueOfIso_hom] using H

private theorem midpointTransformation_isIso : IsIso midpointTransformation.{u} := by
  let L : SimplexCategory ⥤ SSet.{u} := SSet.stdSimplex
  have : L.IsDense := inferInstanceAs (uliftYoneda.{u} (C := SimplexCategory)).IsDense
  have : IsIso (L.whiskerLeft midpointTransformation) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    rintro ⟨n⟩
    exact midpoint_standard_isIso n
  let e := asIso (L.whiskerLeft midpointTransformation)
  let g := extendIsoFromDense L e
  have hg : g.hom = midpointTransformation := extendIsoFromDense_hom L e _ rfl
  rw [← hg]
  infer_instance

end IntervalNerve

theorem pairedRealization : PairedRealization.{u} := by
  let := IntervalNerve.midpointTransformation_isIso.{u}
  exact ⟨asIso IntervalNerve.midpointTransformation, IntervalNerve.midpointComparison_chart⟩

namespace IntervalNerve

open KTheoryFoundations.Topology CartesianMonoidalCategory MonoidalCategory

private def kProductFunctor : TopCat.{u} × TopCat.{u} ⥤ TopCat.{u} where
  obj XY := compactlyGeneratedProduct XY.1 XY.2
  map {XY ZW} f := @TopCat.ofHom _ _
    (compactlyGeneratedProduct XY.1 XY.2).str (compactlyGeneratedProduct ZW.1 ZW.2).str
    ⟨fun p ↦ (f.1 p.1, f.2 p.2), by
    let := kificationCompactlyGenerated (TopCat.of (XY.1 × XY.2))
    apply (compactlyGeneratedProductContinuity (compactlyGeneratedProduct XY.1 XY.2)
      ZW.1 ZW.2 _).mpr
    have h := (compactlyGeneratedProductContinuity (compactlyGeneratedProduct XY.1 XY.2)
      XY.1 XY.2 id).mp continuous_id
    exact ⟨f.1.hom.continuous.comp h.1, f.2.hom.continuous.comp h.2⟩⟩
  map_id _ := by ext ⟨x, y⟩ : 1; rfl
  map_comp _ _ := by ext ⟨x, y⟩ : 1; rfl

private def realizeProductIso :
    MonoidalCategory.tensor (SSet.{u}) ⋙ realization ≅
      realization.prod realization ⋙ kProductFunctor :=
  NatIso.ofComponents (fun XY ↦ (realizationProduct XY.1 XY.2).choose) (by
    intro XY ZW f
    apply ConcreteCategory.hom_ext
    intro x
    change (realizationProduct ZW.1 ZW.2).choose.hom
        (realization.map (f.1 ⊗ₘ f.2) x) =
      kProductFunctor.map ((realization.prod realization).map f)
        ((realizationProduct XY.1 XY.2).choose.hom x)
    rw [(realizationProduct ZW.1 ZW.2).choose_spec,
      (realizationProduct XY.1 XY.2).choose_spec]
    apply Prod.ext
    · change realization.map (fst ZW.1 ZW.2) (realization.map (f.1 ⊗ₘ f.2) x) =
        realization.map f.1 (realization.map (fst XY.1 XY.2) x)
      have h := congrArg (fun a : (XY.1 ⊗ XY.2) ⟶ ZW.1 ↦ realization.map a x)
        (tensorHom_fst f.1 f.2)
      simpa only [CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply] using h
    · change realization.map (snd ZW.1 ZW.2) (realization.map (f.1 ⊗ₘ f.2) x) =
        realization.map f.2 (realization.map (snd XY.1 XY.2) x)
      have h := congrArg (fun a : (XY.1 ⊗ XY.2) ⟶ ZW.2 ↦ realization.map a x)
        (tensorHom_snd f.1 f.2)
      simpa only [CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply] using h)

private abbrev rectangularPresheafEquiv :
    ((SimplexCategory × SimplexCategory)ᵒᵖ ⥤ Type u) ≌ TopologyModelSpec.BisimplicialSet.{u} :=
  (prodOpEquiv SimplexCategory (D := SimplexCategory)).congrLeft

private abbrev rectangularSimplex :
    SimplexCategory × SimplexCategory ⥤ TopologyModelSpec.BisimplicialSet.{u} :=
  uliftYoneda ⋙ rectangularPresheafEquiv.functor

private instance : (rectangularSimplex.{u}).IsDense where
  isDenseAt X := ⟨((denseAtUliftYoneda (rectangularPresheafEquiv.inverse.obj X)).postcompEquivalence
    rectangularPresheafEquiv.functor).ofIso (rectangularPresheafEquiv.counitIso.app X)⟩

private abbrev horizontalPrecomp (F : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ) :
    TopologyModelSpec.BisimplicialSet.{u} ⥤ TopologyModelSpec.BisimplicialSet.{u} :=
  (CategoryTheory.Functor.whiskeringLeft _ _ _).obj (F.prod (𝟭 _))

private abbrev simplicialPrecomp (F : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ) :
    SSet.{u} ⥤ SSet.{u} :=
  (CategoryTheory.Functor.whiskeringLeft _ _ _).obj F

private abbrev rectangularDiagonal (F : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ) :=
  ((SSet.stdSimplex.{u} ⋙ simplicialPrecomp F).prod SSet.stdSimplex) ⋙
    MonoidalCategory.tensor (SSet.{u})

private def diagonalRectangleIso (F : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ) :
    rectangularSimplex.{u} ⋙ horizontalPrecomp F ⋙ TopologyModelSpec.bisimplicialDiagonal ≅
      rectangularDiagonal.{u} F :=
  NatIso.ofComponents (fun p ↦ NatIso.ofComponents
    (fun n ↦
      { hom := ↾fun x ↦ (ULift.up x.down.1, ULift.up x.down.2)
        inv := ↾fun x ↦ ULift.up (CategoryTheory.Prod.mkHom x.1.down x.2.down)
        hom_inv_id := by apply ConcreteCategory.hom_ext; intro x; cases x; rfl
        inv_hom_id := by apply ConcreteCategory.hom_ext; intro x; cases x; rfl })
    (by intro m n f; apply ConcreteCategory.hom_ext; intro x; rfl))
    (by intro p q f; ext n : 1; apply ConcreteCategory.hom_ext; intro x; rfl)

private def horizontalRealizationIso :
    horizontalPairedSubdivision.{u} ⋙ TopologyModelSpec.bisimplicialRealization ≅
      TopologyModelSpec.bisimplicialRealization := by
  let i := (pairedRealization.{u}).choose
  let F := rectangularSimplex.{u}
  let P := SSet.stdSimplex.{u}
  let R := TopologyModelSpec.realization.{u}
  let a : (rectangularDiagonal.{u} pairedOrdinal.op ⋙ R) ≅
      ((P ⋙ pairedSubdivision ⋙ R).prod (P ⋙ R)) ⋙ kProductFunctor :=
    CategoryTheory.Functor.isoWhiskerLeft ((P ⋙ pairedSubdivision).prod P) realizeProductIso
  let b : ((P ⋙ pairedSubdivision ⋙ R).prod (P ⋙ R)) ⋙ kProductFunctor ≅
      ((P ⋙ R).prod (P ⋙ R)) ⋙ kProductFunctor :=
    CategoryTheory.Functor.isoWhiskerRight
      (NatIso.prod (CategoryTheory.Functor.isoWhiskerLeft P i) (Iso.refl _)) kProductFunctor
  let c : (rectangularDiagonal.{u} (𝟭 _) ⋙ R) ≅
      ((P ⋙ R).prod (P ⋙ R)) ⋙ kProductFunctor :=
    CategoryTheory.Functor.isoWhiskerLeft (P.prod P) realizeProductIso
  let d : F ⋙ (horizontalPairedSubdivision ⋙ TopologyModelSpec.bisimplicialRealization) ≅
      (rectangularDiagonal.{u} pairedOrdinal.op ⋙ R) :=
    CategoryTheory.Functor.isoWhiskerRight (diagonalRectangleIso pairedOrdinal.op) R
  let e : F ⋙ TopologyModelSpec.bisimplicialRealization ≅
      (rectangularDiagonal.{u} (𝟭 _) ⋙ R) :=
    CategoryTheory.Functor.isoWhiskerRight (diagonalRectangleIso (𝟭 _)) R
  have : PreservesColimitsOfSize.{0,u} TopologyModelSpec.bisimplicialDiagonal.{u} := by
    unfold TopologyModelSpec.bisimplicialDiagonal
    infer_instance
  have : PreservesColimitsOfSize.{0,u} (horizontalPairedSubdivision.{u} ⋙
      TopologyModelSpec.bisimplicialRealization) := by infer_instance
  have : PreservesColimitsOfSize.{0,u} (TopologyModelSpec.bisimplicialRealization.{u}) := by infer_instance
  exact extendIsoFromDense F (d ≪≫ a ≪≫ b ≪≫ c.symm ≪≫ e.symm)

end IntervalNerve

theorem horizontalPairedRealization : HorizontalPairedRealization.{u} :=
  ⟨IntervalNerve.horizontalRealizationIso⟩

/-- Realization identifies the classifying space of the interval category with
that of the category of admissible monomorphisms. -/
def admissibleIntervalHomeomorph {E : Type u} [Category.{v} E] [Preadditive E]
    [HasFiniteBiproducts E] (A : ExactStructure E) :
    Topology.classifyingSpace.obj (Cat.of (AdmissibleInterval A)) ≃ₜ
      Topology.classifyingSpace.obj (Cat.of (AdmissibleMonomorphisms A)) :=
  TopCat.homeoOfIso
    (Topology.realization.mapIso (pairedIntervalNerve (AdmissibleMonomorphisms A)).choose.symm ≪≫
      pairedRealization.choose.app (nerve (AdmissibleMonomorphisms A)))

end KTheoryFoundations
