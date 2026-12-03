import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.BisectedDiskHomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SmallChainEquivalence
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy

/-! Additivity of the relative class under a cut through one prism coordinate. -/
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped unitInterval Topology Simplicial

universe u
namespace KTheoryFoundations.BisectedDiskHomology

open BisectedDiskHomologySpec TopologyModelSpec
open P202Specs.RelativeSingularChains P202Specs.SingularChains P202Specs.SmallChainHomology

private def cutPair {n : ℕ} (i : Fin (n + 1)) : SpacePair.{u} :=
  ⟨(chartedDisk n).space, boundary n ∪ seam i⟩

private def toCutPair {n : ℕ} (i : Fin (n + 1)) : chartedDisk n ⟶ cutPair.{u} i :=
  ⟨𝟙 _, fun _ h ↦ Or.inl h⟩

private def halfToCutPair {n : ℕ} (i : Fin (n + 1)) (right : Bool) :
    chartedDisk n ⟶ cutPair.{u} i :=
  ⟨TopCat.ofHom ⟨half i right, continuous_half i right⟩, half_mapsTo i right⟩

private theorem replace_boundary {n : ℕ} (i : Fin (n + 1)) {z : Prism.{u} n} {t : I}
    (hz : z ∈ boundary n)
    (h₀ : z.down.1 i = 0 → t = 0) (h₁ : z.down.1 i = 1 → t = 1) :
    replace i t z ∈ boundary n := by
  rcases hz with ⟨j, hj⟩ | h | h
  · by_cases hji : j = i
    · subst j
      exact Or.inl ⟨i, by
        simpa [replace] using hj.imp h₀ h₁⟩
    · exact Or.inl ⟨j, by simpa [replace, Function.update_of_ne hji] using hj⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private def coordinate {n : ℕ} (i : Fin (n + 1)) (z : Prism.{u} n) : I := z.down.1 i

private theorem continuous_coordinate {n : ℕ} (i : Fin (n + 1)) :
    Continuous (coordinate.{u} i) :=
  (continuous_apply i).comp (continuous_fst.comp Homeomorph.ulift.continuous)

private def coordinateMap {n : ℕ} (i : Fin (n + 1)) (p : C(I, I))
    (h₀ : p 0 = 0) (h₁ : p 1 = 1) : chartedDisk.{u} n ⟶ chartedDisk n where
  map := TopCat.ofHom ⟨fun z ↦ replace i (p (coordinate i z)) z,
    continuous_replace i (p.continuous.comp (continuous_coordinate i)) continuous_id⟩
  mapsTo _ hz := replace_boundary i hz
    (fun h ↦ (congrArg p h).trans h₀) (fun h ↦ (congrArg p h).trans h₁)

private def interpolate (s a b : I) : I :=
  ⟨(1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ), by
    have hs₀ := s.2.1
    have hs₁ := s.2.2
    have ha₀ := a.2.1
    have ha₁ := a.2.2
    have hb₀ := b.2.1
    have hb₁ := b.2.2
    constructor
    · positivity
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) (sub_nonneg.mpr ha₁),
        mul_nonneg hs₀ (sub_nonneg.mpr hb₁)]⟩

private def coordinateHomotopy {n : ℕ} (i : Fin (n + 1)) (p : C(I, I))
    (h₀ : p 0 = 0) (h₁ : p 1 = 1) :
    P202Specs.PrismHomotopy.PairHomotopy (𝟙 (chartedDisk.{u} n)) (coordinateMap i p h₀ h₁) where
  homotopy :=
    { toContinuousMap := ⟨fun z ↦ replace i
          (interpolate z.1 (coordinate i z.2) (p (coordinate i z.2))) z.2, by
        have hz : Continuous (Prod.snd : I × Prism.{u} n → Prism.{u} n) := continuous_snd
        have ht := continuous_subtype_val.comp ((continuous_coordinate i).comp hz)
        have hs := continuous_subtype_val.comp (continuous_fst (X := I) (Y := Prism.{u} n))
        have hp := continuous_subtype_val.comp (p.continuous.comp ((continuous_coordinate i).comp hz))
        exact continuous_replace i (((continuous_const.sub hs).mul ht).add (hs.mul hp)
          |>.subtype_mk _) continuous_snd⟩
      map_zero_left z := by
        have h : interpolate 0 (coordinate i z) (p (coordinate i z)) = coordinate i z := by
          apply Subtype.ext
          simp [interpolate]
        change replace i _ z = z
        rw [h]
        cases z
        simp [replace, coordinate]
      map_one_left z := by
        change replace i _ z = replace i (p (coordinate i z)) z
        congr 1
        apply Subtype.ext
        simp [interpolate] }
  preserves s z := by
    change replace i (interpolate s (coordinate i z.val) (p (coordinate i z.val))) z.val ∈ boundary n
    apply replace_boundary i z.property
    · intro h
      change coordinate i z.val = 0 at h
      apply Subtype.ext
      simp [interpolate, h, h₀]
    · intro h
      change coordinate i z.val = 1 at h
      apply Subtype.ext
      simp [interpolate, h, h₁]

/-- Collapse the middle half of the interval to its midpoint. -/
private def flatten : C(I, I) :=
  ⟨fun t ↦ ⟨min (2 * (t : ℝ)) (1 / 2) + max (2 * (t : ℝ) - 3 / 2) 0, by
      have ht₀ := t.2.1
      have ht₁ := t.2.2
      constructor
      · exact add_nonneg (le_min (by positivity) (by norm_num)) (le_max_right _ _)
      · have h := min_le_right (2 * (t : ℝ)) (1 / 2)
        have k : max (2 * (t : ℝ) - 3 / 2) 0 ≤ 1 / 2 := max_le (by linarith) (by norm_num)
        linarith⟩, by fun_prop⟩

private def expand (right : Bool) : C(I, I) :=
  ⟨fun t ↦ if right then
      ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _, max_le (by linarith [t.2.2]) (by norm_num)⟩
    else
      ⟨min (2 * (t : ℝ)) 1, le_min (by linarith [t.2.1]) (by norm_num), min_le_right _ _⟩,
    by cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop⟩

private theorem flatten_zero : flatten 0 = 0 := by
  apply Subtype.ext
  norm_num [flatten]

private theorem flatten_one : flatten 1 = 1 := by
  apply Subtype.ext
  norm_num [flatten]

private theorem expand_zero (right : Bool) : expand right 0 = 0 := by
  apply Subtype.ext
  cases right <;> norm_num [expand]

private theorem expand_one (right : Bool) : expand right 1 = 1 := by
  apply Subtype.ext
  cases right <;> norm_num [expand]

private theorem flatten_le_mid {t : I} (h : (t : ℝ) < 3 / 4) :
    (flatten t : ℝ) ≤ 1 / 2 := by
  change min _ _ + max _ _ ≤ _
  rw [max_eq_right (by linarith : 2 * (t : ℝ) - 3 / 2 ≤ 0), add_zero]
  exact min_le_right _ _

private theorem mid_le_flatten {t : I} (h : (1 / 4 : ℝ) < t) :
    (1 / 2 : ℝ) ≤ flatten t := by
  change _ ≤ min _ _ + max _ _
  rw [min_eq_right (by linarith : (1 / 2 : ℝ) ≤ 2 * (t : ℝ))]
  linarith [le_max_right (2 * (t : ℝ) - 3 / 2) 0]

private def flattened {n : ℕ} (i : Fin (n + 1)) : chartedDisk.{u} n ⟶ chartedDisk n :=
  coordinateMap i flatten flatten_zero flatten_one

private def expanded {n : ℕ} (i : Fin (n + 1)) (right : Bool) :
    chartedDisk.{u} n ⟶ chartedDisk n :=
  coordinateMap i (expand right) (expand_zero right) (expand_one right)

private def overlappingHalves {n : ℕ} (i : Fin (n + 1)) :
    OpenCover (chartedDisk.{u} n).space Bool where
  sets b := if b then {z | (1 / 4 : ℝ) < coordinate i z}
    else {z | (coordinate i z : ℝ) < 3 / 4}
  isOpen b := by
    have h := continuous_subtype_val.comp (continuous_coordinate i)
    cases b
    · exact isOpen_lt h continuous_const
    · exact isOpen_lt continuous_const h
  covers z := by
    by_cases h : (coordinate i z : ℝ) < 3 / 4
    · exact ⟨false, h⟩
    · exact ⟨true, by
        change (1 / 4 : ℝ) < coordinate i z
        linarith [le_of_not_gt h]⟩

private theorem flattened_half_formula {n : ℕ} (i : Fin (n + 1)) (right : Bool)
    (z : Prism.{u} n) :
    PairMap.map (flattened i ≫ expanded i right ≫ halfToCutPair i right) z =
      replace i (halfCoordinate right (expand right (flatten (coordinate i z)))) z := by
  change half i right (replace i (expand right (coordinate i (replace i (flatten (coordinate i z)) z)))
    (replace i (flatten (coordinate i z)) z)) = _
  simp only [coordinate, replace, Function.update_self, half, Function.update_idem]

private theorem half_expand_left {t : I} (h : (t : ℝ) ≤ 1 / 2) :
    halfCoordinate false (expand false t) = t ∧
      (halfCoordinate true (expand true t) : ℝ) = 1 / 2 := by
  have h₁ : (2 : ℝ) * t ≤ 1 := by linarith
  have h₂ : (2 : ℝ) * t - 1 ≤ 0 := by linarith
  constructor
  · apply Subtype.ext
    simp [halfCoordinate, expand, min_eq_left h₁]
  · simp [halfCoordinate, expand, max_eq_right h₂]

private theorem half_expand_right {t : I} (h : (1 / 2 : ℝ) ≤ t) :
    halfCoordinate true (expand true t) = t ∧
      (halfCoordinate false (expand false t) : ℝ) = 1 / 2 := by
  have h₁ : (1 : ℝ) ≤ 2 * t := by linarith
  have h₂ : (0 : ℝ) ≤ 2 * t - 1 := by linarith
  constructor
  · apply Subtype.ext
    simp [halfCoordinate, expand, max_eq_left h₂]
  · simp [halfCoordinate, expand, min_eq_right h₁]

private abbrev nonnegativeChains := chainFunctor.{0,0,u} ℤ ℤ

private theorem project_simplex_zero (Q : SpacePair.{u}) (k : ℕ) (s : Simplex Q.space k)
    (hs : InSubspace Q k s) :
    (projection nonnegativeChains Q).f k (Finsupp.single s 1) = 0 := by
  obtain ⟨t, rfl⟩ := (P202.RelativeSingularChains.simplex_image Q k s).mpr hs
  rw [← P202.SingularChains.chainMap_single ℤ ℤ Q.inclusion k t 1]
  have h := congrArg (fun a ↦ a.f k) (cokernel.condition (inclusion nonnegativeChains Q))
  change (chainMap ℤ ℤ Q.inclusion).f k ≫ (projection nonnegativeChains Q).f k = 0 at h
  exact ConcreteCategory.congr_hom h (Finsupp.single t 1)

/-- On each cover member one summand agrees with the original map, and the other
has image in the target subspace. This gives an equality on relative small chains. -/
private theorem small_chain_sum {P Q : SpacePair.{u}} (U : OpenCover P.space Bool)
    (g l r : P ⟶ Q)
    (hl : ∀ x ∈ U.sets false, g.map x = l.map x ∧ r.map x ∈ Q.subspace)
    (hr : ∀ x ∈ U.sets true, g.map x = r.map x ∧ l.map x ∈ Q.subspace) :
    smallRelativeInclusion ℤ U P.subspace ≫ relativeMap nonnegativeChains g =
      (smallRelativeInclusion ℤ U P.subspace ≫ relativeMap nonnegativeChains l) +
      (smallRelativeInclusion ℤ U P.subspace ≫ relativeMap nonnegativeChains r) := by
  classical
  let π : smallComplex ℤ U ⟶ smallRelativeComplex ℤ U P.subspace :=
    cokernel.π (smallSubspaceInclusion ℤ U P.subspace)
  have hπ (f : P ⟶ Q) :
      π ≫ smallRelativeInclusion ℤ U P.subspace ≫ relativeMap nonnegativeChains f =
      smallInclusion ℤ U ≫ chainMap ℤ ℤ f.map ≫ projection nonnegativeChains Q := by
    have h : π ≫ smallRelativeInclusion ℤ U P.subspace =
        smallInclusion ℤ U ≫ projection nonnegativeChains P :=
      cokernel.π_desc _ _ _
    rw [reassoc_of% h, projection_map]
  have : Epi π := inferInstanceAs (Epi (cokernel.π (smallSubspaceInclusion ℤ U P.subspace)))
  apply (cancel_epi π).mp
  rw [Preadditive.comp_add, hπ, hπ, hπ]
  ext k c
  let F (f : P ⟶ Q) : Chains ℤ P.space k →ₗ[ℤ] (nonnegative ℤ ℤ Q).X k :=
    ((projection nonnegativeChains Q).f k).hom.comp ((chainMap ℤ ℤ f.map).f k).hom
  have hF (f : P ⟶ Q) (s : Simplex P.space k) :
      F f (Finsupp.single s 1) = (projection nonnegativeChains Q).f k
        (Finsupp.single ((TopCat.toSSet.map f.map).app (op ⦋k⦌) s) 1) := by
    change (projection nonnegativeChains Q).f k (((chainMap ℤ ℤ f.map).f k).hom _) = _
    rw [P202.SingularChains.chainMap_single]
  have hf (f : P ⟶ Q) (s : Simplex P.space k) (y : Convexity.StdSimplex ℝ (Fin (k + 1))) :
      simplexEquiv Q.space k ((TopCat.toSSet.map f.map).app (op ⦋k⦌) s) y =
        f.map (simplexEquiv P.space k s y) := by
    rw [P202.SingularChains.simplexEquiv_postcomp]
    rfl
  have hm : smallModule ℤ U k ≤ LinearMap.ker (F g - (F l + F r)) := by
    rw [smallModule, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨s, ⟨b, hb⟩, rfl⟩
    have h_mem (y : Convexity.StdSimplex ℝ (Fin (k + 1))) :
        simplexEquiv P.space k s y ∈ U.sets b := hb ⟨y, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.add_apply, sub_eq_zero]
    cases b
    · have h_eq : (TopCat.toSSet.map g.map).app (op ⦋k⦌) s =
          (TopCat.toSSet.map l.map).app (op ⦋k⦌) s := by
        apply (simplexEquiv Q.space k).injective
        ext y
        rw [hf, hf]
        exact (hl _ (h_mem y)).1
      have h_zero : InSubspace Q k ((TopCat.toSSet.map r.map).app (op ⦋k⦌) s) := by
        intro y
        rw [hf]
        exact (hl _ (h_mem y)).2
      rw [hF, hF, hF, h_eq, project_simplex_zero Q k _ h_zero, add_zero]
    · have h_eq : (TopCat.toSSet.map g.map).app (op ⦋k⦌) s =
          (TopCat.toSSet.map r.map).app (op ⦋k⦌) s := by
        apply (simplexEquiv Q.space k).injective
        ext y
        rw [hf, hf]
        exact (hr _ (h_mem y)).1
      have h_zero : InSubspace Q k ((TopCat.toSSet.map l.map).app (op ⦋k⦌) s) := by
        intro y
        rw [hf]
        exact (hr _ (h_mem y)).2
      rw [hF, hF, hF, h_eq, project_simplex_zero Q k _ h_zero, zero_add]
  change F g c.val = F l c.val + F r c.val
  simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply, sub_eq_zero]
    using hm c.property

private theorem nonnegative_homology_sum {P Q : SpacePair.{u}} (U : OpenCover P.space Bool)
    (g l r : P ⟶ Q)
    (hl : ∀ x ∈ U.sets false, g.map x = l.map x ∧ r.map x ∈ Q.subspace)
    (hr : ∀ x ∈ U.sets true, g.map x = r.map x ∧ l.map x ∈ Q.subspace) (k : ℕ) :
    homologyMap (relativeMap nonnegativeChains g) k =
      homologyMap (relativeMap nonnegativeChains l) k +
      homologyMap (relativeMap nonnegativeChains r) k := by
  let j := smallRelativeInclusion ℤ U P.subspace
  have : IsIso (homologyMap j k) :=
    (P202.SmallChainEquivalence.relativeEquivalence ℤ P.space Bool U P.subspace).2 k
  apply (cancel_epi (homologyMap j k)).mp
  rw [Preadditive.comp_add, ← homologyMap_comp, ← homologyMap_comp, ← homologyMap_comp,
    small_chain_sum U g l r hl hr, homologyMap_add]

private theorem degreeEmbedding_zero (k : ℕ) : (degreeEmbedding 0).f k = (k : ℤ) := by
  change 0 + (k : ℤ) = k
  exact zero_add _

/-- The comparison that extends the nonnegative relative complex by zero.
It sends the ordinary singular projection to the extension of the nonnegative projection. -/
private def compareRelativeComplex (P : SpacePair.{u}) :
    ordinary ℤ ℤ P ⟶ (nonnegative ℤ ℤ P).extend (degreeEmbedding 0) :=
  cokernel.desc _ (extendMap (projection nonnegativeChains P) (degreeEmbedding 0)) (by
    change extendMap (inclusion nonnegativeChains P) (degreeEmbedding 0) ≫ _ = 0
    rw [← extendMap_comp, cokernel.condition, extendMap_zero])

@[reassoc]
private theorem projection_compareRelativeComplex (P : SpacePair.{u}) :
    projection (ordinaryFunctor ℤ ℤ) P ≫ compareRelativeComplex P =
      extendMap (projection nonnegativeChains P) (degreeEmbedding 0) :=
  cokernel.π_desc _ _ _

private theorem compareRelativeComplex_natural {P Q : SpacePair.{u}} (f : P ⟶ Q) :
    relativeMap (ordinaryFunctor ℤ ℤ) f ≫ compareRelativeComplex Q =
      compareRelativeComplex P ≫ extendMap (relativeMap nonnegativeChains f) (degreeEmbedding 0) := by
  apply (cancel_epi (projection (ordinaryFunctor ℤ ℤ) P)).mp
  rw [projection_map_assoc, projection_compareRelativeComplex,
    projection_compareRelativeComplex_assoc]
  change extendMap (nonnegativeChains.map f.map) (degreeEmbedding 0) ≫
      extendMap (projection nonnegativeChains Q) (degreeEmbedding 0) =
    extendMap (projection nonnegativeChains P) (degreeEmbedding 0) ≫
      extendMap (relativeMap nonnegativeChains f) (degreeEmbedding 0)
  rw [← extendMap_comp, ← extendMap_comp, projection_map]

private instance (P : SpacePair.{u}) : IsIso (compareRelativeComplex P) := by
  have h : ∀ j : ℤ, IsIso ((compareRelativeComplex P).f j) := by
    intro j
    cases j with
    | ofNat k =>
      let e := (nonnegative ℤ ℤ P).extendXIso (degreeEmbedding 0) (degreeEmbedding_zero k)
      have he : (compareRelativeComplex P).f (k : ℤ) ≫ e.hom =
          (ordinaryDegreeIso ℤ ℤ P k).hom := by
        apply (cancel_epi ((projection (ordinaryFunctor ℤ ℤ) P).f (k : ℤ))).mp
        rw [← Category.assoc, ← HomologicalComplex.comp_f,
          projection_compareRelativeComplex, P202.RelativeSingularChains.ordinary_degree]
        rw [extendMap_f _ _ (degreeEmbedding_zero k)]
        change ((ordinaryNonnegativeIso ℤ ℤ P.space k).hom ≫
          (projection nonnegativeChains P).f k ≫ e.inv) ≫ e.hom =
          (ordinaryNonnegativeIso ℤ ℤ P.space k).hom ≫ (projection nonnegativeChains P).f k
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have : IsIso ((compareRelativeComplex P).f (k : ℤ) ≫ e.hom) := by
        rw [he]
        infer_instance
      exact IsIso.of_isIso_comp_right _ e.hom
    | negSucc k =>
      exact IsZero.isIso (P202.RelativeSingularChains.ordinary_negative ℤ ℤ P _ (by omega)).1
        (isZero_extend_X _ _ _ (fun m hm ↦ by rw [degreeEmbedding_zero] at hm; omega)) _
  exact HomologicalComplex.Hom.isIso_of_components (compareRelativeComplex P)

private def homologyComparison (P : SpacePair.{u}) (k : ℕ) :
    (relativeIntegralHomology (k : ℤ)).obj P ≅ (nonnegative ℤ ℤ P).homology k :=
  homologyMapIso (asIso (compareRelativeComplex P)) (k : ℤ) ≪≫
    (nonnegative ℤ ℤ P).extendHomologyIso (degreeEmbedding 0) (degreeEmbedding_zero k)

private theorem homologyComparison_natural {P Q : SpacePair.{u}} (f : P ⟶ Q) (k : ℕ) :
    (relativeIntegralHomology (k : ℤ)).map f ≫ (homologyComparison Q k).hom =
      (homologyComparison P k).hom ≫ homologyMap (relativeMap nonnegativeChains f) k := by
  change homologyMap (relativeMap (ordinaryFunctor ℤ ℤ) f) (k : ℤ) ≫
      homologyMap (compareRelativeComplex Q) (k : ℤ) ≫ _ =
    (homologyMap (compareRelativeComplex P) (k : ℤ) ≫ _) ≫ _
  rw [← Category.assoc, ← homologyMap_comp, compareRelativeComplex_natural, homologyMap_comp,
    Category.assoc, extendHomologyIso_hom_naturality, Category.assoc]

private theorem integral_homology_sum {P Q : SpacePair.{u}} (U : OpenCover P.space Bool)
    (g l r : P ⟶ Q)
    (hl : ∀ x ∈ U.sets false, g.map x = l.map x ∧ r.map x ∈ Q.subspace)
    (hr : ∀ x ∈ U.sets true, g.map x = r.map x ∧ l.map x ∈ Q.subspace) (k : ℕ) :
    (relativeIntegralHomology (k : ℤ)).map g =
      (relativeIntegralHomology (k : ℤ)).map l + (relativeIntegralHomology (k : ℤ)).map r := by
  apply (cancel_mono (homologyComparison Q k).hom).mp
  rw [Preadditive.add_comp, homologyComparison_natural, homologyComparison_natural,
    homologyComparison_natural, nonnegative_homology_sum U g l r hl hr, Preadditive.comp_add]

private theorem charted_sum {n : ℕ} (i : Fin (n + 1)) (k : ℕ) :
    (relativeIntegralHomology (k : ℤ)).map (toCutPair.{u} i) =
      (relativeIntegralHomology (k : ℤ)).map (halfToCutPair i false) +
      (relativeIntegralHomology (k : ℤ)).map (halfToCutPair i true) := by
  let H := relativeIntegralHomology.{u} (k : ℤ)
  let g := flattened.{u} i ≫ toCutPair i
  let l := flattened.{u} i ≫ expanded i false ≫ halfToCutPair i false
  let r := flattened.{u} i ≫ expanded i true ≫ halfToCutPair i true
  have hl (z : Prism.{u} n) (hz : z ∈ (overlappingHalves i).sets false) :
      PairMap.map g z = PairMap.map l z ∧ PairMap.map r z ∈ (cutPair i).subspace := by
    obtain ⟨he, hs⟩ := half_expand_left (flatten_le_mid (t := coordinate i z) hz)
    constructor
    · change replace i (flatten (coordinate i z)) z = PairMap.map l z
      rw [flattened_half_formula i false z, he]
    · refine Or.inr ?_
      change ((PairMap.map (flattened i ≫ expanded i true ≫ halfToCutPair i true) z).down.1 i : ℝ) =
        1 / 2
      rw [flattened_half_formula i true z]
      simpa only [replace, Function.update_self] using hs
  have hr (z : Prism.{u} n) (hz : z ∈ (overlappingHalves i).sets true) :
      PairMap.map g z = PairMap.map r z ∧ PairMap.map l z ∈ (cutPair i).subspace := by
    obtain ⟨he, hs⟩ := half_expand_right (mid_le_flatten (t := coordinate i z) hz)
    constructor
    · change replace i (flatten (coordinate i z)) z = PairMap.map r z
      rw [flattened_half_formula i true z, he]
    · refine Or.inr ?_
      change ((PairMap.map (flattened i ≫ expanded i false ≫ halfToCutPair i false) z).down.1 i : ℝ) =
        1 / 2
      rw [flattened_half_formula i false z]
      simpa only [replace, Function.update_self] using hs
  have hadd : H.map g = H.map l + H.map r :=
    integral_homology_sum (overlappingHalves i) g l r hl hr k
  have homotopic_id (p : C(I, I)) (h₀ : p 0 = 0) (h₁ : p 1 = 1) :
      H.map (coordinateMap i p h₀ h₁) = 𝟙 _ :=
    (P202.PrismHomotopy.relativeHomology ℤ ℤ (coordinateHomotopy i p h₀ h₁) (k : ℤ)).1.symm.trans
      (H.map_id _)
  have hflat : H.map (flattened i) = 𝟙 _ := homotopic_id flatten flatten_zero flatten_one
  have hexp (b : Bool) : H.map (expanded i b) = 𝟙 _ :=
    homotopic_id (expand b) (expand_zero b) (expand_one b)
  simpa only [g, l, r, Functor.map_comp, hflat, hexp, Category.id_comp] using hadd

/-- An integral relative singular homology class is additive under affine bisection
when the image of the dividing face belongs to the target subspace. -/
theorem map_eq_add_halves : BisectedDiskHomologySpec.map_eq_add_halves.{u} := by
  intro n D e i P f hf x
  let H := relativeIntegralHomology (n + 2 : ℤ)
  let a : D ⟶ chartedDisk n :=
    ⟨TopCat.ofHom ⟨e.val, e.val.continuous⟩, fun z hz ↦ (e.property z).mp hz⟩
  let b : cutPair i ⟶ P :=
    ⟨TopCat.ofHom (f.map.hom.comp ⟨e.val.symm, e.val.symm.continuous⟩), by
      intro z hz
      rcases hz with hz | hz
      · change f.map (e.val.symm z) ∈ P.subspace
        apply f.mapsTo
        refine (e.property (e.val.symm z)).mpr ?_
        exact Eq.mpr (congrArg (· ∈ boundary n) (e.val.apply_symm_apply z)) hz
      · change f.map (e.val.symm z) ∈ P.subspace
        apply hf (e.val.symm z)
        exact Eq.mpr (congrArg (· ∈ seam i) (e.val.apply_symm_apply z)) hz⟩
  have h_f : a ≫ toCutPair i ≫ b = f := by
    apply PairMap.ext
    apply TopCat.ext
    intro z
    change f.map (e.val.symm (e.val z)) = f.map z
    rw [Homeomorph.symm_apply_apply]
  have h_half (right : Bool) : a ≫ halfToCutPair i right ≫ b = halfMap e i f hf right :=
    PairMap.ext _ _ rfl
  have h : H.map (toCutPair i) = H.map (halfToCutPair i false) + H.map (halfToCutPair i true) := by
    have h := charted_sum.{u} i (n + 2)
    have hk : ((n + 2 : ℕ) : ℤ) = (n + 2 : ℤ) := by norm_num
    rw [hk] at h
    exact h
  have hsum := congrArg (fun m ↦ H.map a ≫ m ≫ H.map b) h
  simp only [Preadditive.add_comp, Preadditive.comp_add, ← H.map_comp, h_f, h_half] at hsum
  exact ConcreteCategory.congr_hom hsum x

end KTheoryFoundations.BisectedDiskHomology
