import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalSeparatedness
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ReducedSchemeProducts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DiagonalCriteria
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.ClassicalPrevarieties
open Specs.SchemeFoundations.ClassicalComparisonMorphisms
open Specs.SchemeFoundations.ReducedSchemeProducts
open Specs.SchemeFoundations.ClassicalSeparatedness

noncomputable section

namespace SchemeFoundations.ClassicalSeparatedness

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]

abbrev diagonalSet := @Specs.SchemeFoundations.ClassicalSeparatedness.diagonalSet
abbrev IsVariety := @Specs.SchemeFoundations.ClassicalSeparatedness.IsVariety

private def prevarietyToTop (k : Type u) [Field k] [IsAlgClosed k] :
    Prevariety k ⥤ TopCat.{u} where
  obj P := P.space
  map f := f.val

theorem diagonalSet_eq_range : DiagonalSetEqRange.{u} := by
  intro k _ _ P A
  let c := BinaryFan.mk (𝟙 P) (𝟙 P)
  let d := A.isLimit.lift c
  have hdf : d ≫ A.fst = 𝟙 P := A.isLimit.fac c ⟨WalkingPair.left⟩
  have hds : d ≫ A.snd = 𝟙 P := A.isLimit.fac c ⟨WalkingPair.right⟩
  have h₁ (x : P.space) : A.fst.val (d.val x) = x :=
    congrArg (fun f : P ⟶ P => f.val x) hdf
  have h₂ (x : P.space) : A.snd.val (d.val x) = x :=
    congrArg (fun f : P ⟶ P => f.val x) hds
  ext z
  change A.fst.val z = A.snd.val z ↔ ∃ x, d.val x = z
  constructor
  · intro hz
    use A.fst.val z
    exact A.points.1 (Prod.ext (h₁ _) ((h₂ _).trans hz))
  · rintro ⟨x, rfl⟩
    exact (h₁ x).trans (h₂ x).symm

/-- The product isomorphism induced by an isomorphism of prevarieties preserves diagonals. -/
private theorem diagonal_closed_congr {P Q : Prevariety k} (e : P ≅ Q)
    (A : AlgebraicProduct P P) (B : AlgebraicProduct Q Q) :
    IsClosed (diagonalSet A) ↔ IsClosed (diagonalSet B) := by
  let c := BinaryFan.mk A.fst A.snd
  let d := BinaryFan.mk (A.fst ≫ e.hom) A.snd
  let H := BinaryFan.isLimitCompRightIso d e.hom (BinaryFan.isLimitCompLeftIso c e.hom A.isLimit)
  let i : A.obj ≅ B.obj := H.conePointUniqueUpToIso B.isLimit
  let h : A.obj.space ≃ₜ B.obj.space := TopCat.homeoOfIso ((prevarietyToTop k).mapIso i)
  let j : P.space ≃ₜ Q.space := TopCat.homeoOfIso ((prevarietyToTop k).mapIso e)
  have h₁ (x : A.obj.space) : B.fst.val (h x) = j (A.fst.val x) :=
    congrArg (fun f : A.obj ⟶ Q => f.val x)
      (H.conePointUniqueUpToIso_hom_comp B.isLimit ⟨WalkingPair.left⟩)
  have h₂ (x : A.obj.space) : B.snd.val (h x) = j (A.snd.val x) :=
    congrArg (fun f : A.obj ⟶ Q => f.val x)
      (H.conePointUniqueUpToIso_hom_comp B.isLimit ⟨WalkingPair.right⟩)
  have hp : h ⁻¹' diagonalSet B = diagonalSet A := by
    ext x
    change B.fst.val (h x) = B.snd.val (h x) ↔ A.fst.val x = A.snd.val x
    rw [h₁, h₂, j.injective.eq_iff]
  rw [← hp, h.isClosed_preimage]

theorem isVariety_iff_isClosed_diagonal : IsVarietyIffClosed.{u} := by
  intro k _ _ P A
  refine ⟨?_, fun h => ⟨A, h⟩⟩
  rintro ⟨B, hB⟩
  exact (diagonal_closed_congr (Iso.refl P) B A).mp hB

private theorem isVariety_of_iso {P Q : Prevariety k} (e : P ≅ Q) :
    IsVariety P → IsVariety Q := by
  rintro ⟨A, hA⟩
  obtain ⟨B⟩ := ReducedSchemeProducts.classical_products k Q Q
  exact ⟨B, (diagonal_closed_congr e A B).mp hA⟩

omit [IsAlgClosed k] in
/-- A locally closed subset is closed if its trace on the closed-point subspace is closed. -/
private theorem isClosed_iff_closedPoints {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    (ht : LocallyOfFiniteType p) (D : Set Y) (hD : IsLocallyClosed D) :
    IsClosed ((Subtype.val : closedPoints Y → Y) ⁻¹' D) ↔ IsClosed D := by
  refine ⟨?_, fun h => h.preimage continuous_subtype_val⟩
  intro h
  have hclosure := FiniteTypeClosedPoints.closure_locally_closed_points k Y p ht D hD
  have htrace : (Subtype.val : closedPoints Y → Y) ''
      ((Subtype.val : closedPoints Y → Y) ⁻¹' D) = D ∩ closedPoints Y := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
  have hdense (y : closedPoints Y) (hy : y.val ∈ closure D) : y.val ∈ D := by
    change y ∈ (Subtype.val : closedPoints Y → Y) ⁻¹' D
    rw [← h.closure_eq, closure_subtype, htrace, hclosure]
    exact hy
  have hboundary : IsClosed (closure D \ D) := by
    simpa only [coborder, compl_compl] using hD.isOpen_coborder.isClosed_compl
  apply (closure_eq_iff_isClosed).mp
  refine Set.Subset.antisymm ?_ subset_closure
  intro x hx
  by_contra hx'
  obtain ⟨y, hy, hyclosed⟩ :=
    FiniteTypeClosedPoints.locally_closed_meets_closed_points k Y p ht _
      hboundary.isLocallyClosed ⟨x, hx, hx'⟩
  exact hy.2 (hdense ⟨y, hyclosed⟩ hy.1)

open private comparisonMap_apply comparedPointsBijective presheafHomeo
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ReducedSchemeProducts
open private regularIsoOfPresheafedIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalSchemeEquivalence

private theorem comparison_closed_diagonal
    (E : ReducedFiniteType k ≌ Prevariety k)
    (α : ∀ X, (E.functor.obj X).space.toPresheafedSpace ≅ closedSpace X)
    (hm : ∀ ⦃X Y⦄ (f : X ⟶ Y),
      IsComparisonMap ⟨E.functor.obj X, α X⟩ ⟨E.functor.obj Y, α Y⟩ f (E.functor.map f))
    (X : ReducedFiniteType k) :
    IsVariety (E.functor.obj X) ↔ IsSeparated X.obj.hom := by
  let h := ReducedSchemeProducts.scheme_product_reduced_finite k X X
  let Z := productObject X X h
  let p := productFst X X h
  let q := productSnd X X h
  obtain ⟨atlas, -, -, ⟨H⟩⟩ := ReducedSchemeProducts.scheme_product_comparison k E α hm X X h
  let A : AlgebraicProduct (E.functor.obj X) (E.functor.obj X) :=
    ⟨E.functor.obj Z, E.functor.map p, E.functor.map q, atlas, H,
      comparedPointsBijective X X h (α X) (α X) (α Z) (E.functor.map p) (E.functor.map q)
        (comparisonMap_apply (hm p)) (comparisonMap_apply (hm q))⟩
  let δ := pullback.diagonal X.obj.hom
  let d : X ⟶ Z :=
    ObjectProperty.homMk (Over.homMk δ (by simp [Z, productObject, productScalar, δ]))
  have hdp : d ≫ p = 𝟙 X := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact pullback.diagonal_fst X.obj.hom
  have hdq : d ≫ q = 𝟙 X := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact pullback.diagonal_snd X.obj.hom
  let c := BinaryFan.mk (𝟙 (E.functor.obj X)) (𝟙 (E.functor.obj X))
  have hcf : A.isLimit.lift c ≫ A.fst = 𝟙 _ := A.isLimit.fac c ⟨WalkingPair.left⟩
  have hcs : A.isLimit.lift c ≫ A.snd = 𝟙 _ := A.isLimit.fac c ⟨WalkingPair.right⟩
  have hd : E.functor.map d = A.isLimit.lift c := by
    apply BinaryFan.IsLimit.hom_ext A.isLimit
    · exact ((E.functor.map_comp d p).symm.trans ((congrArg E.functor.map hdp).trans
        (E.functor.map_id X))).trans hcf.symm
    · exact ((E.functor.map_comp d q).symm.trans ((congrArg E.functor.map hdq).trans
        (E.functor.map_id X))).trans hcs.symm
  let i : (E.functor.obj X).space ≃ₜ closedPoints X.obj.left := presheafHomeo (α X)
  let j : A.obj.space ≃ₜ closedPoints (productScheme X X) := presheafHomeo (α Z)
  let S : Set (closedPoints (productScheme X X)) := Subtype.val ⁻¹' Set.range δ
  have heq : j ⁻¹' S = diagonalSet A := by
    refine (show j ⁻¹' S = Set.range (E.functor.map d).val from ?_).trans
      ((congrArg (fun f : E.functor.obj X ⟶ A.obj => Set.range f.val) hd).trans
        (diagonalSet_eq_range A).symm)
    ext z
    change (∃ x, δ x = (j z).val) ↔ ∃ x, (E.functor.map d).val x = z
    have eval (x : (E.functor.obj X).space) :
        (j ((E.functor.map d).val x)).val = δ (i x).val :=
      comparisonMap_apply (hm d) x
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨hp, -⟩ := hm p
      have hpx : pullback.fst X.obj.hom X.obj.hom (δ x) = x :=
        congrArg (fun f : X.obj.left ⟶ X.obj.left => f x) (pullback.diagonal_fst X.obj.hom)
      have hx_closed : x ∈ closedPoints X.obj.left := by
        have hmem := hp (j z).property
        change pullback.fst X.obj.hom X.obj.hom (j z).val ∈ closedPoints X.obj.left at hmem
        rwa [← hx, hpx] at hmem
      obtain ⟨w, hw⟩ := i.surjective ⟨x, hx_closed⟩
      exact ⟨w, j.injective (Subtype.ext (by rw [eval, hw]; exact hx))⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(i x).val, (eval x).symm⟩
  let : IsImmersion δ := DiagonalCriteria.diagonal_isImmersion X.obj.hom
  exact (isVariety_iff_isClosed_diagonal A).trans
    ((heq ▸ j.isClosed_preimage (s := S)).trans
      ((isClosed_iff_closedPoints (productScalar X X) h.2.1 (Set.range δ)
        δ.isLocallyClosed_range).trans
        (DiagonalCriteria.isSeparated_iff_isClosed_diagonal X.obj.hom).symm))

theorem closed_diagonal_comparison : ClosedDiagonalComparison.{u} := by
  intro k _ _ X A
  obtain ⟨E, α, hm, -⟩ := ClassicalSchemeEquivalence.classical_scheme_equivalence k
  let e := regularIsoOfPresheafedIso (A.identification ≪≫ (α X).symm)
  exact (Iff.intro (isVariety_of_iso e) (isVariety_of_iso e.symm)).trans
    (comparison_closed_diagonal E α hm X)

theorem restricted_equivalence : RestrictedEquivalence.{u} := by
  intro k _ _ E α hm
  let : (varietyProperty k).IsClosedUnderIsomorphisms :=
    ⟨fun e => isVariety_of_iso e⟩
  have h : (varietyProperty k).inverseImage E.functor = separatedProperty k := by
    funext X
    exact propext (comparison_closed_diagonal E α hm X)
  exact ⟨E.congrFullSubcategory h, rfl⟩

theorem classical_variety_equivalence : VarietyEquivalence.{u} := by
  intro k _ _
  obtain ⟨E, α, hm, -⟩ := ClassicalSchemeEquivalence.classical_scheme_equivalence k
  exact ⟨E, α, hm, restricted_equivalence k E α hm⟩

end SchemeFoundations.ClassicalSeparatedness
