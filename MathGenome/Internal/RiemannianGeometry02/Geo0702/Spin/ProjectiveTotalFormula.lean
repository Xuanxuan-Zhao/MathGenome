import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.ProjectiveTotalFormula
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveGridOperator
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComparison
import Mathlib.Algebra.Category.ModuleCat.Products

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂ ComplexShape
open P202Specs.CupProduct (H NaturalCohomologyRing hPullback cocycleValue)
open P202Specs.SmallChainHomology (OpenCover)
open P202Specs.CohomologyPairs (ordinaryCochains)
open Specs.Geo0702.Spin.ProjectiveGridOperator
open Specs.Geo0702.Spin.ProjectiveFormula (Coefficient term formula)
open Geo0702.TotalComparison.Spec (Total totalMap degreeRaise)
open Geo0702.CoverComplex.Spec (AbsolutePair C)
open Geo0702.CoverComparison.Spec (Relative emptyToAbsolute)
open private ordinaryClassIso compareCycles compareCycles_value compareCycles_class absoluteCycle_value
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComparison

namespace Geo0702.Spin.ProjectiveTotalFormula

universe u z w
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

set_option allowUnsafeReducibility true in
attribute [local reducible] Geo0702.CoverComplex.Spec.total ModuleCat.uliftFunctor
  ComplexShape.embeddingUp'Add

private abbrev M := ModuleCat.{w} F₂
private abbrev CC := CochainComplex M.{w} ℕ
private abbrev rise (j : ℕ) : (up ℕ).Embedding (up ℕ) := embeddingUp'Add (1 : ℕ) j
private abbrev diag (K : CoverGrid.{w}) (p q n : ℕ) (h : p+q=n) :=
  K.ιTotal (up ℕ) p q n h

/-- Reindex a total-degree summand by raising its vertical coordinate. -/
private def raiseDiagonal (K : CoverGrid.{w}) (j n : ℕ) :
    (Total K).X n ⟶ (Total (shift j K)).X (n+j) :=
  K.totalDesc (c₁₂ := up ℕ) fun p q h =>
    ((K.X p).extendXIso (rise j) (i := q) (i' := q+j) rfl).inv ≫
      diag (shift j K) p (q+j) (n+j) (by change p+q=n at h; omega)

private lemma raiseDiagonal_on (K : CoverGrid.{w}) (j p q n : ℕ) (h : p+q=n) :
    diag K p q n h ≫ raiseDiagonal K j n =
      ((K.X p).extendXIso (rise j) (i := q) (i' := q+j) rfl).inv ≫
        diag (shift j K) p (q+j) (n+j) (by omega) :=
  K.ι_totalDesc _ p q h

private lemma raiseDiagonal_comm (K : CoverGrid.{w}) (j n : ℕ) :
    raiseDiagonal K j n ≫ (Total (shift j K)).d (n+j) (n+1+j) =
    (Total K).d n (n+1) ≫ raiseDiagonal K j (n+1) := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  change p+q=n at h
  have e : n+1+j = n+j+1 := by omega
  have d :
      diag (shift j K) p (q+j) (n+j) (by omega) ≫
        (Total (shift j K)).d (n+j) (n+1+j) =
      ((shift j K).d p (p+1)).f (q+j) ≫
        diag (shift j K) (p+1) (q+j) (n+1+j) (by omega) +
      ((-1 : ℤˣ)^p) •
        (((shift j K).X p).d (q+j) (q+1+j) ≫
          diag (shift j K) p (q+1+j) (n+1+j) (by omega)) := by
    have hd (a b : ℕ) (ha : a = q+j+1) (hb : b = n+j+1) :
        diag (shift j K) p (q+j) (n+j) (by omega) ≫ (Total (shift j K)).d (n+j) b =
        ((shift j K).d p (p+1)).f (q+j) ≫
          diag (shift j K) (p+1) (q+j) b (by omega) +
        ((-1 : ℤˣ)^p) •
          (((shift j K).X p).d (q+j) a ≫ diag (shift j K) p a b (by omega)) := by
      subst a
      subst b
      exact Geo0702.CoverComplex.total_d_on_summand p (q+j) (n+j) (by omega)
    exact hd _ _ (by omega) e
  rw [← Category.assoc, raiseDiagonal_on, Category.assoc, d,
    ← Category.assoc, Geo0702.CoverComplex.total_d_on_summand p q n h]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_units_smul, Linear.units_smul_comp,
    Category.assoc, raiseDiagonal_on]
  change _ ≫ (extendMap (K.d p (p+1)) (rise j)).f (q+j) ≫ _ + _ = _
  rw [extendMap_f _ _ (show (rise j).f q = q+j from rfl)]
  have dv : ((shift j K).X p).d (q+j) (q+1+j) =
      ((K.X p).extendXIso (rise j) (i := q) (i' := q+j) rfl).hom ≫
        (K.X p).d q (q+1) ≫ ((K.X p).extendXIso (rise j) (i := q+1)
          (i' := q+1+j) rfl).inv :=
    (K.X p).extend_d_eq (rise j) rfl rfl
  rw [dv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

private def reindexTotal (K : CoverGrid.{w}) (j : ℕ) :
    (degreeRaise j).obj (Total K) ⟶ Total (shift j K) :=
  Geo0702.Spin.ProjectiveGridOperator.ofShiftedComponents j (raiseDiagonal K j)
    (raiseDiagonal_comm K j)

private lemma reindexTotal_on (K : CoverGrid.{w}) (j p q n : ℕ) (h : p+q=n) :
    diag K p q n h ≫ ((Total K).extendXIso (rise j) (i := n) (i' := n+j) rfl).inv ≫
      (reindexTotal K j).f (n+j) =
    ((K.X p).extendXIso (rise j) (i := q) (i' := q+j) rfl).inv ≫
      diag (shift j K) p (q+j) (n+j) (by omega) := by
  rw [reindexTotal, Geo0702.Spin.ProjectiveGridOperator.ofShiftedComponents_f,
    Iso.inv_hom_id_assoc, raiseDiagonal_on]

private def lowerDiagonal (K : CoverGrid.{w}) (j n : ℕ) :
    (Total (shift j K)).X (n+j) ⟶ (Total K).X n :=
  (shift j K).totalDesc (c₁₂ := up ℕ) fun p q h =>
    if hj : j ≤ q then
      ((K.X p).extendXIso (rise j) (i := q-j) (Nat.sub_add_cancel hj)).hom ≫
        diag K p (q-j) n (by change p+q=n+j at h; omega)
    else 0

private lemma lowerDiagonal_on (K : CoverGrid.{w}) (j p q n : ℕ) (h : p+q=n) :
    diag (shift j K) p (q+j) (n+j) (by omega) ≫ lowerDiagonal K j n =
    ((K.X p).extendXIso (rise j) (i := q) (i' := q+j) rfl).hom ≫ diag K p q n h := by
  rw [lowerDiagonal, ι_totalDesc, dite_eq_left (by omega)]
  have aux (t : ℕ) (ht : t+j=q+j) :
      ((K.X p).extendXIso (rise j) (i := t) ht).hom ≫ diag K p t n (by omega) =
      ((K.X p).extendXIso (rise j) (i := q) (i' := q+j) rfl).hom ≫ diag K p q n h := by
    obtain rfl : t = q := Nat.add_right_cancel ht
    rfl
  exact aux _ _

private lemma shiftCellZero (K : CoverGrid.{w}) (p q j : ℕ) (h : q<j) :
    IsZero (((shift j K).X p).X q) :=
  (K.X p).isZero_extend_X (rise j) q (fun i hi => by change i+j=q at hi; omega)

private lemma raiseDiagonal_isIso (K : CoverGrid.{w}) (j n : ℕ) :
    IsIso (raiseDiagonal K j n) := by
  refine ⟨⟨lowerDiagonal K j n, ?_, ?_⟩⟩
  · apply HomologicalComplex₂.total.hom_ext
    intro p q h
    change p+q=n at h
    rw [← Category.assoc, raiseDiagonal_on, Category.assoc, lowerDiagonal_on K j p q n h,
      Iso.inv_hom_id_assoc, Category.comp_id]
  · apply HomologicalComplex₂.total.hom_ext
    intro p q h
    change p+q=n+j at h
    by_cases hq : j ≤ q
    · obtain ⟨q', rfl⟩ : ∃ q', q = q'+j := ⟨q-j, (Nat.sub_add_cancel hq).symm⟩
      have h' : p+q'=n := by omega
      rw [← Category.assoc, lowerDiagonal_on K j p q' n h', Category.assoc,
        raiseDiagonal_on, Iso.hom_inv_id_assoc, Category.comp_id]
    · exact (shiftCellZero K p q j (by omega)).eq_of_src _ _

private instance reindexTotal_isIso (K : CoverGrid.{w}) (j : ℕ) :
    IsIso (reindexTotal K j) := by
  suffices ∀ n, IsIso ((reindexTotal K j).f n) from by
    exact HomologicalComplex.Hom.isIso_of_components _
  intro n
  by_cases h : j ≤ n
  · obtain ⟨q, rfl⟩ : ∃ q, n = q+j := ⟨n-j, (Nat.sub_add_cancel h).symm⟩
    rw [reindexTotal, Geo0702.Spin.ProjectiveGridOperator.ofShiftedComponents_f]
    have := raiseDiagonal_isIso K j q
    infer_instance
  · have hs := (Total K).isZero_extend_X (rise j) n (fun i hi => by
      change i+j=n at hi; omega)
    have ht : IsZero ((Total (shift j K)).X n) := by
      apply (IsZero.iff_id_eq_zero _).2
      apply HomologicalComplex₂.total.hom_ext
      intro p q hp
      change p+q=n at hp
      exact (shiftCellZero K p q j (by omega)).eq_of_src _ _
    exact IsZero.isIso hs ht _

private abbrev gridOfCoordinates {X : TopCat.{u}} {α : Type z} [LinearOrder α]
    {U : OpenCover X α} {K : CoverGrid.{max u z}} (e : Coordinates U K) :
    Geo0702.Augmentation.Spec.CoverGrid (P := AbsolutePair X) U F₂ :=
  ⟨K, e.cell, e.horizontal, e.vertical⟩

section Ordinary
variable {X : TopCat.{u}} {α : Type z} [LinearOrder α]
  {U : OpenCover X α} {K : CoverGrid.{max u z}} {e : Coordinates U K}

private def emptyIso (X : TopCat.{u}) :=
  letI := Geo0702.CoverComparison.absoluteBridge F₂ X
  asIso (emptyToAbsolute F₂ X)

/-- Ordinary singular cohomology compared through the empty pair and small cochains. -/
private def classEquiv (B : Relative (gridOfCoordinates e)) (n : ℕ) :
    H F₂ X n ≃+ (Total K).homology n :=
  (ULift.moduleEquiv (R := F₂)).symm.toAddEquiv.trans
    (ordinaryClassIso (gridOfCoordinates e) B (emptyIso X) n).toLinearEquiv.toAddEquiv

private def totalCycle (B : Relative (gridOfCoordinates e)) (n : ℕ) (a : Cycle X n) :
    (Total K).cycles n :=
  compareCycles (gridOfCoordinates e) B n
    (ULift.up (cyclesMap (emptyIso X).inv (n : ℤ) a))

private lemma totalCycle_class (B : Relative (gridOfCoordinates e)) (n : ℕ) (a : Cycle X n) :
    (Total K).homologyπ n (totalCycle B n a) =
      classEquiv B n ((ordinaryCochains F₂ F₂ X).homologyπ (n : ℤ) a) := by
  unfold totalCycle classEquiv
  erw [compareCycles_class (gridOfCoordinates e) B n]
  have ha := congrArg (fun f => f a) (homologyπ_naturality (i := (n : ℤ)) (emptyIso X).inv)
  change _ = ((Geo0702.CoverComparison.Spec.singularIso B (n : ℤ)).hom ≫
    ((Total K).extendHomologyIso embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom)
      (ULift.up (homologyMap (emptyIso X).inv (n : ℤ)
        ((ordinaryCochains F₂ F₂ X).homologyπ (n : ℤ) a)))
  erw [show homologyMap (emptyIso X).inv (n : ℤ)
      ((ordinaryCochains F₂ F₂ X).homologyπ (n : ℤ) a) = _ from ha]
  rfl

private lemma totalCycle_value (B : Relative (gridOfCoordinates e)) (n : ℕ) (a : Cycle X n) :
    ∃ d : C F₂ (AbsolutePair X) U 0 n,
      (∀ t s, (d t).val s = cocycleValue F₂ X n a (Finsupp.single s.val 1)) ∧
      (Total K).iCycles n (totalCycle B n a) =
        ((e.cell 0 n).inv ≫ diag K 0 n n (Nat.zero_add n)) d := by
  unfold totalCycle
  erw [compareCycles_value (gridOfCoordinates e) B n]
  obtain ⟨d, hd, he⟩ := B.values n (ULift.up
    ((P202Specs.CohomologyPairs.relativeCochains F₂ F₂ (AbsolutePair X)).iCycles (n : ℤ)
      (cyclesMap (emptyIso X).inv (n : ℤ) a)))
  refine ⟨d, ?_, he⟩
  intro t s
  rw [hd]
  exact absoluteCycle_value.{0,z,u} (emptyIso X) rfl n a s.val

end Ordinary

private lemma homology_reindex_on_cycle (K : CoverGrid.{w}) (j q : ℕ)
    (a : (Total K).cycles q) :
    (Total (shift j K)).homologyπ (q+j)
      (cyclesMap (reindexTotal K j) (q+j)
        (((Total K).extendCyclesIso (rise j) (j := q) (j' := q+j) rfl).inv a)) =
    (((Total K).extendHomologyIso (rise j) (j := q) (j' := q+j) rfl).inv ≫
      homologyMap (reindexTotal K j) (q+j)) ((Total K).homologyπ q a) := by
  have h := congrArg (fun f => f a) (homologyπ_extendHomologyIso_inv (Total K)
    (rise j) (j := q) (j' := q+j) rfl)
  simp only [ModuleCat.comp_apply] at h ⊢
  rw [show ((Total K).extendHomologyIso (rise j) (j := q) (j' := q+j) rfl).inv
      ((Total K).homologyπ q a) = _ from h]
  exact (congrArg (fun f => f (((Total K).extendCyclesIso (rise j) (j := q) (j' := q+j) rfl).inv a))
    (homologyπ_naturality (i := q+j) (reindexTotal K j))).symm

section Modeled
variable {X Y : TopCat.{u}} {α : Type z} [LinearOrder α]
  {f : X ⟶ Y} {U : OpenCover Y α} {K L : CoverGrid.{max u z}}
  {eY : Coordinates U K} {eX : Coordinates (inverseImageCover f U) L}

/-- The column-zero representatives turn the modeled cell map into the singular cup. -/
private lemma component_on_classes
    (BY : Relative (gridOfCoordinates eY)) (BX : Relative (gridOfCoordinates eX))
    (μ : NaturalCohomologyRing.{0,u} F₂) (q j : ℕ) (b : Cycle X j)
    (g : shift j K ⟶ L) (hg : ComponentModel eY eX j b g) (a : H F₂ Y q) :
    (((Total K).extendHomologyIso (rise j) (j := q) (j' := q+j) rfl).inv ≫
      homologyMap (reindexTotal K j) (q+j) ≫ homologyMap (totalMap g) (q+j))
        (classEquiv BY q a) =
    classEquiv BX (q+j) ((μ.ring X).product q j (hPullback F₂ f q a)
      ((ordinaryCochains F₂ F₂ X).homologyπ (j : ℤ) b)) := by
  obtain ⟨a', rfl⟩ := class_surjective Y q a
  obtain ⟨c, hcv, hc⟩ :=
    Geo0702.Spin.ProjectiveGridOperator.cochainComponent_represents f μ q j a' b
  obtain ⟨d, hd, hdy⟩ := totalCycle_value BY q a'
  obtain ⟨v, hv, hvx⟩ := totalCycle_value BX (q+j) c
  let a₀ := totalCycle BY q a'
  let a₁ := ((Total K).extendCyclesIso (rise j) (j := q) (j' := q+j) rfl).inv a₀
  let a₂ := cyclesMap (reindexTotal K j) (q+j) a₁
  have heq : cyclesMap (totalMap g) (q+j) a₂ = totalCycle BX (q+j) c := by
    apply (ModuleCat.mono_iff_injective ((Total L).iCycles (q+j))).mp inferInstance
    have ha₂ : (Total (shift j K)).iCycles (q+j) a₂ =
        (((eY.cell 0 q).inv ≫ ((K.X 0).extendXIso (rise j) (i := q) (i' := q+j) rfl).inv) ≫
          diag (shift j K) 0 (q+j) (q+j) (Nat.zero_add _)) d := by
      have m :
          ((Total K).extendCyclesIso (rise j) (j := q) (j' := q+j) rfl).inv ≫
          cyclesMap (reindexTotal K j) (q+j) ≫ (Total (shift j K)).iCycles (q+j) =
          (Total K).iCycles q ≫ ((Total K).extendXIso (rise j) (i := q) (i' := q+j) rfl).inv ≫
          (reindexTotal K j).f (q+j) := by
        rw [cyclesMap_i, ← Category.assoc]
        erw [extendCyclesIso_inv_iCycles, Category.assoc]
      have ma := congrArg (fun F => F a₀) m
      simp only [ModuleCat.comp_apply] at ma
      change (Total (shift j K)).iCycles (q+j) a₂ = _ at ma
      rw [ma]
      rw [show (Total K).iCycles q a₀ = _ from hdy]
      have mr := congrArg (fun F => F ((eY.cell 0 q).inv d))
        (reindexTotal_on K j 0 q q (Nat.zero_add q))
      exact mr
    have mg := congrArg (fun F => F a₂) (cyclesMap_i (totalMap g) (q+j))
    rw [show (Total L).iCycles (q+j) (cyclesMap (totalMap g) (q+j) a₂) = _ from mg]
    rw [ModuleCat.comp_apply, ha₂, hvx]
    let z := ((eY.cell 0 q).inv ≫ ((K.X 0).extendXIso (rise j) (i := q) (i' := q+j) rfl).inv ≫
      (g.f 0).f (q+j) ≫ (eX.cell 0 (q+j)).hom) d
    have hz : z = v := by
      funext t
      apply Subtype.ext
      funext s
      rw [show (z t).val s = _ from hg.2 0 q d t s, hd, hv, hcv]
      change _ = P202Specs.CupProduct.cup F₂ X q j
        (P202Specs.CupProduct.pullback F₂ f q (cocycleValue F₂ Y q a'))
        (cocycleValue F₂ X j b) (Finsupp.single s.val 1)
      rw [P202.CupProduct.cup_single, one_mul]
      congr 1
      change _ = cocycleValue F₂ Y q a'
        (((P202Specs.SingularChains.chainMap F₂ F₂ f).f q).hom _)
      rw [P202.SingularChains.chainMap_single]
      rfl
    rw [← hz]
    have hm := HomologicalComplex₂.ιTotal_map (shift j K) L g (up ℕ) 0 (q+j) (q+j) (Nat.zero_add _)
    erw [show (totalMap g).f (q+j)
      (diag (shift j K) 0 (q+j) (q+j) (Nat.zero_add _)
        (((K.X 0).extendXIso (rise j) (i := q) (i' := q+j) rfl).inv ((eY.cell 0 q).inv d))) = _ from
      congrArg (fun F => F (((K.X 0).extendXIso (rise j) (i := q) (i' := q+j) rfl).inv
        ((eY.cell 0 q).inv d))) hm]
    let t := (g.f 0).f (q+j)
      (((K.X 0).extendXIso (rise j) (i := q) (i' := q+j) rfl).inv ((eY.cell 0 q).inv d))
    change diag L 0 (q+j) (q+j) (Nat.zero_add _) t =
      diag L 0 (q+j) (q+j) (Nat.zero_add _) ((eX.cell 0 (q+j)).inv ((eX.cell 0 (q+j)).hom t))
    exact congrArg (diag L 0 (q+j) (q+j) (Nat.zero_add _))
      (congrArg (fun F => F t) (eX.cell 0 (q+j)).hom_inv_id).symm
  rw [← totalCycle_class BY, ← hc, ← totalCycle_class BX]

  change homologyMap (totalMap g) (q+j)
    ((((Total K).extendHomologyIso (rise j) (j := q) (j' := q+j) rfl).inv ≫
      homologyMap (reindexTotal K j) (q+j)) ((Total K).homologyπ q a₀)) = _
  rw [← homology_reindex_on_cycle]
  exact (congrArg (fun F => F a₂) (homologyπ_naturality (i := q+j) (totalMap g))).trans
    (congrArg ((Total L).homologyπ (q+j)) heq)

end Modeled


private abbrev totalFunctor : CoverGrid.{w} ⥤ CC.{w} :=
  HomologicalComplex₂.totalFunctor M.{w} (c₁ := up ℕ) (c₂ := up ℕ) (up ℕ)

private instance : (totalFunctor.{w}).Additive where
  map_add {K L f g} := by
    ext n : 1
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    change diag K p q n h ≫ (totalMap (f + g)).f n =
      diag K p q n h ≫ ((totalMap f).f n + (totalMap g).f n)
    simp only [Preadditive.comp_add, ιTotal_map, HomologicalComplex.add_f_apply,
      Preadditive.add_comp]

private abbrev totalHomology (n : ℕ) : CoverGrid.{w} ⥤ M.{w} :=
  totalFunctor ⋙ homologyFunctor M.{w} (up ℕ) n

private def productEquiv {r : ℕ} (A : Fin r → CoverGrid.{w}) (k : ℕ) :
    (Total (∏ᶜ A)).homology k ≃+ ∀ j, (Total (A j)).homology k :=
  ((PreservesProduct.iso (totalHomology k) A) ≪≫
    ModuleCat.piIsoPi (fun j => (Total (A j)).homology k)).toLinearEquiv.toAddEquiv

private lemma productEquiv_apply {r : ℕ} (A : Fin r → CoverGrid.{w}) (k : ℕ)
    (a : (Total (∏ᶜ A)).homology k) (j : Fin r) :
    productEquiv A k a j = homologyMap (totalMap (Pi.π A j)) k a := by
  change (((PreservesProduct.iso (totalHomology k) A).hom ≫
      (ModuleCat.piIsoPi (fun j => (Total (A j)).homology k)).hom) a) j = _
  have h := (ModuleCat.piIsoPi_hom_ker_subtype (fun j => (Total (A j)).homology k) j)
  have h' := piComparison_comp_π (totalHomology k) A j
  exact congrArg (fun F => F a) (show
    (PreservesProduct.iso (totalHomology k) A).hom ≫
      (ModuleCat.piIsoPi (fun j => (Total (A j)).homology k)).hom ≫
      ModuleCat.ofHom (LinearMap.proj j) = (totalHomology k).map (Pi.π A j) by
      rw [h, PreservesProduct.iso_hom]
      exact h')

section Assembly
variable {X Y : TopCat.{u}} {α : Type z} [LinearOrder α]
  {f : X ⟶ Y} {U : OpenCover Y α} {K L : CoverGrid.{max u z}}
  {eY : Coordinates U K} {eX : Coordinates (inverseImageCover f U) L}

private def coefficientCast (Y : TopCat.{u}) (k j : ℕ) (h : j ≤ k) :
    Coefficient Y k j ≃ H F₂ Y (k-j) :=
  Equiv.cast (congrArg (fun n : ℤ => (Geo0702.Cohomology.Spec.Absolute F₂ Y n : Type u))
    (by omega))

private def shiftedClassEquiv (BY : Relative (gridOfCoordinates eY)) (k j : ℕ) :
    Coefficient Y k j ≃ (Total (shift j K)).homology k :=
  if h : j ≤ k then
    (coefficientCast Y k j h).trans ((classEquiv BY (k-j)).toEquiv.trans
      ((((Total K).extendHomologyIso (rise j) (j := k-j) (Nat.sub_add_cancel h)).symm ≪≫
        HomologicalComplex.homologyMapIso (asIso (reindexTotal K j)) k).toLinearEquiv.toEquiv))
  else
    letI := ModuleCat.subsingleton_of_isZero
      ((Geo0702.Cohomology.negativeDegrees F₂).1 Y ((k : ℤ)-j) (by omega)).2
    letI := ModuleCat.subsingleton_of_isZero
      ((HomologicalComplex.homologyMapIso (asIso (reindexTotal K j)) k).isZero_iff.mp
        ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1
          (Geo0702.TotalComparison.degreeRaiseExactBelow (Total K) j k (by omega))))
    { toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }

private lemma shiftedClassEquiv_add (BY : Relative (gridOfCoordinates eY)) (q j : ℕ)
    (a : Coefficient Y (q+j) j) :
    shiftedClassEquiv BY (q+j) j a =
      (((Total K).extendHomologyIso (rise j) (j := q) (j' := q+j) rfl).inv ≫
        homologyMap (reindexTotal K j) (q+j))
      (classEquiv BY q ((coefficientCast Y (q+j) j (by omega) a) |> cast
        (congrArg (H F₂ Y) (Nat.add_sub_cancel q j)))) := by
  unfold shiftedClassEquiv
  rw [dite_eq_left (by omega)]
  let a' := coefficientCast Y (q+j) j (by omega) a
  have aux (n : ℕ) (h : n = q) (t : H F₂ Y n) :
      (((Total K).extendHomologyIso (rise j) (j := n) (by change n+j=q+j; omega)).inv ≫
        homologyMap (reindexTotal K j) (q+j)) (classEquiv BY n t) =
      (((Total K).extendHomologyIso (rise j) (j := q) (j' := q+j) rfl).inv ≫
        homologyMap (reindexTotal K j) (q+j)) (classEquiv BY q (cast (congrArg (H F₂ Y) h) t)) := by
    subst n
    rfl
  exact aux _ (Nat.add_sub_cancel q j) a'

private lemma term_add (μ : NaturalCohomologyRing.{0,u} F₂) (x : H F₂ X 1) (q j : ℕ)
    (a : Coefficient Y (q+j) j) :
    term f μ x (q+j) j a =
      (μ.ring X).product q j (hPullback F₂ f q (cast (congrArg (H F₂ Y)
        (Nat.add_sub_cancel q j)) (coefficientCast Y (q+j) j (by omega) a)))
        (P202Specs.RealProjectiveRing.cupPower (μ.ring X) x j) := by
  unfold term
  rw [dite_eq_left (by omega)]
  let a' := coefficientCast Y (q+j) j (by omega) a
  change cast _ ((μ.ring X).product _ j (hPullback F₂ f _ a') _) = _
  have aux (n : ℕ) (h : n = q) (t : H F₂ Y n) :
      cast (congrArg (H F₂ X) (show n+j=q+j by omega))
        ((μ.ring X).product n j (hPullback F₂ f n t)
          (P202Specs.RealProjectiveRing.cupPower (μ.ring X) x j)) =
      (μ.ring X).product q j (hPullback F₂ f q (cast (congrArg (H F₂ Y) h) t))
        (P202Specs.RealProjectiveRing.cupPower (μ.ring X) x j) := by
    subst n
    rfl
  exact aux _ (Nat.add_sub_cancel q j) a'

private lemma shiftedComponent_formula
    (BY : Relative (gridOfCoordinates eY)) (BX : Relative (gridOfCoordinates eX))
    (μ : NaturalCohomologyRing.{0,u} F₂) (x : H F₂ X 1) (j : ℕ) (b : Cycle X j)
    (hb : (ordinaryCochains F₂ F₂ X).homologyπ (j : ℤ) b =
      P202Specs.RealProjectiveRing.cupPower (μ.ring X) x j)
    (g : shift j K ⟶ L) (hg : ComponentModel eY eX j b g) (k : ℕ)
    (a : Coefficient Y k j) :
    homologyMap (totalMap g) k (shiftedClassEquiv BY k j a) =
      classEquiv BX k (term f μ x k j a) := by
  by_cases h : j ≤ k
  · obtain ⟨q, rfl⟩ : ∃ q, k = q+j := ⟨k-j, (Nat.sub_add_cancel h).symm⟩
    rw [shiftedClassEquiv_add, term_add, ← hb]
    exact component_on_classes BY BX μ q j b g hg _
  · simp [shiftedClassEquiv, term, h]

/-- The cohomology isomorphism of the total grid acts by the prescribed
finite sum of pullbacks times the actual cup powers. -/
theorem formulaOfTotalQuasiIso :
    Specs.Geo0702.Spin.ProjectiveTotalFormula.formulaOfTotalQuasiIso_type.{u,z} := by
  intro X Y α _ f U K L eY eX μ x r g hg hq k
  obtain ⟨b, hb, gs, hgs, rfl⟩ := hg
  obtain ⟨BY⟩ := Geo0702.CoverComparison.relativeComparison F₂ (P := AbsolutePair Y)
    U (gridOfCoordinates eY)
  obtain ⟨BX⟩ := Geo0702.CoverComparison.relativeComparison F₂ (P := AbsolutePair X)
    (inverseImageCover f U) (gridOfCoordinates eX)
  let A : Fin r → CoverGrid.{max u z} := fun j => shift j.val K
  let E := (Equiv.piCongrRight fun j : Fin r => shiftedClassEquiv BY k j.val).trans
    (productEquiv A k).symm.toEquiv
  let G : shiftSum K r ⟶ L := ∑ j : Fin r, Pi.π A j ≫ gs j
  have : IsIso (homologyMap (totalMap G) k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1 (hq.quasiIsoAt k)
  let F := (E.trans (asIso (homologyMap (totalMap G) k)).toLinearEquiv.toEquiv).trans
    (classEquiv BX k).symm.toEquiv
  suffices (F : _ → _) = formula f μ x r k by rw [← this]; exact F.bijective
  funext a
  apply (classEquiv BX k).injective
  change classEquiv BX k ((classEquiv BX k).symm
    (homologyMap (totalMap G) k (E a))) = classEquiv BX k (formula f μ x r k a)
  rw [AddEquiv.apply_symm_apply, formula, map_sum]
  have he (j : Fin r) :
      homologyMap (totalMap (Pi.π A j)) k (E a) = shiftedClassEquiv BY k j.val (a j) := by
    rw [← productEquiv_apply]
    exact congrFun ((productEquiv A k).apply_symm_apply _) j
  change (totalHomology k).map G (E a) = _
  unfold G
  rw [(totalHomology k).map_sum]
  change (∑ j : Fin r, (totalHomology k).map (Pi.π A j ≫ gs j)).hom (E a) = _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Functor.map_comp]
  change homologyMap (totalMap (gs j)) k (homologyMap (totalMap (Pi.π A j)) k (E a)) = _
  rw [he]
  exact shiftedComponent_formula BY BX μ x _ (b j) (hb j) (gs j) (hgs j) k (a j)

end Assembly

end Geo0702.Spin.ProjectiveTotalFormula
