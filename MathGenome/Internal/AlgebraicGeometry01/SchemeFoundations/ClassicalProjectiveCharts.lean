import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalProjectiveCharts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalProjectiveSets
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalAffineSets
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.StrongNullstellensatz
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace SchemeFoundations.ClassicalProjectiveCharts

open CategoryTheory CategoryTheory.Limits Opposite Topology TopologicalSpace Set MvPolynomial
open ClassicalProjectiveSets
open ProjectiveDehomogenization (PolynomialRing Coordinates dehomogenize)
open Specs.SchemeFoundations.ClassicalProjectiveCharts
open private le_evalKer_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalProjectiveSets
open private degreeZero_value laurentC_injective from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveDehomogenization

universe u
variable {k : Type u} [Field k] {n : ℕ} {J : ProjectiveIdeal k n}

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev affineModel := @Specs.SchemeFoundations.ClassicalProjectiveCharts.affineModel
abbrev regularPresheaf := @Specs.SchemeFoundations.ClassicalProjectiveCharts.regularPresheaf

theorem chart_cover : ChartCover.{u} := by
  intro k _ n J
  exact ⟨fun i => (isOpen_coordinateOpen i).preimage continuous_subtype_val,
    fun x => exists_mem_coordinateOpen x.val⟩

private def dehom (i : Fin (n + 1)) : PolynomialRing k n →ₐ[k] MvPolynomial (Fin n) k :=
  (renameEquiv k (chartIndex i).symm).toAlgHom.comp (dehomogenize k i)

private theorem affine_mem_iff (i : Fin (n + 1)) (t : Fin n → k) :
    t ∈ (affineModel J i).carrier ↔ chartPoint i (t ∘ (chartIndex i).symm) ∈ zeroLocus J := by
  change (affineIdeal J i) ≤ RingHom.ker (aeval t).toRingHom ↔ _
  rw [affineIdeal, Ideal.map_le_iff_le_comap]
  change Ideal.span (dehomogenize k i '' {H | H ∈ J.toIdeal ∧ ∃ d, H.IsHomogeneous d}) ≤ _ ↔ _
  rw [Ideal.span_le]
  change _ ↔ project (insertOne i (t ∘ (chartIndex i).symm)) _ ∈ zeroLocus J
  rw [mem_zeroLocus_mk]
  have he (H : PolynomialRing k n) :
      aeval t (dehom i H) = eval (insertOne i (t ∘ (chartIndex i).symm)) H := by
    change aeval t (rename (chartIndex i).symm (dehomogenize k i H)) = _
    rw [aeval_rename]
    exact eval_dehomogenize i _ H
  constructor
  · intro h
    apply (le_evalKer_iff J _).2
    intro H d hH hd
    exact (he H).symm ▸ (h ⟨H, ⟨hH, d, hd⟩, rfl⟩)
  · intro h
    rintro q ⟨H, ⟨hH, _⟩, rfl⟩
    exact (he H).trans (h H hH)

private def chartEquiv (J : ProjectiveIdeal k n) (i : Fin (n + 1)) :
    chartDomain J i ≃ (affineModel J i).Points where
  toFun x :=
    let p : coordinateOpen (k := k) i := ⟨x.val.val, x.property⟩
    ⟨chartCoordinates i p ∘ chartIndex i, (affine_mem_iff i _).2 (by
      have h : (chartCoordinates i p ∘ chartIndex i) ∘ (chartIndex i).symm =
          chartCoordinates i p := by
        funext a
        simp [Function.comp_def]
      rw [h, chartPoint_chartCoordinates]
      exact x.val.property)⟩
  invFun t :=
    ⟨⟨chartPoint i (t.val ∘ (chartIndex i).symm), (affine_mem_iff i t.val).1 t.property⟩,
      chartPoint_mem i _⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change chartPoint i ((chartCoordinates i ⟨x.val.val, x.property⟩ ∘ chartIndex i) ∘
      (chartIndex i).symm) = x.val.val
    simpa [Function.comp_assoc] using
      (chartPoint_chartCoordinates (i := i) ⟨x.val.val, x.property⟩)
  right_inv t := by
    apply Subtype.ext
    funext a
    change chartCoordinates i ⟨chartPoint i (t.val ∘ (chartIndex i).symm), _⟩
      (chartIndex i a) = t.val a
    exact (congrFun (chartCoordinates_chartPoint (t.val ∘ (chartIndex i).symm)
      (chartPoint_mem i _)) (chartIndex i a)).trans (by simp)

private theorem eval_dehom_normalize (i : Fin (n + 1)) (p : coordinateOpen (k := k) i)
    (H : PolynomialRing k n) :
    eval (chartCoordinates i p ∘ chartIndex i) (dehom i H) = eval (normalize i p.val) H := by
  change eval (chartCoordinates i p ∘ chartIndex i)
    (rename (chartIndex i).symm (dehomogenize k i H)) = _
  rw [eval_rename]
  have h : (chartCoordinates i p ∘ chartIndex i) ∘ (chartIndex i).symm =
      chartCoordinates i p := by
    funext j
    simp [Function.comp_def]
  rw [h, eval_dehomogenize]
  congr 2
  funext j
  by_cases hj : j = i
  · subst j
    rw [insertOne_self, normalize_at p.property]
  · rw [insertOne_of_ne _ hj]
    rfl

private theorem eval_normalize (i : Fin (n + 1)) (p : Point k n)
    {H : PolynomialRing k n} {d : ℕ} (hH : H.IsHomogeneous d) :
    eval (normalize i p) H = (p.rep i)⁻¹ ^ d * eval p.rep H := by
  have h : normalize i p = (p.rep i)⁻¹ • p.rep := by
    funext j
    exact div_eq_inv_mul _ _
  rw [h, eval_smul hH]

private theorem exists_homogeneous_lift (i : Fin (n + 1)) (q : MvPolynomial (Fin n) k) :
    ∃ (H : PolynomialRing k n) (d : ℕ), H.IsHomogeneous d ∧ dehom i H = q := by
  let r : Coordinates k i := rename (chartIndex i) q
  obtain ⟨H, d, hH, hr⟩ := degreeZero_value k i (ProjectiveDehomogenization.ratios k i r)
  have he := ProjectiveDehomogenization.toLaurentRatios k i r
  rw [hr, ProjectiveDehomogenization.toLaurentHomogeneousFraction k i H d d hH,
    sub_self, LaurentPolynomial.T_zero, mul_one] at he
  have hde : dehomogenize k i H = r := laurentC_injective he
  refine ⟨H, d, hH, ?_⟩
  change (renameEquiv k (chartIndex i).symm) (dehomogenize k i H) = q
  rw [hde]
  exact (renameEquiv k (chartIndex i)).symm_apply_apply q

private theorem chartEquiv_mem_zeroLocus (J K : ProjectiveIdeal k n) (i : Fin (n + 1))
    (x : chartDomain J i) :
    (chartEquiv J i x).val ∈ MvPolynomial.zeroLocus k (affineIdeal K i) ↔
      x.val.val ∈ zeroLocus K := by
  rw [← show (affineModel K i).carrier =
    MvPolynomial.zeroLocus k (affineIdeal K i) from rfl, affine_mem_iff]
  have h : (chartEquiv J i x).val ∘ (chartIndex i).symm =
      chartCoordinates i ⟨x.val.val, x.property⟩ := by
    funext a
    change chartCoordinates i ⟨x.val.val, x.property⟩ (chartIndex i ((chartIndex i).symm a)) = _
    rw [Equiv.apply_symm_apply]
  rw [h, chartPoint_chartCoordinates]

private theorem chartEquiv_continuous (J : ProjectiveIdeal k n) (i : Fin (n + 1)) :
    Continuous (chartEquiv J i) := by
  apply continuous_iff_isClosed.mpr
  intro S hS
  obtain ⟨I, rfl⟩ := (ClassicalAffineSets.AlgebraicSet.isClosed_iff_relativeZeroLocus S).1 hS
  let equations : Set (PolynomialRing k n) :=
    {H | dehom i H ∈ I ∧ ∃ d, H.IsHomogeneous d}
  let K : ProjectiveIdeal k n :=
    ⟨Ideal.span equations, Ideal.homogeneous_span _ _ (fun H h => h.2)⟩
  have hK : IsClosed (zeroLocus K) := (ClassicalProjectiveSets.isClosed_iff _).2 ⟨K, rfl⟩
  have heq : (chartEquiv J i) ⁻¹' (Subtype.val ⁻¹' MvPolynomial.zeroLocus k I) =
      (fun x : chartDomain J i => x.val.val) ⁻¹' zeroLocus K := by
    ext x
    change (chartEquiv J i x).val ∈ MvPolynomial.zeroLocus k I ↔
      K.toIdeal ≤ RingHom.ker (eval x.val.val.rep)
    change _ ↔ Ideal.span equations ≤ _
    rw [Ideal.span_le, MvPolynomial.mem_zeroLocus_iff]
    have hvanish {H : PolynomialRing k n} {d : ℕ} (hH : H.IsHomogeneous d) :
        aeval (chartEquiv J i x).val (dehom i H) = 0 ↔ eval x.val.val.rep H = 0 := by
      change eval (chartCoordinates i ⟨x.val.val, x.property⟩ ∘ chartIndex i) (dehom i H) = 0 ↔ _
      rw [eval_dehom_normalize, eval_normalize i _ hH, mul_eq_zero]
      exact or_iff_right (pow_ne_zero _ (inv_ne_zero x.property))
    constructor
    · intro hx H hH
      obtain ⟨hI, d, hd⟩ := hH
      exact (hvanish hd).1 (hx _ hI)
    · intro hx q hq
      obtain ⟨H, d, hd, rfl⟩ := exists_homogeneous_lift i q
      exact (hvanish hd).2 (hx (show H ∈ equations from ⟨hq, d, hd⟩))
  rw [heq]
  exact hK.preimage (continuous_subtype_val.comp continuous_subtype_val)

private theorem chartEquiv_symm_continuous (J : ProjectiveIdeal k n) (i : Fin (n + 1)) :
    Continuous (chartEquiv J i).symm := by
  apply continuous_iff_isClosed.mpr
  intro S hS
  have hInd : IsInducing (fun x : chartDomain J i => x.val.val) :=
    IsInducing.subtypeVal.comp IsInducing.subtypeVal
  obtain ⟨T, hT, rfl⟩ := hInd.isClosed_iff.mp hS
  obtain ⟨K, rfl⟩ := (ClassicalProjectiveSets.isClosed_iff T).1 hT
  have heq : (chartEquiv J i).symm ⁻¹'
      ((fun x : chartDomain J i => x.val.val) ⁻¹' zeroLocus K) =
      Subtype.val ⁻¹' MvPolynomial.zeroLocus k (affineIdeal K i) := by
    ext t
    change ((chartEquiv J i).symm t).val.val ∈ zeroLocus K ↔
      t.val ∈ MvPolynomial.zeroLocus k (affineIdeal K i)
    exact ((chartEquiv_mem_zeroLocus J K i ((chartEquiv J i).symm t)).symm.trans (by
      rw [Equiv.apply_symm_apply]))
  rw [heq]
  exact (ClassicalAffineSets.AlgebraicSet.isClosed_iff_relativeZeroLocus _).2
    ⟨affineIdeal K i, rfl⟩

/-- Normalization in the selected coordinate, with inverse given by inserting a one. -/
def chartHomeomorph (J : ProjectiveIdeal k n) (i : Fin (n + 1)) :
    chartDomain J i ≃ₜ (affineModel J i).Points where
  toEquiv := chartEquiv J i
  continuous_toFun := chartEquiv_continuous J i
  continuous_invFun := chartEquiv_symm_continuous J i

theorem chart_homeomorphism : ChartHomeomorphism.{u} := by
  intro k _ n J i
  exact ⟨chartHomeomorph J i, fun _ _ => rfl⟩

theorem chart_coordinate_ring : ChartCoordinateRing.{u} := by
  intro k _ _ n J i
  let e := renameEquiv k (chartIndex i).symm
  have hv : MvPolynomial.vanishingIdeal k (affineModel J i).carrier = (affineIdeal J i).radical :=
    StrongNullstellensatz.vanishingIdeal_zeroLocus_eq_radical k n (affineIdeal J i)
  have he : MvPolynomial.vanishingIdeal k (affineModel J i).carrier =
      (chartIdeal i J).radical.map e.toRingHom := by
    rw [hv]
    have hmap (I : Ideal (Coordinates k i)) :
        I.map e.toRingHom = I.comap e.symm.toRingHom :=
      (Ideal.comap_symm (I := I) e.toRingEquiv).symm
    change ((chartIdeal i J).map e.toRingHom).radical = _
    rw [hmap, ← Ideal.comap_radical, ← hmap]
  refine ⟨(Ideal.quotientEquivAlg _ _ e he).symm, fun q => ?_⟩
  apply (Ideal.quotientEquivAlg _ _ e he).injective
  rw [AlgEquiv.apply_symm_apply]
  exact (Ideal.quotientEquivAlg_mk _ e he q).symm

private theorem chartMap_apply_chart {i : Fin (n + 1)}
    (e : chartDomain J i ≃ₜ (affineModel J i).Points) (x : chartDomain J i) :
    chartMap e (e x) = x.val :=
  congrArg Subtype.val (e.symm_apply_apply x)

private theorem eval_coordinate {i : Fin (n + 1)}
    (e : chartDomain J i ≃ₜ (affineModel J i).Points) (he : IsChart i e)
    (x : (affineModel J i).Points) (l : Fin (n + 1)) :
    ClassicalAffineSets.AlgebraicSet.eval x (coordinate J i l) =
      normalize i (chartMap e x).val l := by
  change ClassicalAffineSets.AlgebraicSet.eval x (Ideal.Quotient.mk _
    (if h : l = i then 1 else X ((chartIndex i).symm ⟨l, h⟩))) = _
  rw [ClassicalAffineSets.AlgebraicSet.eval_mk]
  by_cases hl : l = i
  · subst l
    rw [dite_eq_left rfl, map_one]
    exact (normalize_at (e.symm x).property).symm
  · rw [dite_eq_right hl, aeval_X]
    have h := he (e.symm x) ((chartIndex i).symm ⟨l, hl⟩)
    rw [e.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h

theorem chart_overlap : ChartOverlap.{u} := by
  intro k _ n J i l e he x
  change (chartMap e x).val.rep l ≠ 0 ↔
    ClassicalAffineSets.AlgebraicSet.eval x (coordinate J i l) ≠ 0
  rw [eval_coordinate e he]
  exact ⟨fun h => div_ne_zero h (e.symm x).property, fun h hz => h (by
    change (chartMap e x).val.rep l / (chartMap e x).val.rep i = 0
    rw [hz, zero_div])⟩

theorem transition_coordinates : TransitionCoordinates.{u} := by
  intro k _ n J i l e d he hd x h a
  rw [eval_coordinate e he, eval_coordinate e he]
  change _ = ((chartMap e x).val.rep (chartIndex l a).val / (chartMap e x).val.rep i) /
    ((chartMap e x).val.rep l / (chartMap e x).val.rep i)
  rw [div_div_div_cancel_right₀ (show (chartMap e x).val.rep i ≠ 0 from
    (e.symm x).property)]
  exact hd ⟨chartMap e x, h⟩ a

theorem transition_inverse : TransitionInverse.{u} := by
  intro k _ n J i l e d x h h'
  calc
    rechart d e (rechart e d x h) h' = e (e.symm x) :=
      congrArg e (Subtype.ext (chartMap_rechart e d x h))
    _ = x := e.apply_symm_apply x

theorem transition_cocycle : TransitionCocycle.{u} := by
  intro k _ n J i l m e d c x h hm hm'
  exact congrArg c (Subtype.ext (chartMap_rechart e d x h))

private theorem chartMap_isOpenMap {i : Fin (n + 1)}
    (e : chartDomain J i ≃ₜ (affineModel J i).Points) : IsOpenMap (chartMap e) :=
  ((chart_cover J).1 i).isOpenMap_subtype_val.comp e.symm.isOpenMap

private theorem eval_chart_dehom {i : Fin (n + 1)}
    (e : chartDomain J i ≃ₜ (affineModel J i).Points) (he : IsChart i e)
    (z : (affineModel J i).Points) {H : PolynomialRing k n} {d : ℕ}
    (hH : H.IsHomogeneous d) :
    ClassicalAffineSets.AlgebraicSet.eval z (Ideal.Quotient.mk _ (dehom i H)) =
      ((chartMap e z).val.rep i)⁻¹ ^ d * eval (chartMap e z).val.rep H := by
  rw [ClassicalAffineSets.AlgebraicSet.eval_mk]
  change eval z.val (dehom i H) = _
  let p : coordinateOpen (k := k) i := ⟨(chartMap e z).val, (e.symm z).property⟩
  have hz : z.val = chartCoordinates i p ∘ chartIndex i := by
    funext a
    have ha := he (e.symm z) a
    rw [e.apply_symm_apply] at ha
    exact ha
  rw [hz, eval_dehom_normalize]
  exact eval_normalize i p.val hH

private theorem eval_chart_fraction {i : Fin (n + 1)}
    (e : chartDomain J i ≃ₜ (affineModel J i).Points) (he : IsChart i e)
    (z : (affineModel J i).Points) {a b : PolynomialRing k n} {d : ℕ}
    (ha : a.IsHomogeneous d) (hb : b.IsHomogeneous d) :
    (ClassicalAffineSets.AlgebraicSet.eval z (Ideal.Quotient.mk _ (dehom i b)) ≠ 0 ↔
       eval (chartMap e z).val.rep b ≠ 0) ∧
    ClassicalAffineSets.AlgebraicSet.eval z (Ideal.Quotient.mk _ (dehom i a)) /
        ClassicalAffineSets.AlgebraicSet.eval z (Ideal.Quotient.mk _ (dehom i b)) =
      eval (chartMap e z).val.rep a / eval (chartMap e z).val.rep b := by
  rw [eval_chart_dehom e he z ha, eval_chart_dehom e he z hb]
  have hscale : ((chartMap e z).val.rep i)⁻¹ ^ d ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero (e.symm z).property)
  exact ⟨mul_ne_zero_iff.trans (and_iff_right hscale), mul_div_mul_left _ _ hscale⟩

private theorem exists_equal_degree_lifts (i : Fin (n + 1)) (q r : MvPolynomial (Fin n) k) :
    ∃ (a b : PolynomialRing k n) (d : ℕ), a.IsHomogeneous d ∧ b.IsHomogeneous d ∧
      dehom i a = q ∧ dehom i b = r := by
  obtain ⟨a, d, ha, hq⟩ := exists_homogeneous_lift i q
  obtain ⟨b, m, hb, hr⟩ := exists_homogeneous_lift i r
  have hX : dehom (k := k) i (X i) = 1 := by
    simp [dehom, ProjectiveDehomogenization.dehomogenize_X,
      Specs.SchemeFoundations.ProjectiveDehomogenization.coordinate]
  refine ⟨a * X i ^ m, b * X i ^ d, d + m, ha.mul (isHomogeneous_X_pow _ _), ?_, ?_, ?_⟩
  · exact (Nat.add_comm m d) ▸ hb.mul (isHomogeneous_X_pow i d)
  · simp [hX, hq]
  · simp [hX, hr]

private theorem regular_pullback {i : Fin (n + 1)}
    (e : chartDomain J i ≃ₜ (affineModel J i).Points) (he : IsChart i e)
    {U : Opens (Points J)} {f : U → k} (hf : IsRegular U f) :
    ClassicalAffineSets.AlgebraicSet.IsRegular (Opens.comap (chartMap e) U)
      (fun x => f ⟨chartMap e x.val, x.property⟩) := by
  intro z
  obtain ⟨V, hVU, hzV, d, a, b, ha, hb, hab⟩ := hf ⟨chartMap e z.val, z.property⟩
  refine ⟨Opens.comap (chartMap e) V, fun _ hx => hVU hx, hzV,
    Ideal.Quotient.mk _ (dehom i a), Ideal.Quotient.mk _ (dehom i b), fun y => ?_⟩
  have h := eval_chart_fraction e he y.val ha hb
  exact ⟨h.1.mpr (hab ⟨chartMap e y.val, y.property⟩).1,
    (hab ⟨chartMap e y.val, y.property⟩).2.trans h.2.symm⟩

private theorem regular_near_of_chart {i : Fin (n + 1)}
    (e : chartDomain J i ≃ₜ (affineModel J i).Points) (he : IsChart i e)
    {U : Opens (Points J)} {f : U → k}
    (hf : ClassicalAffineSets.AlgebraicSet.IsRegular (Opens.comap (chartMap e) U)
      (fun x => f ⟨chartMap e x.val, x.property⟩))
    (x : U) (hx : x.val ∈ chartDomain J i) :
    ∃ (V : Opens (Points J)) (hVU : V ≤ U), x.val ∈ V ∧
      ∃ (d : ℕ) (a b : PolynomialRing k n), a.IsHomogeneous d ∧ b.IsHomogeneous d ∧
        ∀ y : V, eval y.val.val.rep b ≠ 0 ∧
          f ⟨y.val, hVU y.property⟩ = eval y.val.val.rep a / eval y.val.val.rep b := by
  let z : (affineModel J i).Points := e ⟨x.val, hx⟩
  have hz : chartMap e z = x.val := chartMap_apply_chart e ⟨x.val, hx⟩
  have hzU : z ∈ Opens.comap (chartMap e) U := by
    change chartMap e z ∈ U
    rw [hz]
    exact x.property
  obtain ⟨W, hWU, hzW, q, r, hqr⟩ := hf ⟨z, hzU⟩
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨a, b, d, ha, hb, hq, hr⟩ := exists_equal_degree_lifts i q r
  let V : Opens (Points J) := ⟨chartMap e '' (W : Set _),
    chartMap_isOpenMap e _ W.isOpen⟩
  have hVU : V ≤ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact hWU hy
  refine ⟨V, hVU, ⟨z, hzW, hz⟩, d, a, b, ha, hb, ?_⟩
  rintro ⟨_, z', hz', rfl⟩
  have h := eval_chart_fraction e he z' ha hb
  rw [hq, hr] at h
  exact ⟨h.1.mp (hqr ⟨z', hz'⟩).1, (hqr ⟨z', hz'⟩).2.trans h.2⟩

theorem chart_regularity : ChartRegularity.{u} := by
  intro k _ n J i e he U hU f
  exact ⟨regular_pullback e he, fun h x => regular_near_of_chart e he h x (hU x.property)⟩

theorem transition_regularity : TransitionRegularity.{u} := by
  intro k _ n J i l e d he hd U hU hU' f
  exact (chart_regularity e he U hU f).symm.trans (chart_regularity d hd U hU' f)

theorem chartwise_regularity : ChartwiseRegularity.{u} := by
  intro k _ n J e he U f
  refine ⟨fun h i => regular_pullback (e i) (he i) h, fun h x => ?_⟩
  obtain ⟨i, hi⟩ := (chart_cover J).2 x.val
  exact regular_near_of_chart (e i) (he i) (h i) x hi

/-- The transition coordinates are regular on the principal overlap. -/
theorem overlap_coordinate_regular {i l : Fin (n + 1)}
    (e : chartDomain J i ≃ₜ (affineModel J i).Points)
    (d : chartDomain J l ≃ₜ (affineModel J l).Points)
    (he : IsChart i e) (hd : IsChart l d) (a : Fin n) :
    ClassicalAffineSets.AlgebraicSet.IsRegular
      (ClassicalAffineSets.AlgebraicSet.distinguishedOpen (coordinate J i l))
      (fun x => (rechart e d x.val ((chart_overlap e he x.val).2 x.property)).val a) := by
  have h := ClassicalAffineSets.AlgebraicSet.regular_fraction
    (coordinate J i (chartIndex l a).val) (coordinate J i l)
    (U := ClassicalAffineSets.AlgebraicSet.distinguishedOpen (coordinate J i l))
    (fun x => x.property)
  convert h using 1
  funext x
  exact transition_coordinates e d he hd x.val ((chart_overlap e he x.val).2 x.property) a

private def chartOpenEquiv {i : Fin (n + 1)}
    (e : chartDomain J i ≃ₜ (affineModel J i).Points) (U : Opens (Points J))
    (hU : (↑U : Set (Points J)) ⊆ chartDomain J i) : Opens.comap (chartMap e) U ≃ U where
  toFun y := ⟨chartMap e y.val, y.property⟩
  invFun x := ⟨e ⟨x.val, hU x.property⟩, by
    change chartMap e (e ⟨x.val, hU x.property⟩) ∈ U
    rw [chartMap_apply_chart]
    exact x.property⟩
  left_inv y := by
    apply Subtype.ext
    exact e.apply_symm_apply y.val
  right_inv x := Subtype.ext (chartMap_apply_chart e ⟨x.val, hU x.property⟩)

/-- Pullback by the chart identifies the section algebras on all opens of the chart. -/
def chartSections {i : Fin (n + 1)}
    (e : chartDomain J i ≃ₜ (affineModel J i).Points) (he : IsChart i e)
    (U : Opens (Points J)) (hU : (↑U : Set (Points J)) ⊆ chartDomain J i) :
    regularFunctions U ≃ₐ[k]
      ClassicalAffineSets.AlgebraicSet.regularFunctions (Opens.comap (chartMap e) U) where
  toFun f := ⟨fun x => f.val ((chartOpenEquiv e U hU) x), regular_pullback e he f.property⟩
  invFun g := ⟨fun x => g.val ((chartOpenEquiv e U hU).symm x), by
    change IsRegular U (fun x => g.val ((chartOpenEquiv e U hU).symm x))
    apply (chart_regularity e he U hU _).2
    have h : (fun x => g.val ((chartOpenEquiv e U hU).symm ((chartOpenEquiv e U hU) x))) =
        g.val := funext fun x => congrArg g.val ((chartOpenEquiv e U hU).symm_apply_apply x)
    exact h.symm ▸ g.property⟩
  left_inv f := Subtype.ext (funext fun x =>
    congrArg f.val ((chartOpenEquiv e U hU).apply_symm_apply x))
  right_inv g := Subtype.ext (funext fun x =>
    congrArg g.val ((chartOpenEquiv e U hU).symm_apply_apply x))
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem chartSections_restrict {i : Fin (n + 1)}
    (e : chartDomain J i ≃ₜ (affineModel J i).Points) (he : IsChart i e)
    {U V : Opens (Points J)} (hU : (↑U : Set (Points J)) ⊆ chartDomain J i) (h : V ≤ U) :
    (chartSections e he V (fun _ hx => hU (h hx))).toAlgHom.comp (restrict h) =
      (ClassicalAffineSets.AlgebraicSet.restrict (Opens.comap_mono (chartMap e) h)).comp
        (chartSections e he U hU).toAlgHom := by
  apply AlgHom.ext
  intro f
  exact Subtype.ext rfl

theorem regular_isSheaf : RegularIsSheaf.{u} := by
  classical
  intro k _ n J
  let : PreservesLimits (forget (CommAlgCat.{u} k)) := by
    change PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of k)).functor ⋙
      Under.forget (CommRingCat.of k) ⋙ forget CommRingCat.{u})
    infer_instance
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2
  intro ι U s hs
  let W := ⨆ i, U i
  have agree (i j : ι) (x : Points J) (hi : x ∈ U i) (hj : x ∈ U j) :
      (s i).val ⟨x, hi⟩ = (s j).val ⟨x, hj⟩ :=
    congrArg (fun r : regularFunctions (U i ⊓ U j) => r.val ⟨x, hi, hj⟩) (hs i j)
  have cover (x : W) : ∃ i, x.val ∈ U i := Opens.mem_iSup.mp x.property
  let sectionAt (x : W) : k := (s (cover x).choose).val ⟨x.val, (cover x).choose_spec⟩
  have at_eq (x : W) (i : ι) (hi : x.val ∈ U i) :
      sectionAt x = (s i).val ⟨x.val, hi⟩ := agree _ i x.val (cover x).choose_spec hi
  have reg : IsRegular W sectionAt := by
    intro x
    obtain ⟨i, hi⟩ := cover x
    obtain ⟨V, hV, hx, d, a, b, ha, hb, hab⟩ := (s i).property ⟨x.val, hi⟩
    refine ⟨V, hV.trans (le_iSup U i), hx, d, a, b, ha, hb, fun y => ?_⟩
    exact ⟨(hab y).1, (at_eq _ i (hV y.property)).trans (hab y).2⟩
  refine ⟨⟨sectionAt, reg⟩, fun i => ?_, fun t ht => ?_⟩
  · apply Subtype.ext
    funext x
    exact at_eq ⟨x.val, le_iSup U i x.property⟩ i x.property
  · apply Subtype.ext
    funext x
    obtain ⟨i, hi⟩ := cover x
    exact (congrArg (fun r : regularFunctions (U i) => r.val ⟨x.val, hi⟩)
      (ht i)).trans (at_eq x i hi).symm

end SchemeFoundations.ClassicalProjectiveCharts
