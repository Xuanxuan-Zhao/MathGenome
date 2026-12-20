import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.ProjectiveFormula
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveGridOperator
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveColumnComparison
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveTotalFormula
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TotalComparison

noncomputable section

open CategoryTheory Bundle
open scoped DirectSum
open P202Specs.CupProduct (H NaturalCohomologyRing CohomologyRing hPullback)
open P202Specs.RealProjectiveRing (cupPower)
open Specs.Geo0702.Spin.ProjectiveFormula

namespace Geo0702.Spin.ProjectiveFormula

universe u v z

private theorem cupPower_zero_right {X : TopCat.{u}} (C : CohomologyRing F₂ X)
    (x : H F₂ X 1) (k : ℕ) (a : H F₂ X k) :
    C.product k 0 a (cupPower C x 0) = a := by
  let := C.gradedRing
  apply DirectSum.of_injective (β := H F₂ X) k
  rw [← C.product_eq]
  change DirectSum.of (H F₂ X) (k+0)
    (GradedMonoid.GMul.mul a (cupPower C x 0)) = _
  rw [← DirectSum.of_mul_of]
  change DirectSum.of (H F₂ X) k a * 1 = _
  exact mul_one _

@[simp] theorem term_degree_zero {X Y : TopCat.{u}} (f : X ⟶ Y)
    (μ : NaturalCohomologyRing.{0,u} F₂) (x : H F₂ X 1) (k : ℕ)
    (a : H F₂ Y k) :
    term f μ x k 0 (cast (congrArg (fun d : ℤ =>
      (Geo0702.Cohomology.Spec.Absolute F₂ Y d : Type u)) (by simp)) a) =
      hPullback F₂ f k a := by
  unfold term
  rw [dite_eq_left (Nat.zero_le k)]
  simp only [Nat.sub_zero, Nat.add_zero]
  exact cupPower_zero_right (μ.ring X) x k _

/-- The zeroth coordinate of the formula recovers ordinary pullback. -/
theorem pullback_injective_of_formula {X Y : TopCat.{u}} (f : X ⟶ Y)
    (μ : NaturalCohomologyRing.{0,u} F₂) (x : H F₂ X 1) (m k : ℕ)
    (h : Function.Injective (formula f μ x (m+1) k)) :
    Function.Injective (hPullback F₂ f k) := by
  classical
  let e : H F₂ Y k ≃ Coefficient Y k 0 := Equiv.cast
    (congrArg (fun d : ℤ => (Geo0702.Cohomology.Spec.Absolute F₂ Y d : Type u)) (by simp))
  let insert (a : H F₂ Y k) (j : Fin (m+1)) : Coefficient Y k j.val :=
    if hj : j = 0 then hj.symm ▸ e a else 0
  have hformula (a : H F₂ Y k) : formula f μ x (m+1) k (insert a) = hPullback F₂ f k a := by
    unfold formula
    rw [Finset.sum_eq_single (0 : Fin (m+1))]
    · simpa [insert, e, Equiv.cast_apply] using term_degree_zero f μ x k a
    · intro j _ hj
      simp [insert, hj, Geo0702.Spin.ProjectiveColumnComparison.term_zero]
    · simp
  intro a b hab
  have hi := h ((hformula a).trans (hab.trans (hformula b).symm))
  apply e.injective
  simpa [insert] using congrFun hi (0 : Fin (m+1))

section MetricBundle

open SmoothManifolds.ModelData (Euclidean)
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
variable {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type u}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]

/-- The bundle projection is open, as is the projection in each product chart. -/
theorem projection_isOpenMap (B : MetricBundle m ι E) : IsOpenMap B.projection := by
  intro O hO
  let image (i : ι) : Set Y :=
    Subtype.val '' (Prod.fst '' ((Geo0702.Spin.Projectivization.projectiveChart B i).val ''
      (Subtype.val ⁻¹' O)))
  have hopen (i : ι) : IsOpen (image i) :=
    (B.chart i).open_baseSet.isOpenMap_subtype_val _ <|
      isOpenMap_fst _ <| (Geo0702.Spin.Projectivization.projectiveChart B i).val.isOpenMap _ <|
        hO.preimage continuous_subtype_val
  have heq : B.projection '' O = ⋃ i, image i := by
    ext y
    constructor
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨i, hi⟩ := B.covers (B.projection l)
      let e := Geo0702.Spin.Projectivization.projectiveChart B i
      let p := (⟨l, hi⟩ : (B.projection ⁻¹' (B.chart i).baseSet : Set B.Space))
      exact Set.mem_iUnion.mpr ⟨i, ⟨(e.val p).1,
        ⟨e.val p, ⟨p, hl, rfl⟩, rfl⟩, e.property.1 p⟩⟩
    · intro hy
      obtain ⟨i, p, ⟨q, ⟨l, hl, rfl⟩, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hy
      exact ⟨l.val, hl, (Geo0702.Spin.Projectivization.projectiveChart B i).property.1 l |>.symm⟩
  rw [heq]
  exact isOpen_iUnion hopen

/-- Projectivizing a metric line bundle recovers the base. -/
def rankOneProjection {E : Y → Type u} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
    [TopologicalSpace (TotalSpace (Euclidean (0+1)) E)] (B : MetricBundle 0 ι E) :
    B.Space ≃ₜ Y := by
  let fibre (y : Y) := Geo0702.Spin.Projectivization.fiberHomeomorphism B y
  let point := P202.Homology.RealProjectiveHomology.zeroHomeomorph
  let e : B.Space ≃ Y := Equiv.ofBijective B.projection ⟨?_, ?_⟩
  · exact e.toHomeomorphOfContinuousOpen (projection B).hom.continuous (projection_isOpenMap B)
  · intro a b h
    exact congrArg Subtype.val ((fibre (B.projection b)).injective (point.injective
      (Subsingleton.elim (point ((fibre (B.projection b)) ⟨a, h⟩))
        (point ((fibre (B.projection b)) ⟨b, rfl⟩)))))
  · intro y
    let l := (fibre y).symm (point.symm default)
    exact ⟨l.val, l.property⟩

/-- The formula for a metric line, where the sole term is the pullback times the unit. -/
theorem rankOneFormula {E : Y → Type u} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
    [TopologicalSpace (TotalSpace (Euclidean (0+1)) E)] (B : MetricBundle 0 ι E)
    (μ : NaturalCohomologyRing.{0,u} F₂) (x : H F₂ (TopCat.of B.Space) 1) (k : ℕ) :
    Function.Bijective (formula (projection B) μ x 1 k) := by
  let e : H F₂ (TopCat.of Y) k ≃ Coefficient (TopCat.of Y) k 0 := Equiv.cast
    (congrArg (fun d : ℤ =>
      (Geo0702.Cohomology.Spec.Absolute F₂ (TopCat.of Y) d : Type u)) (by simp))
  let t : TopCat.of B.Space ≅ TopCat.of Y := TopCat.isoOfHomeo (rankOneProjection B)
  let iso := (P202Specs.CohomologyPairs.ordinaryCohomologyFunctor F₂ F₂ (k : ℤ)).mapIso t.op
  have hm : ∀ a, formula (projection B) μ x 1 k a = iso.hom (e.symm (a 0)) := by
    intro a
    have ha := term_degree_zero (projection B) μ x k (e.symm (a 0))
    change term (projection B) μ x k 0 (e (e.symm (a 0))) = _ at ha
    rw [e.apply_symm_apply] at ha
    have ht : t.hom = projection B := by ext l; rfl
    change formula (projection B) μ x 1 k a = hPullback F₂ t.hom k (e.symm (a 0))
    rw [ht]
    simpa [formula, Fin.sum_univ_one] using ha
  let c : (∀ j : Fin 1, Coefficient (TopCat.of Y) k j.val) ≃
      Coefficient (TopCat.of Y) k 0 :=
    Equiv.piUnique _
  have hc : ∀ a, c a = a 0 := fun _ => rfl
  rw [show formula (projection B) μ x 1 k = fun a => iso.hom (e.symm (c a))
    from funext fun a => (hm a).trans (congrArg _ (hc a).symm)]
  exact (ConcreteCategory.bijective_of_isIso iso.hom).comp (e.symm.bijective.comp c.bijective)

end MetricBundle

/-- A projective formula for every metric bundle implies injectivity of the
actual projective pullback. A unit-frame presentation is available for each
tautological bundle. -/
theorem projectionInjectiveOfFormula (h : ProjectiveBundleFormula.{u,v,z}) :
    ProjectionInjective.{u,v,z} := by
  intro Y _ _ _ ι E _ _ m _ B α _ U hU k
  let T := Geo0702.Spin.Projectivization.tautologicalPresentation B
  let D := Geo0702.Spin.Lines.realizeFrames
    (Specs.Geo0702.Spin.Lines.liftTransitions (Specs.Geo0702.Spin.Lines.dual T.2.transitions))
  obtain ⟨μ⟩ := P202.CupProduct.cohomologyRing.{0,u} F₂
  exact pullback_injective_of_formula _ μ _ m k (h B T.2 D.val D.property U hU μ k).1

/-- The finite cup-power formula for the projectivization of a real metric bundle. -/
theorem projectiveBundleFormula : ProjectiveBundleFormula.{u,v,z} := by
  intro Y _ _ _ ι E _ _ m _ B κ T D hD α _ U hU μ k
  let f := projection B
  let x := Specs.Geo0702.Spin.OrientationClass.w1 D
  obtain ⟨K, L, eY, eX, makeMap⟩ :=
    Geo0702.Spin.ProjectiveGridOperator.projectiveGridOperator.{u,z} f U
  obtain ⟨g, hg⟩ := makeMap μ x (m+1)
  have hcol :=
    Geo0702.Spin.ProjectiveColumnComparison.projectiveColumnsQuasiIso.{u,v,z}
      B T D hD U hU μ eY eX g hg
  have htotal := Geo0702.TotalComparison.columnComparison g hcol
  exact Geo0702.Spin.ProjectiveTotalFormula.formulaOfTotalQuasiIso.{u,z}
    f U eY eX μ x g hg htotal k

/-- Projectivization induces an injection on ordinary mod-two cohomology. -/
theorem projectionInjective : ProjectionInjective.{u,v,z} :=
  projectionInjectiveOfFormula projectiveBundleFormula

end Geo0702.Spin.ProjectiveFormula
