import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A01_Heights
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Cubic
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace JointGeometry.ShortWeierstrass.Heights

open Specs.JointGeometry.ShortWeierstrass (Data planeCurve scheme structureMap weierstrass)
open Specs.JointGeometry.ShortWeierstrass.Heights
  (FunctionField ClosedPoint FunctionFieldPoint constantMap MinimumOrderType HeightType
    AddSubCoordinatesType FiniteSupport Scaling SymmetricSquare AdditionSubtraction)
open Specs.JointGeometry

open private finite_support_ord closedPoint_not_generic coheight_eq_one_of_ne_generic
  order_generic_eq_zero
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves

abbrev minimumOrder : MinimumOrderType.{u} :=
  Specs.JointGeometry.ShortWeierstrass.Heights.minimumOrder
abbrev height : HeightType.{u} := Specs.JointGeometry.ShortWeierstrass.Heights.height
abbrev addSubCoordinates : AddSubCoordinatesType.{u} :=
  Specs.JointGeometry.ShortWeierstrass.Heights.addSubCoordinates

variable {k : Type u} [Field k] (E : Data k)

/-- The Noetherian instance for the height formulas follows from properness of the cubic.
Its integral instance is `JointGeometry.ShortWeierstrass.scheme_integral`. -/
theorem locallyNoetherian : IsLocallyNoetherian (scheme E) := by
  let : IsProper (structureMap E) := PlaneCurveCharts.proper (planeCurve E)
  exact LocallyOfFiniteType.isLocallyNoetherian (structureMap E)

variable [IsIntegral (scheme E)] [IsLocallyNoetherian (scheme E)]

omit [IsIntegral (scheme E)] [IsLocallyNoetherian (scheme E)] in
private theorem dimension : topologicalKrullDim (scheme E) = 1 :=
  PlaneCurveCharts.dimension (planeCurve E) (Cubic.geometricallyIntegral E)

omit [IsLocallyNoetherian (scheme E)] in
theorem closedPointCoheight (p : ClosedPoint E) : Order.coheight p.val = 1 :=
  coheight_eq_one_of_ne_generic (dimension E) (closedPoint_not_generic (dimension E) p.property)

omit [IsLocallyNoetherian (scheme E)] in
private theorem exists_coordinate {n : ℕ} {v : Fin n → FunctionField E} (hv : v ≠ 0) :
    ∃ i, v i ≠ 0 := by
  by_contra! h
  exact hv (funext h)

theorem minimumOrder_le_iff {n : ℕ} {v : Fin n → FunctionField E} (hv : v ≠ 0)
    (p : ClosedPoint E) {m : ℤ} :
    m ≤ minimumOrder E v p ↔ ∀ i, v i ≠ 0 → m ≤ Scheme.ord (v i) p.val := by
  classical
  obtain ⟨i, hi⟩ := exists_coordinate E hv
  have hs : (Finset.univ.filter (fun i ↦ v i ≠ 0)).Nonempty := ⟨i, by simp [hi]⟩
  simp [minimumOrder, Specs.JointGeometry.ShortWeierstrass.Heights.minimumOrder, hs]

theorem minimumOrder_attained {n : ℕ} {v : Fin n → FunctionField E} (hv : v ≠ 0)
    (p : ClosedPoint E) : ∃ i, v i ≠ 0 ∧ minimumOrder E v p = Scheme.ord (v i) p.val := by
  classical
  obtain ⟨i, hi⟩ := exists_coordinate E hv
  have hs : (Finset.univ.filter (fun i ↦ v i ≠ 0)).Nonempty := ⟨i, by simp [hi]⟩
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' hs (fun i ↦ Scheme.ord (v i) p.val)
  exact ⟨j, (Finset.mem_filter.mp hj).2,
    (dite_eq_left hs).trans he⟩

private theorem minimumOrder_scale {n : ℕ} {a : FunctionField E} (ha : a ≠ 0)
    {v : Fin n → FunctionField E} (hv : v ≠ 0) (p : ClosedPoint E) :
    minimumOrder E (a • v) p = Scheme.ord a p.val + minimumOrder E v p := by
  apply le_antisymm
  · obtain ⟨i, hi, he⟩ := minimumOrder_attained E hv p
    have h := (minimumOrder_le_iff E (smul_ne_zero ha hv) p).mp le_rfl i
      (mul_ne_zero ha hi)
    change minimumOrder E (a • v) p ≤ Scheme.ord (a * v i) p.val at h
    rwa [Scheme.ord_mul ha hi, ← he] at h
  · apply (minimumOrder_le_iff E (smul_ne_zero ha hv) p).mpr
    intro i hi
    change a * v i ≠ 0 at hi
    have hi' : v i ≠ 0 := right_ne_zero_of_mul hi
    change _ ≤ Scheme.ord (a * v i) p.val
    rw [Scheme.ord_mul ha hi']
    exact add_le_add_right ((minimumOrder_le_iff E hv p).mp le_rfl i hi') _

private theorem finite_order_support (a : FunctionField E) :
    Function.HasFiniteSupport (fun p : ClosedPoint E ↦ Scheme.ord a p.val) := by
  by_cases ha : a = 0
  · simp [ha, Function.HasFiniteSupport, Function.support]
  let : IsProper (structureMap E) := PlaneCurveCharts.proper (planeCurve E)
  let : CompactSpace (scheme E) := QuasiCompact.compactSpace_of_compactSpace (structureMap E)
  exact (finite_support_ord (Units.mk0 a ha)).preimage Subtype.val_injective.injOn

theorem finiteSupport : FiniteSupport.{u} := by
  intro k _ E _ _ n v hv
  classical
  apply (Set.finite_iUnion (fun i : Fin n ↦ finite_order_support E (v i))).subset
  intro p hp
  obtain ⟨i, _, he⟩ := minimumOrder_attained E hv p
  exact Set.mem_iUnion.mpr ⟨i, fun h ↦ hp (he.trans h)⟩

omit [IsIntegral (scheme E)] [IsLocallyNoetherian (scheme E)] in
private theorem residueDegree_one [IsAlgClosed k] (p : ClosedPoint E) :
    (structureMap E).residueDegree p.val = 1 := by
  obtain ⟨_, hc⟩ := PlaneCurveCharts.chartCover (planeCurve E)
  have hm : p.val ∈ (⨆ i, PlaneCurve.standardOpen (planeCurve E) i) := by rw [hc]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hm
  let : Algebra k ((scheme E).residueField p.val) :=
    (PlaneCurve.residueScalars (planeCurve E) p).toAlgebra
  let : Module.Finite k ((scheme E).residueField p.val) :=
    (PlaneCurveCharts.closedPointCoordinates (planeCurve E) p i hi).1
  let := Algebra.IsIntegral.of_finite k ((scheme E).residueField p.val)
  have hrank : Module.finrank k ((scheme E).residueField p.val) = 1 :=
    Module.finrank_of_bijective_algebraMap IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ((structureMap E).residueDegree_eq_finrank p.val).trans hrank

private theorem sum_orders_zero [IsAlgClosed k] (a : (FunctionField E)ˣ) :
    (∑ᶠ p : ClosedPoint E, Scheme.ord a.val p.val) = 0 := by
  classical
  let : IsProper (structureMap E) := PlaneCurveCharts.proper (planeCurve E)
  have h := SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves.principalDegreeZero
    (structureMap E) (dimension E) a
  change (∑ᶠ p : {x : scheme E // IsClosed ({x} : Set (scheme E))},
    Scheme.ord a.val p.val) = 0
  rw [finsum_subtype_eq_finsum_cond]
  change (∑ᶠ x ∈ ({x : scheme E | IsClosed ({x} : Set (scheme E))} : Set (scheme E)),
    Scheme.ord a.val x) = 0
  rw [finsum_mem_def]
  convert h using 1
  apply finsum_congr
  intro x
  by_cases hx : IsClosed ({x} : Set (scheme E))
  · rw [Set.indicator_of_mem (by exact hx), residueDegree_one E ⟨x, hx⟩]
    simp
  · rw [Set.indicator_of_notMem (by exact hx)]
    have he : x = genericPoint (scheme E) := by
      by_contra hx'
      exact hx (SchemeFoundations.IntegralCurves.isClosed_singleton_of_ne_genericPoint
        (dimension E) hx')
    subst x
    rw [order_generic_eq_zero, mul_zero]

theorem scaling : Scaling.{u} := by
  intro k _ _ E _ _ n v a hv ha
  change -(∑ᶠ p, minimumOrder E (a • v) p) = -(∑ᶠ p, minimumOrder E v p)
  simp_rw [minimumOrder_scale E ha hv]
  rw [finsum_add_distrib (finite_order_support E a) (finiteSupport E v hv)]
  have h := sum_orders_zero E (Units.mk0 a ha)
  change (∑ᶠ p : ClosedPoint E, Scheme.ord a p.val) = 0 at h
  rw [h, zero_add]

private abbrev Stalk (p : ClosedPoint E) := (scheme E).presheaf.stalk p.val

omit [IsLocallyNoetherian (scheme E)] in
private theorem stalkDVR (p : ClosedPoint E) : IsDiscreteValuationRing (Stalk E p) := by
  obtain ⟨_, h⟩ := PlaneCurveCharts.closedPointDVR (planeCurve E) (Cubic.smooth E)
    (Cubic.geometricallyIntegral E) p
  exact h

private theorem minimumOrder_of_integral {n : ℕ} (p : ClosedPoint E)
    (v : Fin n → Stalk E p) (hu : ∃ i, IsUnit (v i)) :
    minimumOrder E (fun i ↦ algebraMap (Stalk E p) (FunctionField E) (v i)) p = 0 := by
  let R := Stalk E p
  let F := FunctionField E
  let f := algebraMap R F
  let := stalkDVR E p
  let : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le (closedPointCoheight E p).le
  obtain ⟨j, hj⟩ := hu
  have hj' : f (v j) ≠ 0 := (hj.map f).ne_zero
  have hv : (fun i ↦ f (v i)) ≠ 0 := fun h ↦ hj' (congrFun h j)
  apply le_antisymm
  · have h := (minimumOrder_le_iff E hv p).mp le_rfl j hj'
    have hz : Scheme.ord (f (v j)) p.val = 0 :=
      (Scheme.ord_eq_iff (closedPointCoheight E p) hj').mpr (Ring.ordFrac_of_isUnit hj)
    rwa [hz] at h
  · apply (minimumOrder_le_iff E hv p).mpr
    intro i hi
    apply (Scheme.le_ord_iff (closedPointCoheight E p) hi).mpr
    exact Ring.ordFrac_ge_one_of_ne_zero (fun h ↦ hi (by simp [f, h]))

/-- Dividing by a coordinate of minimum order gives an integral tuple with a coordinate equal to one. -/
private theorem exists_integral_tuple {n : ℕ} {v : Fin n → FunctionField E}
    (hv : v ≠ 0) (p : ClosedPoint E) :
    ∃ (a : FunctionField E) (w : Fin n → Stalk E p),
      a ≠ 0 ∧ Scheme.ord a p.val = minimumOrder E v p ∧
      (∃ j, w j = 1) ∧
      v = fun i ↦ a * algebraMap (Stalk E p) (FunctionField E) (w i) := by
  classical
  let R := Stalk E p
  let F := FunctionField E
  let f := algebraMap R F
  let := stalkDVR E p
  let : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le (closedPointCoheight E p).le
  obtain ⟨j, hj, he⟩ := minimumOrder_attained E hv p
  let a := v j
  have hlift (i : Fin n) : ∃ b : R, f b = v i / a := by
    by_cases hi : v i = 0
    · exact ⟨0, by simp [f, hi]⟩
    have hle := (minimumOrder_le_iff E hv p).mp le_rfl i hi
    have hdiv : v i / a ≠ 0 := div_ne_zero hi hj
    have hmul : v i / a * a = v i := div_mul_cancel₀ _ hj
    have ho := Scheme.ord_mul (x := p.val) hdiv hj
    rw [hmul] at ho
    have hnonneg : 0 ≤ Scheme.ord (v i / a) p.val := by
      rw [he] at hle
      omega
    have h := (Scheme.le_ord_iff (closedPointCoheight E p) hdiv).mp hnonneg
    change 1 ≤ Ring.ordFrac R (v i / a) at h
    rw [Ring.ordFrac_eq_valuation_inv] at h
    apply IsDiscreteValuationRing.exists_lift_of_le_one
    have hpos : 0 < (IsDiscreteValuationRing.maximalIdeal R).valuation F (v i / a) :=
      zero_lt_iff.mpr ((map_ne_zero _).mpr hdiv)
    exact (one_le_inv₀ hpos).mp h
  choose w hw using hlift
  refine ⟨a, w, hj, he.symm, ⟨j, ?_⟩, funext fun i ↦ ?_⟩
  · apply IsFractionRing.injective R F
    rw [map_one, hw j]
    exact div_self hj
  · change v i = a * f (w i)
    rw [hw i, mul_comm, div_mul_cancel₀ _ hj]

private def symmetricCoordinates {R : Type*} [CommRing R] (v w : Fin 2 → R) : Fin 3 → R :=
  ![v 0 * w 0, v 0 * w 1 + v 1 * w 0, v 1 * w 1]

private theorem symmetricCoordinates_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (v w : Fin 2 → R) (i : Fin 3) :
    f (symmetricCoordinates v w i) =
      symmetricCoordinates (f ∘ v) (f ∘ w) i := by
  fin_cases i <;> simp [symmetricCoordinates]

private theorem symmetricCoordinates_scale {R : Type*} [CommRing R] (a b : R)
    (v w : Fin 2 → R) :
    symmetricCoordinates (a • v) (b • w) = (a * b) • symmetricCoordinates v w := by
  ext i
  fin_cases i <;> simp [symmetricCoordinates, Pi.smul_apply, smul_eq_mul] <;> ring

/-- The product of the two binary linear forms has a nonzero coefficient. -/
private theorem symmetricCoordinates_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {v w : Fin 2 → R} (hv : v ≠ 0) (hw : w ≠ 0) : symmetricCoordinates v w ≠ 0 := by
  have other {v : Fin 2 → R} (hv : v ≠ 0) (h : v 0 = 0) : v 1 ≠ 0 := by
    intro h'
    apply hv
    ext i
    fin_cases i <;> assumption
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  change v 0 * w 0 = 0 at h0
  change v 0 * w 1 + v 1 * w 0 = 0 at h1
  change v 1 * w 1 = 0 at h2
  rcases mul_eq_zero.mp h0 with hv0 | hw0
  · have hv1 := other hv hv0
    have hw0' : w 0 = 0 := by
      simpa [hv0, hv1] using h1
    exact (mul_ne_zero hv1 (other hw hw0')) h2
  · have hw1 := other hw hw0
    have hv0' : v 0 = 0 := by
      simpa [hw0, hw1] using h1
    exact (mul_ne_zero (other hv hv0') hw1) h2

private theorem minimumOrder_symmetric (v w : Fin 2 → FunctionField E)
    (hv : v ≠ 0) (hw : w ≠ 0) (p : ClosedPoint E) :
    minimumOrder E (symmetricCoordinates v w) p = minimumOrder E v p + minimumOrder E w p := by
  obtain ⟨a, v', ha, hao, ⟨j, hj⟩, he⟩ := exists_integral_tuple E hv p
  obtain ⟨b, w', hb, hbo, ⟨l, hl⟩, hf⟩ := exists_integral_tuple E hw p
  let R := Stalk E p
  let f := algebraMap R (FunctionField E)
  let r := IsLocalRing.residue R
  have hr : symmetricCoordinates (r ∘ v') (r ∘ w') ≠ 0 :=
    symmetricCoordinates_ne_zero
      (fun h ↦ by simpa [Function.comp_apply, hj, r] using congrFun h j)
      (fun h ↦ by simpa [Function.comp_apply, hl, r] using congrFun h l)
  have hu : ∃ i, IsUnit (symmetricCoordinates v' w' i) := by
    by_contra! h
    apply hr
    ext i
    rw [← symmetricCoordinates_map, Pi.zero_apply]
    exact not_ne_iff.mp (fun hn ↦ h i ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hn))
  have hz : (f ∘ symmetricCoordinates v' w') ≠ 0 := by
    obtain ⟨i, hi⟩ := hu
    exact fun h ↦ (hi.map f).ne_zero (congrFun h i)
  calc
    _ = minimumOrder E ((a * b) • (f ∘ symmetricCoordinates v' w')) p := by
      congr 1
      rw [he, hf]
      change symmetricCoordinates (a • (f ∘ v')) (b • (f ∘ w')) = _
      rw [symmetricCoordinates_scale]
      congr 1
      exact (funext (symmetricCoordinates_map f v' w')).symm
    _ = _ := by
      have ho : minimumOrder E (f ∘ symmetricCoordinates v' w') p = 0 :=
        minimumOrder_of_integral E p _ hu
      rw [minimumOrder_scale E (mul_ne_zero ha hb) hz, Scheme.ord_mul ha hb, hao, hbo,
        ho, add_zero]

theorem symmetricSquare : SymmetricSquare.{u} := by
  intro k _ _ E _ _ P Q
  change -(∑ᶠ p, minimumOrder E (symmetricCoordinates P.xRep Q.xRep) p) =
    -(∑ᶠ p, minimumOrder E P.xRep p) + -(∑ᶠ p, minimumOrder E Q.xRep p)
  simp_rw [minimumOrder_symmetric E _ _ P.xRep_ne_zero Q.xRep_ne_zero]
  rw [finsum_add_distrib (finiteSupport E P.xRep P.xRep_ne_zero)
    (finiteSupport E Q.xRep Q.xRep_ne_zero), neg_add]

private def quadraticCoordinates {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (v : Fin 3 → R) : Fin 3 → R := fun i ↦ (W.addSubMap i).eval v

private theorem quadraticCoordinates_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (W : WeierstrassCurve R) (v : Fin 3 → R) (i : Fin 3) :
    f (quadraticCoordinates W v i) =
      quadraticCoordinates (W.map f) (f ∘ v) i := by
  fin_cases i <;>
    simp [quadraticCoordinates, WeierstrassCurve.addSubMap, WeierstrassCurve.map_b₂,
      WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈,
      Function.comp_def, map_ofNat]

private theorem quadraticCoordinates_scale {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (a : R) (v : Fin 3 → R) :
    quadraticCoordinates W (a • v) = a ^ 2 • quadraticCoordinates W v := by
  ext i
  fin_cases i <;>
    simp [quadraticCoordinates, WeierstrassCurve.addSubMap, Pi.smul_apply, smul_eq_mul] <;>
    ring

private def stalkScalars (p : ClosedPoint E) : k →+* Stalk E p :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (structureMap E).appTop ≫
    (scheme E).presheaf.germ ⊤ p.val (by simp)).hom

omit [IsLocallyNoetherian (scheme E)] in
private theorem constantMap_factor (p : ClosedPoint E) :
    (algebraMap (Stalk E p) (FunctionField E)).comp (stalkScalars E p) =
      constantMap E := by
  let : Nonempty ((⊤ : (scheme E).Opens)) := ⟨⟨p.val, by simp⟩⟩
  ext a
  simp only [stalkScalars, constantMap, RingHom.comp_apply, CommRingCat.hom_comp,
    RingHom.comp_apply]
  exact Scheme.algebraMap_germ_eq_germToFunctionField (scheme E)
    (U := (⊤ : (scheme E).Opens)) (x := p.val) (Opens.mem_top p.val) _

private theorem minimumOrder_quadratic (v : Fin 3 → FunctionField E) (hv : v ≠ 0)
    (p : ClosedPoint E) :
    minimumOrder E (addSubCoordinates E v) p = 2 * minimumOrder E v p := by
  obtain ⟨a, w, ha, hao, ⟨j, hj⟩, he⟩ := exists_integral_tuple E hv p
  let R := Stalk E p
  let f := algebraMap R (FunctionField E)
  let r := IsLocalRing.residue R
  let W := weierstrass E.A E.B
  let W' := W.map (stalkScalars E p)
  let : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr E.nonsingular⟩
  have hn : r ∘ w ≠ 0 := by
    intro h
    have h' := congrFun h j
    simp [Function.comp_apply, hj, r] at h'
  have hr : quadraticCoordinates (W'.map r) (r ∘ w) ≠ 0 :=
    WeierstrassCurve.addSubMap_ne_zero (W'.map r) hn
  have hu : ∃ i, IsUnit (quadraticCoordinates W' w i) := by
    by_contra! h
    apply hr
    ext i
    rw [← quadraticCoordinates_map, Pi.zero_apply]
    exact not_ne_iff.mp (fun hn ↦ h i ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hn))
  have hz : (f ∘ quadraticCoordinates W' w) ≠ 0 := by
    obtain ⟨i, hi⟩ := hu
    exact fun h ↦ (hi.map f).ne_zero (congrFun h i)
  calc
    _ = minimumOrder E (a ^ 2 • (f ∘ quadraticCoordinates W' w)) p := by
      congr 1
      change quadraticCoordinates (W.map (constantMap E)) v = _
      rw [he]
      change quadraticCoordinates (W.map (constantMap E)) (a • (f ∘ w)) = _
      rw [quadraticCoordinates_scale]
      congr 1
      rw [← constantMap_factor E p, ← WeierstrassCurve.map_map]
      exact (funext (quadraticCoordinates_map f W' w)).symm
    _ = _ := by
      have ho : minimumOrder E (f ∘ quadraticCoordinates W' w) p = 0 :=
        minimumOrder_of_integral E p _ hu
      rw [minimumOrder_scale E (pow_ne_zero _ ha) hz, ho,
        add_zero, pow_two, Scheme.ord_mul ha ha, hao, two_mul]

theorem additionSubtraction : AdditionSubtraction.{u} := by
  intro k _ _ E _ _ P Q
  change -(∑ᶠ p, minimumOrder E (addSubCoordinates E (P.sym2x Q)) p) =
    2 * -(∑ᶠ p, minimumOrder E (P.sym2x Q) p)
  simp_rw [minimumOrder_quadratic E _ (P.sym2x_ne_zero Q)]
  rw [← mul_finsum' (minimumOrder E (P.sym2x Q)) 2
    (finiteSupport E _ (P.sym2x_ne_zero Q)), mul_neg]

end JointGeometry.ShortWeierstrass.Heights
