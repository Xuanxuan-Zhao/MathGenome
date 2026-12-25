import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_05_Commutative
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Configurations
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_CoordinatePlane
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace JointGeometry.CoordinatePlane

open MulOpposite Module

private theorem pappian_of_iso {P : ProjectivePlane.{u, v}} {Q : ProjectivePlane.{w, x}}
    (e : IncidenceIso P.toIncidenceStructure Q.toIncidenceStructure)
    (hP : P.Pappian) : Q.Pappian := by
  intro C
  let a := e.pointEquiv.symm ∘ C.a
  let b := e.pointEquiv.symm ∘ C.b
  have hab (i j) : a i ≠ b j := fun h => C.distinctAB i j (e.pointEquiv.symm.injective h)
  have join_image (i j) :
      e.lineEquiv (P.join (hab i j)) = Q.join (C.distinctAB i j) := by
    apply (Q.toIncidenceStructure.join_eq_iff Q.unique_join _ _).mpr
    have h : P.Incident (a i) (P.join (hab i j)) ∧ P.Incident (b j) (P.join (hab i j)) :=
      (P.toIncidenceStructure.join_eq_iff P.unique_join (hab i j) _).mp rfl
    simpa [a, b] using
      And.intro ((e.incident_iff _ _).mpr h.1) ((e.incident_iff _ _).mpr h.2)
  have cross_ne {i j} (h : Q.join (C.distinctAB i j) ≠ Q.join (C.distinctAB j i)) :
      P.join (hab i j) ≠ P.join (hab j i) := by
    intro h'
    exact h ((join_image i j).symm.trans ((congrArg e.lineEquiv h').trans (join_image j i)))
  let C' : PappusConfiguration P :=
    { a := a
      b := b
      injectiveA := e.pointEquiv.symm.injective.comp C.injectiveA
      injectiveB := e.pointEquiv.symm.injective.comp C.injectiveB
      distinctAB := hab
      supportA := e.lineEquiv.symm C.supportA
      supportB := e.lineEquiv.symm C.supportB
      supports_ne := fun h => C.supports_ne (e.lineEquiv.symm.injective h)
      onSupportA := fun i => (e.incident_iff _ _).mp (by simpa [a] using C.onSupportA i)
      onSupportB := fun i => (e.incident_iff _ _).mp (by simpa [b] using C.onSupportB i)
      crossLines12_ne := cross_ne C.crossLines12_ne
      crossLines13_ne := cross_ne C.crossLines13_ne
      crossLines23_ne := cross_ne C.crossLines23_ne }
  have meet_image {i j} (h : Q.join (C.distinctAB i j) ≠ Q.join (C.distinctAB j i)) :
      e.pointEquiv (P.meet (cross_ne h)) = Q.meet h := by
    have hm := (P.meet_eq_iff (cross_ne h) _).mp rfl
    apply (Q.meet_eq_iff h _).mpr
    exact ⟨join_image i j ▸ (e.incident_iff _ _).mpr hm.1,
      join_image j i ▸ (e.incident_iff _ _).mpr hm.2⟩
  have h := (e.collinear_iff _ _ _).mpr (hP C')
  change Q.toIncidenceStructure.Collinear
    (e.pointEquiv (P.meet (cross_ne C.crossLines12_ne)))
    (e.pointEquiv (P.meet (cross_ne C.crossLines13_ne)))
    (e.pointEquiv (P.meet (cross_ne C.crossLines23_ne))) at h
  rw [meet_image C.crossLines12_ne, meet_image C.crossLines13_ne,
    meet_image C.crossLines23_ne] at h
  exact h

section Coordinates

variable {D : Type*} [DivisionRing D]

local notation "Πᵣ" => rightPlane D
local notation "V" => (Fin 3 → D)

private def axisPoint (a b : D) : Πᵣ.Point :=
  Projectivization.mk Dᵐᵒᵖ ![1, a, b] (fun h => one_ne_zero (congrFun h 0))

private theorem axisPoint_injective {a b c d : D} (h : axisPoint a b = axisPoint c d) :
    a = c ∧ b = d := by
  unfold axisPoint at h
  obtain ⟨s, hs⟩ := (Projectivization.mk_eq_mk_iff' Dᵐᵒᵖ _ _ _ _).mp h
  have h0 := congrFun hs 0
  change 1 * unop s = 1 at h0
  have hs' : s = 1 := unop_injective (by simpa using h0)
  subst s
  rw [one_smul] at hs
  exact ⟨congrFun hs 1 |>.symm, congrFun hs 2 |>.symm⟩

private theorem mem_of_mk (L : Πᵣ.Line) (v : V) (hv : v ≠ 0) :
    Πᵣ.Incident (Projectivization.mk Dᵐᵒᵖ v hv) L ↔ v ∈ L.val :=
  Projective.mem_pointSet_mk L.val v hv

private theorem right_coordinate_finrank : finrank Dᵐᵒᵖ V = 3 := by
  simpa using finrank_eq_card_basis (rightBasis D)

private def coordinateLine (i : Fin 3) : Πᵣ.Line := by
  letI : Module.Finite Dᵐᵒᵖ V := Module.finite_of_finrank_eq_succ right_coordinate_finrank
  let f := LinearMap.proj (R := Dᵐᵒᵖ) (φ := fun _ : Fin 3 => D) i
  refine ⟨f.ker, ?_⟩
  have hr : f.range = ⊤ := LinearMap.range_eq_top.mpr (fun x => ⟨Pi.single i x, by simp [f]⟩)
  have h := f.finrank_range_add_finrank_ker
  have hD : finrank Dᵐᵒᵖ D = 1 :=
    (show D ≃ₗ[Dᵐᵒᵖ] Dᵐᵒᵖ from
      { toEquiv := opEquiv, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }).finrank_eq.trans
      (finrank_self _)
  rw [hr, finrank_top, hD, right_coordinate_finrank] at h
  omega

private theorem incident_coordinateLine (i : Fin 3) (v : V) (hv : v ≠ 0) :
    Πᵣ.Incident (Projectivization.mk Dᵐᵒᵖ v hv) (coordinateLine i) ↔ v i = 0 := by
  rw [mem_of_mk]
  rfl

private theorem join_spec {p q : Πᵣ.Point} (h : p ≠ q) (L : Πᵣ.Line) :
    L = Πᵣ.join h ↔ Πᵣ.Incident p L ∧ Πᵣ.Incident q L :=
  Πᵣ.toIncidenceStructure.join_eq_iff Πᵣ.unique_join h L

private theorem join_submodule {p q : Πᵣ.Point} (h : p ≠ q) :
    (Πᵣ.join h).val = p.submodule ⊔ q.submodule := by
  let : Module.Finite Dᵐᵒᵖ V := Module.finite_of_finrank_eq_succ right_coordinate_finrank
  let L : Πᵣ.Line := ⟨_, (Projective.line_through_points p q h).1⟩
  have hL : L = Πᵣ.join h := (join_spec h L).mpr ⟨le_sup_left, le_sup_right⟩
  exact congrArg Subtype.val hL.symm

private theorem cross_ne_of_support {a a' b b' : Πᵣ.Point} {L : Πᵣ.Line}
    (haa' : a ≠ a') (hab' : a ≠ b') (ha'b : a' ≠ b)
    (ha : Πᵣ.Incident a L) (ha' : Πᵣ.Incident a' L) (hb' : ¬ Πᵣ.Incident b' L) :
    Πᵣ.join hab' ≠ Πᵣ.join ha'b := by
  intro he
  have h₁ := (join_spec hab' _).mp rfl
  have h₂ := (join_spec ha'b _).mp rfl
  have hj : Πᵣ.join hab' = Πᵣ.join haa' := (join_spec haa' _).mpr ⟨h₁.1, he.symm ▸ h₂.1⟩
  exact hb' (((join_spec haa' L).mpr ⟨ha, ha'⟩).trans hj.symm ▸ h₁.2)

private theorem cross_span {a b : D} (h : axisPoint a 0 ≠ axisPoint 0 b) :
    (Πᵣ.join h).val = Submodule.span Dᵐᵒᵖ {![1, a, 0], ![1, 0, b]} := by
  rw [join_submodule h]
  unfold axisPoint
  rw [Projectivization.submodule_mk, Projectivization.submodule_mk, ← Submodule.span_union]
  simp [Set.pair_comm]

/-- A vector on the cross-line with first coordinate zero is a right multiple
of the difference of the two normalized endpoint vectors. -/
private theorem ideal_mem_cross {a b : D} (h : axisPoint a 0 ≠ axisPoint 0 b)
    (z : V) (hz : z 0 = 0) :
    z ∈ (Πᵣ.join h).val ↔ ∃ t : D, z 1 = -a * t ∧ z 2 = b * t := by
  rw [cross_span h, Submodule.mem_span_pair]
  constructor
  · rintro ⟨r, s, hs⟩
    have h0 := congrFun hs 0
    have h1 := congrFun hs 1
    have h2 := congrFun hs 2
    change 1 * unop r + 1 * unop s = z 0 at h0
    change a * unop r + 0 * unop s = z 1 at h1
    change 0 * unop r + b * unop s = z 2 at h2
    have hr : unop r = -unop s := eq_neg_of_add_eq_zero_left (by simpa [hz] using h0)
    exact ⟨unop s, by simpa [hr, neg_mul, mul_neg] using h1.symm, by simpa using h2.symm⟩
  · rintro ⟨t, h1, h2⟩
    refine ⟨op (-t), op t, ?_⟩
    funext i
    fin_cases i
    · change 1 * -t + 1 * t = z 0
      simp [hz]
    · change a * -t + 0 * t = z 1
      simp [h1, mul_neg, neg_mul]
    · change 0 * -t + b * t = z 2
      simp [h2]

omit [DivisionRing D] in
private theorem injective_triple {a b c : D} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

private def direction (x y : D) (hy : y ≠ 0) : Πᵣ.Point :=
  Projectivization.mk Dᵐᵒᵖ ![0, x, y] (fun h => hy (congrFun h 2))

private theorem direction_incident {a b x y : D} (hy : y ≠ 0)
    (h : axisPoint a 0 ≠ axisPoint 0 b) (t : D) (hx : x = -a * t) (he : y = b * t) :
    Πᵣ.Incident (direction x y hy) (Πᵣ.join h) := by
  unfold direction
  rw [mem_of_mk, ideal_mem_cross h _ rfl]
  exact ⟨t, hx, he⟩

private theorem right_scalars_commute (hP : Πᵣ.Pappian) (l m : D) : l * m = m * l := by
  classical
  by_contra hn
  have hl : l ≠ 0 := fun h => hn (by simp [h])
  have hm : m ≠ 0 := fun h => hn (by simp [h])
  have hl₁ : l ≠ 1 := fun h => hn (by simp [h])
  have hm₁ : m ≠ 1 := fun h => hn (by simp [h])
  have hlm₁ : l * m ≠ 1 := by
    intro h
    have hm' := (mul_eq_one_iff_inv_eq₀ hl).mp h
    exact hn (by rw [← hm', mul_inv_cancel₀ hl, inv_mul_cancel₀ hl])
  have hml₁ : m * l ≠ 1 := by
    intro h
    have hm' := (mul_eq_one_iff_eq_inv₀ hl).mp h
    exact hn (by rw [hm', mul_inv_cancel₀ hl, inv_mul_cancel₀ hl])

  let x : Fin 3 → D := ![1, l, l * m]
  let y : Fin 3 → D := ![m * l, m, 1]
  have x_ne (i : Fin 3) : x i ≠ 0 := by
    fin_cases i
    · exact one_ne_zero
    · exact hl
    · exact mul_ne_zero hl hm
  have y_ne (i : Fin 3) : y i ≠ 0 := by
    fin_cases i
    · exact mul_ne_zero hm hl
    · exact hm
    · exact one_ne_zero
  have hx : Function.Injective x := injective_triple hl₁.symm hlm₁.symm
    (fun h => hm₁ (mul_left_cancel₀ hl (h.symm.trans (mul_one l).symm)))
  have hy : Function.Injective y := injective_triple
    (fun h => hl₁ (mul_left_cancel₀ hm (h.trans (mul_one m).symm))) hml₁ hm₁

  let a (i : Fin 3) := axisPoint (x i) 0
  let b (i : Fin 3) := axisPoint 0 (y i)
  have ha : Function.Injective a := fun _ _ h => hx (axisPoint_injective h).1
  have hb : Function.Injective b := fun _ _ h => hy (axisPoint_injective h).2
  have hab (i j) : a i ≠ b j := fun h => x_ne i (axisPoint_injective h).1

  have ha_on (i) : Πᵣ.Incident (a i) (coordinateLine 2) :=
    (incident_coordinateLine 2 _ _).mpr rfl
  have hb_on (i) : Πᵣ.Incident (b i) (coordinateLine 1) :=
    (incident_coordinateLine 1 _ _).mpr rfl
  have hb_off (i) : ¬ Πᵣ.Incident (b i) (coordinateLine 2) :=
    fun h => y_ne i ((incident_coordinateLine 2 _ _).mp h)
  have hs : coordinateLine (D := D) 2 ≠ coordinateLine 1 := by
    intro h
    exact hb_off 0 (h.symm ▸ hb_on 0)
  have hcross (i j) (hij : i ≠ j) :
      Πᵣ.join (hab i j) ≠ Πᵣ.join (hab j i) :=
    cross_ne_of_support (fun h => hij (ha h)) (hab i j) (hab j i)
      (ha_on i) (ha_on j) (hb_off j)
  let C : PappusConfiguration Πᵣ :=
    { a := a, b := b, injectiveA := ha, injectiveB := hb, distinctAB := hab
      supportA := coordinateLine 2, supportB := coordinateLine 1, supports_ne := hs
      onSupportA := ha_on, onSupportB := hb_on
      crossLines12_ne := hcross 0 1 (by decide)
      crossLines13_ne := hcross 0 2 (by decide)
      crossLines23_ne := hcross 1 2 (by decide) }

  let p := direction (-1 : D) m hm
  let q := direction (-l) 1 one_ne_zero
  have hp : p = C.crossMeet12 := by
    apply (Πᵣ.meet_eq_iff C.crossLines12_ne p).mpr
    exact ⟨direction_incident hm (hab 0 1) 1 (by simp [x]) (by simp [y]),
      direction_incident hm (hab 1 0) l⁻¹
        (by
          change -1 = -l * l⁻¹
          rw [neg_mul, mul_inv_cancel₀ hl])
        (by change m = (m * l) * l⁻¹; rw [mul_assoc, mul_inv_cancel₀ hl, mul_one])⟩
  have hq : q = C.crossMeet23 := by
    apply (Πᵣ.meet_eq_iff C.crossLines23_ne q).mpr
    exact ⟨direction_incident one_ne_zero (hab 1 2) 1 (by simp [x]) (by simp [y]),
      direction_incident one_ne_zero (hab 2 1) m⁻¹
        (by change -l = -(l * m) * m⁻¹; rw [neg_mul, mul_assoc, mul_inv_cancel₀ hm, mul_one])
        (by change 1 = m * m⁻¹; rw [mul_inv_cancel₀ hm])⟩
  have hpq : p ≠ q := by
    intro he
    have hmk := he.symm
    change direction (-l) 1 one_ne_zero = direction (-1) m hm at hmk
    unfold direction at hmk
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' Dᵐᵒᵖ _ _ _ _).mp hmk
    have h1 := congrFun ht 1
    have h2 := congrFun ht 2
    change -1 * unop t = -l at h1
    change m * unop t = 1 at h2
    have ht' : unop t = l := by simpa using h1
    exact hml₁ (ht' ▸ h2)

  have hp_inf : Πᵣ.Incident p (coordinateLine 0) := (incident_coordinateLine 0 _ _).mpr rfl
  have hq_inf : Πᵣ.Incident q (coordinateLine 0) := (incident_coordinateLine 0 _ _).mpr rfl
  obtain ⟨L, hL₁, hL₂, hL₃⟩ := hP C
  have hL : L = coordinateLine 0 :=
    ((join_spec hpq L).mpr ⟨hp ▸ hL₁, hq ▸ hL₃⟩).trans
      ((join_spec hpq _).mpr ⟨hp_inf, hq_inf⟩).symm
  let r := C.crossMeet13
  let z := r.rep
  have hz : z ≠ 0 := r.rep_nonzero
  have hzr : Projectivization.mk Dᵐᵒᵖ z hz = r := r.mk_rep
  have hz₀ : z 0 = 0 := (incident_coordinateLine 0 z hz).mp (hzr.symm ▸ hL ▸ hL₂)
  have hr := (Πᵣ.meet_eq_iff C.crossLines13_ne r).mp rfl
  have hz_first : z ∈ (Πᵣ.join (hab 0 2)).val :=
    (mem_of_mk _ z hz).mp (hzr.symm ▸ hr.1)
  have hz_second : z ∈ (Πᵣ.join (hab 2 0)).val :=
    (mem_of_mk _ z hz).mp (hzr.symm ▸ hr.2)
  obtain ⟨s, hs₁, hs₂⟩ := (ideal_mem_cross (hab 0 2) z hz₀).mp hz_first
  obtain ⟨t, ht₁, ht₂⟩ := (ideal_mem_cross (hab 2 0) z hz₀).mp hz_second
  change z 1 = -1 * s at hs₁
  change z 2 = 1 * s at hs₂
  change z 1 = -(l * m) * t at ht₁
  change z 2 = (m * l) * t at ht₂
  have ht : t ≠ 0 := by
    intro h
    apply hz
    funext i
    fin_cases i
    · exact hz₀
    · simpa [h] using ht₁
    · simpa [h] using ht₂
  have hfirst : s = (l * m) * t := by
    simpa only [neg_mul, one_mul, neg_inj] using hs₁.symm.trans ht₁
  have hsecond : s = (m * l) * t := by simpa only [one_mul] using hs₂.symm.trans ht₂
  exact hn (mul_right_cancel₀ ht (hfirst.symm.trans hsecond))

end Coordinates

/-- Every division ring coordinatizing a Pappian projective plane is commutative. -/
theorem scalars_commute_of_pappian : CoordinateCommutativitySpec.scalarsCommute := by
  intro D _ P hP e
  exact right_scalars_commute (pappian_of_iso (Q := rightPlane D) e hP)

end JointGeometry.CoordinatePlane
