import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_D03_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_RealizationEquations
import Mathlib.Algebra.MvPolynomial.CommRing

namespace JointGeometry.ProjectiveRealization

open RealizationSpec RealizationEquationsSpec ProjectiveRealizationSpec
open RealizationEquations (assignment_representable constraints_correct
  conjunctive_correct satisfies_iff_isRealization)
open MvPolynomial

theorem realizable_iff_satisfiable : realizableIffSatisfiable := by
  intro F P L _ S _ _ G
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨p, l, rfl⟩ := assignment_representable a
    exact ⟨valuation (fun i => (p i).val) (fun j => (l j).val),
      (satisfies_iff_isRealization G p l).mpr ha⟩
  · rintro ⟨x, hx⟩
    let p : P → Coordinates F := fun i k => x (Sum.inl i, k)
    let l : L → Coordinates F := fun j k => x (Sum.inr j, k)
    have hx' : valuation p l = x := by
      funext ⟨a, k⟩
      cases a <;> rfl
    rw [← hx'] at hx
    obtain ⟨hp, hl, ha⟩ := (constraints_correct G p l).mp hx
    exact ⟨_, ha⟩

theorem realizable_iff_equations : realizableIffEquations := by
  intro F P L _ S _ _ G
  rw [realizable_iff_satisfiable G]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz⟩ := (conjunctive_correct S.subtype x (constraints G)).mp hx
    exact ⟨Sum.elim x z, hz⟩
  · rintro ⟨x, hx⟩
    refine ⟨x ∘ Sum.inl, (conjunctive_correct S.subtype _ (constraints G)).mpr
      ⟨x ∘ Sum.inr, ?_⟩⟩
    have h : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
      funext i
      cases i <;> rfl
    simpa only [h] using hx

section Orientation

variable {F P L A : Type*} [Field F] [CommRing A]
variable (chart : OrientedChart F) (b : A →+* F) (m : Fin 3 → Fin 3 → A)
variable (hm : ∀ k j, b (m k j) = chartMatrix chart k j)

private theorem chart_apply (v : Coordinates F) (k : Fin 3) :
    chart v k = ∑ j, chartMatrix chart k j * v j := by
  have hv : v = ∑ j, v j • Pi.single j (1 : F) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · simp
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    chartMatrix, mul_comm]

include hm

private theorem eval_chartCoordinate (p : P → Coordinates F) (l : L → Coordinates F)
    (i : P) (k : Fin 3) :
    (chartCoordinate (L := L) m i k).eval₂ b (valuation p l) = chart (p i) k := by
  rw [chart_apply]
  simp [chartCoordinate, hm, valuation, eval₂_mul]

private theorem eval_orientationDet (p : P → Coordinates F) (l : L → Coordinates F)
    (q : OrientationConstraint P) :
    (Matrix.det ![chartCoordinate (L := L) m q.first, chartCoordinate m q.second,
      chartCoordinate m q.third]).eval₂ b (valuation p l) =
    Matrix.det ![chart (p q.first), chart (p q.second), chart (p q.third)] := by
  let M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Variables P L) A) :=
    Matrix.of ![chartCoordinate m q.first, chartCoordinate m q.second, chartCoordinate m q.third]
  change eval₂Hom b (valuation p l) M.det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  fin_cases i <;> simp [M, RingHom.mapMatrix_apply, eval_chartCoordinate chart b m hm]

omit hm

private theorem normalized_unique {a : Point F} {u v : Coordinates F}
    (hu : IsNormalizedRepresentative chart a u) (hv : IsNormalizedRepresentative chart a v) :
    u = v := by
  obtain ⟨hu, hu1, heu⟩ := hu
  obtain ⟨hv, hv1, hev⟩ := hv
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F u v hu hv).mp (heu.symm.trans hev)
  have hc1 : c = 1 := by
    have h := congrFun hc 2
    simpa [hu1, hv1] using h
  simpa [hc1] using hc.symm

private theorem chart_rep {a : Point F} {u : Coordinates F}
    (h : IsNormalizedRepresentative chart a u) :
    ∃ w : NonzeroCoordinates F, pointOfCoordinates w = a ∧ chart w.val = u := by
  obtain ⟨hu, _, he⟩ := h
  have hw : chart.symm u ≠ 0 := fun hz => hu (by simpa using congrArg chart hz)
  refine ⟨⟨chart.symm u, hw⟩, ?_, chart.apply_symm_apply u⟩
  apply (Projectivization.map_injective chart.toLinearMap chart.injective)
  change ProjectiveSpec.projectivity chart (pointOfCoordinates ⟨chart.symm u, hw⟩) =
    ProjectiveSpec.projectivity chart a
  rw [he]
  simp [ProjectiveSpec.projectivity, pointOfCoordinates, Projectivization.map_mk]

private theorem normalized_of_last_eq_one (w : NonzeroCoordinates F)
    (h : chart w.val 2 = 1) :
    IsNormalizedRepresentative chart (pointOfCoordinates w) (chart w.val) := by
  have hw : chart w.val ≠ 0 := fun hz => w.property (chart.injective (by simpa using hz))
  exact ⟨hw, h, rfl⟩


include hm

variable [LinearOrder F] [IsStrictOrderedRing F]

private theorem satisfiesOrientation_iff (p : P → Coordinates F) (l : L → Coordinates F)
    (signs : List (OrientationConstraint P)) :
    SatisfiesOrientation b (valuation p l) m signs ↔
      ∀ q ∈ signs, chart (p q.first) 2 = 1 ∧ chart (p q.second) 2 = 1 ∧
        chart (p q.third) 2 = 1 ∧
        SignType.sign (Matrix.det ![chart (p q.first), chart (p q.second), chart (p q.third)]) =
          q.sign := by
  simp only [SatisfiesOrientation, normalizationEquations, orientationTests,
    List.forall_mem_flatMap, List.forall_mem_map, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, eval₂_sub, eval₂_one,
    eval_chartCoordinate chart b m hm, sub_eq_zero, eval_orientationDet chart b m hm]
  constructor
  · rintro ⟨hn, hs⟩ q hq
    exact ⟨(hn q hq).1, (hn q hq).2.1, (hn q hq).2.2, hs q hq⟩
  · intro h
    exact ⟨fun q hq => ⟨(h q hq).1, (h q hq).2.1, (h q hq).2.2.1⟩,
      fun q hq => (h q hq).2.2.2⟩

end Orientation

theorem oriented_assignment_iff : orientedAssignmentIff := by
  intro F P L A _ _ _ S _ _ _ G chart signs b m hm a
  classical
  constructor
  · rintro ⟨ha, hs⟩
    obtain ⟨p₀, l, h₀⟩ := assignment_representable a
    have hp₀ (i : P) : pointOfCoordinates (p₀ i) = a.point i :=
      congrArg (fun a : Assignment F P L => a.point i) h₀
    have hl (j : L) : lineOfCoordinates (l j) = a.line j :=
      congrArg (fun a : Assignment F P L => a.line j) h₀
    have hp (i : P) : ∃ w : NonzeroCoordinates F,
        pointOfCoordinates w = a.point i ∧
          ∀ u, IsNormalizedRepresentative chart (a.point i) u → chart w.val = u := by
      by_cases h : ∃ u, IsNormalizedRepresentative chart (a.point i) u
      · obtain ⟨u, hu⟩ := h
        obtain ⟨w, hwa, hwu⟩ := chart_rep chart hu
        exact ⟨w, hwa, fun v hv => hwu.trans (normalized_unique chart hu hv)⟩
      · exact ⟨p₀ i, hp₀ i, fun u hu => (h ⟨u, hu⟩).elim⟩
    choose p hpa hpu using hp
    have hpa' : assignmentOfCoordinates p l = a := by
      cases a with
      | mk ap al =>
        change Assignment.mk (fun i => pointOfCoordinates (p i))
          (fun j => lineOfCoordinates (l j)) = Assignment.mk ap al
        rw [funext hpa, funext hl]
    have ha' : IsRealization G (assignmentOfCoordinates p l) := by
      rwa [hpa']
    refine ⟨p, l, hpa', (satisfies_iff_isRealization G p l).mpr ha', ?_⟩
    apply (satisfiesOrientation_iff chart b m hm _ _ signs).mpr
    intro q hq
    obtain ⟨u, v, w, hu, hv, hw, hd⟩ := hs q hq
    rw [hpu q.first u hu, hpu q.second v hv, hpu q.third w hw]
    exact ⟨hu.choose_spec.1, hv.choose_spec.1, hw.choose_spec.1, hd⟩
  · rintro ⟨p, l, rfl, ha, hs⟩
    refine ⟨(satisfies_iff_isRealization G p l).mp ha, fun q hq => ?_⟩
    obtain ⟨hu, hv, hw, hd⟩ := (satisfiesOrientation_iff chart b m hm _ _ signs).mp hs q hq
    exact ⟨_, _, _, normalized_of_last_eq_one chart (p q.first) hu,
      normalized_of_last_eq_one chart (p q.second) hv,
      normalized_of_last_eq_one chart (p q.third) hw, hd⟩

theorem oriented_realizable_iff_satisfiable : orientedRealizableIffSatisfiable := by
  intro F P L _ _ _ S _ _ G chart signs
  have h (a : Assignment F P L) :=
    oriented_assignment_iff G chart signs (RingHom.id F) (chartMatrix chart) (fun _ _ => rfl) a
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨p, l, _, hp, hs⟩ := (h a).mp ha
    exact ⟨_, hp, hs⟩
  · rintro ⟨x, hx, hs⟩
    let p : P → Coordinates F := fun i k => x (Sum.inl i, k)
    let l : L → Coordinates F := fun j k => x (Sum.inr j, k)
    have hx' : valuation p l = x := by
      funext ⟨a, k⟩
      cases a <;> rfl
    rw [← hx'] at hx hs
    obtain ⟨hp, hl, _⟩ := (constraints_correct G p l).mp hx
    exact ⟨_, (h _).mpr ⟨(fun i => ⟨p i, hp i⟩), (fun j => ⟨l j, hl j⟩), rfl, hx, hs⟩⟩

end JointGeometry.ProjectiveRealization
