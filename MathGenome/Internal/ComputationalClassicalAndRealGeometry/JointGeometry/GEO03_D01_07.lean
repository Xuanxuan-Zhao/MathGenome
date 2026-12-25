import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Configurations
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_D01_06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_D01_07

namespace JointGeometry.HallPlane

open HallPlaneSpec (W matrices)

def slopes : Set (W →ₗ[ZMod 3] W) := HallPlaneSpec.slopesValue

private theorem det_sub_ne_zero :
    ∀ i j : Fin 9, i ≠ j → (matrices i - matrices j).det ≠ 0 := by
  simp only [Matrix.det_fin_two]
  decide

private def slope (i : Fin 9) : slopes :=
  ⟨(matrices i).toLin', ⟨i, rfl⟩⟩

private theorem slope_injective : Function.Injective slope := by
  intro i j h
  by_contra hne
  have hm : matrices i = matrices j :=
    Matrix.toLin'.injective (congrArg Subtype.val h)
  exact det_sub_ne_zero i j hne (by rw [hm, sub_self, Matrix.det_zero])

private theorem slopes_card : Nat.card slopes = 9 := by
  have hs : Function.Surjective slope := by
    rintro ⟨m, i, rfl⟩
    exact ⟨i, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective slope ⟨slope_injective, hs⟩)).symm.trans
    (Nat.card_fin 9)

private theorem invertible_differences : GraphSpread.InvertibleDifferences slopes := by
  rintro ⟨m, i, rfl⟩ ⟨n, j, rfl⟩ h
  have hij : i ≠ j := fun e => h (congrArg slope e)
  change Function.Bijective
    (⇑((matrices i).toLin' - (matrices j).toLin'))
  rw [← map_sub]
  change Function.Bijective (matrices i - matrices j).mulVec
  have hunit : IsUnit (matrices i - matrices j) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_sub_ne_zero i j hij))
  exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr hunit,
    Matrix.mulVec_surjective_iff_isUnit.mpr hunit⟩


/-- Ordinary lines with their slopes numbered by the matrix table. -/
private abbrev LineCode := W ⊕ (Fin 9 × W)

private def affineLine : LineCode → GraphSpread.Line (ZMod 3) W slopes
  | .inl a => .inl a
  | .inr (i, b) => .inr (slope i, b)

private theorem affineLine_injective : Function.Injective affineLine := by
  rintro (a | ⟨i, b⟩) (c | ⟨j, d⟩) h
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · cases h
  · cases h
  · obtain ⟨hs, hb⟩ := Prod.mk.inj (Sum.inr.inj h)
    exact congrArg Sum.inr (Prod.ext (slope_injective hs) hb)

private def onLine (p : W × W) : LineCode → Prop
  | .inl a => p.1 = a
  | .inr (i, b) => p.2 = (matrices i).mulVec p.1 + b

private instance (p : W × W) (l : LineCode) : Decidable (onLine p l) := by
  cases l <;> unfold onLine <;> infer_instance

private def coordinates (x₁ x₂ y₁ y₂ : ZMod 3) : W × W :=
  (![x₁, x₂], ![y₁, y₂])

private theorem completion_not_desarguesian (A : AffinePlane)
    (hA : A.toIncidenceStructure = GraphSpread.incidence (ZMod 3) W slopes)
    (P : ProjectivePlane) (hP : P.toIncidenceStructure = A.completionIncidence) :
    ¬ P.Desarguesian := by
  obtain ⟨I, hJoin, hParallel, hTriangle⟩ := A
  change I = GraphSpread.incidence (ZMod 3) W slopes at hA
  subst I
  obtain ⟨J, hPJ, hPM, hPQ⟩ := P
  change J = (AffinePlane.mk _ hJoin hParallel hTriangle).completionIncidence at hP
  subst J
  let P : ProjectivePlane := ⟨_, hPJ, hPM, hPQ⟩
  change ¬ P.Desarguesian
  let point : W × W → P.Point := Sum.inl
  let line : LineCode → P.Line := fun l => some (affineLine l)
  have point_inj : Function.Injective point := fun _ _ h => Sum.inl.inj h
  have line_inj : Function.Injective line := fun _ _ h =>
    affineLine_injective (Option.some.inj h)
  have incident (p : W × W) (l : LineCode) :
      P.Incident (point p) (line l) ↔ onLine p l := by
    rcases l with a | ⟨i, b⟩ <;> rfl
  have joins {p q : W × W} (hne : point p ≠ point q) (l : LineCode)
      (hp : onLine p l) (hq : onLine q l) : P.join hne = line l :=
    ((P.toIncidenceStructure.join_eq_iff P.unique_join hne (line l)).2
      ⟨(incident p l).2 hp, (incident q l).2 hq⟩).symm
  have not_collinear {p q r : W × W} (hne : point p ≠ point q) (l : LineCode)
      (hp : onLine p l) (hq : onLine q l) (hr : ¬ onLine r l) :
      ¬ P.toIncidenceStructure.Collinear (point p) (point q) (point r) := by
    rintro ⟨m, hpm, hqm, hrm⟩
    have hm : m = line l :=
      ((P.toIncidenceStructure.join_eq_iff P.unique_join hne m).2 ⟨hpm, hqm⟩).trans
        (joins hne l hp hq)
    exact hr ((incident r l).1 (hm ▸ hrm))
  have meet_at {l m : P.Line} (hne : l ≠ m) {lc mc : LineCode}
      (hl : l = line lc) (hm : m = line mc)
      (p : W × W) (hp : onLine p lc) (hq : onLine p mc) :
      P.meet hne = point p := by
    symm
    apply (P.meet_eq_iff hne (point p)).2
    exact ⟨hl.symm ▸ (incident p lc).2 hp, hm.symm ▸ (incident p mc).2 hq⟩

  let p := coordinates 1 0 1 1
  let q := coordinates 2 1 1 1
  let r := coordinates 1 0 1 0
  let p' := coordinates 1 2 0 2
  let q' := coordinates 1 2 2 2
  let r' := coordinates 2 2 2 2
  let s₁ : LineCode := .inr (0, ![1, 1])
  let s₂ : LineCode := .inl ![1, 0]
  let s₃ : LineCode := .inr (8, ![0, 1])
  let t₁ : LineCode := .inl ![1, 2]
  let t₂ : LineCode := .inr (2, ![1, 1])
  let t₃ : LineCode := .inr (0, ![2, 2])
  have triangle₁ : P.toIncidenceStructure.Triangle (point p) (point q) (point r) :=
    ⟨point_inj.ne (by decide), point_inj.ne (by decide), point_inj.ne (by decide),
      not_collinear (point_inj.ne (by decide)) s₁ (by decide) (by decide) (by decide)⟩
  have triangle₂ : P.toIncidenceStructure.Triangle (point p') (point q') (point r') :=
    ⟨point_inj.ne (by decide), point_inj.ne (by decide), point_inj.ne (by decide),
      not_collinear (point_inj.ne (by decide)) t₁ (by decide) (by decide) (by decide)⟩
  have js₁ := joins triangle₁.1 s₁ (by decide) (by decide)
  have js₂ := joins triangle₁.2.1 s₂ (by decide) (by decide)
  have js₃ := joins triangle₁.2.2.1 s₃ (by decide) (by decide)
  have jt₁ := joins triangle₂.1 t₁ (by decide) (by decide)
  have jt₂ := joins triangle₂.2.1 t₂ (by decide) (by decide)
  have jt₃ := joins triangle₂.2.2.1 t₃ (by decide) (by decide)
  let C : DesarguesConfiguration P :=
    { a₁ := point p, a₂ := point q, a₃ := point r
      b₁ := point p', b₂ := point q', b₃ := point r'
      triangleA := triangle₁
      triangleB := triangle₂
      distinct₁ := point_inj.ne (by decide)
      distinct₂ := point_inj.ne (by decide)
      distinct₃ := point_inj.ne (by decide)
      sides12_ne := by rw [js₁, jt₁]; exact line_inj.ne (by decide)
      sides13_ne := by rw [js₂, jt₂]; exact line_inj.ne (by decide)
      sides23_ne := by rw [js₃, jt₃]; exact line_inj.ne (by decide) }

  let o := coordinates 0 0 0 0
  let u₁ : LineCode := .inr (3, ![0, 0])
  let u₂ : LineCode := .inr (5, ![0, 0])
  let u₃ : LineCode := .inr (1, ![0, 0])
  have perspective : C.PerspectiveFrom (point o) :=
    ⟨(joins C.distinct₁ u₁ (by decide) (by decide)).symm ▸ (incident o u₁).2 (by decide),
      (joins C.distinct₂ u₂ (by decide) (by decide)).symm ▸ (incident o u₂).2 (by decide),
      (joins C.distinct₃ u₃ (by decide) (by decide)).symm ▸ (incident o u₃).2 (by decide)⟩

  let x := coordinates 1 2 1 1
  let y := coordinates 1 0 0 1
  let z := coordinates 2 0 2 2
  have mx : C.sideMeet12 = point x := meet_at C.sides12_ne js₁ jt₁ x (by decide) (by decide)
  have my : C.sideMeet13 = point y := meet_at C.sides13_ne js₂ jt₂ y (by decide) (by decide)
  have mz : C.sideMeet23 = point z := meet_at C.sides23_ne js₃ jt₃ z (by decide) (by decide)
  intro hDesargues
  have hCol := hDesargues C ⟨point o, perspective⟩
  rw [mx, my, mz] at hCol
  let axis : LineCode := .inr (6, ![0, 0])
  exact not_collinear (point_inj.ne (by decide)) axis (by decide) (by decide) (by decide) hCol

/-- The projective completion of the specified Hall graph spread has order nine
and fails Desargues's theorem. -/
theorem order_nine_non_desarguesian :
    ∃ A : AffinePlane,
      A.toIncidenceStructure = GraphSpread.incidence (ZMod 3) W slopes ∧
      ∃ P : ProjectivePlane,
        P.toIncidenceStructure = A.completionIncidence ∧
        ∃ hP : Finite P.Point, Finite P.Line ∧
          @ProjectivePlane.HasOrder P hP 9 ∧ ¬ P.Desarguesian := by
  have hW : Nat.card W = 9 := by
    rw [Nat.card_eq_fintype_card]
    decide
  obtain ⟨A, hA, P, hP, hf, hLines, hOrder⟩ :=
    GraphSpread.exists_completion_of_order slopes 9 (by decide) hW slopes_card
      invertible_differences
  exact ⟨A, hA, P, hP, hf, hLines, hOrder, completion_not_desarguesian A hA P hP⟩

end JointGeometry.HallPlane
