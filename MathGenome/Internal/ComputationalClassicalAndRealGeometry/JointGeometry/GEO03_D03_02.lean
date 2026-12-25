import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_JoinProgram
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_D03_02
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace JointGeometry.FramedArithmetic

open JoinProgramSpec
open FramedArithmeticSpec (Coordinates Computes frameSetup horizontalIdeal verticalIdeal)

abbrev affinePoint := @FramedArithmeticSpec.affinePoint
abbrev additionProgram := FramedArithmeticSpec.additionProgram
abbrev multiplicationProgram := FramedArithmeticSpec.multiplicationProgram

variable {F : Type*} [Field F]

open private normalized_frame_basis from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_04

private theorem frame_coordinates (frame : Frame F) :
    ∃ e : Coordinates F, ∀ i, frame.val i =
      (![affinePoint e 0 0, horizontalIdeal e, verticalIdeal e, affinePoint e 1 1] :
        Fin 4 → Point F) i := by
  have hf : Projective.IsFrame (n := 2) frame.val :=
    ⟨by decide, by simp, fun j => Projectivization.independent_iff.mpr (frame.property j)⟩
  obtain ⟨b, hs, hb, hlast⟩ := normalized_frame_basis hf
  let c := Pi.basisFun F (Fin 3)
  let σ : Fin 3 ≃ Fin 3 := (Equiv.swap 0 2).trans (Equiv.swap 0 1)
  let f := b.equiv c σ
  let e := f.symm
  let v : Fin 3 → Fin 3 → F := ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
  have hv (i : Fin 3) : f (b i) = v i := by
    rw [Module.Basis.equiv_apply]
    change (Pi.basisFun F (Fin 3)) (σ i) = v i
    rw [Pi.basisFun_apply]
    fin_cases i <;> ext j <;> fin_cases j <;> simp [σ, v, Equiv.swap_apply_def]
  have he (i : Fin 3) : e (v i) = b i := f.symm_apply_eq.mpr (hv i).symm
  have hsum : f (∑ i, b i) = ![1, 1, 1] := by
    rw [map_sum]
    simp only [hv]
    change (∑ i : Fin 3, v i) = _
    rw [Fin.sum_univ_three]
    ext j
    fin_cases j <;> simp [v]
  have heS : e ![1, 1, 1] = ∑ i, b i := f.symm_apply_eq.mpr hsum.symm
  refine ⟨e, fun i => ?_⟩
  fin_cases i
  · change frame.val (Fin.castSucc (0 : Fin 3)) = affinePoint e 0 0
    refine (hb 0).symm |>.trans ?_
    change _ = Projective.projectivity e (Projectivization.mk F _ _)
    rw [Projective.projectivity_mk]
    exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, by simpa [v] using he 0⟩
  · change frame.val (Fin.castSucc (1 : Fin 3)) = horizontalIdeal e
    refine (hb 1).symm |>.trans ?_
    change _ = Projective.projectivity e (Projectivization.mk F _ _)
    rw [Projective.projectivity_mk]
    exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, by simpa [v] using he 1⟩
  · change frame.val (Fin.castSucc (2 : Fin 3)) = verticalIdeal e
    refine (hb 2).symm |>.trans ?_
    change _ = Projective.projectivity e (Projectivization.mk F _ _)
    rw [Projective.projectivity_mk]
    exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, by simpa [v] using he 2⟩
  · change frame.val (Fin.last 3) = affinePoint e 1 1
    refine hlast.symm |>.trans ?_
    change _ = Projective.projectivity e (Projectivization.mk F _ _)
    rw [Projective.projectivity_mk]
    exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, by simpa using heS⟩

private def covector (a b c : F) : (Fin 3 → F) →ₗ[F] F :=
  a • LinearMap.proj 0 + b • LinearMap.proj 1 + c • LinearMap.proj 2

private def equation (e : Coordinates F) (a b c : F)
    (h : a = 1 ∨ b = 1 ∨ c = 1) : Line F := by
  let f := (covector a b c).comp e.symm.toLinearMap
  have hsurj : Function.Surjective f := by
    intro t
    rcases h with h | h | h
    · exact ⟨e ![t, 0, 0], by simp [f, covector, h]⟩
    · exact ⟨e ![0, t, 0], by simp [f, covector, h]⟩
    · exact ⟨e ![0, 0, t], by simp [f, covector, h]⟩
  refine ⟨LinearMap.ker f, ?_⟩
  change Module.finrank F (LinearMap.ker f) = 2
  have hr := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj] at hr
  simp at hr
  omega

private abbrev xLine (e : Coordinates F) (b c : F) := equation e 1 b c (Or.inl rfl)
private abbrev yLine (e : Coordinates F) (c : F) := equation e 0 1 c (Or.inr (Or.inl rfl))
private abbrev zLine (e : Coordinates F) := equation e 0 0 1 (Or.inr (Or.inr rfl))

private def direction (e : Coordinates F) (b : F) : Point F :=
  Projective.projectivity e (Projectivization.mk F ![b, -1, 0]
    (fun h => neg_ne_zero.mpr one_ne_zero (congrFun h (1 : Fin 3))))

private theorem incident_homogeneous (e : Coordinates F) (v : Fin 3 → F) (hv : v ≠ 0)
    (a b c : F) (h : a = 1 ∨ b = 1 ∨ c = 1) :
    Incident (Projective.projectivity e (Projectivization.mk F v hv)) (equation e a b c h)
      ↔ a * v 0 + b * v 1 + c * v 2 = 0 := by
  rw [Projective.projectivity_mk]
  change (Projectivization.mk F (e v) _).submodule ≤ (equation e a b c h).val ↔ _
  rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
  simp [equation, covector]

private theorem incident_affine (e : Coordinates F) (x y a b c : F)
    (h : a = 1 ∨ b = 1 ∨ c = 1) :
    Incident (affinePoint e x y) (equation e a b c h) ↔ a * x + b * y + c = 0 := by
  simpa [FramedArithmeticSpec.affinePoint] using incident_homogeneous e ![x, y, 1] (fun hv =>
    one_ne_zero (congrFun hv (2 : Fin 3))) a b c h

private theorem incident_horizontal (e : Coordinates F) (a b c : F)
    (h : a = 1 ∨ b = 1 ∨ c = 1) :
    Incident (horizontalIdeal e) (equation e a b c h) ↔ a = 0 := by
  simpa [horizontalIdeal] using incident_homogeneous e ![1, 0, 0] (fun hv =>
    one_ne_zero (congrFun hv (0 : Fin 3))) a b c h

private theorem incident_vertical (e : Coordinates F) (a b c : F)
    (h : a = 1 ∨ b = 1 ∨ c = 1) :
    Incident (verticalIdeal e) (equation e a b c h) ↔ b = 0 := by
  simpa [verticalIdeal] using incident_homogeneous e ![0, 1, 0] (fun hv =>
    one_ne_zero (congrFun hv (1 : Fin 3))) a b c h

private theorem incident_direction (e : Coordinates F) (s a b c : F)
    (h : a = 1 ∨ b = 1 ∨ c = 1) :
    Incident (direction e s) (equation e a b c h) ↔ a * s - b = 0 := by
  simpa [direction, sub_eq_add_neg] using incident_homogeneous e ![s, -1, 0] (fun hv =>
    neg_ne_zero.mpr one_ne_zero (congrFun hv (1 : Fin 3))) a b c h

local macro "incidence" : tactic =>
  `(tactic| (simp [xLine, yLine, zLine, incident_affine, incident_horizontal,
    incident_vertical, incident_direction] <;> ring))

private theorem point_ne_of_incidence {P Q : Point F} {L : Line F}
    (hP : Incident P L) (hQ : ¬ Incident Q L) : P ≠ Q :=
  fun h => hQ (h ▸ hP)

private theorem line_ne_of_incidence {L M : Line F} {P : Point F}
    (hL : Incident P L) (hM : ¬ Incident P M) : L ≠ M :=
  fun h => hM (h ▸ hL)

private theorem chart_coordinates (e : Coordinates F) :
    ∃ chart : (F × F) ≃ {p : Point F // ¬ Incident p (zLine e)},
      ∀ x y, (chart (x, y)).val = affinePoint e x y := by
  let f : (F × F) → {p : Point F // ¬ Incident p (zLine e)} :=
    fun xy => ⟨affinePoint e xy.1 xy.2, by incidence⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨x, y⟩ ⟨x', y'⟩ heq
      have heq : affinePoint e x y = affinePoint e x' y' := congrArg Subtype.val heq
      unfold affinePoint FramedArithmeticSpec.affinePoint at heq
      have heq' := (Projective.projectivity_bijective e).1 heq
      obtain ⟨s, hs⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp heq'
      have hs1 : s = 1 := by simpa using congrFun hs (2 : Fin 3)
      have hx : x' = x := by simpa [hs1] using congrFun hs (0 : Fin 3)
      have hy : y' = y := by simpa [hs1] using congrFun hs (1 : Fin 3)
      exact Prod.ext hx.symm hy.symm
    · rintro ⟨p, hp⟩
      obtain ⟨q, rfl⟩ := (Projective.projectivity_bijective e).2 p
      induction q using Projectivization.ind with
      | h v hv =>
        have hz : v 2 ≠ 0 := by
          intro hz
          apply hp
          rw [zLine, incident_homogeneous]
          simp [hz]
        refine ⟨(v 0 / v 2, v 1 / v 2), Subtype.ext ?_⟩
        change affinePoint e (v 0 / v 2) (v 1 / v 2) =
          Projective.projectivity e (Projectivization.mk F v hv)
        unfold affinePoint FramedArithmeticSpec.affinePoint
        apply congrArg (Projective.projectivity e)
        apply (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr
        refine ⟨(v 2)⁻¹, ?_⟩
        ext i
        fin_cases i <;> simp [div_eq_mul_inv, mul_comm, hz]
  exact ⟨Equiv.ofBijective f hbij, fun _ _ => rfl⟩

-- At each step the extra witness distinguishes the operands by incidence.
local macro "join_step " P:term:arg Q:term:arg L:term:arg " using " M:term : tactic =>
  `(tactic| (
    refine ⟨?_, $L, ?_, ?_, ?_⟩
    · change $P ≠ $Q
      first
      | apply point_ne_of_incidence (L := $M) <;> incidence
      | apply Ne.symm; apply point_ne_of_incidence (L := $M) <;> incidence
    · exact (show Incident $P $L by incidence)
    · exact (show Incident $Q $L by incidence)))

local macro "meet_step " L:term:arg M:term:arg P:term:arg " using " Q:term : tactic =>
  `(tactic| (
    refine ⟨?_, $P, ?_, ?_, ?_⟩
    · change $L ≠ $M
      first
      | apply line_ne_of_incidence (P := $Q) <;> incidence
      | apply Ne.symm; apply line_ne_of_incidence (P := $Q) <;> incidence
    · exact (show Incident $P $L by incidence)
    · exact (show Incident $P $M by incidence)))

private abbrev startPoints (e : Coordinates F) (a b : F) : Fin 6 → Point F :=
  ![affinePoint e 0 0, horizontalIdeal e, verticalIdeal e, affinePoint e 1 1,
    affinePoint e a 0, affinePoint e b 0]

private abbrev setupPoints (e : Coordinates F) (a b : F) : Fin 9 → Point F :=
  Fin.snoc (Fin.snoc (Fin.snoc (startPoints e a b) (affinePoint e 1 0))
    (affinePoint e 0 1)) (direction e 1)

private abbrev setupLines (e : Coordinates F) : Fin 6 → Line F :=
  Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0
    (zLine e)) (yLine e 0)) (xLine e 0 0)) (xLine e 0 (-1))) (yLine e (-1)))
    (xLine e 1 (-1))

private theorem run_frameSetup (e : Coordinates F) (a b : F) {p l : Nat}
    (rest : Program 9 6 p l) (points : Fin p → Point F) (lines : Fin l → Line F)
    (h : Runs rest (setupPoints e a b) (setupLines e) points lines) :
    Runs (frameSetup rest) (startPoints e a b) Fin.elim0 points lines := by
  join_step (horizontalIdeal e) (verticalIdeal e) (zLine e) using yLine e 0
  join_step (affinePoint e 0 0) (horizontalIdeal e) (yLine e 0) using zLine e
  join_step (affinePoint e 0 0) (verticalIdeal e) (xLine e 0 0) using zLine e
  join_step (affinePoint e 1 1) (verticalIdeal e) (xLine e 0 (-1)) using zLine e
  meet_step (xLine e 0 (-1)) (yLine e 0) (affinePoint e 1 0) using horizontalIdeal e
  join_step (affinePoint e 1 1) (horizontalIdeal e) (yLine e (-1)) using zLine e
  meet_step (yLine e (-1)) (xLine e 0 0) (affinePoint e 0 1) using verticalIdeal e
  join_step (affinePoint e 1 0) (affinePoint e 0 1) (xLine e 1 (-1)) using xLine e 0 0
  meet_step (xLine e 1 (-1)) (zLine e) (direction e 1) using affinePoint e 1 0
  exact h

private theorem run_addition (e : Coordinates F) (a b : F) :
    ∃ points lines, Runs additionProgram (startPoints e a b) Fin.elim0 points lines ∧
      points 11 = affinePoint e (a + b) 0 := by
  let transferred := affinePoint e 0 b
  let corner := affinePoint e a b
  let output := affinePoint e (a + b) 0
  let transfer := xLine e 1 (-b)
  let vertical := xLine e 0 (-a)
  let horizontal := yLine e (-b)
  let diagonal := xLine e 1 (-(a + b))
  refine ⟨Fin.snoc (Fin.snoc (Fin.snoc (setupPoints e a b) transferred) corner) output,
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (setupLines e)
      transfer) vertical) horizontal) diagonal, ?_, rfl⟩
  unfold additionProgram FramedArithmeticSpec.additionProgram
  apply run_frameSetup
  join_step (affinePoint e b 0) (direction e 1) (xLine e 1 (-b)) using zLine e
  meet_step (xLine e 1 (-b)) (xLine e 0 0) (affinePoint e 0 b) using verticalIdeal e
  join_step (affinePoint e a 0) (verticalIdeal e) (xLine e 0 (-a)) using zLine e
  join_step (affinePoint e 0 b) (horizontalIdeal e) (yLine e (-b)) using zLine e
  meet_step (xLine e 0 (-a)) (yLine e (-b)) (affinePoint e a b) using verticalIdeal e
  join_step (affinePoint e a b) (direction e 1) (xLine e 1 (-(a + b))) using zLine e
  meet_step (xLine e 1 (-(a + b))) (yLine e 0) (affinePoint e (a + b) 0) using horizontalIdeal e
  exact ⟨rfl, rfl⟩

private theorem run_multiplication (e : Coordinates F) (a b : F) :
    ∃ points lines, Runs multiplicationProgram (startPoints e a b) Fin.elim0 points lines ∧
      points 11 = affinePoint e (a * b) 0 := by
  let transferred := affinePoint e 0 a
  let slope := direction e b
  let output := affinePoint e (a * b) 0
  let transfer := xLine e 1 (-a)
  let throughUnit := xLine e b (-b)
  let throughTransfer := xLine e b (-(a * b))
  refine ⟨Fin.snoc (Fin.snoc (Fin.snoc (setupPoints e a b) transferred) slope) output,
    Fin.snoc (Fin.snoc (Fin.snoc (setupLines e) transfer) throughUnit) throughTransfer,
    ?_, rfl⟩
  unfold multiplicationProgram FramedArithmeticSpec.multiplicationProgram
  apply run_frameSetup
  join_step (affinePoint e a 0) (direction e 1) (xLine e 1 (-a)) using zLine e
  meet_step (xLine e 1 (-a)) (xLine e 0 0) (affinePoint e 0 a) using verticalIdeal e
  join_step (affinePoint e 0 1) (affinePoint e b 0) (xLine e b (-b)) using yLine e 0
  meet_step (xLine e b (-b)) (zLine e) (direction e b) using affinePoint e 0 1
  join_step (affinePoint e 0 a) (direction e b) (xLine e b (-(a * b))) using zLine e
  meet_step (xLine e b (-(a * b))) (yLine e 0) (affinePoint e (a * b) 0) using horizontalIdeal e
  exact ⟨rfl, rfl⟩

private theorem computes_of_run {l : Nat} (program : Program 6 0 12 l)
    (frame : Frame F) (e : Coordinates F) (a b : F) (output : Point F)
    (hf : ∀ i, frame.val i =
      (![affinePoint e 0 0, horizontalIdeal e, verticalIdeal e, affinePoint e 1 1] :
        Fin 4 → Point F) i)
    (h : ∃ points lines, Runs program (startPoints e a b) Fin.elim0 points lines ∧
      points 11 = output) :
    Computes program frame ![affinePoint e a 0, affinePoint e b 0] output := by
  have hstart : @Fin.addCases 4 2 (fun _ => Point F) frame.val
      ![affinePoint e a 0, affinePoint e b 0] = startPoints e a b := by
    rw [funext hf]
    funext i
    fin_cases i <;> rfl
  obtain ⟨points, lines, hrun, hout⟩ := h
  have hexec : Executes program frame ![affinePoint e a 0, affinePoint e b 0] points lines := by
    unfold Executes
    rw [hstart]
    exact hrun
  refine ⟨⟨points, lines, hexec, hout⟩, ?_⟩
  intro points' lines' hexec'
  have hsame := (JoinProgram.runs_unique program _ _ hexec' hexec).1
  exact (congrFun hsame 11).trans hout

/-- The frame gives a chart in which two fixed sequences of joins and meets
compute addition and multiplication of arbitrary finite axis values. -/
theorem framed_arithmetic : FramedArithmeticSpec.framedArithmetic := by
  intro F _ frame
  obtain ⟨e, he⟩ := frame_coordinates frame
  obtain ⟨chart, hchart⟩ := chart_coordinates e
  refine ⟨e, zLine e, yLine e 0, chart, he, ?_, ?_, ?_, ?_, hchart, ?_, ?_⟩
  · incidence
  · incidence
  · incidence
  · incidence
  · intro x y
    incidence
  · intro a b
    exact ⟨computes_of_run additionProgram frame e a b _ he (run_addition e a b),
      computes_of_run multiplicationProgram frame e a b _ he (run_multiplication e a b)⟩

end JointGeometry.FramedArithmetic
