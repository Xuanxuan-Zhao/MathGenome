import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.PathLifting
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.FunctionLift
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected

namespace IndexGeometry.AN10.D01.PathLifting
open StableData.Spec selfAdjoint Unitary
open scoped CStarAlgebra
universe u v w

theorem continuousLifts : Spec.ContinuousLifts.{u,v,w} := FunctionLift.lifts

section
variable {C : Type u} {D : Type v} [CStarAlgebra C] [CStarAlgebra D]

private theorem nearOne (P : C →⋆ₐ[ℂ] D) (hp : Function.Surjective P)
    (f : unitInterval → unitary D) (hf : Continuous f) (hz : f 0 = 1)
    (hb : ∀ t, ‖((f t : D) - 1)‖ < 2) :
    ∃ g : unitInterval → unitary C, Continuous g ∧ g 0 = 1 ∧
      ∀ t, P (g t) = (f t : D) := by
  have hc : Continuous (fun t => argSelfAdjoint (f t)) :=
    continuousOn_argSelfAdjoint.comp_continuous hf (fun t => by
      simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hb t)
  obtain ⟨l, hl, he, h0, hs⟩ := FunctionLift.lifts C D P.toNonUnitalStarAlgHom hp
    unitInterval (fun t => (argSelfAdjoint (f t) : D)) (continuous_subtype_val.comp hc)
  let k : unitInterval → selfAdjoint C := fun t => ⟨l t, hs t (argSelfAdjoint (f t)).property⟩
  refine ⟨fun t => expUnitary (k t), continuous_expUnitary.comp (hl.subtype_mk _), ?_, ?_⟩
  · have ha : argSelfAdjoint (1 : unitary D) = 0 := by
      simpa using argSelfAdjoint_expUnitary (x := (0 : selfAdjoint D)) (by simpa using Real.pi_pos)
    have hk : k 0 = 0 := Subtype.ext (h0 0 (by rw [hz, ha]; rfl))
    simp [hk]
  · intro t
    let : NormedAlgebra ℚ C := .restrictScalars ℚ ℂ C
    let : NormedAlgebra ℚ D := .restrictScalars ℚ ℂ D
    have e : P (k t) = (argSelfAdjoint (f t) : D) := he t
    rw [expUnitary_coe, NormedSpace.map_exp P (map_continuous P), map_smul, e]
    exact congrArg Subtype.val (expUnitary_argSelfAdjoint (u := f t) (hb t))

private theorem pathLift (P : C →⋆ₐ[ℂ] D) (hp : Function.Surjective P)
    (f : unitInterval → unitary D) (hf : Continuous f)
    (a : unitary C) (ha : P a = (f 0 : D)) :
    ∃ g : unitInterval → unitary C, Continuous g ∧ g 0 = a ∧
      ∀ t, P (g t) = (f t : D) := by
  let U := fun x : unitInterval => f ⁻¹' Metric.ball (f x) 1
  obtain ⟨s, hs, hm, ⟨N, hN⟩, hU⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := U)
      (fun _ => Metric.isOpen_ball.preimage hf)
      (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self one_pos⟩)
  have aux (n : ℕ) : ∃ g : unitInterval → unitary C, Continuous g ∧ g 0 = a ∧
      ∀ t, P (g t) = (f (min t (s n)) : D) := by
    induction n with
    | zero =>
      exact ⟨fun _ => a, continuous_const, rfl, fun t => by
        rw [hs, min_eq_right (show 0 ≤ t from t.2.1)]; exact ha⟩
    | succ n ih =>
      obtain ⟨g, hg, h0, he⟩ := ih
      let d := fun t => f (min t (s (n+1))) * star (f (min t (s n)))
      have hd : Continuous d :=
        (hf.comp (continuous_id.min continuous_const)).mul
          ((continuous_subtype_val.comp (hf.comp (continuous_id.min continuous_const))).star.subtype_mk _)
      have dz : d 0 = 1 := by simp [d]
      have db (t : unitInterval) : ‖((d t : D) - 1)‖ < 2 := by
        unfold d
        rw [← Unitary.norm_sub_eq, ← dist_eq_norm]
        change dist (f _) (f _) < 2
        by_cases h : t ≤ s n
        · rw [min_eq_left h, min_eq_left (h.trans (hm (Nat.le_succ n))), dist_self]
          norm_num
        obtain ⟨x, hx⟩ := hU n
        have h1 : dist (f (min t (s (n+1)))) (f x) < 1 :=
          hx ⟨le_min (le_of_not_ge h) (hm (Nat.le_succ n)), min_le_right _ _⟩
        have h2 : dist (f (s n)) (f x) < 1 := hx ⟨le_rfl, hm (Nat.le_succ n)⟩
        rw [min_eq_right (le_of_not_ge h)]
        linarith [dist_triangle_right (f (min t (s (n+1)))) (f (s n)) (f x)]
      obtain ⟨k, hk, kz, ke⟩ := nearOne P hp d hd dz db
      refine ⟨fun t => k t * g t, hk.mul hg, by simp [kz, h0], fun t => ?_⟩
      change P ((k t : C) * (g t : C)) = _
      rw [map_mul, ke, he]
      simp [d, mul_assoc]
  obtain ⟨g, hg, hz, he⟩ := aux N
  exact ⟨g, hg, hz, fun t => by simpa [hN N le_rfl, min_eq_left (show t ≤ 1 from t.2.2)] using he t⟩

end

private noncomputable def matrixHom {C : Type u} {D : Type v}
    [CStarAlgebra C] [CStarAlgebra D] (n : ℕ) (φ : C →⋆ₐ[ℂ] D) :
    Mat C n →⋆ₐ[ℂ] Mat D n :=
  let q : Mat C n →⋆ₙₐ[ℂ] Mat D n := CStarMatrix.mapₙₐ φ.toNonUnitalStarAlgHom
  { toFun := q
    map_one' := by
      ext i j
      change φ ((1 : Mat C n) i j) = _
      simp [CStarMatrix.one_apply, apply_ite φ]
    map_mul' := map_mul q
    map_zero' := map_zero q
    map_add' := map_add q
    commutes' := by
      intro z
      ext i j
      change φ ((algebraMap ℂ (Mat C n) z) i j) = _
      simp [CStarMatrix.algebraMap_apply, apply_ite φ]
      split
      · exact φ.commutes' z
      · rfl
    map_star' := map_star q }

theorem unitaryPaths : Spec.UnitaryPaths.{u,v} := by
  intro A B _ _ π hp n f hf hu a ha he
  let P := matrixHom n (Unitization.starMap π)
  have hs : Function.Surjective P := by
    intro M
    choose x hx using fun i j => Unitization.starMap_surjective hp (M i j)
    exact ⟨CStarMatrix.ofMatrix (Matrix.of x), CStarMatrix.ext hx⟩
  let u : unitInterval → unitary (AugMat B n) := fun t => ⟨f t, (hu t).1⟩
  obtain ⟨g, hg, h0, hgP⟩ := pathLift P hs u (hf.subtype_mk _) ⟨a, ha.1⟩ he
  refine ⟨fun t => (g t).val, continuous_subtype_val.comp hg, congrArg Subtype.val h0,
    fun t => ⟨(g t).property, ?_⟩, hgP⟩
  have h : P (g t) = f t := hgP t
  refine Eq.trans ?_ (hu t).2
  rw [← h]
  ext i j
  change ((g t).val i j).fst = (Unitization.starMap π ((g t).val i j)).fst
  simp
  rfl

end IndexGeometry.AN10.D01.PathLifting
