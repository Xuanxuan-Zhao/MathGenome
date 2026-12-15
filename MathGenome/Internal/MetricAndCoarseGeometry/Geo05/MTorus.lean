import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MTorus

noncomputable section

open MeasureTheory

namespace Geo05

abbrev E := MTorusSpec.E
abbrev T := MTorusSpec.T
abbrev PlaneNorm := MTorusSpec.PlaneNorm

abbrev proj := MTorusSpec.proj
abbrev haar := MTorusSpec.haar
abbrev dualNorm := MTorusSpec.dualNorm
abbrev Flat := MTorusSpec.Flat
abbrev torusEquiv := MTorusSpec.torusEquiv
abbrev flatMeasure := MTorusSpec.flatMeasure
abbrev flatDist := MTorusSpec.flatDist
abbrev maxNorm := MTorusSpec.maxNorm
abbrev euclideanNorm := MTorusSpec.euclideanNorm

private def projHom : E →+ T where
  toFun := proj
  map_zero' := funext fun _ => rfl
  map_add' _ _ := funext fun _ => rfl

private theorem proj_intCast (k : Fin 2 → ℤ) :
    projHom (fun i => (k i : ℝ)) = 0 := by
  funext i
  change (((k i : ℤ) : ℝ) : UnitAddCircle) = 0
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k i, by simp⟩

private theorem exists_intCast_of_proj_zero {v : E} (hv : projHom v = 0) :
    ∃ k : Fin 2 → ℤ, (fun i => (k i : ℝ)) = v := by
  have h (i : Fin 2) : ∃ n : ℤ, (n : ℝ) = v i := by
    have hi : (v i : UnitAddCircle) = 0 := congrFun hv i
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hi
    exact ⟨n, by simpa using hn⟩
  choose k hk using h
  exact ⟨k, funext hk⟩

/-- On any lifts the distance is the infimum over the integer lattice. -/
theorem flatDist_lifts (F : PlaneNorm) (x y : E) :
    dist (torusEquiv F (proj x)) (torusEquiv F (proj y)) =
      ⨅ k : Fin 2 → ℤ, F.1 (x - y + fun i => (k i : ℝ)) := by
  change (⨅ v : {v : E // projHom v = projHom x - projHom y}, F.1 v.1) = _
  rw [← map_sub projHom x y]
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨⟨v, hv⟩, rfl⟩
    have hz : projHom (v - (x - y)) = 0 := by
      rw [map_sub, hv, sub_self]
    obtain ⟨k, hk⟩ := exists_intCast_of_proj_zero hz
    refine ⟨k, congrArg F.1 ?_⟩
    change x - y + (fun i => (k i : ℝ)) = v
    rw [hk, add_sub_cancel]
  · rintro ⟨k, rfl⟩
    refine ⟨⟨x - y + fun i => (k i : ℝ), ?_⟩, rfl⟩
    rw [map_add, proj_intCast, add_zero]

theorem euclideanNorm_ne_maxNorm : euclideanNorm ≠ maxNorm := by
  intro h
  let v : E := fun _ => 1
  have hv := congrArg (fun F : PlaneNorm => F.1 v) h
  change ‖WithLp.toLp 2 v‖ = ‖v‖ at hv
  have hs : Real.sqrt 2 = 1 := by
    convert hv using 1 <;> simp [PiLp.norm_eq_of_L2, v]
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [hs] at hsq
  norm_num at hsq

end Geo05
