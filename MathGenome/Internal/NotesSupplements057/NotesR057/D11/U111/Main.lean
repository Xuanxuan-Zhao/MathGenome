import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U111.Main
open Set MeasureTheory D11.Ch03 D11.Ch03.LebesgueMeasures D11.Ch09.PolarMeasure
noncomputable section
namespace NotesR057.D11.U111

/-- The sole coordinate as a Euclidean isometry for R057-D11-111. -/
private def coord : Point 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

private lemma cone_iff (u : Sphere 1) (x : Point 1) :
    x ∈ closedCone {u} ↔ ∃ r ∈ Ioc (0 : ℝ) 1, r * u.val 0 = x 0 := by
  constructor
  · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, rfl⟩
    obtain rfl : v = u := hv
    exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, u.val, ⟨u, rfl, rfl⟩, coord.injective h⟩

/-- R057-D11-111. Polar measure on the one-dimensional unit sphere. -/
theorem polarOne : Specs.NotesR057.D11.U111.polarOne := by
  have transport (s : Set ℝ) :
      lebesgue 1 ((fun x : Point 1 => x 0) ⁻¹' s) = volume s := by
    rw [lebesgue_eq_volume]
    exact coord.measurePreserving.measure_preimage_emb coord.toMeasurableEquiv.measurableEmbedding s
  let p : Sphere 1 := ⟨coord.symm 1, by simp⟩
  let m : Sphere 1 := ⟨coord.symm (-1), by simp⟩
  have hp : p.val 0 = 1 := coord.apply_symm_apply 1
  have hm : m.val 0 = -1 := coord.apply_symm_apply (-1)
  have hne : p ≠ m := by
    intro h
    rw [h, hm] at hp
    norm_num at hp
  have exhaust (x : Sphere 1) : x = p ∨ x = m := by
    have h : |coord x.val| = 1 := by
      rw [← Real.norm_eq_abs, coord.norm_map]
      exact mem_sphere_zero_iff_norm.mp x.property
    rcases (abs_eq zero_le_one).mp h with h | h
    · exact Or.inl (Subtype.ext (coord.injective (h.trans hp.symm)))
    · exact Or.inr (Subtype.ext (coord.injective (h.trans hm.symm)))
  have cp : closedCone {p} = (fun x : Point 1 => x 0) ⁻¹' Ioc 0 1 := by
    ext x
    simp [cone_iff, hp]
  have cm : closedCone {m} = (fun x : Point 1 => x 0) ⁻¹' Ico (-1) 0 := by
    ext x
    simp only [cone_iff, hm, mul_neg_one, mem_preimage, mem_Ico, mem_Ioc]
    constructor
    · rintro ⟨r, ⟨hr, hr'⟩, he⟩
      rw [← he]
      exact ⟨neg_le_neg hr', neg_neg_of_pos hr⟩
    · rintro ⟨hl, hu⟩
      exact ⟨-x 0, ⟨neg_pos.mpr hu, neg_le.mp hl⟩, neg_neg _⟩
  have mass (u : Sphere 1) : angularMeasure 1 {u} = lebesgue 1 (closedCone {u}) := by
    have h := angular_cone 1 {u} (measurableSet_singleton u)
    rw [Nat.cast_one, one_mul] at h
    exact h
  have ap : angularMeasure 1 {p} = 1 := by
    rw [mass, cp, transport, Real.volume_Ioc]
    simp
  have am : angularMeasure 1 {m} = 1 := by
    rw [mass, cm, transport, Real.volume_Ico]
    simp
  refine ⟨transport, ⟨p, m, hp, hm, hne, exhaust, cp, cm, ap, am⟩, ?_⟩
  have : Countable (Sphere 1) := countable_univ_iff.mp
    ((countable_singleton m).insert p |>.mono fun x _ => exhaust x)
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.count_singleton]
  rcases exhaust x with rfl | rfl
  · exact ap
  · exact am

end NotesR057.D11.U111
