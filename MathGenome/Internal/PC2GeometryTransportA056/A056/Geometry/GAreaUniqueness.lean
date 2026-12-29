import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GAreaUniqueness
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFirstMixed
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSurfaceVariation

open MeasureTheory Set
open scoped Pointwise
namespace A056.Geometry
open BMInterior

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m : ℕ}

private lemma compareVolumes (hd : Module.finrank ℝ V = m + 1) (hm : 1 ≤ m)
    (K L : ConvexBody V) (hi : (interior (K : Set V)).Nonempty)
    (hj : (interior (L : Set V)).Nonempty)
    (he : mixedAreaMeasure (fun _ : Fin m => K) = mixedAreaMeasure (fun _ : Fin m => L)) :
    volume.real (K : Set V) ≤ volume.real (L : Set V) ∧
    (volume.real (K : Set V) = volume.real (L : Set V) →
      ∃ a : ℝ, 0 < a ∧ ∃ b : V, L = a • K + pt b) := by
  have test := mixedAreaMeasure_test hd hm (fun _ => K) L
  rw [he, mixedAreaMeasure_test hd hm, show Fin.cons L (fun _ : Fin m => L) =
      (fun _ : Fin (m+1) => L) by
        funext i
        cases i using Fin.cases <;> simp, mixedVolume_diagonal hd] at test
  have mix := first_mixed hd (by omega) K L hi 0
  dsimp only at mix
  rw [show Function.update (fun _ : Fin (m+1) => K) 0 L =
      Fin.cons L (fun _ : Fin m => K) by
        funext i
        cases i using Fin.cases <;> simp,
      ← mul_left_cancel₀ (by positivity : ((m+1 : ℕ) : ℝ) ≠ 0) test] at mix
  have hk := positive K hi
  have hl := positive L hj
  let n : ℝ := ((m+1 : ℕ) : ℝ)
  have hn : 1 < n := by unfold n; exact_mod_cast (show 1 < m + 1 by omega)
  have hp : 0 < (n - 1) / n := div_pos (by linarith) (by linarith)
  have sum : (n - 1) / n + 1 / n = 1 := by
    have : 0 < n := by linarith
    field_simp
    <;> ring
  have prod : volume.real (L : Set V) ^ ((n - 1) / n) *
      volume.real (L : Set V) ^ (1 / n) = volume.real (L : Set V) := by
    rw [← Real.rpow_add hl, sum, Real.rpow_one]
  constructor
  · apply (Real.rpow_le_rpow_iff hk.le hl.le hp).mp
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hl (1 / n))).mp
    rw [prod]
    exact mix.1
  · intro hv
    rcases mix.2.mp (by rw [hv]; exact prod) with ⟨a,ha,b,h⟩ | ⟨x,h⟩
    · exact ⟨a, ha, b, SetLike.ext' (h.trans (coe_copy K a b).symm)⟩
    · letI : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ V)
      rw [h, interior_singleton] at hj
      exact (not_nonempty_empty hj).elim

theorem areaMeasure_eq_iff_translate : GAreaUniquenessSpec.areaMeasure_eq_iff_translate := by
  intro V _ _ _ _ _ m hd hm K L hi hj
  constructor
  · intro he
    obtain ⟨hle, hc⟩ := compareVolumes hd hm K L hi hj he
    have hv := le_antisymm hle (compareVolumes hd hm L K hj hi he.symm).1
    obtain ⟨a,ha,b,h⟩ := hc hv
    have hr : R L = R K := by unfold R; rw [hv]
    have hp : 0 < R K := Real.rpow_pos_of_pos (positive K hi) _
    rw [h, shift, scale (by omega) K ha.le] at hr
    have ha1 : a = 1 := mul_right_cancel₀ hp.ne' (hr.trans (one_mul _).symm)
    refine ⟨b, ?_⟩
    rw [h, coe_copy, ha1]
    simp
  · rintro ⟨b,h⟩
    exact (mixedAreaMeasure_translate hd hm (fun _ => K) (fun _ => L)
      (fun _ => b) (fun _ => h)).symm

end A056.Geometry
