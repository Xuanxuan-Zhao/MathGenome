import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D12.U163.Extension
import MathGenome.Internal.NotesSupplements057.NotesR057.D12.U163.Restriction

open Metric Set D12Complex D12Complex.PunctureIrregularity
open D12Complex.HarmonicRemovable

namespace NotesR057.D12.U163

private lemma positive_center {r : ℝ} (hr : 0 < r) {u : ℂ → ℝ}
    (hu : HarmonicOn (ball 0 r) u)
    (hp : ∀ z ∈ ball (0 : ℂ) r \ {0}, 0 < u z) : 0 < u 0 := by
  by_contra! h
  have h0 : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have hd : IsDomain (ball (0 : ℂ) r) :=
    ⟨⟨0, h0⟩, isOpen_ball, (convex_ball (0 : ℂ) r).isPreconnected⟩
  have hmin : ∀ z ∈ ball (0 : ℂ) r, u 0 ≤ u z := by
    intro z hz
    by_cases he : z = 0
    · rw [he]
    exact h.trans (hp z ⟨hz, he⟩).le
  have heq := MeanValueStrongPrinciple.harmonic_minimum _ u hd hu 0 h0 hmin
  have hz : ((r / 2 : ℝ) : ℂ) ∈ ball 0 r := by
    simp [mem_ball, Real.norm_eq_abs, abs_of_pos hr, half_lt_self hr]
  have hn : ((r / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hr).ne'
  exact (hp _ ⟨hz, hn⟩).not_ge ((heq _ hz).le.trans h)

/-- R057-D12-163. Remove the bounded puncture while keeping the pole at a. -/
theorem punctured_extension (a : ℂ) (ha : a ∈ puncturedDisk) :
    ∃ v : ℂ → ℝ, IsPositiveGreen (ball 0 1) a v ∧
      EqOn v (canonicalGreen puncturedDisk a) (puncturedDisk \ {a}) ∧ 0 < v 0 := by
  let g := canonicalGreen puncturedDisk a
  obtain ⟨hd, hb, _⟩ := punctured_disk_geometry
  have hg : IsPositiveGreen puncturedDisk a g :=
    (CanonicalGreen.canonical_green _ a hd hb ha).1
  obtain ⟨r, hr, hsub, hbound⟩ := punctured_bound a ha
  have hsmall := harmonicOn_mono hg.1 (isOpen_puncturedBall 0 r) hsub
  obtain ⟨u, hu, he, _⟩ := locally_bounded_harmonic_removable 0 r g hr hsmall
    ⟨r, hr, le_rfl, hbound⟩
  let v : ℂ → ℝ := fun z => if z = 0 then u 0 else g z
  have hv : EqOn v g (puncturedDisk \ {a}) := by
    intro z hz
    exact ite_eq_right (show z ≠ 0 from hz.1.2)
  have hnear : HarmonicOn (ball 0 r) v := by
    apply harmonicOn_congr hu
    intro z hz
    by_cases h : z = 0
    · simp [v, h]
    exact (he ⟨hz, h⟩).trans (hv (hsub ⟨hz, h⟩)).symm
  have hpos : ∀ z ∈ puncturedDisk \ {a}, 0 < v z := by
    intro z hz
    rw [hv hz]
    exact hg.2.2 z hz
  have hzero := positive_center hr hnear (fun z hz => hpos z (hsub hz))
  refine ⟨v, ⟨?_, ?_, ?_⟩, hv, hzero⟩
  · have haway := harmonicOn_congr hg.1 hv.symm
    apply (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ (isOpen_ball.sdiff isClosed_singleton)).mpr
    intro z hz
    by_cases h : z = 0
    · subst z
      exact (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hnear.1).mp hnear 0 (mem_ball_self hr)
    exact (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ haway.1).mp haway z ⟨⟨hz.1, h⟩, hz.2⟩
  · obtain ⟨s, hs, hball, f, hf, heq⟩ := hg.2.1
    refine ⟨s, hs, fun _ hz => (hball hz).1, f, hf, ?_⟩
    intro z hz
    exact (heq hz).trans (congrArg (fun t => t + Real.log ‖z - a‖)
      (hv ⟨hball hz.1, hz.2⟩).symm)
  · intro z hz
    by_cases h : z = 0
    · exact h.symm ▸ hzero
    exact hpos z ⟨⟨hz.1, h⟩, hz.2⟩

end NotesR057.D12.U163
