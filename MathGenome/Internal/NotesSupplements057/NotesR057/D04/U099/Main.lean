import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U099.Main
import MathGenome.Internal.MultivariableAnalysis.D04.C07.FiniteSheetCounting
import MathGenome.Internal.MultivariableAnalysis.D04.C14.ImmersionsEmbeddingsAndExamples

open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C07.FiniteSheetCounting.Model
open Specs.D04.C07.CoordinateCharts.Model
open Specs.D04.C09.CircleMultiplicity.Model
open D04.C14.ImmersionsEmbeddingsAndExamples
open Real Set

namespace NotesR057.D04.U099

-- R057-D04-099
private lemma polar_half (p : E 2) :
    polar p = p 0 • circle 2 (p 1 / 2) := by
  ext i
  fin_cases i <;> simp [polar, circle, show 2 * (p 1 / 2) = p 1 by ring]

theorem exactFibers : Specs.NotesR057.D04.U099.exactFibersType := by
  intro y F P
  have rad : ∀ p ∈ F, p 0 = ‖y‖ := by
    rintro p ⟨hp, he⟩
    rw [← he, D04.FiniteSheetCounting.polar_norm, abs_of_pos (show 0 < p 0 by linarith [hp.1])]
  refine ⟨?_, rad, ?_⟩
  · intro h
    apply Set.eq_empty_of_forall_notMem
    intro p hp
    apply h
    change 1 < ‖y‖ ∧ ‖y‖ < 2
    rw [← rad p hp]
    exact ⟨hp.1.1, hp.1.2.1⟩
  intro hy
  have hr : 0 < ‖y‖ := by linarith [hy.1]
  let x := ‖y‖⁻¹ • y
  have hx : ‖x‖ = 1 := by
    rw [show x = ‖y‖⁻¹ • y from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      inv_mul_cancel₀ hr.ne']
  obtain ⟨s, hs, t, ht, _, hsx, _, hall⟩ := twice_circle_fibers x hx
  have hπ := Real.pi_pos
  have ht' : s + π = t := by
    rcases (hall (s + π) ⟨by linarith [hs.1], by linarith [hs.2]⟩).mp
      ((circle_twice_shift s).trans hsx) with e | e
    · linarith
    · exact e
  subst t
  have coord (p : E 2) (θ : ℝ) : p = P θ ↔ p 0 = ‖y‖ ∧ p 1 = θ := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h₀, h₁⟩
      ext i
      fin_cases i
      · exact h₀
      · exact h₁
  have mem (p : E 2) : p ∈ F ↔
      (0 < s ∧ p = P (2*s)) ∨ p = P (2*s + 2*π) := by
    rw [coord, coord]
    constructor
    · intro hp
      have h := rad p hp
      have ha := hp.1.2.2
      have he : polar p = y := hp.2
      rw [polar_half, h] at he
      have hv : circle 2 (p 1 / 2) = x := by
        unfold x
        conv_rhs => arg 2; rw [← he]
        rw [inv_smul_smul₀ hr.ne']
      rcases (hall _ ⟨by linarith [ha.1], by linarith [ha.2]⟩).mp hv with e | e
      · exact Or.inl ⟨by linarith [ha.1], h, by linarith⟩
      · exact Or.inr ⟨h, by linarith⟩
    · intro hp
      have H : p 0 = ‖y‖ ∧ 0 < p 1 ∧ p 1 < 4*π ∧
          (p 1 / 2 = s ∨ p 1 / 2 = s + π) := by
        rcases hp with ⟨a,b,c⟩ | ⟨b,c⟩
        · exact ⟨b, by linarith, by linarith [hs.2], Or.inl (by linarith)⟩
        · exact ⟨b, by linarith [hs.1], by linarith [hs.2], Or.inr (by linarith)⟩
      obtain ⟨h,a,b,c⟩ := H
      refine ⟨⟨h.symm ▸ hy.1, h.symm ▸ hy.2, a, b⟩, ?_⟩
      rw [polar_half, h, (hall _ ⟨by linarith, by linarith⟩).mpr c]
      exact smul_inv_smul₀ hr.ne' y
  have start (v : ℝ) (hv : v ∈ Ico 0 π) :
      s = v ↔ ‖y‖ • circle 2 v = y := by
    constructor
    · rintro rfl
      rw [hsx]
      exact smul_inv_smul₀ hr.ne' y
    · intro he
      have h : circle 2 v = x := by
        unfold x
        conv_rhs => arg 2; rw [← he]
        rw [inv_smul_smul₀ hr.ne']
      rcases (hall v ⟨hv.1, by linarith [hv.2]⟩).mp h with e | e
      · exact e.symm
      · linarith [hv.2, hs.1]
  have hnorm : ‖y‖ ^ 2 = (y 0)^2 + (y 1)^2 := by
    simpa [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq y
  have seam : s = 0 ↔ 0 < y 0 ∧ y 1 = 0 := by
    rw [start 0 ⟨le_rfl, hπ⟩]
    constructor
    · intro e
      have a := congrArg (fun z : E 2 => z 0) e
      have b := congrArg (fun z : E 2 => z 1) e
      simp [circle] at a b
      exact ⟨a ▸ hr, b.symm⟩
    · rintro ⟨a,b⟩
      have h : ‖y‖ = y 0 := by rw [b] at hnorm; nlinarith
      ext i
      fin_cases i <;> simp [circle, h, b]
  have pair (h : 0 < s) : F = {P (2*s), P (2*s + 2*π)} := by
    ext p
    simp only [mem, h, true_and, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e : F = {P (2*π)} := by
      ext p
      simp [mem, seam.mpr h]
    exact ⟨e, by rw [e, ncard_singleton]⟩
  · obtain ⟨a,b⟩ := h
    have hn : ‖y‖ = -(y 0) := by rw [b] at hnorm; nlinarith
    have e : s = π / 2 := by
      apply (start _ ⟨by linarith, by linarith⟩).mpr
      ext i
      fin_cases i <;> simp [circle, hn, b, show 2 * (π / 2) = π by ring]
    rw [pair (by linarith), show 2*s = π by linarith, show π + 2*π = 3*π by ring]
  · have a : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm (mt seam.mp h))
    refine ⟨⟨2*s, by linarith, by linarith [hs.2], pair a⟩, ?_⟩
    rw [pair a]
    apply ncard_pair
    intro e
    have he : 2*s = 2*s + 2*π := congrArg (fun z : E 2 => z 1) e
    linarith

end NotesR057.D04.U099
