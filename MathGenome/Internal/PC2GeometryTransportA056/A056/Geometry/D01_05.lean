import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D01_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.D01_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_05
import Mathlib.Order.SuccPred.Archimedean

open MeasureTheory
namespace A056.Geometry
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {m n : ℕ}

private def slots (n : ℕ) (K L : ConvexBody V) (j : ℕ) (i : Fin n) :=
  if i.val < j then K else L

private lemma prependK (K L : ConvexBody V) (j : ℕ) :
    Fin.cons K (slots m K L j) = slots (m+1) K L (j+1) := by
  funext i
  cases i using Fin.cases <;> simp [slots]

private lemma prependL (K L : ConvexBody V) {j : ℕ} (hj : j ≤ m) :
    Fin.cons L (slots m K L j) =
      slots (m+1) K L j ∘ Equiv.swap 0 ⟨j, by omega⟩ := by
  funext i
  cases i using Fin.cases with
  | zero => simp [slots]
  | succ i =>
    rw [Fin.cons_succ, Function.comp_apply, Equiv.swap_apply_def, ite_eq_right (Fin.succ_ne_zero i)]
    simp only [Fin.ext_iff, Fin.val_succ]
    by_cases h : i.val + 1 = j
    · rw [ite_eq_left h]
      simp [slots, ← h]
    · rw [ite_eq_right h]
      simp only [slots, Fin.val_succ]
      simp only [show (i.val < j) = (i.val + 1 < j) by exact propext (by omega)]

private lemma liftSwap (L : ConvexBody V) (f : Fin n → ConvexBody V) (p q : Fin n) :
    Fin.cons L (f ∘ Equiv.swap p q) =
      Fin.cons L f ∘ Equiv.swap p.succ q.succ := by
  funext i
  cases i using Fin.cases with
  | zero => simp [Equiv.swap_apply_def, Ne.symm (Fin.succ_ne_zero p), Ne.symm (Fin.succ_ne_zero q)]
  | succ i =>
    simp [Equiv.swap_apply_def]
    split_ifs <;> simp_all

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private lemma adjacent (hd : Module.finrank ℝ V = m+2) (K L : ConvexBody V)
    (j : ℕ) (hj : j ≤ m) :
    mixedTerm (m+2) K L j * mixedTerm (m+2) K L (j+2) ≤
      mixedTerm (m+2) K L (j+1) ^ 2 := by
  have h := alexandrovFenchel hd L K (slots m K L j)
  rw [prependL K L hj, liftSwap, mixedVolume_symmetric hd,
    prependL K L (show j ≤ m+1 by omega), mixedVolume_symmetric hd,
    prependK, prependK, prependL K L (show j+1 ≤ m+1 by omega),
    mixedVolume_symmetric hd] at h
  exact h

private lemma positiveTerms (hd : Module.finrank ℝ V = n) (K L : ConvexBody V)
    (hK : (interior (K : Set V)).Nonempty) (hL : (interior (L : Set V)).Nonempty)
    (j : ℕ) : 0 < mixedTerm n K L j := by
  obtain ⟨x,hx⟩ := hK
  obtain ⟨y,hy⟩ := hL
  obtain ⟨r,hr,hrK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨s,hs,hsL⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  have hp := lt_min hr hs
  let B (z : V) : ConvexBody V := ⟨Metric.closedBall z (min r s), convex_closedBall _ _,
    isCompact_closedBall _ _, z, Metric.mem_closedBall_self hp.le⟩
  let b (i : Fin n) := if i.val < j then x else y
  apply lt_of_lt_of_le _ (mixedVolume_mono hd (B ∘ b) (slots n K L j) (by
    intro i
    simp only [Function.comp_apply, b, slots]
    split
    · exact (Metric.closedBall_subset_closedBall (min_le_left r s)).trans hrK
    · exact (Metric.closedBall_subset_closedBall (min_le_right r s)).trans hsL))
  rw [mixedVolume_translate hd (fun _ => B 0) (B ∘ b) b (by
    intro i
    ext z
    change z ∈ Metric.closedBall (b i) (min r s) ↔
      z ∈ (fun w => w + b i) '' Metric.closedBall 0 (min r s)
    constructor
    · intro hz
      exact ⟨z - b i, by simpa [Metric.mem_closedBall, dist_eq_norm] using hz, sub_add_cancel _ _⟩
    · rintro ⟨w,hw,rfl⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hw), mixedVolume_diagonal hd, Measure.real_def]
  exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 hp).ne'
    (B 0).isCompact.measure_lt_top.ne

theorem mixedVolume_logConcavity : D01_05Spec.logConcavity := by
  intro V _ _ _ _ _ n hd hn K L
  let a := mixedTerm n K L
  have lc (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) :
      a (j-1) * a (j+1) ≤ a j ^ 2 := by
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
    obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
    exact adjacent hd K L k (by omega)
  refine ⟨lc, ?_, ?_⟩
  · have last : a n = volume.real (K : Set V) := by
      simp only [a, mixedTerm, Fin.isLt, ↓reduceIte, mixedVolume_diagonal hd]
    have h := lc (n-1) (by omega) (by omega)
    rw [show n-1+1 = n by omega, last, mul_comm] at h
    exact h
  · intro hK hL
    have pos (j : ℕ) : 0 < a j := positiveTerms hd K L hK hL j
    refine ⟨fun j _ => pos j, antitoneOn_of_succ_le Set.ordConnected_Icc ?_⟩
    intro j _ hj hs
    change a (j+1) / a (j+1-1) ≤ a j / a (j-1)
    rw [Nat.add_sub_cancel, div_le_div_iff₀ (pos j) (pos (j-1)), mul_comm, ← sq]
    exact lc j hj.1 hs.2

end
end A056.Geometry
