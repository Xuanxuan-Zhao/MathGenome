import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.BoxPrimitive
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.PullbackHomotopy
import Mathlib.Analysis.Calculus.MeanValue

namespace FourVolumeAnalysis.AN17.Forms
open D04 Set MeasureTheory
open scoped ContDiff

variable {k n : ℕ}

private lemma smooth_top {w : field n n} (hw : smooth w) : ContDiff ℝ ∞ (top w) :=
  (ContinuousAlternatingMap.apply ℝ (E n) ℝ (standardBasis n)).contDiff.comp
    (show ContDiff ℝ ∞ w from hw)

private lemma compact_top {w : field n n} (hw : HasCompactSupport w) :
    HasCompactSupport (top w) :=
  hw.comp_left (g := AN02.Forms.coefficient) (by rfl)

theorem testForms_exact (I : Fin (k+1) → Set ℝ)
    (ho : ∀ i, IsOpen (I i)) (hc : ∀ i, Convex ℝ (I i))
    (w v : field (k+1) (k+1)) (hw : smooth w) (hv : smooth v)
    (cw : HasCompactSupport w) (cv : HasCompactSupport v)
    (sw : tsupport w ⊆ {x | ∀ i, x i ∈ I i}) (sv : tsupport v ⊆ {x | ∀ i, x i ∈ I i})
    (iw : integral univ w = 1) (iv : integral univ v = 1) :
    ∃ α : field (k+1) k, smooth α ∧ HasCompactSupport α ∧
      tsupport α ⊆ {x | ∀ i, x i ∈ I i} ∧ exterior α = w - v := by
  let a := fun x => top w x - top v x
  have ha : ContDiff ℝ ∞ a := (smooth_top hw).sub (smooth_top hv)
  have hs : tsupport a ⊆ tsupport w ∪ tsupport v := by
    apply closure_minimal _ ((isClosed_tsupport w).union (isClosed_tsupport v))
    intro x hx
    by_contra h
    have ew : w x = 0 := by
      by_contra hn
      exact h (.inl (subset_tsupport w hn))
    have ev : v x = 0 := by
      by_contra hn
      exact h (.inr (subset_tsupport v hn))
    apply hx
    simp [a, top, ew, ev]
  have ca : HasCompactSupport a :=
    ((show IsCompact (tsupport w) from cw).union cv).of_isClosed_subset (isClosed_tsupport a) hs
  have ia : (∫ x, a x) = 0 := by
    simp only [integral, setIntegral_univ] at iw iv
    unfold a
    rw [integral_sub ((smooth_top hw).continuous.integrable_of_hasCompactSupport (compact_top cw))
      ((smooth_top hv).continuous.integrable_of_hasCompactSupport (compact_top cv)), iw, iv, sub_self]
  obtain ⟨V,hV,cV,sV,dV⟩ := boxPrimitive (Nat.succ_pos k) I ho hc a ha ca
    (hs.trans (union_subset sw sv)) ia
  obtain ⟨T,hT⟩ := signedCoordinates k
  let α : field (k+1) k := fun x => T.symm (fun j => V j x)
  have hα : ContDiff ℝ ∞ α := T.symm.contDiff.comp
    (show ContDiff ℝ ∞ (fun x j => V j x) from contDiff_pi.mpr hV)
  have c : IsCompact (⋃ j, tsupport (V j)) := isCompact_iUnion cV
  have s : tsupport α ⊆ ⋃ j, tsupport (V j) := by
    apply closure_minimal _ c.isClosed
    intro x hx
    by_contra hn
    have e : (fun j => V j x) = 0 := by
      funext j
      by_contra hj
      exact hn (mem_iUnion.mpr ⟨j, subset_tsupport (V j) hj⟩)
    exact hx (by unfold α; rw [e, map_zero])
  refine ⟨α, hα, c.of_isClosed_subset (isClosed_tsupport α) s, s.trans (iUnion_subset sV), ?_⟩
  have coeff (j) : signedCoeff α j = V j := by
    funext x
    exact (hT (α x) j).symm.trans (congrFun (T.apply_symm_apply (fun i => V i x)) j)
  funext x
  have e : top (exterior α) x = a x := by
    rw [exterior_divergence α x (hα.differentiable (by simp) x)]
    simp_rw [coeff]
    exact dV x
  change AN02.Forms.coefficient (exterior α x) = AN02.Forms.coefficient ((w - v) x) at e
  exact (AN02.Forms.expansion _).trans ((congrArg (fun r : ℝ =>
    r • AN02.Forms.equiv _ _ (volumeForm (k+1))) e).trans (AN02.Forms.expansion _).symm)

theorem homotopy_integral_eq (U : Set (E (k+1))) (G : ℝ × E (k+1) → E (k+1))
    (w : field (k+1) (k+1)) (hu : IsOpen U) (hb : Bornology.IsBounded U)
    (hg : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ closure U, ContDiffAt ℝ ∞ G z)
    (hw : smooth w) (hz : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, G (t,x) ∉ tsupport w) :
    integral U (pullback (fun x => G (0,x)) w) =
      integral U (pullback (fun x => G (1,x)) w) := by
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : ℝ)) (C := 0) (homotopy_deriv_zero U G w hu hb hg hw hz)
    (by simp) (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using h

end FourVolumeAnalysis.AN17.Forms
