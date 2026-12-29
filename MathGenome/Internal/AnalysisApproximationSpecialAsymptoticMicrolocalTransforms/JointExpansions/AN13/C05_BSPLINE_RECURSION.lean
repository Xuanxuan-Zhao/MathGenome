import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C05_BSPLINE_RECURSION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.SplineSupport
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.SplineDerivative
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointExpansions.AN13
open Filter Topology Set Polynomial
open private atKnot ordered from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.SplineLimit

theorem clamped_knots (d : KnotData) (r : ℕ) (hr : r ≤ d.p) :
    Clamped d.knots r d.a d.b := by
  refine ⟨d.ab, by rw [d.knots_length]; unfold KnotData.n; omega,
    fun {_ _} h hj => ordered d.knots_ordered h hj, ?_, ?_, d.knots_last⟩
  · intro i hi
    rw [atKnot (by rw [d.knots_length]; omega)]
    unfold KnotData.knots
    rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_replicate]
  · intro i hi he
    rw [atKnot hi]
    unfold KnotData.knots at *
    rw [List.getElem_append_right (by rw [List.length_append,List.length_replicate] at he; omega),
      List.getElem_replicate]

variable {t : List ℝ} {a b u : ℝ} {r i j : ℕ}

private theorem pairwiseOfClamp (c : Clamped t r a b) : t.Pairwise (· ≤ ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj h
  rw [← atKnot hi, ← atKnot hj]
  exact c.mono h.le hj

private theorem central (c : Clamped t (r+1) a b) (v : validIndex t (r+1) j)
    (l : knot t j < u) (e : knot t (j+1) = u) (f : knot t (j+r+1) = u)
    (w : u < knot t (j+r+2)) :
    ContinuousAt (bspline t (r+1) j) u ∧ bspline t (r+1) j u = 1 := by
  unfold validIndex at v
  have vl : validIndex t r j := by unfold validIndex; omega
  have vr : validIndex t r (j+1) := by unfold validIndex; omega
  obtain ⟨P,_,p,hp⟩ := bspline_rightOrder c.down vl (r+1) (by omega) le_rfl
    (by rw [show j+r+2-(r+1) = j+1 by omega,e,f])
    (by rw [show j+r+1-(r+1) = j by omega,f]; exact l)
  obtain ⟨Q,_,q,hq⟩ := bspline_leftOrder c.down vr (r+1) (by omega) le_rfl
    (by rw [show j+1+(r+1)-1 = j+r+1 by omega,e,f])
    (by rw [show j+1+(r+1) = j+r+2 by omega,e]; exact w)
  simp only [show j+r+1-(r+1) = j by omega, f, Nat.sub_self, pow_zero, one_mul] at hp p
  simp only [show j+1+(r+1) = j+r+2 by omega,e,Nat.sub_self,pow_zero,one_mul] at hq q
  have L : Tendsto (bspline t (r+1) j) (𝓝[<] u) (𝓝 1) := by
    have H := ((continuousAt_id (x := u) |>.sub (continuousAt_const (y := knot t j))).div_const
      (u - knot t j)).mul (P.hasDerivAt u).continuousAt
    apply Tendsto.congr' _ (show Tendsto (fun x => (x-knot t j)/(u-knot t j)*P.eval x)
      (𝓝[<] u) (𝓝 1) from by
        simpa [p trivial,div_self (sub_ne_zero.mpr l.ne')] using! H.continuousWithinAt (s := Iio u) |>.tendsto)
    filter_upwards [Ioo_mem_nhdsLT l] with x hx
    rw [bspline,f,hp x hx.1 hx.2,(bspline_basic c.down vr).2.1 x (.inl (by rw [e]; exact hx.2)),
      mul_zero,add_zero]
  have R : Tendsto (bspline t (r+1) j) (𝓝[>] u) (𝓝 1) := by
    have H := (((continuousAt_const (y := knot t (j+r+2))).sub (continuousAt_id (x := u))).div_const
      (knot t (j+r+2)-u)).mul (Q.hasDerivAt u).continuousAt
    apply Tendsto.congr' _ (show Tendsto (fun x => (knot t (j+r+2)-x)/(knot t (j+r+2)-u)*Q.eval x)
      (𝓝[>] u) (𝓝 1) from by
        simpa [q trivial,div_self (sub_ne_zero.mpr w.ne')] using! H.continuousWithinAt (s := Ioi u) |>.tendsto)
    filter_upwards [Ioo_mem_nhdsGT w] with x hx
    rw [bspline,e,hq x hx.1.le hx.2,(bspline_basic c.down vl).2.1 x (.inr (.inl (by rw [f]; exact hx.1))),
      mul_zero,zero_add]
  obtain ⟨S,_,hs⟩ := bspline_pieces c v (j+r+1) (by omega) (by rw [f]; exact w)
  have A : Tendsto (bspline t (r+1) j) (𝓝[>] u) (𝓝 (S.eval u)) := by
    apply ((S.hasDerivAt u).continuousAt.continuousWithinAt (s := Ioi u)).tendsto.congr'
    filter_upwards [Ioo_mem_nhdsGT w] with x hx
    exact (hs x ⟨by rw [f]; exact hx.1.le, .inl hx.2⟩).symm
  have E := (hs u ⟨f.le,.inl w⟩).trans (tendsto_nhds_unique A R)
  refine ⟨continuousAt_iff_continuous_left_right.mpr ⟨continuousWithinAt_Iio_iff_Iic.mp ?_,
    continuousWithinAt_Ioi_iff_Ici.mp ?_⟩, E⟩
  · unfold ContinuousWithinAt; rw [E]; exact L
  · unfold ContinuousWithinAt; rw [E]; exact R

private theorem otherContinuous (c : Clamped t r a b) (vi : validIndex t r i)
    (vj : validIndex t r j) (hu : u ∈ Ioo a b)
    (C : ContinuousAt (bspline t r j) u) (E : bspline t r j u = 1) :
    ContinuousAt (bspline t r i) u := by
  by_cases eq : i = j
  · rwa [eq]
  have N := (bspline_basic c vi).1
  have bound (x : ℝ) (hx : x ∈ Ioo a b) :
      bspline t r i x ≤ 1 - bspline t r j x := by
    rw [le_sub_iff_add_le, ← bspline_partition c x (Ioo_subset_Icc_self hx)]
    have sub : ({i,j} : Finset ℕ) ⊆ Finset.range (t.length-r-1) := by
      unfold validIndex at vi vj
      intro k hk
      simp at hk ⊢
      omega
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => bspline t r k x) sub
      (fun k hk _ => (bspline_basic c (i := k) (by
        simp at hk; unfold validIndex; omega)).1 x)
    simpa [eq] using h
  have z : bspline t r i u = 0 := le_antisymm (by simpa [E] using bound u hu) (N u)
  unfold ContinuousAt
  rw [z]
  have H : Tendsto (fun x => 1 - bspline t r j x) (𝓝 u) (𝓝 0) := by
    simpa [E] using (tendsto_const_nhds (x := (1 : ℝ))).sub C.tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (Eventually.of_forall N) (eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) bound)

private theorem extendSmooth {f g : ℝ → ℝ} {n : ℕ} (l : a < u) (w : u < b)
    (L : ∀ x ∈ Ioo a u, HasDerivAt f (g x) x)
    (R : ∀ x ∈ Ioo u b, HasDerivAt f (g x) x)
    (C : ContinuousAt f u) (D : ContDiffAt ℝ n g u) :
    ContDiffAt ℝ (n+1) f u := by
  have A : HasDerivWithinAt f (g u) (Ici u) u := by
    apply hasDerivWithinAt_Ici_of_tendsto_deriv
      (show DifferentiableOn ℝ f (Ioo u b) from fun x hx =>
        (R x hx).differentiableAt.differentiableWithinAt) C.continuousWithinAt (Ioo_mem_nhdsGT w)
    apply (D.continuousAt.continuousWithinAt (s := Ioi u)).tendsto.congr'
    filter_upwards [Ioo_mem_nhdsGT w] with x hx
    exact (R x hx).deriv.symm
  have B : HasDerivWithinAt f (g u) (Iic u) u := by
    apply hasDerivWithinAt_Iic_of_tendsto_deriv
      (show DifferentiableOn ℝ f (Ioo a u) from fun x hx =>
        (L x hx).differentiableAt.differentiableWithinAt) C.continuousWithinAt (Ioo_mem_nhdsLT l)
    apply (D.continuousAt.continuousWithinAt (s := Iio u)).tendsto.congr'
    filter_upwards [Ioo_mem_nhdsLT l] with x hx
    exact (L x hx).deriv.symm
  have U : HasDerivAt f (g u) u := by simpa using B.union A
  refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fun x => ContinuousLinearMap.toSpanSingleton ℝ (g x),
    ⟨Ioo a b,Ioo_mem_nhds l w, ?_⟩, ?_⟩
  · intro x hx
    rcases lt_trichotomy x u with h|rfl|h
    · exact (L x ⟨hx.1,h⟩).hasFDerivAt
    · exact U.hasFDerivAt
    · exact (R x ⟨h,hx.2⟩).hasFDerivAt
  · exact ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip.contDiff.contDiffAt).comp u D

theorem bspline_smooth : splineSmoothSpec := by
  intro t r i a b c vi j h u pos hr len l e f w
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    let g : ℝ → ℝ := fun x => ((r+1 : ℕ) : ℝ) *
      (bspline t r i x / (knot t (i+r+1) - knot t i) -
        bspline t r (i+1) x / (knot t (i+r+2) - knot t (i+1)))
    have L : ∀ x ∈ Ioo (knot t j) u, HasDerivAt (bspline t (r+1) i) (g x) x := by
      intro x hx
      exact bspline_hasDerivAt t j r i (pairwiseOfClamp c) (by omega) vi x
        ⟨hx.1, by rw [e]; exact hx.2⟩
    have R : ∀ x ∈ Ioo u (knot t (j+h+1)), HasDerivAt (bspline t (r+1) i) (g x) x := by
      intro x hx
      exact bspline_hasDerivAt t (j+h) r i (pairwiseOfClamp c) len vi x
        ⟨by rw [f]; exact hx.1, hx.2⟩
    by_cases eq : h = r+1
    · subst h
      have vj : validIndex t (r+1) j := len
      have hu : u ∈ Ioo a b := by
        refine ⟨lt_of_le_of_lt ?_ l, w.trans_le (c.upper len)⟩
        rw [← c.first 0 (Nat.zero_le _)]
        exact c.mono (Nat.zero_le _) (by omega)
      obtain ⟨C,E⟩ := central c vj l e f w
      rw [Nat.sub_self,Nat.cast_zero,contDiffAt_zero]
      refine ⟨_,Ioo_mem_nhds l w,?_⟩
      intro x hx
      apply ContinuousAt.continuousWithinAt
      rcases lt_trichotomy x u with z|rfl|z
      · exact (L x ⟨hx.1,z⟩).continuousAt
      · exact otherContinuous c vi vj hu C E
      · exact (R x ⟨z,hx.2⟩).continuousAt
    have hl := ih (i := i) c.down (by unfold validIndex at *; omega) (by omega)
    have hr' := ih (i := i+1) c.down (by unfold validIndex at *; omega) (by omega)
    have D : ContDiffAt ℝ (↑(r-h)) g u :=
      contDiffAt_const.mul ((hl.div_const _).sub (hr'.div_const _))
    have C : ContinuousAt (bspline t (r+1) i) u := by
      simp only [bspline]
      exact (((continuousAt_id.sub continuousAt_const).div_const _).mul hl.continuousAt).add
        (((continuousAt_const.sub continuousAt_id).div_const _).mul hr'.continuousAt)
    rw [show r+1-h = r-h+1 by omega, Nat.cast_add,Nat.cast_one]
    exact extendSmooth l w L R C D

theorem bspline_recursion : splineRecursionSpec :=
  ⟨clamped_knots, bspline_basic, bspline_partition, bspline_leftOrder, bspline_rightOrder,
    bspline_hasDerivAt, bspline_smooth⟩

end JointExpansions.AN13
