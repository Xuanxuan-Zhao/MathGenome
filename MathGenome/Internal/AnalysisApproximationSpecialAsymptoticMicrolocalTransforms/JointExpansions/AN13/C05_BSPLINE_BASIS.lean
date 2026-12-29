import Mathlib.Algebra.BigOperators.Intervals
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C05_BSPLINE_BASIS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C05_BSPLINE_RECURSION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C05_SPLINE_SPACE
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointExpansions.AN13.KnotData
open Polynomial Filter Topology Set Finset
open private endpoints from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C05_SPLINE_SPACE
open private atKnot from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.SplineLimit
variable (d : KnotData)

private theorem cancel (r s : ℕ) (hr : r ≤ d.p) (hk : s+r < d.n)
    (gap : knot d.knots (s+r) < knot d.knots (s+r+1))
    (c : ℕ → ℝ)
    (hz : ∀ x ∈ Set.Ioo (knot d.knots (s+r)) (knot d.knots (s+r+1)),
      ∑ j ∈ range (r+1), c j * bspline d.knots r (s+j) x = 0) :
    ∀ j ≤ r, c j = 0 := by
  have len := d.knots_length
  induction r generalizing s c with
  | zero =>
    obtain ⟨x,hx⟩ := exists_between gap
    have h := hz x hx
    simp at h
    have hp := (bspline_basic (clamped_knots d 0 hr)
      (show validIndex d.knots 0 s by unfold validIndex; omega)).2.2 x hx.1 hx.2
    intro j hj
    rw [show j = 0 by omega]
    exact h.resolve_right hp.ne'
  | succ r ih =>
    let t := d.knots
    have L : t.length = d.n + (d.p+1) := len
    have C := clamped_knots d (r+1) hr
    let D := fun i => knot t (i+r+1) - knot t i
    let a : ℕ → ℝ := fun j => (c (j+1) - c j) / D (s+1+j)
    have ha : ∀ j ≤ r, a j = 0 := by
      apply ih (s+1) (by omega) (by omega) (by rw [show s+1+r = s+r.succ by omega]; exact gap)
      rw [show s+1+r = s+r.succ by omega]
      intro x hx
      let B := fun j => bspline t r (s+j) x / D (s+j)
      have hd : HasDerivAt (fun y => ∑ j ∈ range (r+2), c j * bspline t (r+1) (s+j) y)
          (∑ j ∈ range (r+2), c j * (((r+1 : ℕ) : ℝ) * (B j - B (j+1)))) x := by
        apply HasDerivAt.fun_sum
        intro j hj
        have hj' := mem_range.mp hj
        dsimp [B,D]
        rw [← Nat.add_assoc, show s+j+1+r+1 = s+j+r+2 by omega]
        exact (bspline_hasDerivAt t _ r (s+j) d.knots_ordered (by omega : s+r.succ+1 < t.length)
          (by unfold validIndex; omega) x hx).const_mul _
      have he := hd.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (show (fun y => ∑ j ∈ range (r+2), c j * bspline t (r+1) (s+j) y) =ᶠ[𝓝 x]
          fun _ => 0 from by
            filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using hz y hy))
      have b0 : B 0 = 0 := by
        have h := (bspline_basic C.down
          (show validIndex d.knots r s by unfold validIndex; omega)).2.1 x (.inr (.inl hx.1))
        simp [B,t,h]
      have be : B (r+1+1) = 0 := by
        have h := (bspline_basic C.down
          (show validIndex d.knots r (s+(r+1+1)) by unfold validIndex; omega)).2.1 x
          (.inl (by rw [← Nat.add_assoc]; exact hx.2))
        simp only [B,t,h,zero_div]
      apply mul_left_cancel₀ (show ((r+1 : ℕ) : ℝ) ≠ 0 by positivity)
      rw [mul_zero, ← he]
      simp only [mul_sub, sum_sub_distrib]
      rw [sum_range_succ' (fun j => c j * (↑(r+1 : ℕ) * B j)),
        sum_range_succ (fun j => c j * (↑(r+1 : ℕ) * B (j+1))), b0, be]
      simp only [mul_zero, add_zero, ← sum_sub_distrib, mul_sum]
      apply sum_congr rfl
      intro j _
      dsimp [a,B,t]
      rw [show s+1+j = s+(j+1) by omega]
      ring
    have eq (j : ℕ) (hj : j ≤ r+1) : c j = c 0 := by
      induction j with
      | zero => rfl
      | succ j ind =>
        have pos : 0 < D (s+1+j) := sub_pos.mpr <|
          (C.mono (show s+1+j ≤ s+r.succ by omega) (by omega)).trans_lt <|
          gap.trans_le (C.mono (by omega) (by omega))
        exact (sub_eq_zero.mp ((div_eq_zero_iff.mp (ha j (by omega))).resolve_right pos.ne')).trans
          (ind (by omega))
    obtain ⟨x,hx⟩ := exists_between gap
    have z : c 0 * (∑ j ∈ range (r+2), bspline t (r+1) (s+j) x) = 0 := by
      rw [mul_sum, ← hz x hx]
      exact sum_congr rfl fun j hj => by rw [eq j (by have := mem_range.mp hj; omega)]
    have pos : 0 < ∑ j ∈ range (r+2), bspline t (r+1) (s+j) x := by
      apply sum_pos
      · intro j hj
        have := mem_range.mp hj
        exact (bspline_basic C (show validIndex d.knots (r+1) (s+j) by unfold validIndex; omega)).2.2 x
          ((C.mono (by omega) (by omega)).trans_lt hx.1) (hx.2.trans_le (C.mono (by omega) (by omega)))
      · exact nonempty_range_iff.mpr (by omega)
    exact fun j hj => (eq j hj).trans ((mul_eq_zero.mp z).resolve_right pos.ne')

private theorem sumExtend {n : ℕ} (c : Fin n → ℝ) (f : ℕ → ℝ) :
    ∑ j ∈ range n, (if h : j < n then c ⟨j,h⟩ else 0) * f j =
      ∑ j, c j * f j.val := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp

theorem localIndependence : localIndependenceSpec := by
  intro D r hr k hk hg
  have C := clamped_knots D D.p le_rfl
  have lo : r ≤ k := by
    by_contra! h
    rw [C.first k (by omega), C.first (k+1) (by omega)] at hg
    exact lt_irrefl _ hg
  have hi : k < D.n := by
    by_contra! h
    have := D.knots_length
    rw [C.last k (by omega) (by omega), C.last (k+1) hk (by omega)] at hg
    exact lt_irrefl _ hg
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have e := Nat.sub_add_cancel lo
  apply Eq.trans (show c i = (if h : i.val < r+1 then c ⟨i.val,h⟩ else 0) by rw [dif_pos i.isLt])
  refine D.cancel r (k-r) hr (by omega) (by rw [e]; exact hg)
    (fun j => if h : j < r+1 then c ⟨j,h⟩ else 0) ?_ i.val (by omega)
  rw [e]
  intro x hx
  rw [sumExtend c (fun j => bspline D.knots r (k-r+j) x)]
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using
    congrFun hc ⟨x,hx⟩

private def blocks (l : List (Fin d.k)) := l.flatMap fun j => List.replicate (d.mult j) (d.ξ j)
private def spanIdx (i : Fin (d.k+1)) :=
  d.p + (d.blocks ((List.finRange d.k).take i.val)).length

private lemma idxZero : d.spanIdx 0 = d.p := by simp [spanIdx,blocks]
private lemma idxLast : d.spanIdx (Fin.last d.k) + 1 = d.n := by
  have e : d.knots.length = d.p+1 + (d.blocks (List.finRange d.k)).length + (d.p+1) := by
    simp only [knots,List.length_append,List.length_replicate,blocks]
  rw [d.knots_length] at e
  simpa [spanIdx,List.take_of_length_le (show (List.finRange d.k).length ≤ d.k by simp)] using (show d.p + (d.blocks (List.finRange d.k)).length + 1 = d.n by omega)

private lemma blockInfo (j : Fin d.k) :
    d.spanIdx j.succ = d.spanIdx j.castSucc + d.mult j ∧
    ∀ i, d.spanIdx j.castSucc < i → i ≤ d.spanIdx j.succ →
      i < d.knots.length ∧ knot d.knots i = d.ξ j := by
  let l := List.finRange d.k
  have hj : j.val < l.length := by simp [l]
  have get : l[j.val] = j := by simp [l]
  let u := List.replicate (d.p+1) d.a ++ d.blocks (l.take j.val)
  have hu : u.length = d.spanIdx j.castSucc + 1 := by
    simp only [u,List.length_append,List.length_replicate,spanIdx,Fin.val_castSucc,l]
    omega
  have hs : d.spanIdx j.succ = d.spanIdx j.castSucc + d.mult j := by
    unfold spanIdx
    rw [Fin.val_succ,Fin.val_castSucc,List.take_succ_eq_append_getElem hj,get]
    simp [blocks,l,add_assoc]
  refine ⟨hs, ?_⟩
  intro i h₁ h₂
  have split : d.knots = u ++ (List.replicate (d.mult j) (d.ξ j) ++
      (d.blocks (l.drop (j.val+1)) ++ List.replicate (d.p+1) d.b)) := by
    change List.replicate (d.p+1) d.a ++ d.blocks l ++ _ = _
    conv => lhs; arg 1; arg 2; arg 2; rw [← List.take_append_drop (j.val+1) l]
    rw [List.take_succ_eq_append_getElem hj,get]
    simp [u,blocks,List.append_assoc]
  have hi : i < d.knots.length := by
    rw [split,List.length_append,hu,List.length_append,List.length_replicate]
    omega
  refine ⟨hi, ?_⟩
  rw [atKnot hi]
  simp only [split,List.getElem_append_right (show u.length ≤ i by omega),
    List.getElem_append_left (show i-u.length < (List.replicate (d.mult j) (d.ξ j)).length by
      rw [List.length_replicate]; omega),List.getElem_replicate]

private lemma spanInfo (i : Fin (d.k+1)) :
    d.p ≤ d.spanIdx i ∧ d.spanIdx i < d.n ∧
    knot d.knots (d.spanIdx i) = d.left i ∧ knot d.knots (d.spanIdx i+1) = d.right i := by
  refine ⟨Nat.le_add_right _ _, ?_, ?_, ?_⟩
  · induction i using Fin.reverseInduction with
    | last => have := d.idxLast; omega
    | cast j ih => have := (d.blockInfo j).1; omega
  · cases i using Fin.cases with
    | zero => simpa [left,idxZero] using (clamped_knots d d.p le_rfl).first d.p le_rfl
    | succ j =>
      obtain ⟨h,e⟩ := d.blockInfo j
      have := (d.bounds j).1
      simpa [left] using (e _ (by omega) le_rfl).2
  · cases i using Fin.lastCases with
    | last =>
      rw [idxLast]
      simpa [right] using (clamped_knots d d.p le_rfl).last d.n
        (by rw [knots_length]; omega) (by rw [knots_length]; omega)
    | cast j =>
      obtain ⟨h,e⟩ := d.blockInfo j
      have := (d.bounds j).1
      simpa [right] using (e (d.spanIdx j.castSucc+1) (by omega) (by omega)).2

private lemma evalJet (P : ℝ[X]) (q : ℕ) :
    iteratedDeriv q (fun x => P.eval x) = fun x => (derivative^[q] P).eval x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
    exact funext fun x => ((derivative^[q] P).hasDerivAt x).deriv

private lemma jetLimit {f : ℝ → ℝ} {u a b : ℝ} {q : ℕ}
    (hc : ContinuousAt (iteratedDeriv q f) u) (P : ℝ[X])
    (h : ∀ x ∈ Set.Ioo a b, f x = P.eval x)
    (s : Set ℝ) [NeBot (𝓝[s] u)] (hs : Set.Ioo a b ∈ 𝓝[s] u) :
    (derivative^[q] P).eval u = iteratedDeriv q f u := by
  apply tendsto_nhds_unique (((derivative^[q] P).hasDerivAt u).continuousAt.continuousWithinAt
    (s := s)).tendsto
  apply hc.continuousWithinAt.tendsto.congr'
  filter_upwards [hs] with x hx
  have he : f =ᶠ[𝓝 x] fun y => P.eval y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using h y hy
  simpa only [evalJet] using he.iteratedDeriv_eq q

theorem clampedFamily_mem (i : Fin d.n) : d.clampedFamily i ∈ d.space := by
  have C := clamped_knots d d.p le_rfl
  have len := d.knots_length
  have vi : validIndex d.knots d.p i.val := by unfold validIndex; omega
  have rep (u : Fin (d.k+1)) : ∃ P : ℝ[X], P.natDegree ≤ d.p ∧
      ∀ x, d.onPiece u x → bspline d.knots d.p i.val x = P.eval x := by
    obtain ⟨_,hi,l,r⟩ := d.spanInfo u
    obtain ⟨P,hp,e⟩ := bspline_pieces C vi (d.spanIdx u) (by omega)
      (by rw [l,r]; exact (endpoints d u).2.1)
    refine ⟨P,hp,fun x hx => e x ?_⟩
    unfold knotSpan
    rw [l,r]
    refine ⟨hx.1,hx.2.imp_right ?_⟩
    rintro ⟨hu,hx⟩
    exact ⟨hx,by simp [hu,right]⟩
  choose P hp e using rep
  refine ⟨P,hp,?_,fun u x hx => e u _ hx⟩
  intro j q hq
  obtain ⟨hs,hb⟩ := d.blockInfo j
  obtain ⟨_,hi,l,r⟩ := d.spanInfo j.castSucc
  obtain ⟨_,hi',l',r'⟩ := d.spanInfo j.succ
  have m := (d.bounds j).1
  have L := (endpoints d j.castSucc).2.1
  have R := (endpoints d j.succ).2.1
  simp only [right,Fin.snoc_castSucc] at r L
  simp only [left,Fin.cons_succ] at l' R
  have sm := bspline_smooth C vi (d.spanIdx j.castSucc) (d.mult j) (d.ξ j) m
    (by omega) (by omega) (by rw [l]; exact L) r (by rw [← hs,l'])
    (by rw [← hs,r']; exact R)
  have hc : ContinuousAt (iteratedDeriv q (bspline d.knots d.p i.val)) (d.ξ j) := by
    rw [iteratedDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin q) ℝ).symm.continuous.continuousAt.comp
      (sm.continuousAt_iteratedFDeriv (by exact_mod_cast (show q ≤ d.p - d.mult j by omega)))
  apply Eq.trans (jetLimit hc (P j.castSucc) ?_ (Set.Iio _) (Ioo_mem_nhdsLT L))
  · symm
    apply jetLimit hc _ _ (Set.Ioi _) (Ioo_mem_nhdsGT R)
    intro x hx
    exact e _ x ⟨by simpa [left] using hx.1.le, .inl hx.2⟩
  · intro x hx
    exact e _ x ⟨hx.1.le,.inl (by simpa [right] using hx.2)⟩

private theorem globalIndependent : LinearIndependent ℝ d.clampedFamily := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let a : ℕ → ℝ := fun j => if h : j < d.n then c ⟨j,h⟩ else 0
  have C := clamped_knots d d.p le_rfl
  have len := d.knots_length
  have zeroOn (u : Fin (d.k+1)) (lo : d.spanIdx u ≤ i.val + d.p)
      (hi : i.val ≤ d.spanIdx u) : c i = 0 := by
    obtain ⟨hp,hn,l,r⟩ := d.spanInfo u
    let s := d.spanIdx u - d.p
    have E : s + d.p = d.spanIdx u := Nat.sub_add_cancel hp
    have gap : knot d.knots (s+d.p) < knot d.knots (s+d.p+1) := by
      rw [E,l,r]
      exact (endpoints d u).2.1
    have z : ∀ x ∈ Set.Ioo (knot d.knots (s+d.p)) (knot d.knots (s+d.p+1)),
        ∑ j ∈ range (d.p+1), a (s+j) * bspline d.knots d.p (s+j) x = 0 := by
      intro x hx
      have hx' : x ∈ Set.Icc d.a d.b := by
        rw [E,l,r] at hx
        exact ⟨(endpoints d u).1.trans hx.1.le,hx.2.le.trans (endpoints d u).2.2⟩
      let f := fun j => a j * bspline d.knots d.p j x
      have allz : ∑ j ∈ range d.n, f j = 0 := by
        unfold f a
        rw [sumExtend c (fun j => bspline d.knots d.p j x)]
        simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,clampedFamily]
          using congrFun hc ⟨x,hx'⟩
      have sub : Finset.Ico s (s+d.p+1) ⊆ range d.n := by
        intro j hj
        have := Finset.mem_Ico.mp hj
        exact mem_range.mpr (by omega)
      have he : ∑ j ∈ Finset.Ico s (s+d.p+1), f j = 0 := by
        refine (sum_subset sub ?_).trans allz
        intro j hj ho
        have hj' := mem_range.mp hj
        rw [Finset.mem_Ico] at ho
        apply mul_eq_zero_of_right
        apply (bspline_basic C (show validIndex d.knots d.p j by unfold validIndex; omega)).2.1
        by_cases h : j < s
        · exact .inr (.inl ((C.mono (by omega) (by omega)).trans_lt hx.1))
        · exact .inl (hx.2.trans_le (C.mono (by omega) (by omega)))
      rw [sum_Ico_eq_sum_range,show s+d.p+1-s = d.p+1 by omega] at he
      exact he
    have h := d.cancel d.p s le_rfl (by omega) gap (fun j => a (s+j)) z (i.val-s) (by omega)
    rw [Nat.add_sub_of_le (by omega : s ≤ i.val)] at h
    simpa only [a,dif_pos i.isLt] using h
  have upto (u : Fin (d.k+1)) (hi : i.val ≤ d.spanIdx u) : c i = 0 := by
    induction u using Fin.induction with
    | zero => exact zeroOn _ (by rw [idxZero]; omega) hi
    | succ j ih =>
      by_cases h : i.val ≤ d.spanIdx j.castSucc
      · exact ih h
      have := (d.bounds j).2
      have := (d.blockInfo j).1
      exact zeroOn _ (by omega) hi
  exact upto (Fin.last d.k) (by have := d.idxLast; omega)

theorem clampedBasis : clampedBasisSpec := by
  intro D
  have h := D.globalIndependent
  refine ⟨h, ?_⟩
  obtain ⟨_,sp,dim⟩ := splineDimension D
  haveI : FiniteDimensional ℝ D.space := by
    rw [← sp]
    exact Module.Finite.span_of_finite ℝ (Set.finite_range _)
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact D.clampedFamily_mem i
  · rw [finrank_span_eq_card h, Fintype.card_fin,dim]

end JointExpansions.AN13.KnotData
