import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C05_SCHOENBERG_WHITNEY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.SplineZeroBound
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Order.Interval.Finset.Fin
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointExpansions.AN13.KnotData
open Set
open private valid width leftMono rightMono closedSupport interiorZero from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.SplineBlocks

private lemma endpointRepeats {t : List ℝ} {p i : ℕ} {a b x : ℝ}
    (C : Clamped t p a b) (v : validIndex t p i) (h : bspline t p i x ≠ 0) :
    (x ≤ knot t i → knot t (i+p) ≤ x) ∧
    (knot t (i+p+1) ≤ x → x ≤ knot t (i+1)) := by
  induction p generalizing i with
  | zero =>
    have off := (bspline_basic C v).2.1 x
    have L := le_of_not_gt fun lt => h (off (.inl lt))
    have R := le_of_not_gt fun lt => h (off (.inr (.inl lt)))
    exact ⟨fun _ => L, fun _ => R⟩
  | succ p ih =>
    have off := (bspline_basic C v).2.1 x
    have L := le_of_not_gt fun lt => h (off (.inl lt))
    have R := le_of_not_gt fun lt => h (off (.inr (.inl lt)))
    unfold validIndex at v
    rw [bspline] at h
    constructor
    · intro A
      rw [sub_eq_zero.mpr (A.antisymm L),zero_div,zero_mul,zero_add] at h
      have V : validIndex t p (i+1) := by unfold validIndex; omega
      have H := ih C.down V (right_ne_zero_of_mul h)
      rw [show i+(p+1) = i+1+p by omega]
      exact H.1 (A.trans (C.mono (by omega) (by omega)))
    · intro A
      rw [show i+p+2 = i+(p+1)+1 by omega,sub_eq_zero.mpr (A.antisymm R),zero_div,zero_mul,add_zero] at h
      have V : validIndex t p i := by unfold validIndex; omega
      have H := ih C.down V (right_ne_zero_of_mul h)
      exact H.2 ((C.mono (by omega) v).trans A)

variable (d : KnotData) (x : Fin d.n → ℝ)

private lemma diagonalPositive (hx : StrictMono x)
    (hd : (d.interpolationMatrix x).det ≠ 0) (i : Fin d.n) :
    0 < bspline d.knots d.p i.val (x i) := by
  rw [Matrix.det_apply] at hd
  obtain ⟨σ,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have nz (j) : bspline d.knots d.p j.val (x (σ j)) ≠ 0 := by
    intro e
    apply hs
    rw [Finset.prod_eq_zero (f := fun k => d.interpolationMatrix x (σ k) k) (Finset.mem_univ j) (show d.interpolationMatrix x (σ j) j = 0 from e),
      smul_zero]
  have C := clamped_knots d d.p le_rfl
  have B := bspline_basic C (valid d i)
  by_cases fix : σ i = i
  · have h := nz i
    rw [fix] at h
    exact (B.1 _).lt_of_ne h.symm
  apply B.2.2
  · by_contra! h
    have count : (Finset.Ici i).card ≤ (Finset.Ioi i).card := by
      apply Finset.card_le_card_of_injOn σ _ σ.injective.injOn
      intro j hj
      apply Finset.mem_Ioi.mpr
      by_contra! bad
      have ij := Finset.mem_Ici.mp hj
      have w := (hx.monotone bad).trans h
      have sub := (closedSupport d j _ (nz j)).1
      have eq : σ j = i := hx.injective (le_antisymm (hx.monotone bad)
        (h.trans ((leftMono d ij).trans sub)))
      have lt : i < j := ij.lt_of_ne (by rintro rfl; contradiction)
      have rep := (endpointRepeats C (valid d j) (nz j)).1 (w.trans (leftMono d ij))
      exact (width d i).not_ge ((C.mono (show i.val+d.p+1 ≤ j.val+d.p by omega)
        (by rw [knots_length]; omega)).trans (rep.trans w))
    rw [Fin.card_Ici,Fin.card_Ioi] at count
    omega
  · by_contra! h
    have count : (Finset.Iic i).card ≤ (Finset.Iio i).card := by
      apply Finset.card_le_card_of_injOn σ _ σ.injective.injOn
      intro j hj
      apply Finset.mem_Iio.mpr
      by_contra! bad
      have ji := Finset.mem_Iic.mp hj
      have w := h.trans (hx.monotone bad)
      have sub := (closedSupport d j _ (nz j)).2
      have eq : σ j = i := hx.injective (le_antisymm
        (sub.trans ((rightMono d ji).trans h)) (hx.monotone bad))
      have lt : j < i := ji.lt_of_ne (by rintro rfl; contradiction)
      have rep := (endpointRepeats C (valid d j) (nz j)).2 ((rightMono d ji).trans w)
      exact (width d i).not_ge ((w.trans rep).trans (C.mono (by omega)
        (by rw [knots_length]; omega)))
    rw [Fin.card_Iic,Fin.card_Iio] at count
    omega

private lemma nonsingular (hx : StrictMono x) (mem : ∀ i, x i ∈ Icc d.a d.b)
    (pos : ∀ i, 0 < bspline d.knots d.p i.val (x i)) :
    (d.interpolationMatrix x).det ≠ 0 := by
  intro h
  obtain ⟨c,hc,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have zeros (i) : d.splineSum c (x i) = 0 := by
    simpa only [Matrix.mulVec, dotProduct, interpolationMatrix, Matrix.of_apply,
      Pi.zero_apply, splineSum, mul_comm] using congrFun hz i
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
  change c i ≠ 0 at hi
  have xi := interiorZero d c i hi _ (mem i) (pos i) (zeros i)
  by_cases hp : 1 ≤ d.p
  · have hz' : x i ∈ d.activeUnion c := ⟨i,hi,xi⟩
    obtain ⟨l,r,lr,_,_,comp,block,_,⟨f,cont,eq⟩,_,inside⟩ := splineBlocks d hp c hc _ hz'
    have sub : Ioo (d.supportLeft l) (d.supportRight r) ⊆ d.activeUnion c := by
      rw [← comp]
      exact connectedComponentIn_subset _ _
    have bound := (splineZeroBound d hp c l r lr sub block f cont eq).2
      ((Finset.Icc l r).image x) (by
        intro y hy
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨a,b⟩ := Finset.mem_Icc.mp hj
        exact ⟨inside x hx mem pos zeros j a b,zeros j⟩)
    rw [Finset.card_image_of_injective _ hx.injective,Fin.card_Icc] at bound
    omega
  have p0 : d.p = 0 := by omega
  have C := clamped_knots d d.p le_rfl
  have z := zeros i
  unfold splineSum at z
  rw [Finset.sum_eq_single i] at z
  · exact (mul_ne_zero hi (pos i).ne') z
  · intro j _ ne
    apply mul_eq_zero_of_right
    by_contra hn
    obtain ⟨a,b⟩ := closedSupport d j _ hn
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact xi.1.not_ge (b.trans (C.mono (by omega) (by rw [knots_length]; omega)))
    · exact xi.2.not_ge ((C.mono (by omega) (by rw [knots_length]; omega)).trans a)
  · simp

theorem schoenbergWhitney : schoenbergWhitneySpec := by
  intro D y hy mem
  have iff₁ := Iff.intro (diagonalPositive D y hy) (nonsingular D y hy mem)
  refine ⟨iff₁,fun off => iff₁.trans (forall_congr' fun i => ?_)⟩
  constructor
  · intro h
    have avoid (j : ℕ) (hj : j < D.knots.length) : y i ≠ knot D.knots j := by
      intro e
      apply off i
      rw [e,show knot D.knots j = D.knots[j] by simp [knot,List.getD,hj]]
      exact List.getElem_mem hj
    obtain ⟨a,b⟩ := closedSupport D i _ h.ne'
    exact ⟨a.lt_of_ne (avoid i.val (by rw [knots_length]; omega)).symm,
      b.lt_of_ne (avoid _ (valid D i))⟩
  · exact fun h => (bspline_basic (clamped_knots D D.p le_rfl) (valid D i)).2.2 _ h.1 h.2

end JointExpansions.AN13.KnotData
