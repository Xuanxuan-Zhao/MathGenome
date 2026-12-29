import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolygonAngularOrder
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

noncomputable section
open Real Set A056.Geometry.GPolygonArea
namespace A056.Geometry.GPolygonAngularOrder

private def z (x : E 2) : ℂ := ⟨x 0, x 1⟩
private def a (x : E 2) := (z x).arg
private def D (x y : E 2) := x 0 * y 1 - x 1 * y 0

private lemma polar (x : E 2) :
    ‖x‖ * cos (a x) = x 0 ∧ ‖x‖ * sin (a x) = x 1 := by
  have h : ‖x‖ = ‖z x‖ := by
    have e : ‖x‖ ^ 2 = ‖z x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
      simp [z, sq_abs, ← sq]
    nlinarith [norm_nonneg x, norm_nonneg (z x)]
  rw [h]
  exact ⟨Complex.norm_mul_cos_arg _, Complex.norm_mul_sin_arg _⟩

private lemma argInj {S : Set (E 2)} (hn : ∀ x ∈ S, x ≠ 0)
    (hr : ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℝ, 0 < t → t • x = y → x = y) :
    InjOn a S := by
  intro x hx y hy e
  have px := norm_pos_iff.mpr (hn x hx)
  have py := norm_pos_iff.mpr (hn y hy)
  apply hr x hx y hy _ (div_pos py px)
  ext i
  change (‖y‖ / ‖x‖) * x i = y i
  fin_cases i
  · change _ * x 0 = y 0
    rw [← (polar x).1, ← (polar y).1, e]
    field_simp
  · change _ * x 1 = y 1
    rw [← (polar x).2, ← (polar y).2, e]
    field_simp

private lemma det_pos {x y : E 2} (hx : x ≠ 0) (hy : y ≠ 0) :
    0 < D x y ↔ 0 < sin (a y - a x) := by
  have e : D x y = ‖x‖ * ‖y‖ * sin (a y - a x) := by
    unfold D
    rw [sin_sub, ← (polar x).1, ← (polar x).2, ← (polar y).1, ← (polar y).2]
    ring
  rw [e, mul_pos_iff_of_pos_left (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))]

private lemma angle_eq {x y : E 2} (hx : x ≠ 0) (hy : y ≠ 0) :
    InnerProductGeometry.angle x y = arccos (cos (a y - a x)) := by
  unfold InnerProductGeometry.angle
  congr 1
  rw [div_eq_iff (mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)),
    PiLp.inner_apply, Fin.sum_univ_two, real_inner_comm, Real.inner_apply, Real.inner_apply,
    cos_sub, ← (polar x).1, ← (polar x).2, ← (polar y).1, ← (polar y).2]
  ring

private lemma sorted {S : Set (E 2)} (hf : S.Finite) (hs : S.Nonempty) (hi : InjOn a S) :
    ∃ (n : ℕ) (v : Fin (n+1) → E 2), BijOn v univ S ∧ StrictMono (fun i => a (v i)) := by
  classical
  let T := (hf.image a).toFinset
  have ht : T.Nonempty := by
    obtain ⟨x,hx⟩ := hs
    exact ⟨a x, (hf.image a).mem_toFinset.mpr ⟨x,hx,rfl⟩⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ht).ne'
  let f := T.orderEmbOfFin hn
  have hm (i) : f i ∈ a '' S :=
    (hf.image a).mem_toFinset.mp (T.orderEmbOfFin_mem hn i)
  choose v hv he using hm
  have hmono : StrictMono (fun i => a (v i)) := by
    intro i j h
    dsimp
    rw [he, he]
    exact f.strictMono h
  refine ⟨n,v,⟨fun i _ => hv i, fun i _ j _ e => hmono.injective (congrArg a e), ?_⟩,hmono⟩
  intro x hx
  have h : a x ∈ range f := by
    rw [show range f = (T : Set ℝ) from T.range_orderEmbOfFin hn]
    exact (hf.image a).mem_toFinset.mpr ⟨x,hx,rfl⟩
  obtain ⟨i,hi'⟩ := h
  exact ⟨i, trivial, hi (hv i) hx ((he i).trans hi')⟩

section
variable {n : ℕ} {v : Fin (n+1) → E 2}
  (hm : StrictMono (fun i => a (v i))) (hn : ∀ i, v i ≠ 0)

-- Each displacement lies in (0,2π], with the starting point placed last.
private def turn (v : Fin (n+1) → E 2) (i j : Fin (n+1)) :=
  a (v j) - a (v i) + if i < j then 0 else 2 * π

private lemma spread (x y : E 2) : a x - a y < 2 * π := by
  unfold a
  linarith [Complex.arg_le_pi (z x), Complex.neg_pi_lt_arg (z y)]

include hm in
private lemma turn_bounds (i j : Fin (n+1)) :
    0 < turn v i j ∧ turn v i j ≤ 2 * π := by
  unfold turn
  split
  · rename_i h
    rw [add_zero]
    exact ⟨sub_pos.mpr (hm h), (spread _ _).le⟩
  · rename_i h
    have e : a (v j) ≤ a (v i) := hm.monotone (le_of_not_gt h)
    constructor <;> linarith [spread (v i) (v j)]

include hm in
private lemma first_turn (i j : Fin (n+1)) (h : finRotate _ i ≠ j) :
    turn v i (finRotate _ i) < turn v i j := by
  unfold turn
  by_cases hi : i = Fin.last n
  · subst i
    rw [finRotate_last] at *
    rw [ite_eq_right (not_lt.mpr (Fin.le_last _)), ite_eq_right (not_lt.mpr (Fin.le_last _))]
    have e : a (v 0) < a (v j) := hm (lt_of_le_of_ne (Fin.zero_le _) h)
    linarith
  · rw [ite_eq_left ((lt_finRotate_iff_ne_last i).mpr hi)]
    split
    · rename_i hij
      have hval := coe_finRotate_of_ne_last hi
      have lt : finRotate _ i < j := by omega
      have e : a (v (finRotate _ i)) < a (v j) := hm lt
      linarith
    · linarith [spread (v (finRotate _ i)) (v j)]

private lemma sin_turn (i j : Fin (n+1)) :
    sin (turn v i j) = sin (a (v j) - a (v i)) := by
  unfold turn
  split <;> simp

private lemma cos_turn (i j : Fin (n+1)) :
    cos (turn v i j) = cos (a (v j) - a (v i)) := by
  unfold turn
  split <;> simp

include hm hn in
private lemma forward (i j : Fin (n+1)) : 0 < D (v i) (v j) ↔ turn v i j < π := by
  rw [det_pos (hn i) (hn j), ← sin_turn]
  obtain ⟨hp,hu⟩ := turn_bounds hm i j
  refine ⟨fun h => ?_, sin_pos_of_pos_of_lt_pi hp⟩
  by_contra! he
  rw [← sin_sub_two_pi] at h
  exact (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)).not_gt h

include hm hn in
private lemma between (i j k : Fin (n+1)) (hj : turn v i j < π) (hk : turn v i k < π) :
    0 < D (v j) (v k) ↔ turn v i j < turn v i k := by
  have e : sin (turn v i k - turn v i j) = sin (a (v k) - a (v j)) := by
    rw [sin_sub, sin_turn, cos_turn, sin_turn, cos_turn, ← sin_sub, sub_sub_sub_cancel_right]
  rw [det_pos (hn j) (hn k), ← e]
  have pj := (turn_bounds hm i j).1
  have pk := (turn_bounds hm i k).1
  constructor
  · intro h
    by_contra! he
    exact (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)).not_gt h
  · intro h
    exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

private lemma total (v : Fin (n+1) → E 2) :
    ∑ i, turn v i (finRotate _ i) = 2 * π := by
  have e (i : Fin (n+1)) : turn v i (finRotate _ i) =
      (a (v (finRotate _ i)) - a (v i)) + if i = Fin.last n then 2 * π else 0 := by
    simp only [turn, lt_finRotate_iff_ne_last, ne_eq, ite_not]
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Equiv.sum_comp (finRotate (n+1)) (fun i => a (v i))]
  simp
end

theorem angularOrder : Spec.angularOrder := by
  intro S hf h0 hr hw
  have hnS : ∀ x ∈ S, x ≠ 0 := by
    rintro x hx rfl
    exact h0 hx
  have hs : S.Nonempty := by
    obtain ⟨x,hx,_⟩ := hw (EuclideanSpace.single 0 1) (by simp)
    exact ⟨x,hx⟩
  obtain ⟨n,v,hv,hm⟩ := sorted hf hs (argInj hnS hr)
  have mem (i) : v i ∈ S := hv.mapsTo (mem_univ i)
  have hn (i) := hnS _ (mem i)
  have small (i) : turn v i (finRotate _ i) < π := by
    obtain ⟨x,hx,h⟩ := hw (v i) (hn i)
    obtain ⟨j,_,rfl⟩ := hv.surjOn hx
    have hj := (forward hm hn i j).mp h
    by_cases e : finRotate _ i = j
    · rwa [e]
    exact (first_turn hm i j e).trans hj
  have eg (i) : gap v i = turn v i (finRotate _ i) := by
    rw [gap, angle_eq (hn i) (hn _), ← cos_turn,
      arccos_cos (turn_bounds hm i _).1.le (small i).le]
  refine ⟨n+1,v,hv,⟨?_,?_,?_⟩,?_,?_⟩
  · intro i _
    refine ⟨mem i,mem _, (forward hm hn i _).mpr (small i), ?_⟩
    rintro ⟨x,hx,h1,h2⟩
    obtain ⟨j,_,rfl⟩ := hv.surjOn hx
    have hj := (forward hm hn i j).mp h1
    have lt := (between hm hn i j _ hj (small i)).mp h2
    exact (first_turn hm i j (fun e => lt.ne (congrArg (turn v i) e.symm))).asymm lt
  · intro i _ j _ e
    exact hv.injOn trivial trivial (congrArg Prod.fst e)
  · rintro ⟨x,y⟩ ⟨hx,hy,hxy,hempty⟩
    change x ∈ S at hx
    change y ∈ S at hy
    obtain ⟨i,_,rfl⟩ := hv.surjOn hx
    obtain ⟨j,_,rfl⟩ := hv.surjOn hy
    refine ⟨i,trivial,Prod.ext rfl (congrArg v ?_)⟩
    by_contra h
    have hj := (forward hm hn i j).mp hxy
    exact hempty ⟨_,mem (finRotate _ i),(forward hm hn i _).mpr (small i),
      (between hm hn i _ j (small i) hj).mpr (first_turn hm i j h)⟩
  · intro i
    rw [eg]
    exact ⟨(turn_bounds hm i _).1,small i⟩
  · simp_rw [eg]
    exact total v

end A056.Geometry.GPolygonAngularOrder
