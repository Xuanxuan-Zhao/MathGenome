import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Bumps
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RealOperations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.EnumConversions
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.FieldSimp

namespace PC2D1.FND05.Bumps
open Enumeration MetricNames RationalCodes Filter Topology
noncomputable section
open scoped Classical

private theorem positiveSquare (x : ℝ) :
    HasDerivAt (fun y : ℝ => max 0 y ^ 2) (2 * max 0 x) x := by
  have p : HasDerivAt (fun y : ℝ => y ^ 2) (2*x) x := by
    simpa using (hasDerivAt_id' x).fun_pow 2
  have q := hasDerivAt_const x (0 : ℝ)
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [max_eq_left hx.le, mul_zero]
    apply q.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy using by simp [max_eq_left (le_of_lt hy)]
  · subst x
    simp only [max_self, mul_zero] at p ⊢
    have a : HasDerivWithinAt (fun y : ℝ => max 0 y ^ 2) 0 (Set.Ici 0) 0 :=
      p.hasDerivWithinAt.congr_of_mem (fun y hy => by rw [max_eq_right (show 0 ≤ y from hy)]) (by simp)
    have d : HasDerivWithinAt (fun y : ℝ => max 0 y ^ 2) 0 (Set.Iic 0) 0 :=
      q.hasDerivWithinAt.congr_of_mem (fun y hy => by simp [max_eq_left (show y ≤ 0 from hy)]) (by simp)
    simpa using d.union a
  · rw [max_eq_right hx.le]
    apply p.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy using by simp [max_eq_right (le_of_lt hy)]

private def db (t : ℝ) := max 0 (1-t^2) * (1-5*t^2)

private theorem bounds (t : ℝ) : |b t| ≤ 1 ∧ |db t| ≤ 4 := by
  unfold b db
  by_cases h : 0 ≤ 1-t^2
  · simp only [max_eq_right h, abs_mul, abs_of_nonneg (sq_nonneg (1-t^2)), abs_of_nonneg h]
    have u : 1-t^2 ≤ 1 := by nlinarith
    constructor
    · exact (mul_le_of_le_one_left (sq_nonneg _) (show |t| ≤ 1 from
        abs_le.mpr ⟨by nlinarith, by nlinarith⟩)).trans (by nlinarith)
    · exact mul_le_of_le_one_left (abs_nonneg _) u |>.trans (abs_le.mpr ⟨by linarith, by nlinarith⟩)
  · norm_num [max_eq_left (le_of_not_ge h)]

theorem profile : profileSpec := by
  intro t
  refine ⟨(bounds t).1, ?_⟩
  have p := (hasDerivAt_id' t).pow 2
  have q := (positiveSquare (1-t^2)).comp t (p.const_sub 1)
  convert (hasDerivAt_id' t).mul q using 1 <;> try rfl
  norm_num [Function.comp_apply]
  rcases le_total 0 (1-t^2) with u|u
  · rw [max_eq_right u]; ring
  · rw [max_eq_left u]; ring

private theorem mem (e) : e ∈ K ↔ ∃ s, entered e s := by
  change e ∈ W e ↔ _
  rw [← (EnumConversions.stagesProof.2 e).2.2, Set.mem_iUnion]
  rfl

private theorem first_ok (e) : e ∈ K ↔ entered e (first e) := by
  constructor
  · intro he
    have p := (mem e).mp he
    rw [first, dite_eq_left p]
    exact Nat.find_spec p
  · exact fun he => (mem e).mpr ⟨_,he⟩

private theorem least (e s) (p : entered e s) : first e ≤ s := by
  have q : ∃ t, entered e t := ⟨_,p⟩
  rw [first, dite_eq_left q]
  exact Nat.find_min' q p

private theorem positive (e) : 0 < h e := by unfold h error; positivity
private theorem anti : Antitone h := by
  intro m n mn
  unfold h error
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) mn)

private theorem shift (e k : ℕ) : h (e+k) = h e / 2^k := by
  simp [h,error,pow_add,div_eq_mul_inv,mul_comm]

private theorem width (e s) : w e s ≤ c e / 16 := by
  calc
    _ ≤ h (e+1+4) := anti (by omega : e+1+4 ≤ e+s+5)
    _ = _ := by rw [shift]; norm_num [c,h]

private theorem separate {e d s t : ℕ} {x : ℝ}
    (u : |x-c e| ≤ w e s) (v : |x-c d| ≤ w d t) : ¬ e < d := by
  intro lt
  have z : c d ≤ c e / 2 := by
    have a := anti (show e+1+1 ≤ d+1 by omega)
    rw [shift (e+1) 1, pow_one] at a
    exact a
  have p : 0 < c e := positive _
  linarith [(abs_le.mp u).1,(abs_le.mp v).2,width e s,width d t]

private theorem out (e s x) (u : w e s < |x-c e|) :
    bump e s x = 0 ∧ db ((x-c e)/w e s) = 0 := by
  have p : 0 < w e s := positive _
  have z : 1 < |(x-c e)/w e s| := by
    rw [abs_div,abs_of_pos p,one_lt_div p]
    exact u
  have a : 1-((x-c e)/w e s)^2 ≤ 0 := by nlinarith [sq_abs ((x-c e)/w e s)]
  simp [bump,b,db,max_eq_left a]

private theorem bumpBound (e s x) : |bump e s x| ≤ h e * w e s := by
  have p : 0 < w e s := positive _
  have q := positive e
  unfold bump
  rw [abs_mul,abs_of_pos (mul_pos q p)]
  exact mul_le_of_le_one_right (by positivity) (bounds _).1

private theorem diff (e s x) :
    HasDerivAt (bump e s) (h e * db ((x-c e)/w e s)) x := by
  have p : 0 < w e s := positive _
  have d := ((profile ((x-c e)/w e s)).2.comp x
    (((hasDerivAt_id' x).sub_const (c e)).div_const (w e s))).const_mul (h e * w e s)
  convert d using 1 <;> try rfl
  unfold db
  field_simp

private theorem dbBound (e s x) : |deriv (bump e s) x| ≤ 4 * h e := by
  rw [(diff e s x).deriv,abs_mul,abs_of_pos (positive e),mul_comm]
  exact mul_le_mul_of_nonneg_right (bounds _).2 (positive e).le

theorem geometry : geometrySpec := by
  refine ⟨first_ok,least,width,fun e s x u => (out e s x u).1,
    fun _ _ _ _ _ u v => le_antisymm (le_of_not_gt (separate v u))
      (le_of_not_gt (separate u v)),?_,dbBound⟩
  intro e s x u
  have p : 0 < c e := positive _
  have q : 0 < c e - w e s := by linarith [width e s]
  rw [abs_div]
  exact div_le_div₀ ((abs_nonneg _).trans (bumpBound e s x)) (bumpBound e s x) q
    (by linarith [(abs_le.mp u).1,le_abs_self x])

private theorem geom : HasSum h 2 := by
  simpa [h,error,inv_pow,show (1-(2:ℝ)⁻¹)⁻¹ = 2 by norm_num] using!
    (hasSum_geometric_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num))

private theorem summableTerm (x) : Summable fun e => term e x := by
  apply Summable.of_norm_bounded geom.summable
  intro e
  rw [Real.norm_eq_abs,term]
  split
  · exact (bumpBound ..).trans (mul_le_of_le_one_right (positive e).le
      ((anti (Nat.zero_le _)).trans (by norm_num [h,error])))
  · simpa using (positive e).le

theorem tail : tailSpec := by
  refine ⟨summableTerm,?_⟩
  intro S x
  have a : HasSum (fun e => if entered e S then bump e (first e) x else 0)
      (partialSum S x) := by
    apply hasSum_sum_of_ne_finset_zero (s := Finset.range (S+1))
    intro e he
    simp only [Finset.mem_range] at he
    exact ite_eq_right (fun h => he (Nat.lt_succ_of_le h.1))
  have d : 2 * h (S+5) < error S := by
    rw [shift]
    change 2 * (h S / 2^5) < h S
    linarith [positive S]
  rw [← Real.norm_eq_abs]
  apply lt_of_le_of_lt _ d
  apply ((summableTerm x).hasSum.sub a).norm_le_of_bounded (geom.mul_right _)
  intro e
  have z := mul_pos (positive e) (positive (S+5))
  simp only [term,Real.norm_eq_abs]
  by_cases he : entered e S
  · simp [he,(mem e).mpr ⟨_,he⟩,z.le]
  rw [ite_eq_right he,sub_zero]
  split
  next hk =>
    have lt : S < first e := lt_of_not_ge fun l =>
      he ((EnumConversions.stagesProof.2 e).2.1 l ((first_ok e).mp hk))
    exact (bumpBound ..).trans (mul_le_mul_of_nonneg_left
      (anti (show S+5 ≤ e+first e+5 by omega)) (positive e).le)
  next => simpa using z.le

private def slopeTerm (e : ℕ) (x : ℝ) :=
  if e ∈ K then h e * db ((x-c e)/w e (first e)) else 0

private theorem slopeFacts (e : ℕ) :
    Continuous (slopeTerm e) ∧ ∀ x, HasDerivAt (term e) (slopeTerm e x) x ∧
      ‖slopeTerm e x‖ ≤ 4 * h e := by
  unfold slopeTerm term
  by_cases he : e ∈ K
  · simp only [he,ite_true]
    constructor
    · unfold db
      fun_prop
    · intro x
      refine ⟨diff ..,?_⟩
      rw [Real.norm_eq_abs,← (diff e (first e) x).deriv]
      exact dbBound ..
  · simp only [he,ite_false]
    exact ⟨continuous_const,fun x => ⟨hasDerivAt_const _ _,by
      rw [norm_zero]; exact mul_nonneg (by norm_num) (positive e).le⟩⟩

private theorem slopes (x) : HasDerivAt series (∑' e, slopeTerm e x) x :=
  hasDerivAt_tsum (geom.mul_left 4).summable (fun e y => ((slopeFacts e).2 y).1)
    (fun e y => ((slopeFacts e).2 y).2) (summableTerm 0) x

private theorem slopeOut (e x) (hx : w e (first e) < |x-c e|) :
    slopeTerm e x = 0 := by simp [slopeTerm,(out _ _ _ hx).2]

theorem smooth : smoothSpec := by
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun x => (slopes x).differentiableAt,?_⟩,?_,?_⟩
  · rw [show deriv series = fun x => ∑' e, slopeTerm e x from funext fun x => (slopes x).deriv]
    exact continuous_tsum (fun e => (slopeFacts e).1) (geom.mul_left 4).summable
      (fun e y => ((slopeFacts e).2 y).2)
  · have z (e) : slopeTerm e 0 = 0 := by
      apply slopeOut
      have p : 0 < c e := positive _
      rw [zero_sub,abs_neg,abs_of_pos p]
      linarith [width e (first e)]
    simpa only [z,tsum_zero] using slopes 0
  · intro e
    rw [(slopes _).deriv,tsum_eq_single e]
    · simp [slopeTerm,db]
    · intro d hd
      apply slopeOut
      apply lt_of_not_ge
      intro u
      exact hd (geometry.2.2.2.2.1 d e _ 0 _ u (by rw [sub_self,abs_zero]; exact (positive _).le))

open RealOperations FND04.PairData FND04.Pair

private theorem lip (x y : ℝ) : |series x - series y| ≤ 8 * |x-y| := by
  have a (t) : ‖deriv series t‖ ≤ 8 := by
    rw [(slopes t).deriv]
    exact (tsum_of_norm_bounded (geom.mul_left 4)
      (fun i => ((slopeFacts i).2 t).2)).trans (by norm_num)
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (slopes t).differentiableAt) (fun t _ => a t)
      (Set.mem_univ y) (Set.mem_univ x)

private def scan (e : ℕ) : ℕ → ℕ
  | 0 => 0
  | s+1 => if entered e s then scan e s else s+1

private theorem scan_eq (e S) (u : entered e S) : scan e S = first e := by
  induction S with
  | zero => exact (Nat.eq_zero_of_le_zero (least e 0 u)).symm
  | succ S ih =>
    rw [scan]
    split
    next us => exact ih us
    next us =>
      have l := least e _ u
      have r : ¬ first e ≤ S := fun t => us ((EnumConversions.stagesProof.2 e).2.1 t
        ((first_ok e).mp ((mem e).mpr ⟨_,u⟩)))
      omega

variable {A : Type} [Primcodable A]
private theorem enteredPR {i j : A → ℕ} (a : Primrec i) (d : Primrec j) :
    PrimrecPred (fun z => entered (i z) (j z)) :=
  EnumConversions.stagesProof.1.comp (a.pair (d.pair a))

private theorem scanPR : Primrec₂ scan := by
  have step : Primrec₂ (fun e : ℕ => fun p : ℕ × ℕ =>
      if entered e p.1 then p.2 else p.1+1) :=
    (Primrec.ite (enteredPR .fst (.comp .fst .snd)) (.comp .snd .snd)
      (Primrec.succ.comp (.comp .fst .snd))).to₂
  apply (Primrec.nat_rec (.const 0) step).of_eq
  intro e S
  induction S with
  | zero => rfl
  | succ s ih => exact congrArg (fun n => if entered e s then n else s+1) ih

private theorem dy {i : A → ℕ} (a : Primrec i) : Q (fun z => eps (i z)) := by
  simpa only [rat_code,eps] using Q.read (dyadicTheorem.2.2.1.comp a)

private def summand (z e : ℕ) : ℚ :=
  let S := fstT z
  let widthQ := eps (e + scan e S + 5)
  let t := (rat (sndT z) - eps (e+1)) * widthQ⁻¹
  if entered e S then eps e * widthQ * (t * max 0 (1-t*t)^2) else 0

private theorem summandPR {i j : A → ℕ} (a : Primrec i) (d : Primrec j) :
    Q (fun x => summand (i x) (j x)) := by
  have s := fstT_pr.comp a
  have v := dy (Primrec.nat_add.comp (Primrec.nat_add.comp d (scanPR.comp d s)) (.const 5))
  have t := ((Q.read (sndT_pr.comp a)).sub (dy (Primrec.succ.comp d))).mul v.inv
  have u := (Q.const 0).maximum ((Q.const 1).sub (t.mul t))
  unfold summand
  simp only [sq]
  exact Q.branch (enteredPR d s) (((dy d).mul v).mul (t.mul (u.mul u))) (Q.const 0)

private def value (z : ℕ) := code (∑ i ∈ Finset.range (fstT z+1), summand z i)

private theorem valuePR : Primrec value := by
  have step : Primrec₂ (fun z : ℕ => fun p : ℕ × ℕ =>
      code (rat p.2 + summand z p.1)) :=
    ((Q.read (.comp .snd .snd)).add (summandPR .fst (.comp .fst .snd))).encode.to₂
  have aux : Primrec₂ (fun z n : ℕ => code (∑ i ∈ Finset.range n, summand z i)) := by
    apply (Primrec.nat_rec (.const (code 0)) step).of_eq
    intro z n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [ih,rat_code,Finset.sum_range_succ]
  exact aux.comp .id (Primrec.succ.comp fstT_pr)

private theorem value_eq (S i) : center (value (pairT S i)) = partialSum S (center i) := by
  simp only [center,value,rat_code,Rat.cast_sum,partialSum]
  simp
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : entered e S
  · simp [summand,he,scan_eq e S he,bump,b,h,w,c,div_eq_mul_inv,sq]
  · simp [summand,he]

private def stream (p : Name) (n : ℕ) := value (pairT (n+1) (p (n+4)))

private theorem runs : Runs stream :=
  (fixed valuePR).comp ((fixed Primrec.succ).pair
    (readName.comp (fixed (Primrec.nat_add.comp .id (.const 4)))))

private theorem valid {p x} (hp : Valid center p x) : Valid center (stream p) (series x) := by
  intro n
  rw [stream,value_eq,Real.dist_eq]
  let y := center (p (n+4))
  have u := tail.2 (n+1) y
  have v := (lip y x).trans_lt (mul_lt_mul_of_pos_left (approx hp (n+4)) (by norm_num))
  change |series y - partialSum (n+1) y| < h (n+1) at u
  change |series y - series x| < 8 * h (n+4) at v
  rw [shift] at u v
  change |partialSum (n+1) y - series x| < h n
  rw [abs_sub_comm] at u
  exact (abs_sub_le _ (series y) _).trans_lt (by linarith)

private theorem odd_mem (A B : Set ℕ) (n : ℕ) :
    2*n+1 ∈ Oracle.join A B ↔ n ∈ B := by
  simp only [Oracle.join,Set.mem_union,Set.mem_image]
  constructor
  · rintro (⟨i,hi,h⟩|⟨i,hi,h⟩)
    · omega
    · rwa [show n = i by omega]
  · exact fun h => Or.inr ⟨n,h,rfl⟩

theorem effective : effectiveSpec := by
  obtain ⟨e,he⟩ := runs.index
  obtain ⟨d,hd⟩ := ((OracleBlocks.Generated.pr _
    (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) Primrec.id))).bind
      OracleBlocks.Generated.ask).uniform
  obtain ⟨sub,_,hs⟩ := OracleBlocks.substitution
  refine ⟨sub d e,fun x p hp => ⟨stream p,?_,valid hp⟩⟩
  have q : Oracle.computes d (Oracle.join ∅ (graph p)) (Oracle.characteristic (graph p)) := by
    intro n
    simp only [hd,Part.bind_some,id_eq,Part.mem_some_iff,Oracle.characteristic,Oracle.bit]
    exact congrArg Bool.toNat (decide_eq_decide.mpr (odd_mem ∅ (graph p) n).symm)
  rw [Oracle.computes,hs _ _ _ _ q]
  exact he p

end
end PC2D1.FND05.Bumps
