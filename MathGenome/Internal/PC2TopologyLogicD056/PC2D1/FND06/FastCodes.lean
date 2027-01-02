import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FastCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Presented
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_01
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.FastCodes
open FND05 SequenceTrees Presented MetricNames PrefixOpen RationalCodes Filter Topology
open private small genComp from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PrefixOpen
noncomputable section
universe u
set_option maxHeartbeats 1000000
variable {X : Type u} [t : TopologicalSpace X] (D : Data X)

def S : Kind → Baire → ℕ → ℕ → Prop
  | .balls, p, n, i => p (dyBall i n) = 1
  | _, p, n, i => p n = i

theorem diag (x : X) (b : ℕ) :
    diagram D x b = 1 ↔ x ∈ @basic X D.metric D.centers b := by
  simp [diagram,Oracle.characteristic,Oracle.bit]

theorem dy (x : X) (n i : ℕ) :
    S .balls (diagram D x) n i ↔ Eligible D x n i := by
  letI := D.metric
  rw [S,diag,dyBall_mem,dist_comm]
  rfl

variable {D} {k l : Kind} {p q : Baire} {x y : X}
theorem sound (h : Names D k p x) {n i} (s : S k p n i) : Eligible D x n i := by
  cases k with
  | balls => rw [← show diagram D x = p from h] at s; exact (dy D x n i).mp s
  | canon =>
    change p n = i at s
    rw [← s, ← show canonical D x = p from h]
    exact (least D x).1 n
  | arbitrary =>
    change p n = i at s
    rw [← s]
    exact h n

theorem total (h : Names D k p x) (n) : ∃ i, S k p n i := by
  cases k with
  | balls =>
    rw [← show diagram D x = p from h]
    exact (eligible_exists D x n).imp fun i => (dy D x n i).mpr
  | canon | arbitrary => exact ⟨p n,rfl⟩

theorem unique (h : Names D k p x) (g : Names D k p y) : x = y := by
  letI := D.metric
  by_contra e
  obtain ⟨n,hn⟩ := small (half_pos (dist_pos.mpr e))
  obtain ⟨i,s⟩ := total h n
  have u : dist (D.centers i) x < error n := sound h s
  have v : dist (D.centers i) y < error n := sound g s
  linarith [dist_triangle_left x y (D.centers i),dist_comm x (D.centers i),dist_comm y (D.centers i)]

theorem decode (D : Data X) (c : X → Baire) (k : Kind) (h : ∀ x, Names D k (c x) x) :
    Function.Injective c ∧ ∃ d : Set.range c → X, Continuous d ∧ ∀ x, d ⟨c x,x,rfl⟩ = x := by
  have inj : Function.Injective c := fun x y e => unique (h x) (e.symm ▸ h y : Names D k (c x) y)
  let d : Set.range c → X := fun a => a.property.choose
  have hd (a) : c (d a) = a.val := a.property.choose_spec
  refine ⟨inj,d,?_,fun x => inj (hd _)⟩
  have hn (a : Set.range c) : Names D k a.val (d a) := hd a ▸ h (d a)
  rcases D with ⟨M,rfl,H,cent,dense⟩
  letI := M
  let D : Data X := ⟨M,rfl,H,cent,dense⟩
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨n,hn'⟩ := small (half_pos he)
  obtain ⟨i,s⟩ := total (hn a) n
  have ev (j : ℕ) : ∀ᶠ b : Set.range c in 𝓝 a, b.val j = a.val j :=
    ((continuous_apply j).comp continuous_subtype_val).continuousAt.eventually
      (show ∀ᶠ u : ℕ in 𝓝 (a.val j), u = a.val j by simp [nhds_discrete])
  have es : ∀ᶠ b : Set.range c in 𝓝 a, S k b.val n i := by
    cases k with
    | balls => exact (ev (dyBall i n)).mono fun _ e => e.trans s
    | canon | arbitrary => exact (ev n).mono fun _ e => e.trans s
  filter_upwards [es] with b sb
  have u : dist (D.centers i) (d a) < error n := sound (hn a) s
  have v : dist (D.centers i) (d b) < error n := sound (hn b) sb
  linarith [dist_triangle (d b) (D.centers i) (d a),dist_comm (d b) (D.centers i)]

theorem topology : Expected.topology.{u} := by
  classical
  intro X t D
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  have op (b) : IsOpen (@basic X D.metric D.centers b) := by
    rw (occs := .pos [1]) [← D.compatible]
    letI := D.metric
    exact Metric.isOpen_ball
  refine ⟨fun _ _ _ _ => unique,?_⟩
  intro c hc
  rcases hc with rfl | hc
  · refine ⟨Measurable.of_eval fun n => ?_,decode D _ .canon (fun _ => rfl)⟩
    apply measurable_find (fun x => eligible_exists D x n)
    intro i
    convert (op (dyBall i n)).measurableSet using 1
    ext x
    exact (dy D x n i).symm.trans (diag D x _)
  · obtain rfl : c = diagram D := hc
    refine ⟨Measurable.of_eval fun b => ?_,decode D _ .balls (fun _ => rfl)⟩
    have m : Measurable (fun x => if x ∈ @basic X D.metric D.centers b then (1 : ℕ) else 0) :=
      Measurable.ite (op b).measurableSet measurable_const measurable_const
    convert m using 1
    funext x
    simp [diagram,Oracle.characteristic,Oracle.bit,Bool.toNat]


open C05_01 FND04.PairData FND04.Pair
theorem dyPR : Primrec₂ dyBall :=
  Primrec₂.natPair.comp Primrec.fst (dyadicTheorem.2.2.1.comp Primrec.snd) |>.to₂

theorem computation : Expected.computation.{u} := by
  let E : Env (Set ℕ × Baire × ℕ) :=
    ⟨fun a => Oracle.join a.1 (Lightface.graph a.2.1), fun a => a.2.2⟩
  have c := ((C.last E).bin (C.input E).lift dyPR).readReal
    (Z := fun a => a.1.1) (w := fun a => a.1.2.1) (fun _ => rfl)
  obtain ⟨f,hf,he⟩ := c.map (show Primrec (fun i : ℕ => 1 - i) from
    Primrec.nat_sub.comp (.const 1) .id)
  obtain ⟨e,ee⟩ := (OracleBlocks.generatedSearch f hf).uniform
  refine ⟨e,?_⟩
  intro X t D x A n
  have eq (i : ℕ) : f (Oracle.join A (Lightface.graph (diagram D x))) (pairT n i) =
      Part.some (1 - diagram D x (dyBall i n)) := he ((A,diagram D x,n),i)
  have ok (i) : 1 - diagram D x (dyBall i n) = 0 ↔ Eligible D x n i := by
    rw [← dy,S]
    simp only [diagram,Oracle.characteristic]
    cases Oracle.bit _ _ <;> decide
  rw [ee]
  apply Nat.mem_rfind.mpr
  constructor
  · simp [eq,ok,show Eligible D x n (canonical D x n) from (least D x).1 n]
  · intro j hj
    have no : ¬ Eligible D x n j := fun h => (Nat.not_le.mpr hj) ((least D x).2 n j h)
    simp [eq,ok,no]


variable (D)
def close (i j n m : ℕ) : Prop :=
  letI := D.metric
  dist (D.centers i) (D.centers j) < error n + error m

def hitBall (k : Kind) (p : Baire) (b : ℕ) : Prop :=
  letI := D.metric
  ∃ n i, S k p n i ∧ dist (D.centers b.unpair.1) (D.centers i) <
    (radius b.unpair.2 : ℝ) - error n

def matchesCode (H : ℕ → Prop) : Kind → Baire → Prop
  | .arbitrary, p => ∀ n, H (dyBall (p n) n)
  | .canon, p => ∀ n, H (dyBall (p n) n) ∧ ∀ i, H (dyBall i n) → p n ≤ i
  | .balls, p => ∀ b, (p b = 1 ↔ H b) ∧ p b ≤ 1

def coherent (k : Kind) (p : Baire) :=
  (∀ n, ∃ i, S k p n i) ∧ ∀ n i m j, S k p n i → S k p m j → close D i j n m

theorem match_iff (x : X) (H : ℕ → Prop)
    (e : ∀ b, H b ↔ x ∈ @basic X D.metric D.centers b) (l : Kind) (q : Baire) :
    matchesCode H l q ↔ Names D l q x := by
  have hd (i n) : H (dyBall i n) ↔ Eligible D x n i :=
    (e _).trans ((diag D x _).symm.trans (dy D x n i))
  cases l with
  | arbitrary => simp only [matchesCode,hd,Names]; rfl
  | canon =>
    simp only [matchesCode,hd,Names]
    constructor
    · intro h
      exact funext fun n => le_antisymm ((least D x).2 n _ (h n).1)
        ((h n).2 _ ((least D x).1 n))
    · rintro rfl n
      exact ⟨(least D x).1 n,(least D x).2 n⟩
  | balls =>
    simp only [matchesCode,e,← diag,Names]
    have bound (b) : diagram D x b ≤ 1 := by
      unfold diagram Oracle.characteristic
      cases Oracle.bit _ _ <;> decide
    constructor
    · intro h
      funext b
      specialize h b
      specialize bound b
      omega
    · rintro rfl b
      exact ⟨Iff.rfl,bound b⟩

theorem limError : Tendsto error atTop (𝓝 0) := by
  unfold error
  simpa [error,inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (2 : ℝ)⁻¹ by norm_num) (by norm_num)

theorem limitPoint (h : coherent D k p) :
    ∃ x, ∀ n i, S k p n i → @dist X D.metric.toDist (D.centers i) x ≤ error n := by
  rcases D with ⟨M,rfl,H,cent,dense⟩
  letI := M
  letI := H
  let D : Data X := ⟨M,rfl,H,cent,dense⟩
  choose a ha using h.1
  have hc : CauchySeq (fun n => D.centers (a n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (limError.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N,fun i hi j hj => lt_trans (h.2 i _ j _ (ha i) (ha j)) ?_⟩
    linarith [hN i hi,hN j hj]
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x,fun n i hi => ?_⟩
  have v := tendsto_const_nhds (x := error n) |>.add limError
  rw [add_zero] at v
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hx) v
    (Eventually.of_forall fun j => (show dist (D.centers i) (D.centers (a j)) <
      error n + error j from h.2 n i j _ hi (ha j)).le)

theorem hit_iff (ht : ∀ n, ∃ i, S k p n i)
    (hx : ∀ n i, S k p n i → @dist X D.metric.toDist (D.centers i) x ≤ error n)
    (b) : hitBall D k p b ↔ x ∈ @basic X D.metric D.centers b := by
  letI := D.metric
  let y := D.centers b.unpair.1
  change (∃ n i, S k p n i ∧ dist y (D.centers i) < (radius b.unpair.2 : ℝ) - error n) ↔
    dist x y < (radius b.unpair.2 : ℝ)
  rw [dist_comm x y]
  constructor
  · rintro ⟨n,i,s,h⟩
    linarith [hx n i s,dist_triangle y (D.centers i) x]
  · intro h
    obtain ⟨n,hn⟩ := small (half_pos (sub_pos.mpr h))
    obtain ⟨i,s⟩ := ht n
    exact ⟨n,i,s,by linarith [hx n i s,dist_triangle y x (D.centers i),dist_comm x (D.centers i)]⟩

theorem translation (k l : Kind) (p q : Baire) :
    (∃ x, Names D k p x ∧ Names D l q x) ↔ coherent D k p ∧
      matchesCode (hitBall D k p) k p ∧ matchesCode (hitBall D k p) l q := by
  letI := D.metric
  constructor
  · rintro ⟨x,h,g⟩
    have hs (n i) (s : S k p n i) : dist (D.centers i) x < error n := sound h s
    have e := match_iff D x _ (hit_iff D (total h) (fun n i s => (hs n i s).le))
    refine ⟨⟨total h,?_⟩,(e _ _).mpr h,(e _ _).mpr g⟩
    intro n i m j hi hj
    exact lt_of_le_of_lt (dist_triangle_right _ _ x) (add_lt_add (hs n i hi) (hs m j hj))
  · rintro ⟨hc,h,g⟩
    obtain ⟨x,hx⟩ := limitPoint D hc
    have e := match_iff D x _ (hit_iff D hc.1 hx)
    exact ⟨x,(e _ _).mp h,(e _ _).mp g⟩


open Lightface
abbrev Args (m r : ℕ) := Numbers m × Reals r
variable {m r : ℕ} {z : Base}
def A (z : Base) (P : Args m r → Prop) := Arithmetic z (m := m) (r := r) (fun a x => P (a,x))
abbrev N (z : Base) (f : Args m r → ℕ) := C (ctx z m r) f
def drop (a : Args (m+1) r) : Args m r := (Fin.tail a.1,a.2)
variable {P Q : Args m r → Prop} {f g : Args m r → ℕ}
theorem up (h : N z f) : N (m := m+1) (r := r) z (fun a => f (drop a)) :=
  h.pull drop (fun _ => rfl) (headTail z m r).2
theorem hdHead : N (m := m+1) (r := r) z (fun a => a.1 0) := (headTail z m r).1

theorem A.iff (h : A z P) (e : ∀ a, P a ↔ Q a) : A z Q :=
  (funext fun a => propext (e a) : P = Q) ▸ h
theorem A.and (h : A z P) (g : A z Q) : A z (fun a => P a ∧ Q a) := Arith.conj h g
theorem A.not (h : A z P) : A z (fun a => ¬ P a) := Arith.neg h
theorem A.imp (h : A z P) (g : A z Q) : A z (fun a => P a → Q a) :=
  (h.and g.not).not.iff fun _ => by simp
theorem A.both (h : A z P) (g : A z Q) : A z (fun a => P a ↔ Q a) :=
  ((h.imp g).and (g.imp h)).iff fun _ => iff_iff_implies_and_implies.symm
theorem exA {R : Args m r → ℕ → Prop}
    (h : A (m := m+1) (r := r) z (fun a => R (drop a) (a.1 0))) :
    A z (fun a => ∃ n, R a n) := by
  unfold A at *
  simpa only [Arithmetic,drop,Fin.tail_cons,Fin.cons_zero] using Arith.ex h
theorem allA {R : Args m r → ℕ → Prop}
    (h : A (m := m+1) (r := r) z (fun a => R (drop a) (a.1 0))) :
    A z (fun a => ∀ n, R a n) := by
  unfold A at *
  simpa only [drop,Fin.tail_cons,Fin.cons_zero] using allArith h
theorem atomA (h : N z (fun a => truth (P a))) : A z P := by
  obtain ⟨e,he⟩ := h.program
  exact Arith.atom ⟨e,fun a x => he (a,x)⟩
theorem relA {R : ℕ → ℕ → Prop} (pr : PrimrecRel R) (u : N z f) (v : N z g) :
    A z (fun a => R (f a) (g a)) :=
  atomA ((u.pair v).map (truthPR (pr.comp fstT_pr sndT_pr)) |>.eq fun a => by simp)
theorem sA (k : Kind) (j : Fin r) (u : N z f) (v : N z g) :
    A z (fun a => S k (a.2 j) (f a) (g a)) := by
  cases k with
  | balls => exact relA Primrec.eq ((parts z m r j).atIndex (v.bin u dyPR)) (C.const _ 1)
  | canon | arbitrary => exact relA Primrec.eq ((parts z m r j).atIndex u) v


theorem compN {u : ℕ → ℕ} (hu : Computable u) (hf : N z f) : N z (fun a => u (f a)) := by
  obtain ⟨_,p,q⟩ := hf
  exact ⟨_,p.bind (genComp hu),fun a => by rw [q,Part.bind_some]⟩

theorem centerA (h : Available z D) {b : Args m r → ℕ} (u : N z f) (v : N z g) (w : N z b) :
    A z (fun a => @dist X D.metric.toDist (D.centers (f a)) (D.centers (g a)) <
      (rat (b a) : ℝ)) := by
  letI := D.metric
  rcases h with h | ⟨_,d,hd,he⟩
  · let e : Numbers 0 := Fin.elim0
    have hn := C.cons (a := fun _ => e) w (C.const _ (num e))
    have hm := C.cons (a := fun a => Fin.cons (b a) e) v hn
    have hl := C.cons (a := fun a => Fin.cons (g a) (Fin.cons (b a) e)) u hm
    have ha := arithSub (Arith.atom h.1)
      (fun a => Fin.cons (f a) (Fin.cons (g a) (Fin.cons (b a) e)))
      (fun _ => (Fin.elim0 : Reals 0)) hl (combine fun i => Fin.elim0 i)
    exact ha
  · let B (a : Args m r) (n : ℕ) :=
      rat (d (f a,g a,n)) + (2^n : ℚ)⁻¹ < rat (b a)
    have ha : A z (fun a => ∃ n, B a n) := by
      apply exA
      have dc := hd.comp (fstT_pr.pair ((fstT_pr.comp sndT_pr).pair
        (sndT_pr.comp sndT_pr))).to_comp
      have dn := compN dc ((up u).pair ((up v).pair hdHead))
      obtain ⟨_,_,add,_,_,_,_,_,lt,_⟩ := arithmeticTheorem
      have hsum := dn.bin (hdHead.map dyadicTheorem.2.2.1) add
      exact (relA lt hsum (up w)).iff fun a => by simp [B,rat_code]
    apply ha.iff
    intro a
    have eq (n) : B a n ↔ (rat (d (f a,g a,n)) : ℝ) + error n < (rat (b a) : ℝ) := by
      unfold B
      rw [← Rat.cast_lt (K := ℝ)]
      simp [error]
    constructor
    · rintro ⟨n,hn⟩
      linarith [(eq n).mp hn,(abs_le.mp (he (f a) (g a) n)).1]
    · intro hlt
      obtain ⟨n,hn⟩ := small (half_pos (sub_pos.mpr hlt))
      exact ⟨n,(eq n).mpr (by linarith [(abs_le.mp (he (f a) (g a) n)).2])⟩

theorem closeA (h : Available z D) {i j : Args m r → ℕ}
    (u : N z f) (v : N z g) (a : N z i) (b : N z j) :
    A z (fun x => close D (f x) (g x) (i x) (j x)) := by
  have dy := dyadicTheorem.2.2.1
  apply (centerA D h u v ((a.map dy).bin (b.map dy) arithmeticTheorem.2.2.1)).iff
  intro x
  simp [close,rat_code,error]

theorem hitA (h : Available z D) (k : Kind) (j : Fin r) (u : N z f) :
    A z (fun x => hitBall D k (x.2 j) (f x)) := by
  unfold hitBall
  apply exA
  apply exA
  refine (sA k j (up hdHead) hdHead).and ?_
  have w := up (up u)
  have t := w.map (Primrec.fst.comp Primrec.unpair)
  have b := w.map (radiusTheorem.2.2.comp (Primrec.snd.comp Primrec.unpair))
  have c := b.bin ((up hdHead).map dyadicTheorem.2.2.1) arithmeticTheorem.2.2.2.1
  apply (centerA D h t hdHead c).iff
  intro x
  simp [rat_code,error]

theorem cohA (h : Available z D) (k : Kind) (j : Fin r) :
    A (m := m) z (fun x => coherent D k (x.2 j)) := by
  unfold coherent
  apply A.and
  · apply allA
    apply exA
    exact sA k j (up hdHead) hdHead
  · apply allA
    apply allA
    apply allA
    apply allA
    exact (sA k j (up (up (up hdHead))) (up (up hdHead))).imp
      ((sA k j (up hdHead) hdHead).imp
        (closeA D h (up (up hdHead)) hdHead (up (up (up hdHead))) (up hdHead)))

theorem matchA (h : Available z D) (k l : Kind) (j i : Fin r) :
    A (m := m) z (fun x => matchesCode (hitBall D k (x.2 j)) l (x.2 i)) := by
  have w := (parts z (m+1) r i).atIndex hdHead
  cases l <;> simp only [matchesCode] <;> apply allA
  · refine (hitA D h k j (w.bin hdHead dyPR)).and ?_
    apply allA
    exact (hitA D h k j (hdHead.bin (up hdHead) dyPR)).imp (relA Primrec.nat_le (up w) hdHead)
  · exact ((relA Primrec.eq w (C.const _ 1)).both (hitA D h k j hdHead)).and
      (relA Primrec.nat_le w (C.const _ 1))
  · exact hitA D h k j (w.bin hdHead dyPR)

theorem transA (h : Available z D) (k l : Kind) (j i : Fin r) :
    A (m := m) z (fun a => ∃ x, Names D k (a.2 j) x ∧ Names D l (a.2 i) x) :=
  ((cohA D h k j).and ((matchA D h k k j j).and (matchA D h k l j i))).iff
    fun _ => (translation D k l _ _).symm

theorem arithmetic : FastCodes.Expected.arithmetic.{u} := by
  intro X t z D h k l
  refine ⟨?_,transA (m := 0) (r := 2) D h k l 0 1⟩
  exact (transA (m := 0) (r := 1) D h k k 0 0).iff
    (Q := fun a => ∃ x, Names D k (a.2 0) x) fun a => by simp


theorem sigmaArith {P : Lightface.Relation m r} (h : Arithmetic z P) :
    Lightface.Sigma11 z P := by
  refine ⟨_,arithSub (m := m) (r := r+1) h Prod.fst (fun a => Fin.tail a.2)
    (C.input _) (combine fun j => parts z m _ j.succ),?_⟩
  intro a x
  simp only [Fin.tail_cons]
  exact ⟨fun h => ⟨fun _ => 0,h⟩,fun h => h.choose_spec⟩

theorem sigmaEq {P Q : Lightface.Relation m r} (h : Lightface.Sigma11 z P)
    (e : ∀ a x, P a x ↔ Q a x) : Lightface.Sigma11 z Q :=
  (funext fun a => funext fun x => propext (e a x) : P = Q) ▸ h

def OnSigma (z : Base) (k : Kind) (U : Set X) : Prop :=
  ∃ P, Lightface.Sigma11 z P ∧ OnNames D k U P

theorem canonSigma (U : Set X) : Presented.Sigma11 z D U ↔ OnSigma D z .canon U := by
  constructor
  · rintro ⟨P,h,g⟩
    refine ⟨P,h,fun x p hp => ?_⟩
    rw [← show canonical D x = p from hp]
    exact g x
  · rintro ⟨P,h,g⟩
    exact ⟨P,h,fun x => g x _ rfl⟩

theorem ballSigma (U : Set X) : SigmaOn z (diagram D) U ↔ OnSigma D z .balls U := by
  constructor
  · rintro ⟨P,h,g⟩
    refine ⟨P,h,fun x p hp => ?_⟩
    rw [← show diagram D x = p from hp]
    exact g x
  · rintro ⟨P,h,g⟩
    exact ⟨P,h,fun x => g x _ rfl⟩

variable {D}
theorem hasName (D : Data X) (k : Kind) (x : X) : ∃ p, Names D k p x := by
  cases k with
  | canon => exact ⟨_,rfl⟩
  | balls => exact ⟨_,rfl⟩
  | arbitrary => exact ⟨_,(least D x).1⟩

theorem imageOn (D : Data X) (k : Kind) (U : Set X) :
    OnNames D k U (imageRel D k U) := by
  intro x p h
  exact ⟨fun hx => ⟨x,hx,h⟩,fun ⟨y,hy,g⟩ => unique g h ▸ hy⟩

theorem transfer (h : Available z D) {U : Set X} (l : Kind) (g : OnSigma D z k U) :
    Lightface.Sigma11 z (imageRel D l U) := by
  obtain ⟨P,hp,hg⟩ := g
  have hm : RecursiveMap (m := 0) (r := 2) (n := 0) (t := 1) z
      (fun _ _ => Fin.elim0) (fun _ x _ => x 0) := by
    obtain ⟨e,he⟩ := (C.const (ctx z 0 2) (num (m := 0) Fin.elim0)).program
    have rc := combine (x := fun a : Args 0 2 => fun _ : Fin 1 => a.2 0)
      (E := ctx z 0 2) (fun _ => parts z 0 2 0)
    obtain ⟨f,hf⟩ := C.program rc
    exact ⟨⟨e,fun a x => he (a,x)⟩,⟨f,fun a x i => hf ((a,x),i)⟩⟩
  have hi := (C05_01.finite z _ _ (sigmaPre _ _ hm hp)
    (sigmaArith (arithmetic z D h k l).2)).1
  apply sigmaEq (C05_01.projection z _ hi)
  intro a y
  change (∃ p, P Fin.elim0 (fun _ => p) ∧ ∃ x, Names D k p x ∧ Names D l (y 0) x) ↔
    ∃ x ∈ U, Names D l (y 0) x
  constructor
  · rintro ⟨p,hp,x,hx,hy⟩
    exact ⟨x,(hg x p hx).mpr hp,hy⟩
  · rintro ⟨x,hx,hy⟩
    obtain ⟨p,hp⟩ := hasName D k x
    exact ⟨p,(hg x p hp).mp hx,x,hp,hy⟩

theorem sigmaNames (h : Available z D) (k : Kind) (U : Set X) :
    Presented.Sigma11 z D U ↔ OnSigma D z k U := by
  rw [canonSigma]
  exact ⟨fun g => ⟨_,transfer h k g,imageOn D k U⟩,
    fun g => ⟨_,transfer h .canon g,imageOn D .canon U⟩⟩

theorem sigmaImage (h : Available z D) (k : Kind) (U : Set X) :
    Presented.Sigma11 z D U ↔ Lightface.Sigma11 z (imageRel D k U) :=
  (sigmaNames h k U).trans ⟨transfer h k,fun g => ⟨_,g,imageOn D k U⟩⟩

theorem piNames (h : Available z D) (k : Kind) (U : Set X) :
    Presented.Pi11 z D U ↔ ∃ P, Lightface.Pi11 z P ∧ OnNames D k U P := by
  change Presented.Sigma11 z D Uᶜ ↔ _
  rw [sigmaNames h k]
  constructor
  · rintro ⟨P,hp,g⟩
    refine ⟨fun a x => ¬ P a x,sigmaEq hp (fun _ _ => by simp),?_⟩
    intro x p hx
    simpa using not_congr (g x p hx)
  · rintro ⟨P,hp,g⟩
    exact ⟨fun a x => ¬ P a x,hp,fun x p hx => not_congr (g x p hx)⟩

theorem deltaNames (h : Available z D) (k : Kind) (U : Set X) :
    Presented.Delta11 z D U ↔ ∃ P, Lightface.Delta11 z P ∧ OnNames D k U P := by
  constructor
  · rintro ⟨u,v⟩
    refine ⟨imageRel D k U,⟨(sigmaImage h k U).mp u,?_⟩,imageOn D k U⟩
    have hn := sigmaArith (Arith.neg (arithmetic z D h k k).1)
    apply sigmaEq (C05_01.finite z _ _ ((sigmaImage h k Uᶜ).mp v) hn).2
    intro a y
    change ((∃ x ∈ Uᶜ, Names D k (y 0) x) ∨ ¬ ∃ x, Names D k (y 0) x) ↔
      ¬ ∃ x ∈ U, Names D k (y 0) x
    constructor
    · rintro g ⟨x,hx,s⟩
      rcases g with ⟨w,hw,r⟩ | e
      · exact hw (unique s r ▸ hx)
      · exact e ⟨x,s⟩
    · intro g
      by_cases e : ∃ x, Names D k (y 0) x
      · obtain ⟨x,s⟩ := e
        exact .inl ⟨x,fun hx => g ⟨x,hx,s⟩,s⟩
      · exact .inr e
  · rintro ⟨P,⟨hp,hq⟩,g⟩
    exact ⟨(sigmaNames h k U).mpr ⟨P,hp,g⟩,(piNames h k U).mpr ⟨P,hq,g⟩⟩

theorem classes : FastCodes.Expected.classes.{u} := by
  intro X t z D h U
  have e (V : Set X) := (sigmaNames h .balls V).trans (ballSigma D V).symm
  exact ⟨e U,e Uᶜ,and_congr (e U) (e Uᶜ),fun k =>
    ⟨sigmaImage h k U,sigmaImage h k Uᶜ,sigmaNames h k U,piNames h k U,deltaNames h k U⟩⟩

end
end PC2D1.FND06.FastCodes
