import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.SplitInjury
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.SplitStages
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.SplitInjury
open Enumeration StageApprox SplitStages
open Oracle (characteristic bit phi)
open scoped Classical
open private scanPR charPR updatePR from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.SplitStages
noncomputable section

variable (c b p : ℕ)
private def len (s : ℕ) := (scan b (state c b s).1 p s s).1
private def recd (s : ℕ) := (old (state c b s) p).1

private theorem bLimit (x : ℕ) :
    ∃ n, ∀ s ≥ n, characteristic (WStage b s) x = characteristic (W b) x := by
  obtain ⟨_,mon,un⟩ := EnumConversions.stagesProof.2 b
  by_cases h : x ∈ W b
  · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (un.symm ▸ h : x ∈ ⋃ t, WStage b t)
    exact ⟨n,fun s hs => by simp [characteristic,bit,h,mon hs hn]⟩
  refine ⟨0,fun s _ => ?_⟩
  have g : x ∉ WStage b s := fun a => h (un ▸ Set.mem_iUnion.mpr ⟨s,a⟩)
  simp [characteristic,bit,g,h]

private theorem infiniteRecords (hj : jump p = false) (n : ℕ) (hn : p ≤ n)
    (safe : ∀ s ≥ n, ¬reset c b s p)
    (many : ∀ x t : ℕ, ∃ s ≥ t, recd c b p s < len c b p s ∧ x < len c b p s) :
    DecidableSet (W b) := by
  have correct (x s : ℕ) (hs : n ≤ s) (hr : recd c b p s < len c b p s)
      (hx : x < len c b p s) :
      characteristic (WStage b s) x = characteristic (W b) x := by
    obtain ⟨u,h,hu⟩ := newAgreement c b s p hj hr x hx
    obtain ⟨k,hk⟩ := bLimit b x
    obtain ⟨t,ht,ha,hb⟩ := many x (max s k)
    obtain ⟨v,hv,_⟩ := newAgreement c b t p hj ha x hb
    have g := protectedRun c b s p t (hn.trans hs) (by omega)
      (fun m hm _ => safe m (hs.trans hm)) x _ u h hu
    exact (Option.some.inj (g.1.symm.trans hv.1)).trans (hk t (by omega))
  let f := fun x s => if n ≤ s ∧ recd c b p s < len c b p s ∧ x < len c b p s
    then some (characteristic (WStage b s) x) else none
  have hf : Primrec₂ f := by
    have d : Primrec (fun a : ℕ × ℕ => state c b a.2) := (statePR c b).comp .snd
    have l := Primrec.fst.comp (scanPR b (Primrec.fst.comp d) (.const p) .snd)
    have r := Primrec.fst.comp ((Primrec.list_getD ((0,0) : Mark)).comp
      (Primrec.snd.comp d) (.const p))
    exact Primrec.ite ((Primrec.nat_le.comp (.const n) .snd).and
      ((Primrec.nat_lt.comp r l).and (Primrec.nat_lt.comp .fst l)))
      (Primrec.option_some.comp (charPR b .snd .fst)) (.const none)
  refine ⟨characteristic (W b), (Partrec.rfindOpt hf.to_comp).of_eq_tot ?_,
    fun x => ⟨fun h => by simp [characteristic,bit,h],fun h => by simp [characteristic,bit,h]⟩⟩
  intro x
  obtain ⟨s,hs,hr,hx⟩ := many x n
  have dom : (Nat.rfindOpt (f x)).Dom :=
    Nat.rfindOpt_dom.mpr ⟨s,characteristic (WStage b s) x,by simp [f,hs,hr,hx]⟩
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp dom
  obtain ⟨t,ht⟩ := Nat.rfindOpt_spec hy
  change f x t = some y at ht
  unfold f at ht
  split at ht
  · rename_i h
    rw [← correct x t h.1 h.2.1 h.2.2,Option.some.inj ht]
    exact hy
  contradiction

private def Stable : Prop := ∃ n ≥ p, ∀ s ≥ n, ¬ reset c b s p ∧
    mark c b s p = old (state c b s) p ∧ mark c b s p = mark c b n p

private theorem changeInfo (s : ℕ) (h : mark c b s p ≠ old (state c b s) p) :
    recd c b p s < (mark c b s p).1 ∧
    (jump p = true → (mark c b s p).1 = 1) ∧
    (jump p = false → (mark c b s p).1 = len c b p s) := by
  unfold recd mark update len at *
  dsimp only at *
  split <;> split <;> simp_all

private theorem stableOfSafe (hb : ¬ DecidableSet (W b)) (n : ℕ) (hn : p ≤ n)
    (safe : ∀ s ≥ n, ¬reset c b s p) : Stable c b p := by
  have stepEq (s : ℕ) (hs : n ≤ s) : old (state c b (s+1)) p = mark c b s p := by
    rw [carry c b s p (by omega), dite_eq_right (safe s hs)]
  by_cases stop : ∃ t ≥ n, ∀ s ≥ t, mark c b s p = old (state c b s) p
  · obtain ⟨t,ht,h⟩ := stop
    refine ⟨t,by omega, fun s hs => ⟨safe s (by omega),h s hs,?_⟩⟩
    induction s, hs using Nat.le_induction with
    | base => rfl
    | succ s hs ih => rw [h _ (by omega), stepEq _ (by omega), ih]
  have change (t : ℕ) (ht : n ≤ t) :
      ∃ s ≥ t, mark c b s p ≠ old (state c b s) p := by
    by_contra! h
    exact stop ⟨t,ht,h⟩
  have inc (s t : ℕ) (hs : n ≤ s) (ht : s ≤ t) : recd c b p s ≤ recd c b p t := by
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih =>
      apply ih.trans
      unfold recd
      rw [stepEq _ (by omega)]
      by_cases e : mark c b t p = old (state c b t) p
      · rw [e]
      exact (changeInfo c b p t e).1.le
  have large (x t : ℕ) : ∃ s ≥ max t n, mark c b s p ≠ old (state c b s) p ∧
      x < (mark c b s p).1 := by
    induction x with
    | zero =>
      obtain ⟨s,hs,g⟩ := change (max t n) (by omega)
      exact ⟨s,hs,g,lt_of_le_of_lt (Nat.zero_le _) (changeInfo c b p s g).1⟩
    | succ x ih =>
      obtain ⟨s,hs,_,hx⟩ := ih
      obtain ⟨u,hu,g⟩ := change (s+1) (by omega)
      have bound := inc (s+1) u (by omega) hu
      unfold recd at bound
      rw [stepEq s (by omega)] at bound
      exact ⟨u,by omega,g,lt_of_le_of_lt (le_trans hx bound) (changeInfo c b p u g).1⟩
  exfalso
  cases hj : jump p with
  | true =>
    obtain ⟨s,_,g,hx⟩ := large 1 0
    rw [(changeInfo c b p s g).2.1 hj] at hx
    exact (lt_irrefl _ hx)
  | false =>
    apply hb
    apply infiniteRecords c b p hj n hn safe
    intro x t
    obtain ⟨s,hs,g,hx⟩ := large x t
    obtain ⟨hl,_,eq⟩ := changeInfo c b p s g
    rw [eq hj] at hl hx
    exact ⟨s,by omega,hl,hx⟩

private theorem stable (hb : ¬ DecidableSet (W b)) : Stable c b p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have bounds (k : ℕ) (hk : k ≤ p) :
        ∃ n r : ℕ, ∀ s ≥ n, ∀ q < k, (mark c b s q).2 ≤ r := by
      induction k with
      | zero => exact ⟨0,0,by simp⟩
      | succ k prev =>
        obtain ⟨n,r,g⟩ := prev (by omega)
        obtain ⟨m,_,f⟩ := ih k hk
        refine ⟨max n m,max r (mark c b m k).2,?_⟩
        intro s hs q hq
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hq) with rfl|hl
        · rw [(f s (by omega)).2.2]
          exact le_max_right .. 
        exact le_trans (g s (by omega) q hl) (le_max_left ..)
    obtain ⟨n,r,g⟩ := bounds p le_rfl
    obtain ⟨m,f⟩ := settles _ _ (present c b (side p)) r
    apply stableOfSafe c b p hb (max p (max n m)) (by omega)
    intro s hs h
    obtain ⟨ent,q,hq,_,lt⟩ := overruled c b s p (by omega) h
    have small := lt_of_lt_of_le lt (g s (by omega) q hq)
    have mem := (f s (by omega) _ small).mpr ((f (s+1) (by omega) _ small).mp ent)
    have fresh' := h.1
    unfold approx partSet at mem
    cases e : side p <;> rw [e] at mem
    · exact fresh'.2.1 mem
    · exact fresh'.2.2 mem

private theorem avoid (hj : jump p = false) (st : Stable c b p)
    (he : Oracle.computes (index p) (piece c b (side p)) (characteristic (W b))) : False := by
  have agree (k : ℕ) : ∃ n, ∀ s ≥ n, ∀ x < k,
      value (state c b s).1 p x s = some (characteristic (WStage b s) x) := by
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨n,g⟩ := ih
      obtain ⟨m,h⟩ := bLimit b k
      obtain ⟨_,_,t,f⟩ := eventual _ _ (present c b (side p)) _ _ _ (he k)
      refine ⟨max n (max m t),?_⟩
      intro s hs x hx
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with rfl|hl
      · rw [h s (by omega)]
        exact (f s (by omega)).1
      exact g s (by omega) x hl
  obtain ⟨n,_,g⟩ := st
  let k := (mark c b n p).1 + 1
  obtain ⟨m,h⟩ := agree k
  let s := max k (max n m)
  have le : k ≤ len c b p s :=
    ((scanCorrect b (state c b s).1 p s s).2.1 k (by unfold s; omega)).mpr
      (h s (by unfold s; omega))
  obtain ⟨_,oldEq,eq⟩ := g s (by unfold s; omega)
  have hr : recd c b p s < len c b p s := by
    unfold recd
    rw [← oldEq,eq]
    exact le
  have get : (mark c b s p).1 = len c b p s := by
    unfold recd len at hr
    simp [mark,update,hj,hr,len]
  rw [oldEq] at get
  exact (ne_of_lt hr) get

private theorem saved (hj : jump p = true) (s : ℕ) (hs : recd c b p s ≠ 0) :
    recd c b p s = 1 ∧ ∃ y u, Seen (approx c b (side p) s) (index p) (index p) s y u ∧
      u ≤ (old (state c b s) p).2 := by
  induction s with
  | zero => exact (hs rfl).elim
  | succ s ih =>
    have hp : p ≤ s := by
      rcases inactive c b (s+1) p with h|h
      · exact (hs (by rw [recd,h])).elim
      omega
    unfold recd at hs ⊢
    rw [carry c b s p hp] at hs ⊢
    by_cases hr : reset c b s p
    · simp [hr] at hs
    rw [dite_eq_right hr] at hs ⊢
    suffices h : (mark c b s p).1 = 1 ∧
        ∃ y u, Seen (approx c b (side p) s) (index p) (index p) s y u ∧
          u ≤ (mark c b s p).2 by
      obtain ⟨e,y,u,hv,hu⟩ := h
      refine ⟨e,y,u,protectedRun c b s p (s+1) hp (by omega) ?_ _ _ _ hv hu,hu⟩
      intro t ht ht'
      have : t = s := by omega
      exact this.symm ▸ hr
    by_cases h0 : (old (state c b s) p).1 = 0
    · cases hv : value (state c b s).1 p (index p) s with
      | none => simp [mark,update,hj,h0,hv] at hs
      | some y =>
        obtain ⟨e,g⟩ := newJump c b s p y hj h0 hv
        exact ⟨e,y,g⟩
    rw [show mark c b s p = old (state c b s) p by simp [mark,update,hj,h0]]
    exact ih h0

private theorem flagLimit (hj : jump p = true) (st : Stable c b p) :
    ∃ n, ∀ s ≥ n, (mark c b s p).1 =
      characteristic (Oracle.jump (piece c b (side p))) (index p) := by
  obtain ⟨n,hp,g⟩ := st
  by_cases h : index p ∈ Oracle.jump (piece c b (side p))
  · obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp
      (show (phi (index p) (piece c b (side p)) (index p)).Dom from h)
    obtain ⟨u,_,m,hm⟩ := eventual _ _ (present c b (side p)) _ _ _ hy
    refine ⟨max n m,?_⟩
    intro s hs
    have eq : characteristic (Oracle.jump (piece c b (side p))) (index p) = 1 := by
      simp [characteristic,bit,h]
    rw [eq]
    by_cases h0 : recd c b p s = 0
    · exact (newJump c b s p y hj h0 (hm s (by omega)).1).1
    rw [(g s (by omega)).2.1]
    exact (saved c b p hj s h0).1
  refine ⟨n,?_⟩
  intro s hs
  have eq : characteristic (Oracle.jump (piece c b (side p))) (index p) = 0 := by
    simp [characteristic,bit,h]
  rw [eq,(g s hs).2.1]
  by_contra h0
  obtain ⟨_,y,u,hv,hu⟩ := saved c b p hj s h0
  rw [← (g s hs).2.1] at hu
  obtain ⟨t,ht⟩ := settles _ _ (present c b (side p)) u
  have run := protectedRun c b s p (max s t) (by omega) (by omega)
    (fun k hk _ => (g k (by omega)).1) _ _ _ hv hu
  have finalRun := run.transfer (ht (max s t) (by omega)) le_rfl
  exact h finalRun.converges.1.1

theorem finiteInjury : Expected := by
  intro c b hb
  refine ⟨fun p => stable c b p hb,?_,?_⟩
  · rintro i ⟨e,he⟩
    obtain ⟨p,hp,hi,hj⟩ := priority e i false
    apply avoid c b p hj (stable c b p hb)
    rw [hp,hi]
    exact he
  intro i
  constructor
  · exact Primrec.fst.comp (updatePR b .snd ((statePR c b).comp .snd)
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp
        (.const 4) .fst) (.const 2)) (.const i.toNat)))
  intro e
  let p := 4*e + 2 + i.toNat
  have hp : index p = e ∧ side p = i ∧ jump p = true := by
    cases i <;> simp [p,index,side,jump] <;> omega
  have lim := flagLimit c b p hp.2.2 (stable c b p hb)
  rw [hp.1,hp.2.1] at lim
  exact lim

end
end PC2D1.FND05.SplitInjury
