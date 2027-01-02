import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.ColumnJump
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.ColumnLimit
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.ColumnJump
open Oracle ColumnLimit StageApprox TrueStages OracleBlocks FND04.PairData FND04.Pair Encodable
open private liftF lowerF pr comp joinF from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BlockClosure
open private decidedByJump from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PostInduction
open private cAll from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D01_07
noncomputable section
open Classical

variable {A J : Set ℕ} {S : ℕ → Set ℕ} {m : ℕ → ℕ → ℕ}

private theorem high_le (f : ℕ → ℕ) {e x : ℕ} (h : e < x) : f e ≤ high f x := by
  induction x with
  | zero => omega
  | succ x ih =>
    rw [high]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|l
    · exact le_max_right .. 
    · exact (ih l).trans (le_max_left ..)

private theorem persists (h : Presentation S A) (up : update m S)
    {e s u : ℕ} (a : activeUse S s e = some u)
    (ok : ∀ i < u, i.unpair.1 ≤ e → bit (S s) i = bit A i) :
    e ∈ jump A ∧ actual A e = u ∧
    ∀ t ≥ s, activeUse S t e = some u ∧ ∀ i < u, i ∈ S t ↔ i ∈ S s := by
  obtain ⟨es,ul,y,seen⟩ := (active_iff ..).mp a
  have all (t) (st : s ≤ t) :
      activeUse S t e = some u ∧ ∀ i < u, i ∈ S t ↔ i ∈ S s := by
    induction t, st using Nat.le_induction with
    | base => exact ⟨a,fun _ _ => Iff.rfl⟩
    | succ t st ih =>
      have back (i) (hi : i < u) (mem : i ∈ S (t+1)) : i ∈ S s := by
        by_cases le : i.unpair.1 ≤ e
        · have eq : i ∈ S s ↔ i ∈ A := by simpa [bit] using ok i hi le
          exact eq.mpr ((h.mem i).mpr ⟨_,mem⟩)
        apply (ih.2 i hi).mp
        have r := up.2 t i.unpair.1 i.unpair.2
        rw [Nat.pair_unpair] at r
        rcases r.mp mem with v|v
        · exact v
        have b := (high_le (fun j => (activeUse S t j).getD 0)
          (lt_of_not_ge le)).trans v.2.2
        simp [ih.1] at b
        omega
      have agree (i) (hi : i < u) : i ∈ S (t+1) ↔ i ∈ S s :=
        ⟨back i hi, fun z => h.2.2.1 (by omega : s ≤ t+1) z⟩
      refine ⟨(active_iff ..).mpr ⟨by omega, ?_, y,
        seen.transfer (fun i hi => (agree i hi).symm) (by omega)⟩,agree⟩
      apply lower (ul.trans ((length_le S s).trans (by omega)))
      intro i mem
      simp only [Nat.add_sub_cancel] at mem
      exact le_of_not_gt fun hi => mem.2 (h.2.2.1 st (back i hi mem.1))
  have r := restraint S A h s u (fun t ht i hi => ((all t ht).2 i hi).mp) e e y u seen le_rfl
  obtain ⟨d,eq⟩ := r.2.2.2
  exact ⟨Part.dom_iff_mem.mpr ⟨y,r.2.2.1⟩,by simp [actual,d,eq],all⟩

private theorem correct (h : Presentation S A) (up : update m S)
    (e c : ℕ) (hc : ∀ i : ℕ, i.unpair.1 ≤ e → readTables c i = bit A i) :
    (e ∈ jump A ↔ ∃ s, matchesAt S e c s) ∧
    ∀ s, matchesAt S e c s → e ∈ jump A ∧ activeUse S s e = some (actual A e) ∧
      ∀ t ≥ s, activeUse S t e = activeUse S s e ∧
        ∀ i < actual A e, i ∈ S t ↔ i ∈ S s := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro he
    obtain ⟨n,hn⟩ := stable h e
    obtain ⟨s,hs,ts⟩ := unbounded h n
    obtain ⟨u,a⟩ := Option.isSome_iff_exists.mp (((hn s hs ts).2).mpr he)
    refine ⟨s,u,a,fun i hi l => ?_⟩
    rw [hc i l]
    simp [bit,ts i (hi.trans_le ((active_iff ..).mp a).2.1)]
  · rintro ⟨s,u,a,b⟩
    exact (persists h up a (fun i hi l => (b i hi l).trans (hc i l))).1
  · rintro s ⟨u,a,b⟩
    obtain ⟨j,eq,p⟩ := persists h up a (fun i hi l => (b i hi l).trans (hc i l))
    rw [eq,a]
    exact ⟨j,rfl,p⟩


private theorem ordinary {f : ℕ → ℕ} (h : Computable f) : functionReducible f J := by
  obtain ⟨e,he⟩ := C01_06.acceptable.1 _ h.partrec
  obtain ⟨k,_,hk⟩ := OraclePrograms.ordinary
  refine ⟨k e,fun x => Part.eq_some_iff.mp ?_⟩
  exact ((hk e).2 _ _).trans (congrFun he x)

private theorem existsK {f : ℕ → ℕ → Bool} (h : Computable₂ f) :
    turingLE {x | ∃ s, f x s = true} K := by
  obtain ⟨e,he⟩ := C01_06.acceptable.1 _ (Partrec.rfind h.partrec₂)
  obtain ⟨k,_,hk⟩ := OraclePrograms.ordinary
  apply decidedByJump
  apply (RelativeEnumeration.presentations _ _).1.mpr
  refine ⟨k e, ?_⟩
  ext x
  change (eval (k e) (full ∅) x).Dom ↔ ∃ s, f x s = true
  rw [(hk e).2,he,Nat.rfind_dom]
  simp

private theorem seek {g : ℕ → ℕ}
    (hg : functionReducible g J) (ex : ∀ x, ∃ n, g (pairT x n) = 0) :
    ∃ f, functionReducible f J ∧ ∀ x, g (pairT x (f x)) = 0 := by
  obtain ⟨G,hG,eG⟩ := liftF hg
  have d (x) : (search G J x).Dom := by
    obtain ⟨n,hn⟩ := ex x
    exact Nat.rfind_dom.mpr ⟨n,by simp [eG,hn],fun _ => by simp [eG]⟩
  refine ⟨fun x => (search G J x).get (d x),lowerF (minimization _ hG)
    (fun x => Part.eq_some_iff.mpr (Part.get_mem _)),fun x => ?_⟩
  simpa [eG] using (Nat.mem_rfind.mp (show _ ∈ search G J x from Part.get_mem (d x))).1

private theorem loop {v : ℕ → ℕ → ℕ} {step : ℕ → ℕ} (init : ℕ)
    (hs : functionReducible step J)
    (z : ∀ x, v x 0 = init)
    (s : ∀ x n, v x (n+1) = step (pairT x (pairT n (v x n)))) :
    functionReducible (fun p => v (fstT p) (sndT p)) J := by
  obtain ⟨H,hH,eH⟩ := liftF hs
  let G : Family := fun _ _ => Part.some init
  apply lowerF (recursion G H (basic.1 _ (.const init)) hH)
  intro p
  generalize fstT p = x
  generalize sndT p = n
  induction n with
  | zero => simp [iteration,G,z]
  | succ n ih => rw [iteration,ih,Part.bind_some,eH,s]

private theorem readComp : Computable₂ readTables := by
  have rows : Primrec (fun p : ℕ × ℕ => (decode (α := Tables) p.1).getD []) :=
    Primrec.option_getD.comp (Primrec.decode.comp .fst) (.const _)
  have row := (Primrec.list_getD (false, ([] : List Bool))).comp rows
    (Primrec.fst.comp (Primrec.unpair.comp .snd))
  apply Computable₂.mk
  simp only [readTables,List.getD_eq_getElem?_getD]
  exact (Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.snd.comp row)
    (Primrec.snd.comp (Primrec.unpair.comp .snd))) (Primrec.fst.comp row)).to_comp


private def W (S : ℕ → Set ℕ) : Set ℕ :=
  {p | ∃ s, matchesAt S p.unpair.1 p.unpair.2 s}

private theorem witness (h : Presentation S A) (ha : Computable₂ (activeUse S))
    (kj : turingLE K J) :
    turingLE (W S) K ∧ ∃ u, functionReducible u J ∧ ∀ p,
      (p ∈ W S → ∃ s, matchesAt S p.unpair.1 p.unpair.2 s ∧
        activeUse S s p.unpair.1 = some (u p)) ∧ (p ∉ W S → u p = 0) := by
  have ce : Computable (fun q : ℕ × ℕ => q.1.unpair.1) :=
    Computable.fst.comp (Computable.unpair.comp .fst)
  have cc : Computable (fun q : ℕ × ℕ => q.1.unpair.2) :=
    Computable.snd.comp (Computable.unpair.comp .fst)
  have ca := ha.comp (Computable.snd (α := ℕ) (β := ℕ)) ce
  have cu := Primrec.option_getD.to_comp.comp ca (.const 0)
  have chk : Computable₂ (fun q : ℕ × ℕ => fun i : ℕ =>
      decide (q.1.unpair.1 < i.unpair.1) || (bit (S q.2) i == readTables q.1.unpair.2 i)) :=
    Primrec.or.to_comp.comp (Primrec.nat_lt.decide.to_comp.comp (ce.comp .fst)
      (Computable.fst.comp (Computable.unpair.comp .snd)))
      (Primrec.beq.to_comp.comp (h.1.comp (Computable.snd.comp .fst) .snd)
        (readComp.comp (cc.comp .fst) .snd))
  let f := fun (p s : ℕ) => decide (matchesAt S p.unpair.1 p.unpair.2 s)
  have cf : Computable₂ f := by
    apply Computable₂.mk
    apply (Primrec.and.to_comp.comp (Primrec.option_isSome.to_comp.comp ca)
      (cAll chk cu)).of_eq
    intro q
    apply Bool.eq_iff_iff.mpr
    unfold f matchesAt
    cases a : activeUse S q.2 q.1.unpair.1 <;>
      simp
    grind
  have wk : turingLE (W S) K := by
    simpa [f,W] using existsK cf
  have test := Computable.cond (cf.comp fstT_pr.to_comp sndT_pr.to_comp)
    (Computable.const 1) (.const 0)
  have r := joinF Primrec.nat_sub (comp (wk.trans kj) (pr fstT_pr)) (ordinary test)
  obtain ⟨t,ht,et⟩ := seek r (by
    intro p
    by_cases a : p ∈ W S
    · obtain ⟨s,hs⟩ := a
      exact ⟨s,by simp [f,hs,characteristic,bit,W,show ∃ s, matchesAt S p.unpair.1 p.unpair.2 s from ⟨s,hs⟩]⟩
    · exact ⟨0,by simp [characteristic,bit,a]⟩)
  let u := fun p : ℕ => characteristic (W S) p * (activeUse S (t p) p.unpair.1).getD 0
  have ru : functionReducible u J := by
    have b := comp (ordinary (cu.comp (fstT_pr.to_comp.pair sndT_pr.to_comp)))
      (joinF pairT_pr (pr Primrec.id) ht)
    simp only [Machine.left,Machine.right,id_eq] at b
    exact joinF Primrec.nat_mul (wk.trans kj) b
  refine ⟨wk,u,ru,fun p => ⟨fun a => ?_,fun a => by simp [u,characteristic,bit,a]⟩⟩
  have m : matchesAt S p.unpair.1 p.unpair.2 (t p) := by
    by_contra n
    have eq := et p
    simp [characteristic,bit,a,f,n] at eq
  refine ⟨t p,m,?_⟩
  obtain ⟨v,hv,_⟩ := m
  simp [u,characteristic,bit,a,hv]


private theorem bounds (kj : turingLE K J) (cm : Computable₂ m)
    (b : ∀ x, x ∈ J ↔ ∃ k, ∀ s, m x s ≤ k) :
    ∃ d, functionReducible d J ∧ ∀ x ∈ J, ∀ s, m x s ≤ d x := by
  let E := {p | ∃ s, sndT p < m (fstT p) s}
  have ek : turingLE E K := by
    have c : Computable₂ (fun p s => decide (sndT p < m (fstT p) s)) :=
      Primrec.nat_lt.decide.to_comp.comp (sndT_pr.to_comp.comp .fst)
        (cm.comp (fstT_pr.to_comp.comp .fst) .snd)
    simpa [E] using existsK c
  have r := joinF Primrec.nat_mul (comp (turingLE.refl J) (pr fstT_pr)) (ek.trans kj)
  obtain ⟨d,hd,eq⟩ := seek r (by
    intro x
    by_cases a : x ∈ J
    · obtain ⟨k,hk⟩ := (b x).mp a
      exact ⟨k,by simp [characteristic,bit,E,not_lt_of_ge (hk _)]⟩
    · exact ⟨0,by simp [characteristic,bit,a]⟩)
  refine ⟨d,hd,fun x hx s => ?_⟩
  by_contra! hs
  have l : pairT x (d x) ∈ E := ⟨s,by simpa using hs⟩
  have a := eq x
  simp [characteristic,bit,hx,l] at a

private def bits (A : Set ℕ) (x n : ℕ) :=
  (List.range n).map fun y => bit A (Nat.pair x y)

private theorem codeBits (h : Presentation S A) (kj : turingLE K J) :
    functionReducible (fun p => encode (bits A (fstT p) (sndT p))) J := by
  have ak : turingLE A K := by
    have c : Computable₂ (fun i s => bit (S s) i) := h.1.comp .snd .fst
    have eq : {x | ∃ s, bit (S s) x = true} = A := by
      ext i
      simp [bit,h.mem i]
    rw [← eq]
    exact existsK c
  let add := fun v a : ℕ => encode ((decode (α := List Bool) v).getD [] ++ [a == 1])
  have ad : Primrec₂ add :=
    Primrec.encode.comp (Primrec.list_concat.comp
      (Primrec.option_getD.comp (Primrec.decode.comp .fst) (.const []))
      (Primrec.beq.comp .snd (.const 1)))
  have step := joinF ad (pr (sndT_pr.comp sndT_pr))
    (comp (ak.trans kj) (pr (Primrec₂.natPair.comp fstT_pr (fstT_pr.comp sndT_pr))))
  apply loop (v := fun x n => encode (bits A x n)) (encode ([] : List Bool)) step
  · intro x
    rfl
  · intro x n
    simp [bits,List.range_succ,add,characteristic]


private def rows (A J : Set ℕ) (d : ℕ → ℕ) (n : ℕ) : Tables :=
  (List.range n).map fun x =>
    (!bit J x, bits A x (max (d x) (high (actual A) x)))

private theorem rows_ok (h : Presentation S A) (up : update m S)
    (cof : ∀ x ∉ J, ∀ y ≥ high (actual A) x, Nat.pair x y ∈ A)
    {d : ℕ → ℕ} (bd : ∀ x ∈ J, ∀ s, m x s ≤ d x) (e i : ℕ) (le : i.unpair.1 ≤ e) :
    readTables (encode (rows A J d (e+1))) i = bit A i := by
  obtain ⟨x,y,rfl⟩ : ∃ x y, Nat.pair x y = i :=
    ⟨_,_,Nat.pair_unpair i⟩
  simp only [Nat.unpair_pair] at le
  simp only [readTables,encodek,Option.getD_some,Nat.unpair_pair,rows,
    List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (Nat.lt_succ_of_le le),
    Option.map_some,bits]
  by_cases hy : y < max (d x) (high (actual A) x)
  · simp [List.getElem?_range hy]
  have no : (List.range (max (d x) (high (actual A) x)))[y]? = none :=
    List.getElem?_eq_none (by simpa using le_of_not_gt hy)
  rw [no]
  by_cases j : x ∈ J
  · have a : Nat.pair x y ∉ A := by
      intro a
      obtain ⟨s,hs⟩ := (h.mem _).mp a
      induction s with
      | zero => rw [up.1] at hs; exact hs.elim
      | succ s ih =>
        rcases (up.2 s x y).mp hs with old|new
        · exact ih old
        exact hy (new.2.1.trans_le ((bd x j s).trans (le_max_left ..)))
    simp [bit,a,j]
  · have a := cof x j y ((le_max_right ..).trans (le_of_not_gt hy))
    simp [bit,a,j]

private def extend (c p : ℕ) :=
  encode ((decode (α := Tables) c).getD [] ++
    [(fstT p == 0, (decode (α := List Bool) (sndT p)).getD [])])

private theorem extend_pr : Primrec₂ extend :=
  Primrec.encode.comp (Primrec.list_concat.comp
    (Primrec.option_getD.comp (Primrec.decode.comp .fst) (.const []))
    ((Primrec.beq.comp (fstT_pr.comp .snd) (.const 0)).pair
      (Primrec.option_getD.comp (Primrec.decode.comp (sndT_pr.comp .snd)) (.const []))))

private theorem tables_comp (h : Presentation S A) (kj : turingLE K J)
    {d u : ℕ → ℕ} (hd : functionReducible d J) (hu : functionReducible u J)
    (uses : ∀ e, u (Nat.pair e (encode (rows A J d (e+1)))) = actual A e) :
    functionReducible (fun e => encode (rows A J d (e+1))) J := by
  let v := fun (_ n : ℕ) => pairT (high (actual A) n) (encode (rows A J d n))
  have idx := pr (X := J) (fstT_pr.comp sndT_pr)
  have old := pr (X := J) (sndT_pr.comp sndT_pr)
  have prev := comp (pr fstT_pr) old
  have size := joinF Primrec.nat_max (comp hd idx) prev
  have vals := comp (codeBits h kj) (joinF pairT_pr idx size)
  have next := joinF extend_pr (comp (pr sndT_pr) old)
    (joinF pairT_pr (comp (turingLE.refl J) idx) vals)
  have useNow := comp hu (joinF Primrec₂.natPair idx next)
  have step := joinF pairT_pr (joinF Primrec.nat_max prev useNow) next
  have run := loop (v := v) (v 0 0) step (fun _ => rfl) (by
    intro x n
    have eq : extend (encode (rows A J d n))
        (pairT (characteristic J n) (encode (bits A n (max (d n) (high (actual A) n))))) =
        encode (rows A J d (n+1)) := by
      simp [extend,rows,List.range_succ,characteristic]
    simp only [v,Machine.left,Machine.right,eq,uses,high])
  have r := comp (pr sndT_pr) (comp run (pr (pairT_pr.comp (.const 0) Primrec.succ)))
  simpa only [v,Machine.left,Machine.right] using r


theorem upper : Expected.upper := by
  intro J A S m kj cm b h up ha cof
  obtain ⟨d,hd,bd⟩ := bounds kj cm b
  obtain ⟨wk,u,hu,spec⟩ := witness h ha kj
  let tables := fun e => encode (rows A J d (e+1))
  have ok (e) : ∀ i : ℕ, i.unpair.1 ≤ e → readTables (tables e) i = bit A i :=
    rows_ok h up cof bd e
  have cor (e) := correct h up e (tables e) (ok e)
  have iffW (e) : Nat.pair e (tables e) ∈ W S ↔ e ∈ jump A := by
    simpa only [W,Set.mem_setOf_eq,Nat.unpair_pair] using
      (show (∃ s, matchesAt S e (tables e) s) ↔ e ∈ jump A from (cor e).1.symm)
  have uses (e) : u (Nat.pair e (tables e)) = actual A e := by
    by_cases j : e ∈ jump A
    · obtain ⟨s,ms,eq⟩ := (spec _).1 ((iffW e).mpr j)
      simp only [Nat.unpair_pair] at ms eq
      exact Option.some.inj (eq.symm.trans (((cor e).2 s ms).2.1))
    · have n : ¬ (runUse e (full A) e).Dom := j
      rw [(spec _).2 (mt (iffW e).mp j)]
      simp [actual,n]
  have ct : functionReducible tables J := tables_comp h kj hd hu uses
  have args := joinF Primrec₂.natPair (pr Primrec.id) ct
  refine ⟨readComp,wk,⟨tables,ct,fun e => ⟨ok e,(cor e).1,
    fun s ms => ((cor e).2 s ms).2⟩⟩,?_,?_⟩
  · simpa only [id_eq,uses] using comp hu args
  · obtain ⟨p,hp⟩ := comp (wk.trans kj) args
    refine ⟨p,fun e => ?_⟩
    simpa only [id_eq,characteristic,bit,iffW] using hp e

end
end PC2D1.FND05.ColumnJump
