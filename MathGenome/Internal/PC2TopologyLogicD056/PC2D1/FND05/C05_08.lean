import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.HypClass
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.C05_08
open Lightface SequenceTrees Oracle C05_01 C05_02 FND04.PairData FND04.Pair
open private sigmaOfArith from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.HypClass
open private evenBit bitJoin from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm
noncomputable section
set_option maxHeartbeats 600000

private def Agree (u v : Reals 2) (n : ℕ) := ∀ i < n, ∀ j, u j i = v j i

private theorem agreeArith (z : Base) (v : Reals 2) (n : ℕ) :
    Arithmetic (m := 1) (r := 2) z (fun _ u => Agree u v n) := by
  induction n with
  | zero =>
    apply testArith
    apply (C.const _ (truth True)).eq
    intro a
    exact truthEq (by simp [Agree])
  | succ n ih =>
    have d (j : Fin 2) : Arithmetic (m := 1) (r := 2) z (fun _ u => u j n = v j n) :=
      testArith (eqTest ((parts z 1 2 j).atIndex (.const _ n)) (.const _ _))
    have e (u : Reals 2) : Agree u v (n+1) ↔
        Agree u v n ∧ u 0 n = v 0 n ∧ u 1 n = v 1 n := by
      unfold Agree
      rw [Nat.forall_lt_succ_right]
      simp [Fin.forall_fin_succ]
    simp_rw [e]
    exact Arith.conj ih (Arith.conj (d 0) (d 1))

private theorem graphArith (z : Base) :
    Arithmetic (m := 1) (r := 2) z (fun a u => a 0 ∈ graph (u 1)) := by
  have e (q : ℕ) (x : Baire) : q ∈ graph x ↔ x (fstT q) = sndT q := by
    constructor
    · rintro ⟨i,rfl⟩; simp
    · intro h; exact ⟨_,by rw [h,(reconstruction q).1]⟩
  simp_rw [e]
  have p := (headTail z 0 2).1
  exact testArith (eqTest ((parts z 1 2 1).atIndex p.left) p.right)

private theorem singletonHyp {z : Base} {D : Set (Reals 2)}
    (h : Arithmetic (m := 1) (r := 2) z (fun _ u => u ∈ D))
    (v : Reals 2) (hv : v ∈ D) (n : ℕ)
    (uniq : ∀ u ∈ D, Agree u v n → u 1 = v 1) : v 1 ∈ C05_05.HYP z := by
  have aux (P : ℕ → Baire → Prop)
      (hp : Arithmetic (m := 1) (r := 2) z (fun a u => P (a 0) (u 1))) :
      Sigma11 (m := 1) (r := 0) z (fun a _ => P (a 0) (v 1)) := by
    have r := C05_01.projection z _ (sigmaOfArith (Arith.conj (Arith.conj h (agreeArith z v n)) hp))
    have s := C05_01.projection z _ r
    convert s using 1
    funext a x
    apply propext
    constructor
    · intro k
      refine ⟨v 1,v 0,?_⟩
      have eq : (Fin.cons (v 0) (Fin.cons (v 1) x) : Reals 2) = v := by
        funext j; fin_cases j <;> rfl
      rw [eq]
      exact ⟨⟨hv,fun _ _ _ => rfl⟩,k⟩
    · rintro ⟨y,w,⟨hd,ha⟩,k⟩
      rwa [uniq _ hd ha] at k
  exact ⟨aux (fun q x => q ∈ graph x) (graphArith z),
    aux (fun q x => q ∉ graph x) (Arith.neg (graphArith z))⟩

private theorem bodyArith {z : Base} {T : Trees 0 1} (h : RecursiveFamily z T) :
    Arithmetic (m := 1) (r := 2) z
      (fun _ u => rows u ∈ body (T Fin.elim0)) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨k,_,p⟩ := C05_01.path 0 1
  have ht : RecursiveTest (m := 1) (r := 2) z
      (fun a x => SequenceTrees.initial (rows x) (a 0) ∈ (T (Fin.tail a)).val) :=
    ⟨k e,p z T e he⟩
  have ha := allArith (Arith.atom ht)
  have b := arithSub (m := 1) (r := 2) ha (fun _ => Fin.elim0) Prod.snd
    (C.const _ (num (m := 0) Fin.elim0)) (combine (fun j => parts z 1 2 j))
  simpa only [Fin.cons_zero,Fin.tail_cons,body,Set.mem_ofPred_eq] using b

open Filter Topology
private theorem fusion (D : Set (Reals 2)) (hd : D.Nonempty)
    (split : ∀ v ∈ D, ∀ n, ∃ u ∈ D, Agree u v n ∧ u 1 ≠ v 1)
    (lim : ∀ v, (∀ n, ∃ u ∈ D, Agree v u n) → v ∈ D) :
    ∃ f : Cantor → Baire, Continuous f ∧ Function.Injective f ∧
      ∀ b, ∃ v ∈ D, v 1 = f b := by
  let S := D × ℕ
  let val : S → Reals 2 := fun s => s.1.val
  have step (s : S) : ∃ t : Bool → S,
      (∀ i, s.2 < (t i).2 ∧ Agree (val (t i)) (val s) s.2) ∧
      ∃ k, (∀ i, k < (t i).2) ∧ val (t false) 1 k ≠ val (t true) 1 k := by
    obtain ⟨u,hu,ha,ne⟩ := split _ s.1.property s.2
    obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
    let l := max k s.2 + 1
    refine ⟨(fun b => (if b then s.1 else ⟨u,hu⟩,l)),?_,k,fun _ => Nat.lt_succ_of_le
      (le_max_left _ _),hk⟩
    intro i
    refine ⟨Nat.lt_succ_of_le (le_max_right _ _),?_⟩
    cases i
    · exact ha
    · exact fun _ _ _ => rfl
  choose t ht sep using step
  let a : ℕ → Cantor → S := Nat.rec (fun _ => (⟨hd.choose,hd.choose_spec⟩,0))
    (fun n prev b => t (prev b) (b n))
  have inc (b : Cantor) : StrictMono (fun n => (a n b).2) :=
    strictMono_nat_of_lt_succ fun n => (ht (a n b) (b n)).1
  have stable (b : Cantor) (n m : ℕ) (h : n ≤ m) :
      Agree (val (a m b)) (val (a n b)) (a n b).2 := by
    induction m, h using Nat.le_induction with
    | base => exact fun _ _ _ => rfl
    | succ m h ih =>
      intro i hi j
      exact ((ht (a m b) (b m)).2 i (hi.trans_le ((inc b).monotone h)) j).trans (ih i hi j)
  let v : Cantor → Reals 2 := fun b j i => val (a (i+1) b) j i
  have fixed (b : Cantor) (n : ℕ) : Agree (v b) (val (a n b)) (a n b).2 := by
    intro i hi j
    rcases le_total n (i+1) with h|h
    · exact stable b n _ h i hi j
    · exact (stable b _ n h i (Nat.lt_succ_self i |>.trans_le ((inc b).id_le _)) j).symm
  refine ⟨fun b => v b 1, ?_, ?_, fun b => ⟨v b,lim _ (fun n =>
    ⟨_,(a n b).1.property,fun i hi => fixed b n i (hi.trans_le ((inc b).id_le n))⟩),rfl⟩⟩
  · have localEq (b : Cantor) (n : ℕ) : ∀ᶠ c in 𝓝 b, a n c = a n b := by
      induction n with
      | zero => exact Eventually.of_forall fun _ => rfl
      | succ n ih =>
        have e : ∀ᶠ c in 𝓝 b, c n = b n :=
          ((isOpen_discrete ({b n} : Set Bool)).preimage (continuous_apply n)).mem_nhds (show b n ∈ ({b n} : Set Bool) from rfl)
        filter_upwards [ih,e] with c hc he
        change t (a n c) (c n) = t (a n b) (b n)
        rw [hc,he]
    apply continuous_pi
    intro i
    apply continuous_iff_continuousAt.mpr
    intro b
    apply ContinuousAt.congr (show ContinuousAt (fun _ : Cantor => v b 1 i) b from continuousAt_const)
    filter_upwards [localEq b (i+1)] with c hc
    simp only [v,hc]
  · intro b c eq
    by_contra ne
    let n := PiNat.firstDiff b c
    have same : a n b = a n c := by
      suffices ∀ m ≤ n, a m b = a m c from this n le_rfl
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        change t (a m b) (b m) = t (a m c) (c m)
        rw [ih (by omega),PiNat.apply_eq_of_lt_firstDiff (x := b) (y := c) hm]
    obtain ⟨k,hk,d⟩ := sep (a n c)
    have h : ∀ y : Cantor, a n y = a n c →
        v y 1 k = val (t (a n c) (y n)) 1 k := by
      intro y hy
      have ee : a (n+1) y = t (a n c) (y n) := by
        change t (a n y) _ = _
        rw [hy]
      rw [← ee]
      exact fixed y (n+1) k (by rw [ee]; exact hk _) 1
    have e := (h b same).symm.trans ((congrFun eq k).trans (h c rfl))
    have g : b n ≠ c n := PiNat.apply_firstDiff_ne ne
    cases eb : b n <;> cases ec : c n <;> simp [eb,ec] at g e <;> exact d (by first | exact e | exact e.symm)

private theorem large {z : Base} {A : Set Baire} (ha : Sigma11 z (C05_02.reals A))
    (hx : ∃ x ∈ A, x ∉ C05_05.HYP z) :
    ∃ K : Set Baire, K ⊆ A ∧ IsClosed K ∧ ¬ K.Countable := by
  classical
  obtain ⟨x,hx,hnot⟩ := hx
  have h := (C05_01.finite z _ _ ha (HypClass.coanalytic z)).1
  obtain ⟨T,ht,eq⟩ := (C05_01.trees z _).mp h
  let D := {u : Reals 2 | rows u ∈ body (T Fin.elim0)}
  have proj (u : Reals 2) (hu : u ∈ D) : u 1 ∈ A ∧ u 1 ∉ C05_05.HYP z := by
    have p := congrFun (congrFun eq Fin.elim0) (Fin.tail u)
    have q : projects T Fin.elim0 (Fin.tail u) := ⟨u 0,by rw [Fin.cons_self_tail]; exact hu⟩
    rw [← p] at q
    exact q
  have hd : D.Nonempty := by
    have p := congrFun (congrFun eq Fin.elim0) (fun _ => x)
    obtain ⟨w,hw⟩ := (show projects T Fin.elim0 (fun _ => x) from p.mp ⟨hx,hnot⟩)
    exact ⟨Fin.cons w (fun _ => x),hw⟩
  have split (v) (hv : v ∈ D) (n) : ∃ u ∈ D, Agree u v n ∧ u 1 ≠ v 1 := by
    by_contra! hn
    exact (proj v hv).2 (singletonHyp (D := D) (bodyArith ht) v hv n hn)
  have lim (v) (p : ∀ n, ∃ u ∈ D, Agree v u n) : v ∈ D := by
    intro n
    obtain ⟨u,hu,e⟩ := p n
    have he : SequenceTrees.initial (rows v) n = SequenceTrees.initial (rows u) n :=
      congrArg List.ofFn (funext fun i : Fin n => funext (e i i.isLt))
    rw [he]
    exact hu n
  obtain ⟨f,hf,hi,p⟩ := fusion D hd split lim
  refine ⟨Set.range f,?_,(isCompact_range hf).isClosed,?_⟩
  · rintro _ ⟨b,rfl⟩
    obtain ⟨v,hv,e⟩ := p b
    exact e ▸ (proj v hv).1
  · intro hc
    obtain ⟨g,hg⟩ := Set.countable_iff_exists_injOn.mp hc
    let bits : Set ℕ → Cantor := fun s i => decide (i ∈ s)
    apply Function.cantor_injective (fun s => g (f (bits s)))
    intro s t e
    have he := hi (hg (Set.mem_range_self _) (Set.mem_range_self _) e)
    ext i
    simpa [bits] using congrFun he i

theorem perfectSubset : Expected.perfectSubset := by
  intro z A ha hx
  obtain ⟨K,hk,hc,hu⟩ := large ha hx
  obtain ⟨D,hp,hd,hs⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable hc hu
  exact ⟨D,hs.trans hk,hd,hp⟩

theorem countable : Expected.countable := by
  intro z A ha hc x hx
  by_contra hn
  obtain ⟨K,hk,_,hu⟩ := large ha ⟨x,hx,hn⟩
  exact hu (hc.mono hk)

-- Ignore the new base oracle when simulating the old, empty base.
private theorem addBase (z : Base) {m r} {P : Lightface.Relation m r}
    (h : Arithmetic none P) : Arithmetic z P := by
  induction h with
  | @atom m P hp =>
    obtain ⟨e,he⟩ := hp
    let E := ctx z m r
    let Y : Numbers m × Reals r → Set ℕ := fun a => inputOracle none a.2
    have mask : C E.more (fun b => characteristic (Y b.1) b.2) := by
      have j := C.last E
      apply ((j.bin (.const _ 2) Primrec.nat_mod).pick (.const _ 0) j.query).eq
      rintro ⟨a,i⟩
      change (if i % 2 = 0 then 0 else characteristic (inputOracle z a.2) i) =
        characteristic (inputOracle none a.2) i
      simp only [characteristic,inputOracle,bitJoin]
      rcases show i % 2 = 0 ∨ i % 2 = 1 by omega with h|h <;> simp [h,oracle,bit]
    have c := (C.const E e).simulate (C.input E)
      (Y := Y)
      (v := fun a => characteristic {_t : ℕ | P a.1 a.2} 0) mask
      (fun a => he a.1 a.2)
    obtain ⟨d,hd⟩ := c.program
    exact Arith.atom ⟨d, fun a x => hd (a,x)⟩
  | neg _ ih => exact Arith.neg ih
  | conj _ _ ih jh => exact Arith.conj ih jh
  | ex _ ih => exact Arith.ex ih

open private graph_eq from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_05

private theorem parameter (z : Baire) :
    RC (ctx (some (graph z)) 0 1) (fun _ => z) := by
  let E := ctx (some (graph z)) 0 1
  obtain ⟨e,h⟩ := OracleBlocks.graphConversions.2.1
  apply (C.const E.more e).simulate (Y := fun _ => OracleBlocks.graph z)
    (C.last E) _ (fun a => h z a.2)
  apply ((C.last E.more).map Primrec.nat_double).query.eq
  intro a
  change characteristic (Oracle.join (graph z) _) (2*a.2) =
    characteristic (OracleBlocks.graph z) a.2
  rw [← graph_eq]
  exact congrArg Bool.toNat (evenBit _ _ _)

theorem sections : Expected.sections := by
  intro P h z hc
  let Z := some (graph z)
  have hz : Sigma11 (m := 0) (r := 2) Z (fun _ x => P (x 0) (x 1)) := by
    obtain ⟨Q,hq,he⟩ := h
    exact ⟨Q,addBase Z hq,he⟩
  have hs : Sigma11 Z (C05_02.reals {x | P z x}) :=
    mapSigma (m := 0) (r := 1) hz (fun a _ => a) (fun _ x => Fin.cons z x)
      (C.input _) (combine (rcCons (x := Prod.snd) (parameter z) (parts Z 0 1)))
  exact fun _ hx => countable Z _ hs hc hx

end
end PC2D1.FND05.C05_08
