import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BasisStep
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.C05_07
open Lightface SequenceTrees Oracle KBOrder C05_01 C05_02 FND04.PairData
open private uniqueOutput from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BasisStep
open private bitJoin evenBit oddBit from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm
noncomputable section

private abbrev base (z : Base) (x : Baire) := Oracle.join (oracle z) (graph x)

-- A bounded simulation reads its oracle on the even channel. Route the
-- odd channel to the graph already present in the inner join.
set_option maxHeartbeats 900000 in
private theorem stage {z : Base} {r} (j : Fin r) (e : ℕ) :
    C (ctx z 2 r) (fun a =>
      Encodable.encode (phiStage e (base z (a.2 j)) (a.1 1) (a.1 0))) := by
  let E := ctx z 2 r
  let Y := fun a : Numbers 2 × Reals r => base z (a.2 j)
  let D : Env (Numbers 2 × Reals r) :=
    ⟨fun a => Oracle.join (Y a) (graph (a.2 j)), E.d⟩
  have readY : C E.more (fun p => characteristic (Y p.1) p.2) :=
    joinRead (E := E) (y := fun a => a.2 j) (Z := fun _ => oracle z) (w := fun a => real a.2)
      (fun _ => rfl) (parts z 2 r j)
  have readD : C E.more (fun p => characteristic (D.X p.1) p.2) := by
    have q := C.last E
    have half := q.bin (C.const _ 2) Primrec.nat_div
    have route := (q.bin (C.const _ 2) Primrec.nat_mod).pick half
      (half.map Primrec.nat_double_succ)
    apply (readY.pull (D := E.more) (fun p => (p.1, if p.2%2 = 0 then p.2/2 else 2*(p.2/2)+1))
      (fun _ => rfl) ((C.input E).lift.pair route)).eq
    rintro ⟨a,i⟩
    simp only [D,characteristic,bitJoin (Y a) (graph (a.2 j))]
    rcases show i%2 = 0 ∨ i%2 = 1 by omega with h|h
    · simp [h]
    · simp [h,Y,base,oddBit]
  have idx : C D (fun a => a.1 1) :=
    (C.input D).right.eq fun a => by simp [D,E,ctx,num,List.ofFn_succ,tupleT]
  have time : C D (fun a => a.1 0) :=
    (C.input D).left.eq fun a => by simp [D,E,ctx,num,List.ofFn_succ,tupleT]
  have run := boundedRun (E := D) (Z := Y) (w := fun a => a.2 j) (fun _ => rfl)
    (C.const D e) idx time
  apply ((run.map (Primrec.encode.comp (output_pr.comp unpackPR))).subst
    (E := E) id (C.input E) readD).eq
  intro a
  simp [Y,phiStage,(correspondence _ _ _ _).2]

variable {z : Base}

private theorem analytic {r} {P : Lightface.Relation 0 r} (h : Arithmetic z P) :
    Sigma11 z P := by
  refine ⟨_,arithSub (m := 0) (r := r+1) h Prod.fst (fun a => Fin.tail a.2)
    (C.input _) (combine (fun j => parts z 0 _ j.succ)),?_⟩
  intro a x
  simp

private theorem paired {A : Set Baire} (ha : Sigma11 z (reals A))
    (e : ℕ) (j k : Fin 2) :
    Sigma11 (m := 0) (r := 1) z (fun _ x => ∃ y : Baire, y ∈ A ∧
      computes e (base z ((Fin.cons y x : Reals 2) j)) ((Fin.cons y x : Reals 2) k)) := by
  have idx : C (ctx z 2 2) (fun a => a.1 1) :=
    (C.input _).right.eq fun a => by simp [ctx,num,List.ofFn_succ,tupleT]
  have run : Arithmetic (m := 2) (r := 2) z (fun a x =>
      phiStage e (base z (x j)) (a 1) (a 0) = some (x k (a 1))) := by
    apply testArith
    apply C.eq (eqTest (stage j e)
      (((parts z 2 2 k).atIndex idx).map (Primrec.encode.comp Primrec.option_some)))
    exact fun _ => truthEq Encodable.encode_injective.eq_iff
  have h : Sigma11 (m := 0) (r := 2) z (fun _ x => x 0 ∈ A) :=
    mapSigma ha (fun a _ => a) (fun _ x => one (x 0)) (C.input _)
      (combine (fun _ => parts z 0 2 0))
  apply sigmaEq (C05_01.projection z _
    (C05_01.finite z _ _ h (analytic (allArith (Arith.ex run)))).1)
  intro a x
  simp only [show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,Fin.cons_succ,
    Fin.cons_zero,computes,phi,mem_eval_iff,phiStage]

private def Good (z : Base) (e : ℕ) (x : Baire) : Prop :=
  ∀ c (h : c ∈ WO), computes e (base z x) (characteristic (name c)) →
    orderType c h ∈ recursiveTypes z

private theorem refineSet {P : Set Baire} (hp : P.Nonempty)
    (ha : Sigma11 z (reals P)) (e : ℕ) :
    ∃ Q : Set Baire, Q.Nonempty ∧ Q ⊆ P ∧ Sigma11 z (reals Q) ∧
      ∀ x ∈ Q, Good z e x := by
  have code (c) (hc : c ∈ WO) : characteristic (name c) ∈ wellOrders := by
    constructor
    · intro i
      simp [characteristic,Bool.toNat]
      split <;> decide
    · rw [show {i | characteristic (name c) i = 1} = name c by ext; simp [characteristic,bit]]
      exact (coding.2.2 c).mpr hc
  let A := {y | ∃ x ∈ P, computes e (base z x) y}
  by_cases sub : A ⊆ wellOrders
  · have image : Sigma11 z (reals A) := by
      apply sigmaEq (paired ha e 0 1)
      intro a x
      simp only [reals,A,Set.mem_ofPred_eq,show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,
        Fin.cons_succ,Fin.cons_zero]
    obtain ⟨γ,hγ,lt⟩ := C05_03.boundedness z A image sub
    refine ⟨P,hp,Set.Subset.rfl,ha,?_⟩
    intro x hx c hc he
    have b := lt _ ⟨x,hx,he⟩
    rw [show {i | characteristic (name c) i = 1} = name c by ext; simp [characteristic,bit],
      coding.1 c] at b
    exact (initialSegment z).1 γ hγ _ (b hc)
  obtain ⟨y,⟨x,hx,h⟩,hy⟩ := Set.not_subset.mp sub
  let Q := {u ∈ P | ∃ v ∈ wellOrdersᶜ, computes e (base z u) v}
  refine ⟨Q,⟨x,hx,y,hy,h⟩,fun _ hu => hu.1,?_,?_⟩
  · have neg : Sigma11 z (reals wellOrdersᶜ) := woPi z
    apply sigmaEq (C05_01.finite z _ _ ha (paired neg e 1 0)).1
    intro a u
    simp only [Q,reals,Set.mem_ofPred_eq,show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,
      Fin.cons_succ,Fin.cons_zero]
  · rintro u ⟨_,v,hv,g⟩ c hc he
    exact (hv (uniqueOutput he g ▸ code c hc)).elim

private theorem leftTypes (z : Base) (x : Baire) :
    recursiveTypes z ⊆ recursiveTypes (some (base z x)) := by
  rintro _ ⟨c,hc,⟨e,he⟩,rfl⟩
  refine ⟨c,hc,?_,rfl⟩
  let E : Env ℕ := ⟨fun _ => base z x,id⟩
  have read : C E.more (fun a => characteristic (oracle z) a.2) := by
    apply ((C.last E).map Primrec.nat_double).query.eq
    intro a
    simp [Env.more,E,base,characteristic,evenBit]
  exact ((C.const E e).simulate (Y := fun _ => oracle z) (v := characteristic (name c))
    (C.input E) read he).program

private theorem rightTypes (z : Base) (x : Baire) :
    recursiveTypes (some (graph x)) ⊆ recursiveTypes (some (base z x)) := by
  rintro _ ⟨c,hc,⟨e,he⟩,rfl⟩
  refine ⟨c,hc,?_,rfl⟩
  let E : Env ℕ := ⟨fun _ => base z x,id⟩
  have read : C E.more (fun a => characteristic (graph x) a.2) := by
    apply ((C.last E).map Primrec.nat_double_succ).query.eq
    intro a
    simp [Env.more,E,base,characteristic,oddBit]
  exact ((C.const E e).simulate (Y := fun _ => graph x) (v := characteristic (name c))
    (C.input E) read he).program

private def Agree (n : ℕ) (x y : Baire) := ∀ i < n, x i = y i

private theorem finiteAll {r} (P : ℕ → Lightface.Relation 0 r) (n : ℕ)
    (h : ∀ i < n, Sigma11 z (P i)) :
    Sigma11 (m := 0) (r := r) z (fun a x => ∀ i < n, P i a x) := by
  induction n with
  | zero => exact sigmaEq (constant z 0 r True) (by simp)
  | succ n ih =>
    apply sigmaEq (C05_01.finite z _ _ (ih fun i hi => h i (by omega))
      (h n (by omega))).1
    intro a x
    exact Nat.forall_lt_succ_right.symm

private theorem digits {r} (j : Fin r) (n : ℕ) (y : Baire) :
    Sigma11 (m := 0) (r := r) z (fun _ x => Agree n (x j) y) := by
  apply finiteAll (fun i _ x => x j i = y i) n
  intro i _
  exact analytic (testArith (eqTest ((parts z 0 r j).atIndex (C.const _ i))
    (C.const _ (y i))))

private abbrev TFamily := Trees 0 1
private def Path (T : TFamily) (x w : Baire) :=
  rows (Fin.cons w (one x) : Reals 2) ∈ body (T Fin.elim0)

private theorem restricted (T : TFamily) (ht : RecursiveFamily z T) (n : ℕ) (v : Baire) :
    Sigma11 z (reals {x | ∃ w, Path T x w ∧ Agree n w v}) := by
  obtain ⟨e,he⟩ := ht
  obtain ⟨k,_,p⟩ := path 0 1
  have test : RecursiveTest (m := 1) (r := 2) z
      (fun a x => SequenceTrees.initial (rows x) (a 0) ∈ (T (Fin.tail a)).val) :=
    ⟨k e,p z T e he⟩
  apply sigmaEq (C05_01.projection z _
    (C05_01.finite z _ _ (analytic (allArith (Arith.atom test))) (digits 0 n v)).1)
  intro a x
  have ax : a = Fin.elim0 := Subsingleton.elim _ _
  have xx : x = one (x 0) := funext fun i => congrArg x (Subsingleton.elim i 0)
  simp only [Fin.cons_zero,Fin.tail_cons,ax,reals,Set.mem_ofPred_eq]
  rw [xx]
  rfl

-- At depth n the first n presentations are active, with n digits fixed.
private structure Stage (z : Base) (A : Set Baire) (n : ℕ) where
  x : Baire
  mem : x ∈ A
  w : ℕ → Baire
  T : ℕ → TFamily
  recT : ∀ i < n, RecursiveFamily z (T i)
  branch : ∀ i < n, Path (T i) x (w i)
  cert : ∀ i < n, ∀ y v, Path (T i) y v → y ∈ A ∧ Good z i y

variable {A : Set Baire} {n : ℕ}

private def condition (s : Stage z A n) : Set Baire :=
  {y | y ∈ A ∧ Agree n y s.x ∧ ∀ i < n, ∃ v, Path (s.T i) y v ∧ Agree n v (s.w i)}

private theorem conditionSigma (s : Stage z A n) (ha : Sigma11 z (reals A)) :
    Sigma11 z (reals (condition s)) := by
  have h := finiteAll (fun i => reals {y | ∃ v, Path (s.T i) y v ∧ Agree n v (s.w i)})
    n (fun i hi => restricted _ (s.recT i hi) n _)
  exact (C05_01.finite z _ _ ha (C05_01.finite z _ _ (digits 0 n s.x) h).1).1

private def Extends (s : Stage z A n) (t : Stage z A (n+1)) :=
  Agree n t.x s.x ∧ ∀ i < n, t.T i = s.T i ∧ Agree n (t.w i) (s.w i)

private theorem advance (ha : Sigma11 z (reals A)) (s : Stage z A n) :
    ∃ t, Extends s t := by
  have ne : (condition s).Nonempty :=
    ⟨s.x,s.mem,fun _ _ => rfl,fun i hi => ⟨_,s.branch i hi,fun _ _ => rfl⟩⟩
  obtain ⟨Q,⟨y,hy⟩,sub,hq,good⟩ := refineSet ne (conditionSigma s ha) n
  obtain ⟨T,ht,eq⟩ := (trees z _).mp hq
  have iffQ (z : Baire) : z ∈ Q ↔ ∃ v, Path T z v := by
    change reals Q Fin.elim0 (one z) ↔ _
    rw [eq]
    rfl
  obtain ⟨v,hv⟩ := (iffQ y).mp hy
  obtain ⟨mem,agr,old⟩ := sub hy
  let w := fun i => if hi : i < n then (old i hi).choose else v
  let U := fun i => if i < n then s.T i else T
  refine ⟨⟨y,mem,w,U,?_,?_,?_⟩,agr,?_⟩
  · intro i hi
    by_cases p : i < n
    · simpa [U,p] using s.recT i p
    · simpa [U,p] using ht
  · intro i hi
    by_cases p : i < n
    · simpa [U,w,p] using (old i p).choose_spec.1
    · simpa [U,w,p] using hv
  · intro i hi z u hu
    by_cases p : i < n
    · exact s.cert i p z u (by simpa [U,p] using hu)
    · have hz := (iffQ z).mpr ⟨u,by simpa [U,p] using hu⟩
      exact ⟨(sub hz).1,by rw [show i = n by omega]; exact good z hz⟩
  · intro i hi
    change U i = s.T i ∧ Agree n (w i) (s.w i)
    simp only [U,w,ite_eq_left hi,dite_eq_left hi,true_and]
    exact (old i hi).choose_spec.2

private theorem stable {α : Type} (f : ℕ → α) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ m ≥ a, f (m+1) = f m) : f a = f b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ m hm ih => exact ih.trans (h m hm).symm

private theorem fuse (s : ∀ n, Stage z A n) (h : ∀ n, Extends (s n) (s (n+1))) :
    ∃ x ∈ A, ∀ e, Good z e x := by
  let x : Baire := fun k => (s (k+1)).x k
  have result (i : ℕ) : x ∈ A ∧ Good z i x := by
    let v : Baire := fun k => (s (i+k+1)).w i k
    apply (s (i+1)).cert i (by omega) x v
    intro l
    let m := i+l+1
    have treeEq : (s (i+1)).T i = (s m).T i :=
      stable (fun n => (s n).T i) (by omega) fun n hn => ((h n).2 i (by omega)).1
    have hx : Agree l x (s m).x := fun k hk =>
      stable (fun n => (s n).x k) (a := k+1) (b := m) (by omega)
        fun n hn => (h n).1 k hn
    have hv : Agree l v ((s m).w i) := fun k hk =>
      stable (fun n => (s n).w i k) (a := i+k+1) (b := m) (by omega)
        fun n hn => ((h n).2 i (by omega)).2 k (by omega)
    rw [treeEq]
    suffices eq : SequenceTrees.initial (rows (Fin.cons v (one x) : Reals 2)) l =
        SequenceTrees.initial (rows (Fin.cons ((s m).w i) (one (s m).x) : Reals 2)) l by
      rw [eq]
      exact (s m).branch i (by omega) l
    unfold SequenceTrees.initial
    apply congrArg List.ofFn
    funext k j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [rows,Fin.cons_zero] using hv k k.isLt
    · simpa only [rows,Fin.cons_succ,one] using hx k k.isLt
  exact ⟨x,(result 0).1,fun i => (result i).2⟩

private theorem witness (ha : Sigma11 z (reals A)) (hne : A.Nonempty) :
    ∃ x ∈ A, recursiveTypes (some (base z x)) ⊆ recursiveTypes z := by
  obtain ⟨y,hy⟩ := hne
  obtain ⟨T,_,_⟩ := (trees z _).mp ha
  let start : Stage z A 0 :=
    ⟨y,hy,fun _ => y,fun _ => T,fun _ h => by omega,fun _ h => by omega,fun _ h => by omega⟩
  let s : ∀ n, Stage z A n := Nat.rec (motive := Stage z A) start
    (fun _ t => (advance ha t).choose)
  obtain ⟨x,hx,h⟩ := fuse s (fun n => (advance ha (s n)).choose_spec)
  refine ⟨x,hx,?_⟩
  rintro _ ⟨c,hc,⟨e,he⟩,rfl⟩
  exact h e c hc he

theorem gandyBasisRelative : Expected.gandyBasisRelative := by
  intro z A hn ha
  obtain ⟨x,hx,sub⟩ := witness ha hn
  exact ⟨x,hx,congrArg sSup (Set.Subset.antisymm sub (leftTypes z x))⟩

theorem gandyBasis : Expected.gandyBasis := by
  intro A hn ha
  obtain ⟨x,hx,sub⟩ := witness ha hn
  refine ⟨x,hx,congrArg sSup (Set.Subset.antisymm ((rightTypes none x).trans sub) ?_)⟩
  rintro _ ⟨c,hc,⟨e,he⟩,rfl⟩
  refine ⟨c,hc,?_,rfl⟩
  let E : Env ℕ := ⟨fun _ => graph x,id⟩
  have empty : C E.more (fun a => characteristic ∅ a.2) := by
    simpa [characteristic,bit] using C.const E.more 0
  exact ((C.const E e).simulate (Y := fun _ => ∅) (v := characteristic (name c))
    (C.input E) empty he).program

end
end PC2D1.FND05.C05_07
