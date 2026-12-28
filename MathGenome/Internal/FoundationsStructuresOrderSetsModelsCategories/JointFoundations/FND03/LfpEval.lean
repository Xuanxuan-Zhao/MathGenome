import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.LfpEval
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Extensions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.EvalFO
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
namespace JointFoundations.FND03
open Control Specs.JointFoundations.FND03 FO
open scoped Classical
universe u v w

theorem lfpStages : lfpStages_type.{u,v,w} := by
  intro L M _ n m r k label a p φ U e F
  let _ :=  Fintype.ofEquiv (Fin n) label
  have hm : Monotone F := lfpUpdate_mono φ U e
  let S := fun i : ℕ => F^[i] ∅
  have step (i : ℕ) : S (i+1) = F (S i) := Function.iterate_succ_apply' .. 
  have mon : Monotone S := by
    apply monotone_nat_of_le_succ
    intro i
    induction i with
    | zero => exact Set.empty_subset _
    | succ i ih => exact (step i).le.trans ((hm ih).trans (step (i+1)).ge)
  refine ⟨mon,?_,?_⟩
  · change F (S (n^k)) = S (n^k)
    by_contra h
    have inc : ∀ i ≤ n^k, S i < S (i+1) := by
      intro i hi
      refine lt_of_le_of_ne (mon (Nat.le_succ i)) (fun eq => h ?_)
      rw [step] at eq
      generalize n^k = l at hi ⊢
      induction hi with
      | refl => exact eq.symm
      | step _ ih => rw [step,ih,ih]
    have card : ∀ i ≤ n^k+1, i ≤ (S i).toFinset.card := by
      intro i hi
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
          (Finset.card_lt_card (by simpa using inc i (by omega))))
    have hle := (card _ le_rfl).trans (Finset.card_le_univ _)
    simp [Fintype.card_congr label.symm] at hle
  · intro V hv
    change S (n^k) ≤ V
    generalize n^k = i
    induction i with
    | zero => exact Set.empty_subset _
    | succ i ih => rw [step]; exact (hm ih).trans (le_of_eq hv)

namespace LEval
variable {I J A B : Type} {n f g : I → ℕ} {t u : I → Tape A}

theorem counter (o : Origin t) (a : Addr n t f) :
    Can n (pair t (blank false)) (mark t f) (fun _ => true) := by
  have H := a.acc id t id (fun _ _ => rfl) o (Bound.const 0)
  simp only [id_eq,Nat.zero_add] at H
  rwa [show mark t (fun _ => 0) = pair t (blank false) by funext i j; simp [mark,pair,blank] ] at H

theorem same (o : Origin t) (a : Addr n t f) (b : Prefix t g) (bg : Bound n g) :
    Dec n t (fun i => f i = g i) := by
  obtain ⟨q,hq⟩ := b
  have h := (peek (o.mark f) bg (Prefix.mark ⟨q,hq⟩ f) Prod.snd).seq
    (clearMark o a.bound q) (fun x y => !(x || y))
  have H := hide false ((counter o a).seq h (fun _ y => y))
  unfold Dec
  convert H using 1
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [mark,hq]
  omega

def frame (t : I → Tape A) (f : I → ℕ) (U : I → ℕ → Tape Bool) (d : ℕ) (i : Points f) :=
  fun j => (((t i.1 j,U i.1 (i.2.val+d) j),decide (j < f i.1)),decide (j < i.2.val))

theorem loop (o : Origin t) (a : Addr n t f) (U : I → ℕ → Tape Bool)
    (body : Can (fun i : Points f => n i.1) (frame t f U 0) (frame t f U 1) (fun _ => true)) :
    Can n (pair t (fun i => U i 0)) (pair t (fun i => U i (f i))) (fun _ => true) := by
  let T := fun i l j => (((t i j,U i l j),decide (j < f i)),decide (j < l))
  have step : Can (fun i : Steps f => n i.1) (fun i => T i.1 i.2)
      (fun i => T i.1 (min (i.2.val+1) (f i.1))) (fun i => decide (i.2.val < f i.1)) := by
    let D := fun i : Steps f => i.1
    let l := fun i : Steps f => i.2.val
    have b : Bound (fun i => n (D i)) l := (a.bound.pull D).mono (fun i => Nat.le_of_lt_succ i.2.isLt)
    have orig (d : ℕ) := ((o.pull D).pair (fun i => U (D i) (l i+d))).mark (fun i => f (D i))
    have R := peek ((orig 0).mark l) b Prefix.top (fun x => x.1.2)
    refine Can.guard (b := fun i : Steps f => decide (l i < f (D i))) R ?_ ?_
    · let W := {i : Steps f // decide (l i < f (D i)) = true}
      let r : W → Points f := fun i => ⟨D i.val,⟨l i.val,of_decide_eq_true i.property⟩⟩
      have H := (body.pull r).seq ((inc (orig 1) b).pull (fun i : W => i.val)) (fun _ y => y)
      convert H using 1 <;> try rfl
      funext i
      rw [min_eq_left (show i.val.2.val+1 ≤ f i.val.1 from of_decide_eq_true i.property)]
      rfl
    · intro i hi
      have e : min (i.2.val+1) (f i.1) = i.2.val := by
        have hl := i.2.isLt
        simp [l,D] at hi
        omega
      rw [e]
      rfl
  have run := repeatUntil a.bound T step
  let v := pair t (fun i => U i 0)
  let z := pair t (fun i => U i (f i))
  have init := a.acc id v Prod.fst (fun _ _ => rfl) (o.pair _) (Bound.const 0)
  simp only [Nat.zero_add,id_eq] at init
  have zero (x : I → Tape (A × Bool)) : mark x (fun _ => 0) = pair x (blank false) := by
    funext i j; simp [mark,pair,blank]
  rw [zero] at init
  have H := run.seq (clearMark ((o.pair (fun i => U i (f i))).mark f) a.bound (fun _ => true)) (fun _ y => y)
  have H' : Can n (mark v f) (mark z f) (fun _ => true) := hide false H
  exact hide false ((init.seq H' (fun _ y => y)).seq
    (clearMark (o.pair _) a.bound (fun _ => true)) (fun _ y => y))

structure View (t : I → Tape A) (r : J → I) (T : J → Tape B) : Prop where
  proj : ∃ q : B → A, ∀ i j, q (T i j) = t (r i) j

theorem View.pref {r : J → I} {T : J → Tape B} (v : View t r T) (h : Prefix t f) :
    Prefix T (fun i => f (r i)) := by
  obtain ⟨q,H⟩ := v.proj
  obtain ⟨p,P⟩ := h
  exact ⟨p ∘ q,fun i j => by simp [H,P]⟩

theorem View.access {r : J → I} {T : J → Tape B} {w : I → Word}
    (v : View t r T) (h : Access n t w) : Access (fun i => n (r i)) T (fun i => w (r i)) := by
  obtain ⟨q,H⟩ := v.proj
  obtain ⟨p,P⟩ := h.origin
  obtain ⟨b,E⟩ := h.input
  exact ⟨⟨p ∘ q,fun i j => by simp [H,P]⟩,v.pref h.size,b ∘ q,fun i j => by simp [H,E]⟩

theorem View.comp {r : J → I} {T : J → Tape B} {K C : Type} {s : K → J} {V : K → Tape C}
    (v : View t r T) (u : View T s V) : View t (fun i => r (s i)) V := by
  obtain ⟨p,P⟩ := v.proj
  obtain ⟨q,Q⟩ := u.proj
  exact ⟨p ∘ q,fun i j => by simp [P,Q]⟩
variable {w : I → Word} {k m r d : ℕ}
theorem tuples (h : Access n t w) (P : ∀ i, (Fin k → Fin (n i)) → Prop)
    (body : ∀ ⦃J B : Type⦄ (r : J → I) (T : J → Tape B), View t r T →
      ∀ x : ∀ i, Fin k → Fin (n (r i)), (∀ j, Prefix T (fun i => (x i j).val)) →
      Dec (fun i => n (r i)) T (fun i => P (r i) (x i))) :
    Dec n t (fun i => ∀ x, P i x) := by
  induction k generalizing I A with
  | zero =>
    apply (body id t ⟨id,fun _ _ => rfl⟩ (fun _ => Fin.elim0) (fun i => Fin.elim0 i)).congr
    intro i
    exact ⟨fun e x => Subsingleton.elim (Fin.elim0 : Fin 0 → Fin (n i)) x ▸ e,fun e => e _⟩
  | succ k ih =>
    let Q := fun (i : Points n) (x : Fin k → Fin (n i.1)) => P i.1 (Fin.cons i.2 x)
    have H : Dec (fun i : Points n => n i.1) (extend t n) (fun i => ∀ x, Q i x) := by
      apply ih h.next Q
      intro J B r T v x hx
      have proj : View t Sigma.fst (extend t n) := ⟨Prod.fst,fun _ _ => rfl⟩
      apply body _ T (proj.comp v) (fun i => Fin.cons (r i).2 (x i))
      intro j
      cases j using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact v.pref Prefix.top
      | succ j => simp only [Fin.cons_succ]; exact hx j
    apply (allDec h.origin h.size _ H).congr
    exact fun i => ⟨fun e x => by simpa [Q] using e (x 0) (Fin.tail x),fun e _ _ => e _⟩

theorem neg {P : I → Prop} (h : Dec n t P) : Dec n t (fun i => ¬ P i) := by
  unfold Dec at *
  simpa using h.map Bool.not

noncomputable def cells {N : ℕ} (S : Set (Fin k → Fin N)) (j : ℕ) :=
  decide (j < N^k ∧ ∀ x, index x = j → x ∈ S)

theorem cellsAt {N : ℕ} (S : Set (Fin k → Fin N)) (x : Fin k → Fin N) :
    cells S (index x) = true ↔ x ∈ S := by
  have lt := (List.getElem?_eq_some_iff.mp (rowAt x)).choose
  rw [rowsLen] at lt
  simp only [cells,decide_eq_true_eq,lt,true_and]
  refine ⟨fun h => h x rfl,fun h y e => ?_⟩
  have a := rowAt y
  rw [e,rowAt] at a
  exact Option.some.inj a ▸ h

theorem fill (h : Access n t w) (S : ∀ i, Set (Fin k → Fin (n i)))
    (body : ∀ ⦃J B : Type⦄ (r : J → I) (T : J → Tape B), View t r T →
      ∀ x : ∀ i, Fin k → Fin (n (r i)), (∀ j, Prefix T (fun i => (x i j).val)) →
      Dec (fun i => n (r i)) T (fun i => x i ∈ S (r i))) :
    Can n (pair t (blank false)) (pair t (fun i => cells (S i))) (fun _ => true) := by
  let f := fun i => n i ^ k
  let U := fun i l j => decide (j < l) && cells (S i) j
  have a := powerAddr h.size k
  have aux : Can n (pair t (fun i => U i 0)) (pair t (fun i => U i (f i))) (fun _ => true) := by
    apply loop h.origin a U
    let D : Points f → I := Sigma.fst
    let l := fun i : Points f => i.2.val
    let T := frame t f U 0
    have v : View t D T := ⟨fun x => x.1.1.1,fun _ _ => rfl⟩
    have v' : View t D (frame t f U 1) := ⟨fun x => x.1.1.1,fun _ _ => rfl⟩
    have b : Bound (fun i => n (D i)) l := (a.bound.pull D).mono (fun i => i.2.isLt.le)
    have p : Prefix T l := ⟨Prod.snd,fun _ _ => rfl⟩
    have R : Dec (fun i => n (D i)) T (fun i => ∀ x, index x = l i → x ∈ S (D i)) := by
      apply tuples (v.access h)
      intro J B r V u x hx
      have H := (v.comp u).access h
      exact (same H.origin (indexAddr H.size x hx) (u.pref p) (b.pull r)).imp
        (body _ _ (v.comp u) x hx)
    have E : (fun i => decide (∀ x, index x = l i → x ∈ S (D i))) =
        (fun i => cells (S (D i)) (l i)) := by
      funext i
      simp [cells,show l i < n (D i)^k from i.2.isLt]
    unfold Dec at R
    have R : Can (fun i => n (D i)) T T (fun i => cells (S (D i)) (l i)) := by
      convert R using 1
      rw [← E]
      funext i; apply Bool.eq_iff_iff.mpr; simp
    apply Can.map (op := fun _ => true) (b := fun i => cells (S (D i)) (l i))
    apply R.guard
    · let W := {i : Points f // cells (S (D i)) (l i) = true}
      refine sweep (b.pull (fun i : W => i.val)) ((v'.access h).origin.pull _) Prod.snd id
        (fun x => (((x.1.1.1,true),x.1.2),x.2)) (fun _ => true) (by intros; rfl) ?_
      intro i j
      have e : cells (S i.val.1) i.val.2.val = true := i.property
      simp only [T,frame,U,id,l,Nat.add_zero]
      by_cases eq : j = i.val.2.val
      · subst j; simp [e]
      · rw [show decide (j < i.val.2.val+1) = decide (j < i.val.2.val) by simp; omega]
        split_ifs <;> rfl
    · intro i hi
      funext j
      simp only [T,frame,U,Nat.add_zero]
      by_cases e : j = i.2.val
      · subst j; simp [show cells (S i.1) i.2.val = false from hi]; exact i.2.isLt
      · rw [show decide (j < i.2.val+1) = decide (j < i.2.val) by simp; omega]
  have endEq : (fun i => U i (f i)) = (fun i => cells (S i)) := by
    funext i j
    by_cases e : j < n i^k <;> simp [U,f,cells,e]
  rw [endEq,show (fun i => U i 0) = blank false by funext i j; simp [U,blank] ] at aux
  exact aux
def Readable (n : I → ℕ) (t : I → Tape A) (S : ∀ i, Set (Fin k → Fin (n i))) :=
  ∀ ⦃J B : Type⦄ (r : J → I) (T : J → Tape B), View t r T →
    ∀ x : ∀ i, Fin k → Fin (n (r i)), (∀ j, Prefix T (fun i => (x i j).val)) →
    Dec (fun i => n (r i)) T (fun i => x i ∈ S (r i))

theorem Readable.pull {S : ∀ i, Set (Fin k → Fin (n i))} (H : Readable n t S)
    {r : J → I} {T : J → Tape B} (v : View t r T) :
    Readable (fun i => n (r i)) T (fun i => S (r i)) :=
  by intro K C s V u; exact H (fun i => r (s i)) V (v.comp u)

theorem stored (h : Access n t w) (S : ∀ i, Set (Fin k → Fin (n i))) (p : A → Bool)
    (hp : ∀ i j, p (t i j) = cells (S i) j) : Readable n t S := by
  intro J B r T v x hx
  have a := v.access h
  obtain ⟨q,H⟩ := v.proj
  have R := (indexAddr a.size x hx).read a.origin (p ∘ q)
  unfold Dec
  convert R using 1
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [H,hp,cellsAt]

theorem iterate (h : Access n t w)
    (F : ∀ i, Set (Fin k → Fin (n i)) → Set (Fin k → Fin (n i)))
    (body : ∀ ⦃J B : Type⦄ (r : J → I) (T : J → Tape B), View t r T →
      ∀ S : ∀ i, Set (Fin k → Fin (n (r i))), Readable (fun i => n (r i)) T S →
        Readable (fun i => n (r i)) T (fun i => F (r i) (S i))) :
    Readable n t (fun i => (F i)^[n i^k] ∅) := by
  intro J B r V v x hx
  have H := v.access h
  let N := fun i => n (r i)
  let f := fun i => N i^k
  let S := fun i (l : ℕ) => (F (r i))^[l] ∅
  let U := fun i l => cells (S i l)
  have a := powerAddr H.size k
  have build : Can N (pair V (fun i => U i 0)) (pair V (fun i => U i (f i))) (fun _ => true) := by
    apply loop H.origin a U
    let D : Points f → J := Sigma.fst
    let l := fun i : Points f => i.2.val
    let T := frame V f U 0
    have proj : View V D T := ⟨fun y => y.1.1.1,fun _ _ => rfl⟩
    have proj' : View V D (frame V f U 1) := ⟨fun y => y.1.1.1,fun _ _ => rfl⟩
    have old := stored (proj.access H) (fun i => S (D i) (l i)) (fun y => y.1.1.2) (fun _ _ => rfl)
    have new := body _ _ (v.comp proj) _ old
    have E : (fun i => F (r (D i)) (S (D i) (l i))) = (fun i => S (D i) (l i+1)) :=
      funext fun i => (Function.iterate_succ_apply' ..).symm
    rw [E] at new
    have write := fill (proj.access H) (fun i => S (D i) (l i+1)) new
    apply hide false
    apply write.seq (op := fun _ y => y) (c := fun _ => true)
    refine sweep (a.bound.pull D) ((proj'.access H).origin.pair _) (fun y => y.1.1.2)
      (fun y => ((((y.1.1.1.1,y.2),y.1.1.2),y.1.2),false)) id (fun _ => true)
      (by intros; rfl) ?_
    intro i j
    simp only [pair,blank,T,frame,U,id,D,l,Nat.add_zero]
    split
    · rfl
    · next hj =>
      have b : ¬ j < n (r i.1)^k := hj
      simp [cells,b]
  have zero : (fun i => U i 0) = blank false := by
    funext i j
    simp only [U,S,Function.iterate_zero_apply,blank]
    apply Bool.eq_false_iff.mpr
    intro e
    -- Every in-range index occurs in the row enumeration.
    simp only [cells,decide_eq_true_eq] at e
    have e' := e
    have onto : Function.Surjective (fun x : Fin k → Fin (N i) =>
        (⟨index x,by have b := (List.getElem?_eq_some_iff.mp (rowAt x)).choose; rwa [rowsLen] at b⟩ : Fin (N i^k))) := by
      apply (Fintype.bijective_iff_injective_and_card _).mpr _ |>.2
      constructor
      · intro x y he
        have E := congrArg Fin.val he
        change index x = index y at E
        have eq := rowAt x
        rw [E,rowAt] at eq
        exact (Option.some.inj eq).symm
      · simp
    obtain ⟨x,hx'⟩ := onto ⟨j,e'.1⟩
    exact e'.2 x (congrArg Fin.val hx')
  rw [zero] at build
  let W := pair V (fun i => U i (f i))
  have q : View V id W := ⟨Prod.fst,fun _ _ => rfl⟩
  have read := stored (q.access H) (fun i => S i (f i)) Prod.snd (fun _ _ => rfl)
  have R := read id W ⟨id,fun _ _ => rfl⟩ x (fun j => q.pref (hx j))
  have clean : Can N W (pair V (blank false)) (fun _ => true) := by
    apply hide false
    apply (counter (q.access H).origin (powerAddr (q.access H).size k)).seq
      (op := fun _ y => y) (c := fun _ => true)
    refine sweep a.bound ((H.origin.pair _).pair _) Prod.snd (fun y => ((y.1.1,false),false))
      id (fun _ => true) (by intros; rfl) ?_
    intro i j
    simp only [mark,pair,blank,W,id,U]
    split
    · rfl
    · next hj => simp [cells,f,N,hj]
  exact hide false ((build.seq R (fun _ y => y)).seq clean (fun y _ => y))
variable {L : Language.{u,v}} {a : Fin r → ℕ} {p : Fin r → Bool}

theorem fixEq {M : Type w} [L.Structure M] {N : ℕ} (label : Fin N ≃ M)
    (φ : LfpFormula L (Fin.cons k a) (Fin.cons true p) (k+m))
    (U : Tables M a) (e : Fin m → M) (z : Fin k → Fin m) :
    lfpSat_value (.fix φ z) U e ↔ e ∘ z ∈ (lfpUpdate_value φ U e)^[N^k] ∅ := by
  obtain ⟨S,hs,H⟩ := lfpSat_fix φ U e
  rw [H,hs.unique (lfpStages label φ U e).2]

variable [L.IsRelational] (s : OrderOf L d)
def sat (φ : LfpFormula L a p m) (N : ℕ) (w : Word)
    (U : Tables (Fin N) a) (e : Fin m → Fin N) :=
  letI := model s w N
  lfpSat_value φ U e

theorem formula (φ : LfpFormula L a p m) (h : Access n t w)
    (U : ∀ i, Tables (Fin (n i)) a) (e : ∀ i, Fin m → Fin (n i))
    (hu : ∀ j, Readable n t (fun i => U i j))
    (he : ∀ j, Prefix t (fun i => (e i j).val)) :
    Dec n t (fun i => sat s φ (n i) (w i) (U i) (e i)) := by
  induction φ generalizing I A with
  | bot =>
    unfold Dec
    convert test (n := n) (t := t) (fun _ => false) using 1
    funext i; apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]; simp [sat,lfpSat_value]
  | equal x y => exact eqDec h.origin (fun i => e i x) (fun i => e i y) (he x) (he y)
  | input R z =>
    apply h.read (f := fun i => loc s (n i) R (e i ∘ z))
    exact (startAddr s h.size _).add (indexAddr h.size (fun i => e i ∘ z) (fun j => he (z j)))
  | read j _ z => exact hu j id t ⟨id,fun _ _ => rfl⟩ (fun i => e i ∘ z) (fun l => he (z l))
  | neg φ ih => exact neg (ih h U e hu he)
  | conj φ ψ ih jh =>
    have H := Can.seq (ih h U e hu he) (jh h U e hu he) (· && ·)
    unfold Dec
    convert H using 1
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    rfl
  | all φ ih =>
    have v : View t Sigma.fst (extend t n) := ⟨Prod.fst,fun _ _ => rfl⟩
    apply allDec h.origin h.size (fun i => sat s φ (n i.1) (w i.1) (U i.1) (Fin.cons i.2 (e i.1)))
    apply ih h.next (fun i => U i.1) (fun i => Fin.cons i.2 (e i.1)) (fun j => (hu j).pull v)
    intro j
    cases j using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact Prefix.top
    | succ j => simp only [Fin.cons_succ]; exact v.pref (he j)
  | @fix r a p m k φ z ih =>
    let F := fun i => @lfpUpdate_value L (Fin (n i)) (model s (w i) (n i)) r m k a p φ (U i) (e i)
    have H : Readable n t (fun i => (F i)^[n i^k] ∅) := by
      apply iterate h F
      intro J B r T v S hs K C q V u x hx
      let y := fun i => r (q i)
      apply ih ((v.comp u).access h) (fun i => pushTable (S (q i)) (U (y i)))
        (fun i => Fin.append (x i) (e (y i)))
      · intro j
        cases j using Fin.cases with
        | zero => exact hs.pull u
        | succ j => exact (hu j).pull (v.comp u)
      · intro j
        cases j using Fin.addCases with
        | left j => simp only [Fin.append_left]; exact hx j
        | right j => simp only [Fin.append_right]; exact (v.comp u).pref (he j)
    apply (H id t ⟨id,fun _ _ => rfl⟩ (fun i => e i ∘ z) (fun j => he (z j))).congr
    intro i
    let _ := model s (w i) (n i)
    exact (fixEq (Equiv.refl _) φ (U i) (e i) z).symm
section
variable {N : ℕ} {M : Type w} [L.Structure M] (label : Fin N ≃ M)
omit [L.IsRelational] in
theorem transport [L.Structure (Fin N)]
    (rel : ∀ {k} (R : L.Relations k) (x : Fin k → Fin N), RelMap R x ↔ RelMap R (label ∘ x))
    (φ : LfpFormula L a p m) (U : Tables (Fin N) a) (V : Tables M a)
    (hu : ∀ j x, x ∈ U j ↔ label ∘ x ∈ V j) (e : Fin m → Fin N) :
    lfpSat_value φ U e ↔ lfpSat_value φ V (label ∘ e) := by
  induction φ with
  | bot => rfl
  | equal x y => exact (label.injective.eq_iff).symm
  | input R z => exact rel R _
  | read j _ z => exact hu j _
  | neg φ ih => exact not_congr (ih U V hu e)
  | conj φ ψ ih jh => exact and_congr (ih U V hu e) (jh U V hu e)
  | all φ ih =>
    rw [lfpSat_value,lfpSat_value,label.surjective.forall (p := fun x => lfpSat_value φ V (Fin.cons x (label ∘ e)))]
    apply forall_congr'
    intro x
    rw [ih U V hu]
    have E : label ∘ Fin.cons x e = Fin.cons (label x) (label ∘ e) := by
      funext j; cases j using Fin.cases <;> simp
    rw [E]
  | @fix r a p m k φ z ih =>
    rw [fixEq (Equiv.refl _),fixEq label]
    let F := lfpUpdate_value φ U e
    let G := lfpUpdate_value φ V (label ∘ e)
    suffices ∀ l : ℕ, ∀ x, x ∈ F^[l] ∅ ↔ label ∘ x ∈ G^[l] ∅ from this _ _
    intro l
    induction l with
    | zero => intro; rfl
    | succ l hl =>
      intro x
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      have E : label ∘ Fin.append x e = Fin.append (label ∘ x) (label ∘ e) := by
        funext j; cases j using Fin.addCases <;> simp
      have R := ih (pushTable (F^[l] ∅) U) (pushTable (G^[l] ∅) V) (by
        intro j
        cases j using Fin.cases with
        | zero => exact hl
        | succ j => exact hu j) (Fin.append x e)
      rw [E] at R
      exact R
end

def offset (m N : ℕ) (a : Fin r → ℕ) (j : Fin r) :=
  slot s N m 0 + (((List.finRange r).take j.val).map fun l => N^(a l)).sum

def decode (m N : ℕ) (a : Fin r → ℕ) (w : Word) : Tables (Fin N) a :=
  fun j => {x | bit w (offset s m N a j + index x) = true}

def result (φ : LfpFormula L a p m) (N : ℕ) (w : Word) :=
  ∀ e : Fin m → Fin N, (∀ j, bit w (slot s N j.val (e j).val) = true) →
    sat s φ N w (decode s m N a w) e

theorem constAddr (c : ℕ) : Addr n t (fun _ => c) := by
  induction c with
  | zero => exact .zero
  | succ _ ih => exact ih.add .one

theorem decideResult (φ : LfpFormula L a p m) (h : Access n t w) :
    Dec n t (fun i => result s φ (n i) (w i)) := by
  apply tuples h
  intro J B q T v e he
  have H := v.access h
  apply Dec.imp
  · apply Dec.finAll
    intro j
    apply H.read
    exact ((startAddr s H.size _).add (.mul H.size .self (constAddr j.val))).add
      (.ofPrefix (he j) (.mono .self (fun i => (e i j).isLt.le)))
  · apply formula s φ H (fun i => decode s m (n (q i)) a (w (q i))) e _ he
    intro j K C u V z x hx
    have A := z.access H
    apply A.read (f := fun i => offset s m (n (q (u i))) a j + index (x i))
    refine Addr.add ?_ (indexAddr A.size x hx)
    unfold offset slot
    refine Addr.add (((startAddr s A.size _).add (.mul A.size .self (constAddr m))).add .zero) ?_
    generalize (List.finRange r).take j.val = l
    induction l with
    | nil => exact .zero
    | cons i l ih => simpa using (powerAddr A.size (a i)).add ih
section
variable [Finite (Σ k, L.Relations k)] {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
  {N : ℕ} (label : Fin N ≃ M) (e : Fin m → M) (U : Tables M a)

noncomputable def extra (j : Fin r) : Word :=
  (tableRows N (a j)).map fun x => decide (label ∘ x ∈ U j)

noncomputable def input := code s label e ++ (List.finRange r).flatMap (extra label U)

theorem len : (code s label e).length = slot s N m 0 := by
  rw [codeEq,List.length_append,List.length_append,lenTables,uniformLength _ (m := N)
    (by intro; simp [names]),List.length_finRange]
  simp [slot,start,fieldBits,Nat.add_assoc,Nat.mul_comm]

theorem relInput (R : L.Relations k) (x : Fin k → Fin N) :
    bit (input s label e U) (loc s N R x) = true ↔ RelMap R (label ∘ x) := by
  rw [← atRel s label e R x]
  unfold bit input
  rw [List.getElem?_append_left]
  suffices ∀ z : Σ k, L.Relations k, ∀ y : Fin z.1 → Fin N,
      loc s N z.2 y < (code s label e).length from this ⟨_,R⟩ x
  intro z
  obtain ⟨j,rfl⟩ := s.surjective z
  intro y
  have H := block (tables s label) j (j := index y)
    (x := decide (RelMap (s j).2 (label ∘ y)))
    (by simp only [tables,List.getElem?_map,rowAt,Option.map_some])
  have lt := (List.getElem?_eq_some_iff.mp H).choose
  rw [lenTables,lenTables] at lt
  unfold loc
  rw [s.symm_apply_apply,len]
  unfold slot start
  omega

theorem nameInput (j : Fin m) (i : Fin N) :
    bit (input s label e U) (slot s N j.val i.val) = true ↔ i = label.symm (e j) := by
  rw [← atName s label e j i]
  unfold bit input
  rw [List.getElem?_append_left]
  rw [len]
  unfold slot
  have b := Nat.mul_le_mul_left N j.isLt
  rw [Nat.mul_succ] at b
  omega

theorem decoded (j : Fin r) (x : Fin (a j) → Fin N) :
    x ∈ decode s m N a (input s label e U) j ↔ label ∘ x ∈ U j := by
  have H := block (extra label U) j (j := index x)
    (x := decide (label ∘ x ∈ U j))
    (by simp only [extra,List.getElem?_map,rowAt,Option.map_some])
  rw [List.length_flatMap] at H
  simp only [extra,List.length_map,rowsLen] at H
  change bit _ (offset s m N a j + index x) = true ↔ _
  unfold bit offset input
  rw [Nat.add_assoc,List.getElem?_append_right (by rw [len]; omega),len,Nat.add_sub_cancel_left]
  rw [H]
  exact decide_eq_true_eq.to_iff

theorem correct (φ : LfpFormula L a p m) :
    result s φ N (input s label e U) ↔ lfpSat_value φ U e := by
  let _ := model s (input s label e U) N
  have H := transport label (L := L) (rel := fun R x => relInput s label e U R x)
    φ _ U (decoded s label e U) (label.symm ∘ e)
  rw [show label ∘ (label.symm ∘ e) = e from funext fun i => label.apply_symm_apply _] at H
  constructor
  · intro h
    exact H.mp (h _ (fun j => (nameInput s label e U j _).mpr rfl))
  · intro h x hx
    rw [show x = label.symm ∘ e from funext fun j => (nameInput s label e U j _).mp (hx j)]
    exact H.mpr h
end
theorem compileDecision (P : Word → Prop) (h : Dec size readyTape P) :
    ∃ T : Machine, deterministic T ∧ polyTime T ∧
      ∃ c b : ℕ, ∀ w, (accepts T w ↔ P w) ∧
        ∀ r, branch T w r → ∃ t ≤ c * (size w + 1)^b, halting T (r t) := by
  obtain ⟨A,hA,x,S,hS,F,z,f,hf,run⟩ := setup.seq h (fun _ y => y)
  obtain ⟨T,det,out,_⟩ := compileControl F z (fun a => (init a,x))
  obtain ⟨c,b,bound⟩ := (polyOps.2.2 _ _ hf (polyOps.1 1)).1
  have runs (w : Word) : ∃ t ≤ c * (size w + 1)^b, ∀ r, branch T w r →
      halting T (r t) ∧ ((r t).state = 0 ↔ P w) := by
    obtain ⟨l,hl,y,R,E⟩ := run w
    refine ⟨l+1,(Nat.add_le_add_right hl 1).trans (bound _),fun r hr => ?_⟩
    have ans := out w l (decide (P w)) ⟨y,0,_,R,E⟩ r hr
    unfold halting halting_value
    rw [ans]
    by_cases e : P w
    · simp [e]
    · have ne : (1 : State T.q) ≠ 0 := by intro H; have := congrArg Fin.val H; simp at this
      simp [e,ne]
  refine ⟨T,det,⟨c,b,?_⟩,c,b,?_⟩
  · intro w r hr
    obtain ⟨t,ht,H⟩ := runs w
    exact ⟨t,ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (size_le w)) b)),
      (H r hr).1⟩
  · intro w
    obtain ⟨t,ht,H⟩ := runs w
    refine ⟨⟨?_,?_⟩,fun r hr => ⟨t,ht,(H r hr).1⟩⟩
    · rintro ⟨r,hr,l,hl⟩
      apply (H r hr).2.mp
      rw [← later T hr (H r hr).1 (le_max_left t l),
          later T hr (n := l) (Or.inl hl) (le_max_right t l)]
      exact hl
    · intro e
      obtain ⟨r,hr⟩ := branch_exists T w
      exact ⟨r,hr,t,(H r hr).2.mpr e⟩
end LEval

theorem evalLfp : evalLfp_type.{u,v,w} := by
  intro L _ _ d m r s a p φ
  have o : Origin base := ⟨Prod.snd,fun _ _ => rfl⟩
  have h : Access size readyTape id :=
    ⟨o.mark size,Prefix.top,fun x => x.1.1.getD false,fun _ _ => rfl⟩
  obtain ⟨T,det,time,c,b,H⟩ := LEval.compileDecision _ (LEval.decideResult s φ h)
  refine ⟨T,det,time,c,b,?_⟩
  intro M _ _ _ n label e U
  have E : size (LEval.input s label e U) = n := by
    rw [LEval.input,codeEq,List.append_assoc,size_header]
  have R := H (LEval.input s label e U)
  simp only [id_eq,E,LEval.correct] at R
  exact R

end JointFoundations.FND03
