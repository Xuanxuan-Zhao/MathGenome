import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.EffectiveSyntax
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Monadic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PC2D1.FND05.Monadic
open Finset EffectiveSyntax
universe u v
variable {k d : ℕ} {M : Type u} {N : Type v} {C : M → Color k} {D : N → Color k}
  {V : Finset ℕ} {e : Bool} {s : ℕ → M} {t : ℕ → N}

def Rich (d : ℕ) (C : M → Color k) (D : N → Color k) : Prop :=
  ∀ c (A : Finset M), A.card ≤ d → (∀ a ∈ A, C a = c) →
    ∃ B : Finset N, A.card ≤ B.card ∧ ∀ b ∈ B, D b = c

def Match (e : Bool) (V : Finset ℕ) (C : M → Color k) (D : N → Color k)
    (s : ℕ → M) (t : ℕ → N) : Prop :=
  (∀ i ∈ V, C (s i) = D (t i)) ∧
  (e = true → ∀ i ∈ V, ∀ j ∈ V, s i = s j ↔ t i = t j)

theorem Match.symm (h : Match e V C D s t) : Match e V D C t s :=
  ⟨fun i hi => (h.1 i hi).symm, fun he i hi j hj => (h.2 he i hi j hj).symm⟩

private theorem fresh (H : Rich d C D) (h : Match true V C D s t)
    (x : ℕ) (hx : x ∈ V) (hd : V.card ≤ d) (a : M)
    (ha : ∀ i ∈ V.erase x, s i ≠ a) :
    ∃ b, C a = D b ∧ ∀ i ∈ V.erase x, t i ≠ b := by
  classical
  let I := (V.erase x).filter (fun i => C (s i) = C a)
  have sub : I ⊆ V := fun i hi => mem_of_mem_erase (mem_filter.mp hi).1
  have lt : I.card < d :=
    lt_of_le_of_lt (card_filter_le _ _) ((card_erase_lt_of_mem hx).trans_le hd)
  have newA : a ∉ I.image s := by
    intro hm
    obtain ⟨i,hi,eq⟩ := mem_image.mp hm
    exact ha i (mem_filter.mp hi).1 eq
  obtain ⟨B,hB,col⟩ := H (C a) (insert a (I.image s))
    (by rw [card_insert_of_notMem newA]; exact Nat.succ_le_of_lt (card_image_le.trans_lt lt))
    (by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · rfl
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hi).2)
  rw [card_insert_of_notMem newA] at hB
  have le : (I.image t).card ≤ (I.image s).card := by
    have pick : ∀ m ∈ I.image s, ∃ i ∈ I, s i = m := fun _ hm => mem_image.mp hm
    choose g hg using pick
    let r (m : M) := if hm : m ∈ I.image s then t (g m hm) else t 0
    apply card_le_card_of_surjOn r
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    have hm := mem_image_of_mem s hi
    refine ⟨s i,hm,?_⟩
    simp only [r, dite_eq_left hm]
    exact (h.2 rfl _ (sub (hg _ hm).1) i (sub hi)).mp (hg _ hm).2
  have ex : ¬ B ⊆ I.image t := fun hs => (Nat.not_succ_le_self _) (hB.trans ((card_le_card hs).trans le))
  obtain ⟨b,hb,out⟩ := not_subset.mp ex
  refine ⟨b,(col b hb).symm,fun i hi eq => out ?_⟩
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi, by rw [h.1 i (mem_of_mem_erase hi), eq, col b hb]⟩,eq⟩

theorem extend (H : Rich d C D) (h : Match e V C D s t)
    (x : ℕ) (hx : x ∈ V) (hd : 1 ≤ d) (he : e = true → V.card ≤ d) (a : M) :
    ∃ b, Match e V C D (Function.update s x a) (Function.update t x b) := by
  have aux : ∃ b, C a = D b ∧ (e = true → ∀ i ∈ V.erase x, s i = a ↔ t i = b) := by
    by_cases eq : e = true
    · subst e
      by_cases used : ∃ i ∈ V.erase x, s i = a
      · obtain ⟨i,hi,rfl⟩ := used
        exact ⟨t i,h.1 i (mem_of_mem_erase hi),fun _ j hj =>
          h.2 rfl j (mem_of_mem_erase hj) i (mem_of_mem_erase hi)⟩
      push Not at used
      obtain ⟨b,hb,hnew⟩ := fresh H h x hx (he rfl) a used
      exact ⟨b,hb,fun _ i hi => iff_of_false (used i hi) (hnew i hi)⟩
    · obtain ⟨B,le,col⟩ := H (C a) {a} (by simpa) (by simp)
      obtain ⟨b,hb⟩ := card_pos.mp (by simpa using le : 0 < B.card)
      exact ⟨b,(col b hb).symm,fun he' => (eq he').elim⟩
  obtain ⟨b,hb,hp⟩ := aux
  refine ⟨b,?_,?_⟩
  · intro i hi
    by_cases ei : i = x
    · subst i; simpa
    simp [ei,h.1 i hi]
  · intro hE i hi j hj
    by_cases ei : i = x <;> by_cases ej : j = x
    · simp [ei,ej]
    · simpa [ei,ej,eq_comm] using hp hE j (mem_erase.mpr ⟨ej,hj⟩)
    · simpa [ei,ej] using hp hE i (mem_erase.mpr ⟨ei,hi⟩)
    · simpa [ei,ej] using h.2 hE i hi j hj

theorem transfer (H : Rich d C D) (G : Rich d D C)
    (hd : 1 ≤ d) (he : e = true → V.card ≤ d)
    (p : Form k) (ok : allowed e p = true) (sub : names p ⊆ V)
    (h : Match e V C D s t) : Holds C s p ↔ Holds D t p := by
  induction p generalizing s t with
  | bot => rfl
  | atom i x =>
    simp only [Holds, h.1 x (sub (by simp [names]))]
  | eq x y => exact h.2 ok x (sub (by simp [names])) y (sub (by simp [names]))
  | imp p q ip iq =>
    simp only [allowed, Bool.and_eq_true] at ok
    exact imp_congr (ip ok.1 (subset_union_left.trans sub) h)
      (iq ok.2 (subset_union_right.trans sub) h)
  | all x p ih =>
    have hx := sub (show x ∈ names (.all x p) by simp [names])
    have hp : names p ⊆ V := (subset_insert _ _).trans sub
    constructor
    · intro hs b
      obtain ⟨a,ha⟩ := extend G h.symm x hx hd he b
      exact (ih ok hp ha.symm).mp (hs a)
    · intro ht a
      obtain ⟨b,hb⟩ := extend H h x hx hd he a
      exact (ih ok hp hb).mpr (ht b)

private theorem representatives (C : M → Color k) (d : ℕ) (c : Color k) :
    ∃ A : Finset M, A.card ≤ d ∧ (∀ a ∈ A, C a = c) ∧
      ∀ B : Finset M, B.card ≤ d → (∀ b ∈ B, C b = c) → B.card ≤ A.card := by
  classical
  let S := (range (d+1)).filter fun n =>
    ∃ A : Finset M, A.card = n ∧ ∀ a ∈ A, C a = c
  have hn : S.Nonempty := ⟨0,mem_filter.mpr ⟨by simp, ∅,rfl,by simp⟩⟩
  obtain ⟨le,A,eq,col⟩ := mem_filter.mp (max'_mem S hn)
  refine ⟨A,eq.le.trans (Nat.le_of_lt_succ (mem_range.mp le)),col,?_⟩
  intro B hb hc
  rw [eq]
  exact le_max' S _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hb),B,rfl,hc⟩)

private theorem rich_of_embedding (f : M ↪ N) (hf : ∀ a, D (f a) = C a) : Rich d C D := by
  intro c A _ col
  refine ⟨A.map f,by simp,?_⟩
  intro b hb
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hb
  exact (hf a).trans (col a ha)

private theorem compress [Nonempty M] (C : M → Color k) (hd : 1 ≤ d) :
    ∃ n, 0 < n ∧ n ≤ d * 2^k ∧ ∃ f : Fin n ↪ M, Rich d C (C ∘ f) := by
  classical
  choose A hA using representatives C d
  let U := univ.biUnion A
  have sub (c : Color k) : A c ⊆ U := fun _ ha => mem_biUnion.mpr ⟨c,mem_univ _,ha⟩
  have hn : U.Nonempty := by
    obtain ⟨a⟩ := ‹Nonempty M›
    have h := (hA (C a)).2.2 {a} (by simpa) (by simp)
    exact (card_pos.mp (by simpa using h : 0 < (A (C a)).card)).mono (sub _)
  have le : U.card ≤ d * 2^k := calc
    _ ≤ ∑ c : Color k, (A c).card := card_biUnion_le
    _ ≤ ∑ _c : Color k, d := Finset.sum_le_sum fun c _ => (hA c).1
    _ = _ := by simp [Color, Nat.mul_comm]
  let E := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let f : Fin U.card ↪ M := E.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨U.card,card_pos.mpr hn,le,f,?_⟩
  intro c B hb hc
  let g : ↥(A c) ↪ Fin U.card :=
    (Set.embeddingOfSubset _ _ (show (↑(A c) : Set M) ⊆ ↑U from sub c)).trans E.symm.toEmbedding
  refine ⟨univ.map g,by simpa using (hA c).2.2 B hb hc,?_⟩
  intro j hj
  obtain ⟨a,_,rfl⟩ := mem_map.mp hj
  change C (E (E.symm ⟨a.val,sub c a.property⟩)).val = c
  rw [Equiv.apply_symm_apply]
  exact (hA c).2.1 _ a.property

private theorem agree {s' : ℕ → M} (p : Form k)
    (h : ∀ i ∈ freeNames p, s i = s' i) : Holds C s p ↔ Holds C s' p := by
  induction p generalizing s s' with
  | bot => rfl
  | atom i x => simp only [Holds,h x (by simp [freeNames])]
  | eq x y => simp only [Holds,h x (by simp [freeNames]),h y (by simp [freeNames])]
  | imp p q ip iq =>
    exact imp_congr (ip fun i hi => h i (mem_union_left _ hi))
      (iq fun i hi => h i (mem_union_right _ hi))
  | all x p ih =>
    apply forall_congr'
    intro a
    apply ih
    intro i hi
    by_cases ex : i = x
    · simp [ex]
    simp [ex,h i (mem_erase.mpr ⟨ex,hi⟩)]

private theorem closed (p : Form k) (hc : freeNames p = ∅) (hs : Holds C s p) :
    ∀ s', Holds C s' p := fun _ => (agree p (by simp [hc])).mp hs

theorem small : smallSpec.{u} := by
  intro k e p ok hc
  let d := if e then max 1 (names p).card else 1
  have hd : 1 ≤ d := by unfold d; split <;> simp
  have he : e = true → (names p).card ≤ d := by intro eq; simp [d,eq]
  constructor
  · rintro ⟨M,hM,C,h⟩
    obtain ⟨n,hn,le,f,H⟩ := compress C hd
    refine ⟨n,hn,le,C ∘ f,fun t => ?_⟩
    have m : Match e (names p) C (C ∘ f) (f ∘ t) t :=
      ⟨fun _ _ => rfl, fun _ _ _ _ _ => f.injective.eq_iff⟩
    exact (transfer H (rich_of_embedding f (fun _ => rfl)) hd he p ok Subset.rfl m).mp (h _)
  · rintro ⟨n,hn,_,D,h⟩
    let E : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    refine ⟨ULift.{u} (Fin n),⟨⟨⟨0,hn⟩⟩⟩,D ∘ E,fun s => ?_⟩
    have m : Match e (names p) (D ∘ E) D s (E ∘ s) :=
      ⟨fun _ _ => rfl,fun _ _ _ _ _ => E.injective.eq_iff.symm⟩
    exact (transfer (rich_of_embedding E.toEmbedding (fun _ => rfl))
      (rich_of_embedding E.symm.toEmbedding (fun _ => rfl)) hd he p ok Subset.rfl m).mpr (h _)

theorem eval_correct {n : ℕ} (C : Fin n → Color k) (s : ℕ → Fin n) (p : Form k) :
    eval C s p = true ↔ Holds C s p := by
  induction p generalizing s with
  | bot | atom | eq => simp [eval,Holds]
  | imp p q ip iq =>
    rw [eval,Holds,← ip,← iq]
    cases eval C s p <;> simp
  | all x p ih => simp [eval,Holds,ih]

theorem decode_code (p : Form k) : decode k (code p) = some p := by
  induction p <;> rw [code,node,decode] <;> simp [*]

theorem injective : injectiveSpec := by
  intro k p q eq
  exact Option.some.inj (by rw [← decode_code p,eq,decode_code])

theorem search_correct (p : Form k) (ok : allowed e p = true) (hc : freeNames p = ∅) :
    search e p = true ↔ Sat.{u} p := by
  rw [small.{u} e p ok hc, search, decide_eq_true_iff]
  constructor
  · rintro ⟨i,D,h⟩
    exact ⟨_,Nat.succ_pos _,i.isLt,D,closed p hc ((eval_correct _ _ _).mp h)⟩
  · rintro ⟨_|n,hn,le,D,h⟩
    · exact (Nat.lt_irrefl _ hn).elim
    exact ⟨⟨n,le⟩,D,(eval_correct _ _ _).mpr (h _)⟩

theorem algorithm : algorithmSpec.{u} := by
  intro k e c
  constructor
  · unfold test
    split
    · simp
    next p hp =>
      simp only [Bool.and_eq_true,beq_iff_eq]
      rintro ⟨⟨⟨eq,ok⟩,hc⟩,hs⟩
      exact ⟨p,eq,ok,hc,(search_correct p ok hc).mp hs⟩
  · rintro ⟨p,rfl,ok,hc,h⟩
    simp [test,decode_code,ok,hc,(search_correct p ok hc).mpr h]


namespace Machine
open Primrec
set_option maxHeartbeats 1500000
variable {A B : Type} [Primcodable A] [Primcodable B]

def words (l : List B) (n : ℕ) : List (List B) :=
  Nat.rec (motive := fun _ => List (List B)) [[]]
    (fun _ w => l.flatMap fun a => w.map (a :: ·)) n

theorem wordsPR : Primrec₂ (@words B) :=
  nat_rec (const [[]]) (to₂ (list_flatMap fst
    (to₂ (list_map (snd.comp (snd.comp fst)) (to₂ (list_cons.comp (snd.comp fst) snd))))))

theorem mem_words {l : List B} {n : ℕ} {w : List B} :
    w ∈ words l n ↔ w.length = n ∧ ∀ a ∈ w, a ∈ l := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    change w ∈ l.flatMap (fun a => (words l n).map (a :: ·)) ↔ _
    cases w <;> simp [ih, and_assoc, and_left_comm, and_comm]

theorem filterPR {l : A → List B} {p : A → B → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec fun x => (l x).filter (p x) := by
  refine (list_foldr hl (const []) (h := fun x z => bif p x z.1 then z.1 :: z.2 else z.2)
    (to₂ (Primrec.cond (hp.comp fst (fst.comp snd)) (list_cons.comp (fst.comp snd)
      (snd.comp snd)) (snd.comp snd)))).of_eq ?_
  intro x
  induction l x with
  | nil => rfl
  | cons b t ih => simp only [List.foldr_cons,ih]; cases h : p x b <;> simp [h,ih]


def anyB [DecidableEq B] (l : List B) (p : B → Bool) := !decide (l.filter p = []) 
theorem anyPR [DecidableEq B] {l : A → List B} {p : A → B → Bool} (hl : Primrec l)
    (hp : Primrec₂ p) : Primrec fun x => anyB (l x) (p x) :=
  Primrec.not.comp (Primrec.eq.decide.comp (filterPR hl hp) (const []))
@[simp] theorem any_iff [DecidableEq B] (l : List B) (p : B → Bool) :
    anyB l p = true ↔ ∃ b ∈ l, p b = true := by simp [anyB]

theorem foldPR (z : B) {g : A → Input B → B} (hg : Primrec₂ g) :
    Primrec₂ fun a => fold z (g a) := by
  let step (a : A) (l : List B) :=
    let n := l.length.pred
    let i := n.unpair.2.unpair.1
    let j := n.unpair.2.unpair.2
    some (bif l.length == 0 then z else g a (n.unpair.1,i,j,l.getD i z,l.getD j z))
  apply Primrec.nat_strong_rec _ (g := step)
  · have len : Primrec (fun x : A × List B => x.2.length) := list_length.comp snd
    have t := unpair.comp (pred.comp len)
    have ij := unpair.comp (snd.comp t)
    have i := fst.comp ij
    have j := snd.comp ij
    exact to₂ (option_some.comp (Primrec.cond (Primrec.beq.comp len (const 0)) (const z)
      (hg.comp fst ((fst.comp t).pair (i.pair (j.pair
        (((list_getD z).comp snd i).pair ((list_getD z).comp snd j))))))))
  · intro a n
    cases n with
    | zero => simp [step]
    | succ n =>
      have hi := Nat.lt_succ_of_le ((Nat.unpair_left_le n.unpair.2).trans (Nat.unpair_right_le n))
      have hj := Nat.lt_succ_of_le ((Nat.unpair_right_le n.unpair.2).trans (Nat.unpair_right_le n))
      conv => rhs; rw [EffectiveSyntax.fold]
      simp [step,List.getD,hi,hj]

def validStep (k : ℕ) (e : Bool) (u : Input Bool) :=
  let a := u.2.1
  let b := u.2.2.1
  (u.1 == 4 && a == 0 && b == 0) ||
  (u.1 == 5 && e) ||
  (u.1 == 6 && decide (a < k)) ||
  (u.1 == 7 && u.2.2.2.1 && u.2.2.2.2) ||
  (u.1 == 8 && u.2.2.2.2)

def valid (k : ℕ) (e : Bool) := fold false (validStep k e)

theorem constFold {g : Input B → B} (z : B) (hg : Primrec g) : Primrec (fold z g) :=
  (foldPR z (g := fun _ : ℕ => g) (hg.comp snd).to₂).comp (const 0) Primrec.id

theorem validPR (k e) : Primrec (valid k e) := by
  apply constFold
  have tag := fun n : ℕ => Primrec.beq.comp (show Primrec (fun u : Input Bool => u.1) from fst) (const n)
  have a : Primrec (fun u : Input Bool => u.2.1) := fst.comp snd
  have b := fst.comp (snd.comp (show Primrec (fun u : Input Bool => u.2) from snd))
  have lr : Primrec (fun u : Input Bool => u.2.2.2) := snd.comp (snd.comp snd)
  exact Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp
    (Primrec.and.comp (Primrec.and.comp (tag 4) (Primrec.beq.comp a (const 0)))
      (Primrec.beq.comp b (const 0))) (Primrec.and.comp (tag 5) (const e)))
    (Primrec.and.comp (tag 6) (nat_lt.decide.comp a (const k))))
    (Primrec.and.comp (Primrec.and.comp (tag 7) (fst.comp lr)) (snd.comp lr)))
    (Primrec.and.comp (tag 8) (snd.comp lr))

theorem valid_code (p : Form k) : valid k e (code p) = allowed e p := by
  unfold valid
  induction p <;> simp [code,validStep,allowed, *]

theorem parseValid (c : ℕ) (h : valid k e c = true) :
    ∃ p : Form k, code p = c ∧ allowed e p = true := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    cases c with
    | zero => simp [valid] at h
    | succ n =>
      let i := n.unpair.2.unpair.1
      let j := n.unpair.2.unpair.2
      have hi : i < n+1 := Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _))
      have hj : j < n+1 := Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))
      have hn : node n.unpair.1 i j = n+1 := by simp [node,i,j]
      rw [← hn] at h
      simp only [valid,fold_node,validStep,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
        decide_eq_true_eq] at h
      rcases h with (((((⟨⟨ht,ha⟩,hb⟩|⟨ht,he⟩)|⟨ht,hk⟩)|⟨⟨ht,hl⟩,hr⟩)|⟨ht,hr⟩))
      · exact ⟨.bot,by simpa only [code,ht,ha,hb] using hn,rfl⟩
      · exact ⟨.eq i j,by rw [code,← ht,hn],he⟩
      · exact ⟨.atom ⟨i,hk⟩ j,by simpa only [code,ht] using hn,rfl⟩
      · obtain ⟨p,hp,op⟩ := ih i hi hl
        obtain ⟨q,hq,oq⟩ := ih j hj hr
        exact ⟨.imp p q,by rw [code,hp,hq,← ht,hn],by simp [allowed,op,oq]⟩
      · obtain ⟨q,hq,oq⟩ := ih j hj hr
        exact ⟨.all i q,by rw [code,hq,← ht,hn],oq⟩


def fvStep (u : Input (List ℕ)) :=
  let a := u.2.1
  let b := u.2.2.1
  let r := u.2.2.2.2
  bif u.1 == 4 then [] else
  bif u.1 == 5 then [a,b] else
  bif u.1 == 6 then [b] else
  bif u.1 == 7 then u.2.2.2.1 ++ r else r.filter (fun x => !(x == a))

def fv := EffectiveSyntax.fold [] fvStep

theorem fvPR : Primrec fv := by
  apply constFold
  let T := Input (List ℕ)
  have tag := fun n : ℕ => Primrec.beq.comp (show Primrec (fun u : T => u.1) from fst) (const n)
  have a : Primrec (fun u : T => u.2.1) := fst.comp snd
  have b : Primrec (fun u : T => u.2.2.1) := fst.comp (snd.comp snd)
  have lr : Primrec (fun u : T => u.2.2.2) := snd.comp (snd.comp snd)
  have r := snd.comp lr
  have one := list_cons.comp b (const [])
  exact Primrec.cond (tag 4) (const []) (Primrec.cond (tag 5) (list_cons.comp a one)
    (Primrec.cond (tag 6) one (Primrec.cond (tag 7) (list_append.comp (fst.comp lr) r)
      (filterPR r (to₂ (Primrec.not.comp (Primrec.beq.comp snd (a.comp fst))))))))

theorem fv_code (p : Form k) (x : ℕ) : x ∈ fv (code p) ↔ x ∈ freeNames p := by
  unfold fv
  induction p <;> simp [code,fvStep,freeNames, *,and_comm]

theorem names_lt (p : Form k) : names p ⊆ range (code p) := by
  have L (t a b : ℕ) : a < node t a b :=
    Nat.lt_succ_of_le ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))
  have R (t a b : ℕ) : b < node t a b :=
    Nat.lt_succ_of_le ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _))
  induction p with
  | bot => simp [names]
  | atom i x => simpa [names,code] using R 6 i.val x
  | eq x y => exact insert_subset (mem_range.mpr (L 5 x y)) (singleton_subset_iff.mpr (mem_range.mpr (R 5 x y)))
  | imp p q ip iq =>
    rw [names,code]
    exact union_subset (ip.trans (range_mono (L _ _ _).le)) (iq.trans (range_mono (R _ _ _).le))
  | all x p ih =>
    rw [names,code]
    exact insert_subset (mem_range.mpr (L _ _ _)) (ih.trans (range_mono (R _ _ _).le))

abbrev Table := List (List Bool)
abbrev Rows := List (List ℕ)
def colorAt (m : Table) (a i : ℕ) := (m.getD a []).getD i false
def model (k n : ℕ) (m : Table) (a : Fin n) (i : Fin k) := colorAt m a.val i.val
def tables (k n : ℕ) := words (words [true,false] k) n

theorem represent {n : ℕ} (C : Fin n → Color k) :
    ∃ m ∈ tables k n, model k n m = C := by
  refine ⟨List.ofFn (fun a => List.ofFn (C a)),?_,?_⟩
  · refine mem_words.mpr ⟨by simp,?_⟩
    intro w hw
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hw
    exact mem_words.mpr ⟨by simp, fun b _ => by cases b <;> simp⟩
  · funext a i
    simp [model,colorAt,List.getD]

def row {n : ℕ} (d : ℕ) (s : ℕ → Fin n) := List.ofFn (fun i : Fin d => (s i.val).val)

theorem row_mem {n d : ℕ} (s : ℕ → Fin n) : row d s ∈ words (List.range n) d := by
  refine mem_words.mpr ⟨by simp [row],?_⟩
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact List.mem_range.mpr (s i.val).isLt

theorem read_row {n d x : ℕ} (s : ℕ → Fin n) (hx : x < d) :
    (row d s).getD x 0 = (s x).val := by simp [row,List.getD,hx]

theorem set_row {n d x : ℕ} (s : ℕ → Fin n) (a : Fin n) :
    (row d s).set x a.val = row d (Function.update s x a) := by
  apply List.ext_getElem
  · simp [row]
  intro i hi hj
  rw [List.getElem_set]
  by_cases h : x = i
  · subst x; simp [row]
  simp [row,h,Ne.symm h]

def checkRow (n : ℕ) (m : Table) (u : Input Rows) (s : List ℕ) :=
  let a := u.2.1
  let b := u.2.2.1
  let l := u.2.2.2.1
  let r := u.2.2.2.2
  bif u.1 == 4 then false else
  bif u.1 == 5 then s.getD a 0 == s.getD b 0 else
  bif u.1 == 6 then colorAt m (s.getD b 0) a else
  bif u.1 == 7 then !decide (s ∈ l) || decide (s ∈ r) else
  !anyB (List.range n) (fun v => !decide (s.set a v ∈ r))

def truth (n d : ℕ) (m : Table) := EffectiveSyntax.fold ([] : Rows) fun u =>
  (words (List.range n) d).filter (checkRow n m u)


theorem truth_iff {n d : ℕ} (m : Table) (s : ℕ → Fin n) (p : Form k)
    (h : names p ⊆ range d) :
    row d s ∈ truth n d m (code p) ↔ Holds (model k n m) s p := by
  unfold truth
  induction p generalizing s with
  | bot => simp [code,checkRow,Holds]
  | atom i x =>
    have hx := mem_range.mp (h (show x ∈ names (.atom i x) by simp [names]))
    simp only [code,fold_node,List.mem_filter,row_mem,true_and]; simp [checkRow,row,List.getD,hx,Holds,model]
  | eq x y =>
    have hx := mem_range.mp (h (show x ∈ names (Form.eq (k := k) x y) by simp [names]))
    have hy := mem_range.mp (h (show y ∈ names (Form.eq (k := k) x y) by simp [names]))
    simp only [code,fold_node,List.mem_filter,row_mem,true_and]; simp [checkRow,row,List.getD,hx,hy,Fin.val_inj,Holds]
  | imp p q ip iq =>
    have hp : names p ⊆ range d := subset_union_left.trans h
    have hq : names q ⊆ range d := subset_union_right.trans h
    simp [code,checkRow,row_mem,ip s hp,iq s hq,Holds,imp_iff_not_or]
  | all x p ih =>
    have hp : names p ⊆ range d := (subset_insert _ _).trans h
    simp only [code,fold_node,List.mem_filter,row_mem,true_and,checkRow]
    simp [← Bool.not_eq_true, Holds]
    constructor
    · intro ht a
      apply (ih _ hp).mp
      rw [← set_row]
      exact ht a.val a.isLt
    · intro ht v hv
      rw [set_row s (⟨v,hv⟩ : Fin n)]
      exact (ih _ hp).mpr (ht _)

theorem memberPR {b : A → List ℕ} {l : A → Rows} (hb : Primrec b)
    (hl : Primrec l) : Primrec fun x => decide (b x ∈ l x) := by
  refine (anyPR hl (p := fun x y => decide (b x = y))
    (to₂ (Primrec.eq.decide.comp (hb.comp fst) snd))).of_eq ?_
  intro x
  apply Bool.eq_iff_iff.mpr
  simp

abbrev Param := ℕ × ℕ × Table
theorem checkPR : Primrec₂ fun z : Param × Input Rows => checkRow z.1.1 z.1.2.2 z.2 := by
  let T := (Param × Input Rows) × List ℕ
  have u : Primrec (fun x : T => x.1.2) := snd.comp fst
  have n : Primrec (fun x : T => x.1.1.1) := fst.comp (fst.comp fst)
  have m : Primrec (fun x : T => x.1.1.2.2) := snd.comp (snd.comp (fst.comp fst))
  have s : Primrec (fun x : T => x.2) := snd
  have tag := fun i : ℕ => Primrec.beq.comp (fst.comp u) (const i)
  have a := fst.comp (snd.comp u)
  have b := fst.comp (snd.comp (snd.comp u))
  have lr := snd.comp (snd.comp (snd.comp u))
  have l := fst.comp lr
  have r := snd.comp lr
  have va := (list_getD 0).comp s a
  have vb := (list_getD 0).comp s b
  have col := (list_getD false).comp ((list_getD []).comp m vb) a
  have upd : Primrec (fun x : T × ℕ => x.1.2.set x.1.1.2.2.1 x.2) :=
    list_set.comp (s.comp fst) ((a.comp fst).pair snd)
  exact to₂ (Primrec.cond (tag 4) (const false) (Primrec.cond (tag 5) (Primrec.beq.comp va vb)
    (Primrec.cond (tag 6) col (Primrec.cond (tag 7)
      (Primrec.or.comp (Primrec.not.comp (memberPR s l)) (memberPR s r))
      (Primrec.not.comp (anyPR (list_range.comp n)
        (to₂ (Primrec.not.comp (memberPR upd (r.comp fst))))))))))

theorem truthPR : Primrec₂ (fun z : Param => truth z.1 z.2.1 z.2.2) := by
  apply foldPR
  exact to₂ (filterPR (wordsPR.comp (list_range.comp (fst.comp fst))
    (fst.comp (snd.comp fst))) checkPR)


def zeros (c : ℕ) := (List.range c).map fun _ => 0
theorem zeros_row (c i : ℕ) : zeros c = row c (fun _ => (0 : Fin (i+1))) := by
  apply List.ext_getElem <;> simp [zeros,row]

def run (k : ℕ) (e : Bool) (c : ℕ) :=
  valid k e c && decide (fv c = []) &&
    anyB (List.range ((c+1)*2^k)) fun i =>
      anyB (tables k (i+1)) fun m => decide (zeros c ∈ truth (i+1) c m c)

theorem runPR (k e) : Primrec (run k e) := by
  have z : Primrec zeros := list_map list_range (to₂ (const 0))
  have c : Primrec (fun x : (ℕ × ℕ) × Table => x.1.1) := fst.comp fst
  have n : Primrec (fun x : (ℕ × ℕ) × Table => x.1.2+1) := succ.comp (snd.comp fst)
  have t := truthPR.comp (n.pair (c.pair (show Primrec (fun x : (ℕ × ℕ) × Table => x.2) from snd))) c
  have ts : Primrec (fun x : ℕ × ℕ => tables k (x.2+1)) :=
    wordsPR.comp (const (words [true,false] k)) (succ.comp snd)
  exact Primrec.and.comp (Primrec.and.comp (validPR k e) (Primrec.eq.decide.comp fvPR (const [])))
    (anyPR (list_range.comp (nat_mul.comp succ (const (2^k))))
      (to₂ (anyPR ts (to₂ (memberPR (z.comp c) t)))))

theorem no_free (p : Form k) : fv (code p) = [] ↔ freeNames p = ∅ := by
  rw [← List.toFinset_eq_empty_iff]
  have hf : (fv (code p)).toFinset = freeNames p := by ext x; simp [fv_code]
  rw [hf]

theorem run_eq (k e) (c : ℕ) : run k e c = test k e c := by
  apply Bool.eq_iff_iff.mpr
  rw [algorithm.{0} k e c]
  simp only [run,Bool.and_eq_true,decide_eq_true_eq,any_iff,List.mem_range]
  constructor
  · rintro ⟨⟨hv,hf⟩,i,_,m,_,ht⟩
    obtain ⟨p,rfl,ok⟩ := parseValid c hv
    have hc := (no_free p).mp hf
    rw [zeros_row _ i] at ht
    have hh := (truth_iff m _ p (names_lt p)).mp ht
    exact ⟨p,rfl,ok,hc,Fin (i+1),inferInstance,model k (i+1) m,closed p hc hh⟩
  · rintro ⟨p,rfl,ok,hc,hs⟩
    refine ⟨⟨(valid_code p).trans ok,(no_free p).mpr hc⟩,?_⟩
    obtain ⟨_|i,hn,le,C,hC⟩ := (small.{0} e p ok hc).mp hs
    · exact (Nat.lt_irrefl _ hn).elim
    have size : (names p).card ≤ code p := by simpa using card_le_card (names_lt p)
    have larger : boundSize e p ≤ (code p + 1) * 2^k := by
      apply Nat.mul_le_mul_right
      split <;> omega
    obtain ⟨m,hm,eq⟩ := represent C
    refine ⟨i,le.trans larger,m,hm,?_⟩
    rw [zeros_row _ i,truth_iff m _ p (names_lt p),eq]
    exact hC _

end Machine

theorem computableTest : computableSpec := by
  intro k e
  exact ((Machine.runPR k e).of_eq (Machine.run_eq k e)).to_comp

end PC2D1.FND05.Monadic


