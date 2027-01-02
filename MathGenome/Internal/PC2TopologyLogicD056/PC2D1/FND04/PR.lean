import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PR
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PRScheme

namespace PC2D1.FND04.PRScheme
open List.Vector
variable {n m : ℕ}

private theorem tuplePR {α : Type} [Primcodable α] {f : α → Fin n → ℕ}
    (h : ∀ i, Primrec fun x => f x i) : Primrec f :=
  Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr h).swap

private theorem snocPR {α : Type} [Primcodable α] {f : α → Fin n → ℕ} {g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a => Fin.snoc (α := fun _ => ℕ) (f a) (g a) := by
  apply tuplePR
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using hg
  · simp only [Fin.snoc_castSucc]
    exact Primrec.fin_app.comp hf (.const j)

theorem evalPR (s : PRScheme n) : Primrec s.eval := by
  induction s with
  | zero => exact .const _
  | succ => exact Primrec.succ.comp (Primrec.fin_app.comp .id (.const 0))
  | proj i => exact Primrec.fin_app.comp .id (.const i)
  | comp f gs hf hg => exact hf.comp (tuplePR hg)
  | @prec n g h hg hh =>
    have hi : Primrec (fun x : Fin (n+1) → ℕ => Fin.init x) :=
      tuplePR fun i => Primrec.fin_app.comp .id (.const i.castSucc)
    exact Primrec.nat_rec' (Primrec.fin_app.comp .id (.const (Fin.last n))) (hg.comp hi)
      (hh.comp (snocPR (snocPR (hi.comp .fst) (Primrec.fst.comp .snd))
        (Primrec.snd.comp .snd))).to₂

private theorem fromVector {f : List.Vector ℕ n → ℕ} (h : Nat.Primrec' f) :
    ∃ s : PRScheme n, ∀ v, s.eval v.get = f v := by
  induction h with
  | zero => exact ⟨zero, fun _ => rfl⟩
  | succ => exact ⟨succ, fun v => by simp⟩
  | get i => exact ⟨proj i, fun _ => rfl⟩
  | comp g _ _ hf hg =>
    obtain ⟨s, hs⟩ := hf
    choose a ha using hg
    refine ⟨comp s a, fun v => ?_⟩
    dsimp only
    rw [eval_comp_eq, ← hs]
    congr 1
    funext i
    simp [ha]
  | @prec n f g _ _ hf hg =>
    obtain ⟨s, hs⟩ := hf
    obtain ⟨a, ha⟩ := hg
    let j : Fin (n+2) := (Fin.last n).castSucc
    let r : Fin (n+2) := Fin.last (n+1)
    let step := comp a (Fin.cons (proj j) (Fin.cons (proj r)
      (fun i : Fin n => proj i.castSucc.castSucc)))
    let perm : Fin (n+1) → PRScheme (n+1) := Fin.snoc (fun i : Fin n => proj i.succ) (proj 0)
    refine ⟨comp (prec s step) perm, fun v => ?_⟩
    have ep : (fun i => (perm i).eval v.get) = Fin.snoc v.tail.get v.head := by
      funext i
      refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [perm, get_tail_succ]
    dsimp only
    rw [eval_comp_eq, ep]
    generalize v.head = t
    induction t with
    | zero => exact (eval_prec_zero _ _ _).trans (hs _)
    | succ t ih =>
      rw [eval_prec_succ, ih]
      dsimp only
      rw [← ha]
      unfold step
      rw [eval_comp_eq]
      congr 1
      funext i
      refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun b => ?_) k) i <;>
        simp [j, r]
      rfl

theorem equivalence : Spec.equivalence := by
  intro n f
  constructor
  · rintro ⟨s, rfl⟩
    exact (evalPR s).comp Primrec.vector_get'
  · intro h
    obtain ⟨s, hs⟩ := fromVector (Nat.Primrec'.prim_iff.mpr h)
    refine ⟨s, funext fun x => ?_⟩
    have e : (ofFn x).get = x := funext fun i => by simp
    simpa only [e] using hs (ofFn x)

theorem tuple_iff : Spec.tuple_iff := by
  intro n f
  constructor
  · rintro ⟨s, rfl⟩
    exact evalPR s
  · exact fun h => (equivalence f).mpr (h.comp Primrec.vector_get')

theorem arithmetic : Spec.arithmetic := by
  refine ⟨?_, Primrec.nat_add, Primrec.nat_mul, Primrec.nat_sub, Primrec.nat_div,
    Primrec.nat_mod, Primrec.eq, Primrec.nat_le, Primrec.nat_lt⟩
  exact (Primrec.nat_sub.comp .id (.const 1)).of_eq fun _ => rfl

theorem tests : Spec.tests := by
  intro α _ p q _ f g hp hq hf hg
  exact ⟨hp.not, hp.and hq, hp.or hq, Primrec.ite hp hf hg, Primrec.ite hp (.const _) (.const _)⟩

theorem bounded : Spec.bounded := by
  intro α _ b p hb hp
  exact ⟨(hp.swap.forall_mem_list.comp (Primrec.list_range.comp hb) .id).of_eq (by simp),
    (hp.swap.exists_mem_list.comp (Primrec.list_range.comp hb) .id).of_eq (by simp)⟩

theorem search : Spec.search := by
  intro α _ b p hb hp
  exact Primrec.list_findIdx (Primrec.list_range.comp hb) hp

theorem least : Spec.least := by
  intro α b p x
  unfold first
  refine ⟨by simpa using List.findIdx_le_length (xs := List.range (b x)) (p := p x), ?_, ?_, ?_⟩
  · intro h
    have w : (List.range (b x)).findIdx (p x) < (List.range (b x)).length := by simpa using h
    exact (congrArg (p x) (List.getElem_range w)).symm.trans (List.findIdx_getElem (p := p x) (w := w))
  · intro i h
    simpa using List.not_of_lt_findIdx h
  · simpa using List.findIdx_eq_length (xs := List.range (b x)) (p := p x)

@[simp] theorem unpack_pack (d : Node) : unpack (pack d) = d := by
  simp only [unpack, pack, Nat.add_sub_cancel, Encodable.encodek, Option.getD_some]

@[simp] theorem arity_code (s : PRScheme n) : arity s.code = n := by
  cases s <;> simp [arity, code]

open Encodable

private theorem packed (n t a : ℕ) (l : List ℕ) :
    pack (n,t,a,l) = Nat.pair n (Nat.pair t (Nat.pair a (encode l))) + 1 := rfl

private theorem smaller (n t a : ℕ) (l : List ℕ) :
    a < pack (n,t,a,l) ∧ ∀ x ∈ l, x < pack (n,t,a,l) := by
  rw [packed]
  have h := (Nat.right_le_pair t (Nat.pair a (encode l))).trans
    (Nat.right_le_pair n _)
  refine ⟨Nat.lt_succ_of_le ((Nat.left_le_pair _ _).trans h), fun x hx => ?_⟩
  apply Nat.lt_succ_of_le
  apply le_trans _ ((Nat.right_le_pair _ _).trans h)
  clear h
  induction l with
  | nil => simp at hx
  | cons b l ih =>
    change x ≤ Nat.pair b (encode l) + 1
    apply Nat.le_succ_of_le
    rcases List.mem_cons.mp hx with rfl | h'
    · exact Nat.left_le_pair _ _
    · exact (ih h').trans (Nat.right_le_pair _ _)

private theorem parse_code (s : PRScheme n) (t : ℕ) (h : s.code ≤ t) :
    parse t n s.code = s := by
  induction s generalizing t with
  | zero | succ | proj =>
    cases t with
    | zero => simp [code, pack] at h
    | succ t => simp [code, parse]
  | @comp n m f gs hf hg =>
    cases t with
    | zero => simp [code, pack] at h
    | succ t =>
      rw [code] at h ⊢
      obtain ⟨ha, hl⟩ := smaller n 3 f.code (List.ofFn fun i => (gs i).code)
      rw [parse.eq_def]
      dsimp only
      rw [unpack_pack]
      dsimp only
      rw [arity_code]
      simp only [show (3:ℕ) ≠ 1 by decide, show (3:ℕ) ≠ 2 by decide, ite_false, ite_true]
      rw [hf t (by omega)]
      congr 1
      funext i
      have hi := hl (gs i).code (List.mem_ofFn.mpr ⟨i,rfl⟩)
      simpa [List.getD] using hg i t (by omega)
  | @prec n g s hg hs =>
    cases t with
    | zero => simp [code, pack] at h
    | succ t =>
      rw [code] at h ⊢
      obtain ⟨ha, hl⟩ := smaller (n+1) 4 g.code [s.code]
      have hi := hl s.code (by simp)
      simp [parse, hg t (by omega), hs t (by omega), List.getD]

theorem roundtrip : Spec.roundtrip :=
  fun s => ⟨arity_code s, parse_code s _ le_rfl⟩

theorem validity : Spec.validity := by
  intro n k
  constructor
  · rintro ⟨s,rfl⟩
    rw [(roundtrip s).2]
  · exact fun h => ⟨_,h⟩

private def good (k : ℕ) := Valid (arity k) k
private def bit (k : ℕ) : Bool := decide ((readCode (arity k) k).code = k)

private def seen (l : List Bool) (n k : ℕ) : Prop :=
  l.getD k false = true ∧ arity k = n

private theorem seen_iff {k b : ℕ} (h : k < b) :
    seen ((List.range b).map bit) n k ↔ Valid n k := by
  have e : ((List.range b).map bit).getD k false = bit k := by
    simp [List.getD, h]
  rw [seen, e, bit, decide_eq_true_eq, ← validity]
  constructor
  · rintro ⟨v, rfl⟩
    exact v
  · rintro ⟨s,rfl⟩
    rw [arity_code]
    exact ⟨⟨s,rfl⟩,rfl⟩

private def checkNode (l : List Bool) (d : Node) : Prop :=
  let n := d.1
  let t := d.2.1
  let a := d.2.2.1
  let xs := d.2.2.2
  (t = 0 ∧ a = 0 ∧ xs = []) ∨
  (t = 1 ∧ n = 1 ∧ a = 0 ∧ xs = []) ∨
  (t = 2 ∧ a < n ∧ xs = []) ∨
  (t = 3 ∧ seen l xs.length a ∧ ∀ x ∈ xs, seen l n x) ∨
  (t = 4 ∧ 0 < n ∧ xs = [xs.getD 0 0] ∧ seen l (n-1) a ∧ seen l (n+1) (xs.getD 0 0))

private theorem check_sound (d : Node)
    (h : checkNode ((List.range (pack d)).map bit) d) : good (pack d) := by
  rcases d with ⟨n,t,a,xs⟩
  obtain ⟨ha,hx⟩ := smaller n t a xs
  unfold good arity
  rw [unpack_pack]
  change Valid n _
  unfold checkNode at h
  dsimp only at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,hi,rfl⟩ |
    ⟨rfl,hf,hgs⟩ | ⟨rfl,hn,he,hg,hs⟩
  · exact ⟨zero,rfl⟩
  · exact ⟨succ,rfl⟩
  · exact ⟨proj ⟨a,hi⟩,rfl⟩
  · obtain ⟨f,ef⟩ := (seen_iff ha).mp hf
    have v (i : Fin xs.length) : Valid n (xs.get i) :=
      (seen_iff (hx _ (List.get_mem _ _))).mp (hgs _ (List.get_mem _ _))
    choose gs e using v
    refine ⟨comp f gs, ?_⟩
    rw [code, ef, show (fun i => (gs i).code) = xs.get from funext e, List.ofFn_get]
  · have hm : xs.getD 0 0 ∈ xs := by
      exact he.symm ▸ (List.mem_singleton_self _) -- dependent rewrite
    obtain ⟨g,eg⟩ := (seen_iff ha).mp hg
    obtain ⟨s,es⟩ := (seen_iff (hx _ hm)).mp hs
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨prec g s, ?_⟩
      rw [code, eg, es, ← he]
      rfl

private def check (l : List Bool) : Prop :=
  pack (unpack l.length) = l.length ∧ checkNode l (unpack l.length)

private theorem check_iff (k : ℕ) : check ((List.range k).map bit) ↔ good k := by
  simp only [check, List.length_map, List.length_range]
  constructor
  · rintro ⟨e,h⟩
    have h' : good (pack (unpack k)) := check_sound _ (by rw [e]; exact h)
    rwa [e] at h'
  · rintro ⟨s, e⟩
    rw [← e]
    generalize arity k = n at s
    cases s with
    | zero | succ | proj => simp [code, checkNode]
    | @comp n m f gs =>
      rw [code, unpack_pack]
      obtain ⟨ha,hx⟩ := smaller n 3 f.code (List.ofFn fun i => (gs i).code)
      refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)))⟩
      · dsimp only
        rw [seen_iff ha, List.length_ofFn]
        exact ⟨f,rfl⟩
      · intro x h
        rw [seen_iff (hx x h)]
        dsimp only at h
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
        exact ⟨gs i,rfl⟩
    | @prec n g s =>
      rw [code, unpack_pack]
      obtain ⟨ha,hx⟩ := smaller (n+1) 4 g.code [s.code]
      refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Nat.zero_lt_succ _, rfl, ?_, ?_⟩)))⟩
      · exact (seen_iff ha).mpr ⟨g,rfl⟩
      · exact (seen_iff (hx s.code (by simp))).mpr ⟨s,rfl⟩

private theorem packPR : Primrec pack := Primrec.succ.comp Primrec.encode

private theorem unpackPR : Primrec unpack :=
  Primrec.option_getD.comp (Primrec.decode.comp (Primrec.nat_sub.comp .id (.const 1))) (.const _)

private theorem arityPR : Primrec arity := Primrec.fst.comp unpackPR

private theorem seenPR {α : Type} [Primcodable α] {l : α → List Bool} {n k : α → ℕ}
    (hl : Primrec l) (hn : Primrec n) (hk : Primrec k) :
    PrimrecPred (fun x => seen (l x) (n x) (k x)) :=
  (Primrec.eq.comp ((Primrec.list_getD false).comp hl hk) (.const true)).and
    (Primrec.eq.comp (arityPR.comp hk) hn)

private theorem checkPR : PrimrecPred check := by
  have b : Primrec (@List.length Bool) := Primrec.list_length
  have d := unpackPR.comp b
  have n := Primrec.fst.comp d
  have t := Primrec.fst.comp (Primrec.snd.comp d)
  have a := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp d))
  have xs := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp d))
  have y := (Primrec.list_getD 0).comp xs (.const 0)
  have all : PrimrecRel (fun x (l : List Bool) => seen l (unpack l.length).1 x) :=
    seenPR Primrec.snd (n.comp .snd) .fst
  unfold check checkNode
  dsimp only
  refine (Primrec.eq.comp (packPR.comp d) b).and
    (.or ?_ (.or ?_ (.or ?_ (.or ?_ ?_))))
  · exact (Primrec.eq.comp t (.const 0)).and ((Primrec.eq.comp a (.const 0)).and
      (Primrec.eq.comp xs (.const [])))
  · exact (Primrec.eq.comp t (.const 1)).and ((Primrec.eq.comp n (.const 1)).and
      ((Primrec.eq.comp a (.const 0)).and (Primrec.eq.comp xs (.const []))))
  · exact (Primrec.eq.comp t (.const 2)).and ((Primrec.nat_lt.comp a n).and
      (Primrec.eq.comp xs (.const [])))
  · exact (Primrec.eq.comp t (.const 3)).and ((seenPR .id (Primrec.list_length.comp xs) a).and
      (all.forall_mem_list.comp xs .id))
  · exact (Primrec.eq.comp t (.const 4)).and ((Primrec.nat_lt.comp (.const 0) n).and
      ((Primrec.eq.comp xs (Primrec.list_cons.comp y (.const []))).and
        ((seenPR .id (Primrec.nat_sub.comp n (.const 1)) a).and
        (seenPR .id (Primrec.succ.comp n) y))))

private theorem goodPR : PrimrecPred good := by
  classical
  have h : Primrec₂ (fun (_ : ℕ) k => bit k) := by
    refine Primrec.nat_strong_rec _ (g := fun _ l => some (decide (check l)))
      (Primrec.option_some.comp (checkPR.decide.comp .snd)) ?_
    intro a k
    apply congrArg some
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, bit, decide_eq_true_eq]
    exact (check_iff k).trans (validity _ _)
  exact (Primrec.eq.comp (h.comp (.const 0) .id) (.const true)).of_eq fun k => by
    simp only [bit, decide_eq_true_eq, good, id_eq]
    exact (validity _ _).symm

theorem syntaxPR : Spec.syntaxPR := by
  have ht : Primrec tag := Primrec.fst.comp (Primrec.snd.comp unpackPR)
  refine ⟨packPR, unpackPR, arityPR, ht, ?_, goodPR,
    (goodPR.comp .snd).and (Primrec.eq.comp (ht.comp .snd) .fst)⟩
  apply PrimrecPred.of_eq ((goodPR.comp Primrec.snd).and
    (Primrec.eq.comp (arityPR.comp .snd) .fst))
  rintro ⟨n,k⟩
  change good k ∧ arity k = n ↔ Valid n k
  constructor
  · rintro ⟨h,rfl⟩
    exact h
  · rintro ⟨s,rfl⟩
    unfold good
    rw [arity_code]
    exact ⟨⟨s,rfl⟩,rfl⟩

/-- The scheme formulation of the source's zero-one convention. -/
theorem characteristic_iff (p : (Fin n → ℕ) → Prop) [DecidablePred p] :
    Represents (fun x => if p x then 1 else 0) ↔ PrimrecPred p := by
  rw [tuple_iff]
  constructor
  · intro h
    exact (Primrec.eq.comp h (.const 1)).of_eq fun x => by simp
  · intro hp
    exact Primrec.ite hp (.const 1) (.const 0)

theorem zeroTest : Primrec (fun x : ℕ => if x = 0 then 1 else (0 : ℕ)) :=
  Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const 1) (.const 0)

/-- Construct a composition from an outer code and a variable-length argument list. -/
theorem compCodePR : Primrec (fun p : ℕ × ℕ × List ℕ => pack (p.1, 3, p.2.1, p.2.2)) :=
  packPR.comp (Primrec.fst.pair ((Primrec.const 3).pair Primrec.snd))

theorem precCodePR : Primrec (fun p : ℕ × ℕ × ℕ => pack (p.1+1, 4, p.2.1, [p.2.2])) :=
  packPR.comp ((Primrec.succ.comp .fst).pair ((Primrec.const 4).pair
    ((Primrec.fst.comp .snd).pair (Primrec.list_cons.comp (Primrec.snd.comp .snd) (.const [])))))

end PC2D1.FND04.PRScheme
