import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PolyInput
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MachineOps
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C01_01
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Specs.JointFoundations.FND03 Specs.JointFoundations.FND03.PolyInput
universe u v u' v' w
namespace JointFoundations.FND03.PolyInput
noncomputable section
open scoped Classical
variable {n k : ℕ}

lemma addr_lt (x : Fin k → Fin n) : addr x < n^k := by
  induction k with
  | zero => simp [addr]
  | succ k ih =>
    rw [addr, pow_succ']
    exact lt_of_lt_of_le (Nat.add_lt_add_left (ih (Fin.tail x)) _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (x 0).isLt)

lemma digit_lt {a b c d N : ℕ} (h : c < N) (j : d < N) :
    a*N+c < b*N+d ↔ a < b ∨ a = b ∧ c < d := by
  have aux (x y z : ℕ) (hz : z < N) (hxy : x < y) : x*N+z < y*N :=
    lt_of_lt_of_le (Nat.add_lt_add_left hz _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hxy)
  rcases lt_trichotomy a b with l|l|l
  · have := aux _ _ _ h l
    omega
  · subst a; simp
  · have := aux _ _ _ j l
    omega

lemma addr_inj : Function.Injective (@addr n k) := by
  induction k with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ k ih =>
    intro x y h
    rw [addr, addr] at h
    have e := digit_lt (a := (x 0).val) (b := (y 0).val) (addr_lt (Fin.tail x)) (addr_lt (Fin.tail y))
    have g := digit_lt (a := (y 0).val) (b := (x 0).val) (addr_lt (Fin.tail y)) (addr_lt (Fin.tail x))
    have he : x 0 = y 0 := Fin.ext (by omega)
    rw [he] at h
    have ht := ih (Nat.add_left_cancel h)
    exact funext (Fin.cases he (fun i => congrFun ht i))

theorem numbering : numbering_type := by
  intro n k
  let f := fun x : Fin k → Fin n => (⟨addr x,addr_lt x⟩ : Fin (n^k))
  have hi : Function.Injective f := fun _ _ h => addr_inj (congrArg Fin.val h)
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨hi, by simp⟩), fun _ => rfl⟩

variable {K : Language.{u',v'}} {M : Type w} [K.Structure M] {α : Type}
open Term
def less (O : K.Relations 2) : (k : ℕ) → (Fin k → α) → (Fin k → α) → K.Formula α
  | 0, _, _ => ⊥
  | k+1, x, y => O.formula₂ (var (x 0)) (var (y 0)) ⊔
    ((var (x 0)).equal (var (y 0)) ⊓ less O k (Fin.tail x) (Fin.tail y))

lemma less_ok {O : K.Relations 2} {e : Fin n ≃ M} (h : Ordered O e)
    (x y : Fin k → α) (a : α → Fin n) :
    (less O k x y).Realize (e ∘ a) ↔ addr (a ∘ x) < addr (a ∘ y) := by
  induction k with
  | zero => simp [less,addr]
  | succ k ih =>
    rw [less, Formula.realize_sup, Formula.realize_inf, Formula.realize_rel₂, ih,
      addr, addr, digit_lt (addr_lt _) (addr_lt _)]
    simp only [realize_var, Function.comp_apply, Formula.realize_equal,
      e.injective.eq_iff, Fin.val_inj]
    exact or_congr (h _ _) Iff.rfl


def noBetween (O : K.Relations 2) (x y : Fin k → α) :=
  (less O k x y) ⊓ (Formula.iExs (Fin k)
    (less O k (Sum.inl ∘ x) Sum.inr ⊓ less O k Sum.inr (Sum.inl ∘ y))).not

def extremal (O : K.Relations 2) (x : Fin k → α) (endpt : Bool) :=
  (Formula.iExs (Fin k) (if endpt then less O k (Sum.inl ∘ x) Sum.inr
    else less O k Sum.inr (Sum.inl ∘ x))).not

lemma rex {e : Fin n ≃ M} (a : α → Fin n) (φ : K.Formula (α ⊕ Fin k)) :
    (φ.iExs (Fin k)).Realize (e ∘ a) ↔ ∃ t : Fin k → Fin n, φ.Realize (e ∘ Sum.elim a t) := by
  rw [Formula.realize_iExs]
  have eq (t : Fin k → Fin n) : Sum.elim (e ∘ a) (e ∘ t) = e ∘ Sum.elim a t :=
    funext fun i => by cases i <;> rfl
  constructor
  · rintro ⟨v,h⟩
    refine ⟨e.symm ∘ v, ?_⟩
    rw [← eq, ← Function.comp_assoc, Equiv.self_comp_symm, Function.id_comp]
    exact h
  · rintro ⟨t,h⟩
    exact ⟨e ∘ t, by rw [eq]; exact h⟩

lemma addrEx (P : ℕ → Prop) :
    (∃ t : Fin k → Fin n, P (addr t)) ↔ ∃ i < n^k, P i := by
  obtain ⟨f,hf⟩ := numbering n k
  constructor
  · exact fun ⟨t,h⟩ => ⟨_,addr_lt t,h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨f.symm ⟨i,hi⟩, by rw [← hf, f.apply_symm_apply]; exact h⟩

lemma next_ok {O : K.Relations 2} {e : Fin n ≃ M} (h : Ordered O e)
    (x y : Fin k → α) (a : α → Fin n) :
    (noBetween O x y).Realize (e ∘ a) ↔ addr (a ∘ x) + 1 = addr (a ∘ y) := by
  simp only [noBetween, Formula.realize_inf, Formula.realize_not, rex, less_ok h,
    ← Function.comp_assoc, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [addrEx (fun i => addr (a ∘ x) < i ∧ i < addr (a ∘ y))]
  have := addr_lt (a ∘ y)
  constructor
  · rintro ⟨l,j⟩; by_contra z; exact j ⟨addr (a ∘ x)+1,by omega,by omega,by omega⟩
  · intro l; refine ⟨by omega, ?_⟩; rintro ⟨i,_,_,_⟩; omega

lemma ext_ok {O : K.Relations 2} {e : Fin n ≃ M} (h : Ordered O e)
    (x : Fin k → α) (a : α → Fin n) (b : Bool) :
    (extremal O x b).Realize (e ∘ a) ↔
      if b then addr (a ∘ x) + 1 = n^k else addr (a ∘ x) = 0 := by
  have := addr_lt (a ∘ x)
  cases b <;> simp only [extremal, Bool.false_eq_true, ↓reduceIte, Formula.realize_not, rex,
    less_ok h, ← Function.comp_assoc, Sum.elim_comp_inl, Sum.elim_comp_inr]
  · rw [addrEx (fun i => i < addr (a ∘ x))]; constructor
    · intro j; by_contra z; exact j ⟨0,by omega,by omega⟩
    · rintro l ⟨i,_,_⟩; omega
  · rw [addrEx (fun i => addr (a ∘ x) < i)]; constructor
    · intro j; by_contra z; exact j ⟨addr (a ∘ x)+1,by omega,by omega⟩
    · rintro l ⟨i,_,_⟩; omega

theorem lex : lex_type := by
  intro K O k
  refine ⟨less O k Sum.inl Sum.inr, noBetween O Sum.inl Sum.inr,
    extremal O id false, extremal O id true, ?_⟩
  intro M inst n e h x y
  rw [show Sum.elim (e ∘ x) (e ∘ y) = e ∘ Sum.elim x y from
    funext fun i => by cases i <;> rfl]
  exact ⟨less_ok h _ _ _,next_ok h _ _ _,ext_ok h _ _ _,ext_ok h _ _ _⟩

variable {L : Language.{u,v}} {d : ℕ}
def test (P : Prop) : L.Formula α := if P then ⊤ else ⊥
@[simp] lemma test_ok {L : Language.{u,v}} [L.Structure M] (P : Prop) (a : α → M) :
    (test (L := L) P).Realize a ↔ P := by by_cases h : P <;> simp [test,h]

def diagram (s : Listing L d) (b : Data s n) : L.Sentence :=
  Formula.iExs (Fin n) (
    Formula.iInf (fun i : Fin n => Formula.iInf fun j : Fin n =>
      ((var (Sum.inr i)).equal (var (Sum.inr j))).imp (test (i = j))) ⊓
    Formula.iAlls Unit (Formula.iSup fun i : Fin n =>
      (var (Sum.inl (Sum.inr i))).equal (var (Sum.inr ()))) ⊓
    Formula.iInf fun i : Fin d => Formula.iInf fun t : Fin (s i).1 → Fin n =>
      ((s i).2.formula fun j => var (Sum.inr (t j))).iff (test (b i t = true)))

lemma diagram_ok [L.Structure M] (s : Listing L d) (b : Data s n) :
    Formula.Realize (diagram s b) (default : Empty → M) ↔
    ∃ e : Fin n ≃ M, ∀ i t, b i t = true ↔ RelMap (s i).2 (e ∘ t) := by
  simp only [diagram, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_imp, Formula.realize_equal, realize_var, Sum.elim_inr, test_ok,
    Formula.realize_iAlls, Formula.realize_iSup, Sum.elim_inl, Formula.realize_iff,
    Formula.realize_rel]
  constructor
  · rintro ⟨a,⟨hi,hs⟩,h⟩
    exact ⟨Equiv.ofBijective a ⟨fun {i j} => hi i j,fun x => hs (fun _ => x)⟩,
      fun i t => (h i t).symm⟩
  · rintro ⟨e,h⟩
    exact ⟨e,⟨fun _ _ h => e.injective h,fun a => e.surjective (a ())⟩,fun i t => (h i t).symm⟩

theorem exceptions : exceptions_type := by
  intro L rel fin d s N P
  let code (n : ℕ) (b : Data s n) :=
    fieldBits n ++ (List.finRange d).flatMap fun i => (tableRows n (s i).1).map (b i)
  refine ⟨Formula.iSup fun n : Fin N => Formula.iSup fun b : Data s n.val =>
    test (P (code n b)) ⊓ diagram s b, ?_⟩
  intro M inst mfin ne
  unfold Sentence.Realize
  simp only [Formula.realize_iSup, Formula.realize_inf, test_ok, diagram_ok]
  constructor
  · rintro ⟨n,b,h,e,he⟩
    have hn : 0 < n.val := Nat.zero_lt_of_lt (e.symm (Classical.arbitrary M)).isLt
    exact ⟨n,n.isLt,e,(congrArg P (structureCode_eq s hn e b he)).mp h⟩
  · rintro ⟨n,hn,e,h⟩
    exact ⟨⟨n,hn⟩,fun i t => decide (RelMap (s i).2 (e ∘ t)),h,e,
      fun _ _ => decide_eq_true_iff⟩

lemma flatLen {A B : Type} (l : List A) (f : A → List B) {N : ℕ}
    (h : ∀ i, (f i).length = N) : (l.flatMap f).length = l.length*N := by
  induction l <;> simp_all [Nat.succ_mul, Nat.add_comm]

lemma rowsLen (n k : ℕ) : (tableRows n k).length = n^k := by
  induction k with
  | zero => simp [tableRows]
  | succ k ih =>
    rw [tableRows,flatLen _ _ (N := n^k) (fun _ => by rw [List.length_map,ih]),
      List.length_finRange,pow_succ']

lemma chunkLen {w : Word} {N : ℕ} (h : w.length ≤ N) : (chunk N w).length = N := by
  simp [chunk,Nat.add_sub_of_le h]

lemma unpackChunk (N : ℕ) (w : Word) : unpack (chunk N w) = w := by
  simp [unpack,chunk,List.filterMap_map]

lemma expandCons {w : Word} {m : ℕ} (h : w.length = n^m) (N : ℕ) (ms : List ℕ) (v : Word) :
    expand n N (m::ms) (w ++ v) = chunk N w ++ expand n N ms v := by
  simp [expand,← h]

lemma unpackAppend (l t : List Cell) : unpack (l ++ t) = unpack l ++ unpack t := by
  simp [unpack]

open Control
lemma pAdd {f g : ℕ → ℕ} (h : poly f) (j : poly g) : poly (fun n => f n + g n) :=
  (polyOps.2.2 f g h j).1
lemma pMul {f g : ℕ → ℕ} (h : poly f) (j : poly g) : poly (fun n => f n * g n) :=
  (polyOps.2.2 f g h j).2.1
lemma powerPoly (k : ℕ) : poly (fun n => n^k) :=
  ⟨1,k,fun n => by simp [Nat.pow_le_pow_left (Nat.le_succ n) k]⟩
lemma costPoly (k : ℕ) : poly (fun n => powCost n k) := by
  induction k with
  | zero => exact polyOps.1 1
  | succ k ih =>
    exact pAdd ih (pMul (pAdd polyOps.2.1 (polyOps.1 1)) (pAdd (powerPoly k) (polyOps.1 1)))

lemma expansionPoly (r : ℕ) (ms : List ℕ) : poly (fun n => expandCost n (n^r) ms) := by
  induction ms with
  | nil => exact pAdd (powerPoly r) (polyOps.1 1)
  | cons m ms ih =>
    exact pAdd (pAdd (costPoly m) (pMul (polyOps.1 6)
      (pAdd (pAdd (powerPoly m) (powerPoly r)) (polyOps.1 1)))) ih

namespace Stream
open Specs.JointFoundations.FND03.PolyInput.Stream
lemma add_eq (b i : ℕ) : addTicks b i = (b+i,i+1) := by
  induction i <;> simp_all [addTicks]; omega


lemma times_eq (n i : ℕ) : times n i = (n*i,1+i*(n+1)) := by
  induction i <;> simp_all [times,add_eq,Nat.mul_succ,Nat.succ_mul,Nat.add_assoc]; omega


lemma power_ok (n m : ℕ) : (power n m).1 = n^m ∧ (power n m).2 ≤ powCost n m := by
  induction m with
  | zero => simp [power,powCost]
  | succ m ih =>
    simp only [power,times_eq,ih.1,pow_succ',true_and,powCost]
    rw [Nat.mul_succ (n+1),Nat.mul_comm (n+1)]
    omega


lemma header_ok (w : Word) :
    (header w).1 = (w.takeWhile id).length ∧ (header w).2 ≤ w.length+1 := by
  induction w with
  | nil => simp [header]
  | cons a w ih => cases a <;> simp [header,ih.1]; omega


lemma fill_eq (c : Cell) (tail : List Cell × ℕ) (N : ℕ) :
    fill c tail N = (List.replicate N c ++ tail.1,tail.2+1+N) := by
  induction N <;> simp_all [fill,List.replicate_succ]; omega


lemma copy_eq (next : Word → List Cell × ℕ) (m N : ℕ) (w : Word) :
    copy next m N w =
      (chunk N (w.take m) ++ (next (w.drop m)).1,
       (next (w.drop m)).2+1+(N-(w.take m).length)+(w.take m).length) := by
  induction m generalizing w N with
  | zero => simp [copy,fill_eq,chunk]
  | succ m ih =>
    cases w with
    | nil => simp [copy,fill_eq,chunk]
    | cons b w =>
      rw [copy,ih]
      simp only [chunk,List.take_succ_cons,List.drop_succ_cons,List.map_cons,List.length_cons,
        List.cons_append,Nat.sub_sub]
      rw [Nat.add_comm 1 (w.take m).length]
      rfl


lemma blocks_ok (n N : ℕ) (ms : List ℕ) (w : Word) :
    (blocks n N ms w).1 = expand n N ms w ∧
    (blocks n N ms w).2 ≤ expandCost n N ms := by
  induction ms generalizing w with
  | nil => simp [blocks,fill_eq,expand,expandCost,Nat.add_comm]
  | cons m ms ih =>
    obtain ⟨he,hc⟩ := power_ok n m
    obtain ⟨ht,hl⟩ := ih (w.drop (n^m))
    simp only [blocks,he,copy_eq,ht,expand,expandCost,true_and,List.length_take]
    omega


lemma encode_ok (r : ℕ) (ms : List ℕ) (w : Word) :
    (encode r ms w).1 = pack r ms w ∧ (encode r ms w).2 ≤ packCost r ms w := by
  obtain ⟨hx,hy⟩ := header_ok w
  obtain ⟨he,hc⟩ := power_ok (w.takeWhile id).length r
  simp only [encode,hx,he,pack,packCost]
  exact ⟨(blocks_ok ..).1,Nat.add_le_add (Nat.add_le_add hy hc) (blocks_ok ..).2⟩


lemma decode_eq (l : List Cell) : decode l = (unpack l,l.length) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases h : c.join <;> simp [Specs.JointFoundations.FND03.PolyInput.Stream.decode,ih,h,unpack]
end Stream

theorem streamCost : streamCost_type := ⟨Stream.encode_ok,Stream.decode_eq⟩

theorem conversion : conversion_type := by
  intro L d s r hr
  refine ⟨?_,fun _ => List.length_filterMap_le _ _,?_⟩
  · obtain ⟨c,k,h⟩ := pAdd (costPoly r) (expansionPoly r (1::0::arities s))
    obtain ⟨a,b,hb⟩ := pAdd (pAdd polyOps.2.1 (polyOps.1 1))
      (pMul (polyOps.1 c) (show poly (fun n => (n+1)^k) from ⟨1,k,by simp⟩))
    refine ⟨a,b,fun w => le_trans ?_ (hb w.length)⟩
    unfold packCost
    dsimp
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (le_trans (h _) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.succ_le_succ (List.takeWhile_prefix ..).length_le) _))) _
  intro n hn b
  let tab := fun i : Fin d => (tableRows n (s i).1).map (b i)
  have ht (i) : (tab i).length = n^(s i).1 := by simp [tab,rowsLen]
  have ha (l : List (Fin d)) :
      expand n (n^r) (l.map fun i => (s i).1) (l.flatMap tab) =
      (l.flatMap fun i => chunk (n^r) (tab i)) ++ List.replicate (n^r) none := by
    induction l with
    | nil => simp [expand]
    | cons i l ih =>
      rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,expandCons (ht i),ih,List.append_assoc]
  have hu (l : List (Fin d)) :
      unpack (l.flatMap fun i => chunk (n^r) (tab i)) = l.flatMap tab := by
    induction l <;> simp_all only [List.flatMap_nil,List.flatMap_cons,unpackAppend,unpackChunk]
    rfl
  have h1 : (List.replicate n true).length ≤ n^r := by
    rw [List.length_replicate]
    simpa using Nat.pow_le_pow_right hn hr.1
  have h0 : [false].length ≤ n^r := Nat.pow_pos hn
  refine ⟨?_,?_,?_⟩
  · change pack r _ (List.replicate n true ++ [false] ++ (List.finRange d).flatMap tab) = _
    have he : (List.replicate n true ++ [false] ++ (List.finRange d).flatMap tab).takeWhile id =
        List.replicate n true := by
      rw [List.append_assoc,List.takeWhile_append_of_pos (by simp +contextual [List.mem_replicate])]
      simp
    unfold pack
    rw [he,List.length_replicate]
    dsimp only
    rw [List.append_assoc,expandCons (w := List.replicate n true) (by simp),
      expandCons (w := [false]) (by simp)]
    unfold arities
    rw [ha]
    simp only [padded,tab,List.append_assoc]
  · unfold padded
    rw [unpackAppend,unpackAppend,unpackAppend,unpackChunk,unpackChunk,hu (List.finRange d)]
    simp [unpack,structureCode_value,fieldBits,tab]
  · unfold padded
    rw [List.length_append,List.length_append,List.length_append,chunkLen h1,chunkLen h0,
      flatLen _ _ (N := n^r) (fun i => chunkLen ((ht i).le.trans
        (Nat.pow_le_pow_right hn (hr.2 i)))),List.length_finRange,List.length_replicate]
    ring

lemma flatAt {A B : Type} {l : List A} {f : A → List B} {N i j : ℕ}
    (h : ∀ a, (f a).length = N) (hi : i < l.length) (hj : j < N) :
    (l.flatMap f)[i*N+j]? = (f l[i])[j]? := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => simp [List.getElem?_append_left (show j < (f a).length by rw [h]; exact hj)]
    | succ i =>
      simp only [List.flatMap_cons,List.getElem_cons_succ,Nat.succ_mul]
      rw [List.getElem?_append_right (by rw [h]; omega),h,
        show i*N+N+j-N = i*N+j by omega,ih (by simpa using hi)]

lemma rowsAt (x : Fin k → Fin n) : (tableRows n k)[addr x]? = some x := by
  induction k with
  | zero => simp [tableRows,addr,Subsingleton.elim (Fin.elim0 : Fin 0 → Fin n) x]
  | succ k ih =>
    rw [addr,tableRows,flatAt (N := n^k) (fun _ => by rw [List.length_map,rowsLen])
      (by simp) (addr_lt _),List.getElem?_map,ih]
    simp [Fin.cons_self_tail]

def rankF (O : K.Relations 2) : ℕ → K.Formula Unit
  | 0 => extremal O (fun _ : Fin 1 => ()) false
  | i+1 => Formula.iExs (Fin 1) (
      (rankF O i).relabel (fun _ => Sum.inr 0) ⊓
      noBetween O Sum.inr (fun _ => Sum.inl ()))

lemma rank_ok {O : K.Relations 2} {e : Fin n ≃ M} (h : Ordered O e)
    (a : Unit → Fin n) (i : ℕ) :
    (rankF O i).Realize (e ∘ a) ↔ (a ()).val = i := by
  induction i generalizing a with
  | zero => rw [rankF,ext_ok h]; simp [addr]
  | succ i ih =>
    rw [rankF,rex]
    simp only [Formula.realize_inf, Formula.realize_relabel, Function.comp_assoc, ih,
      next_ok h,addr,pow_zero,mul_one,Nat.add_zero,Function.comp_apply,Sum.elim_inl,Sum.elim_inr]
    constructor
    · rintro ⟨t,l,j⟩; omega
    · intro l; exact ⟨fun _ => ⟨i,by omega⟩,rfl,l.symm⟩

def extend (O : K.Relations 2) {m : ℕ} (φ : K.Formula (Fin m)) :
    (k : ℕ) → m ≤ k → K.Formula (Fin k)
  | 0, h => φ.relabel (Fin.castLE h)
  | k+1, h => if l : m ≤ k then
      (rankF O 0).relabel (fun _ => 0) ⊓ (extend O φ k l).relabel Fin.succ
    else φ.relabel (Fin.castLE h)

lemma extend_ok {O : K.Relations 2} {e : Fin n ≃ M} (h : Ordered O e)
    {m : ℕ} (φ : K.Formula (Fin m)) (P : ℕ → Prop)
    (hp : ∀ x : Fin m → Fin n, φ.Realize (e ∘ x) ↔ P (addr x))
    (hb : ∀ i, P i → i < n^m) (hm : m ≤ k) (x : Fin k → Fin n) :
    (extend O φ k hm).Realize (e ∘ x) ↔ P (addr x) := by
  induction k with
  | zero =>
    obtain rfl : m = 0 := by omega
    rw [extend,Formula.realize_relabel]
    exact hp x
  | succ k ih =>
    rw [extend]
    split
    · next l =>
      rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel,
        Function.comp_assoc, Function.comp_assoc,rank_ok h,ih,addr]
      change ((x 0).val = 0 ∧ P (addr (Fin.tail x))) ↔ _
      by_cases hx : (x 0).val = 0
      · simp [hx]
      · have hpos : 0 < n := Nat.zero_lt_of_lt (x 0).isLt
        have hh : n^m ≤ (x 0).val*n^k :=
          (Nat.pow_le_pow_right hpos l).trans (Nat.le_mul_of_pos_left _ (by omega))
        exact iff_of_false (fun g => hx g.1) (fun g => by have := hb _ g; omega)
    · obtain rfl : m = k+1 := by omega
      rw [Formula.realize_relabel]
      exact hp x

def chunkF (O : K.Relations 2) {m r : ℕ} (hm : m ≤ r)
    (φ : K.Formula (Fin m)) : Cell → K.Formula (Fin r)
  | none => ⊥
  | some none => (extend O (m := m) ⊤ r hm).not
  | some (some b) => extend O (if b then φ else φ.not) r hm

lemma chunk_ok {O : K.Relations 2} {e : Fin n ≃ M} (h : Ordered O e)
    {m r : ℕ} (hm : m ≤ r) (φ : K.Formula (Fin m)) (w : Word)
    (hw : w.length = n^m)
    (hp : ∀ x : Fin m → Fin n, φ.Realize (e ∘ x) ↔ w[addr x]? = some true)
    (a : Cell) (x : Fin r → Fin n) :
    (chunkF O hm φ a).Realize (e ∘ x) ↔ (chunk (n^r) w)[addr x]? = some a := by
  have ht := addr_lt x
  have eq : (chunk (n^r) w)[addr x]? =
      some (some w[addr x]?) := by
    unfold chunk
    by_cases l : addr x < w.length
    · rw [List.getElem?_append_left (by simpa),List.getElem?_map,List.getElem?_eq_getElem l]
      rfl
    · rw [List.getElem?_append_right (by simpa using le_of_not_gt l),List.length_map,List.getElem?_replicate,
        List.getElem?_eq_none (by omega), ite_eq_left (by omega)]
  rw [eq]
  rcases a with _|(_|b)
  · simp [chunkF]
  · rw [chunkF,Formula.realize_not,extend_ok h _ (fun i => i < n^m)
      (fun t => by simp [addr_lt t]) (fun _ => id)]
    simp [hw]
  · rw [chunkF,extend_ok h _ (fun i => w[i]? = some b) _ _]
    · simp
    · intro t
      have l := addr_lt t
      have j := hp t
      rw [List.getElem?_eq_getElem (by omega)] at j ⊢
      cases b <;> simp [j]
    · intro i hi
      rw [← hw]
      exact List.getElem?_eq_some_iff.mp hi |>.choose

def blockF (O : K.Relations 2) {r : ℕ} (j : ℕ) :
    List (K.Formula (Fin r)) → K.Formula (Fin (r+1))
  | [] => ⊥
  | φ::ps => ((rankF O j).relabel (fun _ => 0) ⊓ φ.relabel Fin.succ) ⊔ blockF O (j+1) ps

def BlockOK (e : Fin n ≃ M) (a : Cell) {r : ℕ} (φ : K.Formula (Fin r)) (l : List Cell) :=
  l.length = n^r ∧ ∀ x : Fin r → Fin n, φ.Realize (e ∘ x) ↔ l[addr x]? = some a

lemma block_ok {O : K.Relations 2} {e : Fin n ≃ M} (h : Ordered O e)
    {a : Cell} {r : ℕ} {ps : List (K.Formula (Fin r))} {ls : List (List Cell)}
    (hl : List.Forall₂ (BlockOK e a) ps ls) (j : ℕ) (x : Fin (r+1) → Fin n) :
    (blockF O j ps).Realize (e ∘ x) ↔
      j ≤ (x 0).val ∧ ls.flatten[((x 0).val-j)*n^r + addr (Fin.tail x)]? = some a := by
  induction hl generalizing j with
  | nil => simp [blockF]
  | @cons p l ps ls hp _ ih =>
    rw [blockF,Formula.realize_sup,Formula.realize_inf,Formula.realize_relabel,
      Formula.realize_relabel,Function.comp_assoc,Function.comp_assoc,rank_ok h,hp.2,ih,
      List.flatten_cons]
    change ((x 0).val = j ∧ l[addr (Fin.tail x)]? = some a ∨ _) ↔ _
    have ht := addr_lt (Fin.tail x)
    have he := hp.1
    rcases lt_trichotomy (x 0).val j with g|g|g
    · simp [show (x 0).val ≠ j by omega,show ¬j+1 ≤ (x 0).val by omega,not_le.mpr g]
    · simp [g,List.getElem?_append_left (show addr (Fin.tail x) < l.length by omega)]
    · have hm : ((x 0).val-j)*n^r = ((x 0).val-(j+1))*n^r+n^r := by
        rw [← Nat.succ_mul,show ((x 0).val-(j+1)).succ = (x 0).val-j by omega]
      simp only [ne_of_gt g,false_and,false_or,show j+1 ≤ (x 0).val from g,g.le,true_and]
      rw [hm,List.getElem?_append_right (by omega),he,
        show ((x 0).val-(j+1))*n^r+n^r+addr (Fin.tail x)-n^r =
          ((x 0).val-(j+1))*n^r+addr (Fin.tail x) by omega]

theorem wordFO : wordFO_type := by
  intro L K d s f O r k hr hk
  let rel := fun (a : Cell) (i : Fin d) => chunkF O (hr.2 i)
    ((f.onRelation (s i).2).formula var) a
  let forms := fun (a : Cell) =>
    chunkF O hr.1 ⊤ a :: chunkF O (Nat.zero_le r) ⊥ a ::
    ((List.finRange d).map (rel a) ++ [test (none = a)])
  let data := fun a => extend O (blockF O 0 (forms a)) k hk.le
  refine ⟨fun a => match a with
    | none => (Formula.iSup data).not
    | some c => data c, ?_⟩
  intro M inst n hn e ho b hb x a
  have pos : 0 < n := by omega
  let table := fun i : Fin d => (tableRows n (s i).1).map (b i)
  let cells := fun i => chunk (n^r) (table i)
  let ls := chunk (n^r) (List.replicate n true) :: chunk (n^r) [false] ::
    ((List.finRange d).map cells ++ [List.replicate (n^r) (none : Cell)])
  have he : ls.flatten = padded s r n b := by
    simp [ls,padded,List.append_assoc,cells,table,List.flatMap_def]
  have ok (c : Cell) : (data c).Realize (e ∘ x) ↔ (padded s r n b)[addr x]? = some c := by
    have hc {m} (hm : m ≤ r) (φ : K.Formula (Fin m)) (w : Word) (hw : w.length = n^m)
        (hp : ∀ t : Fin m → Fin n, φ.Realize (e ∘ t) ↔ w[addr t]? = some true) :
        BlockOK e c (chunkF O hm φ c) (chunk (n^r) w) :=
      ⟨chunkLen (hw.le.trans (Nat.pow_le_pow_right pos hm)),chunk_ok ho hm φ w hw hp c⟩
    have hl (l : List (Fin d)) : List.Forall₂ (BlockOK e c)
        (l.map (rel c) ++ [test (none = c)])
        (l.map cells ++ [List.replicate (n^r) none]) := by
      induction l with
      | nil =>
        refine .cons ⟨List.length_replicate,fun t => ?_⟩ .nil
        simp [addr_lt t]
      | cons i l ih =>
        refine .cons (hc (hr.2 i) _ (table i) (by simp [table,rowsLen]) ?_) ih
        intro t
        simp only [table,List.getElem?_map,rowsAt,Option.map_some,Option.some.injEq,hb,
          Formula.realize_rel,realize_var]
    have hall : List.Forall₂ (BlockOK e c) (forms c) ls := by
      refine .cons (hc hr.1 ⊤ _ (by simp) ?_)
        (.cons (hc (Nat.zero_le r) ⊥ _ (by simp) ?_) (hl _))
      · intro t
        have ht := addr_lt t
        simp only [pow_one] at ht
        simp [ht]
      · intro t; simp [addr]
    apply extend_ok ho _ (fun i => (padded s r n b)[i]? = some c) _ _ _ x
    · intro t
      rw [block_ok ho hall,he,addr,Nat.sub_zero]
      simp
    · intro i hi
      have l := (List.getElem?_eq_some_iff.mp hi).choose
      rw [(conversion s r hr).2.2 n pos b |>.2.2] at l
      rw [pow_succ']
      exact l.trans_le (Nat.mul_le_mul_right _ hn)
  cases a with
  | some c => exact ok c
  | none =>
    change (Formula.iSup data).not.Realize _ ↔ _
    simp only [Formula.realize_not,Formula.realize_iSup,ok]
    cases (padded s r n b)[addr x]? <;> simp

namespace Skip
variable (T : Machine)
abbrev DirState := State T.q × Fin 3
abbrev q := Fintype.card (DirState T)
abbrev a := Fintype.card (Letter T.a)
abbrev E := Fintype.equivFin (DirState T)
abbrev D := Fintype.equivFin (Letter T.a)
abbrev st (j : State T.q) (d : Fin 3) := number (E T) 2 (j,d)
-- Blanks use actual zero, gaps use 1. The other symbols are disjoint from both.
def sym (x : Letter T.a) : Letter (a T) := if x = 0 then 0 else number (D T) 3 x
def back := decode (D T) 3 (fun _ => 0)
@[simp] lemma back_sym (x : Letter T.a) : back T (sym T x) = x := by
  by_cases h : x = 0
  · subst x; simp [sym,back,decode]
  · simp [sym,h,back]
lemma nongap (x : Letter T.a) : sym T x ≠ 1 := by
  unfold sym
  split
  · simp
  · intro h
    have : 3 ≤ (number (D T) 3 x).val := Nat.le_add_left _ _
    rw [h] at this
    simp at this

def instr (i : Instruction T.q T.a) : Instruction (q T) (a T) :=
  (st T i.1 i.2.2,sym T i.2.1,i.2.2)

def row (j : State T.q) (d : Fin 3) (x : Letter (a T)) : List (Instruction (q T) (a T)) :=
  if x = 1 then [(st T j d,x,d)]
  else if j = 0 then [(0,x,1)]
  else if j = 1 then [(1,x,1)]
  else (instructions T j (back T x)).map (instr T)

abbrev U : Machine :=
  ⟨q T,a T,st T T.start 1,fun j x =>
    let z := decode (E T) 2 (fun _ => (T.start,1)) j
    row T z.1 z.2 x⟩

lemma instr_ne (j : State T.q) (x : Letter T.a) : instructions T j x ≠ [] := by
  unfold instructions instructions_value
  split
  · simp
  · split <;> simp

lemma active (j : State T.q) (d : Fin 3) (x : Letter (a T)) :
    instructions (U T) (st T j d) x = row T j d x := by
  have hr : row T j d x ≠ [] := by
    unfold row
    split_ifs <;> simp [instr_ne]
  unfold instructions instructions_value
  rw [ite_eq_right (live (E T) (j,d))]
  simp only [U,st,decode_number]
  split
  · contradiction
  · symm; assumption

lemma det (h : deterministic T) : deterministic (U T) := by
  intro j x
  have hs (z : DirState T) : ∃ i, row T z.1 z.2 x = [i] := by
    obtain ⟨i,hi⟩ := h z.1 (back T x)
    unfold row
    split_ifs <;> simp [hi]
  obtain ⟨i,hi⟩ := hs (decode (E T) 2 (fun _ => (T.start,1)) j)
  unfold instructions_value
  split
  · exact ⟨_,rfl⟩
  · change (U T).table j x = [i] at hi
    rw [hi]; exact ⟨_,rfl⟩

def bit (b : Option Bool) : Letter T.a :=
  match b with
  | none => 0
  | some false => 1
  | some true => 2

def read : Option Cell → Letter (a T)
  | none => 0
  | some x => match x.join with
    | none => 1
    | some b => sym T (bit T (some b))

structure Layout (l : List Cell) where
  loc : ℕ → ℕ
  mono : StrictMono loc
  bound : ∀ i, loc i ≤ i+l.length
  data : ∀ i, read T l[loc i]? = sym T (bit T (unpack l)[i]?)
  gaps : ∀ p, (∀ i, loc i ≠ p) → read T l[p]? = 1

lemma layout (l : List Cell) : Nonempty (Layout T l) := by
  induction l with
  | nil =>
    refine ⟨id,strictMono_id, by simp, ?_, ?_⟩
    · simp [unpack,read,bit,sym]
    · exact fun p h => False.elim (h p rfl)
  | cons x l ih =>
    obtain ⟨f,hf,hb,hd,hg⟩ := ih
    cases hx : x.join with
    | none =>
      have he : unpack (x::l) = unpack l := by simp [unpack,hx]
      refine ⟨fun i => f i+1,fun i j h => Nat.succ_lt_succ (hf h),
        fun i => by simp; have := hb i; omega,?_,?_⟩
      · intro i; rw [he,List.getElem?_cons_succ,hd]
      · rintro (_|p) h
        · simp [read,hx]
        · rw [List.getElem?_cons_succ]; exact hg p fun i e => h i (by rw [e])
    | some b =>
      have he : unpack (x::l) = b :: unpack l := by simp [unpack,hx]
      let g : ℕ → ℕ := fun i => Nat.casesOn i 0 (fun j => f j+1)
      have gz : g 0 = 0 := rfl
      have gs (i) : g (i+1) = f i+1 := rfl
      refine ⟨g,strictMono_nat_of_lt_succ ?_,?_,?_,?_⟩
      · rintro (_|i)
        · simp [gz,gs]
        · rw [gs,gs]; exact Nat.succ_lt_succ (hf (Nat.lt_succ_self _))
      · rintro (_|i)
        · simp [gz]
        · rw [gs,List.length_cons]; have := hb i; omega
      · rintro (_|i)
        · simp [gz,he,read,hx]
        · rw [gs,he,List.getElem?_cons_succ,List.getElem?_cons_succ,hd]
      · rintro (_|p) h
        · exact False.elim (h 0 gz)
        · rw [List.getElem?_cons_succ]; exact hg p fun i e => h (i+1) (by rw [gs,e])

variable {T}
def Good (c : Config T) (N : ℕ) (P : Prop) :=
  ∀ p : ℕ → Config T, p 0 = c → (∀ t, step T (p t) (p (t+1))) →
    halting T (p N) ∧ ((p N).state = 0 → P)

lemma goodStep (c : Config T) (N : ℕ) (P : Prop) :
    Good c (N+1) P ↔ ∀ y, step T c y → Good y N P := by
  constructor
  · intro h y hy p hp hs
    let r : ℕ → Config T := fun i => Nat.casesOn i c p
    apply h r rfl
    rintro (_|i)
    · change step T c (p 0); rwa [hp]
    · exact hs i
  · intro h p hp hs
    exact h (p 1) (hp ▸ hs 0 : step T c (p 1)) (fun i => p (i+1)) rfl (fun i => hs (i+1))

lemma goodInstr (c : Config T) (N : ℕ) (P : Prop) :
    Good c (N+1) P ↔ ∀ i ∈ instructions T c.state (c.tape c.pos), Good (execute T c i) N P := by
  rw [goodStep]
  constructor
  · exact fun h i hi => h _ ⟨_,hi,rfl⟩
  · rintro h _ ⟨i,hi,rfl⟩; exact h i hi

lemma traceExists (c : Config T) :
    ∃ p : ℕ → Config T, p 0 = c ∧ ∀ i, step T (p i) (p (i+1)) := by
  have h (x : Config T) : ∃ y, step T x y := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (instr_ne T x.state (x.tape x.pos))
    exact ⟨_,i,hi,rfl⟩
  choose f hf using h
  exact ⟨Nat.rec (motive := fun _ => Config T) c (fun _ => f),rfl,fun _ => hf _⟩

lemma stable {p : ℕ → Config T} (hs : ∀ i, step T (p i) (p (i+1)))
    {i j : ℕ} (hi : halting T (p i)) (hij : i ≤ j) : p j = p i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih => exact (step_absorbing T _ _ (ih.symm ▸ hi) (hs j)).trans ih

lemma goodHalt {c : Config T} (hc : halting T c) (N : ℕ) (P : Prop) :
    Good c N P ↔ (c.state = 0 → P) := by
  constructor
  · intro h
    obtain ⟨p,hp,hs⟩ := traceExists c
    have he := (stable hs (hp.symm ▸ hc : halting T (p 0)) (Nat.zero_le N)).trans hp
    have j := (h p hp hs).2
    rwa [he] at j
  · intro h p hp hs
    rw [stable hs (hp.symm ▸ hc : halting T (p 0)) (Nat.zero_le N),hp]
    exact ⟨hc,h⟩

variable {l : List Cell}
abbrev Tape (T : Machine) := ℕ → Letter (a T)
structure Represents (F : Layout T l) (c : Config T) (t : Tape T) : Prop where
  data : ∀ i, t (F.loc i) = sym T (c.tape i)
  gaps : ∀ p, (∀ i, F.loc i ≠ p) → t p = 1

def view (j : State T.q) (d : Fin 3) (p : ℕ) (t : Tape T) : Config (U T) :=
  ⟨st T j d,p,t⟩

lemma skipOne (j : State T.q) (d : Fin 3) (p : ℕ) (t : Tape T)
    (h : t p = 1) (N : ℕ) (P : Prop) :
    Good (view (T := T) j d p t) (N+1) P ↔ Good (view (T := T) j d (move p d) t) N P := by
  rw [goodInstr]
  simp only [view,active,row,h,↓reduceIte,List.mem_singleton,forall_eq]
  have he : (fun i => if i = p then (1 : Letter (a T)) else t i) = t := by
    funext i; split
    · next e => rw [e,h]
    · rfl
  unfold execute execute_value
  dsimp only
  rw [he]
  rfl

lemma seek {F : Layout T l} {c : Config T} {t : Tape T} (ht : Represents F c t)
    (j : State T.q) (d : Fin 3) (p u N : ℕ) (P : Prop)
    (hdir : (p < F.loc u → d = 2) ∧ (F.loc u < p → d = 0))
    (hgap : ∀ i, (p ≤ F.loc i ∧ F.loc i < F.loc u) ∨
        (F.loc u < F.loc i ∧ F.loc i ≤ p) → False)
    (hle : p ≤ F.loc u+N ∧ F.loc u ≤ p+N) :
    ∃ m, N ≤ m + (p - F.loc u) + (F.loc u - p) ∧
      (Good (view (T := T) j d p t) N P ↔ Good (view (T := T) j d (F.loc u) t) m P) := by
  induction N generalizing p with
  | zero =>
    obtain rfl : p = F.loc u := by omega
    exact ⟨0,by omega,Iff.rfl⟩
  | succ N ih =>
    by_cases he : p = F.loc u
    · subst p; exact ⟨N+1,by omega,Iff.rfl⟩
    have h : t p = 1 := ht.gaps p (fun i hi => hgap i (by omega))
    rw [skipOne j d p t h]
    rcases lt_or_gt_of_ne he with g|g
    · obtain rfl := hdir.1 g
      rw [show move p 2 = p+1 by simp [move] ]
      obtain ⟨m,hm,hh⟩ := ih (p+1) ⟨fun _ => rfl,fun _ => by omega⟩
        (fun i hi => hgap i (by omega)) (by omega)
      exact ⟨m,by omega,hh⟩
    · obtain rfl := hdir.2 g
      rw [show move p 0 = p-1 by simp [move] ]
      obtain ⟨m,hm,hh⟩ := ih (p-1) ⟨fun _ => by omega,fun _ => rfl⟩
        (fun i hi => hgap i (by omega)) (by omega)
      exact ⟨m,by omega,hh⟩

lemma motion (F : Layout T l) (hz : F.loc 0 = 0) (p : ℕ) (d : Fin 3) :
    let x := move (F.loc p) d
    let u := move p d
    ( (x < F.loc u → d = 2) ∧ (F.loc u < x → d = 0) ) ∧
    (∀ i, (x ≤ F.loc i ∧ F.loc i < F.loc u) ∨
        (F.loc u < F.loc i ∧ F.loc i ≤ x) → False) ∧
    (x - F.loc u) + (F.loc u - x) ≤ l.length := by
  have bounds (i : ℕ) : i ≤ F.loc i ∧ F.loc (i+1) ≤ i+1+l.length ∧
      F.loc i < F.loc (i+1) ∧ (∀ j, F.loc i < F.loc j → F.loc j < F.loc (i+1) → False) := by
    refine ⟨F.mono.id_le _,F.bound _,F.mono (Nat.lt_succ_self i),?_⟩
    intro j h g
    rw [F.mono.lt_iff_lt] at h g
    omega
  fin_cases d
  · cases p with
    | zero => simp [move,hz]; intros; omega
    | succ p =>
      have eq (i) : move i ⟨0,by decide⟩ = i-1 := rfl
      obtain ⟨lo,hi,lt,mid⟩ := bounds p
      simp only [eq,Nat.add_sub_cancel]
      refine ⟨⟨fun _ => by omega,fun _ => rfl⟩,?_,by omega⟩
      intro i h; exact mid i (by omega) (by omega)
  · simp [move]
  · have eq (i) : move i ⟨2,by decide⟩ = i+1 := by simp [move]
    simp only [eq]
    obtain ⟨lo,hi,lt,mid⟩ := bounds p
    refine ⟨⟨fun _ => rfl,fun _ => by omega⟩,?_,by omega⟩
    intro i h; exact mid i (by omega) (by omega)

def written (F : Layout T l) (c : Config T) (t : Tape T) (i : Instruction T.q T.a) : Tape T :=
  fun p => if p = F.loc c.pos then sym T i.2.1 else t p

lemma wrote {F : Layout T l} {c : Config T} {t : Tape T} (ht : Represents F c t)
    (i : Instruction T.q T.a) :
    Represents F (execute T c i) (written F c t i) := by
  constructor
  · intro j
    by_cases e : j = c.pos <;>
      simp [written,F.mono.injective.eq_iff,e,execute,execute_value,ht.data]
  · intro p h
    simp [written,Ne.symm (h c.pos),ht.gaps p h]

lemma haltedView {F : Layout T l} {c : Config T} {t : Tape T} (ht : Represents F c t)
    (d : Fin 3) (hc : halting T c) (m : ℕ) (P : Prop) :
    Good (view (T := T) c.state d (F.loc c.pos) t) (m+1) P ↔ (c.state = 0 → P) := by
  rw [goodInstr]
  rcases hc with h|h
  · simp only [view,active,ht.data,row,nongap,↓reduceIte,h,List.mem_singleton,forall_eq]
    rw [goodHalt (Or.inl rfl)]
    simp [execute,execute_value]
  · simp only [view,active,ht.data,row,nongap,↓reduceIte,h,one_ne_zero,List.mem_singleton,forall_eq]
    rw [goodHalt (Or.inr rfl)]
    simp [execute,execute_value]

lemma transfer {F : Layout T l} (hz : F.loc 0 = 0) {c : Config T} {t : Tape T}
    (ht : Represents F c t) (d : Fin 3) (P : Prop) (n m : ℕ)
    (hs : Good c n True) (hm : n*(l.length+1) < m) :
    Good c n P ↔ Good (view (T := T) c.state d (F.loc c.pos) t) m P := by
  induction n generalizing c t d m with
  | zero =>
    obtain ⟨p,hp,j⟩ := traceExists c
    have hc := (hs p hp j).1
    rw [hp] at hc
    cases m with
    | zero => omega
    | succ m => rw [goodHalt hc,haltedView ht d hc]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      by_cases hc : halting T c
      · rw [goodHalt hc,haltedView ht d hc]
      have h0 : c.state ≠ 0 := fun h => hc (.inl h)
      have h1 : c.state ≠ 1 := fun h => hc (.inr h)
      rw [goodInstr] at hs
      rw [goodInstr,goodInstr]
      simp only [view,active,ht.data,row,nongap,h0,h1,↓reduceIte,back_sym,
        List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
      rw [Nat.succ_mul] at hm
      apply forall_congr'
      intro i
      apply forall_congr'
      intro hi
      obtain ⟨hd,hg,hl⟩ := motion F hz c.pos i.2.2
      obtain ⟨u,hu,he⟩ := seek (wrote ht i) i.1 i.2.2 (move (F.loc c.pos) i.2.2)
        (move c.pos i.2.2) m P hd hg (by omega)
      exact (ih (wrote ht i) i.2.2 u (hs i hi) (by omega)).trans he.symm

lemma goodAccept {c : Config T} (N : ℕ) (hs : Good c N True) :
    (¬Good c N False) ↔ ∃ p : ℕ → Config T, (p 0 = c ∧
      ∀ i, step T (p i) (p (i+1))) ∧ (p N).state = 0 := by
  constructor
  · intro h
    by_contra he
    exact h fun p hp j => ⟨(hs p hp j).1,fun g => he ⟨p,⟨hp,j⟩,g⟩⟩
  · rintro ⟨p,⟨hp,j⟩,g⟩ h
    exact (h p hp j).2 g

lemma original {w : Word} (N : ℕ) (hs : Good (initial T w) N True) :
    accepts T w ↔ ¬Good (initial T w) N False := by
  rw [goodAccept N hs]
  constructor
  · rintro ⟨p,hp,t,ht⟩
    refine ⟨p,hp,?_⟩
    rcases le_total t N with h|h
    · rw [stable hp.2 (Or.inl ht : halting T (p t)) h,ht]
    · rw [stable hp.2 (hs p hp.1 hp.2).1 h] at ht
      exact ht
  · rintro ⟨p,hp,h⟩
    exact ⟨p,hp,N,h⟩

lemma headBound {p : ℕ → Config T} (hp : (p 0).pos = 0)
    (hs : ∀ i, step T (p i) (p (i+1))) (i : ℕ) : (p i).pos ≤ i := by
  induction i with
  | zero => exact hp.le
  | succ i ih =>
    obtain ⟨j,_,e⟩ := hs i
    rw [← e]
    simp only [execute_value]
    split_ifs <;> omega

lemma runBound {N B : ℕ} (hp : 0 < B) (hh : read T l[0]? ≠ 1)
    (hs : Good (initial T (unpack l)) N True) (hm : N*(l.length+1) < B-1) :
    (∀ p, loaded (U T) (read T) l p →
      (∃ i < B, halting (U T) (p i)) ∧ ∀ i, (p i).pos < B) ∧
    (accepts T (unpack l) ↔ ∃ p, loaded (U T) (read T) l p ∧ (p (B-1)).state = 0) := by
  obtain ⟨F⟩ := layout T l
  have hz : F.loc 0 = 0 := by
    by_contra h
    exact hh (F.gaps 0 fun i hi => h (Nat.eq_zero_of_le_zero ((F.mono.monotone (Nat.zero_le i)).trans hi.le)))
  let t : Tape T := fun i => read T l[i]?
  have ht : Represents F (initial T (unpack l)) t := ⟨F.data,F.gaps⟩
  let c : Config (U T) := ⟨(U T).start,0,t⟩
  have eq (P : Prop) : Good (initial T (unpack l)) N P ↔ Good c (B-1) P := by
    have h := transfer hz ht 1 P N (B-1) hs hm
    change Good _ _ _ ↔ Good (view (T := T) T.start 1 (F.loc 0) t) _ _ at h
    rw [hz] at h
    exact h
  have hj := (eq True).mp hs
  constructor
  · intro p h
    have ha := (hj p h.1 h.2).1
    refine ⟨⟨B-1,by omega,ha⟩,fun i => ?_⟩
    have g := headBound (p := p) (by rw [h.1]) h.2
    rcases le_total i (B-1) with l|l
    · exact (g i).trans_lt (by omega)
    · rw [stable h.2 ha l]
      exact (g _).trans_lt (by omega)
  · rw [original N hs,eq,goodAccept _ hj]
    rfl

end Skip

lemma largePower {f : ℕ → ℕ} (hf : poly f) (r d : ℕ) :
    ∃ k N, r+1 < k ∧ d+3 ≤ N ∧ ∀ n ≥ N, f n < n^k := by
  obtain ⟨c,m,h⟩ := hf
  refine ⟨2*m+r+2,c+d+3,by omega,by omega,?_⟩
  intro n hn
  have pos : 0 < n := by omega
  have h2 : n+1 ≤ n^2 := by
    rw [pow_two]
    have := Nat.mul_le_mul_left n (show 2 ≤ n by omega)
    omega
  calc
    f n ≤ c*(n+1)^m := h n
    _ ≤ c*(n^2)^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
    _ < n*(n^2)^m := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (Nat.pow_pos pos))
    _ = n^(2*m+1) := by rw [pow_succ' n (2*m),pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right pos (by omega)

theorem simulation : simulation_type := by
  intro L d s T h
  obtain ⟨c,m,hc⟩ := h
  let r := 1 + (arities s).sum
  have hr : Ample s r := by
    refine ⟨Nat.le_add_right _ _,fun i => ?_⟩
    have hi : (s i).1 ∈ arities s := List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _ hi).trans (Nat.le_add_left _ _)
  let size := fun n => (d+3)*n^r
  have ps : poly size := pMul (polyOps.1 _) (powerPoly r)
  have pt : poly (fun n => c*(n+1)^m) := ⟨c,m,fun _ => le_rfl⟩
  have time := (polyOps.2.2 _ _ pt ps).2.2.1
  obtain ⟨k,N,hrk,hd,hN⟩ := largePower
    (pAdd (pAdd (pMul time (pAdd ps (polyOps.1 1))) (polyOps.1 1)) ps) r d
  refine ⟨r,k,N,Skip.U T,Skip.read T,hr,hrk,hd,rfl,Skip.det T,?_⟩
  intro n hn hNn b
  obtain ⟨_,hu,hl⟩ := (conversion s r hr).2.2 n hn b
  let l := padded s r n b
  have he : l.length = size n := hl
  have bound : c*(size n+1)^m*(size n+1)+1+size n < n^k := hN n hNn
  have hfirst : Skip.read T l[0]? ≠ 1 := by
    unfold l padded chunk
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.replicate_succ,List.map_cons,List.cons_append,List.getElem?_cons_zero]
      exact Skip.nongap T _
  have hs : Skip.Good (initial T (unpack l)) (c*(size n+1)^m) True := by
    intro p hp hj
    obtain ⟨i,hi,ha⟩ := hc (unpack l) p ⟨hp,hj⟩
    have le : (unpack l).length ≤ size n := ((conversion s r hr).2.1 l).trans he.le
    rw [Skip.stable hj ha (hi.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.succ_le_succ le) m)))]
    exact ⟨ha,fun _ => trivial⟩
  have hu' : unpack l = structureCode_value s n hn b := hu
  rw [← hu']
  exact ⟨hl.trans_lt (show size n < n^k by omega),Skip.runBound (Nat.pow_pos hn)
    hfirst hs (by rw [he]; omega)⟩

end
end JointFoundations.FND03.PolyInput
