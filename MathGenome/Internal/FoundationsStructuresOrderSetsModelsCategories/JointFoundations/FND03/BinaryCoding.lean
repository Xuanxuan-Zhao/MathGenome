import Mathlib.Data.Fintype.Sigma
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Effective
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.BinaryCoding

/-!
The compiler emits prefix words. Codes witnesses that a word comes from an
actual bounded formula and describes its meaning for every interpretation
of the chosen edge. Levels below N hold tags, followed by source variables.
Record and slot witnesses use the next two levels locally.

Level zero tags the domain. Block j = 0 tags records and block j + 1
tags slot j. Reserving a rectangular array up to the sum of arities
can leave unused tags. Each is given its own isolated vertex.

The model construction allocates potential records for all tuples.
Only true tuples get a record-tag edge, so the other records cannot
serve as witnesses, even when the list of slot requirements is empty.
-/

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Specs.JointFoundations.FND03
namespace JointFoundations.FND03
namespace Binary
open Effective Primrec
universe u v u' v'
variable {L : Language.{u,v}} [L.IsRelational] {d : ℕ}
variable {K : Language.{u',v'}} [K.IsRelational] {e : ℕ}

variable {n k : ℕ} {G M : Type}
def tag (d r j : ℕ) := d*j+r+1
def count (xs : List ℕ) := xs.length * (xs.sum+1)+1

theorem tag_inj {r r' i j : ℕ} (hr : r < d) (hs : r' < d)
    (h : tag d r i = tag d r' j) : r = r' ∧ i = j := by
  unfold tag at h
  rcases lt_trichotomy i j with a|a|a
  · have := Nat.mul_le_mul_left d a
    rw [Nat.mul_succ] at this
    omega
  · subst j; omega
  · have := Nat.mul_le_mul_left d a
    rw [Nat.mul_succ] at this
    omega

variable (s : Listing L d)
omit [L.IsRelational] in
theorem bound (R : L.Relations k) {j : ℕ} (hj : j ≤ k) :
    tag d (s.symm ⟨k,R⟩).val j < count (signatureList s) := by
  have h : k ∈ signatureList s := List.mem_map.mpr
    ⟨s.symm ⟨k,R⟩,by simp,by simp⟩
  have le : k ≤ (signatureList s).sum := List.single_le_sum (fun x _ => Nat.zero_le x) _ h
  have := Nat.mul_le_mul_left d (hj.trans le)
  unfold tag count
  rw [show (signatureList s).length = d by simp [signatureList], Nat.mul_succ]
  omega

def arr (p q : Word) := fieldBits 3 ++ p ++ q
def negw (p : Word) := arr p (fieldBits 0)
def both (p q : Word) := negw (arr p (negw q))
def univ (p : Word) := fieldBits 4 ++ p
def somew (p : Word) := negw (univ (negw p))
def edge (b i j : ℕ) := fieldBits 2 ++ fieldBits b ++ (fieldBits i ++ fieldBits j)
def same (i j : ℕ) := fieldBits 1 ++ fieldBits i ++ fieldBits j
def restrictEnv (n : ℕ) (a : ℕ → G) := fun i : Fin n => a i.val
theorem extend (a : ℕ → G) (x : G) :
    Fin.snoc (restrictEnv n a) x = restrictEnv (n+1) (Function.update a n x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]; simp [restrictEnv]
  · rw [Fin.snoc_castSucc]; exact (Function.update_of_ne j.isLt.ne _ _).symm

variable {t : Listing K e} {E : K.Relations 2}
def adj (E : K.Relations 2) [K.Structure G] (x y : G) := RelMap E ![x,y]
abbrev Sem := ∀ G : Type, (G → G → Prop) → (ℕ → G) → Prop
def Codes (t : Listing K e) (E : K.Relations 2) (n : ℕ) (w : Word) (P : Sem) :=
  ∃ p : K.BoundedFormula Empty n, w = formulaBits t p ∧
    ∀ (G : Type) [K.Structure G] (a : ℕ → G),
      p.Realize default (restrictEnv n a) ↔ P G (adj E) a
variable {w z : Word} {P Q : Sem}
theorem Codes.imp (h : Codes t E n w P) (g : Codes t E n z Q) :
    Codes t E n (arr w z) (fun G A a => P G A a → Q G A a) := by
  obtain ⟨p,rfl,hp⟩ := h
  obtain ⟨q,rfl,hq⟩ := g
  exact ⟨p.imp q,by rw [formulaBits]; rfl,fun G _ a => imp_congr (hp G a) (hq G a)⟩

theorem Codes.and (h : Codes t E n w P) (g : Codes t E n z Q) :
    Codes t E n (both w z) (fun G A a => P G A a ∧ Q G A a) := by
  obtain ⟨p,rfl,hp⟩ := h
  obtain ⟨q,rfl,hq⟩ := g
  refine ⟨p ⊓ q,?_,fun G _ a => BoundedFormula.realize_inf.trans (and_congr (hp G a) (hq G a))⟩
  change _ = formulaBits t ((p.imp (q.imp .falsum)).imp .falsum)
  simp only [formulaBits,both,negw,arr]

theorem Codes.ex (h : Codes t E (n+1) w P) :
    Codes t E n (somew w) (fun G A a => ∃ x, P G A (Function.update a n x)) := by
  obtain ⟨p,rfl,hp⟩ := h
  refine ⟨p.ex,?_,?_⟩
  · simp only [formulaBits,somew,negw,arr,univ]
  · intro G _ a
    rw [BoundedFormula.realize_ex]
    exact exists_congr fun x => by rw [extend,hp]

theorem Codes.all (h : Codes t E (n+1) w P) :
    Codes t E n (univ w) (fun G A a => ∀ x, P G A (Function.update a n x)) := by
  obtain ⟨p,rfl,hp⟩ := h
  refine ⟨p.all,by rw [formulaBits]; rfl,?_⟩
  intro G _ a
  rw [BoundedFormula.realize_all]
  exact forall_congr' fun x => by rw [extend,hp]

def idx (t : Listing K e) (E : K.Relations 2) := (t.symm ⟨2,E⟩).val
def vr (K : Language.{u',v'}) {i : ℕ} (h : i < n) : K.Term (Empty ⊕ Fin n) :=
  .var (.inr ⟨i,h⟩)
theorem edgeOK {i j : ℕ} (hi : i < n) (hj : j < n) :
    Codes t E n (edge (idx t E) i j) (fun _ A a => A (a i) (a j)) := by
  refine ⟨.rel E ![vr K hi,vr K hj],?_,?_⟩
  · rw [formulaBits,show List.finRange 2 = [0,1] by decide]
    change _ = _ ++ (fieldBits i ++ (fieldBits j ++ []))
    rw [List.append_nil]; rfl
  · intro G _ a
    unfold adj
    rw [BoundedFormula.Realize]
    apply iff_of_eq
    congr 1
    funext l
    exact Fin.cases rfl (fun i => by rw [show i = 0 from Subsingleton.elim ..]; rfl) l


theorem Codes.change (h : Codes t E n w P) (he : ∀ G A a, P G A a ↔ Q G A a) :
    Codes t E n w Q := by
  rwa [show Q = P by funext G A a; exact propext (he G A a).symm]

def conj (ws : List Word) := ws.foldr both (negw (fieldBits 0))
theorem conjOK {I : Type} (l : List I) (f : I → Word) (R : I → Sem)
    (h : ∀ i, Codes t E n (f i) (R i)) :
    Codes t E n (conj (l.map f)) (fun G A a => ∀ i ∈ l, R i G A a) := by
  induction l with
  | nil =>
    refine ⟨(.imp .falsum .falsum),?_,?_⟩
    · simp [conj,negw,arr,formulaBits]
    · simp [BoundedFormula.Realize]
  | cons x l ih =>
    exact ((h x).and ih).change (by simp)

def slot (b d r n j x : ℕ) :=
  somew (both (edge b n (n+1))
    (both (edge b (n+1) (tag d r (j+1))) (edge b (n+1) x)))
def rho (b d r n off : ℕ) (args : List ℕ) :=
  somew (both (edge b n (tag d r 0)) (conj ((List.range args.length).map fun j =>
    slot b d r n j (off + args.getD j 0))))
def readsTuple (A : G → G → Prop) (a : ℕ → G) (d r : ℕ) (x : Fin k → G) :=
  ∃ u, A u (a (tag d r 0)) ∧ ∀ j : Fin k, ∃ y, A u y ∧
    A y (a (tag d r (j.val+1))) ∧ A y (x j)

def N := count (signatureList s)
omit [L.IsRelational] in
theorem rhoOK (R : L.Relations k) (x : Fin k → Fin n) :
    Codes t E (N s + n)
      (rho (idx t E) d (s.symm ⟨k,R⟩).val (N s+n) (N s)
        ((List.finRange k).map fun j => (x j).val))
      (fun _ A a => readsTuple A a d (s.symm ⟨k,R⟩).val (fun j => a (N s+(x j).val))) := by
  let r := (s.symm ⟨k,R⟩).val
  let m := N s+n
  have ht (i : ℕ) (h : i ≤ k) : tag d r i < m :=
    lt_of_lt_of_le (bound s R h) (Nat.le_add_right _ _)
  have hx (j : Fin k) : N s+(x j).val < m := Nat.add_lt_add_left (x j).isLt _
  let f (j : Fin k) := slot (idx t E) d r m j.val (N s+(x j).val)
  let P' (j : Fin k) : Sem := fun _ A a => ∃ y, A (a m) y ∧
    A y (a (tag d r (j.val+1))) ∧ A y (a (N s+(x j).val))
  have hf (j : Fin k) : Codes t E (m+1) (f j) (P' j) := by
    have h := ht (j.val+1) j.isLt
    refine ((edgeOK (i := m) (j := m+1) (by omega) (by omega)).and
      ((edgeOK (j := tag d r (j.val+1)) (by omega) (by omega)).and
      (edgeOK (j := N s+(x j).val) (by omega) (by have := hx j; omega)))).ex.change ?_
    simp [P',
      Function.update_of_ne (show tag d r (j.val+1) ≠ m+1 by omega),
      Function.update_of_ne (show N s+(x j).val ≠ m+1 by have := hx j; omega)]
  have he : (List.range k) = (List.finRange k).map Fin.val := by
    apply List.ext_getElem <;> simp
  unfold rho
  rw [List.length_map,List.length_finRange,he,List.map_map]
  have he' : (fun j : Fin k => slot (idx t E) d r m j.val
      (N s+((List.finRange k).map fun j => (x j).val).getD j.val 0)) = f := by
    funext j; simp [f,List.getD]
  rw [Function.comp_def,he']
  refine ((edgeOK (i := m) (Nat.lt_succ_self _) (Nat.lt_succ_of_lt (ht 0 (Nat.zero_le _)))).and
    (conjOK _ f P' hf)).ex.change ?_
  intro G A a
  dsimp only [P',readsTuple]
  apply exists_congr
  intro u
  rw [Function.update_of_ne (ht 0 (Nat.zero_le _)).ne,Function.update_self]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  simp [Function.update_of_ne (ht _ j.isLt).ne, Function.update_of_ne (hx j).ne]

  rfl

def vi : L.Term (Empty ⊕ Fin n) → Fin n
  | .var (.inr i) => i
  | .var (.inl i) => nomatch i
  | .func f _ => isEmptyElim f
theorem vb (x : L.Term (Empty ⊕ Fin n)) :
    variableBits x = fieldBits (vi x).val := by
  cases x with
  | var i => rcases i with i|i; exact isEmptyElim i; rfl
  | func f _ => exact isEmptyElim f

def meaning : ∀ {n}, L.BoundedFormula Empty n → Sem
  | _, .falsum => fun _ _ _ => False
  | _, .equal x y => fun _ _ a => a (N s+(vi x).val) = a (N s+(vi y).val)
  | _, .rel R ts => fun _ A a => readsTuple A a d (s.symm ⟨_,R⟩).val
      (fun j => a (N s+(vi (ts j)).val))
  | _, .imp p q => fun G A a => meaning p G A a → meaning q G A a
  | n, .all p => fun G A a => ∀ x, A x (a 0) → meaning p G A (Function.update a (N s+n) x)

def right (xs : List ℕ) (n : ℕ) (w : Word) := (cut xs w.length (n,w)).getD []
/-- The first two queries handle implication. The last enters a binder.
Only the needed answers are used, and fuel bounds all queries. -/
def children (xs : List ℕ) (x : Query) : List Query :=
  [(x.1,rest x.2),(x.1,right xs x.1 (rest x.2)),(x.1+1,rest x.2)]
def join (b : ℕ) (xs : List ℕ) (x : Query) (ws : List Word) :=
  let m := count xs+x.1
  let u := rest x.2
  let r := first u
  if first x.2 = 1 then same (count xs+r) (count xs+first (rest u))
  else if first x.2 = 2 then rho b xs.length r m (count xs)
    (readFields (rest u) (xs.getD r 0))
  else if first x.2 = 3 then arr (ws.getD 0 []) (ws.getD 1 [])
  else if first x.2 = 4 then univ (arr (edge b m 0) (ws.getD 2 []))
  else fieldBits 0
def translate (b : ℕ) (xs : List ℕ) : ℕ → Query → Word
  | 0, _ => []
  | m+1, x => join b xs x ((children xs x).map (translate b xs m))

theorem readArgs (ts : Fin k → L.Term (Empty ⊕ Fin n)) (v : Word) :
    readFields (((List.finRange k).flatMap fun i => variableBits (ts i)) ++ v) k =
      (List.finRange k).map fun i => (vi (ts i)).val := by
  have h := read_fields ((List.finRange k).map fun i => (vi (ts i)).val) v
  simpa only [fields,List.flatMap_map,List.length_map,List.length_finRange,vb] using h

theorem transOK (p : L.BoundedFormula Empty n) (v : Word) (m : ℕ)
    (hm : (formulaBits s p).length ≤ m) :
    Codes t E (N s+n)
      (translate (idx t E) (signatureList s) m (n,formulaBits s p ++ v)) (meaning s p) := by
  induction p generalizing v m with
  | falsum =>
    cases m
    · simp [formulaBits,fieldBits] at hm
    · refine ⟨.falsum,by simp [translate,join,formulaBits],?_⟩
      simp [meaning,BoundedFormula.Realize]
  | @equal n x y =>
    cases m
    · simp [formulaBits,fieldBits] at hm
    · refine ⟨.equal (vr K (Nat.add_lt_add_left (vi x).isLt (N s)))
        (vr K (Nat.add_lt_add_left (vi y).isLt (N s))),?_,?_⟩
      · simp [translate,join,formulaBits,vb x,vb y,List.append_assoc,same,N]; rfl
      · intro G _ a; rw [meaning]; rfl
  | @rel n k R ts =>
    cases m
    · simp [formulaBits,fieldBits] at hm
    · have ha : (signatureList s).getD (s.symm ⟨k,R⟩).val 0 = k := by rw [arityAt]; simp
      simp only [translate,join,formulaBits,List.append_assoc,first_field,rest_field,
        show (2:ℕ) ≠ 1 by decide,↓reduceIte,ha,readArgs,meaning]
      rw [show (signatureList s).length = d by simp [signatureList] ]
      exact rhoOK s R (fun i => vi (ts i))
  | @imp n p q hp hq =>
    simp [formulaBits,fieldBits] at hm
    cases m with
    | zero => omega
    | succ m =>
      have hr : right (signatureList s) n (formulaBits s p ++ (formulaBits s q ++ v)) =
          formulaBits s q ++ v := by rw [right,completeCut s p _ _ (by simp)]; rfl
      simp only [translate,join,children,formulaBits,List.append_assoc,first_field,rest_field,
        show (3:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 2 by decide,↓reduceIte,hr,List.map_cons,meaning]
      exact (hp (formulaBits s q ++ v) m (by omega)).imp (hq v m (by omega))
  | @all n p hp =>
    simp [formulaBits,fieldBits] at hm
    cases m with
    | zero => omega
    | succ m =>
      simp only [translate,join,children,formulaBits,List.append_assoc,first_field,rest_field,
        show (4:ℕ) ≠ 1 by decide,show (4:ℕ) ≠ 2 by decide,show (4:ℕ) ≠ 3 by decide,
        ↓reduceIte,List.map_cons,meaning]
      have h := hp v m (by omega)
      refine ((edgeOK (i := N s+n) (j := 0) (Nat.lt_succ_self _) (Nat.succ_pos _)).imp h).all.change ?_
      have h0 : 0 < N s+n := by unfold N count; omega
      simp [Function.update_of_ne h0.ne]


theorem vi_realize [L.Structure M] (x : L.Term (Empty ⊕ Fin n)) (b : Fin n → M) :
    x.realize (Sum.elim default b) = b (vi x) := by
  cases x with
  | var i => rcases i with i|i; exact isEmptyElim i; rfl
  | func f _ => exact isEmptyElim f

/-- The image of f is exactly the interpreted domain. This lets the same
induction apply to the subtype in a decoded graph and to the object
summand of a graph constructed from a source model. -/
structure Represents [L.Structure M] (A : G → G → Prop) (a : ℕ → G) (f : M → G) : Prop where
  inj : Function.Injective f
  dom : ∀ x, A x (a 0) ↔ ∃ y, f y = x
  rel : ∀ {k} (R : L.Relations k) (x : Fin k → M),
    readsTuple A a d (s.symm ⟨k,R⟩).val (f ∘ x) ↔ RelMap R x

theorem correct [L.Structure M] {A : G → G → Prop} {a : ℕ → G} {f : M → G}
    (h : Represents s A a f) (p : L.BoundedFormula Empty n)
    (b : Fin n → M) (c : ℕ → G) (hc : ∀ i < N s, c i = a i)
    (hb : ∀ i : Fin n, c (N s+i.val) = f (b i)) :
    meaning s p G A c ↔ p.Realize default b := by
  induction p generalizing c with
  | falsum => rw [meaning,BoundedFormula.Realize]
  | equal x y =>
    simp only [meaning,BoundedFormula.Realize,vi_realize,hb,h.inj.eq_iff]
  | @rel n k R ts =>
    rw [meaning,BoundedFormula.Realize]
    simp only [readsTuple,hb,hc _ (bound s R (Nat.zero_le _)),
      hc _ (bound s R (j := _ + 1) (Fin.isLt _)),vi_realize]
    exact h.rel R (fun i => b (vi (ts i)))
  | imp p q hp hq =>
    simp only [meaning,BoundedFormula.Realize,hp b c hc hb,hq b c hc hb]
  | @all n p hp =>
    simp only [meaning,BoundedFormula.Realize,hc 0 (by unfold N count; omega)]
    have step (y : M) := hp (Fin.snoc b y) (Function.update c (N s+n) (f y))
      (fun i hi => by rw [Function.update_of_ne (by omega),hc i hi])
      (by
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last,Fin.val_last,Function.update_self]
        · rw [Fin.snoc_castSucc,Fin.val_castSucc,Function.update_of_ne (by omega),hb])
    constructor
    · exact fun g y => (step y).mp (g _ ((h.dom _).mpr ⟨y,rfl⟩))
    · intro g x hx
      obtain ⟨y,rfl⟩ := (h.dom x).mp hx
      exact (step y).mpr (g y)

@[instance_reducible] def decode (A : G → G → Prop) (a : ℕ → G) : L.Structure {x // A x (a 0)} where
  RelMap := fun {_} R xs => readsTuple A a d (s.symm ⟨_,R⟩).val (Subtype.val ∘ xs)

theorem decoded (A : G → G → Prop) (a : ℕ → G) :
    letI := decode s A a
    Represents s A a (Subtype.val : {x // A x (a 0)} → G) := by
  let := decode s A a
  exact ⟨Subtype.val_injective,fun x => ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.prop⟩,
    fun _ _ => Iff.rfl⟩


abbrev Rec (M : Type) := Σ i : Fin d, Fin (s i).1 → M
abbrev Posn (M : Type) := Σ r : Rec s M, Fin (s r.1).1
abbrev Vertex (M : Type) := Fin (N s) ⊕ M ⊕ Rec s M ⊕ Posn s M
def label (i : ℕ) : Vertex s M :=
  .inl (if h : i < N s then ⟨i,h⟩ else ⟨0,by unfold N count; omega⟩)
def obj (x : M) : Vertex s M := .inr (.inl x)
def recV (r : Rec s M) : Vertex s M := .inr (.inr (.inl r))
def posV (p : Posn s M) : Vertex s M := .inr (.inr (.inr p))

omit [L.IsRelational] in
theorem labelEq {i j : ℕ} (hi : i < N s) (hj : j < N s) :
    label s (M := M) i = label s j ↔ i = j := by
  simp [label,hi,hj,Fin.ext_iff]

omit [L.IsRelational] in
theorem tagLT (i : Fin d) {j : ℕ} (hj : j ≤ (s i).1) :
    tag d i.val j < N s := by
  have h := bound s (s i).2 hj
  rw [Sigma.eta,s.symm_apply_apply] at h
  exact h

def graph [L.Structure M] (u v : Vertex s M) : Prop :=
  (∃ x, u = obj s x ∧ v = label s 0) ∨
  (∃ r : Rec s M, u = recV s r ∧ v = label s (tag d r.1.val 0) ∧
    RelMap (s r.1).2 r.2) ∨
  (∃ p : Posn s M, u = recV s p.1 ∧ v = posV s p) ∨
  (∃ p : Posn s M, u = posV s p ∧ v = label s (tag d p.1.1.val (p.2.val+1))) ∨
  (∃ p : Posn s M, u = posV s p ∧ v = obj s (p.1.2 p.2))

omit [L.IsRelational] in
theorem tagged [L.Structure M] (u : Vertex s M) {j : ℕ} (hj : j < N s) :
    graph s u (label s j) ↔
    (∃ x, u = obj s x ∧ j = 0) ∨
    (∃ r : Rec s M, u = recV s r ∧ j = tag d r.1.val 0 ∧ RelMap (s r.1).2 r.2) ∨
    (∃ p : Posn s M, u = posV s p ∧ j = tag d p.1.1.val (p.2.val+1)) := by
  have h0 : 0 < N s := by omega
  have h (p : Posn s M) := labelEq (M := M) s hj (tagLT s p.1.1 (j := p.2.val+1) p.2.isLt)
  have g (i : Fin d) := labelEq (M := M) s hj (tagLT s i (Nat.zero_le _))
  have hp (p : Posn s M) : label s j ≠ posV s p := by simp [label,posV]
  have ho (x : M) : label s j ≠ obj s x := by simp [label,obj]
  simp only [graph,hp,ho,and_false,exists_false,false_or,or_false,
    labelEq s hj h0,g,h]

omit [L.IsRelational] in
theorem graphRel [L.Structure M] (i : Fin d) (x : Fin (s i).1 → M) :
    readsTuple (graph s) (label s) d i.val (obj s ∘ x) ↔ RelMap (s i).2 x := by
  constructor
  · rintro ⟨u,hu,hy⟩
    rw [tagged s u (tagLT s i (Nat.zero_le _))] at hu
    rcases hu with ⟨_,_,h⟩|⟨⟨l,z⟩,rfl,h,hz⟩|⟨p,_,h⟩
    · simp [tag] at h
    · have hil : i = l := Fin.ext (tag_inj i.isLt l.isLt h).1
      subst l
      suffices z = x by subst x; exact hz
      funext j
      obtain ⟨y,he,ht,hx⟩ := hy j
      rw [tagged s y (tagLT s i (j := j.val+1) j.isLt)] at ht
      rcases ht with ⟨_,_,h'⟩|⟨r,_,h',_⟩|⟨⟨r,k⟩,rfl,h'⟩
      · simp [tag] at h'
      · have := (tag_inj i.isLt r.1.isLt h').2
        omega
      · have hr : (⟨i,z⟩ : Rec s M) = r := by
          simpa [graph,obj,recV,posV,label] using he
        subst r
        have hj : j = k := Fin.ext (Nat.succ.inj (tag_inj i.isLt i.isLt h').2)
        subst k
        have hxx : x j = z j := by simpa [graph,obj,recV,posV,label] using hx
        exact hxx.symm
    · have := (tag_inj i.isLt p.1.1.isLt h).2
      omega
  · intro h
    let r : Rec s M := ⟨i,x⟩
    refine ⟨recV s r, .inr (.inl ⟨r,rfl,rfl,h⟩),fun j => ?_⟩
    let p : Posn s M := ⟨r,j⟩
    exact ⟨posV s p,.inr (.inr (.inl ⟨p,rfl,rfl⟩)),
      .inr (.inr (.inr (.inl ⟨p,rfl,rfl⟩))),.inr (.inr (.inr (.inr ⟨p,rfl,rfl⟩)))⟩


omit [L.IsRelational] in
theorem represented [L.Structure M] :
    Represents s (graph s) (label s) (obj s (M := M)) := by
  constructor
  · intro x y h
    simpa [obj] using h
  · intro u
    rw [tagged s u (show 0 < N s by unfold N count; omega)]
    simp [tag]
    exact exists_congr fun _ => eq_comm
  · intro k R x
    have h (r : Σ k, L.Relations k) (y : Fin r.1 → M) :
        readsTuple (graph s) (label s) d (s.symm r).val (obj s ∘ y) ↔ RelMap r.2 y := by
      obtain ⟨i,rfl⟩ := s.surjective r
      rw [s.symm_apply_apply]
      exact graphRel s i y
    exact h ⟨k,R⟩ x

@[instance_reducible] def expand (K : Language.{u',v'}) [K.IsRelational] (A : G → G → Prop) :
    K.Structure G where
  RelMap := fun {n} _ x => if h : n = 2 then A (x (Fin.cast h.symm 0)) (x (Fin.cast h.symm 1))
    else False

theorem expanded (E : K.Relations 2) (A : G → G → Prop) :
    letI := expand K A
    adj E = A := by
  let := expand K A
  funext x y
  change (if h : (2:ℕ) = 2 then A (![x,y] (Fin.cast h.symm 0)) (![x,y] (Fin.cast h.symm 1))
    else False) = _
  rw [dite_eq_left rfl]; rfl

def bigAnd (n : ℕ) (f : ℕ → Word) := conj ((List.range n).map f)
theorem bigOK {m : ℕ} (f : ℕ → Word) (R : ℕ → Sem)
    (h : ∀ i < m, Codes t E n (f i) (R i)) :
    Codes t E n (bigAnd m f) (fun G A a => ∀ i < m, R i G A a) := by
  have he : List.range m = (List.finRange m).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [bigAnd,he,List.map_map]
  refine (conjOK _ (f ∘ Fin.val) (R ∘ Fin.val) (fun i => h _ i.isLt)).change ?_
  simp [Fin.forall_iff]

def distinct (n : ℕ) := bigAnd n fun i => bigAnd i fun j => negw (same i j)
def Different (n : ℕ) (a : ℕ → G) := ∀ i < n, ∀ j < i, a i ≠ a j

theorem distinctOK : Codes t E n (distinct n) (fun _ _ a => Different n a) := by
  refine bigOK _ (fun i _ _ a => ∀ j < i, a i ≠ a j) (fun i hi => ?_)
  refine bigOK _ (fun j _ _ a => a i ≠ a j) (fun j hj => ?_)
  refine ⟨(.equal (vr K hi) (vr K (hj.trans hi)) : K.BoundedFormula Empty n).imp .falsum,?_,?_⟩
  · simp [negw,arr,same,formulaBits,vr,variableBits]
  · intro G _ a; rfl

theorem closeOK (h : Codes t E n w P) :
    ∃ q : K.Sentence, somew^[n] w = formulaBits t q ∧
      ∀ (G : Type) [K.Structure G] [Nonempty G], G ⊨ q ↔ ∃ a, P G (adj E) a := by
  induction n generalizing w P with
  | zero =>
    obtain ⟨q,rfl,h⟩ := h
    refine ⟨q,rfl,?_⟩
    intro G _ hg
    have he (a : ℕ → G) : G ⊨ q ↔ P G (adj E) a := by
      have hd := h G a
      rw [show restrictEnv 0 a = default from Subsingleton.elim ..] at hd
      exact hd
    exact ⟨fun g => ⟨_,(he (fun _ => Classical.choice hg)).mp g⟩,
      fun ⟨a,g⟩ => (he a).mpr g⟩
  | succ n ih =>
    obtain ⟨q,hq,hg⟩ := ih h.ex
    refine ⟨q,hq,?_⟩
    intro G _ _
    rw [hg]
    exact ⟨fun ⟨a,x,hx⟩ => ⟨_,hx⟩,fun ⟨a,ha⟩ => ⟨a,a n,by simpa using ha⟩⟩

def finish (b n : ℕ) (w : Word) :=
  somew^[n] (both (distinct n) (both (somew (edge b n 0)) w))

theorem finishOK (p : L.Sentence) (h : Codes t E (N s) w (meaning s p)) :
    ∃ q : K.Sentence, finish (idx t E) (N s) w = formulaBits t q ∧
      (HasFiniteModel p ↔ HasFiniteModel q) := by
  have hn : 0 < N s := by unfold N count; omega
  have hd : Codes t E (N s) (somew (edge (idx t E) (N s) 0))
      (fun _ A a => ∃ x, A x (a 0)) := by
    refine (edgeOK (Nat.lt_succ_self _) (Nat.succ_pos _)).ex.change ?_
    simp [Function.update_of_ne hn.ne]
  obtain ⟨q,hq,hg⟩ := closeOK (distinctOK.and (hd.and h))
  refine ⟨q,hq,?_,?_⟩
  · rintro ⟨M,_,hm,I,hp⟩
    classical
    let _ := Fintype.ofFinite M
    let A := graph s (M := M)
    let := expand K A
    let : Nonempty (Vertex s M) := ⟨label s 0⟩
    refine ⟨Vertex s M,inferInstance,inferInstance,expand K A,(hg _).mpr ?_⟩
    rw [expanded E A]
    have hr := represented s (M := M)
    refine ⟨label s,fun i hi j hj => ?_,?_,?_⟩
    · exact fun he => hj.ne ((labelEq s hi (hj.trans hi)).mp he).symm
    · exact ⟨_,(hr.dom _).mpr ⟨Classical.choice hm,rfl⟩⟩
    · exact (correct s hr p default _ (fun _ _ => rfl) (fun i => Fin.elim0 i)).mpr hp
  · rintro ⟨G,_,_,I,hq'⟩
    obtain ⟨a,_,⟨x,hx⟩,ha⟩ := (hg G).mp hq'
    let D := {y : G // adj E y (a 0)}
    let := decode s (adj E) a
    refine ⟨D,inferInstance,⟨⟨x,hx⟩⟩,decode s (adj E) a,?_⟩
    exact (correct s (decoded s (adj E) a) p default a (fun _ _ => rfl)
      (fun i => Fin.elim0 i)).mp ha


section Computation
variable {X : Type} [Primcodable X]
variable {i j o r m : X → ℕ} {xs : X → List ℕ} {w' : X → Word}
theorem countPR : Primrec count := by
  have su : Primrec (fun xs : List ℕ => xs.sum) := by
    refine (list_foldr .id (.const 0) (h := fun _ p => p.1 + p.2)
      (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq ?_
    intro l; induction l <;> simp_all
  exact Primrec.succ.comp (nat_mul.comp list_length (Primrec.succ.comp su))

theorem arrPR : Primrec₂ arr :=
  (list_append.comp (list_append.comp (.const _) fst) snd).to₂
theorem negPR : Primrec negw := arrPR.comp .id (.const _)
theorem bothPR : Primrec₂ both :=
  (negPR.comp (arrPR.comp fst (negPR.comp snd))).to₂
theorem univPR : Primrec univ := list_append.comp (.const _) .id
theorem somePR : Primrec somew := negPR.comp (univPR.comp negPR)
theorem edgePR (b : ℕ) : Primrec₂ (edge b) :=
  (list_append.comp (.const (fieldBits 2 ++ fieldBits b))
    (list_append.comp (fieldPR.comp fst) (fieldPR.comp snd))).to₂
theorem samePR : Primrec₂ same :=
  (list_append.comp (list_append.comp (.const _) (fieldPR.comp fst)) (fieldPR.comp snd)).to₂
theorem conjPR : Primrec conj :=
  list_foldr .id (.const _) (h := fun _ p => both p.1 p.2)
    (bothPR.comp (fst.comp snd) (snd.comp snd)).to₂

theorem tagPR (hi : Primrec i) (hr : Primrec r) (hj : Primrec j) :
    Primrec (fun x => tag (i x) (r x) (j x)) :=
  Primrec.succ.comp (nat_add.comp (nat_mul.comp hi hj) hr)

theorem slotPR (b : ℕ) (hi : Primrec i) (hr : Primrec r) (hm : Primrec m)
    (hj : Primrec j) (ho : Primrec o) :
    Primrec (fun x => slot b (i x) (r x) (m x) (j x) (o x)) := by
  have hy := Primrec.succ.comp hm
  exact somePR.comp (bothPR.comp ((edgePR b).comp hm hy)
    (bothPR.comp ((edgePR b).comp hy (tagPR hi hr (Primrec.succ.comp hj)))
      ((edgePR b).comp hy ho)))

theorem rhoPR (b : ℕ) (hi : Primrec i) (hr : Primrec r) (hm : Primrec m)
    (ho : Primrec o) (hx : Primrec xs) :
    Primrec (fun x => rho b (i x) (r x) (m x) (o x) (xs x)) :=
  somePR.comp (bothPR.comp ((edgePR b).comp hm (tagPR hi hr (.const 0)))
    (conjPR.comp (list_map (list_range.comp (list_length.comp hx))
      (g := fun x j => slot b (i x) (r x) (m x) j (o x+(xs x).getD j 0))
      (slotPR b (hi.comp fst) (hr.comp fst) (hm.comp fst) snd
        (nat_add.comp (ho.comp fst) ((list_getD 0).comp (hx.comp fst) snd))).to₂)))

theorem childrenPR : Primrec₂ children := by
  have hn := fst.comp (snd (α := List ℕ) (β := Query))
  have hw := restPR.comp (snd.comp (snd (α := List ℕ) (β := Query)))
  have h := option_getD.comp (cutPR.comp fst ((list_length.comp hw).pair (hn.pair hw)))
    (.const [])
  exact (list_cons.comp (hn.pair hw) (list_cons.comp (hn.pair h)
    (list_cons.comp ((Primrec.succ.comp hn).pair hw) (.const [])))).to₂

theorem joinPR (b : ℕ) {x : X → Query} {ws : X → List Word}
    (hs : Primrec xs) (hx : Primrec x) (hw : Primrec ws) :
    Primrec (fun a => join b (xs a) (x a) (ws a)) := by
  have hc := countPR.comp hs
  have hm := nat_add.comp hc (fst.comp hx)
  have ht := firstPR.comp (snd.comp hx)
  have hu := restPR.comp (snd.comp hx)
  have hr := firstPR.comp hu
  exact Primrec.ite (Primrec.eq.comp ht (.const 1))
    (samePR.comp (nat_add.comp hc hr) (nat_add.comp hc (firstPR.comp (restPR.comp hu))))
    (Primrec.ite (Primrec.eq.comp ht (.const 2))
      (rhoPR b (list_length.comp hs) hr hm hc
        (readFieldsPR.comp (restPR.comp hu) ((list_getD 0).comp hs hr)))
    (Primrec.ite (Primrec.eq.comp ht (.const 3))
      (arrPR.comp ((list_getD []).comp hw (.const 0)) ((list_getD []).comp hw (.const 1)))
    (Primrec.ite (Primrec.eq.comp ht (.const 4))
      (univPR.comp (arrPR.comp ((edgePR b).comp hm (.const 0))
        ((list_getD []).comp hw (.const 2)))) (.const _))))

theorem translatePR (b : ℕ) :
    Primrec₂ (fun xs (p : ℕ × Query) => translate b xs p.1 p.2) := by
  refine fuelPR (translate b) children (fun xs x ys => join b xs x (ys.map Prod.snd))
    (.const []) childrenPR ?_ ?_
  · exact joinPR b (fst.comp fst) (snd.comp fst)
      (list_map snd (g := fun _ (y : Query × Word) => y.2) (snd.comp snd).to₂)
  · intros; simp only [translate,List.map_map,Function.comp_def]

theorem rowDistinctPR : Primrec (fun i => bigAnd i (fun j => negw (same i j))) :=
  conjPR.comp (list_map list_range (g := fun i j => negw (same i j))
    (negPR.comp (samePR.comp fst snd)).to₂)

theorem distinctPR : Primrec distinct :=
  conjPR.comp (list_map list_range (g := fun _ i => bigAnd i (fun j => negw (same i j)))
    (rowDistinctPR.comp snd).to₂)

theorem finishPR (b : ℕ) : Primrec₂ (finish b) :=
  (nat_iterate fst (bothPR.comp (distinctPR.comp fst)
    (bothPR.comp (somePR.comp ((edgePR b).comp fst (.const 0))) snd))
    (h := fun _ => somew) (somePR.comp snd).to₂).to₂

def compile (b : ℕ) (hd w : Word) :=
  let xs := arities w
  let p := payload w
  hd ++ finish b (count xs) (translate b xs p.length (0,p))

theorem compilePR (b : ℕ) (hd : Word) : Primrec (compile b hd) :=
  list_append.comp (.const hd) ((finishPR b).comp (countPR.comp aritiesPR)
    ((translatePR b).comp aritiesPR
      ((list_length.comp payloadPR).pair ((Primrec.const 0).pair payloadPR))))
end Computation
end Binary

open Binary Effective
theorem binaryCoding : binaryCoding_type := by
  intro K _ e t E
  have h := compilePR (idx t E) (vocabularyCode_value t)
  refine ⟨_,h,wordCompiler _ h,?_⟩
  intro L _ d s p
  have ht := transOK (t := t) (E := E) s p [] _ (le_refl _)
  simp only [List.append_nil,Nat.add_zero] at ht
  obtain ⟨q,hq,hm⟩ := finishOK s p ht
  refine ⟨q,?_,hm⟩
  simp only [Binary.compile,sentenceCode_value,header_eq s,signature_header,payload_header]
  exact congrArg (vocabularyCode_value t ++ ·) hq

end JointFoundations.FND03

