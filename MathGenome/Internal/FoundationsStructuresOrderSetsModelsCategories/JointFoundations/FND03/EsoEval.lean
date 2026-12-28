import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.EsoEval
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Extensions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.EvalFO

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
namespace JointFoundations.FND03
open Control Specs.JointFoundations.FND03 FO
universe u v w
namespace ESO
open scoped Classical

variable {A S U : Type}
abbrev Bits := ℕ → Bool
abbrev Input := Word × Bits

theorem advance {F : Bool → Row U A} {σ : Bits} {s : U} {t : Tape A}
    {G : Row S A} (i : S → U)
    (lift : ∀ b r a z x d, G r a = .inr (z,x,d) → F b (i r) a = .inr (i z,x,d))
    {r p u n z q v l} (R : Run G r p u n z q v)
    (P : Path F σ s t l (i r) p u) :
    Path F σ s t (l+n) (i z) q v := by
  induction R generalizing l with
  | refl => exact P
  | cons h _ ih =>
    rw [← Nat.add_assoc, Nat.add_right_comm]
    exact ih (.next P (lift _ _ _ _ _ _ h))

/-- Run the setup, sweep the marked prefix using one choice per cell, rewind, then evaluate. -/
def program (f : Row S A) (g : Row U A) (z : U) (go orig : A → Bool)
    (write : Bool → A → A) (b : Bool) : Row (S ⊕ Bool ⊕ U) A
  | .inl r, x => match f r x with
    | .inr (y,a,d) => .inr (.inl y,a,d)
    | .inl _ => .inr (.inr (.inl false),x,1)
  | .inr (.inl false), x => if go x then .inr (.inr (.inl false),write b x,2)
    else .inr (.inr (.inl true),x,1)
  | .inr (.inl true), x => if orig x then .inr (.inr (.inr z),x,1)
    else .inr (.inr (.inl true),x,0)
  | .inr (.inr r), x => match g r x with
    | .inr (y,a,d) => .inr (.inr (.inr y),a,d)
    | .inl c => .inl c

def fill (write : Bool → A → A) (t : Tape A) (σ : Bits) (m : ℕ) : Tape A :=
  fun j => if j < m then write (σ j) (t j) else t j

theorem guessPath (f : Row S A) (g : Row U A) (s : S) (z : U)
    (go orig : A → Bool) (write : Bool → A → A) (σ : Bits)
    {t u : Tape A} {l m : ℕ} (D : Done f s t u true l)
    (H : ∀ j, go (u j) = decide (j < m))
    (O : ∀ j, orig (fill write u (fun j => σ (l+1+j)) m j) = decide (j = 0)) :
    Path (program f g z go orig write) σ (.inl s) t (l+1+m+1+m+1)
      (.inr (.inr z)) 0 (fill write u (fun j => σ (l+1+j)) m) := by
  let F := program f g z go orig write
  let P := Path F σ (.inl s) t
  obtain ⟨r,R,E⟩ := D
  have a : P (0+l) (.inl r) 0 u :=
    advance (F := F) (G := f) Sum.inl (by intros; simp [F,program, *]) R .start
  rw [Nat.zero_add] at a
  let T := fill write u (fun j => σ (l+1+j))
  have out : ∀ k ≤ m, P (l+1+k) (.inr (.inl false)) k (T k) := by
    intro k hk
    induction k with
    | zero =>
      have b := Path.next (z := .inr (.inl false)) (x := u 0) (d := 1) a
        (by simp [F,program,E])
      rw [show T 0 = u by funext j; simp [T,fill] ]
      simpa [T,fill,move,P] using b
    | succ k ih =>
      have b := Path.next (z := .inr (.inl false)) (x := write (σ (l+1+k)) (u k))
        (d := 2) (ih (by omega)) (by simp [F,program,T,fill,H,show k < m by omega])
      have e : Function.update (T k) k (write (σ (l+1+k)) (u k)) = T (k+1) := by
        funext j
        by_cases h : j = k
        · subst j; simp [T,fill]
        · simp [Function.update_of_ne h,T,fill,show j < k+1 ↔ j < k by omega]
      rw [e] at b
      exact b
  have b := Path.next (z := .inr (.inl true)) (x := T m m) (d := 1) (out m le_rfl)
    (by simp [F,program,T,fill,H])
  rw [Function.update_eq_self] at b
  have back : ∀ k ≤ m, P (l+1+m+1+k) (.inr (.inl true)) (m-k) (T m) := by
    intro k hk
    induction k with
    | zero => exact b
    | succ k ih =>
      have c := Path.next (z := .inr (.inl true)) (x := T m (m-k)) (d := 0)
        (ih (by omega)) (by simp [F,program,T,O,show m-k ≠ 0 by omega])
      rw [Function.update_eq_self] at c
      simpa [move,Nat.sub_sub,P,Nat.add_assoc] using c
  have c := back m le_rfl
  rw [Nat.sub_self] at c
  have e := Path.next (z := .inr (.inr z)) (x := T m 0) (d := 1) c
    (by simp [F,program,T,O])
  rw [Function.update_eq_self] at e
  exact e



def Solves (Q : Word → Prop) :=
  ∃ T : Machine, polyTime T ∧ ∃ c k : ℕ, ∀ w, (accepts T w ↔ Q w) ∧
    ∀ r, branch T w r → ∃ t ≤ c * (size w + 1)^k, halting T (r t)

/-- The setup length fixes the offset of the choice stream independently of its bits. -/
theorem binary [Fintype A] (read : Option Bool → A) (t : Word → Tape A)
    (m : Word → ℕ) (hm : Bound size m)
    (go orig : A → Bool) (write : Bool → A → A) (Q : Input → Prop)
    (pre : Raw size (fun w i => read w[i]?) t (fun _ => true))
    (H : ∀ w j, go (t w j) = decide (j < m w))
    (O : ∀ w σ j, orig (fill write (t w) σ (m w) j) = decide (j = 0))
    (post : Raw (fun i : Input => size i.1)
      (fun i => fill write (t i.1) i.2 (m i.1))
      (fun i => fill write (t i.1) i.2 (m i.1)) (fun i => decide (Q i))) :
    Solves (fun w => ∃ σ, Q (w,σ)) := by
  obtain ⟨S,hS,f,s,p,hp,P⟩ := pre
  obtain ⟨U,hU,g,z,q,hq,G⟩ := post
  let F := program f g z go orig write
  obtain ⟨T,B⟩ := compileBinary F (.inl s) read
  have a : Bound size (fun w => p (size w)) := ⟨p,hp,fun _ => le_rfl⟩
  have b : Bound size (fun w => q (size w)) := ⟨q,hq,fun _ => le_rfl⟩
  obtain ⟨_,⟨c,k,C⟩,D⟩ := (((((((a.add (.const 1)).add hm).add (.const 1)).add hm).add
    (.const 1)).add b).add (.const 1))
  suffices aux : ∀ w, (accepts T w ↔ ∃ σ, Q (w,σ)) ∧
      ∀ r, branch T w r → ∃ t ≤ c * (size w + 1)^k, halting T (r t) by
    refine ⟨T,⟨c,k,?_⟩,c,k,aux⟩
    intro w r hr
    obtain ⟨l,hl,stop⟩ := (aux w).2 r hr
    exact ⟨l,hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (size_le w) 1) _)),stop⟩
  intro w
  obtain ⟨l,hl,R⟩ := P w
  have run : ∀ σ r, Matches F (.inl s) read T w σ r →
      ∃ j ≤ c * (size w + 1)^k, halting T (r j) ∧
        ((r j).state = 0 ↔ Q (w,fun i => σ (l+1+i))) := by
    intro σ r hr
    have a₁ := guessPath f g s z go orig write σ R (H w) (O w _)
    obtain ⟨d,hd,y,R',E⟩ := G (w,fun i => σ (l+1+i))
    have a₂ := advance (F := F) (G := g) (fun y => .inr (.inr y))
      (by intros; simp [F,program, *]) R' a₁
    have e := (hr _ _ _ _ a₂).2 (decide (Q (w,fun i => σ (l+1+i)))) (by simp [F,program,E])
    refine ⟨l+1+m w+1+m w+1+d+1,le_trans ?_ ((D w).trans (C _)),?_,?_⟩
    · change d ≤ q (size w) at hd
      dsimp only; omega
    · unfold halting halting_value
      rw [e]; split <;> simp
    · rw [e]
      simp
  constructor
  · constructor
    · rintro ⟨r,hr,j,hj⟩
      obtain ⟨σ,hσ⟩ := (B w).2 r hr
      obtain ⟨i,_,stop,e⟩ := run σ r hσ
      refine ⟨_,e.mp ?_⟩
      rcases le_total j i with h|h
      · rw [later T hr (n := j) (Or.inl hj) h,hj]
      · rw [later T hr stop h] at hj
        exact hj
    · rintro ⟨τ,hτ⟩
      let σ := fun j => τ (j-(l+1))
      obtain ⟨r,hr,hσ⟩ := (B w).1 σ
      obtain ⟨i,_,_,e⟩ := run σ r hσ
      exact ⟨r,hr,i,e.mpr (by simpa [σ] using hτ)⟩
  · intro r hr
    obtain ⟨σ,hσ⟩ := (B w).2 r hr
    obtain ⟨i,hi,stop,_⟩ := run σ r hσ
    exact ⟨i,hi,stop⟩



abbrev Board := Cell × Bool
def load (x : Option Bool) : Board := (init x,false)
def origin (x : Board) := x.1.1.2
def put (b : Bool) (x : Board) : Board := (x.1,b)
def board (m : Word → ℕ) := mark readyTape m
def guessed (m : Word → ℕ) (i : Input) :=
  fill put (board m i.1) i.2 (m i.1)

theorem originReady : Origin readyTape :=
  Origin.mark (t := base) ⟨Prod.snd,fun _ _ => rfl⟩ _

theorem prepare {m : Word → ℕ} (h : Addr size readyTape m) :
    Can size (fun w j => load w[j]?) (board m) (fun _ => true) := by
  obtain ⟨B,hB,x,H⟩ := setup
  have a : Can size (fun w j => load w[j]?) (mark readyTape (fun _ => 0)) (fun _ => true) :=
    ⟨B,hB,x,H.lift (Equiv.prodAssoc Cell B Bool |>.trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)) |>.trans
      (Equiv.prodAssoc Cell Bool B).symm) (blank false)⟩
  have b := h.acc id readyTape id (fun _ _ => rfl) originReady (.const 0)
  simp only [id_eq,Nat.zero_add] at b
  exact a.seq b (fun _ y => y)

theorem assemble {m : Word → ℕ} (h : Addr size readyTape m) (Q : Input → Prop)
    (post : Dec (fun i : Input => size i.1) (guessed m) Q) :
    Solves (fun w => ∃ σ, Q (w,σ)) := by
  obtain ⟨B,hB,x,H⟩ := prepare h
  obtain ⟨C,hC,y,J⟩ := post
  let e := Equiv.prodAssoc Board B C
  let e' := (Equiv.prodAssoc Board C B).trans
    (Equiv.prodCongr (Equiv.refl Board) (Equiv.prodComm C B))
  refine binary (fun a => (load a,x,y)) (fun w j => (board m w j,x,y)) m h.bound
    (fun a => a.1.2) (fun a => origin a.1) (fun b a => (put b a.1,a.2)) Q
    (H.lift e (blank y)) (fun _ _ => rfl) ?_ ?_
  · intro w σ j
    unfold fill
    split <;> rfl
  · have eq : (fun i : Input => fill (fun b a => (put b a.1,a.2))
        (fun j => (board m i.1 j,x,y)) i.2 (m i.1)) =
        (fun i j => (guessed m i j,x,y)) := by
      funext i j
      unfold guessed fill
      split <;> rfl
    rw [eq]
    exact J.lift e' (blank x)

/-- Only blank cells contribute guessed bits. The original header and tables take priority. -/
def extendWord (m : ℕ) (w : Word) (σ : Bits) :=
  w ++ List.ofFn (fun j : Fin (m-w.length) => σ (w.length+j.val))

theorem accessGuess (m : Word → ℕ) :
    Access (fun i : Input => size i.1) (guessed m)
      (fun i => extendWord (m i.1) i.1 i.2) := by
  refine ⟨⟨origin,?_⟩,⟨fun x => x.1.2,?_⟩,fun x => x.1.1.1.getD x.2,?_⟩
  · intro i j
    unfold guessed fill
    split <;> rfl
  · intro i j
    unfold guessed fill
    split <;> rfl
  · rintro ⟨w,σ⟩ j
    simp only [guessed,fill,bit,extendWord,board,mark,readyTape,base]
    by_cases h : j < w.length
    · rw [List.getElem?_append_left h,List.getElem?_eq_getElem h]
      split <;> rfl
    · rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (by omega),
        List.getElem?_ofFn]
      simp only [Nat.add_sub_of_le (show w.length ≤ j by omega)]
      split_ifs <;> first | rfl | omega | simp_all

variable {L : Language.{u,v}} [L.IsRelational] {d : ℕ}
def truth (s : OrderOf L d) (φ : L.Sentence) (n : ℕ) (w : Word) :=
  letI := model s w n
  Fin n ⊨ φ

theorem solve (s : OrderOf L d) (φ : L.Sentence) :
    Solves (fun w => ∃ σ, truth s φ (size w)
      (extendWord (start s (size w) (List.finRange d)) w σ)) := by
  let m := fun w => start s (size w) (List.finRange d)
  refine assemble (m := m) (startAddr s (t := readyTape) Prefix.top _)
    (fun i => truth s φ (size i.1) (extendWord (m i.1) i.1 i.2)) ?_
  refine Dec.congr (formulaDec s (Formula.relabel (Empty.elim : Empty → Fin 0) φ)
    (accessGuess m) (fun _ => Fin.elim0) (fun _ => default)
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)) ?_
  intro i
  let := model s (extendWord (m i.1) i.1 i.2) (size i.1)
  change (Formula.relabel (Empty.elim : Empty → Fin 0) φ).Realize
    (Fin.elim0 : Fin 0 → Fin (size i.1)) ↔ Formula.Realize φ (default : Empty → Fin (size i.1))
  rw [Formula.realize_relabel,Subsingleton.elim (Fin.elim0 ∘ Empty.elim :
    Empty → Fin (size i.1)) default]



variable {r n k : ℕ} (s : OrderOf L d) (a : Fin r → ℕ)
def extra : OrderOf (prefixLanguage a) r where
  toFun i := ⟨a i,⟨i,rfl⟩⟩
  invFun z := z.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨k,i,hi⟩
    subst k
    rfl

def combined : OrderOf (L.sum (prefixLanguage a)) (d+r) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr s (extra a)).trans
    (Equiv.sigmaSumDistrib L.Relations (prefixLanguage a).Relations).symm)

omit [L.IsRelational] in
theorem left (i : Fin d) :
    combined s a (Fin.castAdd r i) = ⟨(s i).1,Sum.inl (s i).2⟩ := by
  rw [← finSumFinEquiv_apply_left]
  simp only [combined,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem ranges (d r : ℕ) : List.finRange (d+r) =
    (List.finRange d).map (Fin.castAdd r) ++ (List.finRange r).map (Fin.natAdd d) := by
  rw [← List.ofFn_id, List.ofFn_add, ← List.ofFn_id, ← List.ofFn_id,
    List.map_ofFn,List.map_ofFn]
  rfl

omit [L.IsRelational] in
theorem locLeft (R : L.Relations k) (x : Fin k → Fin n) :
    loc (combined s a) n (Sum.inl R) x = loc s n R x := by
  have e : (combined s a).symm ⟨k,Sum.inl R⟩ = Fin.castAdd r (s.symm ⟨k,R⟩) := by
    apply (combined s a).injective
    rw [Equiv.apply_symm_apply,left,Equiv.apply_symm_apply]
  unfold loc start span
  rw [e,ranges,List.take_append_of_le_length (by simp),← List.map_take,List.map_map]
  simp [Function.comp_def,left]

variable [Finite (Σ k, L.Relations k)] {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
    (label : Fin n ≃ M)

theorem atInput (R : L.Relations k) (x : Fin k → Fin n) (v : Word) :
    bit (relationCode_value L s label ++ v) (loc s n R x) = true ↔ RelMap R (label ∘ x) := by
  have lt : loc s n R x < (relationCode_value L s label).length := by
    suffices ∀ z : Σ k, L.Relations k, ∀ y : Fin z.1 → Fin n,
        loc s n z.2 y < (relationCode_value L s label).length from this ⟨_,R⟩ x
    intro z
    obtain ⟨j,rfl⟩ := s.surjective z
    intro y
    have h := block (tables s label) j (j := index y)
      (x := decide (RelMap (s j).2 (label ∘ y)))
      (by simp only [tables,List.getElem?_map,rowAt,Option.map_some])
    rw [lenTables] at h
    have l := (List.getElem?_eq_some_iff.mp h).choose
    change loc s n (s j).2 y < (fieldBits n ++ (List.finRange d).flatMap (tables s label)).length
    rw [loc,start,s.symm_apply_apply,List.length_append,Nat.add_assoc]
    simpa only [fieldBits,List.length_append,List.length_replicate,List.length_cons,
      List.length_nil] using Nat.add_lt_add_left l (n+1)
  have h := atRel s label (Fin.elim0 : Fin 0 → M) R x
  unfold bit code at *
  rw [List.getElem?_append_left lt]
  rw [List.getElem?_append_left lt] at h
  exact h

theorem splitCode (T : Tables M a) :
    letI := tableStructure T
    letI := Finite.of_equiv (Fin (d+r)) (combined s a)
    ∃ v, relationCode_value (L.sum (prefixLanguage a)) (combined s a) label =
      relationCode_value L s label ++ v := by
  let := tableStructure T
  let := Finite.of_equiv (Fin (d+r)) (combined s a)
  change ∃ v, fieldBits n ++ (List.finRange (d+r)).flatMap (tables (combined s a) label) =
      (fieldBits n ++ (List.finRange d).flatMap (tables s label)) ++ v
  rw [ranges,List.flatMap_append,List.flatMap_map,← List.append_assoc]
  have e : (fun i => tables (combined s a) label (Fin.castAdd r i)) = tables s label := by
    funext i
    unfold tables
    rw [left]
    rfl
  rw [e]
  exact ⟨_,rfl⟩


/-- Pull the fresh relations back along the inverse label. The input atoms retain their original addresses. -/
theorem decode (φ : (L.sum (prefixLanguage a)).Sentence) (v : Word)
    (h : truth (combined s a) φ n (relationCode_value L s label ++ v)) :
    ∃ T : Tables M a, letI := tableStructure T
                     M ⊨ φ := by
  let w := relationCode_value L s label ++ v
  let T : Tables M a := fun i => {x | bit w (loc (combined s a) n
    (Sum.inr ⟨i,rfl⟩) (label.symm ∘ x)) = true}
  refine ⟨T,?_⟩
  let := tableStructure T
  let := model (combined s a) w n
  let E : Fin n ≃[L.sum (prefixLanguage a)] M := { label with
    map_fun' := fun f => isEmptyElim f
    map_rel' := by
      intro k R x
      cases R with
      | inl R =>
        change RelMap R (label ∘ x) ↔ bit w (loc (combined s a) n (Sum.inl R) x) = true
        rw [locLeft]
        exact (atInput s label R x v).symm
      | inr R =>
        obtain ⟨i,hi⟩ := R
        subst k
        change bit w (loc (combined s a) n (Sum.inr ⟨i,rfl⟩) (label.symm ∘ label ∘ x)) =
          true ↔ bit w (loc (combined s a) n (Sum.inr ⟨i,rfl⟩) x) = true
        rw [show label.symm ∘ label ∘ x = x from funext fun j => label.symm_apply_apply _] }
  exact (StrongHomClass.realize_sentence E φ).mp h

theorem codeLen :
    (relationCode_value L s label).length = start s n (List.finRange d) := by
  change (fieldBits n ++ (List.finRange d).flatMap (tables s label)).length = _
  rw [List.length_append,lenTables]
  simp [fieldBits,start]

theorem truthCode (φ : L.Sentence) :
    truth s φ n (relationCode_value L s label) ↔ M ⊨ φ := by
  let := model s (relationCode_value L s label) n
  let E : Fin n ≃[L] M := { label with
    map_fun' := fun f => isEmptyElim f
    map_rel' := by
      intro k R x
      have h := (atInput s label R x []).symm
      rw [List.append_nil] at h
      exact h }
  exact StrongHomClass.realize_sentence E φ

theorem supply (w v : Word) :
    ∃ σ, extendWord (w ++ v).length w σ = w ++ v := by
  refine ⟨fun j => bit v (j-w.length),?_⟩
  unfold extendWord
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h h'
    simp [bit]

def property (φ : EsoSentence L) (w : Word) :=
  ∃ σ, truth (combined s φ.arity) φ.matrix (size w)
    (extendWord (start (combined s φ.arity) (size w) (List.finRange (d+φ.count))) w σ)

theorem headerSize : size (relationCode_value L s label) = n :=
  size_header n ((List.finRange d).flatMap (tables s label))

theorem correct (φ : EsoSentence L) :
    property s φ (relationCode_value L s label) ↔ esoHolds_value M φ := by
  unfold property
  rw [headerSize]
  constructor
  · rintro ⟨σ,h⟩
    exact decode s φ.arity label φ.matrix _ h
  · rintro ⟨T,h⟩
    let := tableStructure T
    let := Finite.of_equiv (Fin (d+φ.count)) (combined s φ.arity)
    obtain ⟨v,hv⟩ := splitCode s φ.arity label T
    obtain ⟨σ,hσ⟩ := supply (relationCode_value L s label) v
    rw [← hv,codeLen] at hσ
    refine ⟨σ,?_⟩
    rw [hσ,truthCode]
    exact h

end ESO

theorem esoEval : esoEval_type.{u,v,w} := by
  intro L _ _ d s φ
  have h : ESO.Solves (ESO.property s φ) := ESO.solve (ESO.combined s φ.arity) φ.matrix
  obtain ⟨T,p,c,k,H⟩ := h
  refine ⟨T,p,?_,c,k,?_⟩
  · intro M _ _ _ n a b
    exact ((H _).1.trans (ESO.correct s a φ)).trans
      ((H _).1.trans (ESO.correct s b φ)).symm
  · intro M _ _ _ n a
    obtain ⟨e,b⟩ := H (relationCode_value L s a)
    rw [ESO.headerSize] at b
    exact ⟨e.trans (ESO.correct s a φ),b⟩

end JointFoundations.FND03

