import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.EvalFO
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MachineOps
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C01_01

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
namespace JointFoundations.FND03
open Control Specs.JointFoundations.FND03
namespace FO
universe u v w
variable {I : Type*} {A B S : Type}
abbrev Tape (A : Type) := ℕ → A

def Bound (n f : I → ℕ) := ∃ p, poly p ∧ ∀ i, f i ≤ p (n i)
variable {n f g : I → ℕ}
theorem Bound.add (h : Bound n f) (j : Bound n g) : Bound n (fun i => f i + g i) := by
  obtain ⟨p,hp,H⟩ := h
  obtain ⟨q,hq,Q⟩ := j
  exact ⟨_,(polyOps.2.2 _ _ hp hq).1,fun i => Nat.add_le_add (H i) (Q i)⟩
theorem Bound.mul (h : Bound n f) (j : Bound n g) : Bound n (fun i => f i * g i) := by
  obtain ⟨p,hp,H⟩ := h
  obtain ⟨q,hq,Q⟩ := j
  exact ⟨_,(polyOps.2.2 _ _ hp hq).2.1,fun i => Nat.mul_le_mul (H i) (Q i)⟩
theorem Bound.const (c : ℕ) : Bound n (fun _ => c) := ⟨_,polyOps.1 c,fun _ => le_rfl⟩
theorem Bound.self : Bound n n := ⟨_,polyOps.2.1,fun _ => le_rfl⟩
theorem Bound.mono (h : Bound n f) (e : ∀ i, g i ≤ f i) : Bound n g := by
  obtain ⟨p,hp,H⟩ := h
  exact ⟨p,hp,fun i => (e i).trans (H i)⟩
theorem Bound.pull {J : Type*} (h : Bound n f) (r : J → I) :
    Bound (fun i => n (r i)) (fun i => f (r i)) := by
  obtain ⟨p,hp,H⟩ := h
  exact ⟨p,hp,fun i => H (r i)⟩

def Done (F : Row S A) (s : S) (t u : Tape A) (b : Bool) (d : ℕ) :=
  ∃ z, Run F s 0 t d z 0 u ∧ F z (u 0) = .inl b

def Raw (n : I → ℕ) (t u : I → Tape A) (b : I → Bool) :=
  ∃ (S : Type) (_ : Fintype S) (F : Row S A) (s : S) (p : ℕ → ℕ), poly p ∧
    ∀ i, ∃ d ≤ p (n i), Done F s (t i) (u i) (b i) d

def pair (t : I → Tape A) (v : I → Tape B) := fun i j => (t i j,v i j)
def blank (x : B) : I → Tape B := fun _ _ => x

/-- A single finite control works for every index. It returns to cell zero and restores its private scratch track. The index itself is never given to the control. -/
def Can (n : I → ℕ) (t u : I → Tape A) (b : I → Bool) :=
  ∃ (B : Type) (_ : Fintype B) (x : B), Raw n (pair t (blank x)) (pair u (blank x)) b

variable {t u v : I → Tape A} {b c : I → Bool}
theorem Raw.recode (h : Raw n t u b) (e : A ≃ B) :
    Raw n (fun i => e ∘ t i) (fun i => e ∘ u i) b := by
  obtain ⟨S,hS,F,s,p,hp,H⟩ := h
  let G : Row S B := fun z x => (F z (e.symm x)).map id fun y => (y.1,e y.2.1,y.2.2)
  refine ⟨S,hS,G,s,p,hp,fun i => ?_⟩
  obtain ⟨d,hd,z,R,E⟩ := H i
  have liftRun : ∀ {s a t d z l u}, Run F s a t d z l u →
      Run G s a (e ∘ t) d z l (e ∘ u) := by
    intro s a t d z l u r
    induction r with
    | refl => exact .refl ..
    | @cons s a t r x m d z l u eq _ ih =>
      refine .cons (r := r) (x := e x) (d := m) (by simp [G,eq]) ?_
      rw [Function.comp_update] at ih
      exact ih
  exact ⟨d,hd,z,liftRun R,by simp [G,E]⟩

theorem Raw.lift (h : Raw n t u b) {C : Type} (e : A × B ≃ C) (w : I → Tape B) :
    Raw n (fun i j => e (t i j,w i j)) (fun i j => e (u i j,w i j)) b := by
  obtain ⟨S,hS,F,s,p,hp,H⟩ := h
  refine Raw.recode (t := pair t w) (u := pair u w) ⟨S,hS,track F,s,p,hp,fun i => ?_⟩ e
  obtain ⟨d,hd,z,R,E⟩ := H i
  exact ⟨d,hd,z,trackRun F (w i) _ _ _ _ _ _ _ R,by simp [pair,track,E]⟩

theorem Raw.can (h : Raw n t u b) : Can n t u b :=
  ⟨Unit,inferInstance,(),h.lift (Equiv.refl _) (blank ())⟩

theorem Can.pull {J : Type*} (h : Can n t u b) (r : J → I) :
    Can (fun i => n (r i)) (fun i => t (r i)) (fun i => u (r i)) (fun i => b (r i)) := by
  obtain ⟨B,hB,x,S,hS,F,s,p,hp,H⟩ := h
  exact ⟨B,hB,x,S,hS,F,s,p,hp,fun i => H (r i)⟩

theorem hide [Fintype B] (x : B)
    (h : Can n (pair t (blank x)) (pair u (blank x)) b) : Can n t u b := by
  obtain ⟨C,hC,y,H⟩ := h
  exact ⟨B × C,inferInstance,(x,y),H.recode (Equiv.prodAssoc A B C)⟩

theorem Raw.combine (h : Raw n t u b) (take : Bool → Bool) (op : Bool → Bool → Bool)
    (j : Raw (fun i : {i // take (b i)} => n i) (fun i => u i) (fun i => v i) (fun i => c i))
    (skip : ∀ i, take (b i) = false → u i = v i ∧ op (b i) false = op (b i) (c i)) :
    Raw n t v (fun i => op (b i) (c i)) := by
  obtain ⟨S,hS,F,s,p,hp,H⟩ := h
  obtain ⟨U,hU,G,g,q,hq,J⟩ := j
  let K : Row (Bool × U) A := fun (a,z) x =>
    if take a then (G z x).map (op a) (fun l => ((a,l.1),l.2))
    else .inl (op a false)
  let M := Control.seq F K (fun a => (a,g))
  refine ⟨S ⊕ (Bool × U),inferInstance,M,.inl s,_,
    (polyOps.2.2 _ _ hp (polyOps.2.2 _ _ hq (polyOps.1 1)).1).1,fun i => ?_⟩
  obtain ⟨d,hd,z,R,E⟩ := H i
  have aux : ∃ l ≤ q (n i), Done K (b i,g) (u i) (v i) (op (b i) (c i)) l := by
    cases e : take (b i) with
    | false =>
      obtain ⟨r,w⟩ := skip i e
      rw [← r,← w]
      exact ⟨0,Nat.zero_le _,_,.refl ..,by simp [K,e]⟩
    | true =>
      obtain ⟨l,hl,y,r,w⟩ := J ⟨i,e⟩
      change G y (v i 0) = .inl (c i) at w
      exact ⟨l,hl,_,r.lift K (fun a => (b i,a)) (by intros; simp [K, *]),by simp [K,e,w]⟩
  obtain ⟨l,hl,y,r,w⟩ := aux
  have R' := R.lift M Sum.inl (by intros; simp [M,Control.seq, *])
  have r' := r.lift M Sum.inr (by intros; simp [M,Control.seq, *])
  refine ⟨d+(l+1),Nat.add_le_add hd (Nat.add_le_add_right hl _),.inr y,R'.trans
    (.cons (r := .inr (b i,g)) (d := 1) (x := u i 0) ?_ ?_),?_⟩
  · simp [M,Control.seq,E]
  · simpa [move] using r'
  · simp [M,Control.seq,w]

theorem Can.combine (h : Can n t u b) (take : Bool → Bool) (op : Bool → Bool → Bool)
    (j : Can (fun i : {i // take (b i)} => n i) (fun i => u i) (fun i => v i) (fun i => c i))
    (skip : ∀ i, take (b i) = false → u i = v i ∧ op (b i) false = op (b i) (c i)) :
    Can n t v (fun i => op (b i) (c i)) := by
  obtain ⟨B,hB,x,H⟩ := h
  obtain ⟨C,hC,y,J⟩ := j
  let e := Equiv.prodAssoc A B C
  let e' := (Equiv.prodAssoc A C B).trans (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm C B))
  refine ⟨B × C,inferInstance,(x,y),Raw.combine (u := pair u (blank (x,y))) (c := c)
    (H.lift e (blank y)) take op (J.lift e' (blank x)) ?_⟩
  intro i hi
  obtain ⟨a,d⟩ := skip i hi
  exact ⟨by change (fun j => (u i j,x,y)) = (fun j => (v i j,x,y)); rw [a],d⟩

theorem Can.seq (h : Can n t u b) (j : Can n u v c) (op : Bool → Bool → Bool) :
    Can n t v (fun i => op (b i) (c i)) :=
  h.combine (fun _ => true) op (j.pull Subtype.val) (by simp)

theorem Can.guard (h : Can n t u b)
    (j : Can (fun i : {i // b i} => n i) (fun i => u i) (fun i => v i) (fun _ => true))
    (skip : ∀ i, b i = false → u i = v i) : Can n t v b :=
  h.combine (c := fun _ => true) id (fun x _ => x) j (fun i e => ⟨skip i e,rfl⟩)

theorem test (a : A → Bool) : Can n t t (fun i => a (t i 0)) :=
  Raw.can ⟨Unit,inferInstance,fun _ x => .inl (a x),(),_,polyOps.1 0,
    fun _ => ⟨0,le_rfl,_,.refl ..,rfl⟩⟩

theorem Can.map (h : Can n t u b) (op : Bool → Bool) : Can n t u (fun i => op (b i)) :=
  h.seq (test fun _ => true) (fun x _ => op x)

abbrev Steps (f : I → ℕ) := Σ i, Fin (f i + 1)
/-- Iterate while the body returns true. The last call tests the stopping condition and leaves the tape unchanged. -/
theorem repeatUntil (hf : Bound n f) (T : I → ℕ → Tape A)
    (h : Can (fun i : Steps f => n i.1) (fun i => T i.1 i.2)
      (fun i => T i.1 (min (i.2.val+1) (f i.1))) (fun i => decide (i.2.val < f i.1))) :
    Can n (fun i => T i 0) (fun i => T i (f i)) (fun _ => false) := by
  obtain ⟨B,hB,x,S,hS,F,s,p,hp,H⟩ := h
  obtain ⟨q,hq,Q⟩ := hf
  refine ⟨B,hB,x,S,hS,restart F s,s,_,
    (polyOps.2.2 _ _ (polyOps.2.2 _ _ hq (polyOps.1 1)).1
      (polyOps.2.2 _ _ hp (polyOps.1 1)).1).2.1,fun i => ?_⟩
  let U := fun j k => (T i j k,x)
  suffices ∀ l j, j + l = f i → ∃ d ≤ (l+1)*(p (n i)+1),
      Done (restart F s) s (U j) (U (f i)) false d by
    obtain ⟨d,hd,r⟩ := this (f i) 0 (by simp)
    exact ⟨d,hd.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Q i) _)),r⟩
  intro l
  induction l with
  | zero =>
    intro j hj
    simp only [Nat.add_zero] at hj
    subst j
    obtain ⟨d,hd,z,R,E⟩ := H ⟨i,⟨f i,by omega⟩⟩
    change Run F s 0 (U (f i)) d z 0 (U (min (f i+1) (f i))) at R
    change F z (U (min (f i+1) (f i)) 0) = .inl (decide (f i < f i)) at E
    simp only [min_eq_right (Nat.le_succ _),lt_self_iff_false,decide_false] at R E
    exact ⟨d,by simpa using hd.trans (Nat.le_succ _),z,
      R.lift _ id (by intros; simp [restart, *]),by simp [restart,E]⟩
  | succ l ih =>
    intro j hj
    obtain ⟨d,hd,z,R,E⟩ := H ⟨i,⟨j,by omega⟩⟩
    change Run F s 0 (U j) d z 0 (U (min (j+1) (f i))) at R
    change F z (U (min (j+1) (f i)) 0) = .inl (decide (j < f i)) at E
    have hj' : j < f i := by omega
    simp only [min_eq_left (show j+1 ≤ f i from hj'),hj',decide_true] at R E
    obtain ⟨m,hm,y,r,e⟩ := ih (j+1) (by omega)
    change d ≤ p (n i) at hd
    refine ⟨d+(m+1),by rw [Nat.succ_mul]; omega,y,
      (R.lift (restart F s) id (by intros; simp [restart, *])).trans
        (.cons (r := s) (d := 1) (x := U (j+1) 0) (by simp [restart,E]) ?_),e⟩
    simpa [move] using r

def Origin (t : I → Tape A) := ∃ a : A → Bool, ∀ i j, a (t i j) = decide (j = 0)
theorem Origin.pair (h : Origin t) (w : I → Tape B) : Origin (FO.pair t w) := by
  obtain ⟨a,H⟩ := h
  exact ⟨fun x => a x.1,H⟩
theorem Origin.pull {J : Type*} (h : Origin t) (r : J → I) : Origin (fun j => t (r j)) := by
  obtain ⟨a,H⟩ := h
  exact ⟨a,fun j => H (r j)⟩

/-- Edit a prefix, process its boundary, then rewind using the origin marker. -/
theorem sweep (hf : Bound n f) (o : Origin u) (go : A → Bool)
    (edit last : A → A) (read : A → Bool)
    (hg : ∀ i j, j ≤ f i → go (t i j) = decide (j < f i))
    (he : ∀ i j, u i j = if j < f i then edit (t i j)
      else if j = f i then last (t i j) else t i j) :
    Can n t u (fun i => read (t i (f i))) := by
  obtain ⟨a,H⟩ := o
  let F : Row (Option Bool) A
    | none, x => if go x then .inr (none,edit x,2) else .inr (some (read x),last x,1)
    | some b, x => if a x then .inl b else .inr (some b,x,0)
  obtain ⟨p,hp,P⟩ := (hf.add (hf.add (.const 1)))
  refine Raw.can ⟨Option Bool,inferInstance,F,none,p,hp,fun i => ⟨_,P i,some (read (t i (f i))),?_ ,?_⟩⟩
  · let T := fun k j => if j < k then u i j else t i j
    have run : ∀ k ≤ f i, Run F none 0 (t i) k none k (T k) := by
      intro k hk
      induction k with
      | zero => simpa [T] using (Run.refl (f := F) none 0 (t i))
      | succ k ih =>
        refine (ih (by omega)).trans (m := 1)
          (.cons (r := none) (x := edit (t i k)) (d := 2) ?_ ?_)
        · simp [F,T,hg i k (by omega),show k < f i by omega]
        · have e : Function.update (T k) k (edit (t i k)) = T (k+1) := by
            funext j
            by_cases h : j = k
            · subst j; simp [T,he i k,show k < f i by omega]
            · simp [Function.update_of_ne h,T,show j < k+1 ↔ j < k by omega]
          rw [e]; exact .refl ..
    have back : ∀ k, Run F (some (read (t i (f i)))) k (u i) k
        (some (read (t i (f i)))) 0 (u i) := by
      intro k
      induction k with
      | zero => exact .refl ..
      | succ k ih =>
        refine .cons (r := some (read (t i (f i)))) (x := u i (k+1)) (d := 0) ?_ ?_
        · simp [F,H]
        · simpa [move] using ih
    refine (run _ le_rfl).trans (.cons (r := some (read (t i (f i))))
      (x := last (t i (f i))) (d := 1) ?_ ?_)
    · simp [F,T,hg]
    · have e : Function.update (T (f i)) (f i) (last (t i (f i))) = u i := by
        funext j
        by_cases h : j = f i
        · subst j; simp [he]
        · rw [Function.update_of_ne h]
          by_cases h' : j < f i
          · simp [T,h']
          · simp [T,h',he,h]
      rw [e]; exact back _
  · simp [F,H]

theorem Can.recode (h : Can n t u b) (e : A ≃ B) :
    Can n (fun i => e ∘ t i) (fun i => e ∘ u i) b := by
  obtain ⟨C,hC,y,H⟩ := h
  exact ⟨C,hC,y,H.recode (Equiv.prodCongr e (Equiv.refl C))⟩

def mark (t : I → Tape A) (f : I → ℕ) : I → Tape (A × Bool) :=
  fun i j => (t i j,decide (j < f i))
theorem Origin.mark (o : Origin t) (f : I → ℕ) : Origin (FO.mark t f) :=
  o.pair _
def Prefix (t : I → Tape A) (f : I → ℕ) :=
  ∃ a : A → Bool, ∀ i j, a (t i j) = decide (j < f i)
theorem Prefix.top : Prefix (mark t f) f := ⟨Prod.snd,fun _ _ => rfl⟩
theorem Prefix.pull {J : Type*} (h : Prefix t f) (r : J → I) :
    Prefix (fun i => t (r i)) (fun i => f (r i)) := by
  obtain ⟨a,H⟩ := h
  exact ⟨a,fun i => H (r i)⟩
theorem Prefix.mark (h : Prefix t f) (g : I → ℕ) : Prefix (FO.mark t g) f := by
  obtain ⟨a,H⟩ := h
  exact ⟨fun x => a x.1,H⟩

theorem peek (o : Origin t) (hf : Bound n f) (h : Prefix t f) (a : A → Bool) :
    Can n t t (fun i => a (t i (f i))) := by
  obtain ⟨p,P⟩ := h
  exact sweep hf o p id id a (fun i j _ => P i j) (by simp)

theorem inc (o : Origin t) (hf : Bound n f) :
    Can n (mark t f) (mark t (fun i => f i + 1)) (fun _ => true) := by
  refine sweep (t := mark t f) hf (o.mark _) Prod.snd id
    (fun x => (x.1,true)) (fun _ => true) (by intros; rfl) ?_
  intro i j
  simp only [mark,id]
  split_ifs <;> simp_all <;> omega

theorem clearMark (o : Origin t) (hf : Bound n f) (a : A → Bool) :
    Can n (mark t f) (pair t (blank false)) (fun i => a (t i (f i))) := by
  refine sweep (t := mark t f) hf (o.pair (blank false)) Prod.snd
    (fun x => (x.1,false)) id (fun x => a x.1) (by intros; rfl) ?_
  intro i j
  simp only [mark,pair,blank,id]
  split_ifs <;> simp_all

/-- Address arithmetic needed for row-major indexing. Multiplication iterates over a unary prefix on an existing track. -/
inductive Addr (n : I → ℕ) (t : I → Tape A) : (I → ℕ) → Prop where
  | zero : Addr n t (fun _ => 0)
  | one : Addr n t (fun _ => 1)
  | add {f g : I → ℕ} : Addr n t f → Addr n t g → Addr n t (fun i => f i + g i)
  | mul {f g : I → ℕ} : Prefix t f → Bound n f → Addr n t g → Addr n t (fun i => f i * g i)

theorem Addr.bound (h : Addr n t f) : Bound n f := by
  induction h with
  | zero => exact .const _
  | one => exact .const _
  | add _ _ a b => exact a.add b
  | mul _ b _ a => exact b.mul a

/-- Add an address to the top unary counter. The view allows recursive calls under additional loop counters. -/
theorem Addr.acc (h : Addr n t f) {J : Type*} (r : J → I) {B : Type}
    (T : J → Tape B) (view : B → A) (eq : ∀ i j, view (T i j) = t (r i) j)
    (o : Origin T) {x : J → ℕ} (hx : Bound (fun i => n (r i)) x) :
    Can (fun i => n (r i)) (mark T x) (mark T (fun i => x i + f (r i))) (fun _ => true) := by
  induction h generalizing J B with
  | zero => exact test (fun _ => true)
  | one => exact inc o hx
  | @add f g a b ia ib =>
    simp only [← Nat.add_assoc]
    exact (ia r T view eq o hx).seq (ib r T view eq o (hx.add (a.bound.pull r))) (fun _ y => y)
  | @mul f g a b c ih =>
    let N := fun i => n (r i)
    let m := fun i => f (r i)
    let X := fun i k => x i + k * g (r i)
    let U := fun i k j => ((T i j,decide (j < X i k)),decide (j < k))
    have bm := b.pull r
    have bx : Bound N (fun i => X i (m i)) := hx.add (bm.mul (c.bound.pull r))
    have step : Can (fun i : Steps m => N i.1) (fun i => U i.1 i.2)
        (fun i => U i.1 (min (i.2.val+1) (m i.1))) (fun i => decide (i.2.val < m i.1)) := by
      let D := fun i : Steps m => i.1
      let k := fun i : Steps m => i.2.val
      have bk : Bound (fun i => N (D i)) k :=
        (bm.pull D).mono (fun i => Nat.le_of_lt_succ i.2.isLt)
      have bz := (hx.pull D).add (bk.mul (c.bound.pull (r ∘ D)))
      obtain ⟨p,P⟩ := a
      have pr := peek (((o.pull D).mark (fun i => X (D i) (k i))).mark k) bk
        Prefix.top (fun y => p (view y.1.1))
      simp only [mark,eq,P] at pr
      apply Can.guard (b := fun i : Steps m => decide (k i < m (D i))) pr
      · let W := {i : Steps m // decide (k i < m (D i)) = true}
        let d := fun i : W => D i.val
        let l := fun i : W => k i.val
        let V := fun i : W => T (d i)
        let z := fun i : W => X (d i) (l i)
        have h₁ := inc ((o.pull d).mark z) (bk.pull (fun i : W => i.val))
        have h₂ := ih (r ∘ d) (mark V (fun i => l i + 1)) (fun y => view y.1)
          (fun i j => eq (d i) j) ((o.pull d).mark _) (bz.pull (fun i : W => i.val))
        let swap : (B × Bool) × Bool ≃ (B × Bool) × Bool :=
          ⟨fun y => ((y.1.1,y.2),y.1.2),fun y => ((y.1.1,y.2),y.1.2),fun _ => rfl,fun _ => rfl⟩
        have H := h₁.seq (h₂.recode swap) (fun _ y => y)
        suffices E : (fun i : W => U (d i) (min (l i+1) (m (d i)))) =
            (fun i j => ((T (d i) j,decide (j < z i + g (r (d i)))),decide (j < l i+1))) by
          change Can _ _ (fun i : W => U (d i) (min (l i+1) (m (d i)))) _
          rw [E]; exact H
        funext i j
        have hl : l i + 1 ≤ m (d i) := of_decide_eq_true i.property
        simp [U,min_eq_left hl,z,X,Nat.succ_mul,Nat.add_assoc]
      · intro i hi
        have hl : m i.1 ≤ i.2.val := Nat.le_of_not_gt (of_decide_eq_false hi)
        have he : min (i.2.val+1) (m i.1) = i.2.val := by have := i.2.isLt; omega
        change U i.1 i.2.val = U i.1 (min (i.2.val+1) (m i.1))
        rw [he]
    have R := repeatUntil bm U step
    have E : (fun i => U i 0) = pair (mark T x) (blank false) := by
      funext i j; simp [U,X,pair,mark,blank]
    rw [E] at R
    exact hide false (R.seq (clearMark (o.mark _) bm (fun _ => true)) (fun _ y => y))

theorem Addr.read (o : Origin t) (h : Addr n t f) (a : A → Bool) :
    Can n t t (fun i => a (t i (f i))) := by
  have H := h.acc id t id (fun _ _ => rfl) o (Bound.const 0)
  simp only [id_eq,Nat.zero_add] at H
  have E : mark t (fun _ => 0) = pair t (blank false) := by
    funext i j; simp [mark,pair,blank]
  rw [E] at H
  exact hide false (H.seq (clearMark o h.bound a) (fun _ y => y))

open scoped Classical
def Dec (n : I → ℕ) (t : I → Tape A) (P : I → Prop) :=
  Can n t t (fun i => decide (P i))
variable {P Q : I → Prop}
theorem Dec.congr (h : Dec n t P) (e : ∀ i, P i ↔ Q i) : Dec n t Q := by
  rwa [← show P = Q from funext fun i => propext (e i)]
theorem Dec.imp (h : Dec n t P) (k : Dec n t Q) :
    Dec n t (fun i => P i → Q i) := by
  unfold Dec at *
  simpa using h.seq k (fun x y => !x || y)

abbrev Points (n : I → ℕ) := Σ i, Fin (n i)
def extend (t : I → Tape A) (n : I → ℕ) : Points n → Tape (A × Bool) :=
  mark (fun i => t i.1) (fun i => i.2.val)

/-- The loop counter ends at the first failing label, or at n when all tests pass. -/
theorem allDec (o : Origin t) (a : Prefix t n) (P : Points n → Prop)
    (h : Dec (fun i => n i.1) (extend t n) P) :
    Dec n t (fun i => ∀ j : Fin (n i), P ⟨i,j⟩) := by
  classical
  let bad := fun i k => ∀ h : k < n i, ¬ P ⟨i,⟨k,h⟩⟩
  have ex : ∀ i, ∃ k, bad i k := fun i => ⟨n i,fun h => False.elim (by omega)⟩
  let m := fun i => Nat.find (ex i)
  have le : ∀ i, m i ≤ n i := fun i => Nat.find_min' (ex i) (fun h => False.elim (by omega))
  have good : ∀ i (k : Fin (n i)), k.val < m i → P ⟨i,k⟩ := by
    intro i k hk
    by_contra e
    exact Nat.find_min (ex i) hk (fun _ => e)
  have fail : ∀ i (e : m i < n i), ¬ P ⟨i,⟨m i,e⟩⟩ := fun i => Nat.find_spec (ex i)
  have bm : Bound n m := Bound.self.mono le
  let T := fun i k j => (t i j,decide (j < k))
  obtain ⟨p,hp⟩ := a
  have step : Can (fun i : Steps m => n i.1) (fun i => T i.1 i.2)
      (fun i => T i.1 (min (i.2.val+1) (m i.1))) (fun i => decide (i.2.val < m i.1)) := by
    let D := fun i : Steps m => i.1
    let k := fun i : Steps m => i.2.val
    let U := mark (fun i => t (D i)) k
    have bk : Bound (fun i => n (D i)) k :=
      (bm.pull D).mono (fun i => Nat.le_of_lt_succ i.2.isLt)
    have r := peek ((o.pull D).mark k) bk Prefix.top (fun y => p y.1)
    simp only [mark,hp] at r
    let b := fun i => decide (k i < n (D i))
    let c := fun i => decide (k i < m (D i))
    have R : Can (fun i => n (D i)) U U (fun i => b i && c i) := by
      refine Can.combine (b := b) (c := c) r id (· && ·) ?_ (by intro i hi; exact ⟨rfl,by simp [show b i = false from hi]⟩)
      let W := {i // id (b i) = true}
      let d := fun i : W => (⟨D i.val,⟨k i.val,of_decide_eq_true i.property⟩⟩ : Points n)
      have e : (fun i => P (d i)) = (fun i : W => k i.val < m (D i.val)) := by
        funext i
        apply propext
        refine ⟨fun h' => ?_,good (D i.val) (d i).2⟩
        have hl : k i.val ≤ m (D i.val) := Nat.le_of_lt_succ i.val.2.isLt
        apply Nat.lt_of_le_of_ne hl
        intro eq
        have H : k i.val < n (D i.val) := of_decide_eq_true i.property
        have E : d i = ⟨D i.val,⟨m (D i.val),eq ▸ H⟩⟩ := by
          simp [d,eq]
        rw [E] at h'
        exact fail _ _ h'
      have H := Can.pull h d
      change Can _ _ _ (fun i => decide ((fun i => P (d i)) i)) at H
      rw [e] at H
      convert H using 1 <;> try rfl
      all_goals  funext i; apply Bool.eq_iff_iff.mpr; simp [c]
    have E : (fun i => b i && c i) = c := by
      funext i
      simp [b,c]
      exact fun e => lt_of_lt_of_le e (le _)
    rw [E] at R
    apply R.guard
    · let W := {i // c i = true}
      have E' : (fun i : W => min (k i.val+1) (m (D i.val))) = fun i => k i.val+1 :=
        funext fun i => min_eq_left (show k i.val+1 ≤ m (D i.val) from of_decide_eq_true i.property)
      change Can _ _ (mark (fun i : W => t (D i.val)) (fun i => min (k i.val+1) (m (D i.val)))) _
      rw [E']
      exact inc (o.pull (fun i : W => D i.val)) (bk.pull Subtype.val)
    · intro i hi
      have hl : m i.1 ≤ i.2.val := Nat.le_of_not_gt (of_decide_eq_false hi)
      have he : min (i.2.val+1) (m i.1) = i.2.val := by have := i.2.isLt; omega
      change T i.1 i.2.val = T i.1 (min (i.2.val+1) (m i.1))
      rw [he]
  have R := repeatUntil bm T step
  have E : (fun i => T i 0) = pair t (blank false) := by
    funext i j; simp [T,pair,blank]
  rw [E] at R
  have H := hide false (R.seq (clearMark o bm p) (fun _ y => !y))
  have eq : (fun i => !p (t i (m i))) = fun i => decide (∀ j : Fin (n i), P ⟨i,j⟩) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [hp,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    exact ⟨fun e j => good i j (lt_of_lt_of_le j.isLt (Nat.le_of_not_gt e)),
      fun h' e => fail i e (h' _)⟩
  rw [eq] at H
  unfold Dec; convert H using 1; funext i; apply Bool.eq_iff_iff.mpr; simp

theorem block {d : ℕ} (F : Fin d → List A) (i : Fin d) {j : ℕ} {x : A}
    (h : (F i)[j]? = some x) :
    ((List.finRange d).flatMap F)[(((List.finRange d).take i.val).flatMap F).length + j]? =
      some x := by
  have hl : i.val < (List.finRange d).length := by simp
  have E := List.take_append_drop i.val (List.finRange d)
  rw [List.drop_eq_getElem_cons hl, List.getElem_finRange,
    show Fin.cast _ (⟨i.val,hl⟩ : Fin (List.finRange d).length) = i from Fin.ext rfl] at E
  conv => lhs; arg 1; rw [← E,List.flatMap_append,List.flatMap_cons]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
  exact h

theorem uniformLength {d : ℕ} (F : Fin d → List A) {m : ℕ}
    (h : ∀ i, (F i).length = m) (l : List (Fin d)) :
    (l.flatMap F).length = l.length * m := by
  induction l with
  | nil => simp
  | cons i l ih => simp [h,ih,Nat.succ_mul,Nat.add_comm]

def index {n : ℕ} : {k : ℕ} → (Fin k → Fin n) → ℕ
  | 0,_ => 0
  | k+1,t => (t 0).val * n^k + index (Fin.tail t)

theorem rowsLen (n k : ℕ) : (tableRows n k).length = n^k := by
  induction k with
  | zero => simp [tableRows]
  | succ k ih =>
    rw [tableRows,uniformLength _ (m := n^k) (by intro; simp [ih]),List.length_finRange,pow_succ']

theorem rowAt {n k : ℕ} (t : Fin k → Fin n) :
    (tableRows n k)[index t]? = some t := by
  induction k with
  | zero =>
    have e : t = Fin.elim0 := Subsingleton.elim _ _
    simp [tableRows,index,e]
  | succ k ih =>
    let F : Fin n → List (Fin (k+1) → Fin n) := fun i : Fin n => (tableRows n k).map fun t => Fin.cons i t
    have H := block F (t 0) (j := index (Fin.tail t)) (x := t)
      (by simp [F,List.getElem?_map,ih,Fin.cons_self_tail])
    rw [uniformLength F (m := n^k) (by intro; simp [F,rowsLen]),List.length_take,
      List.length_finRange,min_eq_left (t 0).isLt.le] at H
    exact H

variable {L : Language.{u,v}} [L.IsRelational] {d m k : ℕ}
abbrev OrderOf (L : Language.{u,v}) (d : ℕ) := Fin d ≃ (Σ k, L.Relations k)
variable (s : OrderOf L d)
def span (n : ℕ) (l : List (Fin d)) := (l.map fun i => n^(s i).1).sum
def start (n : ℕ) (l : List (Fin d)) := n + 1 + span s n l
def loc (n : ℕ) (R : L.Relations k) (x : Fin k → Fin n) :=
  start s n ((List.finRange d).take (s.symm ⟨k,R⟩).val) + index x
def slot (n j i : ℕ) := start s n (List.finRange d) + n*j + i

def bit (w : Word) (i : ℕ) := w[i]?.getD false
@[instance_reducible] def model (w : Word) (n : ℕ) : L.Structure (Fin n) where
  RelMap R x := bit w (loc s n R x) = true

theorem Addr.ofPrefix (a : Prefix t f) (b : Bound n f) : Addr n t f := by
  simpa using Addr.mul a b Addr.one

theorem powerAddr (a : Prefix t n) (k : ℕ) : Addr n t (fun i => n i ^ k) := by
  induction k with
  | zero => simpa using (Addr.one (n := n) (t := t))
  | succ k ih => simp only [pow_succ']; exact .mul a .self ih

omit [L.IsRelational] in
theorem startAddr (a : Prefix t n) (l : List (Fin d)) :
    Addr n t (fun i => start s (n i) l) := by
  apply Addr.add ((Addr.ofPrefix a .self).add .one)
  induction l with
  | nil => exact .zero
  | cons j l ih => simpa [span] using (powerAddr a (s j).1).add ih

theorem indexAddr (a : Prefix t n) (x : ∀ i, Fin k → Fin (n i))
    (h : ∀ j, Prefix t (fun i => (x i j).val)) : Addr n t (fun i => index (x i)) := by
  induction k with
  | zero => exact .zero
  | succ k ih =>
    simp only [index]
    exact .add (.mul (h 0) (.mono .self fun i => (x i 0).isLt.le) (powerAddr a k))
      (ih (fun i => Fin.tail (x i)) (fun j => h j.succ))

structure Access (n : I → ℕ) (t : I → Tape A) (w : I → Word) : Prop where
  origin : Origin t
  size : Prefix t n
  input : ∃ p : A → Bool, ∀ i j, p (t i j) = bit (w i) j

variable {w : I → Word}
theorem Access.next (a : Access n t w) :
    Access (fun i : Points n => n i.1) (extend t n) (fun i => w i.1) := by
  obtain ⟨p,hp⟩ := a.input
  exact ⟨(a.origin.pull Sigma.fst).mark _,(a.size.pull Sigma.fst).mark _,
    fun x => p x.1,fun i j => hp _ _⟩

theorem Access.read (a : Access n t w) (h : Addr n t f) :
    Dec n t (fun i => bit (w i) (f i) = true) := by
  obtain ⟨p,hp⟩ := a.input
  have H := h.read a.origin p
  simp only [hp] at H
  unfold Dec
  convert H using 1
  funext i; apply Bool.eq_iff_iff.mpr; simp

theorem eqDec (o : Origin t) (x y : ∀ i, Fin (n i))
    (a : Prefix t (fun i => (x i).val)) (b : Prefix t (fun i => (y i).val)) :
    Dec n t (fun i => x i = y i) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  have H := (peek o (Bound.self.mono (fun i => (x i).isLt.le)) ⟨p,hp⟩ q).seq
    (peek o (Bound.self.mono (fun i => (y i).isLt.le)) ⟨q,hq⟩ p) (fun a b => !(a || b))
  unfold Dec
  convert H using 1
  funext i; apply Bool.eq_iff_iff.mpr
  simp [hp,hq,Fin.ext_iff]; omega

def sat (n : ℕ) (w : Word) (φ : L.BoundedFormula (Fin m) k)
    (a : Fin m → Fin n) (b : Fin k → Fin n) : Prop :=
  letI := model s w n
  φ.Realize a b

theorem variableTerm {α : Type} (x : L.Term α) : ∃ i, x = .var i := by
  cases x with
  | var i => exact ⟨i,rfl⟩
  | func f => exact isEmptyElim f

theorem formulaDec (φ : L.BoundedFormula (Fin m) k)
    (access : Access n t w) (a : ∀ i, Fin m → Fin (n i)) (b : ∀ i, Fin k → Fin (n i))
    (ha : ∀ j, Prefix t (fun i => (a i j).val))
    (hb : ∀ j, Prefix t (fun i => (b i j).val)) :
    Dec n t (fun i => sat s (n i) (w i) φ (a i) (b i)) := by
  induction φ generalizing I A with
  | falsum =>
    unfold Dec; convert test (n := n) (t := t) (fun _ => false) using 1
    funext i; apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]; exact iff_of_false (fun h => h) (by decide)
  | equal x y =>
    obtain ⟨j,rfl⟩ := variableTerm x
    obtain ⟨l,rfl⟩ := variableTerm y
    have H : ∀ z, Prefix t (fun i => (Sum.elim (a i) (b i) z).val) := by
      rintro (z|z); exact ha z; exact hb z
    exact eqDec access.origin (fun i => Sum.elim (a i) (b i) j)
      (fun i => Sum.elim (a i) (b i) l) (H j) (H l)
  | @rel k l R ts =>
    choose z hz using fun j => variableTerm (ts j)
    rw [show ts = fun j => .var (z j) from funext hz]
    let x := fun i j => Sum.elim (a i) (b i) (z j)
    have H : ∀ j, Prefix t (fun i => (x i j).val) := by
      intro j
      unfold x
      cases z j with
      | inl r => exact ha r
      | inr r => exact hb r
    exact access.read ((startAddr s access.size ((List.finRange d).take (s.symm ⟨_,R⟩).val)).add
      (indexAddr access.size x H))
  | imp _ _ ih jh => exact (ih access a b ha hb).imp (jh access a b ha hb)
  | @all k p ih =>
    let a' := fun i : Points n => a i.1
    let b' : ∀ i : Points n, Fin (k+1) → Fin (n i.1) := fun i => Fin.snoc (b i.1) i.2
    have hb' : ∀ j, Prefix (extend t n) (fun i => (b' i j).val) := by
      intro j
      induction j using Fin.lastCases with
      | last => simp only [b',Fin.snoc_last]; exact Prefix.top
      | cast j => simp only [b',Fin.snoc_castSucc]; exact ((hb j).pull Sigma.fst).mark _
    exact allDec access.origin access.size _ (ih access.next a' b'
      (fun j => ((ha j).pull Sigma.fst).mark _) hb')

theorem allTuples {I : Type} {n : I → ℕ} {w : I → Word} {t : I → Tape A}
    (access : Access n t w) (P : ∀ i, (Fin m → Fin (n i)) → Prop)
    (h : ∀ {J B : Type} (r : J → I) (T : J → Tape B),
      Access (fun j => n (r j)) T (fun j => w (r j)) →
      (∀ f, Prefix t f → Prefix T (fun j => f (r j))) →
      ∀ a : ∀ j, Fin m → Fin (n (r j)), (∀ l, Prefix T (fun j => (a j l).val)) →
      Dec (fun j => n (r j)) T (fun j => P (r j) (a j))) :
    Dec n t (fun i => ∀ a, P i a) := by
  induction m generalizing I A with
  | zero =>
    apply (h id t access (fun _ e => e) (fun _ => Fin.elim0) (fun l => Fin.elim0 l)).congr
    exact fun i => ⟨fun e a => Subsingleton.elim (Fin.elim0 : Fin 0 → Fin (n i)) a ▸ e,
      fun e => e _⟩
  | succ m ih =>
    let Q := fun (i : Points n) (a : Fin m → Fin (n i.1)) => P i.1 (Fin.cons i.2 a)
    have aux : Dec (fun i : Points n => n i.1) (extend t n) (fun i => ∀ a, Q i a) := by
      apply ih access.next Q
      intro J B r T H keep a ha
      -- The first coordinate must remain readable under further quantification.
      apply h (fun j => (r j).1) T H (fun _ e => keep _ ((e.pull Sigma.fst).mark _)) (fun j => Fin.cons (r j).2 (a j))
      intro l
      induction l using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact keep _ Prefix.top
      | succ l => simp only [Fin.cons_succ]; exact ha l
    apply (allDec access.origin access.size _ aux).congr
    intro i
    exact ⟨fun e a => by simpa [Q] using e (a 0) (Fin.tail a),fun e _ _ => e _⟩

theorem Dec.finAll (Q : Fin m → I → Prop) (h : ∀ j, Dec n t (Q j)) :
    Dec n t (fun i => ∀ j, Q j i) := by
  induction m with
  | zero =>
    have H := test (n := n) (t := t) (fun _ => true)
    unfold Dec; convert H using 1
    funext i; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact ⟨fun _ => trivial,fun _ j => Fin.elim0 j⟩
  | succ m ih =>
    have H := ih (fun j => Q j.succ) (fun j => h j.succ)
    have K := Can.seq (h 0) H (· && ·)
    unfold Dec; convert K using 1
    funext i; apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.and_eq_true]
    exact Fin.forall_fin_succ

/-- Quantify over free assignments and test their singleton tables. This also defines a total answer on malformed words. -/
def eval (φ : TupleFormula L m) (n : ℕ) (w : Word) :=
  ∀ a : Fin m → Fin n, (∀ j, bit w (slot s n j.val (a j).val) = true) →
    sat s n w φ a default

theorem evalDec {I : Type} {n : I → ℕ} {t : I → Tape A} {w : I → Word}
    (φ : TupleFormula L m) (access : Access n t w) :
    Dec n t (fun i => eval s φ (n i) (w i)) := by
  apply allTuples access
  intro J B r T H _ a ha
  apply Dec.imp _ (formulaDec s φ H a (fun _ => default) ha (fun j => Fin.elim0 j))
  apply Dec.finAll
  intro j
  apply H.read
  have natAddr : ∀ k, Addr (fun i => n (r i)) T (fun _ => k) := by
    intro k
    induction k with
    | zero => exact .zero
    | succ k ih => exact ih.add .one
  exact ((startAddr s H.size _).add (.mul H.size .self (natAddr j.val))).add
    (.ofPrefix (ha j) (.mono .self (fun i => (a i j).isLt.le)))

section Code
variable [Finite (Σ k, L.Relations k)] {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
    {N : ℕ} (label : Fin N ≃ M) (a : Fin m → M)
noncomputable def tables (j : Fin d) : Word :=
  (tableRows N (s j).1).map fun x => decide (RelMap (s j).2 (label ∘ x))
def names (j : Fin m) : Word :=
  (List.finRange N).map fun i => decide (i = label.symm (a j))
noncomputable def code := relationCode_value L s label ++ (List.finRange m).flatMap (names label a)

theorem codeEq : code s label a = fieldBits N ++
    ((List.finRange d).flatMap (tables s label) ++ (List.finRange m).flatMap (names label a)) :=
  List.append_assoc _ _ _

omit [L.IsRelational] [Finite (Σ k, L.Relations k)] [Finite M] [Nonempty M] in
theorem lenTables (l : List (Fin d)) :
    (l.flatMap (tables s label)).length = span s N l := by
  simp [List.length_flatMap,tables,rowsLen,span]

theorem atRel (R : L.Relations k) (x : Fin k → Fin N) :
    bit (code s label a) (loc s N R x) = true ↔ RelMap R (label ∘ x) := by
  suffices ∀ z : Σ k, L.Relations k, ∀ y : Fin z.1 → Fin N,
      bit (code s label a) (loc s N z.2 y) = true ↔ RelMap z.2 (label ∘ y) from this ⟨_,R⟩ x
  intro z
  obtain ⟨j,rfl⟩ := s.surjective z
  intro y
  let F := tables s label
  have h := block F j (j := index y) (x := decide (RelMap (s j).2 (label ∘ y)))
    (by simp only [F,tables,List.getElem?_map,rowAt,Option.map_some])
  rw [show F = tables s label from rfl,lenTables] at h
  have lt := (List.getElem?_eq_some_iff.mp h).choose
  have len : (fieldBits N).length = N+1 := by simp [fieldBits]
  unfold bit loc start
  rw [s.symm_apply_apply,codeEq,Nat.add_assoc,List.getElem?_append_right (by rw [len]; omega),
    len,Nat.add_sub_cancel_left,List.getElem?_append_left lt,h]
  exact decide_eq_true_eq.to_iff

theorem atName (j : Fin m) (i : Fin N) :
    bit (code s label a) (slot s N j.val i.val) = true ↔ i = label.symm (a j) := by
  have h := block (names label a) j (j := i.val) (x := decide (i = label.symm (a j)))
    (by simp [names])
  rw [uniformLength _ (m := N) (by intro; simp [names]),List.length_take,List.length_finRange,
    min_eq_left j.isLt.le,Nat.mul_comm j.val] at h
  have e : (fieldBits N ++ (List.finRange d).flatMap (tables s label)).length =
      start s N (List.finRange d) := by rw [List.length_append,lenTables]; simp [fieldBits,start]
  unfold bit slot
  rw [codeEq,← List.append_assoc,Nat.add_assoc,List.getElem?_append_right (by rw [e]; omega),
    e,Nat.add_sub_cancel_left,h]
  exact decide_eq_true_eq.to_iff

theorem evalCode (φ : TupleFormula L m) :
    eval s φ N (code s label a) ↔ φ.Realize a := by
  let _ := model s (code s label a) N
  let E : Fin N ≃[L] M := { label with
    map_fun' := fun f => isEmptyElim f
    map_rel' := fun R x => (atRel s label a R x).symm }
  have H : sat s N (code s label a) φ (label.symm ∘ a) default ↔ φ.Realize a := by
    have h := StrongHomClass.realize_formula E φ (v := label.symm ∘ a)
    have e : E ∘ (label.symm ∘ a) = a := funext fun i => label.apply_symm_apply _
    rw [e] at h
    exact h.symm
  constructor
  · intro h
    exact H.mp (h _ (fun j => (atName s label a j _).mpr rfl))
  · intro h b hb
    rw [show b = label.symm ∘ a from funext fun j => (atName s label a j _).mp (hb j)]
    exact H.mpr h
end Code

def size : Word → ℕ
  | true :: l => size l + 1
  | _ => 0

theorem size_le (w : Word) : size w ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons x l ih => cases x <;> simp [size,ih]

theorem size_header (n : ℕ) (w : Word) : size (fieldBits n ++ w) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold fieldBits at *
    rw [List.replicate_succ,List.cons_append,List.cons_append,size,ih]

theorem header (w : Word) (j : ℕ) (h : j ≤ size w) :
    bit w j = decide (j < size w) := by
  induction w generalizing j with
  | nil => simp [bit,size]
  | cons x l ih =>
    cases x with
    | false =>
      simp [size] at h
      subst j; rfl
    | true =>
      cases j with
      | zero => simp [bit,size]
      | succ j => simpa [size,bit] using ih j (Nat.le_of_succ_le_succ h)

abbrev Cell := (Option Bool × Bool) × Bool
def init (x : Option Bool) : Cell := ((x,false),false)
def base (w : Word) (j : ℕ) := (w[j]?,decide (j = 0))
def readyTape := mark base size

/-- Mark cell zero and copy the initial run of ones to an isolated size track. -/
theorem setup :
    Can size (fun w i => init w[i]?) readyTape (fun _ => true) := by
  have H : Can size (fun w i => init w[i]?) (pair base (blank false)) (fun _ => true) := by
    let F : Row Bool Cell := fun r x => if r then .inl true else .inr (true,((x.1.1,true),false),1)
    refine Raw.can ⟨Bool,inferInstance,F,false,_,polyOps.1 1,fun w =>
      ⟨1,le_rfl,true,.cons (r := true) (d := 1) (x := ((w[0]?,true),false)) rfl ?_,rfl⟩⟩
    have e : Function.update (fun i => init w[i]?) 0 ((w[0]?,true),false) =
        pair base (blank false) w := by
      funext j
      cases j <;> simp [pair,base,init,blank]
    rw [e]; exact .refl ..
  have o : Origin base := ⟨Prod.snd,fun _ _ => rfl⟩
  apply H.seq (op := fun _ y => y) (c := fun _ => true)
  refine sweep Bound.self (o.mark size) (fun x => x.1.1.getD false)
    (fun x => (x.1,true)) id (fun _ => true) header ?_
  intro w j
  simp only [pair,blank,mark,id]
  split_ifs <;> simp_all

theorem runEval (φ : TupleFormula L m) :
    Can size (fun w i => init w[i]?) readyTape (fun w => decide (eval s φ (size w) w)) := by
  have o : Origin base := ⟨Prod.snd,fun _ _ => rfl⟩
  have a : Access size readyTape id :=
    ⟨o.mark size,Prefix.top,fun x => x.1.1.getD false,fun _ _ => rfl⟩
  exact setup.seq (evalDec s φ a) (fun _ y => y)

theorem machineEval (φ : TupleFormula L m) :
    ∃ T : Machine, deterministic T ∧ polyTime T ∧
      ∃ c k : ℕ, ∀ w, (accepts T w ↔ eval s φ (size w) w) ∧
        ∀ r, branch T w r → ∃ t ≤ c * (size w + 1)^k, halting T (r t) := by
  obtain ⟨B,hB,x,S,hS,F,z,p,hp,H⟩ := runEval s φ
  obtain ⟨T,det,correct,_⟩ := compileControl F z (fun a => (init a,x))
  obtain ⟨c,k,bound⟩ := (polyOps.2.2 _ _ hp (polyOps.1 1)).1
  have aux : ∀ w, (accepts T w ↔ eval s φ (size w) w) ∧
      ∀ r, branch T w r → ∃ t ≤ c * (size w + 1)^k, halting T (r t) := by
    intro w
    obtain ⟨d,hd,y,R,E⟩ := H w
    have out := correct w d _ ⟨y,0,_,R,E⟩
    have stop : ∀ r, branch T w r → halting T (r (d+1)) := by
      intro r hr
      unfold halting halting_value
      rw [out r hr]; split <;> simp
    constructor
    · constructor
      · rintro ⟨r,hr,l,hl⟩
        have e : (r (d+1)).state = 0 := by
          rcases le_total l (d+1) with h|h
          · rw [later T hr (n := l) (Or.inl hl) h,hl]
          · rw [later T hr (stop r hr) h] at hl
            exact hl
        rw [out r hr] at e
        split at e
        · exact of_decide_eq_true (by assumption)
        · exact False.elim (by have := congrArg Fin.val e; simp at this)
      · intro h
        obtain ⟨r,hr⟩ := branch_exists T w
        refine ⟨r,hr,d+1,?_⟩
        rw [out r hr,ite_eq_left (decide_eq_true h)]
    · exact fun r hr => ⟨d+1,(Nat.add_le_add_right hd 1).trans (bound _),stop r hr⟩
  refine ⟨T,det,⟨c,k,?_⟩,c,k,aux⟩
  intro w r hr
  obtain ⟨l,hl,stop⟩ := (aux w).2 r hr
  exact ⟨l,hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (size_le w) 1) _)),stop⟩

end FO

theorem evalFO : evalFO_type.{u,v,w} := by
  intro L _ _ d m s φ
  obtain ⟨T,hT,p,c,k,H⟩ := FO.machineEval s φ
  refine ⟨T,hT,p,c,k,?_⟩
  intro M _ _ _ n label a
  have h := H (FO.code s label a)
  have e : FO.size (FO.code s label a) = n := by rw [FO.codeEq,FO.size_header]
  rw [e,FO.evalCode] at h
  exact h

end JointFoundations.FND03
