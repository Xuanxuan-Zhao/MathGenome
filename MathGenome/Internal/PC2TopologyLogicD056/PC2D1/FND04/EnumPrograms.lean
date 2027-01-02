import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.EnumPrograms
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Pack

namespace PC2D1.FND04.Machine

theorem absorbing : Spec.absorbing := by
  intro P s y
  unfold observe step
  cases fetch P s.1 <;> simp [signal, advance]

private def reg : Instr → ℕ
  | .inc r _ | .dec r _ _ | .halt r | .out r _ => r
  | .jump _ => 0

/-- The finite projection retains all registers mentioned by the program, including register zero for the default halt. -/
private abbrev View (n : ℕ) := ℕ × (Fin n → ℕ)
private def cut (n : ℕ) (s : State) : View n := (s.1, fun i => s.2 i)
private def expand {n : ℕ} (s : View n) : State := (s.1, (init s.2).2)
private def act {n : ℕ} (i : Instr) (s : View n) :=
  (cut n (advance i (expand s)), signal i (expand s).2)

private theorem tuple {α : Type} [Primcodable α] {n : ℕ} {f : α → Fin n → ℕ}
    (h : ∀ i, Primrec fun x => f x i) : Primrec f :=
  Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr h).swap

private theorem actPR {n : ℕ} (i : Instr) : Primrec (@act n i) := by
  have rd (r : ℕ) : Primrec fun s : View n => (expand s).2 r := by
    by_cases h : r < n
    · simpa [expand, init, h] using
        (show Primrec fun s : View n => s.2 ⟨r,h⟩ from Primrec.fin_app.comp .snd (.const _))
    · simp only [expand, init, dite_eq_right h]
      exact .const _
  have same : Primrec fun s : View n => (cut n (expand s)).2 := by
    exact tuple fun j => rd j
  have wr (r : ℕ) (f : View n → ℕ) (hf : Primrec f) :
      Primrec fun s => (fun j : Fin n => Function.update (expand s).2 r (f s) j.val) := by
    apply tuple
    intro j
    by_cases e : j.val = r
    · simpa [e] using hf
    · simpa [e] using rd j
  cases i with
  | jump q => exact ((Primrec.const q).pair same).pair (.const _)
  | halt r => exact (Primrec.fst.pair same).pair (Primrec.option_some.comp ((Primrec.const true).pair (rd r)))
  | out r q => exact ((Primrec.const q).pair same).pair (Primrec.option_some.comp ((Primrec.const false).pair (rd r)))
  | inc r q => exact ((Primrec.const q).pair (wr r _ (Primrec.succ.comp (rd r)))).pair (.const _)
  | dec r z q =>
    refine Primrec.pair ?_ (.const _)
    exact (Primrec.ite (Primrec.eq.comp (rd r) (.const 0)) ((Primrec.const z).pair same)
      ((Primrec.const q).pair (wr r _ (Primrec.nat_sub.comp (rd r) (.const 1))))).of_eq
        fun s => by simp only [advance]; split <;> rfl

private theorem dispatch {n : ℕ} (P : Program) :
    Primrec fun a : ℕ × View n => act (fetch P a.1) a.2 := by
  induction P with
  | nil => exact (actPR (.halt 0)).comp .snd
  | cons i P ih =>
    exact (Primrec.ite (Primrec.eq.comp Primrec.fst (.const 0)) ((actPR i).comp .snd)
      (ih.comp ((Primrec.nat_sub.comp .fst (.const 1)).pair .snd))).of_eq
        fun ⟨k,s⟩ => by cases k <;> simp [fetch, List.getD]

private theorem correct {n : ℕ} (i : Instr) (h : reg i < n) (s : State) :
    act i (cut n s) = (cut n (advance i s), signal i s.2) := by
  cases i <;> simp only [reg] at h <;>
    simp [act, cut, expand, init, signal, advance, h, Function.update_apply,
      apply_ite, ite_apply]


private theorem eventPR (P : Program) (m : ℕ) : Primrec₂ (@event m P) := by
  obtain ⟨n,hn⟩ : ∃ n, ∀ q, reg (fetch P q) < n := by
    induction P with
    | nil => exact ⟨1, fun _ => Nat.zero_lt_one⟩
    | cons i p ih =>
      obtain ⟨n,h⟩ := ih
      refine ⟨max (reg i + 1) n, ?_⟩
      rintro (_|q)
      · exact Nat.le_max_left _ _
      · exact lt_of_lt_of_le (h q) (Nat.le_max_right _ _)
  let F := fun s : View n => act (fetch P s.1) s
  have hf : Primrec F := (dispatch P).comp (Primrec.fst.pair .id)
  have hc (s : State) : F (cut n s) = (cut n (step P s), observe P s) :=
    correct _ (hn _) s
  have hi : Primrec fun x : Fin m → ℕ => cut n (init x) := by
    refine (Primrec.const 0).pair (tuple fun i => ?_)
    by_cases h : i.val < m
    · simp only [init, dite_true, h]
      exact Primrec.fin_app.comp .id (.const _)
    · simp only [init, dite_eq_right h]
      exact .const _
  have hit : Primrec fun a : (Fin m → ℕ) × ℕ =>
      (fun s => (F s).1)^[a.2] (cut n (init a.1)) :=
    Primrec.nat_iterate .snd (hi.comp .fst) ((Primrec.fst.comp hf).comp Primrec.snd).to₂
  refine ((Primrec.snd.comp hf).comp hit).to₂.of_eq fun x t => ?_
  have e : (fun s => (F s).1)^[t] (cut n (init x)) = cut n ((step P)^[t] (init x)) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hc]
  simp only [e, hc, event]

theorem stages : Spec.stages := by
  intro P n
  have h := eventPR P n
  refine ⟨h, Primrec.eq.comp (h.comp .fst (Primrec.fst.comp .snd))
    (Primrec.option_some.comp (Primrec.snd.comp .snd)), ?_⟩
  have r : PrimrecRel fun (a : (Fin n → ℕ) × ℕ × Bool × ℕ) t =>
      event P a.1 t = some a.2.2 :=
    Primrec.eq.comp (h.comp (Primrec.fst.comp .fst) .snd)
      (Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp .fst)))
  exact (PRScheme.bounded (Primrec.succ.comp (Primrec.fst.comp .snd)) r).2.of_eq
    fun a => by simp [Nat.lt_succ_iff]

/-- Silent blocks use a decrementing loop whose test consumes one unit before the body runs. -/
private inductive Code
  | skip
  | inc (r : ℕ)
  | seq (a b : Code)
  | loop (r : ℕ) (a : Code)

private abbrev put := @Function.update ℕ (fun _ => ℕ) inferInstance

private inductive Runs : Code → Reg → Reg → Prop
  | skip (s) : Runs .skip s s
  | inc (s r) : Runs (.inc r) s (put s r (s r + 1))
  | seq {a b s t u} : Runs a s t → Runs b t u → Runs (.seq a b) s u
  | done {r a s} : s r = 0 → Runs (.loop r a) s s
  | again {r a s t u} : s r ≠ 0 → Runs a (put s r (s r - 1)) t →
      Runs (.loop r a) t u → Runs (.loop r a) s u

private def size : Code → ℕ
  | .skip | .inc _ => 1
  | .seq a b => size a + size b
  | .loop _ a => 1 + size a

/-- Lay out the block at p with an absolute continuation address q. -/
private def emit : Code → ℕ → ℕ → Program
  | .skip, _, q => [.jump q]
  | .inc r, _, q => [.inc r q]
  | .seq a b, p, q => emit a p (p + size a) ++ emit b (p + size a) q
  | .loop r a, p, q => .dec r q (p+1) :: emit a (p+1) p

@[simp] private theorem emit_length (a p q) : (emit a p q).length = size a := by
  induction a generalizing p q <;> simp_all [size,emit,Nat.add_comm]

private def At (P : Program) (p : ℕ) (l : Program) :=
  ∃ a b : Program, a.length = p ∧ P = a ++ l ++ b

private theorem At.split {P p a b} (h : At P p (a ++ b)) :
    At P p a ∧ At P (p + a.length) b := by
  obtain ⟨u,v,rfl,rfl⟩ := h
  exact ⟨⟨u,b ++ v,rfl,by simp⟩,⟨u ++ a,v,by simp,by simp⟩⟩

private theorem At.head {P p i a} (h : At P p (i :: a)) : fetch P p = i := by
  obtain ⟨u,v,rfl,rfl⟩ := h
  simp [fetch, List.getD]

private theorem At.tail {P p i a} (h : At P p (i :: a)) : At P (p+1) a :=
  (At.split (a := [i]) (b := a) h).2

/-- A finite run with no observable event before its endpoint. -/
private inductive Path (P : Program) : State → State → Prop
  | refl (s) : Path P s s
  | cons {s t} : observe P s = none → Path P (step P s) t → Path P s t

private theorem Path.trans {P s t u} (a : Path P s t) (b : Path P t u) : Path P s u := by
  induction a with
  | refl => exact b
  | cons h _ ih => exact .cons h (ih b)

private theorem compile {a s t} (h : Runs a s t) {P p q} (e : At P p (emit a p q)) :
    Path P (p,s) (q,t) := by
  induction h generalizing p q with
  | skip | inc =>
    apply Path.cons
    · simp [observe,e.head,signal]
    · simp [step,e.head,advance,put,Path.refl]
  | seq _ _ ha hb =>
    rw [emit] at e
    obtain ⟨ea,eb⟩ := e.split
    rw [emit_length] at eb
    exact (ha ea).trans (hb eb)
  | done hz =>
    apply Path.cons
    · simp [observe,e.head,signal]
    · simp [step,e.head,advance,hz,Path.refl]
  | again hz _ _ ha hb =>
    apply Path.cons
    · simp [observe,e.head,signal]
    · simp only [step,e.head,advance,ite_eq_right hz]
      exact (ha e.tail).trans (hb e)

private def Hit (P : Program) (s : State) (e : Bool × ℕ) (k : ℕ) :=
  observe P ((step P)^[k] s) = some e

private def Occ (P : Program) (s : State) (e : Bool × ℕ) := ∃ k, Hit P s e k

private theorem Path.drop {P s t} (h : Path P s t) {e k} (a : Hit P s e k) :
    ∃ j ≤ k, Hit P t e j := by
  induction h generalizing k with
  | refl => exact ⟨_,le_rfl,a⟩
  | cons h _ ih =>
    cases k with
    | zero => simp [Hit,h] at a
    | succ k =>
      obtain ⟨j,hj,w⟩ := ih (k := k) a
      exact ⟨j,by omega,w⟩

private theorem Path.iff {P s t} (h : Path P s t) (e) : Occ P s e ↔ Occ P t e := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨j,_,hj⟩ := h.drop hk
    exact ⟨j,hj⟩
  · induction h with
    | refl => exact id
    | cons _ _ ih =>
      intro a
      obtain ⟨j,hj⟩ := ih a
      exact ⟨j+1,hj⟩

private theorem terminal {P p r} (h : fetch P p = .halt r) (s : Reg) (e) :
    Occ P (p,s) e ↔ e = (true,s r) := by
  have fix : step P (p,s) = (p,s) := by simp [step,h,advance]
  simp [Occ,Hit,Function.iterate_fixed fix,observe,h,signal,eq_comm]

private def clear (r : ℕ) := Code.loop r .skip

private theorem clearing (s : Reg) (r : ℕ) : Runs (clear r) s (put s r 0) := by
  generalize h : s r = k
  induction k generalizing s with
  | zero =>
    have e : put s r 0 = s := by simp [put, ← h]
    rw [e]
    exact .done h
  | succ k ih =>
    refine .again (by omega) (.skip _) ?_
    simpa [clear,put] using ih (put s r (s r - 1)) (by simp [put,h])

private def transfer (r d : ℕ) := Code.loop r (.inc d)

private theorem moving (s : Reg) {r d} (h : d ≠ r) :
    Runs (transfer r d) s (put (put s r 0) d (s d + s r)) := by
  generalize e : s r = k
  induction k generalizing s with
  | zero =>
    have a : put s r 0 = s := by simp [put, ← e]
    rw [a, Nat.add_zero, show put s d (s d) = s by simp [put]]
    exact .done e
  | succ k ih =>
    refine .again (by omega) (.inc _ _) ?_
    let t := put s r (s r - 1)
    have a := ih (put t d (t d + 1)) (by simp [put,t,h.symm,e])
    simpa [transfer,t,put,h,h.symm,Function.update_comm h,Nat.add_assoc,Nat.add_comm 1] using a

private def dup (r d w : ℕ) := Code.loop r (.seq (.inc d) (.inc w))

private theorem doubling (s : Reg) {r d w} (h : d ≠ r) (g : w ≠ r) (l : w ≠ d) :
    Runs (dup r d w) s (put (put (put s r 0) d (s d + s r)) w (s w + s r)) := by
  generalize e : s r = k
  induction k generalizing s with
  | zero =>
    have a : put s r 0 = s := by simp [put, ← e]
    rw [a]
    simp only [Nat.add_zero,put,Function.update_eq_self]
    exact .done e
  | succ k ih =>
    refine .again (by omega) (.seq (.inc _ _) (.inc _ _)) ?_
    let t := put s r (s r - 1)
    let u := put t d (t d + 1)
    have a := ih (put u w (u w + 1)) (by simp [put,u,t,g.symm,h.symm,e])
    simpa [dup,t,u,put,h,h.symm,g,g.symm,l,l.symm,Function.update_comm h,
      Function.update_comm g, Function.update_comm l,Nat.add_assoc,Nat.add_comm 1] using a


private def copy (r d w : ℕ) :=
  Code.seq (clear d) (.seq (clear w) (.seq (dup r d w) (transfer w r)))

private theorem copying (s : Reg) {r d w} (h : d ≠ r) (g : w ≠ r) (l : w ≠ d) :
    Runs (copy r d w) s (put (put s d (s r)) w 0) := by
  refine .seq (clearing _ _) (.seq (clearing _ _) (.seq (doubling _ h g l) ?_))
  have a := moving (put (put (put (put (put s d 0) w 0) r 0) d (s r)) w (s r))
    (r := w) (d := r) g.symm
  simpa [put,h,h.symm,g,g.symm,l,l.symm,Function.update_comm h,
    Function.update_comm g,Function.update_comm l] using a

private def Keep (b : ℕ) (s t : Reg) := ∀ i, i < b → t i = s i

private theorem Keep.trans {a b s t u} (h : Keep a s t) (g : Keep b t u) (e : a ≤ b) :
    Keep a s u := fun i hi => (g i (by omega)).trans (h i hi)

/-- A block computes into register b from arbitrary initial scratch contents and preserves all lower registers. -/
private def Real (b : ℕ) (f : Reg → ℕ) :=
  ∃ a, ∀ s, ∃ t, Runs a s t ∧ Keep b s t ∧ t b = f s

private def Cap {n : ℕ} (f : (Fin n → ℕ) → ℕ) :=
  ∀ (b : ℕ) (r : Fin n → ℕ), (∀ i, r i < b) → Real b (fun s => f (s ∘ r))

private theorem projection (b r : ℕ) (h : r < b) : Real b (fun s => s r) := by
  refine ⟨copy r b (b+1), fun s => ⟨_,copying s (by omega) (by omega) (by omega),?_,?_⟩⟩
  · intro i hi
    simp [put, show i ≠ b+1 by omega, hi.ne]
  · simp [put]

private theorem batch {n m : ℕ} (g : Fin m → (Fin n → ℕ) → ℕ) (hg : ∀ i, Cap (g i))
    (b : ℕ) (r : Fin n → ℕ) (hr : ∀ i, r i < b) :
    ∃ a, ∀ s, ∃ t, Runs a s t ∧ Keep b s t ∧ ∀ i, t (b+i.val) = g i (s ∘ r) := by
  induction m with
  | zero => exact ⟨.skip,fun s => ⟨s,.skip _,fun _ _ => rfl,fun i => i.elim0⟩⟩
  | succ m ih =>
    obtain ⟨a,ha⟩ := ih (fun i => g i.castSucc) (fun i => hg _)
    obtain ⟨c,hc⟩ := hg (Fin.last m) (b+m) r (fun i => by have := hr i; omega)
    refine ⟨.seq a c,fun s => ?_⟩
    obtain ⟨t,ht,kt,et⟩ := ha s
    obtain ⟨u,hu,ku,eu⟩ := hc t
    refine ⟨u,.seq ht hu,kt.trans ku (by omega),fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · dsimp only at eu
      rw [show t ∘ r = s ∘ r from funext fun j => kt _ (hr j)] at eu
      exact eu
    · exact (ku _ (show b+j.val < b+m by omega)).trans (et j)

private theorem compose {n m : ℕ} {f : (Fin m → ℕ) → ℕ}
    {g : Fin m → (Fin n → ℕ) → ℕ} (hf : Cap f) (hg : ∀ i, Cap (g i)) :
    Cap (fun x => f fun i => g i x) := by
  intro b r hr
  obtain ⟨a,ha⟩ := batch g hg b r hr
  obtain ⟨c,hc⟩ := hf (b+m+1) (fun i => b+i.val) (fun i => by omega)
  refine ⟨.seq a (.seq c (copy (b+m+1) b (b+m+2))),fun s => ?_⟩
  obtain ⟨t,ht,kt,et⟩ := ha s
  obtain ⟨u,hu,ku,eu⟩ := hc t
  refine ⟨_,.seq ht (.seq hu (copying u (by omega) (by omega) (by omega))),?_,?_⟩
  · intro i hi
    simp [put,show i ≠ b+m+2 by omega,hi.ne,kt.trans ku (by omega) i hi]
  · simp [put,show b ≠ b+m+2 by omega,eu,Function.comp_def,et]

private theorem looping (b : ℕ) (a : Code) (I : ℕ → Reg → Prop)
    (body : ∀ j s, I j s → s b ≠ 0 →
      ∃ t, Runs a (put s b (s b - 1)) t ∧ t b = s b - 1 ∧ I (j+1) t)
    (s : Reg) (hs : I 0 s) : ∃ t, Runs (.loop b a) s t ∧ I (s b) t := by
  suffices ∀ k j s, s b = k → I j s → ∃ t, Runs (.loop b a) s t ∧ I (j+k) t by
    simpa using this (s b) 0 s rfl hs
  intro k
  induction k with
  | zero => exact fun j s e h => ⟨s,.done e,h⟩
  | succ k ih =>
    intro j s e h
    obtain ⟨t,ht,et,it⟩ := body j s h (by omega)
    obtain ⟨u,hu,iu⟩ := ih (j+1) t (by omega) it
    exact ⟨u,.again (by omega) ht hu,by rwa [show j + (k+1) = j+1+k by omega]⟩

/-- Registers b through b+3 hold the remaining count, index, current value and next value, respectively. -/
private theorem recCap {n : ℕ} (g : PRScheme n) (h : PRScheme (n+2))
    (hg : Cap g.eval) (hh : Cap h.eval) : Cap (PRScheme.prec g h).eval := by
  intro b r hr
  let p : Fin n → ℕ := Fin.init r
  have hp (i) : p i < b := hr i.castSucc
  let q : Fin (n+2) → ℕ := Fin.snoc (Fin.snoc p (b+1)) (b+2)
  have hq (i) : q i < b+3 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [q]
    · refine Fin.lastCases ?_ (fun l => ?_) j
      · simp [q]
      · simp only [q,Fin.snoc_castSucc]
        have := hp l
        omega
  obtain ⟨a,ha⟩ := hg (b+2) p (fun i => by have := hp i; omega)
  obtain ⟨c,hc⟩ := hh (b+3) q hq
  let d := r (Fin.last n)
  have hd : d < b := hr _
  let body := Code.seq c (.seq (copy (b+3) (b+2) (b+4)) (.inc (b+1)))
  refine ⟨.seq (copy d b (b+1)) (.seq a (.seq (.loop b body) (copy (b+2) b (b+3)))),
    fun s => ?_⟩
  let x := s ∘ p
  let f := fun j => (PRScheme.prec g h).eval (Fin.snoc x j)
  let I := fun j (t : Reg) => Keep b s t ∧ t (b+1) = j ∧ t (b+2) = f j
  have next : ∀ j t, I j t → t b ≠ 0 →
      ∃ u, Runs body (put t b (t b - 1)) u ∧ u b = t b - 1 ∧ I (j+1) u := by
    rintro j t ⟨kt,ij,vj⟩ _
    let v := put t b (t b - 1)
    obtain ⟨u,hu,ku,eu⟩ := hc v
    have ev : v ∘ q = Fin.snoc (Fin.snoc x j) (f j) := by
      funext i
      refine Fin.lastCases ?_ (fun l => ?_) i
      · simp [q,v,put,vj]
      · refine Fin.lastCases ?_ (fun k => ?_) l
        · simp [q,v,put,ij]
        · simp [q,v,put,(hp k).ne,kt _ (hp k),x]
    dsimp only at eu
    rw [ev, ← PRScheme.eval_prec_succ] at eu
    refine ⟨_,.seq hu (.seq (copying u (by omega) (by omega) (by omega)) (.inc _ _)),?_,?_,?_,?_⟩
    · simp [put,ku b (by omega),v]
    · intro i hi
      simp [put,show i ≠ b+1 by omega,show i ≠ b+2 by omega,show i ≠ b+4 by omega,
        ku i (by omega),v,hi.ne,kt i hi]
    · simp [put,ku (b+1) (by omega),v,ij]
    · simp [put,eu,f]
  let z := put (put s b (s d)) (b+1) 0
  obtain ⟨t,ht,kt,et⟩ := ha z
  have kz : Keep b s z := by
    intro i hi
    simp [z,put,hi.ne,show i ≠ b+1 by omega]
  have it : I 0 t := by
    refine ⟨kz.trans kt (by omega),by simp [kt (b+1) (by omega),z,put],?_⟩
    have ez : z ∘ p = x := funext fun i => kz _ (hp i)
    simp [et,ez,f]
  obtain ⟨u,hu,ku,_,eu⟩ := looping b body I next t it
  refine ⟨_,.seq (copying s (by omega) (by omega) (by omega))
    (.seq ht (.seq hu (copying u (by omega) (by omega) (by omega)))),?_,?_⟩
  · intro i hi
    simp [put,hi.ne,show i ≠ b+3 by omega,ku i hi]
  · have ex : Fin.snoc x (t b) = s ∘ r := by
      funext i
      refine Fin.lastCases ?_ (fun l => ?_) i
      · simp [kt b (by omega),z,put,d]
      · simp [x,p,Fin.init]
    simp [put,eu,f,ex]

private theorem capable {n : ℕ} (a : PRScheme n) : Cap a.eval := by
  induction a with
  | zero =>
    intro b r _
    refine ⟨clear b,fun s => ⟨_,clearing s b,?_,by simp [put]⟩⟩
    intro i hi
    simp [put,hi.ne]
  | succ =>
    intro b r hr
    obtain ⟨c,hc⟩ := projection b _ (hr 0)
    refine ⟨.seq c (.inc b),fun s => ?_⟩
    obtain ⟨t,ht,kt,et⟩ := hc s
    refine ⟨_,.seq ht (.inc _ _),?_,by simp [put,et]⟩
    intro i hi
    simp [put,hi.ne,kt i hi]
  | proj i => exact fun b r hr => projection b _ (hr i)
  | comp f g hf hg => exact compose (f := f.eval) (g := fun i => (g i).eval) hf hg
  | prec g h hg hh => exact recCap g h hg hh

private theorem block {n : ℕ} {f : (Fin n → ℕ) → ℕ} (hf : Primrec f) :
    Real n (fun s => f fun i => s i.val) := by
  obtain ⟨a,rfl⟩ := (PRScheme.tuple_iff f).mpr hf
  exact capable a n Fin.val Fin.isLt

theorem computes : Spec.computes := by
  intro n f hf
  obtain ⟨a,ha⟩ := block hf
  let P := emit a 0 (size a) ++ [Instr.halt n]
  refine ⟨P,fun x b y => ?_⟩
  obtain ⟨t,ht,_,et⟩ := ha (init x).2
  have fit : At P 0 (emit a 0 (size a) ++ [.halt n]) := ⟨[],[],rfl,by simp [P]⟩
  obtain ⟨e,l⟩ := fit.split
  simp only [emit_length,Nat.zero_add] at l
  change Occ P (0,(init x).2) (b,y) ↔ _
  rw [(compile ht e).iff,terminal l.head]
  simp [et,init]

theorem decides : Spec.decides := by
  intro n p _ hp
  exact computes _ (Primrec.ite hp (.const 1) (.const 0))


/-- One scan iteration. The strict decrease in the time of a later hit also handles runs with no successful test. -/
private def Round (P : Program) (stop : Bool) (R : ℕ → ℕ → Prop) (f : ℕ → ℕ) :=
  ∀ s : Reg, ∃ t : Reg, t 0 = s 0 ∧ t 1 = s 1 + 1 ∧ ∀ e,
    (Occ P (0,s) e ↔
      (R (s 0) (s 1) ∧ e = (stop,f (s 1))) ∨
      ((stop = true → ¬R (s 0) (s 1)) ∧ Occ P (0,t) e)) ∧
    ∀ k, Hit P (0,s) e k →
      (R (s 0) (s 1) ∧ e = (stop,f (s 1))) ∨
      ((stop = true → ¬R (s 0) (s 1)) ∧ ∃ j < k, Hit P (0,t) e j)

private theorem continuation {P : Program} {p : ℕ} {v : Reg}
    (hi : fetch P p = .inc 1 0) :
    Path P (p,v) (0,put v 1 (v 1 + 1)) := by
  apply Path.cons
  · simp [observe,hi,signal]
  · simp [step,hi,advance,put,Path.refl]

private theorem out_iff {P : Program} {p q : ℕ} (v : Reg)
    (ho : fetch P p = .out 2 q) (e) :
    Occ P (p,v) e ↔ e = (false,v 2) ∨ Occ P (q,v) e := by
  have hs : step P (p,v) = (q,v) := by simp [step,ho,advance]
  constructor
  · rintro ⟨_|j,h⟩
    · left
      simpa [Hit,observe,ho,signal,eq_comm] using h
    · exact .inr ⟨j,by rw [← hs]; exact h⟩
  · rintro (rfl|⟨j,h⟩)
    · exact ⟨0,by simp [Hit,observe,ho,signal]⟩
    · exact ⟨j+1,by change Hit P (step P (p,v)) e j; rwa [hs]⟩

private theorem tailRound {P : Program} {p : ℕ} {stop : Bool} {R : ℕ → ℕ → Prop}
    [DecidableRel R] {f : ℕ → ℕ} (s u : Reg)
    (path : Path P (0,s) (p,u))
    (hd : fetch P p = .dec 3 (p+1) (p+2))
    (hi : fetch P (p+1) = .inc 1 0)
    (ho : fetch P (p+2) = if stop then .halt 2 else .out 2 (p+1))
    (h0 : u 0 = s 0) (h1 : u 1 = s 1) (h2 : u 2 = f (s 1))
    (h3 : u 3 = if R (s 0) (s 1) then 1 else 0) :
    ∃ t : Reg, t 0 = s 0 ∧ t 1 = s 1 + 1 ∧ ∀ e,
    (Occ P (0,s) e ↔
      (R (s 0) (s 1) ∧ e = (stop,f (s 1))) ∨
      ((stop = true → ¬R (s 0) (s 1)) ∧ Occ P (0,t) e)) ∧
    ∀ k, Hit P (0,s) e k →
      (R (s 0) (s 1) ∧ e = (stop,f (s 1))) ∨
      ((stop = true → ¬R (s 0) (s 1)) ∧ ∃ j < k, Hit P (0,t) e j) := by
  have sil : observe P (p,u) = none := by simp [observe,hd,signal]
  have drop (e k) (a : Hit P (0,s) e k) : ∃ j < k, Hit P (step P (p,u)) e j := by
    obtain ⟨_|j,hj,w⟩ := path.drop a
    · simp [Hit,sil] at w
    exact ⟨j,by omega,w⟩
  have eq (e) := (path.trans (Path.cons sil (.refl _))).iff e
  by_cases hr : R (s 0) (s 1)
  · let v := put u 3 0
    have hs : step P (p,u) = (p+2,v) := by simp [step,hd,advance,h3,hr,v,put]
    have v2 : v 2 = f (s 1) := by simp [v,put,h2]
    refine ⟨put v 1 (v 1 + 1),by simp [v,put,h0],by simp [v,put,h1],fun e => ?_⟩
    cases stop
    · simp only [Bool.false_eq_true,↓reduceIte] at ho
      constructor
      · rw [eq,hs,out_iff v ho,(continuation hi).iff]
        simp [hr,v2]
      · intro k a
        obtain ⟨j,hj,w⟩ := drop e k a
        rw [hs] at w
        cases j with
        | zero => exact .inl ⟨hr,by simpa [Hit,observe,ho,signal,v2,eq_comm] using w⟩
        | succ j =>
          change Hit P (step P (p+2,v)) e j at w
          simp only [step,ho,advance] at w
          obtain ⟨i,ji,wi⟩ := (continuation hi).drop w
          exact .inr ⟨by simp,i,by omega,wi⟩
    · simp only [↓reduceIte] at ho
      have ee : Occ P (0,s) e ↔ e = (true,f (s 1)) := by rw [eq,hs,terminal ho,v2]
      exact ⟨by simp [ee,hr],fun k a => .inl ⟨hr,ee.mp ⟨k,a⟩⟩⟩
  · have hs : step P (p,u) = (p+1,u) := by simp [step,hd,advance,h3,hr]
    refine ⟨put u 1 (u 1 + 1),by simp [put,h0],by simp [put,h1],fun e => ⟨?_,?_⟩⟩
    · rw [eq,hs,(continuation hi).iff]
      simp [hr]
    · intro k a
      obtain ⟨j,hj,w⟩ := drop e k a
      rw [hs] at w
      obtain ⟨i,ji,wi⟩ := (continuation hi).drop w
      exact .inr ⟨fun _ => hr,i,by omega,wi⟩

/-- Registers 0 and 1 hold input and candidate. The two silent blocks compute a prospective output and a test bit in registers 2 and 3. -/
private theorem scanner (stop : Bool) {R : ℕ → ℕ → Prop} (hr : PrimrecRel R)
    {f : ℕ → ℕ} (hf : Primrec f) : ∃ P, Round P stop R f := by
  classical
  have fv : Primrec fun x : Fin 2 → ℕ => f (x 1) :=
    hf.comp (Primrec.fin_app.comp .id (.const 1))
  have ft : Primrec fun x : Fin 3 → ℕ => if R (x 0) (x 1) then 1 else (0 : ℕ) :=
    Primrec.ite (hr.comp (Primrec.fin_app.comp .id (.const 0))
      (Primrec.fin_app.comp .id (.const 1))) (.const _) (.const _)
  obtain ⟨a,ha⟩ := block fv
  obtain ⟨c,hc⟩ := block ft
  let p := size a + size c
  let l : Program := [.dec 3 (p+1) (p+2), .inc 1 0,
    if stop then .halt 2 else .out 2 (p+1)]
  let P := emit a 0 (size a) ++ (emit c (size a) p ++ l)
  have all : At P 0 (emit a 0 (size a) ++ (emit c (size a) p ++ l)) :=
    ⟨[],[],rfl,by simp [P]⟩
  obtain ⟨ea,rest⟩ := all.split
  simp only [emit_length,Nat.zero_add] at rest
  obtain ⟨ec,el⟩ := rest.split
  rw [emit_length] at el
  refine ⟨P,fun s => ?_⟩
  obtain ⟨t,ht,kt,et⟩ := ha s
  obtain ⟨u,hu,ku,eu⟩ := hc t
  apply tailRound s u ((compile ht ea).trans (compile hu ec)) el.head el.tail.head el.tail.tail.head
  · exact kt.trans ku (by decide) 0 (by decide)
  · exact kt.trans ku (by decide) 1 (by decide)
  · exact (ku 2 (by decide)).trans et
  · simpa [kt 0 (by decide),kt 1 (by decide)] using eu

private def Future (stop : Bool) (R : ℕ → ℕ → Prop) (f : ℕ → ℕ) (s : Reg)
    (e : Bool × ℕ) :=
  ∃ i, s 1 ≤ i ∧ R (s 0) i ∧ e = (stop,f i) ∧
    (stop = true → ∀ j, s 1 ≤ j → j < i → ¬R (s 0) j)

private theorem scanCorrect {P stop R f} (h : Round P stop R f) (s : Reg) (e) :
    Occ P (0,s) e ↔ Future stop R f s e := by
  constructor
  · rintro ⟨k,hk⟩
    induction k using Nat.strong_induction_on generalizing s with
    | h k ih =>
      obtain ⟨t,h0,h1,ht⟩ := h s
      rcases (ht e).2 k hk with ⟨hr,he⟩|⟨hn,j,hj,w⟩
      · exact ⟨s 1,le_rfl,hr,he,fun _ _ _ _ => by omega⟩
      · obtain ⟨i,li,ri,ei,mi⟩ := ih j hj t w
        rw [h0] at ri mi
        refine ⟨i,by omega,ri,ei,fun z l hl el => ?_⟩
        by_cases a : l = s 1
        · exact a.symm ▸ hn z
        · exact mi z l (by omega) el
  · rintro ⟨i,li,ri,ei,mi⟩
    generalize a : i - s 1 = d
    induction d generalizing s with
    | zero =>
      obtain ⟨t,_,_,ht⟩ := h s
      apply (ht e).1.mpr
      rw [show s 1 = i by omega]
      exact .inl ⟨ri,ei⟩
    | succ d ih =>
      obtain ⟨t,h0,h1,ht⟩ := h s
      apply (ht e).1.mpr
      refine .inr ⟨fun z => mi z _ le_rfl (by omega),?_⟩
      apply ih t (by omega) (by rwa [h0]) _ (by omega)
      rw [h0]
      exact fun z j hj => mi z j (by omega)

theorem search : Spec.search := by
  classical
  intro R hr
  obtain ⟨P,h⟩ := scanner true hr Primrec.id
  refine ⟨P,fun x => ?_⟩
  have eq (b y) : Seen P (single x) b y ↔ b = true ∧ First R x y := by
    change Occ P (0,(init (single x)).2) (b,y) ↔ _
    rw [scanCorrect h]
    simp [Future,First,init,single]
    grind
  refine ⟨eq,?_⟩
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,((eq _ _).mp hy).2.1⟩
  · intro w
    exact ⟨Nat.find w,(eq _ _).mpr ⟨rfl,Nat.find_spec w,fun _ a => Nat.find_min w a⟩⟩

private theorem enumMap {R : ℕ → ℕ → Prop} (hr : PrimrecRel R) {f : ℕ → ℕ}
    (hf : Primrec f) :
    ∃ P : Program, ∀ b y, Seen P (n := 0) (fun _ => 0) b y ↔
      b = false ∧ ∃ k, Valid R k ∧ y = f k := by
  have hv : PrimrecPred (Valid R) :=
    (Primrec.eq.comp (Pack.packPR.comp Pack.decodePR.1 Pack.decodePR.2) .id).and
      (hr.comp Pack.decodePR.1 Pack.decodePR.2)
  have h : PrimrecRel (fun (_ : ℕ) k => Valid R k) := hv.comp .snd
  obtain ⟨P,hp⟩ := scanner false h hf
  refine ⟨P,fun b y => ?_⟩
  change Occ P (0,(init (n := 0) (fun _ => 0)).2) (b,y) ↔ _
  rw [scanCorrect hp]
  simp [Future,init]
  grind

theorem enumerate : Spec.enumerate := by
  intro R hr
  obtain ⟨P,h⟩ := enumMap hr Primrec.id
  exact ⟨P,fun b k => by simp [h]⟩

theorem enumerateInputs : Spec.enumerateInputs := by
  intro R hr
  obtain ⟨P,h⟩ := enumMap hr Pack.decodePR.1
  refine ⟨P,fun b x => ?_⟩
  rw [h]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨k,⟨_,hk⟩,rfl⟩
    exact ⟨_,hk⟩
  · rintro ⟨w,hw⟩
    obtain ⟨l,r⟩ := Pack.decode x w
    exact ⟨Pack.pack x w,by simp [Valid,l,r,hw],l.symm⟩

end PC2D1.FND04.Machine
