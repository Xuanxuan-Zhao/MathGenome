import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.AtomicCertificates
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.CertificateRules

namespace PC2D1.FND04.AtomicCertificates
open Arithmetic HilbertSyntax SyntaxCodes ProofCheck PABase PACollect Graph PARecCodes
  PAInst C03_03 PARecordExist Function CertificateRules
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
variable {P : List Nat} {s : Presentation} {d : Code} {N : Model} {o : Ops N}

def extT (P : List Nat) : T → Tm P
  | .var i => .var i
  | .func f ts => .func f fun j => extT P (ts j)

def extF (P : List Nat) : F → Fm P
  | .atom r _ => Fin.elim0 r.val
  | .equal a b => .equal (extT P a) (extT P b)
  | .neg a => .neg (extF P a)
  | .imp a b => .imp (extF P a) (extF P b)
  | .all i a => .all i (extF P a)

theorem codeT (t : T) : term (extT P t) = term t := by
  induction t <;> simp [extT,term, *]

theorem codeF (a : F) : form (extF P a) = form a := by
  induction a with
  | atom r _ => exact Fin.elim0 r.val
  | _ => simp [extF,form,codeT, *]

theorem pure (a : F) : IsArithmetic (extF P a) := by
  induction a with
  | atom r _ => exact Fin.elim0 r.val
  | _ => simp [extF,IsArithmetic, *]

section
variable {M : Type} [(lang P).Structure M] [Nonempty M]
@[instance_reducible] def reduct (P : List Nat) (M : Type) [(lang P).Structure M] : (lang []).Structure M where
  funMap := FirstOrder.Language.Structure.funMap (L := lang P)
  RelMap := fun r => Fin.elim0 r.val


theorem evalExt (ρ : Nat → M) (t : T) :
    letI := reduct P M
    (extT P t).realize ρ = t.realize ρ := by
  let := reduct P M
  induction t <;> simp only [extT, FirstOrder.Language.Term.realize_func, *] <;> rfl

theorem satExt (ρ : Nat → M) (a : F) :
    letI := reduct P M
    (extF P a).toFOL.Realize ρ ↔ sat ρ a := by
  let := reduct P M
  induction a generalizing ρ with
  | atom r _ => exact Fin.elim0 r.val
  | _ => simp [extF,Formula.toFOL,FOL.Formula.Realize,FOL.Formula.neg,
      eqn,negn,impn,alln,evalExt, *]

theorem closeExt (a : Fm P) :
    (∀ ρ : Nat → M, (close a).val.toFOL.Realize ρ) ↔ ∀ ρ : Nat → M, a.toFOL.Realize ρ := by
  unfold close
  dsimp only
  generalize a.fv.sort (· ≤ ·) = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [← ih]
    change (∀ ρ : Nat → M, ∀ x, (allBlock xs a).toFOL.Realize (update ρ i x)) ↔ _
    exact ⟨fun h ρ => by simpa using h ρ (ρ i),fun h _ _ => h _⟩

theorem reductPA (H : Hilbert.Models (peano P .arithmetic) M) :
    letI := reduct P M
    Hilbert.Models PA M := by
  let := reduct P M
  rintro a (ha|⟨x,b,_,rfl⟩)
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    apply (closure b).mpr
    intro ρ
    apply (satExt (P := P) ρ b).mp
    apply (closeExt _).mp (H _ (.inl (List.mem_map.mpr ⟨extF P b,?_,rfl⟩)))
    simp [qBodies] at hb
    have e : (fun j : Fin 0 => extT P (Fin.elim0 j)) = Fin.elim0 := by funext j; exact Fin.elim0 j
    rcases hb with h|h|h|h|h|h|h <;> subst b <;>
      simp [qBodies,extF,extT,Formula.ex,zero,succ,add,mul,apply_ite,e]
  · apply (scheme x b).mpr
    have k := (closeExt _).mp (H _ (.inr ⟨x,extF P b,.inr (pure b),rfl⟩))
    intro ρ base step m
    specialize k ρ
    have inst (t : Tm P) (σ : Nat → M) :
        ((extF P b).inst x t).toFOL.Realize σ ↔ sat (update σ x (t.realize σ)) b := by
      rw [Formula.inst,Hilbert.toSub]
      exact (FOL.SubProof.satInst _ _ _ _).trans (satExt (P := P) _ _)
    change (¬ (((extF P b).inst x zero).toFOL.Realize ρ → ¬ ∀ u : M, (extF P b).toFOL.Realize (update ρ x u) →
      ((extF P b).inst x (succ (.var x))).toFOL.Realize (update ρ x u))) →
      ∀ u : M, (extF P b).toFOL.Realize (update ρ x u) at k
    apply (satExt (P := P) _ _).mp (k ?_ m)
    intro f
    apply f ((inst zero ρ).mpr ?_) 
    · intro u g
      apply (inst _ _).mpr
      change sat (update (update ρ x u) x (S (update ρ x u x))) b
      rw [update_self,update_idem]
      exact step u ((satExt _ _).mp g)
    · have e : (zero : Tm P).realize ρ = (Z : M) := by
        change FirstOrder.Language.Structure.funMap (L := lang P) Op.zero _ = FirstOrder.Language.Structure.funMap (L := lang P) Op.zero Fin.elim0
        congr 1; funext j; exact Fin.elim0 j
      rwa [e]
end


theorem extendProof (a : F) (ha : ∀ (M : Model) (ρ : Nat → M), sat ρ a) :
    Derives (peano P .arithmetic) (extF P a) := by
  have k : Proves (peano P .arithmetic) (close (extF P a)) := by
    apply (Hilbert.complete _ _).mpr
    intro M str ne H
    apply (closeExt _).mpr
    intro ρ
    exact (satExt _ _).mpr (ha ⟨M,reduct P M,ne,⟨reductPA H⟩⟩ ρ)
  suffices ∀ xs, Derives (peano P .arithmetic) (allBlock xs (extF P a)) →
      Derives (peano P .arithmetic) (extF P a) from this _ k
  intro xs
  induction xs with
  | nil => exact id
  | cons x xs ih =>
    rintro ⟨t⟩
    apply ih
    refine ⟨.mp (.inst x _ (.var x) _ ?_) t⟩
    unfold Formula.Alpha Formula.inst
    rw [Hilbert.toSub,FOL.single,update_eq_self,FOL.SubProof.identity]
    rfl

open PAInst.Graphs
variable (h : Verified P s d) (hs : containsPA s) (c : Constructors P d o)
local notation "nd" => PAInst.node

include c in
theorem numFixed (i : Nat) (x y : N) : o.sub (lit i) (o.num x) (o.num y) = o.num y := by
  classical
  let k := i+1
  have e : lit (M := N) i ≠ lit k := by simp [k]
  have q := c.laws.commute (lit k) (lit i) _ _ (varCode (lit k)) e.symm
    (c.laws.numerals y) (c.laws.numerals x) (.inl (c.laws.variableEq (lit i) (o.num x) (lit k)).1)
  simpa only [(c.laws.variableEq (lit k) (o.num y) (lit k)).2.2,
    (c.laws.variableEq (lit i) (o.num x) (lit k)).2.2,ite_true,ite_eq_right e] using q

def env (o : Ops N) (σ : Nat → Option N) (i : Nat) :=
  match σ i with
  | none => varCode (lit i)
  | some x => o.num x

def tc (u : Nat → N) : T → N
  | .var i => u i
  | .func f ts => nd (opTag f) (List.ofFn fun j => tc u (ts j))

def fc (u : Nat → N) : F → N
  | .atom r _ => Fin.elim0 r.val
  | .equal a b => nd 5 [tc u a,tc u b]
  | .neg a => nd 6 [fc u a]
  | .imp a b => nd 7 [fc u a,fc u b]
  | .all i a => nd 8 [lit i,fc (update u i (varCode (lit i))) a]


theorem litPayload (xs : List Nat) :
    lit (M := N) (Pack.payload xs) = (xs.map lit).foldr PAInst.join (lit 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [Pack.payload,List.foldr_cons,liftJoin,List.map_cons]; unfold Pack.payload at ih; rw [ih]

def vars (N : Model) : Nat → N := fun i => varCode (lit i)

theorem tcLit (t : T) : tc (vars N) t = lit (term t) := by
  induction t with
  | var i => simp [tc,term,vars,varCode,liftJoin]
  | func f ts ih =>
    simp only [tc,term,liftJoin,litPayload,List.map_ofFn,comp_def,ih,PAInst.node]

theorem fcLit (a : F) : fc (vars N) a = lit (form a) := by
  have e (i) : update (vars N) i (varCode (lit i)) = vars N := update_eq_self _ _
  induction a with
  | atom r _ => exact Fin.elim0 r.val
  | _ => simp only [fc,form,liftJoin,litPayload,List.map_cons,List.map_nil,tcLit,e,PAInst.node, *]

theorem envNone (σ : Nat → Option N) (i : Nat) :
    env o (update σ i none) = update (env o σ) i (varCode (lit i)) := by
  funext j
  by_cases e : j = i <;> simp [e,env]

include c
theorem subT (σ : Nat → Option N) (i : Nat) (hi : σ i = none) (x : N) (t : T) :
    o.kind (tc (env o σ) t) = lit 1 ∧
    o.sub (lit i) (o.num x) (tc (env o σ) t) =
      tc (env o (update σ i (some x))) t := by
  classical
  induction t with
  | var j =>
    have w := c.laws.variableEq (lit i) (o.num x) (lit j)
    by_cases e : j = i
    · subst j
      simp [tc,env,hi,w.1,w.2.2]
    rw [tc,tc,env,env,update_of_ne e]
    cases σ j with
    | none => simp [w.1,w.2.2,Ne.symm e]
    | some y => exact ⟨(c.laws.numerals _).1,numFixed c i x y⟩
  | @func n f ts ih =>
    let r : Rule := ⟨opTag f,n,1,1⟩
    have hr : r ∈ PAInst.rules P := by cases f <;> simp [r,PAInst.rules,opTag]
    have w := c.laws.branch r hr (List.ofFn fun j => tc (env o σ) (ts j))
      (by simp [r]) (by simp [List.mem_ofFn,r,fun j => (ih j).1]) (lit i) (o.num x)
    exact ⟨w.1,by simpa only [List.map_ofFn,comp_def,fun j => (ih j).2,tc,r] using w.2.2⟩

theorem subF (σ : Nat → Option N) (i : Nat) (hi : σ i = none) (x : N) (a : F) :
    o.kind (fc (env o σ) a) = lit 2 ∧
    o.sub (lit i) (o.num x) (fc (env o σ) a) =
      fc (env o (update σ i (some x))) a := by
  classical
  induction a generalizing σ with
  | atom r _ => exact Fin.elim0 r.val
  | equal a b =>
    have u := subT c σ i hi x a
    have v := subT c σ i hi x b
    have w := c.laws.branch ⟨5,2,1,2⟩ (by simp [PAInst.rules])
      [tc (env o σ) a,tc (env o σ) b] rfl (by simp [u.1,v.1]) (lit i) (o.num x)
    exact ⟨w.1,by simpa only [List.map_cons,List.map_nil,u.2,v.2,fc] using w.2.2⟩
  | neg a ih =>
    have u := ih σ hi
    have w := c.laws.branch ⟨6,1,2,2⟩ (by simp [PAInst.rules])
      [fc (env o σ) a] rfl (by simp [u.1]) (lit i) (o.num x)
    exact ⟨w.1,by simpa only [List.map_cons,List.map_nil,u.2,fc] using w.2.2⟩
  | imp a b ih jh =>
    have u := ih σ hi
    have v := jh σ hi
    have w := c.laws.branch ⟨7,2,2,2⟩ (by simp [PAInst.rules])
      [fc (env o σ) a,fc (env o σ) b] rfl (by simp [u.1,v.1]) (lit i) (o.num x)
    exact ⟨w.1,by simpa only [List.map_cons,List.map_nil,u.2,v.2,fc] using w.2.2⟩
  | all j a ih =>
    have u := ih (update σ j none) (by simp [update_apply,hi])
    have w := c.laws.binder (lit j) _ u.1 (lit i) (o.num x)
    rw [fc,fc,← envNone,← envNone]
    refine ⟨w.1,?_⟩
    rw [w.2.2]
    by_cases e : i = j
    · subst j; simp
    · simp only [litEq,ite_eq_right e,u.2,update_comm e]
omit c


theorem tcDep (u w : Nat → N) (t : T) (e : ∀ i ∈ t.varFinset, u i = w i) :
    tc u t = tc w t := by
  induction t with
  | var i => exact e i (by simp)
  | func f ts ih =>
    rw [tc,tc]
    congr 2
    funext j
    exact ih j fun i hi => e i (by simp; exact ⟨j,hi⟩)

theorem fcDep (u w : Nat → N) (a : F) (e : ∀ i ∈ a.fv, u i = w i) :
    fc u a = fc w a := by
  induction a generalizing u w with
  | atom r _ => exact Fin.elim0 r.val
  | equal a b =>
    simp only [Formula.fv,Formula.toFOL,FOL.Formula.fv] at e
    rw [fc,fc,tcDep u w a (fun i hi => e i (Finset.mem_union_left _ hi)),
      tcDep u w b (fun i hi => e i (Finset.mem_union_right _ hi))]
  | neg a ih => rw [fc,fc,ih u w (fun i hi => e i (Finset.mem_union_left _ hi))]
  | imp a b ih jh =>
    rw [fc,fc,ih u w (fun i hi => e i (Finset.mem_union_left _ hi)),
      jh u w (fun i hi => e i (Finset.mem_union_right _ hi))]
  | all j a ih =>
    rw [fc,fc,ih _ (update w j (varCode (lit j))) ?_]
    intro i hi
    by_cases k : i = j
    · simp [k]
    simp [k,e i (Finset.mem_erase.mpr ⟨k,hi⟩)]

include c in
theorem normalize (xs : List Nat) (hx : xs.Nodup) (ρ : Nat → N) (a : F)
    (cover : ∀ i ∈ a.fv, i ∈ xs) :
    o.instances (lit (form a)) (xs.map fun i => (lit i,ρ i)) = fc (o.num ∘ ρ) a := by
  rw [← fcLit]
  suffices ∀ σ : Nat → Option N, (∀ i ∈ xs, σ i = none) →
      (∀ i ∈ a.fv, i ∉ xs → σ i = some (ρ i)) →
      o.instances (fc (env o σ) a) (xs.map fun i => (lit i,ρ i)) = fc (o.num ∘ ρ) a from
    this (fun _ => none) (by simp) (fun i hi hn => (hn (cover i hi)).elim)
  clear cover
  induction xs with
  | nil =>
    intro σ _ g
    apply fcDep
    intro i hi
    simp [env,g i hi (by simp)]
  | cons j xs ih =>
    rw [List.nodup_cons] at hx
    intro σ f g
    simp only [List.map_cons,Ops.instances,List.foldl_cons,Ops.U,
      (subF c σ j (f j (by simp)) (ρ j) a).2]
    apply ih hx.2
    · intro i hi
      rw [update_of_ne (show i ≠ j by rintro rfl; exact hx.1 hi)]
      exact f _ (by simp [hi])
    intro i hi hn
    by_cases e : i = j
    · simp [e]
    rw [update_of_ne e]
    exact g _ hi (by simp [hn,e])

include h c in
theorem atSat (xs : List Nat) (hx : xs.Nodup) (t : Nat → T) (ρ : Nat → N) (a : F)
    (cover : ∀ i ∈ a.fv, i ∈ xs) :
    sat ρ (instanceAt d xs t a) ↔ HasProof d (fc (fun i => o.num ((t i).realize ρ)) a) := by
  have e {n} (ys : List (Nat × Fin n)) (u : Fin n → T) : bracket d ys u a = bracket d ys u (extF P a) := by simp only [bracket,codeF]
  rw [instanceAt,e,bracketSat h c,codeF]
  have k := normalize c xs hx (fun i => (t i).realize ρ) a cover
  unfold Function.comp at k
  rw [← k]
  simp only [List.map_ofFn,comp_def]
  apply iff_of_eq; congr 2
  exact (List.ofFn_getElem_eq_map xs (fun i => (lit (M := N) i,(t i).realize ρ)))

include h hs c in
theorem template (a : F) (ha : ∀ (M : Model) (ρ : Nat → M), sat ρ a) (ρ : Nat → N) :
    HasProof d (fc (o.num ∘ ρ) a) := by
  have pf := internalize h (extF P a) (Hilbert.weaken (extendProof a ha) (includes hs))
  have u := (boxSat h (fun _ => (Z : N)) _).mp (Hilbert.sound pf N N.pa.out _)
  have k := kindForm h c (extF P a)
  rw [codeF] at u k
  rw [← normalize c a.fv.toList (Finset.nodup_toList _) ρ a (by simp)]
  generalize a.fv.toList = xs
  generalize lit (M := N) (form a) = b at *
  induction xs generalizing b with
  | nil => exact u
  | cons j xs ih =>
    obtain ⟨p,hp⟩ := u
    have g := c.gen _ _ (lit j) hp
    have w := c.inst (lit j) b (ρ j) k
    exact ih _ (hasMP c ⟨_,w⟩ ⟨_,g⟩)
      (((c.laws.preservation _ _ b (c.laws.numerals (ρ j)) (.inr k)).1).trans k)


local infix:50 " ≐ " => Formula.equal
local infixr:30 " ⟹ " => Formula.imp

@[simp] theorem tv (u : Nat → N) (i) : tc u (v i) = u i := rfl
@[simp] theorem tz (u : Nat → N) : tc u zero = nd 1 [] := by
  simp [zero,tc,opTag]
@[simp] theorem tcSucc (u : Nat → N) (a : T) : tc u (succ a) = nd 2 [tc u a] := by
  simp [succ,tc,opTag,List.ofFn_succ]
@[simp] theorem ta (u : Nat → N) (a b : T) : tc u (add a b) = nd 3 [tc u a,tc u b] := by
  simp [add,tc,opTag,List.ofFn_succ]
@[simp] theorem tm (u : Nat → N) (a b : T) : tc u (mul a b) = nd 4 [tc u a,tc u b] := by
  simp [mul,tc,opTag,List.ofFn_succ]

def EqCert (d : Code) (a b : N) := HasProof d (nd 5 [a,b])
def Calc (d : Code) (o : Ops N) (k : Nat) (x y z : N) :=
  EqCert d (nd k [o.num x,o.num y]) (o.num z)

include h c in
theorem calcInd (f : T → T → T) (k : Nat) (g : N → N → N)
    (cf : ∀ u : Nat → N, tc u (f (v 0) (v 1)) = nd k [u 0,u 1])
    (ef : ∀ ρ : Nat → N, (f (v 0) (v 1)).realize ρ = g (ρ 0) (ρ 1))
    (x : N) (base : Calc d o k x Z (g x Z))
    (step : ∀ y, Calc d o k x y (g x y) → Calc d o k x (S y) (g x (S y)))
    (fv : ∀ i ∈ (f (v 0) (v 1)).varFinset, i = 0 ∨ i = 1) :
    ∀ y, Calc d o k x y (g x y) := by
  let t := f (v 0) (v 1)
  refine ind (instanceAt d [0,1,2] (update v 2 t) (t ≐ v 2)) 1 (fun _ => x)
    (fun y => Calc d o k x y (g x y)) ?_ base step
  intro y
  rw [atSat h c _ (by decide) _ _ _ ?_]
  · simp [fc,t,cf,ef,ev,Calc,EqCert]
  intro i hi
  simp [Formula.fv,Formula.toFOL,FOL.Formula.fv,v,t] at hi
  rcases hi with rfl|hi
  · simp
  rcases fv i hi with rfl|rfl <;> simp

include c in
theorem numS (x : N) : o.num (S x) = nd 2 [o.num x] := c.laws.step _
include c in
theorem numZ : o.num (Z : N) = nd 1 [] := c.laws.base

include h hs c
theorem sums (x : N) : ∀ y, Calc d o 3 x y (A x y) := by
  apply calcInd h c add 3 A (by simp) (by simp [ea,ev]) x
  · have w := template h hs c (add (v 0) zero ≐ v 0)
      (by intros; simp [eqn,ea,ez,az]) (fun _ => x)
    simpa [Calc,EqCert,fc,az,numZ c] using w
  · intro y ih
    have w := template h hs c (add (v 0) (v 1) ≐ v 2 ⟹
        add (v 0) (succ (v 1)) ≐ succ (v 2))
      (by intros; simp [impn,eqn,ea,es,asu]; exact fun e => congrArg S e)
      (update (update (fun _ => x) 1 y) 2 (A x y))
    simp [fc] at w
    simp only [Calc,EqCert,asu,numS c]
    exact hasMP c w ih
  · simp [add,v]

theorem products (x : N) : ∀ y, Calc d o 4 x y (B x y) := by
  apply calcInd h c mul 4 B (by simp) (by simp [eb,ev]) x
  · have w := template h hs c (mul (v 0) zero ≐ zero)
      (by intros; simp [eqn,eb,ez,bz]) (fun _ => x)
    simpa [Calc,EqCert,fc,bz,numZ c] using w
  · intro y ih
    have w := template h hs c (mul (v 0) (v 1) ≐ v 2 ⟹
        add (v 2) (v 0) ≐ v 3 ⟹ mul (v 0) (succ (v 1)) ≐ v 3)
      (by intro M ρ; simp only [impn,eqn,eb,ea,es,bsu]; intro e u; rwa [e])
      (update (update (update (fun _ => x) 1 y) 2 (B x y)) 3 (A (B x y) x))
    simp [fc] at w
    simp only [Calc,EqCert,bsu,numS c]
    exact hasMP c (hasMP c w ih) (sums h hs c (B x y) x)
  · simp [mul,v]
omit h hs c


theorem tcFresh (ρ : Nat → N) (a : T) {i} (hi : i ∉ a.varFinset) (x : N) :
    tc (o.num ∘ update ρ i x) a = tc (o.num ∘ ρ) a := by
  apply tcDep
  intro j hj
  simp [show j ≠ i by rintro rfl; exact hi hj]

theorem fresh (a b : T) :
    ∃ i : Nat, ∀ j ≥ i, j ∉ a.varFinset ∧ j ∉ b.varFinset := by
  let w := a.varFinset ∪ b.varFinset
  refine ⟨w.sup id + 1,fun j hj => ?_⟩
  have g : j ∉ w := fun h => Nat.not_lt_of_ge (Finset.le_sup (f := id) h) hj
  simpa [w] using g

def Eval (d : Code) (o : Ops N) (ρ : Nat → N) (t : T) :=
  EqCert d (tc (o.num ∘ ρ) t) (o.num (t.realize ρ))

include h hs c
theorem binaryEval (ρ : Nat → N) (a b : T) (ha : Eval d o ρ a) (hb : Eval d o ρ b)
    (f : T → T → T) (k : Nat)
    (cong : ∀ (M : Model) (r : Nat → M) (a b u w : T),
      a.realize r = u.realize r → b.realize r = w.realize r →
      (f a b).realize r = (f u w).realize r)
    (cf : ∀ (u : Nat → N) (a b : T), tc u (f a b) = nd k [tc u a,tc u b])
    (calcPf : Calc d o k (a.realize ρ) (b.realize ρ) ((f a b).realize ρ)) :
    Eval d o ρ (f a b) := by
  obtain ⟨i,g⟩ := fresh a b
  have h0 := g i le_rfl
  have h1 := g (i+1) (by omega)
  have h2 := g (i+2) (by omega)
  have u := template h hs c
    (a ≐ v i ⟹ b ≐ v (i+1) ⟹ f (v i) (v (i+1)) ≐ v (i+2) ⟹ f a b ≐ v (i+2))
    (by
      intro M r
      simp only [impn,eqn]
      intro e l m
      exact (cong M r _ _ _ _ e l).trans m)
    (update (update (update ρ i (a.realize ρ)) (i+1) (b.realize ρ)) (i+2) ((f a b).realize ρ))
  simp [fc,cf,tcFresh _ _ h0.1,tcFresh _ _ h0.2,tcFresh _ _ h1.1,tcFresh _ _ h1.2,
    tcFresh _ _ h2.1,tcFresh _ _ h2.2] at u
  unfold Eval
  rw [cf]
  exact hasMP c (hasMP c (hasMP c u ha) hb) calcPf

theorem evaluate (ρ : Nat → N) (t : T) : Eval d o ρ t := by
  induction t with
  | var i =>
    have w := template h hs c (v i ≐ v i) (by intros; rfl) ρ
    exact w
  | func f ts ih =>
    cases f with
    | zero =>
      have e : ts = Fin.elim0 := by funext i; exact Fin.elim0 i
      rw [e]
      change Eval d o ρ zero
      have w := template h hs c (zero ≐ zero) (by intros; rfl) ρ
      simpa [Eval,EqCert,fc,ez,numZ c] using w
    | succ =>
      let a := ts 0
      have e : ts = fun _ => a := by funext i; rw [Subsingleton.elim i 0]
      rw [e]
      change Eval d o ρ (succ a)
      obtain ⟨i,g⟩ := fresh a a
      have u := template h hs c (a ≐ v i ⟹ succ a ≐ succ (v i))
        (by intro M r; simp only [impn,eqn,es]; exact congrArg S)
        (update ρ i (a.realize ρ))
      simp [fc,tcFresh _ a (g i le_rfl).1] at u
      simp only [Eval,EqCert,tcSucc,es,numS c]
      exact hasMP c u (ih 0)
    | add =>
      have e : ts = fun i => if i.val = 0 then ts 0 else ts 1 := by funext i; fin_cases i <;> rfl
      rw [e]
      refine binaryEval h hs c ρ _ _ (ih 0) (ih 1) add 3 ?_ ta ?_
      · intro M r a b u w p q; rw [ea,ea,p,q]
      rw [ea]; exact sums h hs c _ _
    | mul =>
      have e : ts = fun i => if i.val = 0 then ts 0 else ts 1 := by funext i; fin_cases i <;> rfl
      rw [e]
      refine binaryEval h hs c ρ _ _ (ih 0) (ih 1) mul 4 ?_ tm ?_
      · intro M r a b u w p q; rw [eb,eb,p,q]
      rw [eb]; exact products h hs c _ _
omit h hs c


def Cert (d : Code) (o : Ops N) (ρ : Nat → N) (a : F) :=
  HasProof d (fc (o.num ∘ ρ) a)

include h hs c
theorem eqYes (ρ : Nat → N) (a b : T) (e : a.realize ρ = b.realize ρ) :
    Cert d o ρ (a ≐ b) := by
  obtain ⟨i,g⟩ := fresh a b
  have w := template h hs c (a ≐ v i ⟹ b ≐ v i ⟹ a ≐ b)
    (by intro M r; simp only [impn,eqn]; exact fun p q => p.trans q.symm)
    (update ρ i (a.realize ρ))
  simp [fc,tcFresh _ _ (g i le_rfl).1,tcFresh _ _ (g i le_rfl).2] at w
  have u := evaluate h hs c ρ b
  unfold Eval at u
  rw [← e] at u
  exact hasMP c (hasMP c w (evaluate h hs c ρ a)) u

theorem leYes (ρ : Nat → N) (a b : T) (e : D (a.realize ρ) (b.realize ρ)) :
    Cert d o ρ (Arithmetic.le a b) := by
  obtain ⟨x,hx⟩ := e
  obtain ⟨j,g⟩ := fresh a b
  let i := max j ((Arithmetic.le a b).fv.sup id + 1)
  have hi : i ∉ (Arithmetic.le a b).fv := fun hi =>
    Nat.not_lt_of_ge (Finset.le_sup (f := id) hi) (show (Arithmetic.le a b).fv.sup id + 1 ≤ i from le_max_right _ _)
  have f := g i (le_max_left _ _)
  have w := template h hs c (add (v i) a ≐ b ⟹ Arithmetic.le a b)
    (by intro M r; rw [impn,eqn,ea,len]; exact fun p => ⟨_,p⟩) (update ρ i x)
  have u := eqYes h hs c (update ρ i x) (add (v i) a) b (by
    rw [ea,ev,update_self,termFresh ρ a f.1,termFresh ρ b f.2,hx])
  rw [fc] at w
  unfold Cert
  rw [fcDep (o.num ∘ ρ) (o.num ∘ update ρ i x) _ ?_]
  · exact hasMP c w u
  intro k hk
  simp [show k ≠ i by rintro rfl; exact hi hk]

theorem leNo (ρ : Nat → N) (a b : T) (e : ¬D (a.realize ρ) (b.realize ρ)) :
    Cert d o ρ (Arithmetic.le a b).neg := by
  have u := leYes h hs c ρ (succ b) a (by rw [es]; exact PABase.strict e)
  have w := template h hs c (Arithmetic.le (succ b) a ⟹ (Arithmetic.le a b).neg)
    (by intro M r; rw [impn,len,negn,len,es]; exact excl) ρ
  rw [fc] at w
  exact hasMP c w u

theorem eqNo (ρ : Nat → N) (a b : T) (e : a.realize ρ ≠ b.realize ρ) :
    Cert d o ρ (a ≐ b).neg := by
  by_cases p : D (a.realize ρ) (b.realize ρ)
  · have u := leNo h hs c ρ b a (fun q => e (anti p q))
    have w := template h hs c ((Arithmetic.le b a).neg ⟹ (a ≐ b).neg)
      (by intro M r; rw [impn,negn,len,negn,eqn]; intro l m; apply l; rw [m]; exact reflD _) ρ
    rw [fc] at w
    exact hasMP c w u
  have w := template h hs c ((Arithmetic.le a b).neg ⟹ (a ≐ b).neg)
    (by intro M r; rw [impn,negn,len,negn,eqn]; intro l m; apply l; rw [m]; exact reflD _) ρ
  rw [fc] at w
  exact hasMP c w (leNo h hs c ρ a b p)
omit h hs c

include h in
theorem signedOf (a : F)
    (yes : ∀ (N : Model) (o : Ops N), Constructors P d o → ∀ ρ : Nat → N,
      sat ρ a → Cert d o ρ a)
    (no : ∀ (N : Model) (o : Ops N), Constructors P d o → ∀ ρ : Nat → N,
      ¬sat ρ a → Cert d o ρ a.neg) : signed d a := by
  intro xs hx cov
  constructor
  · apply validOf
    intro M ρ
    obtain ⟨op,k⟩ := h.2.1 M M.pa.out
    rw [impn,atSat h k xs hx v ρ a cov]
    exact yes M op k ρ
  · apply validOf
    intro M ρ
    obtain ⟨op,k⟩ := h.2.1 M M.pa.out
    rw [impn,negn,atSat h k xs hx v ρ a.neg ?_]
    · exact no M op k ρ
    intro i hi
    apply cov
    simpa [Formula.fv,Formula.toFOL,FOL.Formula.neg,FOL.Formula.fv] using hi

include h hs
theorem signedLe (a b : T) : signed d (Arithmetic.le a b) := by
  apply signedOf h
  · intro M op k ρ
    rw [len]
    exact leYes h hs k ρ a b
  intro M op k ρ
  rw [len]
  exact leNo h hs k ρ a b

theorem termProof (t : T) (xs : List Nat) (z : Nat) (hx : xs.Nodup) (hz : z ∉ xs)
    (cov : ∀ i ∈ t.varFinset, i ∈ xs) :
    valid (instanceAt d (xs ++ [z]) (update v z t) (t ≐ v z)) := by
  apply validOf
  intro M ρ
  obtain ⟨op,k⟩ := h.2.1 M M.pa.out
  rw [atSat h k _ (by simp [List.nodup_append,hx]; grind) _ _ _ ?_]
  · rw [fc,tv,update_self,tcDep _ (op.num ∘ ρ) t ?_]
    · exact evaluate h hs k ρ t
    intro i hi
    rw [update_of_ne (show i ≠ z by rintro rfl; exact hz (cov i hi))]
    rfl
  intro i hi
  simp [Formula.fv,Formula.toFOL,FOL.Formula.fv,v] at hi
  simp
  grind
omit h hs

theorem certificates : expected := by
  intro P s d h hs
  refine ⟨termProof h hs,fun a b => ⟨?_,?_⟩⟩
  · exact signedOf h _ (fun _ _ k ρ => eqYes h hs k ρ a b)
      (fun _ _ k ρ => eqNo h hs k ρ a b)
  intro strict
  cases strict
  · exact signedLe h hs a b
  · exact signedLe h hs (succ a) b

end PC2D1.FND04.AtomicCertificates

