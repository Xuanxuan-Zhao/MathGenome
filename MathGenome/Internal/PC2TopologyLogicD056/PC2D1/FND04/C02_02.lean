import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C02_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Beta
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C02_01
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.Beta
open PC2D1.FND04.Binding
open private InFragment fragment_graft from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Beta

theorem raw_simultaneous (m : Lam) (σ : Substitution) :
    (simultaneous m σ).raw = m.raw.subst σ.assignment := by
  have h : ∀ y, InFragment (σ.assignment.value y).pointers := by
    intro y
    have ha := fragment_graft (σ.value y.2) Ptr.free (fun _ _ _ => rfl) []
    rw [Ptr.graft_free] at ha
    exact ha
  exact fragment_graft m _ h [] [] _

namespace Residual
abbrev T := Ptr Unit LamLabel
def v (x : Nat) : T := .free ((),x)
def P (m : Lam) := m.raw.pointers
def A (p : T) : T := .node () .abs (b := 1) (n := 1) (fun _ => ())
  (fun _ _ => true) (fun _ => p)
def B (p q : T) : T := .node () .app (b := 0) (n := 2) Fin.elim0
  (fun _ => Fin.elim0) (fun i => if i.val = 0 then p else q)

/-- Turn free occurrences of x into pointers to a binder outside d slots. -/
def close (x : Nat) (d : Nat) : T → T
  | .free y => if y.2 = x then .bound () d else .free y
  | .bound s k => .bound s k
  | .node s l a m c => .node s l a m fun i =>
      close x ((visible a (m i)).length + d) (c i)

/-- Replace pointers to the designated slot. We use this on bodies with no outer context and with independently scoped arguments. -/
def inst (u : T) (d : Nat) : T → T
  | .free y => .free y
  | .bound s k => if k = d then u else .bound s k
  | .node s l a m c => .node s l a m fun i =>
      inst u ((visible a (m i)).length + d) (c i)

theorem eraseClose (t : Raw Unit LamLabel) (Γ : List (Var Unit)) (x : Nat) :
    t.erase (Γ ++ [((),x)]) = close x Γ.length (t.erase Γ) := by
  induction t generalizing Γ with
  | var y =>
    cases e : lookup y Γ with
    | some k => simp [Raw.erase, lookup_append_some e, e, close]
    | none =>
      obtain ⟨⟨⟩,y⟩ := y
      by_cases h : y = x
      · subst y
        have aux : lookup ((),x) (Γ ++ [((),x)]) = some Γ.length := by
          clear * - e
          induction Γ with
          | nil => simp [lookup]
          | cons a Γ ih =>
            simp [lookup_none] at e
            simp [lookup,e.1,ih ((lookup_none _ _).mpr e.2)]
        simp [Raw.erase,e,aux,close]
      · have aux := (lookup_none ((),y) (Γ ++ [((),x)])).mpr
          (by simp [(lookup_none _ _).mp e,h])
        simp [Raw.erase,e,aux,close,h]
  | node s l a m c ih =>
    simp only [Raw.erase,close]
    congr 1
    funext i
    rw [← List.append_assoc, ih, List.length_append]
    simp [visible]

@[simp] theorem pv (x) : P (.var x) = v x := rfl
@[simp] theorem pa (x m) : P (.abs x m) = A (close x 0 (P m)) := by
  unfold P Raw.pointers
  rw [← show m.raw.erase [((),x)] = close x 0 (m.raw.erase []) from eraseClose _ [] x]
  rfl
@[simp] theorem pb (m n) : P (.app m n) = B (P m) (P n) := by
  simp only [P,Raw.pointers,Lam.raw,Raw.erase,B]
  congr 1
  funext i
  split <;> rfl

theorem ai {p q} (h : A p = A q) : p = q := by
  exact congrFun (eq_of_heq (Ptr.node.inj h).2.2.2.2.2.2) 0

theorem bi {p q r s} (h : B p q = B r s) : p = r ∧ q = s := by
  have e := eq_of_heq (Ptr.node.inj h).2.2.2.2.2.2
  exact ⟨congrFun e 0,congrFun e 1⟩

theorem fvC (p : T) (d x : Nat) (y : Var Unit) :
    (close x d p).FV y ↔ p.FV y ∧ y.2 ≠ x := by
  induction p generalizing d with
  | free a =>
    simp only [close]
    split <;> simp_all [Ptr.FV,Ptr.freeLeaves]
  | bound => simp [close,Ptr.FV,Ptr.freeLeaves]
  | node _ _ _ _ _ ih => simp only [close,Ptr.fv_node,ih,exists_and_right]

theorem reopen (p : T) (d x : Nat) (h : ¬p.FV ((),x)) :
    close x d (inst (v x) d p) = p := by
  induction p generalizing d with
  | free a =>
    obtain ⟨⟨⟩,y⟩ := a
    simp [Ptr.FV,Ptr.freeLeaves] at h
    simp [inst,close,Ne.symm h]
  | bound s k =>
    simp only [inst]
    split <;> simp_all [v,close]
  | node _ _ _ _ _ ih =>
    simp only [inst,close]
    congr 1
    funext i
    exact ih i _ (fun e => h (child_mem e))

theorem fresh (p q : T) : ∃ z, ¬p.FV ((),z) ∧ ¬q.FV ((),z) := by
  let l := p.freeLeaves ++ q.freeLeaves
  have h : ∀ y ∈ l, y.2 ≤ (l.map Prod.snd).foldr Nat.max 0 := by
    generalize l = L
    induction L with
    | nil => simp
    | cons a L ih =>
      intro y hy
      simp only [List.map_cons,List.foldr_cons]
      rcases List.mem_cons.mp hy with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih _ h) (Nat.le_max_right _ _)
  refine ⟨(l.map Prod.snd).foldr Nat.max 0 + 1, ?_, ?_⟩
  · intro e; exact Nat.not_succ_le_self _ (h _ (List.mem_append_left _ e))
  · intro e; exact Nat.not_succ_le_self _ (h _ (List.mem_append_right _ e))

/-- Opening with every variable determines a body, since a common fresh variable can be closed again. -/
theorem extInst {p q : T} (h : ∀ z, inst (v z) 0 p = inst (v z) 0 q) : p = q := by
  obtain ⟨z,hp,hq⟩ := fresh p q
  rw [← reopen p 0 z hp, ← reopen q 0 z hq,h]

theorem stable (p : T) (Γ : List Unit) (sc : p.Scoped Γ) (d : Nat)
    (hd : Γ.length ≤ d) (u : T) : inst u d p = p := by
  induction p generalizing d Γ with
  | free => rfl
  | bound s k =>
    simp only [Ptr.Scoped] at sc
    have hk := List.getElem?_eq_some_iff.mp sc
    simp [inst,show k ≠ d by obtain ⟨h,_⟩ := hk; omega]
  | node _ _ a m c ih =>
    simp only [inst]
    congr 1
    funext i
    exact ih i _ (sc i) _ (by simp [hd])

def env (σ : Nat → Lam) (y : Var Unit) := P (σ y.2)
def upd {α : Type} (σ : Nat → α) (x : Nat) (a : α) : Nat → α :=
  fun y => if y = x then a else σ y

theorem commute (p : T) (σ : Nat → Lam) (d : Nat) (u : T) :
    (inst u d p).graft (env σ) = inst (u.graft (env σ)) d (p.graft (env σ)) := by
  induction p generalizing d with
  | free a => exact (stable _ [] (AlphaProof.wellScoped (σ a.2).raw) d (Nat.zero_le _) _).symm
  | bound => simp only [inst,Ptr.graft]; split <;> rfl
  | node _ _ _ _ _ ih => simp only [inst,Ptr.graft,ih]

theorem singleAux (p : T) (Γ : List Unit) (sc : p.Scoped Γ) (x : Nat) (a : Lam) :
    inst (P a) Γ.length (close x Γ.length p) =
      p.graft (env (upd Lam.var x a)) := by
  induction p generalizing Γ with
  | free y =>
    simp only [close,env,upd,Ptr.graft]; split <;> simp [inst,v]
  | bound s k => exact stable (.bound s k) Γ sc _ (Nat.le_refl _) _
  | node _ _ _ _ _ ih =>
    simp only [inst,Ptr.graft,close]
    congr 1
    funext i
    simpa only [List.length_append] using ih i _ (sc i)

theorem single (m : Lam) (x : Nat) (a : Lam) :
    inst (P a) 0 (close x 0 (P m)) = P (subst m x a) := by
  refine (singleAux _ [] (AlphaProof.wellScoped m.raw) x a).trans ?_
  unfold P
  rw [raw_subst, AlphaProof.subst]
  apply Ptr.graft_congr
  rintro ⟨⟨⟩,y⟩ _
  simp [env,upd,Assignment.single,P]
  split <;> rfl

theorem opening (m : Lam) (x z : Nat) (σ : Nat → Lam) :
    inst (v z) 0 ((close x 0 (P m)).graft (env σ)) =
      (P m).graft (env (upd σ x (.var z))) := by
  have sc : (P m).Scoped ([] : List Unit) := AlphaProof.wellScoped _
  suffices ∀ (p : T) (Γ : List Unit), p.Scoped Γ →
      inst (v z) Γ.length ((close x Γ.length p).graft (env σ)) =
        p.graft (env (upd σ x (.var z))) by exact this _ [] sc
  intro p Γ h
  induction p generalizing Γ with
  | free y =>
    simp only [close,env,upd,Ptr.graft]; split
    · simp [Ptr.graft,inst]
    · exact stable _ [] (AlphaProof.wellScoped (σ y.2).raw) _ (Nat.zero_le _) _
  | bound s k => exact stable (.bound s k) Γ h _ (Nat.le_refl _) _
  | node _ _ _ _ _ ih =>
    simp only [inst,Ptr.graft,close]
    congr 1
    funext i
    simpa only [List.length_append] using ih i _ (h i)

@[simp] theorem ga (p : T) (f) : (A p).graft f = A (p.graft f) := rfl
@[simp] theorem gb (p q : T) (f) : (B p q).graft f = B (p.graft f) (q.graft f) := by
  simp only [B,Ptr.graft]
  congr 1
  funext i
  split <;> rfl

/-- Parallel reduction on pointer trees witnessed by named representatives. -/
def R (p q : T) := ∃ m n, Parallel m n ∧ P m = p ∧ P n = q

theorem liftR {m n} (h : Parallel m n) : R (P m) (P n) := ⟨_,_,h,rfl,rfl⟩

theorem lowerR {m n} (h : R (P m) (P n)) : Parallel m n := by
  obtain ⟨_,_,e,h₁,h₂⟩ := h
  exact .alpha h₁.symm e h₂

theorem appR {p q r s} (h : R p q) (k : R r s) : R (B p r) (B q s) := by
  obtain ⟨m,n,e,rfl,rfl⟩ := h
  obtain ⟨a,b,f,rfl,rfl⟩ := k
  simpa only [pb] using liftR (.app e f)

theorem absR {p q} (h : ∀ z, R (inst (v z) 0 p) (inst (v z) 0 q)) : R (A p) (A q) := by
  obtain ⟨z,hp,hq⟩ := fresh p q
  obtain ⟨m,n,e,hm,hn⟩ := h z
  simpa only [pa,hm,hn,reopen p 0 z hp,reopen q 0 z hq] using liftR (.abs (x := z) e)

theorem rootR {p q r s} (k : R r s)
    (body : ∀ z, R (inst (v z) 0 p) (inst (v z) 0 q)) :
    R (B (A p) r) (inst s 0 q) := by
  obtain ⟨z,hp,hq⟩ := fresh p q
  obtain ⟨m,n,e,hm,hn⟩ := body z
  obtain ⟨a,b,f,rfl,rfl⟩ := k
  simpa only [pb,pa,← single,hm,hn,reopen p 0 z hp,reopen q 0 z hq] using
    liftR (.root (x := z) e f)

def Related (p : T) (σ τ : Nat → Lam) :=
  ∀ x, p.FV ((),x) → Parallel (σ x) (τ x)

theorem parts {p q σ τ} (h : Related (B p q) σ τ) : Related p σ τ ∧ Related q σ τ :=
  ⟨fun x e => h x (Ptr.fv_node.mpr ⟨0,e⟩), fun x e => h x (Ptr.fv_node.mpr ⟨1,e⟩)⟩

theorem under {p x σ τ} (h : Related (A (close x 0 p)) σ τ) (z : Nat) :
    Related p (upd σ x (.var z)) (upd τ x (.var z)) := by
  intro y e
  simp only [upd]
  split
  · exact .var _
  · exact h y (Ptr.fv_node.mpr ⟨0,(fvC _ _ _ _).mpr ⟨e,by assumption⟩⟩)

/-- Only source leaves need related images. At a root contraction we open both bodies with the same fresh variable before contracting. -/
theorem graftR {m n} (e : Parallel m n) (σ τ : Nat → Lam) (h : Related (P m) σ τ) :
    R ((P m).graft (env σ)) ((P n).graft (env τ)) := by
  induction e generalizing σ τ with
  | var x => exact liftR (h x (by simp [v,Ptr.FV,Ptr.freeLeaves]))
  | alpha a _ b ih =>
    change P _ = P _ at a b
    rw [a] at h ⊢
    rw [← b]
    exact ih _ _ h
  | app _ _ i j =>
    rw [pb] at h
    simp only [pb,gb]
    exact appR (i _ _ (parts h).1) (j _ _ (parts h).2)
  | abs _ i =>
    rw [pa] at h
    simp only [pa,ga]
    apply absR
    intro z
    rw [opening,opening]
    exact i _ _ (under h z)
  | root _ _ i j =>
    rw [pb,pa] at h
    simp only [pb,pa,gb,ga,← single,commute]
    apply rootR (j _ _ (parts h).2)
    intro z
    rw [opening,opening]
    exact i _ _ (under (parts h).1 z)

theorem psim (m σ) : P (simultaneous m σ) = (P m).graft (env σ.value) := by
  unfold P
  rw [raw_simultaneous,AlphaProof.subst]
  rfl

end Residual
open Residual

theorem Parallel.substitution {m n : Lam} (σ τ : Substitution) (e : Parallel m n)
    (h : ∀ x, m.raw.pointers.FV ((), x) → Parallel (σ.value x) (τ.value x)) :
    Parallel (simultaneous m σ) (simultaneous n τ) := by
  apply lowerR
  rw [psim,psim]
  exact graftR e _ _ h

namespace Residual

/-- A parallel step between abstractions induces a step between their bodies instantiated with related arguments. -/
theorem betaR {m n} (e : Parallel m n) {p q} (a : P m = A p) (b : P n = A q)
    {r s} (k : R r s) : R (inst r 0 p) (inst s 0 q) := by
  induction e with
  | alpha h _ g ih =>
    change P _ = P _ at h g
    exact ih (h.symm.trans a) (g.trans b)
  | var => cases a
  | app | root => rw [pb] at a; cases a
  | @abs x m n e =>
    rw [pa] at a b
    rw [← ai a, ← ai b]
    obtain ⟨u,w,f,rfl,rfl⟩ := k
    have h := graftR e (upd Lam.var x u) (upd Lam.var x w) (by
      intro y _
      simp only [upd]
      split
      · exact f
      · exact .var _)
    simpa only [← singleAux (P m) [] (AlphaProof.wellScoped m.raw) x u, ← singleAux (P n) [] (AlphaProof.wellScoped n.raw) x w,List.length_nil] using h


def ren (f : Nat → Nat) := env (fun i => Lam.var (f i))

@[simp] theorem gv (f : Nat → Nat) (x : Nat) : (v x).graft (ren f) = v (f x) := rfl

theorem openRen (m : Lam) (x z : Nat) (f : Nat → Nat) :
    inst (v z) 0 ((close x 0 (P m)).graft (ren f)) =
      (P m).graft (ren (upd f x z)) := by
  unfold ren
  rw [opening]
  congr 2
  funext y
  simp only [upd]
  split <;> rfl

def result (orig fn arg : T) : T :=
  match orig, fn with
  | .node _ .abs _ _ _, .node _ .abs (n := _+1) _ _ c =>
    inst arg 0 (c ⟨0, by omega⟩)
  | _, _ => B fn arg

theorem devApp (m a : Lam) (f : Nat → Nat) :
    (P (develop (.app m a))).graft (ren f) =
      result ((P m).graft (ren f)) ((P (develop m)).graft (ren f))
        ((P (develop a)).graft (ren f)) := by
  cases m with
  | var | app => simp only [develop,pv,pb,gb,gv]; rfl
  | abs x m =>
    rw [develop,develop,← single]
    simp only [pa,ga,ren,commute]
    rfl

/-- Simultaneous renamings let the induction compare bodies under different binder names. The renamings need not be injective. -/
theorem devRen (m n : Lam) (f g : Nat → Nat)
    (h : (P m).graft (ren f) = (P n).graft (ren g)) :
    (P (develop m)).graft (ren f) = (P (develop n)).graft (ren g) := by
  induction m generalizing n f g with
  | var x =>
    cases n <;> simp only [pv,pa,pb,ga,gb,gv] at h
    · exact h
    · cases h
    · cases h
  | app m a i j =>
    cases n <;> simp only [pv,pa,pb,ga,gb,gv] at h
    · cases h
    · rw [devApp,devApp,(bi h).1,i _ _ _ (bi h).1,j _ _ _ (bi h).2]
    · cases h
  | abs x m i =>
    cases n <;> simp only [pv,pa,pb,ga,gb,gv] at h
    · cases h
    · cases h
    · rw [develop,develop,pa,pa,ga,ga]
      congr 1
      apply extInst
      intro z
      rw [openRen,openRen]
      apply i
      rw [← openRen,← openRen,ai h]

theorem devAlpha {m n : Lam} (h : m.Alpha n) : (develop m).Alpha (develop n) := by
  have e : ren id = Ptr.free := rfl
  have a := devRen m n id id (congrArg (fun p : T => p.graft (ren id)) (show P m = P n from h))
  rw [e,Ptr.graft_free,Ptr.graft_free] at a
  exact a

theorem absShape {m n} (e : Parallel m n) {p} (a : P m = A p) : ∃ q, P n = A q := by
  induction e generalizing p with
  | alpha h _ g ih =>
    change P _ = P _ at h g
    rw [← g]
    exact ih (h.symm.trans a)
  | var => cases a
  | app | root => rw [pb] at a; cases a
  | abs => exact ⟨_, pa _ _⟩

end Residual

theorem Parallel.triangle {m n : Lam} (e : Parallel m n) : Parallel n (develop m) := by
  induction e with
  | var => exact .var _
  | abs _ i => rw [develop]; exact .abs i
  | alpha h _ g i =>
    exact .alpha (Eq.symm (show P _ = P _ from g)) i
      (Eq.symm (show P _ = P _ from devAlpha h))
  | @root x m n a b _ _ i j =>
    rw [develop]
    apply lowerR
    rw [← single,← single]
    exact betaR (.abs (x := x) i) (pa _ _) (pa _ _) (liftR j)
  | @app m n a b e _ i j =>
    cases m with
    | var | app => simp only [develop] at i ⊢ <;> exact .app i j
    | abs x m =>
      obtain ⟨p,hp⟩ := absShape e (pa _ _)
      simp only [develop] at i ⊢
      apply lowerR
      rw [pb,hp,← single]
      apply rootR (liftR j)
      intro z
      exact betaR i hp (pa _ _) (liftR (.var z))

theorem Parallel.diamond {m n p : Lam} (h : Parallel m n) (k : Parallel m p) :
    ∃ q, Parallel n q ∧ Parallel p q := ⟨_,h.triangle,k.triangle⟩

theorem Step.parallel {m n} (e : Step m n) : Parallel m n := by
  induction e with
  | root => exact .root (.refl _) (.refl _)
  | left _ i => exact .app i (.refl _)
  | right _ i => exact .app (.refl _) i
  | abs _ i => exact .abs i
  | alpha h _ k i => exact .alpha h i k

theorem Many.changeEnd {m n p} (h : Many m n) (e : n.Alpha p) : Many m p := by
  cases h with
  | refl a => exact .refl (Eq.trans (show P _ = P _ from a) e)
  | tail t s => exact .tail t (.alpha (Eq.refl _) s e)

theorem Many.trans {m n p} (h : Many m n) (k : Many n p) : Many m p := by
  unfold Many at k
  induction k with
  | refl e => exact h.changeEnd e
  | tail _ s i => exact Star.tail i s

theorem Many.context (f : Lam → Lam)
    (a : ∀ m n, P m = P n → P (f m) = P (f n))
    (b : ∀ m n, Step m n → Step (f m) (f n))
    {m n} (h : Many m n) : Many (f m) (f n) := by
  unfold Many at h
  induction h with
  | refl e => exact Star.refl (a _ _ e)
  | tail _ s i => exact Star.tail i (b _ _ s)

theorem Many.abs (x : Nat) {m n} (h : Many m n) : Many (.abs x m) (.abs x n) :=
  h.context (Lam.abs x) (fun _ _ e => by rw [pa,pa,e]) (fun _ _ => Step.abs)

theorem Many.app {m n a b} (h : Many m n) (k : Many a b) :
    Many (.app m a) (.app n b) :=
  (h.context (fun t => .app t a) (fun _ _ e => by rw [pb,pb,e]) (fun _ _ => Step.left)).trans
    (k.context (Lam.app n) (fun _ _ e => by rw [pb,pb,e]) (fun _ _ => Step.right))

theorem Parallel.many {m n} (e : Parallel m n) : Many m n := by
  induction e with
  | var => exact Star.refl (Eq.refl _)
  | abs _ i => exact i.abs _
  | app _ _ i j => exact i.app j
  | @root x _ _ _ _ _ _ i j => exact Star.tail ((i.abs x).app j) (.root _ _ _)
  | alpha a _ b i => exact Many.trans (Star.refl a) (i.changeEnd b)

theorem Parallel.coincidence {m n : Lam} : ParallelMany m n ↔ Many m n := by
  unfold ParallelMany Many
  constructor
  · intro e
    induction e with
    | refl h => exact .refl h
    | tail _ s i => exact Many.trans i s.many
  · intro e
    induction e with
    | refl h => exact .refl h
    | tail _ s i => exact .tail i s.parallel

end PC2D1.FND04.Beta
