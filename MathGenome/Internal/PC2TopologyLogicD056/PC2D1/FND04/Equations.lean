import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Equations
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C05_01

namespace PC2D1.FND04.Evidence.Equations
open Reading
open PC2D1.FND04.Binding (Ptr Var Raw visible lookup lookup_none lookup_append_some)
universe u
variable {Atom : Type u} {Γ Δ Θ : Ctx Atom} {A B : Ty Atom}
abbrev ptr (s : Tm Γ A) := s.expr.raw.pointers
abbrev Images (Atom : Type u) := Var Unit → P Atom

theorem supportStack (s : Tm Γ A) (J : Stack) (v : Var Unit)
    (e : (s.expr.raw.erase J).FV v) : (∃ D, (v.2,D) ∈ Γ.entries) ∧ v ∉ J := by
  induction s generalizing J with
  | var x m =>
    simp only [Tm.expr, Expr.raw, Raw.erase] at e
    cases h : lookup ((),x) J <;> simp [h, Ptr.FV, Ptr.freeLeaves] at e
    subst v
    exact ⟨⟨_,m⟩,(lookup_none _ _).mp h⟩
  | star =>
    simp [Tm.expr, Expr.raw, Raw.erase, Ptr.fv_node] at e
  | pair s t ih j | app s t ih j =>
    simp only [Tm.expr, Expr.raw, binary, Raw.erase, Ptr.fv_node] at e
    obtain ⟨i,g⟩ := e
    split at g
    · exact ih J g
    · exact j J g
  | fst p ih | snd p ih =>
    simp only [Tm.expr, Expr.raw, Raw.erase, Ptr.fv_node] at e
    obtain ⟨i,g⟩ := e
    exact ih J g
  | lam x D h s ih =>
    simp only [Tm.expr, Expr.raw, Raw.erase, Ptr.fv_node] at e
    obtain ⟨i,g⟩ := e
    obtain ⟨⟨E,m⟩,k⟩ := ih (((),x)::J) g
    simp only [List.mem_cons, not_or] at k
    rcases List.mem_cons.mp m with eq|m
    · exact (k.1 (Prod.ext (Subsingleton.elim _ _) (congrArg Prod.fst eq))).elim
    exact ⟨⟨E,m⟩,k.2⟩

theorem support (s : Tm Γ A) {v : Var Unit} (e : (ptr s).FV v) :
    ∃ D, (v.2,D) ∈ Γ.entries := (supportStack s [] v e).1

theorem absent (s : Tm Γ A) {x} (h : Γ.Fresh x) : ¬ (ptr s).FV ((),x) := by
  intro e
  obtain ⟨D,m⟩ := support s e
  exact different h m rfl

def close (x : Nat) (d : Nat) : P Atom → P Atom
  | .free v => if v.2 = x then .bound () d else .free v
  | .bound s k => .bound s k
  | .node s l a m c => .node s l a m (fun i => close x (d + (visible a (m i)).length) (c i))

theorem eraseClose (r : Tree Atom) (J : Stack) (x : Nat) :
    r.erase (J ++ [((),x)]) = close x J.length (r.erase J) := by
  induction r generalizing J with
  | var v =>
    rcases v with ⟨⟨⟩,y⟩
    cases e : lookup ((),y) J with
    | some k => simp [Raw.erase, e, lookup_append_some e, close]
    | none =>
      have h := (lookup_none _ _).mp e
      by_cases b : y = x
      · subst y
        simp [Raw.erase, e, atDepth h [], close]
      · have z := (lookup_none ((),y) (J ++ [((),x)])).mpr (by simp [h,b])
        simp [Raw.erase, e, z, close, b]
  | node s l a m c ih =>
    simp only [Raw.erase, close]
    congr 1
    funext i
    rw [← List.append_assoc, ih]
    simp [visible, Nat.add_comm]

theorem closeAbsent (p : P Atom) {x : Nat} (h : ¬ p.FV ((),x)) (d : Nat) :
    close x d p = p := by
  induction p generalizing d with
  | free v =>
    rcases v with ⟨⟨⟩,y⟩
    simp [Ptr.FV, Ptr.freeLeaves] at h
    simp [close, Ne.symm h]
  | bound => rfl
  | node s l a m c ih =>
    simp only [close]
    congr 1
    funext i
    exact ih i (fun e => h (Ptr.fv_node.mpr ⟨i,e⟩)) _

def up (f : Images Atom) (x y : Nat) : Images Atom :=
  fun v => if v.2 = x then .free ((),y) else f v

theorem closeUp (p : P Atom) (f : Images Atom) (x y d : Nat)
    (h : ∀ v, p.FV v → v.2 ≠ x → ¬ (f v).FV ((),y)) :
    close y d (p.graft (up f x y)) = (close x d p).graft f := by
  induction p generalizing d with
  | free v =>
    by_cases e : v.2 = x
    · simp [Ptr.graft, up, e, close]
    · simp [Ptr.graft, up, e, close, closeAbsent _ (h v (by simp [Ptr.FV, Ptr.freeLeaves]) e)]
  | bound => rfl
  | node s l a m c ih =>
    simp only [Ptr.graft, close]
    congr 1
    funext i
    exact ih i _ (fun v e => h v (Ptr.fv_node.mpr ⟨i,e⟩))

def Env (Γ Δ : Ctx Atom) (f : Images Atom) : Prop :=
  ∀ x D, (x,D) ∈ Γ.entries → ∃ t : Tm Δ D, ptr t = f ((),x)
variable {f g : Images Atom} {x y : Nat} {h : Γ.Fresh x} {k : Δ.Fresh y}

theorem Env.fresh (e : Env Γ Δ f) (k : Δ.Fresh y) {v : Var Unit}
    (m : ∃ D, (v.2,D) ∈ Γ.entries) : ¬ (f v).FV ((),y) := by
  obtain ⟨D,m⟩ := m
  obtain ⟨t,r⟩ := e _ _ m
  exact (show ptr t = f v from r) ▸ absent t k

theorem tailMem {v : Var Unit} (m : ∃ D, (v.2,D) ∈ (Γ.extend x A h).entries)
    (n : v.2 ≠ x) : ∃ D, (v.2,D) ∈ Γ.entries := by
  obtain ⟨D,m⟩ := m
  exact ⟨D,(List.mem_cons.mp m).resolve_left (fun a => n (congrArg Prod.fst a))⟩

theorem Env.lift (e : Env Γ Δ f) (h : Γ.Fresh x) (k : Δ.Fresh y) (A : Ty Atom) :
    Env (Γ.extend x A h) (Δ.extend y A k) (up f x y) := by
  intro z D m
  rcases List.mem_cons.mp m with eq|m
  · cases eq
    exact ⟨.var y List.mem_cons_self, by simp [up]; rfl⟩
  obtain ⟨t,r⟩ := e _ _ m
  obtain ⟨u,a⟩ := weaken (Δ := Δ.extend y A k) (fun _ b => List.mem_cons_of_mem _ b) t
  exact ⟨u, Eq.trans a (by simpa [up, different h m] using r)⟩

noncomputable def inst (e : Env Γ Δ f) (s : Tm Γ A) : Tm Δ A := (typedImages s f e).choose
theorem spec (e : Env Γ Δ f) (s : Tm Γ A) : ptr (inst e s) = (ptr s).graft f :=
  (typedImages s f e).choose_spec

theorem reflE (s : Tm Γ A) : Equiv s s := .alpha rfl
theorem wrap {s t r q : Tm Γ A} (a : Equiv s r) (b : Equiv t q)
    (c : Equiv r q) : Equiv s t := a.trans (c.trans b.symm)

theorem lamE (e : Env Γ Δ f) (k : Δ.Fresh y) (s : Tm (Γ.extend x A h) B) :
    Equiv (inst e (.lam x A h s)) (.lam y A k (inst (e.lift h k A) s)) := by
  apply Equiv.alpha
  change ptr _ = ptr _
  rw [spec]
  simp only [ptr, Tm.expr, Raw.pointers, Expr.raw, Raw.erase, Ptr.graft]
  congr 1
  funext i
  have c := closeUp (ptr s) f x y 0 (fun v m n => e.fresh k (tailMem (support s m) n))
  have a := eraseClose (inst (e.lift h k A) s).expr.raw [] y
  have b := eraseClose s.expr.raw [] x
  exact (a.trans ((congrArg (close y 0) (spec _ _)).trans
    (c.trans (congrArg (fun p => Ptr.graft f p) b.symm)))).symm

theorem starE (e : Env Γ Δ f) :
    Equiv (inst e (.star)) (.star) := by
  apply Equiv.alpha
  change ptr _ = ptr _
  rw [spec]
  simp only [ptr, Tm.expr, Raw.pointers, Expr.raw, Raw.erase, Ptr.graft]
  congr 1
  funext i
  exact Fin.elim0 i

theorem fstE (e : Env Γ Δ f) (s : Tm Γ (.prod A B)) :
    Equiv (inst e (.fst s)) (.fst (inst e s)) := by
  apply Equiv.alpha
  change ptr _ = ptr _
  rw [spec]
  simp only [ptr, Tm.expr, Raw.pointers, Expr.raw, Raw.erase, Ptr.graft]
  congr 1
  funext i
  exact (spec e s).symm

theorem sndE (e : Env Γ Δ f) (s : Tm Γ (.prod A B)) :
    Equiv (inst e (.snd s)) (.snd (inst e s)) := by
  apply Equiv.alpha
  change ptr _ = ptr _
  rw [spec]
  simp only [ptr, Tm.expr, Raw.pointers, Expr.raw, Raw.erase, Ptr.graft]
  congr 1
  funext i
  exact (spec e s).symm

theorem pairE (e : Env Γ Δ f) (s : Tm Γ A) (t : Tm Γ B) :
    Equiv (inst e (.pair s t)) (.pair (inst e s) (inst e t)) := by
  apply Equiv.alpha
  change ptr _ = ptr _
  rw [spec]
  simp only [ptr, Tm.expr, Raw.pointers, Expr.raw, binary, Raw.erase, Ptr.graft]
  congr 1
  funext i
  split
  · exact (spec e s).symm
  · exact (spec e t).symm

theorem appE (e : Env Γ Δ f) (s : Tm Γ (.arr A B)) (t : Tm Γ A) :
    Equiv (inst e (.app s t)) (.app (inst e s) (inst e t)) := by
  apply Equiv.alpha
  change ptr _ = ptr _
  rw [spec]
  simp only [ptr, Tm.expr, Raw.pointers, Expr.raw, binary, Raw.erase, Ptr.graft]
  congr 1
  funext i
  split
  · exact (spec e s).symm
  · exact (spec e t).symm

theorem varPtr (e : Env Γ Δ f) (m : (x,A) ∈ Γ.entries) :
    ptr (inst e (.var x m)) = f ((),x) := spec e _

theorem restrictUp (_e : Env Γ Δ f) (h : Γ.Fresh x) (s : Tm Γ A) (y : Nat) :
    (ptr s).graft (up f x y) = (ptr s).graft f := by
  apply Ptr.graft_congr
  intro v m
  obtain ⟨D,b⟩ := support s m
  simp [up, different h b]

theorem betaInst (e : Env Γ Δ f) {u : Tm (Γ.extend x A h) B} {a : Tm Γ A}
    {t : Tm Γ B} (b : Instantiates u a t) :
    Equiv (inst e (.app (.lam x A h u) a)) (inst e t) := by
  obtain ⟨y,k⟩ := freshName Δ
  refine (appE e _ _).trans ((Equiv.app (lamE e k u) (reflE _)).trans (.beta (.applyLam ?_)))
  change ptr t = (ptr u).graft (fun v => if v.2 = x then ptr a else .free v) at b
  change ptr (inst e t) = (ptr (inst (e.lift h k A) u)).graft
    (fun v => if v.2 = y then ptr (inst e a) else .free v)
  rw [spec, spec, spec, b, Ptr.graft_graft, Ptr.graft_graft]
  apply Ptr.graft_congr
  intro v m
  by_cases n : v.2 = x
  · simp [up, n, Ptr.graft]
  · simp only [up, n, ite_false, Ptr.graft]
    have z := e.fresh k (tailMem (support u m) n)
    conv => lhs; rw [← Ptr.graft_free (f v)]
    apply Ptr.graft_congr
    rintro ⟨⟨⟩,w⟩ r
    have ne : w ≠ y := by rintro rfl; exact z r
    simp [ne]

theorem etaInst (e : Env Γ Δ f) (s : Tm Γ (.arr A B)) (h : Γ.Fresh x)
    (t : Tm (Γ.extend x A h) (.arr A B)) (a : t.expr.Alpha s.expr) :
    Equiv (inst e (.lam x A h (.app t (.var x List.mem_cons_self)))) (inst e s) := by
  obtain ⟨y,k⟩ := freshName Δ
  let l := e.lift h k A
  have same : ptr (inst l t) = ptr (inst e s) := by
    rw [spec, spec, show ptr t = ptr s from a, restrictUp e h]
  have vr : Equiv (inst l (.var x List.mem_cons_self)) (.var y List.mem_cons_self) := by
    apply Equiv.alpha
    change ptr (inst l _) = ptr _
    erw [varPtr]
    simp [up]
    rfl
  exact (lamE e k _).trans ((Equiv.lam ((appE l _ _).trans
    (.app (reflE _) vr))).trans (.arrEta _ y k _ same (absent _ k)))

theorem alphaInst (e : Env Γ Δ f) {s t : Tm Γ A} (a : s.Alpha t) :
    Equiv (inst e s) (inst e t) := by
  apply Equiv.alpha
  change ptr _ = ptr _
  rw [spec, spec, show ptr s = ptr t from a]

theorem stableBeta {s t : Tm Γ A} (b : Beta s t) (e : Env Γ Δ f) :
    Equiv (inst e s) (inst e t) := by
  induction b generalizing Δ f with
  | fstPair s t => exact (fstE e _).trans ((Equiv.fst (pairE e s t)).trans (.beta (.fstPair _ _)))
  | sndPair s t => exact (sndE e _).trans ((Equiv.snd (pairE e s t)).trans (.beta (.sndPair _ _)))
  | applyLam a => exact betaInst e a
  | pairLeft t _ i => exact wrap (pairE e _ _) (pairE e _ _) (.pair (i e) (reflE _))
  | pairRight s _ i => exact wrap (pairE e _ _) (pairE e _ _) (.pair (reflE _) (i e))
  | appLeft t _ i => exact wrap (appE e _ _) (appE e _ _) (.app (i e) (reflE _))
  | appRight s _ i => exact wrap (appE e _ _) (appE e _ _) (.app (reflE _) (i e))
  | fst _ i => exact wrap (fstE e _) (fstE e _) (.fst (i e))
  | snd _ i => exact wrap (sndE e _) (sndE e _) (.snd (i e))
  | lam _ i =>
    obtain ⟨y,k⟩ := freshName Δ
    exact wrap (lamE e k _) (lamE e k _) (.lam (i (e.lift _ k _)))
  | alpha a _ c i => exact (alphaInst e a).trans ((i e).trans (alphaInst e c))

theorem stable {s t : Tm Γ A} (b : Equiv s t) (e : Env Γ Δ f) :
    Equiv (inst e s) (inst e t) := by
  induction b generalizing Δ f with
  | alpha a => exact alphaInst e a
  | symm _ i => exact (i e).symm
  | trans _ _ i j => exact (i e).trans (j e)
  | beta b => exact stableBeta b e
  | prodEta p => exact (pairE e _ _).trans ((Equiv.pair (fstE e p) (sndE e p)).trans (.prodEta _))
  | arrEta s _ h t a _ => exact etaInst e s h t a
  | unit s => exact (.trans (.unit _) (starE e).symm)
  | pair _ _ i j => exact wrap (pairE e _ _) (pairE e _ _) (.pair (i e) (j e))
  | app _ _ i j => exact wrap (appE e _ _) (appE e _ _) (.app (i e) (j e))
  | fst _ i => exact wrap (fstE e _) (fstE e _) (.fst (i e))
  | snd _ i => exact wrap (sndE e _) (sndE e _) (.snd (i e))
  | lam _ i =>
    obtain ⟨y,k⟩ := freshName Δ
    exact wrap (lamE e k _) (lamE e k _) (.lam (i (e.lift _ k _)))

theorem wk (k : Δ.Fresh y) (A : Ty Atom) : Env Δ (Δ.extend y A k) Ptr.free :=
  fun z D m => ⟨.var z (List.mem_cons_of_mem _ m), rfl⟩

def Related (e : Env Γ Δ f) (d : Env Γ Δ g) : Prop :=
  ∀ z D (m : (z,D) ∈ Γ.entries), Equiv (inst e (.var z m)) (inst d (.var z m))

theorem liftVar (e : Env Γ Δ f) (h : Γ.Fresh x) (k : Δ.Fresh y)
    (z : Nat) (m : (z,B) ∈ Γ.entries) :
    Equiv (inst (e.lift h k A) (.var z (List.mem_cons_of_mem _ m)))
      (inst (wk k A) (inst e (.var z m))) := by
  apply Equiv.alpha
  change ptr _ = ptr _
  erw [varPtr, spec, Ptr.graft_free, varPtr]
  simp [up, different h m]

theorem Related.lift {e : Env Γ Δ f} {d : Env Γ Δ g} (r : Related e d)
    (h : Γ.Fresh x) (k : Δ.Fresh y) (A : Ty Atom) :
    Related (e.lift h k A) (d.lift h k A) := by
  intro z D m
  rcases List.mem_cons.mp m with a|a
  · cases a
    apply Equiv.alpha
    change ptr _ = ptr _
    erw [varPtr, varPtr]
    simp [up]
  exact wrap (liftVar e h k z a) (liftVar d h k z a) (stable (r z D a) (wk k A))

theorem replaceEq (s : Tm Γ A) {e : Env Γ Δ f} {d : Env Γ Δ g} (r : Related e d) :
    Equiv (inst e s) (inst d s) := by
  induction s generalizing Δ f g with
  | var z m => exact r z _ m
  | star => exact (starE e).trans (starE d).symm
  | pair _ _ i j => exact wrap (pairE e _ _) (pairE d _ _) (.pair (i r) (j r))
  | app _ _ i j => exact wrap (appE e _ _) (appE d _ _) (.app (i r) (j r))
  | fst _ i => exact wrap (fstE e _) (fstE d _) (.fst (i r))
  | snd _ i => exact wrap (sndE e _) (sndE d _) (.snd (i r))
  | lam _ D h _ i =>
    obtain ⟨y,k⟩ := freshName Δ
    exact wrap (lamE e k _) (lamE d k _) (.lam (i (r.lift h k D)))

theorem imageAt (σ : Assignment Δ Γ) (m : (x,A) ∈ Γ.entries) :
    ptr (σ x A m) = σ.image ((),x) := by
  have p : ∃ D, (x,D) ∈ Γ.entries := ⟨_,m⟩
  have a := lookupType (Γ := Γ) m p.choose_spec
  subst A
  simp [Assignment.image, p, ptr]

theorem envOf (σ : Assignment Δ Γ) : Env Γ Δ σ.image :=
  fun _ _ m => ⟨_,imageAt σ m⟩

theorem stability : Expected.stability.{u} := by
  intro Atom Γ Δ A s t r q σ τ eq point hr hq
  have rel : Related (envOf σ) (envOf τ) := by
    intro x D m
    exact wrap (.alpha ((varPtr (envOf σ) m).trans (imageAt σ m).symm))
      (.alpha ((varPtr (envOf τ) m).trans (imageAt τ m).symm)) (point x D m)
  exact wrap (Equiv.alpha (Eq.trans hr (spec (envOf σ) s).symm))
    (Equiv.alpha (Eq.trans hq (spec (envOf τ) t).symm))
    ((stable eq (envOf σ)).trans (replaceEq t rel))

noncomputable def reps (σ : Tuple Δ Γ) : Assignment Δ Γ := fun x D m => (σ x D m).out
noncomputable def sub (σ : Tuple Δ Γ) (s : Class Γ A) : Class Δ A :=
  cls (inst (envOf (reps σ)) s.out)

theorem outCls (s : Tm Γ A) : Equiv (cls s).out s :=
  Quotient.exact (Quotient.out_eq (cls s))

theorem compute (σ : Assignment Δ Γ) {s : Tm Γ A} {t : Tm Δ A}
    (b : Substitutes σ s t) : sub (tuple σ) (cls s) = cls t := by
  apply Quotient.sound
  exact stability _ σ (outCls s) (fun x D m => outCls (σ x D m))
    (spec (envOf (reps (tuple σ))) (cls s).out) b

theorem tupleReps (σ : Tuple Δ Γ) : tuple (reps σ) = σ := by
  funext x D m
  exact Quotient.out_eq _

theorem eval (σ : Tuple Δ Γ) (s : Tm Γ A) :
    sub σ (cls s) = cls (inst (envOf (reps σ)) s) := by
  simpa only [tupleReps] using compute (reps σ) (s := s)
    (t := inst (envOf (reps σ)) s) (spec _ _)

theorem lookupClass (σ : Tuple Δ Γ) (x : Nat) (D : Ty Atom) (m : (x,D) ∈ Γ.entries) :
    sub σ (cls (.var x m)) = σ x D m := by
  have a := compute (reps σ) (s := .var x m) (t := reps σ x D m) (imageAt (reps σ) m)
  rw [tupleReps] at a
  exact a.trans (Quotient.out_eq _)

theorem identity (s : Class Γ A) : sub (vars Γ) s = s := by
  induction s using Quotient.inductionOn with
  | _ t =>
    let σ : Assignment Γ Γ := fun x _ m => .var x m
    apply compute σ (s := t) (t := t)
    change ptr t = (ptr t).graft σ.image
    conv => lhs; rw [← Ptr.graft_free (ptr t)]
    apply Ptr.graft_congr
    intro v b
    obtain ⟨D,m⟩ := support t b
    exact imageAt σ m

theorem assoc (σ : Tuple Δ Γ) (τ : Tuple Θ Δ) (s : Class Γ A) :
    sub τ (sub σ s) = sub (fun x D m => sub τ (σ x D m)) s := by
  induction s using Quotient.inductionOn with
  | _ t =>
    let e := envOf (reps σ)
    let d := envOf (reps τ)
    let ρ : Assignment Θ Γ := fun x D m => inst d (reps σ x D m)
    have eq : (fun x D m => sub τ (σ x D m)) = tuple ρ := by
      funext x D m
      exact congrArg (sub τ) (Quotient.out_eq (σ x D m)).symm |>.trans (eval τ (reps σ x D m))
    change sub τ (sub σ (cls t)) = sub _ (cls t)
    rw [eq, eval σ, eval τ]
    symm
    apply compute ρ
    change ptr (inst d (inst e t)) = (ptr t).graft ρ.image
    rw [spec, spec, Ptr.graft_graft]
    apply Ptr.graft_congr
    intro v b
    obtain ⟨D,m⟩ := support t b
    rcases v with ⟨⟨⟩,x⟩
    exact (congrArg (fun p => Ptr.graft (reps τ).image p) (imageAt (reps σ) m).symm).trans
      ((spec d (reps σ x D m)).symm.trans (imageAt ρ m))

noncomputable def action (Atom : Type u) : Action Atom where
  sub := sub
  compute := compute
  lookup := lookupClass
  identity := identity
  assoc := assoc

theorem classes : Expected.classes.{u} := fun Atom => ⟨action Atom⟩

end PC2D1.FND04.Evidence.Equations
