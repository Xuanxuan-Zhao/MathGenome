import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SynCCC
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Equations
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ChosenCCC

namespace PC2D1.FND04.SynCCC
open Evidence Evidence.Equations
open Binding (Ptr)
universe u
noncomputable section
variable {Atom : Type u} {X A B C : Ty Atom} {Γ Δ : Ctx Atom}

theorem singleAt (s : Class Γ X) : single s 0 X List.mem_cons_self = s := rfl

theorem singleExt {σ τ : Tuple Γ (input X)}
    (h : σ 0 X List.mem_cons_self = τ 0 X List.mem_cons_self) : σ = τ := by
  funext x D m
  have e : (x,D) = (0,X) := List.mem_singleton.mp m
  cases e
  exact h

theorem subZ (s : Class Γ X) : sub (single s) (cls (z X)) = s :=
  (lookupClass (single s) 0 X List.mem_cons_self).trans (singleAt s)

theorem subId (s : Hom X A) : sub (single (cls (z X))) s = s := by
  rw [show single (cls (z X)) = vars (input X) from singleExt rfl, identity]

theorem subComp (σ : Tuple Δ Γ) (s : Class Γ X) (t : Hom X A) :
    sub σ (sub (single s) t) = sub (single (sub σ s)) t := by
  rw [assoc]
  exact congrArg (fun ρ => sub ρ t) (singleExt rfl)

def proj₁ (s : Class Γ (.prod A B)) : Class Γ A :=
  Quotient.liftOn s (fun t => cls (.fst t)) (fun _ _ a => Quotient.sound (Evidence.Equiv.fst a))
def proj₂ (s : Class Γ (.prod A B)) : Class Γ B :=
  Quotient.liftOn s (fun t => cls (.snd t)) (fun _ _ a => Quotient.sound (Evidence.Equiv.snd a))
def applyTerm (f : Class Γ (.arr A B)) (a : Class Γ A) : Class Γ B :=
  Quotient.liftOn₂ f a (fun g t => cls (.app g t))
    (fun _ _ _ _ h k => Quotient.sound (Evidence.Equiv.app h k))

theorem subP (s : Class Γ (.prod A B)) : sub (single s) (p A B) = proj₁ s := by
  unfold p
  rw [eval]
  refine Eq.trans (b := proj₁ (cls (inst (envOf (reps (single s))) (z _))))
    (Quotient.sound (fstE _ _)) ?_
  rw [← eval, subZ]

theorem subQ (s : Class Γ (.prod A B)) : sub (single s) (q A B) = proj₂ s := by
  unfold q
  rw [eval]
  refine Eq.trans (b := proj₂ (cls (inst (envOf (reps (single s))) (z _))))
    (Quotient.sound (sndE _ _)) ?_
  rw [← eval, subZ]

theorem pairP (s : Class Γ A) (t : Class Γ B) : proj₁ (pair s t) = s := by
  refine Quotient.inductionOn₂ s t fun a b => ?_
  exact Quotient.sound (Evidence.Equiv.beta (.fstPair a b))

theorem pairQ (s : Class Γ A) (t : Class Γ B) : proj₂ (pair s t) = t := by
  refine Quotient.inductionOn₂ s t fun a b => ?_
  exact Quotient.sound (Evidence.Equiv.beta (.sndPair a b))

theorem pairEta (s : Class Γ (.prod A B)) : pair (proj₁ s) (proj₂ s) = s := by
  refine Quotient.inductionOn s fun a => ?_
  exact Quotient.sound (Evidence.Equiv.prodEta a)

theorem subApp (σ : Tuple Δ Γ) (f : Class Γ (.arr A B)) (a : Class Γ A) :
    sub σ (applyTerm f a) = applyTerm (sub σ f) (sub σ a) := by
  refine Quotient.inductionOn₂ f a fun g t => ?_
  change sub σ (cls (.app g t)) = applyTerm (sub σ (cls g)) (sub σ (cls t))
  rw [eval, eval, eval]
  exact Quotient.sound (appE _ _ _)

theorem subPair (σ : Tuple Δ Γ) (s : Class Γ A) (t : Class Γ B) :
    sub σ (pair s t) = pair (sub σ s) (sub σ t) := by
  refine Quotient.inductionOn₂ s t fun a b => ?_
  change sub σ (cls (.pair a b)) = pair (sub σ (cls a)) (sub σ (cls b))
  rw [eval, eval, eval]
  exact Quotient.sound (pairE _ _ _)

theorem subEv (f : Class Γ (.arr A B)) (a : Class Γ A) :
    sub (single (pair f a)) (ev A B) = applyTerm f a := by
  change sub _ (applyTerm (p _ _) (q _ _)) = _
  rw [subApp, subP, subQ, pairP, pairQ]

theorem un (g : Hom X (.arr A B)) : uncurry (action Atom) g =
    applyTerm (sub (single (p X A)) g) (q X A) := subEv _ _

/-- Evaluate a tuple specified by its pointer images. -/
def asTuple {f : Images Atom} (e : Env Γ Δ f) : Tuple Δ Γ :=
  fun x _ m => cls (inst e (.var x m))

theorem subEnv {f : Images Atom} (e : Env Γ Δ f) (t : Tm Γ B) :
    sub (asTuple e) (cls t) = cls (inst e t) := by
  let σ : Assignment Δ Γ := fun x _ m => inst e (.var x m)
  apply compute σ
  change ptr (inst e t) = (ptr t).graft σ.image
  rw [spec]
  apply Ptr.graft_congr
  intro v b
  obtain ⟨D,m⟩ := support t b
  exact (varPtr e m).symm.trans (imageAt σ m)

theorem singleEnv {f : Images Atom} (e : Env (input X) Δ f)
    (s : Tm Δ X) (h : ptr s = f ((),0)) (t : Tm (input X) B) :
    sub (single (cls s)) (cls t) = cls (inst e t) := by
  have a : single (cls s) = asTuple e := by
    apply singleExt
    rw [singleAt]
    exact Quotient.sound (Evidence.Equiv.alpha (h.trans (varPtr e List.mem_cons_self).symm))
  rw [a, subEnv]

def xVar (X A : Ty Atom) : Tm (body X A) X :=
  .var 0 (List.mem_cons_of_mem _ List.mem_cons_self)
def yVar (X A : Ty Atom) : Tm (body X A) A := .var 1 List.mem_cons_self

theorem etaArr (g : Hom X (.arr A B)) :
    curry (action Atom) (uncurry (action Atom) g) = g := by
  rw [un]
  change lam (sub (single (xy X A)) (applyTerm _ _)) = g
  rw [subApp, subComp, subP, subQ]
  change lam (applyTerm (sub (single (proj₁ (pair (cls (xVar X A)) (cls (yVar X A))))) g)
    (proj₂ (pair (cls (xVar X A)) (cls (yVar X A))))) = g
  rw [pairP, pairQ]
  refine Quotient.inductionOn g fun t => ?_
  change lam (applyTerm (sub _ (cls t)) _) = cls t
  rw [singleEnv (wk (fresh X) A) (xVar X A) rfl]
  exact Quotient.sound (Evidence.Equiv.arrEta t 1 (fresh X) (inst (wk (fresh X) A) t)
    ((spec _ _).trans (Ptr.graft_free _)) (absent t (fresh X)))

def splitImages (X A : Ty Atom) : Images Atom :=
  fun v => if v.2 = 1 then ptr (.snd (z (.prod X A))) else ptr (.fst (z (.prod X A)))

theorem splitEnv (X A : Ty Atom) :
    Env (body X A) (input (.prod X A)) (splitImages X A) := by
  intro x D m
  rcases List.mem_cons.mp m with a|a
  · cases a
    exact ⟨.snd (z _), rfl⟩
  have b : (x,D) = (0,X) := List.mem_singleton.mp a
  cases b
  exact ⟨.fst (z _), rfl⟩

theorem firstEnv (X A : Ty Atom) :
    Env (input X) (input (.prod X A)) (fun _ => ptr (.fst (z (.prod X A)))) := by
  intro x D m
  have a : (x,D) = (0,X) := List.mem_singleton.mp m
  cases a
  exact ⟨.fst (z _), rfl⟩

theorem betaBody (s : Class (body X A) B) :
    applyTerm (sub (single (p X A)) (lam s)) (q X A) = sub (asTuple (splitEnv X A)) s := by
  refine Quotient.inductionOn s fun t => ?_
  change applyTerm (sub _ (cls (.lam 1 A (fresh X) t))) _ = sub _ (cls t)
  rw [subEnv, p, singleEnv (firstEnv X A) _ rfl]
  apply Quotient.sound
  refine Evidence.Equiv.trans (.app (lamE (firstEnv X A) (fresh (.prod X A)) t)
    (reflE (.snd (z (.prod X A))))) (.beta (.applyLam ?_))
  unfold Instantiates
  change ptr (inst _ _) = (ptr (inst _ _)).graft _
  rw [spec, spec, Ptr.graft_graft]
  apply Ptr.graft_congr
  intro v _
  by_cases h : v.2 = 1
  · simp [splitImages, up, h, Ptr.graft]
  · simp only [splitImages, up, h, if_false]
    rfl

theorem splitXY (X A : Ty Atom) :
    sub (asTuple (splitEnv X A)) (xy X A) = cls (z (.prod X A)) := by
  let e := splitEnv X A
  have first : sub (asTuple e) (cls (xVar X A)) = p X A := by
    rw [subEnv]
    exact Quotient.sound (Evidence.Equiv.alpha (varPtr e
      (show (0,X) ∈ (body X A).entries from List.mem_cons_of_mem _ List.mem_cons_self)))
  have second : sub (asTuple e) (cls (yVar X A)) = q X A := by
    rw [subEnv]
    exact Quotient.sound (Evidence.Equiv.alpha (varPtr e
      (show (1,A) ∈ (body X A).entries from List.mem_cons_self)))
  change sub (asTuple e) (pair (cls (xVar X A)) (cls (yVar X A))) = _
  rw [subPair, first, second]
  exact pairEta (cls (z (.prod X A)))

theorem betaArr (k : Hom (.prod X A) B) :
    uncurry (action Atom) (curry (action Atom) k) = k := by
  rw [un]
  change applyTerm (sub _ (lam (sub (single (xy X A)) k))) _ = k
  rw [betaBody, subComp, splitXY, subId]

theorem laws (Atom : Type u) : Laws (action Atom) where
  left := subId
  right := subZ
  assoc f g h := (subComp (single f) g h).symm
  terminal f := Quotient.inductionOn f fun t => Quotient.sound (Evidence.Equiv.unit t)
  fst f g := (subP (pair f g)).trans (pairP f g)
  snd f g := (subQ (pair f g)).trans (pairQ f g)
  eta f := by
    change pair (sub (single f) (p _ _)) (sub (single f) (q _ _)) = f
    rw [subP, subQ, pairEta]
  betaArr := betaArr
  etaArr := etaArr

theorem existsLaws : Expected.existsLaws.{u} := fun Atom => ⟨action Atom, laws Atom⟩

abbrev synCategory (Atom : Type u) := category (action Atom) (laws Atom)
abbrev synCCC (Atom : Type u) := chosen (action Atom) (laws Atom)
end
end PC2D1.FND04.SynCCC
