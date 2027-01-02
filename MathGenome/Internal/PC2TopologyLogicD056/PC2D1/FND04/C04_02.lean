import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C04_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C04_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.GenT

namespace PC2D1.FND04.TheoryT.C04_02
open Judgment Expr Syntax LiftT C04_01
open Classical (choice)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem generation : Expected.generation := TheoryT.generation

variable {Γ Δ : Ctx} {A A' B B' t u C D : Expr}
abbrev Ty (Γ : Ctx) (A B : Expr) := Preserved Γ A B none
abbrev Tm (Γ : Ctx) (t u A : Expr) := Preserved Γ t u (some A)

theorem same {c} (p : T (has Γ t c)) : Preserved Γ t t c :=
  ⟨p,p,⟨.reflexive (choice p)⟩⟩

theorem castTm (a : Ty Γ A B) (p : T (tm Γ t A)) : T (tm Γ t B) :=
  ⟨.convert (choice p) (choice a.2.2)⟩

theorem move (a : Ty Γ A B) (Ξ : Ctx) {c} (p : T (has (Ξ ++ A :: Γ) t c)) :
    T (has (Ξ ++ B :: Γ) t c) := by
  have h := (changeCtx (choice a.2.2) Ξ).has p
  cases c <;> simpa only [varSub,Option.map] using h

theorem liftRel {σ c} (r : Transport Γ Δ σ) (p : Preserved Γ t u c) :
    Preserved Δ (subst σ t) (subst σ u) (c.map (subst σ)) :=
  ⟨r.has p.1,r.has p.2.1,r.equal p.2.2⟩

theorem wk (w : T (ty Γ C)) (a : Ty Γ A B) : Ty (C :: Γ) (up 1 A) (up 1 B) := by
  have h := liftRel (weaken (validity (choice w)) w []) a
  change Ty (C :: Γ) (subst (fun i => var (i+1)) A) (subst (fun i => var (i+1)) B) at h
  rwa [shiftVar,shiftVar] at h

theorem wkM (w : T (ty Γ C)) (a : Tm Γ t u A) :
    Tm (C :: Γ) (up 1 t) (up 1 u) (up 1 A) := by
  have h := liftRel (weaken (validity (choice w)) w []) a
  change Tm (C :: Γ) (subst (fun i => var (i+1)) t) (subst (fun i => var (i+1)) u)
    (subst (fun i => var (i+1)) A) at h
  rwa [shiftVar,shiftVar,shiftVar] at h

theorem shiftUnder (n : Nat) (e : Expr) :
    subst (lifts n (fun i => var (i+1))) e = under n 1 e := by
  have h : lifts n (fun i => var (i+1)) = fun i => var (Nat.repeat liftRen n (· + 1) i) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [more,ih,Nat.repeat]; funext i; cases i <;> rfl
  rw [h, ← varSub e] -- normalize via renaming
  unfold under
  rw [rs,varSub]
  rfl

theorem wkB (w : T (ty Γ C)) (b : Ty (A :: Γ) B B') :
    Ty (up 1 A :: C :: Γ) (under 1 1 B) (under 1 1 B') := by
  have h := liftRel (weaken (validity (choice w)) w [A]) b
  simp only [telescope,List.cons_append,List.nil_append,List.length_nil,
    List.length_cons,shiftUnder,Option.map] at h
  exact h

theorem vz (a : T (ty Γ A)) : Tm (A :: Γ) (var 0) (var 0) (up 1 A) :=
  same ⟨.lookup (choice (extendValid (validity (choice a)) a)) (i := 0) rfl⟩

theorem addMor {k s} (m : Mor Γ Δ (env k s)) (h : T (tm Δ t (subst (env k s) A))) :
    Mor (A :: Γ) Δ (env k (t :: s)) := by
  refine ⟨m.1,?_⟩
  intro i X e
  cases i with
  | zero =>
    simp at e
    subst X
    rw [show 0+1 = 1 from rfl,envUp]
    exact h
  | succ i =>
    rw [upMore (i+1),envUp]
    exact m.2 (i := i) (A := X) e

theorem addPar {k s r} (m : Parallel Γ Δ (env k s) (env k r))
    (h : Tm Δ t u (subst (env k s) A)) (q : T (tm Δ u (subst (env k r) A))) :
    Parallel (A :: Γ) Δ (env k (t :: s)) (env k (u :: r)) := by
  refine ⟨addMor m.left h.1,addMor m.right q,?_⟩
  intro i X e
  cases i with
  | zero =>
    simp at e
    subst X
    rw [show 0+1 = 1 from rfl,envUp]
    exact h.2.2
  | succ i =>
    rw [upMore (i+1),envUp]
    exact m.comp (i := i) (A := X) e

theorem tailPar (Ξ : Ctx) (v : T (valid (Ξ ++ Γ))) :
    Parallel Γ (Ξ ++ Γ) (env Ξ.length []) (env Ξ.length []) := by
  have m : Mor Γ (Ξ ++ Γ) (env Ξ.length []) := by
    refine ⟨v,?_⟩
    intro i X h
    rw [envNil]
    have e : up Ξ.length (up (i+1) X) = up (Ξ.length+i+1) X := by
      unfold up
      rw [rr]
      congr 1
      funext j
      omega
    rw [e, env,Nat.add_comm i]
    exact ⟨.lookup (choice v) (by simp [List.getElem?_append_right,h])⟩
  exact ⟨m,m,fun h => ⟨.reflexive (choice (m.2 h))⟩⟩

theorem applyPar {σ τ} (m : Parallel Γ Δ σ τ) (b : Ty Γ B B') :
    Ty Δ (subst σ B) (subst τ B') :=
  ⟨(transport morClosed (.root m.left)).has b.1,
   (transport morClosed (.root m.right)).has b.2.1,
   ⟨.transitive (choice ((transport morClosed (.root m.left)).equal b.2.2))
     (choice (compareDeriv (choice b.2.1) (.root m)))⟩⟩

theorem plug (Ξ : Ctx) (b : Ty (A :: Γ) B B') (x : Tm (Ξ ++ Γ) t u (up Ξ.length A)) :
    Ty (Ξ ++ Γ) (subst (env Ξ.length [t]) B) (subst (env Ξ.length [u]) B') := by
  rw [← envNil] at x
  exact applyPar (addPar (tailPar Ξ (validity (choice x.1))) x x.2.1) b

theorem firstPar (x : Tm Γ t u A) : Parallel (A :: Γ) Γ (env 0 [t]) (env 0 [u]) := by
  have h : Tm Γ t u (subst (env 0 []) A) := by rwa [envNil,upZero]
  exact addPar (tailPar [] (validity (choice x.1))) h h.2.1

theorem sub (b : Ty (A :: Γ) B B') (x : Tm Γ t u A) : Ty Γ (inst B [t]) (inst B' [u]) :=
  applyPar (firstPar x) b

theorem build {h xs ys t u c e} (f : Form h xs t c) (g : Form h ys u e)
    (v : T (valid Γ)) (len : xs.length = ys.length)
    (p : ∀ i : Fin xs.length, T (Arg.check Γ xs[i]))
    (q : ∀ i : Fin ys.length, T (Arg.check Γ ys[i]))
    (z : ∀ i : Fin (List.zipWith (Arg.compare Γ) xs ys).length,
      T (List.zipWith (Arg.compare Γ) xs ys)[i])
    (back : T (has Γ u e) → T (has Γ u c)) : Preserved Γ t u c :=
  ⟨⟨mk f (choice v) (fun i => choice (p i))⟩,
    back ⟨mk g (choice v) (fun i => choice (q i))⟩,
    ⟨.congr trivial f g len (choice v) (fun i => choice (p i))
      (fun i => choice (q i)) (fun i => choice (z i))⟩⟩

theorem backTm (a : Ty Γ A B) (p : T (tm Γ t B)) : T (tm Γ t A) :=
  ⟨.convert (choice p) (.symmetric (choice a.2.2))⟩

theorem relpi {A B A' B' : Expr} (validG : T (valid Γ))
    (hA : Preserved Γ A A' (none))
    (hB : Preserved (A :: Γ) B B' (none))
    : Preserved Γ (pi A B) (pi A' B') (none) := by
  exact build (.pi A B) (.pi A' B') validG rfl
    (Fin.cases hA.1 (Fin.cases hB.1 (fun i => Fin.elim0 i)))
    (Fin.cases hA.2.1 (Fin.cases (move (hA) [] hB.2.1) (fun i => Fin.elim0 i)))
    (Fin.cases hA.2.2 (Fin.cases hB.2.2 (fun i => Fin.elim0 i)))
    id

theorem relsigma {A B A' B' : Expr} (validG : T (valid Γ))
    (hA : Preserved Γ A A' (none))
    (hB : Preserved (A :: Γ) B B' (none))
    : Preserved Γ (sigma A B) (sigma A' B') (none) := by
  exact build (.sigma A B) (.sigma A' B') validG rfl
    (Fin.cases hA.1 (Fin.cases hB.1 (fun i => Fin.elim0 i)))
    (Fin.cases hA.2.1 (Fin.cases (move (hA) [] hB.2.1) (fun i => Fin.elim0 i)))
    (Fin.cases hA.2.2 (Fin.cases hB.2.2 (fun i => Fin.elim0 i)))
    id

theorem reltree {A B A' B' : Expr} (validG : T (valid Γ))
    (hA : Preserved Γ A A' (none))
    (hB : Preserved (A :: Γ) B B' (none))
    : Preserved Γ (tree A B) (tree A' B') (none) := by
  exact build (.tree A B) (.tree A' B') validG rfl
    (Fin.cases hA.1 (Fin.cases hB.1 (fun i => Fin.elim0 i)))
    (Fin.cases hA.2.1 (Fin.cases (move (hA) [] hB.2.1) (fun i => Fin.elim0 i)))
    (Fin.cases hA.2.2 (Fin.cases hB.2.2 (fun i => Fin.elim0 i)))
    id

theorem relplus {A B A' B' : Expr} (validG : T (valid Γ))
    (hA : Preserved Γ A A' (none))
    (hB : Preserved Γ B B' (none))
    : Preserved Γ (plus A B) (plus A' B') (none) := by
  exact build (.plus A B) (.plus A' B') validG rfl
    (Fin.cases hA.1 (Fin.cases hB.1 (fun i => Fin.elim0 i)))
    (Fin.cases hA.2.1 (Fin.cases hB.2.1 (fun i => Fin.elim0 i)))
    (Fin.cases hA.2.2 (Fin.cases hB.2.2 (fun i => Fin.elim0 i)))
    id

theorem relvoid (validG : T (valid Γ))
    : Preserved Γ (void) (void) (none) := by
  exact build (.void) (.void) validG rfl
    (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
    id

theorem relunit (validG : T (valid Γ))
    : Preserved Γ (unit) (unit) (none) := by
  exact build (.unit) (.unit) validG rfl
    (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
    id

theorem relnat (validG : T (valid Γ))
    : Preserved Γ (nat) (nat) (none) := by
  exact build (.nat) (.nat) validG rfl
    (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
    id

theorem reluniv (validG : T (valid Γ))
    : Preserved Γ (univ) (univ) (none) := by
  exact build (.univ) (.univ) validG rfl
    (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
    id

theorem relstar (validG : T (valid Γ))
    : Preserved Γ (star) (star) (some (unit)) := by
  exact build (.star) (.star) validG rfl
    (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
    id

theorem relzero (validG : T (valid Γ))
    : Preserved Γ (zero) (zero) (some (nat)) := by
  exact build (.zero) (.zero) validG rfl
    (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
    id

theorem relsucc {n n' : Expr} (validG : T (valid Γ))
    (hn : Preserved Γ n n' (some (nat)))
    : Preserved Γ (succ n) (succ n') (some (nat)) := by
  exact build (.succ n) (.succ n') validG rfl
    (Fin.cases hn.1 (fun i => Fin.elim0 i))
    (Fin.cases hn.2.1 (fun i => Fin.elim0 i))
    (Fin.cases hn.2.2 (fun i => Fin.elim0 i))
    id

theorem relcVoid (validG : T (valid Γ))
    : Preserved Γ (cVoid) (cVoid) (some (univ)) := by
  exact build (.cVoid) (.cVoid) validG rfl
    (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
    id

theorem relcUnit (validG : T (valid Γ))
    : Preserved Γ (cUnit) (cUnit) (some (univ)) := by
  exact build (.cUnit) (.cUnit) validG rfl
    (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
    id

theorem relcNat (validG : T (valid Γ))
    : Preserved Γ (cNat) (cNat) (some (univ)) := by
  exact build (.cNat) (.cNat) validG rfl
    (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
    id

theorem relel {a a' : Expr} (validG : T (valid Γ))
    (ha : Preserved Γ a a' (some (univ)))
    : Preserved Γ (el a) (el a') (none) := by
  exact build (.el a) (.el a') validG rfl
    (Fin.cases ha.1 (fun i => Fin.elim0 i))
    (Fin.cases ha.2.1 (fun i => Fin.elim0 i))
    (Fin.cases ha.2.2 (fun i => Fin.elim0 i))
    id

theorem relcPlus {a b a' b' : Expr} (validG : T (valid Γ))
    (ha : Preserved Γ a a' (some (univ)))
    (hb : Preserved Γ b b' (some (univ)))
    : Preserved Γ (cPlus a b) (cPlus a' b') (some (univ)) := by
  exact build (.cPlus a b) (.cPlus a' b') validG rfl
    (Fin.cases ha.1 (Fin.cases hb.1 (fun i => Fin.elim0 i)))
    (Fin.cases ha.2.1 (Fin.cases hb.2.1 (fun i => Fin.elim0 i)))
    (Fin.cases ha.2.2 (Fin.cases hb.2.2 (fun i => Fin.elim0 i)))
    id

theorem relcPi {a b a' b' : Expr} (validG : T (valid Γ))
    (ha : Preserved Γ a a' (some (univ)))
    (hb : Preserved (el a :: Γ) b b' (some (univ)))
    : Preserved Γ (cPi a b) (cPi a' b') (some (univ)) := by
  exact build (.cPi a b) (.cPi a' b') validG rfl
    (Fin.cases ha.1 (Fin.cases hb.1 (fun i => Fin.elim0 i)))
    (Fin.cases ha.2.1 (Fin.cases (move (relel validG ha) [] hb.2.1) (fun i => Fin.elim0 i)))
    (Fin.cases ha.2.2 (Fin.cases hb.2.2 (fun i => Fin.elim0 i)))
    id

theorem relcTree {a b a' b' : Expr} (validG : T (valid Γ))
    (ha : Preserved Γ a a' (some (univ)))
    (hb : Preserved (el a :: Γ) b b' (some (univ)))
    : Preserved Γ (cTree a b) (cTree a' b') (some (univ)) := by
  exact build (.cTree a b) (.cTree a' b') validG rfl
    (Fin.cases ha.1 (Fin.cases hb.1 (fun i => Fin.elim0 i)))
    (Fin.cases ha.2.1 (Fin.cases (move (relel validG ha) [] hb.2.1) (fun i => Fin.elim0 i)))
    (Fin.cases ha.2.2 (Fin.cases hb.2.2 (fun i => Fin.elim0 i)))
    id

theorem relcSigma {a b a' b' : Expr} (validG : T (valid Γ))
    (ha : Preserved Γ a a' (some (univ)))
    (hb : Preserved (el a :: Γ) b b' (some (univ)))
    : Preserved Γ (cSigma a b) (cSigma a' b') (some (univ)) := by
  exact build (.cSigma a b) (.cSigma a' b') validG rfl
    (Fin.cases ha.1 (Fin.cases hb.1 (fun i => Fin.elim0 i)))
    (Fin.cases ha.2.1 (Fin.cases (move (relel validG ha) [] hb.2.1) (fun i => Fin.elim0 i)))
    (Fin.cases ha.2.2 (Fin.cases hb.2.2 (fun i => Fin.elim0 i)))
    id

theorem relcId {a u v a' u' v' : Expr} (validG : T (valid Γ))
    (ha : Preserved Γ a a' (some (univ)))
    (hu : Preserved Γ u u' (some (el a)))
    (hv : Preserved Γ v v' (some (el a)))
    : Preserved Γ (cId a u v) (cId a' u' v') (some (univ)) := by
  exact build (.cId a u v) (.cId a' u' v') validG rfl
    (Fin.cases ha.1 (Fin.cases hu.1 (Fin.cases hv.1 (fun i => Fin.elim0 i))))
    (Fin.cases ha.2.1 (Fin.cases (castTm (relel validG ha) hu.2.1) (Fin.cases (castTm (relel validG ha) hv.2.1) (fun i => Fin.elim0 i))))
    (Fin.cases ha.2.2 (Fin.cases hu.2.2 (Fin.cases hv.2.2 (fun i => Fin.elim0 i))))
    id

theorem relident {A a b A' a' b' : Expr} (validG : T (valid Γ))
    (hA : Preserved Γ A A' (none))
    (ha : Preserved Γ a a' (some (A)))
    (hb : Preserved Γ b b' (some (A)))
    : Preserved Γ (ident A a b) (ident A' a' b') (none) := by
  exact build (.ident A a b) (.ident A' a' b') validG rfl
    (Fin.cases hA.1 (Fin.cases ha.1 (Fin.cases hb.1 (fun i => Fin.elim0 i))))
    (Fin.cases hA.2.1 (Fin.cases (castTm (hA) ha.2.1) (Fin.cases (castTm (hA) hb.2.1) (fun i => Fin.elim0 i))))
    (Fin.cases hA.2.2 (Fin.cases ha.2.2 (Fin.cases hb.2.2 (fun i => Fin.elim0 i))))
    id

theorem relrefl {A a A' a' : Expr} (validG : T (valid Γ))
    (hA : Preserved Γ A A' (none))
    (ha : Preserved Γ a a' (some (A)))
    : Preserved Γ (refl A a) (refl A' a') (some (ident A a a)) := by
  exact build (.refl A a) (.refl A' a') validG rfl
    (Fin.cases hA.1 (Fin.cases ha.1 (fun i => Fin.elim0 i)))
    (Fin.cases hA.2.1 (Fin.cases (castTm (hA) ha.2.1) (fun i => Fin.elim0 i)))
    (Fin.cases hA.2.2 (Fin.cases ha.2.2 (fun i => Fin.elim0 i)))
    (backTm (relident validG hA ha ha))

theorem rellam {A B b A' B' b' : Expr} (validG : T (valid Γ))
    (hA : Preserved Γ A A' (none))
    (hB : Preserved (A :: Γ) B B' (none))
    (hb : Preserved (A :: Γ) b b' (some (B)))
    : Preserved Γ (lam A B b) (lam A' B' b') (some (pi A B)) := by
  exact build (.lam A B b) (.lam A' B' b') validG rfl
    (Fin.cases hA.1 (Fin.cases hB.1 (Fin.cases hb.1 (fun i => Fin.elim0 i))))
    (Fin.cases hA.2.1 (Fin.cases (move (hA) [] hB.2.1) (Fin.cases (move (hA) [] (castTm (hB) hb.2.1)) (fun i => Fin.elim0 i))))
    (Fin.cases hA.2.2 (Fin.cases hB.2.2 (Fin.cases hb.2.2 (fun i => Fin.elim0 i))))
    (backTm (relpi validG hA hB))

theorem relapp {A B f a A' B' f' a' : Expr} (validG : T (valid Γ))
    (hA : Preserved Γ A A' (none))
    (hB : Preserved (A :: Γ) B B' (none))
    (hf : Preserved Γ f f' (some (pi A B)))
    (ha : Preserved Γ a a' (some (A)))
    : Preserved Γ (app A B f a) (app A' B' f' a') (some (inst B [a])) := by
  exact build (.app A B f a) (.app A' B' f' a') validG rfl
    (Fin.cases hA.1 (Fin.cases hB.1 (Fin.cases hf.1 (Fin.cases ha.1 (fun i => Fin.elim0 i)))))
    (Fin.cases hA.2.1 (Fin.cases (move (hA) [] hB.2.1) (Fin.cases (castTm (relpi validG hA hB) hf.2.1) (Fin.cases (castTm (hA) ha.2.1) (fun i => Fin.elim0 i)))))
    (Fin.cases hA.2.2 (Fin.cases hB.2.2 (Fin.cases hf.2.2 (Fin.cases ha.2.2 (fun i => Fin.elim0 i)))))
    (backTm (sub hB ha))

theorem relpair {A B a b A' B' a' b' : Expr} (validG : T (valid Γ))
    (hA : Preserved Γ A A' (none))
    (hB : Preserved (A :: Γ) B B' (none))
    (ha : Preserved Γ a a' (some (A)))
    (hb : Preserved Γ b b' (some (inst B [a])))
    : Preserved Γ (pair A B a b) (pair A' B' a' b') (some (sigma A B)) := by
  exact build (.pair A B a b) (.pair A' B' a' b') validG rfl
    (Fin.cases hA.1 (Fin.cases hB.1 (Fin.cases ha.1 (Fin.cases hb.1 (fun i => Fin.elim0 i)))))
    (Fin.cases hA.2.1 (Fin.cases (move (hA) [] hB.2.1) (Fin.cases (castTm (hA) ha.2.1) (Fin.cases (castTm (sub hB ha) hb.2.1) (fun i => Fin.elim0 i)))))
    (Fin.cases hA.2.2 (Fin.cases hB.2.2 (Fin.cases ha.2.2 (Fin.cases hb.2.2 (fun i => Fin.elim0 i)))))
    (backTm (relsigma validG hA hB))

theorem relfst {A B v A' B' v' : Expr} (validG : T (valid Γ))
    (hA : Preserved Γ A A' (none))
    (hB : Preserved (A :: Γ) B B' (none))
    (hv : Preserved Γ v v' (some (sigma A B)))
    : Preserved Γ (fst A B v) (fst A' B' v') (some (A)) := by
  exact build (.fst A B v) (.fst A' B' v') validG rfl
    (Fin.cases hA.1 (Fin.cases hB.1 (Fin.cases hv.1 (fun i => Fin.elim0 i))))
    (Fin.cases hA.2.1 (Fin.cases (move (hA) [] hB.2.1) (Fin.cases (castTm (relsigma validG hA hB) hv.2.1) (fun i => Fin.elim0 i))))
    (Fin.cases hA.2.2 (Fin.cases hB.2.2 (Fin.cases hv.2.2 (fun i => Fin.elim0 i))))
    (backTm (hA))

theorem relsnd {A B v A' B' v' : Expr} (validG : T (valid Γ))
    (hA : Preserved Γ A A' (none))
    (hB : Preserved (A :: Γ) B B' (none))
    (hv : Preserved Γ v v' (some (sigma A B)))
    : Preserved Γ (snd A B v) (snd A' B' v') (some (inst B [fst A B v])) := by
  exact build (.snd A B v) (.snd A' B' v') validG rfl
    (Fin.cases hA.1 (Fin.cases hB.1 (Fin.cases hv.1 (fun i => Fin.elim0 i))))
    (Fin.cases hA.2.1 (Fin.cases (move (hA) [] hB.2.1) (Fin.cases (castTm (relsigma validG hA hB) hv.2.1) (fun i => Fin.elim0 i))))
    (Fin.cases hA.2.2 (Fin.cases hB.2.2 (Fin.cases hv.2.2 (fun i => Fin.elim0 i))))
    (backTm (sub hB (relfst validG hA hB hv)))

theorem relleft {A B a A' B' a' : Expr} (validG : T (valid Γ))
    (hA : Preserved Γ A A' (none))
    (hB : Preserved Γ B B' (none))
    (ha : Preserved Γ a a' (some (A)))
    : Preserved Γ (left A B a) (left A' B' a') (some (plus A B)) := by
  exact build (.left A B a) (.left A' B' a') validG rfl
    (Fin.cases hA.1 (Fin.cases hB.1 (Fin.cases ha.1 (fun i => Fin.elim0 i))))
    (Fin.cases hA.2.1 (Fin.cases hB.2.1 (Fin.cases (castTm (hA) ha.2.1) (fun i => Fin.elim0 i))))
    (Fin.cases hA.2.2 (Fin.cases hB.2.2 (Fin.cases ha.2.2 (fun i => Fin.elim0 i))))
    (backTm (relplus validG hA hB))

theorem relright {A B b A' B' b' : Expr} (validG : T (valid Γ))
    (hA : Preserved Γ A A' (none))
    (hB : Preserved Γ B B' (none))
    (hb : Preserved Γ b b' (some (B)))
    : Preserved Γ (right A B b) (right A' B' b') (some (plus A B)) := by
  exact build (.right A B b) (.right A' B' b') validG rfl
    (Fin.cases hA.1 (Fin.cases hB.1 (Fin.cases hb.1 (fun i => Fin.elim0 i))))
    (Fin.cases hA.2.1 (Fin.cases hB.2.1 (Fin.cases (castTm (hB) hb.2.1) (fun i => Fin.elim0 i))))
    (Fin.cases hA.2.2 (Fin.cases hB.2.2 (Fin.cases hb.2.2 (fun i => Fin.elim0 i))))
    (backTm (relplus validG hA hB))

theorem relabort {D t D' t' : Expr} (validG : T (valid Γ))
    (hD : Preserved (void :: Γ) D D' (none))
    (ht : Preserved Γ t t' (some (void)))
    : Preserved Γ (abort D t) (abort D' t') (some (inst D [t])) := by
  exact build (.abort D t) (.abort D' t') validG rfl
    (Fin.cases hD.1 (Fin.cases ht.1 (fun i => Fin.elim0 i)))
    (Fin.cases hD.2.1 (Fin.cases ht.2.1 (fun i => Fin.elim0 i)))
    (Fin.cases hD.2.2 (Fin.cases ht.2.2 (fun i => Fin.elim0 i)))
    (backTm (sub hD ht))

theorem relunitRec {D d t D' d' t' : Expr} (validG : T (valid Γ))
    (hD : Preserved (unit :: Γ) D D' (none))
    (hd : Preserved Γ d d' (some (inst D [star])))
    (ht : Preserved Γ t t' (some (unit)))
    : Preserved Γ (unitRec D d t) (unitRec D' d' t') (some (inst D [t])) := by
  exact build (.unitRec D d t) (.unitRec D' d' t') validG rfl
    (Fin.cases hD.1 (Fin.cases hd.1 (Fin.cases ht.1 (fun i => Fin.elim0 i))))
    (Fin.cases hD.2.1 (Fin.cases (castTm (sub hD (relstar validG)) hd.2.1) (Fin.cases ht.2.1 (fun i => Fin.elim0 i))))
    (Fin.cases hD.2.2 (Fin.cases hd.2.2 (Fin.cases ht.2.2 (fun i => Fin.elim0 i))))
    (backTm (sub hD ht))

theorem relsup {A B a f A' B' a' f' : Expr} (validG : T (valid Γ))
    (hA : Preserved Γ A A' (none))
    (hB : Preserved (A :: Γ) B B' (none))
    (ha : Preserved Γ a a' (some (A)))
    (hf : Preserved Γ f f' (some (arr (inst B [a]) (tree A B))))
    : Preserved Γ (sup A B a f) (sup A' B' a' f') (some (tree A B)) := by
  exact build (.sup A B a f) (.sup A' B' a' f') validG rfl
    (Fin.cases hA.1 (Fin.cases hB.1 (Fin.cases ha.1 (Fin.cases hf.1 (fun i => Fin.elim0 i)))))
    (Fin.cases hA.2.1 (Fin.cases (move (hA) [] hB.2.1) (Fin.cases (castTm (hA) ha.2.1) (Fin.cases (castTm (relpi validG (sub hB ha) (wk (sub hB ha).1 (reltree validG hA hB))) hf.2.1) (fun i => Fin.elim0 i)))))
    (Fin.cases hA.2.2 (Fin.cases hB.2.2 (Fin.cases ha.2.2 (Fin.cases hf.2.2 (fun i => Fin.elim0 i)))))
    (backTm (reltree validG hA hB))

theorem jSub {a b b' q q' D D'} (v : T (valid Γ)) (hA : T (ty Γ A))
    (ha : T (tm Γ a A))
    (hd : Ty (ident (up 1 A) (up 1 a) (var 0) :: A :: Γ) D D')
    (hb : Tm Γ b b' A) (hq : Tm Γ q q' (ident A a b)) :
    Ty Γ (inst D [q,b]) (inst D' [q',b']) := by
  apply applyPar _ hd
  apply addPar (firstPar hb)
  · simp only [ident,subst,envUp,envNil,upZero]
    exact hq
  · simp only [ident,subst,envUp,envNil,upZero]
    exact castTm (relident v (same hA) (same ha) hb) hq.2.1


theorem relbased {A a D d b q A' a' D' d' b' q' : Expr} (validG : T (valid Γ))
    (hA : Preserved Γ A A' (none))
    (ha : Preserved Γ a a' (some (A)))
    (hD : Preserved (ident (up 1 A) (up 1 a) (var 0) :: A :: Γ) D D' (none))
    (hd : Preserved Γ d d' (some (inst D [refl A a, a])))
    (hb : Preserved Γ b b' (some (A)))
    (hq : Preserved Γ q q' (some (ident A a b)))
    : Preserved Γ (based A a D d b q) (based A' a' D' d' b' q') (some (inst D [q, b])) := by
  have hp := relident (extendValid validG hA.1) (wk hA.1 hA) (wkM hA.1 ha) (vz hA.1)
  exact build (.based A a D d b q) (.based A' a' D' d' b' q') validG rfl
    (Fin.cases hA.1 (Fin.cases ha.1 (Fin.cases hD.1 (Fin.cases hd.1 (Fin.cases hb.1 (Fin.cases hq.1 (fun i => Fin.elim0 i)))))))
    (Fin.cases hA.2.1 (Fin.cases (castTm (hA) ha.2.1) (Fin.cases (move (hA) [ident (up 1 A') (up 1 a') (var 0)] (move (hp) [] hD.2.1)) (Fin.cases (castTm (jSub validG hA.1 ha.1 hD ha (relrefl validG hA ha)) hd.2.1) (Fin.cases (castTm (hA) hb.2.1) (Fin.cases (castTm (relident validG hA ha hb) hq.2.1) (fun i => Fin.elim0 i)))))))
    (Fin.cases hA.2.2 (Fin.cases ha.2.2 (Fin.cases hD.2.2 (Fin.cases hd.2.2 (Fin.cases hb.2.2 (Fin.cases hq.2.2 (fun i => Fin.elim0 i)))))))
    (backTm (jSub validG hA.1 ha.1 hD hb hq))

theorem relcases {A B D l r t A' B' D' l' r' t' : Expr} (validG : T (valid Γ))
    (hA : Preserved Γ A A' (none))
    (hB : Preserved Γ B B' (none))
    (hD : Preserved (plus A B :: Γ) D D' (none))
    (hl : Preserved (A :: Γ) l l' (some (atNew 1 D (left (up 1 A) (up 1 B) (var 0)))))
    (hr : Preserved (B :: Γ) r r' (some (atNew 1 D (right (up 1 A) (up 1 B) (var 0)))))
    (ht : Preserved Γ t t' (some (plus A B)))
    : Preserved Γ (cases A B D l r t) (cases A' B' D' l' r' t') (some (inst D [t])) := by
  have il := relleft (extendValid validG hA.1) (wk hA.1 hA) (wk hA.1 hB) (vz hA.1)
  have ir := relright (extendValid validG hB.1) (wk hB.1 hA) (wk hB.1 hB) (vz hB.1)
  exact build (.cases A B D l r t) (.cases A' B' D' l' r' t') validG rfl
    (Fin.cases hA.1 (Fin.cases hB.1 (Fin.cases hD.1 (Fin.cases hl.1 (Fin.cases hr.1 (Fin.cases ht.1 (fun i => Fin.elim0 i)))))))
    (Fin.cases hA.2.1 (Fin.cases hB.2.1 (Fin.cases (move (relplus validG hA hB) [] hD.2.1) (Fin.cases (move (hA) [] (castTm (plug [A] hD il) hl.2.1)) (Fin.cases (move (hB) [] (castTm (plug [B] hD ir) hr.2.1)) (Fin.cases (castTm (relplus validG hA hB) ht.2.1) (fun i => Fin.elim0 i)))))))
    (Fin.cases hA.2.2 (Fin.cases hB.2.2 (Fin.cases hD.2.2 (Fin.cases hl.2.2 (Fin.cases hr.2.2 (Fin.cases ht.2.2 (fun i => Fin.elim0 i)))))))
    (backTm (sub hD ht))

theorem relnatRec {D z s t D' z' s' t' : Expr} (validG : T (valid Γ))
    (hD : Preserved (nat :: Γ) D D' (none))
    (hz : Preserved Γ z z' (some (inst D [zero])))
    (hs : Preserved (D :: nat :: Γ) s s' (some (atNew 2 D (succ (var 1)))))
    (ht : Preserved Γ t t' (some (nat)))
    : Preserved Γ (natRec D z s t) (natRec D' z' s' t') (some (inst D [t])) := by
  have hn := (relnat validG).1
  have sn := relsucc (extendValid (extendValid validG hn) hD.1) (wkM hD.1 (vz hn))
  exact build (.natRec D z s t) (.natRec D' z' s' t') validG rfl
    (Fin.cases hD.1 (Fin.cases hz.1 (Fin.cases hs.1 (Fin.cases ht.1 (fun i => Fin.elim0 i)))))
    (Fin.cases hD.2.1 (Fin.cases (castTm (sub hD (relzero validG)) hz.2.1) (Fin.cases (move (hD) [] (castTm (plug [D,nat] hD sn) hs.2.1)) (Fin.cases ht.2.1 (fun i => Fin.elim0 i)))))
    (Fin.cases hD.2.2 (Fin.cases hz.2.2 (Fin.cases hs.2.2 (Fin.cases ht.2.2 (fun i => Fin.elim0 i)))))
    (backTm (sub hD ht))

theorem upArr (n : Nat) (B W : Expr) :
    up n (arr B W) = arr (up n B) (up n W) := by
  unfold arr pi up
  simp only [rename,rr]
  congr 3

theorem upTree (n : Nat) (A B : Expr) :
    up n (tree A B) = tree (up n A) (under 1 n B) := rfl

theorem dropUp (a B : Expr) : inst (up 1 B) [a] = B := by
  unfold inst
  rw [envUp,envNil,upZero]

theorem underVar (n : Nat) (B : Expr) : inst (under 1 (n+1) B) [var n] = up n B := by
  unfold inst under up
  rw [sr,rsVarAux]
  congr 1
  funext i
  cases i <;> simp [Nat.repeat,liftRen,env,Nat.add_assoc,Nat.add_comm]
where
  rsVarAux (n : Nat) (B : Expr) : rename (· + n) B = subst (fun i => var (i+n)) B := by
    have p := rs (· + n) var B
    rw [varSub] at p
    exact p

theorem underMore (n : Nat) (B : Expr) :
    under 1 (n+1) B = under 1 1 (under 1 n B) := by
  unfold under
  rw [rr]
  congr 1
  funext i
  cases i <;> rfl

/-- Compare the two induction hypotheses and step targets, always
in the telescope formed from the left data. -/
theorem treeData {D'} (v : T (valid Γ)) (hA : Ty Γ A A') (hB : Ty (A :: Γ) B B')
    (hD : Ty (tree A B :: Γ) D D') :
    let F := arr B (up 1 (tree A B))
    let F' := arr B' (up 1 (tree A' B'))
    Ty (A :: Γ) F F' ∧
    Ty (F :: A :: Γ) (ihType A B D) (ihType A' B' D') ∧
    Ty (ihType A B D :: F :: A :: Γ) (stepResult A B D) (stepResult A' B' D') := by
  let W := tree A B
  let F := arr B (up 1 W)
  have va := extendValid v hA.1
  have hw := reltree v hA hB
  have hf := relpi va hB (wk hB.1 (wk hA.1 hw))
  have vf := extendValid va hf.1
  have hb := wk hf.1 hB
  have vb := extendValid vf hb.1
  have funB := wkM hb.1 (vz hf.1)
  change Tm (up 1 B :: F :: A :: Γ) (var 1) (var 1) (up 1 (up 1 (arr B (up 1 W)))) at funB
  simp only [upArr] at funB
  have branch := relapp vb (wk hb.1 hb)
    (wk (wk hb.1 hb).1 (wk hb.1 (wk hf.1 (wk hA.1 hw)))) funB (vz hb.1)
  rw [dropUp] at branch
  change Tm (up 1 B :: F :: A :: Γ) (app (up 1 (up 1 B)) (up 1 (up 1 (up 1 (up 1 W)))) (var 1) (var 0)) (app (up 1 (up 1 B')) (up 1 (up 1 (up 1 (up 1 (tree A' B'))))) (var 1) (var 0)) (up 1 (up 1 (up 1 W))) at branch
  simp only [← upMore 1, ← upMore 2, ← upMore 3] at branch
  have ih := relpi vf hb (plug [up 1 B,F,A] hD branch)
  refine ⟨hf,ih,?_⟩
  let I := ihType A B D
  have vi := extendValid vf ih.1
  have argA := wkM ih.1 (wkM hf.1 (vz hA.1))
  have argF := wkM ih.1 (vz hf.1)
  change Tm (I :: F :: A :: Γ) (var 1) (var 1) (up 1 (up 1 (arr B (up 1 W)))) at argF
  simp only [upArr, ← upMore 1, ← upMore 2] at argF
  have b3 := wkB ih.1 (wkB hf.1 (wkB hA.1 hB))
  simp only [← underMore 1, ← underMore 2] at b3
  have a3 := wk ih.1 (wk hf.1 (wk hA.1 hA))
  change Ty (I :: F :: A :: Γ) (up 1 (up 1 (up 1 A))) (up 1 (up 1 (up 1 A'))) at a3
  change Ty (up 1 (up 1 (up 1 A)) :: I :: F :: A :: Γ) (under 1 3 B) (under 1 3 B') at b3
  change Tm (I :: F :: A :: Γ) (var 2) (var 2) (up 1 (up 1 (up 1 A))) at argA
  simp only [← upMore 1, ← upMore 2] at a3 b3 argA
  have node := relsup vi a3 b3 argA (by
    change Tm _ (var 1) (var 1) (arr (inst (under 1 (2+1) B) [var 2]) (tree (up 3 A) (under 1 3 B)))
    rw [underVar, ← upTree]
    exact argF)
  exact plug [I,F,A] hD node


theorem reltreeRec {A B D d w A' B' D' d' w' : Expr} (validG : T (valid Γ))
    (hA : Preserved Γ A A' (none))
    (hB : Preserved (A :: Γ) B B' (none))
    (hD : Preserved (tree A B :: Γ) D D' (none))
    (hd : Preserved (ihType A B D :: arr B (up 1 (tree A B)) :: A :: Γ) d d' (some (stepResult A B D)))
    (hw : Preserved Γ w w' (some (tree A B)))
    : Preserved Γ (treeRec A B D d w) (treeRec A' B' D' d' w') (some (inst D [w])) := by
  obtain ⟨hf,hi,hs⟩ := treeData validG hA hB hD
  exact build (.treeRec A B D d w) (.treeRec A' B' D' d' w') validG rfl
    (Fin.cases hA.1 (Fin.cases hB.1 (Fin.cases hD.1 (Fin.cases hd.1 (Fin.cases hw.1 (fun i => Fin.elim0 i))))))
    (Fin.cases hA.2.1 (Fin.cases (move (hA) [] hB.2.1) (Fin.cases (move (reltree validG hA hB) [] hD.2.1) (Fin.cases (move (hA) [ihType A' B' D', arr B' (up 1 (tree A' B'))] (move (hf) [ihType A' B' D'] (move (hi) [] (castTm (hs) hd.2.1)))) (Fin.cases (castTm (reltree validG hA hB) hw.2.1) (fun i => Fin.elim0 i))))))
    (Fin.cases hA.2.2 (Fin.cases hB.2.2 (Fin.cases hD.2.2 (Fin.cases hd.2.2 (Fin.cases hw.2.2 (fun i => Fin.elim0 i))))))
    (backTm (sub hD hw))

theorem congruence {h xs ys t u c e} (f : Form h xs t c) (g : Form h ys u e)
    (v : T (valid Γ))
    (p : ∀ i : Fin xs.length, ∀ j : Fin ys.length, i.val = j.val →
      Preserved (xs[i].localCtx ++ Γ) xs[i].expr ys[j].expr xs[i].classifier) :
    Preserved Γ t u c := by
  cases f with
  | pi => cases g; exact relpi v (p 0 0 rfl) (p 1 1 rfl)
  | sigma => cases g; exact relsigma v (p 0 0 rfl) (p 1 1 rfl)
  | tree => cases g; exact reltree v (p 0 0 rfl) (p 1 1 rfl)
  | lam => cases g; exact rellam v (p 0 0 rfl) (p 1 1 rfl) (p 2 2 rfl)
  | app => cases g; exact relapp v (p 0 0 rfl) (p 1 1 rfl) (p 2 2 rfl) (p 3 3 rfl)
  | pair => cases g; exact relpair v (p 0 0 rfl) (p 1 1 rfl) (p 2 2 rfl) (p 3 3 rfl)
  | fst => cases g; exact relfst v (p 0 0 rfl) (p 1 1 rfl) (p 2 2 rfl)
  | snd => cases g; exact relsnd v (p 0 0 rfl) (p 1 1 rfl) (p 2 2 rfl)
  | ident => cases g; exact relident v (p 0 0 rfl) (p 1 1 rfl) (p 2 2 rfl)
  | refl => cases g; exact relrefl v (p 0 0 rfl) (p 1 1 rfl)
  | based => cases g; exact relbased v (p 0 0 rfl) (p 1 1 rfl) (p 2 2 rfl) (p 3 3 rfl) (p 4 4 rfl) (p 5 5 rfl)
  | void => cases g; exact relvoid v
  | unit => cases g; exact relunit v
  | nat => cases g; exact relnat v
  | univ => cases g; exact reluniv v
  | star => cases g; exact relstar v
  | plus => cases g; exact relplus v (p 0 0 rfl) (p 1 1 rfl)
  | left => cases g; exact relleft v (p 0 0 rfl) (p 1 1 rfl) (p 2 2 rfl)
  | right => cases g; exact relright v (p 0 0 rfl) (p 1 1 rfl) (p 2 2 rfl)
  | zero => cases g; exact relzero v
  | succ => cases g; exact relsucc v (p 0 0 rfl)
  | abort => cases g; exact relabort v (p 0 0 rfl) (p 1 1 rfl)
  | unitRec => cases g; exact relunitRec v (p 0 0 rfl) (p 1 1 rfl) (p 2 2 rfl)
  | cases => cases g; exact relcases v (p 0 0 rfl) (p 1 1 rfl) (p 2 2 rfl) (p 3 3 rfl) (p 4 4 rfl) (p 5 5 rfl)
  | natRec => cases g; exact relnatRec v (p 0 0 rfl) (p 1 1 rfl) (p 2 2 rfl) (p 3 3 rfl)
  | el => cases g; exact relel v (p 0 0 rfl)
  | cVoid => cases g; exact relcVoid v
  | cUnit => cases g; exact relcUnit v
  | cNat => cases g; exact relcNat v
  | cPlus => cases g; exact relcPlus v (p 0 0 rfl) (p 1 1 rfl)
  | cPi => cases g; exact relcPi v (p 0 0 rfl) (p 1 1 rfl)
  | cSigma => cases g; exact relcSigma v (p 0 0 rfl) (p 1 1 rfl)
  | cTree => cases g; exact relcTree v (p 0 0 rfl) (p 1 1 rfl)
  | cId => cases g; exact relcId v (p 0 0 rfl) (p 1 1 rfl) (p 2 2 rfl)
  | sup => cases g; exact relsup v (p 0 0 rfl) (p 1 1 rfl) (p 2 2 rfl) (p 3 3 rfl)
  | treeRec => cases g; exact reltreeRec v (p 0 0 rfl) (p 1 1 rfl) (p 2 2 rfl) (p 3 3 rfl) (p 4 4 rfl)

/-- Substituting through an instance with k intervening slots. -/
theorem collapse {k n : Nat} (σ : Nat → Expr) (h : ∀ i, σ (i+k) = var (i+n)) (D x : Expr) :
    subst σ (atNew k D x) = atNew n D (subst σ x) := by
  unfold atNew
  rw [ss]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => exact h i

theorem branchInst (a D x : Expr) :
    inst (atNew 1 D x) [a] = inst D [inst x [a]] :=
  collapse (env 0 [a]) (k := 1) (n := 0) (fun _ => rfl) D x

theorem etaTy (B : Expr) : inst (under 1 1 B) [var 0] = B :=
  (underVar 0 B).trans (upZero B)

theorem treeIHInst (A B D a f : Expr) :
    inst (ihType A B D) [f,a] =
      pi (inst B [a]) (atNew 1 D (app (up 1 (inst B [a])) (up 2 (tree A B)) (up 1 f) (var 0))) := by
  have e := collapse (liftSub (env 0 [f,a])) (k := 3) (n := 1) (fun _ => rfl) D
  simp only [inst,ihType,pi,app,subst,e,envUp]
  rw [upMore 1 B,shift,envUp,upMore 3,shift,upMore 2,shift,upMore 1 (tree A B),envUp,envUp,envNil,upZero,← upMore 1 (tree A B)]
  rfl

theorem stepInst (A B D a f g : Expr) :
    inst (stepResult A B D) [g,f,a] = inst D [sup A B a f] := by
  have e := collapse (env 0 [g,f,a]) (k := 3) (n := 0) (fun _ => rfl) D
  have b : subst (liftSub (env 0 [g,f,a])) (under 1 3 B) = B := by
    unfold under
    rw [sr]
    exact (congrArg (fun σ => subst σ B) (show
      (fun i => liftSub (env 0 [g,f,a]) (Nat.repeat liftRen 1 (· + 3) i)) = var by
        funext i; cases i <;> rfl)).trans (varSub B)
  unfold inst stepResult
  rw [e]
  simp only [sup,subst,b,upMore 2,upMore 1,envUp,envNil,upZero]
  rfl

theorem liftedBody (D x : Expr) : inst (under 1 1 D) [x] = atNew 1 D x := by
  unfold inst under atNew
  rw [sr]
  congr 1
  funext i
  cases i <;> rfl

theorem sectionTyped {a f d} (v : T (valid Γ)) (hA : T (ty Γ A)) (hB : T (ty (A :: Γ) B))
    (hD : T (ty (tree A B :: Γ) D))
    (hd : T (tm (ihType A B D :: arr B (up 1 (tree A B)) :: A :: Γ) d (stepResult A B D)))
    (ha : T (tm Γ a A)) (hf : T (tm Γ f (arr (inst B [a]) (tree A B)))) :
    T (tm Γ (recursiveSection A B D d a f) (inst (ihType A B D) [f,a])) := by
  let W := tree A B
  let X := inst B [a]
  let fb := app (up 1 X) (up 2 W) (up 1 f) (var 0)
  have hx : Ty Γ X X := sub (same hB) (same ha)
  have hw := reltree v (same hA) (same hB)
  have vx := extendValid v hx.1
  have ff := wkM hx.1 (same hf)
  rw [upArr] at ff
  have ev := relapp vx (wk hx.1 hx) (wk (wk hx.1 hx).1 (wk hx.1 hw)) ff (vz hx.1)
  rw [dropUp,← upMore 1] at ev
  have evalFb : Tm (X :: Γ) fb fb (up 1 W) := ev
  -- Invert the weakened eliminator to obtain its weakened step under three binders.
  have node := relsup v (same hA) (same hB) (same ha) (same hf)
  have rec0 := reltreeRec v (same hA) (same hB) (same hD) (same hd) node
  have old := wkTerm v hx.1 rec0.1
  have args := (generation (.treeRec (up 1 A) (under 1 1 B) (under 1 1 D)
    (under 3 1 d) (up 1 (sup A B a f))) old).2.1
  have recB := reltreeRec vx (wk hx.1 (same hA)) (wkB hx.1 (same hB))
    (wkB hx.1 (same hD)) (same (args 3)) evalFb
  rw [liftedBody] at recB
  rw [treeIHInst]
  exact (rellam v hx (plug [X] (same hD) evalFb) recB).1

theorem treeContract {a f d} (v : T (valid Γ)) (hA : T (ty Γ A)) (hB : T (ty (A :: Γ) B))
    (hD : T (ty (tree A B :: Γ) D))
    (hd : T (tm (ihType A B D :: arr B (up 1 (tree A B)) :: A :: Γ) d (stepResult A B D)))
    (ha : T (tm Γ a A)) (hf : T (tm Γ f (arr (inst B [a]) (tree A B)))) :
    T (tm Γ (inst d [recursiveSection A B D d a f,f,a]) (inst D [sup A B a f])) := by
  have hf' : T (tm Γ f (subst (env 0 [a]) (arr B (up 1 (tree A B))))) := by
    simp only [arr,pi,subst,shift,envUp,envNil,upZero]
    exact hf
  have m := addMor (addMor (one v ha) hf') (A := ihType A B D) (sectionTyped v hA hB hD hd ha hf)
  rw [← stepInst A B D a f (recursiveSection A B D d a f)]
  exact (transport morClosed (.root m)).has hd

theorem termSides {h xs} (f : Compute h xs t u (some A)) (v : T (valid Γ))
    (p : ∀ i : Fin xs.length, T (Arg.check Γ xs[i])) : T (tm Γ t A) ∧ T (tm Γ u A) := by
  cases f with
  | beta A B b a =>
    have l := rellam v (same (p 0)) (same (p 1)) (same (p 2))
    exact ⟨(relapp v (same (p 0)) (same (p 1)) l (same (p 3))).1,
      (transport morClosed (.root (one v (p 3)))).has (p 2)⟩
  | eta A B f =>
    have op := wkM (p 0) (same (p 2))
    have ev := relapp (extendValid v (p 0)) (wk (p 0) (same (p 0)))
      (wkB (p 0) (same (p 1))) op (vz (p 0))
    rw [etaTy] at ev
    exact ⟨(rellam v (same (p 0)) (same (p 1)) ev).1,p 2⟩
  | first A B a b =>
    have pair0 := relpair v (same (p 0)) (same (p 1)) (same (p 2)) (same (p 3))
    exact ⟨(relfst v (same (p 0)) (same (p 1)) pair0).1,p 2⟩
  | second A B a b =>
    have pair0 := relpair v (same (p 0)) (same (p 1)) (same (p 2)) (same (p 3))
    have x : Tm Γ (fst A B (pair A B a u)) a A :=
      ⟨(relfst v (same (p 0)) (same (p 1)) pair0).1,p 2,
       ⟨.compute trivial (.first A B a u) (choice v) (fun i => choice (p i))⟩⟩
    exact ⟨castTm (sub (same (p 1)) x) (relsnd v (same (p 0)) (same (p 1)) pair0).1,p 3⟩
  | pairEta A B w =>
    have x := relfst v (same (p 0)) (same (p 1)) (same (p 2))
    have y := relsnd v (same (p 0)) (same (p 1)) (same (p 2))
    exact ⟨(relpair v (same (p 0)) (same (p 1)) x y).1,p 2⟩
  | basedRefl A a D d =>
    have r := relrefl v (same (p 0)) (same (p 1))
    exact ⟨(relbased v (same (p 0)) (same (p 1)) (same (p 2)) (same (p 3)) (same (p 1)) r).1,p 3⟩
  | atStar D d => exact ⟨(relunitRec v (same (p 0)) (same (p 1)) (relstar v)).1,p 1⟩
  | left A B D l r a =>
    have x := relleft v (same (p 0)) (same (p 1)) (same (p 5))
    refine ⟨(relcases v (same (p 0)) (same (p 1)) (same (p 2)) (same (p 3)) (same (p 4)) x).1,?_⟩
    have e : T (tm Γ (inst l [a]) (inst (atNew 1 D (left (up 1 A) (up 1 B) (var 0))) [a])) :=
      (transport morClosed (.root (one v (p 5)))).has (p 3)
    rw [branchInst] at e
    simp only [inst,left,subst,envUp,envNil,upZero] at e
    exact e
  | right A B D l r b =>
    have x := relright v (same (p 0)) (same (p 1)) (same (p 5))
    refine ⟨(relcases v (same (p 0)) (same (p 1)) (same (p 2)) (same (p 3)) (same (p 4)) x).1,?_⟩
    have e : T (tm Γ (inst r [b]) (inst (atNew 1 D (right (up 1 A) (up 1 B) (var 0))) [b])) :=
      (transport morClosed (.root (one v (p 5)))).has (p 4)
    rw [branchInst] at e
    simp only [inst,right,subst,envUp,envNil,upZero] at e
    exact e
  | atZero D z s => exact ⟨(relnatRec v (same (p 0)) (same (p 1)) (same (p 2)) (relzero v)).1,p 1⟩
  | atSucc D z s n =>
    have recN := relnatRec v (same (p 0)) (same (p 1)) (same (p 2)) (same (p 3))
    have m := addMor (one v (p 3)) (A := D) recN.1
    refine ⟨(relnatRec v (same (p 0)) (same (p 1)) (same (p 2)) (relsucc v (same (p 3)))).1,?_⟩
    have e : inst (atNew 2 D (succ (var 1))) [natRec D z s n,n] = inst D [succ n] :=
      collapse (env 0 [natRec D z s n,n]) (k := 2) (n := 0) (fun _ => rfl) D (succ (var 1))
    rw [← e]
    exact (transport morClosed (.root m)).has (p 2)
  | atSup A B D d a f =>
    have w := relsup v (same (p 0)) (same (p 1)) (same (p 4)) (same (p 5))
    exact ⟨(reltreeRec v (same (p 0)) (same (p 1)) (same (p 2)) (same (p 3)) w).1,
      treeContract v (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)⟩

theorem computation : Expected.computation := by
  intro Γ h xs t u c f v p
  have eq : T (equal Γ t u c) := ⟨.compute trivial f (choice v) (fun i => choice (p i))⟩
  have sides : T (has Γ t c) ∧ T (has Γ u c) := by
    cases c with
    | some A => exact termSides f v p
    | none => exact decode f (choice v) (fun i => choice (p i))
  exact ⟨sides.1,sides.2,eq⟩

theorem contextual : Expected.contextual := by
  intro Γ t u c step
  induction step with
  | keep p => exact same p
  | root f v p => exact computation f v p
  | inside f g v _ _ ih => exact congruence f g v ih
  | convert _ e ih =>
    exact ⟨⟨.convert (choice ih.1) (choice e)⟩,⟨.convert (choice ih.2.1) (choice e)⟩,
      ⟨.convertEq (choice ih.2.2) (choice e)⟩⟩

end PC2D1.FND04.TheoryT.C04_02
