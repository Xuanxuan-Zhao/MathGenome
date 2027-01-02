import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C04_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.LiftT
namespace PC2D1.FND04.TheoryT.C04_01
open Judgment Expr LiftT Syntax
theorem weakening : Expected.weakening := weaken
theorem substitution : Expected.substitution := reindex
variable {Γ Δ : Ctx} {σ τ : Nat → Expr}

structure Parallel (Γ Δ : Ctx) (σ τ : Nat → Expr) : Prop where
  left : Mor Γ Δ σ
  right : Mor Γ Δ τ
  comp : ∀ {i A}, Γ[i]? = some A → T (tmEq Δ (σ i) (τ i) (subst σ (up (i+1) A)))

theorem parallelOf {s t} (d : EqualSub base Δ Γ s t) :
    Parallel Γ Δ (env 0 s) (env 0 t) := by
  have typed : TypedSub base Δ Γ s ∧ TypedSub base Δ Γ t := by
    induction d with
    | nil v => exact ⟨.nil v,.nil v⟩
    | cons _ a b c _ ih => exact ⟨.cons ih.1 a b,.cons ih.2 a c⟩
  refine ⟨toMor typed.1,toMor typed.2,?_⟩
  clear typed
  induction d with
  | nil => simp
  | cons _ _ _ _ e ih =>
    intro i A h
    cases i with
    | zero =>
      simp at h
      subst A
      rw [show 0+1 = 1 from rfl, envUp]
      exact e
    | succ i =>
      rw [upMore (i+1), envUp]
      exact ih (i := i) (A := A) h

theorem Parallel.step {A} (p : Parallel Γ Δ σ τ) (a : T (ty Δ (subst σ A)))
    (eq : T (tyEq Δ (subst σ A) (subst τ A))) :
    Parallel (A :: Γ) (subst σ A :: Δ) (liftSub σ) (liftSub τ) := by
  have m := morClosed.extend p.left a
  have v := p.left.1
  refine ⟨m,⟨m.1,?_⟩,?_⟩
  · intro i B h
    cases i with
    | zero =>
      simp at h
      subst B
      rw [show 0+1 = 1 from rfl, shift]
      have e := (weaken v a []).equal eq
      change T (tyEq (subst σ A :: Δ) (subst (fun i => var (i+1)) (subst σ A))
        (subst (fun i => var (i+1)) (subst τ A))) at e
      rw [shiftVar,shiftVar] at e
      exact ⟨.convert (.lookup (Classical.choice m.1) (i := 0) rfl) (Classical.choice e)⟩
    | succ i =>
      rw [upMore (i+1), shift]
      exact wkTerm v a (p.right.2 (i := i) (A := B) h)
  · intro i B h
    cases i with
    | zero =>
      simp at h
      subst B
      exact ⟨.reflexive (Classical.choice (m.2 (i := 0) (A := A) rfl))⟩
    | succ i =>
      rw [upMore (i+1), shift]
      have e := (weaken v a []).equal (p.comp (i := i) (A := B) h)
      change T (tmEq (subst σ A :: Δ) (subst (fun j => var (j+1)) (σ i))
        (subst (fun j => var (j+1)) (τ i)) (subst (fun j => var (j+1)) (subst σ (up (i+1) B)))) at e
      rwa [shiftVar,shiftVar,shiftVar] at e

inductive Path : Ctx → Ctx → (Nat → Expr) → (Nat → Expr) → Prop where
  | root {Γ Δ : Ctx} {σ τ : Nat → Expr}  : Parallel Γ Δ σ τ → Path Γ Δ σ τ
  | step {Γ Δ : Ctx} {σ τ : Nat → Expr} {A} : Path Γ Δ σ τ → Path (A :: Γ) (subst σ A :: Δ) (liftSub σ) (liftSub τ)

theorem Path.tel (r : Path Γ Δ σ τ) (Ξ : Ctx) :
    Path (Ξ ++ Γ) (telescope σ Ξ ++ Δ) (lifts Ξ.length σ) (lifts Ξ.length τ) := by
  induction Ξ with
  | nil => exact r
  | cons A Ξ ih =>
    simp only [List.cons_append, telescope, List.length_cons, more]
    exact .step ih

def Compare : Judgment → Prop
  | valid Γ => ∀ {Δ σ τ}, Path Γ Δ σ τ → Parallel Γ Δ σ τ
  | has Γ e C => ∀ {Δ σ τ}, Path Γ Δ σ τ →
      T (equal Δ (subst σ e) (subst τ e) (C.map (subst σ)))
  | _ => True

noncomputable def comparisons {xs : List Arg} (r : Path Γ Δ σ τ)
    (ih : ∀ i : Fin xs.length, Compare (Arg.check Γ xs[i])) :
    let zs := List.zipWith (Arg.compare Δ) (xs.map (argSub σ)) (xs.map (argSub τ))
    ∀ i : Fin zs.length, Deriv base zs[i] := by
  dsimp only
  intro i
  let j : Fin xs.length := ⟨i.val, by simpa using i.isLt⟩
  simp only [getElem_fin, List.getElem_zipWith, List.getElem_map]
  exact Classical.choice (ih j (r.tel _))

theorem compareDeriv {j} (d : Deriv base j) : Compare j := by
  induction d with
  | empty =>
    intro Δ σ τ r
    cases r with | root p => exact p
  | extend _ a iv ia =>
    intro Δ σ τ r
    cases r with
    | root p => exact p
    | step r =>
      have p := iv r
      exact p.step ((transport morClosed (.root p.left)).has ⟨a⟩) (ia r)
  | lookup _ h iv =>
    intro Δ σ τ r
    exact (iv r).comp h
  | form ok f v args iv ih =>
    intro Δ σ τ r
    have p := iv r
    exact ⟨.congr ok (mapForm σ f) (mapForm τ f) (by simp)
      (Classical.choice p.left.1)
      (checks (.root p.left) (fun i => transform morClosed (args i)))
      (checks (.root p.right) (fun i => transform morClosed (args i)))
      (comparisons r ih)⟩
  | @convert Γ _ _ _ t e it ie =>
    intro Δ σ τ r
    have route : Route Mor Γ Δ σ := by
      clear it t e ie
      induction r with
      | root p => exact .root p.left
      | step _ ih => exact .step ih
    exact ⟨.convertEq (Classical.choice (it r)) (Classical.choice ((transport morClosed route).equal ⟨e⟩))⟩
  | additional h => exact False.elim h
  | _ => trivial

theorem Path.left (r : Path Γ Δ σ τ) : Route Mor Γ Δ σ := by
  induction r with
  | root p => exact .root p.left
  | step _ ih => exact .step ih

theorem validity {j} (d : Deriv base j) :
    T (valid (match j with | valid G | has G .. | equal G .. => G)) := by
  induction d with
  | empty => exact ⟨.empty⟩
  | extend v a => exact ⟨.extend v a⟩
  | lookup v _ _ | form _ _ v _ _ _ | compute _ _ v _ _ _ | congr _ _ _ _ v _ _ _ _ _ _ _ => exact ⟨v⟩
  | reflexive _ i | symmetric _ i | transitive _ _ i _ | convert _ _ i _ | convertEq _ _ i _ => exact i
  | additional h => exact False.elim h

theorem one {A a} (v : T (valid Γ)) (t : T (tm Γ a A)) :
    Mor (A :: Γ) Γ (env 0 [a]) := by
  refine ⟨v,?_⟩
  intro i B h
  cases i with
  | zero =>
    simp at h
    subst B
    rw [show 0+1 = 1 from rfl,envUp,envNil,upZero]
    exact t
  | succ i =>
    rw [upMore (i+1),envUp,envNil,upZero]
    exact ⟨.lookup (Classical.choice v) (i := i) h⟩

noncomputable def instTy {A a D} (v : Deriv base (valid Γ))
    (d : Deriv base (ty (A :: Γ) D)) (t : Deriv base (tm Γ a A)) :
    Deriv base (ty Γ (inst D [a])) :=
  Classical.choice ((transport morClosed (.root (one ⟨v⟩ ⟨t⟩))).has ⟨d⟩)

noncomputable def instJ {A a D b q} (v : Deriv base (valid Γ))
    (d : Deriv base (ty (ident (up 1 A) (up 1 a) (var 0) :: A :: Γ) D))
    (t : Deriv base (tm Γ b A)) (u : Deriv base (tm Γ q (ident A a b))) :
    Deriv base (ty Γ (inst D [q,b])) := by
  have m : Mor (ident (up 1 A) (up 1 a) (var 0) :: A :: Γ) Γ (env 0 [q,b]) := by
    refine ⟨⟨v⟩,?_⟩
    intro i B h
    cases i with
    | zero =>
      simp at h
      subst B
      rw [show 0+1 = 1 from rfl,envUp]
      simp only [ident,subst,envUp,envNil,upZero]
      exact ⟨u⟩
    | succ i =>
      rw [upMore (i+1),envUp]
      exact (one ⟨v⟩ ⟨t⟩).2 (i := i) (A := B) h
  exact Classical.choice ((transport morClosed (.root m)).has ⟨d⟩)

noncomputable def mk {h xs e C} (f : Form h xs e C) (v : Deriv base (valid Γ))
    (args : ∀ i : Fin xs.length, Deriv base (Arg.check Γ xs[i])) :
    Deriv base (has Γ e C) := .form trivial f v args



theorem classifier {h xs e A} (f : Form h xs e (some A)) (v : Deriv base (valid Γ))
    (p : ∀ i : Fin xs.length, Deriv base (Arg.check Γ xs[i])) : T (ty Γ A) := by
  cases f with
  | lam A B b => exact ⟨(mk (.pi A B) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (fun i => Fin.elim0 i))))⟩
  | app A B f a => exact ⟨instTy v (p ⟨1, by simp⟩) (p ⟨3, by simp⟩)⟩
  | pair A B a b => exact ⟨(mk (.sigma A B) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (fun i => Fin.elim0 i))))⟩
  | fst A B w => exact ⟨(p ⟨0, by simp⟩)⟩
  | snd A B w => exact ⟨instTy v (p ⟨1, by simp⟩) (mk (.fst A B w) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (Fin.cases (p ⟨2, by simp⟩) (fun i => Fin.elim0 i)))))⟩
  | refl A a => exact ⟨(mk (.ident A a a) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (fun i => Fin.elim0 i)))))⟩
  | based A a D d b q => exact ⟨instJ v (p ⟨2, by simp⟩) (p ⟨4, by simp⟩) (p ⟨5, by simp⟩)⟩
  | star => exact ⟨(mk (.unit) v (fun i => Fin.elim0 i))⟩
  | left A B a => exact ⟨(mk (.plus A B) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (fun i => Fin.elim0 i))))⟩
  | right A B b => exact ⟨(mk (.plus A B) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (fun i => Fin.elim0 i))))⟩
  | zero => exact ⟨(mk (.nat) v (fun i => Fin.elim0 i))⟩
  | succ n => exact ⟨(mk (.nat) v (fun i => Fin.elim0 i))⟩
  | abort D t => exact ⟨instTy v (p ⟨0, by simp⟩) (p ⟨1, by simp⟩)⟩
  | unitRec D d t => exact ⟨instTy v (p ⟨0, by simp⟩) (p ⟨2, by simp⟩)⟩
  | cases A B D l r t => exact ⟨instTy v (p ⟨2, by simp⟩) (p ⟨5, by simp⟩)⟩
  | natRec D z s t => exact ⟨instTy v (p ⟨0, by simp⟩) (p ⟨3, by simp⟩)⟩
  | sup A B a f => exact ⟨(mk (.tree A B) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (fun i => Fin.elim0 i))))⟩
  | treeRec A B D d w => exact ⟨instTy v (p ⟨2, by simp⟩) (p ⟨4, by simp⟩)⟩
  | cVoid => exact ⟨(mk (.univ) v (fun i => Fin.elim0 i))⟩
  | cUnit => exact ⟨(mk (.univ) v (fun i => Fin.elim0 i))⟩
  | cNat => exact ⟨(mk (.univ) v (fun i => Fin.elim0 i))⟩
  | cPlus => exact ⟨(mk (.univ) v (fun i => Fin.elim0 i))⟩
  | cPi => exact ⟨(mk (.univ) v (fun i => Fin.elim0 i))⟩
  | cSigma => exact ⟨(mk (.univ) v (fun i => Fin.elim0 i))⟩
  | cTree => exact ⟨(mk (.univ) v (fun i => Fin.elim0 i))⟩
  | cId => exact ⟨(mk (.univ) v (fun i => Fin.elim0 i))⟩

theorem decode {h xs e u} (f : Compute h xs e u none) (v : Deriv base (valid Γ))
    (p : ∀ i : Fin xs.length, Deriv base (Arg.check Γ xs[i])) :
    T (ty Γ e) ∧ T (ty Γ u) := by
  cases f with
  | cVoid => exact ⟨⟨(mk (.el cVoid) v (Fin.cases (mk (.cVoid) v (fun i => Fin.elim0 i)) (fun i => Fin.elim0 i)))⟩,⟨(mk (.void) v (fun i => Fin.elim0 i))⟩⟩
  | cUnit => exact ⟨⟨(mk (.el cUnit) v (Fin.cases (mk (.cUnit) v (fun i => Fin.elim0 i)) (fun i => Fin.elim0 i)))⟩,⟨(mk (.unit) v (fun i => Fin.elim0 i))⟩⟩
  | cNat => exact ⟨⟨(mk (.el cNat) v (Fin.cases (mk (.cNat) v (fun i => Fin.elim0 i)) (fun i => Fin.elim0 i)))⟩,⟨(mk (.nat) v (fun i => Fin.elim0 i))⟩⟩
  | cPlus a b => exact ⟨⟨(mk (.el (cPlus a b)) v (Fin.cases (mk (.cPlus a b) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (fun i => Fin.elim0 i)))) (fun i => Fin.elim0 i)))⟩,⟨(mk (.plus (el a) (el b)) v (Fin.cases (mk (.el a) v (Fin.cases (p ⟨0, by simp⟩) (fun i => Fin.elim0 i))) (Fin.cases (mk (.el b) v (Fin.cases (p ⟨1, by simp⟩) (fun i => Fin.elim0 i))) (fun i => Fin.elim0 i))))⟩⟩
  | cPi a b => exact ⟨⟨(mk (.el (cPi a b)) v (Fin.cases (mk (.cPi a b) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (fun i => Fin.elim0 i)))) (fun i => Fin.elim0 i)))⟩,⟨(mk (.pi (el a) (el b)) v (Fin.cases (mk (.el a) v (Fin.cases (p ⟨0, by simp⟩) (fun i => Fin.elim0 i))) (Fin.cases (mk (.el b) (Classical.choice (validity (p ⟨1, by simp⟩))) (Fin.cases (p ⟨1, by simp⟩) (fun i => Fin.elim0 i))) (fun i => Fin.elim0 i))))⟩⟩
  | cSigma a b => exact ⟨⟨(mk (.el (cSigma a b)) v (Fin.cases (mk (.cSigma a b) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (fun i => Fin.elim0 i)))) (fun i => Fin.elim0 i)))⟩,⟨(mk (.sigma (el a) (el b)) v (Fin.cases (mk (.el a) v (Fin.cases (p ⟨0, by simp⟩) (fun i => Fin.elim0 i))) (Fin.cases (mk (.el b) (Classical.choice (validity (p ⟨1, by simp⟩))) (Fin.cases (p ⟨1, by simp⟩) (fun i => Fin.elim0 i))) (fun i => Fin.elim0 i))))⟩⟩
  | cTree a b => exact ⟨⟨(mk (.el (cTree a b)) v (Fin.cases (mk (.cTree a b) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (fun i => Fin.elim0 i)))) (fun i => Fin.elim0 i)))⟩,⟨(mk (.tree (el a) (el b)) v (Fin.cases (mk (.el a) v (Fin.cases (p ⟨0, by simp⟩) (fun i => Fin.elim0 i))) (Fin.cases (mk (.el b) (Classical.choice (validity (p ⟨1, by simp⟩))) (Fin.cases (p ⟨1, by simp⟩) (fun i => Fin.elim0 i))) (fun i => Fin.elim0 i))))⟩⟩
  | cId a u w => exact ⟨⟨(mk (.el (cId a u w)) v (Fin.cases (mk (.cId a u w) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (Fin.cases (p ⟨2, by simp⟩) (fun i => Fin.elim0 i))))) (fun i => Fin.elim0 i)))⟩,⟨(mk (.ident (el a) u w) v (Fin.cases (mk (.el a) v (Fin.cases (p ⟨0, by simp⟩) (fun i => Fin.elim0 i))) (Fin.cases (p ⟨1, by simp⟩) (Fin.cases (p ⟨2, by simp⟩) (fun i => Fin.elim0 i)))))⟩⟩

def TypeSides : Judgment → Prop
  | equal G e u none => T (ty G e) ∧ T (ty G u)
  | _ => True

theorem typeSides {j} (d : Deriv base j) : TypeSides j := by
  induction d with
  | @reflexive G t C a _ =>
    cases C with
    | none => exact ⟨⟨a⟩,⟨a⟩⟩
    | some => trivial
  | @symmetric G t u C _ i =>
    cases C with
    | none => exact ⟨i.2,i.1⟩
    | some => trivial
  | @transitive G t u w C _ _ i j =>
    cases C with
    | none => exact ⟨i.1,j.2⟩
    | some => trivial
  | @compute G h xs t u C _ f v p _ _ =>
    cases C with
    | none => exact decode f v p
    | some => trivial
  | @congr G h xs ys t u C E ok f g _ v p q _ _ _ _ _ =>
    cases C with
    | none =>
      have he : E = none := by cases f <;> cases g <;> rfl
      subst E
      exact ⟨⟨mk f v p⟩,⟨mk g v q⟩⟩
    | some => trivial
  | additional h => exact False.elim h
  | _ => trivial

theorem computeAnchor {h xs e u A} (f : Compute h xs e u (some A)) (v : Deriv base (valid Γ))
    (p : ∀ i : Fin xs.length, Deriv base (Arg.check Γ xs[i])) :
    (T (tm Γ e A) ∨ T (tm Γ u A)) ∧ T (ty Γ A) := by
  cases f with
  | beta A B b a => exact ⟨.inl ⟨(mk (.app A B (lam A B b) a) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (Fin.cases (mk (.lam A B b) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (Fin.cases (p ⟨2, by simp⟩) (fun i => Fin.elim0 i))))) (Fin.cases (p ⟨3, by simp⟩) (fun i => Fin.elim0 i))))))⟩,⟨instTy v (p ⟨1, by simp⟩) (p ⟨3, by simp⟩)⟩⟩
  | eta A B f => exact ⟨.inr ⟨(p ⟨2, by simp⟩)⟩,⟨(mk (.pi A B) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (fun i => Fin.elim0 i))))⟩⟩
  | first A B a b => exact ⟨.inr ⟨(p ⟨2, by simp⟩)⟩,⟨(p ⟨0, by simp⟩)⟩⟩
  | second A B a b => exact ⟨.inr ⟨(p ⟨3, by simp⟩)⟩,⟨instTy v (p ⟨1, by simp⟩) (p ⟨2, by simp⟩)⟩⟩
  | pairEta A B w => exact ⟨.inr ⟨(p ⟨2, by simp⟩)⟩,⟨(mk (.sigma A B) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (fun i => Fin.elim0 i))))⟩⟩
  | basedRefl A a D d => exact ⟨.inr ⟨(p ⟨3, by simp⟩)⟩,⟨instJ v (p ⟨2, by simp⟩) (p ⟨1, by simp⟩) (mk (.refl A a) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (fun i => Fin.elim0 i))))⟩⟩
  | atStar D d => exact ⟨.inr ⟨(p ⟨1, by simp⟩)⟩,⟨instTy v (p ⟨0, by simp⟩) (mk (.star) v (fun i => Fin.elim0 i))⟩⟩
  | atZero D z s => exact ⟨.inr ⟨(p ⟨1, by simp⟩)⟩,⟨instTy v (p ⟨0, by simp⟩) (mk (.zero) v (fun i => Fin.elim0 i))⟩⟩
  | atSucc D z s n => exact ⟨.inl ⟨(mk (.natRec D z s (succ n)) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (Fin.cases (p ⟨2, by simp⟩) (Fin.cases (mk (.succ n) v (Fin.cases (p ⟨3, by simp⟩) (fun i => Fin.elim0 i))) (fun i => Fin.elim0 i))))))⟩,⟨instTy v (p ⟨0, by simp⟩) (mk (.succ n) v (Fin.cases (p ⟨3, by simp⟩) (fun i => Fin.elim0 i)))⟩⟩
  | atSup A B D d a f => exact ⟨.inl ⟨(mk (.treeRec A B D d (sup A B a f)) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (Fin.cases (p ⟨2, by simp⟩) (Fin.cases (p ⟨3, by simp⟩) (Fin.cases (mk (.sup A B a f) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (Fin.cases (p ⟨4, by simp⟩) (Fin.cases (p ⟨5, by simp⟩) (fun i => Fin.elim0 i)))))) (fun i => Fin.elim0 i)))))))⟩,⟨instTy v (p ⟨2, by simp⟩) (mk (.sup A B a f) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (Fin.cases (p ⟨4, by simp⟩) (Fin.cases (p ⟨5, by simp⟩) (fun i => Fin.elim0 i))))))⟩⟩
  | left A B D l r t => exact ⟨.inl ⟨(mk (.cases A B D l r (left A B t)) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (Fin.cases (p ⟨2, by simp⟩) (Fin.cases (p ⟨3, by simp⟩) (Fin.cases (p ⟨4, by simp⟩) (Fin.cases (mk (.left A B t) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (Fin.cases (p ⟨5, by simp⟩) (fun i => Fin.elim0 i))))) (fun i => Fin.elim0 i))))))))⟩,⟨instTy v (p ⟨2, by simp⟩) (mk (.left A B t) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (Fin.cases (p ⟨5, by simp⟩) (fun i => Fin.elim0 i)))))⟩⟩
  | right A B D l r t => exact ⟨.inl ⟨(mk (.cases A B D l r (right A B t)) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (Fin.cases (p ⟨2, by simp⟩) (Fin.cases (p ⟨3, by simp⟩) (Fin.cases (p ⟨4, by simp⟩) (Fin.cases (mk (.right A B t) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (Fin.cases (p ⟨5, by simp⟩) (fun i => Fin.elim0 i))))) (fun i => Fin.elim0 i))))))))⟩,⟨instTy v (p ⟨2, by simp⟩) (mk (.right A B t) v (Fin.cases (p ⟨0, by simp⟩) (Fin.cases (p ⟨1, by simp⟩) (Fin.cases (p ⟨5, by simp⟩) (fun i => Fin.elim0 i)))))⟩⟩

def Both : Judgment → Prop
  | equal G e u C => ∀ {Δ σ τ}, Path G Δ σ τ →
    T (equal Δ (subst σ e) (subst τ e) (C.map (subst σ))) ∧
    T (equal Δ (subst σ u) (subst τ u) (C.map (subst σ)))
  | _ => True

theorem anchor {e u C} (d : Deriv base (equal Γ e u C))
    (a : T (has Γ e C) ∨ T (has Γ u C))
    (b : ∀ A, C = some A → T (ty Γ A)) : Both (equal Γ e u C) := by
  intro Δ σ τ r
  have p := compareDeriv (Classical.choice (show T (valid Γ) from validity d)) r
  have l := Classical.choice ((transport morClosed (.root p.left)).equal ⟨d⟩)
  have k := Classical.choice ((transport morClosed (.root p.right)).equal ⟨d⟩)
  have q : Deriv base (equal Δ (subst τ e) (subst τ u) (C.map (subst σ))) := by
    cases C with
    | none => exact k
    | some A =>
      exact .convertEq k (.symmetric (Classical.choice (compareDeriv (Classical.choice (b A rfl)) r)))
  rcases a with h|h
  · have x := compareDeriv (Classical.choice h) r
    exact ⟨x,⟨.transitive (.symmetric l) (.transitive (Classical.choice x) q)⟩⟩
  · have x := compareDeriv (Classical.choice h) r
    exact ⟨⟨.transitive l (.transitive (Classical.choice x) (.symmetric q))⟩,x⟩

theorem both {j} (d : Deriv base j) : Both j := by
  induction d with
  | reflexive a _ =>
    intro Δ σ τ r
    exact ⟨compareDeriv a r, compareDeriv a r⟩
  | symmetric _ i =>
    intro Δ σ τ r
    exact ⟨(i r).2,(i r).1⟩
  | transitive _ _ i k =>
    intro Δ σ τ r
    exact ⟨(i r).1,(k r).2⟩
  | convertEq _ e i _ =>
    intro Δ σ τ r
    have h := Classical.choice ((transport morClosed r.left).equal ⟨e⟩)
    exact ⟨⟨.convertEq (Classical.choice (i r).1) h⟩,⟨.convertEq (Classical.choice (i r).2) h⟩⟩
  | congr ok f g len v p q z _ _ _ _ =>
    apply anchor (.congr ok f g len v p q z) (.inl ⟨mk f v p⟩)
    intro A eq
    cases eq
    exact classifier f v p
  | @compute G h xs e u C ok f v p _ _ =>
    cases C with
    | none => exact anchor (.compute ok f v p) (.inl (decode f v p).1) (by simp)
    | some A =>
      obtain ⟨a,b⟩ := computeAnchor f v p
      exact anchor (.compute ok f v p) a (by simpa using b)
  | additional h => exact False.elim h
  | _ => trivial

theorem replacement : Expected.replacement := by
  intro Γ Δ s t d Ξ
  have r := (Path.root (parallelOf d)).tel Ξ
  refine ⟨(transport morClosed r.left).valid, fun h => compareDeriv (Classical.choice h) r, ?_⟩
  intro e f C h
  exact ⟨.transitive (Classical.choice ((transport morClosed r.left).equal h))
    (Classical.choice (both (Classical.choice h) r).2)⟩

theorem liftVar : liftSub var = var := by funext i; cases i <;> rfl
theorem liftsVar (n : Nat) : lifts n var = var := by
  induction n with
  | zero => rfl
  | succ n ih => rw [more, ih, liftVar]
theorem telVar (Ξ : Ctx) : telescope var Ξ = Ξ := by
  induction Ξ <;> simp_all [telescope,liftsVar,varSub]

theorem changeCtx {A B} (d : Deriv base (tyEq Γ A B)) (Ξ : Ctx) :
    Transport (Ξ ++ A :: Γ) (Ξ ++ B :: Γ) var := by
  have v : T (valid Γ) := validity d
  -- The map back uses the new variable at the old type.
  have w := extendValid v (typeSides d).2
  have back : Mor (A :: Γ) (B :: Γ) var := by
    refine ⟨w,?_⟩
    intro i C h
    rw [varSub]
    cases i with
    | succ i => exact ⟨.lookup (Classical.choice w) (i := i+1) h⟩
    | zero =>
      simp at h
      subst C
      have eq := (weaken v (typeSides d).2 []).equal ⟨d⟩
      change T (tyEq (B :: Γ) (subst (fun i => var (i+1)) A) (subst (fun i => var (i+1)) B)) at eq
      rw [shiftVar,shiftVar] at eq
      exact ⟨.convert (.lookup (Classical.choice w) (i := 0) rfl) (.symmetric (Classical.choice eq))⟩
  have t := transport morClosed ((Route.root back).tel Ξ)
  rwa [telVar,liftsVar] at t

theorem conversion : Expected.conversion := by
  intro Γ A B h Ξ
  exact ⟨changeCtx (Classical.choice h) Ξ, changeCtx (.symmetric (Classical.choice h)) Ξ⟩

theorem envAt (s : List Expr) (i : Nat) (hi : i < s.length) : env 0 s i = s[i] := by
  induction s generalizing i with
  | nil => simp at hi
  | cons a s ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem idAgree (Γ : Ctx) : Agree Γ.length (env 0 (identity Γ)) var := by
  intro i hi
  rw [envAt _ _ (by simpa [identity] using hi)]
  simp [identity]

theorem unit : Expected.unit := by
  intro Γ v
  induction Γ with
  | nil => exact .nil v
  | cons A Γ ih =>
    obtain ⟨g,a⟩ := invertValid v
    have h := (liftOne (ih g) a (idAgree Γ)).1
    rw [varSub] at h
    have e : identity (A :: Γ) = extendSub (identity Γ) := by
      unfold identity extendSub
      rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.map_map]
      rfl
    rwa [e]

theorem nested {e C s} (d : T (has Γ e C)) (h : TypedSub base Δ Γ s) (t : List Expr) :
    inst (inst e s) t = inst e (compose s t) := by
  unfold inst
  rw [ss]
  apply substAgree d
  intro i hi
  rw [sizeSub h] at hi
  dsimp only
  rw [envAt _ _ hi, envAt (compose s t) i (by simpa [compose] using hi)]
  simp [compose,inst]

theorem composition : Expected.composition := by
  intro Γ Δ Θ s t h k
  induction h with
  | nil => exact .nil (toMor k).1
  | cons d a b ih =>
    apply TypedSub.cons ih a
    rw [← nested a d t]
    exact (reindex k []).has b

theorem laws : Expected.laws := by
  intro Γ Δ s h
  refine ⟨?_,?_,?_⟩
  · apply List.ext_getElem
    · simp [compose,identity,sizeSub h]
    · intro i _ hi
      simp [compose,identity,inst,subst,envAt _ _ hi]
  · induction h with
    | nil => rfl
    | @cons G s A a d _ b ih =>
      have e : inst a (identity Δ) = a := (substAgree b (idAgree Δ)).trans (varSub a)
      change inst a (identity Δ) :: compose s (identity Δ) = a :: s
      rw [e,ih]
  · intro Θ t k Φ u _
    induction h with
    | nil => rfl
    | @cons G s A a d _ b ih =>
      change inst (inst a t) u :: compose (compose s t) u =
        inst a (compose t u) :: compose s (compose t u)
      rw [nested b k,ih]
end PC2D1.FND04.TheoryT.C04_01
