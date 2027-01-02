import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.GenT
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.LiftT

namespace PC2D1.FND04.TheoryT

set_option maxHeartbeats 4000000 in
/-- Only the raw annotated syntax is compared here. -/
theorem Form.uniqueData {h k xs ys t C E}
    (f : Form h xs t C) (g : Form k ys t E) : xs = ys ∧ C = E := by
  cases f <;> cases g <;> exact ⟨rfl, rfl⟩

private def Inversion : Judgment → Prop
  | .has Γ t (some B) => ∀ {h xs A}, Form h xs t (some A) →
      T (.valid Γ) ∧ (∀ i : Fin xs.length, T (Arg.check Γ xs[i])) ∧
      (A = B ∨ T (tyEq Γ A B))
  | _ => True

private theorem invert {j} (d : Deriv base j) : Inversion j := by
  induction d with
  | lookup => intro h xs A f; cases f
  | @form Γ k ys t C _ g v args =>
    cases C with
    | none => trivial
    | some B =>
      intro h xs A f
      obtain ⟨rfl, e⟩ := f.uniqueData g
      exact ⟨⟨v⟩, fun i => ⟨args i⟩, .inl (Option.some.inj e)⟩
  | convert _ e ih _ =>
    intro h xs A f
    obtain ⟨v, args, eq⟩ := ih f
    refine ⟨v, args, .inr ?_⟩
    rcases eq with rfl | p
    · exact ⟨e⟩
    · obtain ⟨q⟩ := p
      exact ⟨.transitive q e⟩
  | additional bad => exact False.elim bad
  | _ => trivial

theorem generationOrLiteral {Γ h xs t A B}
    (f : Form h xs t (some A)) (d : T (tm Γ t B)) :
    T (.valid Γ) ∧ (∀ i : Fin xs.length, T (Arg.check Γ xs[i])) ∧
      (A = B ∨ T (tyEq Γ A B)) := by
  obtain ⟨p⟩ := d
  exact invert p f

open Syntax Expr

/-- The two specializations of telescopic substitution used to form
the output types of unconverted rules. The second is for based J. -/
theorem generationOfInstantiation
    (single : ∀ {Γ A D t}, T (.valid Γ) → T (ty (A :: Γ) D) → T (tm Γ t A) →
      T (ty Γ (inst D [t])))
    (basedInst : ∀ {Γ A a D b q}, T (.valid Γ) → T (ty Γ A) → T (tm Γ a A) →
      T (ty (ident (up 1 A) (up 1 a) (var 0) :: A :: Γ) D) →
      T (tm Γ b A) → T (tm Γ q (ident A a b)) → T (ty Γ (inst D [q,b]))) :
    Expected.generationType := by
  intro Γ h xs t A B f d
  obtain ⟨v, args, e⟩ := generationOrLiteral f d
  refine ⟨v, args, ?_⟩
  rcases e with rfl | eq
  · suffices formed : T (ty Γ A) by
      obtain ⟨p⟩ := formed
      exact ⟨.reflexive p⟩
    obtain ⟨valid⟩ := v
    cases f with
    | lam X Y b =>
      refine ⟨.form trivial (.pi X Y) valid ?_⟩
      intro i
      match i with
      | ⟨0,_⟩ => exact Classical.choice (args 0)
      | ⟨1,_⟩ => exact Classical.choice (args 1)
    | app X Y g a => exact single ⟨valid⟩ (args 1) (args 3)
    | pair X Y a b =>
      refine ⟨.form trivial (.sigma X Y) valid ?_⟩
      intro i
      match i with
      | ⟨0,_⟩ => exact Classical.choice (args 0)
      | ⟨1,_⟩ => exact Classical.choice (args 1)
    | fst => exact args 0
    | snd X Y u =>
      have p : T (tm Γ (fst X Y u) X) :=
        ⟨.form trivial (.fst X Y u) valid (fun i => Classical.choice (args i))⟩
      exact single ⟨valid⟩ (args 1) p
    | refl X a =>
      refine ⟨.form trivial (.ident X a a) valid ?_⟩
      intro i
      match i with
      | ⟨0,_⟩ => exact Classical.choice (args 0)
      | ⟨1,_⟩ | ⟨2,_⟩ => exact Classical.choice (args 1)
    | based => exact basedInst ⟨valid⟩ (args 0) (args 1) (args 2) (args 4) (args 5)
    | star => exact ⟨.form trivial .unit valid (fun i => Fin.elim0 i)⟩
    | left X Y _ | right X Y _ =>
      refine ⟨.form trivial (.plus X Y) valid ?_⟩
      intro i
      match i with
      | ⟨0,_⟩ => exact Classical.choice (args 0)
      | ⟨1,_⟩ => exact Classical.choice (args 1)
    | zero | succ => exact ⟨.form trivial .nat valid (fun i => Fin.elim0 i)⟩
    | abort => exact single ⟨valid⟩ (args 0) (args 1)
    | unitRec => exact single ⟨valid⟩ (args 0) (args 2)
    | cases => exact single ⟨valid⟩ (args 2) (args 5)
    | natRec => exact single ⟨valid⟩ (args 0) (args 3)
    | treeRec => exact single ⟨valid⟩ (args 2) (args 4)
    | sup X Y _ _ =>
      refine ⟨.form trivial (.tree X Y) valid ?_⟩
      intro i
      match i with
      | ⟨0,_⟩ => exact Classical.choice (args 0)
      | ⟨1,_⟩ => exact Classical.choice (args 1)
    | cVoid | cUnit | cNat | cPlus | cPi | cSigma | cTree | cId =>
      exact ⟨.form trivial .univ valid (fun i => Fin.elim0 i)⟩
  · exact eq

open LiftT in
private theorem identityEnv {Γ} (v : T (.valid Γ)) : Mor Γ Γ (env 0 []) := by
  refine ⟨v, ?_⟩
  intro i A h
  rw [envNil, upZero]
  exact ⟨.lookup (Classical.choice v) h⟩

open LiftT in
private theorem consEnv {Γ Δ s A a}
    (m : Mor Γ Δ (env 0 s)) (t : T (tm Δ a (inst A s))) :
    Mor (A :: Γ) Δ (env 0 (a :: s)) := by
  refine ⟨m.1, ?_⟩
  intro i B h
  cases i with
  | zero =>
    simp at h
    subst B
    rw [show 0+1 = 1 from rfl, envUp]
    exact t
  | succ i =>
    rw [upMore (i+1), envUp]
    exact m.2 (i := i) (A := B) h

open LiftT in
private theorem singleEnv {Γ A a} (v : T (.valid Γ)) (t : T (tm Γ a A)) :
    Mor (A :: Γ) Γ (env 0 [a]) := by
  apply consEnv (identityEnv v)
  unfold inst
  rw [envNil, upZero]
  exact t

open LiftT in
theorem generation : Expected.generationType := by
  apply generationOfInstantiation
  · intro Γ A D t v hD ht
    exact (transport morClosed (.root (singleEnv v ht))).has hD
  · intro Γ A a D b q v _ _ hD hb hq
    have p : T (tm Γ q (inst (ident (up 1 A) (up 1 a) (var 0)) [b])) := by
      simp only [inst, ident, subst, envUp, envNil, upZero]
      exact hq
    exact (transport morClosed (.root (consEnv (singleEnv v hb) p))).has hD

end PC2D1.FND04.TheoryT
