import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.Transfer
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D05_01

namespace JointAnalysis.Loeb.Transfer
open Filter
universe u

theorem termTransfer (U : Ultrafilter ℕ) {Γ : Context.{u}} {X : Type u}
    (t : Term Γ X) (e : ℕ → Env Γ) :
    t.evalStar (liftEnv U e) = starMk U (fun i => t.eval (e i)) := by
  induction t with
  | var => rfl
  | const => rfl
  | app f t hf ht =>
    simp only [Term.evalStar, Term.eval, hf, ht, application]

private theorem pushLift (U : Ultrafilter ℕ) {Γ : Context.{u}} {X : Type u}
    (e : ℕ → Env Γ) (x : ℕ → X) :
    pushStar (liftEnv U e) (starMk U x) = liftEnv U (fun i => push (e i) (x i)) := by
  funext Y v
  cases v <;> rfl

private theorem largeNot (U : Ultrafilter ℕ) (p : ℕ → Prop) :
    (¬ Large U p) ↔ Large U (fun i => ¬ p i) :=
  (Ultrafilter.eventually_not (f := U) (p := p)).symm

private theorem largeAnd (U : Ultrafilter ℕ) (p q : ℕ → Prop) :
    (Large U p ∧ Large U q) ↔ Large U (fun i => p i ∧ q i) :=
  eventually_and.symm

private theorem existsTransfer (U : Ultrafilter ℕ) {X : Type u} [Nonempty X]
    (P : Star U X → Prop) (p : ℕ → X → Prop)
    (h : ∀ x : ℕ → X, P (starMk U x) ↔ Large U (fun i => p i (x i))) :
    (∃ x, P x) ↔ Large U (fun i => ∃ x, p i x) := by
  classical
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := representative U X z
    have hx : ∀ᶠ i in (U : Filter ℕ), p i (x i) := (h x).mp hz
    exact hx.mono fun i hi => ⟨x i, hi⟩
  · intro hp
    have pick : ∀ i, ∃ x, (∃ y, p i y) → p i x := by
      intro i
      by_cases hi : ∃ y, p i y
      · obtain ⟨y, hy⟩ := hi
        exact ⟨y, fun _ => hy⟩
      · exact ⟨Classical.arbitrary X, fun h' => (hi h').elim⟩
    choose x hx using pick
    change ∀ᶠ i in (U : Filter ℕ), ∃ y, p i y at hp
    exact ⟨starMk U x, (h x).mpr (hp.mono hx)⟩

theorem los (U : Ultrafilter ℕ) {Γ : Context.{u}} (p : Formula Γ) (e : ℕ → Env Γ) :
    p.evalStar (liftEnv U e) ↔ Large U (fun i => p.eval (e i)) := by
  induction p with
  | eq s t =>
    simp only [Formula.evalStar, Formula.eval, termTransfer, mkEq]
  | rel r t =>
    simp only [Formula.evalStar, Formula.eval, termTransfer]
    exact Iff.rfl
  | mem t a =>
    simp only [Formula.evalStar, Formula.eval, termTransfer, membership]
  | neg p ih =>
    simp only [Formula.evalStar, Formula.eval, ih, largeNot]
  | conj p q hp hq =>
    simp only [Formula.evalStar, Formula.eval, hp, hq, largeAnd]
  | ex X p ih =>
    simp only [Formula.evalStar, Formula.eval]
    apply existsTransfer
    intro x
    rw [pushLift]
    exact ih _

theorem guarded (U : Ultrafilter ℕ) {Γ : Context.{u}} {X : Type u} [Nonempty X]
    (p : Formula (Extend Γ X)) (e : ℕ → Env Γ) (A : ℕ → Set X) :
    ((∃ x ∈ realize (starMk U A), p.evalStar (pushStar (liftEnv U e) x)) ↔
      Large U (fun i => ∃ x ∈ A i, p.eval (push (e i) x))) ∧
    ((∀ x ∈ realize (starMk U A), p.evalStar (pushStar (liftEnv U e) x)) ↔
      Large U (fun i => ∀ x ∈ A i, p.eval (push (e i) x))) := by
  have aux (q : Formula (Extend Γ X)) :
      (∃ x ∈ realize (starMk U A), q.evalStar (pushStar (liftEnv U e) x)) ↔
        Large U (fun i => ∃ x ∈ A i, q.eval (push (e i) x)) := by
    apply existsTransfer
    intro x
    rw [membership, pushLift, los, largeAnd]
  refine ⟨aux p, ?_⟩
  have h := (not_congr (aux (.neg p))).trans (largeNot U _)
  simpa only [Formula.evalStar, Formula.eval, not_exists, not_and, not_not] using h

theorem sumTransfer (U : Ultrafilter ℕ) {X : Type u} [AddMonoid X] (l : ℕ → List X) :
    listSum (starMk U l) = starMk U (fun i => (l i).sum) := by
  rfl

end JointAnalysis.Loeb.Transfer
