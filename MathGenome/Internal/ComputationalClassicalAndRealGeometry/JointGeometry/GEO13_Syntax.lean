import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax

namespace JointGeometry.OrderedRing

namespace Term

theorem eval_toPolynomial : Specs.GEO13_Syntax.EvalToPolynomial := by
  intro A R n _ _ ι x p
  unfold toPolynomial
  induction p with
  | const a => exact MvPolynomial.eval₂_C ι x a
  | var i => exact MvPolynomial.eval₂_X ι x i
  | add p q hp hq =>
      simp only [eval, MvPolynomial.eval₂_add, hp, hq]
  | mul p q hp hq =>
      simp only [eval, MvPolynomial.eval₂_mul, hp, hq]
  | neg p hp =>
      change MvPolynomial.eval₂Hom ι x (-(p.eval MvPolynomial.C MvPolynomial.X)) =
        -(p.eval ι x)
      rw [map_neg]
      exact congrArg Neg.neg hp

theorem toPolynomial_surjective : Specs.GEO13_Syntax.ToPolynomialSurjective := by
  intro A n _ p
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨.const a, rfl⟩
  | add p q hp hq =>
      obtain ⟨s, rfl⟩ := hp
      obtain ⟨t, rfl⟩ := hq
      exact ⟨s.add t, rfl⟩
  | mul_X p i hp =>
      obtain ⟨s, rfl⟩ := hp
      exact ⟨s.mul (.var i), rfl⟩

theorem eval_replace {A B R : Type*} {n m : ℕ} [Ring R]
    (p : Term A n) (c : A → Term B m) (s : Fin n → Term B m) (d : B → R)
    (x : Fin m → R) :
    (p.replace c s).eval d x = p.eval (fun a => (c a).eval d x) (fun i => (s i).eval d x) := by
  induction p <;> simp [replace, eval, *]

theorem eval_rename {A R : Type*} {n m : ℕ} [Ring R]
    (p : Term A n) (r : Fin n → Fin m) (d : A → R) (x : Fin m → R) :
    (p.rename r).eval d x = p.eval d (x ∘ r) := by
  rw [rename, eval_replace]
  rfl

end Term

namespace Formula

private theorem eval_liftSubstitution {B R : Type*} {n m : ℕ} [Ring R]
    (s : Fin n → Term B m) (d : B → R) (x : Fin m → R) (t : R) :
    (fun i => (liftSubstitution s i).eval d (Fin.snoc x t)) =
      Fin.snoc (fun i => (s i).eval d x) t := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [liftSubstitution, Term.eval]
  · simp [liftSubstitution, Term.eval_rename]

theorem interpret_replace : Specs.GEO13_Syntax.InterpretReplace := by
  intro A B R n m _ _ φ c s d x
  induction φ generalizing m with
  | atom sign p => simp [replace, interpret, Term.eval_replace]
  | falsum | verum => rfl
  | neg φ ih => simp [replace, interpret, ih]
  | conj φ ψ ihφ ihψ => simp [replace, interpret, ihφ, ihψ]
  | disj φ ψ ihφ ihψ => simp [replace, interpret, ihφ, ihψ]
  | ex φ ih =>
      simp only [replace, interpret]
      apply exists_congr
      intro t
      rw [ih, eval_liftSubstitution]
      simp only [Term.eval_rename, Fin.snoc_comp_castSucc]
  | all φ ih =>
      simp only [replace, interpret]
      apply forall_congr'
      intro t
      rw [ih, eval_liftSubstitution]
      simp only [Term.eval_rename, Fin.snoc_comp_castSucc]

theorem realize_subst : Specs.GEO13_Syntax.RealizeSubst := by
  intro A R n m _ _ _ φ s ι x
  exact interpret_replace φ Term.const s ι x

theorem realize_rename : Specs.GEO13_Syntax.RealizeRename := by
  intro A R n m _ _ _ φ r ι x
  exact realize_subst φ (Term.var ∘ r) ι x

theorem realize_withParameters : Specs.GEO13_Syntax.RealizeWithParameters := by
  intro A R k n _ _ _ φ ι a x
  rw [realize, withParameters, interpret_replace]
  have hparams : (fun b : A ⊕ Fin k =>
      (Sum.elim Term.const (Term.var ∘ Fin.castAdd n) b).eval ι (Fin.append a x)) =
      Sum.elim ι a := by
    funext b
    cases b <;> simp [Term.eval, Function.comp_apply]
  have hcoords : (fun i : Fin n =>
      ((Term.var ∘ Fin.natAdd k) i).eval ι (Fin.append a x)) = x := by
    funext i
    simp [Term.eval, Function.comp_apply]
  rw [hparams, hcoords]

theorem isQF_replace : Specs.GEO13_Syntax.IsQFReplace := by
  intro A B n m φ c s
  have h : (φ.replace c s).isQF = φ.isQF := by
    induction φ with
    | atom | falsum | verum | ex | all => rfl
    | neg φ ih => simpa only [replace, isQF] using ih s
    | conj φ ψ ihφ ihψ | disj φ ψ ihφ ihψ =>
      simp only [replace, isQF, ihφ s, ihψ s]
  simp only [IsQF, h]

end Formula

end JointGeometry.OrderedRing

namespace JointGeometry.GEO13_Syntax

open Specs.GEO13_Syntax

def termSyntax : TermType := @Specs.GEO13_Syntax.TermValue
def formulaSyntax : FormulaType := @Specs.GEO13_Syntax.FormulaValue
def signSyntax : SignType := @Specs.GEO13_Syntax.SignValue
def signHolds : SignHoldsType := @JointGeometry.OrderedRing.Sign.holds
def termEval : TermEvalType := @JointGeometry.OrderedRing.Term.eval
noncomputable def toPolynomial : ToPolynomialType := @JointGeometry.OrderedRing.Term.toPolynomial
def termReplace : TermReplaceType := @JointGeometry.OrderedRing.Term.replace
def termRename : TermRenameType := @JointGeometry.OrderedRing.Term.rename
def interpret : InterpretType := @JointGeometry.OrderedRing.Formula.interpret
def realize : RealizeType := @JointGeometry.OrderedRing.Formula.realize
def replace : ReplaceType := @JointGeometry.OrderedRing.Formula.replace
def subst : SubstType := @JointGeometry.OrderedRing.Formula.subst
def rename : RenameType := @JointGeometry.OrderedRing.Formula.rename
def withParameters : WithParametersType := @JointGeometry.OrderedRing.Formula.withParameters
def isQF : IsQFType := @JointGeometry.OrderedRing.Formula.IsQF
def isSemialgebraicOver : SemialgebraicOverType := @JointGeometry.OrderedRing.IsSemialgebraicOver
def isSemialgebraic : SemialgebraicType := @JointGeometry.OrderedRing.IsSemialgebraic
def graphOn : GraphOnType := @JointGeometry.OrderedRing.graphOn
def isSemialgebraicMap : SemialgebraicMapType := @JointGeometry.OrderedRing.IsSemialgebraicMap

end JointGeometry.GEO13_Syntax
