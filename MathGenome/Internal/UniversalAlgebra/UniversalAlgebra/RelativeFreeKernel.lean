import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.AbsoluteTermAlgebra
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.GeneratedCongruences
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Kernels
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.QuotientAlgebra
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.SetAlgebras

universe u s w x

namespace UniversalAlgebra

variable {S : Signature.{u}} {X : Type u}

/-- Two terms are related if they agree under every assignment in every model of the class. -/
def relativeIdentityCongruence (K : NonemptyAlg.{u, u} S → Prop) (X : Type u) :
    Congruence (Term.algebra S X) := by
  refine Congruence.ofSetoid
    ⟨fun p q => ∀ A, K A → ∀ v : X → A.val.Carrier,
        p.eval A.val.algebra v = q.eval A.val.algebra v, ?_⟩ ?_
  · exact ⟨fun _ _ _ _ => rfl, fun h A hA v => (h A hA v).symm,
      fun hpq hqr A hA v => (hpq A hA v).trans (hqr A hA v)⟩
  · intro σ a b h A hA v
    exact congrArg (A.val.algebra.op σ) (funext fun i => h i A hA v)

theorem relativeIdentityCongruence_rel (K : NonemptyAlg.{u, u} S → Prop) (p q : Term S X) :
    relativeIdentityCongruence K X p q ↔
      ∀ A, K A → ∀ v : X → A.val.Carrier, p.eval A.val.algebra v = q.eval A.val.algebra v :=
  Iff.rfl

private def evaluationHom (A : NonemptyAlg.{u, u} S) (v : X → A.val.Carrier) :
    Hom (Term.algebra S X) A.val.algebra :=
  ⟨Term.eval A.val.algebra v, fun _ _ => rfl⟩

/-- The intersection is taken in the small type of congruences on the term algebra. -/
theorem relativeIdentityCongruence_eq_intersection (K : NonemptyAlg.{u, u} S → Prop)
    (X : Type u) :
    relativeIdentityCongruence K X =
      Congruence.intersection
        {θ | ∃ (A : NonemptyAlg.{u, u} S), K A ∧
          ∃ v : X → A.val.Carrier, θ = (evaluationHom A v).ker} := by
  apply Congruence.ext
  intro p q
  constructor
  · rintro h θ ⟨A, hA, v, rfl⟩
    exact h A hA v
  · intro h A hA v
    exact h (evaluationHom A v).ker ⟨A, hA, v, rfl⟩

theorem relativeIdentityCongruence_eq_total (K : NonemptyAlg.{u, u} S → Prop) (X : Type u)
    (h : ¬ ∃ A, K A ∧ Nonempty (X → A.val.Carrier)) :
    relativeIdentityCongruence K X = Congruence.total (Term.algebra S X) := by
  apply Congruence.ext
  intro p q
  exact ⟨fun _ => trivial, fun _ A hA v => (h ⟨A, hA, ⟨v⟩⟩).elim⟩

/-- The carrier obtained by identifying terms that agree in the class. -/
def RelativeFree (K : NonemptyAlg.{u, u} S → Prop) (X : Type u) : Type u :=
  Quotient (relativeIdentityCongruence K X).toSetoid

namespace RelativeFree

variable (K : NonemptyAlg.{u, u} S → Prop)

/-- The induced operations on the relative free quotient. -/
def algebra (X : Type u) : Algebra S (RelativeFree K X) :=
  (relativeIdentityCongruence K X).quotientAlgebra

/-- The canonical projection from the term algebra. -/
def quotientMap (X : Type u) : Hom (Term.algebra S X) (algebra K X) :=
  (relativeIdentityCongruence K X).quotientMap

theorem quotientMap_surjective (X : Type u) : Function.Surjective (quotientMap K X) :=
  (relativeIdentityCongruence K X).quotientMap_surjective

theorem quotientMap_eq_iff (p q : Term S X) :
    quotientMap K X p = quotientMap K X q ↔
      ∀ A, K A → ∀ v : X → A.val.Carrier, p.eval A.val.algebra v = q.eval A.val.algebra v :=
  (relativeIdentityCongruence K X).quotientMap_eq_iff p q

/-- The generating map sends each variable to the class of its variable term. -/
def generator {X : Type u} (x : X) : RelativeFree K X :=
  quotientMap K X (Term.variable x)

/-- Bundle the quotient in the category of nonempty algebras when the term algebra exists there. -/
def bundled (X : Type u) (h : Nonempty (Term S X)) : NonemptyAlg.{u, u} S :=
  ⟨⟨RelativeFree K X, algebra K X⟩, (relativeIdentityCongruence K X).quotient_nonempty h⟩

theorem one_element_of_no_evaluations (X : Type u) (hX : Nonempty (Term S X))
    (h : ¬ ∃ A, K A ∧ Nonempty (X → A.val.Carrier)) :
    Nonempty (RelativeFree K X) ∧ Subsingleton (RelativeFree K X) :=
  (relativeIdentityCongruence K X).quotient_one_element_of_total hX <| by
    rw [relativeIdentityCongruence_eq_total K X h]
    exact Congruence.total_rel (Term.algebra S X)

end RelativeFree

section SetModels

variable {S : Signature.{s}} {X : Type x}

/-- Agreement under every assignment in every member of the given class of set algebras. -/
def setRelativeIdentityCongruence (K : SetAlgClass.{s, w} S) (X : Type x) :
    Congruence (Term.algebra S X) := by
  refine Congruence.ofSetoid
    ⟨fun p q => ∀ A, K A → ∀ v : X → A.Carrier,
        p.eval A.algebra v = q.eval A.algebra v, ?_⟩ ?_
  · exact ⟨fun _ _ _ _ => rfl, fun h A hA v => (h A hA v).symm,
      fun hpq hqr A hA v => (hpq A hA v).trans (hqr A hA v)⟩
  · intro σ a b h A hA v
    exact congrArg (A.algebra.op σ) (funext fun i => h i A hA v)

theorem setRelativeIdentityCongruence_rel (K : SetAlgClass.{s, w} S) (p q : Term S X) :
    setRelativeIdentityCongruence K X p q ↔
      ∀ A, K A → ∀ v : X → A.Carrier, p.eval A.algebra v = q.eval A.algebra v :=
  Iff.rfl

private def setEvaluationHom (A : SetAlg.{s, w} S) (v : X → A.Carrier) :
    Hom (Term.algebra S X) A.algebra :=
  ⟨Term.eval A.algebra v, fun _ _ => rfl⟩

theorem setRelativeIdentityCongruence_eq_intersection (K : SetAlgClass.{s, w} S)
    (X : Type x) :
    setRelativeIdentityCongruence K X =
      Congruence.intersection
        {θ | ∃ (A : SetAlg.{s, w} S), K A ∧
          ∃ v : X → A.Carrier, θ = (setEvaluationHom A v).ker} := by
  apply Congruence.ext
  intro p q
  constructor
  · rintro h θ ⟨A, hA, v, rfl⟩
    exact h A hA v
  · intro h A hA v
    exact h (setEvaluationHom A v).ker ⟨A, hA, v, rfl⟩

theorem setRelativeIdentityCongruence_eq_total (K : SetAlgClass.{s, w} S) (X : Type x)
    (h : ¬ ∃ A, K A ∧ Nonempty (X → A.Carrier)) :
    setRelativeIdentityCongruence K X = Congruence.total (Term.algebra S X) := by
  apply Congruence.ext
  intro p q
  exact ⟨fun _ => trivial, fun _ A hA v => (h ⟨A, hA, ⟨v⟩⟩).elim⟩

/-- The quotient of the original term algebra by agreement in the class of set algebras. -/
def SetRelativeFree (K : SetAlgClass.{s, w} S) (X : Type x) : Type (max s x) :=
  Quotient (setRelativeIdentityCongruence K X).toSetoid

namespace SetRelativeFree

variable (K : SetAlgClass.{s, w} S)

def algebra (X : Type x) : Algebra S (SetRelativeFree K X) :=
  (setRelativeIdentityCongruence K X).quotientAlgebra

def quotientMap (X : Type x) : Hom (Term.algebra S X) (algebra K X) :=
  (setRelativeIdentityCongruence K X).quotientMap

theorem quotientMap_surjective (X : Type x) : Function.Surjective (quotientMap K X) :=
  (setRelativeIdentityCongruence K X).quotientMap_surjective

theorem quotientMap_eq_iff (p q : Term S X) :
    quotientMap K X p = quotientMap K X q ↔
      ∀ A, K A → ∀ v : X → A.Carrier, p.eval A.algebra v = q.eval A.algebra v :=
  (setRelativeIdentityCongruence K X).quotientMap_eq_iff p q

def generator {X : Type x} (a : X) : SetRelativeFree K X :=
  quotientMap K X (Term.variable a)

/-- A set-carried realization of the nonempty quotient when its term type is small. -/
noncomputable def bundled (X : Type x) [Small.{w} (Term S X)]
    (h : Nonempty (Term S X)) : SetAlg.{s, w} S :=
  letI : Small.{w} (SetRelativeFree K X) := small_quotient (setRelativeIdentityCongruence K X).toSetoid
  SetAlg.ofAlgebra (algebra K X) (h.map (quotientMap K X))

noncomputable def bundledIso (X : Type x) [Small.{w} (Term S X)]
    (h : Nonempty (Term S X)) : AlgIso (algebra K X) (bundled K X h).algebra :=
  letI : Small.{w} (SetRelativeFree K X) := small_quotient (setRelativeIdentityCongruence K X).toSetoid
  SetAlg.ofAlgebraIso (algebra K X) (h.map (quotientMap K X))

/-- The variable marking transported to the set-carried realization. -/
noncomputable def bundledGenerator {X : Type x} [Small.{w} (Term S X)]
    (h : Nonempty (Term S X)) (a : X) : (bundled K X h).Carrier :=
  (bundledIso K X h).toEquiv (generator K a)

theorem one_element_of_no_evaluations (X : Type x) (hX : Nonempty (Term S X))
    (h : ¬ ∃ A, K A ∧ Nonempty (X → A.Carrier)) :
    Nonempty (SetRelativeFree K X) ∧ Subsingleton (SetRelativeFree K X) :=
  (setRelativeIdentityCongruence K X).quotient_one_element_of_total hX <| by
    rw [setRelativeIdentityCongruence_eq_total K X h]
    exact Congruence.total_rel (Term.algebra S X)

end SetRelativeFree

namespace Term

private noncomputable def shrinkSignature (S : Signature.{s}) [Small.{w} S.Symbol] :
    Signature.{w} :=
  ⟨Shrink.{w} S.Symbol, fun σ => S.arity ((equivShrink S.Symbol).symm σ)⟩

private theorem shrinkSignature_arity (S : Signature.{s}) [Small.{w} S.Symbol] (σ : S.Symbol) :
    (shrinkSignature.{s, w} S).arity (equivShrink S.Symbol σ) = S.arity σ :=
  congrArg S.arity ((equivShrink S.Symbol).symm_apply_apply σ)

private noncomputable def shrinkLabels [Small.{w} S.Symbol] [Small.{w} X] :
    Term S X → Term (shrinkSignature.{s, w} S) (Shrink.{w} X)
  | .var a => .var (equivShrink X a)
  | .app σ children => .app (equivShrink S.Symbol σ)
      (fun i => shrinkLabels (children (Fin.cast (shrinkSignature_arity S σ) i)))

/-- Relabeling by small representatives of the symbols and variables embeds the original
term type in a small term type and preserves the order of the children. -/
theorem small_of_small_symbols_and_variables (S : Signature.{s}) (X : Type x)
    (hS : Small.{w} S.Symbol) (hX : Small.{w} X) : Small.{w} (Term S X) := by
  let _ : Small.{w} S.Symbol := hS
  let _ : Small.{w} X := hX
  apply small_of_injective (f := shrinkLabels.{s, w, x} (S := S) (X := X))
  intro p q
  induction p generalizing q with
  | var a =>
    cases q with
    | var b =>
      intro h
      exact congrArg Term.var ((equivShrink X).injective (Term.var.inj h))
    | app τ ts =>
      intro h
      cases h
  | app σ ts ih =>
    cases q with
    | var b =>
      intro h
      cases h
    | app τ us =>
      intro h
      have hs := (equivShrink S.Symbol).injective (Term.app.inj h).1
      subst τ
      have hc := eq_of_heq (Term.app.inj h).2
      congr 1
      funext i
      apply ih i
      simpa using congrFun hc (Fin.cast (shrinkSignature_arity S σ).symm i)

end Term
end SetModels
end UniversalAlgebra
