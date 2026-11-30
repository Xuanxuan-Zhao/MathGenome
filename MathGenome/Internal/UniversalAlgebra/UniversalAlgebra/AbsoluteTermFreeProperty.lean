import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.AbsoluteTermFreeProperty
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.AbsoluteTermAlgebra
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.EvaluationNaturality

universe s x y u v

namespace UniversalAlgebra

variable {S : Signature.{s}} {X : Type x} {Y : Type y}
  {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}

/-- Every assignment into a member of the class has a unique homomorphic extension. -/
def IsFreeOn (K : NonemptyAlg.{s, v} S → Prop) (F : Algebra S A) (generators : X → A) :
    Prop :=
  ∀ C : NonemptyAlg S, K C → ∀ assignment : X → C.val.Carrier,
    ∃! h : Hom F C.val.algebra, ∀ x, h (generators x) = assignment x

namespace Term

/-- Evaluation is a homomorphism from the absolute term algebra. -/
def evalHom (M : Algebra S A) (assignment : X → A) : Hom (Term.algebra S X) M where
  toFun := Term.eval M assignment
  map_op' _ _ := rfl

@[simp]
theorem evalHom_apply (M : Algebra S A) (assignment : X → A) (t : Term S X) :
    evalHom M assignment t = Term.eval M assignment t := rfl

@[simp]
theorem evalHom_variable (M : Algebra S A) (assignment : X → A) (x : X) :
    evalHom M assignment (Term.variable x) = assignment x := rfl

/-- Restrict a homomorphism out of the term algebra to its variable leaves. -/
def restrictHom (h : Hom (Term.algebra S X) M) (x : X) : A := h (Term.variable x)

/-- Rename the variable leaves and keep every operation symbol. -/
def renameHom (rename : X → Y) : Hom (Term.algebra S X) (Term.algebra S Y) :=
  evalHom (Term.algebra S Y) (Term.variable ∘ rename)

@[simp]
theorem renameHom_variable (rename : X → Y) (x : X) :
    renameHom (S := S) rename (Term.variable x) = Term.variable (rename x) := rfl

/-- Homomorphisms from the term algebra are determined by their values on variables. -/
theorem hom_ext {f g : Hom (Term.algebra S X) M}
    (agree : ∀ x, f (Term.variable x) = g (Term.variable x)) : f = g := by
  apply Hom.ext
  intro t
  induction t with
  | var x => exact agree x
  | app σ children ih =>
    change f ((Term.algebra S X).op σ children) = g ((Term.algebra S X).op σ children)
    rw [f.map_op, g.map_op]
    exact congrArg (M.op σ) (funext ih)

theorem evalHom_unique (M : Algebra S A) (assignment : X → A) :
    (∀ x, evalHom M assignment (Term.variable x) = assignment x) ∧
      ∀ h : Hom (Term.algebra S X) M,
        (∀ x, h (Term.variable x) = assignment x) → h = evalHom M assignment :=
  ⟨evalHom_variable M assignment, fun _ extendsAssignment => hom_ext extendsAssignment⟩

theorem existsUnique_extension (M : Algebra S A) (assignment : X → A) :
    ∃! h : Hom (Term.algebra S X) M, ∀ x, h (Term.variable x) = assignment x :=
  ⟨evalHom M assignment, (evalHom_unique M assignment).1,
    (evalHom_unique M assignment).2⟩

theorem restrictHom_bijective : Function.Bijective (restrictHom (X := X) (M := M)) := by
  constructor
  · intro f g h
    exact hom_ext (congrFun h)
  · intro assignment
    exact ⟨evalHom M assignment, funext (evalHom_variable M assignment)⟩

theorem evalHom_natural_target (h : Hom M N) (assignment : X → A) :
    h.comp (evalHom M assignment) = evalHom N (h ∘ assignment) :=
  Hom.ext (Hom.map_eval h assignment)

theorem evalHom_natural_variables (M : Algebra S A) (assignment : Y → A) (rename : X → Y) :
    (evalHom M assignment).comp (renameHom rename) = evalHom M (assignment ∘ rename) := by
  apply hom_ext
  intro x
  rfl

theorem isFreeOn (K : NonemptyAlg.{s, v} S → Prop) :
    IsFreeOn K (Term.algebra S X) Term.variable :=
  fun C _ assignment => existsUnique_extension C.val.algebra assignment

end Term

private theorem existsUnique_algIso_of_extensions {i : X → A} {j : X → B}
    (forward : ∃! f : Hom M N, ∀ x, f (i x) = j x)
    (backward : ∃ g : Hom N M, ∀ x, g (j x) = i x)
    (source : ∃! f : Hom M M, ∀ x, f (i x) = i x)
    (target : ∃! g : Hom N N, ∀ x, g (j x) = j x) :
    ∃! e : AlgIso M N, ∀ x, e (i x) = j x := by
  obtain ⟨f, hf, uniqueForward⟩ := forward
  obtain ⟨g, hg⟩ := backward
  have gf : g.comp f = Hom.id M := source.unique
    (fun x => show g (f (i x)) = i x by rw [hf, hg]) (fun _ => rfl)
  have fg : f.comp g = Hom.id N := target.unique
    (fun x => show f (g (j x)) = j x by rw [hg, hf]) (fun _ => rfl)
  let iso : AlgIso M N :=
    { toEquiv :=
        { toFun := f
          invFun := g
          left_inv := fun a => DFunLike.congr_fun gf a
          right_inv := fun b => DFunLike.congr_fun fg b }
      map_op' := f.map_op' }
  refine ⟨iso, hf, ?_⟩
  intro e he
  have hom_eq : e.toHom = f := uniqueForward e.toHom he
  have equiv_eq : e.toEquiv = iso.toEquiv :=
    Equiv.ext (fun a => DFunLike.congr_fun hom_eq a)
  suffices ∀ e₁ e₂ : AlgIso M N, e₁.toEquiv = e₂.toEquiv → e₁ = e₂ from this e iso equiv_eq
  rintro ⟨e₁, map₁⟩ ⟨e₂, map₂⟩ h
  change e₁ = e₂ at h
  cases h
  rfl

/-- Two members of a class free on the same variables are uniquely isomorphic
by an isomorphism carrying their marked generators to each other. -/
theorem IsFreeOn.existsUnique_algIso {K : NonemptyAlg.{s, u} S → Prop}
    {F G : NonemptyAlg.{s, u} S} {i : X → F.val.Carrier} {j : X → G.val.Carrier}
    (inF : K F) (inG : K G) (freeF : IsFreeOn K F.val.algebra i)
    (freeG : IsFreeOn K G.val.algebra j) :
    ∃! e : AlgIso F.val.algebra G.val.algebra, ∀ x, e (i x) = j x :=
  existsUnique_algIso_of_extensions (freeF G inG j) (freeG F inF i).exists
    (freeF F inF i) (freeG G inG j)

/-- The nonempty term algebra is uniquely isomorphic to any absolutely free
algebra on the same variables through its specified marking. -/
theorem Term.existsUnique_algIso {F : NonemptyAlg.{s, u} S} (i : X → F.val.Carrier)
    (hTerm : Nonempty (Term S X))
    (freeIntoTerms : IsFreeOn (fun _ : NonemptyAlg.{s, max s x} S => True) F.val.algebra i)
    (freeIntoCarrier : IsFreeOn (fun _ : NonemptyAlg.{s, u} S => True) F.val.algebra i) :
    ∃! e : AlgIso (Term.algebra S X) F.val.algebra, ∀ x, e (Term.variable x) = i x := by
  let T : NonemptyAlg.{s, max s x} S := ⟨⟨Term S X, Term.algebra S X⟩, hTerm⟩
  exact existsUnique_algIso_of_extensions (Term.existsUnique_extension F.val.algebra i)
    (freeIntoTerms T trivial Term.variable).exists
    (Term.existsUnique_extension (Term.algebra S X) Term.variable)
    (freeIntoCarrier F trivial i)

end UniversalAlgebra
