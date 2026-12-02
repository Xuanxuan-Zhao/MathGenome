import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Instances
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.TermSyntax

namespace TopicsUA.CSP.Specs

universe u v w

set_option linter.checkUnivs false

def PreservesType :=
  ∀ {A : Type v} {ι : Type w} {n : Nat}, ((Fin n → A) → A) → Set (ι → A) → Prop

def preserves : PreservesType.{v, w} :=
  fun {A ι n} f R => ∀ rows : Fin n → (ι → A),
    (∀ i, rows i ∈ R) → (fun j => f (fun i => rows i j)) ∈ R

def PreservesProjection : Prop :=
  ∀ {A : Type v} {ι : Type w} {n : Nat} (R : Set (ι → A)) (i : Fin n),
    preserves (fun x => x i) R

def PreservesComp : Prop :=
  ∀ {A : Type v} {ι : Type w} {m n : Nat} {R : Set (ι → A)}
    {f : (Fin m → A) → A} {g : Fin m → ((Fin n → A) → A)},
    preserves f R → (∀ i, preserves (g i) R) → preserves (fun x => f (fun i => g i x)) R

def PreservesNullary : Prop :=
  ∀ {A : Type v} {n : Nat} (_hn : 0 < n) (f : (Fin n → A) → A) (R : Set (Fin 0 → A)),
    preserves f R

def IsPolymorphismType :=
  ∀ {L : Signature.{u}} (D : Template.{u, v} L) {n : Nat}, ((Fin n → D.Carrier) → D.Carrier) → Prop

def isPolymorphism : IsPolymorphismType.{u, v} :=
  fun {L} D {n} f => 0 < n ∧ ∀ s : L.Symbol, preserves f (D.Rel s)

def PolymorphismIffIsHom : Prop :=
  ∀ {L : Signature.{u}} (D : Template.{u, v} L) {n : Nat} (f : (Fin n → D.Carrier) → D.Carrier),
    isPolymorphism D f ↔ 0 < n ∧ isHom (power D.toRelStructure n) D.toRelStructure f

def PolymorphismProjection : Prop :=
  ∀ {L : Signature.{u}} (D : Template.{u, v} L) {n : Nat} (i : Fin n),
    isPolymorphism D (fun x => x i)

def PolymorphismComp : Prop :=
  ∀ {L : Signature.{u}} (D : Template.{u, v} L) {m n : Nat}
    {f : (Fin m → D.Carrier) → D.Carrier} {g : Fin m → ((Fin n → D.Carrier) → D.Carrier)},
    isPolymorphism D f → (∀ i, isPolymorphism D (g i)) →
      isPolymorphism D (fun x => f (fun i => g i x))

def PolymorphismSignatureType :=
  ∀ {L : Signature.{u}}, Template.{u, v} L → UniversalAlgebra.Signature.{v}

def polymorphismSignature : PolymorphismSignatureType.{u, v} :=
  fun D => {
    Symbol := Σ n : Nat, {f : (Fin n → D.Carrier) → D.Carrier // isPolymorphism D f}
    arity := Sigma.fst
  }

def PolymorphismSignatureArityPos : Prop :=
  ∀ {L : Signature.{u}} (D : Template.{u, v} L) (s : (polymorphismSignature D).Symbol),
    0 < (polymorphismSignature D).arity s

def PolymorphismAlgebraType :=
  ∀ {L : Signature.{u}} (D : Template.{u, v} L),
    UniversalAlgebra.Algebra (polymorphismSignature D) D.Carrier

def polymorphismAlgebra : PolymorphismAlgebraType.{u, v} :=
  fun _ => { op := fun s => s.2.val }

def TermIsPolymorphism : Prop :=
  ∀ {L : Signature.{u}} (D : Template.{u, v} L) {n : Nat} (_hn : 0 < n)
    (t : UniversalAlgebra.Term (polymorphismSignature D) (Fin n)),
    isPolymorphism D (fun x => t.eval (polymorphismAlgebra D) x)

def PolymorphismIffExistsTerm : Prop :=
  ∀ {L : Signature.{u}} (D : Template.{u, v} L) {n : Nat} (_hn : 0 < n)
    (f : (Fin n → D.Carrier) → D.Carrier),
    isPolymorphism D f ↔
      ∃ t : UniversalAlgebra.Term (polymorphismSignature D) (Fin n),
        (fun x => t.eval (polymorphismAlgebra D) x) = f

end TopicsUA.CSP.Specs
