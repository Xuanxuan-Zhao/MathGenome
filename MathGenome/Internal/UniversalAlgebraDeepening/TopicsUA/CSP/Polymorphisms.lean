import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.TermSyntax

namespace TopicsUA.CSP

universe u v w

/-- Applying an operation coordinatewise to tuples in a relation stays in the relation. -/
def Preserves {A : Type v} {ι : Type w} {n : Nat} (f : (Fin n → A) → A)
    (R : Set (ι → A)) : Prop :=
  ∀ rows : Fin n → ι → A, (∀ i, rows i ∈ R) → (fun j => f (fun i => rows i j)) ∈ R

namespace Preserves

variable {A : Type v} {ι : Type w} {m n : Nat}

theorem projection (R : Set (ι → A)) (i : Fin n) : Preserves (fun x => x i) R :=
  fun _ hrows => hrows i

theorem comp {R : Set (ι → A)} {f : (Fin m → A) → A}
    {g : Fin m → ((Fin n → A) → A)} (hf : Preserves f R) (hg : ∀ i, Preserves (g i) R) :
    Preserves (fun x => f (fun i => g i x)) R := by
  intro rows hrows
  exact hf (fun i j => g i (fun k => rows k j)) (fun i => hg i rows hrows)

theorem nullary (hn : 0 < n) (f : (Fin n → A) → A) (R : Set (Fin 0 → A)) :
    Preserves f R := by
  intro rows hrows
  let i : Fin n := ⟨0, hn⟩
  have heq : (fun j => f (fun k => rows k j)) = rows i := by
    funext j
    exact Fin.elim0 j
  rw [heq]
  exact hrows i

end Preserves

namespace Template

variable {L : Signature.{u}} (D : Template.{u, v} L) {m n : Nat}

/-- A positive-arity operation preserving each basic relation of the template. -/
def IsPolymorphism (f : (Fin n → D.Carrier) → D.Carrier) : Prop :=
  0 < n ∧ ∀ s, Preserves f (D.Rel s)

theorem isPolymorphism_iff_isHom (f : (Fin n → D.Carrier) → D.Carrier) :
    D.IsPolymorphism f ↔
      0 < n ∧ (D.toRelStructure.power n).IsHom D.toRelStructure f := by
  constructor
  · rintro ⟨hn, hf⟩
    refine ⟨hn, ?_⟩
    intro s x hx
    exact hf s (fun i j => x j i) hx
  · rintro ⟨hn, hf⟩
    refine ⟨hn, fun s rows hrows => ?_⟩
    exact hf s (fun j i => rows i j) hrows

theorem isPolymorphism_projection (i : Fin n) : D.IsPolymorphism (fun x => x i) :=
  ⟨Nat.zero_lt_of_lt i.isLt, fun s => Preserves.projection (D.Rel s) i⟩

theorem isPolymorphism_comp {f : (Fin m → D.Carrier) → D.Carrier}
    {g : Fin m → ((Fin n → D.Carrier) → D.Carrier)}
    (hf : D.IsPolymorphism f) (hg : ∀ i, D.IsPolymorphism (g i)) :
    D.IsPolymorphism (fun x => f (fun i => g i x)) :=
  ⟨(hg ⟨0, hf.1⟩).1, fun s => (hf.2 s).comp (fun i => (hg i).2 s)⟩

/-- The algebraic signature has one symbol for each positive-arity polymorphism. -/
def polymorphismSignature : UniversalAlgebra.Signature.{v} where
  Symbol := Σ n : Nat, {f : (Fin n → D.Carrier) → D.Carrier // D.IsPolymorphism f}
  arity := Sigma.fst

theorem polymorphismSignature_arity_pos (s : D.polymorphismSignature.Symbol) :
    0 < D.polymorphismSignature.arity s :=
  s.2.property.1

/-- Each polymorphism symbol acts by its named operation on the template domain. -/
def polymorphismAlgebra : UniversalAlgebra.Algebra D.polymorphismSignature D.Carrier where
  op s := s.2.val

theorem term_isPolymorphism (_hn : 0 < n)
    (t : UniversalAlgebra.Term D.polymorphismSignature (Fin n)) :
    D.IsPolymorphism (fun x => t.eval D.polymorphismAlgebra x) := by
  induction t with
  | var i => exact D.isPolymorphism_projection i
  | app s _ ih =>
      have hs : D.IsPolymorphism (D.polymorphismAlgebra.op s) := s.2.property
      simpa only [UniversalAlgebra.Term.eval_app] using D.isPolymorphism_comp hs ih

theorem isPolymorphism_iff_exists_term (hn : 0 < n) (f : (Fin n → D.Carrier) → D.Carrier) :
    D.IsPolymorphism f ↔
      ∃ t : UniversalAlgebra.Term D.polymorphismSignature (Fin n),
        (fun x => t.eval D.polymorphismAlgebra x) = f := by
  constructor
  · intro hf
    let s : D.polymorphismSignature.Symbol := ⟨n, ⟨f, hf⟩⟩
    exact ⟨.app s UniversalAlgebra.Term.var, rfl⟩
  · rintro ⟨t, rfl⟩
    exact D.term_isPolymorphism hn t

end Template
end TopicsUA.CSP
