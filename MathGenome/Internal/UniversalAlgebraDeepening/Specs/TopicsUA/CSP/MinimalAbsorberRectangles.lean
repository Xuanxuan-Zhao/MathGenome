import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Absorption

/-! Independent specifications for CS12, minimal absorbers in linked relations. -/

namespace TopicsUA.CSP.MinimalAbsorberRectanglesSpec

open UniversalAlgebra AbsorptionSpec

universe s u v

def disjointOrEqual : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {C D : Set A},
    minimalAbsorber M C → minimalAbsorber M D → Disjoint C D ∨ C = D

def minimalInAbsorber : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {C : Set A}
    (hC : IsSubuniverse M C) {D : Set C},
    absorbs M C → minimalAbsorber hC.algebra D → minimalAbsorber M (Subtype.val '' D)

def subdirectRestriction : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} {R : Set (A × B)} {C : Set A} {D : Set B},
    compatible M N R → subdirect R → minimalAbsorber M C → minimalAbsorber N D →
    (R ∩ (C ×ˢ D)).Nonempty →
    subdirect {p : C × D | (p.1.val, p.2.val) ∈ R}

def minimalRectangle : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}
    [Finite A] [Finite B] {M : Algebra S A} {N : Algebra S B}
    {R : Set (A × B)} {C : Set A} {D : Set B} (hR : compatible M N R),
    idempotentAlgebra M → idempotentAlgebra N → commonTaylor M N →
    subdirect R → linked R → minimalAbsorber M C → minimalAbsorber N D →
    (R ∩ (C ×ˢ D)).Nonempty →
    C ×ˢ D ⊆ R ∧ minimalAbsorber hR.algebra {p : R | p.val ∈ C ×ˢ D}

def walkThroughMinimalAbsorbers : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}
    [Finite A] [Finite B] {M : Algebra S A} {N : Algebra S B} {R : Set (A × B)},
    compatible M N R → idempotentAlgebra M → idempotentAlgebra N → commonTaylor M N →
    subdirect R → linked R →
    let inMinimal : A ⊕ B → Prop :=
      Sum.elim (fun a => ∃ C : Set A, minimalAbsorber M C ∧ a ∈ C)
        (fun b => ∃ D : Set B, minimalAbsorber N D ∧ b ∈ D)
    ∀ a b : A ⊕ B, inMinimal a → inMinimal b →
      ∃ p : (bipartiteGraph R).Walk a b, ∀ z ∈ p.support, inMinimal z

def neighboringMinimalAbsorbers : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}
    [Finite A] [Finite B] {M : Algebra S A} {N : Algebra S B} {R : Set (A × B)},
    compatible M N R → idempotentAlgebra M → idempotentAlgebra N → commonTaylor M N →
    subdirect R → linked R →
    (∀ C : Set A, minimalAbsorber M C →
      ∃ D : Set B, minimalAbsorber N D ∧ C ×ˢ D ⊆ R) ∧
    (∀ D : Set B, minimalAbsorber N D →
      ∃ C : Set A, minimalAbsorber M C ∧ C ×ˢ D ⊆ R)

end TopicsUA.CSP.MinimalAbsorberRectanglesSpec
