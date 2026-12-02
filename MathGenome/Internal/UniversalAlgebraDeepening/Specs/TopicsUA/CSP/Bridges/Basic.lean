import Mathlib.Basic.Finite.Set
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Prod
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismImages
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Absorption

/-! Stable bridges and the correspondence with relations on the quotient algebras. -/

namespace TopicsUA.CSP.Bridges.Spec

open UniversalAlgebra

universe s u v w x

variable {S : Signature.{s}} {A : Type u} {B : Type v} {C : Type w} {D : Type x}
variable {M : Algebra S A} {N : Algebra S B} {P : Algebra S C} {Q : Algebra S D}

def congruenceGraph (σ : Congruence M) : Set (A × A) :=
  {p | σ p.1 p.2}

def ProperCongruence (σ : Congruence M) : Prop :=
  congruenceGraph σ ≠ Set.univ

def IsSaturated (σ : Congruence M) (τ : Congruence N) (U : Set (A × B)) : Prop :=
  ∀ ⦃a a' : A⦄ ⦃b b' : B⦄, σ a a' → τ b b' → (a, b) ∈ U → (a', b') ∈ U

def IsBridgeSaturated (σ : Congruence M) (τ : Congruence N)
    (R : Set ((A × A) × (B × B))) : Prop :=
  ∀ ⦃a₁ a₂ a₁' a₂' : A⦄ ⦃b₁ b₂ b₁' b₂' : B⦄,
    σ a₁ a₁' → σ a₂ a₂' → τ b₁ b₁' → τ b₂ b₂' →
    ((a₁, a₂), (b₁, b₂)) ∈ R → ((a₁', a₂'), (b₁', b₂')) ∈ R

def strictExtensions (σ : Congruence M) : Set (Set (A × A)) :=
  {U | AbsorptionSpec.compatible M M U ∧ IsSaturated σ σ U ∧ congruenceGraph σ ⊂ U}

def IsMinimalExtension (σ : Congruence M) (U : Set (A × A)) : Prop :=
  U ∈ strictExtensions σ ∧ ∀ V ∈ strictExtensions σ, V ⊆ U → U ⊆ V

def IsLeastExtension (σ : Congruence M) (U : Set (A × A)) : Prop :=
  IsLeast (strictExtensions σ) U

def IsIrreducible (σ : Congruence M) : Prop :=
  ProperCongruence σ ∧ ∃ U, IsLeastExtension σ U

def leftProjection (R : Set (A × B)) : Set A := Prod.fst '' R

def rightProjection (R : Set (A × B)) : Set B := Prod.snd '' R

def diagonal (R : Set ((A × A) × (B × B))) : Set (A × B) :=
  {p | ((p.1, p.1), (p.2, p.2)) ∈ R}

def IsBridge (σ : Congruence M) (τ : Congruence N)
    (R : Set ((A × A) × (B × B))) : Prop :=
  ProperCongruence σ ∧ ProperCongruence τ ∧
  AbsorptionSpec.compatible (M.prod M) (N.prod N) R ∧ IsBridgeSaturated σ τ R ∧
  congruenceGraph σ ⊂ leftProjection R ∧ congruenceGraph τ ⊂ rightProjection R ∧
  ∀ p q, (p, q) ∈ R → (σ p.1 p.2 ↔ τ q.1 q.2)

def IsReflexive (R : Set ((A × A) × (A × A))) : Prop :=
  Set.diagonal A ⊆ diagonal R

def HasFullDiagonal (R : Set ((A × A) × (B × B))) : Prop :=
  diagonal R = Set.univ

def IsPairwiseReflexive (R : Set (A × A)) (U : Set A) : Prop :=
  ∀ p ∈ U, (p, p) ∈ R

def commonRight (R : Set (A × B)) : Set (A × A) :=
  {p | ∃ b, (p.1, b) ∈ R ∧ (p.2, b) ∈ R}

def commonLeft (R : Set (A × B)) : Set (B × B) :=
  {q | ∃ a, (a, q.1) ∈ R ∧ (a, q.2) ∈ R}

def productHom (f : Hom M N) (g : Hom P Q) : Hom (M.prod P) (N.prod Q) where
  toFun p := (f p.1, g p.2)
  map_op' σ a := Prod.ext (f.map_op σ (fun i => (a i).1)) (g.map_op σ (fun i => (a i).2))

abbrev quotientPairMap (σ : Congruence M) (τ : Congruence N) :=
  productHom σ.quotientMap τ.quotientMap

abbrev quotientBridgeMap (σ : Congruence M) (τ : Congruence N) :=
  productHom (quotientPairMap σ σ) (quotientPairMap τ τ)

def graphCompatible (σ : Congruence M) : Prop :=
  AbsorptionSpec.compatible M M (congruenceGraph σ)

def graphSaturated (σ : Congruence M) : Prop :=
  IsSaturated σ σ (congruenceGraph σ)

def normalizeRight (σ : Congruence M) (τ : Congruence N)
    (R : Set ((A × A) × (B × B))) : Prop :=
  IsBridge σ τ R →
    IsBridge σ σ (commonRight R) ∧
      leftProjection (commonRight R) = leftProjection R ∧
      rightProjection (commonRight R) = leftProjection R ∧
      IsPairwiseReflexive (commonRight R) (leftProjection R) ∧
      diagonal (commonRight R) = commonRight (diagonal R) ∧
      (∀ p q, (p, q) ∈ commonRight R → (q, p) ∈ commonRight R)

def normalizeLeft (σ : Congruence M) (τ : Congruence N)
    (R : Set ((A × A) × (B × B))) : Prop :=
  IsBridge σ τ R →
    IsBridge τ τ (commonLeft R) ∧
      leftProjection (commonLeft R) = rightProjection R ∧
      rightProjection (commonLeft R) = rightProjection R ∧
      IsPairwiseReflexive (commonLeft R) (rightProjection R) ∧
      diagonal (commonLeft R) = commonLeft (diagonal R) ∧
      (∀ p q, (p, q) ∈ commonLeft R → (q, p) ∈ commonLeft R)

/-! Types and propositions for the bindings. -/

def congruenceGraphType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}, Congruence M → Set (A × A)

def congruencePredicateType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}, Congruence M → Prop

def saturatedType :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B},
    Congruence M → Congruence N → Set (A × B) → Prop

def bridgePredicateType :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B},
    Congruence M → Congruence N → Set ((A × A) × (B × B)) → Prop

def strictExtensionsType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}, Congruence M → Set (Set (A × A))

def extensionPredicateType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}, Congruence M → Set (A × A) → Prop

def leftProjectionType :=
  ∀ {A : Type u} {B : Type v}, Set (A × B) → Set A

def rightProjectionType :=
  ∀ {A : Type u} {B : Type v}, Set (A × B) → Set B

def diagonalType :=
  ∀ {A : Type u} {B : Type v}, Set ((A × A) × (B × B)) → Set (A × B)

def reflexiveType :=
  ∀ {A : Type u}, Set ((A × A) × (A × A)) → Prop

def fullDiagonalType :=
  ∀ {A : Type u} {B : Type v}, Set ((A × A) × (B × B)) → Prop

def pairwiseReflexiveType :=
  ∀ {A : Type u}, Set (A × A) → Set A → Prop

def commonRightType :=
  ∀ {A : Type u} {B : Type v}, Set (A × B) → Set (A × A)

def commonLeftType :=
  ∀ {A : Type u} {B : Type v}, Set (A × B) → Set (B × B)

def productHomType :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {C : Type w} {D : Type x}
    {M : Algebra S A} {N : Algebra S B} {P : Algebra S C} {Q : Algebra S D},
    Hom M N → Hom P Q → Hom (M.prod P) (N.prod Q)

def quotientPairMapType :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (σ : Congruence M) (τ : Congruence N),
    Hom (M.prod N) (σ.quotientAlgebra.prod τ.quotientAlgebra)

def quotientBridgeMapType :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (σ : Congruence M) (τ : Congruence N),
    Hom ((M.prod M).prod (N.prod N))
      ((σ.quotientAlgebra.prod σ.quotientAlgebra).prod (τ.quotientAlgebra.prod τ.quotientAlgebra))

def mem_congruenceGraphType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (σ : Congruence M) (a b : A),
    (a, b) ∈ congruenceGraph σ ↔ σ a b

def congruenceGraph_compatibleType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (σ : Congruence M),
    graphCompatible σ

def congruenceGraph_saturatedType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (σ : Congruence M),
    graphSaturated σ

def congruenceGraph_botType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u}
    (M : Algebra S A),
    congruenceGraph (⊥ : Congruence M) = Set.diagonal A

def productHom_surjectiveType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {C : Type w} {D : Type x}
    {M : Algebra S A} {N : Algebra S B} {P : Algebra S C} {Q : Algebra S D}
    {f : Hom M N} {g : Hom P Q}
    (_ : Function.Surjective f) (_ : Function.Surjective g),
    Function.Surjective (productHom f g)

def quotientPairMap_surjectiveType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (σ : Congruence M) (τ : Congruence N),
    Function.Surjective (quotientPairMap σ τ)

def quotientBridgeMap_surjectiveType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (σ : Congruence M) (τ : Congruence N),
    Function.Surjective (quotientBridgeMap σ τ)

def congruenceGraph_eq_preimageType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (σ : Congruence M),
    congruenceGraph σ = quotientPairMap σ σ ⁻¹' Set.diagonal _

def quotientImage_congruenceGraphType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (σ : Congruence M),
    quotientPairMap σ σ '' congruenceGraph σ = Set.diagonal _

def properCongruence_quotient_iffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (σ : Congruence M),
    ProperCongruence (⊥ : Congruence σ.quotientAlgebra) ↔ ProperCongruence σ

def IsSaturated_preimage_image_eqType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {σ : Congruence M} {τ : Congruence N}
    {U : Set (A × B)} (_ : IsSaturated σ τ U),
    quotientPairMap σ τ ⁻¹' (quotientPairMap σ τ '' U) = U

def isSaturated_preimageType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (σ : Congruence M) (τ : Congruence N)
    (U : Set (Quotient σ.toSetoid × Quotient τ.toSetoid)),
    IsSaturated σ τ (quotientPairMap σ τ ⁻¹' U)

def IsBridgeSaturated_preimage_image_eqType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))} (_ : IsBridgeSaturated σ τ R),
    quotientBridgeMap σ τ ⁻¹' (quotientBridgeMap σ τ '' R) = R

def isBridgeSaturated_preimageType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (σ : Congruence M) (τ : Congruence N)
    (R : Set ((Quotient σ.toSetoid × Quotient σ.toSetoid) ×
        (Quotient τ.toSetoid × Quotient τ.toSetoid))),
    IsBridgeSaturated σ τ (quotientBridgeMap σ τ ⁻¹' R)

def compatible_quotientPair_image_iffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {σ : Congruence M} {τ : Congruence N}
    {U : Set (A × B)} (_ : IsSaturated σ τ U),
    AbsorptionSpec.compatible σ.quotientAlgebra τ.quotientAlgebra (quotientPairMap σ τ '' U) ↔
      AbsorptionSpec.compatible M N U

def compatible_quotientBridge_image_iffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))} (_ : IsBridgeSaturated σ τ R),
    AbsorptionSpec.compatible (σ.quotientAlgebra.prod σ.quotientAlgebra)
      (τ.quotientAlgebra.prod τ.quotientAlgebra) (quotientBridgeMap σ τ '' R) ↔
      AbsorptionSpec.compatible (M.prod M) (N.prod N) R

def mem_strictExtensions_quotient_iffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (σ : Congruence M)
    (U : Set (Quotient σ.toSetoid × Quotient σ.toSetoid)),
    U ∈ strictExtensions (⊥ : Congruence σ.quotientAlgebra) ↔
      quotientPairMap σ σ ⁻¹' U ∈ strictExtensions σ

def isMinimalExtension_quotient_iffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (σ : Congruence M)
    (U : Set (Quotient σ.toSetoid × Quotient σ.toSetoid)),
    IsMinimalExtension (⊥ : Congruence σ.quotientAlgebra) U ↔
      IsMinimalExtension σ (quotientPairMap σ σ ⁻¹' U)

def isLeastExtension_quotient_iffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (σ : Congruence M)
    (U : Set (Quotient σ.toSetoid × Quotient σ.toSetoid)),
    IsLeastExtension (⊥ : Congruence σ.quotientAlgebra) U ↔
      IsLeastExtension σ (quotientPairMap σ σ ⁻¹' U)

def isIrreducible_quotient_iffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (σ : Congruence M),
    IsIrreducible (⊥ : Congruence σ.quotientAlgebra) ↔ IsIrreducible σ

def isLeastExtension_iff_eq_sInterType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    {σ : Congruence M} {U : Set (A × A)},
    IsLeastExtension σ U ↔ U ∈ strictExtensions σ ∧ U = ⋂₀ strictExtensions σ

def isIrreducible_iff_sInterType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (σ : Congruence M),
    IsIrreducible σ ↔ ProperCongruence σ ∧
      congruenceGraph σ ⊂ ⋂₀ strictExtensions σ

def isIrreducible_iff_finite_intersectionsType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    [Finite A] (σ : Congruence M),
    IsIrreducible σ ↔ ProperCongruence σ ∧
      ∀ F : Finset (Set (A × A)), (↑F : Set (Set (A × A))) ⊆ strictExtensions σ →
        ⋂₀ (↑F : Set (Set (A × A))) ≠ congruenceGraph σ

def mem_leftProjectionType : Prop :=
  ∀ {A : Type u} {B : Type v}
    {R : Set (A × B)} {a : A},
    a ∈ leftProjection R ↔ ∃ b, (a, b) ∈ R

def mem_rightProjectionType : Prop :=
  ∀ {A : Type u} {B : Type v}
    {R : Set (A × B)} {b : B},
    b ∈ rightProjection R ↔ ∃ a, (a, b) ∈ R

def leftProjection_compatibleType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {R : Set (A × B)} (_ : AbsorptionSpec.compatible M N R),
    IsSubuniverse M (leftProjection R)

def rightProjection_compatibleType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {R : Set (A × B)} (_ : AbsorptionSpec.compatible M N R),
    IsSubuniverse N (rightProjection R)

def diagonal_compatibleType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {R : Set ((A × A) × (B × B))}
    (_ : AbsorptionSpec.compatible (M.prod M) (N.prod N) R),
    AbsorptionSpec.compatible M N (diagonal R)

def IsBridge_leftProjection_mem_strictExtensionsType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))} (_ : IsBridge σ τ R),
    leftProjection R ∈ strictExtensions σ

def IsBridge_rightProjection_mem_strictExtensionsType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))} (_ : IsBridge σ τ R),
    rightProjection R ∈ strictExtensions τ

def diagonal_saturatedType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))} (_ : IsBridgeSaturated σ τ R),
    IsSaturated σ τ (diagonal R)

def IsBridge_diagonal_subdirectType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))} (_ : IsBridge σ τ R),
    AbsorptionSpec.subdirect (diagonal R)

def leftProjection_quotientBridge_preimageType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (σ : Congruence M) (τ : Congruence N)
    (R : Set ((Quotient σ.toSetoid × Quotient σ.toSetoid) ×
      (Quotient τ.toSetoid × Quotient τ.toSetoid))),
    leftProjection (quotientBridgeMap σ τ ⁻¹' R) =
      quotientPairMap σ σ ⁻¹' leftProjection R

def rightProjection_quotientBridge_preimageType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (σ : Congruence M) (τ : Congruence N)
    (R : Set ((Quotient σ.toSetoid × Quotient σ.toSetoid) ×
      (Quotient τ.toSetoid × Quotient τ.toSetoid))),
    rightProjection (quotientBridgeMap σ τ ⁻¹' R) =
      quotientPairMap τ τ ⁻¹' rightProjection R

def diagonal_quotientBridge_preimageType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (σ : Congruence M) (τ : Congruence N)
    (R : Set ((Quotient σ.toSetoid × Quotient σ.toSetoid) ×
      (Quotient τ.toSetoid × Quotient τ.toSetoid))),
    diagonal (quotientBridgeMap σ τ ⁻¹' R) = quotientPairMap σ τ ⁻¹' diagonal R

def leftProjection_quotientBridge_imageType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (σ : Congruence M) (τ : Congruence N)
    (R : Set ((A × A) × (B × B))),
    leftProjection (quotientBridgeMap σ τ '' R) =
      quotientPairMap σ σ '' leftProjection R

def rightProjection_quotientBridge_imageType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (σ : Congruence M) (τ : Congruence N)
    (R : Set ((A × A) × (B × B))),
    rightProjection (quotientBridgeMap σ τ '' R) =
      quotientPairMap τ τ '' rightProjection R

def diagonal_quotientBridge_imageType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))} (_ : IsBridgeSaturated σ τ R),
    diagonal (quotientBridgeMap σ τ '' R) = quotientPairMap σ τ '' diagonal R

def isBridge_quotient_preimage_iffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (σ : Congruence M) (τ : Congruence N)
    (R : Set ((Quotient σ.toSetoid × Quotient σ.toSetoid) ×
      (Quotient τ.toSetoid × Quotient τ.toSetoid))),
    IsBridge (⊥ : Congruence σ.quotientAlgebra) (⊥ : Congruence τ.quotientAlgebra) R ↔
      IsBridge σ τ (quotientBridgeMap σ τ ⁻¹' R)

def isBridge_quotient_image_iffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))} (_ : IsBridgeSaturated σ τ R),
    IsBridge (⊥ : Congruence σ.quotientAlgebra) (⊥ : Congruence τ.quotientAlgebra)
      (quotientBridgeMap σ τ '' R) ↔ IsBridge σ τ R

def hasFullDiagonal_quotient_preimage_iffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (σ : Congruence M) (τ : Congruence N)
    (R : Set ((Quotient σ.toSetoid × Quotient σ.toSetoid) ×
      (Quotient τ.toSetoid × Quotient τ.toSetoid))),
    HasFullDiagonal (quotientBridgeMap σ τ ⁻¹' R) ↔ HasFullDiagonal R

def hasFullDiagonal_quotient_image_iffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))} (_ : IsBridgeSaturated σ τ R),
    HasFullDiagonal (quotientBridgeMap σ τ '' R) ↔ HasFullDiagonal R

def commonRight_compatibleType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {R : Set (A × B)} (_ : AbsorptionSpec.compatible M N R),
    AbsorptionSpec.compatible M M (commonRight R)

def commonLeft_compatibleType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {R : Set (A × B)} (_ : AbsorptionSpec.compatible M N R),
    AbsorptionSpec.compatible N N (commonLeft R)

def commonRight_symmetricType : Prop :=
  ∀ {A : Type u} {B : Type v}
    {R : Set (A × B)} {p q : A},
    (p, q) ∈ commonRight R → (q, p) ∈ commonRight R

def commonLeft_symmetricType : Prop :=
  ∀ {A : Type u} {B : Type v}
    {R : Set (A × B)} {p q : B},
    (p, q) ∈ commonLeft R → (q, p) ∈ commonLeft R

def commonRight_pairwiseReflexiveType : Prop :=
  ∀ {A : Type u} {B : Type v}
    (R : Set (A × B)),
    IsPairwiseReflexive (commonRight R) (leftProjection R)

def commonLeft_pairwiseReflexiveType : Prop :=
  ∀ {A : Type u} {B : Type v}
    (R : Set (A × B)),
    IsPairwiseReflexive (commonLeft R) (rightProjection R)

def leftProjection_commonRightType : Prop :=
  ∀ {A : Type u} {B : Type v}
    (R : Set (A × B)),
    leftProjection (commonRight R) = leftProjection R

def rightProjection_commonRightType : Prop :=
  ∀ {A : Type u} {B : Type v}
    (R : Set (A × B)),
    rightProjection (commonRight R) = leftProjection R

def rightProjection_commonLeftType : Prop :=
  ∀ {A : Type u} {B : Type v}
    (R : Set (A × B)),
    rightProjection (commonLeft R) = rightProjection R

def leftProjection_commonLeftType : Prop :=
  ∀ {A : Type u} {B : Type v}
    (R : Set (A × B)),
    leftProjection (commonLeft R) = rightProjection R

def normalizeRightType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))},
    normalizeRight σ τ R

def normalizeLeftType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))},
    normalizeLeft σ τ R

def HasFullDiagonal_commonRightType : Prop :=
  ∀ {A : Type u}
    {R : Set ((A × A) × (A × A))}
    (_ : HasFullDiagonal R),
    HasFullDiagonal (commonRight R)

def HasFullDiagonal_commonLeftType : Prop :=
  ∀ {A : Type u}
    {R : Set ((A × A) × (A × A))}
    (_ : HasFullDiagonal R),
    HasFullDiagonal (commonLeft R)

end TopicsUA.CSP.Bridges.Spec
