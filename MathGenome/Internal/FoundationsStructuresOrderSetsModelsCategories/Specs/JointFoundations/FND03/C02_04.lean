import Mathlib.ModelTheory.DirectLimit
import Mathlib.ModelTheory.ElementaryMaps

open FirstOrder FirstOrder.Language
universe u v w t u' v' z
namespace Specs.JointFoundations.FND03

def elementaryDirectedLimit_type : Prop :=
  ∀ {L : Language.{u,v}} {ι : Type t} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (G : ι → Type w) [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)]
    (f : ∀ i j, i ≤ j → G i ↪ₑ[L] G j)
    [DirectedSystem G fun i j h => (f i j h).toEmbedding],
    let g := fun i j h => (f i j h).toEmbedding
    Nonempty (Language.DirectLimit G g) ∧
      ∀ i, ∃ e : G i ↪ₑ[L] Language.DirectLimit G g, ∀ x, e x = Language.DirectLimit.of L ι G g i x

/-- The ambient structure supplies the common operations. Only the inclusions
between stages are required to be elementary. -/
def elementaryChainUnion_type : Prop :=
  ∀ {L : Language.{u,v}} {ι : Type t} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {M : Type w} [L.Structure M] (S : ι →o L.Substructure M) [∀ i, Nonempty (S i)],
    (∀ i j (h : i ≤ j), ∃ e : S i ↪ₑ[L] S j,
      ∀ x, e x = Substructure.inclusion (S.monotone h) x) →
    (∀ x : M, x ∈ iSup S ↔ ∃ i, x ∈ S i) ∧
    Nonempty (↥(iSup S)) ∧
    ∀ i, ∃ e : S i ↪ₑ[L] ↥(iSup S), ∀ x, e x = Substructure.inclusion (le_iSup S i) x

def elementaryJointExtension_type : Prop :=
  ∀ {L : Language.{u,v}} {K : Language.{u',v'}} (ρ : L →ᴸ K)
    (B : Type w) [L.Structure B] [Nonempty B] (C : Type z) [K.Structure C] [Nonempty C],
    letI := ρ.reduct C
    ElementarilyEquivalent L B C →
    ∃ (D : Type (max w z)) (_ : K.Structure D) (_ : Nonempty D),
      letI := ρ.reduct D
      Nonempty (B ↪ₑ[L] D) ∧ Nonempty (C ↪ₑ[K] D)

def elementaryJointExtensionOver_type : Prop :=
  ∀ {L : Language.{u,v}} {K : Language.{u',v'}} (ρ : L →ᴸ K)
    (B : Type w) [L.Structure B] [Nonempty B] (C : Type z) [K.Structure C] [Nonempty C],
    letI := ρ.reduct C
    ∀ (A : Type t) [L.Structure A] [Nonempty A] (i : A ↪ₑ[L] B) (j : A ↪ₑ[L] C),
    ∃ (D : Type (max w z)) (_ : K.Structure D) (_ : Nonempty D),
      letI := ρ.reduct D
      ∃ (f : B ↪ₑ[L] D) (g : C ↪ₑ[K] D), ∀ a, f (i a) = g (j a)

end Specs.JointFoundations.FND03
