import Mathlib.ModelTheory.DirectLimit
import Mathlib.ModelTheory.ElementaryMaps

open FirstOrder FirstOrder.Language
universe u v w t u' v' w' t'
namespace Specs.JointFoundations.FND03

def directLimitElementary_type : Prop :=
  ∀ {L : Language.{u,v}} {ι : Type t} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (G : ι → Type w) [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)]
    (f : ∀ i j, i ≤ j → G i ↪ₑ[L] G j)
    [DirectedSystem G fun i j h => (f i j h).toEmbedding],
    let g := fun i j h => (f i j h).toEmbedding
    Nonempty (Language.DirectLimit G g) ∧
      ∀ i, ∃ e : G i ↪ₑ[L] Language.DirectLimit G g, ∀ x, e x = Language.DirectLimit.of L ι G g i x

/-- Comparison along a cofinal reindexing, allowing the stages to be
identified up to isomorphism after reduct. Identity reindexing gives
commutation with reduct, and the identity language map gives cofinality. -/
def cofinalReductLimit_type : Prop :=
  ∀ {L : Language.{u,v}} {K : Language.{u',v'}} (φ : L →ᴸ K)
    {ι : Type t} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {κ : Type t'} [Preorder κ] [Nonempty κ] [IsDirectedOrder κ]
    (G : ι → Type w) [∀ i, K.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[K] G j) [DirectedSystem G fun i j h => f i j h]
    (H : κ → Type w') [∀ i, L.Structure (H i)]
    (g : ∀ i j, i ≤ j → H i ↪[L] H j) [DirectedSystem H fun i j h => g i j h]
    (r : κ →o ι) (_ : ∀ i, ∃ j, i ≤ r j),
    letI : ∀ i, L.Structure (G i) := fun i => φ.reduct (G i)
    letI : L.Structure (Language.DirectLimit G f) := φ.reduct (Language.DirectLimit G f)
    ∀ (e : ∀ j, H j ≃[L] G (r j)),
    (∀ i j h x, e j (g i j h x) = f (r i) (r j) (r.monotone h) (e i x)) →
    ∃ E : Language.DirectLimit H g ≃[L] Language.DirectLimit G f,
      ∀ j x, E (Language.DirectLimit.of L κ H g j x) = Language.DirectLimit.of K ι G f (r j) (e j x)

end Specs.JointFoundations.FND03
