import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DirectLimit
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Amalgam

open FirstOrder FirstOrder.Language
universe u v w t u' v' z
namespace JointFoundations.FND03

theorem elementaryDirectedLimit :
  ∀ {L : Language.{u,v}} {ι : Type t} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (G : ι → Type w) [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)]
    (f : ∀ i j, i ≤ j → G i ↪ₑ[L] G j)
    [DirectedSystem G fun i j h => (f i j h).toEmbedding],
    let g := fun i j h => (f i j h).toEmbedding
    Nonempty (Language.DirectLimit G g) ∧
      ∀ i, ∃ e : G i ↪ₑ[L] Language.DirectLimit G g, ∀ x, e x = Language.DirectLimit.of L ι G g i x := by
  exact @directLimitElementary

/-- The ambient structure supplies the common operations. Only the inclusions
between stages are required to be elementary. -/
theorem elementaryChainUnion :
  ∀ {L : Language.{u,v}} {ι : Type t} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {M : Type w} [L.Structure M] (S : ι →o L.Substructure M) [∀ i, Nonempty (S i)],
    (∀ i j (h : i ≤ j), ∃ e : S i ↪ₑ[L] S j,
      ∀ x, e x = Substructure.inclusion (S.monotone h) x) →
    (∀ x : M, x ∈ iSup S ↔ ∃ i, x ∈ S i) ∧
    Nonempty (↥(iSup S)) ∧
    ∀ i, ∃ e : S i ↪ₑ[L] ↥(iSup S), ∀ x, e x = Substructure.inclusion (le_iSup S i) x := by
  intro L ι _ _ _ M _ S hS h
  let f (i j : ι) (hij : i ≤ j) : S i ↪ₑ[L] S j :=
    ⟨Substructure.inclusion (S.monotone hij), by
      obtain ⟨e, he⟩ := h i j hij
      intro n p a
      rw [← funext he]
      exact e.map_formula p a⟩
  let : DirectedSystem (fun i => ↥(S i)) (fun i j h => (f i j h).toEmbedding) :=
    ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨hne, he⟩ := directLimitElementary (fun i => ↥(S i)) f
  let E := Language.DirectLimit.Equiv_iSup S
  refine ⟨fun _ => Substructure.mem_iSup_of_directed S.monotone.directed_le,
    hne.map E, ?_⟩
  intro i
  obtain ⟨e, heq⟩ := he i
  refine ⟨E.toElementaryEmbedding.comp e, fun x => ?_⟩
  change E (e x) = _
  rw [heq]
  rfl

theorem elementaryJointExtension :
  ∀ {L : Language.{u,v}} {K : Language.{u',v'}} (ρ : L →ᴸ K)
    (B : Type w) [L.Structure B] [Nonempty B] (C : Type z) [K.Structure C] [Nonempty C],
    letI := ρ.reduct C
    ElementarilyEquivalent L B C →
    ∃ (D : Type (max w z)) (_ : K.Structure D) (_ : Nonempty D),
      letI := ρ.reduct D
      Nonempty (B ↪ₑ[L] D) ∧ Nonempty (C ↪ₑ[K] D) := by
  intro L K ρ B _ _ C _ _
  let : L.Structure C := ρ.reduct C
  exact jointEmbedding ρ B C

theorem elementaryJointExtensionOver :
  ∀ {L : Language.{u,v}} {K : Language.{u',v'}} (ρ : L →ᴸ K)
    (B : Type w) [L.Structure B] [Nonempty B] (C : Type z) [K.Structure C] [Nonempty C],
    letI := ρ.reduct C
    ∀ (A : Type t) [L.Structure A] [Nonempty A] (i : A ↪ₑ[L] B) (j : A ↪ₑ[L] C),
    ∃ (D : Type (max w z)) (_ : K.Structure D) (_ : Nonempty D),
      letI := ρ.reduct D
      ∃ (f : B ↪ₑ[L] D) (g : C ↪ₑ[K] D), ∀ a, f (i a) = g (j a) := by
  intro L K ρ B _ _ C _ _
  let : L.Structure C := ρ.reduct C
  exact amalgamOver ρ B C

end JointFoundations.FND03
