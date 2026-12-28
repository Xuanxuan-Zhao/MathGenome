import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C06_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.FineUltra

open FirstOrder FirstOrder.Language Filter
universe i u v w
namespace JointFoundations.FND03

theorem ultrapowerDiagonal : Specs.JointFoundations.FND03.ultrapowerDiagonal_type.{i,u,v,w} :=
  @diagonalElementary

theorem finitePartCompactness : Specs.JointFoundations.FND03.finitePartCompactness_type.{u,v} :=
  @compactnessUltraproduct

private abbrev lifted {L : Language.{u,v}}
    (N : Theory.ModelType.{u,v,max u v} (∅ : L.Theory)) :=
  Theory.ModelType.ulift.{u,v,max u v,w} N

theorem elementaryClassCriterion :
    Specs.JointFoundations.FND03.elementaryClassCriterion_type.{u,v,w} := by
  classical
  intro L K
  constructor
  · rintro ⟨T, hT⟩
    constructor
    · intro M N s t _ _ e h
      exact (hT N).2 (e.theory_model_iff.mp ((hT M).1 h))
    · intro I _ U M s hn h
      apply (hT _).2
      refine ⟨fun φ hφ => ?_⟩
      rw [Ultraproduct.sentence_realize]
      exact Eventually.of_forall fun i => (Theory.model_iff T).mp ((hT _).1 (h i)) φ hφ
  rintro ⟨he, hp⟩
  let T : L.Theory := {φ | ∀ (N : Type (max u v w)) [t : L.Structure N] [Nonempty N],
    K N t → N ⊨ φ}
  refine ⟨T, ?_⟩
  intro M s hn
  constructor
  · exact fun h => ⟨fun _ hφ => hφ M h⟩
  intro hM
  let D := L.completeTheory M
  -- Downward Löwenheim–Skolem for the full theory gives witnesses
  -- in the language universe, even when K ranges over larger structures.
  have parts : ∀ a : Finset D, ∃ N : Theory.ModelType.{u,v,max u v} (∅ : L.Theory),
      K (lifted.{u,v,w} N).Carrier (lifted.{u,v,w} N).struc ∧
      ∀ φ ∈ a, (lifted.{u,v,w} N).Carrier ⊨ (φ : L.Sentence) := by
    intro a
    let ψ : L.Sentence := Formula.iInf fun i : a => (i.val : L.Sentence)
    have conj (X : Type (max u v w)) [L.Structure X] :
        X ⊨ ψ ↔ ∀ φ ∈ a, X ⊨ (φ : L.Sentence) := by
      unfold ψ Sentence.Realize
      rw [Formula.realize_iInf]
      exact ⟨fun h φ hφ => h ⟨φ,hφ⟩, fun h i => h i.val i.property⟩
    by_contra h
    have bad : ψ.not ∈ T := by
      intro X t nx hx
      apply (Sentence.realize_not X).2
      intro hψ
      obtain ⟨B⟩ := Theory.Model.isSatisfiable (T := L.completeTheory X) X
      let N := Theory.ModelType.of (∅ : L.Theory) B.Carrier
      let Y := Theory.ModelType.ulift.{u,v,max u v,w} B
      have eqv : Y.Carrier ≅[L] X :=
        elementarilyEquivalent_iff.2 (realize_iff_of_model_completeTheory X Y.Carrier)
      exact h ⟨N, he X Y.Carrier eqv.symm hx,
        (conj Y.Carrier).1 ((eqv.realize_sentence ψ).2 hψ)⟩
    exact (Sentence.realize_not M).1 (T.realize_sentence_of_mem bad)
      ((conj M).2 fun φ _ => φ.property)
  choose N hK ha using parts
  let A := fun a => (lifted.{u,v,w} (N a)).Carrier
  obtain ⟨U, hu, _⟩ := extendProperFilter (atTop : Filter (Finset D))
  obtain ⟨_, hD⟩ := fineUltraproduct D A ha U hu
  -- Lift the index set as well, so closure is used in the ambient universe.
  let I := ULift.{w} (Finset D)
  let V : Ultrafilter I := U.map ULift.up
  let F := fun i : I => A i.down
  let P := (V : Filter I).Product F
  have hP : P ⊨ L.completeTheory M := by
    refine ⟨fun φ hφ => ?_⟩
    unfold P
    rw [Ultraproduct.sentence_realize]
    have ht := (Theory.model_iff D).mp hD φ hφ
    rw [Ultraproduct.sentence_realize] at ht
    exact ht
  exact he P M (elementarilyEquivalent_iff.2 (realize_iff_of_model_completeTheory M P))
    (hp I V F fun i => hK i.down)

end JointFoundations.FND03
