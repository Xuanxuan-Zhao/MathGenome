import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PermutationSpace

namespace PC2D1.FND06.PermutationSpace
open PC2D1.FND05.SequenceTrees Topology Filter
universe u

namespace Realization
abbrev SInf := PC2D1.FND06.PermutationSpace.SInf
abbrev pointwise := PC2D1.FND06.PermutationSpace.pointwise
abbrev code := PC2D1.FND06.PermutationSpace.code
abbrev Str := @PC2D1.FND06.PermutationSpace.Str.{u}
abbrev relabel := @PC2D1.FND06.PermutationSpace.relabel.{u}
abbrev action := @PC2D1.FND06.PermutationSpace.action.{u}
abbrev IsIso := @PC2D1.FND06.PermutationSpace.IsIso.{u}
end Realization

theorem forward : IsEmbedding (fun g : SInf => (g : Baire)) :=
  ⟨⟨rfl⟩, fun _ _ h => Equiv.ext (congrFun h)⟩

theorem coordinate (n : ℕ) : Continuous fun g : SInf => g n :=
  (continuous_apply n).comp forward.continuous

theorem inverse_coordinate (n : ℕ) : Continuous fun g : SInf => g.symm n := by
  rw [continuous_iff_continuousAt]
  intro g
  apply ContinuousAt.congr (continuousAt_const (y := g.symm n))
  have h := (coordinate (g.symm n)).continuousAt (x := g)
  rw [ContinuousAt, nhds_discrete ℕ, tendsto_pure] at h
  filter_upwards [h] with k hk
  exact (k.symm_apply_eq.mpr (by simpa using hk.symm)).symm

private theorem evaluation {I X : Type*} [TopologicalSpace I] [DiscreteTopology I]
    [TopologicalSpace X] : Continuous fun p : (I → X) × I => p.1 p.2 :=
  continuous_prod_of_discrete_right.mpr fun i => continuous_apply i

private theorem composition : Continuous fun p : Baire × Baire => p.1 ∘ p.2 :=
  continuous_pi fun n =>
    (evaluation (I := ℕ) (X := ℕ)).comp ((continuous_fst (Y := Baire)).prodMk ((continuous_apply n).comp continuous_snd))

theorem closed_code : IsClosedEmbedding code := by
  have hc : Continuous code :=
    forward.continuous.prodMk (continuous_pi inverse_coordinate)
  refine ⟨IsEmbedding.of_comp hc continuous_fst forward, ?_⟩
  have hr : Set.range code =
      {p : Baire × Baire | p.1 ∘ p.2 = id} ∩ {p | p.2 ∘ p.1 = id} := by
    ext p
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨funext g.apply_symm_apply, funext g.symm_apply_apply⟩
    · rintro ⟨h, k⟩
      exact ⟨⟨p.1, p.2, congrFun k, congrFun h⟩, rfl⟩
  rw [hr]
  exact (isClosed_eq composition continuous_const).inter
    (isClosed_eq (composition.comp continuous_swap) continuous_const)

instance permPolish : PolishSpace SInf := closed_code.polishSpace

instance permGroup : IsTopologicalGroup SInf where
  continuous_mul := forward.isInducing.continuous_iff.mpr
    (composition.comp ((forward.continuous.comp continuous_fst).prodMk
      (forward.continuous.comp continuous_snd)))
  continuous_inv := forward.isInducing.continuous_iff.mpr (continuous_pi inverse_coordinate)

theorem polish_group : PolishSpace SInf ∧ IsTopologicalGroup SInf :=
  ⟨permPolish, permGroup⟩

variable {L : Type u}

instance polish_str [Countable L] (a : L → ℕ) : PolishSpace (Str a) := by
  unfold Str
  have : PolishSpace Bool := inferInstance
  have : ∀ r : L, PolishSpace ((Fin (a r) → ℕ) → Bool) := fun _ => inferInstance
  infer_instance

instance continuous_action (a : L → ℕ) : ContinuousSMul SInf (Str a) where
  continuous_smul := by
    apply continuous_pi
    intro r
    apply continuous_pi
    intro t
    have hm : Continuous (fun p : SInf × Str a => p.2 r) :=
      (continuous_apply r).comp continuous_snd
    have ht : Continuous (fun p : SInf × Str a => p.1.symm ∘ t) :=
      continuous_pi fun i => (inverse_coordinate (t i)).comp continuous_fst
    exact evaluation.comp (hm.prodMk ht)

variable {a : L → ℕ}

theorem smul_eq_iff (g : SInf) (M N : Str a) : g • M = N ↔ IsIso g M N := by
  constructor
  · rintro rfl r t
    change M r t = M r (g.symm ∘ (g ∘ t))
    simp [← Function.comp_assoc]
  · intro h
    funext r t
    change M r (g.symm ∘ t) = N r t
    simpa [← Function.comp_assoc] using h r (g.symm ∘ t)

theorem orbit_iff (M N : Str a) :
    N ∈ MulAction.orbit SInf M ↔ ∃ g : SInf, IsIso g M N :=
  exists_congr fun g => smul_eq_iff g M N

end PC2D1.FND06.PermutationSpace
