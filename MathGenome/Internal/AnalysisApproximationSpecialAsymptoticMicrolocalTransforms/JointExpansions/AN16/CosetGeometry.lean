import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.CosetGeometry
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.Isotropy

open Function GeoEleven Specs.JointExpansions.AN16 TopologicalSpace
open scoped ContDiff Manifold

namespace JointExpansions.AN16

section
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]

theorem existsCosetModel [LieGroup 𝓘(ℝ, E) ∞ G] (L : Subgroup G)
    (hL : IsClosed (L : Set G)) : Nonempty (CosetModel E L) := by
  obtain ⟨t, s, A, B, ha, hc, c, m, _, hp, _, _, _, e, _, he, _⟩ :=
    exists_cosetIsotropy (E := E) L hL
  exact ⟨⟨t, s, A, B, ha, hc, c, m, hp, e, he⟩⟩

variable [IsManifold 𝓘(ℝ, E) ∞ G]

theorem cosetProjection_of_le {L H : Subgroup G}
    (Z : CosetModel E L) (X : CosetModel E H) (h : L ≤ H) :
    CosetProjection Z X h := by
  let := Z.hausdorff
  let := X.hausdorff
  let := Z.countable
  let := X.countable
  let := Z.charts
  let := X.charts
  let := Z.manifold
  let := X.manifold
  let π : G → G ⧸ L := QuotientGroup.mk
  let ρ : G → G ⧸ H := QuotientGroup.mk
  let p := Subgroup.quotientMapOfLE h
  have hp : ContMDiff 𝓘(ℝ, Z.model) 𝓘(ℝ, X.model) ∞ p := by
    obtain ⟨f, ⟨hf, he⟩, _⟩ := cosetDescend L Z.projection ρ X.projection.1
      (fun _ _ heq => congrArg p heq)
    have ef : f = p := by
      funext z
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
      exact congrFun he g
    exact ef ▸ hf
  -- The composite p ∘ π is definitionally ρ, including on tangent fibers.
  have chain (g : G) (v : TangentSpace 𝓘(ℝ, E) g) :
      mfderiv 𝓘(ℝ, Z.model) 𝓘(ℝ, X.model) p (π g)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Z.model) π g v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, X.model) ρ g v :=
    (mfderiv_comp_apply g (hp.mdifferentiableAt (by simp))
      (Z.projection.1.mdifferentiableAt (by simp)) v).symm
  refine ⟨?_, ⟨hp, ?_⟩, ?_⟩
  · intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨π g, rfl⟩
  · intro z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    intro w
    obtain ⟨v, hv⟩ := X.projection.2 g w
    exact ⟨_, (chain g v).trans hv⟩
  · intro v
    rw [Z.tangent_mk, X.tangent_mk]
    exact chain 1 v

end

theorem cosetGeometry : Specs.JointExpansions.AN16.cosetGeometry := by
  intro E G _ _ _ _ _ _ _ _ _ _ H K hH hK
  let : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  obtain ⟨X⟩ := existsCosetModel (E := E) H hH
  obtain ⟨Y⟩ := existsCosetModel (E := E) K hK
  obtain ⟨Z⟩ := existsCosetModel (E := E) (H ⊓ K) (hH.inter hK)
  exact ⟨inferInstance, X, Y, Z, cosetProjection_of_le Z X inf_le_left,
    cosetProjection_of_le Z Y inf_le_right⟩

end JointExpansions.AN16
