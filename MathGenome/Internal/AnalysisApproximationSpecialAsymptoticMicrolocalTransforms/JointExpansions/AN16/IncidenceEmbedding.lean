import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.CosetGeometry
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.IncidenceEmbedding

open Function GeoEleven Specs.JointExpansions.AN16
open scoped ContDiff Manifold

namespace JointExpansions.AN16

section
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)

private theorem translateVertical {L : Subgroup G} (X : CosetModel E L)
    (a x y : G) (e : a * x = y) (v : E) :
    letI := X.charts
    let π := (QuotientGroup.mk : G → G ⧸ L)
    mfderiv I 𝓘(ℝ, X.model) π x v = 0 →
    mfderiv I 𝓘(ℝ, X.model) π y (mfderiv I I (fun t => a * t) x v) = 0 := by
  let := X.hausdorff
  let := X.countable
  let := X.charts
  let := X.manifold
  let π := (QuotientGroup.mk : G → G ⧸ L)
  let A := fun z : G ⧸ L => a • z
  have hA : ContMDiff 𝓘(ℝ, X.model) 𝓘(ℝ, X.model) ∞ A :=
    (cosetAction_smooth L X.projection).contMDiff_smul.comp
      (contMDiff_const.prodMk contMDiff_id)
  have ha : ContMDiff I I ∞ (fun t => a * t) := contMDiff_const.mul contMDiff_id
  have hp := X.projection.1.mdifferentiable (by simp)
  dsimp only
  intro hv
  rw [← mfderiv_comp_apply_of_eq x (hp y) (ha.mdifferentiableAt (by simp)) e v]
  have eq : π ∘ (fun t => a * t) = A ∘ π := rfl
  rw [eq]
  unfold π
  exact (mfderiv_comp_apply x (hA.mdifferentiableAt (by simp)) (hp x) v).trans
    ((congrArg (mfderiv 𝓘(ℝ, X.model) 𝓘(ℝ, X.model) A (π x)) hv).trans (map_zero _))

private theorem verticalAtOne {L : Subgroup G} (X : CosetModel E L) (v : E) :
    letI := X.charts
    mfderiv I 𝓘(ℝ, X.model) (QuotientGroup.mk : G → G ⧸ L) (1 : G) v = 0 ↔
      v ∈ Specs.GeoEleven.ClosedDirections.directionsValue (E := E) L := by
  let := X.charts
  rw [← X.tangent_mk, ← X.directions, EmbeddingLike.map_eq_zero_iff,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

private theorem verticalInf {H K : Subgroup G}
    (X : CosetModel E H) (Y : CosetModel E K) (Z : CosetModel E (H ⊓ K))
    (g : G) (v : E) :
    letI := X.charts
    letI := Y.charts
    letI := Z.charts
    mfderiv I 𝓘(ℝ, X.model) (QuotientGroup.mk : G → G ⧸ H) g v = 0 →
    mfderiv I 𝓘(ℝ, Y.model) (QuotientGroup.mk : G → G ⧸ K) g v = 0 →
    mfderiv I 𝓘(ℝ, Z.model) (QuotientGroup.mk : G → G ⧸ (H ⊓ K)) g v = 0 := by
  intro hx hy
  let w := mfderiv I I (fun t => g⁻¹ * t) g v
  have h := (verticalAtOne X w).mp (translateVertical X _ _ _ (inv_mul_cancel g) v hx)
  have k := (verticalAtOne Y w).mp (translateVertical Y _ _ _ (inv_mul_cancel g) v hy)
  have hz := (verticalAtOne Z w).mpr (fun t => ⟨h t, k t⟩)
  have back : mfderiv I I (fun t => g * t) (1 : G) w = v := by
    have sm (a : G) : ContMDiff I I ∞ (fun t => a * t) := contMDiff_const.mul contMDiff_id
    have eq : (fun t => g * t) ∘ (fun t => g⁻¹ * t) = id := funext (mul_inv_cancel_left g)
    unfold w
    rw [← mfderiv_comp_apply_of_eq g ((sm g).mdifferentiableAt (by simp))
      ((sm g⁻¹).mdifferentiableAt (by simp)) (inv_mul_cancel g) v, eq, mfderiv_id]
    rfl
  have hv := translateVertical Z g 1 g (mul_one g) w hz
  rw [back] at hv
  exact hv

end

theorem incidenceEmbedding : Specs.JointExpansions.AN16.incidenceEmbedding := by
  intro E G _ _ _ _ _ _ _ _ _ _ H K hH hK
  obtain ⟨hc, X, Y, Z, hp, hq⟩ := cosetGeometry (E := E) H K hH hK
  refine ⟨X, Y, Z, hp, hq, ?_⟩
  let := X.hausdorff
  let := Y.hausdorff
  let := X.charts
  let := Y.charts
  let := Z.charts
  let p := Subgroup.quotientMapOfLE (show H ⊓ K ≤ H from inf_le_left)
  let q := Subgroup.quotientMapOfLE (show H ⊓ K ≤ K from inf_le_right)
  let f := fun z => (p z, q z)
  have sm : ContMDiff 𝓘(ℝ, Z.model) (𝓘(ℝ, X.model).prod 𝓘(ℝ, Y.model)) ∞ f :=
    hp.2.1.1.prodMk hq.2.1.1
  refine ⟨⟨sm, ?_⟩, (sm.continuous.isClosedEmbedding ?_).isEmbedding⟩
  · intro z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    obtain ⟨v, rfl⟩ := Z.projection.2 g w
    have dp := hp.2.1.1.mdifferentiable (by simp)
    have dq := hq.2.1.1.mdifferentiable (by simp)
    have dz := Z.projection.1.mdifferentiable (by simp) g
    rw [mfderiv_prodMk (dp _) (dq _)] at hw
    apply verticalInf X Y Z g v
    · exact (mfderiv_comp_apply g (dp _) dz v).trans (congrArg Prod.fst hw)
    · exact (mfderiv_comp_apply g (dq _) dz v).trans (congrArg Prod.snd hw)
  · intro z z' e
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective z'
    exact QuotientGroup.eq.mpr
      ⟨QuotientGroup.eq.mp (show (a : G ⧸ H) = b from congrArg Prod.fst e),
       QuotientGroup.eq.mp (show (a : G ⧸ K) = b from congrArg Prod.snd e)⟩

end JointExpansions.AN16
