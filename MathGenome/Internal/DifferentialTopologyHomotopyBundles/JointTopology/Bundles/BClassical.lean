import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BClassical
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ClassicalGroups
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MatrixModels

open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL Matrix
open Specs.GeoEleven.MatrixModels Specs.GeoEleven.ClassicalGroups
open Specs.GeoEleven.SpecialIsometries Specs.GeoEleven.MatrixGL
open Topology
noncomputable section
namespace JointTopology.Bundles.BClassical
open Frames
attribute [local instance] LieRing.ofAssociativeRing
local notation "Mat[" n "," K "]" => Matrix (Fin n) (Fin n) K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem positive : Contracts.positiveType :=
  ⟨GeoEleven.generalLinearMatrixGroups, GeoEleven.orthogonalMatrixGroups,
    GeoEleven.unitaryMatrixGroups⟩

theorem trace : Contracts.traceType := by
  intro n X
  change X.transpose = -X ↔ _
  refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_transpose, Matrix.trace_neg] at ht
  linarith

theorem kernel : Contracts.kernelType := by
  intro n K _
  let j := specialIsometryToIsometryValue n K
  have mem (g : isometrySubgroupValue n K) :
      g ∈ j.range ↔ (subgroupMatrixValValue (isometrySubgroupValue n K) g).det = 1 := by
    constructor
    · rintro ⟨x,rfl⟩
      exact (GeoEleven.MatrixModels.mem_SL x.val).mp x.property.2
    · intro h
      exact ⟨⟨g.val,g.property,(GeoEleven.MatrixModels.mem_SL g.val).mpr h⟩,rfl⟩
  refine ⟨?_, ?_, mem⟩
  · ext g
    exact (mem g).trans (GeoEleven.MatrixModels.mem_SL g.val).symm
  · have he : Set.range j = {g | (g.val.val).det = 1} := Set.ext mem
    change IsClosed (Set.range j)
    rw [he]
    exact isClosed_eq (((GeoEleven.MatrixModels.matrixVal_isOpenEmbedding n K).continuous.comp continuous_subtype_val).matrix_det) continuous_const

theorem standardAction : Contracts.standardActionType := by
  intro n K E G _ _ _ _ _ _ i hi
  refine ⟨?_, fun v => by rw [map_one, Matrix.one_mulVec],
    fun g h v => by rw [map_mul, Matrix.mulVec_mulVec]⟩
  apply contMDiff_pi_module_iff.mpr
  intro a
  simp only [Matrix.mulVec, dotProduct]
  apply ContMDiff.sum
  intro b _
  let l := (Matrix.entryLinearMap ℝ K a b).toContinuousLinearMap
  let r : Std K n →L[ℝ] K := ContinuousLinearMap.proj b
  exact (contDiff_mul.contMDiff (𝕜 := ℝ)).comp
    ((l.contMDiff.comp (hi.comp contMDiff_fst)).prodMk_space (r.contMDiff.comp contMDiff_snd))

theorem frames : Contracts.framesType := by
  intro n K _
  let e : GLValue n K ≃* GeneralLinear K n := Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Std K n))
  refine ⟨e, ?_, fun g v => rfl, ?_⟩
  · let f (g : GeneralLinear K n) := LinearMap.toMatrix' g.toLinearMap
    have hf : IsInducing f := ⟨rfl⟩
    refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨⟨hf.of_comp_iff.mp ?_, e.injective⟩,
      e.surjective⟩
    have eq : f ∘ e = matrixValValue n K := by
      funext g
      change LinearMap.toMatrix' (Matrix.toLin' g.val) = g.val
      exact Matrix.toLin'.symm_apply_apply _
    rw [eq]
    exact (GeoEleven.MatrixModels.matrixVal_isOpenEmbedding n K).isEmbedding.isInducing
  · intro g
    let A := g.val
    change g ∈ GeoEleven.MatrixModels.isometrySubgroup n K ↔
      ∀ v w, star (A *ᵥ v) ⬝ᵥ (A *ᵥ w) = star v ⬝ᵥ w
    rw [GeoEleven.MatrixModels.mem_isometrySubgroup]
    change Aᴴ * A = 1 ↔ _
    simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    constructor
    · intro h v w
      rw [h, Matrix.vecMul_one]
    · intro h
      ext a b
      simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h (Pi.single a 1) (Pi.single b 1)

private theorem singletonGeometry {E G L : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Subsingleton E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [Subsingleton G]
    [LieRing L] [LieAlgebra ℝ L] [Subsingleton L] (i : G → E) (v : L → E) :
    MatrixGroupGeometry (E := E) i v := by
  have hm : IsManifold 𝓘(ℝ,E) ∞ G :=
    isManifold_of_contDiffOn _ _ _ (fun _ _ _ _ => contDiff_of_subsingleton.contDiffOn)
  have hmul : ContMDiffMul 𝓘(ℝ,E) ∞ G := ⟨contMDiff_of_subsingleton⟩
  have hl : LieGroup 𝓘(ℝ,E) ∞ G :=
    ⟨contMDiff_of_subsingleton⟩
  have he := IsEmbedding.of_subsingleton i
  refine ⟨he.t2Space, he.secondCountableTopology, hm,
    ⟨⟨contMDiff_of_subsingleton, fun _ _ _ _ => ?_⟩,he⟩, hl, ?_⟩
  · exact Subsingleton.elim (α := E) _ _
  · refine ⟨{ toLieHom := 0
              invFun := fun _ => 0
              left_inv := fun _ => Subsingleton.elim (α := E) _ _
              right_inv := fun _ => Subsingleton.elim _ _ }, fun _ => Subsingleton.elim _ _⟩

theorem zero : Contracts.zeroType := by
  intro K _
  let : Subsingleton Mat[0,K] := ⟨fun A B => Matrix.ext fun i => Fin.elim0 i⟩
  let : Subsingleton (GLValue 0 K) := ⟨fun _ _ => Units.ext (Subsingleton.elim _ _)⟩
  refine ⟨singletonGeometry _ _, ?_⟩
  intro H L
  let : Unique Mat[0,K] := { default := 0, uniq := fun _ => Subsingleton.elim _ _ }
  let c : ChartedSpace Mat[0,K] H := ChartedSpace.ofDiscreteTopology
  exact ⟨inferInstance, c, singletonGeometry _ _⟩

end JointTopology.Bundles.BClassical
