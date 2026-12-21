import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.QuaternionAction
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SORotations
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LieCoverCriterion
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CoverLoops
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.SpinCover

open scoped ContDiff Manifold Matrix Matrix.Norms.Operator unitInterval
open Topology

namespace GeoEleven.D02

open Specs.GeoEleven.QuaternionAction Specs.GeoEleven.QuaternionMatrices
  Specs.GeoEleven.MatrixModels Specs.GeoEleven.SpinCover

private def negativeIdentity : SU₂ :=
  ⟨-1, by
    change (-1 : GLValue 2 ℂ) ∈ GeoEleven.MatrixModels.SU 2
    rw [GeoEleven.MatrixModels.mem_SU]
    change (-1 : Mat₂)ᴴ * (-1) = 1 ∧ Matrix.det (-1 : Mat₂) = 1
    simp [Matrix.det_neg]⟩

private theorem negativeIdentity_matrix :
    subgroupMatrixValValue SU₂ negativeIdentity = -1 := rfl

private theorem negativeIdentity_ne_one : negativeIdentity ≠ 1 := by
  intro h
  have hMatrix := congrArg (subgroupMatrixValValue SU₂) h
  rw [negativeIdentity_matrix, map_one] at hMatrix
  have hEntry := congrArg (fun A : Mat₂ => A 0 0) hMatrix
  simp only [Matrix.neg_apply, Matrix.one_apply_eq] at hEntry
  norm_num at hEntry

private theorem negativeIdentity_mul_self : negativeIdentity * negativeIdentity = 1 := by
  apply (GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding SU₂).injective
  change subgroupMatrixValValue SU₂ (negativeIdentity * negativeIdentity) = _
  simp [negativeIdentity_matrix]

open Classical in
private theorem kernelEquivZModTwo {C G : Type*} [Group C] [Group G]
    (f : C →* G) {z : C} (hz : z ≠ 1) (hzsq : z * z = 1)
    (hKernel : ∀ u, f u = 1 ↔ u = 1 ∨ u = z) :
    ∃ e : f.ker ≃* Multiplicative (ZMod 2), ∀ k : f.ker,
      (e k).toAdd = if (k : C) = 1 then 0 else 1 := by
  classical
  let zK : f.ker := ⟨z, (hKernel z).2 (Or.inr rfl)⟩
  have hzKsq : zK * zK = 1 := Subtype.ext hzsq
  have casesKernel (k : f.ker) : k = 1 ∨ k = zK :=
    ((hKernel k).mp k.property).imp Subtype.ext Subtype.ext
  let parity (k : f.ker) : ZMod 2 := if (k : C) = 1 then 0 else 1
  have parityOne : parity 1 = 0 := ite_eq_left rfl
  have parityNeg : parity zK = 1 := ite_eq_right hz
  let code : f.ker →* Multiplicative (ZMod 2) :=
    { toFun := fun k => Multiplicative.ofAdd (parity k)
      map_one' := congrArg Multiplicative.ofAdd parityOne
      map_mul' := by
        intro a b
        apply Multiplicative.toAdd.injective
        change parity (a * b) = parity a + parity b
        rcases casesKernel a with rfl | rfl <;> rcases casesKernel b with rfl | rfl <;>
          simp only [one_mul, mul_one, hzKsq, parityOne, parityNeg, zero_add, add_zero]
        rfl }
  have hBij : Function.Bijective code := by
    constructor
    · intro a b h
      have hp : parity a = parity b := congrArg Multiplicative.toAdd h
      rcases casesKernel a with rfl | rfl <;> rcases casesKernel b with rfl | rfl
      · rfl
      · exact (zero_ne_one (parityOne.symm.trans (hp.trans parityNeg))).elim
      · exact (zero_ne_one (parityOne.symm.trans (hp.symm.trans parityNeg))).elim
      · rfl
    · intro x
      have residues : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      rcases residues x.toAdd with h | h
      · exact ⟨1, Multiplicative.toAdd.injective (parityOne.trans h.symm)⟩
      · exact ⟨zK, Multiplicative.toAdd.injective (parityNeg.trans h.symm)⟩
  exact ⟨MulEquiv.ofBijective code hBij, fun _ => rfl⟩


set_option backward.isDefEq.respectTransparency false in
theorem spinCover : spinCoverType := by
  classical
  obtain ⟨c, d, hc, hSU, hd, hSO, f, hEntry, hSmooth, hKernel, _, _, _, _, _, hDiff⟩ :=
    GeoEleven.QuaternionAction.quaternionAction
  let : ChartedSpace SU2Model SU₂ := c
  let : ChartedSpace SO3Model SO₃ := d
  let : IsManifold 𝓘(ℝ, SU2Model) ∞ SU₂ := hc
  let : IsManifold 𝓘(ℝ, SO3Model) ∞ SO₃ := hd
  let : LieGroup 𝓘(ℝ, SU2Model) ∞ SU₂ := hSU
  let : LieGroup 𝓘(ℝ, SO3Model) ∞ SO₃ := hSO
  let : T2Space SU₂ := (GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding SU₂).t2Space
  let : T2Space SO₃ := (GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding SO₃).t2Space
  let : SecondCountableTopology SU₂ :=
    (GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding SU₂).secondCountableTopology
  let : SecondCountableTopology SO₃ :=
    (GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding SO₃).secondCountableTopology
  let : PathConnectedSpace SO₃ := GeoEleven.specialOrthogonal_pathConnected 3 (by decide)
  let : SimplyConnectedSpace SU₂ := GeoEleven.SU2Sphere.su2SimplyConnected
  let : IsTopologicalGroup SU₂ := topologicalGroup_of_lieGroup 𝓘(ℝ, SU2Model) ∞
  obtain ⟨hSurj, hCover, hLocal, _, hCentral⟩ :=
    lieCoverCriterion (E := SU2Model) (F := SO3Model) f hSmooth hDiff
  have hKernelPair (U : SU₂) : f U = 1 ↔ U = 1 ∨ U = negativeIdentity := by
    have hInjective := (GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding SU₂).injective
    rw [hKernel U, ← negativeIdentity_matrix, ← (subgroupMatrixValValue SU₂).map_one]
    exact or_congr hInjective.eq_iff hInjective.eq_iff
  obtain ⟨endpoint, _, _, hEndpoint⟩ :=
    loopEndpointEquivalences f hCover (hCentral inferInstance)
  obtain ⟨parity, hParity⟩ :=
    kernelEquivZModTwo f negativeIdentity_ne_one negativeIdentity_mul_self hKernelPair
  refine ⟨c, d, hc, hSU, hd, hSO, f, hEntry, hSmooth, hLocal,
    ⟨⟨hCover, hSurj, f.map_one⟩, inferInstance⟩,
    ⟨negativeIdentity, negativeIdentity_matrix, negativeIdentity_ne_one, hKernelPair⟩,
    ⟨hCover, endpoint.trans parity, ?_⟩, ?_⟩
  · intro a
    simp only [MulEquiv.trans_apply, hParity, hEndpoint]
  · rintro ⟨ρ, hρ⟩
    have hNeg := hρ negativeIdentity (fun _ => 1)
    have hOne := hρ 1 (fun _ => 1)
    have hz : f negativeIdentity = 1 := (hKernelPair _).2 (Or.inr rfl)
    rw [hz, negativeIdentity_matrix, Matrix.neg_mulVec, Matrix.one_mulVec] at hNeg
    rw [f.map_one, (subgroupMatrixValValue SU₂).map_one, Matrix.one_mulVec] at hOne
    have h : (-1 : ℂ) = 1 := congrFun (hNeg.symm.trans hOne) 0
    norm_num at h

end GeoEleven.D02
