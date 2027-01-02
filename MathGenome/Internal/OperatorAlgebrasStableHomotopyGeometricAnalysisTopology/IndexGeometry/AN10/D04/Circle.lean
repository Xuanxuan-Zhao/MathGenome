import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D04.Circle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.CircleDirac
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D04.Pairing
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Toeplitz.ScalarIndex

noncomputable section
open MeasureTheory ExpandedFA.Fredholm ExpandedFA.Toeplitz.Definitions.Spec
namespace IndexGeometry.AN10.D04.Circle
open CircleDirac OddPair.Spec

set_option maxHeartbeats 2000000
open ExpandedFA.Toeplitz.Definitions (hardy_identification native_projections
  scalar_compression multiplication_values continuous_symbol_values)

private lemma identify (P : H →L[ℂ] H)
    (hp : ∀ k : ℤ, P (basis k) = if 0 ≤ k then basis k else 0) :
    P = positiveProjection := by
  let : CompleteSpace BoundaryH2 := hardy_identification.2.completeSpace_coe
  rw [(native_projections hardy_identification.2).1]
  have he (k : ℤ) : P (basis k) = BoundaryH2.starProjection (basis k) := by
    rw [hp]
    symm
    split
    · next hk =>
      apply Submodule.starProjection_eq_self_iff.mpr
      intro j hj
      rw [← fourierBasis_repr]
      change basis.repr (basis k) j = 0
      rw [basis.repr_self, lp.single_apply]
      simp [show j ≠ k by omega]
    · next hk =>
      apply (BoundaryH2.starProjection_apply_eq_zero_iff).mpr
      rw [Submodule.mem_orthogonal']
      intro w hw
      rw [← basis.repr_apply_apply]
      exact (fourierBasis_repr w k).trans (hw k (lt_of_not_ge hk))
  apply ContinuousLinearMap.ext
  intro x
  apply (P.hasSum (basis.hasSum_repr x)).unique
  simpa only [Function.comp_def, map_smul, he] using
    (BoundaryH2.starProjection.hasSum (basis.hasSum_repr x))

private lemma synthesis :
    ∃ U : H2 ≃ₗᵢ[ℂ] fixed positiveProjection, ∀ v, (U v).val = boundary v := by
  have h (x : H) : x ∈ fixed positiveProjection ↔ x ∈ BoundaryH2 := by
    let : CompleteSpace BoundaryH2 := hardy_identification.2.completeSpace_coe
    change (positiveProjection - 1) x = 0 ↔ _
    rw [ContinuousLinearMap.sub_apply,
      one_apply_eq_self, sub_eq_zero, (native_projections hardy_identification.2).1,
      Submodule.starProjection_eq_self_iff]
  let V : H2 →ₗᵢ[ℂ] fixed positiveProjection :=
    { toLinearMap := boundary.toLinearMap.codRestrict _ (fun v => (h _).mpr (by
        rw [← hardy_identification.1]; exact ⟨v,rfl⟩))
      norm_map' := fun v => boundary.norm_map v }
  have hs : Function.Surjective V := by
    intro x
    have hx := (h _).mp x.property
    rw [← hardy_identification.1] at hx
    obtain ⟨v,hv⟩ := hx
    exact ⟨v,Subtype.ext hv⟩
  exact ⟨LinearIsometryEquiv.ofSurjective V hs,fun _ => rfl⟩

theorem circleIndex : Spec.circleIndex := by
  obtain ⟨A,M,D,E,ha,hm,hd,_,_,ho,he,hp,_,hc⟩ := CircleDirac.circle
  have eq := identify _ hp
  let B := Triple.Spec.B (M.comp A.subtype)
  let : IsClosed (B : Set (H →L[ℂ] H)) := isClosed_closure
  obtain ⟨L⟩ := Pairing.pairing.{0,0}.2.2 B
  let := L.group
  obtain ⟨F,φ,hclass,hpair⟩ := (Pairing.pairing.{0,0}.1 _ _ ho).2 E he L
  refine ⟨A,M,D,E,ha,hm,hd,ho,he,hc,eq,L,F,φ,hclass,hpair,?_⟩
  rw [eq] at hpair
  rw [eq]
  obtain ⟨U,hu⟩ := synthesis
  refine ⟨U,hu,?_⟩
  intro u h
  have hn : ∀ t, u t ≠ 0 := by
    intro t ht
    have e : star (u t) * u t = 1 := DFunLike.congr_fun h.1 t
    simp [ht] at e
  obtain ⟨hf,hi⟩ := ExpandedFA.Toeplitz.ScalarIndex.scalar_index ⟨u,hn⟩
  let S := toeplitz (continuousSymbol u)
  let V := U.toContinuousLinearEquiv
  let T := V.toContinuousLinearMap.comp (S.comp V.symm.toContinuousLinearMap)
  obtain ⟨ht,it⟩ := Fredholm.transportIndex S hf V.symm V
  have e (v : H2) : T (U v) = U (S v) := by
    change U (S (U.symm (U v))) = _
    rw [U.symm_apply_apply]
  have comp (x : fixed positiveProjection) :
      (T x).val = positiveProjection (M u x.val) := by
    obtain ⟨v,rfl⟩ := U.surjective x
    rw [e,hu,hu,(scalar_compression _ _).1]
    apply congrArg positiveProjection
    apply Lp.ext
    filter_upwards [multiplication_values (continuousSymbol u) (boundary v),
      continuous_symbol_values u,hm u (boundary v)] with t h1 h2 h3
    rw [h1,h2,h3]
  refine ⟨hn,T,ht,comp,e,it.trans hi,?_⟩
  let b : B := ⟨M u,hc u⟩
  let x : StableData.Spec.Mat B 1 := CStarMatrix.ofMatrix (fun _ _ => b)
  have hx : x ∈ unitary _ := by
    constructor <;> apply CStarMatrix.ext <;> intro i j <;>
      rw [CStarMatrix.mul_apply, Fintype.sum_unique, CStarMatrix.star_apply,
        CStarMatrix.one_apply, if_pos (Subsingleton.elim i j)] <;> apply Subtype.ext
    · change star (M u) * M u = 1
      rw [← map_star, ← map_mul, h.1, map_one]
    · change M u * star (M u) = 1
      rw [← map_star, ← map_mul, h.2, map_one]
  refine ⟨x,hx,rfl,?_⟩
  obtain ⟨R,hr,hrv,hir⟩ := hpair x hx
  let W := ContinuousLinearEquiv.funUnique (Fin 1) ℂ (fixed positiveProjection)
  obtain ⟨hk,ik⟩ := Fredholm.transportIndex T ht W W.symm
  have er : R = W.symm.toContinuousLinearMap.comp (T.comp W.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro y
    funext i
    apply Subtype.ext
    rw [hrv, Fintype.sum_unique]
    exact (comp (y default)).symm
  rw [hir]
  subst R
  exact ik.trans (it.trans hi)

end IndexGeometry.AN10.D04.Circle
