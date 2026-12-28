import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SPlanes
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Trace

namespace JointTopology.Whitney
open Filter Topology Module PlaneContracts
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

private theorem evalLimit {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℕ → E n →L[ℝ] F} {B : E n →L[ℝ] F} {v : ℕ → E n} {x : E n}
    (ha : Tendsto A atTop (𝓝 B)) (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun i => A i (v i)) atTop (𝓝 (B x)) := by
  have h : Continuous (fun p : (E n →L[ℝ] F) × E n => p.1 p.2) := by fun_prop
  exact (h.tendsto _).comp (ha.prodMk_nhds hv)

theorem memOfLimit : memOfLimitType := by
  intro n P Q hp v x hv hm
  unfold PlaneLimit at hp
  apply Submodule.starProjection_eq_self_iff.mp
  exact tendsto_nhds_unique (evalLimit hp hv)
    (hv.congr' (hm.mono fun i hi => (Submodule.starProjection_eq_self_iff.mpr hi).symm))

theorem projectLimit : projectLimitType := by
  intro n P Q hp x hx
  unfold PlaneLimit at hp
  simpa only [Submodule.starProjection_eq_self_iff.mpr hx] using
    evalLimit hp (tendsto_const_nhds (x := x))

theorem projectedIndependent : projectedIndependentType := by
  intro n P Q hp F _ _ A B ha k v hv hi
  have h : Tendsto (fun i j => A i ((P i).starProjection (v j))) atTop
      (𝓝 (fun j => B (v j))) :=
    tendsto_pi_nhds.mpr fun j => evalLimit ha (projectLimit hp (hv j))
  exact h.eventually hi.eventually

private noncomputable def tr (n : ℕ) : (E n →L[ℝ] E n) →ₗ[ℝ] ℝ :=
  (LinearMap.trace ℝ (E n)).comp (ContinuousLinearMap.coeLM ℝ)

private theorem tr_proj (P : Plane n) : tr n P.starProjection = (finrank ℝ P : ℝ) := by
  have h : LinearMap.IsProj P P.starProjection.toLinearMap :=
    ⟨P.starProjection_apply_mem, fun _ hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  exact h.trace

private theorem allCompact (n : ℕ) :
    IsCompact {T : E n →L[ℝ] E n | IsStarProjection T} := by
  have hc : IsClosed {T : E n →L[ℝ] E n | IsStarProjection T} := by
    simp only [isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint, Set.ofPred_and]
    exact (isClosed_eq (continuous_id.mul continuous_id) continuous_id).inter
      (isClosed_eq (show Continuous (fun T : E n →L[ℝ] E n => star T) from
        ContinuousLinearMap.adjoint.continuous) continuous_id)
  apply (isCompact_closedBall (0 : E n →L[ℝ] E n) 1).of_isClosed_subset hc
  intro T hT
  obtain ⟨P, _, rfl⟩ := isStarProjection_iff_eq_starProjection.mp hT
  simpa using P.starProjection_norm_le

theorem compactProjections : compactProjectionsType := by
  intro n d
  have h := (allCompact n).inter_right
    (isClosed_eq (tr n).continuous_of_finiteDimensional (continuous_const (y := (d : ℝ))))
  convert h using 1
  ext T
  constructor
  · rintro ⟨P, hd, rfl⟩
    exact ⟨isStarProjection_starProjection, (tr_proj P).trans (by rw [hd])⟩
  · rintro ⟨ht, he⟩
    obtain ⟨P, _, rfl⟩ := isStarProjection_iff_eq_starProjection.mp ht
    exact ⟨P, Nat.cast_injective (R := ℝ) ((tr_proj P).symm.trans he), rfl⟩

private theorem rankLimit {P : ℕ → Plane n} {Q : Plane n} (hp : PlaneLimit P Q) :
    Tendsto (fun i => (finrank ℝ (P i) : ℝ)) atTop (𝓝 (finrank ℝ Q : ℝ)) := by
  unfold PlaneLimit at hp
  simpa only [Function.comp_def, tr_proj] using
    ((tr n).continuous_of_finiteDimensional.tendsto _).comp hp

theorem mapLimit : mapLimitType := by
  intro n P Q hp A B ha hb
  let R := fun i => (P i).map (A i).toLinearMap
  unfold PlaneLimit
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨T, ht, t, htmono, hlim⟩ := (allCompact n).tendsto_subseq
    (x := fun j => (R (s j)).starProjection) (fun _ => isStarProjection_starProjection)
  obtain ⟨U, _, rfl⟩ := isStarProjection_iff_eq_starProjection.mp ht
  let u := s ∘ t
  have hu : Tendsto u atTop atTop := hs.comp htmono.tendsto_atTop
  have hr : PlaneLimit (R ∘ u) U := hlim
  have hle : Q.map B.toLinearMap ≤ U := by
    rintro _ ⟨x, hx, rfl⟩
    apply memOfLimit hr ((evalLimit ha (projectLimit hp hx)).comp hu)
    exact Eventually.of_forall fun i =>
      ⟨_, (P (u i)).starProjection_apply_mem x, rfl⟩
  have hd : finrank ℝ U ≤ finrank ℝ Q := by
    have h : (finrank ℝ U : ℝ) ≤ (finrank ℝ Q : ℝ) :=
      le_of_tendsto_of_tendsto' (rankLimit hr) ((rankLimit hp).comp hu)
        (fun i => Nat.cast_le.mpr (Submodule.finrank_map_le (A (u i)).toLinearMap (P (u i))))
    exact Nat.cast_le.mp h
  have he : Q.map B.toLinearMap = U := Submodule.eq_of_le_of_finrank_le hle
    (hd.trans_eq (Submodule.equivMapOfInjective B.toLinearMap hb.1 Q).finrank_eq)
  refine ⟨t, ?_⟩
  rw [he]
  exact hlim

end JointTopology.Whitney
