import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.RestrictedResolvents
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.D02_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C07_11
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SpaceComparison
noncomputable section
namespace FourVolumes.EQ01.RestrictedResolvents
open Forms.Spec Triple.Spec OperatorForm.Spec ExpandedFA.Semigroups
open SpaceComparison.Expected Filter Topology
universe u v w

variable {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

open ExpandedFA

private def embedding (i : HilbertTriple 𝕜 V H) (K : Submodule 𝕜 V)
    [CompleteSpace K] : HilbertTriple 𝕜 K (pivot i K) := by
  let f := (i.val.comp K.subtypeL).codRestrict (pivot i K)
    (fun v => Submodule.le_topologicalClosure _ ⟨v, v.property, rfl⟩)
  refine ⟨f, fun x y h => Subtype.ext (i.property.1 (congrArg Subtype.val h)), ?_⟩
  intro x
  apply closure_subtype.mpr
  refine closure_mono ?_ x.property
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨f ⟨v,hv⟩, ⟨⟨v,hv⟩,rfl⟩, rfl⟩

private theorem comparison (i : HilbertTriple 𝕜 V H) (K : ℕ → Submodule 𝕜 V)
    (hm : Monotone K) (hd : Dense (⋃ n, (K n : Set V))) :
    ComparisonMapsValue (fun n => (pivot i (K n)).orthogonalProjectionOnto)
      (fun n => (pivot i (K n)).subtypeL) := by
  let Y := fun n => pivot i (K n)
  have hY : Monotone Y := fun _ _ h =>
    Submodule.topologicalClosure_mono (Submodule.map_mono (hm h))
  refine ⟨⟨1, fun n => ⟨(Y n).orthogonalProjectionOnto_norm_le,
    (Y n).subtypeL.opNorm_le_bound zero_le_one (fun x => by rw [one_mul]; exact le_rfl)⟩⟩,
    fun n => ContinuousLinearMap.ext (fun x =>
      (Y n).orthogonalProjectionOnto_mem_subspace_eq_self x), fun x => ?_⟩
  apply Submodule.starProjection_tendsto_self Y hY x
  intro y _
  apply closure_minimal _ (Submodule.isClosed_topologicalClosure _) (i.property.2 y)
  rintro _ ⟨v, rfl⟩
  apply closure_minimal _ ((Submodule.isClosed_topologicalClosure _).preimage i.val.continuous) (hd v)
  intro z hz
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
  exact Submodule.le_topologicalClosure _ (le_iSup Y n
    (Submodule.le_topologicalClosure _ ⟨z, hn, rfl⟩))

private theorem generate (i : HilbertTriple 𝕜 V H) (a : Form 𝕜 V V) (α : ℝ)
    (hp : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ RCLike.re (a v v)) :
    ∃ T : C0Semigroup 𝕜 H, Evolution.Expected.GeneratorValue T = -(part i a) ∧
      (∀ t, ‖T.operators t‖ ≤ 1) ∧
      ∀ r : ℝ, 0 < r → ∀ x : H, ∃ v, i.val v = RValue T r x ∧
        shiftedForm i a r v = j i x := by
  have h0 (v : V) : α * ‖v‖ ^ 2 ≤ RCLike.re (a v v) + 0 * ‖i.val v‖ ^ 2 := by
    simpa using ha v
  obtain ⟨T, hg, hb⟩ := D02_01.generation i a α 0 hp h0
  refine ⟨T, hg, fun t => by simpa using hb t, fun r hr x => ?_⟩
  have hinv : Nonempty (Unbounded.ResolventInverse (Evolution.Expected.GeneratorValue T)
      (algebraMap ℝ 𝕜 r)) :=
    (HilleYosida.necessary T 1 0 ⟨le_rfl, fun t => by simpa only [one_mul] using hb t⟩).1 r hr
  obtain ⟨R, _, hR, hsol⟩ := (FormResolvent.formResolvent i a α 0 hp h0).2.2 r hr
  obtain ⟨v, hv, he⟩ := hsol x
  rw [zero_add] at he
  refine ⟨v, hv.trans ?_, he⟩
  unfold RValue
  rw [hg] at hinv ⊢
  rw [Unbounded.OperatorDomainsSpec.resolventValue, dite_eq_left hinv]
  have hx : part i a (R x) + ((0 + r : ℝ) : 𝕜) • (R x : H) = x := hR x
  rw [zero_add, add_comm] at hx
  have h := hinv.some.left_inverse (R x)
  change hinv.some.inverse (algebraMap ℝ 𝕜 r • (R x : H) - -(part i a (R x))) = _ at h
  rw [← RCLike.algebraMap_eq_ofReal] at hx
  rw [sub_neg_eq_add, hx] at h
  exact h.symm

set_option maxHeartbeats 1200000 in
theorem result : Spec.result.{u,v,w} := by
  intro 𝕜 V _ _ _ _ H _ _ _ i a α hp ha K hc hm hd
  let : ∀ n, CompleteSpace (K n) := fun n => (hc n).completeSpace_coe
  let Y := fun n => pivot i (K n)
  let P := fun n => (Y n).orthogonalProjectionOnto
  let e := fun n => embedding i (K n)
  let b : ∀ n, Form 𝕜 (K n) (K n) := fun n =>
    a.bilinearComp (K n).subtypeL (K n).subtypeL
  obtain ⟨T, hg, hb, hR⟩ := generate i a α hp ha
  choose U hu using fun n => generate (e n) (b n) α hp (fun v => ha v)
  have hP := comparison i K hm hd
  refine ⟨hP, T, e, b, U, hg, hb, fun _ _ => rfl, fun _ _ _ => rfl,
    fun n => (hu n).1, fun n => (hu n).2.1, fun r hr =>
    ⟨hR r hr, fun n => (hu n).2.2 r hr, ?_⟩⟩
  intro x
  obtain ⟨v, hv, he⟩ := hR r hr x
  choose z hz using fun n => (hu n).2.2 r hr (P n x)
  let A := shiftedForm i a r
  have co (y : V) : α * ‖y‖ ^ 2 ≤ RCLike.re (A y y) := by
    change _ ≤ RCLike.re (a y y + (r : 𝕜) * inner 𝕜 (i.val y) (i.val y))
    rw [map_add, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_mul, RCLike.ofReal_re]
    exact (ha y).trans (le_add_of_nonneg_right (mul_nonneg hr.le (sq_nonneg _)))
  have bound : HasBound A ‖A‖ := fun y t =>
    ((A y).le_opNorm t).trans (mul_le_mul_of_nonneg_right (A.le_opNorm y) (norm_nonneg t))
  have eqn (n : ℕ) (t : K n) : A (z n) t = j i x t := by
    have h := DFunLike.congr_fun (hz n).2 t
    exact h.trans (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
      ((e n).val t) x)
  obtain ⟨w, _, hw, _, hlim⟩ :=
    C07_11.galerkin.{u,v,0} 𝕜 V A α ‖A‖ hp co bound (j i x)
  have ht := (hlim ℕ K hc z eqn).2 hm hd
  rw [← hw v he] at ht
  have ht' : Tendsto (fun n => i.val (z n)) atTop (𝓝 (RValue T r x)) := by
    rw [← hv]
    exact (i.val.continuous.tendsto v).comp ht
  have hsub := (ht'.sub (hP.2.2 (RValue T r x))).norm
  rw [sub_self, norm_zero] at hsub
  refine hsub.congr' (Eventually.of_forall fun n => ?_)
  change ‖((e n).val (z n) : H) - (P n (RValue T r x) : H)‖ =
    ‖RValue (U n) r (P n x) - P n (RValue T r x)‖
  rw [(hz n).1]
  rfl

end FourVolumes.EQ01.RestrictedResolvents
