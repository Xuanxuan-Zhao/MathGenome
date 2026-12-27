import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.NuclearQuotient
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.NuclearHilbertLinks
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_04
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

namespace JointAnalysis.AN07.NuclearQuotient
open Links NullQuotient ExpandedFA.P1.SeminormNullQuotient
open Topology

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- A seminorm bound allows a map into a Banach space to pass to the completion. -/
lemma extendBounded {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (p : Seminorm 𝕜 E) (f : E →ₗ[𝕜] Y) (hf : ∀ x, ‖f x‖ ≤ p x) :
    ∃ A : B p →L[𝕜] Y, ∀ x, A (j p x) = f x := by
  have hk : nullSubspace p ≤ LinearMap.ker f := by
    intro x hx
    change p x = 0 at hx
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp ((hf x).trans_eq hx))
  let g : V p →ₗ[𝕜] Y := (nullSubspace p).liftQ f hk
  have hg : ∀ z, ‖g z‖ ≤ 1 * ‖z‖ := by
    intro z
    obtain ⟨x, rfl⟩ := proj_surjective p z
    change ‖f x‖ ≤ 1 * ‖proj p x‖
    rw [one_mul, norm_proj]
    exact hf x
  obtain ⟨A, he, _⟩ := C01_02.extension 𝕜 (V p) (B p) Y (i p) (dense_i p)
    (g.mkContinuous 1 hg)
  exact ⟨A, fun x => DFunLike.congr_fun he (proj p x)⟩

/-- Remove the kernel component without changing the output of T. -/
lemma removeKernel {X Y : Type*} [NormedAddCommGroup X] [n : NormedSpace 𝕜 X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (d : InnerProductSpace 𝕜 X) (hd : d.toNormedSpace = n) (T : X →L[𝕜] Y) :
    ∃ P : X →L[𝕜] X, (∀ x, T x = 0 → P x = 0) ∧ ∀ x, T (P x) = T x := by
  subst n
  let K := T.ker
  have : IsClosed (K : Set X) := T.isClosed_ker
  refine ⟨ContinuousLinearMap.id 𝕜 X - K.starProjection, ?_, ?_⟩
  · intro x hx
    exact sub_eq_zero.mpr (Submodule.starProjection_eq_self_iff.mpr
      (show x ∈ K from hx)).symm
  · intro x
    have h : T (K.starProjection x) = 0 := K.starProjection_apply_mem x
    change T (x - K.starProjection x) = T x
    rw [map_sub, h, sub_zero]

variable [TopologicalSpace E]

lemma quotientLocallyConvex [IsTopologicalAddGroup E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [LocallyConvexSpace ℝ E]
    (M : Submodule 𝕜 E) : LocallyConvexSpace ℝ (E ⧸ M) := by
  have hb := (LocallyConvexSpace.convex_basis_zero ℝ E).map M.mkQ
  rw [M.isOpenMap_mkQ.map_nhds_eq M.continuous_mkQ.continuousAt, map_zero] at hb
  exact LocallyConvexSpace.ofBasisZero ℝ _ _ _ hb fun s hs =>
    hs.2.linear_image (M.mkQ.restrictScalars ℝ)

/-- A nuclear factorization of the canonical map gives a nuclear link. -/
lemma linkOfFactorization {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (p : Seminorm 𝕜 E) (hp : Continuous p)
    (f : E →ₗ[𝕜] X) (hf : Continuous f) (T : X →L[𝕜] B p)
    (hn : IsNuclearMap T) (he : ∀ x, T (f x) = j p x) :
    ∃ r : Seminorm 𝕜 E, Continuous r ∧ ∃ h : p ≤ r, IsNuclearMap (J h) := by
  let r := p + (normSeminorm 𝕜 X).comp f
  have hr : Continuous r := hp.add hf.norm
  have h : p ≤ r := fun x => le_add_of_nonneg_right (norm_nonneg (f x))
  obtain ⟨A, hA⟩ := extendBounded r f (fun x => le_add_of_nonneg_left (apply_nonneg p x))
  refine ⟨r, hr, h, ?_⟩
  have heq : T.comp A = J h := J_unique h _ fun x => by
    rw [ContinuousLinearMap.comp_apply, hA, he]
  rw [← heq]
  exact hn.comp A (ContinuousLinearMap.id 𝕜 _)

theorem quotientNuclear : Spec.QuotientNuclear := by
  intro 𝕜 E _ _ _ _ _ _ _ _ _ _ hn M hM
  have ht := (C02_04.hausdorff M).mpr hM
  have hl := quotientLocallyConvex M
  refine ⟨ht, hl, (isNuclearSpace_iff 𝕜 (E ⧸ M)).mpr ?_⟩
  intro p hp
  let a := p.comp M.mkQ
  have ha : Continuous a := hp.comp M.continuous_mkQ
  obtain ⟨b, hb, hab, hnuc⟩ := (isNuclearSpace_iff 𝕜 E).mp hn a ha
  obtain ⟨q, ⟨hq, c, hc⟩, hbq⟩ := (NuclearHilbertLinks.cofinalLinks hn).1 b hb
  have hnJ := NuclearCofinal.nuclear_J_mono (le_refl a) hab hbq hnuc
  obtain ⟨D, hD⟩ := extendBounded a ((j p).comp M.mkQ)
    (fun x => (norm_j p (M.mkQ x)).le)
  let T := D.comp (J (hab.trans hbq))
  have hT : IsNuclearMap T := hnJ.comp (ContinuousLinearMap.id 𝕜 _) D
  have eval (x : E) : T (j q x) = j p (M.mkQ x) := by
    unfold T
    rw [ContinuousLinearMap.comp_apply, J_j, hD]
    rfl
  obtain ⟨_, _, _, d, hd, _⟩ := HilbertGauges.descent q c hc (existsNormedCopy q)
  obtain ⟨P, hz, hP⟩ := removeKernel d hd T
  let g := P.toLinearMap.comp (j q)
  have hk : M ≤ LinearMap.ker g := by
    intro x hx
    apply hz (j q x)
    rw [eval, show M.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero M).mpr hx, map_zero]
  let f := M.liftQ g hk
  have hf : Continuous f := (C02_04.outgoing M f).mpr
    (P.continuous.comp (continuous_j q hq))
  apply linkOfFactorization p hp f hf T hT
  intro y
  obtain ⟨x, rfl⟩ := M.mkQ_surjective y
  exact (hP (j q x)).trans (eval x)

end JointAnalysis.AN07.NuclearQuotient
