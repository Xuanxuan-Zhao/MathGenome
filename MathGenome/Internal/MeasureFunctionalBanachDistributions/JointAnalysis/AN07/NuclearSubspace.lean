import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.NuclearSubspace
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.NuclearHilbertLinks
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D02_04
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

namespace JointAnalysis.AN07.NuclearSubspace
open Links NullQuotient ExpandedFA.P1.SeminormNullQuotient

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Invert an isometric embedding on its complete range after orthogonal projection. -/
private theorem retraction {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [NormedAddCommGroup Y] [n : NormedSpace 𝕜 Y]
    (d : InnerProductSpace 𝕜 Y) (hd : d.toNormedSpace = n)
    (f : X →ₗᵢ[𝕜] Y) : ∃ R : Y →L[𝕜] X, ∀ x, R (f x) = x := by
  subst n
  let := d
  let K := LinearMap.range f.toLinearMap
  let : CompleteSpace K := f.isometry.isUniformInducing.isComplete_range.completeSpace_coe
  refine ⟨f.equivRange.symm.toLinearIsometry.toContinuousLinearMap.comp
    K.orthogonalProjectionOnto, fun x => ?_⟩
  change f.equivRange.symm (K.orthogonalProjectionOnto (f.equivRange x : K)) = x
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    LinearIsometryEquiv.symm_apply_apply]

variable {E : Type*} [AddCommGroup E] [Module 𝕜 E]

/-- The completion for the restricted seminorm embeds isometrically in the ambient
completion. Its image is closed and the images of elements of M are dense in it. -/
theorem restrictionEmbedding (M : Submodule 𝕜 E) (p : Seminorm 𝕜 E) :
    ∃ f : B (p.comp M.subtype) →ₗᵢ[𝕜] B p,
      (∀ x : M, f (j (p.comp M.subtype) x) = j p x.val) ∧
      Set.range f = closure (Set.range fun x : M => j p x.val) := by
  let r := p.comp M.subtype
  let g := (j p).comp M.subtype
  have hk : nullSubspace r ≤ LinearMap.ker g := by
    intro x hx
    rw [LinearMap.mem_ker, ← norm_eq_zero]
    change ‖j p x.val‖ = 0
    rw [norm_j]
    exact hx
  let u : V r →ₗ[𝕜] B p := (nullSubspace r).liftQ g hk
  have hu : ∀ z, ‖u z‖ = ‖z‖ := by
    intro z
    obtain ⟨x, rfl⟩ := proj_surjective r z
    change ‖j p x.val‖ = ‖proj r x‖
    rw [norm_proj, norm_j]
    rfl
  let v : V r →ₗᵢ[𝕜] B p := ⟨u, hu⟩
  obtain ⟨T, he, _, _⟩ := C01_02.extension 𝕜 (V r) (B r) (B p)
    (i r) (dense_i r) v.toContinuousLinearMap
  have hj (x : M) : T (j r x) = j p x.val := DFunLike.congr_fun he (proj r x)
  have hn : (fun z => ‖T z‖) = (fun z : B r => ‖z‖) := by
    apply (dense_j r).equalizer T.continuous.norm continuous_norm
    funext x
    simp only [Function.comp_apply, hj, norm_j]
    rfl
  let f : B r →ₗᵢ[𝕜] B p := ⟨T.toLinearMap, congrFun hn⟩
  refine ⟨f, hj, ?_⟩
  have hcomp : f ∘ j r = fun x : M => j p x.val := funext hj
  rw [← hcomp, Set.range_comp, f.isometry.isClosedEmbedding.closure_image_eq,
    (dense_j r).closure_range, Set.image_univ]

/-- A nuclear link with Hilbertian target restricts to a nuclear link. -/
theorem restrictedLink [TopologicalSpace E] (M : Submodule 𝕜 E)
    {p q : Seminorm 𝕜 E} (hp : HilbertGauges.Spec.HilbertianValue p)
    (h : p ≤ q) (hn : IsNuclearMap (J h)) :
    IsNuclearMap (J (show p.comp M.subtype ≤ q.comp M.subtype from fun x => h x.val)) := by
  obtain ⟨_, b, hb⟩ := hp
  obtain ⟨_, _, _, d, hd, _⟩ := HilbertGauges.descent p b hb (existsNormedCopy p)
  obtain ⟨f, hf, _⟩ := restrictionEmbedding M p
  obtain ⟨g, hg, _⟩ := restrictionEmbedding M q
  obtain ⟨R, hR⟩ := retraction d hd f
  have hc := hn.comp g.toContinuousLinearMap R
  have hr : p.comp M.subtype ≤ q.comp M.subtype := fun x => h x.val
  have eq : R.comp ((J h).comp g.toContinuousLinearMap) = J hr := by
    apply J_unique
    intro x
    change R (J h (g (j (q.comp M.subtype) x))) = _
    rw [hg, J_j, ← hf, hR]
  rw [eq] at hc
  exact hc

theorem subspace : Spec.Subspace := by
  intro 𝕜 E _ _ _ _ _ _ _ _ _ _ hn M
  let : LocallyConvexSpace ℝ M :=
    LocallyConvexSpace.induced (M.subtype.restrictScalars ℝ)
  obtain ⟨hcof, hlinks⟩ := NuclearHilbertLinks.cofinalLinks hn
  apply (isNuclearSpace_iff 𝕜 M).mpr
  intro r hr
  obtain ⟨s, hs, he⟩ := D02_04.extension
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ M r hr
  obtain ⟨p, hp, hsp⟩ := hcof s hs
  obtain ⟨q, hq, h, hJ⟩ := hlinks p hp
  have hrp : r ≤ p.comp M.subtype := fun x => (he x).symm.trans_le (hsp x.val)
  have hpq : p.comp M.subtype ≤ q.comp M.subtype := fun x => h x.val
  exact ⟨q.comp M.subtype, hq.1.comp continuous_subtype_val, hrp.trans hpq,
    NuclearCofinal.nuclear_J_mono hrp hpq (le_refl _)
      (restrictedLink M hp h ((NuclearCofinal.link_iff h).mp hJ))⟩

end JointAnalysis.AN07.NuclearSubspace
