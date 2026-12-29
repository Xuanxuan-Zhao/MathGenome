import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.D02_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.D02_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.PlaneProfiles
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.PlaneMoments
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory JointExpansions.AN19 Metric
open scoped RealInnerProductSpace ContDiff
namespace JointExpansions.AN16.D02_05
open PlaneProfiles
open private coord fiberSmooth from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.PlaneProfiles
open private transforms from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.OffsetFilter
set_option maxHeartbeats 800000
variable {d n : ℕ} {g : (V : Plane d n) → planeOffset V → ℂ}

private lemma compactFiber (hc : uniformCompactPlane g) (V : Plane d n) :
    HasCompactSupport (g V) := by
  obtain ⟨r,_,hr⟩ := hc
  apply HasCompactSupport.intro (isCompact_closedBall (0 : planeOffset V) r)
  intro y hy
  exact hr V y (by simpa using hy)

private lemma domain (hd : 1 ≤ d) (hn : d < n) (hs : smoothPlaneData g)
    (hc : uniformCompactPlane g) : planeMomentDomain g := by
  refine ⟨hd,hn,hs,fun j V u => ?_⟩
  unfold subspaceVolume dot
  exact (Continuous.mul (by fun_prop) (fiberSmooth hs V).continuous).integrable_of_hasCompactSupport
    (compactFiber hc V).mul_left

private lemma ray (hn : d < n) (V : Plane d n) (ξ : planeOffset V) :
    ∃ u : planeOffset V, ‖u‖ = 1 ∧ ∃ σ : ℝ, ξ = σ • u := by
  by_cases hx : ξ = 0
  · let : Nontrivial (planeOffset V) := Module.finrank_pos_iff.mp
      (show 0 < Module.finrank ℝ (planeOffset V) by
        have h := V.space.finrank_add_finrank_orthogonal
        rw [V.rank, finrank_euclideanSpace_fin] at h
        change 0 < Module.finrank ℝ V.spaceᗮ
        omega)
    obtain ⟨x,hx'⟩ := exists_norm_eq (planeOffset V) (show (0 : ℝ) ≤ 1 by norm_num)
    exact ⟨x,hx',0,by rw [zero_smul,hx]⟩
  exact ⟨‖ξ‖⁻¹ • ξ,norm_smul_inv_norm hx,‖ξ‖,(smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) ξ).symm⟩

private lemma profileSlice (hs : smoothPlaneData g) (hc : uniformCompactPlane g)
    (V : Plane d n) (u : planeOffset V) (hu : ‖u‖ = 1) (σ : ℝ) :
    OffsetFilter.Expected.fiberFourier (g V) (σ • u) =
      ∫ s : ℝ, Complex.exp (-Complex.I * ((s * σ : ℝ) : ℂ)) * profile g V u s := by
  let L := Submodule.span ℝ {u}
  let e := LinearIsometryEquiv.toSpanUnitSingleton (𝕜 := ℝ) u hu
  let F := fun y : planeOffset V => Complex.exp (-Complex.I * (⟪y, σ • u⟫ : ℂ)) * g V y
  have hi : Integrable F := by
    unfold F
    exact (Continuous.mul (by fun_prop) (fiberSmooth hs V).continuous).integrable_of_hasCompactSupport
      (compactFiber hc V).mul_left
  change (∫ y, F y) = _
  rw [FiberVolume.fubini L F hi,
    ← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with s
  unfold profile
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  change F (s • u + z.val) = _
  unfold F
  rw [real_inner_smul_right, coord hu s z, mul_comm σ s]

private lemma recover (V : Plane d n) (f : SchwartzMap (E n) ℂ)
    (hs : smoothPlaneData g) (hc : uniformCompactPlane g)
    (ht : OffsetFilter.Expected.fiberFourier (g V) = fun η => fourier f η.val)
    (y : planeOffset V) :
    g V y = OffsetFilter.Expected.fiberInverse (fun η : planeOffset V => fourier f η.val) y := by
  let e : E (Module.finrank ℝ (planeOffset V)) ≃ₗᵢ[ℝ] planeOffset V :=
    (stdOrthonormalBasis ℝ (planeOffset V)).repr.symm
  have he := (transforms e (g V)).1
  rw [ht] at he
  have hj : Integrable (fourier (g V ∘ e)) := by
    rw [he]
    obtain ⟨a,ha⟩ := (FourierScale.schwartz f).1
    rw [← ha]
    let L := (planeOffset V).subtypeₗᵢ.comp e.toLinearIsometry
    exact (SchwartzMap.compCLMOfAntilipschitz ℂ
      L.toContinuousLinearMap.hasTemperateGrowth L.isometry.antilipschitzWith a).integrable
  have hcont := (fiberSmooth hs V).continuous
  have hi := hcont.integrable_of_hasCompactSupport (μ := volume) (compactFiber hc V)
  have h := ((FourierScale.l1 (g V ∘ e)
    (e.measurePreserving.integrable_comp_of_integrable hi)).2.2.2 hj).2
    (e.symm y) (hcont.comp e.continuous).continuousAt
  rw [he, (transforms e (fun η => fourier f η.val)).2,
    Function.comp_apply, Function.comp_apply, e.apply_symm_apply] at h
  exact h

private lemma identify (hd : 1 ≤ d) (hn : d < n) (hs : smoothPlaneData g)
    (hc : uniformCompactPlane g) (f : SchwartzMap (E n) ℂ) (hf : HasCompactSupport ⇑f)
    (hp : ∀ (V : Plane d n) (w : Direction n) (h : w.val ∈ planeOffset V),
      R f w = profile g V ⟨w.val,h⟩) : g = Td f := by
  funext V y
  have ht : OffsetFilter.Expected.fiberFourier (g V) = fun η => fourier f η.val := by
    funext η
    obtain ⟨u,hu,σ,rfl⟩ := ray hn V η
    let w : Direction n := ⟨u.val,mem_sphere_zero_iff_norm.mpr hu⟩
    rw [profileSlice hs hc V u hu σ, ← show R f w = profile g V u from hp V w u.property]
    exact C05_02.slice (by omega) f w σ
  exact (recover V f hs hc ht y).trans
    (recover V f (PlaneMoments.necessary hd hn f).1.2.2.1 (PlaneMoments.compact f hf)
      (funext (PlaneSliceIdentity.slice hd hn f V)) y).symm

private lemma reconstruct (hg : planeMomentCondition g) (hc : uniformCompactPlane g) :
    ∃ f : E n → ℂ, (ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ g = Td f) ∧
      ∀ K : Set (E n), IsSupportSet K →
        (∀ (V : Plane d n) (y : planeOffset V),
          (∀ z : V.space, y.val + z.val ∉ K) → g V y = 0) →
        tsupport f ⊆ K := by
  obtain ⟨hd,hn,hs,_⟩ := hg.1
  obtain ⟨H,_,hp,hsm,hco,hm,_,hz⟩ := profiles hg hc
  obtain ⟨hr,hk⟩ := D02_04.compactRange (by omega) H hsm hco
  obtain ⟨f,⟨hdiff,hf,he⟩,_⟩ := hr.mpr hm
  refine ⟨f,⟨hdiff,hf,identify hd hn hs hc (hf.toSchwartzMap hdiff) hf ?_⟩,?_⟩
  · intro V w h
    exact (congrFun he.symm w).trans (hp V w h).1
  intro K hK hzero
  apply hk f hdiff hf he K hK
  intro w s hdis
  exact hz K hK.1 hK.2.1 hK.2.2 hzero w s
    (fun _ hx heq => Set.disjoint_left.mp hdis heq hx)

theorem compactPlaneRange : Expected.compactPlaneRange := by
  intro d n hd hn g hs hc
  have nec (f : E n → ℂ) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
      (he : g = Td f) : planeMomentCondition g := by
    rw [he]
    exact PlaneMoments.necessary hd hn (hk.toSchwartzMap hf)
  have uniq (f a : E n → ℂ)
      (hf : ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ g = Td f)
      (ha : ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ g = Td a) : a = f := by
    exact congrArg (fun F : SchwartzMap (E n) ℂ => ⇑F)
      (PlaneSliceIdentity.injective hd hn (a₁ := ha.2.1.toSchwartzMap ha.1)
        (a₂ := hf.2.1.toSchwartzMap hf.1) (ha.2.2.symm.trans hf.2.2))
  constructor
  · constructor
    · rintro ⟨f,⟨h,hk,he⟩,_⟩
      exact (nec f h hk he).2
    intro hm
    obtain ⟨f,hf,_⟩ := reconstruct (g := g) ⟨domain hd hn hs hc,hm⟩ hc
    exact ⟨f,hf,fun a ha => uniq f a hf ha⟩
  intro a ha hk he
  obtain ⟨f,hf,hK⟩ := reconstruct (nec a ha hk he) hc
  rw [uniq f a hf ⟨ha,hk,he⟩]
  exact hK

end JointExpansions.AN16.D02_05
