import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Vanishing
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lichnerowicz
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.HermitianLaplacian
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Volume
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.LocallyConstant.Basic
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GreenDivergenceCore

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

noncomputable section

namespace Geo0702.Spin.Vanishing

open Set Bundle Filter MeasureTheory
open scoped Topology
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.FrameData _root_.SmoothManifolds.BoundaryData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData P202.RicciData
open P202.Geometry.ConnectionForms (pointDerivative_global section_ext section_zero_apply)
open P202.Geometry.GreenDivergenceCore (scalarDerivative_ambient)
open P202.Geometry.CurvatureAlgebra (fieldLift fieldLift_value)
open P202.Geometry.RicciScalarBianchi (exists_orthonormal_basis)
open Geo0702.BundleData Geo0702.RoughData
open Specs.Geo0702.Spin.Dirac (frameExpression)
open Specs.Geo0702.Spin.DiracSquare (HasFrameFormula)
open Specs.Geo0702.Spin.HermitianLaplacian
open Specs.Geo0702.Spin.Vanishing
open private realMetric formPairing_parts hermitianPairing_frame hermitianDiagonal
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.HermitianLaplacian
open private metric_pair_smooth oneFormPairing_smooth from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.RoughLaplacian

universe u v w

private theorem locallyConstant_of_scalarDerivative_zero
    {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {f : M → ℝ} (hf : VectorSmooth S.smoothStructure.val f)
    (hd : ∀ p (v : TangentSpace S p), scalarDerivative S f p v = 0) :
    IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq f).mpr
  intro p
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨U, hU, hpU, F, hF, hEq⟩ := (hf p).2 c hc hp
  obtain ⟨V, hVe, hV, hpV⟩ := mem_nhds_iff.mp hEq
  let W := c.target ∩ c.symm ⁻¹' V
  have hW : IsOpen W := c.isOpen_inter_preimage_symm hV
  have hpW : c p ∈ W := ⟨c.map_source hp, by simpa only [mem_preimage, c.left_inv hp] using hpV⟩
  obtain ⟨W₀, hW₀, eW₀⟩ := (isOpen_induced_iff
    (f := (Subtype.val : ModelSpace n .euclidean → Euclidean n))).mp hW
  have hpW₀ : (c p).val ∈ W₀ := by
    change c p ∈ Subtype.val ⁻¹' W₀
    rwa [eW₀]
  obtain ⟨r, hr, hrsub⟩ :=
    Metric.isOpen_iff.mp (hU.inter hW₀) (c p).val ⟨hpU, hpW₀⟩
  let Q := Metric.ball (c p).val r ∩ modelSet n .euclidean
  have hQ : Convex ℝ Q := (convex_ball _ _).inter (show Convex ℝ (modelSet n .euclidean) from convex_univ)
  have hD (z : Euclidean n) (hz : z ∈ Q) : fderiv ℝ F z = 0 := by
    let z' : ModelSpace n .euclidean := ⟨z, hz.2⟩
    have hzW : z' ∈ W := by
      rw [← eW₀]
      exact (hrsub hz.1).2
    have hcp : c (c.symm z') = z' := c.right_inv hzW.1
    have he : (fun q => F (c q).val) =ᶠ[𝓝 (c.symm z')] f := by
      filter_upwards [hV.mem_nhds hzW.2] with q hq
      exact hVe hq
    ext x
    let e := (tangentStructure S).fiberCoordinates.equiv c hc
      (c.symm z') (c.map_target hzW.1)
    have h := scalarDerivative_ambient c hc (c.symm z') (c.map_target hzW.1)
      (hf _) F U hU (by simpa only [hcp] using (hrsub hz.1).1) hF he (e.symm x)
    rw [hd] at h
    change 0 = fderiv ℝ F (c (c.symm z')).val (e (e.symm x)) at h
    simpa only [hcp, LinearEquiv.apply_symm_apply, zero_apply] using h.symm
  have hFD (z : Euclidean n) (hz : z ∈ Q) :
      HasFDerivWithinAt F (0 : Euclidean n →L[ℝ] ℝ) Q z := by
    have hdiff : DifferentiableAt ℝ F z :=
      (hF.contDiffAt (hU.mem_nhds (hrsub hz.1).1)).differentiableAt (by simp)
    simpa only [hD z hz] using hdiff.hasFDerivAt.hasFDerivWithinAt (s := Q)
  have hpQ : (c p).val ∈ Q := ⟨Metric.mem_ball_self hr, (c p).property⟩
  have hconst (z : Euclidean n) (hz : z ∈ Q) : F z = F (c p).val := by
    have h := hQ.norm_image_sub_le_of_norm_hasFDerivWithin_le hFD
      (C := 0) (by intro z hz; simp) hpQ hz
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using h) (norm_nonneg _)))
  have hball : ∀ᶠ q in 𝓝 p, (c q).val ∈ Metric.ball (c p).val r :=
    ((continuous_subtype_val.continuousAt.comp (c.continuousAt hp)).preimage_mem_nhds
      (Metric.ball_mem_nhds _ hr))
  filter_upwards [hEq, hball] with q hq hqb
  rw [← hq, hconst (c q).val ⟨hqb, (c q).property⟩]
  exact hEq.self_of_nhds

section Energy

variable {n k : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
  {B : SmoothVectorBundle S (k + k) ι E} {J : ComplexStructure B}

private theorem conclusions (g : RiemannianMetric S) (T : CurvatureTensor S)
    (L : Connection (tangentBundle S)) (hL : IsLeviCivita g L)
    (H : HermitianMetric J) (C : Connection B) (hC : IsHermitianConnection J H C)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (D : Section B → Section B) (hD : HasFrameFormula g C cl D)
    (hSquare : ∀ (s : Section B) (x : M), (D (D s)).val x =
      roughLaplacian g L C s x + ((1 / 4 : ℝ) * scalarCurvature g T x) • s.val x)
    (hClosed : Geo0702.IsClosedManifold S) :
    Conclusions g T H C D := by
  classical
  letI : MeasurableSpace M := borel M
  let μ := Specs.Geo0702.Core.Volume.measureValue g
  let normSq (s : Section B) (x : M) := (H.form x (s.val x) (s.val x)).re
  let energy (s : Section B) (x : M) :=
    (formPairingValue g H x ((sectionDerivative C s).val x) ((sectionDerivative C s).val x)).re
  let potential (s : Section B) (x : M) := ((1 / 4 : ℝ) * scalarCurvature g T x) * normSq s x
  have hD0 : D 0 = 0 := by
    apply section_ext
    intro x
    obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
    rw [hD 0 x b hb, frameExpression, section_zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [← fieldLift_value x (b i), pointDerivative_global B C]
    simp
  have hintegral (s : Section B) (hs : D s = 0) :
      Integrable (energy s + potential s) μ ∧ (∫ x, (energy s + potential s) x ∂μ) = 0 := by
    have hc : IsCompact (sectionSupport s.val) :=
      hClosed.1.of_isClosed_subset isClosed_closure (subset_univ _)
    have hi : sectionSupport s.val ⊆ (intrinsicBoundary S)ᶜ := by rw [hClosed.2]; simp
    obtain ⟨hf, hj, he, _⟩ := hermitianLaplacian_energy g H L C s hL hC hc hi
    let j (x : M) := H.form x (roughLaplacian g L C s x) (s.val x)
    change Integrable j μ at hj
    change (∫ x, j x ∂μ) = ∫ x, formPairingValue g H x
      ((sectionDerivative C s).val x) ((sectionDerivative C s).val x) ∂μ at he
    have hpot : potential s = fun x => -(j x).re := by
      funext x
      have hx := hSquare s x
      rw [hs, hD0, section_zero_apply] at hx
      have hrough := eq_neg_of_add_eq_zero_left hx.symm
      simp [potential, normSq, j, hrough]
    have hfi : Integrable (energy s) μ := hf.re
    have hji : Integrable (fun x => (j x).re) μ := hj.re
    have he' : (∫ x, (j x).re ∂μ) = ∫ x, energy s x ∂μ := by
      change (∫ x, RCLike.re (j x) ∂μ) = ∫ x, RCLike.re (formPairingValue g H x
        ((sectionDerivative C s).val x) ((sectionDerivative C s).val x)) ∂μ
      rw [integral_re hj, integral_re hf, he]
    have hpi : Integrable (potential s) μ := by rw [hpot]; exact hji.neg
    refine ⟨hfi.add hpi, ?_⟩
    change (∫ x, energy s x + potential s x ∂μ) = 0
    rw [integral_add hfi hpi, hpot, integral_neg, he', add_neg_cancel]
  have hvanish (hScal : ∀ x, 0 ≤ scalarCurvature g T x) (s : Section B) (hs : D s = 0) :
      IsParallelSection C s ∧
        ∀ p, 0 < scalarCurvature g T p → ∀ x ∈ connectedComponent p, s.val x = 0 := by
    have hNs : VectorSmooth S.smoothStructure.val (normSq s) := metric_pair_smooth (realMetric H) s s
    have hE (x : M) (b : Module.Basis (Fin n) ℝ (TangentSpace S x))
        (hb : IsOrthonormalBasis g x b) :
        energy s x = ∑ i, (H.form x ((sectionDerivative C s).val x (b i))
          ((sectionDerivative C s).val x (b i))).re := by
      simp only [energy, hermitianPairing_frame g H x _ _ b hb, Complex.re_sum]
    have hEn (x : M) : 0 ≤ energy s x := by
      obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
      rw [hE x b hb]
      exact Finset.sum_nonneg fun i _ => (hermitianDiagonal H x _).1
    have hPn (x : M) : 0 ≤ potential s x :=
      mul_nonneg (mul_nonneg (by norm_num) (hScal x)) (hermitianDiagonal H x _).1
    have hEc : Continuous (energy s) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      rw [show energy s = (fun x => oneFormPairing g (realMetric H) x
          ((sectionDerivative C s).val x) ((sectionDerivative C s).val x)) from
        funext fun p => (formPairing_parts g H C hC s (sectionDerivative C s) p).1]
      exact (oneFormPairing_smooth g (realMetric H) _ _ x).1
    have hSc : Continuous (scalarCurvature g T) :=
      continuous_iff_continuousAt.mpr fun x =>
        ((_root_.SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
          ((_root_.SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp
            (P202.Geometry.RicciScalarBianchi.scalar_smooth g T) x)).1
    have hPc : Continuous (potential s) :=
      (continuous_const.mul hSc).mul (continuous_iff_continuousAt.mpr fun x => (hNs x).1)
    obtain ⟨hi, hz⟩ := hintegral s hs
    have hzero := Geo0702.Volume.eq_zero_of_integral_eq_zero g (energy s + potential s)
      (hEc.add hPc) (fun x => add_nonneg (hEn x) (hPn x)) hi hz
    have hEz (x : M) : energy s x = 0 := by
      have hx := hzero x
      change energy s x + potential s x = 0 at hx
      linarith [hEn x, hPn x]
    have hPz (x : M) : potential s x = 0 := by
      have hx := hzero x
      change energy s x + potential s x = 0 at hx
      simpa [hEz x] using hx
    have hnderiv (x : M) : (sectionDerivative C s).val x = 0 := by
      obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
      have hsum := hEz x
      rw [hE x b hb] at hsum
      apply b.ext
      intro i
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => (hermitianDiagonal H x ((sectionDerivative C s).val x (b j))).1)).mp
        hsum i (Finset.mem_univ i)
      by_contra hne
      exact (ne_of_gt (H.positive x _ (by simpa using hne))) hz
    have hpar : IsParallelSection C s := by
      intro X
      apply section_ext
      intro x
      rw [section_zero_apply, ← pointDerivative_global B C s x X]
      change (sectionDerivative C s).val x (X.val x) = 0
      rw [hnderiv x, LinearMap.zero_apply]
    refine ⟨hpar, ?_⟩
    have hloc : IsLocallyConstant (normSq s) := by
      apply locallyConstant_of_scalarDerivative_zero hNs
      intro p v
      rw [← fieldLift_value p v]
      exact (hC.2 (fieldLift p v) s s p).1.trans (by simp [hpar (fieldLift p v)])
    intro p hp x hx
    have hNp : normSq s p = 0 := by
      have hz := hPz p
      unfold potential at hz
      exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt (mul_pos (by norm_num) hp))
    have hNx := (hloc.apply_eq_of_isPreconnected isPreconnected_connectedComponent hx
      (mem_connectedComponent (x := p))).trans hNp
    by_contra hn
    exact (ne_of_gt (H.positive x _ hn)) hNx
  refine ⟨fun s hs => hintegral s hs, hvanish, ?_⟩
  intro hScal s hs
  apply section_ext
  intro x
  rw [section_zero_apply]
  exact (hvanish (fun p => (hScal p).le) s hs).2 x (hScal x) x mem_connectedComponent

end Energy

private theorem vanishing_of_lichnerowicz
    (formula : Specs.Geo0702.Spin.Lichnerowicz.Formula.{u}) : HarmonicSpinors.{u} := by
  intro n M Q _ _ S K D g o F P hClosed hn L hL T hT
  let m := n / 2
  have hdim : n = 2 * m ∨ n = 2 * m + 1 := by dsimp [m]; omega
  letI := F.frames.topology
  obtain ⟨a, ha, R, hR, e, A, ρ, hρ, α, ω, hω, J, H, rep, cl, C,
    hrep, hJ, hH, hcl, hlocal, hmoving, hC, op, hop, hSquare⟩ :=
    formula F P hn hdim L hL T hT
  letI := A.addCommGroup
  letI := A.module
  letI := A.topology
  exact ⟨a, ha, R, hR, e, A, ρ, hρ, α, ω, hω, J, H, rep, cl, C,
    hrep, hJ, hH, hcl, hlocal, hmoving, hC, op, hop,
    conclusions g T L hL H C hC cl op hop hSquare hClosed⟩

theorem harmonicSpinors : HarmonicSpinors.{u} :=
  vanishing_of_lichnerowicz Geo0702.Spin.Lichnerowicz.formula

end Geo0702.Spin.Vanishing
