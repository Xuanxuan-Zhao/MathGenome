import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SpatialTrace
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Spatial

noncomputable section
open MeasureTheory P201 P201Specs.Trace P201.SobolevScalars
open scoped ContDiff
namespace FourVolumes.EQ01.SpatialTrace
open Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem realTrace : Spec.realTrace := P201.Trace.full_exact_trace

variable {m : ℕ} {Ω : Domain (m+1)} {h : IsBoundedLipschitzOpen Ω}

private abbrev embed (Ω : Domain (m+1)) := mapH Complex.ofRealCLM Ω 1

private lemma reconstruct (u : H ℂ Ω 1) :
    u = embed Ω (realPart Ω u) + Complex.I • embed Ω (imagPart Ω u) :=
  mapH_reconstruction 1 u

private lemma parts (a b : H ℝ Ω 1) :
    realPart Ω (embed Ω a + Complex.I • embed Ω b) = a ∧
    imagPart Ω (embed Ω a + Complex.I • embed Ω b) = b := by
  let u := embed Ω a + Complex.I • embed Ω b
  have hu : ∀ᵐ x ∂domainMeasure Ω, hUnderlying Ω 1 u x =
      (hUnderlying Ω 1 a x : ℂ) + Complex.I * (hUnderlying Ω 1 b x : ℂ) := by
    unfold u
    rw [map_add, map_smul]
    filter_upwards [Lp.coeFn_add (hUnderlying Ω 1 (embed Ω a))
      (Complex.I • hUnderlying Ω 1 (embed Ω b)),
      Lp.coeFn_smul Complex.I (hUnderlying Ω 1 (embed Ω b)),
      mapH_underlying_ae Complex.ofRealCLM 1 a,
      mapH_underlying_ae Complex.ofRealCLM 1 b] with x ha hb hc hd
    unfold embed at *
    rw [ha, Pi.add_apply, hb, Pi.smul_apply, hc, hd]
    rfl
  constructor
  · apply hilbertUnderlyingInjective Ω 1
    apply Lp.ext
    filter_upwards [hu, mapH_underlying_ae Complex.reCLM 1 u] with x hx hr
    exact hr.trans (by rw [hx]; simp)
  · apply hilbertUnderlyingInjective Ω 1
    apply Lp.ext
    filter_upwards [hu, mapH_underlying_ae Complex.imCLM 1 u] with x hx hi
    exact hi.trans (by rw [hx]; simp)

private lemma scalarParts (z : ℂ) (u : H ℂ Ω 1) :
    realPart Ω (z • u) = z.re • realPart Ω u - z.im • imagPart Ω u ∧
    imagPart Ω (z • u) = z.im • realPart Ω u + z.re • imagPart Ω u := by
  let a := realPart Ω u
  let b := imagPart Ω u
  have hu : ∀ᵐ x ∂domainMeasure Ω, hUnderlying Ω 1 (z • u) x =
      z * hUnderlying Ω 1 u x := by
    rw [map_smul]
    exact Lp.coeFn_smul z _
  constructor
  · apply hilbertUnderlyingInjective Ω 1
    rw [map_sub, map_smul (hUnderlying Ω 1) z.re, map_smul (hUnderlying Ω 1) z.im]
    apply Lp.ext
    filter_upwards [hu, mapH_underlying_ae Complex.reCLM 1 (z • u),
      mapH_underlying_ae Complex.reCLM 1 u, mapH_underlying_ae Complex.imCLM 1 u,
      Lp.coeFn_sub (z.re • hUnderlying Ω 1 a) (z.im • hUnderlying Ω 1 b),
      Lp.coeFn_smul z.re (hUnderlying Ω 1 a), Lp.coeFn_smul z.im (hUnderlying Ω 1 b)]
      with x hx hr ha hb hs h₁ h₂
    refine hr.trans (Eq.trans ?_ hs.symm)
    rw [hx, Pi.sub_apply, h₁, h₂, Pi.smul_apply, Pi.smul_apply]
    unfold a b Spec.realPart imagPart
    rw [ha, hb]
    rfl
  · apply hilbertUnderlyingInjective Ω 1
    rw [map_add, map_smul (hUnderlying Ω 1) z.im, map_smul (hUnderlying Ω 1) z.re]
    apply Lp.ext
    filter_upwards [hu, mapH_underlying_ae Complex.imCLM 1 (z • u),
      mapH_underlying_ae Complex.reCLM 1 u, mapH_underlying_ae Complex.imCLM 1 u,
      Lp.coeFn_add (z.im • hUnderlying Ω 1 a) (z.re • hUnderlying Ω 1 b),
      Lp.coeFn_smul z.im (hUnderlying Ω 1 a), Lp.coeFn_smul z.re (hUnderlying Ω 1 b)]
      with x hx hi ha hb hs h₁ h₂
    refine hi.trans (Eq.trans ?_ hs.symm)
    rw [hx, Pi.add_apply, h₁, h₂, Pi.smul_apply, Pi.smul_apply]
    unfold a b Spec.realPart imagPart
    rw [ha, hb]
    simp [Complex.mul_im, add_comm]

private lemma parts_ext {u v : H ℂ Ω 1}
    (hr : realPart Ω u = realPart Ω v) (hi : imagPart Ω u = imagPart Ω v) : u = v :=
  (reconstruct u).trans (by rw [hr, hi]; exact (reconstruct v).symm)

private def traceC (T : H ℝ Ω 1 →L[ℝ] Hhalf Ω h) :
    H ℂ Ω 1 →L[ℝ] Data Ω h :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((T.comp (realPart Ω)).prod (T.comp (imagPart Ω)))

private def liftC (L : Hhalf Ω h →L[ℝ] H ℝ Ω 1) :
    Data Ω h →L[ℝ] H ℂ Ω 1 :=
  ((embed Ω).comp L).comp (WithLp.fstL 2 ℝ _ _) +
    Complex.I • (((embed Ω).comp L).comp (WithLp.sndL 2 ℝ _ _))

private lemma lift_parts (L : Hhalf Ω h →L[ℝ] H ℝ Ω 1) (g : Data Ω h) :
    realPart Ω (liftC L g) = L g.ofLp.1 ∧ imagPart Ω (liftC L g) = L g.ofLp.2 :=
  parts _ _

private lemma transfer (T : H ℝ Ω 1 →L[ℝ] Hhalf Ω h)
    (L : Hhalf Ω h →L[ℝ] H ℝ Ω 1)
    (smooth : AgreesWithSmooth T) (inv : ∀ g, T (L g) = g)
    (ker : T.ker = P201Specs.hZeroSubmodule ℝ Ω) :
    Exact (traceC T) (liftC L) := by
  have right (g : Data Ω h) : traceC T (liftC L g) = g := by
    change WithLp.toLp 2 (T (realPart Ω (liftC L g)), T (imagPart Ω (liftC L g))) = g
    rw [(lift_parts L g).1, (lift_parts L g).2, inv, inv]
  refine ⟨?_, ?_, fun g => ⟨_, right g⟩, right, ?_, ?_⟩
  · intro z u
    change WithLp.toLp 2 (T (realPart Ω (z • u)), T (imagPart Ω (z • u))) = _
    rw [(scalarParts z u).1, (scalarParts z u).2, map_sub, map_add,
      map_smul T, map_smul T, map_smul T, map_smul T]
    rfl
  · intro z g
    apply parts_ext
    · rw [(lift_parts L _).1, (scalarParts z _).1, (lift_parts L g).1, (lift_parts L g).2]
      change L (z.re • g.ofLp.1 - z.im • g.ofLp.2) = _
      rw [map_sub, map_smul, map_smul]
    · rw [(lift_parts L _).2, (scalarParts z _).2, (lift_parts L g).1, (lift_parts L g).2]
      change L (z.im • g.ofLp.1 + z.re • g.ofLp.2) = _
      rw [map_add, map_smul, map_smul]
  · intro u
    have hk (v : H ℝ Ω 1) : T v = 0 ↔ v ∈ P201Specs.hZeroSubmodule ℝ Ω := by
      rw [← ker]; rfl
    constructor
    · intro hu
      have ha : T (realPart Ω u) = 0 := congrArg (fun g : Data Ω h => g.ofLp.1) hu
      have hb : T (imagPart Ω u) = 0 := congrArg (fun g : Data Ω h => g.ofLp.2) hu
      rw [reconstruct u]
      exact Submodule.add_mem _ (mapH_zero Complex.ofRealCLM ⟨_, (hk _).mp ha⟩)
        (Submodule.smul_mem _ _ (mapH_zero Complex.ofRealCLM ⟨_, (hk _).mp hb⟩))
    · intro hu
      have ha := (hk (realPart Ω u)).mpr (mapH_zero Complex.reCLM ⟨u, hu⟩)
      have hb := (hk (imagPart Ω u)).mpr (mapH_zero Complex.imCLM ⟨u, hu⟩)
      change WithLp.toLp 2 (T (realPart Ω u), T (imagPart Ω u)) = _
      rw [ha, hb]
      rfl
  · intro u f hf hu
    have ha := smooth (realPart Ω u) (fun x => (f x).re)
      (Complex.reCLM.contDiff.comp hf) (by
        filter_upwards [mapH_underlying_ae Complex.reCLM 1 u, hu] with x hx hy
        exact hx.trans (congrArg Complex.reCLM hy))
    have hb := smooth (imagPart Ω u) (fun x => (f x).im)
      (Complex.imCLM.contDiff.comp hf) (by
        filter_upwards [mapH_underlying_ae Complex.imCLM 1 u, hu] with x hx hy
        exact hx.trans (congrArg Complex.imCLM hy))
    exact Filter.Eventually.and ha hb

theorem complexTrace : Spec.complexTrace := by
  intro m Ω h
  obtain ⟨T,L,hs,_,hi,hk⟩ := P201.Trace.full_exact_trace.2.2.1 m Ω h
  exact ⟨_, _, transfer T L hs hi hk⟩

theorem complexEndpoint : Spec.complexEndpoint := by
  intro Ω h
  obtain ⟨n,a,b,T,L,hab,hinj,hd,hΩ,hfront,hs,hi,hk,ha⟩ :=
    P201.Trace.endpoint_affine Ω h
  refine ⟨n,a,b,traceC T,liftC L,hab,hinj,hd,hΩ,hfront,transfer T L hs hi hk,?_⟩
  intro g i
  rw [(lift_parts L g).1, (lift_parts L g).2]
  exact ⟨ha _ i, ha _ i⟩

end FourVolumes.EQ01.SpatialTrace
