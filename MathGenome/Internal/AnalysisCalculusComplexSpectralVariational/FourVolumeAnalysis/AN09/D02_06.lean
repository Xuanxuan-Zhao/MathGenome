import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D02_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C06_09
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C04_04

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.Semigroups.Stone Filter Topology
namespace FourVolumeAnalysis.AN09
open DuhamelSpec SymmetricSpec
universe u v
variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem duhamelGraph {A : Operator ℂ H H} {U : UnitaryGroup H}
    (ha : selfAdjoint A) (hu : StoneSpec.formula A U) :
    U.infinitesimalGenerator = Complex.I • A :=
  generator_eq_of_derivativeGraph U A
    (spectral_derivative H A U ha ((stoneFormula_iff A U).mp hu))

private theorem orbitData {A : Operator ℂ H H} {U : UnitaryGroup H}
    (hg : U.infinitesimalGenerator = Complex.I • A) {x y : H}
    (hx : (x,y) ∈ A.graph) (t : ℝ) :
    HasDerivAt (fun s => U.operators s x) (Complex.I • U.operators t y) t ∧
    (U.operators t x, U.operators t y) ∈ A.graph := by
  obtain ⟨z, hz⟩ := A.mem_graph_iff'.mp hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
  have h : ((z : H), Complex.I • A z) ∈ U.infinitesimalGenerator.graph := by
    rw [hg]
    exact (Complex.I • A).mem_graph z
  obtain ⟨w, hw⟩ := U.infinitesimalGenerator.mem_graph_iff'.mp h
  obtain ⟨hw₁, hw₂⟩ := Prod.mk.inj hw
  have hd := U.hasDerivAt_orbit w t
  have hm := U.generator_graph_orbit w t
  rw [hw₁, hw₂, map_smul] at hd hm
  refine ⟨hd, ?_⟩
  rw [hg] at hm
  obtain ⟨a, ha⟩ := (Complex.I • A).mem_graph_iff'.mp hm
  obtain ⟨ha₁, ha₂⟩ := Prod.mk.inj ha
  exact A.mem_graph_iff'.mpr ⟨a, Prod.ext ha₁ (smul_right_injective H Complex.I_ne_zero ha₂)⟩

private theorem varyingOrbit (U : UnitaryGroup H) {f : ℝ → H} {t : ℝ} {v w : H}
    (hf : HasDerivAt f v t)
    (hu : HasDerivAt (fun r => U.operators r (f t)) w t) :
    HasDerivAt (fun r => U.operators r (f r)) (U.operators t v + w) t := by
  have ht : Tendsto (fun r : ℝ => t + r) (𝓝[≠] 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).add
      ((tendsto_id.mono_left nhdsWithin_le_nhds) : Tendsto id (𝓝[≠] (0 : ℝ)) (𝓝 0))
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply ((U.tendsto_apply ht hf.tendsto_slope_zero).add hu.tendsto_slope_zero).congr'
  filter_upwards [] with r
  simp only [← Complex.coe_smul, map_smul, map_sub, ← smul_add, sub_add_sub_cancel]

variable (V : UnitaryGroup H₀) (U : UnitaryGroup H) (J C : H₀ →L[ℂ] H)

private theorem orbitContinuous (x : H₀) : Continuous (orbit V U C x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact U.tendsto_apply (t := id) tendsto_id
    (C.continuous.continuousAt.tendsto.comp
      (V.tendsto_apply (t := fun r => -r) (continuous_neg.tendsto t) tendsto_const_nhds))

private theorem orbitBound (x : H₀) (s t : ℝ) :
    ‖∫ r in s..t, orbit V U C x r‖ ≤ |t - s| * ‖C‖ * ‖x‖ := by
  rw [mul_assoc, mul_comm |t - s|]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r _
  unfold orbit
  rw [LinearIsometryEquiv.norm_map]
  simpa using C.le_opNorm (V.operators (-r) x)

private theorem integralContinuous (s t : ℝ) :
    Continuous (fun x => ∫ r in s..t, orbit V U C x r) := by
  apply LipschitzWith.continuous (K := ⟨|t-s| * ‖C‖, by positivity⟩)
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  rw [← intervalIntegral.integral_sub ((orbitContinuous V U C x).intervalIntegrable s t)
    ((orbitContinuous V U C y).intervalIntegrable s t)]
  simpa only [orbit, map_sub] using! orbitBound V U C (x-y) s t

private theorem domainDeriv {A₀ : Operator ℂ H₀ H₀} {A : Operator ℂ H H}
    (hv : V.infinitesimalGenerator = Complex.I • A₀)
    (hu : U.infinitesimalGenerator = Complex.I • A)
    (h : domainCondition A₀ A J C) (x : A₀.domain) (t : ℝ) :
    HasDerivAt (orbit V U J x) (Complex.I • orbit V U C x t) t := by
  obtain ⟨hd, hm⟩ := orbitData hv (A₀.mem_graph x) (-t)
  obtain ⟨z, hz⟩ := A₀.mem_graph_iff'.mp hm
  obtain ⟨hz₁, hz₂⟩ := Prod.mk.inj hz
  have hj := h z
  rw [hz₁, hz₂] at hj
  have df := (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hd.scomp t (hasDerivAt_neg t))
  have d := varyingOrbit U df (orbitData hu hj t).1
  simpa [orbit, Function.comp_def, smul_add] using! d

theorem duhamelForIdentification : DuhamelSpec.statement.{u,v} := by
  intro H₀ _ _ _ H _ _ _ A₀ A ha₀ ha J C
  constructor
  · apply forall_congr'
    intro x
    rw [show A.graph = (hilbertAdjoint A).graph from
      congrArg LinearPMap.graph (show A = hilbertAdjoint A from ha.2),
      mem_hilbertAdjoint_graph_iff A ha.1]
    apply forall_congr'
    intro y
    rw [inner_add_right, sub_eq_iff_eq_add, add_comm]
  intro h V U hv hu x
  have gv := duhamelGraph ha₀ hv
  have gu := duhamelGraph ha hu
  have hc (y : H₀) : Continuous (fun r => Complex.I • orbit V U C y r) :=
    continuous_const.smul (orbitContinuous V U C y)
  have formula (s t : ℝ) : orbit V U J x t - orbit V U J x s =
      Complex.I • ∫ r in s..t, orbit V U C x r := by
    have ct (r : ℝ) : Continuous (fun y => orbit V U J y r) :=
      (U.operators r).continuous.comp (J.continuous.comp (V.operators (-r)).continuous)
    apply closure_minimal (s := (A₀.domain : Set H₀))
      (t := {y | orbit V U J y t - orbit V U J y s =
        Complex.I • ∫ r in s..t, orbit V U C y r}) ?_
      (isClosed_eq ((ct t).sub (ct s)) (continuous_const.smul (integralContinuous V U C s t)))
      (ha₀.1 x)
    intro y hy
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => domainDeriv V U J C gv gu h ⟨y,hy⟩ r)
      ((hc y).intervalIntegrable s t)
    rw [intervalIntegral.integral_smul] at hi
    exact hi.symm
  refine ⟨formula, orbitBound V U C x, hc x, ?_⟩
  intro t
  have hd := (intervalIntegral.integral_hasDerivAt_right
    ((hc x).intervalIntegrable 0 t) (hc x).aestronglyMeasurable.stronglyMeasurableAtFilter
    (hc x).continuousAt).add_const (orbit V U J x 0)
  have he : (fun b : ℝ => (∫ r in (0 : ℝ)..b, Complex.I • orbit V U C x r) +
      orbit V U J x 0) = orbit V U J x := by
    funext b
    rw [intervalIntegral.integral_smul, ← formula, sub_add_cancel]
  rw [he] at hd
  exact hd

end FourVolumeAnalysis.AN09
