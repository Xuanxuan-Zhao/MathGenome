import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeOverlapAction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeLogModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeBallGeometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeBundleAtlas
import MathGenome.Internal.FourierSobolev.P102.Trace.ExactTrace
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.TransverseIsolation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpLocal
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Matrix.Normed
import MathGenome.Internal.FourierSobolev.P102.U4.ChainProduct
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeSpaces
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.FaithfulUnitary
import MathGenome.Internal.FourierSobolev.P102.Sobolev.Rellich

noncomputable section

namespace IndexGeometry.GEO12.Support.GaugeSpaces

-- Use the same predicates as the bundle atlas and overlap lemmas.
abbrev Connection := @_root_.IndexGeometry.GEO12.GaugeSpaces.Connection
abbrev GaugeMap := @_root_.IndexGeometry.GEO12.GaugeSpaces.GaugeMap
abbrev Acts := @_root_.IndexGeometry.GEO12.GaugeSpaces.Acts
abbrev WeakCoulomb := @_root_.IndexGeometry.GEO12.GaugeSpaces.WeakCoulomb
abbrev WeakYangMills := @_root_.IndexGeometry.GEO12.GaugeSpaces.WeakYangMills

end IndexGeometry.GEO12.Support.GaugeSpaces

open MeasureTheory TopologicalSpace P102.U4 P102.Sobolev
open scoped NNReal ENNReal ContDiff Matrix
namespace IndexGeometry.GEO12.GaugeSpaces
theorem faithful : Specs.IndexGeometry.GEO12.GaugeSpaces.faithful :=
  GeoEleven.D03.faithfulUnitary

variable {Ω : Opens X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def SmoothRep (Ω : Opens X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : E → X → ℂ) :=
  ∃ F : E → DomainLp ℂ Ω p, ContDiff ℝ ∞ F ∧ ∀ a,
    (F a : X → ℂ) =ᵐ[volume.restrict (Ω : Set X)] f a

variable {f g : E → X → ℂ}
private theorem SmoothRep.add (hf : SmoothRep Ω p f) (hg : SmoothRep Ω p g) :
    SmoothRep Ω p (fun a x => f a x + g a x) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  refine ⟨_, hF.add hG, fun a => ?_⟩
  filter_upwards [Lp.coeFn_add (F a) (G a), eF a, eG a] with x h h₁ h₂
  exact h.trans (congrArg₂ (· + ·) h₁ h₂)

private theorem SmoothRep.sub (hf : SmoothRep Ω p f) (hg : SmoothRep Ω p g) :
    SmoothRep Ω p (fun a x => f a x - g a x) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  refine ⟨_, hF.sub hG, fun a => ?_⟩
  filter_upwards [Lp.coeFn_sub (F a) (G a), eF a, eG a] with x h h₁ h₂
  exact h.trans (congrArg₂ (· - ·) h₁ h₂)

private theorem SmoothRep.sum {ι : Type} (s : Finset ι) (b : ι → E → X → ℂ)
    (hb : ∀ i, SmoothRep Ω p (b i)) :
    SmoothRep Ω p (fun a x => ∑ i ∈ s, b i a x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => 0, contDiff_const, fun _ => Lp.coeFn_zero ..⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hb i).add ih

private theorem SmoothRep.mul {q : ℝ≥0∞} [Fact (1 ≤ q)] [ENNReal.HolderTriple q q p]
    (hf : SmoothRep Ω q f) (hg : SmoothRep Ω q g) :
    SmoothRep Ω p (fun a x => f a x * g a x) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  let B := ContinuousLinearMap.mul ℝ ℂ
  let L := B.holderL (volume.restrict (Ω : Set X)) q q p
  refine ⟨fun a => L (F a) (G a), (L.contDiff.comp hF).clm_apply hG, fun a => ?_⟩
  filter_upwards [B.coeFn_holder (r := p) (F a) (G a), eF a, eG a] with x h h₁ h₂
  exact h.trans (congrArg₂ (· * ·) h₁ h₂)

private theorem twiceInclusion (e : GraphPieces.Ambient 3 ≃ₗᵢ[ℝ] X) (Ω : Opens X)
    (hΩ : P102.Sobolev.Geometry.IsLipschitzOpen
      (Extension.geometricOpen e Ω : Set (GraphPieces.Ambient 3)))
    (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ ((2*p : ℝ≥0) : ℝ≥0∞))]
    (hp : 2 ≤ p) (hp4 : p < 4) : HasSobolevInclusion ℂ Ω p (2*p : ℝ≥0) := by
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp
  have hq : 1 ≤ 2*p := hp1.trans (by rw [two_mul]; exact le_self_add)
  rcases hp.eq_or_lt with he|ht
  · have eq : 2*p = criticalExponent 4 p := by rw [← he]; norm_num [criticalExponent]; apply NNReal.eq; norm_num
    generalize h : 2*p = q at *
    clear h
    subst q
    obtain ⟨_,h⟩ := subcritical_lipschitz 3 (by decide) e Ω hΩ p hp1 (by norm_num; exact hp4)
    exact (h ℂ).2
  · have strict : 2*p < criticalExponent (3+1) p := by
      norm_num [criticalExponent]
      rw [lt_div_iff₀ (tsub_pos_iff_lt.mpr hp4)]
      have h : 4 - p < 2 := by
        rw [tsub_lt_iff_right hp4.le]
        exact lt_of_eq_of_lt (by norm_num : (4:ℝ≥0) = 2 + 2) (add_lt_add_right ht 2)
      calc
        _ < 2*p*2 := mul_lt_mul_of_pos_left h (by positivity)
        _ = _ := by ring
    obtain ⟨J,hJ,rJ,_⟩ := Rellich.lebesgue 3 e Ω hΩ p (2*p) hp1 hq (fun _ => strict) ℂ
    exact ⟨J,hJ,rJ⟩

private theorem doubleHolder (p : ℝ≥0) :
    ENNReal.HolderTriple ((2*p : ℝ≥0) : ℝ≥0∞) ((2*p : ℝ≥0) : ℝ≥0∞) p := by
  constructor
  rw [← two_mul, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.mul_inv (by simp) (by simp),
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private theorem coordSmooth {r : ℕ} (i : I) (u v : Fin r) :
    ContDiff ℝ ∞ (fun a : I → Coeff Ω p r 1 => a i u v) := by
  exact (contDiff_apply ℝ (fun _ : Fin r => P102.U4.Sobolev ℂ Ω 1 p) v).comp
    ((contDiff_apply ℝ (fun _ : Fin r => Fin r → P102.U4.Sobolev ℂ Ω 1 p) u).comp
      (contDiff_apply ℝ (fun _ : I => Coeff Ω p r 1) i))

set_option maxHeartbeats 800000 in
theorem smoothCurvature : Specs.IndexGeometry.GEO12.GaugeSpaces.smoothCurvature := by
  intro e Ω hΩ p _ hp hp4 r
  let q := 2*p
  have hq : 1 ≤ q := by unfold q; rw [two_mul]; exact le_trans (by norm_num : (1:ℝ≥0) ≤ 2) (hp.trans le_self_add)
  let : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
  let : ENNReal.HolderTriple (q : ℝ≥0∞) q p := doubleHolder p
  obtain ⟨J,_,hJ⟩ := twiceInclusion e Ω hΩ p hp hp4
  let A := I → Coeff Ω p r 1
  have hv (i : I) (u v : Fin r) :
      SmoothRep Ω q (fun (a : A) x => value (a i) x u v) :=
    ⟨fun a => J (a i u v), (J.restrictScalars ℝ).contDiff.comp (coordSmooth i u v),
      fun a => hJ (a i u v)⟩
  have hd (i j : I) (u v : Fin r) :
      SmoothRep Ω p (fun (a : A) x => partialAt (a j) i x u v) := by
    let D : P102.U4.Sobolev ℂ Ω 1 p →L[ℂ] DomainLp ℂ Ω p :=
      (PiLp.proj 1 _ (firstIndex i)).comp (sobolevSubmodule ℂ Ω 1 p).subtypeL
    exact ⟨fun a => D (a j u v), (D.restrictScalars ℝ).contDiff.comp (coordSmooth j u v),
      fun _ => Filter.EventuallyEq.rfl⟩
  have hm (i j : I) (u v : Fin r) :
      SmoothRep Ω p (fun (a : A) x => (value (a i) x * value (a j) x) u v) := by
    simp only [Matrix.mul_apply]
    exact SmoothRep.sum Finset.univ _ fun k => (hv i u k).mul (hv j k v)
  have hf (i j : I) (u v : Fin r) :
      SmoothRep Ω p (fun (a : A) x => strength a i j x u v) :=
    ((hd i j u v).sub (hd j i u v)).add ((hm i j u v).sub (hm j i u v))
  unfold SmoothRep at hf
  choose F hF hrep using hf
  refine ⟨fun a i j u v => F i j u v a, ?_, fun a i j u v => hrep i j u v a⟩
  exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    contDiff_pi.mpr fun u => contDiff_pi.mpr fun v => hF i j u v
end IndexGeometry.GEO12.GaugeSpaces

namespace IndexGeometry.GEO12.GaugeSpaces
open scoped _root_.Manifold Matrix.Norms.Operator
open Specs.GeoEleven.IsometryMatrices GeoEleven
open private exists_faithful_matrix from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.FaithfulUnitary

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem faithfulPairing : Specs.IndexGeometry.GEO12.GaugeSpaces.faithfulPairing := by
  intro E G _ _ _ _ _ _ _ _ _ _
  obtain ⟨n, _, π, hπ⟩ := exists_faithful_matrix (E := E) (G := G)
  let R := Gauge.Mat n
  let A := IsometryModel R
  let U := unitarySubgroup Rˣ
  let j : Matrix.unitaryGroup (Fin n) ℂ ≃* U := unitarySubgroupUnitsEquiv.symm
  let f : G →* U := j.toMonoidHom.comp π.toMonoidHom
  let i : U → R := fun u => (u.val : R)
  let ρ : G →* R := {
    toFun := fun g => (π g).val
    map_one' := by simp
    map_mul' := by intros; simp }
  let : CompleteSpace R := FiniteDimensional.complete ℂ R
  let emb := (Units.isOpenEmbedding_val (R := R)).isEmbedding
  let : T2Space Rˣ := emb.t2Space
  let : SecondCountableTopology U :=
    (emb.comp Topology.IsEmbedding.subtypeVal).secondCountableTopology
  have hcont : Continuous f := by
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    apply emb.continuous_iff.mpr
    exact π.continuous.subtype_val
  obtain ⟨c, _, hm, hi, hl, _, _⟩ := GeoEleven.IsometryMatrices.isometryMatricesGeometry n ℂ
  let : ChartedSpace A U := c
  let : IsManifold 𝓘(ℝ, A) ∞ U := hm
  let : LieGroup 𝓘(ℝ, A) ∞ U := hl
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ f := continuousHomomorphism_smooth f hcont
  have hfi := InjectiveDifferential.injective_mfderiv_of_injective f hf (j.injective.comp hπ) 1
  have hs : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, R) ∞ i := hi.1.1
  refine ⟨n, ρ, Subtype.val_injective.comp hπ, fun g => (π g).property, hs.comp hf, ?_⟩
  let D : TangentSpace 𝓘(ℝ, E) (1 : G) →ₗ[ℝ] R :=
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) ρ 1).toLinearMap
  have hD : Function.Injective D := by
    change Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) (i ∘ f) 1)
    rw [mfderiv_comp _ (hs.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _)]
    exact (hi.1.2 (f 1)).comp hfi
  refine ⟨hD, fun b => ?_⟩
  obtain ⟨L,hL⟩ := D.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hD)
  refine ⟨b.compl₁₂ L L, fun x y => ?_⟩
  change b (L.comp D x) (L.comp D y) = _
  rw [hL]
  rfl
end IndexGeometry.GEO12.GaugeSpaces

namespace IndexGeometry.GEO12.GaugeSpaces

theorem Acts.unique {Ω : Opens X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℕ}
    {a b c : I → Coeff Ω p r 1} {g : Coeff Ω p r 2}
    (hb : Acts a g b) (hc : Acts a g c) : b = c := by
  funext i u v
  apply sobolevUnderlying_injective Ω 1 p
  apply Lp.ext
  filter_upwards [hb, hc] with x h k
  exact congrArg (fun M : Gauge.Mat r => M u v) ((h i).trans (k i).symm)

end IndexGeometry.GEO12.GaugeSpaces

namespace IndexGeometry.GEO12.GaugeSpaces
open Filter
open scoped Topology
abbrev W (Ω : Opens X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :=
  P102.U4.Sobolev ℂ Ω k p

variable {Ω : Opens X} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

def jetSum (α β : SobolevIndex 4 1) : SobolevIndex 4 2 :=
  ⟨α.val + β.val, by rw [Multiset.card_add]; exact Nat.add_le_add α.property β.property⟩

def jetPart (Ω : Opens X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (β : SobolevIndex 4 1) :
    W Ω p 2 →L[ℂ] W Ω p 1 := by
  let T : W Ω p 2 →L[ℂ] SobolevTuple ℂ Ω 1 p :=
    (PiLp.continuousLinearEquiv 1 ℂ _).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun α =>
        (PiLp.proj 1 _ (jetSum α β)).comp (sobolevSubmodule ℂ Ω 2 p).subtypeL)
  refine T.codRestrict (sobolevSubmodule ℂ Ω 1 p) ?_
  intro u
  apply (mem_sobolevSubmodule_iff Ω 1 p _).mpr
  intro α
  apply (distributionPartial_eq_regularLp_iff Ω p _ _ _).mp
  change distributionPartial α.val (regularDistribution Ω
    (sobolevDerivative u (jetSum (zeroSobolevIndex 4 1) β))) =
      regularDistribution Ω (sobolevDerivative u (jetSum α β))
  rw [← sobolev_derivative_distribution, ← sobolev_derivative_distribution,
    ← derivative_add]
  simp [jetSum, zeroSobolevIndex]

theorem jetPart_value (β : SobolevIndex 4 1) (u : W Ω p 2) :
    sobolevUnderlying (jetPart Ω p β u) = sobolevDerivative u ⟨β.val, β.property.trans (by decide)⟩ := by
  change sobolevDerivative u (jetSum (zeroSobolevIndex 4 1) β) = _
  simp [jetSum, zeroSobolevIndex]

private theorem raiseIntegrability (h : HasSobolevInclusion ℂ Ω p q) :
    ∃ T : W Ω p 2 →L[ℂ] W Ω q 1, ∀ u,
      sobolevUnderlying (T u) =ᵐ[volume.restrict (Ω : Set X)] sobolevUnderlying u := by
  obtain ⟨J,_,hJ⟩ := h
  let L : W Ω p 2 →L[ℂ] SobolevTuple ℂ Ω 1 q :=
    (PiLp.continuousLinearEquiv 1 ℂ _).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun α => J.comp (jetPart Ω p α))
  have e (u : W Ω p 2) (α : SobolevIndex 4 1) :
      L u α =ᵐ[volume.restrict (Ω : Set X)] sobolevDerivative u
        ⟨α.val, α.property.trans (by decide)⟩ := by
    rw [← jetPart_value α u]
    exact hJ _
  have mem (u : W Ω p 2) : L u ∈ sobolevSubmodule ℂ Ω 1 q := by
    apply (mem_sobolevSubmodule_iff Ω 1 q _).mpr
    intro α φ
    have transfer (β : SobolevIndex 4 1) (ψ : TestSpace ℂ Ω) :
        lpTestPairing Ω q ψ (L u β) =
          lpTestPairing Ω p ψ (sobolevDerivative u ⟨β.val, β.property.trans (by decide)⟩) := by
      rw [lpTestPairing_eq_integral, lpTestPairing_eq_integral]
      exact integral_congr_ae ((e u β).mul EventuallyEq.rfl)
    rw [transfer, transfer]
    exact (mem_sobolevSubmodule_iff Ω 2 p u.val).mp u.property
      ⟨α.val, α.property.trans (by decide)⟩ φ
  exact ⟨L.codRestrict _ mem, fun u => e u (zeroSobolevIndex 4 1)⟩

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
theorem gaugeEmbedding : Specs.IndexGeometry.GEO12.GaugeSpaces.gaugeEmbedding := by
  intro e Ω hΩ p _ hp hp4
  let q := 2*p
  have hq : 4 < q := by
    exact lt_of_eq_of_lt (by norm_num : (4 : ℝ≥0) = 2*2) (mul_lt_mul_of_pos_left hp (by norm_num))
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq.le
  let : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq1⟩
  obtain ⟨T, hT⟩ := raiseIntegrability (twiceInclusion e Ω hΩ p hp.le hp4)
  obtain ⟨C, hC, hc⟩ := IntegerEmbeddings.finite 3 e Ω hΩ ℂ q
    (by norm_num; exact_mod_cast hq) ENNReal.coe_ne_top
  let K : ℝ≥0 := ⟨C * ‖T‖, by positivity⟩
  let μ := volume.restrict (Ω : Set X)
  have bound (u : W Ω p 2) : ∀ᵐ x ∂μ, ‖sobolevUnderlying u x‖ ≤ (K : ℝ) * ‖u‖ := by
    obtain ⟨f,_,hf,⟨A,B,_,hB,hAB,hA,_⟩,_⟩ := hc (T u)
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, (hT u).symm.trans hf] with x hx heq
    rw [heq]
    exact (hA x (subset_closure hx)).trans ((le_add_of_nonneg_right hB).trans
      (hAB.trans (by change C * ‖T u‖ ≤ C * ‖T‖ * ‖u‖; rw [mul_assoc]
                     exact mul_le_mul_of_nonneg_left (T.le_opNorm u) hC)))
  have est (u : W Ω p 2) : MemLp (sobolevUnderlying u) ⊤ μ ∧
      eLpNorm (sobolevUnderlying u) ⊤ μ ≤ (K : ℝ≥0∞) * ENNReal.ofReal ‖u‖ := by
    refine ⟨memLp_top_of_bound (Lp.aestronglyMeasurable (sobolevUnderlying u)) _ (bound u), ?_⟩
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    simpa only [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal] using
      eLpNormEssSup_le_of_ae_bound (bound u)
  obtain ⟨L, hL, rL⟩ := lpInclusion_of_bound (sobolevUnderlyingCLM (𝕜 := ℂ) Ω 2 p)
    (sobolevUnderlying_injective Ω 2 p) K est
  refine ⟨L,hL,fun u => ⟨rL u, ?_⟩⟩
  obtain ⟨f,hf,r,_,hu⟩ := hc (T u)
  exact ⟨f,hf,(hT u).symm.trans r, fun g hg rg => hu g hg ((hT u).trans rg)⟩


/-- Product rule with integrability supplied only for the resulting expressions.
The factors need not both be essentially bounded. -/
private theorem productGraph (u v : W Ω p 1) (w : DomainLp ℂ Ω p)
    (d : I → DomainLp ℂ Ω p)
    (hw : w =ᵐ[volume.restrict (Ω : Set X)]
      fun x => sobolevUnderlying u x * sobolevUnderlying v x)
    (hd : ∀ i, d i =ᵐ[volume.restrict (Ω : Set X)] fun x =>
      firstWeakDerivative u i x * sobolevUnderlying v x +
      sobolevUnderlying u x * firstWeakDerivative v i x) :
    ∃ b : W Ω p 1, sobolevUnderlying b = w ∧ ∀ i, firstWeakDerivative b i = d i := by
  apply firstOrder_graph Ω p w d
  intro i
  have lines (z : W Ω p 1) :=
    (acl_characterization 4 (by decide) ℂ Ω i (sobolevUnderlying z)
      (firstWeakDerivative z i) (domainLp_locallyIntegrable Ω p _)
      (domainLp_locallyIntegrable Ω p _)).mp
      (sobolev_derivative_distribution Ω 1 p z (firstSobolevIndex i))
  obtain ⟨f,ef,hf⟩ := lines u
  obtain ⟨g,eg,hg⟩ := lines v
  apply acl_converse 4 (by decide) ℂ Ω i w (d i) (domainLp_locallyIntegrable Ω p _)
    (domainLp_locallyIntegrable Ω p _)
  refine ⟨fun x => f x * g x, hw.trans (ef.mul eg), ?_⟩
  filter_upwards [hf,hg,acl_ae_on_fibers Ω i ef,acl_ae_on_fibers Ω i eg,
    acl_ae_on_fibers Ω i (hd i)] with z h k e₁ e₂ e₃
  refine ⟨fun a b hab => ?_, ?_⟩
  · convert (h.1 a b hab).smul (k.1 a b hab) using 1
  · filter_upwards [h.2,k.2,e₁,e₂,e₃] with t ht kt et ft dt
    rw [dt, et, ft]
    exact ht.mul kt

private def projD (Ω : Opens X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : I) :
    W Ω p 1 →L[ℂ] DomainLp ℂ Ω p :=
  (PiLp.proj 1 _ (firstIndex i)).comp (sobolevSubmodule ℂ Ω 1 p).subtypeL

private theorem boundBilinear {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup C] [NormedSpace ℂ C]
    (T : A →L[ℂ] B →L[ℂ] C) : ∃ K : ℝ, ∀ a b, ‖T a b‖ ≤ K * ‖a‖ * ‖b‖ :=
  ⟨‖T‖, T.le_opNorm₂⟩

private theorem liftBilinear (B : W Ω p 2 →L[ℂ] W Ω p 1 →L[ℂ] DomainLp ℂ Ω p)
    (D : I → W Ω p 2 →L[ℂ] W Ω p 1 →L[ℂ] DomainLp ℂ Ω p)
    (h : ∀ u v, ∃ b : W Ω p 1, sobolevUnderlying b = B u v ∧
      ∀ i, firstWeakDerivative b i = D i u v) :
    ∃ L : W Ω p 2 →L[ℂ] W Ω p 1 →L[ℂ] W Ω p 1,
      ∀ u v, sobolevUnderlying (L u v) = B u v := by
  choose b hb hd using h
  let U := sobolevUnderlyingCLM (𝕜 := ℂ) Ω 1 p
  have hu : Function.Injective U := sobolevUnderlying_injective Ω 1 p
  change ∀ u v, U (b u v) = B u v at hb
  let A := LinearMap.mk₂ ℂ b
    (by intros; apply hu; simp [hb])
    (by intros; apply hu; simp [hb])
    (by intros; apply hu; simp [hb])
    (by intros; apply hu; simp [hb])
  have pieces (α : SobolevIndex 4 1) :
      ∃ T : W Ω p 2 →L[ℂ] W Ω p 1 →L[ℂ] DomainLp ℂ Ω p,
        ∀ u v, sobolevDerivative (b u v) α = T u v := by
    rcases α with ⟨α,ha⟩
    rcases ha.eq_or_lt with ha|ha
    · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp ha
      exact ⟨D i,fun u v => hd u v i⟩
    · have hz := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha))
      subst α
      exact ⟨B,hb⟩
  choose T hT using pieces
  choose K hK using fun α => boundBilinear (T α)
  have bd (u : W Ω p 2) (v : W Ω p 1) :
      ‖A u v‖ ≤ (∑ α, K α) * ‖u‖ * ‖v‖ := by
    change ‖b u v‖ ≤ _
    rw [sobolev_norm, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by rw [hT]; exact hK i u v
  exact ⟨A.mkContinuous₂ _ bd, hb⟩

theorem gaugeMultiplication : Specs.IndexGeometry.GEO12.GaugeSpaces.gaugeMultiplication := by
  intro e Ω hΩ p _ hp hp4
  let q := 2*p
  have hq : 1 ≤ q := by
    unfold q
    rw [two_mul]
    exact le_trans (by norm_num : (1:ℝ≥0) ≤ 2) (hp.le.trans le_self_add)
  let : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
  let : ENNReal.HolderTriple (q : ℝ≥0∞) q p := doubleHolder p
  obtain ⟨J,_,hJ⟩ := twiceInclusion e Ω hΩ p hp.le hp4
  obtain ⟨L,_,hL⟩ := gaugeEmbedding e Ω hΩ p hp hp4
  let μ := volume.restrict (Ω : Set X)
  let M := ContinuousLinearMap.mul ℂ ℂ
  let H := M.holderL μ ⊤ p p
  let K := M.holderL μ q q p
  let U := sobolevUnderlyingCLM (𝕜 := ℂ) Ω 1 p
  let Z := jetPart Ω p (zeroSobolevIndex 4 1)
  let V (i : I) := jetPart Ω p (firstIndex i)
  let B := H.bilinearComp L U
  let D (i : I) := K.bilinearComp (J.comp (V i)) J + H.bilinearComp L (projD Ω p i)
  have hz (u : W Ω p 2) : sobolevUnderlying (Z u) = sobolevUnderlying u :=
    jetPart_value _ u
  have hv (u : W Ω p 2) (i : I) : sobolevUnderlying (V i u) = firstWeakDerivative (Z u) i := by
    rw [show V i = jetPart Ω p (firstIndex i) from rfl, jetPart_value]
    change _ = sobolevDerivative u (jetSum (firstIndex i) (zeroSobolevIndex 4 1))
    simp [jetSum, zeroSobolevIndex]
  have hb (u : W Ω p 2) (v : W Ω p 1) : B u v =ᵐ[μ]
      fun x => sobolevUnderlying u x * sobolevUnderlying v x :=
    (M.coeFn_holder (r := p) (L u) (U v)).trans ((hL u).1.mul EventuallyEq.rfl)
  have hd (u : W Ω p 2) (v : W Ω p 1) (i : I) : D i u v =ᵐ[μ] fun x =>
      firstWeakDerivative (Z u) i x * sobolevUnderlying v x +
      sobolevUnderlying (Z u) x * firstWeakDerivative v i x := by
    rw [hz, ← hv]
    exact (Lp.coeFn_add (K (J (V i u)) (J v)) (H (L u) (projD Ω p i v))).trans
      (((M.coeFn_holder (r := p) (J (V i u)) (J v)).trans ((hJ _).mul (hJ _))).add
        ((M.coeFn_holder (r := p) (L u) (projD Ω p i v)).trans ((hL u).1.mul EventuallyEq.rfl)))
  obtain ⟨A,hA⟩ := liftBilinear B D fun u v =>
    productGraph (Z u) v (B u v) (fun i => D i u v) (by rw [hz]; exact hb u v) (hd u v)
  exact ⟨A,fun u v => by rw [hA]; exact hb u v⟩

open scoped ComplexConjugate

private theorem conjPartial (φ : TestSpace ℂ Ω) (l : List I) :
    partialWord (fun x => conj (φ x)) l = fun x => conj (partialWord φ l x) := by
  let L := Complex.conjCLE.toContinuousLinearMap
  change partialWord (L ∘ φ) l = L ∘ partialWord φ l
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    simp only [partialWord, ih]
    rw [fderiv_comp x L.differentiableAt
      ((partialWord_contDiff φ.contDiff l).differentiable (by simp)).differentiableAt]
    simp

private def barTest (φ : TestSpace ℂ Ω) : TestSpace ℂ Ω :=
  TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap φ

private theorem barPair (φ : TestSpace ℂ Ω) (f : DomainLp ℂ Ω p) :
    lpTestPairing Ω p φ (Complex.conjCLE.toContinuousLinearMap.compLp f) =
      conj (lpTestPairing Ω p (barTest φ) f) := by
  rw [lpTestPairing_eq_integral, lpTestPairing_eq_integral, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp f] with x hx
  rw [hx]
  change conj (f x) * φ x = conj (f x * conj (φ x))
  simp

private theorem conjugation (Ω : Opens X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    ∃ C : W Ω p k →L[ℝ] W Ω p k, ∀ u, sobolevUnderlying (C u)
      =ᵐ[volume.restrict (Ω : Set X)] fun x => conj (sobolevUnderlying u x) := by
  let L := Complex.conjCLE.toContinuousLinearMap.compLpL p (volume.restrict (Ω : Set X))
  let T : W Ω p k →L[ℝ] SobolevTuple ℂ Ω k p :=
    (PiLp.continuousLinearEquiv 1 ℝ _).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun α =>
        L.comp (((PiLp.proj 1 _ α).comp (sobolevSubmodule ℂ Ω k p).subtypeL).restrictScalars ℝ))
  let V := (sobolevSubmodule ℂ Ω k p).restrictScalars ℝ
  have hm (u : W Ω p k) : T u ∈ V := by
    apply (mem_sobolevSubmodule_iff Ω k p _).mpr
    intro α φ
    have ht (l : List I) : barTest (testPartialWord Ω l φ) = testPartialWord Ω l (barTest φ) := by
      apply DFunLike.ext'
      rw [testPartialWord_coe]
      change (fun x => conj (testPartialWord Ω l φ x)) = partialWord (fun x => conj (φ x)) l
      rw [conjPartial, testPartialWord_coe]
    change lpTestPairing Ω p φ (Complex.conjCLE.toContinuousLinearMap.compLp (u.val α)) =
      _ * lpTestPairing Ω p _ (Complex.conjCLE.toContinuousLinearMap.compLp (sobolevUnderlying u))
    rw [barPair,barPair,ht,(mem_sobolevSubmodule_iff Ω k p _).mp u.property α (barTest φ)]
    simp [sobolevUnderlying, sobolevDerivative]
  exact ⟨T.codRestrict V hm,fun u => Complex.conjCLE.toContinuousLinearMap.coeFn_compLp
    (sobolevUnderlying u)⟩

private def Realized (Ω : Opens X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → X → ℂ) :=
  ∃ F : E → W Ω p k, ContDiff ℝ ∞ F ∧
    ∀ a, sobolevUnderlying (F a) =ᵐ[volume.restrict (Ω : Set X)] f a

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → X → ℂ}

private theorem Realized.add (hf : Realized Ω p 1 f) (hg : Realized Ω p 1 g) :
    Realized Ω p 1 (fun a x => f a x + g a x) := by
  obtain ⟨F,hF,rF⟩ := hf
  obtain ⟨G,hG,rG⟩ := hg
  exact ⟨_,hF.add hG,fun a =>
    (Lp.coeFn_add (sobolevUnderlying (F a)) (sobolevUnderlying (G a))).trans
      ((rF a).add (rG a))⟩

private theorem Realized.sum {ι : Type} (s : Finset ι) (b : ι → E → X → ℂ)
    (hb : ∀ i, Realized Ω p 1 (b i)) :
    Realized Ω p 1 (fun a x => ∑ i ∈ s, b i a x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => 0, contDiff_const, fun _ => Lp.coeFn_zero ..⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hb i).add ih

private theorem Realized.bar (hf : Realized Ω p 2 f) :
    Realized Ω p 2 (fun a x => conj (f a x)) := by
  obtain ⟨F,hF,rF⟩ := hf
  obtain ⟨C,hC⟩ := conjugation Ω p 2
  exact ⟨_,C.contDiff.comp hF,fun a =>
    (hC (F a)).trans ((rF a).fun_comp conj)⟩

private theorem applyBilinear {V Y Z : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedSpace ℝ V] [NormedSpace ℝ Y] [NormedSpace ℝ Z]
    [IsScalarTower ℝ ℂ V] [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ Z]
    (B : V →L[ℂ] Y →L[ℂ] Z) {F : E → V} {G : E → Y}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun a => B (F a) (G a)) := by
  let L := (ContinuousLinearMap.restrictScalarsIsometry ℂ Y Z ℝ ℝ).toContinuousLinearMap
  exact (L.contDiff.comp ((B.restrictScalars ℝ).contDiff.comp hF)).clm_apply hG

private theorem realizeProduct
    (B : W Ω p 2 →L[ℂ] W Ω p 1 →L[ℂ] W Ω p 1)
    (hB : ∀ u v, sobolevUnderlying (B u v) =ᵐ[volume.restrict (Ω : Set X)] fun x =>
      sobolevUnderlying u x * sobolevUnderlying v x)
    (hf : Realized Ω p 2 f) (hg : Realized Ω p 1 g) :
    Realized Ω p 1 (fun a x => f a x * g a x) := by
  obtain ⟨F,hF,rF⟩ := hf
  obtain ⟨G,hG,rG⟩ := hg
  exact ⟨_,applyBilinear B hF hG,fun a => (hB (F a) (G a)).trans ((rF a).mul (rG a))⟩
end

private def dg {r : ℕ} (g : Coeff Ω p r 2) (i : I) (x : X) : Gauge.Mat r :=
  Matrix.of fun u v => sobolevDerivative (g u v) (⟨{i},by simp⟩ : SobolevIndex 4 2) x

private abbrev Input (Ω : Opens X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℕ) :=
  (I → Coeff Ω p r 1) × Coeff Ω p r 2

private def raw {r : ℕ} (z : Input Ω p r) (i : I) (x : X) :=
  (value z.2 x)ᴴ * value (z.1 i) x * value z.2 x + (value z.2 x)ᴴ * dg z.2 i x

private theorem entryAction {r : ℕ}
    (B : W Ω p 2 →L[ℂ] W Ω p 1 →L[ℂ] W Ω p 1)
    (hB : ∀ u v, sobolevUnderlying (B u v) =ᵐ[volume.restrict (Ω : Set X)] fun x =>
      sobolevUnderlying u x * sobolevUnderlying v x)
    (i : I) (u v : Fin r) :
    Realized Ω p 1 (fun (z : Input Ω p r) x => raw z i x u v) := by
  have hg (j k : Fin r) : ContDiff ℝ ∞ (fun z : Input Ω p r => z.2 j k) := by
    exact (contDiff_apply ℝ (fun _ : Fin r => W Ω p 2) k).comp
      ((contDiff_apply ℝ (fun _ : Fin r => Fin r → W Ω p 2) j).comp contDiff_snd)
  have hval (j k : Fin r) : Realized Ω p 2
      (fun (z : Input Ω p r) x => value z.2 x j k) :=
    ⟨_,hg j k,fun _ => EventuallyEq.rfl⟩
  have ha (j k : Fin r) : Realized Ω p 1
      (fun (z : Input Ω p r) x => value (z.1 i) x j k) :=
    ⟨_, (coordSmooth i j k).comp contDiff_fst,fun _ => EventuallyEq.rfl⟩
  have hd (j k : Fin r) : Realized Ω p 1
      (fun (z : Input Ω p r) x => dg z.2 i x j k) := by
    let L := jetPart Ω p (firstIndex i)
    refine ⟨_, (L.restrictScalars ℝ).contDiff.comp (hg j k), fun z => ?_⟩
    exact (congrArg (fun f : DomainLp ℂ Ω p => (f : X → ℂ))
      (jetPart_value (firstIndex i) (z.2 j k))).eventuallyEq
  have left (k : Fin r) : Realized Ω p 1 (fun (z : Input Ω p r) x =>
      ((value z.2 x)ᴴ * value (z.1 i) x) u k) := by
    simp only [Matrix.mul_apply]
    exact Realized.sum Finset.univ _ fun j => realizeProduct B hB (hval j u).bar (ha j k)
  unfold raw
  simp only [Matrix.add_apply]
  apply Realized.add
  · simp only [Matrix.mul_apply]
    apply Realized.sum
    intro k
    simp_rw [mul_comm _ (value _ _ k v)]
    exact realizeProduct B hB (hval k v) (left k)
  · simp only [Matrix.mul_apply]
    exact Realized.sum Finset.univ _ fun j => realizeProduct B hB (hval j u).bar (hd j v)

theorem ambientAction : Specs.IndexGeometry.GEO12.GaugeSpaces.ambientAction := by
  intro e Ω hΩ p _ hp hp4 r
  obtain ⟨B,hB⟩ := gaugeMultiplication e Ω hΩ p hp hp4
  have hc := entryAction (r := r) B hB
  unfold Realized at hc
  choose T hT hrep using hc
  refine ⟨fun z i u v => T i u v z, ?_, ?_⟩
  · exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun u =>
      contDiff_pi.mpr fun v => hT i u v
  · intro a g
    unfold Acts
    have he : ∀ᵐ x ∂volume.restrict (Ω : Set X), ∀ i u v,
        sobolevUnderlying (T i u v (a,g)) x = raw (a,g) i x u v :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun u => ae_all_iff.mpr fun v => hrep i u v (a,g)
    filter_upwards [he] with x hx
    exact fun i => Matrix.ext (hx i)
end IndexGeometry.GEO12.GaugeSpaces

namespace IndexGeometry.GEO12.GaugeSpaces
open Filter
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
variable {Ω : Opens X} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private abbrev idx (i : I) : SobolevIndex 4 2 := ⟨{i},by simp⟩

private theorem decomposeIndex (α : SobolevIndex 4 2) :
    α = zeroSobolevIndex 4 2 ∨ ∃ (i : I) (β : SobolevIndex 4 1), α.val = β.val + {i} := by
  rcases α with ⟨α,h⟩
  induction α using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | cons i s _ =>
    rw [Multiset.card_cons] at h
    exact Or.inr ⟨i,⟨s,Nat.le_of_succ_le_succ h⟩, by rw [add_comm,Multiset.singleton_add]⟩

private theorem liftSecond
    (B : W Ω p 2 →L[ℂ] W Ω p 2 →L[ℂ] W Ω p 1)
    (D : I → W Ω p 2 →L[ℂ] W Ω p 2 →L[ℂ] W Ω p 1)
    (hd : ∀ u v i, firstWeakDerivative (B u v) i = sobolevUnderlying (D i u v)) :
    ∃ A : W Ω p 2 →L[ℂ] W Ω p 2 →L[ℂ] W Ω p 2, ∀ u v,
      sobolevUnderlying (A u v) = sobolevUnderlying (B u v) ∧
      ∀ i, sobolevDerivative (A u v) (idx i) = sobolevUnderlying (D i u v) := by
  have pieces (α : SobolevIndex 4 2) :
      ∃ (L : W Ω p 2 →L[ℂ] W Ω p 2 →L[ℂ] W Ω p 1) (β : SobolevIndex 4 1), ∀ u v,
        distributionPartial α.val (regularDistribution Ω (sobolevUnderlying (B u v))) =
          regularDistribution Ω (sobolevDerivative (L u v) β) := by
    rcases decomposeIndex α with rfl|⟨i,β,h⟩
    · exact ⟨B,zeroSobolevIndex 4 1,fun _ _ => derivative_zero 4 ℂ Ω _⟩
    refine ⟨D i,β,fun u v => ?_⟩
    have step : distributionPartial {i} (regularDistribution Ω (sobolevUnderlying (B u v))) =
        regularDistribution Ω (sobolevUnderlying (D i u v)) := by
      rw [← hd]
      exact sobolev_derivative_distribution Ω 1 p _ (firstSobolevIndex i)
    rw [h,derivative_add,step,sobolev_derivative_distribution]
  choose L β hL using pieces
  have ex (u v : W Ω p 2) : ∃ w : W Ω p 2, sobolevUnderlying w = sobolevUnderlying (B u v) := by
    apply (Set.ext_iff.mp (sobolev_range Ω 2 p) _).mpr
    intro α h
    exact ⟨_,hL ⟨α,h⟩ u v⟩
  choose w hw using ex
  let U := sobolevUnderlyingCLM (𝕜 := ℂ) Ω 2 p
  let V := sobolevUnderlyingCLM (𝕜 := ℂ) Ω 1 p
  have hu : Function.Injective U := sobolevUnderlying_injective Ω 2 p
  change ∀ u v, U (w u v) = V (B u v) at hw
  let A := LinearMap.mk₂ ℂ w
    (by intros; apply hu; simp [hw])
    (by intros; apply hu; simp [hw])
    (by intros; apply hu; simp [hw])
    (by intros; apply hu; simp [hw])
  choose K hk using fun α => boundBilinear (L α)
  have bd (u v : W Ω p 2) : ‖A u v‖ ≤ (∑ α, K α) * ‖u‖ * ‖v‖ := by
    change ‖w u v‖ ≤ _
    rw [sobolev_norm, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro α _
    have h := hL α u v
    change distributionPartial α.val (regularDistribution Ω (V (B u v))) = _ at h
    rw [← hw] at h
    rw [← sobolev_derivative_unique Ω 2 p (w u v) α _ h]
    exact (PiLp.norm_apply_le (L α u v).val (β α)).trans (hk α u v)
  refine ⟨A.mkContinuous₂ _ bd,fun u v => ⟨hw u v, fun i => ?_⟩⟩
  change sobolevDerivative (w u v) (idx i) = _
  symm
  apply sobolev_derivative_unique
  change distributionPartial {i} (regularDistribution Ω (U (w u v))) = _
  rw [hw, ← hd]
  exact sobolev_derivative_distribution Ω 1 p _ (firstSobolevIndex i)

theorem secondOrderProduct : Specs.IndexGeometry.GEO12.GaugeSpaces.secondOrderProduct := by
  intro e Ω hΩ p _ hp hp4
  obtain ⟨M,hM⟩ := gaugeMultiplication e Ω hΩ p hp hp4
  let μ := volume.restrict (Ω : Set X)
  let Z := jetPart Ω p (zeroSobolevIndex 4 1)
  let V (i : I) := jetPart Ω p (firstIndex i)
  let id := ContinuousLinearMap.id ℂ (W Ω p 2)
  let B := M.bilinearComp id Z
  let R (i : I) := M.bilinearComp id (V i)
  let D (i : I) := (R i).flip + R i
  have hz (u : W Ω p 2) : sobolevUnderlying (Z u) = sobolevUnderlying u :=
    jetPart_value _ u
  have hv (u : W Ω p 2) (i : I) : sobolevUnderlying (V i u) = sobolevDerivative u (idx i) :=
    jetPart_value _ u
  have hd (u : W Ω p 2) (i : I) : firstWeakDerivative (Z u) i = sobolevDerivative u (idx i) := by
    change sobolevDerivative u (jetSum (firstIndex i) (zeroSobolevIndex 4 1)) = _
    simp [jetSum,zeroSobolevIndex,firstIndex,idx]
  have hb (u v : W Ω p 2) : sobolevUnderlying (B u v) =ᵐ[μ] fun x =>
      sobolevUnderlying u x * sobolevUnderlying v x := by
    rw [← hz v]
    exact hM u (Z v)
  have hr (u v : W Ω p 2) (i : I) : sobolevUnderlying (R i u v) =ᵐ[μ] fun x =>
      sobolevUnderlying u x * sobolevDerivative v (idx i) x := by
    rw [← hv]
    exact hM u (V i v)
  have he (u v : W Ω p 2) (i : I) : sobolevUnderlying (D i u v) =ᵐ[μ] fun x =>
      sobolevDerivative u (idx i) x * sobolevUnderlying v x +
        sobolevUnderlying u x * sobolevDerivative v (idx i) x := by
    apply (Lp.coeFn_add (sobolevUnderlying (R i v u)) (sobolevUnderlying (R i u v))).trans
    filter_upwards [hr v u i,hr u v i] with x hx hy
    exact congrArg₂ (· + ·) (hx.trans (mul_comm _ _)) hy
  have leib (u v : W Ω p 2) (i : I) :
      firstWeakDerivative (B u v) i = sobolevUnderlying (D i u v) := by
    obtain ⟨b,hb',hd'⟩ := productGraph (Z u) (Z v) (sobolevUnderlying (B u v))
      (fun j => sobolevUnderlying (D j u v)) (by rw [hz,hz]; exact hb u v)
      (fun j => by rw [hz,hz,hd,hd]; exact he u v j)
    rw [← sobolevUnderlying_injective Ω 1 p hb']
    exact hd' i
  obtain ⟨A,hA⟩ := liftSecond B D leib
  refine ⟨A,fun u v => ⟨?_,fun i => ?_⟩⟩
  · rw [(hA u v).1]
    exact hb u v
  · change sobolevDerivative (A u v) (idx i) =ᵐ[μ] _
    rw [(hA u v).2]
    exact he u v i

private theorem sumJet {r : ℕ} (f : Fin r → W Ω p 2) (α : SobolevIndex 4 2)
    (w : Fin r → X → ℂ)
    (h : ∀ j, sobolevDerivative (f j) α =ᵐ[volume.restrict (Ω : Set X)] w j) :
    sobolevDerivative (∑ j, f j) α =ᵐ[volume.restrict (Ω : Set X)]
      fun x => ∑ j, w j x := by
  let D : W Ω p 2 →L[ℂ] DomainLp ℂ Ω p :=
    (PiLp.proj 1 _ α).comp (sobolevSubmodule ℂ Ω 2 p).subtypeL
  change D (∑ j, f j) =ᵐ[_] _
  rw [map_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => D (f j)),ae_all_iff.mpr h]
    with x hx he
  exact hx.trans (Finset.sum_congr rfl (fun j _ => he j))

private theorem actionAlgebra {r : ℕ} (a g h u v : Gauge.Mat r) (hg : gᴴ * g = 1) :
    hᴴ * (gᴴ*a*g + gᴴ*u) * h + hᴴ*v =
    (g*h)ᴴ*a*(g*h) + (g*h)ᴴ*(u*h + g*v) := by
  have cancel : gᴴ * (g*v) = v := by rw [← mul_assoc,hg,one_mul]
  simp only [Matrix.conjTranspose_mul, mul_add, add_mul, mul_assoc, cancel, add_assoc]

private theorem smoothMatrixProduct {r : ℕ}
    (B : W Ω p 2 →L[ℂ] W Ω p 2 →L[ℂ] W Ω p 2) :
    ContDiff ℝ ∞ (fun z : Coeff Ω p r 2 × Coeff Ω p r 2 =>
      fun j k => ∑ l, B (z.1 j l) (z.2 l k)) := by
  have entry (j k : Fin r) : ContDiff ℝ ∞ (fun g : Coeff Ω p r 2 => g j k) :=
    (contDiff_apply ℝ (fun _ : Fin r => W Ω p 2) k).comp
      (contDiff_apply ℝ (fun _ : Fin r => Fin r → W Ω p 2) j)
  refine contDiff_pi.mpr fun j => contDiff_pi.mpr fun k => ?_
  exact ContDiff.sum fun l _ =>
    applyBilinear B ((entry j l).comp contDiff_fst) ((entry l k).comp contDiff_snd)

theorem gaugeComposition : Specs.IndexGeometry.GEO12.GaugeSpaces.gaugeComposition := by
  intro e Ω hΩ p _ hp hp4 r
  obtain ⟨B,hB⟩ := secondOrderProduct e Ω hΩ p hp hp4
  let μ := volume.restrict (Ω : Set X)
  let M : Coeff Ω p r 2 × Coeff Ω p r 2 → Coeff Ω p r 2 :=
    fun z j k => ∑ l, B (z.1 j l) (z.2 l k)
  have hm (g h : Coeff Ω p r 2) :
      ∀ᵐ x ∂μ, value (M (g,h)) x = value g x * value h x := by
    have entry (j k : Fin r) : ∀ᵐ x ∂μ,
        value (M (g,h)) x j k = (value g x * value h x) j k := by
      simp only [Matrix.mul_apply]
      exact sumJet (fun l => B (g j l) (h l k)) (zeroSobolevIndex 4 2)
        (fun l x => value g x j l * value h x l k) fun l => (hB _ _).1
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (entry j)] with x hx
    exact Matrix.ext hx
  have hd (g h : Coeff Ω p r 2) (i : I) :
      ∀ᵐ x ∂μ, dg (M (g,h)) i x = dg g i x * value h x + value g x * dg h i x := by
    have entry (j k : Fin r) : ∀ᵐ x ∂μ,
        dg (M (g,h)) i x j k = (dg g i x * value h x + value g x * dg h i x) j k := by
      simp only [Matrix.add_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
      exact sumJet (fun l => B (g j l) (h l k)) (idx i)
        (fun l x => dg g i x j l * value h x l k + value g x j l * dg h i x l k)
        fun l => (hB _ _).2 i
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (entry j)] with x hx
    exact Matrix.ext hx
  refine ⟨M,smoothMatrixProduct B,hm,?_⟩
  intro G g h hg hh
  constructor
  · filter_upwards [hg,hh,hm g h] with x hx hy he
    rw [he]
    exact G.mul _ hx _ hy
  · intro a b c hab hbc
    filter_upwards [hg,hab,hbc,hm g h,ae_all_iff.mpr (hd g h)] with x hx hb hc he hd'
    intro i
    change value (c i) x = _ + _ * dg (M (g,h)) i x
    rw [hc i,hb i,he,hd' i]
    exact actionAlgebra _ _ _ _ _ (G.unitary _ hx).1
end IndexGeometry.GEO12.GaugeSpaces

namespace IndexGeometry.GEO12.GaugeSpaces
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
theorem gaugeInverse : Specs.IndexGeometry.GEO12.GaugeSpaces.gaugeInverse := by
  intro Ω p _ r
  obtain ⟨C,hC⟩ := conjugation Ω p 2
  let J : Coeff Ω p r 2 → Coeff Ω p r 2 := fun g j k => C (g k j)
  have hj (g : Coeff Ω p r 2) : ∀ᵐ x ∂volume.restrict (Ω : Set X),
      value (J g) x = (value g x)ᴴ := by
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => hC (g k j)] with x hx
    exact Matrix.ext hx
  refine ⟨J,?_,hj,?_⟩
  · refine contDiff_pi.mpr fun j => contDiff_pi.mpr fun k => ?_
    exact C.contDiff.comp ((contDiff_apply ℝ (fun _ : Fin r => W Ω p 2) j).comp
      (contDiff_apply ℝ (fun _ : Fin r => Fin r → W Ω p 2) k))
  · intro G g hg
    constructor
    · filter_upwards [hg,hj g] with x hx he
      rw [he]
      exact G.inv _ hx
    · filter_upwards [hg,hj g] with x hx he
      rw [he]
      exact G.unitary _ hx
end IndexGeometry.GEO12.GaugeSpaces

open MeasureTheory TopologicalSpace P102.U4 P102.Sobolev Filter
open scoped Topology NNReal ENNReal ContDiff Matrix Matrix.Norms.Operator
namespace IndexGeometry.GEO12.GaugeSpaces
open Gauge
variable {r : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NormedSpace
private theorem exp_velocity (G : StructureGroup r) {c : ℝ → Mat r} {a : Mat r}
    (h0 : c 0 = 1) (hg : ∀ᶠ t in 𝓝 0, c t ∈ G.carrier)
    (hd : HasDerivAt c a 0) : exp a ∈ G.carrier := by
  let e := ContinuousLinearEquiv.refl ℝ (Mat r)
  have H : HasStrictFDerivAt exp (e : Mat r →L[ℝ] Mat r) 0 := hasStrictFDerivAt_exp_zero
  let L := H.localInverse exp e 0
  have hz : c 0 = exp 0 := by rw [h0,exp_zero]
  have hl : HasFDerivAt L (e.symm : Mat r →L[ℝ] Mat r) (c 0) := by
    rw [hz]
    exact H.to_localInverse.hasFDerivAt
  have hL : L (c 0) = 0 := by rw [hz]; exact H.localInverse_apply_image
  have d : HasDerivAt (L ∘ c) a 0 := hl.comp_hasDerivAt 0 hd
  have seq : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).mono_right
      (nhdsGT_le_nhdsNE 0)
  have lim : Tendsto (fun n : ℕ => n • L (c (n : ℝ)⁻¹)) atTop (𝓝 a) := by
    simpa only [Function.comp_def,zero_add,hL,sub_zero,inv_inv,Nat.cast_smul_eq_nsmul]
      using d.tendsto_slope_zero.comp seq
  have lc : Tendsto c (𝓝 0) (𝓝 (exp 0)) := hz ▸ hd.continuousAt.tendsto
  have lim' := seq.mono_right nhdsWithin_le_nhds
  apply G.compact.isClosed.mem_of_tendsto ((exp_analytic (𝕂 := ℝ) a).continuousAt.tendsto.comp lim)
  filter_upwards [lim'.eventually hg,(lc.comp lim').eventually H.eventually_right_inverse]
    with n hn he
  change exp (L (c (n : ℝ)⁻¹)) = c (n : ℝ)⁻¹ at he
  change exp (n • L (c (n : ℝ)⁻¹)) ∈ _
  rw [exp_nsmul,he]
  suffices ∀ m : ℕ, c (n : ℝ)⁻¹ ^ m ∈ G.carrier from this n
  intro m
  induction m with
  | zero => simpa using G.one
  | succ m ih => rw [pow_succ]; exact G.mul _ ih _ hn

private theorem entryDeriv {c : ℝ → Mat r} {a : Mat r} {t : ℝ}
    (hd : ∀ i j, HasDerivAt (fun s => c s i j) (a i j) t) : HasDerivAt c a t := by
  let L : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have h : HasDerivAt (fun s i j => c s i j) (fun i j => a i j) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (hd i)
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ h

theorem lie_iff_exp (G : StructureGroup r) (a : Mat r) :
    a ∈ G.lie ↔ ∀ t : ℝ, exp (t • a) ∈ G.carrier := by
  rw [G.velocity]
  constructor
  · rintro ⟨c,h0,hg,hd⟩ t
    have d := entryDeriv (a := a) (c := c) (fun i j => (hd i j).2)
    have dt : HasDerivAt (fun s : ℝ => t*s) t 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).const_mul t
    exact exp_velocity G (c := c ∘ (fun s => t*s)) (by simp [h0])
      (.of_forall fun _ => hg _) (d.scomp_of_eq _ dt (by simp))
  · intro h
    refine ⟨fun s => exp (s • a),by simp,h,fun i j => ?_⟩
    let L := (Matrix.entryLinearMap ℝ ℂ i j : Mat r →ₗ[ℝ] ℂ).toContinuousLinearMap
    have he : ContDiff ℝ ∞ (exp : Mat r → Mat r) :=
      AnalyticOnNhd.contDiff (fun x _ => exp_analytic x)
    have d : HasDerivAt (fun t : ℝ => exp (t • a)) a 0 := by
      simpa using hasDerivAt_exp_smul_const a (0:ℝ)
    exact ⟨L.contDiff.comp (he.comp (contDiff_id.smul contDiff_const)),
      L.hasFDerivAt.comp_hasDerivAt _ d⟩

theorem velocity_mem (G : StructureGroup r) {c : ℝ → Mat r} {a : Mat r}
    (h0 : c 0 = 1) (hg : ∀ᶠ t in 𝓝 0, c t ∈ G.carrier)
    (hd : HasDerivAt c a 0) : a ∈ G.lie := by
  apply (lie_iff_exp G a).mpr
  intro t
  have dt : HasDerivAt (fun s : ℝ => t*s) t 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul t
  refine exp_velocity G (c := c ∘ (fun s => t*s)) (by simp [h0]) ?_
    (hd.scomp_of_eq _ dt (by simp))
  exact (show Tendsto (fun s : ℝ => t*s) (𝓝 0) (𝓝 0) by
    simpa using dt.continuousAt.tendsto).eventually hg

theorem conjugate_mem (G : StructureGroup r) {g a : Mat r}
    (hg : g ∈ G.carrier) (ha : a ∈ G.lie) : gᴴ*a*g ∈ G.lie := by
  obtain ⟨c,h0,hc,hd⟩ := (G.velocity a).mp ha
  exact velocity_mem G (c := fun t => gᴴ*c t*g)
    (by rw [h0,mul_one]; exact (G.unitary g hg).1)
    (.of_forall fun t => G.mul _ (G.mul _ (G.inv _ hg) _ (hc t)) _ hg)
    (((entryDeriv (a := a) (c := c) (fun i j => (hd i j).2)).const_mul gᴴ).mul_const g)

theorem logDeriv_mem (G : StructureGroup r) {c : ℝ → Mat r} {a : Mat r} {t : ℝ}
    (hg : ∀ᶠ s in 𝓝 t, c s ∈ G.carrier) (hd : HasDerivAt c a t) :
    (c t)ᴴ*a ∈ G.lie := by
  have ht : HasDerivAt (fun s : ℝ => t+s) 1 0 := (hasDerivAt_id' _).const_add _
  have h : HasDerivAt (fun s : ℝ => c (t+s)) a 0 := by
    have d := hd.scomp_of_eq (0:ℝ) ht (by simp)
    rw [one_smul] at d
    exact d
  have H : Tendsto (fun s : ℝ => t+s) (𝓝 0) (𝓝 t) := by simpa using ht.continuousAt.tendsto
  refine velocity_mem G (c := fun s => (c t)ᴴ*c (t+s))
    (by rw [add_zero]; exact (G.unitary _ hg.self_of_nhds).1) ?_ (h.const_mul _)
  exact (H.eventually hg).mono fun _ hs => G.mul _ (G.inv _ hg.self_of_nhds) _ hs


open ExpandedFA.Sobolev.Lines
variable {Ω : Opens X}
private theorem fromLines (i : I) {P : X → Prop} (hp : MeasurableSet {x | P x})
    (h : ∀ᵐ z : ACL.Transverse i ∂volume, ∀ᵐ t ∂volume.restrict (ACL.fiber Ω i z),
      P (ACL.line i z t)) : ∀ᵐ x ∂volume.restrict (Ω : Set X), P x := by
  let Q := fun x : X => x ∈ (Ω : Set X) → P x
  have hQ : MeasurableSet {x | Q x} := by
    have he : {x | Q x} = (Ω : Set X)ᶜ ∪ {x | P x} := by ext; simp [Q,imp_iff_not_or]
    rw [he]
    exact Ω.isOpen.measurableSet.compl.union hp
  let f : ACL.Transverse i × ℝ → X := fun y => ACL.line i y.1 y.2
  have hm : MeasurePreserving f volume volume := by
    have A := (PiLp.volume_preserving_toLp I).comp
      (((coordinateEquiv_measurePreserving i).symm (coordinateEquiv i)).comp
        Measure.measurePreserving_swap)
    convert A using 1
    funext y
    rcases y with ⟨z,t⟩
    simp only [f,ACL.line,Function.comp_apply, Prod.swap_prod_mk,coordinateEquiv_symm_apply]
  apply (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
  change ∀ᵐ x ∂volume, Q x
  rw [← hm.map_eq,ae_map_iff hm.measurable.aemeasurable hQ]
  apply (Measure.ae_prod_iff_ae_ae (hQ.preimage hm.measurable)).mpr
  filter_upwards [h] with z hz
  exact (ae_restrict_iff' (ACL.fiber_isOpen Ω i z).measurableSet).mp hz

private theorem matrixContinuousOn {Y : Type} [TopologicalSpace Y] {S : Set Y}
    {c : Y → Mat r} (hc : ∀ j k, ContinuousOn (fun t => c t j k) S) :
    ContinuousOn c S := by
  let L : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  exact L.continuous.comp_continuousOn (f := fun t j k => c t j k)
    (continuousOn_pi.mpr fun j => continuousOn_pi.mpr (hc j))

private theorem allInGroup (G : StructureGroup r) {Y : Type} [TopologicalSpace Y]
    [MeasureSpace Y] [OpensMeasurableSpace Y] [Measure.IsOpenPosMeasure (volume : Measure Y)]
    {U : Set Y} (hu : IsOpen U) (c : Y → Mat r) (h : ContinuousOn c U)
    (hm : ∀ᵐ t ∂volume.restrict U, c t ∈ G.carrier) : Set.MapsTo c U G.carrier := by
  intro t ht
  by_contra hn
  have hn' : {s | ¬ (s ∈ U → c s ∈ G.carrier)} ∈ 𝓝 t := by
    filter_upwards [hu.mem_nhds ht,(h.continuousAt (hu.mem_nhds ht))
      (G.compact.isClosed.isOpen_compl.mem_nhds hn)] with s hs hs'
    exact fun he => hs' (he hs)
  exact (Measure.measure_pos_of_mem_nhds volume hn').ne'
    ((ae_restrict_iff' hu.measurableSet).mp hm)

/-- The continuous representative of a gauge takes values in the compact
group at every point of the closed domain, including the boundary. -/
theorem GaugeMap.continuousRepresentative {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
    {G : StructureGroup r} {g : Coeff Ω q r 2} (hg : GaugeMap G g)
    (e : GraphPieces.Ambient 3 ≃ₗᵢ[ℝ] X)
    (hΩ : P102.Sobolev.Geometry.IsLipschitzOpen
      (Extension.geometricOpen e Ω : Set (GraphPieces.Ambient 3)))
    (hq : 2 < q) (h4 : q < 4) :
    ∃ F : X → Mat r, ContinuousOn F (closure (Ω : Set X)) ∧
      Set.MapsTo F (closure (Ω : Set X)) G.carrier ∧
      value g =ᵐ[volume.restrict (Ω : Set X)] F := by
  obtain ⟨_,_,hL⟩ := gaugeEmbedding e Ω hΩ q hq h4
  choose f hc hf _ using fun j k => (hL (g j k)).2
  let F : X → Mat r := fun x => Matrix.of fun j k => f j k x
  have hF : ContinuousOn F (closure (Ω : Set X)) := matrixContinuousOn hc
  have hrep : value g =ᵐ[volume.restrict (Ω : Set X)] F := by
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (hf j)] with x hx
    exact Matrix.ext hx
  refine ⟨F,hF,?_,hrep⟩
  have hmem : Set.MapsTo F (Ω : Set X) G.carrier := by
    apply allInGroup G Ω.isOpen F (hF.mono subset_closure)
    filter_upwards [hg,hrep] with x hx he
    exact he ▸ hx
  simpa only [G.compact.isClosed.closure_eq] using hmem.closure_of_continuousOn hF

private theorem measurableEntries {c : X → Mat r} (h : ∀ j k, Measurable fun x => c x j k)
    [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] : Measurable c := by
  let L : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have hm : Measurable (fun x j k => c x j k) :=
    measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr (h j)
  exact L.continuous.measurable.comp hm

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem logDeriv_ae (G : StructureGroup r) (g : Coeff Ω p r 2)
    (hg : GaugeMap G g) (i : I) :
    ∀ᵐ x ∂volume.restrict (Ω : Set X), (value g x)ᴴ * dg g i x ∈ G.lie := by
  let : MeasurableSpace (Mat r) := borel _
  let : BorelSpace (Mat r) := ⟨rfl⟩
  have hm : Measurable (value g) := measurableEntries fun j k =>
    (Lp.stronglyMeasurable (sobolevUnderlying (g j k))).measurable
  have hd : Measurable (dg g i) := measurableEntries fun j k =>
    (Lp.stronglyMeasurable (sobolevDerivative (g j k) (⟨{i},by simp⟩ : SobolevIndex 4 2))).measurable
  have hconj : Continuous fun m : Mat r => mᴴ := continuous_id.matrix_conjTranspose
  have hm' : Measurable fun x => (value g x)ᴴ * dg g i x :=
    (hconj.measurable.comp hm).mul hd
  apply fromLines i (G.lie.closed_of_finiteDimensional.measurableSet.preimage hm')
  have slices (j k : Fin r) :
      ACL.HasRepresentative Ω i (fun x => value g x j k) (fun x => dg g i x j k) := by
    let α : SobolevIndex 4 2 := ⟨{i},by simp⟩
    exact (acl_characterization 4 (by decide) ℂ Ω i (sobolevUnderlying (g j k))
      (sobolevDerivative (g j k) α) (domainLp_locallyIntegrable Ω p _)
      (domainLp_locallyIntegrable Ω p _)).mp (sobolev_derivative_distribution Ω 2 p (g j k) α)
  unfold ACL.HasRepresentative at slices
  choose f hf hlines using slices
  let F : X → Mat r := fun x => Matrix.of fun j k => f j k x
  have he : ∀ᵐ x ∂volume.restrict (Ω : Set X), value g x = F x ∧ F x ∈ G.carrier := by
    filter_upwards [hg,ae_all_iff.mpr fun j => ae_all_iff.mpr (hf j)] with x hx hx'
    have eq : value g x = F x := Matrix.ext hx'
    exact ⟨eq,eq ▸ hx⟩
  filter_upwards [ACL.ae_on_fibers i he,
    ae_all_iff.mpr fun j => ae_all_iff.mpr (hlines j)] with z hz hz'
  let c : ℝ → Mat r := fun t => F (ACL.line i z t)
  have ho := ACL.fiber_isOpen Ω i z
  have hmem : Set.MapsTo c (ACL.fiber Ω i z) G.carrier :=
    allInGroup G ho c (matrixContinuousOn fun j k => (hz' j k).1.continuousOn ho)
      (hz.mono fun _ h => h.2)
  filter_upwards [hz,ae_restrict_mem ho.measurableSet,
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => (hz' j k).2] with t ht htu ht'
  rw [ht.1]
  exact logDeriv_mem G (c := c) (t := t)
    ((ho.eventually_mem htu).mono fun _ h => hmem h) (entryDeriv ht')

theorem preserves (G : StructureGroup r) (g : Coeff Ω p r 2)
    (a b : I → Coeff Ω p r 1) (hg : GaugeMap G g) (ha : Connection G a)
    (hab : Acts a g b) : Connection G b := by
  filter_upwards [hg,ha,hab,ae_all_iff.mpr (logDeriv_ae G g hg)] with x hx ax bx dx
  intro i
  rw [bx i]
  exact G.lie.add_mem (conjugate_mem G hx (ax i)) (dx i)
end IndexGeometry.GEO12.GaugeSpaces

namespace IndexGeometry.GEO12.GaugeSpaces
open Gauge
variable {r : ℕ} {Ω : Opens X} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem constWeak [IsFiniteMeasure (volume.restrict (Ω : Set X))] (a : ℂ) :
    ∃ u : P102.U4.Sobolev ℂ Ω 2 p,
      (sobolevUnderlying u =ᵐ[volume.restrict (Ω : Set X)] fun _ => a) ∧
      ∀ i : I, sobolevDerivative u (⟨{i},by simp⟩ : SobolevIndex 4 2) = 0 := by
  let f : X → ℂ := fun _ => a
  have h : MemLp f p (volume.restrict (Ω : Set X)) := memLp_const a
  let v := h.toLp f
  have hz (α : MultiIndex 4) (hne : α ≠ 0) : multiPartial f α = (fun _ => 0) := by
    have aux (l : List I) : ∃ c, partialWord f l = fun _ => c := by
      induction l with
      | nil => exact ⟨a,rfl⟩
      | cons i l ih =>
        obtain ⟨b,hb⟩ := ih
        exact ⟨0,by simp [partialWord,hb]⟩
    unfold multiPartial
    cases he : α.sort (· ≤ ·) with
    | nil => exact (hne (by simpa [he] using (Multiset.sort_eq α (· ≤ ·)).symm)).elim
    | cons i l =>
      obtain ⟨b,hb⟩ := aux l
      simp [partialWord,hb]
  have hd (α : MultiIndex 4) (hne : α ≠ 0) :
      distributionPartial α (regularDistribution Ω v) =
        regularDistribution Ω (0 : DomainLp ℂ Ω p) := by
    have hv : regularDistribution Ω v = regularDistribution Ω f :=
      (regular_injectivity 4 ℂ Ω _ _ (domainLp_locallyIntegrable Ω p v)
        (continuousOn_const.locallyIntegrableOn Ω.isOpen.measurableSet)).mpr h.coeFn_toLp
    rw [hv,derivative_classicalCompatibility 4 ℂ Ω α f contDiffOn_const,hz α hne]
    exact (regular_injectivity 4 ℂ Ω _ _ (continuousOn_const.locallyIntegrableOn Ω.isOpen.measurableSet)
      (domainLp_locallyIntegrable Ω p _)).mpr (Lp.coeFn_zero ..).symm
  have mem : HasSobolevDerivatives Ω 2 p v := by
    intro α _
    by_cases he : α = 0
    · subst α
      exact ⟨v, derivative_zero 4 ℂ Ω _⟩
    exact ⟨_,hd α he⟩
  obtain ⟨u,hu⟩ := (Set.ext_iff.mp (sobolev_range Ω 2 p) v).mpr mem
  refine ⟨u,by rw [hu]; exact h.coeFn_toLp,fun i => ?_⟩
  symm
  apply sobolev_derivative_unique
  rw [hu]
  exact hd _ (by simp)

private theorem identityGauge [IsFiniteMeasure (volume.restrict (Ω : Set X))] :
    ∃ g : Coeff Ω p r 2, (∀ᵐ x ∂volume.restrict (Ω : Set X), value g x = 1) ∧
      ∀ a : I → Coeff Ω p r 1, Acts a g a := by
  choose u hu hd using constWeak (Ω := Ω) (p := p)
  let g : Coeff Ω p r 2 := fun j k => u ((1 : Mat r) j k)
  have he : ∀ᵐ x ∂volume.restrict (Ω : Set X), value g x = 1 := by
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => hu ((1 : Mat r) j k)]
      with x hx
    exact Matrix.ext hx
  refine ⟨g,he,fun a => ?_⟩
  have hz (i : I) : ∀ᵐ x ∂volume.restrict (Ω : Set X), dg g i x = 0 := by
    filter_upwards [Lp.coeFn_zero ℂ p (volume.restrict (Ω : Set X))] with x hx
    ext j k
    simp only [dg,g,Matrix.of_apply,hd]
    exact hx
  filter_upwards [he,ae_all_iff.mpr hz] with x hx h
  intro i
  change _ = _ + _ * dg g i x
  rw [hx,h i]
  simp

theorem coeff_ext {k : ℕ} {g h : Coeff Ω p r k}
    (he : ∀ᵐ x ∂volume.restrict (Ω : Set X), value g x = value h x) : g = h := by
  funext i j
  apply sobolevUnderlying_injective Ω k p
  exact Lp.ext (he.mono fun x hx => congrArg (fun m : Mat r => m i j) hx)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

theorem localGroupAction :
    Specs.IndexGeometry.GEO12.GaugeSpaces.localGroupAction := by
  intro e Ω hΩ p _ hp hp4 r G
  let : IsFiniteMeasure (volume.restrict (Ω : Set X)) :=
    isFiniteMeasure_restrict.mpr (Rellich.bounded_domain e Ω hΩ).measure_lt_top.ne
  obtain ⟨o,ho,ha⟩ := identityGauge (Ω := Ω) (p := p) (r := r)
  obtain ⟨M,hM,hm,hcomp⟩ := gaugeComposition e Ω hΩ p hp hp4 r
  obtain ⟨J,hJ,hj,hinv⟩ := gaugeInverse Ω p r
  obtain ⟨T,hT,ht⟩ := ambientAction e Ω hΩ p hp hp4 r
  refine ⟨o,M,J,T,hM,hJ,hT,ho,hm,hj,ht,?_,fun a => (ht a o).unique (ha a),?_,?_,?_⟩
  · filter_upwards [ho] with x hx
    rw [hx]
    exact G.one
  · intro g
    constructor
    · apply coeff_ext
      filter_upwards [hm o g,ho] with x hx he
      rw [hx,he,one_mul]
    · apply coeff_ext
      filter_upwards [hm g o,ho] with x hx he
      rw [hx,he,mul_one]
  · intro g h k
    apply coeff_ext
    filter_upwards [hm (M (g,h)) k,hm g (M (h,k)),hm g h,hm h k] with x hx hy hz hw
    rw [hx,hy,hz,hw,mul_assoc]
  · intro g hg
    obtain ⟨hi,he⟩ := hinv G g hg
    refine ⟨hi,?_,?_,fun a h => preserves G g a _ hg h (ht _ _),?_⟩
    · apply coeff_ext
      filter_upwards [hm (J g) g,he,ho] with x hx hy hz
      rw [hx,hy.1,hz]
    · apply coeff_ext
      filter_upwards [hm g (J g),he,ho] with x hx hy hz
      rw [hx,hy.2,hz]
    · intro h hh
      obtain ⟨hc,heq⟩ := hcomp G g h hg hh
      exact ⟨hc,fun a => (heq a _ _ (ht a g) (ht _ h)).unique (ht _ _)⟩
end IndexGeometry.GEO12.GaugeSpaces

open Filter
open scoped Topology ContDiff Manifold Matrix Matrix.Norms.Operator
namespace IndexGeometry.GEO12.GaugeSpaces
open Gauge
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G] {n : ℕ}
local notation "𝓔" => 𝓘(ℝ, E)
local notation "𝓡" => 𝓘(ℝ, ℝ)
local notation "𝓜" => 𝓘(ℝ, Mat n)
private theorem imageVelocity (ρ : G →* Mat n) (hi : Function.Injective ρ)
    (hs : ContMDiff 𝓔 𝓜 ∞ ρ)
    (hinj : Function.Injective (mfderiv 𝓔 𝓜 ρ 1)) (a : Mat n) :
    let D : E →L[ℝ] Mat n := mfderiv 𝓔 𝓜 ρ 1
    a ∈ LinearMap.range D.toLinearMap ↔ ∃ c : ℝ → Mat n, c 0 = 1 ∧
      (∀ t, c t ∈ Set.range ρ) ∧ ∀ i j, ContDiff ℝ ∞ (fun t => c t i j) ∧
        HasDerivAt (fun t => c t i j) (a i j) 0 := by
  intro D
  constructor
  · rintro ⟨x,rfl⟩
    let γ := GeoEleven.Exponential.gamma (G := G) (E := E) x
    obtain ⟨hγ,h0,_,hv⟩ := GeoEleven.Exponential.gamma_hasInitialVelocity (G := G) (E := E) x
    have sm : ContDiff ℝ ∞ (ρ ∘ γ) := contMDiff_iff_contDiff.mp (hs.comp hγ)
    have he := mfderiv_comp_apply_of_eq (0 : ℝ) (hs.mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp)) h0 (show TangentSpace 𝓡 (0 : ℝ) from (1 : ℝ))
    rw [hv,mfderiv_eq_fderiv] at he
    change fderiv ℝ (ρ ∘ γ) 0 1 = D x at he
    rw [fderiv_apply_one_eq_deriv] at he
    have hd : HasDerivAt (ρ ∘ γ) (D x) 0 := he ▸ (sm.differentiable (by simp) 0).hasDerivAt
    refine ⟨ρ ∘ γ,by change ρ (γ 0) = 1; rw [show γ 0 = 1 from h0,map_one],
      fun t => ⟨γ t,rfl⟩,fun i j => ?_⟩
    let L := (Matrix.entryLinearMap ℝ ℂ i j : Mat n →ₗ[ℝ] ℂ).toContinuousLinearMap
    exact ⟨L.contDiff.comp sm,L.hasFDerivAt.comp_hasDerivAt _ hd⟩
  · rintro ⟨c,h0,hc,hv⟩
    obtain ⟨l,hl⟩ := D.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hinj)
    let L := l.toContinuousLinearMap
    have hL : ContMDiff 𝓔 𝓔 ∞ (L ∘ ρ) := L.contMDiff.comp hs
    have bij : Function.Bijective (mfderiv 𝓔 𝓔 (L ∘ ρ) 1) := by
      rw [mfderiv_comp _ (L.contMDiff.mdifferentiableAt (n := ∞) (by simp))
        (hs.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,L.fderiv]
      change Function.Bijective (l.comp D.toLinearMap)
      rw [hl]
      exact Function.bijective_id
    obtain ⟨h,_⟩ := GeoEleven.localInverse hL bij
    choose g hg using hc
    have eq : ρ ∘ g = c := funext hg
    have g0 : g 0 = 1 := hi ((hg 0).trans (h0.trans (map_one ρ).symm))
    have hd := entryDeriv (c := c) (a := a) (t := 0) fun i j => (hv i j).2
    have hgcont : ContinuousAt g 0 := by
      apply (hs.continuous.isClosedEmbedding hi).isEmbedding.isInducing.continuousAt_iff.mpr
      rw [eq]
      exact hd.continuousAt
    have hdc : MDifferentiableAt 𝓡 𝓜 c 0 := hd.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    have hgd : MDifferentiableAt 𝓡 𝓔 g 0 := by
      have h1 : MDifferentiableAt 𝓡 𝓔 ((L ∘ ρ) ∘ g) 0 := by
        rw [Function.comp_assoc,eq]
        exact (L.contMDiff.mdifferentiableAt (n := ∞) (by simp)).comp _ hdc
      have h2 := h.contMDiffAt_localInverse.mdifferentiableAt (by simp)
      have H := h2.comp_of_eq _ h1 (by simp [g0])
      apply H.congr_of_eventuallyEq
      have hg1 : Tendsto g (𝓝 0) (𝓝 1) := g0 ▸ hgcont.tendsto
      exact (h.localInverse_eventuallyEq_left.comp_tendsto hg1).symm
    refine ⟨mfderiv 𝓡 𝓔 g 0 (1 : ℝ),?_⟩
    have he := mfderiv_comp_apply_of_eq (0 : ℝ) (hs.mdifferentiableAt (by simp)) hgd g0
      (show TangentSpace 𝓡 (0 : ℝ) from (1 : ℝ))
    rw [eq, mfderiv_eq_fderiv,hd.hasFDerivAt.fderiv] at he
    exact he.symm.trans (one_smul ℝ a)

omit [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
private theorem imageAdjoint (ρ : G →* Mat n) (hs : ContMDiff 𝓔 𝓜 ∞ ρ) (g : G) (x : E) :
    let D : E →L[ℝ] Mat n := mfderiv 𝓔 𝓜 ρ 1
    let A : E →L[ℝ] E := mfderiv 𝓔 𝓔 (fun h : G => g * h * g⁻¹) 1
    D (A x) = ρ g * D x * ρ g⁻¹ := by
  let f : G → G := fun h => g * h * g⁻¹
  have hf : ContMDiff 𝓔 𝓔 ∞ f := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  let M := ContinuousLinearMap.mul ℝ (Mat n)
  let L := (M.flip (ρ g⁻¹)).comp (M (ρ g))
  have eq : ρ ∘ f = L ∘ ρ := by
    funext h
    change ρ (g * h * g⁻¹) = ρ g * ρ h * ρ g⁻¹
    rw [map_mul,map_mul]
  have e := mfderiv_comp_apply_of_eq (1 : G) (hs.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) (show f 1 = 1 by simp [f])
    (show TangentSpace 𝓔 (1 : G) from x)
  rw [eq, mfderiv_comp _ (L.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    (hs.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,L.fderiv] at e
  exact e.symm

theorem realize :
    Specs.IndexGeometry.GEO12.GaugeSpaces.realize := by
  intro E G _ _ _ _ _ _ _ _ _ _ b bs bp bi
  obtain ⟨n,ρ,hi,hu,hs,hd,hb⟩ := faithfulPairing (E := E) (G := G)
  obtain ⟨B,hB⟩ := hb b
  let D : E →L[ℝ] Mat n := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Mat n) ρ 1
  have inv (g : G) : (ρ g)ᴴ = ρ g⁻¹ := by
    calc
      (ρ g)ᴴ = (ρ g)ᴴ * (ρ g * ρ g⁻¹) := by rw [← map_mul,mul_inv_cancel,map_one,mul_one]
      _ = ρ g⁻¹ := by rw [← mul_assoc,(hu g).1,one_mul]
  let H : StructureGroup n := {
    carrier := Set.range ρ
    compact := isCompact_range hs.continuous
    one := ⟨1,map_one ρ⟩
    mul := by
      rintro _ ⟨g,rfl⟩ _ ⟨h,rfl⟩
      exact ⟨_,map_mul ρ g h⟩
    inv := by
      rintro _ ⟨g,rfl⟩
      exact ⟨_,(inv g).symm⟩
    unitary := by rintro _ ⟨g,rfl⟩; exact hu g
    lie := LinearMap.range D.toLinearMap
    velocity := imageVelocity ρ hi hs hd
    inner := B
    symm := by
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      exact (hB x y).trans ((bs x y).trans (hB y x).symm)
    positive := by
      rintro _ ⟨x,rfl⟩ hx
      have h : x ≠ 0 := fun h => hx (by rw [h,map_zero])
      exact (bp x h).trans_eq (hB x x).symm
    invariant := by
      rintro _ ⟨g,rfl⟩ _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      let A : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun h : G => g⁻¹ * h * (g⁻¹)⁻¹) 1
      have eq (z : E) : (ρ g)ᴴ * D z * ρ g = D (A z) := by
        have H := imageAdjoint ρ hs g⁻¹ z
        change D (A z) = ρ g⁻¹ * D z * ρ (g⁻¹)⁻¹ at H
        rw [inv_inv] at H
        rw [inv,H]
      change B ((ρ g)ᴴ * D x * ρ g) ((ρ g)ᴴ * D y * ρ g) = B (D x) (D y)
      rw [eq,eq]
      exact (hB (A x) (A y)).trans ((bi g⁻¹ x y).trans (hB x y).symm) }
  exact ⟨n,H,ρ,hi,hs,rfl,hd,rfl,hB⟩
end IndexGeometry.GEO12.GaugeSpaces
noncomputable section
open Filter NormedSpace
open scoped Topology ContDiff Matrix Matrix.Norms.Operator
namespace IndexGeometry.GEO12.GaugeSpaces
open Gauge
variable {r : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open private norm_floor_mul_sub_le from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.TransverseIsolation

private theorem negativeExp (G : StructureGroup r) {x : Mat r} (hx : exp x ∈ G.carrier) :
    exp (-x) = (exp x)ᴴ := by
  have eq : exp x * exp (-x) = 1 := by
    rw [← exp_add_of_commute (Commute.refl x).neg_right,add_neg_cancel,exp_zero]
  calc
    _ = (exp x)ᴴ * exp x * exp (-x) := by rw [(G.unitary _ hx).1,one_mul]
    _ = _ := by rw [mul_assoc,eq,mul_one]

private theorem expMultiple (G : StructureGroup r) {x : Mat r} (hx : exp x ∈ G.carrier)
    (q : ℤ) : exp ((q : ℝ) • x) ∈ G.carrier := by
  have pos (n : ℕ) : exp ((n : ℝ) • x) ∈ G.carrier := by
    rw [Nat.cast_smul_eq_nsmul,exp_nsmul]
    induction n with
    | zero => rw [pow_zero]; exact G.one
    | succ n ih => rw [pow_succ]; exact G.mul _ ih _ hx
  obtain ⟨n,rfl|rfl⟩ := q.eq_nat_or_neg
  · simpa using pos n
  · rw [Int.cast_neg,Int.cast_natCast,neg_smul,negativeExp G (pos n)]
    exact G.inv _ (pos n)

private theorem transverse (G : StructureGroup r) (P : Mat r →L[ℝ] Mat r)
    (hp : ∀ a ∈ G.lie, P a = a)
    (criterion : ∀ a, a ∈ G.lie ↔ ∀ t : ℝ, exp (t • a) ∈ G.carrier) :
    ∀ᶠ x in 𝓝 (0 : Mat r), P x = 0 → exp x ∈ G.carrier → x = 0 := by
  by_contra hn
  have bad : (0 : Mat r) ∈ closure {x | P x = 0 ∧ exp x ∈ G.carrier ∧ x ≠ 0} := by
    rw [mem_closure_iff_frequently]
    intro h
    apply hn
    filter_upwards [h] with x hx hpx hg
    exact Classical.byContradiction fun hnz => hx ⟨hpx,hg,hnz⟩
  obtain ⟨u,hu,h0⟩ := mem_closure_iff_seq_limit.mp bad
  let w := fun k => ‖u k‖⁻¹ • u k
  have hnz (k) := norm_pos_iff.mpr (hu k).2.2
  have hw (k) : w k ∈ Metric.sphere (0 : Mat r) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (hnz k).ne']
  obtain ⟨a,ha,σ,hσ,hs⟩ := (isCompact_sphere (0 : Mat r) 1).tendsto_subseq hw
  have hpa : P a = 0 := by
    apply tendsto_nhds_unique ((P.continuous.tendsto _).comp hs)
    exact tendsto_const_nhds.congr fun k => by simp [w,(hu (σ k)).1]
  have hal : a ∈ G.lie := by
    apply (criterion _).mpr
    intro t
    let d := fun k => ‖u (σ k)‖
    let q := fun k => ⌊t / d k⌋
    have hd : Tendsto d atTop (𝓝 0) := by simpa [d] using (h0.comp hσ.tendsto_atTop).norm
    have ht : Tendsto (fun k => (q k : ℝ) * d k) atTop (𝓝 t) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) (fun k => norm_floor_mul_sub_le t _ (hnz (σ k))) hd)
    apply G.compact.isClosed.mem_of_tendsto (exp_continuous.continuousAt.tendsto.comp (ht.smul hs))
    refine .of_forall fun k => ?_
    change exp (((q k : ℝ) * d k) • ((d k)⁻¹ • u (σ k))) ∈ _
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ (show d k ≠ 0 from (hnz _).ne'),mul_one]
    exact expMultiple G (hu (σ k)).2.1 _
  rw [hp a hal] at hpa
  simp [hpa] at ha

private theorem expProjected (P : Mat r →L[ℝ] Mat r) :
    HasStrictFDerivAt (fun x => exp (P x)) P 0 := by
  have h : HasStrictFDerivAt exp (ContinuousLinearMap.id ℝ (Mat r)) (P 0) := by
    rw [map_zero]; exact hasStrictFDerivAt_exp_zero
  exact h.comp _ P.hasStrictFDerivAt

theorem expLocalCriterion (G : StructureGroup r) :
    ∀ᶠ x in 𝓝 (0 : Mat r), exp x ∈ G.carrier ↔ x ∈ G.lie := by
  have criterion := lie_iff_exp G
  obtain ⟨N,hN⟩ := G.lie.exists_isCompl
  let P := (G.lie.projection N hN).toContinuousLinearMap
  let Q := ContinuousLinearMap.id ℝ (Mat r) - P
  have hp (x) : P x ∈ G.lie := Submodule.projection_apply_mem hN x
  have hp' : ∀ a ∈ G.lie, P a = a := fun _ ha => Submodule.projection_apply_of_mem_left hN ha
  have hq (x) : P (Q x) = 0 := by
    change P (x - P x) = 0
    rw [map_sub, hp' _ (hp x), sub_self]
  let F := fun x => exp (P x) * exp (Q x)
  let e := ContinuousLinearEquiv.refl ℝ (Mat r)
  have hF : HasStrictFDerivAt F (e : Mat r →L[ℝ] Mat r) 0 := by
    have hh := (expProjected P).mul' (expProjected Q)
    rw [map_zero,map_zero,exp_zero,MulOpposite.op_one,one_smul,one_smul,show Q + P = ContinuousLinearMap.id ℝ (Mat r) from sub_add_cancel _ _] at hh
    exact hh
  have he : HasStrictFDerivAt exp (e : Mat r →L[ℝ] Mat r) 0 := hasStrictFDerivAt_exp_zero
  have hf0 : F 0 = exp 0 := by simp [F]
  let L := hF.localInverse F e 0
  have hlim : Tendsto exp (𝓝 (0 : Mat r)) (𝓝 (F 0)) := by
    rw [hf0]; exact exp_continuous.continuousAt
  have hl : Tendsto (fun x => L (exp x)) (𝓝 (0 : Mat r)) (𝓝 0) :=
    hF.localInverse_tendsto.comp hlim
  have hq0 : Tendsto Q (𝓝 0) (𝓝 0) := by simpa using Q.continuous.tendsto 0
  have hex (x) (hx : x ∈ G.lie) : exp x ∈ G.carrier := by
    simpa using (criterion x).mp hx 1
  filter_upwards [hlim.eventually hF.eventually_right_inverse,
    (hq0.comp hl).eventually (transverse G P hp' criterion),
    he.eventually_left_inverse,hl.eventually he.eventually_left_inverse] with x hx ht h1 h2
  refine ⟨fun h => ?_,hex x⟩
  let y := L (exp x)
  change exp (P y) * exp (Q y) = exp x at hx
  have hm : exp (Q y) ∈ G.carrier := by
    have hy := hex _ (hp y)
    have hh := G.mul _ (G.inv _ hy) _ h
    rw [← hx,← mul_assoc,(G.unitary _ hy).1,one_mul] at hh
    exact hh
  have hy : Q y = 0 := ht (hq y) hm
  have hpy : P y = y := (sub_eq_zero.mp (show y - P y = 0 from hy)).symm
  rw [hy,exp_zero,mul_one,hpy] at hx
  have heq : y = x := h2.symm.trans ((congrArg (he.localInverse exp e 0) hx).trans h1)
  exact (hpy.trans heq) ▸ hp y
end IndexGeometry.GEO12.GaugeSpaces
open Filter NormedSpace MeasureTheory TopologicalSpace P102.U4 P102.Sobolev
open scoped Topology ContDiff Matrix Matrix.Norms.Operator NNReal ENNReal
namespace IndexGeometry.GEO12.GaugeSpaces
open Gauge
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
private theorem localSeries {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (B : V →L[ℝ] V →L[ℝ] V) (o : V) (ho : ∀ v, B v o = v) :
    ∃ E : OpenPartialHomeomorph V V, (0 : V) ∈ E.source ∧ E 0 = o ∧
      ContDiff ℝ ∞ E ∧ (∀ᶠ y in 𝓝 o, ContDiffAt ℝ ∞ E.symm y) ∧
      ∀ v, HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • ((B v)^n) o) (E v) := by
  let A : (V →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V o
  let f : V → V := fun v => A (exp (B v))
  have hf : ContDiff ℝ ω f :=
    A.contDiff.comp ((show ContDiff ℝ ω (exp : (V →L[ℝ] V) → (V →L[ℝ] V)) from
      (show AnalyticOnNhd ℝ exp (Set.univ : Set (V →L[ℝ] V)) from fun x _ => exp_analytic x).contDiff).comp B.contDiff)
  let e := ContinuousLinearEquiv.refl ℝ V
  have h0 : f 0 = o := by simp [f,A]
  have h : HasFDerivAt exp (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) (B 0) := by
    rw [map_zero]; exact hasFDerivAt_exp_zero
  have hh : HasFDerivAt f (e : V →L[ℝ] V) 0 := by
    have he : A.comp ((ContinuousLinearMap.id ℝ _).comp B) = (e : V →L[ℝ] V) :=
      ContinuousLinearMap.ext ho
    rw [←he]
    exact A.hasFDerivAt.comp _ (h.comp _ B.hasFDerivAt)
  have hw : (ω : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hf.contDiffAt.toOpenPartialHomeomorph f hh hw,
    hf.contDiffAt.mem_toOpenPartialHomeomorph_source hh hw,h0,hf.of_le le_top,?_,?_⟩
  · rw [←h0]
    exact ((hf.contDiffAt.to_localInverse hh hw).eventually (by simp)).mono fun _ hy => hy.of_le le_top
  · intro v
    exact A.hasSum (exp_series_hasSum_exp' (𝕂 := ℝ) (B v))

variable {Ω : Opens X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℕ}
private abbrev Field2 (Ω : Opens X) (p : ℝ≥0∞) [Fact (1 ≤ p)] := P102.U4.Sobolev ℂ Ω 2 p

private def matB {R : Type} [NormedAddCommGroup R] [NormedSpace ℂ R]
    (B : R →L[ℂ] R →L[ℂ] R) : Field r R →L[ℝ] Field r R →L[ℝ] Field r R := by
  let b := LinearMap.mk₂ ℂ (fun (u v : Field r R) i j => ∑ k, B (u i k) (v k j))
    (by intros; funext i j; simp [Finset.sum_add_distrib])
    (by intros; funext i j; simp [Finset.smul_sum])
    (by intros; funext i j; simp [Finset.sum_add_distrib])
    (by intros; funext i j; simp [Finset.smul_sum])
  have hb (u v : Field r R) : ‖b u v‖ ≤ (r * ‖B‖) * ‖u‖ * ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    change ‖∑ k, B (u i k) (v k j)‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _k : Fin r, ‖B‖ * ‖u‖ * ‖v‖ := Finset.sum_le_sum fun k _ =>
        (B.le_opNorm₂ _ _).trans (by
          gcongr
          · exact (norm_le_pi_norm (u i) k).trans (norm_le_pi_norm u i)
          · exact (norm_le_pi_norm (v k) j).trans (norm_le_pi_norm v k))
      _ = _ := by simp [mul_assoc]
  exact (ContinuousLinearMap.restrictScalarsL ℂ (Field r R) (Field r R) ℝ ℝ).comp
    ((b.mkContinuous₂ _ hb).restrictScalars ℝ)
private theorem valueSum (s : Finset ℕ) (v : ℕ → Coeff Ω p r 2) (c : ℕ → ℝ) :
    ∀ᵐ x ∂volume.restrict (Ω : Set X),
      value (∑ n ∈ s, c n • v n) x = ∑ n ∈ s, c n • value (v n) x := by
  have entry (i j : Fin r) : ∀ᵐ x ∂volume.restrict (Ω : Set X),
      value (∑ n ∈ s, c n • v n) x i j = (∑ n ∈ s, c n • value (v n) x) i j := by
    let U := (sobolevUnderlyingCLM (𝕜 := ℂ) Ω 2 p).restrictScalars ℝ
    let a := fun n => U (v n i j)
    change ∀ᵐ x ∂_, U ((∑ n ∈ s, c n • v n) i j) x = _
    simp only [Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply]
    filter_upwards [Lp.coeFn_fun_finsetSum s (fun n => c n • a n),
      ae_all_iff.mpr fun n => Lp.coeFn_smul (c n) (a n)] with x hx hy
    exact hx.trans (Finset.sum_congr rfl fun n _ => hy n)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (entry i)] with x hx
  exact Matrix.ext hx
private theorem valueBound (L : Field2 Ω p →L[ℂ] DomainLp ℂ Ω ⊤)
    (hL : ∀ u, (L u : X → ℂ) =ᵐ[volume.restrict (Ω : Set X)] sobolevUnderlying u)
    (v : Coeff Ω p r 2) : ∀ᵐ x ∂volume.restrict (Ω : Set X),
      ‖(fun i j => value v x i j : Field r ℂ)‖ ≤ ‖L‖ * ‖v‖ := by
  have hb (i j : Fin r) : ∀ᵐ x ∂volume.restrict (Ω : Set X),
      ‖value v x i j‖ ≤ ‖L‖ * ‖v‖ := by
    let u := v i j
    filter_upwards [hL u,ae_le_eLpNormEssSup (f := ⇑(L u)) (μ := volume.restrict (Ω : Set X))]
      with x hx hy
    change ‖sobolevUnderlying u x‖ ≤ _
    rw [←hx]
    apply le_trans _ ((L.le_opNorm u).trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm (v i) j).trans (norm_le_pi_norm v i)) (norm_nonneg _)))
    rw [Lp.norm_def,eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    exact (toReal_enorm _).symm.trans_le (ENNReal.toReal_mono
      (by rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]; exact (Lp.memLp _).ne) hy)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hb i)] with x hx
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (hx i)
private theorem valueLimit (L : Field2 Ω p →L[ℂ] DomainLp ℂ Ω ⊤)
    (hL : ∀ u, (L u : X → ℂ) =ᵐ[volume.restrict (Ω : Set X)] sobolevUnderlying u)
    {v : ℕ → Coeff Ω p r 2} {w : Coeff Ω p r 2} (hv : Tendsto v atTop (𝓝 w)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set X), Tendsto (fun n => value (v n) x) atTop (𝓝 (value w x)) := by
  have hd (n : ℕ) (i j : Fin r) : ∀ᵐ x ∂volume.restrict (Ω : Set X),
      value (v n - w) x i j = value (v n) x i j - value w x i j := by
    let U := sobolevUnderlyingCLM (𝕜 := ℂ) Ω 2 p
    change ∀ᵐ x ∂_, U (v n i j - w i j) x = _
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  filter_upwards [ae_all_iff.mpr fun n => valueBound L hL (v n - w),
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => ae_all_iff.mpr (hd n i)] with x hx hy
  let f := fun (u : Coeff Ω p r 2) => (fun i j => value u x i j : Field r ℂ)
  have ht : Tendsto (fun n => f (v n)) atTop (𝓝 (f w)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hl : Tendsto (fun n => ‖L‖ * ‖v n - w‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hv).const_mul ‖L‖
    apply squeeze_zero (fun _ => norm_nonneg _) _ hl
    intro n
    rw [show f (v n) - f w = f (v n - w) from (funext fun i => funext (hy n i)).symm]
    exact hx n
  exact (show Continuous (Matrix.of : Field r ℂ → Mat r) from continuous_id.matrixOf).continuousAt.tendsto.comp ht

private theorem smallValue (L : Field2 Ω p →L[ℂ] DomainLp ℂ Ω ⊤)
    (hL : ∀ u, (L u : X → ℂ) =ᵐ[volume.restrict (Ω : Set X)] sobolevUnderlying u)
    (P : Mat r → Prop) (hp : ∀ᶠ a in 𝓝 (0 : Mat r), P a) :
    ∀ᶠ v in 𝓝 (0 : Coeff Ω p r 2), ∀ᵐ x ∂volume.restrict (Ω : Set X), P (value v x) := by
  have h : Tendsto (Matrix.of : Field r ℂ → Mat r) (𝓝 0) (𝓝 0) :=
    (show Continuous (Matrix.of : Field r ℂ → Mat r) from continuous_id.matrixOf).tendsto 0
  obtain ⟨δ,hδ,hpδ⟩ := Metric.eventually_nhds_iff.mp (h.eventually hp)
  have ht : Tendsto (fun v : Coeff Ω p r 2 => ‖L‖ * ‖v‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : Coeff Ω p r 2)).const_mul ‖L‖
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with v hv
  filter_upwards [valueBound L hL v] with x hx
  exact hpδ (y := fun i j => value v x i j) (by rw [dist_zero_right]; exact hx.trans_lt hv)

private theorem seriesValue (L : Field2 Ω p →L[ℂ] DomainLp ℂ Ω ⊤)
    (hL : ∀ u, (L u : X → ℂ) =ᵐ[volume.restrict (Ω : Set X)] sobolevUnderlying u)
    (v : Coeff Ω p r 2) (w : ℕ → Coeff Ω p r 2) (a : Coeff Ω p r 2)
    (hw : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set X), value (w n) x = (value v x)^n)
    (ha : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • w n) a) :
    ∀ᵐ x ∂volume.restrict (Ω : Set X), value a x = exp (value v x) := by
  let c := fun n : ℕ => (n.factorial : ℝ)⁻¹
  filter_upwards [valueLimit L hL ha.tendsto_sum_nat,
    ae_all_iff.mpr fun n => valueSum (Finset.range n) w c,ae_all_iff.mpr hw] with x hx hs hv
  apply tendsto_nhds_unique hx
  apply (exp_series_hasSum_exp' (𝕂 := ℝ) (value v x)).tendsto_sum_nat.congr
  intro n
  exact (Finset.sum_congr rfl fun k _ => congrArg (fun z : Mat r => c k • z) (hv k).symm).trans (hs n).symm

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
theorem exponentialChart : Specs.IndexGeometry.GEO12.GaugeSpaces.exponentialChart := by
  intro e Ω hΩ p _ hp hp4 r G
  let : IsFiniteMeasure (volume.restrict (Ω : Set X)) :=
    isFiniteMeasure_restrict.mpr (Rellich.bounded_domain e Ω hΩ).measure_lt_top.ne
  obtain ⟨o,ho,_⟩ := identityGauge (Ω := Ω) (p := p) (r := r)
  obtain ⟨B,hB⟩ := secondOrderProduct e Ω hΩ p hp hp4
  obtain ⟨L,_,hl⟩ := gaugeEmbedding e Ω hΩ p hp hp4
  let V := Coeff Ω p r 2
  let μ := volume.restrict (Ω : Set X)
  let M : V →L[ℝ] V →L[ℝ] V := matB B
  have hm (g h : V) : ∀ᵐ x ∂μ, value (M g h) x = value g x * value h x := by
    have entry (j k : Fin r) : ∀ᵐ x ∂μ,
        value (M g h) x j k = (value g x * value h x) j k := by
      simp only [Matrix.mul_apply]
      exact sumJet (fun l => B (g j l) (h l k)) (zeroSobolevIndex 4 2)
        (fun l x => value g x j l * value h x l k) fun l => (hB _ _).1
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (entry j)] with x hx
    exact Matrix.ext hx
  have hmo (v : V) : M v o = v := by
    apply coeff_ext
    filter_upwards [hm v o,ho] with x hx hy
    rw [hx,hy,mul_one]
  obtain ⟨E,hE,h0,hf,hi,hs⟩ := localSeries M o hmo
  have hex (v : V) : ∀ᵐ x ∂μ, value (E v) x = exp (value v x) := by
    apply seriesValue L (fun u => (hl u).1) v (fun n => ((M v)^n) o) _ _ (hs v)
    intro n
    induction n with
    | zero => simp only [pow_zero]; exact ho
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp]
      filter_upwards [hm v (((M v)^n) o),ih] with x hx hy
      rw [hx,hy,pow_succ']
  refine ⟨E,hE,by rw [h0]; exact ho,hf,by rw [h0]; exact hi,hex,?_⟩
  filter_upwards [smallValue L (fun u => (hl u).1) _ (expLocalCriterion G)] with v hv
  unfold GaugeMap
  apply eventually_congr
  filter_upwards [hex v,hv] with x hx hy
  rw [hx]
  exact hy
end IndexGeometry.GEO12.GaugeSpaces

namespace IndexGeometry.GEO12.GaugeSpaces
open P102.Trace.Ordinary P102.Trace.Exact
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem traceAction : Specs.IndexGeometry.GEO12.GaugeSpaces.traceAction := by
  intro e Ω hΩ p _ hp hp4 r
  have h1 : 1 < (p : ℝ≥0∞) := by exact_mod_cast (show 1 < p by exact lt_trans (by norm_num) hp)
  obtain ⟨_,_,T,hT,_⟩ := P102.Trace.Ordinary.trace_exists 3 e Ω hΩ ℂ p ENNReal.coe_ne_top
  obtain ⟨C,hC,hb⟩ := P102.Trace.Exact.sharp_bound 3 (by decide) e Ω hΩ ℂ p h1 ENNReal.coe_ne_top
  obtain ⟨K,L,hK,ha,hs,hn,hr⟩ :=
    P102.Trace.Exact.right_inverse 3 (by decide) e Ω hΩ ℂ p h1 ENNReal.coe_ne_top
  obtain ⟨F,hF,hf⟩ := ambientAction e Ω hΩ p hp hp4 r
  let D := BoundaryData ℂ Ω (1 - 1 / (p : ℝ≥0∞).toReal) p
  let d : W Ω p 1 → D := fun u => ⟨T u,(hb T hT u).choose⟩
  let Q : W Ω p 1 →ₗ[ℂ] W Ω p 1 :=
    { toFun := fun u => L (d u)
      map_add' := fun u v => ha _ _ _ (map_add T u v)
      map_smul' := fun c u => hs _ _ _ (map_smul T c u) }
  let P := Q.mkContinuous (K*C) fun u => (hn (d u)).trans
    ((mul_le_mul_of_nonneg_left (hb T hT u).choose_spec hK).trans_eq (mul_assoc _ _ _).symm)
  have ht (u) : T (P u) = T u := hr T hT (d u)
  have he (u v) : P u = P v ↔ T u = T v := by
    constructor
    · intro h
      rw [← ht u,← ht v,h]
    · intro h
      exact congrArg L (show d u = d v from Subtype.ext h)
  exact ⟨T,P,C,K,F,hT,hC,hK,
    fun u => ⟨d u,rfl,(hb T hT u).choose_spec,hn (d u)⟩,
    fun g => ⟨L g,hr T hT g⟩,fun u => ⟨ht u,(he _ _).mpr (ht u)⟩,he,hF,hf,
    fun N => by
      have h := N.contDiff.comp hF
      have a := (P.restrictScalars ℝ).contDiff.comp h
      have b := (T.restrictScalars ℝ).contDiff.comp h
      exact ⟨a,b⟩⟩
end IndexGeometry.GEO12.GaugeSpaces

open MeasureTheory TopologicalSpace P102.U4 P102.Sobolev Filter
open scoped NNReal ENNReal ContDiff Matrix Topology Matrix.Norms.Operator
namespace IndexGeometry.GEO12.GaugeSpaces
open Gauge
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
variable {Ω : Opens X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {r n : ℕ} {G : StructureGroup r}
namespace Change
variable {i : I} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "μ" V:max => volume.restrict (V : Set X)

/-- The derivative data on almost all coordinate lines. We only need
continuity of the representative and a.e. differentiability for uniqueness,
so products can be compared before proving integrability. -/
private structure Jet (V : Opens X) (i : I) (f df : X → E) : Prop where
  val : AEStronglyMeasurable f (μ V)
  der : AEStronglyMeasurable df (μ V)
  lines : ∀ᵐ z : ACL.Transverse i ∂volume, ∃ c : ℝ → E,
    ContinuousOn c (ACL.fiber V i z) ∧ ∀ᵐ t ∂volume.restrict (ACL.fiber V i z),
      c t = f (ACL.line i z t) ∧ HasDerivAt c (df (ACL.line i z t)) t

private theorem Jet.congr {f g a b : X → E} (h : Jet Ω i f a)
    (e : f =ᵐ[μ Ω] g) (k : a =ᵐ[μ Ω] b) : Jet Ω i g b := by
  refine ⟨h.val.congr e,h.der.congr k,?_⟩
  filter_upwards [h.lines,ACL.ae_on_fibers i e,ACL.ae_on_fibers i k] with z hz he hk
  obtain ⟨c,hc,hd⟩ := hz
  refine ⟨c,hc,?_⟩
  filter_upwards [hd,he,hk] with t ht et kt
  exact ⟨ht.1.trans et, kt ▸ ht.2⟩

private theorem Jet.unique {f g a b : X → E} [SecondCountableTopology E] (h : Jet Ω i f a)
    (k : Jet Ω i g b) (e : f =ᵐ[μ Ω] g) : a =ᵐ[μ Ω] b := by
  let : MeasurableSpace E := borel _
  let : BorelSpace E := ⟨rfl⟩
  have ea := h.der.aemeasurable.ae_eq_mk
  have eb := k.der.aemeasurable.ae_eq_mk
  refine ea.trans (EventuallyEq.trans ?_ eb.symm)
  apply fromLines i (measurableSet_eq_fun h.der.aemeasurable.measurable_mk
    k.der.aemeasurable.measurable_mk)
  filter_upwards [h.lines,k.lines,ACL.ae_on_fibers i e,
    ACL.ae_on_fibers i ea,ACL.ae_on_fibers i eb] with z hz kz ez az bz
  obtain ⟨c,hc,hd⟩ := hz
  obtain ⟨d,kc,kd⟩ := kz
  have ho := ACL.fiber_isOpen Ω i z
  have he : c =ᵐ[volume.restrict (ACL.fiber Ω i z)] d := by
    filter_upwards [hd,kd,ez] with t ht kt et
    exact ht.1.trans (et.trans kt.1.symm)
  have eq := Measure.eqOn_open_of_ae_eq he ho hc kc
  filter_upwards [hd,kd,az,bz,ae_restrict_mem ho.measurableSet] with t ht kt at' bt mem
  have et : c =ᶠ[𝓝 t] d := (ho.eventually_mem mem).mono eq
  exact at'.symm.trans ((ht.2.unique (kt.2.congr_of_eventuallyEq et)).trans bt)

private theorem Jet.add {f g a b : X → E} (h : Jet Ω i f a) (k : Jet Ω i g b) :
    Jet Ω i (fun x => f x + g x) (fun x => a x + b x) := by
  refine ⟨h.val.add k.val,h.der.add k.der,?_⟩
  filter_upwards [h.lines,k.lines] with z hz kz
  obtain ⟨c,hc,hd⟩ := hz
  obtain ⟨d,kc,kd⟩ := kz
  refine ⟨c+d,hc.add kc,?_⟩
  filter_upwards [hd,kd] with t ht kt
  exact ⟨congrArg₂ (· + ·) ht.1 kt.1,ht.2.add kt.2⟩

private theorem Jet.sum (f a : I → X → E) (h : ∀ j, Jet Ω i (f j) (a j)) :
    Jet Ω i (fun x => ∑ j, f j x) (fun x => ∑ j, a j x) := by
  suffices ∀ s : Finset I, Jet Ω i (fun x => ∑ j ∈ s, f j x) (fun x => ∑ j ∈ s, a j x) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨aestronglyMeasurable_const,aestronglyMeasurable_const,.of_forall fun z =>
      ⟨fun _ => 0,continuousOn_const,.of_forall fun t => ⟨rfl,hasDerivAt_const t _⟩⟩⟩
  | @insert j s hj ih => simp only [Finset.sum_insert hj]; exact (h j).add ih

private theorem Jet.mul {f g a b : X → Mat r} (h : Jet Ω i f a) (k : Jet Ω i g b) :
    Jet Ω i (fun x => f x * g x) (fun x => a x * g x + f x * b x) := by
  refine ⟨h.val.mul k.val,(h.der.mul k.val).add (h.val.mul k.der),?_⟩
  filter_upwards [h.lines,k.lines] with z hz kz
  obtain ⟨c,hc,hd⟩ := hz
  obtain ⟨d,kc,kd⟩ := kz
  refine ⟨c*d,hc.mul kc,?_⟩
  filter_upwards [hd,kd] with t ht kt
  have H := ht.2.mul kt.2
  rw [ht.1,kt.1] at H
  exact ⟨congrArg₂ (· * ·) ht.1 kt.1,H⟩

private theorem Jet.smul {f a : X → ℝ} {g b : X → Mat r} (h : Jet Ω i f a) (k : Jet Ω i g b) :
    Jet Ω i (fun x => f x • g x) (fun x => f x • b x + a x • g x) := by
  refine ⟨h.val.smul k.val,(h.val.smul k.der).add (h.der.smul k.val),?_⟩
  filter_upwards [h.lines,k.lines] with z hz kz
  obtain ⟨c,hc,hd⟩ := hz
  obtain ⟨d,kc,kd⟩ := kz
  refine ⟨c • d,hc.smul kc,?_⟩
  filter_upwards [hd,kd] with t ht kt
  have H := ht.2.smul kt.2
  rw [ht.1,kt.1] at H
  exact ⟨congrArg₂ (· • ·) ht.1 kt.1,H⟩

private def pd (j : I) (f : X → E) (x : X) := fderiv ℝ f x (coordinateVector 4 j)
private theorem pdSmooth {f : X → E} (h : ContDiffOn ℝ ∞ f (Ω : Set X)) (j : I) :
    ContDiffOn ℝ ∞ (pd j f) (Ω : Set X) :=
  (h.fderiv_of_isOpen (m := ∞) Ω.isOpen (by simp)).clm_apply contDiffOn_const

private theorem smoothJet {f : X → E} (h : ContDiffOn ℝ ∞ f (Ω : Set X)) (j : I) :
    Jet Ω j f (pd j f) := by
  refine ⟨h.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet,
    (pdSmooth h j).continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet,?_⟩
  refine .of_forall fun z => ⟨f ∘ ACL.line j z,h.continuousOn.comp
    (continuous_iff_continuousAt.mpr fun t => (ACL.line_hasDerivAt j z t).continuousAt).continuousOn
    (fun _ hy => hy),?_⟩
  filter_upwards [ae_restrict_mem (ACL.fiber_isOpen Ω j z).measurableSet] with t ht
  have d := (h.contDiffAt (Ω.isOpen.mem_nhds (show ACL.line j z t ∈ Ω from ht))).differentiableAt
    (by simp)
  exact ⟨rfl,d.hasFDerivAt.comp_hasDerivAt t (ACL.line_hasDerivAt j z t)⟩
private theorem pdComm {f : X → E} (h : ContDiffOn ℝ ∞ f (Ω : Set X)) (i j : I)
    {x : X} (hx : x ∈ Ω) : pd i (pd j f) x = pd j (pd i f) x := by
  have hF := ((h.fderiv_of_isOpen (m := ∞) Ω.isOpen (by simp)).contDiffAt
    (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hd (k l : I) : pd k (pd l f) x =
      fderiv ℝ (fderiv ℝ f) x (coordinateVector 4 k) (coordinateVector 4 l) := by
    unfold pd
    rw [fderiv_clm_apply hF (differentiableAt_const _)]
    simp
  rw [hd,hd]
  exact (h.contDiffAt (Ω.isOpen.mem_nhds hx)).isSymmSndFDerivAt (by simp) _ _

private theorem coeffJet (u : Coeff Ω p r 1) (i : I) :
    Jet Ω i (value u) (partialAt u i) := by
  let : MeasurableSpace (Mat r) := borel _
  let : BorelSpace (Mat r) := ⟨rfl⟩
  refine ⟨(measurableEntries fun j k =>
    (Lp.stronglyMeasurable (sobolevUnderlying (u j k))).measurable).aestronglyMeasurable,
    (measurableEntries fun j k =>
      (Lp.stronglyMeasurable (sobolevDerivative (u j k) (firstIndex i))).measurable).aestronglyMeasurable,?_⟩
  have slices (j k : Fin r) : ACL.HasRepresentative Ω i
      (fun x => value u x j k) (fun x => partialAt u i x j k) :=
    (acl_characterization 4 (by decide) ℂ Ω i (sobolevUnderlying (u j k))
      (sobolevDerivative (u j k) (firstIndex i)) (domainLp_locallyIntegrable Ω p _)
      (domainLp_locallyIntegrable Ω p _)).mp (sobolev_derivative_distribution Ω 1 p (u j k) (firstIndex i))
  unfold ACL.HasRepresentative at slices
  choose f hf hlines using slices
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (hlines j),
    ACL.ae_on_fibers i (ae_all_iff.mpr fun j => ae_all_iff.mpr (hf j))] with z hz he
  let c : ℝ → Mat r := fun t => Matrix.of fun j k => f j k (ACL.line i z t)
  let L : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  refine ⟨c,L.continuous.comp_continuousOn (f := fun t j k => c t j k)
    (continuousOn_pi.mpr fun j => continuousOn_pi.mpr fun k =>
      (hz j k).1.continuousOn (ACL.fiber_isOpen Ω i z)),?_⟩
  filter_upwards [he,ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => (hz j k).2] with t ht hd
  exact ⟨(Matrix.ext ht).symm,entryDeriv hd⟩

variable (d : Overlap Ω p G)
private theorem restrictJet (u : Coeff Ω p r 1) {V : Opens X} (s : V ≤ Ω) (i : I) :
    Jet V i (value u) (partialAt u i) := by
  let b : Coeff V p r 1 := fun j k => Extension.sobolevRestrict s 1 p (u j k)
  have e (α : SobolevIndex 4 1) := ae_all_iff.mpr fun j => ae_all_iff.mpr fun k =>
    Extension.sobolevRestrict_derivative_ae s 1 p (u j k) α
  exact (coeffJet b i).congr ((e (zeroSobolevIndex 4 1)).mono fun _ h => Matrix.ext h)
    ((e (firstIndex i)).mono fun _ h => Matrix.ext h)

private theorem pullJet (u : Coeff Ω p r 1) (i : I) :
    Jet d.V i (value u ∘ d.c.toFun) (d.pull (partialAt u) i) := by
  let b : Coeff d.U p r 1 := fun j k => Extension.sobolevRestrict d.subU 1 p (u j k)
  obtain ⟨T,hT,hD,_⟩ := bilipschitz_sobolevPullback 4 (by decide) ℂ d.U d.V d.L d.K d.c p
  let w : Coeff d.V p r 1 := fun j k => T (b j k)
  have e (α : SobolevIndex 4 1) := d.c.ae_comp (ae_all_iff.mpr fun j => ae_all_iff.mpr fun k =>
    Extension.sobolevRestrict_derivative_ae d.subU 1 p (u j k) α)
  apply (coeffJet w i).congr
  · filter_upwards [e (zeroSobolevIndex 4 1),ae_all_iff.mpr fun j =>
      ae_all_iff.mpr fun k => hT (b j k)] with x hx hy
    exact Matrix.ext fun j k => (hy j k).trans (hx j k)
  · filter_upwards [ae_all_iff.mpr fun l => e (firstIndex l),
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => hD (b j k) i] with x hx hy
    apply Matrix.ext
    intro j k
    rw [Overlap.pull,Matrix.sum_apply]
    exact (hy j k).trans (Finset.sum_congr rfl fun l _ =>
      congrArg (fun z : ℂ => chartDerivative d.c x (coordinateVector 4 i) l • z) (hx l j k))

private theorem pdComp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) {f : X → E} (h : ContDiffOn ℝ ∞ f (Ω : Set X)) (i : I)
    {x : X} (hx : x ∈ Ω) : pd i (A ∘ f) x = A (pd i f x) := by
  unfold pd
  rw [fderiv_comp x A.differentiableAt ((h.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt
    (by simp)), A.fderiv]
  rfl

private def Jac (j k : I) (x : X) := chartDerivative d.c x (coordinateVector 4 j) k
private def Hess (i j k : I) (x : X) := pd i (pd j (fun y => d.c.toFun y k)) x
private theorem jacJet (h : ContDiffOn ℝ ∞ d.c.toFun (d.V : Set X)) (i j k : I) :
    Jet d.V i (Jac d j k) (Hess d i j k) := by
  let A : X →L[ℝ] ℝ := PiLp.proj 2 _ k
  have hg := A.contDiff.comp_contDiffOn h
  apply (smoothJet (pdSmooth hg j) i).congr _ EventuallyEq.rfl
  filter_upwards [ae_restrict_mem d.V.isOpen.measurableSet] with x hx
  exact pdComp A h j hx

private def dPull (a : I → Coeff Ω p r 1) (i j : I) (x : X) :=
  ∑ k, (Jac d j k x • d.pull (partialAt (a k)) i x +
    Hess d i j k x • value (a k) (d.c.toFun x))
private theorem formJet (h : ContDiffOn ℝ ∞ d.c.toFun (d.V : Set X))
    (a : I → Coeff Ω p r 1) (i j : I) :
    Jet d.V i (d.pull (fun k => value (a k)) j) (dPull d a i j) :=
  Jet.sum _ _ fun k => (jacJet d h i j k).smul (pullJet d (a k) i)

private theorem mixed (h : ContDiffOn ℝ ∞ d.c.toFun (d.V : Set X)) (i j k : I)
    {x : X} (hx : x ∈ d.V) : Hess d i j k x = Hess d j i k x :=
  pdComm ((PiLp.proj 2 (fun _ : I => ℝ) k : X →L[ℝ] ℝ).contDiff.comp_contDiffOn h) i j hx

private theorem pullCurv (h : ContDiffOn ℝ ∞ d.c.toFun (d.V : Set X))
    (a : I → Coeff Ω p r 1) (i j : I) {x : X} (hx : x ∈ d.V) :
    let A := fun k => d.pull (fun l => value (a l)) k x
    dPull d a i j x - dPull d a j i x + (A i * A j - A j * A i) =
      ∑ k, ∑ l, (Jac d i k x * Jac d j l x) • strength a k l (d.c.toFun x) := by
  let Y := fun k => value (a k) (d.c.toFun x)
  let Z := fun k l => partialAt (a l) k (d.c.toFun x)
  have he (u v) : dPull d a u v x =
      (∑ l, ∑ k, (Jac d u k x * Jac d v l x) • Z k l) +
      ∑ l, Hess d u v l x • Y l := by
    rw [dPull,Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Overlap.pull,Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_smul,mul_comm]; rfl
  have hm (u v) :
      d.pull (fun l => value (a l)) u x * d.pull (fun l => value (a l)) v x =
      ∑ k, ∑ l, (Jac d u k x * Jac d v l x) • (Y k * Y l) := by
    rw [Overlap.pull,Overlap.pull,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [smul_mul_assoc,mul_smul_comm,smul_smul]; rfl
  have eq : (∑ l, Hess d i j l x • Y l) = ∑ l, Hess d j i l x • Y l :=
    Finset.sum_congr rfl fun l _ => by rw [mixed d h i j l hx]
  dsimp only
  rw [he,he,hm,hm,eq,add_sub_add_right_eq_sub,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun l k => (Jac d i k x * Jac d j l x) • Z k l),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun l k => (Jac d j l x * Jac d i k x) • (Y l * Y k))]
  simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [strength,smul_add,smul_sub,Y,Z,mul_comm (Jac d j l x)]

private theorem frameCurv {t A B a b p q P Q u v w : Mat r}
    (ht : Unitary t) (ha : t * a = A * t + u) (hb : t * b = B * t + v)
    (hp : u * b + t * p = P * t + B * u + w)
    (hq : v * a + t * q = Q * t + A * v + w) :
    p - q + (a*b - b*a) = tᴴ * (P - Q + (A*B - B*A)) * t := by
  have ab : t * (a*b) = (A*B)*t + A*v + u*b := by
    rw [← mul_assoc,ha,add_mul,mul_assoc,hb,mul_add,mul_assoc]
  have ba : t * (b*a) = (B*A)*t + B*u + v*a := by
    rw [← mul_assoc,hb,add_mul,mul_assoc,ha,mul_add,mul_assoc]
  have ht' : t * (p - q + (a*b - b*a)) = (P - Q + (A*B - B*A))*t := by
    rw [mul_add,mul_sub,mul_sub,ab,ba,add_mul,sub_mul,sub_mul,
      show t*p = _ from eq_sub_of_add_eq' hp,show t*q = _ from eq_sub_of_add_eq' hq]
    abel
  rw [mul_assoc,← ht',← mul_assoc,ht.1,one_mul]

/-- Differentiate t b = A t + dt on coordinate lines, where A is the
coordinate pullback. Antisymmetrization cancels both Hessians. -/
private theorem curvatureChange (hc : ContDiffOn ℝ ∞ d.c.toFun (d.V : Set X))
    (t : X → Mat r) (ht : ContDiffOn ℝ ∞ t (d.V : Set X))
    (he : ∀ᵐ x ∂μ d.V, value d.t x = t x)
    (a b : I → Coeff Ω p r 1) (h : d.compatible a b) (i j : I) :
    ∀ᵐ x ∂μ d.V, strength b i j x = (value d.t x)ᴴ *
      (∑ k, ∑ l, (Jac d i k x * Jac d j l x) • strength a k l (d.c.toFun x)) * value d.t x := by
  let A := d.pull (fun k => value (a k))
  have same (k : I) : ∀ᵐ x ∂μ d.V, t x * value (b k) x = A k x * t x + pd k t x := by
    have hd := (coeffJet d.t k).unique (smoothJet ht k) he
    filter_upwards [he,hd,h,d.group] with x hx hdx e g
    rw [← hx,← hdx,e k,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,(G.unitary _ g).2,
      one_mul,one_mul]
  have diff (k l : I) : ∀ᵐ x ∂μ d.V,
      pd k t x * value (b l) x + t x * partialAt (b l) k x =
        dPull d a k l x * t x + A l x * pd k t x + pd k (pd l t) x :=
    ((smoothJet ht k).mul (restrictJet (b l) d.subV k)).unique
      (((formJet d hc a k l).mul (smoothJet ht k)).add (smoothJet (pdSmooth ht l) k))
      (same l)
  filter_upwards [he,d.group,same i,same j,diff i j,diff j i,
    ae_restrict_mem d.V.isOpen.measurableSet] with x hx gx hi hj e f mem
  rw [pdComm ht j i mem] at f
  rw [← pullCurv d hc a i j mem,hx]
  exact frameCurv (G.unitary _ (hx ▸ gx)) hi hj e f

open GaugeBundleAtlas
open private change_smooth changeMap frames inside from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeBundleAtlas
private theorem transitionSmooth {M : Manifold} {B : Principal M G} (a b : Patch B) :
    ContDiffOn ℝ ∞ (transition a b) (domain a b) := by
  have hs (k l : Fin r) : ContDiffOn ℝ ∞ (fun x => transition a b x k l) (domain a b) :=
    ((B.smooth a.frame b.frame k l).comp (b.smooth.mono
      (show domain a b ⊆ b.D from fun _ hx => inside b hx.1)) (frames a b)).contDiffOn
  let L : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  exact L.contDiff.comp_contDiffOn (f := fun x k l => transition a b x k l)
    (contDiffOn_pi.mpr fun k => contDiffOn_pi.mpr (hs k))

private theorem represented {M : Manifold} {B : Principal M G}
    (a b : Patch B) (e : Overlap GaugeBundleAtlas.Ω p G) (he : Represents a b e)
    (u v : I → Coeff GaugeBundleAtlas.Ω p r 1) (h : e.compatible u v) (i j : I) :
    ∀ᵐ x ∂μ e.V, strength v i j x = (value e.t x)ᴴ *
      (∑ k, ∑ l, (Jac e i k x * Jac e j l x) • strength u k l (e.c.toFun x)) * value e.t x := by
  have hc : ContDiffOn ℝ ∞ e.c.toFun (e.V : Set X) :=
    ((change_smooth a b).mono he.1).congr he.2.1
  have ht := (transitionSmooth a b).mono he.1
  exact curvatureChange e hc _ ht (he.2.2.mono fun _ h' => h'.1) u v h i j

private theorem Jet.linear {f a : X → E} (h : Jet Ω i f a) (P : E →L[ℝ] E) :
    Jet Ω i (P ∘ f) (P ∘ a) := by
  refine ⟨P.continuous.comp_aestronglyMeasurable h.val,
    P.continuous.comp_aestronglyMeasurable h.der,?_⟩
  filter_upwards [h.lines] with z hz
  obtain ⟨c,hc,hd⟩ := hz
  refine ⟨P ∘ c,P.continuous.comp_continuousOn hc,?_⟩
  filter_upwards [hd] with t ht
  exact ⟨congrArg P ht.1, P.hasFDerivAt.comp_hasDerivAt _ ht.2⟩

private theorem jetLie {u : Coeff Ω p r 1} (i : I)
    (h : ∀ᵐ x ∂μ Ω, value u x ∈ G.lie) :
    ∀ᵐ x ∂μ Ω, partialAt u i x ∈ G.lie := by
  obtain ⟨N,hN⟩ := G.lie.exists_isCompl
  let P := (G.lie.projection N hN).toContinuousLinearMap
  have e := ((coeffJet u i).linear P).unique (coeffJet u i)
    (h.mono fun _ hx => Submodule.projection_apply_of_mem_left hN hx)
  filter_upwards [e] with x hx
  rw [← hx]
  exact Submodule.projection_apply_mem hN _

end Change
open NormedSpace
private theorem bracketLie
    {a b : Mat r} (ha : a ∈ G.lie) (hb : b ∈ G.lie) : a*b-b*a ∈ G.lie := by
  obtain ⟨N,hN⟩ := G.lie.exists_isCompl
  let P := (G.lie.projection N hN).toContinuousLinearMap
  let f := fun t : ℝ => exp (t • (-b)) * a * exp (t • b)
  have hf (t) : f t ∈ G.lie := by
    unfold f
    have h := (lie_iff_exp G _).mp hb t
    rw [smul_neg,negativeExp G h]
    exact conjugate_mem G h ha
  have eq : P ∘ f = f := funext fun t => Submodule.projection_apply_of_mem_left hN (hf t)
  have hd (x : Mat r) : HasDerivAt (fun t : ℝ => exp (t • x)) x 0 := by
    simpa using hasDerivAt_exp_smul_const x (0:ℝ)
  have h : HasDerivAt f (a*b-b*a) 0 := by
    have de := ((hd (-b)).mul_const a).mul (hd b)
    simp only [zero_smul,exp_zero,mul_one,one_mul,neg_mul,neg_add_eq_sub] at de
    exact de
  have k := P.hasFDerivAt.comp_hasDerivAt _ h
  rw [eq] at k
  rw [← k.unique h]
  exact Submodule.projection_apply_mem hN _

theorem strengthLie : Specs.IndexGeometry.GEO12.GaugeSpaces.strengthLie := by
  intro Ω p _ r G a h i j
  filter_upwards [h,Change.jetLie (u := a j) i (h.mono fun _ hx => hx j),
    Change.jetLie (u := a i) j (h.mono fun _ hx => hx i)] with x hx hi hj
  exact G.lie.add_mem (G.lie.sub_mem hi hj) (bracketLie (hx i) (hx j))

open private entries from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeLogModel
private theorem closedConnections (D : Fin n → Fin n → Set (Overlap Ω p G)) :
    IsClosed {a | Connections D a} := by
  apply isSeqClosed_iff_isClosed.mp
  intro f g hf hlim
  let U := sobolevUnderlyingCLM (𝕜 := ℂ) Ω 1 p
  let Y := Fin n → I → Coeff Ω p r 1
  let B := fun (v : Y) (q : Fin n × I × Fin r × Fin r) =>
    U (v q.1 q.2.1 q.2.2.1 q.2.2.2)
  have hc (q) : Continuous fun v : Y => B v q := by
    unfold B
    fun_prop
  obtain ⟨σ,_,hs⟩ := entries (fun k => B (f k)) (B g)
    (fun q => ((hc q).tendsto _).comp hlim) Finset.univ
  have hm : ∀ᵐ x ∂volume.restrict (Ω : Set X), ∀ i j,
      Tendsto (fun k => value (f (σ k) i j) x) atTop (𝓝 (value (g i j) x)) := by
    filter_upwards [ae_all_iff.mpr fun q => hs q (Finset.mem_univ _)] with x hx
    intro i j
    have ht : Tendsto (fun k u v => B (f (σ k)) (i,j,u,v) x) atTop
        (𝓝 (fun u v => B g (i,j,u,v) x)) :=
      tendsto_pi_nhds.mpr fun u => tendsto_pi_nhds.mpr fun v => hx (i,j,u,v)
    exact (show Continuous (Matrix.of : Field r ℂ → Mat r) from
      continuous_id.matrixOf).continuousAt.tendsto.comp ht
  constructor
  · intro i
    filter_upwards [hm,ae_all_iff.mpr fun k => (hf (σ k)).1 i] with x hx hk
    exact fun j => G.lie.closed_of_finiteDimensional.mem_of_tendsto (hx i j)
      (.of_forall fun k => hk k j)
  intro i j d hd
  filter_upwards [d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU hm),
    ae_restrict_of_ae_restrict_of_subset d.subV hm,
    ae_all_iff.mpr fun k => (hf (σ k)).2 i j d hd] with x hx hy he
  intro l
  have hc' : Tendsto (fun k => d.pull (fun s => value (f (σ k) i s)) l x)
      atTop (𝓝 (d.pull (fun s => value (g i s)) l x)) :=
    tendsto_finsetSum _ fun s _ => tendsto_const_nhds.smul (hx i s)
  exact tendsto_nhds_unique_of_eventuallyEq (hy j l)
    (((tendsto_const_nhds.mul hc').mul tendsto_const_nhds).add tendsto_const_nhds)
    (.of_forall fun k => he k l)

private theorem valueAffine (a b c : Coeff Ω p r 1) (s : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ω : Set X), value (s • (a-b) + c) x =
      s • (value a x - value b x) + value c x := by
  let U := (sobolevUnderlyingCLM (𝕜 := ℂ) Ω 1 p).restrictScalars ℝ
  have h (i j : Fin r) : ∀ᵐ x ∂volume.restrict (Ω : Set X),
      U (s • (a i j - b i j) + c i j) x =
        s • (U (a i j) x - U (b i j) x) + U (c i j) x := by
    rw [map_add,map_smul,map_sub]
    filter_upwards [Lp.coeFn_add (s • (U (a i j) - U (b i j))) (U (c i j)),
      Lp.coeFn_smul s (U (a i j) - U (b i j)),Lp.coeFn_sub (U (a i j)) (U (b i j))]
      with x hx hy hz
    rw [hx,Pi.add_apply,hy,Pi.smul_apply,hz]
    rfl
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with x hx
  exact Matrix.ext hx

private theorem affineConnections (D : Fin n → Fin n → Set (Overlap Ω p G))
    (a b c : Fin n → I → Coeff Ω p r 1) (s : ℝ)
    (ha : Connections D a) (hb : Connections D b) (hc : Connections D c) :
    Connections D (s • (a - b) + c) := by
  let f := s • (a - b) + c
  have h (i) : ∀ᵐ x ∂volume.restrict (Ω : Set X), ∀ j,
      value (f i j) x = s • (value (a i j) x - value (b i j) x) + value (c i j) x :=
    ae_all_iff.mpr fun j => valueAffine _ _ _ _
  constructor
  · intro i
    filter_upwards [h i,ha.1 i,hb.1 i,hc.1 i] with x hx ea eb ec
    intro j
    change value (f i j) x ∈ G.lie
    rw [hx]
    exact G.lie.add_mem (G.lie.smul_mem _ (G.lie.sub_mem (ea j) (eb j))) (ec j)
  intro i j d hd
  filter_upwards [d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU (h i)),
    ae_restrict_of_ae_restrict_of_subset d.subV (h j),ha.2 i j d hd,hb.2 i j d hd,hc.2 i j d hd]
    with x hx hy ea eb ec
  intro k
  let P := fun (u : Fin n → I → Coeff Ω p r 1) => d.pull (fun l => value (u i l)) k x
  have ep : P f = s • (P a - P b) + P c := by
    unfold P Overlap.pull
    rw [← Finset.sum_sub_distrib,Finset.smul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by dsimp only; rw [hx,smul_add,smul_comm,smul_sub]
  change value (f j k) x = _ * P f * _ + _
  rw [hy,ep,ea,eb,ec,add_sub_add_right_eq_sub,mul_add,add_mul,mul_smul_comm,
    smul_mul_assoc,mul_sub,sub_mul,add_assoc]

theorem connectionModel : Specs.IndexGeometry.GEO12.GaugeSpaces.connectionModel := by
  intro Ω p _ r n G D
  exact ⟨closedConnections D,affineConnections D⟩

theorem ballInclusion : Specs.IndexGeometry.GEO12.GaugeSpaces.ballInclusion := by
  intro c R hR p _ _ hp h4
  obtain ⟨e,he⟩ := GaugeBallGeometry.ballGeometry c R hR
  exact twiceInclusion e _ he p hp h4

private theorem familyUnary {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun v : Fin n → E => fun i => f (v i)) :=
  contDiff_pi.mpr fun i => h.comp (contDiff_apply ℝ (fun _ : Fin n => E) i)

private theorem familyBinary {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E × F → H} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun v : (Fin n → E) × (Fin n → F) => fun i => f (v.1 i,v.2 i)) :=
  contDiff_pi.mpr fun i => h.comp
    (((contDiff_apply ℝ (fun _ : Fin n => E) i).comp contDiff_fst).prodMk
      ((contDiff_apply ℝ (fun _ : Fin n => F) i).comp contDiff_snd))

private theorem intertwineInverse {a b t : Mat r} (ht : Unitary t) (h : a*t = t*b) :
    aᴴ*t = t*bᴴ := by
  have hh := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul] at hh
  calc
    _ = t * (tᴴ * aᴴ) * t := by rw [← mul_assoc, ht.2, one_mul]
    _ = _ := by rw [hh,mul_assoc,mul_assoc,ht.1,mul_one]

private theorem familyAction
    (e : GraphPieces.Ambient 3 ≃ₗᵢ[ℝ] X) (hΩ :
      P102.Sobolev.Geometry.IsLipschitzOpen (Extension.geometricOpen e Ω : Set (GraphPieces.Ambient 3)))
    (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (h4 : q < 4)
    (D : Fin n → Fin n → Set (Overlap Ω q G)) : SmoothAction D := by
  obtain ⟨o,M,J,T,hm,hj,ht,h1,hM,hJ,hT,go,to1,mo,assoc,law⟩ :=
    localGroupAction e Ω hΩ q hq h4 r G
  let V := Fin n → Coeff Ω q r 2
  let A := Fin n → I → Coeff Ω q r 1
  let m := fun z : V × V => fun i => M (z.1 i, z.2 i)
  let j := fun v : V => fun i => J (v i)
  let t := fun z : A × V => fun i => T (z.1 i, z.2 i)
  refine ⟨fun _ => o,m,j,t,familyBinary hm,familyUnary hj,familyBinary ht,
    fun _ => h1,fun _ _ _ => hM _ _,fun _ _ => hJ _,fun _ _ _ => hT _ _,
    ⟨fun _ => go,?_⟩,fun a => funext fun i => to1 (a i),
    fun g => ⟨funext fun i => (mo (g i)).1,funext fun i => (mo (g i)).2⟩,
    fun g h k => funext fun i => assoc (g i) (h i) (k i),?_⟩
  · intro i k d _
    filter_upwards [d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU h1),
      ae_restrict_of_ae_restrict_of_subset d.subV h1] with x hx hy
    rw [hx,hy,one_mul,mul_one]
  intro g hg
  have H (i) := law (g i) (hg.1 i)
  refine ⟨⟨fun i => (H i).1,?_⟩,funext fun i => (H i).2.1,
    funext fun i => (H i).2.2.1,?_,?_⟩
  · intro i k d hd
    filter_upwards [d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU (hJ (g i))),
      ae_restrict_of_ae_restrict_of_subset d.subV (hJ (g k)),hg.2 i k d hd,d.group]
      with x hx hy hz hw
    unfold j
    rw [hx,hy]
    exact intertwineInverse (G.unitary _ hw) hz
  · intro a ha
    refine ⟨fun i => (H i).2.2.2.1 (a i) (ha.1 i),?_⟩
    intro i k d hd
    exact Support.GaugeOverlapAction.overlapAction d _ _ _ _ _ _
      (hg.1 i) (hg.1 k) (hg.2 i k d hd) (ha.2 i k d hd) (hT _ _) (hT _ _)
  · intro h hh
    have K (i) := (H i).2.2.2.2 (h i) (hh.1 i)
    refine ⟨⟨fun i => (K i).1,?_⟩,fun a => funext fun i => (K i).2 (a i)⟩
    intro i k d hd
    filter_upwards [d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU (hM (g i) (h i))),
      ae_restrict_of_ae_restrict_of_subset d.subV (hM (g k) (h k)),hg.2 i k d hd,hh.2 i k d hd]
      with x hx hy hz hw
    unfold m
    rw [hx,hy,mul_assoc,hw,← mul_assoc,hz,mul_assoc]

private theorem allNear {V : Type} [TopologicalSpace V] {x : V} {P : V → Prop}
    (h : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ v in 𝓝 (fun _ : Fin n => x), ∀ i, P (v i) :=
  eventually_all.mpr fun i => ((continuous_apply i).tendsto _).eventually h

open NormedSpace
/-- Finitely many patches suffice for a uniform neighborhood, even
when infinitely many pieces describe the double intersections. -/
private theorem chartProduct (D : Fin n → Fin n → Set (Overlap Ω p G))
    (small : ∀ U ∈ 𝓝 (0 : Mat r), ∀ᶠ v in 𝓝 (0 : Coeff Ω p r 2),
      ∀ᵐ x ∂volume.restrict (Ω : Set X), value v x ∈ U)
    (E : OpenPartialHomeomorph (Coeff Ω p r 2) (Coeff Ω p r 2))
    (h0 : 0 ∈ E.source)
    (ho : ∀ᵐ x ∂volume.restrict (Ω : Set X), value (E 0) x = 1)
    (he : ContDiff ℝ ∞ E)
    (hl : ∀ᶠ y in 𝓝 (E 0), ContDiffAt ℝ ∞ E.symm y)
    (hv : ∀ v, ∀ᵐ x ∂volume.restrict (Ω : Set X), value (E v) x = exp (value v x))
    (hc : ∀ᶠ v in 𝓝 (0 : Coeff Ω p r 2), GaugeMap G (E v) ↔
      ∀ᵐ x ∂volume.restrict (Ω : Set X), value v x ∈ G.lie) : SmoothChart D := by
  obtain ⟨S,hs,hm⟩ := GaugeLogModel.logSpace G D
  obtain ⟨H,hh,hg⟩ := GaugeLogModel.groupSpace G D
  obtain ⟨U,hu,hU⟩ := GaugeLogModel.expCriterion G
  let V := Fin n → Coeff Ω p r 2
  let F : V → V := fun v i => E (v i)
  let L : V → V := fun g i => E.symm (g i)
  have hL : ∀ᶠ g in 𝓝 (F 0), ContDiffAt ℝ ∞ L g := by
    filter_upwards [allNear (n := n) hl] with g hg'
    exact contDiffAt_pi.mpr fun i =>
      (hg' i).comp g (contDiff_apply ℝ (fun _ : Fin n => Coeff Ω p r 2) i).contDiffAt
  have hc' : ∀ᶠ v in 𝓝 (0 : V), L (F v) = v ∧ (Gauges D (F v) ↔ v ∈ S) := by
    filter_upwards [allNear (n := n) (E.open_source.eventually_mem h0),
      allNear (n := n) hc,allNear (n := n) (small U hu)] with v hsrc hcrit hsmall
    refine ⟨funext fun i => E.left_inv (hsrc i),?_⟩
    rw [hm]
    exact and_congr (forall_congr' hcrit)
      (forall_congr' fun i => forall_congr' fun j => forall_congr' fun d =>
        forall_congr' fun _ => by
          unfold Overlap.intertwines
          apply eventually_congr
          filter_upwards [d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU (hv (v i))),
            ae_restrict_of_ae_restrict_of_subset d.subV (hv (v j)),
            d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU (hsmall i)),
            ae_restrict_of_ae_restrict_of_subset d.subV (hsmall j),d.group] with x a b c e t
          change value (E (v i)) (d.c.toFun x) * _ = _ * value (E (v j)) x ↔ _
          rw [a,b]
          exact hU _ t _ c _ e)
  have hF : ∀ᶠ g in 𝓝 (F 0), F (L g) = g := by
    filter_upwards [allNear (n := n) (E.open_target.eventually_mem (E.map_source h0))] with g h
    exact funext fun i => E.right_inv (h i)
  have ht : Tendsto L (𝓝 (F 0)) (𝓝 (0 : V)) := by
    have h := hL.self_of_nhds.continuousAt.tendsto
    rwa [hc'.self_of_nhds.1] at h
  refine ⟨?_,S,F,L,hs,hm,familyUnary he,hL,fun _ => ho,fun _ _ => hv _,hc',?_⟩
  · have eq : H = {g | Gauges D g} := Set.ext hg
    exact eq ▸ hh
  filter_upwards [hF,ht.eventually hc'] with g h k
  refine ⟨h,?_⟩
  exact k.2.symm.trans (by rw [h])

theorem ballModel : Specs.IndexGeometry.GEO12.GaugeSpaces.ballModel := by
  intro c R hR q _ hq h4 r n G Ω D
  obtain ⟨e,hΩ⟩ := GaugeBallGeometry.ballGeometry c R hR
  refine ⟨familyAction e hΩ q hq h4 D,?_,?_⟩
  · obtain ⟨E,h0,ho,he,hl,hv,hc⟩ := exponentialChart e Ω hΩ q hq h4 r G
    obtain ⟨L,_,hL⟩ := gaugeEmbedding e Ω hΩ q hq h4
    exact chartProduct D (fun U hu => smallValue L (fun u => (hL u).1) (· ∈ U) hu)
      E h0 ho he hl hv hc
  · obtain ⟨F,hF,hv⟩ := smoothCurvature e Ω hΩ q hq.le h4 r
    exact ⟨_,familyUnary hF,fun a k => hv (a k)⟩

open private scalar from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeBundleAtlas
private theorem smoothSecond (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (V : Opens X) {U : Opens X} {K : Set X} (hk : IsCompact K)
    (hV : (V : Set X) ⊆ K) (hU : K ⊆ U) (f : X → ℂ)
    (hf : ContDiffOn ℝ ∞ f (U : Set X)) :
    ∃ u : P102.U4.Sobolev ℂ V 2 p, sobolevUnderlying u =ᵐ[volume.restrict (V : Set X)] f := by
  have hp (l : List I) : ContDiffOn ℝ ∞ (partialWord f l) (U : Set X) := by
    induction l with
    | nil => exact hf
    | cons i l ih => exact (ih.fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const
  have rep (g : X → ℂ) (hg : ContDiffOn ℝ ∞ g (U : Set X)) :
      ∃ w : DomainLp ℂ V p, regularDistribution V w = regularDistribution V g ∧
        ⇑w =ᵐ[volume.restrict (V : Set X)] g := by
    obtain ⟨u,hu⟩ := scalar p V U.isOpen hk hV hU g hg
    have e : sobolevUnderlying u =ᵐ[volume.restrict (V : Set X)] g := hu.mono fun _ hx => hx.1
    exact ⟨_,(regular_injectivity 4 ℂ V _ _ (domainLp_locallyIntegrable V p _)
      ((hg.continuousOn.mono (hV.trans hU)).locallyIntegrableOn V.isOpen.measurableSet)).mpr e,e⟩
  obtain ⟨w,hw,ew⟩ := rep f hf
  have h : HasSobolevDerivatives V 2 p w := by
    intro α _
    obtain ⟨u,hu,_⟩ := rep (multiPartial f α) (hp (α.sort (· ≤ ·)))
    refine ⟨u,?_⟩
    rw [hw,hu,derivative_classicalCompatibility _ _ V α f
      ((hf.mono (hV.trans hU)).of_le (by simp))]
  obtain ⟨u,hu⟩ := (Set.ext_iff.mp (sobolev_range V 2 p) w).mpr h
  exact ⟨u,by rw [hu]; exact ew⟩

theorem contraction : Specs.IndexGeometry.GEO12.GaugeSpaces.contraction := by
  intro r c R hR q _ hp h4 j k U hU ν hν V
  obtain ⟨e,he⟩ := GaugeBallGeometry.ballGeometry c R hR
  obtain ⟨B,hB⟩ := gaugeMultiplication e V he q hp h4
  choose w hw using fun i => smoothSecond q V (isCompact_closedBall c R)
    Metric.ball_subset_closedBall hU (ν i) (hν i)
  let A := I → Coeff V q r 1
  let W := P102.U4.Sobolev ℂ V 1 q
  let pr : (Fin r → W) →L[ℂ] W := ContinuousLinearMap.proj k
  let pc : Field r W →L[ℂ] (Fin r → W) := ContinuousLinearMap.proj j
  let pi : I → A →L[ℂ] Field r W := fun i => ContinuousLinearMap.proj i
  let proj : I → A →L[ℂ] W := fun i => pr.comp (pc.comp (pi i))
  let F := fun i => (B (w i)).comp (proj i)
  refine ⟨(∑ i, F i).restrictScalars ℝ,fun a => ?_⟩
  let L := sobolevUnderlyingCLM (𝕜 := ℂ) V 1 q
  change ∀ᵐ x ∂_, L ((∑ i, F i) a) x = _
  rw [sum_apply,map_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => L (F i a)),
    ae_all_iff.mpr hw,ae_all_iff.mpr fun i => hB (w i) (a i j k)] with x hx hy hz
  exact hx.trans (Finset.sum_congr rfl fun i _ => (hz i).trans (congrArg (· * _) (hy i)))

namespace Background
open GaugeBundleAtlas
open private inside region_sub frames change_smooth changeMap dom_open scalar from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeBundleAtlas
variable {M : Manifold} {B : Principal M G} (A : M → Form M r 1)
local notation "𝓧" => (modelWithCornersSelf ℝ X)

private def partIn (a : Patch B) (k : I) (x : X) :=
  part (A a.frame) (a.param x) (mfderiv 𝓧 M.model a.param x (coordinateVector 4 k))

private theorem smoothPart (a : Patch B) (ha : PrincipalConnection B A) (k : I)
    (u v : Fin r) : ContDiffOn ℝ ∞ (fun x => partIn A a k x u v) a.D := by
  let w := coordinateVector 4 k
  let Y : Geometry.TangentField M :=
    fun y => mfderiv 𝓧 M.model a.param (a.coord y) w
  let Q : M → TangentBundle 𝓧 X := fun y => ⟨a.coord y,w⟩
  have hv : VectorFieldOn M a.W Y := by
    have hp := a.inverse.prodMk_space (contMDiffOn_const (c := w))
    have hQ : ContMDiffOn M.model (𝓧).tangent ∞ Q a.W :=
      (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓧)).comp_contMDiffOn hp
    have h : ContMDiffOn M.model M.model.tangent ∞
        (tangentMap 𝓧 M.model a.param ∘ Q) a.W := by
      intro y hy
      have hd := a.smooth.contMDiffAt (a.openD.mem_nhds (a.backward hy))
      have H := hd.contMDiffAt_tangentMap (X := Q y) (m := ∞) (by simp)
      exact H.comp_contMDiffWithinAt y (hQ y hy)
    apply h.congr
    intro y hy
    apply Bundle.TotalSpace.ext (a.right hy).symm
    rfl
  have hm := ((ha.1 a.frame).1 a.W a.openW a.sub (fun _ => Y) (fun _ => hv) u v)
  apply (hm.comp a.smooth a.forward).contDiffOn.congr
  intro x hx
  have e : Y (a.param x) = mfderiv 𝓧 M.model a.param x w := by
    exact congrArg (fun t => (mfderiv 𝓧 M.model a.param t w : Tangent M (a.param x))) (a.left hx)
  simp only [partIn,part,Function.comp_apply,e,w]


private def oneForm (a : Form M r 1) (y : M) : Tangent M y →ₗ[ℝ] Mat r :=
  (a y).toMultilinearMap.toLinearMap 0 0

private theorem oneForm_apply (a : Form M r 1) (y : M) (v : Tangent M y) :
    oneForm a y v = part a y v := by
  change a y (Function.update (0 : Fin 1 → Tangent M y) 0 v) = _
  unfold part
  congr 1
  funext i
  fin_cases i
  simp

private theorem expand (a : Patch B) (x w : X) :
    (∑ k : I, w k • partIn A a k x) =
      part (A a.frame) (a.param x) (mfderiv 𝓧 M.model a.param x w) := by
  let L := (oneForm (A a.frame) (a.param x)).comp
    ((mfderiv 𝓧 M.model a.param x).toLinearMap.comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearMap)
  have h (u : X) : L u = part (A a.frame) (a.param x) (mfderiv 𝓧 M.model a.param x u) :=
    oneForm_apply _ _ _
  have e := congrArg L ((EuclideanSpace.basisFun I ℝ).sum_repr w)
  rw [map_sum] at e
  simp only [map_smul,EuclideanSpace.basisFun_repr] at e
  simp only [h] at e
  exact e

private theorem pullPart (a b : Patch B) (d : Overlap GaugeBundleAtlas.Ω p G)
    (hd : Represents a b d) {x : X} (hx : x ∈ d.V) (i : I) :
    d.pull (partIn A a) i x =
      part (A a.frame) (b.param x) (mfderiv 𝓧 M.model b.param x (coordinateVector 4 i)) := by
  have he : a.param ∘ d.c.toFun =ᶠ[𝓝 x] b.param := by
    filter_upwards [d.V.isOpen.mem_nhds hx] with y hy
    rw [Function.comp_apply,hd.2.1 hy]
    exact a.right (region_sub a (hd.1 hy).2)
  have hc : ContDiffOn ℝ ∞ d.c.toFun (d.V : Set X) :=
    ((change_smooth a b).mono hd.1).congr hd.2.1
  have hy := inside a (d.subU (d.c.mapsTo hx))
  have hc' := (hc.contDiffAt (d.V.isOpen.mem_nhds hx)).contMDiffAt.mdifferentiableAt (by simp)
  have eq := he.mfderiv_eq (I := 𝓧) (I' := M.model)
  rw [mfderiv_comp x ((a.smooth.contMDiffAt (a.openD.mem_nhds hy)).mdifferentiableAt
    (by simp)) hc',mfderiv_eq_fderiv] at eq
  rw [Overlap.pull,expand]
  have e : a.param (d.c.toFun x) = b.param x := he.eq_of_nhds
  have hv := DFunLike.congr_fun eq (coordinateVector 4 i)
  let v := mfderiv 𝓧 M.model b.param x (coordinateVector 4 i)
  change part (A a.frame) _ (_ : Tangent M (a.param (d.c.toFun x))) = _
  exact (congrArg (part (A a.frame) (a.param (d.c.toFun x))) hv).trans
    (congrArg (fun y => part (A a.frame) y v) e)

private theorem diffTransition (a b : Patch B) {x : X} (hx : x ∈ domain a b) (i : I)
    (j k : Fin r) :
    fderiv ℝ (fun y => transition a b y j k) x (coordinateVector 4 i) =
      diff (B.t a.frame b.frame) (b.param x)
        (mfderiv 𝓧 M.model b.param x (coordinateVector 4 i)) j k := by
  have hh := ((B.smooth a.frame b.frame j k).contMDiffAt
    (((B.opened _).inter (B.opened _)).mem_nhds (frames a b hx))).mdifferentiableAt (by simp)
  have h := (b.smooth.contMDiffAt (b.openD.mem_nhds (inside b hx.1))).mdifferentiableAt (by simp)
  have H := mfderiv_comp x hh h
  rw [mfderiv_eq_fderiv] at H
  exact DFunLike.congr_fun H (coordinateVector 4 i)

private theorem inModel (P : Presentation B p) (ha : PrincipalConnection B A) :
    ∃ a : Fin P.n → I → Coeff GaugeBundleAtlas.Ω p r 1,
      Connections P.pieces a ∧ ∀ i j, ∀ᵐ x ∂volume.restrict (GaugeBundleAtlas.Ω : Set X),
        value (a i j) x = partIn A (P.patch i) j x := by
  choose a ea using fun (i : Fin P.n) (j : I) (u v : Fin r) =>
    scalar p GaugeBundleAtlas.Ω (P.patch i).openD (isCompact_closedBall 0 1)
      Metric.ball_subset_closedBall (P.patch i).large _ (smoothPart A (P.patch i) ha j u v)
  have e (i) : ∀ᵐ x ∂volume.restrict (GaugeBundleAtlas.Ω : Set X), ∀ j,
      value (a i j) x = partIn A (P.patch i) j x := by
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun u =>
      ae_all_iff.mpr (ea i j u)] with x h
    exact fun j => Matrix.ext fun u v => (h j u v).1
  refine ⟨a,⟨?_,?_⟩,fun i j => (e i).mono fun _ h => h j⟩
  · intro i
    filter_upwards [e i,ae_restrict_mem GaugeBundleAtlas.Ω.isOpen.measurableSet] with x he hx
    intro j
    rw [he]
    exact (ha.1 _).2 _ ((P.patch i).sub ((P.patch i).forward (inside _ hx))) _
  intro i j d hd
  have h := P.valid i j d hd
  filter_upwards [d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU (e i)),
    ae_restrict_of_ae_restrict_of_subset d.subV (e j),h.2.2,ae_restrict_mem d.V.isOpen.measurableSet]
    with x hi hj ht hx
  intro l
  have hp : d.pull (fun k => value (a i k)) l x =
      d.pull (partIn A (P.patch i)) l x :=
    Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (hi k)
  have he : partialAt d.t l x =
      diff (B.t (P.patch i).frame (P.patch j).frame) ((P.patch j).param x)
        (mfderiv 𝓧 M.model (P.patch j).param x (coordinateVector 4 l)) :=
    Matrix.ext fun u v => (ht.2 l u v).trans (diffTransition _ _ (h.1 hx) _ _ _)
  rw [hj,hp,pullPart A _ _ d h hx l,ht.1,he]
  exact ha.2 _ _ _ (frames _ _ (h.1 hx)) _
end Background

open GaugeBundleAtlas in
/-- In a bundle presentation the continuous representatives intertwine
the original transitions pointwise on the entire double intersection. -/
theorem Gauges.continuousRepresentatives {M : Manifold} {B : Principal M G}
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (P : Presentation B q)
    {g : Fin P.n → Coeff GaugeBundleAtlas.Ω q r 2} (hg : Gauges P.pieces g)
    (hq : 2 < q) (h4 : q < 4) :
    ∃ F : Fin P.n → X → Mat r,
      (∀ i, ContinuousOn (F i) (closure (GaugeBundleAtlas.Ω : Set X)) ∧
        Set.MapsTo (F i) (closure (GaugeBundleAtlas.Ω : Set X)) G.carrier ∧
        value (g i) =ᵐ[volume.restrict (GaugeBundleAtlas.Ω : Set X)] F i) ∧
      ∀ i j, ∀ x ∈ domain (P.patch i) (P.patch j),
        F i ((P.patch i).coord ((P.patch j).param x)) * transition (P.patch i) (P.patch j) x =
          transition (P.patch i) (P.patch j) x * F j x := by
  obtain ⟨e,he⟩ := GaugeBallGeometry.ballGeometry 0 1 one_pos
  choose F hc hm hr using fun i => (hg.1 i).continuousRepresentative e he hq h4
  refine ⟨F,fun i => ⟨hc i,hm i,hr i⟩,?_⟩
  intro i j x hx
  obtain ⟨d,hd,mem⟩ := P.covers i j x hx
  have valid := P.valid i j d hd
  let t := transition (P.patch i) (P.patch j)
  have ht : ContinuousOn t (d.V : Set X) :=
    ((Change.transitionSmooth (P.patch i) (P.patch j)).mono valid.1).continuousOn
  have hi : ContinuousOn (F i ∘ d.c.toFun) (d.V : Set X) :=
    (hc i).comp d.c.lipschitz.continuousOn
      (fun _ hy => subset_closure (d.subU (d.c.mapsTo hy)))
  have hj : ContinuousOn (F j) (d.V : Set X) :=
    (hc j).mono (fun _ hy => subset_closure (d.subV hy))
  have heq : (fun y => F i (d.c.toFun y) * t y) =ᵐ[volume.restrict (d.V : Set X)]
      (fun y => t y * F j y) := by
    filter_upwards [d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU (hr i)),
      ae_restrict_of_ae_restrict_of_subset d.subV (hr j), valid.2.2, hg.2 i j d hd]
      with y ei ej et eq
    rw [ei,ej,et.1] at eq
    exact eq
  have eq : F i (d.c.toFun x) * t x = t x * F j x :=
    Measure.eqOn_open_of_ae_eq heq d.V.isOpen (hi.mul ht) (ht.mul hj) mem
  rw [valid.2.1 mem] at eq
  exact eq

theorem bundleModel : Specs.IndexGeometry.GEO12.GaugeSpaces.bundleModel := by
  intro M closed four r G B q _ hq h4 Ω
  obtain ⟨P⟩ := GaugeBundleAtlas.exists_presentation closed four B q hq h4
  refine ⟨P.n,fun i => (P.patch i).frame,fun i => (P.patch i).param,fun i => (P.patch i).coord,
    P.pieces,?_,P.opened,P.cover,?_,?_,?_,ballModel 0 1 one_pos q hq h4 r P.n G P.pieces⟩
  · intro i
    let a := P.patch i
    exact ⟨a.D,a.W,a.openD,a.openW,a.large,a.sub,a.forward,a.backward,a.left,a.right,a.smooth,a.inverse⟩
  · intro i j
    refine ⟨P.countable i j,fun x => ⟨P.covers i j x,?_⟩,fun d hd => (P.valid i j d hd).2⟩
    rintro ⟨d,hd,hx⟩
    exact (P.valid i j d hd).1 hx
  · exact fun A ha => Background.inModel A P ha
  · intro a ha i j d hd u v
    exact Change.represented _ _ _ (P.valid i j d hd) _ _ (ha.2 i j d hd) u v
end IndexGeometry.GEO12.GaugeSpaces
