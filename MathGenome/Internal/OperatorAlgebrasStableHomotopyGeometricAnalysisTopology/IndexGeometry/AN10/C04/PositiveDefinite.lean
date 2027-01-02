import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C04.PositiveDefinite
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C04.GroupCstar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C03.Gns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.PositiveKernel
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.C04.PositiveDefinite
open MeasureTheory Haar.Spec GroupCstar PositiveKernel.Spec C03.States.Spec
open scoped ComplexOrder ComplexConjugate InnerProductSpace
open private orbitInt from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.IntegrateUnitary
universe u v w
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

theorem cyclicRealization : Spec.cyclicRealization.{u,v,w} :=
  ⟨PositiveKernel.realization, PositiveKernel.coefficient, PositiveKernel.uniqueness⟩

variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ)

variable {m : ScalarLp μ 1 →L[ℂ] ScalarLp μ 1 →L[ℂ] ScalarLp μ 1}
    {j : ScalarLp μ 1 →ₗᵢ⋆[ℂ] ScalarLp μ 1} (L : Laws μ m j)

include hμ in
private lemma testZero {b c : G → ℂ} (hb : Continuous b) (hc : Continuous c)
    (g : G → ℝ) (hg : Continuous g) (hk : HasCompactSupport g)
    (he : ∀ f : Cc G, (∫ s, f s * b s ∂μ) = ∫ s, f s * c s ∂μ) :
    (∫ s, g s * ‖b s - c s‖ ^ 2 ∂μ) = 0 := by
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  let d := fun s => b s - c s
  have hd : Continuous d := hb.sub hc
  let r := fun s => g s * ‖d s‖ ^ 2
  let k : G → ℂ := fun s => ↑(g s)
  have hk' : HasCompactSupport k := hk.comp_left (g := Complex.ofReal) (by simp)
  let f := fun s => k s * conj (d s)
  have cf : Continuous f := (Complex.continuous_ofReal.comp hg).mul hd.star
  have kf : HasCompactSupport f := hk'.mul_right (f' := fun s => conj (d s))
  have e : (∫ s, f s * b s ∂μ) = ∫ s, f s * c s ∂μ := he ⟨⟨f,cf⟩,kf⟩
  have hi {a : G → ℂ} (ha : Continuous a) : Integrable (fun s => f s * a s) μ :=
    (cf.mul ha).integrable_of_hasCompactSupport (kf.mul_right (f' := a))
  have hz : (∫ s, (↑(r s) : ℂ) ∂μ) = 0 := by
    refine Eq.trans ?_ (sub_eq_zero.mpr e)
    rw [← integral_sub (hi hb) (hi hc)]
    apply integral_congr_ae
    filter_upwards with s
    rw [← mul_sub]
    change (↑(g s * ‖d s‖ ^ 2) : ℂ) = k s * conj (d s) * d s
    rw [mul_assoc, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at hz
  exact hz

open private openPos from MathGenome.Internal.RealAnalysis.D11.Ch21.HaarPositiveOpen
include hμ L in
private lemma separates {b c : G → ℂ} (hb : Continuous b) (hc : Continuous c)
    (he : ∀ f : ScalarLp μ 1, (∫ s, f s * b s ∂μ) = ∫ s, f s * c s ∂μ) : b = c := by
  have ht (f : Cc G) : (∫ s, f s * b s ∂μ) = ∫ s, f s * c s ∂μ := by
    have eq (a : G → ℂ) : (∫ s, L.i f s * a s ∂μ) = ∫ s, f s * a s ∂μ := by
      apply integral_congr_ae
      filter_upwards [L.rep f] with s hs
      rw [hs]
    have e := he (L.i f)
    rw [eq, eq] at e
    exact e
  funext x
  by_contra h
  obtain ⟨g,hg,hk,_,hp⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_singleton (x := x)) isOpen_univ (Set.subset_univ _)
  change HasCompactSupport g at hk
  let d := fun s => b s - c s
  have hd : Continuous d := hb.sub hc
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  let := openPos μ (.inl hμ)
  let r := fun s => g s * ‖d s‖ ^ 2
  have cr : Continuous r := g.continuous.mul (hd.norm.pow 2)
  have kr : HasCompactSupport r := hk.mul_right (f' := fun s => ‖d s‖ ^ 2)
  have rx : r x ≠ 0 := by simp [r, hg (Set.mem_singleton x), d, sub_eq_zero, h]
  have pos := integral_pos_of_integrable_nonneg_nonzero cr
    (cr.integrable_of_hasCompactSupport (μ := μ) kr)
    (fun s => mul_nonneg (hp s).1 (sq_nonneg _)) rx
  exact pos.ne' (testZero μ hμ hb hc g g.continuous hk ht)

variable {B : Type v} [NonUnitalCStarAlgebra B] (i : Inclusion μ m j B)
    (hn : ∀ f, ‖i.emb f‖ = full μ f)

include hμ in
private lemma formula {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : Representation G H) (x : H)
    (f : ScalarLp μ 1) (T : H →L[ℂ] H) (ht : Evaluates μ U.val f T) :
    ⟪x, T x⟫_ℂ = ∫ s, f s * ⟪x, U.val s x⟫_ℂ ∂μ := by
  rw [ht x]
  have h := (innerSL ℂ x).integral_comp_comm (orbitInt μ hμ U.val U.property f x)
  simpa only [innerSL_apply_apply, inner_smul_right] using h.symm

include hμ L hn in
private lemma recover (ω : B →L[ℂ] ℂ) (hω : IsPositiveFunctional B ω) :
    ∃ b : G → ℂ, PositiveType b ∧ b 1 = ↑‖ω‖ ∧
      ∀ f, ω (i.emb f) = ∫ s, f s * b s ∂μ := by
  obtain ⟨H, _, _, _, π, x, nd, _, hv, hx, _⟩ := C03.Gns.existence B ω hω
  obtain ⟨e, he⟩ := (GroupCstar.universal μ hμ (H := H)).2 m j L B i hn
  obtain ⟨U, hu⟩ := e.surjective ⟨π, nd⟩
  refine ⟨_, PositiveKernel.coefficient U.val x U.property, ?_, fun f => ?_⟩
  · rw [map_one]
    change ⟪x, x⟫_ℂ = _
    rw [inner_self_eq_norm_sq_to_K, ← hx, Complex.ofReal_pow]
    rfl
  · rw [hv]
    have ht := he U f
    rw [hu] at ht
    exact formula μ hμ U x f _ ht

include hμ L hn in
private lemma build (b : G → ℂ) (hb : PositiveType b) (h1 : b 1 = 1) :
    ∃ ω : B →L[ℂ] ℂ, IsState B ω ∧
      ∀ f, ω (i.emb f) = ∫ s, f s * b s ∂μ := by
  obtain ⟨H, _, _, _, V, x, hc, _, hv⟩ := (PositiveKernel.realization b).mp hb
  let U : Representation G H := ⟨V, hc⟩
  obtain ⟨e, he⟩ := (GroupCstar.universal μ hμ (H := H)).2 m j L B i hn
  let π := (e U).val
  let P : B →L[ℂ] (H →L[ℂ] H) :=
    LinearMap.mkContinuous (⟨⟨π, map_add π⟩, fun r a => map_smul π r a⟩ : B →ₗ[ℂ] (H →L[ℂ] H))
      1 (fun a => by rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le π a)
  let ω := (innerSL ℂ x).comp ((ContinuousLinearMap.apply ℂ H x).comp P)
  have hp : IsPositiveFunctional B ω := by
    intro a
    change 0 ≤ ⟪x, π (star a * a) x⟫_ℂ
    rw [map_mul, map_star]
    change 0 ≤ ⟪x, (π a).adjoint (π a x)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    exact pow_nonneg (Complex.zero_le_real.mpr (norm_nonneg (π a x))) _
  have hform (f : ScalarLp μ 1) : ω (i.emb f) = ∫ s, f s * b s ∂μ := by
    simp only [hv]
    exact formula μ hμ U x f (π (i.emb f)) (he U f)
  refine ⟨ω, ⟨hp, ?_⟩, hform⟩
  obtain ⟨c, hc', h0, hcf⟩ := recover μ hμ L i hn ω hp
  have ec := separates μ hμ L hc'.1 hb.1 (fun f => (hcf f).symm.trans (hform f))
  rw [ec, h1] at h0
  exact_mod_cast h0.symm

theorem states : Spec.states.{u,v} := by
  intro G _ _ _ _ _ μ hμ m j L B _ i hn
  let X := {b : G → ℂ // PositiveType b ∧ b 1 = 1}
  let Y := {ω : B →L[ℂ] ℂ // IsState B ω}
  have existsF (b : X) : ∃ ω : Y, ∀ f, ω.val (i.emb f) = ∫ s, f s * b.val s ∂μ := by
    obtain ⟨ω, hω, he⟩ := build μ hμ L i hn b.val b.property.1 b.property.2
    exact ⟨⟨ω,hω⟩, he⟩
  choose F hF using existsF
  have inj : Function.Injective F := by
    intro b c h
    apply Subtype.ext
    apply separates μ hμ L b.property.1.1 c.property.1.1
    intro f
    rw [← hF, ← hF, h]
  have surj : Function.Surjective F := by
    intro ω
    obtain ⟨b, hb, h1, hf⟩ := recover μ hμ L i hn ω.val ω.property.1
    rw [ω.property.2, Complex.ofReal_one] at h1
    let x : X := ⟨b,hb,h1⟩
    refine ⟨x, Subtype.ext ?_⟩
    apply ContinuousLinearMap.ext
    exact fun a => congrFun (i.dense.equalizer (F x).val.continuous ω.val.continuous
      (funext fun f => (hF x f).trans (hf f).symm)) a
  exact ⟨Equiv.ofBijective F ⟨inj,surj⟩, hF⟩

end IndexGeometry.AN10.C04.PositiveDefinite
