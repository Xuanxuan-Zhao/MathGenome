import MathGenome.Internal.LinearPDE.P201.Hyperbolic.WaveMultipliers
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.FluxProduct
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D02_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Sector
import MathGenome.Internal.LinearPDE.P201.Elliptic.Neumann
import MathGenome.Internal.LinearPDE.P201.Elliptic.GlobalH2

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open P201 P201.InteriorTesting MeasureTheory
namespace FourVolumes.EQ01.D02_05
open Spec

variable {n : ℕ} {Ω : Domain n}

private lemma compactTests (A : Space n → Space n →L[ℝ] Space n)
    (u : H10 ℝ Ω) (f : P201.Lp ℝ Ω 2)
    (h : ∀ w : H10 ℝ Ω,
      (∫ y in Ω, inner ℝ (A y (hGradient u.val y)) (hGradient w.val y)) =
        ∫ y in Ω, f y * hZeroUnderlying Ω w y) :
    P201Specs.InteriorH2.WeakEquation Ω A u.val f := by
  intro φ
  obtain ⟨w, hw⟩ := exists_test_class Ω φ
  have e := h w
  rw [hw] at e
  refine Eq.trans ?_ (e.trans ?_)
  · apply integral_congr_ae
    filter_upwards [smooth_gradient_ae Ω w.val φ hw] with y hy
    rw [hy]
  · apply integral_congr_ae
    filter_upwards [P102.U4.testToDomainLp_ae Ω 2 φ] with y hy
    rw [hy]

private lemma laplacianTests (u : H10 ℝ Ω) (f : P201.Lp ℝ Ω 2) :
    -distributionLaplacian (regularDistribution Ω (hZeroUnderlying Ω u)) =
      regularDistribution Ω f ↔
    P201Specs.InteriorH2.WeakEquation Ω (identityField n) u.val f := by
  change -P201Specs.distributionLaplacian (P201Specs.regularDistribution Ω
    (P201Specs.hUnderlying Ω 1 u.val)) = P102.U4.regularDistribution Ω f ↔ _
  rw [← Neumann.divergence_gradient]
  constructor
  · intro he φ
    have e := DFunLike.congr_fun he φ
    rw [negativeDivergenceDistribution_pairing,
      P102.U4.regular_pairing n ℝ Ω f (P102.U4.domainLp_locallyIntegrable Ω 2 f) φ] at e
    exact e
  · intro he
    ext φ
    rw [negativeDivergenceDistribution_pairing,
      P102.U4.regular_pairing n ℝ Ω f (P102.U4.domainLp_locallyIntegrable Ω 2 f) φ]
    exact he φ

theorem arbitraryOpen : Spec.arbitraryOpen := by
  intro n hn Ω
  ext x
  constructor
  · rintro ⟨u, rfl, f, h⟩
    exact ⟨⟨u, rfl⟩, f, (laplacianTests u f).mpr (compactTests _ u f h)⟩
  · rintro ⟨⟨u, rfl⟩, f, h⟩
    exact ⟨u, rfl, f, InteriorH2.weakEquation_energy hn Ω (identityField n) u.val f
      continuousOn_const (M := ‖ContinuousLinearMap.id ℝ (Space n)‖)
      (fun _ _ => le_rfl) ((laplacianTests u f).mp h)⟩

theorem regularBoundary : Spec.regularBoundary := by
  intro m Ω hb hc M L θ ht A hA hs
  ext x
  constructor
  · rintro ⟨u, rfl, f, h⟩
    obtain ⟨_, _, estimate⟩ := GlobalH2.globalEstimate Ω hb hc M L θ ht
    obtain ⟨w, hw, _⟩ := estimate A hA hs u f (compactTests A u f h)
    exact ⟨⟨w, hw⟩, u, rfl⟩
  · rintro ⟨⟨w, hw⟩, u, rfl⟩
    obtain ⟨v, g, hv, _, he, _⟩ := GlobalH2.h2LiftSource Ω A M L hA.2.1 hA.1 w
    have e : v = u.val := hilbertUnderlyingInjective Ω 1 (hv.trans hw)
    subst v
    exact ⟨u, rfl, g, InteriorH2.weakEquation_energy (by omega) Ω A u.val g
      hA.2.1.continuousOn hA.1 he⟩

open private regCongr from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.FluxProduct

theorem lipschitzFailure : Spec.lipschitzFailure := by
  obtain ⟨χ, hχ⟩ := Sector.cutoffExists
  obtain ⟨u, _, _, _, _, _, ⟨v, hv⟩, ⟨hl, he⟩, hbad⟩ := Sector.exampleClaim χ hχ
  refine ⟨Sector.Spec.sector, Sector.geometry.1, Sector.geometry.2,
    hZeroUnderlying _ v, ?_, ?_⟩
  · rw [arbitraryOpen (by decide)]
    refine ⟨⟨v, rfl⟩, -(hl.toLp _), ?_⟩
    have ev := regCongr (MeasureTheory.Lp.memLp (hZeroUnderlying _ v)) hv.symm
    have el := regCongr hl hl.coeFn_toLp.symm
    refine Eq.trans ?_ (Neumann.regular_neg Sector.Spec.sector (hl.toLp _)).symm
    apply congrArg Neg.neg
    exact (congrArg (fun T : Distribution ℝ Sector.Spec.sector => distributionLaplacian T) ev).trans
      (he.trans el)
  · rintro ⟨w, hw⟩
    apply hbad
    exact ⟨w, by rw [hw]; exact hv⟩

open P201.Wave.RealBridge

private def imLp (Ω : Domain n) (x : P201.Lp ℂ Ω 2) :=
  reLp Ω (-Complex.I • x)

private def joinLp (a b : P201.Lp ℝ Ω 2) :=
  ofRealLp Ω a + Complex.I • ofRealLp Ω b

private lemma splitComponents (x : P201.Lp ℂ Ω 2) :
    components x (reLp Ω x) (imLp Ω x) := by
  refine ⟨(reLp_ae Ω x).symm, ?_⟩
  unfold imLp
  filter_upwards [reLp_ae Ω (-Complex.I • x), MeasureTheory.Lp.coeFn_smul (-Complex.I) x]
    with y hy hz
  rw [hy, hz]; simp

private lemma joinComponents (a b : P201.Lp ℝ Ω 2) :
    components (joinLp a b) a b := by
  unfold joinLp
  constructor <;>
    filter_upwards [MeasureTheory.Lp.coeFn_add (ofRealLp Ω a) (Complex.I • ofRealLp Ω b),
      MeasureTheory.Lp.coeFn_smul Complex.I (ofRealLp Ω b),
      ofRealLp_ae Ω a, ofRealLp_ae Ω b] with x hx hi ha hb <;>
    rw [hx, Pi.add_apply, hi, Pi.smul_apply, ha, hb] <;> simp

private lemma parts {x : P201.Lp ℂ Ω 2} {a b : P201.Lp ℝ Ω 2} (h : components x a b) :
    reLp Ω x = a ∧ imLp Ω x = b :=
  by
    constructor
    · apply MeasureTheory.Lp.ext
      filter_upwards [(splitComponents x).1, h.1] with y r s using r.symm.trans s
    · apply MeasureTheory.Lp.ext
      filter_upwards [(splitComponents x).2, h.2] with y r s using r.symm.trans s

private lemma recombine {x : P201.Lp ℂ Ω 2} {a b : P201.Lp ℝ Ω 2} (h : components x a b) :
    joinLp a b = x := by
  apply MeasureTheory.Lp.ext
  filter_upwards [(joinComponents a b).1, (joinComponents a b).2, h.1, h.2] with y r i s t
  exact Complex.ext (r.trans s.symm) (i.trans t.symm)

private lemma transferZero {K E : Type} [RCLike K] [RCLike E]
    (L : K →L[ℝ] E) (T : H K Ω 1 →L[ℝ] H E Ω 1)
    (h : ∀ u, hUnderlying Ω 1 (T u) = L.compLp (hUnderlying Ω 1 u))
    (z : H10 K Ω) : T z.val ∈ P201Specs.hZeroSubmodule E Ω := by
  let S (k : Type) [RCLike k] : Set (H k Ω 1) :=
    {u | ∃ φ : P102.U4.TestSpace k Ω, P102.U4.testToDomainLp Ω 2 φ = hUnderlying Ω 1 u}
  have hm : Set.MapsTo T (S K) (S E) := by
    rintro u ⟨φ, hφ⟩
    refine ⟨TestFunction.postcompCLM L φ, ?_⟩
    rw [h, ← hφ]
    apply MeasureTheory.Lp.ext
    filter_upwards [P102.U4.testToDomainLp_ae Ω 2 (TestFunction.postcompCLM L φ),
      L.coeFn_compLp (P102.U4.testToDomainLp Ω 2 φ), P102.U4.testToDomainLp_ae Ω 2 φ]
      with y hy hl hp
    rw [hy, hl]
    exact congrArg L hp.symm
  exact hm.closure T.continuous (show z.val ∈ closure (S K) from z.property)


private lemma zeroSplit (x : P201.Lp ℂ Ω 2) :
    x ∈ Set.range (hZeroUnderlying (𝕜 := ℂ) Ω) ↔
    reLp Ω x ∈ Set.range (hZeroUnderlying (𝕜 := ℝ) Ω) ∧
    imLp Ω x ∈ Set.range (hZeroUnderlying (𝕜 := ℝ) Ω) := by
  constructor
  · rintro ⟨z, rfl⟩
    have aux (w : H10 ℂ Ω) : reLp Ω (hZeroUnderlying Ω w) ∈
        Set.range (hZeroUnderlying (𝕜 := ℝ) Ω) :=
      ⟨⟨_, transferZero Complex.reCLM (reH1 Ω) (reH1_underlying Ω) w⟩,
        reH1_underlying Ω w.val⟩
    exact ⟨aux z, by simpa only [map_smul, imLp] using aux (-Complex.I • z)⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    let lift (u : H10 ℝ Ω) : H10 ℂ Ω :=
      ⟨_, transferZero Complex.ofRealCLM (ofRealH1 Ω) (ofRealH1_underlying Ω) u⟩
    have eq (u : H10 ℝ Ω) : hZeroUnderlying Ω (lift u) =
        ofRealLp Ω (hZeroUnderlying Ω u) := ofRealH1_underlying Ω u.val
    refine ⟨lift a + Complex.I • lift b, ?_⟩
    rw [map_add, map_smul, eq, eq, ha, hb]
    exact recombine (splitComponents x)

private lemma domainSplit (A : Space n → Space n →L[ℝ] Space n) (x : P201.Lp ℂ Ω 2) :
    x ∈ complexDomain Ω A ↔ reLp Ω x ∈ dirichletDomain Ω A ∧
      imLp Ω x ∈ dirichletDomain Ω A := by
  constructor
  · rintro ⟨z, _, u, v, huv, F, f, g, _, he⟩
    have eq (a : H10 ℝ Ω) : energy A u a = load f a ∧ energy A v a = load g a := by
      let y := hZeroUnderlying Ω a
      have h := joinComponents y y
      obtain ⟨w, hw⟩ := (zeroSplit (joinLp y y)).mpr
        ⟨⟨a, (parts h).1.symm⟩, ⟨a, (parts h).2.symm⟩⟩
      have t := he w a a (by rw [hw]; exact h)
      obtain ⟨r, i⟩ := Complex.mk.inj t
      constructor <;> linarith
    exact ⟨⟨u, (parts huv).1.symm, f, fun a => (eq a).1⟩,
      ⟨v, (parts huv).2.symm, g, fun a => (eq a).2⟩⟩
  · rintro ⟨⟨u, hu, f, hf⟩, ⟨v, hv, g, hg⟩⟩
    obtain ⟨z, hz⟩ := (zeroSplit x).mpr ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨z, hz, u, v, by rw [hu, hv]; exact splitComponents x,
      joinLp f g, f, g, joinComponents f g, ?_⟩
    intro w a b _
    change ∀ a, energy A u a = load f a at hf
    change ∀ a, energy A v a = load g a at hg
    rw [hf, hf, hg, hg]

open P102.U4 (complexifyTest testPartialWord realPart imagPart)
private def Splits (T : Distribution ℂ Ω) (R S : Distribution ℝ Ω) :=
  ∀ φ : P102.U4.TestSpace ℝ Ω, T (complexifyTest Ω φ) = Complex.mk (R φ) (S φ)

private lemma splitReg (x : P201.Lp ℂ Ω 2) :
    Splits (regularDistribution Ω x) (regularDistribution Ω (reLp Ω x))
      (regularDistribution Ω (imLp Ω x)) := by
  intro φ
  simp only [regularDistribution, P201Specs.regularDistribution, P102.U4.regularLp_pairing Ω 2]
  apply Complex.ext
  · exact (reLp_pairing Ω x φ).symm
  · unfold imLp
    change _ = P102.U4.lpTestPairing Ω 2 φ (reLp Ω (-Complex.I • x))
    rw [reLp_pairing Ω (-Complex.I • x) φ, map_smul (P102.U4.lpTestPairing Ω 2 (complexifyTest Ω φ))]
    simp

private lemma wordComplex (l : List (Fin n)) (φ : P102.U4.TestSpace ℝ Ω) :
    testPartialWord Ω l (complexifyTest Ω φ) =
      complexifyTest Ω (testPartialWord Ω l φ) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [show i :: l = [i] ++ l from rfl, P102.U4.testPartialWord_append,
      P102.U4.testPartialWord_append, ih]
    exact testPartial_postcomp Ω Complex.ofRealCLM i _

variable {T U : Distribution ℂ Ω} {R S P Q : Distribution ℝ Ω}

private lemma splitDeriv (h : Splits T R S) (α : MultiIndex n) :
    Splits (distributionDerivative α T) (distributionDerivative α R)
      (distributionDerivative α S) := by
  intro φ
  unfold Splits at h
  simp only [distributionDerivative, P201Specs.distributionDerivative, P102.U4.distributionPartial,
    smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, wordComplex, h]
  rw [show (-1 : ℂ) ^ α.card = (((-1 : ℝ) ^ α.card : ℝ) : ℂ) by simp]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]

private lemma splitLap (h : Splits T R S) :
    Splits (-distributionLaplacian T) (-distributionLaplacian R) (-distributionLaplacian S) := by
  intro φ
  simp only [distributionLaplacian, P201Specs.distributionLaplacian,
    neg_apply, sum_apply]
  have e : ∀ α φ, distributionDerivative α T (complexifyTest Ω φ) = Complex.mk
      (distributionDerivative α R φ) (distributionDerivative α S φ) := fun α => splitDeriv h α
  apply Complex.ext <;> simp only [Complex.neg_re, Complex.neg_im, Complex.re_sum,
    Complex.im_sum, e]

private lemma splitEq (h : Splits T R S) (k : Splits U P Q) :
    T = U ↔ R = P ∧ S = Q := by
  constructor
  · intro e
    have eq (φ : P102.U4.TestSpace ℝ Ω) :=
      Complex.mk.inj ((h φ).symm.trans ((DFunLike.congr_fun e _).trans (k φ)))
    exact ⟨ContinuousLinearMap.ext fun φ => (eq φ).1,
      ContinuousLinearMap.ext fun φ => (eq φ).2⟩
  · rintro ⟨rfl, rfl⟩
    apply ContinuousLinearMap.ext
    intro φ
    unfold Splits at h k
    have hd : complexifyTest Ω (realPart Ω φ) +
        Complex.I • complexifyTest Ω (imagPart Ω φ) = φ := by
      ext x
      simp only [add_apply, smul_apply, P102.U4.complexifyTest_apply,
        P102.U4.realPart_apply, P102.U4.imagPart_apply, smul_eq_mul]
      simpa only [mul_comm Complex.I] using (φ x).re_add_im
    rw [← hd, map_add, map_add, map_smul, map_smul, h, h, k, k]

private lemma regularExists (h : Splits T R S) :
    (∃ f : P201.Lp ℂ Ω 2, T = regularDistribution Ω f) ↔
    (∃ f : P201.Lp ℝ Ω 2, R = regularDistribution Ω f) ∧
    (∃ g : P201.Lp ℝ Ω 2, S = regularDistribution Ω g) := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨r, s⟩ := (splitEq h (splitReg f)).mp hf
    exact ⟨⟨_, r⟩, ⟨_, s⟩⟩
  · rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    refine ⟨joinLp f g, (splitEq h (splitReg _)).mpr ?_⟩
    rw [(parts (joinComponents f g)).1, (parts (joinComponents f g)).2]
    exact ⟨hf, hg⟩

private lemma hRange {K : Type} [RCLike K] (x : P201.Lp K Ω 2) :
    x ∈ Set.range (hUnderlying (𝕜 := K) Ω 2) ↔
      ∀ α : MultiIndex n, α.card ≤ 2 → ∃ f : P201.Lp K Ω 2,
        distributionDerivative α (regularDistribution Ω x) = regularDistribution Ω f := by
  constructor
  · rintro ⟨u, rfl⟩ α ha
    exact ⟨_, hilbertDerivativeDistribution Ω 2 u ⟨α, ha⟩⟩
  · intro h
    obtain ⟨v, hv⟩ := (Set.ext_iff.mp (P102.U4.sobolev_range Ω 2 2) x).mpr h
    refine ⟨(hToW K Ω 2).symm v, ?_⟩
    change P102.U4.sobolevUnderlying ((hToW K Ω 2) ((hToW K Ω 2).symm v)) = x
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hv

private lemma hSplit (x : P201.Lp ℂ Ω 2) :
    x ∈ Set.range (hUnderlying (𝕜 := ℂ) Ω 2) ↔
      reLp Ω x ∈ Set.range (hUnderlying (𝕜 := ℝ) Ω 2) ∧
      imLp Ω x ∈ Set.range (hUnderlying (𝕜 := ℝ) Ω 2) := by
  rw [hRange, hRange, hRange]
  constructor
  · intro h
    exact ⟨fun α ha => ((regularExists (splitDeriv (splitReg x) α)).mp (h α ha)).1,
      fun α ha => ((regularExists (splitDeriv (splitReg x) α)).mp (h α ha)).2⟩
  · exact fun h α ha => (regularExists (splitDeriv (splitReg x) α)).mpr
      ⟨h.1 α ha, h.2 α ha⟩

theorem arbitraryOpenComplex : Spec.arbitraryOpenComplex := by
  intro n hn Ω
  ext x
  rw [domainSplit, arbitraryOpen hn Ω]
  change _ ↔ x ∈ Set.range (hZeroUnderlying (𝕜 := ℂ) Ω) ∧
    ∃ f : P201.Lp ℂ Ω 2, -distributionLaplacian (regularDistribution Ω x) =
      regularDistribution Ω f
  rw [zeroSplit, regularExists (splitLap (splitReg x))]
  exact and_and_and_comm

theorem regularBoundaryComplex : Spec.regularBoundaryComplex := by
  intro m Ω hb hc M L θ ht A hA hs
  ext x
  rw [domainSplit, regularBoundary Ω hb hc M L θ ht A hA hs,
    Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_inter_iff, hSplit, zeroSplit]
  exact and_and_and_comm

end FourVolumes.EQ01.D02_05
