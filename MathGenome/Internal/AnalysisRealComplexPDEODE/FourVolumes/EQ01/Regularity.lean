import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Regularity
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.FluxProduct
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.BoundaryCharts
import MathGenome.Internal.LinearPDE.P201.Elliptic.GlobalH2
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory P201 P201.InteriorTesting
open scoped ENNReal NNReal Matrix.Norms.Elementwise
namespace FourVolumes.EQ01.Regularity
open Spec FluxProduct.Spec
open private pair regCongr regSum regAdd from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.FluxProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {n : ℕ} {Ω : Domain n}
local notation "R" => P102.U4.regularDistribution
local notation "D" => P102.U4.distributionPartial
local notation "μ" => domainMeasure
local notation "N" => P201Specs.negativeDivergenceDistribution

private def symLin (n : ℕ) : Mat n →ₗ[ℝ] Mat n where
  toFun a := a - skewPart a
  map_add' a b := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, skewPart]
    ring
  map_smul' r a := by
    ext i j
    simp only [RingHom.id_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, skewPart]
    ring

private def symOp (n : ℕ) : Mat n →L[ℝ] (Space n →L[ℝ] Space n) :=
  LinearMap.toContinuousLinearMap
    ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap.comp (symLin n))

private lemma symApply (a : Mat n) (v : Space n) :
    symOp n a v = act a v - act (skewPart a) v := by
  change act (a - skewPart a) v = _
  ext i
  change (∑ j, (a i j - skewPart a i j) * v j) =
    (∑ j, a i j * v j) - ∑ j, skewPart a i j * v j
  simp [sub_mul, Finset.sum_sub_distrib]

private lemma symInner (a : Mat n) (v w : Space n) :
    inner ℝ (symOp n a v) w = (inner ℝ (act a v) w + inner ℝ (act a w) v) / 2 := by
  change inner ℝ (act (a - skewPart a) v) w = _
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, act, WithLp.ofLp_toLp,
    Matrix.sub_apply, skewPart, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => v i * (a i j * w j))]
  simp only [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma bounded {g : Space n → ℝ} (hb : Bornology.IsBounded (Ω : Set (Space n)))
    (hg : ContinuousOn g (closure (Ω : Set (Space n)))) : MemLp g ∞ (μ Ω) := by
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hg
  apply memLp_top_of_bound ((hg.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet) C
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact hC x (subset_closure hx)

private lemma partialBound {g : Space n → ℝ} (hb : Bornology.IsBounded (Ω : Set (Space n)))
    (hg : Spatial.CkUpToBoundary Ω 1 g) (α : MultiIndex n) (hα : α.card ≤ 1) :
    MemLp (multiPartial g α) ∞ (μ Ω) := by
  obtain ⟨f,hf,he⟩ := hg.2.2 α hα
  apply (bounded hb hf).ae_eq
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact he hx

private lemma topReg {g : Space n → ℝ} (hg : MemLp g ∞ (μ Ω)) :
    R Ω (hg.toLp g) = R Ω g :=
  (P102.U4.regular_injectivity n ℝ Ω _ _ (P102.U4.domainLp_locallyIntegrable Ω ∞ _)
    (locallyIntegrableOn_of_locallyIntegrable_restrict (hg.locallyIntegrable le_top))).mpr
      hg.coeFn_toLp

private lemma asW {g : Space n → ℝ} (hb : Bornology.IsBounded (Ω : Set (Space n)))
    (hg : Spatial.CkUpToBoundary Ω 1 g) :
    ∃ a : W ℝ Ω 1 ∞, ⇑(P102.U4.sobolevUnderlying a) =ᵐ[μ Ω] g := by
  have h := bounded hb hg.2.1
  have hr : h.toLp g ∈ Set.range (@P102.U4.sobolevUnderlying n ℝ _ Ω 1 ∞ _) := by
    rw [P102.U4.sobolev_range]
    intro α hα
    have hk := partialBound hb hg α hα
    refine ⟨hk.toLp _, ?_⟩
    rw [topReg h, topReg hk]
    exact P102.U4.derivative_classicalCompatibility n ℝ Ω α g
      (hg.1.of_le (by exact_mod_cast hα))
  obtain ⟨a,ha⟩ := hr
  exact ⟨a, ha.symm ▸ h.coeFn_toLp⟩

private lemma skewBounds (hb : Bornology.IsBounded (Ω : Set (Space n)))
    {g h : Space n → ℝ} (hg : Spatial.CkUpToBoundary Ω 1 g)
    (hh : Spatial.CkUpToBoundary Ω 1 h) (k : Fin n) :
    MemLp (fun x => fderiv ℝ (fun y => (g y - h y) / 2) x (coordinate n k)) ∞ (μ Ω) := by
  have hd (f : Space n → ℝ) (hf : Spatial.CkUpToBoundary Ω 1 f) :
      MemLp (fun x => fderiv ℝ f x (coordinate n k)) ∞ (μ Ω) := by
    simpa [multiPartial, P201Specs.multiPartial, P102.U4.multiPartial, P102.U4.partialWord,
      coordinate, P201Specs.coordinate] using partialBound hb hf {k} (by simp)
  apply (((hd g hg).sub (hd h hh)).const_mul (2 : ℝ)⁻¹).ae_eq
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  have dg := (hg.1.differentiableOn (by simp) x hx).differentiableAt (Ω.isOpen.mem_nhds hx)
  have dh := (hh.1.differentiableOn (by simp) x hx).differentiableAt (Ω.isOpen.mem_nhds hx)
  have he : fderiv ℝ (fun y => (g y - h y) / 2) x =
      (2 : ℝ)⁻¹ • (fderiv ℝ g x - fderiv ℝ h x) := by
    simp only [div_eq_mul_inv]
    exact ((dg.hasFDerivAt.sub dh.hasFDerivAt).mul_const (2 : ℝ)⁻¹).fderiv
  simp only [he,
    ContinuousLinearMap.smul_apply, sub_apply, smul_eq_mul, Pi.sub_apply]

private lemma negPair {F : Space n → Space n} (hF : MemLp F 2 (μ Ω)) (φ : Test ℝ Ω) :
    N Ω F φ = ∫ x in Ω, inner ℝ (F x) (gradient φ x) := by
  have he : N Ω F = N Ω (hF.toLp _) := by
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (P102.U4.distributionPartial {i})
    apply regCongr (hF.eval_piLp i)
    filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx]
  rw [he, negativeDivergenceDistribution_pairing]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [hx]

private lemma weakFlux {F : Space n → Space n} (hF : MemLp F 2 (μ Ω))
    (f : P201.Lp ℝ Ω 2)
    (h : ∀ v : H10 ℝ Ω, (∫ x in Ω, inner ℝ (F x) (hGradient v.val x)) =
      ∫ x in Ω, f x * hZeroUnderlying Ω v x) : N Ω F = R Ω f := by
  ext φ
  obtain ⟨v,hv⟩ := exists_test_class Ω φ
  rw [negPair hF, pair (Lp.memLp f) (by norm_num)]
  refine Eq.trans ?_ ((h v).trans ?_)
  · apply integral_congr_ae
    filter_upwards [smooth_gradient_ae Ω v.val φ hv] with x hx
    rw [hx]
  · apply integral_congr_ae
    filter_upwards [P102.U4.testToDomainLp_ae Ω 2 φ] with x hx
    rw [hv,hx]

private lemma strongFlux {F : Space n → Space n}
    (f : P201.Lp ℝ Ω 2) (he : N Ω F = R Ω f) (v : Fin n → H ℝ Ω 1)
    (hv : ∀ i, ⇑(hUnderlying Ω 1 (v i)) =ᵐ[μ Ω] fun x => F x i) :
    ∀ᵐ x ∂μ Ω, -(∑ i, hFirstDerivative (v i) i x) = f x := by
  let g (i : Fin n) := ⇑(hFirstDerivative (v i) i)
  have hg (i) : MemLp (g i) 2 (μ Ω) := Lp.memLp _
  have hs := memLp_finsetSum Finset.univ fun i _ => hg i
  have hr : R Ω (fun x => ∑ i, g i x) = -R Ω f := by
    rw [regSum g hg, ← he]
    change _ = -(-(∑ i, D {i} (R Ω (fun x => F x i))))
    rw [neg_neg]
    apply Finset.sum_congr rfl
    intro i _
    rw [← regCongr (Lp.memLp _) (hv i)]
    exact (hilbertDerivativeDistribution Ω 1 (v i) ⟨{i}, by simp⟩).symm
  apply (P102.U4.regular_injectivity n ℝ Ω _ _
    (locallyIntegrableOn_of_locallyIntegrable_restrict (hs.neg.locallyIntegrable (by norm_num)))
    (P102.U4.domainLp_locallyIntegrable Ω 2 f)).mp
  rw [← neg_eq_iff_eq_neg.mpr hr]
  ext φ
  change R Ω (-(fun x => ∑ i, g i x)) φ = -(R Ω (fun x => ∑ i, g i x) φ)
  rw [pair hs.neg (by norm_num), pair hs (by norm_num)]
  simp only [Pi.neg_apply, neg_mul, integral_neg]

private lemma shifted (A : Space n → Mat n) (u : H ℝ Ω 1) (f b : P201.Lp ℝ Ω 2)
    (ha : MemLp (flux A u) 2 (μ Ω))
    (hk : MemLp (flux (fun x => skewPart (A x)) u) 2 (μ Ω))
    (he : N Ω (flux A u) = R Ω f)
    (hd : -N Ω (flux (fun x => skewPart (A x)) u) = R Ω b) :
    P201Specs.InteriorH2.WeakEquation Ω (fun x => symOp n (A x)) u (f+b : P201.Lp ℝ Ω 2) := by
  intro φ
  obtain ⟨v,hv⟩ := exists_test_class Ω φ
  have hi {F : Space n → Space n} (hF : MemLp F 2 (μ Ω)) :
      Integrable (fun x => inner ℝ (F x) (gradient φ x)) (μ Ω) := by
    apply (L2.integrable_inner (𝕜 := ℝ) (hF.toLp _) (hGradient v.val)).congr
    filter_upwards [hF.coeFn_toLp, smooth_gradient_ae Ω v.val φ hv] with x hx hy
    rw [hx,hy]
  let B := fun x => skewPart (A x)
  have hg : ⇑(hGradient u) =ᵐ[μ Ω]
      fun x => WithLp.toLp 2 (fun i => hFirstDerivative u i x) := MemLp.coeFn_toLp _
  have hr : R Ω (f+b : P201.Lp ℝ Ω 2) = R Ω f + R Ω b := by
    rw [regCongr (Lp.memLp (f+b)) (Lp.coeFn_add f b)]
    exact regAdd (Lp.memLp f) (Lp.memLp b)
  rw [← pair (Lp.memLp (f+b)) (by norm_num), hr, ← he, ← hd]
  change _ = N Ω (flux A u) φ - N Ω (flux B u) φ
  rw [negPair ha, negPair hk, ← integral_sub (hi ha) (hi hk)]
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  rw [symApply, inner_sub_left, hx]

private lemma fluxClasses (hb : Bornology.IsBounded (Ω : Set (Space n)))
    {A : Space n → Mat n} (hA : ∀ i j, Spatial.CkUpToBoundary Ω 1 (fun x => A x i j))
    (u : H10 ℝ Ω) (w : H ℝ Ω 2) (hw : hUnderlying Ω 2 w = hZeroUnderlying Ω u) :
    ∀ i, ∃ v : H ℝ Ω 1, ⇑(hUnderlying Ω 1 v) =ᵐ[μ Ω] fun x => flux A u.val x i := by
  choose a ha using fun i j => asW hb (hA i j)
  have hd (j : Fin n) : d1 w j = hFirstDerivative u.val j := by
    apply P102.U4.sobolev_derivative_unique Ω 1 2 (hToW ℝ Ω 1 u.val) ⟨{j}, by simp⟩
    change D {j} (R Ω (hZeroUnderlying Ω u)) = R Ω (d1 w j)
    rw [← hw]
    exact hilbertDerivativeDistribution Ω 2 w ⟨{j}, by simp⟩
  intro i
  obtain ⟨v,hv,_⟩ := FluxProduct.product Ω a w i
  refine ⟨v, hv.trans ?_⟩
  filter_upwards [ae_all_iff.mpr (ha i)] with x hx
  change (∑ j, P102.U4.sobolevUnderlying (a i j) x * d1 w j x) =
    ∑ j, A x i j * hFirstDerivative u.val j x
  exact Finset.sum_congr rfl fun j _ => by rw [hx j, hd]

theorem converse : Spec.converse := by
  intro m Ω hb hc A hA θ hθ hell
  let S := fun x => symOp (m+1) (A x)
  let B := fun x => skewPart (A x)
  obtain ⟨L,hL⟩ := BoundaryCharts.matrixLipschitz Ω hb hc A hA
  have hs := (symOp (m+1)).lipschitzWith.comp_lipschitzOnWith hL
  obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hs.continuousOn
  have bounds : P201Specs.InteriorH2.CoefficientBounds Ω S M.toNNReal
      (‖symOp (m+1)‖₊ * L) θ := by
    refine ⟨fun x hx => (hM x (subset_closure hx)).trans (Real.le_coe_toNNReal _),
      hs.mono subset_closure, fun x hx v => ?_⟩
    dsimp only [S]
    rw [symInner, add_self_div_two]
    exact hell x hx v
  have symm : P201Specs.BoundaryH2.SymmetricOn Ω S := by
    intro x _ v w
    dsimp only [S]
    rw [← real_inner_comm v, symInner, symInner, add_comm]
  obtain ⟨C,hC,est⟩ := GlobalH2.globalEstimate Ω hb (BoundaryCharts.geometry Ω hb hc).1
    M.toNNReal (‖symOp (m+1)‖₊ * L) θ hθ
  refine ⟨C,hC,?_⟩
  intro u f h
  have ha := FluxProduct.fluxL2 Ω A u.val fun i j => bounded hb (hA i j).2.1
  have he := weakFlux ha f h
  have hk (i j) : MemLp (fun x => B x i j) ∞ (μ Ω) :=
    bounded hb (((hA i j).2.1.sub (hA j i).2.1).div_const 2)
  obtain ⟨hd,heq⟩ := FluxProduct.skew Ω B u.val
    (by intro x _ i j; dsimp [B, skewPart]; ring)
    (fun i j => by simpa using ((hA i j).1.sub (hA j i).1).div_const (2 : ℝ))
    hk (fun i j k => skewBounds hb (hA i j) (hA j i) k)
  let b := hd.toLp (drift B u.val)
  have hd' : -N Ω (flux B u.val) = R Ω b :=
    heq.trans (regCongr hd hd.coeFn_toLp.symm)
  obtain ⟨w,hw,hest⟩ := est S bounds symm u (f+b)
    (shifted A u.val f b ha (FluxProduct.fluxL2 Ω B u.val hk) he hd')
  choose F hF using fluxClasses hb hA u w hw
  exact ⟨b,w,F,hd.coeFn_toLp,hw,hest,hF,strongFlux f he F hF⟩

end FourVolumes.EQ01.Regularity
