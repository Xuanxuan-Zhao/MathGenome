import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.NormalDeformation
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.ConeSecondVariation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.VariationDerivative
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.MinimalLink
noncomputable section
open MeasureTheory Filter Topology Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace
namespace A056.VariationDerivative
open private detTaylor gram gram_eq tr tr_cont from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.VariationDerivative


variable {N m : ℕ}
private abbrev EndE (N : ℕ) := E N →L[ℝ] E N

private lemma coeff (A B : EndE N) (R : ℝ → ℝ) (hc : Continuous R)
    (hd : ∀ t : ℝ, LinearMap.det (1 + t • (A + t • B).toLinearMap) =
      1 + tr A * t + R t * t ^ 2) :
    2 * R 0 = tr (B + B - A * A) + tr A ^ 2 := by
  let K : ℝ → EndE N := fun t => B + B - (A + t • B) * (A + (-t) • B)
  obtain ⟨Q,hQ,hq⟩ := detTaylor (fun t : ℝ => t ^ 2) K (by fun_prop)
    (by unfold K; fun_prop)
  have eq (t : ℝ) :
      (1 + t • (A + t • B).toLinearMap) * (1 + (-t) • (A + (-t) • B).toLinearMap) =
      1 + t ^ 2 • (K t).toLinearMap := by
    change ((1 + t • (A + t • B)) * (1 + (-t) • (A + (-t) • B)) : EndE N).toLinearMap =
      (1 + t ^ 2 • K t : EndE N).toLinearMap
    congr 1
    unfold K
    unfold EndE at *
    ext x : 1
    have mm (a b : EndE N) (v : E N) : (a*b) v = a (b v) := rfl
    have oo (v : E N) : (1 : EndE N) v = v := rfl
    simp only [mm, add_apply, smul_apply, oo, sub_apply, map_add, map_smul,
      smul_add, smul_sub, neg_smul, neg_apply, map_neg, mul_assoc, smul_neg, smul_smul, pow_two, neg_neg, mul_neg, neg_mul]
    abel
  have H : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      R t + R (-t) + (tr A + R t*t)*(-tr A + R (-t)*t) =
        tr (K t) + Q t*t^2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have e := congrArg LinearMap.det (eq t)
    rw [map_mul, hd, hd, hq] at e
    apply mul_right_cancel₀ (pow_ne_zero 2 (show t ≠ 0 from ht))
    unfold tr at e ⊢
    linarith only [e]
  have hK : Continuous (fun t => tr (K t)) := tr_cont.comp (by unfold K; fun_prop)
  have h := tendsto_nhds_unique_of_eventuallyEq (f := fun t => R t + R (-t) + (tr A + R t*t)*(-tr A + R (-t)*t)) (g := fun t => tr (K t) + Q t*t^2) (Continuous.continuousWithinAt (by fun_prop) (x := 0)) (Continuous.continuousWithinAt (by fun_prop) (x := 0)) H
  have hz : (0 : ℝ) • B = 0 := by ext x : 1; simp
  simp only [K, neg_zero, hz, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
  linarith

private lemma sqrtCoeff {a r t : ℝ} (h : 0 < 1 + a*t + r*t^2) :
    let j := Real.sqrt (1 + a*t + r*t^2)
    2 * (j - 1) = a*t + ((2*r - a*((a+r*t)/(j+1)))/(j+1))*t^2 := by
  intro j
  have hj : j^2 = 1 + a*t + r*t^2 := Real.sq_sqrt h.le
  have hp : 0 < j + 1 := by unfold j; positivity
  have e : (a+r*t)/(j+1)*t = j-1 := by
    rw [div_mul_eq_mul_div, div_eq_iff hp.ne']
    nlinarith only [hj]
  rw [div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff hp.ne']
  linear_combination 2 * hj + a*t*e

variable {Y : Type} [TopologicalSpace Y]

private theorem secondExpansion (A B : Y → EndE N) (ha : Continuous A) (hb : Continuous B)
    {K : Set Y} (hk : IsCompact K) :
    ∃ Q : ℝ × Y → ℝ, Continuous Q ∧
      (∀ y, Q (0,y) = tr (B y + B y - A y * A y) / 2 + (tr (A y))^2 / 4) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ K,
        2 * (Real.sqrt (LinearMap.det (1 + t • (A y + t • B y).toLinearMap)) - 1) =
          tr (A y)*t + Q (t,y)*t^2 := by
  obtain ⟨R,hR,he⟩ := detTaylor (fun z : ℝ × Y => z.1)
    (fun z => A z.2 + z.1 • B z.2) continuous_fst (by fun_prop)
  let D := fun z : ℝ × Y => R z + tr (B z.2)
  let a := fun z : ℝ × Y => tr (A z.2)
  have hd : Continuous D := hR.add (tr_cont.comp (hb.comp continuous_snd))
  have hac : Continuous a := tr_cont.comp (ha.comp continuous_snd)
  have eq (t : ℝ) (y : Y) : LinearMap.det (1 + t • (A y + t • B y).toLinearMap) =
      1 + tr (A y) * t + D (t,y)*t^2 := by
    rw [he (t,y)]
    have hl : tr (A y + t • B y) = tr (A y) + t * tr (B y) := by
      unfold tr
      change LinearMap.trace ℝ (E N) ((A y).toLinearMap + t • (B y).toLinearMap) = _
      rw [map_add, map_smul, smul_eq_mul]
    unfold tr at hl
    simp only [D, hl, tr]
    ring
  let p := fun z : ℝ × Y => 1 + a z*z.1 + D z*z.1^2
  let b := fun z => Real.sqrt (p z) + 1
  have hp : Continuous p := by unfold p; fun_prop
  have hc : Continuous b := hp.sqrt.add continuous_const
  have hn : ∀ z, b z ≠ 0 := fun z => by unfold b; positivity
  refine ⟨fun z => (2*D z - a z*((a z+D z*z.1)/b z))/b z,
    ((continuous_const.mul hd).sub (hac.mul ((hac.add (hd.mul continuous_fst)).div hc hn))).div hc hn,
    fun y => ?_, ?_⟩
  · have h := coeff (A y) (B y) (fun t => D (t,y)) (by fun_prop) (fun t => eq t y)
    simp [b,p,a]
    linarith
  · have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ K, 0 < p (t,y) := by
      apply hk.eventually_forall_of_forall_eventually
      intro y _
      exact hp.continuousAt.eventually (lt_mem_nhds (by simp [p]))
    filter_upwards [h] with t ht
    intro y hy
    rw [eq]
    exact sqrtCoeff (a := tr (A y)) (r := D (t,y)) (t := t) (ht y hy)

private theorem integralSecond [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    (μ : Measure Y) [IsLocallyFiniteMeasure μ] {K : Set Y} (hk : IsCompact K)
    (A B : Y → EndE N) (ha : Continuous A) (hb : Continuous B)
    (hmin : ∀ᶠ t : ℝ in 𝓝 0, (∫ _ in K, (1 : ℝ) ∂μ) ≤
      ∫ y in K, Real.sqrt (LinearMap.det (1 + t • (A y + t • B y).toLinearMap)) ∂μ) :
    0 ≤ ∫ y in K, tr (B y + B y - A y * A y) / 2 + (tr (A y))^2 / 4 ∂μ := by
  obtain ⟨Q,hQ,h0,h⟩ := secondExpansion A B ha hb hk
  let q := fun t : ℝ => ∫ y in K, Q (t,y) ∂μ
  have hc : Continuous q := continuous_parametric_integral_of_continuous
    (f := fun t y => Q (t,y)) hQ hk
  let a := ∫ y in K, tr (A y) ∂μ
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ a*t + q t*t^2 := by
    filter_upwards [hmin,h] with t ht he
    let J := fun y => Real.sqrt (LinearMap.det (1 + t • (A y + t • B y).toLinearMap))
    have hi : IntegrableOn (fun y => tr (A y)*t) K μ :=
      ((tr_cont.comp ha).mul continuous_const).continuousOn.integrableOn_compact hk
    have hj : IntegrableOn (fun y => Q (t,y)*t^2) K μ :=
      ((hQ.comp (continuous_const.prodMk continuous_id)).mul
        continuous_const).continuousOn.integrableOn_compact hk
    have hJ : IntegrableOn J K μ := by
      have hi' : IntegrableOn (fun y => (tr (A y)*t + Q (t,y)*t^2)/2 + 1) K μ :=
        ((hi.add hj).div_const 2).add (integrableOn_const hk.measure_ne_top)
      apply hi'.congr_fun _ hk.measurableSet
      intro y hy
      dsimp only [J]
      linarith only [he y hy]
    have e : (∫ y in K, 2 * (J y - 1) ∂μ) =
        ∫ y in K, tr (A y)*t + Q (t,y)*t^2 ∂μ :=
      setIntegral_congr_fun hk.measurableSet he
    rw [integral_const_mul, integral_sub hJ (integrableOn_const hk.measure_ne_top),
      integral_add hi hj, integral_mul_const, integral_mul_const] at e
    rw [← show 2 * ((∫ y in K, J y ∂μ) - ∫ _ in K, (1 : ℝ) ∂μ) =
      a*t + q t*t^2 from e]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr ht)
  have ht : Tendsto (fun t => q t + q (-t)) (𝓝[≠] 0) (𝓝 (q 0 + q 0)) := by
    simpa [Function.comp_def, Pi.add_def] using ((hc.add (hc.comp continuous_neg)).continuousWithinAt
      (x := 0) (s := ({0} : Set ℝ)ᶜ)).tendsto
  have hp : 0 ≤ q 0 + q 0 := by
    apply ge_of_tendsto ht
    have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using
      (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
    filter_upwards [mem_nhdsWithin_of_mem_nhds hpos,
      mem_nhdsWithin_of_mem_nhds (hn.eventually hpos), self_mem_nhdsWithin] with t h₁ h₂ hne
    apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero (show t ≠ 0 from hne))
    linarith only [h₁,h₂]
  simp_rw [← h0]
  exact show 0 ≤ q 0 by linarith

open SmoothLink

private lemma chartNormal {M : Set (E N)} {P : E N → Submodule ℝ (E N)}
    {ν : E N → E N} (he : Embedded m M P) (hu : UnitNormal M P ν)
    {x : E N} (hx : x ∈ M) :
    Module.finrank ℝ (P x) = m ∧
    (∀ v ∈ P x, ⟪fderivWithin ℝ ν M x v, ν x⟫_ℝ = 0) ∧
    (∀ v ∈ P x, ∀ w ∈ P x,
      ⟪fderivWithin ℝ ν M x v, w⟫_ℝ = ⟪fderivWithin ℝ ν M x w, v⟫_ℝ) ∧
    ∀ {X : E N → E N} {F : E N → ℝ}, DifferentiableAt ℝ X x →
      DifferentiableWithinAt ℝ F M x → EqOn X (F • ν) M →
      ∀ v ∈ P x, fderiv ℝ X x v =
        F x • fderivWithin ℝ ν M x v + fderivWithin ℝ F M x v • ν x := by
  obtain ⟨D,O,p,hd,_,ho,hp,_,hc,hr⟩ := he x hx
  obtain ⟨a,ha,rfl⟩ := show x ∈ p '' D from hp.symm ▸ ⟨hx,ho⟩
  have hpa := hc.contDiffAt (hd.mem_nhds ha)
  have dp := (hpa.differentiableAt (by simp)).hasFDerivAt
  have hm (b) (hb : b ∈ D) : p b ∈ M :=
    (show p b ∈ M ∩ O from hp ▸ mem_image_of_mem p hb).1
  have hm' : ∀ᶠ b in 𝓝 a, p b ∈ M := (hd.eventually_mem ha).mono hm
  obtain ⟨g,hg,hng⟩ := hu.1 _ hx
  have dn : DifferentiableWithinAt ℝ ν M (p a) :=
    (hg.differentiableAt (by simp)).differentiableWithinAt.congr_of_eventuallyEq hng
      (hng.eq_of_nhdsWithin hx)
  have dn' := dn.hasFDerivWithinAt.comp_hasFDerivAt a dp hm'
  have norm : (fun b => ⟪(ν ∘ p) b, (ν ∘ p) b⟫_ℝ) =ᶠ[𝓝 a] fun _ => (1 : ℝ) := by
    filter_upwards [hm'] with b hb
    simp [(hu.2 _ hb).1]
  have ort (w : E m) : (fun b => ⟪(ν ∘ p) b, fderiv ℝ p b w⟫_ℝ) =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
    filter_upwards [hd.eventually_mem ha] with b hb
    rw [real_inner_comm]
    exact (hu.2 _ (hm b hb)).2 _ (by rw [← (hr b hb).2]; exact ⟨w,rfl⟩)
  have pair (v w : E m) :
      ⟪fderivWithin ℝ ν M (p a) (fderiv ℝ p a v), fderiv ℝ p a w⟫_ℝ +
      ⟪ν (p a), fderiv ℝ (fderiv ℝ p) a v w⟫_ℝ = 0 := by
    have d := ((hpa.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
    have e := (dn'.inner ℝ (d.clm_apply (hasFDerivAt_const w a))).unique
      ((hasFDerivAt_const (0 : ℝ) a).congr_of_eventuallyEq (ort w))
    simpa [fderivInnerCLM, add_comm] using DFunLike.congr_fun e v
  rw [← (hr a ha).2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj (hr a ha).1]; simp [E]
  · rintro _ ⟨v,rfl⟩
    have e := (dn'.inner ℝ dn').unique ((hasFDerivAt_const (1 : ℝ) a).congr_of_eventuallyEq norm)
    have h := DFunLike.congr_fun e v
    simp [fderivInnerCLM] at h
    linarith! [real_inner_comm (ν (p a)) (fderivWithin ℝ ν M (p a) (fderiv ℝ p a v))]
  · rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩
    have h := pair v w
    rw [hpa.isSymmSndFDerivAt (by simp) v w] at h
    linarith! [pair w v]
  · rintro X F hX hF eq _ ⟨v,rfl⟩
    have df := hF.hasFDerivWithinAt.comp_hasFDerivAt a dp hm'
    have e := (hX.hasFDerivAt.comp a dp).unique ((df.smul dn').congr_of_eventuallyEq
      (hm'.mono fun b hb => eq hb))
    exact DFunLike.congr_fun e v

private lemma traceFrame (P : E N → Submodule ℝ (E N)) (x : E N) (L : EndE N)
    (h : ∀ v, L v ∈ P x) :
    tr L = ∑ i, ⟪L (frame P x i), frame P x i⟫_ℝ := by
  let j := L.toLinearMap.codRestrict (P x) h
  change LinearMap.trace ℝ (E N) ((P x).subtype.comp j) = _
  rw [LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ (P x))]
  exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _

private def quadratic (D : EndE N) (S : G N m) :=
  let A := S.val * (D + adjoint D)
  let B := S.val * (adjoint D * D)
  tr (B + B - A*A) / 2 + tr A ^ 2 / 4

private lemma geometric {M : Set (E N)} {P : E N → Submodule ℝ (E N)}
    {ν X : E N → E N} {F : E N → ℝ} (he : Embedded m M P) (hu : UnitNormal M P ν)
    {x : E N} (hx : x ∈ M) (hX : DifferentiableAt ℝ X x)
    (hF : DifferentiableWithinAt ℝ F M x) (eq : EqOn X (F • ν) M)
    (hz : (∑ i, ⟪shape M P ν x (frame P x i), frame P x i⟫_ℝ) = 0)
    (S : G N m) (hs : ∀ v, S.val v = v - ⟪ν x,v⟫_ℝ • ν x) :
    quadratic (fderiv ℝ X x) S = ‖SmoothLink.gradient M P F x‖ ^ 2 -
      (∑ i, ‖shape M P ν x (frame P x i)‖ ^ 2) * F x ^ 2 := by
  obtain ⟨hd,hn,symm,d⟩ := chartNormal he hu hx
  let D := fderiv ℝ X x
  let A := S.val * (D + adjoint D)
  let B := S.val * (adjoint D * D)
  let L := fderivWithin ℝ ν M x
  let f := fderivWithin ℝ F M x
  have orth (v) (hv : v ∈ P x) : ⟪ν x,v⟫_ℝ = 0 := (real_inner_comm _ _).trans
    ((hu.2 x hx).2 v hv)
  have pe : P x = planeSubspace S := by
    apply Submodule.eq_of_le_of_finrank_eq _ (hd.trans S.property.2.symm)
    exact fun v hv => ⟨v, by simp [hs,orth v hv]⟩
  have mem (v) : S.val v ∈ P x := pe.symm ▸ (show S.val v ∈ planeSubspace S from ⟨v,rfl⟩)
  have lm (v) (hv : v ∈ P x) : L v ∈ P x := by
    rw [pe]
    exact ⟨L v, by change S.val (L v) = L v; rw [hs,real_inner_comm,show ⟪L v, ν x⟫_ℝ = 0 from hn v hv,zero_smul,sub_zero]⟩
  have dp (v) (hv : v ∈ P x) : D v = F x • L v + f v • ν x := d hX hF eq v hv
  have sp (u v) (hv : v ∈ P x) : ⟪S.val u,v⟫_ℝ = ⟪u,v⟫_ℝ := by
    rw [hs,inner_sub_left,real_inner_smul_left,orth v hv,mul_zero,sub_zero]
  have ap (v) (hv : v ∈ P x) : A v = (2 * F x) • L v := by
    have mm : A v - (2 * F x) • L v ∈ P x :=
      (P x).sub_mem (mem _) ((P x).smul_mem _ (lm v hv))
    have aux (w) (hw : w ∈ P x) : ⟪A v - (2 * F x) • L v,w⟫_ℝ = 0 := by
      change ⟪S.val (D v + adjoint D v) - _, w⟫_ℝ = 0
      rw [inner_sub_left, sp _ _ hw, inner_add_left, adjoint_inner_left, real_inner_comm (D w) v,
        dp v hv, dp w hw, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, orth w hw, orth v hv,
        show ⟪L w,v⟫_ℝ = ⟪L v,w⟫_ℝ from symm w hw v hv]
      ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (aux _ mm))
  have vm (i) : frame P x i ∈ P x := (stdOrthonormalBasis ℝ (P x) i).property
  have sh (i) : shape M P ν x (frame P x i) = - L (frame P x i) := by
    unfold shape project
    rw [Submodule.starProjection_eq_self_iff.mpr (vm i)]
  have ta : tr A = 0 := by
    rw [traceFrame P x A (fun v => mem _)]
    simp_rw [sh,inner_neg_left, Finset.sum_neg_distrib,neg_eq_zero] at hz
    simp_rw [fun i => ap _ (vm i),real_inner_smul_left,← Finset.mul_sum,hz,mul_zero]
  have tm (v) : (B+B-A*A) v ∈ P x := (P x).sub_mem
    ((P x).add_mem (mem _) (mem _)) (mem _)
  have entry (v) (hv : v ∈ P x) :
      ⟪(B+B-A*A) v,v⟫_ℝ = 2 * ((f v)^2 - ‖L v‖^2 * F x^2) := by
    change ⟪S.val (adjoint D (D v)) + S.val (adjoint D (D v)) - A (A v),v⟫_ℝ = _
    rw [inner_sub_left,inner_add_left,sp _ _ hv,adjoint_inner_left, dp v hv, ap v hv,
      map_smul, ap _ (lm v hv)]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, (hu.2 x hx).1, orth _ (lm v hv),
      show ⟪L v, ν x⟫_ℝ = 0 from hn v hv, show ⟪L (L v),v⟫_ℝ = ⟪L v,L v⟫_ℝ from
        symm _ (lm v hv) _ hv]
    ring
  have on : Orthonormal ℝ (frame P x) :=
    (P x).subtypeₗᵢ.orthonormal_comp_iff.mpr (stdOrthonormalBasis ℝ (P x)).orthonormal
  change tr (B+B-A*A) / 2 + tr A ^ 2 / 4 = _
  rw [ta,traceFrame P x _ tm, ← real_inner_self_eq_norm_sq]
  unfold SmoothLink.gradient
  rw [on.inner_sum]
  simp_rw [fun i => entry _ (vm i), sh,norm_neg,← Finset.mul_sum,Finset.sum_sub_distrib,
    ← Finset.sum_mul,starRingEnd_apply,star_trivial,← pow_two]
  unfold f
  ring

open private mass_formula from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.VariationDerivative
private abbrev Space (n : ℕ) := (univ : Set (E n))
private abbrev Bundle (n m : ℕ) := GrassmannBundle (Space n) m

private lemma quadratic_cont {X : E N → E N} (hx : ContDiff ℝ ∞ X) :
    Continuous (fun z : Bundle N m => quadratic (fderiv ℝ X z.1.val) z.2) := by
  have hd := (hx.continuous_fderiv (by simp)).comp
    (continuous_subtype_val.comp (continuous_fst (Y := G N m) (X := Space N)))
  have hp : Continuous (fun z : Bundle N m => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have ha := hp.mul (hd.add (adjoint.continuous.comp hd))
  have hb := hp.mul ((adjoint.continuous.comp hd).mul hd)
  exact ((tr_cont.comp ((hb.add hb).sub (ha.mul ha))).div_const 2).add
    (((tr_cont.comp ha).pow 2).div_const 4)

private lemma bundleSecond (V : Varifold (Space N) m)
    (X : VariationTest (Space N)) (hx : ContDiff ℝ ∞ X.val)
    (W : Set (E N)) (hw : IsOpen W) (hk : IsCompact (closure W))
    (hs : tsupport X.val ⊆ W)
    (Φ : ℝ → C1Diffeomorphism (Space N) (Space N))
    (h : ∀ᶠ t : ℝ in 𝓝 0, (Φ t).val.1 = (fun x => x + t • X.val x) ∧
      EqOn (Φ t).val.1 id (tsupport X.val)ᶜ ∧
      V.weight (Subtype.val ⁻¹' W) ≤ ((V.push (Φ t)).map Prod.fst) (Subtype.val ⁻¹' W)) :
    0 ≤ ∫ z, quadratic (fderiv ℝ X.val z.1.val) z.2 ∂V.val := by
  have := plane_compact N m
  have := V.property.2.2.2.1
  let U : Set (Space N) := Subtype.val ⁻¹' W
  have hu : MeasurableSet U := measurable_subtype_coe hw.measurableSet
  let L : Set (Bundle N m) := Prod.fst ⁻¹' U
  have hl : MeasurableSet L := measurable_fst hu
  let K : Set (Bundle N m) := (Subtype.val ⁻¹' closure W) ×ˢ univ
  have hc : IsCompact K :=
    (isClosed_univ.isClosedEmbedding_subtypeVal.isCompact_preimage hk).prod isCompact_univ
  have hsub : L ⊆ K := fun _ hy => ⟨subset_closure hy,trivial⟩
  let μ := V.val.restrict L
  have hm : μ.restrict K = μ := Measure.restrict_eq_self_of_ae_mem
    ((ae_restrict_mem hl).mono fun _ hy => hsub hy)
  let D := fun z : Bundle N m => fderiv ℝ X.val z.1.val
  let A := fun z : Bundle N m => z.2.val * (D z + adjoint (D z))
  let B := fun z : Bundle N m => z.2.val * (adjoint (D z) * D z)
  have hd : Continuous D := (hx.continuous_fderiv (by simp)).comp
    (continuous_subtype_val.comp continuous_fst)
  have hp : Continuous (fun z : Bundle N m => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have ha : Continuous A := hp.mul (hd.add (adjoint.continuous.comp hd))
  have hb : Continuous B := hp.mul ((adjoint.continuous.comp hd).mul hd)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := L)]
  · change 0 ≤ ∫ z, quadratic (D z) z.2 ∂μ
    rw [← hm]
    apply integralSecond μ hc A B ha hb
    filter_upwards [h] with t ht
    rw [hm]
    have hf := mass_formula V (Φ t) (tsupport X.val) U hu (fun _ hy => hs hy)
      (fun _ hy => ht.2.1 hy.2)
    have hfin : ((V.push (Φ t)).map Prod.fst) U ≠ ⊤ := by
      rw [Measure.map_apply measurable_fst hu]
      have := (GrassmannPush.push_radon V (Φ t)).2.1
      exact (lt_of_le_of_lt (measure_mono hsub) hc.measure_lt_top).ne
    have he : V.weight.real U = ∫ _z, (1 : ℝ) ∂μ := by
      change _ = ∫ _z in L, (1 : ℝ) ∂V.val
      rw [setIntegral_const, smul_eq_mul, mul_one,Measure.real,Varifold.weight,
        Measure.map_apply measurable_fst hu]
      rfl
    rw [← he]
    apply le_trans (ENNReal.toReal_mono hfin ht.2.2)
    change ((V.push (Φ t)).map Prod.fst).real U ≤ _
    rw [hf]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards with z
    have df : fderiv ℝ (Φ t).val.1 z.1.val = 1 + t • D z := by
      rw [ht.1]
      exact ((hasFDerivAt_id _).add (((hx.differentiable (by simp)) z.1.val).hasFDerivAt.const_smul t)).fderiv
    rw [df,gram_eq]
    have eg : gram t (D z) z.2 = A z + t • B z := by
      unfold gram A B
      rw [mul_add]
      congr 1
      exact comp_smul _ _ _
    rw [eg]
  · intro z hz
    rw [fderiv_of_notMem_tsupport ℝ (fun hy => hz (hs hy))]
    simp [quadratic,tr]

private lemma variation (normal : normalDeformationSpec)
    {s : Set (E N)} {V : Varifold (Space N) m} {n : Space N → E N}
    (hs : GloballyMinimizesPerimeter s) (hv : V.IsUnitBoundary s)
    (hn : IsOutwardPolar s V.weight n)
    (hr : ∀ y ∈ V.M, y.val ≠ 0 → IsSmoothSupportPoint m V.weight y)
    {M : Set (E N)} (hm : M = Subtype.val '' V.M \ {0})
    {ν : E N → E N} (hν : ∀ x ∈ M, ν x = reducedNormal V.weight n x)
    {F : E N → ℝ} {K : Set (E N)} (hk : IsCompact K) (hk0 : 0 ∉ K)
    (hz : ∀ x ∈ M, x ∉ K → F x = 0)
    (hf : ∀ x ∈ M, ∃ (f : E N → ℝ) (O : Set (E N)),
      O ∈ 𝓝 x ∧ ContDiffOn ℝ ∞ f O ∧ ∀ᶠ y in 𝓝 x, y ∈ M → f y = F y) :
    ∃ X : E N → E N, ContDiff ℝ ∞ X ∧ 0 ∉ tsupport X ∧ EqOn X (F • ν) M ∧
      0 ≤ ∫ z, quadratic (fderiv ℝ X z.1.val) z.2 ∂V.val := by
  obtain ⟨r,hrb⟩ := hk.isBounded.subset_ball 0
  let W := Metric.ball (0 : E N) r \ {0}
  have hw : IsOpen W := Metric.isOpen_ball.sdiff isClosed_singleton
  have hc : IsCompact (closure W) :=
    (Metric.isBounded_ball.subset (show W ⊆ Metric.ball (0 : E N) r from sdiff_subset)).isCompact_closure
  have hsW : K ⊆ W := fun x hx => ⟨hrb hx,fun e => hk0 ((mem_singleton_iff.mp e) ▸ hx)⟩
  have sub : Subtype.val '' V.M ∩ W ⊆ M := by
    rw [hm]
    exact fun x hx => ⟨hx.1,hx.2.2⟩
  have test : ∀ x ∈ Subtype.val '' V.M ∩ W, ∃ (f : E N → ℝ) (O : Set (E N)),
      O ∈ 𝓝 x ∧ ContDiffOn ℝ ∞ f O ∧ ∀ᶠ y in 𝓝 x, y ∈ Subtype.val '' V.M → f y = F y := by
    intro x hx
    obtain ⟨f,O,hO,hd,he⟩ := hf x (sub hx)
    refine ⟨f,O,hO,hd,?_⟩
    filter_upwards [he,hw.eventually_mem hx.2] with y hy hy' using
      fun h => hy (sub ⟨h,hy'⟩)
  obtain ⟨X,Φ,hx,ht,he,hp⟩ := normal hs.2.1 hv hn hw (subset_univ W) hk hsW
    (fun y hy hy' => hr y hy hy'.2) F (fun x h => hz x (sub h)) test
  refine ⟨X.val,hx,fun h => (ht h).2 rfl,?_,bundleSecond V X hx W hw hc ht Φ ?_⟩
  · intro x h
    change X.val x = F x • ν x
    by_cases h' : x ∈ W
    · rw [he x ⟨(hm ▸ h : x ∈ Subtype.val '' V.M \ {0}).1,h'⟩,hν x h]
    · rw [image_eq_zero_of_notMem_tsupport (fun hy => h' (ht hy)),
        hz x h (fun hy => h' (hsW hy)),zero_smul]
  · filter_upwards [hp] with t ht'
    obtain ⟨e,_,_,fix,_,hq,hbv,hch,hper⟩ := ht'
    obtain ⟨p,q⟩ := hper W hw (subset_univ W)
    refine ⟨e,fix,?_⟩
    rw [← p,← q]
    exact hs.2.2.2 W hw hc (subset_univ _) _ hq hbv hch

private lemma toSurface {s : Set (E (m+1))} {V : Varifold (Space (m+1)) m}
    {n : Space (m+1) → E (m+1)} (hs : GloballyMinimizesPerimeter s)
    (hv : V.IsUnitBoundary s) (hn : IsOutwardPolar s V.weight n)
    {M : Set (E (m+1))} (hm : M = Subtype.val '' V.M \ {0})
    (hsub : M ⊆ reducedBoundary V.weight n)
    {X : E (m+1) → E (m+1)} (hx : ContDiff ℝ ∞ X) (ht : 0 ∉ tsupport X)
    (g : E (m+1) → ℝ)
    (he : ∀ x ∈ M, ∀ S : G (m+1) m,
      (∀ v, S.val v = v - ⟪reducedNormal V.weight n x,v⟫_ℝ • reducedNormal V.weight n x) →
      quadratic (fderiv ℝ X x) S = g x) :
    (∫ z, quadratic (fderiv ℝ X z.1.val) z.2 ∂V.val) = ∫ y in M, g y ∂H (m : ℝ) := by
  classical
  have hmass := (deGiorgi isOpen_univ ⟨subset_univ s,hs.2.1,hs.2.2.1⟩ hn).2.2.1
  rw [Nat.add_sub_cancel] at hmass
  have hm' : MeasurableSet M := by
    rw [hm]
    exact (isClosed_univ.isClosedMap_subtype_val _ Measure.isClosed_support).measurableSet.diff
      (measurableSet_singleton _)
  have area : (V.weight.map Subtype.val).restrict M = (H (m : ℝ)).restrict M := by
    rw [hmass,Measure.restrict_restrict_of_subset hsub]
  rw [← area, ← integral_indicator hm',
    (MeasurableEmbedding.subtype_coe (show MeasurableSet (Space (m+1)) from .univ)).integral_map]
  obtain ⟨_,n',T,hp,hT,hproj,hV⟩ := hv
  have := (GrassmannPush.weight_radon V).2.1
  let f := fun x => (x,T x)
  have hf : AEMeasurable f V.weight := aemeasurable_id.prodMk hT
  have hq := quadratic_cont (m := m) hx
  conv_lhs => rw [hV,integral_map hf hq.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hproj,Surface.carried isOpen_univ hp, Measure.support_mem_ae] with x h1 h2 h3
  by_cases e : x.val = 0
  · rw [indicator_of_notMem (show x.val ∉ M by rw [hm]; exact fun h => h.2 e)]
    change quadratic (fderiv ℝ X x.val) (T x) = 0
    rw [e,fderiv_of_notMem_tsupport ℝ ht]
    simp [quadratic,tr]
  · have h : x.val ∈ M := by rw [hm]; exact ⟨⟨x,h3,rfl⟩,e⟩
    rw [indicator_of_mem h]
    apply he _ h (T x)
    rw [← (Reduced.independence isOpen_univ hp n hn).2,← h2.2]
    exact h1

theorem _root_.A056.coneSecondVariation_conditional
    (link : minimalLinkSpec) : coneSecondVariationSpec := by
  intro m s C hm h6 hs hv hz hc hr
  obtain ⟨T,P,ν,ne,compact,hl,eq,emb,ln,un,pol,area,geom⟩ :=
    link hm h6 hs hv hz hc hr
  refine ⟨T,P,ν,ne,compact,hl,eq,emb,ln,un,pol,area,geom,?_⟩
  rintro F ⟨K,hk,hk0,hz'⟩ hf
  obtain ⟨n,hn,hν⟩ := pol
  obtain ⟨X,hx,ht,he,h⟩ := variation normalDeformation hs hv hn hr eq
    (ν := ν) (fun x h => (hν x h).2) hk hk0 hz' hf
  apply le_of_le_of_eq h
  apply toSurface hs hv hn eq (fun x h => (hν x h).1) hx ht
  intro x hxm S hS
  rw [← (hν x hxm).2] at hS
  apply geometric emb un hxm (hx.differentiable (by simp) x) _ he _ S hS
  · obtain ⟨f,O,hO,hf',he'⟩ := hf x hxm
    apply ((hf'.contDiffAt hO).differentiableAt (by simp)).differentiableWithinAt.congr_of_eventuallyEq
    · exact (eventually_nhdsWithin_iff.mpr he').mono (fun y hy => hy.symm)
    · exact (he'.self_of_nhds hxm).symm
  · obtain ⟨r,hr',y,hy,rfl⟩ := hxm
    exact ((geom y hy).2 r hr').2.2.2.2.2

end A056.VariationDerivative

theorem _root_.«A056».«coneSecondVariation» : _root_.«A056».«coneSecondVariationSpec» :=
  @_root_.«A056».«coneSecondVariation_conditional» (@_root_.«A056».«minimalLink»)
