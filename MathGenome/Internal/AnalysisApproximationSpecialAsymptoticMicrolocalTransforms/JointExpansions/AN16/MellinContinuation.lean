import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.MellinContinuation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.MellinInterior
import Mathlib.Analysis.Complex.CauchyIntegral

open MeasureTheory Set Filter Topology Asymptotics
noncomputable section
namespace JointExpansions.AN16

private lemma convergence {f : ℝ → ℂ} {b : ℝ} {s : ℂ}
    (hf : LocallyIntegrableOn f (Ioi 0))
    (ho : f =O[𝓝[>] 0] (fun x => x ^ b))
    (hs : -b < s.re)
    (ht : IntegrableOn (fun x : ℝ => x ^ (s.re-1) * ‖f x‖) (Ioi 1)) :
    MellinConvergent f s := by
  rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi
    hf.aestronglyMeasurable]
  obtain ⟨c,hc,hi⟩ := mellin_convergent_zero_of_isBigO hf.norm.aestronglyMeasurable
    (by simpa using ho.norm_left) hs
  have he : Ioi (0 : ℝ) = Ioc 0 c ∪ Ioc c 1 ∪ Ioi 1 := by
    ext x
    simp only [mem_Ioi, mem_union, mem_Ioc]
    grind
  rw [he, integrableOn_union, integrableOn_union]
  refine ⟨⟨hi, Iff.mp integrableOn_Icc_iff_integrableOn_Ioc ?_⟩, ht⟩
  refine (hf.norm.continuousOn_mul ?_ isOpen_Ioi.isLocallyClosed).integrableOn_compact_subset
    (fun t ht => hc.trans_le ht.1) isCompact_Icc
  exact continuousOn_of_forall_continuousAt fun t ht =>
    Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt ht))

private lemma regular {f : ℝ → ℂ} {b : ℝ} {d : WithTop ℝ}
    (hf : LocallyIntegrableOn f (Ioi 0))
    (hc : ∀ z : ℂ, -b < z.re → ↑z.re < d → MellinConvergent f z)
    (s : ℂ) (hs : -b < s.re) (hd : ↑s.re < d) :
    AnalyticAt ℂ (mellinTransform f) s := by
  apply (mellinInterior f).2.1.analyticAt
  apply Complex.continuous_re.continuousAt.preimage_mem_nhds
  apply isOpen_interior.mem_nhds
  rw [mem_interior_iff_mem_nhds]
  have hu : ∀ᶠ c : ℝ in 𝓝 s.re, ↑c < d := by
    cases d with
    | top => exact Eventually.of_forall fun _ => WithTop.coe_lt_top _
    | coe r => simpa only [WithTop.coe_lt_coe] using
        (eventually_lt_nhds (WithTop.coe_lt_coe.mp hd))
  filter_upwards [eventually_gt_nhds hs, hu] with c h₁ h₂
  have hi := (mellinBridge f c).2.mpr (hc c h₁ h₂)
  have hm : AEStronglyMeasurable f logMeasure :=
    hf.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  have hw : AEStronglyMeasurable (mellinWeight c f) logMeasure :=
    (show Measurable (fun x : ℝ => Real.exp (c * Real.log x)) by fun_prop).aestronglyMeasurable.smul hm
  refine ⟨le_rfl, by simp, hm, ?_⟩
  unfold mellinNorm
  refine (eLpNorm_congr_norm_ae hw hi.aestronglyMeasurable ?_).trans_lt
    (memLp_one_iff_integrable.mpr hi)
  filter_upwards with x
  simp [mellinWeight, mellinKernel, Complex.norm_exp]

private lemma truncated {ι : Type} (q : ι → ℝ) (A : ι → ℂ) (s : ℂ)
    (hs : ∀ i, 0 < s.re + q i) (S : Finset ι) :
    HasMellin ((Ioc 0 1).indicator (fun x : ℝ => ∑ i ∈ S, A i * (x : ℂ) ^ (q i : ℂ)))
      s (∑ i ∈ S, A i / (s + q i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [HasMellin, MellinConvergent, mellin, indicator]
  | @insert i S hi ih =>
    have h := hasMellin_cpow_Ioc (q i) (s := s) (hs i)
    have ha := hasMellin_const_smul h.1 (A i)
    have e := hasMellin_add ha.1 ih.1
    rw [ha.2, ih.2, h.2] at e
    simp only [Finset.sum_insert hi]
    convert e using 1
    · ext1 x
      by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;> simp [hx]
    · simp [div_eq_mul_inv]

private lemma pole {F H : ℂ → ℂ} {p a : ℂ} (hm : MeromorphicAt F p)
    (hh : AnalyticAt ℂ H p) (he : ∀ z, F z = H z + a / (z - p)) (ha : a ≠ 0) :
    meromorphicOrderAt F p = -1 := by
  suffices meromorphicOrderAt F p = ↑(-1 : ℤ) by simpa using this
  refine (meromorphicOrderAt_eq_int_iff hm).mpr
    ⟨fun z => (z-p) * H z + a, by fun_prop, by simpa using ha, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn := sub_ne_zero.mpr (show z ≠ p from hz)
  rw [he, zpow_neg_one, smul_eq_mul]
  field_simp

theorem mellinContinuation : Expected.mellinContinuation := by
  intro n q A b d f hq hb hd hf ho ht
  let P := fun x : ℝ => ∑ i, A i * (x : ℂ) ^ (q i : ℂ)
  let T := (Ioc 0 1).indicator P
  let g := fun x => f x - T x
  have hl : LocallyIntegrableOn g (Ioi 0) := by
    apply hf.sub
    apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
    intro K hK hcomp
    apply IntegrableOn.indicator _ measurableSet_Ioc
    apply ContinuousOn.integrableOn_compact hcomp
    unfold P
    refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_
    exact continuousOn_of_forall_continuousAt fun x hx =>
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt (hK hx)))
  have hog : g =O[𝓝[>] 0] (fun x => x ^ b) := by
    refine ho.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x hx hx'
    have hm : x ∈ Ioc (0 : ℝ) 1 := ⟨hx, le_of_lt hx'⟩
    simp [g,T,P,hm]
  have hc : ∀ z : ℂ, -b < z.re → ↑z.re < d → MellinConvergent g z := by
    intro z hz hzd
    apply convergence hl hog hz
    refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mp (ht _ hzd)
    intro x hx
    have hn : x ∉ Ioc (0 : ℝ) 1 := fun h => (not_lt.mpr h.2) hx
    simp [g,T,hn]
  let R := mellinTransform g
  let D := fun i (z : ℂ) => A i / (z + q i)
  let F := fun z => R z + ∑ i, D i z
  have hm : MeromorphicOn F {z | -b < z.re ∧ ↑z.re < d} := by
    intro z hz
    apply (regular hl hc z hz.1 hz.2).meromorphicAt.add
    exact MeromorphicAt.fun_sum (G := D) fun i _ => by unfold D; fun_prop
  have ha (S : Finset (Fin (n+1))) (z : ℂ) (hz : -b < z.re) (hzd : ↑z.re < d)
      (hne : ∀ i ∈ S, z ≠ -(q i : ℂ)) :
      AnalyticAt ℂ (fun w => R w + ∑ i ∈ S, D i w) z := by
    apply (regular hl hc z hz hzd).add
    apply Finset.analyticAt_fun_sum (f := D)
    intro i hi
    have hn : z + (q i : ℂ) ≠ 0 := mt eq_neg_of_add_eq_zero_left (hne i hi)
    unfold D
    fun_prop
  refine ⟨F, ?_, hm, fun z hz hzd hn => ha _ z hz hzd fun i _ => hn i, ?_⟩
  · intro z hz hzd
    have hg := hc z (lt_trans (neg_lt_neg (hb 0)) hz) hzd
    have hT := truncated q A z (fun i => by
      have := hq.monotone (Fin.zero_le i)
      linarith) Finset.univ
    have he := hasMellin_add hg hT.1
    have ef : (fun x => g x + T x) = f := by ext1 x; simp [g]
    change HasMellin (fun x => g x + T x) z _ at he
    rw [ef, hT.2] at he
    refine ⟨he.1, ?_⟩
    unfold F R D
    rw [(mellinBridge f z).1, (mellinBridge g z).1, he.2]
  · intro i
    let p := -(q i : ℂ)
    let S := Finset.univ.erase i
    let H := fun z => R z + ∑ j ∈ S, D j z
    have hp : -b < p.re := by simpa [p] using neg_lt_neg (hb i)
    have hpd : ↑p.re < d := by
      apply lt_of_le_of_lt _ hd
      rw [WithTop.coe_le_coe]
      simpa [p] using neg_le_neg (hq.monotone (Fin.zero_le i))
    have hh : AnalyticAt ℂ H p := by
      apply ha S p hp hpd
      intro j hj h
      exact (Finset.mem_erase.mp hj).1 (hq.injective (Complex.ofReal_injective (neg_injective h))).symm
    have he : ∀ z, F z = H z + A i / (z - p) := by
      intro z
      unfold F H S p
      rw [sub_neg_eq_add, add_assoc, ← Finset.sum_erase_add _ (fun j => D j z) (Finset.mem_univ i)]
    refine ⟨⟨H, hh, he⟩, pole (hm p ⟨hp,hpd⟩) hh he, ?_⟩
    intro h
    have e : F = H := funext fun z => by simp [he z, h]
    rw [e]
    exact hh
end JointExpansions.AN16
