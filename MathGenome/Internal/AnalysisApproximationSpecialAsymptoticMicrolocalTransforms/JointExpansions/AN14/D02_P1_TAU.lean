import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D02_P1_TAU
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.D02_PAINLEVE_PROPERTY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.PoleData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.HamiltonianI
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.TauPrimitive
import Mathlib.Analysis.Meromorphic.NormalForm
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Topology Set
namespace JointExpansions.AN14.Painleve
open Spec (energyAlongI)
open private orderI leading D powerD splitGerm atCenter from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.PoleData

variable {p : Parameters} {a : ℂ} {q : ℂ → ℂ}

private lemma regularEnergy (hq : AnalyticAt ℂ q a) :
    AnalyticAt ℂ (energyAlongI q) a := by
  unfold energyAlongI Specs.JointExpansions.AN14.hamiltonianI
  fun_prop

private lemma chainI (hq : AnalyticAt ℂ q a)
    (he : deriv (deriv q) a = 6 * q a ^ 2 + a) :
    HasDerivAt (energyAlongI q) (-q a) a :=
  hasDerivAt_hamiltonianI (p := deriv q) hq.differentiableAt.hasDerivAt
    (he ▸ hq.deriv.differentiableAt.hasDerivAt)

private lemma localEnergy : Spec.localI := by
  intro p a q h
  let H := energyAlongI q
  have hm : MeromorphicAt H a := by
    have hq := h.2.1
    have hd := hq.deriv
    unfold H energyAlongI Specs.JointExpansions.AN14.hamiltonianI
    fun_prop
  have he : deriv (deriv q) =ᶠ[𝓝[≠] a] fun t => 6 * q t ^ 2 + t := by
    filter_upwards [h.2.2] with t ht
    simpa [rhs,A,B,C] using ht.2
  have hd : ∀ᶠ t in 𝓝[≠] a, HasDerivAt H (-q t) t := by
    filter_upwards [he,h.2.1.eventually_analyticAt] with t ht ha using chainI ha ht
  have ed : deriv H =ᶠ[𝓝[≠] a] fun t => -q t := hd.mono fun _ ht => ht.deriv
  have iffPole : ¬ RegularGerm H a ↔ meromorphicOrderAt q a < 0 := by
    constructor
    · intro hn
      by_contra! ho
      obtain ⟨g,hg,eg⟩ := h.2.1.meromorphicOrderAt_nonneg_iff.mp ho
      apply hn
      refine ⟨energyAlongI g,regularEnergy hg,?_⟩
      filter_upwards [eg,eg.nhdsNE_deriv] with t et dt
      simp only [H,energyAlongI,et,dt]
    · rintro ho ⟨g,hg,eg⟩
      have e := ed.symm.trans eg.nhdsNE_deriv
      rw [meromorphicOrderAt_fun_neg,meromorphicOrderAt_congr e] at ho
      exact ho.not_ge hg.deriv.meromorphicOrderAt_nonneg
  refine ⟨hm,fun ha => chainI ha (atCenter (h := fun t => 6 * q t ^ 2 + t) ha.deriv.deriv (by fun_prop) he),hd,iffPole,?_⟩
  intro ho
  have neg : meromorphicOrderAt H a < 0 :=
    lt_of_not_ge fun hn => iffPole.mpr ho (hm.meromorphicOrderAt_nonneg_iff.mp hn)
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp neg.ne_top
  have hn' : n < 0 := by exact_mod_cast (hn.trans_lt neg)
  have eo := meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast hn'.ne) hn.symm
  rw [meromorphicOrderAt_congr ed, ← meromorphicOrderAt_fun_neg, orderI p h ho] at eo
  have en : n - 1 = -2 := by
    apply WithTop.coe_eq_coe.mp
    simpa using eo.symm
  have eH : meromorphicOrderAt H a = ↑(-1:ℤ) := by rw [← hn, show n = -1 by omega]
  refine ⟨poleData p a q h ho,by simpa using eH,?_⟩
  obtain ⟨g,hg,_,eg⟩ := (meromorphicOrderAt_eq_int_iff hm).mp eH
  change H =ᶠ[𝓝[≠] a] fun t => (t-a)^(-1:ℤ)*g t at eg
  obtain ⟨f,hf,hf1,ef⟩ := leading p h ho
  have e : D a (-1) g a = -f a := by
    apply atCenter (h := fun t => -f t) (by unfold D; fun_prop) (by fun_prop)
    filter_upwards [eg.nhdsNE_deriv,powerD (-1) hg,ed,ef,self_mem_nhdsWithin] with t et dt ht ft nt
    change deriv H t = deriv (fun z => (z-a)^(-1:ℤ)*g z) t at et
    rw [et,dt.deriv,show (-1:ℤ)-1 = -2 by decide,ft,← mul_neg] at ht
    exact mul_left_cancel₀ (zpow_ne_zero (-2:ℤ) (sub_ne_zero.mpr nt)) ht
  have hg1 : g a = 1 := by simpa [D,hf1] using e
  obtain ⟨r,hr,er⟩ := splitGerm hg
  refine ⟨r,hr,?_⟩
  filter_upwards [eg,self_mem_nhdsWithin] with t ht nt
  change H t = _
  have hw : t-a ≠ 0 := sub_ne_zero.mpr nt
  rw [ht,er t,hg1,zpow_neg_one]
  field_simp

private lemma extendI {b : ℂ} {y : ℂ → ℂ} (hy : RegularAt .I p b y) :
    ∃ q, q =ᶠ[𝓝 b] y ∧ ∀ a, MeromorphicSolutionAt .I p a q := by
  obtain ⟨u,⟨F,hb,hF⟩,_⟩ := painlevePlane .I (.inl rfl) p b y hy
  let q := fun t => toMeromorphicNFAt (F t) t t
  have eq : ∀ a, q =ᶠ[𝓝[≠] a] F a := by
    intro a
    have hm : MeromorphicAt (F a) a := (hF a).1
    filter_upwards [hm.eventually_analyticAt,
      (hF a).2.2.filter_mono nhdsWithin_le_nhds] with t ht et
    have e : F a =ᶠ[𝓝[≠] t] F t := et
    have v := (toMeromorphicNFAt_eventuallyEq_nhds_congr e).eq_of_nhds
    rw [toMeromorphicNFAt_eq_self.mpr ht.meromorphicNFAt] at v
    exact v.symm
  have start : q =ᶠ[𝓝 b] y := by
    apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE ((eq b).trans hb)
    have e : F b =ᶠ[𝓝[≠] b] y := hb
    have v := (toMeromorphicNFAt_eventuallyEq_nhds_congr e).eq_of_nhds
    rw [toMeromorphicNFAt_eq_self.mpr hy.1.meromorphicNFAt] at v
    exact v
  have mq : ∀ t, MeromorphicAt q t := fun t => (hF t).1.congr (eq t).symm
  let R := fun t => deriv (deriv q) t - (6 * q t ^ 2 + t)
  have mr : MeromorphicOn R univ := by
    intro t _
    have m := mq t
    have d := m.deriv.deriv
    unfold R
    fun_prop
  have zero : meromorphicOrderAt R b = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [start,start.deriv.deriv,hy.2] with t ht hd he
    simp [R,ht,hd,he.2,rhs,A,B,C]
  refine ⟨q,start,fun a => ⟨mem_univ _,mq a,?_⟩⟩
  have h := mr.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (mem_univ b) (mem_univ a) zero
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp h] with t ht
  exact ⟨by simp [ordinary,base,exceptional], by simpa [rhs,A,B,C] using sub_eq_zero.mp ht⟩

private lemma planeTau (h : ∀ a, MeromorphicSolutionAt .I p a q) : Spec.planeTauI q := by
  have pole := fun a => (localEnergy p a q (h a)).2.2.2
  have unit : UnitResiduePoles (energyAlongI q) := fun a ha =>
    ((pole a).2 ((pole a).1.mp ha)).2.2
  obtain ⟨f,hf,hz,hs,hu⟩ := tauPrimitive _ unit
  refine ⟨f,hf,fun a => (hz a).trans (pole a).1,hs,?_⟩
  rintro g hg hn ⟨b,hb⟩
  apply hu g
  refine ⟨hg,hn,fun a => ?_⟩
  let R := fun t => deriv g t / g t - energyAlongI q t
  have mr : MeromorphicOn R univ := by
    intro t _
    have ht := hg.analyticAt t
    exact (ht.deriv.meromorphicAt.div ht.meromorphicAt).sub (localEnergy p t q (h t)).1
  have zero : meromorphicOrderAt R b = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (hb.mono fun _ ht => sub_eq_zero.mpr ht)
  have za := mr.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (mem_univ b) (mem_univ a) zero
  exact (meromorphicOrderAt_eq_top_iff.mp za).mono fun _ ht => sub_eq_zero.mp ht

theorem p1Tau : Spec.p1Tau := by
  refine ⟨localEnergy,realizePole,fun _ _ h => planeTau h,?_⟩
  intro p b y hy
  obtain ⟨q,e,h⟩ := extendI hy
  exact ⟨q,e,h,planeTau h⟩

end JointExpansions.AN14.Painleve
