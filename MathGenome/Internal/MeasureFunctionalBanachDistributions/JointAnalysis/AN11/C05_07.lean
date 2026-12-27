import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C05_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BesovCharts
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C05_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.FlatJetKernel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.ZeroExtension
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.LastJetLift

import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SmoothJets
noncomputable section
open Set TopologicalSpace MeasureTheory Filter P102.U4 P102.Trace
open scoped ENNReal ContDiff Topology
namespace JointAnalysis.AN11

theorem smoothRange_conditional (ha : Expected.smoothAtlasExists) (hj : Expected.smoothJets) :
    Expected.smoothRange := ⟨ha,hj⟩

theorem lipschitzCriterion_conditional : Expected.lipschitzCriterion := zeroExtension_criterion

theorem halfJetCriterion_conditional : Expected.halfJetCriterion := by
  intro n m 𝕜 _ p _ hm hp T hT u
  have h := zeroExtension_criterion (halfSpace n) (.inr rfl) m hm p hp u
  exact ⟨(flatJetKernel hm hp T hT u).trans h.symm,h⟩

theorem smoothZeroCriterion {n m : ℕ} (hm : 1 ≤ m) (Ω : Opens (Space (n+1)))
    (hs : IsBoundedSmoothOpen (n := n) Ω) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : Sobolev ℂ Ω m p) :
    u ∈ sobolevZeroSubmodule ℂ Ω m p ↔ ∃ w : Sobolev (d := n+1) ℂ ⊤ m p,
      sobolevUnderlying w = lpZeroExtension Ω p (sobolevUnderlying u) := by
  apply zeroExtension_criterion Ω (.inl _) m hm p hp u
  refine ⟨hs.1,hs.2.1,fun y hy => ?_⟩
  obtain ⟨C,hC,-⟩ := hs.2.2 y hy
  exact ⟨C,hC⟩

namespace IntervalJets
open Ordinary P102.Sobolev.Geometry P102.Sobolev.Extension
variable {m : ℕ} {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ}

lemma lowerMap (Ω : Opens (Space 1)) (j : Fin m) :
    ∃ D : Sobolev 𝕜 Ω m p →L[𝕜] Sobolev 𝕜 Ω 1 p,
      ∀ u, sobolevUnderlying (D u) = sobolevDerivative u (normalIndex 0 j) := by
  have hj : (normalIndex 0 j).val.card < m := by
    simp [normalIndex,Expected.normalIndexValue]
  choose f hf using fun u : Sobolev 𝕜 Ω m p => Jet.lower u _ hj
  let L : Sobolev 𝕜 Ω m p →ₗ[𝕜] Sobolev 𝕜 Ω 1 p :=
    { toFun := f
      map_add' := by
        intro u v
        apply P102.U4.sobolevUnderlying_injective
        change sobolevUnderlying (f _) = sobolevUnderlying (f u) + sobolevUnderlying (f v)
        simp only [hf]
        rfl
      map_smul' := by
        intro c u
        apply P102.U4.sobolevUnderlying_injective
        change sobolevUnderlying (f _) = c • sobolevUnderlying (f u)
        simp only [hf]
        rfl }
  refine ⟨L.mkContinuous (Fintype.card (SobolevIndex 1 1)) ?_,hf⟩
  intro u
  rw [P102.U4.sobolev_norm, P102.U4.sobolev_norm, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro α _
  rw [Jet.next_eq u _ hj (L u) (hf u) α]
  exact Finset.single_le_sum (fun i _ => norm_nonneg (sobolevDerivative u i)) (Finset.mem_univ _)

lemma evalMap (hab : a < b) :
    ∃ J : Sobolev 𝕜 (domain a b) m p →L[𝕜] Values m 𝕜,
      ∀ u (j : Fin m), ∃ f : ℝ → 𝕜, AbsolutelyContinuousOnInterval f a b ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          sobolevDerivative u (normalIndex 0 j) (linePoint t) = f t) ∧
        ∀ i, J u i j = f (endpt a b i) := by
  let e := verticalLine.trans lineIsometry
  have hΩ : IsLipschitzOpen (geometricOpen e (domain a b) : Set (GraphPieces.Ambient 0)) := by
    have h := interval_union_lipschitz (fun _ : Fin 1 => a) (fun _ => b) (fun _ => hab)
      (by
        rintro (i|i) (k|k) h
        · exact congrArg Sum.inl (Subsingleton.elim _ _)
        · exact (hab.ne h).elim
        · exact (hab.ne' h).elim
        · exact congrArg Sum.inr (Subsingleton.elim _ _))
      (fun i k h => (h (Subsingleton.elim _ _)).elim)
    rw [iUnion_const] at h
    exact h
  obtain ⟨_,_,_,_,_,hE⟩ := lipschitz_extension 0 e (domain a b) hΩ
  obtain ⟨E,_,hr,_⟩ := hE 𝕜 p
  choose D hD using fun j : Fin m => lowerMap (𝕜 := 𝕜) (p := p) (domain a b) j
  refine ⟨ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (wholeLineEvaluation (endpt a b i)).comp (E.comp (D j)), fun u j =>
    ⟨wholeLineRepresentative (E (D j u)), (wholeLineRepresentative_spec _).2.1 a b, ?_, fun _ => rfl⟩⟩
  rw [← hD]
  filter_upwards [linePoint_ae_restrict (hr (D j u)),
    ae_restrict_of_ae (s := Ioo a b) (wholeLineRepresentative_spec (E (D j u))).1] with t ht ht'
  exact ht.symm.trans ht'

lemma basisFunction (F : ℝ → ℝ) (hF : Last.Smooth F) (hc : HasCompactSupport F) :
    ∃ u : Sobolev 𝕜 (domain a b) m p,
      (∀ᵐ t ∂volume.restrict (Ioo a b), sobolevUnderlying u (linePoint t) = F t • (1 : 𝕜)) ∧
      ∀ j : Fin m, ∀ᵐ t ∂volume.restrict (Ioo a b),
        sobolevDerivative u (normalIndex 0 j) (linePoint t) = iteratedDeriv j.val F t • (1 : 𝕜) := by
  let f : Boundary 0 → 𝕜 := fun _ => 1
  have h : HasCompactSupport (Last.tensor F f) :=
    (hc.comp_homeomorph lineIsometry.symm.toHomeomorph).smul_right
  let φ : WholeTests 1 𝕜 := ⟨Last.tensor F f, Last.smoothTensor hF contDiff_const, h, subset_univ _⟩
  obtain ⟨U,hU⟩ := smoothTest_hasSobolevRepresentative m p φ
  let Ω := domain a b
  let u := restrictWholeSobolev Ω U
  have he (β : SobolevIndex 1 m) :
      sobolevDerivative u β =ᵐ[volume.restrict Ω] multiPartial (φ : Space 1 → 𝕜) β.val :=
    (restrictWholeLp_ae Ω _).trans ((hU β).filter_mono (ae_mono Measure.restrict_le_self))
  have hz := he (zeroSobolevIndex 1 m)
  simp only [zeroSobolevIndex,multiPartial,Multiset.sort_zero,partialWord] at hz
  refine ⟨u, linePoint_ae_restrict (Ω := Ω) hz, fun j => ?_⟩
  have hj := he (normalIndex 0 j)
  change _ =ᵐ[_] multiPartial (Last.tensor F f) (Multiset.replicate j.val (Fin.last 0)) at hj
  rw [Last.normal hF (show Last.Smooth f from contDiff_const)] at hj
  exact linePoint_ae_restrict (Ω := Ω) hj

lemma sumRep {ι : Type} [Fintype ι] (v : ι → Sobolev 𝕜 (domain a b) m p) (f : ι → ℝ → 𝕜)
    (h : ∀ i, ∀ᵐ t ∂volume.restrict (Ioo a b), sobolevUnderlying (v i) (linePoint t) = f i t) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), sobolevUnderlying (∑ i, v i) (linePoint t) = ∑ i, f i t := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact linePoint_ae_restrict (Ω := domain a b) (Lp.coeFn_zero 𝕜 p _)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [linePoint_ae_restrict (Ω := domain a b)
      (Lp.coeFn_add (sobolevUnderlying (v i)) (sobolevUnderlying (∑ k ∈ s, v k))), h i, ih]
      with t ht hi' hs
    exact ht.trans (congrArg₂ (· + ·) hi' hs)

def cut (hab : a < b) (i : Fin 2) : ContDiffBump (endpt a b i) :=
  ⟨(b-a)/6,(b-a)/3,by linarith,by linarith⟩

def monomial (hab : a < b) (i : Fin 2) (k : ℕ) (t : ℝ) :=
  cut hab i t * ((k.factorial : ℝ)⁻¹ * (t-endpt a b i)^k)

lemma atEnd (hab : a < b) (i l : Fin 2) (k j : ℕ) :
    iteratedDeriv j (monomial hab i k) (endpt a b l) =
      if l = i then (if j = k then 1 else 0) else 0 := by
  by_cases h : l = i
  · subst l
    have he : monomial hab i k =ᶠ[𝓝 (endpt a b i)] fun t =>
        (k.factorial : ℝ)⁻¹ * (t-endpt a b i)^k := by
      filter_upwards [(cut hab i).eventuallyEq_one] with t ht
      simp [monomial, ht]
    rw [he.iteratedDeriv_eq j, iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_sub_const (f := fun t : ℝ => t^k)]
    simp only [sub_self, iteratedDeriv_fun_pow_zero]
    simp only [ite_true]
    split <;> simp [Nat.factorial_ne_zero]
  · have hout : (cut hab i).rOut < dist (endpt a b l) (endpt a b i) := by
      fin_cases i <;> fin_cases l <;> simp_all [cut,endpt,Real.dist_eq] <;>
        cases le_total a b <;> grind [abs_le, le_abs_self, neg_le_abs]
    have he : monomial hab i k =ᶠ[𝓝 (endpt a b l)] fun _ => 0 := by
      filter_upwards [(continuousAt_id.dist (continuousAt_const (y := endpt a b i))).eventually (lt_mem_nhds hout)] with t ht
      change (cut hab i).rOut < dist t _ at ht
      rw [monomial,(cut hab i).zero_of_le_dist ht.le,zero_mul]
    rw [he.iteratedDeriv_eq j, ite_eq_right h]
    cases j <;> simp

end IntervalJets
open IntervalJets Ordinary

theorem intervalJets_conditional : Expected.intervalJets := by
  intro 𝕜 _ a b hab m hm p _ hp
  obtain ⟨J,hJ⟩ := evalMap (𝕜 := 𝕜) (m := m) (p := p) hab
  refine ⟨J,hJ,?_⟩
  have hs (i : Fin 2) (k : Fin m) : Last.Smooth (monomial hab i k.val) :=
    (cut hab i).contDiff.mul (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow _))
  have hc (i : Fin 2) (k : Fin m) : HasCompactSupport (monomial hab i k.val) :=
    (cut hab i).hasCompactSupport.mul_right
  choose V hV hder using fun i k =>
    basisFunction (𝕜 := 𝕜) (a := a) (b := b) (p := p) (m := m) _ (hs i k) (hc i k)
  have hv (i : Fin 2) (k : Fin m) (l : Fin 2) (j : Fin m) :
      J (V i k) l j = if l = i then (if j = k then 1 else 0) else 0 := by
    obtain ⟨f,hf,hrep,hval⟩ := hJ (V i k) j
    have he : f =ᵐ[volume.restrict (Ioo a b)]
        (fun t => iteratedDeriv j.val (monomial hab i k.val) t • (1 : 𝕜)) :=
      EventuallyEq.trans (EventuallyEq.symm hrep) (hder i k j)
    have hf' : ContinuousOn f (Icc a b) := by simpa [uIcc_of_le hab.le] using hf.continuousOn
    have hg := ((Last.smoothIter (hs i k) j.val).continuous.smul (continuous_const (y := (1 : 𝕜))))
    have heq := (Measure.eqOn_open_of_ae_eq he isOpen_Ioo
      (hf'.mono Ioo_subset_Icc_self) hg.continuousOn).of_subset_closure hf' hg.continuousOn
        Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
    have hl : endpt a b l ∈ Icc a b := by unfold endpt; split <;> simp [hab.le]
    rw [hval l, heq hl]
    simp only [atEnd, Fin.val_inj]
    split_ifs <;> simp
  let L : Values m 𝕜 →L[𝕜] Sobolev 𝕜 (domain a b) m p :=
    ∑ i : Fin 2, ∑ k : Fin m, ((ContinuousLinearMap.proj k : (Fin m → 𝕜) →L[𝕜] 𝕜).comp
      (ContinuousLinearMap.proj i : Values m 𝕜 →L[𝕜] (Fin m → 𝕜))).smulRight (V i k)
  have hL (g : Values m 𝕜) : L g = ∑ i, ∑ k, g i k • V i k := by
    simp [L]
  refine ⟨L, fun i => cut hab i, fun i =>
    ⟨(cut hab i).contDiff,(cut hab i).hasCompactSupport,(cut hab i).eventuallyEq_one⟩,?_,?_⟩
  · rw [ContDiffBump.tsupport_eq,ContDiffBump.tsupport_eq]
    apply Metric.closedBall_disjoint_closedBall
    simp [cut,endpt,Real.dist_eq, abs_of_neg (sub_neg.mpr hab)]
    linarith
  intro g
  rw [hL]
  constructor
  · funext l j
    simp [map_sum,Finset.sum_apply,hv]
    fin_cases l <;> simp
  · apply sumRep
    intro i
    simp only [taylor,Finset.smul_sum]
    apply sumRep
    intro k
    filter_upwards [linePoint_ae_restrict (Ω := domain a b)
      (Lp.coeFn_smul (g i k) (sobolevUnderlying (V i k))), hV i k] with t ht ht'
    refine ht.trans ?_
    simp only [Pi.smul_apply,ht',monomial,mul_smul]
    rw [smul_comm (g i k),smul_comm (g i k)]
    simp

end JointAnalysis.AN11

namespace JointAnalysis.AN11.CollarKernel
open Specs.JointAnalysis.AN11.BesovCharts
open private BesovCharts.localize_diff BesovCharts.chain BesovCharts.cutD BesovCharts.cutJ
  BesovCharts.localize_prod BesovCharts.basisVec from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BesovCharts
open BesovCharts
variable {d m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
abbrev Whole (d m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  Sobolev ℂ (⊤ : Opens (Space d)) m p
abbrev EL (d : ℕ) (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (Space d))
def Conv (p : ℝ≥0∞) [Fact (1 ≤ p)] (F : ℕ → Space d → ℂ) :=
  ∃ (v : ℕ → EL d p) (u : EL d p), Tendsto v atTop (𝓝 u) ∧ ∀ i, ⇑(v i) =ᵐ[volume] F i

lemma Conv.add {F G : ℕ → Space d → ℂ} (h : Conv p F) (k : Conv p G) :
    Conv p (fun i => F i + G i) := by
  obtain ⟨v,u,hv,he⟩ := h
  obtain ⟨w,t,hw,hf⟩ := k
  exact ⟨_,_,hv.add hw,fun i => (Lp.coeFn_add _ _).trans ((he i).add (hf i))⟩

lemma word_add {f g : Space d → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (l : List (Fin d)) : partialWord (f+g) l = partialWord f l + partialWord g l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    simp only [partialWord, ih, fderiv_add ((partialWord_contDiff hf l).differentiable (by simp) x)
      ((partialWord_contDiff hg l).differentiable (by simp) x), _root_.add_apply,
      Pi.add_apply]

lemma smoothSum {ι : Type} (s : Finset ι) (f : ι → Space d → ℂ)
    (h : ∀ i, ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ (∑ i ∈ s, f i) := by
  rw [show (∑ i ∈ s, f i) = fun x => ∑ i ∈ s, f i x by ext; simp]
  exact ContDiff.sum (fun i _ => h i)

lemma convSum {ι : Type} (l : List (Fin d)) (s : Finset ι) (F : ι → ℕ → Space d → ℂ)
    (hs : ∀ k i, ContDiff ℝ ∞ (F k i))
    (h : ∀ k, Conv p (fun i => partialWord (F k i) l)) :
    Conv p (fun i => partialWord (∑ k ∈ s, F k i) l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : partialWord (0 : Space d → ℂ) l = 0 := by
      clear h
      induction l with
      | nil => rfl
      | cons k l ih => rw [partialWord,ih]; simp [Pi.zero_def]
    simp only [Finset.sum_empty,hz]
    exact ⟨fun _ => 0,0,tendsto_const_nhds,fun _ => Lp.coeFn_zero _ _ _⟩
  | @insert k s hk ih =>
    have he (i) := word_add (hs k i) (smoothSum s (fun j => F j i) (fun j => hs j i)) l
    simp only [Finset.sum_insert hk, he]
    exact (h k).add ih

lemma coord (i : Fin d) : coordinateVector d i = BesovCharts.basisVec i := by
  simp [coordinateVector,BesovCharts.basisVec]

lemma convChart (a : Transition d) (F : ℕ → Space d → ℂ) (hs : ∀ i, ContDiff ℝ ∞ (F i))
    (l : List (Fin d))
    (h : ∀ r : List (Fin d), r.length ≤ l.length → Conv p (fun i => partialWord (F i) r)) :
    Conv p (fun i => partialWord (a.localize (F i)) l) := by
  induction l using List.reverseRecOn generalizing a F with
  | nil =>
    obtain ⟨v,u,hv,he⟩ := h [] le_rfl
    obtain ⟨T,hT⟩ := exists_operator a p
    exact ⟨_,_,(T.continuous.tendsto u).comp hv, fun i =>
      (hT (v i)).trans (localize_congr a (he i))⟩
  | append_singleton l j ih =>
    let G (k : Fin d) (i : ℕ) := partialWord (F i) [k]
    have hg (k i) : ContDiff ℝ ∞ (G k i) := partialWord_contDiff (hs i) _
    have eq (i) : partialWord (a.localize (F i)) [j] =
        (BesovCharts.cutD a j).localize (F i) + ∑ k, (BesovCharts.cutJ a j k).localize (G k i) := by
      funext x
      simp only [partialWord,G,coord,Pi.add_apply,Finset.sum_apply]
      exact BesovCharts.chain a (hs i) j x
    have ha := ih (BesovCharts.cutD a j) F hs (fun r hr => h r (by simp; omega))
    have hb := convSum l Finset.univ (fun k i => (BesovCharts.cutJ a j k).localize (G k i))
      (fun k i => BesovCharts.localize_diff _ (hg k i)) (fun k => ih _ _ (hg k) (by
        intro r hr
        simpa only [partialWord_append] using h (r ++ [k]) (by simp [hr])))
    have hw (i) := word_add (BesovCharts.localize_diff (BesovCharts.cutD a j) (hs i))
      (smoothSum Finset.univ _ (fun k => BesovCharts.localize_diff (BesovCharts.cutJ a j k) (hg k i))) l
    simp only [partialWord_append,eq,hw]
    exact ha.add hb

lemma convTop (F : ℕ → Space d → ℂ) (f : Space d → ℂ) :
    (∃ (v : ℕ → EL d p) (u : EL d p), Tendsto v atTop (𝓝 u) ∧
      (∀ i, ⇑(v i) =ᵐ[volume] F i) ∧ ⇑u =ᵐ[volume] f) ↔
    (∃ (v : ℕ → DomainLp (d := d) ℂ ⊤ p) (u : DomainLp (d := d) ℂ ⊤ p),
      Tendsto v atTop (𝓝 u) ∧ (∀ i, ⇑(v i) =ᵐ[volume] F i) ∧ ⇑u =ᵐ[volume] f) := by
  let P (μ : Measure (Space d)) : Prop :=
    ∃ (v : ℕ → Lp ℂ p μ) (u : Lp ℂ p μ), Tendsto v atTop (𝓝 u) ∧
      (∀ i, ⇑(v i) =ᵐ[volume] F i) ∧ ⇑u =ᵐ[volume] f
  change P volume ↔ P (volume.restrict Set.univ)
  rw [Measure.restrict_univ]

lemma ambient (hp : p ≠ ⊤) (a : Transition d) (u : Whole d m p) :
    ∃ w : Whole d m p, ⇑(sobolevUnderlying w) =ᵐ[volume] a.localize (sobolevUnderlying u) := by
  obtain ⟨φ,v,hφ,_,ht⟩ := sobolev_wholeSpaceDensity m p hp u
  have hv (β : SobolevIndex d m) :
      Tendsto (fun i => sobolevDerivative (v i) β) atTop (𝓝 (sobolevDerivative u β)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i =>
      Finset.single_le_sum (f := fun γ => ‖sobolevDerivative (v i) γ - sobolevDerivative u γ‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ β)) ht
  let F (i : ℕ) := (φ i : Space d → ℂ)
  have hs (i) : ContDiff ℝ ∞ (F i) := (φ i).contDiff
  have hconv (l : List (Fin d)) (hl : l.length ≤ m) :
      Conv p (fun i => partialWord (F i) l) := by
    let β : SobolevIndex d m := ⟨l, by simpa using hl⟩
    obtain ⟨w,t,hw,he,_⟩ := (convTop (p := p) (fun i => multiPartial (F i) β.val)
      (sobolevDerivative u β)).mpr ⟨_,_,hv β,fun i => hφ i β,EventuallyEq.rfl⟩
    refine ⟨w,t,hw,fun i => ?_⟩
    have e : multiPartial (F i) β.val = partialWord (F i) l :=
      partialWord_perm (hs i) (Multiset.coe_eq_coe.mp (by rw [Multiset.sort_eq]))
    exact (he i).trans (EventuallyEq.of_eq e)
  let ψ (i : ℕ) : WholeTests d ℂ :=
    ⟨a.localize (F i),BesovCharts.localize_diff a (hs i),by
      rw [BesovCharts.localize_prod]
      exact a.compact.mul_right,subset_univ _⟩
  choose W hW using fun i => smoothTest_hasSobolevRepresentative m p (ψ i)
  let z := zeroSobolevIndex d m
  obtain ⟨w,t,hw,he,hf⟩ := (convTop (p := p) F (sobolevUnderlying u)).mpr
    ⟨_,_,hv z,fun i => by simpa [z,zeroSobolevIndex,multiPartial,partialWord,F] using hφ i z,
      EventuallyEq.rfl⟩
  obtain ⟨T,hT⟩ := exists_operator a p
  obtain ⟨y,b,hy,hey,hb⟩ := (convTop (p := p) (fun i => a.localize (F i))
    (a.localize (sobolevUnderlying u))).mp ⟨_,_,(T.continuous.tendsto t).comp hw,
      fun i => (hT _).trans (localize_congr a (he i)), (hT _).trans (localize_congr a hf)⟩
  suffices b ∈ Set.range (@sobolevUnderlying d ℂ _ ⊤ m p _) by
    obtain ⟨U,rfl⟩ := this
    exact ⟨U,hb⟩
  rw [sobolev_range]
  intro α hα
  obtain ⟨V,c,hV,hc⟩ := convChart a F hs (α.sort (· ≤ ·)) (fun r hr =>
    hconv r (hr.trans (by simpa using hα)))
  obtain ⟨Z,q,hZ,hq,_⟩ := (convTop (p := p) (fun i => multiPartial (ψ i) α) c).mp
    ⟨V,c,hV,hc,EventuallyEq.rfl⟩
  refine ⟨q, Jet.closed_deriv α hy hZ (fun i => ?_)⟩
  have e1 : y i = sobolevUnderlying (W i) := by
    apply Lp.ext
    apply ae_restrict_of_ae
    refine (hey i).trans ?_
    have ee := (hW i z).symm
    simp only [z,zeroSobolevIndex,multiPartial,Multiset.sort_zero,partialWord] at ee
    exact ee
  have e2 : Z i = sobolevDerivative (W i) ⟨α,hα⟩ := by
    apply Lp.ext
    apply ae_restrict_of_ae
    exact (hq i).trans (hW i ⟨α,hα⟩).symm
  rw [e1,e2]
  exact sobolev_derivative_distribution _ _ _ (W i) ⟨α,hα⟩

open Boundary SmoothJets Collar
variable {n : ℕ} {Ω : Opens (Space (n+1))} {ν : Space (n+1) → Space (n+1)} {r : ℝ}

def base (n : ℕ) : Space (n+1) →L[ℝ] Space n :=
  LinearMap.toContinuousLinearMap
    { toFun := horizontal
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] lemma flat_base (x : Space n) : horizontal (flatPoint x) = x := by
  ext i
  simp [horizontal,flatPoint]
@[simp] lemma flat_last (x : Space n) : flatPoint x (Fin.last n) = 0 := by
  simp [flatPoint]

lemma rebuild (z : Space (n+1)) :
    flatPoint (horizontal z) + z (Fin.last n) • EuclideanSpace.single (Fin.last n) (1:ℝ) = z := by
  ext i
  cases i using Fin.lastCases <;> simp [flatPoint,horizontal]

structure Patch (Ω : Opens (Space (n+1))) (ν : Space (n+1) → Space (n+1)) (r : ℝ) where
  e : OpenPartialHomeomorph (Space (n+1)) (Space (n+1))
  chart : Chart Ω ν r e
  χ : Space (n+1) → ℝ
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  sub : tsupport χ ⊆ e.source
  stationary : ∃ δ : ℝ, 0 < δ ∧ ∀ z : Space (n+1), |z (Fin.last n)| < δ →
    χ z = χ (flatPoint (horizontal z))

def Patch.region (P : Patch Ω ν r) :=
  P.e.target ∩ P.e.symm ⁻¹' interior {z | P.χ z = 1}

lemma Patch.open_region (P : Patch Ω ν r) : IsOpen P.region :=
  P.e.symm.isOpen_inter_preimage isOpen_interior

lemma patch_at (h : IsCollar Ω ν r) (y : Space (n+1))
    (hy : y ∈ frontier (Ω : Set (Space (n+1)))) : ∃ P : Patch Ω ν r, y ∈ P.region := by
  obtain ⟨B,b,e,hB,_,⟨x,hx,hxy⟩,hb,_,_,hs,he,hd,hi⟩ := (h.2.1 y hy).2
  have hr := h.1
  have hf (w) (hw : w ∈ B) : flatPoint w ∈ e.source := by
    rw [hs]
    simp [hw,hr]
  have eq (w) (hw : w ∈ B) : e (flatPoint w) = b w := by
    rw [he _ (hf w hw)]
    simp [Collar.segment]
  have hc : Chart Ω ν r e := by
    refine ⟨hd,hi,B,hB,hs,fun w hw => ?_,fun z hz => ?_⟩
    · rw [eq _ hw]
      exact hb (mem_image_of_mem _ hw)
    · have hz' := hz
      rw [hs] at hz'
      rw [he z hz,eq _ hz'.1]
  obtain ⟨s,hs0,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hB.mem_nhds hx)
  let A : ContDiffBump x := ⟨s/2,s,by linarith,by linarith⟩
  let D : ContDiffBump (0:ℝ) := ⟨r/4,r/2,by linarith,by linarith⟩
  let q := EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)
  let χ (z : Space (n+1)) := A (base n z) * D (q z)
  have sub : tsupport χ ⊆ (fun z => (base n z,q z)) ⁻¹' (tsupport A ×ˢ tsupport D) := by
    apply closure_minimal _ (((isClosed_tsupport A).prod (isClosed_tsupport D)).preimage (by fun_prop))
    intro z hz
    have hz' : A (base n z) * D (q z) ≠ 0 := hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz'),subset_tsupport _ (right_ne_zero_of_mul hz')⟩
  have comp : HasCompactSupport χ := by
    let join (w : Space n × ℝ) := Jet.face n w.1 + w.2 • EuclideanSpace.single (Fin.last n) (1:ℝ)
    apply ((A.hasCompactSupport.prod D.hasCompactSupport).image (show Continuous join by
      unfold join; fun_prop)).of_isClosed_subset (isClosed_tsupport χ)
    intro z hz
    exact ⟨_,sub hz,rebuild z⟩
  have intS : tsupport χ ⊆ e.source := by
    rw [hs]
    intro z hz
    obtain ⟨ha,hd'⟩ := sub hz
    rw [A.tsupport_eq] at ha
    rw [D.tsupport_eq,Metric.mem_closedBall,Real.dist_eq,sub_zero] at hd'
    change |z (Fin.last n)| ≤ r/2 at hd'
    exact ⟨hsub ha,abs_lt.mp (hd'.trans_lt (by linarith))⟩
  have stat : ∃ δ : ℝ, 0 < δ ∧ ∀ z : Space (n+1), |z (Fin.last n)| < δ →
      χ z = χ (flatPoint (horizontal z)) := by
    refine ⟨D.rIn,D.rIn_pos,fun z hz => ?_⟩
    change A (horizontal z) * D (z (Fin.last n)) = A (horizontal _) * D (flatPoint _ (Fin.last n))
    rw [flat_base,flat_last,D.one_of_mem_closedBall (by simpa [Metric.mem_closedBall,Real.dist_eq] using hz.le),
      D.eventuallyEq_one.eq_of_nhds]
    rfl
  let P : Patch Ω ν r := ⟨e,hc,χ,(A.contDiff.comp (base n).contDiff).mul
    (D.contDiff.comp q.contDiff),comp,intS,stat⟩
  refine ⟨P,?_⟩
  rw [← hxy,← eq x hx]
  change _ ∈ e.target ∩ e.symm ⁻¹' interior {z | χ z = 1}
  refine ⟨e.map_source (hf x hx),?_⟩
  rw [mem_preimage,e.left_inv (hf x hx),mem_interior_iff_mem_nhds]
  have ha : base n (flatPoint x) = x := flat_base x
  have hd' : q (flatPoint x) = 0 := flat_last x
  filter_upwards [((base n).continuous.tendsto (flatPoint x)).eventually
    (ha.symm ▸ A.eventuallyEq_one : ∀ᶠ w in 𝓝 (base n (flatPoint x)), A w = 1),
    (q.continuous.tendsto (flatPoint x)).eventually
    (by rw [hd']; exact D.eventuallyEq_one : ∀ᶠ w in 𝓝 (q (flatPoint x)), D w = 1)] with z hz hw
  change A (base n z) * D (q z) = 1
  rw [hz,hw,one_mul]

lemma Patch.sides (P : Patch Ω ν r) (h : IsCollar Ω ν r)
    {z : Space (n+1)} (hz : z ∈ P.e.source) :
    (P.e z ∈ Ω ↔ z ∈ halfSpace n) ∧
    (P.e z ∈ frontier (Ω : Set (Space (n+1))) ↔ z (Fin.last n) = 0) := by
  obtain ⟨B,_,hs,hb,he⟩ := P.chart.2.2
  have hh := hz
  rw [hs] at hh
  have ht := h.2.2.2 (P.e (flatPoint (horizontal z)), z (Fin.last n)) ⟨hb _ hh.1,hh.2⟩
  rw [← he _ hz] at ht
  refine ⟨ht.1,?_⟩
  rw [frontier,Ω.isOpen.interior_eq,Set.mem_sdiff]
  have h1 : P.e z ∈ (Ω : Set (Space (n+1))) ↔ 0 < z (Fin.last n) := ht.1
  have h2 : P.e z ∉ closure (Ω : Set (Space (n+1))) ↔ z (Fin.last n) < 0 := ht.2
  rw [← not_iff_not.mp (show ¬(0 ≤ z (Fin.last n)) ↔ _ from not_le.trans h2.symm),h1]
  exact ⟨fun t => le_antisymm (le_of_not_gt t.2) t.1,fun t => ⟨t.ge,not_lt.mpr t.le⟩⟩

lemma nullImage {a b : ℕ} {f : Space a → Space b} {S K N : Set (Space a)}
    (ho : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) (hc : IsCompact K) (hk : K ⊆ S)
    (hn : N ⊆ K) (j : ℕ) (hz : (μHE[j] : Measure (Space a)) N = 0) :
    (μHE[j] : Measure (Space b)) (f '' N) = 0 := by
  have hl : LocallyLipschitzOn K f := by
    intro x hx
    obtain ⟨L,t,ht,hL⟩ := ((hf.contDiffAt (ho.mem_nhds (hk hx))).of_le
      (show (1 : WithTop ℕ∞) ≤ _ by simp)).exists_lipschitzOnWith
    exact ⟨L,t,mem_nhdsWithin_of_mem_nhds ht,hL⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hc
  exact le_zero_iff.mp (by simpa [hz] using GraphPieces.normalized_lipschitz_image_le (hL.mono hn) j)

lemma Patch.surface_to_base (P : Patch Ω ν r) (h : IsCollar Ω ν r)
    (f : Space (n+1) → ℂ) (hf : ∀ᵐ y ∂surfaceMeasure (Ω : Set (Space (n+1))), f y = 0) :
    ∀ᵐ x ∂volume, P.χ (flatPoint x) • f (P.e (flatPoint x)) = 0 := by
  let K := P.e '' tsupport P.χ
  have hc : IsCompact K := P.compact.image_of_continuousOn (P.e.continuousOn.mono P.sub)
  have hk : K ⊆ P.e.target := image_subset_iff.mpr fun _ hz => P.e.map_source (P.sub hz)
  let N := {y | f y ≠ 0} ∩ frontier (Ω : Set (Space (n+1)))
  have hz : (μHE[n] : Measure (Space (n+1))) N = 0 := by
    rw [ae_iff,surfaceMeasure,Measure.restrict_apply' isClosed_frontier.measurableSet] at hf
    exact hf
  have hn := nullImage P.e.open_target ((base n).contDiff.comp_contDiffOn P.chart.2.1)
    hc hk (inter_subset_left (s := K) (t := N)) n (measure_mono_null inter_subset_right hz)
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hn
  apply ae_iff.mpr
  refine measure_mono_null ?_ hn
  intro x hx
  have hχ : P.χ (flatPoint x) ≠ 0 := fun ht => hx (by rw [ht,zero_smul])
  have he := subset_tsupport _ hχ
  have hs := P.sub he
  refine ⟨P.e (flatPoint x),⟨⟨_,he,rfl⟩,fun ht => hx (by rw [ht,smul_zero]),
    (P.sides h hs).2.mpr (flat_last x)⟩,?_⟩
  rw [Function.comp_apply,P.e.left_inv hs]
  exact flat_base x

lemma Patch.base_to_surface (P : Patch Ω ν r) (h : IsCollar Ω ν r)
    (f : Space (n+1) → ℂ)
    (hf : ∀ᵐ x ∂volume, P.χ (flatPoint x) • f (P.e (flatPoint x)) = 0) :
    ∀ᵐ y ∂surfaceMeasure (Ω : Set (Space (n+1))), y ∈ P.region → f y = 0 := by
  let K := base n '' tsupport P.χ
  let N := {x | P.χ (flatPoint x) • f (P.e (flatPoint x)) ≠ 0}
  have hz : (μHE[n] : Measure (Space n)) N = 0 := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    exact ae_iff.mp hf
  let S := (Jet.face n) ⁻¹' P.e.source
  let A := K ∩ (Jet.face n) ⁻¹' tsupport P.χ
  have hc : IsCompact A := (P.compact.image (base n).continuous).inter_right
    ((isClosed_tsupport _).preimage (Jet.face n).continuous)
  have hn := nullImage (P.e.open_source.preimage (Jet.face n).continuous)
    (P.chart.1.comp (Jet.face n).contDiff.contDiffOn (mapsTo_preimage _ _))
    hc (fun _ hx => P.sub hx.2) (inter_subset_left (s := A) (t := N)) n
    (measure_mono_null inter_subset_right hz)
  rw [ae_iff,surfaceMeasure,Measure.restrict_apply' isClosed_frontier.measurableSet]
  refine measure_mono_null ?_ hn
  intro y hy
  obtain ⟨hreg,hne⟩ := not_imp.mp hy.1
  let z := P.e.symm y
  have hs : z ∈ P.e.source := P.e.map_target hreg.1
  have he : P.e z = y := P.e.right_inv hreg.1
  have ht : z (Fin.last n) = 0 := (P.sides h hs).2.mp (he.symm ▸ hy.2)
  have hfz : flatPoint (horizontal z) = z := by simpa [ht] using rebuild z
  have hχ : P.χ z = 1 := interior_subset (s := {z | P.χ z = 1}) hreg.2
  have hmem : z ∈ tsupport P.χ := subset_tsupport _ (show P.χ z ≠ 0 by simp [hχ])
  refine ⟨horizontal z,⟨⟨⟨z,hmem,rfl⟩,?_⟩,?_⟩,?_⟩
  · change flatPoint _ ∈ tsupport P.χ
    rwa [hfz]
  · change P.χ _ • f (P.e _) ≠ 0
    rwa [hfz,hχ,one_smul,he]
  · change P.e (flatPoint _) = _
    rw [hfz,he]

def Reg (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Space d → ℂ) :=
  ∃ w : Whole d m p, ⇑(sobolevUnderlying w) =ᵐ[volume] f

lemma reg_iff {U : Opens (Space d)} (v : Sobolev ℂ U m p) :
    Reg m p ((U : Set (Space d)).indicator (sobolevUnderlying v)) ↔
    ∃ w : Whole d m p, sobolevUnderlying w = lpZeroExtension U p (sobolevUnderlying v) := by
  have hz := lpZeroExtension_ae U p (sobolevUnderlying v)
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w,Lp.ext (ae_restrict_of_ae (hw.trans hz.symm))⟩
  · rintro ⟨w,hw⟩
    exact ⟨w,by rw [hw]; exact hz⟩

lemma transport (hp : p ≠ ⊤) {f : Space d → ℂ} (hf : Reg m p f)
    (e : OpenPartialHomeomorph (Space d) (Space d)) (he : ContDiffOn ℝ ∞ e e.source)
    (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (χ : Space d → ℝ) (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (ht : tsupport χ ⊆ e.source) :
    Reg m p (fun z => χ z • f (e z)) := by
  let a : Transition d := ⟨e,he,hi,fun z => χ z,Complex.ofRealCLM.contDiff.comp hs,
    hc.comp_left (g := Complex.ofReal) (by simp),by
      apply Subset.trans _ ht
      apply closure_mono
      intro x hx
      exact fun h => hx (by simp [h])⟩
  obtain ⟨u,hu⟩ := hf
  obtain ⟨w,hw⟩ := ambient hp a u
  refine ⟨w,(hw.trans (localize_congr a hu)).trans (EventuallyEq.of_eq ?_)⟩
  rw [BesovCharts.localize_prod]
  funext z
  exact Complex.real_smul.symm

def Patch.pull (P : Patch Ω ν r) (f : Space (n+1) → ℂ) :=
  fun z => P.χ z • f (P.e z)

lemma Patch.flat_iff (P : Patch Ω ν r) (h : IsCollar Ω ν r) (hm : 1 ≤ m)
    (hp : p ≠ ⊤) {u : Sobolev ℂ Ω m p} {g : Data Ω m p} (hg : Realizes ν r hp u g) :
    Reg m p (P.pull ((Ω : Set (Space (n+1))).indicator (sobolevUnderlying u))) ↔
    ∀ j, ∀ᵐ x ∂volume, P.χ (flatPoint x) • g j (P.e (flatPoint x)) = 0 := by
  obtain ⟨v,hv,htrace⟩ := hg P.e P.chart P.χ P.smooth P.compact P.sub P.stationary
  obtain ⟨T,hT⟩ := flatTrace_exists n ℂ p hp
  have he : (halfSpace n : Set (Space (n+1))).indicator (sobolevUnderlying v) =ᵐ[volume]
      P.pull ((Ω : Set (Space (n+1))).indicator (sobolevUnderlying u)) := by
    filter_upwards [(ae_restrict_iff' (halfSpace n).isOpen.measurableSet).mp hv] with z hz
    unfold pull
    by_cases hχ : P.χ z = 0
    · by_cases hz' : z ∈ halfSpace n
      · rw [indicator_of_mem hz',hz hz',hχ,zero_smul,zero_smul]
      · rw [indicator_of_notMem hz',hχ,zero_smul]
    have hs := (P.sides h (P.sub (subset_tsupport _ hχ))).1
    by_cases hz' : z ∈ halfSpace n
    · rw [indicator_of_mem hz',indicator_of_mem (hs.mpr hz'),hz hz']
    · rw [indicator_of_notMem hz',indicator_of_notMem (mt hs.mp hz'),smul_zero]
  have hreg : Reg m p (P.pull ((Ω : Set (Space (n+1))).indicator (sobolevUnderlying u))) ↔
      Reg m p ((halfSpace n : Set (Space (n+1))).indicator (sobolevUnderlying v)) :=
    ⟨fun ⟨w,hw⟩ => ⟨w,hw.trans he.symm⟩,fun ⟨w,hw⟩ => ⟨w,hw.trans he⟩⟩
  rw [hreg,reg_iff,← flatJetKernel hm hp T hT v]
  apply forall_congr'
  intro j
  let t := Expected.flatJetValue hp T hT j v
  let A := Expected.jetBoundBoundaryLp t
  have hnorm : ‖A‖ = ‖t‖ := by
    exact Lp.norm_compMeasurePreserving _ _
  have hz : (⇑(0 : EL n p)) =ᵐ[volume] fun _ => 0 := Lp.coeFn_zero _ _ _
  have htr : ⇑A =ᵐ[volume] fun x => P.χ (flatPoint x) • g j (P.e (flatPoint x)) := htrace T hT j
  constructor
  · intro ht
    have ha : A = 0 := norm_eq_zero.mp (hnorm.trans (by change t = 0 at ht; rw [ht,norm_zero]))
    refine htr.symm.trans ?_
    rw [ha]
    exact hz
  · intro ht
    have ha : A = 0 := Lp.ext ((htr.trans ht).trans hz.symm)
    exact norm_eq_zero.mp (hnorm.symm.trans (by rw [ha,norm_zero]))

lemma Patch.bounded (P : Patch Ω ν r) : Bornology.IsBounded P.region := by
  apply (P.compact.image_of_continuousOn (P.e.continuousOn.mono P.sub)).isBounded.subset
  intro y hy
  have hχ : P.χ (P.e.symm y) = 1 := interior_subset (s := {z | P.χ z = 1}) hy.2
  exact ⟨_,subset_tsupport _ (show P.χ (P.e.symm y) ≠ 0 by simp [hχ]),P.e.right_inv hy.1⟩

lemma Patch.push (P : Patch Ω ν r) (hp : p ≠ ⊤) {f : Space (n+1) → ℂ}
    (hf : Reg m p (P.pull f)) (ρ : Space (n+1) → ℝ) (hs : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (ht : tsupport ρ ⊆ P.region) :
    Reg m p (fun y => ρ y • f y) := by
  obtain ⟨w,hw⟩ := transport hp hf P.e.symm P.chart.2.1 P.chart.1 ρ hs hc
    (fun _ hx => (ht hx).1)
  refine ⟨w,hw.trans (EventuallyEq.of_eq ?_)⟩
  funext y
  by_cases hy : ρ y = 0
  · simp [hy]
  have hr := ht (subset_tsupport _ hy)
  have hχ : P.χ (P.e.symm y) = 1 := interior_subset (s := {z | P.χ z = 1}) hr.2
  simp [pull,hχ,P.e.right_inv hr.1]

open scoped Manifold
open P102.Sobolev.Extension
lemma glue {ι : Type} [Fintype ι] (P : ι → Patch Ω ν r)
    (hcov : frontier (Ω : Set (Space (n+1))) ⊆ ⋃ i, (P i).region)
    (hb : Bornology.IsBounded (Ω : Set (Space (n+1))))
    (hl : P102.Fractional.IsBoundedLipschitzOpen (n := n) Ω)
    (hm : 1 ≤ m) (hp : p ≠ ⊤) (u : Sobolev ℂ Ω m p)
    (h : ∀ i, Reg m p ((P i).pull ((Ω : Set (Space (n+1))).indicator (sobolevUnderlying u)))) :
    Reg m p ((Ω : Set (Space (n+1))).indicator (sobolevUnderlying u)) := by
  classical
  let f := (Ω : Set (Space (n+1))).indicator (sobolevUnderlying u)
  let U : Option ι → Set (Space (n+1)) := fun o => o.elim (Ω : Set _) (fun i => (P i).region)
  have ho : ∀ i, IsOpen (U i) := by
    rintro (_|i)
    · exact Ω.isOpen
    · exact (P i).open_region
  have hu : ∀ i, Bornology.IsBounded (U i) := by
    rintro (_|i)
    · exact hb
    · exact (P i).bounded
  have hU : closure (Ω : Set (Space (n+1))) ⊆ ⋃ i, U i := by
    intro x hx
    by_cases hx' : x ∈ Ω
    · exact mem_iUnion.mpr ⟨none,hx'⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov ⟨hx,fun ht => hx' (interior_subset ht)⟩)
    exact mem_iUnion.mpr ⟨some i,hi⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ,Space (n+1)))
    isClosed_closure U ho hU
  have hc (i) : HasCompactSupport (ρ i) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_tsupport _,(hu i).subset (hρ i)⟩
  have hpiece (i) : Reg m p (fun y => ρ i y • f y) := by
    cases i with
    | some i => exact (P i).push hp (h i) _ (ρ _).contMDiff.contDiff (hc _) (hρ _)
    | none =>
      obtain ⟨K,_,E,hE⟩ := integerExtension ℂ Ω hl m hm p
      have ht : Reg m p (sobolevUnderlying (E u)) := ⟨_,EventuallyEq.rfl⟩
      obtain ⟨w,hw⟩ := transport hp ht (OpenPartialHomeomorph.refl _)
        contDiff_id.contDiffOn contDiff_id.contDiffOn (ρ none) (ρ none).contMDiff.contDiff
        (hc none) (subset_univ _)
      refine ⟨w,hw.trans ?_⟩
      filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp (hE u).1] with y hy
      by_cases hy' : y ∈ (Ω : Set (Space (n+1)))
      · exact congrArg (ρ none y • ·) ((hy hy').trans (indicator_of_mem hy' _).symm)
      · have hz := image_eq_zero_of_notMem_tsupport (f := ⇑(ρ none)) (fun t => hy' (hρ none t))
        simp [hz]
  unfold Reg at hpiece
  choose W hW using hpiece
  refine ⟨∑ i, W i,?_⟩
  have he : sobolevUnderlying (∑ i, W i) = ∑ i, sobolevUnderlying (W i) := by
    change sobolevUnderlyingCLM ⊤ m p _ = _
    rw [map_sum]
    rfl
  rw [he]
  have hs := domainLp_sum_ae (⊤ : Opens (Space (n+1))) p (fun i => sobolevUnderlying (W i))
  simp only [Opens.coe_top,Measure.restrict_univ] at hs
  filter_upwards [hs,ae_all_iff.mpr hW] with x hx hx'
  rw [hx]
  change ∑ i, sobolevUnderlying (W i) x = f x
  have eq (i) : sobolevUnderlying (W i) x = ρ i x • f x := hx' i
  simp only [eq,← Finset.sum_smul]
  by_cases hmem : x ∈ (Ω : Set (Space (n+1)))
  · have hh : ∑ i, ρ i x = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (subset_closure hmem)
    rw [hh,one_smul]
  · simp [f,hmem]

end JointAnalysis.AN11.CollarKernel

namespace JointAnalysis.AN11
open CollarKernel SmoothJets

theorem smoothJetCriterion_conditional : Expected.smoothJetCriterion := by
  classical
  intro n m hn hm Ω hs ν r h p _ hp u g hg
  have hl : P102.Fractional.IsBoundedLipschitzOpen (n := n) Ω := by
    refine ⟨hs.1,hs.2.1,fun y hy => ?_⟩
    obtain ⟨C,hC,-⟩ := hs.2.2 y hy
    exact ⟨C,hC⟩
  have hb : Bornology.IsBounded (Ω : Set (Space (n+1))) := by
    let e := P102.Fractional.geometryCoordinates n
    have hB := e.isometry.lipschitzWith.isBounded_image hs.2.1
    rwa [image_preimage_eq _ e.surjective] at hB
  have hc : IsCompact (frontier (Ω : Set (Space (n+1)))) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_frontier,hb.closure.subset frontier_subset_closure⟩
  obtain ⟨s,hcover⟩ := hc.elim_finite_subcover (fun P : Patch Ω ν r => P.region)
    Patch.open_region (fun y hy => mem_iUnion.mpr (patch_at h y hy))
  have cov : frontier (Ω : Set (Space (n+1))) ⊆ ⋃ i : s, i.val.region := by
    intro y hy
    obtain ⟨i,hi,hiy⟩ := mem_iUnion₂.mp (hcover hy)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hiy⟩
  have hz := smoothZeroCriterion hm Ω hs hp u
  refine ⟨?_,hz⟩
  rw [hz,← reg_iff]
  constructor
  · intro hzero
    apply glue (fun i : s => i.val) cov hb hl hm hp
    intro i
    apply (i.val.flat_iff h hm hp hg).mpr
    intro j
    apply i.val.surface_to_base h
    rw [hzero]
    exact Lp.coeFn_zero _ _ _
  · intro hreg
    funext j
    have he (i : s) : ∀ᵐ y ∂surfaceMeasure (Ω : Set (Space (n+1))),
        y ∈ i.val.region → g j y = 0 := by
      let P := i.val
      have ht := transport hp hreg P.e P.chart.1 P.chart.2.1 P.χ P.smooth P.compact P.sub
      exact P.base_to_surface h _ ((P.flat_iff h hm hp hg).mp ht j)
    apply Lp.ext
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
    filter_upwards [ae_all_iff.mpr he,ae_restrict_mem isClosed_frontier.measurableSet] with y hy hy'
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cov hy')
    exact hy i hi

end JointAnalysis.AN11

theorem _root_.«JointAnalysis».«AN11».«halfJetCriterion» : _root_.«JointAnalysis».«AN11».«Expected».«halfJetCriterion» :=
  @_root_.«JointAnalysis».«AN11».«halfJetCriterion_conditional»
theorem _root_.«JointAnalysis».«AN11».«intervalJets» : _root_.«JointAnalysis».«AN11».«Expected».«intervalJets» :=
  @_root_.«JointAnalysis».«AN11».«intervalJets_conditional»
theorem _root_.«JointAnalysis».«AN11».«lipschitzCriterion» : _root_.«JointAnalysis».«AN11».«Expected».«lipschitzCriterion» :=
  @_root_.«JointAnalysis».«AN11».«lipschitzCriterion_conditional»
theorem _root_.«JointAnalysis».«AN11».«smoothJetCriterion» : _root_.«JointAnalysis».«AN11».«Expected».«smoothJetCriterion» :=
  @_root_.«JointAnalysis».«AN11».«smoothJetCriterion_conditional»
theorem _root_.«JointAnalysis».«AN11».«smoothRange» : _root_.«JointAnalysis».«AN11».«Expected».«smoothRange» :=
  @_root_.«JointAnalysis».«AN11».«smoothRange_conditional» (@_root_.«JointAnalysis».«AN11».«smoothAtlasExists») (@_root_.«JointAnalysis».«AN11».«smoothJets»)
