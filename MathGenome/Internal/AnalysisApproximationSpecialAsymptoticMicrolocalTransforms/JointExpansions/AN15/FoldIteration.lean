import Mathlib.Analysis.Analytic.IsolatedZeros
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.FoldIteration
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.DiskDivision
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Star
open Metric Set Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace JointExpansions.AN15
variable {r : ℝ}

private lemma slices (f : ℂ → ℂ) (hf : ∀ z : Disk r, DifferentiableAt ℂ f z.val) :
    ∃ g : DiskAlg r, ∀ z : Disk r, g.val z = f z.val := by
  let g : C(Disk r, ℂ) := ⟨fun z => f z.val, continuous_iff_continuousAt.mpr
    fun z => (hf z).continuousAt.comp continuous_subtype_val.continuousAt⟩
  refine ⟨⟨g, ?_⟩, fun _ => rfl⟩
  apply DifferentiableOn.congr (f := f)
  · exact fun z hz => (hf ⟨z,ball_subset_closedBall hz⟩).differentiableWithinAt
  · exact fun z hz => extendDisk_eq g (ball_subset_closedBall hz)

private lemma liftK (K : ℂ × ℂ → ℂ) (ha : ∀ z : Disk r, AnalyticAt ℂ K (z.val,0)) :
    ∃ G : ℂ → DiskAlg r, ∀ᶠ s in 𝓝 0, DifferentiableAt ℂ G s ∧
      ∀ z : Disk r, (G s).val z = K (z.val,s) := by
  have h : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ z ∈ closedBall (0 : ℂ) r, AnalyticAt ℂ K (z,s) := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro z hz
    exact (continuous_swap.tendsto (0,z)) |>.eventually (ha ⟨z,hz⟩).eventually_analyticAt
  have hex : ∀ s : ℂ, ∃ g : DiskAlg r, (∀ z ∈ closedBall (0 : ℂ) r, AnalyticAt ℂ K (z,s)) →
      ∀ z : Disk r, g.val z = K (z.val,s) := by
    intro s
    by_cases hs : ∀ z ∈ closedBall (0 : ℂ) r, AnalyticAt ℂ K (z,s)
    · obtain ⟨g,hg⟩ := slices (r := r) (fun z => K (z,s)) fun z =>
        (hs _ z.property).differentiableAt.comp z.val
          (differentiableAt_id.prodMk (differentiableAt_const s))
      exact ⟨g,fun _ => hg⟩
    · exact ⟨0,fun hh => (hs hh).elim⟩
  choose G hG using hex
  refine ⟨G, ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr h] with s hs
  have H := hs.self_of_nhds
  refine ⟨?_,hG s H⟩
  let D := fun z : ℂ => fderiv ℂ K (z,s) (0,1)
  have hd : ∀ z : Disk r, DifferentiableAt ℂ D z.val := fun z =>
    (((H _ z.property).fderiv.differentiableAt.comp z.val
      (differentiableAt_id.prodMk (differentiableAt_const s))).clm_apply
        (differentiableAt_const (0,1)))
  obtain ⟨d,hd'⟩ := slices D hd
  suffices HasDerivAt G d s from this.differentiableAt
  apply HasDerivAt.of_isLittleO
  apply Asymptotics.isLittleO_iff.mpr
  intro ε he
  have hu : ∀ᶠ t in 𝓝 s, ∀ z ∈ closedBall (0 : ℂ) r,
      ‖K (z,t) - K (z,s) - (t-s)*D z‖ ≤ ε * ‖t-s‖ := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro z hz
    have ht : Tendsto (fun p : ℂ × ℂ => ((p.2,p.1),(p.2,s))) (𝓝 (s,z)) (𝓝 ((z,s),(z,s))) :=
      (show Continuous (fun p : ℂ × ℂ => ((p.2,p.1),(p.2,s))) by fun_prop).tendsto _
    have hc := (show ContinuousAt D z from (hd ⟨z,hz⟩).continuousAt).comp (continuous_snd.continuousAt (x := (s,z)))
    filter_upwards [ht.eventually ((H z hz).hasStrictFDerivAt.isLittleO.def (half_pos he)),
      hc.eventually (ball_mem_nhds _ (half_pos he))] with p hp hp'
    change ‖K (p.2,p.1) - K (p.2,s) - fderiv ℂ K (z,s) ((p.2,p.1) - (p.2,s))‖ ≤
      ε/2 * ‖(p.2,p.1) - (p.2,s)‖ at hp
    have e : (p.2,p.1) - (p.2,s) = (p.1-s) • ((0,1) : ℂ × ℂ) := by ext <;> simp
    rw [e, map_smul, norm_smul, Prod.norm_def] at hp
    simp only [norm_zero, norm_one, max_eq_right zero_le_one, mul_one, smul_eq_mul] at hp
    change dist (D p.2) (D z) < ε/2 at hp'
    rw [dist_comm,dist_eq_norm] at hp'
    have tr := dist_triangle (K (p.2,p.1) - K (p.2,s)) ((p.1-s)*D z) ((p.1-s)*D p.2)
    simp only [dist_eq_norm] at tr
    apply tr.trans
    rw [← mul_sub,norm_mul]
    change ‖K (p.2,p.1) - K (p.2,s) - (p.1-s)*D z‖ ≤ _ at hp
    nlinarith [mul_le_mul_of_nonneg_left hp'.le (norm_nonneg (p.1-s))]
  filter_upwards [hu,hs] with t ht ht'
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  change ‖(G t).val z - (G s).val z - (t-s) * d.val z‖ ≤ _
  rw [hG t ht', hG s H, hd']
  exact ht _ z.property

private def foldMap (L : FoldTriple r ≃L[ℂ] DiskAlg r) (x : FoldTriple r) :=
  L x - x.2.1 • x.2.2 + diskVariable r * (x.2.2 * x.2.2) +
    (3 : ℂ)⁻¹ • (x.2.2 * x.2.2 * x.2.2)

private lemma foldDeriv (L : FoldTriple r ≃L[ℂ] DiskAlg r) :
    HasFDerivAt (foldMap L) (L : FoldTriple r →L[ℂ] DiskAlg r) 0 := by
  have hq : DifferentiableAt ℂ (fun x : FoldTriple r => x.2.1) 0 := by fun_prop
  have hh : DifferentiableAt ℂ (fun x : FoldTriple r => x.2.2) 0 := by fun_prop
  have h2 := hh.hasFDerivAt.mul hh.hasFDerivAt
  have h := (((L.toContinuousLinearMap.hasFDerivAt).sub
    (hq.hasFDerivAt.smul hh.hasFDerivAt)).add
      ((hasFDerivAt_const (𝕜 := ℂ) (diskVariable r) (0 : FoldTriple r)).mul h2)).add
        ((h2.mul hh.hasFDerivAt).const_smul ((3 : ℂ)⁻¹))
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro x
  simp [smul_eq_mul]

private lemma foldInverse (L : FoldTriple r ≃L[ℂ] DiskAlg r) :
    ∃ I : DiskAlg r → FoldTriple r, I 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, I (foldMap L x) = x) ∧
      ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ I y ∧ foldMap L (I y) = y := by
  have hc : ContDiffAt ℂ 1 (foldMap L) 0 := by unfold foldMap; fun_prop
  have hd := hc.hasStrictFDerivAt' (foldDeriv L) one_ne_zero
  have hz : foldMap L 0 = 0 := by simp [foldMap]
  refine ⟨hc.localInverse (foldDeriv L) one_ne_zero, ?_, hd.eventually_left_inverse, ?_⟩
  · simpa only [hz] using hc.localInverse_apply_image (foldDeriv L) one_ne_zero
  · rw [← hz]
    filter_upwards [(hc.to_localInverse (foldDeriv L) one_ne_zero).eventually (by simp),
      hd.eventually_right_inverse] with y hy h
    exact ⟨hy.differentiableAt one_ne_zero,h⟩

private lemma jointEval (f : ℂ → DiskAlg r) (p : ℂ × ℂ) (hp : p.1 ∈ ball (0 : ℂ) r)
    (hf : DifferentiableAt ℂ f p.2) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ => extendDisk (f q.2).val q.1) p := by
  classical
  let d := dslope f p.2
  let g := fun q : ℂ × ℂ => extendDisk (d q.2).val q.1
  have he : ∀ᶠ q : ℂ × ℂ in 𝓝 p, q.1 ∈ closedBall (0 : ℂ) r :=
    continuous_fst.continuousAt.eventually (mem_of_superset (isOpen_ball.mem_nhds hp)
      ball_subset_closedBall)
  have hg : ContinuousAt g p := by
    let u : ℂ × ℂ → Disk r := fun q => if h : q.1 ∈ closedBall (0 : ℂ) r then
      ⟨q.1,h⟩ else ⟨p.1,ball_subset_closedBall hp⟩
    have hu : ContinuousAt u p := by
      apply IsInducing.subtypeVal.continuousAt_iff.mpr
      apply continuous_fst.continuousAt.congr
      filter_upwards [he] with q hq
      simp only [u,dite_eq_left hq,Function.comp_apply]
    have hd : ContinuousAt (fun q : ℂ × ℂ => (d q.2).val) p :=
      continuous_subtype_val.continuousAt.comp
        ((continuousAt_dslope_same.mpr hf).comp continuous_snd.continuousAt)
    apply (hd.eval hu).congr
    filter_upwards [he] with q hq
    simp only [g,u,dite_eq_left hq,extendDisk_eq _ hq]
  let T := fun q : ℂ × ℂ => (q.2-p.2)*g q
  have ht : HasFDerivAt T ((ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (g p)) p := by
    apply hasFDerivAt_iff_isLittleO.mpr
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    filter_upwards [hg.eventually (ball_mem_nhds _ hε)] with q hq
    change ‖(q.2-p.2)*g q - (p.2-p.2)*g p - (q.2-p.2)*g p‖ ≤ ε * ‖q-p‖
    rw [sub_self, zero_mul, sub_zero, ← mul_sub, norm_mul, mul_comm]
    rw [dist_eq_norm] at hq
    exact mul_le_mul hq.le (norm_snd_le (q-p)) (norm_nonneg _) hε.le
  have h0 : DifferentiableOn ℂ (extendDisk (f p.2).val) (ball 0 r) := (f p.2).property
  apply (((h0.differentiableAt (isOpen_ball.mem_nhds hp)).comp p
    differentiableAt_fst).add ht.differentiableAt).congr_of_eventuallyEq
  filter_upwards [he] with q hq
  simp only [Pi.add_apply, Function.comp_apply, T, g, extendDisk_eq _ hq]
  have eq := congrArg (fun a : DiskAlg r => a.val ⟨q.1,hq⟩) (sub_smul_dslope f p.2 q.2)
  change (q.2-p.2)*(d q.2).val ⟨q.1,hq⟩ =
    (f q.2).val ⟨q.1,hq⟩ - (f p.2).val ⟨q.1,hq⟩ at eq
  rw [eq,add_sub_cancel]

private lemma reflectDisk (hr : 0 < r) (f : DiskAlg r) (σ : ℂ → ℂ)
    (hc : Continuous σ) (hn : ∀ z, ‖σ z‖ = ‖z‖)
    (hd : DifferentiableOn ℂ (σ ∘ extendDisk f.val ∘ σ) (ball 0 r)) :
    ∃ g : DiskAlg r, ‖g‖ ≤ ‖f‖ ∧ ∀ z ∈ closedBall (0 : ℂ) r,
      extendDisk g.val z = σ (extendDisk f.val (σ z)) := by
  have hm : MapsTo σ (closedBall (0 : ℂ) r) (closedBall 0 r) := by
    intro z hz
    simpa [hn] using hz
  have h := (diskRegular hr f).continuousOn
  rw [closure_ball _ hr.ne'] at h
  have h' := hc.comp_continuousOn (h.comp hc.continuousOn hm)
  rw [continuousOn_iff_continuous_domRestrict] at h'
  let g : C(Disk r,ℂ) := ⟨_,h'⟩
  have hg : g ∈ diskAlgebra r := by
    apply hd.congr
    exact fun z hz => extendDisk_eq g (ball_subset_closedBall hz)
  refine ⟨⟨g,hg⟩, (ContinuousMap.norm_le g (norm_nonneg f)).mpr ?_, fun z hz =>
    extendDisk_eq g hz⟩
  intro z
  change ‖σ (extendDisk f.val (σ z.val))‖ ≤ ‖f.val‖
  rw [hn,extendDisk_eq _ (hm z.property)]
  exact f.val.norm_coe_le_norm _

private lemma equation_iff {K : ℂ × ℂ → ℂ} {s : ℂ} (x : FoldTriple r)
    (L : FoldTriple r ≃L[ℂ] DiskAlg r)
    (hL : ∀ a q h (z : Disk r), (L (a,q,h)).val z = a - q*z.val + z.val^2 * h.val z)
    (g : DiskAlg r) (hg : ∀ z : Disk r, g.val z = K (z.val,s)) :
    FoldEquation K s x ↔ foldMap L x = g := by
  have e : ∀ z : Disk r, (foldMap L x).val z = g.val z ↔
      x.1 - x.2.1*z.val + z.val^2*x.2.2.val z = K (z.val,s) +
      x.2.1*x.2.2.val z - z.val*(x.2.2.val z)^2 - (x.2.2.val z)^3/3 := by
    intro z
    change (L x).val z - x.2.1*x.2.2.val z + z.val*(x.2.2.val z*x.2.2.val z) +
      (3 : ℂ)⁻¹*(x.2.2.val z*x.2.2.val z*x.2.2.val z) = g.val z ↔ _
    rw [hL x.1 x.2.1 x.2.2, hg]
    constructor <;> intro h <;> linear_combination h
  constructor
  · intro h
    exact Subtype.ext (ContinuousMap.ext fun z => (e z).mpr (h z))
  · intro h z
    exact (e z).mp (by rw [h])

theorem foldIteration : FoldIterationSpec := by
  intro r hr K ha hz b hb
  obtain ⟨_, L, hL, _⟩ := diskDivision hr
  obtain ⟨G,hG⟩ := liftK K ha
  obtain ⟨I,hI,hl,hi⟩ := foldInverse L
  have h0 : G 0 = 0 := Subtype.ext (ContinuousMap.ext fun z =>
    (hG.self_of_nhds.2 z).trans (hz z))
  let X := I ∘ G
  have hx : X 0 = 0 := by simp [X,h0,hI]
  obtain ⟨ε,hε,hle⟩ := Metric.mem_nhds_iff.mp
    (show {x | I (foldMap L x) = x} ∩ ball 0 b ∈ 𝓝 0 from inter_mem hl (ball_mem_nhds _ hb))
  let a := min ε b / 2
  have ap : 0 < a := by unfold a; positivity
  have ae : a < ε := by unfold a; linarith [min_le_left ε b]
  have ab : a < b := by unfold a; linarith [min_le_right ε b]
  have ht : Tendsto G (𝓝 0) (𝓝 0) := h0 ▸ hG.self_of_nhds.1.continuousAt.tendsto
  have hc : ContinuousAt X 0 := by
    have h : ContinuousAt I (G 0) := by rw [h0]; exact hi.self_of_nhds.1.continuousAt
    exact h.comp hG.self_of_nhds.1.continuousAt
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℂ), DifferentiableAt ℂ X s ∧ ‖X s‖ < a ∧
      FoldEquation K s (X s) ∧ ∀ y : FoldTriple r, ‖y‖ ≤ a → FoldEquation K s y → y = X s := by
    filter_upwards [hG,ht.eventually hi,hc.eventually (ball_mem_nhds _ ap)] with s hs h hs'
    have eq := fun x => equation_iff x L hL (G s) hs.2
    refine ⟨h.1.comp s hs.1, by simpa [hx] using hs', (eq _).mpr h.2, ?_⟩
    intro y hy he
    have ly := (hle (show y ∈ ball 0 ε by simpa using hy.trans_lt ae)).1
    exact ly.symm.trans (congrArg I ((eq y).mp he))
  obtain ⟨δ,hδ,H⟩ := Metric.mem_nhds_iff.mp hsmall
  refine ⟨a,δ,ap,ab,hδ,X,hx,fun s hs => (H hs).1.differentiableWithinAt,?_,?_⟩
  · intro p hp
    exact (jointEval (fun s => (X s).2.2) p hp.1 (H hp.2).1.snd.snd).differentiableWithinAt
  intro s hs
  obtain ⟨_,hn,he,hu⟩ := H hs
  have hd := (diskRegular hr (X s).2.2).differentiableOn
  refine ⟨hn,he,hu,?_,?_⟩
  · intro hk
    have hdc : DifferentiableOn ℂ (conj ∘ extendDisk (X s).2.2.val ∘ conj) (ball 0 r) := by
      intro z hz'
      apply DifferentiableAt.differentiableWithinAt
      rw [differentiableAt_conj_conj_iff]
      exact hd.differentiableAt (isOpen_ball.mem_nhds (by simpa using hz'))
    obtain ⟨g,hg,eg⟩ := reflectDisk hr (X s).2.2 conj Complex.continuous_conj Complex.norm_conj hdc
    let y : FoldTriple r := (conj (X s).1,conj (X s).2.1,g)
    have hy : ‖y‖ ≤ a := by
      simp only [y,Prod.norm_mk,Complex.norm_conj]
      exact (max_le_max le_rfl (max_le_max le_rfl hg)).trans hn.le
    have ey : FoldEquation K (conj s) y := by
      intro z
      have hzc : conj z.val ∈ closedBall (0 : ℂ) r := by simpa only [mem_closedBall,dist_zero_right,Complex.norm_conj,norm_neg] using z.property
      have e := congrArg conj (he ⟨conj z.val,hzc⟩)
      have k := hk _ hzc
      rw [starRingEnd_self_apply] at k
      have v := eg _ z.property
      rw [extendDisk_eq _ z.property, extendDisk_eq _ hzc] at v
      dsimp [y]
      rw [v,k]
      simpa [show (3 : ℂ) = 1+1+1 by norm_num] using e
    have hsc : conj s ∈ ball (0 : ℂ) δ := by simpa using hs
    rw [← (H hsc).2.2.2 y hy ey]
    refine ⟨rfl,rfl,fun z h => ?_⟩
    have h' : conj z ∈ closedBall (0 : ℂ) r := by simpa using h
    simpa only [starRingEnd_self_apply] using eg _ h'
  · intro hk
    have hdn : DifferentiableOn ℂ (Neg.neg ∘ extendDisk (X s).2.2.val ∘ Neg.neg) (ball 0 r) := by
      intro z hz'
      exact ((hd.differentiableAt (isOpen_ball.mem_nhds
        (show -z ∈ ball (0 : ℂ) r by simpa using hz'))).comp z
          differentiableAt_id.neg).neg.differentiableWithinAt
    obtain ⟨g,hg,eg⟩ := reflectDisk hr (X s).2.2 Neg.neg continuous_neg norm_neg hdn
    let y : FoldTriple r := (-(X s).1,(X s).2.1,g)
    have hy : ‖y‖ ≤ a := by
      simp only [y,Prod.norm_mk,norm_neg]
      exact (max_le_max le_rfl (max_le_max le_rfl hg)).trans hn.le
    have ey : FoldEquation K s y := by
      intro z
      have hzn : -z.val ∈ closedBall (0 : ℂ) r := by simpa only [mem_closedBall,dist_zero_right,Complex.norm_conj,norm_neg] using z.property
      have e := he ⟨-z.val,hzn⟩
      dsimp at e
      rw [hk _ z.property] at e
      have v := eg _ z.property
      rw [extendDisk_eq _ z.property, extendDisk_eq _ hzn] at v
      dsimp [y]
      rw [v]
      linear_combination -e
    have eq := hu y hy ey
    have e1 : -(X s).1 = (X s).1 := congrArg Prod.fst eq
    have e2 : g = (X s).2.2 := congrArg (fun t => t.2.2) eq
    rw [e2] at eg
    refine ⟨by linear_combination -e1 / 2, fun z h => ?_⟩
    have h' : -z ∈ closedBall (0 : ℂ) r := by simpa using h
    simpa only [neg_neg] using eg _ h'

/-- Real values on a real interval suffice for the conjugation premise of
`foldIteration` at small real parameters. -/
theorem foldRealInput (hr : 0 < r) (K : ℂ × ℂ → ℂ)
    (ha : ∀ z : Disk r, AnalyticAt ℂ K (z.val,0)) :
    ∀ᶠ s in 𝓝 (0 : ℂ), conj s = s →
      (∀ᶠ (t : ℝ) in 𝓝 (0 : ℝ), conj (K (t,s)) = K (t,s)) →
      ∀ z ∈ closedBall (0 : ℂ) r, K (conj z,conj s) = conj (K (z,s)) := by
  have h : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ z ∈ closedBall (0 : ℂ) r, AnalyticAt ℂ K (z,s) := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro z hz
    exact (continuous_swap.tendsto (0,z)) |>.eventually (ha ⟨z,hz⟩).eventually_analyticAt
  filter_upwards [h] with s hs
  intro hreal hk
  let f : ℂ → ℂ := fun z => K (z,s)
  have hf : AnalyticOnNhd ℂ f (closedBall 0 r) := by
    intro z hz
    have hp : AnalyticAt ℂ (fun w : ℂ => (w,s)) z := analyticAt_id.prod analyticAt_const
    exact (hs z hz).comp (f := fun w : ℂ => (w,s)) hp
  have hg : AnalyticOnNhd ℂ (conj ∘ f ∘ conj) (closedBall 0 r) := by
    intro z hz
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have hz' : conj z ∈ closedBall (0 : ℂ) r := by simpa using hz
    filter_upwards [(Complex.continuous_conj.tendsto z).eventually
      (hf _ hz').eventually_analyticAt] with w hw
    exact differentiableAt_conj_conj_iff.mpr hw.differentiableAt
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    filter_upwards [self_mem_nhdsWithin] with t ht'
    simpa using ht'
  have he : EqOn (conj ∘ f ∘ conj) f (closedBall 0 r) := by
    apply hg.eqOn_of_preconnected_of_frequently_eq hf (convex_closedBall _ _).isPreconnected
      (mem_closedBall_self hr.le)
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [hk.filter_mono nhdsWithin_le_nhds] with t htk
    simpa [f] using htk
  intro z hz
  rw [hreal]
  simpa [f] using congrArg conj (he hz)

end JointExpansions.AN15
