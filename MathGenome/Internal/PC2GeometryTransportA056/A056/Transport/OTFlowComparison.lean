import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTFlowComparison
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTBackwardTests
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTMixtureEstimates
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C04_01
import Batteries.Tactic.OpenPrivate
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
open MeasureTheory Filter Function Set
open scoped Topology RealInnerProductSpace ContDiff NNReal
namespace A056.OT.Mixture
variable {n : ℕ} {μ : ProbabilityMeasure (E n)} {κ a b t : ℝ}
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

private lemma smoothExt {α β : ProbabilityMeasure (E n)}
    (h : ∀ f : E n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ x, f x ∂(α : Measure (E n)) = ∫ x, f x ∂(β : Measure (E n))) : α = β := by
  apply Subtype.ext
  change (α : Measure (E n)) = (β : Measure (E n))
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  apply eq_of_dist_eq_zero
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨g,hg,hgf,hs⟩ := f.continuous.exists_contDiff_approx ⊤
    (ε := fun _ => ε/2) continuous_const (fun _ => by positivity)
  have cg : HasCompactSupport g := f.hasCompactSupport.mono hs
  have est (γ : ProbabilityMeasure (E n)) :
      dist (∫ x, g x ∂(γ : Measure (E n))) (∫ x, f x ∂(γ : Measure (E n))) ≤ ε/2 := by
    change dist _ (∫ x, f.toContinuousMap x ∂(γ : Measure (E n))) ≤ ε/2
    rw [dist_eq_norm, ← integral_sub (hg.continuous.integrable_of_hasCompactSupport cg)
      (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)]
    simpa using norm_integral_le_of_norm_le_const (μ := (γ : Measure (E n)))
      (f := fun x => g x - f x) (C := ε/2)
      (ae_of_all _ fun x => by rw [← dist_eq_norm]; exact (hgf x).le)
  have H := est α
  rw [h g hg cg, dist_comm] at H
  exact (dist_triangle _ _ _).trans ((add_le_add H (est β)).trans (by linarith))

private lemma smoothV (h : BoundedLaw μ) (hk : 0 ≤ κ) :
    ContDiffOn ℝ ∞ (uncurry (velocity μ κ)) (Ioi 0 ×ˢ univ) := by
  let f := fun p : ℝ × E n => Real.log (rho μ κ p.1 p.2) + ouPotential κ p.2
  have hf : ContDiffOn ℝ ∞ f (Ioi 0 ×ˢ univ) := by
    apply ((smooth_rho h hk).log (fun p hp => (rho_pos h hk hp.1 p.2).ne')).add
    unfold ouPotential
    simp_rw [div_eq_mul_inv]
    exact ((contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd)).mul contDiff_const).contDiffOn
  have H := (hf.fderiv_of_isOpen (isOpen_Ioi.prod isOpen_univ) (m := ∞)
    (by simp)).clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ (E n)))
  apply (((InnerProductSpace.toDual ℝ (E n)).symm.contDiff.comp_contDiffOn H).neg).congr
  rintro ⟨r,x⟩ hr
  have D := (hf.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hr)).differentiableAt (by simp)
  have A := D.hasFDerivAt.comp x ((hasFDerivAt_const r x).prodMk (hasFDerivAt_id x))
  change -((InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ (f ∘ fun y => (r,y)) x)) = _
  rw [A.fderiv]
  rfl

private def divF (g : E n → E n) (x : E n) :=
  ∑ i : Fin n, ⟪fderiv ℝ g x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫

private lemma intDiv {g : E n → E n} (hg : ContDiff ℝ 1 g) (cg : HasCompactSupport g) :
    ∫ x, divF g x = 0 := by
  have aux (e : E n) : Integrable (fun x => ⟪fderiv ℝ g x e,e⟫) volume ∧
      ∫ x, ⟪fderiv ℝ g x e,e⟫ = 0 := by
    let L := innerSL ℝ e
    have eq (x) : ⟪fderiv ℝ g x e,e⟫ = fderiv ℝ (L ∘ g) x e := by
      rw [(L.hasFDerivAt.comp x (hg.differentiable (by simp) x).hasFDerivAt).fderiv]
      exact real_inner_comm _ _
    simp_rw [eq]
    have hc := cg.comp_left (g := L) (map_zero _)
    have hd : ContDiff ℝ 1 (L ∘ g) := L.contDiff.comp hg
    have hi := ((hd.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e))).integrable_of_hasCompactSupport
      (μ := volume) ((hc.fderiv ℝ).comp_left (g := fun D : E n →L[ℝ] ℝ => D e) rfl)
    refine ⟨hi,?_⟩
    simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := fun _ => (1 : ℝ)) (g := L ∘ g) (v := e)
      (by simp) (by simpa using hi) (by simpa only [one_mul] using hd.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
      (fun _ _ => differentiableAt_const _) (fun x _ => hd.differentiable (by simp) x)
  unfold divF
  rw [integral_finsetSum _ (fun i _ => (aux _).1)]
  exact Finset.sum_eq_zero fun _ _ => (aux _).2

private lemma divProd {g : E n → E n} {f : E n → ℝ} {x : E n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    divF (f • g) x = f x * divF g x + fderiv ℝ f x (g x) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have E1 : (∑ i, fderiv ℝ f x (e i) * ⟪g x,e i⟫) = fderiv ℝ f x (g x) := by
    have A := congrArg (fderiv ℝ f x) (e.sum_repr (g x))
    simp only [map_sum, map_smul, smul_eq_mul, OrthonormalBasis.repr_apply_apply] at A
    simpa only [real_inner_comm (g x), mul_comm] using A
  unfold divF
  rw [(hf.hasFDerivAt.smul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, inner_add_left, real_inner_smul_left,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  simpa only [e, EuclideanSpace.basisFun_apply] using E1

private lemma timeIntegral {q : ℝ × E n → ℝ} {L : Set (E n)}
    (hq : ContDiffOn ℝ 1 q (Ioo a b ×ˢ univ)) (hc : IsCompact L)
    (hs : ∀ r ∈ Ioo a b, ∀ x ∉ L, q (r,x) = 0) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun r => ∫ x, q (r,x)) (∫ x, fderiv ℝ q (t,x) (1,0)) t := by
  let D := fun p => fderiv ℝ q p (1,0)
  have hd : ContinuousOn D (Ioo a b ×ˢ univ) :=
    (hq.fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ) (m := 0) (by simp)).continuousOn.clm_apply
      continuousOn_const
  have der (r) (hr : r ∈ Ioo a b) (x : E n) : HasDerivAt (fun u => q (u,x)) (D (r,x)) r :=
    ((hq.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show (r,x) ∈ Ioo a b ×ˢ (univ : Set (E n)) from ⟨hr,trivial⟩))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r x))
  obtain ⟨s,hs1,hs2⟩ := exists_between ht.1
  obtain ⟨u,hu1,hu2⟩ := exists_between ht.2
  have sub : Icc s u ⊆ Ioo a b := Icc_subset_Ioo hs1 hu2
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hc).exists_bound_of_continuousOn
    (hd.mono (prod_mono sub (subset_univ _)))
  have sl (r) (hr : r ∈ Ioo a b) : Continuous (fun x : E n => q (r,x)) :=
    hq.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hr,trivial⟩)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r x => q (r,x)) (F' := fun r x => D (r,x)) (μ := volume)
    (bound := L.indicator fun _ => M) (Icc_mem_nhds hs2 hu1)
    (Eventually.mono (Ioo_mem_nhds ht.1 ht.2 : ∀ᶠ r in 𝓝 t, r ∈ Ioo a b) fun r hr =>
      (sl r hr).aestronglyMeasurable)
    ((sl t ht).integrable_of_hasCompactSupport (.of_support_subset_isCompact hc
      fun x hx => by by_contra hn; exact hx (hs t ht x hn)))
    (hd.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,trivial⟩)).aestronglyMeasurable
    (ae_of_all _ fun x r hr => ?_)
    ((integrable_indicator_iff hc.measurableSet).2 (integrableOn_const (C := M) (hc.measure_lt_top (μ := volume)).ne))
    (ae_of_all _ fun x r hr => der r (sub hr) x)).2
  by_cases hx : x ∈ L
  · rw [indicator_of_mem hx]
    exact hM (r,x) ⟨hr,hx⟩
  have hz : D (r,x) = 0 := (der r (sub hr) x).unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
    (isOpen_Ioo.eventually_mem (sub hr) |>.mono fun y hy => hs y hy x hx))
  simp [hx,hz]
private lemma constantTest (h : BoundedLaw μ) (hk : 0 ≤ κ) (ha : 0 < a)
    {ψ : ℝ × E n → ℝ} (hp : ContDiffOn ℝ 1 ψ (Icc a b ×ˢ univ))
    {L : Set (E n)} (hc : IsCompact L) (hs : ∀ r ∈ Icc a b, ∀ x ∉ L, ψ (r,x) = 0)
    (hd : ∀ r ∈ Icc a b, ∀ x, ∃ D : ℝ × E n →L[ℝ] ℝ,
      HasFDerivWithinAt ψ D (Icc a b ×ˢ univ) (r,x) ∧ D (1,velocity μ κ r x) = 0)
    {s : ℝ} (hs' : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    ∫ x, ψ (s,x) ∂(ouFlow κ s μ : Measure (E n)) =
    ∫ x, ψ (t,x) ∂(ouFlow κ t μ : Measure (E n)) := by
  let R := uncurry (rho μ κ)
  let q := fun p => ψ p * R p
  have hR : ContDiffOn ℝ 1 R (Ioo a b ×ˢ univ) :=
    ((smooth_rho h hk).of_le (by simp)).mono fun _ hp => ⟨ha.trans hp.1.1,trivial⟩
  have hP := hp.mono (prod_mono (Ioo_subset_Icc_self (a := a) (b := b)) (Subset.refl _))
  have eq (r) (hr : r ∈ Ioo a b) :
      ∫ x, ψ (r,x) ∂(ouFlow κ r μ : Measure (E n)) = ∫ x, q (r,x) := by
    have pos := ha.trans hr.1
    rw [density h hk pos, integral_withDensity_eq_integral_toReal_smul
      ((rho_diff h κ r).continuous.measurable.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply MeasureTheory.integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only
      rw [ENNReal.toReal_ofReal (rho_pos h hk pos x).le,smul_eq_mul,mul_comm]; rfl
  have der (r) (hr : r ∈ Ioo a b) : HasDerivAt (fun u => ∫ x, q (u,x)) 0 r := by
    have pos := ha.trans hr.1
    let f := fun x => ψ (r,x)
    let g := fun x => rho μ κ r x • velocity μ κ r x
    have hf : ContDiff ℝ 1 f := contDiff_iff_contDiffAt.mpr fun x =>
      (hP.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show (r,x) ∈ Ioo a b ×ˢ (univ : Set (E n)) from ⟨hr,trivial⟩))).comp x
          (contDiffAt_const.prodMk contDiffAt_id)
    have hg : ContDiff ℝ 1 g := by
      have A : ContDiffOn ℝ 1 (fun p : ℝ × E n => rho μ κ p.1 p.2 • velocity μ κ p.1 p.2)
          (Ioi 0 ×ˢ univ) := ((smooth_rho h hk).smul (smoothV h hk)).of_le (by simp)
      exact contDiff_iff_contDiffAt.mpr fun x =>
        (A.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
          (show (r,x) ∈ Ioi 0 ×ˢ (univ : Set (E n)) from ⟨pos,trivial⟩))).comp x
            (contDiffAt_const.prodMk contDiffAt_id)
    have cf : HasCompactSupport f := .of_support_subset_isCompact hc fun x hx => by
      by_contra hn
      exact hx (hs r (Ioo_subset_Icc_self hr) x hn)
    have H := timeIntegral (q := q) (hP.mul hR) hc
      (fun u hu x hx => by simp [q,hs u (Ioo_subset_Icc_self hu) x hx]) hr
    have iden (x) : fderiv ℝ q (r,x) (1,0) = -divF (f • g) x := by
      obtain ⟨D,dD,hD⟩ := hd r (Ioo_subset_Icc_self hr) x
      have A := dD.hasFDerivAt (prod_mem_nhds (Icc_mem_nhds hr.1 hr.2) univ_mem)
      have B := ((hR.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show (r,x) ∈ Ioo a b ×ˢ (univ : Set (E n)) from ⟨hr,trivial⟩))).differentiableAt
        (by simp)).hasFDerivAt
      have C : deriv (fun u => rho μ κ u x) r = fderiv ℝ R (r,x) (1,0) :=
        (B.comp_hasDerivAt (l := R) (f := fun u => (u,x)) r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r x))).deriv
      have J : fderiv ℝ f x (g x) = rho μ κ r x * D (0,velocity μ κ r x) := by
        have X : HasFDerivAt f (D.comp (ContinuousLinearMap.inr ℝ ℝ (E n))) x :=
          A.comp x ((hasFDerivAt_const r x).prodMk (hasFDerivAt_id x))
        rw [X.fderiv]
        change D (0,rho μ κ r x • velocity μ κ r x) = _
        rw [← smul_eq_mul, ← map_smul]
        simp
      have U : D (1,0) + D (0,velocity μ κ r x) = 0 := by rw [← map_add]; simpa using hD
      have V : fderiv ℝ R (r,x) (1,0) + divF g x = 0 := by
        rw [← C]; exact continuity_eq h hk pos x
      rw [divProd (hf.differentiable (by simp) x) (hg.differentiable (by simp) x), J]
      unfold q
      rw [(A.fun_mul B).fderiv]
      simp only [smul_apply,add_apply,smul_eq_mul]
      change ψ (r,x) * _ + rho μ κ r x * _ = -(ψ (r,x) * _ + _)
      rw [eq_neg_of_add_eq_zero_left U,eq_neg_of_add_eq_zero_left V]
      ring
    simp_rw [iden,integral_neg,intDiv (hf.smul hg) cf.smul_right,neg_zero] at H
    exact H
  rw [eq s hs',eq t ht]
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr => (der r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (der r hr).deriv) hs' ht

private lemma boundsV (h : BoundedLaw μ) (hk : 0 ≤ κ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ K : ℝ≥0, ∀ r ∈ Icc a b, LipschitzWith K (velocity μ κ r) ∧
      ∀ x, ‖velocity μ κ r x‖ ≤ K * (1 + ‖x‖) := by
  obtain ⟨_,C,_,hc,H⟩ := estimates μ h hk a b ha hab
  refine ⟨⟨C,hc.le⟩,fun r hr => ⟨LipschitzWith.of_dist_le_mul ?_, fun x =>
    (H r hr x).2.2.2.1⟩⟩
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  exact (H r hr x).2.2.2.2 y

open private compare from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTVelocityFlow

theorem push : pushSpec := by
  intro n μ h κ hk a b s ha hs F init der t ht
  let l := a/2
  let u := b+1
  have hl : 0 < l := by unfold l; positivity
  have sub : Icc a b ⊆ Ioo l u := Icc_subset_Ioo (by unfold l; linarith) (by unfold u; linarith)
  have sub' : Icc a b ⊆ Icc l u := sub.trans Ioo_subset_Icc_self
  have ss := sub' hs
  have tt := sub' ht
  obtain ⟨K,H⟩ := boundsV h hk hl (ss.1.trans ss.2)
  have hv := (smoothV h hk).mono (show Icc l u ×ˢ univ ⊆ Ioi 0 ×ˢ (univ : Set (E n))
    from fun _ hp => ⟨hl.trans_le hp.1.1,trivial⟩)
  have lip := fun r hr => (H r hr).1
  obtain ⟨S,C,I,D,P,_,B,G,_⟩ := OTVelocityFlow.existsFlow _ K hv.continuousOn lip
  have he : F t = S s t := by
    funext x
    have J := compare (v := velocity μ κ) (f := fun r => F r x)
      (g := fun r => S s r x) (fun r hr => lip r (sub' hr)) (der x)
      (fun r hr => (D s ss x r (sub' hr)).mono sub') hs ht
    simpa [init,I s ss] using J
  rw [he]
  have m := (B s ss t tt).continuous.measurable
  refine ⟨m,smoothExt ?_⟩
  intro φ hf cf
  obtain ⟨hp,⟨L,hL,hz⟩,endpt,hd⟩ :=
    OTBackwardTests.backwardTests _ K S C hv lip I D P B G t tt φ hf cf
  rw [ProbabilityMeasure.toMeasure_map,MeasureTheory.integral_map m.aemeasurable hf.continuous.aestronglyMeasurable]
  exact (constantTest h hk hl hp hL hz hd (sub hs) (sub ht)).trans
    (MeasureTheory.integral_congr_ae (ae_of_all _ endpt))


private abbrev Law (n : ℕ) := Pp (E n) 2 (by norm_num)
private abbrev Plan (n : ℕ) := ProbabilityMeasure (E n × E n)
private def cost (z : E n × E n) := ‖z.1 - z.2‖ ^ 2 / 2
private lemma planValue {α β : Law n} {π : Plan n} (hp : π ∈ couplings α.law β.law) :
    Wp α β ^ 2 / 2 ≤ ∫ z, cost z ∂π.toMeasure ∧
    (IsPowerOptimal α β π → Wp α β ^ 2 / 2 = ∫ z, cost z ∂π.toMeasure) := by
  have l : kantorovich (powerCost 2) α.law β.law ≤ planCost (powerCost 2) π :=
    iInf₂_le π hp
  have p := planCost_power (μ := α) (ν := β) hp
  have w := wp_rpow α β
  unfold cost
  rw [integral_div]
  simp_rw [← dist_eq_norm, ← Real.rpow_two]
  exact ⟨div_le_div_of_nonneg_right (EReal.coe_le_coe_iff.mp (w.le.trans (l.trans p.le)))
    (by norm_num), fun opt => congrArg (· / 2) (EReal.coe_injective (w.trans (opt.2.symm.trans p)))⟩

private lemma movePlan {α β γ : Law n} {π : Plan n} (hp : π ∈ couplings α.law β.law)
    {F : E n → E n} (hf : IsTransportMap α.law γ.law F) :
    Wp γ β ^ 2 / 2 ≤ ∫ z, cost (F z.1,z.2) ∂π.toMeasure := by
  let T := fun z : E n × E n => (F z.1,z.2)
  have m : Measurable T := (hf.1.comp measurable_fst).prodMk measurable_snd
  have p : π.map T ∈ couplings γ.law β.law := by
    constructor
    · apply Subtype.ext
      rw [← hf.2, ← hp.1]
      change (π.toMeasure.map T).map Prod.fst = (π.toMeasure.map Prod.fst).map F
      rw [Measure.map_map measurable_fst m, Measure.map_map hf.1 measurable_fst]
      rfl
    · apply Subtype.ext
      rw [← hp.2]
      change (π.toMeasure.map T).map Prod.snd = π.toMeasure.map Prod.snd
      rw [Measure.map_map measurable_snd m]
      rfl
  have le := (planValue (α := γ) (β := β) p).1
  rw [ProbabilityMeasure.toMeasure_map, MeasureTheory.integral_map m.aemeasurable
    (show Continuous (cost (n := n)) by unfold cost; fun_prop).aestronglyMeasurable] at le
  exact le

private lemma coordLp {α : Law n} {π : Plan n} {f : E n × E n → E n}
    (mf : Measurable f) (e : π.map f = α.law) :
    MemLp f 2 π.toMeasure := by
  have A : MemLp id 2 α.law.toMeasure :=
    (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2
      (by simpa using (euclideanMomentIff (p := 2) (by norm_num) α.law).mp α.2)
  exact A.comp_measurePreserving (f := f) ⟨mf, by rw [← e, ProbabilityMeasure.toMeasure_map]⟩


private lemma costDeriv {α β : Law n} {π : Plan n} (hp : π ∈ couplings α.law β.law)
    {v F : ℝ → E n → E n} {K C : ℝ≥0} (ht : t ∈ Ioo a b)
    (hv : ∀ r ∈ Icc a b, LipschitzWith K (v r) ∧ ∀ x, ‖v r x‖ ≤ K * (1 + ‖x‖))
    (init : ∀ x, F t x = x)
    (der : ∀ x r, r ∈ Icc a b → HasDerivWithinAt (fun u => F u x) (v r (F r x)) (Icc a b) r)
    (lip : ∀ r ∈ Icc a b, LipschitzWith C (F r))
    (growth : ∀ r ∈ Icc a b, ∀ x, ‖F r x‖ ≤ C * (1 + ‖x‖)) :
    Integrable (fun z => ⟪z.1 - z.2,v t z.1⟫) π.toMeasure ∧
    HasDerivAt (fun r => ∫ z, cost (F r z.1,z.2) ∂π.toMeasure)
      (∫ z, ⟪z.1 - z.2,v t z.1⟫ ∂π.toMeasure) t := by
  let B := fun z : E n × E n => (C : ℝ) * (1 + ‖z.1‖)
  let M := fun z : E n × E n => (B z + ‖z.2‖) * ((K : ℝ) * (1 + B z))
  have hB : MemLp B 2 π.toMeasure :=
    ((memLp_const (1 : ℝ)).add (coordLp (α := α) measurable_fst hp.1).norm).const_mul (C : ℝ)
  have hM : Integrable M π.toMeasure :=
    (hB.add (coordLp (α := β) measurable_snd hp.2).norm).integrable_mul
      (((memLp_const (1 : ℝ)).add hB).const_mul (K : ℝ))
  let d := fun r (z : E n × E n) => ⟪F r z.1 - z.2,v r (F r z.1)⟫
  have tc := Ioo_subset_Icc_self ht
  have A : Integrable (fun z => cost (F t z.1,z.2)) π.toMeasure := by
    simpa [cost,init,dist_eq_norm] using
      (couplingMoment (p := 2) (by norm_num) α.2 β.2 hp).div_const 2
  have D : Continuous (d t) :=
    (((lip _ tc).continuous.comp continuous_fst).sub continuous_snd).inner
      ((hv _ tc).1.continuous.comp ((lip _ tc).continuous.comp continuous_fst))
  have bound (z) (r) (hr : r ∈ Ioo a b) : ‖d r z‖ ≤ M z := by
    have c := Ioo_subset_Icc_self hr
    have L : ‖F r z.1‖ ≤ B z := growth r c z.1
    refine (norm_inner_le_norm _ _).trans (mul_le_mul
      ((norm_sub_le _ _).trans (add_le_add L le_rfl))
      (((hv r c).2 _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl L) K.coe_nonneg))
      (norm_nonneg _) (add_nonneg ((norm_nonneg _).trans L) (norm_nonneg _)))
  have diff (z : E n × E n) (r) (hr : r ∈ Ioo a b) :
      HasDerivAt (fun u => cost (F u z.1,z.2)) (d r z) r := by
    have H := (der z.1 r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
    simpa [cost,d] using (H.sub_const z.2).norm_sq.div_const 2
  have J := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r (z : E n × E n) => cost (F r z.1,z.2)) (F' := d)
    (Ioo_mem_nhds ht.1 ht.2)
    (Eventually.mono (isOpen_Ioo.eventually_mem ht) fun r hr =>
      (show Continuous (fun z : E n × E n => cost (F r z.1,z.2)) by
        have := (lip r (Ioo_subset_Icc_self hr)).continuous
        unfold cost
        fun_prop).aestronglyMeasurable)
    A D.aestronglyMeasurable (ae_of_all _ bound) hM (ae_of_all _ diff)
  simpa only [d,init] using J

theorem comparison : comparisonSpec := by
  intro n μ h κ hk
  have hm : HasFiniteMoment 2 μ := (euclideanMomentIff (p := 2) (by norm_num) μ).mpr
    (h.int (continuous_norm.rpow_const (fun _ => Or.inr (by norm_num))))
  have fin (t : ℝ) : HasFiniteMoment 2 (ouFlow κ (max t 0) μ) := by
    obtain ⟨_,H⟩ := (OUExistence.existence hk μ hm).2 (max t 0) (le_max_right _ _)
    exact (H _ ⟨le_max_right _ _,le_rfl⟩).1
  let m : ℝ → Law n := fun t => ⟨_,fin t⟩
  have law (t : ℝ) (ht : 0 < t) : (m t).law = ouFlow κ t μ := by
    change ouFlow κ (max t 0) μ = _
    rw [max_eq_left ht.le]
  refine ⟨m,law,?_⟩
  intro t ht ν π opt
  let a := t/2
  let b := t+1
  have ha : 0 < a := by unfold a; positivity
  have ti : t ∈ Ioo a b := ⟨by unfold a; linarith,by unfold b; linarith⟩
  have tc := Ioo_subset_Icc_self ti
  obtain ⟨K,H⟩ := boundsV h hk ha (tc.1.trans tc.2)
  obtain ⟨S,C,I,D,_,_,B,G,_⟩ := OTVelocityFlow.existsFlow (velocity μ κ) K
    ((smoothV h hk).continuousOn.mono fun _ hp => ⟨ha.trans_le hp.1.1,trivial⟩)
    (fun r hr => (H r hr).1)
  obtain ⟨hi,hd⟩ := costDeriv (α := m t) (β := ν) (F := S t)
    opt.1 ti H (I t tc) (D t tc) (B t tc) (G t tc)
  refine ⟨hi,?_⟩
  intro c hc
  have ev : ∀ᶠ u : ℝ in 𝓝[>] 0, t+u ∈ Icc a b := by
    have T : Tendsto (fun u : ℝ => t+u) (𝓝[>] 0) (𝓝 (t+0)) :=
      (continuous_const.add continuous_id).continuousWithinAt
    exact T (by rw [add_zero]; exact Icc_mem_nhds ti.1 ti.2)
  have lim := hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (a := (0 : ℝ)))
  filter_upwards [ev,self_mem_nhdsWithin,lim.eventually (gt_mem_nhds hc)] with u hu pos le
  have move : IsTransportMap (m t).law (m (t+u)).law (S t (t+u)) := by
    rw [law t ht,law _ (ha.trans_le hu.1)]
    exact push h hk ha tc (S t) (I t tc) (D t tc) _ hu
  have eq := (planValue (α := m t) (β := ν) opt.1).2 opt
  have upper := movePlan (α := m t) (β := ν) (γ := m (t+u)) opt.1 move
  simp only [I t tc,smul_eq_mul] at le
  rw [eq,div_eq_inv_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub upper le_rfl)
    (inv_nonneg.mpr (show 0 < u from pos).le)) le

end A056.OT.Mixture
