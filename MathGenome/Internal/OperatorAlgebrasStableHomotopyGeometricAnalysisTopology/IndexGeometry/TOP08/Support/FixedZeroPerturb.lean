import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FixedZeroPerturb
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSectionGeneral
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Batteries.Tactic.OpenPrivate
open private sard from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSectionGeneral

noncomputable section
open IndexGeometry.TOP05.BordismSpec Set Filter Topology MeasureTheory
open scoped ContDiff
namespace IndexGeometry.TOP08.FixedZero
set_option maxHeartbeats 800000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {m : ℕ} {P : E → V m →L[ℝ] V m} {s : E → V m} {U : Set E}

omit [FiniteDimensional ℝ E] in
private lemma fixed_deriv {x : E} (hp : ContDiffAt ℝ ∞ P x)
    (hs : ContDiffAt ℝ ∞ s x) (hf : ∀ᶠ y in 𝓝 x, P y (s y) = s y)
    (hz : s x = 0) (v : E) : P x (fderiv ℝ s x v) = fderiv ℝ s x v := by
  have ds := (hs.differentiableAt (by simp)).hasFDerivAt
  have H := ((hp.differentiableAt (by simp)).hasFDerivAt.clm_apply ds).unique
    (ds.congr_of_eventuallyEq hf)
  simpa [hz] using DFunLike.congr_fun H v

omit [FiniteDimensional ℝ E] in
private lemma regular_near (ho : IsOpen U) (hp : ContDiffOn ℝ ∞ P U)
    (hi : ∀ x ∈ U, ∀ v, P x (P x v) = P x v)
    (hs : ContDiffOn ℝ ∞ s U) (hf : ∀ x ∈ U, P x (s x) = s x)
    {x : E} (hx : x ∈ U) (hr : s x = 0 → range (fderiv ℝ s x) = range (P x)) :
    ∀ᶠ y in 𝓝 x, s y = 0 → range (fderiv ℝ s y) = range (P y) := by
  by_cases hz : s x = 0
  · let L := (fderiv ℝ s x).toLinearMap
    obtain ⟨R,hR⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
    let B : V m →ₗ[ℝ] LinearMap.range L :=
      (P x).toLinearMap.codRestrict _ (fun v => show P x v ∈ range (fderiv ℝ s x) by
        rw [hr hz]; exact mem_range_self v)
    let T := (R.comp B).toContinuousLinearMap
    have ht (v : V m) : fderiv ℝ s x (T v) = P x v :=
      congrArg Subtype.val (LinearMap.congr_fun hR (B v))
    let A := fun y => (fderiv ℝ s y).comp T + (ContinuousLinearMap.id ℝ (V m) - P y)
    have ha : (A x).IsInvertible := by
      refine ⟨ContinuousLinearEquiv.refl ℝ _, ?_⟩
      ext v : 1
      change v = fderiv ℝ s x (T v) + (v - P x v)
      rw [ht]; abel
    have hc : ContinuousAt A x :=
      (((hs.contDiffAt (ho.mem_nhds hx)).continuousAt_fderiv (by simp)).clm_comp
        continuousAt_const).add (continuousAt_const.sub (hp.continuousOn.continuousAt (ho.mem_nhds hx)))
    filter_upwards [ho.mem_nhds hx, hc.eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem ha)] with y hy hA
    intro hzy
    have hfy := fixed_deriv (hp.contDiffAt (ho.mem_nhds hy))
      (hs.contDiffAt (ho.mem_nhds hy)) (eventually_of_mem (ho.mem_nhds hy) hf) hzy
    refine Subset.antisymm (range_subset_iff.mpr fun v => ⟨_, hfy v⟩) ?_
    rintro _ ⟨v,rfl⟩
    obtain ⟨e,he⟩ := hA
    obtain ⟨w,hw⟩ := e.surjective v
    change e.toContinuousLinearMap w = v at hw
    rw [he] at hw
    refine ⟨T w, ?_⟩
    rw [← hw]
    change _ = P y (fderiv ℝ s y (T w) + (w - P y w))
    rw [map_add, map_sub, hi y hy, sub_self, add_zero, hfy]
  · filter_upwards [(hs.continuousOn.continuousAt (ho.mem_nhds hx)).eventually
      (isOpen_ne.eventually_mem hz)] with y hy
    exact fun h => (hy h).elim

/-- The free variable in the complementary plane completes the section to a
map into the ambient vector space. -/
private lemma generic (ho : IsOpen U) (hp : ContDiffOn ℝ ∞ P U)
    (hi : ∀ x ∈ U, ∀ v, P x (P x v) = P x v)
    (hs : ContDiffOn ℝ ∞ s U) (hf : ∀ x ∈ U, P x (s x) = s x)
    {ρ : E → ℝ} (hr : ContDiff ℝ ∞ ρ) :
    ∀ᵐ a : V m ∂volume, ∀ x ∈ U, ρ x ≠ 0 →
      let g := fun y => s y - ρ y • P y a
      g x = 0 → range (fderiv ℝ g x) = range (P x) := by
  let G := fun z : E × V m => (ρ z.1)⁻¹ • s z.1 + z.2 - P z.1 z.2
  let D := U ∩ {x | ρ x ≠ 0}
  have hd : IsOpen D := ho.inter (isOpen_ne.preimage hr.continuous)
  have hG (z : E × V m) (hz : z.1 ∈ D) : ContDiffAt ℝ ∞ G z :=
    ((((hr.contDiffAt.comp z contDiffAt_fst).inv hz.2).smul
      ((hs.contDiffAt (ho.mem_nhds hz.1)).comp z contDiffAt_fst)).add contDiffAt_snd).sub
      (((hp.contDiffAt (ho.mem_nhds hz.1)).comp z contDiffAt_fst).clm_apply contDiffAt_snd)
  filter_upwards [sard (hd.preimage (continuous_fst (Y := V m))) G hG] with a ha x hx hn
  let g := fun y => s y - ρ y • P y a
  change g x = 0 → range (fderiv ℝ g x) = range (P x)
  intro hz
  have hfix : G (x,a) = a := by
    simp only [G, show s x = ρ x • P x a from sub_eq_zero.mp hz, inv_smul_smul₀ hn]
    abel
  have hsur := ha (x,a) ⟨hx,hn⟩ hfix
  have px := hp.contDiffAt (ho.mem_nhds hx)
  have gx : ContDiffAt ℝ ∞ g x := (hs.contDiffAt (ho.mem_nhds hx)).sub
    (hr.contDiffAt.smul (px.clm_apply contDiffAt_const))
  have hg : ∀ᶠ y in 𝓝 x, P y (g y) = g y := by
    filter_upwards [ho.mem_nhds hx] with y hy
    simp [g,hf y hy,hi y hy]
  refine Subset.antisymm (range_subset_iff.mpr fun v => ⟨_,fixed_deriv px gx hg hz v⟩) ?_
  have eq : (fun z : E × V m => ρ z.1 • P z.1 (G z - a)) =ᶠ[𝓝 (x,a)]
      (fun z => g z.1) := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (hd.mem_nhds (show x ∈ D from ⟨hx,hn⟩))] with z hz'
    simp only [G,g,map_sub,map_add,map_smul,hf _ hz'.1,hi _ hz'.1,
      add_sub_cancel_right,smul_sub,smul_inv_smul₀ hz'.2]
  have fstD : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ E (V m)) (x,a) := hasFDerivAt_fst
  have dG := ((hG (x,a) ⟨hx,hn⟩).differentiableAt (by simp)).hasFDerivAt
  have left := (gx.differentiableAt (by simp)).hasFDerivAt.comp (x,a) fstD
  have right := ((hr.differentiable (by simp) x).hasFDerivAt.comp (x,a) fstD).smul
    (((px.differentiableAt (by simp)).hasFDerivAt.comp (x,a) fstD).clm_apply (dG.sub_const a))
  have H := left.unique (right.congr_of_eventuallyEq eq.symm)
  rintro _ ⟨v,rfl⟩
  obtain ⟨u,hu⟩ := hsur ((ρ x)⁻¹ • v)
  refine ⟨u.1, ?_⟩
  simpa [hfix,hu,smul_inv_smul₀ hn] using DFunLike.congr_fun H u

/- Uniform room for both the error before projection and the parameter,
throughout the straight homotopy. -/
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma room {K : Set E} {W : Set (E × V m)}
    (ho : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    (hp : ContinuousOn P U) (hs : ContinuousOn s U)
    (hf : ∀ x ∈ U, P x (s x) = s x) (hw : IsOpen W) (hkw : ∀ x ∈ K, (x,s x) ∈ W)
    {ρ : E → ℝ} (hr : Continuous ρ) :
    ∃ (O : Set E) (δ : ℝ), IsOpen O ∧ K ⊆ O ∧ 0 < δ ∧
      ∀ x ∈ O, ∀ b a : V m, dist b (s x) < δ → dist a 0 < δ →
      ∀ t ∈ Icc (0 : ℝ) 1, (x, (1-t) • s x + t • (P x b - ρ x • P x a)) ∈ W := by
  let F := fun z : (E × ℝ) × (V m × V m) =>
    let x := z.1.1
    let t := z.1.2
    (x, (1-t) • s x + t • (P x (s x + z.2.1) - ρ x • P x z.2.2))
  have ht : (K ×ˢ Icc (0 : ℝ) 1) ×ˢ {(0 : V m × V m)} ⊆ interior (F ⁻¹' W) := by
    rintro ⟨⟨x,t⟩,p⟩ ⟨⟨hx,_⟩,rfl : p = 0⟩
    have sx := hs.continuousAt (ho.mem_nhds (hku hx))
    have px := hp.continuousAt (ho.mem_nhds (hku hx))
    have hc : ContinuousAt F ((x,t),0) := by
      dsimp [F]
      have h1 : ContinuousAt (fun z : (E × ℝ) × (V m × V m) => z.1.1) ((x,t),0) :=
        continuousAt_fst.fst
      have h2 := sx.comp (x := ((x,t),(0 : V m × V m))) h1
      have h3 := px.comp (x := ((x,t),(0 : V m × V m))) h1
      unfold Function.comp at h2 h3
      fun_prop
    have he : F ((x,t),0) = (x,s x) := by
      simp [F,hf _ (hku hx),sub_smul]
    exact mem_interior_iff_mem_nhds.mpr (hc.preimage_mem_nhds (hw.mem_nhds (he.symm ▸ hkw x hx)))
  obtain ⟨A,B,hA,hB,hka,hb,hab⟩ := generalized_tube_lemma
    (hk.prod isCompact_Icc) isCompact_singleton isOpen_interior ht
  obtain ⟨O,T,hO,_,hko,hit,hot⟩ := generalized_tube_lemma hk isCompact_Icc hA hka
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (hb (mem_singleton _)))
  refine ⟨O,δ,hO,hko,hδ,?_⟩
  intro x hx b a h1 h2 t ht'
  have hmem : (b - s x,a) ∈ B := hball (by
    simp only [Metric.mem_ball,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,max_lt_iff]
    exact ⟨by simpa [dist_eq_norm] using h1,h2⟩)
  have H : F ((x,t),b - s x,a) ∈ W :=
    (interior_subset (s := F ⁻¹' W)) (hab (show ((x,t),b - s x,a) ∈ A ×ˢ B from ⟨hot ⟨hx,hit ht'⟩,hmem⟩))
  simpa [F] using H

private lemma smooth_relative {J A : Set E} (hj : IsOpen J) (hju : closure J ⊆ U)
    (hs : ContinuousOn s U) (ha : IsClosed A) (haj : A ⊆ J)
    {D : Set E} (hd : IsOpen D) (had : A ⊆ D)
    (hsd : ContDiffOn ℝ ∞ s D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : E → V m, ContDiff ℝ ∞ b ∧ EqOn b s A ∧ ∀ x ∈ J, dist (b x) (s x) < δ := by
  obtain ⟨f,he⟩ := ContinuousMap.exists_restrict_eq isClosed_closure
    (⟨_,continuousOn_iff_continuous_domRestrict.mp (hs.mono hju)⟩ : C(closure J,V m))
  have hf : EqOn f s J := fun x hx => DFunLike.congr_fun he ⟨x,subset_closure hx⟩
  have H : ContDiffOn ℝ ∞ f (D ∩ J) :=
    (hsd.mono inter_subset_left).congr (fun _ hx => hf hx.2)
  obtain ⟨b,hb,he',heq,_⟩ := f.continuous.exists_contDiff_approx_and_eqOn ⊤
    continuous_const (fun _ => hδ) ha ((hd.inter hj).mem_nhdsSet.mpr (subset_inter had haj)) H
  refine ⟨b,hb,heq.trans (hf.mono haj),fun x hx => ?_⟩
  rw [← hf hx]
  exact he' x

theorem perturb : FixedZeroSpec.perturb := by
  intro E _ _ _ m U K C P s W ho hk hku hp hi hs hf hc hck hD hreg hw hkw
  obtain ⟨D,hd,hcd,hdu,hsd⟩ := hD
  obtain ⟨J,hj,hkj,hju⟩ := normal_exists_closure_subset hk.isClosed ho hku
  have hju' : J ⊆ U := subset_closure.trans hju
  let R := {x | s x = 0 → range (fderiv ℝ s x) = range (P x)}
  have hcr : C ⊆ interior R := fun x hx => mem_interior_iff_mem_nhds.mpr
    (regular_near hd (hp.mono hdu) (fun y hy => hi y (hdu hy)) hsd
      (fun y hy => hf y (hdu hy)) (hcd hx) (hreg x hx))
  obtain ⟨A,ha,hca,hat⟩ := normal_exists_closure_subset hc
    ((hd.inter hj).inter isOpen_interior)
    (subset_inter (subset_inter hcd (hck.trans hkj)) hcr)
  obtain ⟨B,hB,hcb,hba⟩ := normal_exists_closure_subset hc ha hca
  obtain ⟨ρ,hr,hrange,hzero,_⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed
    (n := ⊤) (isClosed_closure (s := B)) isClosed_empty (by simp)
  obtain ⟨T,δ,ht,hkt,hδ,hroom⟩ := room ho hk hku hp.continuousOn hs hf hw hkw hr.continuous
  obtain ⟨b,hb,hbs,hclose⟩ := smooth_relative hj hju hs (isClosed_closure (s := A))
    (fun _ hx => (hat hx).1.2) hd (fun _ hx => (hat hx).1.1) hsd hδ
  let q := fun x => P x (b x)
  have hq : ContDiffOn ℝ ∞ q U := hp.clm_apply hb.contDiffOn
  have hqf : ∀ x ∈ U, P x (q x) = q x := fun x hx => hi x hx _
  have heq : EqOn q s A := by
    intro x hx
    change P x (b x) = s x
    rw [hbs (subset_closure hx),hf _ (hdu (hat (subset_closure hx)).1.1)]
  have H := generic ho hp hi hq hqf hr
  obtain ⟨a,hsmall,hgood⟩ : ∃ a : V m, dist a 0 < δ ∧
      ∀ x ∈ U, ρ x ≠ 0 → let g := fun y => q y - ρ y • P y a
                         g x = 0 → range (fderiv ℝ g x) = range (P x) := by
    by_contra! hn
    apply (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hδ :
      (Metric.ball (0 : V m) δ).Nonempty)).ne'
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [H] with a h
    intro hmem
    obtain ⟨x,hx,hne,hbad⟩ := hn a hmem
    exact hbad (h x hx hne)
  let g := fun y => q y - ρ y • P y a
  refine ⟨J ∩ T,g,hj.inter ht,subset_inter hkj hkt,inter_subset_left.trans hju',
    (hq.sub (hr.contDiffOn.smul (hp.clm_apply contDiffOn_const))).mono
      (inter_subset_left.trans hju'),?_,?_,?_,?_⟩
  · intro x hx
    simp only [g,map_sub,map_smul,hqf _ (hju' hx.1),hi _ (hju' hx.1)]
  · refine ⟨B ∩ (J ∩ T),hB.inter (hj.inter ht),
      subset_inter hcb (hck.trans (subset_inter hkj hkt)),inter_subset_right,?_⟩
    intro x hx
    have hx' := subset_closure hx.1
    change q x - ρ x • P x a = s x
    rw [(hzero x).mp hx',zero_smul,sub_zero,heq (hba hx')]
  · intro x hx hz
    have xu := hju' hx.1
    by_cases hρ : ρ x = 0
    · have xa := hba ((hzero x).mpr hρ)
      have hmin : IsLocalMin ρ x := Eventually.of_forall fun y => by
        show ρ x ≤ ρ y
        rw [hρ]
        exact (hrange (mem_range_self y)).1
      have d := (hq.differentiableOn (by simp) x xu).differentiableAt (ho.mem_nhds xu)
      have da := ((hp.contDiffAt (ho.mem_nhds xu)).clm_apply
        (contDiffAt_const (c := a))).differentiableAt (by simp)
      have dg : fderiv ℝ g x = fderiv ℝ q x := by
        have H' := (d.hasFDerivAt.sub ((hr.differentiable (by simp) x).hasFDerivAt.smul
          da.hasFDerivAt)).fderiv
        simpa [hρ,hmin.fderiv_eq_zero,g] using! H'
      have eq : q =ᶠ[𝓝 x] s := eventually_of_mem (ha.mem_nhds xa) heq
      rw [dg,eq.fderiv_eq]
      have reg : x ∈ R := interior_subset (hat (subset_closure xa)).2
      apply reg
      simpa [g,hρ,heq xa] using hz
    · exact hgood x xu hρ hz
  · intro x hx
    exact hroom x hx.2 (b x) a (hclose x hx.1) hsmall

end IndexGeometry.TOP08.FixedZero
