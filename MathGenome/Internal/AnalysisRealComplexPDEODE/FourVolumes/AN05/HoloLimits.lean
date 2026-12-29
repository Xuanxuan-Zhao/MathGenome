import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.HoloLimits
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_PRODUCT_CAUCHY
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.UniformSpace.UniformApproximation

noncomputable section
open Filter Metric
namespace FourVolumes.AN05
variable {n : ℕ} {ι : Type} {p : Filter ι} {U : Set (Cn n)}
    {F : ι → Cn n → ℂ} {f g : Cn n → ℂ}

private lemma ambientUniform (h : TendstoCompactOpenOn F f p U)
    (K : Set (Cn n)) (hs : K ⊆ U) (hk : IsCompact K) :
    TendstoUniformlyOn F f p K := by
  have hc : IsCompact ((Subtype.val : U → Cn n) ⁻¹' K) := by
    rw [Subtype.isCompact_iff, Set.image_preimage_eq_inter_range, Subtype.range_val,
      Set.inter_eq_self_of_subset_left hs]
    exact hk
  intro s hs'
  filter_upwards [h _ hc s hs'] with i hi x hx
  exact hi ⟨x, hs hx⟩ hx

private lemma separateOfDiff (ho : IsOpen U) (h : DifferentiableOn ℂ f U) :
    SeparatelyHolomorphicOn f U := by
  refine ⟨ho, fun a ha j => ?_⟩
  have ha' : Function.update a j (a j) ∈ U := by simpa using ha
  exact (h.differentiableAt (ho.mem_nhds ha')).comp _
    (hasDerivAt_update a j (a j)).differentiableAt

private lemma limitHolo [p.NeBot] (ho : IsOpen U)
    (hF : ∀ i, DifferentiableOn ℂ (F i) U) (h : TendstoCompactOpenOn F f p U) :
    HolomorphicOn f U := by
  have hl := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mpr (ambientUniform h)
  refine holomorphicOfSeparate (hl.continuousOn
    (Eventually.of_forall fun i => (hF i).continuousOn).frequently) ⟨ho, ?_⟩
  intro a ha j
  let e : ℂ → Cn n := Function.update a j
  have he : Differentiable ℂ e := fun z => (hasDerivAt_update a j z).differentiableAt
  have hl' := hl.comp e (Set.mapsTo_preimage e U) he.continuous.continuousOn
  have hd : ∀ᶠ i in p, DifferentiableOn ℂ (F i ∘ e) (e ⁻¹' U) :=
    Eventually.of_forall fun i => (hF i).comp he.differentiableOn (Set.mapsTo_preimage e U)
  have hv := ho.preimage he.continuous
  exact (hl'.differentiableOn hd hv).differentiableAt
    (hv.mem_nhds (show a j ∈ e ⁻¹' U by simpa [e] using ha))

private lemma mixedSub {a : Cn n} {r : Polyradius n}
    (ho : IsOpen U) (hs : closedPolydisc a r ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) (α : MultiIndex n) :
    mixedDeriv α f a - mixedDeriv α g a = mixedDeriv α (f - g) a := by
  obtain ⟨_, _, c, hc, _⟩ := (productCauchy hs hf.continuousOn (separateOfDiff ho hf)).2
  obtain ⟨_, _, d, hd, _⟩ := (productCauchy hs hg.continuousOn (separateOfDiff ho hg)).2
  have hcd : HasPolydiscSeries (f - g) (c - d) a r := by
    apply powerOfSum
    intro z hz
    simpa only [Pi.sub_apply, sub_mul] using (hc.2 z hz).sub (hd.2 z hz)
  rw [(powerMixed hc α).2.2.2.2, (powerMixed hd α).2.2.2.2,
    (powerMixed hcd α).2.2.2.2, Pi.sub_apply, mul_sub]

theorem holomorphicLimit :
  ∀ {n : ℕ} {ι : Type} {p : Filter ι} [p.NeBot] {U : Set (Cn n)}
    {F : ι → Cn n → ℂ} {f : Cn n → ℂ}, IsOpen U →
    (∀ i, HolomorphicOn (F i) U) → TendstoCompactOpenOn F f p U →
    HolomorphicOn f U ∧ ∀ α : MultiIndex n,
      TendstoCompactOpenOn (fun i => mixedDeriv α (F i)) (mixedDeriv α f) p U := by
  intro n ι p hp U F f ho hF h
  have hd := fun i => powerDifferentiable (hF i)
  have hf := limitHolo ho hd h
  refine ⟨hf, ?_⟩
  intro α K hk
  have hc := hk.image (continuous_subtype_val (p := fun x => x ∈ U))
  have hs : Subtype.val '' K ⊆ U := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  obtain ⟨δ, hδ, hu⟩ := hc.exists_cthickening_subset_open ho hs
  let r : Polyradius n := ⟨fun _ => δ, fun _ => hδ⟩
  have hr : 0 < radiusPow r α := Finset.prod_pos fun j _ => pow_pos (r.property j) _
  have hn : multiFactorial α ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
  have hm : 0 < ‖(multiFactorial α : ℂ)‖ := norm_pos_iff.mpr (by exact_mod_cast hn)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (ambientUniform h _ hu hc.cthickening)
    _ (mul_pos (div_pos hε hm) hr)] with i hi z hz
  have hb : closedPolydisc z.val r ⊆ cthickening δ (Subtype.val '' K) := by
    intro w hw
    apply closedBall_subset_cthickening (Set.mem_image_of_mem Subtype.val hz) δ
    rw [mem_closedBall, dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg hδ.le).mpr hw
  have df := powerDifferentiable hf
  have dg := df.sub (hd i)
  obtain ⟨M, hM, c, hC, he, _⟩ :=
    (productCauchy (hb.trans hu) dg.continuousOn (separateOfDiff ho dg)).2
  have hlt : M < ε / ‖(multiFactorial α : ℂ)‖ * radiusPow r α := by
    obtain ⟨w, hw, rfl⟩ := hM.1
    simpa only [dist_eq_norm, Pi.sub_apply] using hi w (hb fun j => (hw j).le)
  rw [dist_eq_norm, mixedSub ho (hb.trans hu) df (hd i) α,
    (powerMixed hC α).2.2.2.2, norm_mul]
  exact (lt_div_iff₀' hm).mp ((he α).2.trans_lt ((div_lt_iff₀ hr).mpr hlt))

end FourVolumes.AN05
