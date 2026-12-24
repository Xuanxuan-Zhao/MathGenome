import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MDeck
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MDeckCyclic
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LAut
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity

noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace YeChenExp

private theorem image_mem_nhds_of_injOn {f : ℂ → ℂ} {s : Set ℂ} {z : ℂ}
    (hs : s ∈ 𝓝 z) (hz : z ∈ s) (hf : AnalyticAt ℂ f z) (hi : InjOn f s) :
    f '' s ∈ 𝓝 (f z) := by
  apply hf.eventually_constant_or_nhds_le_map_nhds.resolve_left _ (image_mem_map hs)
  intro he
  have hn : ∀ᶠ y in 𝓝[≠] z, y ∈ s ∧ y ≠ z ∧ f y = f z := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hs, eventually_mem_nhdsWithin,
      he.filter_mono nhdsWithin_le_nhds] with y hy hne hyf
    exact ⟨hy, by simpa using hne, hyf⟩
  obtain ⟨y, hy, hne, hyf⟩ := hn.exists
  exact hne (hi hy hz hyf)

private theorem extension_injOn {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball 0 r))
    (hi : InjOn f (ball 0 r \ {0})) : InjOn f (ball 0 r) := by
  have hzero : ∀ z ∈ ball 0 r \ ({0} : Set ℂ), f z ≠ f 0 := by
    intro z hz he
    let V := (ball (0 : ℂ) r \ {0}) ∩ {u | ‖z‖ / 2 < ‖u‖}
    have hVo : IsOpen V :=
      (isOpen_ball.sdiff isClosed_singleton).inter (isOpen_lt continuous_const continuous_norm)
    have hzV : z ∈ V := ⟨hz, by
      have hn : 0 < ‖z‖ := norm_pos_iff.mpr (by simpa using hz.2)
      exact half_lt_self hn⟩
    have hfa : AnalyticAt ℂ f z := (hf.analyticOnNhd isOpen_ball) z hz.1
    have hN : f '' V ∈ 𝓝 (f 0) :=
      he ▸ image_mem_nhds_of_injOn (hVo.mem_nhds hzV) hzV hfa (hi.mono inter_subset_left)
    have ht := (hf.continuousOn.continuousAt (ball_mem_nhds 0 hr)).tendsto
    have hn := (ht.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))) hN
    have hsmall : ball (0 : ℂ) (min r (‖z‖ / 2)) ∈ 𝓝 (0 : ℂ) := by
      apply ball_mem_nhds
      exact lt_min hr (half_pos (norm_pos_iff.mpr (by simpa using hz.2)))
    have hh : ∀ᶠ u in 𝓝[≠] (0 : ℂ), f u ∈ f '' V ∧ u ∈ ball 0 (min r (‖z‖ / 2)) ∧ u ≠ 0 := by
      filter_upwards [hn, mem_nhdsWithin_of_mem_nhds hsmall, eventually_mem_nhdsWithin]
        with u hu huB hne
      exact ⟨hu, huB, by simpa using hne⟩
    obtain ⟨u, ⟨v, hv, hvu⟩, hu, hne⟩ := hh.exists
    have huu : u ∈ ball 0 r \ ({0} : Set ℂ) :=
      ⟨ball_subset_ball (min_le_left _ _) hu, by simpa using hne⟩
    have huv : v = u := hi hv.1 huu hvu
    have hn' : ‖u‖ < ‖z‖ / 2 := by simpa using ball_subset_ball (min_le_right r (‖z‖ / 2)) hu
    exact (not_lt_of_ge hn'.le) (huv ▸ hv.2)
  intro x hx y hy hxy
  by_cases hx0 : x = 0
  · subst x
    by_contra hy0
    exact hzero y ⟨hy, by simpa [eq_comm] using hy0⟩ hxy.symm
  · by_cases hy0 : y = 0
    · subst y
      exact (hzero x ⟨hx, by simpa using hx0⟩ hxy).elim
    · exact hi ⟨hx, by simpa using hx0⟩ ⟨hy, by simpa using hy0⟩ hxy

/-- A component of the complement of an unbounded set without isolated
points cannot be the univalent image of the punctured unit disk. -/
theorem no_punctured_disk_component {B : Set ℂ} {w : ℂ} {f : ℂ → ℂ}
    (hunb : ¬ Bornology.IsBounded B)
    (hacc : ∀ z ∈ B, AccPt z (𝓟 B))
    (hf : DifferentiableOn ℂ f (ball 0 1 \ {0}))
    (hi : InjOn f (ball 0 1 \ {0}))
    (himage : f '' (ball 0 1 \ {0}) = connectedComponentIn Bᶜ w) : False := by
  let Ω := connectedComponentIn Bᶜ w
  let x : ℂ := 1 / 2
  let A := (ball (0 : ℂ) 1 \ {0}) ∩ {z | 1 / 4 < ‖z‖}
  have hAo : IsOpen A :=
    (isOpen_ball.sdiff isClosed_singleton).inter (isOpen_lt continuous_const continuous_norm)
  have hx' : ‖x‖ = 1 / 2 := by
    rw [show x = (((1 : ℝ) / 2 : ℝ) : ℂ) by norm_num [x], Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have hx : x ∈ A := by
    have hne : x ≠ 0 := by intro h; simp [h] at hx'
    exact ⟨⟨by simpa [hx'] using (by norm_num : (1 : ℝ) / 2 < 1), by simpa using hne⟩,
      by norm_num [hx']⟩
  obtain ⟨ε, hε, hAimg⟩ := Metric.mem_nhds_iff.mp
    (image_mem_nhds_of_injOn (hAo.mem_nhds hx) hx
      (hf.analyticOnNhd (isOpen_ball.sdiff isClosed_singleton) x hx.1)
      (hi.mono inter_subset_left))
  let a := f x
  let S := ball (0 : ℂ) (1 / 4)
  have hS0 : (0 : ℂ) ∈ S := mem_ball_self (by norm_num)
  have hSsub : S \ ({0} : Set ℂ) ⊆ ball 0 1 \ ({0} : Set ℂ) :=
    sdiff_subset_sdiff_left (ball_subset_ball (by norm_num))
  have hsep : ∀ z ∈ S \ ({0} : Set ℂ), ε ≤ ‖f z - a‖ := by
    intro z hz
    by_contra! hlt
    obtain ⟨v, hv, he⟩ := hAimg (mem_ball.mpr (by simpa [dist_eq_norm, a] using hlt))
    have hvz := hi hv.1 (hSsub hz) he
    have hz' : ‖z‖ < 1 / 4 := by simpa [S] using hz.1
    exact (not_lt_of_ge hz'.le) (hvz ▸ hv.2)
  let g := fun z => (f z - a)⁻¹
  let e := update g 0 (limUnder (𝓝[≠] (0 : ℂ)) g)
  have hdiff : DifferentiableOn ℂ e S := by
    apply Complex.differentiableOn_update_limUnder_of_bddAbove (isOpen_ball.mem_nhds hS0)
    · exact ((hf.mono hSsub).sub_const a).inv
        (fun z hz => norm_pos_iff.mp (hε.trans_le (hsep z hz)))
    · refine ⟨ε⁻¹, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      change ‖(f z - a)⁻¹‖ ≤ ε⁻¹
      rw [norm_inv]
      exact inv_anti₀ hε (hsep z hz)
  have heq : EqOn e g (S \ ({0} : Set ℂ)) :=
    fun z hz => update_of_ne (by simpa using hz.2) _ _
  have hei : InjOn e S := by
    apply extension_injOn (by norm_num) hdiff
    intro u hu v hv h
    apply hi (hSsub hu) (hSsub hv)
    exact sub_left_injective (inv_injective ((heq hu).symm.trans (h.trans (heq hv))))
  obtain ⟨δ, hδ, hδe⟩ := Metric.mem_nhds_iff.mp
    (image_mem_nhds_of_injOn (isOpen_ball.mem_nhds hS0) hS0
      (hdiff.analyticOnNhd isOpen_ball 0 hS0) hei)
  have hnear : ∀ y : ℂ, y ≠ a → (y - a)⁻¹ ∈ ball (e 0) δ →
      (y - a)⁻¹ ≠ e 0 → y ∈ Ω := by
    intro y _ hy hy0
    obtain ⟨z, hz, hzy⟩ := hδe hy
    have hz0 : z ≠ 0 := by rintro rfl; exact hy0 hzy.symm
    have hzD : z ∈ S \ ({0} : Set ℂ) := ⟨hz, by simpa using hz0⟩
    have hfzy : f z = y :=
      sub_left_injective (inv_injective ((heq hzD).symm.trans hzy))
    change y ∈ connectedComponentIn Bᶜ w
    rw [← himage]
    exact ⟨z, hSsub hzD, hfzy⟩
  have hsub := connectedComponentIn_subset Bᶜ w
  by_cases h0 : e 0 = 0
  · apply hunb
    apply isBounded_closedBall (x := a) (r := δ⁻¹) |>.subset
    intro y hy
    by_contra! hy'
    have hlarge : δ⁻¹ < ‖y - a‖ := by simpa [dist_eq_norm] using hy'
    have hya : y ≠ a := by rintro rfl; simp [not_lt_of_ge (inv_nonneg.mpr hδ.le)] at hlarge
    have hsmall : ‖y - a‖⁻¹ < δ := by
      simpa using inv_strictAnti₀ (inv_pos.mpr hδ) hlarge
    exact hsub (hnear y hya (by simpa [h0, norm_inv] using hsmall)
      (by simpa [h0] using sub_ne_zero.mpr hya)) hy
  · let p := a + (e 0)⁻¹
    have hpa : p - a = (e 0)⁻¹ := by simp [p]
    have hpinv : (p - a)⁻¹ = e 0 := by rw [hpa, inv_inv]
    have hpa' : p ≠ a := by
      intro h
      exact h0 (by simpa [h] using hpinv.symm)
    have hct : ContinuousAt (fun y => (y - a)⁻¹) p :=
      (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hpa')
    have hn : ∀ᶠ y in 𝓝 p, (y - a)⁻¹ ∈ ball (e 0) δ ∧ y ≠ a := by
      have hpball : (p - a)⁻¹ ∈ ball (e 0) δ := hpinv ▸ mem_ball_self hδ
      have ht : ∀ᶠ y in 𝓝 p, (y - a)⁻¹ ∈ ball (e 0) δ :=
        hct (isOpen_ball.mem_nhds hpball)
      exact ht.and (isOpen_compl_singleton.eventually_mem (by simpa using hpa'))
    obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.mp hn
    have hpun : ball p η \ ({p} : Set ℂ) ⊆ Ω := by
      intro y hy
      refine hnear y (hηsub hy.1).2 (hηsub hy.1).1 ?_
      rw [← hpinv]
      intro he
      exact hy.2 (Set.mem_singleton_iff.mpr (sub_left_injective (inv_injective he)))
    have hpnot : p ∉ Ω := by
      intro hp
      -- If the omitted center were hit, its local image would overlap
      -- images of arbitrarily small nonzero points.
      obtain ⟨z, hz, hfz⟩ := show p ∈ f '' (ball 0 1 \ ({0} : Set ℂ)) by
        rw [himage]; exact hp
      have hzne : z ≠ 0 := by simpa using hz.2
      have hza := hf.analyticOnNhd (isOpen_ball.sdiff isClosed_singleton) z hz
      let V := (ball (0 : ℂ) 1 \ {0}) ∩ {u | ‖z‖ / 2 < ‖u‖}
      have hVo : IsOpen V :=
        (isOpen_ball.sdiff isClosed_singleton).inter (isOpen_lt continuous_const continuous_norm)
      have hzV : z ∈ V := ⟨hz, half_lt_self (norm_pos_iff.mpr hzne)⟩
      have hVN : f '' V ∈ 𝓝 p :=
        hfz ▸ image_mem_nhds_of_injOn (hVo.mem_nhds hzV) hzV hza (hi.mono inter_subset_left)
      have ht := (hdiff.continuousOn.continuousAt (isOpen_ball.mem_nhds hS0)).tendsto
      have ht' : Tendsto (fun u => a + (e u)⁻¹) (𝓝 0) (𝓝 p) :=
        tendsto_const_nhds.add (ht.inv₀ h0)
      have hsmall : ball (0 : ℂ) (min (1 / 4) (‖z‖ / 2)) ∈ 𝓝 (0 : ℂ) :=
        ball_mem_nhds _ (lt_min (by norm_num) (half_pos (norm_pos_iff.mpr hzne)))
      have HH : ∀ᶠ u in 𝓝[≠] (0 : ℂ),
          a + (e u)⁻¹ ∈ f '' V ∧ u ∈ ball 0 (min (1 / 4) (‖z‖ / 2)) ∧ u ≠ 0 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (ht' hVN),
          mem_nhdsWithin_of_mem_nhds hsmall, eventually_mem_nhdsWithin] with u hu huB hne
        exact ⟨hu, huB, by simpa using hne⟩
      obtain ⟨u, ⟨v, hv, hvu⟩, hu, hne⟩ := HH.exists
      have huS : u ∈ S \ ({0} : Set ℂ) :=
        ⟨ball_subset_ball (min_le_left _ _) hu, by simpa using hne⟩
      have huv : v = u := hi hv.1 (hSsub huS) (by simpa [heq huS, g, add_comm a] using hvu)
      have hn' : ‖u‖ < ‖z‖ / 2 := by
        simpa using ball_subset_ball (min_le_right ((1 : ℝ) / 4) (‖z‖ / 2)) hu
      exact (not_lt_of_ge hn'.le) (huv ▸ hv.2)
    have hpB : p ∈ B := by
      by_contra hpB
      have hball : ball p η ⊆ Bᶜ := by
        intro y hy
        by_cases h : y = p
        · simpa [h] using hpB
        exact hsub (hpun ⟨hy, by simpa using h⟩)
      have hh : (ball p η \ ({p} : Set ℂ)).Nonempty := by
        have hh' : ∀ᶠ y in 𝓝[≠] p, y ∈ ball p η \ ({p} : Set ℂ) := by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hη),
            eventually_mem_nhdsWithin] with y hy hne
          exact ⟨hy, hne⟩
        exact hh'.exists
      obtain ⟨y, hy⟩ := hh
      have hyΩ := hpun hy
      have hconn : ball p η ⊆ connectedComponentIn Bᶜ y :=
        (isConnected_ball hη).isPreconnected.subset_connectedComponentIn hy.1 hball
      apply hpnot
      change p ∈ connectedComponentIn Bᶜ w
      rw [connectedComponentIn_eq hyΩ]
      exact hconn (mem_ball_self hη)
    obtain ⟨y, hy, hne⟩ := accPt_iff_nhds.mp (hacc p hpB) _ (ball_mem_nhds p hη)
    exact hsub (hpun ⟨hy.1, by simpa using hne⟩) hy.2

local notation "𝕌" => Specs.YeChenExp.Base.unitDisk
local notation "𝕌₀" => (𝕌 \ ({0} : Set ℂ))
local notation "ℌ" => D12Complex.upperHalfPlane
private def cuspLeftHalfPlane : Set ℂ := {z | z.re < 0}
local notation "ℒ" => cuspLeftHalfPlane

private theorem exp_mem_puncturedDisk {z : ℂ} (h : z ∈ ℒ) : Complex.exp z ∈ 𝕌₀ := by
  refine ⟨?_, by simp⟩
  change dist (Complex.exp z) 0 < 1
  rw [dist_zero_right, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]
  exact h

private theorem log_mem_leftHalfPlane {z : ℂ} (h : z ∈ 𝕌₀) : Complex.log z ∈ ℒ := by
  change (Complex.log z).re < 0
  rw [Complex.log_re, Real.log_neg_iff (norm_pos_iff.mpr (by simpa using h.2))]
  exact mem_ball_zero_iff.mp h.1

private theorem exp_descend {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F ℒ)
    (hfib : ∀ x ∈ ℒ, ∀ y ∈ ℒ, F x = F y ↔ Complex.exp x = Complex.exp y) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f 𝕌₀ ∧ InjOn f 𝕌₀ ∧ f '' 𝕌₀ = F '' ℒ := by
  let f := F ∘ Complex.log
  have hexp : ∀ z ∈ 𝕌₀, Complex.exp (Complex.log z) = z :=
    fun z hz => Complex.exp_log (by simpa using hz.2)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro z hz
    let k := fun u : ℂ => Complex.log z + Complex.log (u / z)
    have hne : z ≠ 0 := by simpa using hz.2
    have hdiv : z / z = 1 := div_self hne
    have hkz : k z = Complex.log z := by simp [k, hdiv]
    have hk : DifferentiableAt ℂ k z :=
      (differentiableAt_const (c := Complex.log z)).add ((differentiableAt_id.div_const z).clog
        (by rw [hdiv]; exact Complex.one_mem_slitPlane))
    have ho : IsOpen ℒ := isOpen_lt Complex.continuous_re continuous_const
    have hb : k z ∈ ℒ := hkz ▸ log_mem_leftHalfPlane hz
    have hd : DifferentiableAt ℂ (F ∘ k) z :=
      ((hF _ hb).differentiableAt (ho.mem_nhds hb)).comp _ hk
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    have hoD : IsOpen 𝕌₀ := isOpen_ball.sdiff isClosed_singleton
    filter_upwards [hk.continuousAt (ho.mem_nhds hb), hoD.mem_nhds hz] with u hu huD
    have hu0 : u ≠ 0 := by simpa using huD.2
    have hEq : Complex.exp (k u) = u := by
      rw [show k u = Complex.log z + Complex.log (u / z) from rfl, Complex.exp_add,
        Complex.exp_log hne, Complex.exp_log (div_ne_zero hu0 hne)]
      field_simp
    exact ((hfib (k u) hu (Complex.log u) (log_mem_leftHalfPlane huD)).2 (hEq.trans (hexp u huD).symm)).symm
  · intro x hx y hy he
    have hh := (hfib _ (log_mem_leftHalfPlane hx) _ (log_mem_leftHalfPlane hy)).1 he
    rwa [hexp _ hx, hexp _ hy] at hh
  · ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨Complex.log z, log_mem_leftHalfPlane hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hzD := exp_mem_puncturedDisk hz
      exact ⟨Complex.exp z, hzD,
        (hfib _ (log_mem_leftHalfPlane hzD) _ hz).2 (hexp _ hzD)⟩

private theorem terminal_cover_fiber {Ω : Set ℂ} {G : ℂ → ℂ}
    (hG : Specs.YeChenExp.Geometry.PlaneHolomorphicCover 𝕌 Ω G)
    {x y : ℂ} (hx : x ∈ 𝕌) (hy : y ∈ 𝕌) (hxy : G x = G y) :
    ∃ T : Aut 𝕌, T ∈ Specs.YeChenExp.MDeckCyclic.deckGroup G ∧ Aut.toPlaneMap T x = y := by
  let : ContractibleSpace (↥𝕌) := Metric.contractibleSpace_ball (x := (0 : ℂ)) zero_lt_one
  have hs : IsSimplyConnected 𝕌 := inferInstanceAs (SimplyConnectedSpace (↥𝕌))
  obtain ⟨g, k, hg, hk, hgm, hkm, hxy', _, hleft, hright, hcomm, _⟩ :=
    Cover.pointed_cover_equivalence Cover.plane_atlas Cover.plane_atlas Cover.plane_atlas
      hs hs hG hG hx hy hxy
  obtain ⟨T, hT, _⟩ := Aut.exists_eqOn_of_biholomorphicPair
    ⟨(Cover.plane_holomorphic_iff _ _).mp hg, (Cover.plane_holomorphic_iff _ _).mp hk,
      hgm, hkm, hleft, hright⟩
  refine ⟨T, ?_, (hT hx).trans hxy'⟩
  intro z
  rw [← Aut.toPlaneMap_apply_coe, hT z.property]
  exact hcomm z.property

private theorem positive_translation_model {G : ℂ → ℂ} {D : Aut 𝕌} {p q : ℂ → ℂ} {b : ℝ}
    (hΔ : Specs.YeChenExp.MDeckCyclic.deckGroup G = Subgroup.zpowers D)
    (hp : D12Complex.BiholomorphicPair 𝕌 ℌ p q) (hb : 0 < b)
    (hT : EqOn (p ∘ Aut.toPlaneMap D) (fun z => p z + (b : ℂ)) 𝕌)
    {Ω : Set ℂ} (hG : Specs.YeChenExp.Geometry.PlaneHolomorphicCover 𝕌 Ω G) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f 𝕌₀ ∧ InjOn f 𝕌₀ ∧ f '' 𝕌₀ = Ω := by
  let s : ℝ := 2 * Real.pi / b
  have hs : 0 < s := div_pos (mul_pos (by norm_num) Real.pi_pos) hb
  let c : ℂ := (s : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') Complex.I_ne_zero
  let P := fun z => c * p z
  let Q := fun z => q (z / c)
  have hpc : ∀ z : ℂ, c * z ∈ ℒ ↔ z ∈ ℌ := by
    intro z
    change (c * z).re < 0 ↔ 0 < z.im
    rw [Complex.mul_re]
    simp [c, Complex.mul_re, Complex.mul_im, hs]
  have hqc : ∀ z ∈ ℒ, z / c ∈ ℌ := by
    intro z hz
    apply (hpc _).mp
    rwa [mul_div_cancel₀ _ hc]
  have hP : MapsTo P 𝕌 ℒ := fun z hz => (hpc _).mpr (hp.2.2.1 hz)
  have hQ : MapsTo Q ℒ 𝕌 := fun z hz => hp.2.2.2.1 (hqc z hz)
  have hleft : LeftInvOn Q P 𝕌 := by
    intro z hz
    change q (c * p z / c) = z
    rw [mul_comm c, mul_div_cancel_right₀ _ hc]
    exact hp.2.2.2.2.1 hz
  have hright : RightInvOn Q P ℒ := by
    intro z hz
    change c * p (q (z / c)) = z
    rw [hp.2.2.2.2.2 (hqc z hz), mul_div_cancel₀ _ hc]
  let τ : ℂ := 2 * Real.pi * Complex.I
  have hcb : c * (b : ℂ) = τ := by
    have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    simp only [c, s, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, τ]
    field_simp
  have hplus : ∀ z ∈ 𝕌, P (Aut.toPlaneMap D z) = P z + τ := by
    intro z hz
    change c * (p ∘ Aut.toPlaneMap D) z = P z + τ
    rw [hT hz, mul_add, hcb]
  have hminus : ∀ z ∈ 𝕌, P (Aut.toPlaneMap D⁻¹ z) = P z - τ := by
    intro z hz
    have h := hplus _ (D⁻¹.mapsTo hz)
    rw [← Aut.mul_apply _ _ hz, mul_inv_cancel, Aut.one_apply hz] at h
    exact eq_sub_of_add_eq h.symm
  have hpow : ∀ n : ℤ, ∀ z ∈ 𝕌,
      P (Aut.toPlaneMap (D ^ n) z) = P z + (n : ℂ) * τ := by
    intro n
    refine Int.induction_on n ?_ ?_ ?_
    · intro z hz
      simp [Aut.one_apply hz]
    · intro n ih z hz
      rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Aut.mul_apply _ _ hz,
        hplus _ ((D ^ (n : ℤ)).mapsTo hz), ih z hz]
      push_cast
      ring
    · intro n ih z hz
      rw [sub_eq_add_neg (- (n : ℤ)) 1, add_comm (-(n : ℤ)) (-1),
        zpow_add, zpow_neg_one, Aut.mul_apply _ _ hz,
        hminus _ ((D ^ (-(n : ℤ))).mapsTo hz), ih z hz]
      push_cast
      ring
  let F := G ∘ Q
  have hdiffG := (Cover.plane_holomorphic_iff _ _).mp hG.2.1
  have hdiffF : DifferentiableOn ℂ F ℒ := by
    intro z hz
    have hdiffQ : DifferentiableAt ℂ Q z :=
      (hp.2.1.2 _ (hqc z hz)).comp z (differentiableAt_id.div_const c)
    exact ((hdiffG.2 _ (hQ hz)).comp z hdiffQ).differentiableWithinAt
  have hfib : ∀ x ∈ ℒ, ∀ y ∈ ℒ, F x = F y ↔ Complex.exp x = Complex.exp y := by
    intro x hx y hy
    constructor
    · intro he
      obtain ⟨T, hmem, hTx⟩ := terminal_cover_fiber hG (hQ hx) (hQ hy) he
      rw [hΔ] at hmem
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
      have ht := hpow n _ (hQ hx)
      rw [hTx, hright hx, hright hy] at ht
      exact Complex.exp_eq_exp_iff_exists_int.mpr ⟨n, ht⟩ |>.symm
    · intro he
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he.symm
      have ht := hpow n _ (hQ hx)
      rw [hright hx, ← hn] at ht
      have ht' : Aut.toPlaneMap (D ^ n) (Q x) = Q y := by
        rw [← hleft ((D ^ n).mapsTo (hQ hx)), ht]
      have hdeck : D ^ n ∈ Specs.YeChenExp.MDeckCyclic.deckGroup G :=
        hΔ.symm ▸ Subgroup.zpow_mem (Subgroup.zpowers D) (Subgroup.mem_zpowers D) n
      have hh := hdeck (⟨Q x, hQ hx⟩ : 𝕌)
      rw [← Aut.toPlaneMap_apply_coe, ht'] at hh
      exact hh.symm
  obtain ⟨f, hf, hi, himg⟩ := exp_descend hdiffF hfib
  refine ⟨f, hf, hi, himg.trans ?_⟩
  obtain ⟨hmap, hsurj, _⟩ := hG.2.2.1
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hmap (hQ hz)
  · intro hy
    obtain ⟨z, hz⟩ := hsurj (⟨y, hy⟩ : Ω)
    exact ⟨P z, hP z.property, by
      change G (Q (P z)) = y
      rw [hleft z.property]
      exact congrArg Subtype.val hz⟩

/-- A universal terminal cover cannot have a cyclic parabolic deck group
when its image is a component of the complement of the singular set. -/
theorem no_parabolic_terminal_cover {B : Set ℂ} {w : ℂ} {G : ℂ → ℂ} {D : Aut 𝕌}
    (hunb : ¬ Bornology.IsBounded B) (hacc : ∀ z ∈ B, AccPt z (𝓟 B))
    (hG : Specs.YeChenExp.Geometry.PlaneHolomorphicCover 𝕌 (connectedComponentIn Bᶜ w) G)
    (hΔ : Specs.YeChenExp.MDeckCyclic.deckGroup G = Subgroup.zpowers D)
    (hpar : ∃ (p q : ℂ → ℂ) (b : ℝ),
      D12Complex.BiholomorphicPair 𝕌 ℌ p q ∧ b ≠ 0 ∧
      EqOn (p ∘ Aut.toPlaneMap D) (fun z => p z + (b : ℂ)) 𝕌) : False := by
  obtain ⟨p, q, b, hp, hb, hT⟩ := hpar
  have hparam : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f 𝕌₀ ∧ InjOn f 𝕌₀ ∧
      f '' 𝕌₀ = connectedComponentIn Bᶜ w := by
    by_cases hb' : 0 < b
    · exact positive_translation_model hΔ hp hb' hT hG
    · have hneg : 0 < -b := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hb') hb)
      have hinv : EqOn (p ∘ Aut.toPlaneMap D⁻¹) (fun z => p z + ((-b : ℝ) : ℂ)) 𝕌 := by
        intro z hz
        have h := hT (D⁻¹.mapsTo hz)
        change p (Aut.toPlaneMap D (Aut.toPlaneMap D⁻¹ z)) = _ at h
        rw [← Aut.mul_apply _ _ hz, mul_inv_cancel, Aut.one_apply hz] at h
        simpa [Function.comp_apply, sub_eq_add_neg] using eq_sub_of_add_eq h.symm
      exact positive_translation_model (by rwa [Subgroup.zpowers_inv]) hp hneg hinv hG
  obtain ⟨f, hf, hi, himg⟩ := hparam
  exact no_punctured_disk_component hunb hacc hf hi himg

/-- The exact image-field and boundary propositions suffice for exclusion.
The terminal limits agree on the disk by uniqueness. -/
theorem source_deck_of_image_field
    (hcyclic : Specs.YeChenExp.MDeckCyclic.source_deck_cyclic_type)
    (himage : Specs.YeChenExp.MImageField.source_image_field_type)
    (hboundary : Specs.YeChenExp.MRegularBoundary.regularLocus_disjoint_closedSingularSet_type) :
    Specs.YeChenExp.MDeck.source_deck_type := by
  intro c μ Γ U r m H w h
  obtain ⟨χ, G, hχ, hG, _, _, _, _, _, _, _, _, hclass⟩ := hcyclic c μ Γ U r m H w h
  refine ⟨χ, G, hχ, hG, ?_⟩
  rcases hclass with htriv | ⟨D, hD, hint, hpar | hhyp⟩
  · exact Or.inl htriv
  · exfalso
    obtain ⟨_, G', _, _, _, _, _, _, _, _, hG', _, _, hcomponent, hcover, _⟩ :=
      himage c μ Γ U r m H w h
    obtain ⟨hreg, hΓ, hr, _⟩ := h.1
    obtain ⟨_, hunb, hacc⟩ := hboundary c μ Γ U r hreg hΓ hr
    have : (Specs.YeChenExp.Limits.freeFilter U).NeBot := U.1.neBot
    have hdeck : Specs.YeChenExp.MDeckCyclic.deckGroup G' =
        Specs.YeChenExp.MDeckCyclic.deckGroup G := by
      ext T
      change (∀ z : 𝕌, G' (T.val z : ℂ) = G' z) ↔ (∀ z : 𝕌, G (T.val z : ℂ) = G z)
      have heq := hG.unique hG'
      constructor <;> intro hT z
      · rw [heq (T.val z).property, heq z.property]
        exact hT z
      · rw [← heq (T.val z).property, ← heq z.property]
        exact hT z
    rw [hcomponent] at hcover
    exact no_parabolic_terminal_cover hunb hacc hcover (hdeck.trans hD) hpar
  · exact Or.inr ⟨D, hD, hint, hhyp⟩

/-- The terminal deck group is trivial or infinite cyclic with a hyperbolic
generator. -/
theorem source_deck : Specs.YeChenExp.MDeck.source_deck_type :=
  source_deck_of_image_field source_deck_cyclic source_image_field
    regularLocus_disjoint_closedSingularSet

end YeChenExp
