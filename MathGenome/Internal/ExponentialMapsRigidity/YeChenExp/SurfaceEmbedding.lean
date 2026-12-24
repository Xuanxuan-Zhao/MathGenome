import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.SurfaceEmbedding
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CoverTower
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function Filter Topology D12Complex
open scoped Topology

namespace YeChenExp.SurfaceEmbedding

open Specs.YeChenExp.SurfaceEmbedding
open Specs.YeChenExp.Geometry (HolomorphicInChartsOn planeCharts sphereCharts)
open Specs.YeChenExp.PathSurface (Surface charts basepoint)
open Specs.YeChenExp.Limits (FreeUltrafilter freeFilter CompactConvergesOn HolomorphicConvergesOn)
open D12Complex.UnivalentHolomorphicInverse

open private holomorphic_coordinates holomorphic_of_coordinates holomorphic_comp coordinateRegion
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover
open private freeFilter_neBot from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra
open private mobius_sends_to_infty from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PolygonLoops
open private mobius_holomorphicInCharts finiteCoordinate_holomorphicInCharts from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.OpenLoop

private theorem chart_domain {U : Set RiemannSphere} {u : U}
    {c : PartialEquiv (Surface u) ℂ} (hc : c ∈ charts u) : IsDomain c.target := by
  obtain ⟨D, _, _, _, _, ht, _⟩ := hc
  rw [ht]
  exact ⟨⟨D.center, Metric.mem_ball_self D.radius_pos⟩, Metric.isOpen_ball,
    (convex_ball D.center D.radius).isPreconnected⟩

private theorem chart_univalent {X : Type} [TopologicalSpace X]
    {C : Set (PartialEquiv X ℂ)} (hC : Specs.YeChenExp.Cover.ComplexAtlas C)
    {f : X → ℂ} (hf : HolomorphicInChartsOn C planeCharts univ f)
    {c : PartialEquiv X ℂ} (hc : c ∈ C) (hi : InjOn f c.source) :
    Specs.YeChenExp.Base.UnivalentOn c.target (f ∘ c.symm) := by
  refine ⟨⟨(hC.2.1 c hc).2.1, fun z hz => ?_⟩, ?_⟩
  · exact holomorphic_coordinates hC Cover.plane_atlas hf hc
      (show PartialEquiv.refl ℂ ∈ planeCharts by exact mem_singleton _)
      (show z ∈ coordinateRegion c (PartialEquiv.refl ℂ) univ f from ⟨hz, trivial, trivial⟩)
  · exact hi.comp c.symm.injOn (fun _ hz => c.map_target hz)

theorem normalizedTowerMaps : normalizedTowerMaps_type := by
  classical
  intro U u T c hc hbase hT
  have ho : IsOpen U := T.domain_zero ▸ T.isOpen_domain 0
  have hC := PathSurface.surface_atlas ho u
  have hz : c (basepoint u) ∈ c.target := c.map_source hbase
  have step (n : ℕ) : ∃ (p : RiemannSphere) (M : Mobius.Coefficients)
      (b d : ℂ) (f : Surface u → ℂ),
      (p ∉ T.domain n ∧ Mobius.Regular M ∧ Mobius.mobiusMap M p = sphereInfty ∧ d ≠ 0 ∧
        (∀ x, f x = (Specs.YeChenExp.Base.finiteChart (Mobius.mobiusMap M (T.endpoint n x)) - b) / d) ∧
        HolomorphicInChartsOn (charts u) planeCharts univ f ∧
        f (basepoint u) = 0 ∧ deriv (f ∘ c.symm) (c (basepoint u)) = 1) ∧
      (∀ a ∈ charts u, InjOn f a.source) ∧
      (∀ x y, f x = f y ↔ T.endpoint n x = T.endpoint n y) := by
    obtain ⟨p, _, _, hp, _⟩ := T.omissions n
    obtain ⟨M, hM, hMp⟩ := mobius_sends_to_infty p
    have hinj := (Mobius.mobiusMap_bijective M hM).1
    let m := Mobius.mobiusMap M ∘ T.endpoint n
    have hfin (x : Surface u) : m x ∈ finiteChart.source := by
      change m x ≠ sphereInfty
      intro h
      exact hp ((hinj (h.trans hMp.symm)) ▸ T.endpoint_mapsTo n (mem_univ x))
    let g := finiteCoordinate ∘ m
    have hgh : HolomorphicInChartsOn (charts u) planeCharts univ g :=
      holomorphic_comp hC Cover.sphere_atlas Cover.plane_atlas
        (holomorphic_comp hC Cover.sphere_atlas Cover.sphere_atlas
          (T.endpoint_holomorphic n) (mobius_holomorphicInCharts M hM) (mapsTo_univ _ _))
        finiteCoordinate_holomorphicInCharts (fun x _ => hfin x)
    have hge (x y : Surface u) : g x = g y ↔ T.endpoint n x = T.endpoint n y :=
      ⟨fun h => hinj (finiteChart.injOn (hfin x) (hfin y) h),
        fun h => congrArg (finiteCoordinate ∘ Mobius.mobiusMap M) h⟩
    have hgi (a : PartialEquiv (Surface u) ℂ) (ha : a ∈ charts u) : InjOn g a.source := by
      obtain ⟨D, y, α, hy, he, _⟩ := ha
      rw [he]
      exact fun x hx w hw hwx => hT n D y α hy hx hw ((hge x w).mp hwx)
    have hgu := chart_univalent hC hgh hc (hgi c hc)
    let b := g (basepoint u)
    let d := deriv (g ∘ c.symm) (c (basepoint u))
    have hd : d ≠ 0 := injective_holomorphic_deriv_ne_zero _ _ (chart_domain hc) hgu.1 hgu.2 _ hz
    let A (z : ℂ) := (z - b) / d
    let f := A ∘ g
    have hA : ∀ z, DifferentiableAt ℂ A z :=
      fun _ => (differentiableAt_id.sub_const b).div_const d
    have hAh : HolomorphicInChartsOn planeCharts planeCharts univ A :=
      (Cover.plane_holomorphic_iff univ A).mpr ⟨isOpen_univ, fun z _ => hA z⟩
    have hfh := holomorphic_comp hC Cover.plane_atlas Cover.plane_atlas hgh hAh (mapsTo_univ _ _)
    have he (x y : Surface u) : f x = f y ↔ T.endpoint n x = T.endpoint n y := by
      change (g x - b) / d = (g y - b) / d ↔ _
      rw [div_left_inj' hd, sub_left_inj, hge]
    refine ⟨p, M, b, d, f, ⟨hp, hM, hMp, hd, fun _ => rfl, hfh, ?_, ?_⟩,
      fun a ha x hx y hy h => hgi a ha hx hy ((hge x y).mpr ((he x y).mp h)), he⟩
    · change (b - b) / d = 0
      simp
    · exact (((hgu.1.2 _ hz).hasDerivAt.sub_const b).div_const d).deriv.trans (div_self hd)
  choose p M b d f hf hi he using step
  exact ⟨p, M, b, d, f, hf, hi, he⟩


private theorem chartLimit_pointwise {l : Filter ℕ} {V : Set ℂ} {f : ℕ → ℂ → ℂ}
    {g : ℂ → ℂ} (h : HolomorphicConvergesOn l (fun _ => V) V f g) {z : ℂ} (hz : z ∈ V) :
    Tendsto (fun n => f n z) l (𝓝 (g z)) :=
  tendstoUniformlyOn_singleton_iff_tendsto.mp
    (h.2.2 isCompact_singleton (singleton_subset_iff.mpr hz)).2

/-- Two distinct limiting values on an overlap fix the scale of the
normalization in the next coordinate disk. -/
private theorem two_mark_limit (L : FreeUltrafilter) {V : Set ℂ} {f : ℕ → ℂ → ℂ}
    (hV : IsDomain V) (hf : ∀ n, Specs.YeChenExp.Base.UnivalentOn V (f n))
    {z w b e : ℂ} (hz : z ∈ V) (hw : w ∈ V) (hzw : z ≠ w) (hbe : b ≠ e)
    (hb : Tendsto (fun n => f n z) (freeFilter L) (𝓝 b))
    (he : Tendsto (fun n => f n w) (freeFilter L) (𝓝 e)) :
    ∃ g, Specs.YeChenExp.Base.UnivalentOn V g ∧
      HolomorphicConvergesOn (freeFilter L) (fun _ => V) V f g := by
  let d (n : ℕ) := deriv (f n) z
  have hd (n) : d n ≠ 0 := injective_holomorphic_deriv_ne_zero V (f n) hV (hf n).1 (hf n).2 z hz
  let a (n : ℕ) (v : ℂ) := (f n v - f n z) / d n
  have ha (n) : Specs.YeChenExp.Base.UnivalentOn V (a n) ∧ a n z = 0 ∧ deriv (a n) z = 1 := by
    refine ⟨⟨⟨hV.2.1, fun v hv =>
      (((hf n).1.2 v hv).sub_const _).div_const _⟩, ?_⟩, ?_, ?_⟩
    · intro x hx y hy hxy
      apply (hf n).2 hx hy
      change (f n x - f n z) / d n = (f n y - f n z) / d n at hxy
      rwa [div_left_inj' (hd n), sub_left_inj] at hxy
    · simp [a]
    · exact ((((hf n).1.2 z hz).hasDerivAt.sub_const (f n z)).div_const (d n)).deriv.trans
        (div_self (hd n))
  obtain ⟨A, hA, hAz, _, hconv⟩ := koebe_normalized_ultralimit L (fun _ => V) V a
    (fun _ => z) z hV hz tendsto_const_nhds (Eventually.of_forall ha)
    (fun _ _ hK => Eventually.of_forall fun _ => hK)
  have hAw : A w ≠ 0 := fun h => hzw (hA.2 hz hw (hAz.trans h.symm))
  let δ := (e - b) / A w
  have hδ : δ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hbe.symm) hAw
  have hdlim : Tendsto d (freeFilter L) (𝓝 δ) := by
    convert (he.sub hb).div (chartLimit_pointwise hconv hw) hAw using 1
    ext n
    change d n = (f n w - f n z) / ((f n w - f n z) / d n)
    have hn : f n w - f n z ≠ 0 :=
      sub_ne_zero.mpr fun h => hzw ((hf n).2 hz hw h.symm)
    field_simp
  let g (v : ℂ) := δ * A v + b
  have hgu : Specs.YeChenExp.Base.UnivalentOn V g := by
    refine ⟨⟨hV.2.1, fun v hv => ((hA.1.2 v hv).const_mul δ).add_const b⟩, ?_⟩
    intro x hx y hy hxy
    apply hA.2 hx hy
    change δ * A x + b = δ * A y + b at hxy
    rwa [add_left_inj, mul_right_inj' hδ] at hxy
  have hloc := (tendstoLocallyUniformlyOn_iff_forall_isCompact hV.2.1).mpr
    (fun _ hKV hK => (hconv.2.2 hK hKV).2)
  have hmul := ((hdlim.tendstoUniformlyOn_const V).tendstoLocallyUniformlyOn).mul₀ hloc continuousOn_const
    (fun v hv => (hA.1.2 v hv).continuousAt.continuousWithinAt)
  have hadd := hmul.add ((hb.tendstoUniformlyOn_const V).tendstoLocallyUniformlyOn)
  have hEq : (fun n v => d n * a n v + f n z) = f := by
    ext n v
    change d n * ((f n v - f n z) / d n) + f n z = f n v
    rw [mul_comm (d n), div_mul_cancel₀ _ (hd n), sub_add_cancel]
  refine ⟨g, hgu, hgu.1, Eventually.of_forall fun n => (hf n).1, ?_⟩
  intro K hK hKV
  refine ⟨Eventually.of_forall fun _ => hKV, ?_⟩
  have hloc' : TendstoLocallyUniformlyOn f g (freeFilter L) V := by
    rw [← hEq]
    exact hadd
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hV.2.1).mp hloc' K hKV hK

private theorem sheetwise_limit {U : Set RiemannSphere} {u : U}
    [PreconnectedSpace (Surface u)] (hU : IsOpen U) (L : FreeUltrafilter)
    (f : ℕ → Surface u → ℂ)
    (hf : ∀ n, HolomorphicInChartsOn (charts u) planeCharts univ (f n))
    (hi : ∀ n a, a ∈ charts u → InjOn (f n) a.source)
    {c : PartialEquiv (Surface u) ℂ} (hc : c ∈ charts u) (hc0 : basepoint u ∈ c.source)
    (hn : ∀ n, f n (basepoint u) = 0 ∧ deriv (f n ∘ c.symm) (c (basepoint u)) = 1) :
    ∃ F : Surface u → ℂ, F (basepoint u) = 0 ∧ deriv (F ∘ c.symm) (c (basepoint u)) = 1 ∧
      ∀ a ∈ charts u, Specs.YeChenExp.Base.UnivalentOn a.target (F ∘ a.symm) ∧
        HolomorphicConvergesOn (freeFilter L) (fun _ => a.target) a.target
          (fun n => f n ∘ a.symm) (F ∘ a.symm) := by
  classical
  let := freeFilter_neBot L
  let C := charts u
  have hC := PathSurface.surface_atlas hU u
  have hu (n a) (ha : a ∈ C) := chart_univalent hC (hf n) ha (hi n a ha)
  let Good (a : PartialEquiv (Surface u) ℂ) :=
    ∃ g, Specs.YeChenExp.Base.UnivalentOn a.target g ∧
      HolomorphicConvergesOn (freeFilter L) (fun _ => a.target) a.target
        (fun n => f n ∘ a.symm) g
  let S : Set (Surface u) := ⋃ a ∈ {a ∈ C | Good a}, a.source
  have hSopen : IsOpen S := isOpen_biUnion fun a ha => (hC.2.1 a ha.1).1
  have hcx := c.map_source hc0
  obtain ⟨g, hgu, hg0, hg1, hg⟩ := koebe_normalized_ultralimit L (fun _ => c.target) c.target
    (fun n => f n ∘ c.symm) (fun _ => c (basepoint u)) (c (basepoint u))
    (chart_domain hc) hcx tendsto_const_nhds
    (Eventually.of_forall fun n => ⟨hu n c hc, by simpa only [comp_apply, c.left_inv hc0] using (hn n).1,
      (hn n).2⟩)
    (fun _ _ hK => Eventually.of_forall fun _ => hK)
  have hcgood : Good c := ⟨g, hgu, hg⟩
  have overlap {a k : PartialEquiv (Surface u) ℂ} (ha : a ∈ C) (hk : k ∈ C)
      (hgood : Good a) {x : Surface u} (hxa : x ∈ a.source) (hxk : x ∈ k.source) :
      Good k := by
    obtain ⟨G, hGu, hG⟩ := hgood
    let W := a.target ∩ a.symm ⁻¹' k.source
    have hW : IsOpen W := (hC.2.1 a ha).2.2.2.isOpen_inter_preimage (hC.2.1 a ha).2.1
      (hC.2.1 k hk).1
    have hxW : a x ∈ W := ⟨a.map_source hxa, by simpa only [mem_preimage, a.left_inv hxa]⟩
    have hWnh : ∀ᶠ v in 𝓝[≠] (a x), v ∈ W :=
      mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hxW)
    obtain ⟨v, hv, hvne⟩ := (hWnh.and self_mem_nhdsWithin).exists
    let y := a.symm v
    have hya : y ∈ a.source := a.map_target hv.1
    have hyk : y ∈ k.source := hv.2
    have hyv : a y = v := a.right_inv hv.1
    have hxy : x ≠ y := by
      intro h
      exact hvne (mem_singleton_iff.mpr (hyv.symm.trans (congrArg a h).symm))
    have hpt (p : Surface u) (hp : p ∈ a.source) :
        Tendsto (fun n => f n p) (freeFilter L) (𝓝 (G (a p))) := by
      simpa only [comp_apply, a.left_inv hp] using chartLimit_pointwise hG (a.map_source hp)
    have hpt' (p : Surface u) (hp : p ∈ a.source) (hpk : p ∈ k.source) :
        Tendsto (fun n => (f n ∘ k.symm) (k p)) (freeFilter L) (𝓝 (G (a p))) := by
      simpa only [comp_apply, k.left_inv hpk] using hpt p hp
    exact two_mark_limit L (chart_domain hk) (fun n => hu n k hk)
      (k.map_source hxk) (k.map_source hyk) (fun h => hxy (k.injOn hxk hyk h))
      (fun h => hxy (a.injOn hxa hya (hGu.2 (a.map_source hxa) (a.map_source hya) h)))
      (hpt' x hxa hxk) (hpt' y hya hyk)
  have hSclosed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨k, hk, hxk⟩ := hC.1 x
    apply mem_of_superset ((hC.2.1 k hk).1.mem_nhds hxk)
    intro y hyk hy
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.mp hy
    exact hx (mem_iUnion₂.mpr ⟨k, ⟨hk, overlap ha.1 hk ha.2 hya hyk⟩, hxk⟩)
  have hSuniv : S = univ :=
    IsClopen.eq_univ ⟨hSclosed, hSopen⟩ ⟨_, mem_iUnion₂.mpr ⟨c, ⟨hc, hcgood⟩, hc0⟩⟩
  have hgood (a : PartialEquiv (Surface u) ℂ) (ha : a ∈ C) : Good a := by
    obtain ⟨z, hz⟩ := (chart_domain ha).1
    have hx : a.symm z ∈ S := hSuniv ▸ mem_univ _
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
    exact overlap hk.1 ha hk.2 hxk (a.map_target hz)
  let F (x : Surface u) := limUnder (freeFilter L) (fun n => f n x)
  have eqOn (a : PartialEquiv (Surface u) ℂ) {G : ℂ → ℂ}
      (hG : HolomorphicConvergesOn (freeFilter L) (fun _ => a.target) a.target
        (fun n => f n ∘ a.symm) G) : EqOn (F ∘ a.symm) G a.target :=
    fun _ hz => (chartLimit_pointwise hG hz).limUnder_eq
  have hcg := eqOn c hg
  refine ⟨F, ?_, ?_, fun a ha => ?_⟩
  · exact ((show F (c.symm (c (basepoint u))) = _ from hcg hcx).trans hg0)
      |> fun h => by simpa only [c.left_inv hc0] using h
  · rw [← hg1]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [(hC.2.1 c hc).2.1.mem_nhds hcx] with z hz using hcg hz
  · obtain ⟨G, hGu, hG⟩ := hgood a ha
    have hea := eqOn a hG
    have hhol : HolomorphicOn a.target (F ∘ a.symm) :=
      ⟨hGu.1.1, fun z hz => (hGu.1.2 z hz).congr_of_eventuallyEq
        (show F ∘ a.symm =ᶠ[𝓝 z] G from
          Filter.Eventually.mono (hGu.1.1.mem_nhds hz) fun _ hw => hea hw)⟩
    refine ⟨⟨hhol, fun x hx y hy h => hGu.2 hx hy ((hea hx).symm.trans (h.trans (hea hy)))⟩,
      hhol, hG.2.1, fun K hK hKV => ⟨(hG.2.2 hK hKV).1, ?_⟩⟩
    exact (hG.2.2 hK hKV).2.congr_right (fun z hz => (hea (hKV hz)).symm)


private theorem surface_convergence {U : Set RiemannSphere} {u : U} (hU : IsOpen U)
    {l : Filter ℕ} {f : ℕ → Surface u → ℂ} {F : Surface u → ℂ}
    (h : ∀ a ∈ charts u, HolomorphicConvergesOn l (fun _ => a.target) a.target
      (fun n => f n ∘ a.symm) (F ∘ a.symm)) :
    TendstoLocallyUniformly f F l := by
  have hC := PathSurface.surface_atlas hU u
  have hloc (a) (ha : a ∈ charts u) : TendstoLocallyUniformlyOn f F l a.source := by
    have hh := (tendstoLocallyUniformlyOn_iff_forall_isCompact (h a ha).1.1).mpr
      (fun _ hKV hK => ((h a ha).2.2 hK hKV).2)
    have hcomp := hh.comp a (fun _ hx => a.map_source hx) (hC.2.1 a ha).2.2.1
    exact (hcomp.congr (G := f) fun n _ hx => congrArg (f n) (a.left_inv hx)).congr_right
      (fun _ hx => congrArg F (a.left_inv hx))
  have hcover : (⋃ a ∈ charts u, a.source) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨a, ha, hx⟩ := hC.1 x
    exact mem_iUnion₂.mpr ⟨a, ha, hx⟩
  apply tendstoLocallyUniformlyOn_univ.mp
  rw [← hcover]
  exact tendstoLocallyUniformlyOn_biUnion (fun a ha => (hC.2.1 a ha).1) hloc

private theorem injective_limit {U : Set RiemannSphere} {u : U} (hU : IsOpen U)
    (L : FreeUltrafilter) {f : ℕ → Surface u → ℂ} {F : Surface u → ℂ}
    (h : ∀ a ∈ charts u, Specs.YeChenExp.Base.UnivalentOn a.target (F ∘ a.symm) ∧
      HolomorphicConvergesOn (freeFilter L) (fun _ => a.target) a.target
        (fun n => f n ∘ a.symm) (F ∘ a.symm))
    (hsep : ∀ x y, x ≠ y → ∃ (A B : Set (Surface u)) (N : ℕ),
      IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ y ∈ B ∧ ∀ n ≥ N, Disjoint (f n '' A) (f n '' B)) :
    Injective F := by
  let := freeFilter_neBot L
  have hC := PathSurface.surface_atlas hU u
  have persist (x : Surface u) (A : Set (Surface u)) (hA : IsOpen A) (hx : x ∈ A) :
      ∀ᶠ n in freeFilter L, F x ∈ f n '' A := by
    obtain ⟨a, ha, hxa⟩ := hC.1 x
    let N := a.target ∩ a.symm ⁻¹' A
    have hN : IsOpen N := (hC.2.1 a ha).2.2.2.isOpen_inter_preimage
      (hC.2.1 a ha).2.1 hA
    have hax : a x ∈ a.target := a.map_source hxa
    have hxN : a x ∈ N := ⟨hax, by simpa only [mem_preimage, a.left_inv hxa]⟩
    have hu := (h a ha).1
    have hd := injective_holomorphic_deriv_ne_zero _ _ (chart_domain ha) hu.1 hu.2 _ hax
    obtain ⟨r, s, _, hs, hrN, g, G, _, _, _, _, hG, _, _⟩ :=
      regularInverseGermConvergence (freeFilter L) (fun _ => a.target) a.target
        (fun n => f n ∘ a.symm) (F ∘ a.symm) (a x) N (h a ha).2 hax hd hN hxN
    have hw : F x ∈ Metric.ball ((F ∘ a.symm) (a x)) s := by
      simpa only [comp_apply, a.left_inv hxa] using Metric.mem_ball_self hs
    filter_upwards [hG] with n hn
    refine ⟨a.symm (G n (F x)), (hrN (Metric.ball_subset_closedBall (hn.2.2.1 hw))).2.2, ?_⟩
    exact hn.2.2.2 hw
  intro x y hxy
  by_contra hne
  obtain ⟨A, B, N, hA, hB, hx, hy, hdis⟩ := hsep x y hne
  have hN : ∀ᶠ n in freeFilter L, N ≤ n := L.2 (eventually_ge_atTop N)
  obtain ⟨n, hn, hxn, hyn⟩ := (hN.and ((persist x A hA hx).and (persist y B hB hy))).exists
  exact (Set.disjoint_left.mp (hdis n hn)) hxn (hxy.symm ▸ hyn)

private theorem conformal_image {U : Set RiemannSphere} {u : U} (hU : IsOpen U)
    {F : Surface u → ℂ} (hF : Continuous F) (hi : Injective F)
    (hu : ∀ a ∈ charts u, Specs.YeChenExp.Base.UnivalentOn a.target (F ∘ a.symm)) :
    IsOpenEmbedding F ∧ HolomorphicInChartsOn (charts u) planeCharts univ F ∧
    ∃ G : ℂ → Surface u, LeftInvOn G F univ ∧ RightInvOn G F (range F) ∧
      HolomorphicInChartsOn planeCharts (charts u) (range F) G := by
  let : Nonempty (Surface u) := ⟨basepoint u⟩
  have hC := PathSurface.surface_atlas hU u
  have hf : HolomorphicInChartsOn (charts u) planeCharts univ F := by
    apply holomorphic_of_coordinates hC Cover.plane_atlas isOpen_univ hF.continuousOn
    intro a ha b hb z hz
    obtain rfl : b = PartialEquiv.refl ℂ := hb
    exact (hu a ha).1.2 z hz.1
  have hopen : IsOpenMap F := by
    intro O hO
    apply isOpen_iff_mem_nhds.mpr
    rintro w ⟨x, hx, rfl⟩
    obtain ⟨a, ha, hxa⟩ := hC.1 x
    let V := a.target ∩ a.symm ⁻¹' O
    have hV : IsOpen V := (hC.2.1 a ha).2.2.2.isOpen_inter_preimage (hC.2.1 a ha).2.1 hO
    have hax : a x ∈ V := ⟨a.map_source hxa, by simpa only [mem_preimage, a.left_inv hxa]⟩
    have H := hu a ha
    have hd := chart_domain ha
    have hiOpen := OpenMapping.image_open_of_nonconstant a.target (F ∘ a.symm) hd H.1
      (not_constant_on_domain hd H.1 H.2) V hV inter_subset_left
    apply mem_of_superset (hiOpen.mem_nhds (show F x ∈ (F ∘ a.symm) '' V from
      ⟨a x, hax, by simp only [comp_apply, a.left_inv hxa]⟩))
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨a.symm z, hz.2, rfl⟩
  have hEmb := isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨hF, hi, hopen⟩
  let G := invFun F
  have hGF : LeftInverse G F := leftInverse_invFun hi
  have hFG : RightInvOn G F (range F) := fun _ ⟨x, hx⟩ => hx ▸ congrArg F (hGF x)
  have hGC : ContinuousOn G (range F) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert hEmb.toIsEmbedding.toHomeomorph.symm.continuous using 1
    ext w
    exact hi ((hFG w.property).trans
      (congrArg Subtype.val (hEmb.toIsEmbedding.toHomeomorph.apply_symm_apply w)).symm)
  refine ⟨hEmb, hf, G, fun x _ => hGF x, hFG, ?_⟩
  apply holomorphic_of_coordinates Cover.plane_atlas hC hEmb.isOpen_range hGC
  intro b hb a ha z hz
  obtain rfl : b = PartialEquiv.refl ℂ := hb
  have hza : G z ∈ a.source := hz.2.2
  have hzr : z ∈ range F := hz.2.1
  obtain ⟨g, hg, _⟩ := injective_holomorphic_inverse a.target (F ∘ a.symm)
    (chart_domain ha) (hu a ha).1 (hu a ha).2
  have hzI : z ∈ (F ∘ a.symm) '' a.target :=
    ⟨a (G z), a.map_source hza, by simpa only [comp_apply, a.left_inv hza] using hFG hzr⟩
  apply (hg.2.1.2 z hzI).congr_of_eventuallyEq
  filter_upwards [hg.2.1.1.mem_nhds hzI] with w hw
  change a (G w) = g w
  have hgw := hg.2.2.2.1 hw
  have hwg : F (a.symm (g w)) = w := hg.2.2.2.2.2 hw
  have he : a.symm (g w) = G w := hi (hwg.trans (hFG ⟨_, hwg⟩).symm)
  rw [← he, a.right_inv hgw]

theorem surfaceEmbedding : surfaceEmbedding_type := by
  classical
  intro U u T c hc hcx hT hsT
  have ho : IsOpen U := T.domain_zero ▸ T.isOpen_domain 0
  have hconn : IsConnected U := T.domain_zero ▸ T.isConnected_domain 0
  have homit := T.domain_zero ▸ T.omissions 0
  obtain ⟨_, _, _, _, hsc, _, _⟩ := PathSurface.surface ho hconn homit u
  let : SimplyConnectedSpace (Surface u) := hsc
  obtain ⟨p, M, b, d, f, hf, hi, he⟩ := normalizedTowerMaps T c hc hcx hT
  obtain ⟨L⟩ := freeUltrafilter_nonempty
  let := freeFilter_neBot L
  obtain ⟨F, hF0, hF1, hF⟩ := sheetwise_limit ho L f (fun n => (hf n).2.2.2.2.2.1)
    hi hc hcx (fun n => (hf n).2.2.2.2.2.2)
  have hFloc := surface_convergence ho (fun a ha => (hF a ha).2)
  have hfC (n) : Continuous (f n) := continuousOn_univ.mp (hf n).2.2.2.2.2.1.2.1
  have hFC := hFloc.continuous (Frequently.of_forall hfC)
  have hFi := injective_limit ho L hF (by
    intro x y hxy
    obtain ⟨A, B, N, hA, hB, hx, hy, hsep⟩ := hsT x y hxy
    refine ⟨A, B, N, hA, hB, hx, hy, fun n hn => Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact (Set.disjoint_left.mp (hsep n hn)) ⟨a, ha, rfl⟩
      ⟨b, hb, (he n b a).mp hab⟩)
  obtain ⟨hEmb, hFhol, G, hGF, hFG, hGhol⟩ :=
    conformal_image ho hFC hFi (fun a ha => (hF a ha).1)
  let := hEmb.locallyCompactSpace
  let := hEmb.toIsEmbedding.secondCountableTopology
  let Fc : C(Surface u, ℂ) := ⟨F, hFC⟩
  let fs (n : ℕ) : C(Surface u, ℂ) := ⟨f n, hfC n⟩
  have ht : Tendsto fs (freeFilter L) (𝓝 Fc) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
      (tendstoLocallyUniformly_iff_forall_isCompact.mp hFloc)
  have hcl : MapClusterPt Fc atTop fs := by
    exact (show NeBot (map fs (freeFilter L)) from inferInstance).mono
      (le_inf ht (map_mono L.2))
  obtain ⟨φ, hφ, hφlim⟩ := hcl.tendsto_subseq
  have hcomp : CompactConvergesOn atTop (fun _ => univ) univ (f ∘ φ) F :=
    fun K hK _ => ⟨Eventually.of_forall fun _ => subset_univ _,
      ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hφlim K hK⟩
  refine ⟨p, M, b, d, f, φ, F, G, hf, hφ, hcomp, ?_, hEmb,
    hEmb.toIsEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace, hFhol,
    mapsTo_univ _ _, hGF, hFG, hGhol, hF0, hF1⟩
  intro a ha
  refine ⟨(hF a ha).1.1, Eventually.of_forall fun n =>
    (chart_univalent (PathSurface.surface_atlas ho u) ((hf (φ n)).2.2.2.2.2.1) (c := a) ha
      (hi (φ n) a ha)).1, ?_⟩
  intro K hK hKV
  have hcont := (PathSurface.surface_atlas ho u).2.1 a ha |>.2.2.2
  have hs := (hcomp (hK.image_of_continuousOn (hcont.mono hKV)) (subset_univ _)).2
  exact ⟨Eventually.of_forall fun _ => hKV,
    (hs.comp a.symm).mono (fun z hz => mem_image_of_mem a.symm hz)⟩

end YeChenExp.SurfaceEmbedding
