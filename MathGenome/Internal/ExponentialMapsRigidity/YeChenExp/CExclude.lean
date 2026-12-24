import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CExclude
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulus
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import Mathlib.Analysis.Complex.AbsMax

noncomputable section

open Filter Function Set Topology
open Specs.YeChenExp.CAnnulus (AnnulusChartOn)
open Specs.YeChenExp.CNesting (AnnulusNestingOn)

namespace YeChenExp

open private height_cells sliceHeight_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
open private annulusTime_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices
open private section_sides from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
open private rectangle_compact compact_in_rectangle from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes

/-- Recover a representative in a fixed rectangle from the section graph and
the annular coordinate estimates. The short real interval embeds in the circle. -/
private theorem section_in_chart {H B x α γ s t R η : ℝ}
    [Fact (0 < H)] {Φ : ℝ → AddCircle H → ℂ} {Ξ : ℂ → ℂ}
    {σ : ℝ} (hx : x ∈ Icc α γ) (hs : s + η ≤ x) (ht : x + η ≤ t)
    (hη : 0 < η) (hH : 2 * (R + η) < H)
    (hEmb : Topology.IsEmbedding (annulusCylinderMap Φ α γ))
    (hΞ : ContinuousOn Ξ (returnRectangle s t (-R) R))
    (hChart : AnnulusChartOn Φ id Ξ B α γ σ x s t R η)
    {v : ℝ} (hv₁ : -R + η ≤ v) (hv₂ : v ≤ R - η) :
    ∃ z ∈ returnRectangle s t (-R) R, Ξ z = Φ x (↑(B + v)) := by
  obtain ⟨hcover, ⟨g, hg, hgraph, _, _⟩, _⟩ := hChart
  let J := Icc (-R) R
  let A := Icc (-R - η) (R + η)
  let embed : A → ℂ := fun y => Φ x (↑(B + (y : ℝ)))
  have hinj : Injective embed := by
    intro y w he
    have he' : ((⟨x, hx⟩, (↑(B + (y : ℝ)) : AddCircle H)) : Icc α γ × AddCircle H) =
        (⟨x, hx⟩, ↑(B + (w : ℝ))) := hEmb.injective he
    have hy : B + (y : ℝ) ∈ Ico (B + (-R - η)) (B + (-R - η) + H) :=
      ⟨by linarith [y.prop.1], by linarith [y.prop.2]⟩
    have hw : B + (w : ℝ) ∈ Ico (B + (-R - η)) (B + (-R - η) + H) :=
      ⟨by linarith [w.prop.1], by linarith [w.prop.2]⟩
    exact Subtype.ext (add_left_cancel ((AddCircle.coe_eq_coe_iff_of_mem_Ico hy hw).mp
      (congrArg Prod.snd he')))
  have hc : Continuous embed := by
    change Continuous (annulusCylinderMap Φ α γ ∘
      (fun y : A => ((⟨x, hx⟩ : Icc α γ), (↑(B + (y : ℝ)) : AddCircle H))))
    have hadd : Continuous (fun y : A => B + (y : ℝ)) :=
      continuous_const.add continuous_subtype_val
    exact hEmb.continuous.comp (continuous_const.prodMk
      ((AddCircle.continuous_mk' H).comp hadd))
  let : CompactSpace A := isCompact_iff_compactSpace.mp isCompact_Icc
  have hEmbed := (hc.isClosedEmbedding hinj).isEmbedding
  let param : J → ℂ := fun y => ⟨g y, y⟩
  have hparam (y : J) : param y ∈ returnRectangle s t (-R) R := by
    have h := abs_lt.mp (hgraph y y.prop).1
    exact ⟨⟨by linarith, by linarith⟩, y.prop⟩
  have hLift (y : J) : ∃ w : A, |(w : ℝ) - y| < η ∧ embed w = Ξ (param y) := by
    obtain ⟨X, Y, hX, _, hY, hEq⟩ := hcover (param y) (hparam y)
    obtain ⟨angle, hangle⟩ := (hgraph y y.prop).2
    have hh : ((⟨X, Ioo_subset_Icc_self hX⟩, (↑(B + Y) : AddCircle H)) :
        Icc α γ × AddCircle H) = (⟨x, hx⟩, angle) :=
      hEmb.injective (hEq.trans hangle.symm)
    have hXX : X = x := congrArg (fun w : Icc α γ × AddCircle H => w.1.val) hh
    subst X
    have hY' : |Y - (y : ℝ)| < η := hY
    have h := abs_lt.mp hY'
    exact ⟨⟨Y, by constructor <;> linarith [y.prop.1, y.prop.2]⟩, hY', hEq⟩
  choose lift hClose hLiftEq using hLift
  have hlift : Continuous lift := by
    apply hEmbed.continuous_iff.mpr
    have hparamCont : Continuous param := by
      exact Complex.equivRealProdCLM.symm.continuous.comp
        ((continuousOn_iff_continuous_domRestrict.mp hg).prodMk continuous_subtype_val)
    have heq : embed ∘ lift = Ξ ∘ param := funext hLiftEq
    rw [heq]
    exact hΞ.comp_continuous hparamCont hparam
  have hJ : -R ≤ R := by linarith
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hpre : IsPreconnected (range fun y : J => (lift y : ℝ)) :=
    isPreconnected_range (continuous_subtype_val.comp hlift)
  let lo : J := ⟨-R, le_rfl, hJ⟩
  let hi : J := ⟨R, hJ, le_rfl⟩
  have hlo : (lift lo : ℝ) ≤ v := by
    have := (abs_lt.mp (hClose lo)).2
    change (lift lo : ℝ) - (-R) < η at this
    linarith
  have hhi : v ≤ (lift hi : ℝ) := by
    have := (abs_lt.mp (hClose hi)).1
    change -η < (lift hi : ℝ) - R at this
    linarith
  obtain ⟨y, hy⟩ := hpre.ordConnected.out (mem_range_self lo) (mem_range_self hi) ⟨hlo, hhi⟩
  refine ⟨param y, hparam y, (hLiftEq y).symm.trans ?_⟩
  change Φ x (↑(B + (lift y : ℝ))) = Φ x (↑(B + v))
  rw [show (lift y : ℝ) = v from hy]

private theorem relative_change {F : ℂ → ℂ} {C : ℝ}
    (hTwo : ∀ (F : ℂ → ℂ) (z : ℂ) (r : ℝ), 0 < r → UnivalentOn (disk z r) F →
      ∀ v ∈ Metric.closedBall z ((1 / 2 : ℝ) * r),
        ∀ w ∈ Metric.closedBall z ((1 / 2 : ℝ) * r),
        v ≠ w → ‖(F w - F v) / (w - v)‖ ≤ C * ‖deriv F v‖)
    {z w : ℂ} {r : ℝ} (hr : 0 < r) (hF : UnivalentOn (disk z r) F)
    (hnz : ∀ u ∈ disk z r, F u ≠ 0) (hw : ‖w - z‖ ≤ r / 2) (hC : 0 < C) :
    F z ≠ 0 ∧ ‖F w / F z - 1‖ ≤ (4 * C / r) * ‖w - z‖ := by
  have hz : F z ≠ 0 := hnz z (Metric.mem_ball_self hr)
  refine ⟨hz, ?_⟩
  by_cases he : w = z
  · simp [he, hz]
  have hquarter : r * ‖deriv F z‖ / 4 ≤ ‖F z‖ := by
    by_contra! h
    have h0 : (0 : ℂ) ∈ disk (F z) (r * ‖deriv F z‖ / 4) := by
      simpa [disk, Specs.YeChenExp.Base.disk, Metric.mem_ball, dist_eq_norm] using h
    obtain ⟨u, hu, heq⟩ := quarter F z r hr hF h0
    exact hnz u hu heq
  have hW : w ∈ Metric.closedBall z ((1 / 2 : ℝ) * r) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith
  have hZ : z ∈ Metric.closedBall z ((1 / 2 : ℝ) * r) :=
    Metric.mem_closedBall_self (by positivity)
  have htw := hTwo F z r hr hF z hZ w hW (Ne.symm he)
  have hn : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  rw [norm_div] at htw
  have hprod := (div_le_iff₀ hn).mp htw
  have hder : ‖deriv F z‖ ≤ 4 * ‖F z‖ / r := (le_div_iff₀ hr).mpr (by linarith)
  rw [div_sub_one hz, norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr
  calc
    ‖F w - F z‖ ≤ C * ‖deriv F z‖ * ‖w - z‖ := hprod
    _ ≤ C * (4 * ‖F z‖ / r) * ‖w - z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hder hC.le) (norm_nonneg _)
    _ = 4 * C / r * ‖w - z‖ * ‖F z‖ := by ring


private theorem zero_excluded_of_boundary_ratio {D : Set ℂ} {G : ℂ → ℂ}
    (hD : Bornology.IsBounded D) (hG : Differentiable ℂ G)
    (hG₀ : ∀ z, G z ≠ 0)
    (hboundary : ∀ z ∈ frontier D, z ≠ 0 ∧ ‖G z / z - 1‖ < 1 / 4) :
    (0 : ℂ) ∉ closure D := by
  let A : ℂ → ℂ := fun z => (G z - z) / G z
  have hA : Differentiable ℂ A := (hG.sub differentiable_id).div hG hG₀
  have hb (z : ℂ) (hz : z ∈ frontier D) : ‖A z‖ ≤ 1 / 2 := by
    obtain ⟨hz₀, hb⟩ := hboundary z hz
    rw [div_sub_one hz₀, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hz₀)] at hb
    have htri : ‖z‖ ≤ ‖G z‖ + ‖G z - z‖ := by
      simpa only [show G z - (G z - z) = z by ring] using norm_sub_le (G z) (G z - z)
    change ‖(G z - z) / G z‖ ≤ _
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hG₀ z))]
    linarith [norm_nonneg (G z)]
  intro h0
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hD hA.diffContOnCl hb h0
  norm_num [A, hG₀ 0] at hle

private theorem closed_ratio_bound {D : Set ℂ} {G : ℂ → ℂ}
    (hD : Bornology.IsBounded D) (hG : Differentiable ℂ G)
    (h0 : (0 : ℂ) ∉ closure D) {ε : ℝ}
    (hb : ∀ z ∈ frontier D, ‖G z / z - 1‖ < ε / 2) :
    ∀ z ∈ closure D, ‖G z / z - 1‖ ≤ ε / 2 := by
  have hdiff : DifferentiableOn ℂ (fun z => G z / z - 1) ({0}ᶜ : Set ℂ) :=
    ((hG.differentiableOn.div differentiableOn_id)
      (fun z hz => show z ≠ 0 from hz)).sub_const 1
  have hsub : closure D ⊆ ({0}ᶜ : Set ℂ) := fun z hz hz0 =>
    h0 ((Set.mem_singleton_iff.mp hz0) ▸ hz)
  intro z hz
  exact Complex.norm_le_of_forall_mem_frontier_norm_le hD
    (hdiff.mono hsub).diffContOnCl (fun w hw => (hb w hw).le) hz

private theorem return_chart_ratios
    {ι : Type} {l : Ultrafilter ι} {c : ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q d : ι → ℕ} {a b δ r m ε : ℝ} {K : Set ℂ}
    (hc : c ≠ 0) (hData : ReturnData l (f c) I chart p q a b)
    (hAvoid : ∀ s t y₀ y₁ : ℝ, returnRectangle s t y₀ y₁ ⊆ returnStrip I →
      ∀ᶠ i in l.toFilter, ∀ z ∈ returnRectangle s t y₀ y₁, chart i z ≠ 0)
    (hK : IsCompact K) (hKS : K ⊆ returnStrip I)
    (hr : 0 < r) (hThick : Metric.cthickening r K ⊆ returnStrip I)
    (hd : ReturnConverges l.toFilter (returnStrip I) (f c) chart d δ)
    (hm : |δ| < m) (hmr : m ≤ r / 2)
    {C : ℝ} (hC : 0 < C)
    (hTwo : ∀ (F : ℂ → ℂ) (z : ℂ) (r : ℝ), 0 < r → UnivalentOn (disk z r) F →
      ∀ v ∈ Metric.closedBall z ((1 / 2 : ℝ) * r),
        ∀ w ∈ Metric.closedBall z ((1 / 2 : ℝ) * r),
        v ≠ w → ‖(F w - F v) / (w - v)‖ ≤ C * ‖deriv F v‖)
    (hε : (4 * C / r) * m ≤ ε) :
    ∀ᶠ i in l.toFilter, ∀ j : ℤ, ∀ z ∈ K,
      let w := annulusIterateChart (f c) (chart i) (p i) (q i) j z
      w ≠ 0 ∧ ‖((f c)^[d i]) w / w - 1‖ < ε := by
  obtain ⟨hf, _, hIo, _, hIord, _, _, hpos, hcharts, hp, hq, _⟩ := hData
  obtain ⟨x₀, x₁, y₀, y₁, hR, hKR⟩ :=
    compact_in_rectangle hIo hIord hK.cthickening hThick
  obtain ⟨s₀, s₁, t₀, t₁, _, _, _, hdom, hconv⟩ := hd hK hKS
  let M := fun i => returnMap (f c) (chart i) (interior (returnRectangle s₀ s₁ t₀ t₁)) (d i)
  have hclose := Metric.tendstoUniformlyOn_iff.mp hconv (m - |δ|) (sub_pos.mpr hm)
  have hUniv := returnIterates_univalent l (f c) I chart p q a b hf hIo hIord hcharts hp hq
    1 zero_lt_one x₀ x₁ y₀ y₁ hR
  filter_upwards [hpos, hUniv, hAvoid x₀ x₁ y₀ y₁ hR, hdom, hclose] with
    i hi ⟨W, hW, hUniv⟩ hAvoid hdom hclose
  intro j z hz
  let F := annulusIterateChart (f c) (chart i) (p i) (q i) j
  have hBall : disk z r ⊆ returnRectangle x₀ x₁ y₀ y₁ :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_cthickening hz r)).trans
      (hKR.trans interior_subset)
  have ht := annulusTime_lt (Nat.add_pos_left hi.1 (q i)) j
  have ht' : (annulusTime (p i) (q i) j : ℝ) ≤ 1 * (returnTime (p i) (q i) : ℝ) := by
    rw [one_mul]
    exact_mod_cast ht.le
  have hFw : UnivalentOn (disk z r) F := by
    obtain ⟨hhol, hinj⟩ := hUniv _ ht'
    exact ⟨⟨Metric.isOpen_ball, fun u hu => hhol.2 u (hW (hBall hu))⟩,
      hinj.mono (hBall.trans hW)⟩
  have hF₀ (u : ℂ) (hu : u ∈ disk z r) : F u ≠ 0 := by
    change ((f c)^[annulusTime (p i) (q i) j]) (chart i u) ≠ 0
    by_cases h : annulusTime (p i) (q i) j = 0
    · simpa only [h, iterate_zero, id_eq] using hAvoid u (hBall hu)
    · exact iterate_ne_zero hc (Nat.pos_of_ne_zero h) _
  have hmz : ‖M i z - z‖ < m := by
    have hclose' : ‖M i z - (z + (δ : ℂ) * Complex.I)‖ < m - |δ| := by
      simpa only [dist_eq_norm, norm_sub_rev] using hclose z hz
    have hδ : ‖(δ : ℂ) * Complex.I‖ = |δ| := by simp
    calc
      ‖M i z - z‖ = ‖(M i z - (z + (δ : ℂ) * Complex.I)) + (δ : ℂ) * Complex.I‖ := by
        congr 1
        ring
      _ ≤ ‖M i z - (z + (δ : ℂ) * Complex.I)‖ + |δ| := by
        rw [← hδ]
        exact norm_add_le ..
      _ < m := by linarith
  obtain ⟨hFz, hRel⟩ := relative_change hTwo hr hFw hF₀ (hmz.le.trans hmr) hC
  obtain ⟨_, hEq⟩ := returnMap_spec (hdom hz)
  have hcomm : F (M i z) = ((f c)^[d i]) (F z) := by
    change ((f c)^[annulusTime (p i) (q i) j]) (chart i (M i z)) =
      ((f c)^[d i]) (((f c)^[annulusTime (p i) (q i) j]) (chart i z))
    rw [show chart i (M i z) = _ from hEq, ← iterate_add_apply, ← iterate_add_apply, add_comm]
  rw [hcomm] at hRel
  exact ⟨hFz, (hRel.trans_lt (mul_lt_mul_of_pos_left hmz (by positivity))).trans_le hε⟩


theorem annulus_exclusion : Specs.YeChenExp.CExclude.annulus_exclusion_type := by
  intro ι l c I chart p q a b α γ x σ U V f₀ Φ D hc hData hInterval hx hAvoid hNesting hChart
  have hData' := hData
  obtain ⟨hf, _, hIo, hIne, hIord, ha, hb, hpos, hcharts, hp, hq, _⟩ := hData'
  let s := (α + x) / 2
  let t := (x + γ) / 2
  let R := max a b + 2
  let η := min 1 (min ((x - s) / 2) ((t - x) / 2))
  let K := returnRectangle s t (-R) R
  have hR : 0 < R := by dsimp [R]; linarith [le_max_left a b]
  have hη : 0 < η := lt_min zero_lt_one (lt_min (by dsimp [s]; linarith [hx.1])
    (by dsimp [t]; linarith [hx.2]))
  have hη₁ : η ≤ 1 := min_le_left ..
  have hsη : s + η ≤ x := by
    have : η ≤ (x - s) / 2 := (min_le_right ..).trans (min_le_left ..)
    linarith
  have htη : x + η ≤ t := by
    have : η ≤ (t - x) / 2 := (min_le_right ..).trans (min_le_right ..)
    linarith
  have hK : IsCompact K := rectangle_compact ..
  have hKS : K ⊆ returnStrip I := fun _ hz => hInterval.2
    ⟨(show α ≤ s by dsimp [s]; linarith [hx.1]).trans hz.1.1,
      hz.1.2.trans (show t ≤ γ by dsimp [t]; linarith [hx.2])⟩
  have hs : α < s := by dsimp [s]; linarith [hx.1]
  have ht : t < γ := by dsimp [t]; linarith [hx.2]
  have hst : s ≤ t := by linarith
  have hx' : x ∈ Icc α γ := Ioo_subset_Icc_self hx
  let Ξ := fun i => annulusIterateChart f₀ (chart i) (p i) (q i)
  have hH := returnHeight_tendsto l p q a b ha hb
    (returnSliceCount_tendsto l f₀ I chart p q a b hIo hIne hIord ha hb hpos hcharts hp hq)
  have hHlarge := (tendsto_atTop.mp hH) (2 * (R + η) + 1)
  have hgeometry : ∀ᶠ i in l.toFilter, Bornology.IsBounded (D i) ∧
      ∀ w ∈ frontier (D i), ∃ j : ℤ, ∃ z ∈ K, Ξ i j z = w := by
    filter_upwards [hNesting, hChart s t hs hst ht R hR η hη, hpos, hHlarge,
      hcharts s t (-R) R hKS] with i hnest hchart htime hHbig ⟨W, hKW, hWhol⟩
    obtain ⟨hHi, hCells⟩ := height_cells htime.1 htime.2 ha hb
    let : Fact (0 < returnHeight (p i) (q i) a b) := ⟨hHi⟩
    obtain ⟨loop, hloop⟩ := hnest.2.1 x hx'
    have hloop' : ∀ v : ℝ, loop.curve (v : Specs.YeChenExp.JordanSides.ParameterCircle) =
        Φ i x (↑(returnHeight (p i) (q i) a b * v)) := hloop
    obtain ⟨hTrace, E, hSides⟩ := section_sides hHi hloop'
    refine ⟨hSides.bounded_inside, ?_⟩
    intro w hw
    have hw' : w ∈ range (Φ i x) := by
      change w ∈ frontier (annulusInnerDisk (Φ i) x) at hw
      rwa [← hTrace, ← hSides.frontier_inside]
    obtain ⟨y, rfl⟩ := hw'
    obtain ⟨j, v, hv, hy⟩ := hCells y
    rw [← hy]
    have hvmax := hv.2.le.trans (sliceHeight_bounds (p := p i) (q := q i) (a := a) (b := b) j).2
    have hΞ : ContinuousOn (Ξ i j) K :=
      ((hf.iterate _).continuous.comp_continuousOn
        (fun z hz => (hWhol.1.2 z (hKW hz)).continuousAt.continuousWithinAt))
    have hEmb : Topology.IsEmbedding (annulusCylinderMap (Φ i) α γ) := hnest.1
    obtain ⟨z, hz, he⟩ := section_in_chart hx' hsη htη hη (by linarith)
      hEmb hΞ (hchart j) (by dsimp [R]; linarith [hv.1, le_max_left a b])
      (by dsimp [R]; linarith)
    exact ⟨j, z, hz, he⟩
  obtain ⟨_, C, _, hC, hTwoFull⟩ := koebe_twoPoint (1/2) (by norm_num) (by norm_num)
  have hTwo (F : ℂ → ℂ) (z : ℂ) (r : ℝ) (hr : 0 < r) (hF : UnivalentOn (disk z r) F)
      (v : ℂ) (hv : v ∈ Metric.closedBall z ((1 / 2 : ℝ) * r))
      (w : ℂ) (hw : w ∈ Metric.closedBall z ((1 / 2 : ℝ) * r)) (hne : v ≠ w) :
      ‖(F w - F v) / (w - v)‖ ≤ C * ‖deriv F v‖ :=
    ((hTwoFull F z r hr hF v hv w hw).2 hne).2
  have hRatios {d : ι → ℕ} {δ r m e : ℝ} (hr : 0 < r)
      (hrK : Metric.cthickening r K ⊆ returnStrip I)
      (hd : ReturnConverges l.toFilter (returnStrip I) f₀ chart d δ)
      (hm : |δ| < m) (hmr : m ≤ r / 2) (he : 4 * C / r * m ≤ e) :
      ∀ᶠ i in l.toFilter, Bornology.IsBounded (D i) ∧
        ∀ w ∈ frontier (D i), w ≠ 0 ∧ ‖(f₀^[d i]) w / w - 1‖ < e := by
    filter_upwards [hgeometry,
      return_chart_ratios hc hData hAvoid hK hKS hr hrK hd hm hmr hC hTwo he] with
      i ⟨hBounded, hrepr⟩ hRatio
    refine ⟨hBounded, fun w hw => ?_⟩
    obtain ⟨j, z, hz, rfl⟩ := hrepr w hw
    exact hRatio j z hz
  have hExclude {d : ι → ℕ} (hd : ∀ᶠ i in l.toFilter, 0 < d i)
      (hb : ∀ᶠ i in l.toFilter, Bornology.IsBounded (D i) ∧
        ∀ w ∈ frontier (D i), w ≠ 0 ∧ ‖(f₀^[d i]) w / w - 1‖ < 1 / 4) :
      ∀ᶠ i in l.toFilter, (0 : ℂ) ∉ closure (D i) := by
    filter_upwards [hd, hb] with i hi ⟨hBounded, hb⟩
    exact zero_excluded_of_boundary_ratio hBounded (hf.iterate _) (iterate_ne_zero hc hi) hb
  constructor
  · intro hI
    let m := a + 1
    let r := 2 * m + 16 * C * m
    have hm : 0 < m := by dsimp [m]; positivity
    have hr : 0 < r := by dsimp [r]; positivity
    have hrK : Metric.cthickening r K ⊆ returnStrip I := by simp [hI, returnStrip,
      Specs.YeChenExp.CReturnDef.returnStrip]
    have hmr : m ≤ r / 2 := by
      dsimp [r]
      linarith [mul_nonneg (show 0 ≤ 16 * C by positivity) hm.le]
    have he : 4 * C / r * m ≤ 1 / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr]
      dsimp [r]
      linarith
    exact hExclude (hpos.mono fun _ hi => hi.1)
      (hRatios hr hrK hp (by rw [abs_of_pos ha]; dsimp [m]; linarith) hmr he)
  · intro d hd hconv
    have hOpen : IsOpen (returnStrip I) := hIo.preimage Complex.continuous_re
    obtain ⟨r, hr, hrK⟩ := hK.exists_cthickening_subset_open hOpen hKS
    have hB (e : ℝ) (he : 0 < e) :
        ∀ᶠ i in l.toFilter, Bornology.IsBounded (D i) ∧
          ∀ w ∈ frontier (D i), w ≠ 0 ∧ ‖(f₀^[d i]) w / w - 1‖ < e := by
      let m := min (r / 2) (e * r / (4 * C))
      have hm : 0 < m := lt_min (by positivity) (by positivity)
      have hmr : m ≤ r / 2 := min_le_left ..
      have hme : m ≤ e * r / (4 * C) := min_le_right ..
      have hce : 4 * C / r * m ≤ e := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hr]
        linarith [(le_div_iff₀ (show 0 < 4 * C by positivity)).mp hme]
      exact hRatios hr hrK hconv (by simpa using hm) hmr hce
    have h0 := hExclude hd (hB _ (by norm_num))
    refine ⟨h0, fun ε hε => ?_⟩
    filter_upwards [h0, hB (ε / 2) (by positivity)] with i h0i ⟨hBounded, hB'⟩
    intro z hz
    exact (closed_ratio_bound hBounded (hf.iterate _) h0i (fun w hw => (hB' w hw).2) z hz).trans_lt
      (by linarith)


theorem annulus_exclusion_at : Specs.YeChenExp.CExclude.annulus_exclusion_at_type := by
  intro ι l c I chart p q a b x f₀ hc hData hx hAvoid
  obtain ⟨α, γ, _, hnhds, hsub⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (hData.2.2.1.mem_nhds hx)
  have hmid : x ∈ Ioo α γ := by
    rw [← interior_Icc]
    exact mem_interior_iff_mem_nhds.mpr hnhds
  have hI : IsAnnulusInterval I α γ := ⟨hmid.1.le.trans hmid.2.le, hsub⟩
  obtain ⟨U, V, σ, hσ, hNest, hChart, _, _⟩ := annulus hData hI
  have hzero (i : ι) : ((0 : ℕ) : ℝ) ≤ 1 * (returnTime (p i) (q i) : ℝ) := by
    simpa only [Nat.cast_zero, one_mul] using
      (Nat.cast_nonneg (α := ℝ) (returnTime (p i) (q i)))
  have hNest₀ := (hNest 1 zero_lt_one).mono fun i hi => by
    simpa only [iterate_zero, id_eq] using hi 0 (hzero i)
  refine ⟨α, γ, σ, U, V, hI, hmid, hσ, hNest₀, ?_⟩
  refine annulus_exclusion hc hData hI hmid hAvoid hNest₀ ?_
  intro s t hs hst ht R hR ε hε
  filter_upwards [hChart α γ Subset.rfl x hmid 1 zero_lt_one s t hs hst ht R hR ε hε] with i hi
  intro j
  simpa only [iterate_zero, id_eq] using hi 0 (hzero i) j

end YeChenExp
