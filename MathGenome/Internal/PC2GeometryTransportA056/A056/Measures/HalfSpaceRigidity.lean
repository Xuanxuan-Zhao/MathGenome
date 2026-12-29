import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HalfSpaceRigidity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PerimeterData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SmoothConvolution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
open MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal
namespace A056
open Smoothing
namespace Rigidity
variable {n : ℕ} {s : Set (E n)} {e : E n}

private abbrev u (s : Set (E n)) :=
  smooth (byFunction Set.univ (characteristic s))

private lemma ordered (hi : LocallyIntegrable (characteristic s) volume)
    (μ : Measure (E n))
    (h : ∀ (v : E n) (φ : E n → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      -(∫ x, characteristic s x * fderiv ℝ φ x v) = -⟪v, e⟫ * ∫ x, φ x ∂μ)
    (t : ℝ) (ht : 0 < t) (x y : E n) (hxy : ⟪x,e⟫ ≤ ⟪y,e⟫) :
    u s t y ≤ u s t x := by
  let v := y - x
  let S := fun φ : E n → ℝ => -⟪v,e⟫ * ∫ z, φ z ∂μ
  have hr := (functionSmooth Set.univ _ isOpen_univ
    (locallyIntegrableOn_univ.mpr hi)).1
  have hw : weak Set.univ [v] (byFunction Set.univ (characteristic s)) S := by
    intro φ hφ hc _
    unfold S
    rw [← h v φ hφ hc]
    simp [byFunction, diff, mul_comm, integral_neg]
  have hd (z : E n) : fderiv ℝ (u s t) z v ≤ 0 := by
    have he := commute _ _ _ _ isOpen_univ hr hw t ht
      (show z ∈ inside Set.univ t from Set.subset_univ _)
    change fderiv ℝ (u s t) z v = S _ at he
    rw [he]
    apply mul_nonpos_of_nonpos_of_nonneg
    · simp only [v, inner_sub_left]
      exact neg_nonpos.mpr (sub_nonneg.mpr hxy)
    · exact integral_nonneg fun _ => (scaledMollifier_properties n t ht).2.2.1 _
  have hf : ContDiff ℝ ∞ (u s t) := by
    have hc := (hr t ht).1
    simpa [inside, contDiffOn_univ, u] using hc
  let L := fun r : ℝ => x + r • v
  have hL (r : ℝ) : HasDerivAt L v r := by
    simpa [L] using (((hasDerivAt_id' r).smul_const v).const_add x)
  have hD (r : ℝ) := ((hf.differentiable (by simp) (L r)).hasFDerivAt).comp_hasDerivAt r (hL r)
  have ha : Antitone (u s t ∘ L) := antitone_of_deriv_nonpos
    (fun r => (hD r).differentiableAt) (fun r => (hD r).deriv ▸ hd (L r))
  simpa [L, v] using ha (zero_le_one : (0 : ℝ) ≤ 1)

private lemma off_plane (he : ‖e‖ = 1) (a : ℝ) :
    ∀ᵐ x ∂volume, ⟪x,e⟫ ≠ a := by
  let A : AffineSubspace ℝ (E n) := ⟨{x | ⟪x,e⟫ = a}, by
    intro c x y z hx hy hz
    change ⟪c • (x - y) + z, e⟫ = a
    change ⟪x,e⟫ = a at hx
    change ⟪y,e⟫ = a at hy
    change ⟪z,e⟫ = a at hz
    simp [inner_add_left, real_inner_smul_left, inner_sub_left, hx, hy, hz]⟩
  have hn : A ≠ ⊤ := by
    intro h
    have ha : (a + 1) • e ∈ A := by rw [h]; trivial
    change ⟪(a + 1) • e,e⟫ = a at ha
    simp [real_inner_smul_left, he] at ha
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact Measure.addHaar_affineSubspace volume A hn

-- Select one width on each growing ball. Only accuracy better than 1/2
-- is needed to distinguish the two characteristic values.
private lemma separation (hi : LocallyIntegrable (characteristic s) volume)
    (ho : ∀ t, 0 < t → ∀ x y, ⟪x,e⟫ ≤ ⟪y,e⟫ → u s t y ≤ u s t x) :
    ∃ G : Set (E n), (∀ᵐ x ∂volume, x ∈ G) ∧
      ∀ x ∈ G, x ∈ s → ∀ y ∈ G, y ∉ s → ⟪x,e⟫ < ⟪y,e⟫ := by
  let K (j : ℕ) := closedBall (0 : E n) (j : ℝ)
  let B (t : ℝ) := {x | 1/2 ≤ dist (u s t x) (characteristic s x)}
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable ENNReal.top_ne_zero ℕ
  have pick (j : ℕ) : ∃ t : ℝ, 0 < t ∧ volume (B t ∩ K j) < δ j := by
    have hconv := localLp Set.univ (characteristic s) 1 isOpen_univ le_rfl
      ENNReal.one_lt_top (fun _ hc _ => memLp_one_iff_integrable.mpr
        (hi.integrableOn_isCompact hc)) (K j) (isCompact_closedBall _ _) (Set.subset_univ _)
    have hm : TendstoInMeasure (volume.restrict (K j)) (u s) (𝓝[>] 0)
        (characteristic s) := tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hconv
    have hb := tendstoInMeasure_iff_dist.mp hm (1/2) (by norm_num)
    obtain ⟨t, ht, hlt⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (hb.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr (hδ j))))).exists
    exact ⟨t, ht, by rw [← Measure.restrict_apply' measurableSet_closedBall]; exact hlt⟩
  choose t ht hB using pick
  have hfin : (∑' j, volume (B (t j) ∩ K j)) ≠ ⊤ :=
    (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => (hB j).le) hsum).ne
  let G := {x | ∀ᶠ j in atTop, x ∉ B (t j)}
  refine ⟨G, ?_, ?_⟩
  · filter_upwards [ae_eventually_notMem hfin] with x hx
    change ∀ᶠ j in atTop, x ∉ B (t j)
    filter_upwards [hx, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)]
      with j hj hneg
    exact fun h => hj ⟨h, by simpa [K, mem_closedBall] using hneg⟩
  · intro x hx hxs y hy hys
    change ∀ᶠ j in atTop, x ∉ B (t j) at hx
    change ∀ᶠ j in atTop, y ∉ B (t j) at hy
    obtain ⟨j,hx',hy'⟩ := (hx.and hy).exists
    simp [B, Real.dist_eq, characteristic, hxs, hys, abs_lt] at hx' hy'
    by_contra! h
    linarith [ho _ (ht j) y x h]

private lemma cut {G : Set (E n)} (hg : ∀ᵐ x ∂volume, x ∈ G) (he : ‖e‖ = 1)
    (a : ℝ) (hl : ∀ x ∈ G, x ∈ s → ⟪x,e⟫ ≤ a)
    (hr : ∀ x ∈ G, x ∉ s → a ≤ ⟪x,e⟫) :
    s =ᵐ[volume] {x | ⟪x,e⟫ < a} := by
  filter_upwards [hg, off_plane he a] with x hx hn
  exact propext ⟨fun h => lt_of_le_of_ne (hl x hx h) hn,
    fun h => by_contra fun h' => h.not_ge (hr x hx h')⟩

end Rigidity
open Rigidity

theorem halfSpaceRigidity : HalfSpaceRigiditySpec.rigidity := by
  intro n s e μ hs he _ hd
  have hi : LocallyIntegrable (characteristic s) volume :=
    ((locallyIntegrable_const (1 : ℝ)).indicator
      (measurableSet_toMeasurable volume s)).congr
        (indicator_ae_eq_of_ae_eq_set hs.toMeasurable_ae_eq)
  have ho := ordered hi μ hd
  obtain ⟨G, hg, hsep⟩ := separation hi ho
  refine ⟨ho, ?_, ?_⟩
  · by_cases hy : ∃ y ∈ G, y ∉ s
    · obtain ⟨y, hy, hys⟩ := hy
      right
      by_cases hx : ∃ x ∈ G, x ∈ s
      · obtain ⟨x, hx, hxs⟩ := hx
        let T : Set ℝ := (fun z => ⟪z,e⟫) '' (G ∩ s)
        have hub (z : E n) (hz : z ∈ G) (hzs : z ∉ s) : ⟪z,e⟫ ∈ upperBounds T := by
          rintro _ ⟨w, ⟨hw, hws⟩, rfl⟩
          exact (hsep w hw hws z hz hzs).le
        have hne : T.Nonempty := ⟨_, x, ⟨hx,hxs⟩, rfl⟩
        exact Or.inr ⟨sSup T, cut hg he _
          (fun z hz hzs => le_csSup ⟨_, hub y hy hys⟩ ⟨z, ⟨hz,hzs⟩, rfl⟩)
          (fun z hz hzs => csSup_le hne (hub z hz hzs))⟩
      · exact Or.inl (hg.mono fun z hz hzs => hx ⟨z,hz,hzs⟩)
    · push Not at hy
      exact Or.inl (hg.mono hy)
  · intro hb
    have bound (z : E n) : |⟪z,e⟫| ≤ ‖z‖ := by
      simpa [he] using abs_real_inner_le_norm z e
    apply cut hg he
    · intro x hx hxs
      by_contra! h
      obtain ⟨y, ⟨hy, hys⟩, hyg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
        (hb _ h).2.ne' (ae_restrict_of_ae hg)
      rw [mem_ball, dist_zero_right] at hy
      exact (hsep x hx hxs y hyg hys).not_ge
        ((le_abs_self _).trans ((bound y).trans hy.le))
    · intro y hy hys
      by_contra! h
      obtain ⟨x, ⟨hx, hxs⟩, hxg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
        (hb _ (neg_pos.mpr h)).1.ne' (ae_restrict_of_ae hg)
      rw [mem_ball, dist_zero_right] at hx
      linarith [(abs_le.mp (bound x)).1, hsep x hxg hxs y hy hys]

end A056
