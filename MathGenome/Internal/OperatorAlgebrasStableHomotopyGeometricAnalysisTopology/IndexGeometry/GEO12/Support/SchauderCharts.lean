import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SchauderCharts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.FlatSchauder

noncomputable section
open Set Filter Topology
open scoped ENNReal ContDiff
namespace IndexGeometry.GEO12.Localization
open Sobolev Parabolic.Systems Flat
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}

lemma chart_domain_nhds (h : Closed M) {a x : M} (hx : x ∈ patch E a) :
    domain E a univ ∈ 𝓝 (chart a x) := by
  have hi : M.model.IsInteriorPoint x := by
    rcases M.model.isInteriorPoint_or_isBoundaryPoint x with hi|hi
    · exact hi
    · have : x ∈ M.model.boundary M := hi
      rw [h.2] at this
      contradiction
  have ht : (chart a).target ∈ 𝓝 (chart a x) :=
    mem_interior_iff_mem_nhds.mp ((ModelWithCorners.isInteriorPoint_iff_of_mem_atlas
      (I := M.model) (n := ∞) (by simp) (chart_mem_atlas _ a) (by simpa only [chart, extChartAt_source] using hx.1)).mp hi)
  have hp : E.patch a ∈ 𝓝 ((chart a).symm (chart a x)) := by
    rw [(chart a).left_inv hx.1]
    exact (E.opened a).mem_nhds hx.2
  filter_upwards [ht, (continuousAt_extChartAt_symm' hx.1).preimage_mem_nhds hp] with y hy hpy
  exact ⟨_, ⟨⟨(chart a).map_target hy,hpy⟩, trivial⟩, (chart a).right_inv hy⟩

theorem exists_schauderCover : coverExists := by
  classical
  intro M K inst E G
  let : CompactSpace M := G.closed.1
  let A := G.atlas
  have pick (x : M) : ∃ j, 0 < A.cut j x := by
    by_contra! hn
    have h := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hn i)
    rw [A.unity x trivial] at h
    exact one_pos.not_ge h
  choose j hj using pick
  let a := fun x => A.center (j x)
  let c := fun x => chart (a x) x
  let l := fun x => A.cut (j x) x / 2
  have hx (x : M) : x ∈ patch E (a x) :=
    A.subordinate _ (subset_tsupport _ (hj x).ne')
  have rad (x : M) : ∃ R : ℝ, 0 < R ∧ Metric.closedBall (c x) R ⊆
      domain E (a x) univ ∩ {y | l x < A.cut (j x) ((chart (a x)).symm y)} := by
    apply Metric.nhds_basis_closedBall.mem_iff.mp
    apply inter_mem (chart_domain_nhds G.closed (hx x))
    have hc : Continuous (A.cut (j x)) :=
      continuousOn_univ.mp (A.smooth _).continuousOn
    apply (hc.continuousAt.comp (continuousAt_extChartAt_symm' (hx x).1)).preimage_mem_nhds
      (Ioi_mem_nhds _)
    change l x < A.cut (j x) ((chart (a x)).symm (chart (a x) x))
    rw [(chart (a x)).left_inv (hx x).1]
    exact half_lt_self (hj x)
  choose R hR hsub using rad
  let U := fun x => patch E (a x) ∩ chart (a x) ⁻¹' Metric.ball (c x) (R x / 2)
  have hU (x : M) : U x ∈ 𝓝 x :=
    inter_mem (inter_mem (extChartAt_source_mem_nhds' (hx x).1)
      ((E.opened _).mem_nhds (hx x).2))
      ((continuousAt_extChartAt' (hx x).1).preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos (hR x))))
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover U hU
  let e := (Fintype.equivFin s).symm
  let z := fun i => (e i).val
  refine ⟨⟨_, fun i => j (z i), fun i => c (z i), fun i => R (z i) / 2,
    fun i => R (z i), fun i => l (z i), fun i => half_pos (hR _),
    fun i => half_lt_self (hR _), fun i => half_pos (hj _),
    fun i _ hy => (hsub _ hy).1, fun i _ hy => (hsub _ hy).2.le, ?_⟩⟩
  intro x
  have h : x ∈ ⋃ y ∈ s, U y := by rw [hs]; trivial
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp h
  obtain ⟨i, hi⟩ := e.surjective ⟨y,hy⟩
  refine ⟨i, ?_⟩
  change x ∈ U (z i)
  simpa [z, hi] using hxy

variable {G : Background E}

lemma SchauderCover.inverse_bound (P : SchauderCover G) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, (P.lower j)⁻¹ ≤ C := by
  classical
  refine ⟨1 + ∑ i, (P.lower i)⁻¹, add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ => (inv_pos.mpr (P.lower_pos i)).le), fun j => ?_⟩
  exact le_trans (Finset.single_le_sum (f := fun i => (P.lower i)⁻¹)
    (fun i _ => (inv_pos.mpr (P.lower_pos i)).le) (Finset.mem_univ j))
    (le_add_of_nonneg_left zero_le_one)

lemma SchauderCover.raw_bound (P : SchauderCover G) (v : Path E) (j : Fin P.count)
    (i : Fin E.rank) (p : X M × ℝ) (hp : p.1 ∈ Metric.closedBall (P.center j) (P.R j)) :
    ‖rawComponents P v j i p‖ ≤ (P.lower j)⁻¹ *
      ‖component G.atlas (v p.2) (P.index j) i p.1‖ := by
  rw [← div_eq_inv_mul, le_div_iff₀ (P.lower_pos j), mul_comm]
  unfold component
  dsimp only
  rw [norm_mul, RCLike.norm_ofReal]
  exact mul_le_mul_of_nonneg_right ((P.cutoff j _ hp).trans (le_abs_self _)) (norm_nonneg _)

theorem chart_sup : chartSup := by
  intro M K inst E G P
  obtain ⟨C,hC,h⟩ := P.inverse_bound
  refine ⟨C,hC,?_⟩
  intro I v j i
  apply iSup_le
  intro p
  apply iSup_le
  intro hp
  have hx := Metric.ball_subset_closedBall hp.1
  refine le_trans (ENNReal.ofReal_le_ofReal (P.raw_bound v j i p hx)) ?_
  rw [ENNReal.ofReal_mul (inv_pos.mpr (P.lower_pos j)).le]
  apply mul_le_mul' (ENNReal.ofReal_le_ofReal (h j))
  unfold uniformCost
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (P.index j)))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))
  exact le_iSup₂_of_le p (show p ∈ domain E (G.atlas.center (P.index j)) univ ×ˢ I from
    ⟨P.inside j hx,hp.2⟩) le_rfl

namespace Charts
variable {D : Set (X M)} {I : Set ℝ} {α H : ℝ} {f : Fn M K}

lemma norm_zero_eq :
    localNorm (M := M) D I 0 α f =
      supCost (M := M) (D ×ˢ I) f + seminorm (M := M) (D ×ˢ I) α f := by
  simp [localNorm]
  unfold supCost seminorm mixed
  simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]

lemma regular_zero_iff :
    Regular (M := M) D I 0 f ↔ ContinuousOn f (D ×ˢ I) := by
  constructor
  · intro h
    have hc := (h 0 (by simp)).2.2 0 (by simp)
    unfold mixed at hc
    simp only [iteratedFDerivWithin_zero_eq_comp,Function.comp_apply] at hc
    have h1 := (continuousMultilinearCurryFin0 ℝ (X M) _).continuous.comp_continuousOn hc
    have h2 := (continuousMultilinearCurryFin0 ℝ ℝ _).continuous.comp_continuousOn h1
    simpa [Function.comp_def] using h2
  intro h s hs
  obtain rfl : s = 0 := by omega
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.cast_zero, contDiffOn_zero,
    iteratedFDerivWithin_zero_eq_comp]
  refine ⟨fun x hx => h.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun t ht => ⟨hx,ht⟩),fun t ht => ?_,?_⟩
  · exact (continuousMultilinearCurryFin0 ℝ ℝ K).symm.continuous.comp_continuousOn
      (h.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx,ht⟩))
  intro r hr
  obtain rfl : r = 0 := by omega
  unfold mixed
  simp only [iteratedFDerivWithin_zero_eq_comp,Function.comp_apply]
  exact (continuousMultilinearCurryFin0 ℝ (X M) _).symm.continuous.comp_continuousOn
    ((continuousMultilinearCurryFin0 ℝ ℝ _).symm.continuous.comp_continuousOn h)

def weight (P : SchauderCover G) (j : Fin P.count) (y : X M) : K :=
  (G.atlas.cut (P.index j) ((chart (G.atlas.center (P.index j))).symm y) : K)⁻¹

lemma weight_smooth (P : SchauderCover G) (j : Fin P.count) :
    ContDiffOn ℝ ∞ (weight P j) (Metric.closedBall (P.center j) (P.R j)) := by
  let a := G.atlas.center (P.index j)
  have ht : Metric.closedBall (P.center j) (P.R j) ⊆ (chart a).target := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := P.inside j hy
    exact (chart a).map_source hx.1.1
  have hc := ((G.atlas.smooth (P.index j)).comp
    (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a) (mapsTo_univ _ _)).contDiffOn
  apply (RCLike.ofRealCLM (K := K)).contDiff.comp_contDiffOn (hc.mono ht) |>.inv
  intro y hy
  exact RCLike.ofReal_ne_zero.mpr ((P.lower_pos j).trans_le (P.cutoff j y hy)).ne'

lemma weight_eq (P : SchauderCover G) (j : Fin P.count) (v : Path E) (i : Fin E.rank)
    (p : X M × ℝ) (hp : p.1 ∈ Metric.closedBall (P.center j) (P.R j)) :
    rawComponents P v j i p = weight P j p.1 * component G.atlas (v p.2) (P.index j) i p.1 := by
  unfold weight component rawComponents
  dsimp only
  exact (inv_mul_cancel_left₀ (RCLike.ofReal_ne_zero.mpr
    ((P.lower_pos j).trans_le (P.cutoff j _ hp)).ne') _).symm

lemma zero_mul {U : Set (X M)} {g : Fn M K} {w : X M → K} {B : ℝ}
    (hα : 0 < α) (ha : α < 1) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hs : U ⊆ D) (hw : ContinuousOn w U)
    (hb : ∀ x ∈ U, ‖w x‖ ≤ B)
    (hl : ∀ x ∈ U, ∀ y ∈ U, ‖w x - w y‖ ≤ B * dist x y)
    (he : ∀ p ∈ U ×ˢ I, g p = w p.1 * f p)
    (hf : controlled (M := M) D I 0 α H f) :
    controlled (M := M) U I 0 α (4 * B * H) g := by
  have sub : U ×ˢ I ⊆ D ×ˢ I := Set.prod_mono hs Subset.rfl
  constructor
  · rw [regular_zero_iff]
    exact ((hw.comp continuous_fst.continuousOn (fun _ h => h.1)).mul
      ((regular_zero_iff.mp hf.1).mono sub)).congr he
  have hn := hf.2
  rw [norm_zero_eq] at hn
  have hsup (p) (hp : p ∈ U ×ˢ I) : ‖f p‖ ≤ H := by
    apply (ENNReal.ofReal_le_ofReal_iff hH).mp
    exact (le_iSup₂_of_le p (sub hp) le_rfl).trans (le_self_add.trans hn)
  have hgs (p) (hp : p ∈ U ×ˢ I) : ‖g p‖ ≤ B * H := by
    rw [he p hp,norm_mul]
    exact mul_le_mul (hb _ hp.1) (hsup p hp) (norm_nonneg _) hB
  rw [norm_zero_eq, show 4 * B * H = B * H + 3 * B * H by ring,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (iSup_le fun p => iSup_le fun hp =>
    ENNReal.ofReal_le_ofReal (hgs p hp)) ?_
  refine iSup_le fun p => iSup_le fun hp => iSup_le fun q => iSup_le fun hq =>
    iSup_le fun hne => ENNReal.ofReal_le_ofReal ?_
  let d := distance (M := M) p q
  have hd : 0 < d := by
    unfold d distance
    by_cases e : p.1 = q.1
    · exact add_pos_of_nonneg_of_pos dist_nonneg (Real.sqrt_pos.mpr (abs_pos.mpr
        (sub_ne_zero.mpr (fun u => hne (Prod.ext e u)))))
    exact add_pos_of_pos_of_nonneg (dist_pos.mpr e) (Real.sqrt_nonneg _)
  have hdα := Real.rpow_pos_of_pos hd α
  apply (div_le_iff₀ hdα).mpr
  by_cases hd1 : d ≤ 1
  · have hdiff : ‖f p - f q‖ ≤ H * d ^ α := by
      apply (div_le_iff₀ hdα).mp
      apply (ENNReal.ofReal_le_ofReal_iff hH).mp
      exact (le_iSup₂_of_le p (sub hp) (le_iSup₂_of_le q (sub hq)
        (le_iSup (fun _ : p ≠ q => ENNReal.ofReal (‖f p - f q‖ / d ^ α)) hne))).trans (le_add_self.trans hn)
    have hx : dist p.1 q.1 ≤ d ^ α :=
      calc
        _ ≤ d := le_add_of_nonneg_right (Real.sqrt_nonneg _)
        _ = d ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hd hd1 ha.le
    rw [he p hp,he q hq, show w p.1 * f p - w q.1 * f q =
      w p.1 * (f p - f q) + (w p.1 - w q.1) * f q by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul (hb _ hp.1) hdiff (norm_nonneg _) hB)
      (mul_le_mul ((hl _ hp.1 _ hq.1).trans (mul_le_mul_of_nonneg_left hx hB))
        (hsup q hq) (norm_nonneg _) (by positivity))).trans ?_
    linarith [show 0 ≤ B * H * d ^ α by positivity]
  · have h1 := Real.one_le_rpow (le_of_not_ge hd1) hα.le
    refine (norm_sub_le _ _).trans ((add_le_add (hgs p hp) (hgs q hq)).trans ?_)
    exact le_trans (by linarith [mul_nonneg hB hH] : B*H+B*H ≤ 3*B*H)
      (le_mul_of_one_le_right (by positivity) h1)

lemma weight_bounds (P : SchauderCover G) :
    ∃ B : ℝ, 0 < B ∧ ∀ j, let U := Metric.ball (P.center j) (P.R j)
      (∀ x ∈ U, ‖weight P j x‖ ≤ B) ∧
      (∀ x ∈ U, ∀ y ∈ U, ‖weight P j x - weight P j y‖ ≤ B * dist x y) := by
  classical
  have aux (j : Fin P.count) : ∃ b : ℝ, 0 ≤ b ∧
      (∀ x ∈ Metric.ball (P.center j) (P.R j), ‖weight P j x‖ ≤ b) ∧
      (∀ x ∈ Metric.ball (P.center j) (P.R j), ∀ y ∈ Metric.ball (P.center j) (P.R j),
        ‖weight P j x - weight P j y‖ ≤ b * dist x y) := by
    have hc := isCompact_closedBall (P.center j) (P.R j)
    obtain ⟨b,hb⟩ := hc.exists_bound_of_continuousOn (weight_smooth P j).continuousOn
    obtain ⟨L,hL⟩ := (weight_smooth P j).exists_lipschitzOnWith (by simp)
      (convex_closedBall _ _) hc
    refine ⟨max b L, le_max_of_le_right L.coe_nonneg, fun x hx =>
      (hb _ (Metric.ball_subset_closedBall hx)).trans (le_max_left _ _), ?_⟩
    intro x hx y hy
    rw [← dist_eq_norm]
    exact (hL.dist_le_mul _ (Metric.ball_subset_closedBall hx) _
      (Metric.ball_subset_closedBall hy)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  choose b hb h using aux
  refine ⟨1 + ∑ j, b j, add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => hb i), fun j => ?_⟩
  have hj : b j ≤ 1 + ∑ i, b i :=
    (Finset.single_le_sum (f := b) (fun i _ => hb i) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  exact ⟨fun x hx => ((h j).1 x hx).trans hj, fun x hx y hy =>
    ((h j).2 x hx y hy).trans (mul_le_mul_of_nonneg_right hj dist_nonneg)⟩

lemma component_control {k : ℕ} {v : Path E} (hv : v ∈ Holder G.atlas I k α)
    (hn : holderNorm G.atlas I k α v ≤ ENNReal.ofReal H)
    (j : Fin G.atlas.count) (i : Fin E.rank) :
    controlled (M := M) (domain E (G.atlas.center j) univ) I k α H
      (fun p => component G.atlas (v p.2) j i p.1) := by
  refine ⟨hv.2.2.2.2 j i, le_trans ?_ hn⟩
  unfold Parabolic.Systems.holderNorm
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))
  exact le_rfl

theorem chart_control_zero (P : SchauderCover G) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Set ℝ) (α : ℝ) (v : Path E), v ∈ Holder G.atlas I 0 α →
      ∀ H : ℝ, 0 ≤ H → holderNorm G.atlas I 0 α v ≤ ENNReal.ofReal H →
      ∀ j i, controlled (M := M) (Metric.ball (P.center j) (P.R j)) I 0 α (C * H)
        (rawComponents P v j i) := by
  obtain ⟨B,hB,h⟩ := weight_bounds P
  refine ⟨4 * B, by positivity, ?_⟩
  intro I α v hv H hH hn j i
  exact zero_mul hv.2.1 hv.2.2.1 hB.le hH (Metric.ball_subset_closedBall.trans (P.inside j))
    ((weight_smooth P j).continuousOn.mono Metric.ball_subset_closedBall)
    (h j).1 (h j).2 (fun p hp => weight_eq P j v i p (Metric.ball_subset_closedBall hp.1))
    (component_control (G := G) hv hn (P.index j) i)

lemma domain_target {a : M} {y : X M} (hy : y ∈ domain E a univ) :
    y ∈ (chart a).target ∧ (chart a).symm y ∈ patch E a := by
  obtain ⟨x,hx,rfl⟩ := hy
  rw [(chart a).left_inv hx.1.1]
  exact ⟨(chart a).map_source hx.1.1,hx.1⟩

lemma domain_open (h : Closed M) (a : M) : IsOpen (domain E a univ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact chart_domain_nhds h hx.1

lemma core_compact (G : Background E) (j : Fin G.atlas.count) :
    IsCompact (core G.atlas j) := by
  let : CompactSpace M := G.closed.1
  exact (isClosed_tsupport _).isCompact.image_of_continuousOn
    ((continuousOn_extChartAt _).mono (fun _ hx => (G.atlas.subordinate j hx).1))

lemma component_off_core (G : Background E) (j : Fin G.atlas.count)
    {y : X M} (hy : y ∈ domain E (G.atlas.center j) univ) (hn : y ∉ core G.atlas j)
    (v : Field E) (i : Fin E.rank) : component G.atlas v j i y = 0 := by
  have h : G.atlas.cut j ((chart (G.atlas.center j)).symm y) = 0 := by
    by_contra ne
    exact hn ⟨_, subset_tsupport _ ne, (chart _).right_inv (domain_target hy).1⟩
  simp only [component,h,RCLike.ofReal_zero,MulZeroClass.zero_mul]

lemma outer_core (P : SchauderCover G) (j : Fin P.count) :
    Metric.closedBall (P.center j) (P.R j) ⊆ core G.atlas (P.index j) := by
  intro y hy
  exact ⟨_, subset_tsupport _ ((P.lower_pos j).trans_le (P.cutoff j y hy)).ne',
    (chart _).right_inv (domain_target (P.inside j hy)).1⟩

def changeChart (P : SchauderCover G) (u : Fin G.atlas.count) (j : Fin P.count)
    (y : X M) : X M :=
  chart (G.atlas.center (P.index j)) ((chart (G.atlas.center u)).symm y)

def overlap (P : SchauderCover G) (u : Fin G.atlas.count) (j : Fin P.count) :=
  domain E (G.atlas.center u) univ ∩
    ((chart (G.atlas.center u)).symm ⁻¹' patch E (G.atlas.center (P.index j)) ∩
    changeChart P u j ⁻¹' Metric.ball (P.center j) (P.r j))

lemma overlap_open (P : SchauderCover G) (u : Fin G.atlas.count) (j : Fin P.count) :
    IsOpen (overlap P u j) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hc := (continuousOn_extChartAt_symm (I := M.model) (G.atlas.center u)).mono
    (fun y (h : y ∈ domain E (G.atlas.center u) univ) => (domain_target h).1)
  have hd := (domain_open G.closed _).mem_nhds hy.1
  have hi := hc.continuousAt hd
  have hx : (chart (G.atlas.center u)).symm y ∈ patch E (G.atlas.center (P.index j)) := hy.2.1
  exact inter_mem hd (inter_mem (hi.preimage_mem_nhds
    (inter_mem (extChartAt_source_mem_nhds' hx.1) ((E.opened _).mem_nhds hx.2)))
    (((continuousAt_extChartAt' hx.1).comp hi).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds hy.2.2)))

lemma overlap_number (P : SchauderCover G) (u : Fin G.atlas.count) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ core G.atlas u, ∃ j, Metric.ball y δ ⊆ overlap P u j := by
  apply lebesgue_number_lemma_of_metric (core_compact G u) (overlap_open P u)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨j,hj,hc⟩ := P.covers x
  refine mem_iUnion.mpr ⟨j, ⟨⟨x,⟨G.atlas.subordinate u hx,trivial⟩,rfl⟩,?_⟩⟩
  simp only [mem_inter_iff,mem_preimage,changeChart,
    (chart (G.atlas.center u)).left_inv (G.atlas.subordinate u hx).1]
  exact ⟨hj,hc⟩

def factor (P : SchauderCover G) (u : Fin G.atlas.count) (j : Fin P.count)
    (i k : Fin E.rank) (y : X M) : K :=
  let x := (chart (G.atlas.center u)).symm y
  (G.atlas.cut u x : K) * E.coord (G.atlas.center u) x
    ((E.coord (G.atlas.center (P.index j)) x).symm (Pi.single k 1)) i

lemma transition_smooth (P : SchauderCover G) (u : Fin G.atlas.count) (j : Fin P.count) :
    ContDiffOn ℝ ∞ (changeChart P u j) (overlap P u j) ∧
    ∀ i k, ContDiffOn ℝ ∞ (factor P u j i k) (overlap P u j) := by
  let a := G.atlas.center u
  let b := G.atlas.center (P.index j)
  have hs := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).mono
    (fun y (hy : y ∈ overlap P u j) => (domain_target hy.1).1)
  constructor
  · have hb : ContMDiffOn M.model (modelWithCornersSelf ℝ (X M)) ∞ (chart b)
        (chart b).source := by
      rw [show (chart b).source = _ from extChartAt_source (I := M.model) b]
      exact contMDiffOn_extChartAt
    exact (hb.comp hs (fun _ hy => hy.2.1.1)).contDiffOn
  intro i k
  have ht := ((E.transition a b (Pi.single k 1) i).comp hs
    (fun _ hy => ⟨(domain_target hy.1).2.2,hy.2.1.2⟩)).contDiffOn
  have hw := ((G.atlas.smooth u).comp hs (mapsTo_univ _ _)).contDiffOn
  exact ((RCLike.ofRealCLM (K := K)).contDiff.comp_contDiffOn hw).mul ht

lemma frame_expansion (a b x : M) (z : E.fiber x) (i : Fin E.rank) :
    E.coord a x z i = ∑ k, E.coord a x ((E.coord b x).symm (Pi.single k 1)) i *
      E.coord b x z k := by
  have h : z = ∑ k, (E.coord b x z k) • (E.coord b x).symm (Pi.single k 1) := by
    apply (E.coord b x).injective
    rw [map_sum]
    simp only [map_smul,LinearEquiv.apply_symm_apply]
    conv_lhs => rw [← LinearMap.sum_single_apply (fun _ : Fin E.rank => K) (E.coord b x z)]
    apply Finset.sum_congr rfl
    intro k _
    ext l
    by_cases hl : l = k <;> simp [hl]
  conv_lhs => rw [h,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

lemma transition_formula (P : SchauderCover G) (u : Fin G.atlas.count) (j : Fin P.count)
    {y : X M} (hy : y ∈ overlap P u j) (v : Path E) (t : ℝ) (i : Fin E.rank) :
    component G.atlas (v t) u i y =
      ∑ k, factor P u j i k y * rawComponents P v j k (changeChart P u j y,t) := by
  let a := G.atlas.center u
  let b := G.atlas.center (P.index j)
  let x := (chart a).symm y
  have h : (chart b).symm (chart b x) = x := (chart b).left_inv hy.2.1.1
  unfold component factor rawComponents changeChart
  dsimp only
  rw [frame_expansion (E := E) a b x (v t x) i, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc]
  simp only [a,b,x] at h
  rw [h]

lemma deriv_zero {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (r : ℕ) (U : Set V) (x : V) :
    iteratedFDerivWithin ℝ r (fun _ : V => (0 : W)) U x = 0 := by
  cases r with
  | zero => simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply, map_zero]
  | succ n => rw [iteratedFDerivWithin_succ_const]; rfl

lemma mixed_off_core (G : Background E) (j : Fin G.atlas.count)
    {y : X M} (hy : y ∈ domain E (G.atlas.center j) univ) (hn : y ∉ core G.atlas j)
    (v : Path E) (i : Fin E.rank) (r s : ℕ) (t : ℝ) :
    mixed (M := M) (domain E (G.atlas.center j) univ) I r s
      (fun p => component G.atlas (v p.2) j i p.1) (y,t) = 0 := by
  let D := domain E (G.atlas.center j) univ
  have he : (fun x => iteratedFDerivWithin ℝ s (fun u => component G.atlas (v u) j i x) I t)
      =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(domain_open G.closed _).mem_nhds hy,
      (core_compact G j).isClosed.isOpen_compl.mem_nhds hn] with x hx hnx
    rw [show (fun u => component G.atlas (v u) j i x) = fun _ => 0 from
      funext (fun u => component_off_core G j hx hnx (v u) i)]
    exact deriv_zero _ _ _
  exact ((he.filter_mono (nhdsWithin_le_nhds (s := D))).iteratedFDerivWithin_eq
    (𝕜 := ℝ) he.eq_of_nhds r).trans (deriv_zero _ _ _)

/-- Near pairs are tested from whichever endpoint lies in the support. For
separated pairs only the supremum and the fixed separation are needed. -/
lemma glue_diff {V : Type} [NormedAddCommGroup V] {L : Set (X M)} {g : Fn M V}
    {δ : ℝ} (hd : 0 < δ) (ha : 0 < α) (hH : 0 ≤ H)
    (hz : ∀ p ∈ D ×ˢ I, p.1 ∉ L → g p = 0)
    (hb : ∀ p ∈ D ×ˢ I, ‖g p‖ ≤ H)
    (hl : ∀ p ∈ D ×ˢ I, p.1 ∈ L → ∀ q ∈ D ×ˢ I, dist q.1 p.1 < δ →
      ‖g p - g q‖ ≤ H * distance (M := M) p q ^ α)
    (p) (hp : p ∈ D ×ˢ I) (q) (hq : q ∈ D ×ˢ I) :
    ‖g p - g q‖ ≤ ((1 + 2 / δ ^ α) * H) * distance (M := M) p q ^ α := by
  let d := distance (M := M) p q
  have hd0 : 0 ≤ d := add_nonneg dist_nonneg (Real.sqrt_nonneg _)
  have hpow := Real.rpow_pos_of_pos hd α
  have hc : H ≤ (1 + 2 / δ ^ α) * H := le_mul_of_one_le_left hH
    (le_add_of_nonneg_right (by positivity))
  by_cases hs : dist q.1 p.1 < δ
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hd0 α))
    by_cases h : p.1 ∈ L
    · exact hl p hp h q hq hs
    by_cases k : q.1 ∈ L
    · rw [norm_sub_rev,show distance (M := M) p q = distance (M := M) q p by
        unfold distance
        rw [dist_comm,abs_sub_comm]]
      exact hl q hq k p hp (by rwa [dist_comm])
    rw [hz p hp h,hz q hq k,sub_self,norm_zero]
    exact mul_nonneg hH (Real.rpow_nonneg hd0 _)
  have he : δ ≤ d := le_trans (le_of_not_gt hs)
    (by unfold d distance; rw [dist_comm]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _))
  refine (norm_sub_le _ _).trans ((add_le_add (hb p hp) (hb q hq)).trans ?_)
  calc
    H + H = (2 / δ ^ α * H) * δ ^ α := by field_simp; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hH)
      (Real.rpow_le_rpow hd.le he ha.le) hpow.le (by positivity)

def temporal {V : Type} [NormedAddCommGroup V] (D : Set (X M)) (I : Set ℝ) (α : ℝ)
    (g : Fn M V) :=
  ⨆ x ∈ D, ⨆ t ∈ I, ⨆ u ∈ I, ⨆ _ : t ≠ u,
    ENNReal.ofReal (‖g (x,t) - g (x,u)‖ / |t-u| ^ ((1+α)/2))

def jetCost (D : Set (X M)) (I : Set ℝ) (α : ℝ) (f : Fn M K) (r s : ℕ) :=
  let g := mixed (M := M) D I r s f
  supCost (M := M) (D ×ˢ I) g +
    (if r + 2*s = 2 then seminorm (M := M) (D ×ˢ I) α g else 0) +
    (if r + 2*s + 1 = 2 then temporal (M := M) D I α g else 0)

lemma jet_le {r s : ℕ} (h : r + 2*s ≤ 2) :
    jetCost (M := M) D I α f r s ≤ localNorm (M := M) D I 2 α f := by
  unfold localNorm
  dsimp only
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
    (Finset.mem_range.mpr (show s < 2 / 2 + 1 by omega)))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
    (Finset.mem_range.mpr (show r < 2 - 2*s + 1 by omega)))
  exact le_rfl

lemma jet_eq {U : Set (X M)} (hD : IsOpen D) (hU : IsOpen U)
    {p : X M × ℝ} (hp : p.1 ∈ D) (hq : p.1 ∈ U) (r s : ℕ) :
    mixed (M := M) D I r s f p = mixed (M := M) U I r s f p := by
  unfold mixed
  rw [iteratedFDerivWithin_of_isOpen _ hD hp,iteratedFDerivWithin_of_isOpen _ hU hq]

lemma par_pos {p q : X M × ℝ} (h : p ≠ q) : 0 < distance (M := M) p q := by
  by_cases e : p.1 = q.1
  · exact add_pos_of_nonneg_of_pos dist_nonneg (Real.sqrt_pos.mpr (abs_pos.mpr
      (sub_ne_zero.mpr (fun u => h (Prod.ext e u)))))
  exact add_pos_of_pos_of_nonneg (dist_pos.mpr e) (Real.sqrt_nonneg _)

lemma glue_jet {L : Set (X M)} {δ : ℝ} (hd : 0 < δ) (ha : 0 < α) (hH : 0 ≤ H)
    (hD : IsOpen D) (r s : ℕ) (hrs : r + 2*s ≤ 2)
    (hz : ∀ p ∈ D ×ˢ I, p.1 ∉ L → mixed (M := M) D I r s f p = 0)
    (hl : ∀ x ∈ L, localNorm (M := M) (Metric.ball x δ) I 2 α f ≤ ENNReal.ofReal H) :
    jetCost (M := M) D I α f r s ≤ ENNReal.ofReal ((3 + 2 / δ ^ α) * H) := by
  let g := mixed (M := M) D I r s f
  have hloc (x) (hx : x ∈ L) := (jet_le hrs).trans (hl x hx)
  have hb (p) (hp : p ∈ D ×ˢ I) : ‖g p‖ ≤ H := by
    by_cases hx : p.1 ∈ L
    · have hy := Metric.mem_ball_self (x := p.1) hd
      unfold g
      rw [jet_eq (p := p) hD Metric.isOpen_ball hp.1 hy]
      apply (ENNReal.ofReal_le_ofReal_iff hH).mp
      refine le_trans ?_ (hloc p.1 hx)
      unfold jetCost
      refine le_trans ?_ (le_self_add.trans le_self_add)
      exact le_iSup₂_of_le p (show p ∈ Metric.ball p.1 δ ×ˢ I from ⟨hy,hp.2⟩) le_rfl
    simpa only [g,hz p hp hx,norm_zero] using hH
  rw [show (3 + 2 / δ ^ α) * H = H + (1 + 2 / δ ^ α)*H + H by ring,
    ENNReal.ofReal_add (by positivity) hH, ENNReal.ofReal_add hH (by positivity)]
  unfold jetCost
  dsimp only
  refine add_le_add (add_le_add (iSup_le fun p => iSup_le fun hp =>
    ENNReal.ofReal_le_ofReal (hb p hp)) ?_) ?_
  · split
    next h =>
      have hnear (p) (hp : p ∈ D ×ˢ I) (hx : p.1 ∈ L) (q) (hq : q ∈ D ×ˢ I)
          (hdq : dist q.1 p.1 < δ) : ‖g p - g q‖ ≤ H * distance (M := M) p q ^ α := by
        by_cases e : p = q
        · subst q
          rw [sub_self,norm_zero]
          exact mul_nonneg hH (Real.rpow_nonneg (add_nonneg dist_nonneg (Real.sqrt_nonneg _)) _)
        have hcost := hloc p.1 hx
        simp only [jetCost,h,ite_true] at hcost
        have hq' : q ∈ Metric.ball p.1 δ ×ˢ I := ⟨hdq,hq.2⟩
        have hp' : p ∈ Metric.ball p.1 δ ×ˢ I := ⟨Metric.mem_ball_self hd,hp.2⟩
        unfold g
        rw [jet_eq (p := p) hD Metric.isOpen_ball hp.1 hp'.1,
          jet_eq (p := q) hD Metric.isOpen_ball hq.1 hq'.1]
        apply (div_le_iff₀ (Real.rpow_pos_of_pos (par_pos e) _)).mp
        apply (ENNReal.ofReal_le_ofReal_iff hH).mp
        refine le_trans ?_ ((le_add_self.trans le_self_add).trans hcost)
        refine le_iSup₂_of_le p hp' (le_iSup₂_of_le q hq' ?_)
        exact le_iSup_of_le e le_rfl
      exact iSup_le fun p => iSup_le fun hp => iSup_le fun q => iSup_le fun hq =>
        iSup_le fun hne => ENNReal.ofReal_le_ofReal
          ((div_le_iff₀ (Real.rpow_pos_of_pos (par_pos hne) _)).mpr
            (glue_diff hd ha hH hz hb hnear p hp q hq))
    exact zero_le
  split
  next h =>
    refine iSup_le fun x => iSup_le fun hx => iSup_le fun t => iSup_le fun ht =>
      iSup_le fun u => iSup_le fun hu => iSup_le fun hne => ?_
    by_cases hx' : x ∈ L
    · have hcost := hloc x hx'
      simp only [jetCost,h,ite_true] at hcost
      have hy := Metric.mem_ball_self (x := x) hd
      rw [jet_eq (p := (x,t)) hD Metric.isOpen_ball hx hy,
        jet_eq (p := (x,u)) hD Metric.isOpen_ball hx hy]
      refine le_trans ?_ (le_add_self.trans hcost)
      unfold temporal
      refine le_iSup₂_of_le x hy (le_iSup₂_of_le t ht (le_iSup₂_of_le u hu ?_))
      exact le_iSup_of_le hne le_rfl
    rw [hz (x,t) ⟨hx,ht⟩ hx',hz (x,u) ⟨hx,hu⟩ hx']
    simp
  exact zero_le

lemma glue_component (G : Background E) (j : Fin G.atlas.count) (i : Fin E.rank)
    (v : Path E) {δ : ℝ} (hd : 0 < δ) (ha : 0 < α) (hH : 0 ≤ H)
    (hl : ∀ x ∈ core G.atlas j, localNorm (M := M) (Metric.ball x δ) I 2 α
      (fun p => component G.atlas (v p.2) j i p.1) ≤ ENNReal.ofReal H) :
    localNorm (M := M) (domain E (G.atlas.center j) univ) I 2 α
      (fun p => component G.atlas (v p.2) j i p.1) ≤
      ENNReal.ofReal (4 * (3 + 2 / δ ^ α) * H) := by
  let D := domain E (G.atlas.center j) univ
  let g : Fn M K := fun p => component G.atlas (v p.2) j i p.1
  let B := (3 + 2 / δ ^ α) * H
  have h (r s : ℕ) (hrs : r + 2*s ≤ 2) :
      jetCost (M := M) D I α g r s ≤ ENNReal.ofReal B :=
    glue_jet hd ha hH (domain_open G.closed _) r s hrs
      (fun p hp hn => mixed_off_core G j hp.1 hn v i r s p.2) hl
  have he : localNorm (M := M) D I 2 α g =
      jetCost (M := M) D I α g 0 0 + jetCost (M := M) D I α g 1 0 +
      jetCost (M := M) D I α g 2 0 + jetCost (M := M) D I α g 0 1 := by
    norm_num [localNorm,jetCost,temporal,Finset.sum_range_succ]
  change localNorm (M := M) D I 2 α g ≤ _
  rw [he]
  refine (add_le_add (add_le_add (add_le_add (h 0 0 (by decide)) (h 1 0 (by decide)))
    (h 2 0 (by decide))) (h 0 1 (by decide))).trans ?_
  have hB : 0 ≤ B := by unfold B; positivity
  rw [show 4 * (3 + 2 / δ ^ α) * H = B + B + B + B by unfold B; ring,
    ENNReal.ofReal_add (by positivity) hB, ENNReal.ofReal_add (by positivity) hB,
    ENNReal.ofReal_add hB hB]

/-- The local calculus estimate needed for both directions. The input region may
be nonconvex. All spatial comparisons can follow the image of a line segment. -/
def pullbackEstimate (M : Manifold) (K : Type) [RCLike K] (α T : ℝ) : Prop :=
  ∀ (m : ℕ) (D : Set (X M)), IsOpen D →
  ∀ (z : X M) (R : ℝ), 0 < R →
  ∀ (φ : X M → X M) (w : Fin m → X M → K),
  MapsTo φ (Metric.closedBall z R) D →
  ContDiffOn ℝ ∞ φ (Metric.closedBall z R) →
  (∀ i, ContDiffOn ℝ ∞ (w i) (Metric.closedBall z R)) →
  ∃ C : ℝ, 0 < C ∧ ∀ (y : X M) (r : ℝ), 0 < r →
  Metric.ball y r ⊆ Metric.ball z R →
  ∀ a b : ℝ, a < b → b - a ≤ T →
  ∀ H : ℝ, 0 ≤ H → ∀ f : Unknown M K m,
  (∀ i, controlled (M := M) D (Icc a b) 2 α H (f i)) →
  ∀ g : Fn M K, (∀ p ∈ Metric.ball y r ×ˢ Icc a b,
    g p = ∑ i, w i p.1 * f i (φ p.1,p.2)) →
  controlled (M := M) (Metric.ball y r) (Icc a b) 2 α (C * H) g

lemma uniform_finite {ι : Type} [Fintype ι] {Q : ι → ℝ → Prop}
    (h : ∀ i, ∃ c, 0 < c ∧ Q i c) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ∃ c, c ≤ C ∧ Q i c := by
  classical
  choose c hc hq using h
  refine ⟨1 + ∑ i, c i, add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ => (hc i).le), fun i => ⟨c i,?_,hq i⟩⟩
  exact (Finset.single_le_sum (f := c) (fun j _ => (hc j).le) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

lemma increase {k : ℕ} {B C : ℝ} (h : controlled (M := M) D I k α (B*H) f)
    (hBC : B ≤ C) (hH : 0 ≤ H) : controlled (M := M) D I k α (C*H) f :=
  ⟨h.1,h.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hBC hH))⟩

theorem control_of_pullback
    (h : ∀ (N : Manifold) (V : Type) [RCLike V] (α T : ℝ),
      0 < α → α < 1 → 0 < T → pullbackEstimate N V α T) : chartControl := by
  intro M K inst E G P α T ha ha' hT
  have aux (j : Fin P.count) := h M K α T ha ha' hT 1
    (domain E (G.atlas.center (P.index j)) univ) (domain_open G.closed _)
    (P.center j) (P.R j) ((P.pos j).trans (P.margin j)) id (fun _ => weight P j)
    (P.inside j) contDiffOn_id (fun _ => weight_smooth P j)
  obtain ⟨C,hC,hc⟩ := uniform_finite aux
  obtain ⟨B,hB,hb⟩ := chart_control_zero P
  refine ⟨max B C, lt_max_of_lt_left hB, ?_⟩
  intro a b hab ht I k hk v hv H hH hn j i
  rcases hk with rfl|rfl
  · exact increase (hb I α v hv H hH hn j i) (le_max_left _ _) hH
  obtain ⟨c,hc',hc''⟩ := hc j
  apply increase _ (hc'.trans (le_max_right _ _)) hH
  exact hc'' (P.center j) (P.R j) ((P.pos j).trans (P.margin j)) Subset.rfl a b hab ht H hH
    (fun _ p => component G.atlas (v p.2) (P.index j) i p.1)
    (fun _ => component_control (G := G) hv hn (P.index j) i) _ (by
      intro p hp
      simpa only [Fin.sum_univ_one,id_eq] using
        weight_eq P j v i p (Metric.ball_subset_closedBall hp.1))

lemma finite_balls {L : Set (X M)} (hc : IsCompact L)
    {ι : Type} (U : ι → Set (X M)) (ho : ∀ i, IsOpen (U i))
    (hs : L ⊆ ⋃ i, U i) :
    ∃ (n : ℕ) (j : Fin n → ι) (z : Fin n → X M) (R : Fin n → ℝ),
    (∀ i, 0 < R i) ∧ (∀ i, Metric.closedBall (z i) (R i) ⊆ U (j i)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ L, ∃ i, Metric.ball x δ ⊆ Metric.ball (z i) (R i) := by
  classical
  have point (x : L) : ∃ i, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x.val r ⊆ U i := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hs x.property)
    exact ⟨i, Metric.nhds_basis_closedBall.mem_iff.mp ((ho i).mem_nhds hi)⟩
  choose j R hp hsub using point
  let W := fun x : L => Metric.ball x.val (R x)
  have hW : L ⊆ ⋃ x, W x := fun x hx => mem_iUnion.mpr
    ⟨⟨x,hx⟩,Metric.mem_ball_self (hp _)⟩
  obtain ⟨s,hs'⟩ := hc.elim_finite_subcover W (fun _ => Metric.isOpen_ball) hW
  let e := (Fintype.equivFin s).symm
  refine ⟨_,fun i => j (e i).val,fun i => (e i).val.val,fun i => R (e i).val,
    fun i => hp _,fun i => hsub _,?_⟩
  apply lebesgue_number_lemma_of_metric hc (fun _ => Metric.isOpen_ball)
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs' hx)
  obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
  exact mem_iUnion.mpr ⟨i,show x ∈ W (e i).val by rw [hi]; exact hxy⟩

lemma component_of_pullback {T : ℝ} (ha : 0 < α) (h : pullbackEstimate M K α T)
    (P : SchauderCover G) (u : Fin G.atlas.count) (i : Fin E.rank) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, a < b → b - a ≤ T → ∀ (v : Path E) (H : ℝ), 0 ≤ H →
      (∀ j k, controlled (M := M) (Metric.ball (P.center j) (P.r j)) (Icc a b) 2 α H
        (rawComponents P v j k)) →
      localNorm (M := M) (domain E (G.atlas.center u) univ) (Icc a b) 2 α
        (fun p => component G.atlas (v p.2) u i p.1) ≤ ENNReal.ofReal (C * H) := by
  have hs : core G.atlas u ⊆ ⋃ j, overlap P u j := by
    obtain ⟨δ,hd,hc⟩ := overlap_number P u
    intro x hx
    obtain ⟨j,hj⟩ := hc x hx
    exact mem_iUnion.mpr ⟨j,hj (Metric.mem_ball_self hd)⟩
  obtain ⟨n,j,z,R,hR,hsub,δ,hd,hc⟩ := finite_balls (M := M)
    (core_compact G u) (overlap P u) (overlap_open P u) hs
  have aux (l : Fin n) := h E.rank (Metric.ball (P.center (j l)) (P.r (j l)))
    Metric.isOpen_ball (z l) (R l) (hR l) (changeChart P u (j l)) (factor P u (j l) i)
    (fun _ hy => (hsub l hy).2.2) ((transition_smooth P u (j l)).1.mono (hsub l))
    (fun k => ((transition_smooth P u (j l)).2 i k).mono (hsub l))
  obtain ⟨B,hB,hb⟩ := uniform_finite aux
  refine ⟨4 * (3 + 2 / δ ^ α) * B, by positivity, ?_⟩
  intro a b hab ht v H hH hv
  rw [mul_assoc _ B H]
  apply glue_component G u i v hd ha (mul_nonneg hB.le hH)
  intro x hx
  obtain ⟨l,hl⟩ := hc x hx
  obtain ⟨c,hc',hc''⟩ := hb l
  have hlocal := hc'' x δ hd hl a b hab ht H hH (rawComponents P v (j l))
    (hv (j l)) (fun p => component G.atlas (v p.2) u i p.1)
    (fun p hp => transition_formula P u (j l)
      (hsub l (Metric.ball_subset_closedBall (hl hp.1))) v p.2 i)
  exact (increase hlocal hc' hH).2

theorem assembly_of_pullback
    (h : ∀ (N : Manifold) (V : Type) [RCLike V] (α T : ℝ),
      0 < α → α < 1 → 0 < T → pullbackEstimate N V α T) : chartAssembly := by
  intro M K inst E G P α T ha ha' hT
  let J := Fin G.atlas.count × Fin E.rank
  have aux (p : J) := component_of_pullback ha (h M K α T ha ha' hT) P p.1 p.2
  choose c hc hbound using aux
  refine ⟨1 + ∑ j, ∑ i, c (j,i), add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => (hc (j,i)).le),?_⟩
  intro a b hab ht I v _ H hH hv
  unfold Parabolic.Systems.holderNorm
  refine (Finset.sum_le_sum (fun j _ => Finset.sum_le_sum fun i _ =>
    hbound (j,i) a b hab ht v H hH hv)).trans ?_
  apply le_trans _ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) hH))
  simp only [Finset.sum_mul]
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg fun i _ =>
    mul_nonneg (hc (j,i)).le hH)]
  exact le_of_eq (Finset.sum_congr rfl fun j _ =>
    (ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hc (j,i)).le hH)).symm)


section Calculus
open scoped BigOperators
open ContinuousMultilinearMap

def axisVec (M : Manifold) (i : Ix M) : X M := Pi.single i 1
def dx (M : Manifold) (i : Ix M) (f : Fn M K) : Fn M K :=
  fun p => fderiv ℝ (fun y => f (y,p.2)) p.1 (axisVec M i)
def dt (M : Manifold) (I : Set ℝ) (f : Fn M K) : Fn M K :=
  fun p => derivWithin (fun t => f (p.1,t)) I p.2

lemma space_eval (hD : IsOpen D) {p : X M × ℝ} (hp : p.1 ∈ D)
    {r : ℕ} (m : Fin r → X M) :
    mixed (M := M) D I r 0 f p m 0 = iteratedFDeriv ℝ r (fun x => f (x,p.2)) p.1 m := by
  unfold mixed
  rw [iteratedFDerivWithin_of_isOpen _ hD hp]
  simp only [iteratedFDerivWithin_zero_eq_comp,Function.comp_apply]
  let e := (continuousMultilinearCurryFin0 ℝ ℝ K).symm.toContinuousLinearEquiv
  change iteratedFDeriv ℝ r (e ∘ fun x => f (x,p.2)) p.1 m 0 = _
  rw [e.iteratedFDeriv_comp_left]
  rfl

lemma dx_eval (hD : IsOpen D) {p : X M × ℝ} (hp : p.1 ∈ D) (i : Ix M) :
    mixed (M := M) D I 1 0 f p (fun _ => axisVec M i) 0 = dx M i f p := by
  rw [space_eval hD hp, iteratedFDeriv_one_apply]
  rfl

lemma dxx_eval (hD : IsOpen D) {p : X M × ℝ} (hp : p.1 ∈ D)
    (hf : ContDiffAt ℝ 2 (fun x => f (x,p.2)) p.1) (i j : Ix M) :
    mixed (M := M) D I 2 0 f p ![axisVec M i, axisVec M j] 0 = dx M i (dx M j f) p := by
  rw [space_eval hD hp,iteratedFDeriv_two_apply]
  have h := (hf.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt (by simp)
  unfold dx
  rw [fderiv_clm_apply h (differentiableAt_const (axisVec M j))]
  simp

lemma dt_eval {p : X M × ℝ} (hI : UniqueDiffOn ℝ I) (hp : p.2 ∈ I) :
    mixed (M := M) D I 0 1 f p 0 (fun _ => 1) = dt M I f p := by
  rw [mixed,iteratedFDerivWithin_zero_apply,iteratedFDerivWithin_one_apply (hI _ hp)]
  rfl

structure HB (M : Manifold) {V : Type} [NormedAddCommGroup V]
    (D : Set (X M)) (I : Set ℝ) (α B : ℝ) (f : Fn M V) : Prop where
  pos : 0 ≤ B
  size : ∀ p ∈ D ×ˢ I, ‖f p‖ ≤ B
  diff : ∀ p ∈ D ×ˢ I, ∀ q ∈ D ×ˢ I, ‖f p - f q‖ ≤ B * distance (M := M) p q ^ α

def TB (M : Manifold) {V : Type} [NormedAddCommGroup V]
    (D : Set (X M)) (I : Set ℝ) (α B : ℝ) (f : Fn M V) :=
  ∀ x ∈ D, ∀ t ∈ I, ∀ u ∈ I, ‖f (x,t) - f (x,u)‖ ≤ B * |t-u| ^ ((1+α)/2)

variable {V : Type} [NormedAddCommGroup V] {g : Fn M V}

lemma HB.cont (ha : 0 < α) (hg : HB M D I α H g) : ContinuousOn g (D ×ˢ I) := by
  intro p hp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Continuous (fun q => H * distance (M := M) q p ^ α) :=
    continuous_const.mul ((Real.continuous_rpow_const ha.le).comp (by unfold distance; fun_prop))
  have hl := (h.tendsto p).mono_left (nhdsWithin_le_nhds (s := D ×ˢ I))
  simp only [distance,dist_self,sub_self,abs_zero,Real.sqrt_zero,add_zero,
    Real.zero_rpow ha.ne',mul_zero] at hl
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_mem_nhdsWithin.mono fun q hq => hg.diff q hq p hp) hl

lemma HB.sup (hg : HB M D I α H g) : supCost (M := M) (D ×ˢ I) g ≤ ENNReal.ofReal H :=
  iSup_le fun p => iSup_le fun hp => ENNReal.ofReal_le_ofReal (hg.size p hp)

lemma HB.semi (hg : HB M D I α H g) : seminorm (M := M) (D ×ˢ I) α g ≤ ENNReal.ofReal H :=
  iSup_le fun p => iSup_le fun hp => iSup_le fun q => iSup_le fun hq => iSup_le fun hne =>
    ENNReal.ofReal_le_ofReal ((div_le_iff₀ (Real.rpow_pos_of_pos (par_pos hne) α)).mpr
      (hg.diff p hp q hq))

lemma TB.cost (hg : TB M D I α H g) : temporal (M := M) D I α g ≤ ENNReal.ofReal H :=
  iSup_le fun x => iSup_le fun hx => iSup_le fun t => iSup_le fun ht => iSup_le fun u =>
    iSup_le fun hu => iSup_le fun hne => ENNReal.ofReal_le_ofReal
      ((div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) _)).mpr
        (hg x hx t ht u hu))

/-- Coordinate bounds sufficient for the full mixed norm on an open set. -/
structure Data (M : Manifold) (D : Set (X M)) (I : Set ℝ) (α H : ℝ) (f : Fn M K) : Prop where
  space : ∀ t ∈ I, ContDiffOn ℝ 2 (fun x => f (x,t)) D
  time : ∀ x ∈ D, ContDiffOn ℝ 1 (fun t => f (x,t)) I
  val : HB M D I α H f
  grad : ∀ i, HB M D I α H (dx M i f)
  hess : ∀ i j, HB M D I α H (dx M i (dx M j f))
  vel : HB M D I α H (dt M I f)
  inc : ∀ i, TB M D I α H (dx M i f)

lemma Data.spatial (hf : Data M D I α H f) (hD : IsOpen D) (r : ℕ) (hr : r ≤ 2) :
    HB M D I α ((M.dim:ℝ)^r * H) (mixed (M := M) D I r 0 f) := by
  let F := mixed (M := M) D I r 0 f
  have h (i : Fin r → Ix M) : HB M D I α H (fun p => F p (fun k => axisVec M (i k)) 0) := by
    suffices ∃ u : Fn M K, HB M D I α H u ∧
        EqOn (fun p => F p (fun k => axisVec M (i k)) 0) u (D ×ˢ I) by
      obtain ⟨u,hu,he⟩ := this
      exact ⟨hu.pos, fun p hp => (congrArg norm (he hp)).le.trans (hu.size p hp),
        fun p hp q hq => by have ep := he hp; have eq := he hq; dsimp only at ep eq; rw [ep,eq]; exact hu.diff p hp q hq⟩
    interval_cases r
    · refine ⟨_,hf.val,fun p hp => ?_⟩
      dsimp only [F]
      rw [space_eval hD hp.1,iteratedFDeriv_zero_apply]
    · refine ⟨_,hf.grad (i 0),fun p hp => ?_⟩
      dsimp only [F]
      rw [space_eval hD hp.1,iteratedFDeriv_one_apply]
      rfl
    · refine ⟨_,hf.hess (i 0) (i 1),fun p hp => ?_⟩
      dsimp only
      rw [show (fun k => axisVec M (i k)) = ![axisVec M (i 0),axisVec M (i 1)] by
        funext k; fin_cases k <;> rfl]
      exact dxx_eval hD hp.1 ((hf.space _ hp.2).contDiffAt (hD.mem_nhds hp.1)) _ _
  have hH := hf.val.pos
  refine ⟨by positivity,fun p hp => components_norm (M := M) _ hH
    (fun i => (h i).size p hp),?_⟩
  intro p hp q hq
  rw [mul_assoc]
  exact components_norm (M := M) _
    (mul_nonneg hH (Real.rpow_nonneg (distance_nonneg _ _) _)) (fun i => (h i).diff p hp q hq)

lemma Data.timeBound (hf : Data M D I α H f) (hD : IsOpen D) :
    TB M D I α ((M.dim:ℝ)^1 * H) (mixed (M := M) D I 1 0 f) := by
  intro x hx t ht u hu
  rw [mul_assoc]
  apply components_norm (M := M) _ (mul_nonneg hf.val.pos (Real.rpow_nonneg (abs_nonneg _) _))
  intro i
  simp only [sub_apply,space_eval (p := (x,t)) hD hx,space_eval (p := (x,u)) hD hx,iteratedFDeriv_one_apply]
  exact hf.inc (i 0) x hx t ht u hu

lemma Data.velocity (hf : Data M D I α H f) (hI : UniqueDiffOn ℝ I) :
    HB M D I α H (mixed (M := M) D I 0 1 f) := by
  refine ⟨hf.vel.pos,fun p hp => norm_vel_form (M := M) _ hf.vel.pos ?_,fun p hp q hq =>
    norm_vel_form (M := M) _ (mul_nonneg hf.vel.pos (Real.rpow_nonneg (distance_nonneg _ _) _)) ?_⟩
  · rw [dt_eval hI hp.2]
    exact hf.vel.size p hp
  · simp only [sub_apply,dt_eval hI hp.2,dt_eval hI hq.2]
    exact hf.vel.diff p hp q hq

lemma Data.regular (hf : Data M D I α H f) (hD : IsOpen D) (hI : UniqueDiffOn ℝ I)
    (ha : 0 < α) : Regular (M := M) D I 2 f := by
  have hc := (hf.velocity hI).cont ha
  intro s hs
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · refine ⟨fun x hx => (hf.time x hx).of_le (by simp),fun t ht => ?_,
      fun r hr => (hf.spatial hD r hr).cont ha⟩
    let e := (continuousMultilinearCurryFin0 ℝ ℝ K).symm
    simpa [iteratedFDerivWithin_zero_eq_comp,e,Function.comp_def] using
      e.contDiff.comp_contDiffOn (hf.space t ht)
  refine ⟨fun x hx => hf.time x hx,fun t ht => ?_,fun r hr => ?_⟩
  · have he := hc.comp (f := fun x : X M => (x,t)) (s := D)
      (by fun_prop) (fun _ hx => ⟨hx,ht⟩)
    have he' := (continuousMultilinearCurryFin0 ℝ (X M) (ℝ [×1]→L[ℝ] K)).continuous.comp_continuousOn he
    simpa [mixed,iteratedFDerivWithin_zero_eq_comp,Function.comp_def] using he'
  obtain rfl : r = 0 := by omega
  exact hc

def dataCost (M : Manifold) : ℝ := 3 + 2*M.dim + 2*(M.dim:ℝ)^2

lemma Data.control (hf : Data M D I α H f) (hD : IsOpen D) (hI : UniqueDiffOn ℝ I)
    (ha : 0 < α) : controlled (M := M) D I 2 α (dataCost M * H) f := by
  have h0 := hf.spatial hD 0 (by decide)
  have h1 := hf.spatial hD 1 (by decide)
  have h2 := hf.spatial hD 2 le_rfl
  have hv := hf.velocity hI
  have hH := hf.val.pos
  refine ⟨hf.regular hD hI ha,?_⟩
  let F := fun r s => mixed (M := M) D I r s f
  rw [show localNorm (M := M) D I 2 α f =
    supCost (M := M) (D ×ˢ I) (F 0 0) +
    (supCost (M := M) (D ×ˢ I) (F 1 0) + temporal (M := M) D I α (F 1 0)) +
    (supCost (M := M) (D ×ˢ I) (F 2 0) + seminorm (M := M) (D ×ˢ I) α (F 2 0)) +
    (supCost (M := M) (D ×ˢ I) (F 0 1) + seminorm (M := M) (D ×ˢ I) α (F 0 1)) by
      norm_num [localNorm,F,Finset.sum_range_succ,temporal]]
  refine (add_le_add (add_le_add (add_le_add h0.sup (add_le_add h1.sup (hf.timeBound hD).cost))
    (add_le_add h2.sup h2.semi)) (add_le_add hv.sup hv.semi)).trans_eq ?_
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold dataCost
  ring

/-- The input norm only gives joint Hölder bounds directly at top order. -/
structure Input (M : Manifold) (D : Set (X M)) (I : Set ℝ) (α H : ℝ) (f : Fn M K) : Prop where
  space : ∀ t ∈ I, ContDiffOn ℝ 2 (fun x => f (x,t)) D
  time : ∀ x ∈ D, ContDiffOn ℝ 1 (fun t => f (x,t)) I
  val : ∀ p ∈ D ×ˢ I, ‖f p‖ ≤ H
  grad : ∀ i, ∀ p ∈ D ×ˢ I, ‖dx M i f p‖ ≤ H
  hess : ∀ i j, HB M D I α H (dx M i (dx M j f))
  vel : HB M D I α H (dt M I f)
  inc : ∀ i, TB M D I α H (dx M i f)

lemma input_data (hD : IsOpen D) (hI : UniqueDiffOn ℝ I) (hH : 0 ≤ H)
    (hf : controlled (M := M) D I 2 α H f) : Input M D I α H f := by
  have space (t) (ht : t ∈ I) : ContDiffOn ℝ 2 (fun x => f (x,t)) D := by
    let e := continuousMultilinearCurryFin0 ℝ ℝ K
    have hc := (hf.1 0 (by decide)).2.1 t ht
    simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply] at hc
    simpa [e,Function.comp_def] using e.contDiff.comp_contDiffOn hc
  have sup (r s : ℕ) (hrs : r + 2*s ≤ 2) (p) (hp : p ∈ D ×ˢ I) :
      ‖mixed (M := M) D I r s f p‖ ≤ H := by
    apply (ENNReal.ofReal_le_ofReal_iff hH).mp
    refine le_trans ?_ ((jet_le hrs).trans hf.2)
    refine le_trans ?_ (le_self_add.trans le_self_add)
    exact le_iSup₂_of_le p hp le_rfl
  have diff (r s : ℕ) (hrs : r + 2*s = 2) (p) (hp : p ∈ D ×ˢ I) (q) (hq : q ∈ D ×ˢ I) :
      ‖mixed (M := M) D I r s f p - mixed (M := M) D I r s f q‖ ≤ H * distance (M := M) p q ^ α := by
    by_cases he : p = q
    · subst q
      rw [sub_self,norm_zero]
      exact mul_nonneg hH (Real.rpow_nonneg (distance_nonneg _ _) _)
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (par_pos he) _)).mp
    apply (ENNReal.ofReal_le_ofReal_iff hH).mp
    have hcost := (jet_le hrs.le).trans hf.2
    simp only [jetCost,hrs,ite_true] at hcost
    refine le_trans ?_ ((le_add_self.trans le_self_add).trans hcost)
    exact le_iSup₂_of_le p hp (le_iSup₂_of_le q hq (le_iSup_of_le he le_rfl))
  have hu (i : Ix M) : ‖axisVec M i‖ ≤ 1 := by simp [axisVec,Pi.norm_single]
  have h2 (p) (hp : p ∈ D ×ˢ I) := (space _ hp.2).contDiffAt (hD.mem_nhds hp.1)
  refine ⟨space,(hf.1 1 (by decide)).1,?_,?_,?_,?_,?_⟩
  · intro p hp
    simpa only [mixed,iteratedFDerivWithin_zero_eq_comp,Function.comp_apply,
      LinearIsometryEquiv.norm_map] using sup 0 0 (by decide) p hp
  · intro i p hp
    rw [← dx_eval (I := I) hD hp.1]
    exact (jet_norm (M := M) _ _ (fun _ => hu i)).trans (sup 1 0 (by decide) p hp)
  · intro i j
    have hw : ∀ k, ‖![axisVec M i,axisVec M j] k‖ ≤ 1 := by
      intro k; fin_cases k
      · exact hu i
      · exact hu j
    refine ⟨hH,fun p hp => ?_,fun p hp q hq => ?_⟩
    · rw [← dxx_eval (I := I) hD hp.1 (h2 p hp)]
      exact (jet_norm (M := M) _ _ hw).trans (sup 2 0 (by decide) p hp)
    · simpa only [sub_apply,dxx_eval hD hp.1 (h2 p hp),dxx_eval hD hq.1 (h2 q hq)] using
        (jet_norm (M := M) _ _ hw).trans (diff 2 0 rfl p hp q hq)
  · have hv (F : X M [×0]→L[ℝ] ℝ [×1]→L[ℝ] K) : ‖F 0 (fun _ => 1)‖ ≤ ‖F‖ := by
      refine ((F 0).le_opNorm _).trans ?_
      simp
    refine ⟨hH,fun p hp => ?_,fun p hp q hq => ?_⟩
    · rw [← dt_eval (D := D) hI hp.2]
      exact (hv _).trans (sup 0 1 (by decide) p hp)
    · simpa only [sub_apply,dt_eval hI hp.2,dt_eval hI hq.2] using
        (hv _).trans (diff 0 1 rfl p hp q hq)
  · intro i x hx t ht u hu'
    by_cases e : t = u
    · subst u
      rw [sub_self,norm_zero]
      exact mul_nonneg hH (Real.rpow_nonneg (abs_nonneg _) _)
    have he := (jet_le (r := 1) (s := 0) (by decide)).trans hf.2
    simp only [jetCost,show 1+2*0+1 = (2:ℕ) by decide,ite_true] at he
    let F := mixed (M := M) D I 1 0 f
    have hh : ‖F (x,t) - F (x,u)‖ ≤ H * |t-u| ^ ((1+α)/2) := by
      apply (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr e)) _)).mp
      apply (ENNReal.ofReal_le_ofReal_iff hH).mp
      refine le_trans ?_ (le_add_self.trans he)
      unfold temporal
      exact le_iSup₂_of_le x hx (le_iSup₂_of_le t ht (le_iSup₂_of_le u hu' (le_iSup_of_le e le_rfl)))
    simpa only [F,sub_apply,dx_eval (p := (x,t)) hD hx,dx_eval (p := (x,u)) hD hx] using
      (jet_norm (M := M) _ (fun _ => axisVec M i) (fun _ => hu i)).trans hh

variable {B C : ℝ} {u v : Fn M K}

lemma HB.mono (h : HB M D I α B u) (hbc : B ≤ C) : HB M D I α C u :=
  ⟨h.pos.trans hbc,fun p hp => (h.size p hp).trans hbc,fun p hp q hq =>
    (h.diff p hp q hq).trans (mul_le_mul_of_nonneg_right hbc
      (Real.rpow_nonneg (distance_nonneg _ _) _))⟩

lemma TB.mono (h : TB M D I α B u) (hbc : B ≤ C) : TB M D I α C u :=
  fun x hx t ht s hs => (h x hx t ht s hs).trans
    (mul_le_mul_of_nonneg_right hbc (by positivity))

/-- Families allow the interval, input and its size to vary simultaneously. -/
structure Sample (M : Manifold) (K : Type) [RCLike K] (m : ℕ) (D : Set (X M)) (α : ℝ) where
  I : Set ℝ
  cv : Convex ℝ I
  ud : UniqueDiffOn ℝ I
  H : ℝ
  pos : 0 ≤ H
  f : Unknown M K m
  ok : ∀ i, Input M D I α H (f i)

variable {m : ℕ} {U : Set (X M)} {b : Prop}

/-- A common linear estimate for all samples, including the stronger temporal
seminorm when the flag is true. -/
def Good (U : Set (X M)) (b : Prop) (F : Sample M K m D α → Fn M K) :=
  ∃ C : ℝ, 0 < C ∧ ∀ s : Sample M K m D α,
    HB M U s.I α (C*s.H) (F s) ∧ (b → TB M U s.I α (C*s.H) (F s))

variable {F G' : Sample M K m D α → Fn M K}

lemma Good.congr (h : Good U b F) (he : ∀ s, EqOn (G' s) (F s) (U ×ˢ s.I)) : Good U b G' := by
  obtain ⟨C,hC,hc⟩ := h
  refine ⟨C,hC,fun s => ⟨⟨(hc s).1.pos,fun p hp => ?_,fun p hp q hq => ?_⟩,?_⟩⟩
  · rw [he s hp]; exact (hc s).1.size p hp
  · rw [he s hp,he s hq]; exact (hc s).1.diff p hp q hq
  intro hb x hx t ht u hu
  rw [he s (show (x,t) ∈ U ×ˢ s.I from ⟨hx,ht⟩),he s (show (x,u) ∈ U ×ˢ s.I from ⟨hx,hu⟩)]
  exact (hc s).2 hb x hx t ht u hu

lemma Good.weaken (h : Good U True F) : Good U False F := by
  obtain ⟨C,hC,hc⟩ := h
  exact ⟨C,hC,fun s => ⟨(hc s).1,False.elim⟩⟩

lemma Good.add (h : Good U b F) (k : Good U b G') :
    Good U b (fun s p => F s p + G' s p) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := k
  refine ⟨A+B,by positivity,fun s => ?_⟩
  rw [add_mul]
  refine ⟨⟨add_nonneg (ha s).1.pos (hb s).1.pos,fun p hp =>
    (norm_add_le _ _).trans (add_le_add ((ha s).1.size p hp) ((hb s).1.size p hp)),?_⟩,?_⟩
  · intro p hp q hq
    rw [add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((ha s).1.diff p hp q hq) ((hb s).1.diff p hp q hq))
  intro h x hx t ht u hu
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((ha s).2 h x hx t ht u hu) ((hb s).2 h x hx t ht u hu))

lemma good_sum {ι : Type} [Fintype ι] {A : ι → Sample M K m D α → Fn M K} (h : ∀ i, Good U b (A i)) :
    Good U b (fun s p => ∑ i, A i s p) := by
  classical
  suffices ∀ l : Finset ι, Good U b (fun s p => ∑ i ∈ l, A i s p) from this Finset.univ
  intro l
  induction l using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨1,one_pos,fun s => ?_⟩
    rw [one_mul]
    refine ⟨⟨s.pos,fun _ _ => by simpa using s.pos,fun p _ q _ => ?_⟩,?_⟩
    · rw [sub_self,norm_zero]
      exact mul_nonneg s.pos (Real.rpow_nonneg (distance_nonneg _ _) _)
    intro _ x hx t ht u hu
    rw [sub_self,norm_zero]
    exact mul_nonneg s.pos (by positivity)
  | @insert i l hi ih =>
    simp only [Finset.sum_insert hi]
    exact Good.add (h i) ih

variable {z : X M} {R : ℝ} {w : X M → K}
lemma smooth_bound (ha : 0 < α) (ha' : α < 1)
    (hw : ContDiffOn ℝ ∞ w (Metric.closedBall z R)) :
    ∃ L : ℝ, 0 < L ∧ ∀ I : Set ℝ, HB M (Metric.ball z R) I α L (fun p => w p.1) := by
  have hc := isCompact_closedBall z R
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hw.continuousOn
  obtain ⟨B,hB⟩ := hw.exists_lipschitzOnWith (by simp) (convex_closedBall _ _) hc
  let L := 1 + |A| + |A| + B
  have hL : 0 < L := by unfold L; positivity
  have hx (x) (h : x ∈ Metric.ball z R) := (hA _ (Metric.ball_subset_closedBall h)).trans (le_abs_self A)
  refine ⟨L,hL,fun I => ⟨hL.le,fun p hp => (hx _ hp.1).trans ?_,?_⟩⟩
  · unfold L; linarith [abs_nonneg A,B.coe_nonneg]
  intro p hp q hq
  by_cases e : p = q
  · subst q; rw [sub_self,norm_zero]
    exact mul_nonneg hL.le (Real.rpow_nonneg (distance_nonneg _ _) _)
  by_cases hd : distance (M := M) p q ≤ 1
  · rw [← dist_eq_norm]
    refine (hB.dist_le_mul _ (Metric.ball_subset_closedBall hp.1)
      _ (Metric.ball_subset_closedBall hq.1)).trans ?_
    apply mul_le_mul (le_add_of_nonneg_left (by positivity)) _ dist_nonneg hL.le
    exact le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg |p.2-q.2|))
      ((Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge (par_pos e) hd ha'.le))
  refine (norm_sub_le _ _).trans ((add_le_add (hx _ hp.1) (hx _ hq.1)).trans ?_)
  exact le_trans (by unfold L; linarith [B.coe_nonneg] : |A| + |A| ≤ L)
    (le_mul_of_one_le_right hL.le (Real.one_le_rpow (le_of_not_ge hd) ha.le))

lemma Good.mul (h : Good (Metric.ball z R) b F) (ha : 0 < α) (ha' : α < 1)
    (hw : ContDiffOn ℝ ∞ w (Metric.closedBall z R)) :
    Good (Metric.ball z R) b (fun s p => w p.1 * F s p) := by
  obtain ⟨C,hC,hc⟩ := h
  obtain ⟨L,hL,hl⟩ := smooth_bound ha ha' hw
  refine ⟨2*L*C,by positivity,fun s => ?_⟩
  have hs := s.pos
  have hlt : L*(C*s.H) ≤ 2*L*C*s.H := by linarith [show 0 ≤ L*C*s.H by positivity]
  refine ⟨⟨by positivity,fun p hp => ?_,fun p hp q hq => ?_⟩,?_⟩
  · rw [norm_mul]
    exact (mul_le_mul ((hl _).size p hp) ((hc s).1.size p hp) (norm_nonneg _) hL.le).trans hlt
  · rw [show w p.1 * F s p - w q.1 * F s q =
        w p.1 * (F s p - F s q) + (w p.1 - w q.1) * F s q by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact (add_le_add (mul_le_mul ((hl _).size p hp) ((hc s).1.diff p hp q hq) (norm_nonneg _) hL.le)
      (mul_le_mul ((hl _).diff p hp q hq) ((hc s).1.size q hq) (norm_nonneg _)
        (mul_nonneg hL.le (Real.rpow_nonneg (distance_nonneg _ _) _)))).trans_eq (by ring)
  intro h x hx t ht u hu
  rw [← mul_sub,norm_mul]
  refine (mul_le_mul ((hl s.I).size (x,t) ⟨hx,ht⟩) ((hc s).2 h x hx t ht u hu)
    (norm_nonneg _) hL.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hlt (by positivity)

def pull (φ : X M → X M) (F : Sample M K m D α → Fn M K) (s : Sample M K m D α) :
    Fn M K := fun p => F s (φ p.1,p.2)

structure Change (M : Manifold) (D : Set (X M)) (z : X M) (R : ℝ) (φ : X M → X M) : Prop where
  pos : 0 < R
  op : IsOpen D
  maps : MapsTo φ (Metric.closedBall z R) D
  smooth : ContDiffOn ℝ ∞ φ (Metric.closedBall z R)

variable {φ : X M → X M}

lemma Change.mem (h : Change M D z R φ) {x} (hx : x ∈ Metric.ball z R) : φ x ∈ D :=
  h.maps (Metric.ball_subset_closedBall hx)

lemma Change.deriv (h : Change M D z R φ) {x} (hx : x ∈ Metric.ball z R) :
    DifferentiableAt ℝ φ x :=
  (h.smooth.contDiffAt (Metric.closedBall_mem_nhds_of_mem hx)).differentiableAt (by simp)

lemma Change.bound (h : Change M D z R φ) :
    ∃ L : ℝ, 1 ≤ L ∧ (∀ x ∈ Metric.ball z R, ‖fderiv ℝ φ x‖ ≤ L) ∧
      ∀ x ∈ Metric.ball z R, ∀ y ∈ Metric.ball z R, dist (φ x) (φ y) ≤ L * dist x y := by
  have ud : UniqueDiffOn ℝ (Metric.closedBall z R) := uniqueDiffOn_convex
    (convex_closedBall _ _) ⟨z,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ h.pos)⟩
  obtain ⟨C,hC⟩ := (isCompact_closedBall z R).exists_bound_of_continuousOn
    (h.smooth.continuousOn_fderivWithin ud (by simp))
  have hh (x) (hx : x ∈ Metric.ball z R) : ‖fderiv ℝ φ x‖ ≤ max 1 C := by
    rw [← fderivWithin_of_mem_nhds (𝕜 := ℝ) (f := φ) (Metric.closedBall_mem_nhds_of_mem hx)]
    exact (hC x (Metric.ball_subset_closedBall hx)).trans (le_max_right _ _)
  refine ⟨_,le_max_left _ _,hh,fun x hx y hy => ?_⟩
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_ball z R).norm_image_sub_le_of_norm_fderiv_le (fun _ hx => h.deriv hx) hh hy hx

lemma pull_top (h : Change M D z R φ) (ha : 0 < α)
    (ht : ∀ s, HB M D s.I α s.H (F s)) :
    Good (Metric.ball z R) False (pull φ F) := by
  obtain ⟨L,hL,_,hl⟩ := h.bound
  have h0 := zero_lt_one.trans_le hL
  refine ⟨L ^ α,by positivity,fun s => ⟨?_,False.elim⟩⟩
  have hs := s.pos
  have hm (p : X M × ℝ) (hp : p ∈ Metric.ball z R ×ˢ s.I) :
      (φ p.1,p.2) ∈ D ×ˢ s.I := ⟨h.mem hp.1,hp.2⟩
  refine ⟨by positivity,fun p hp => ((ht s).size _ (hm p hp)).trans
    (le_mul_of_one_le_left hs (Real.one_le_rpow hL ha.le)),fun p hp q hq => ?_⟩
  have he : distance (M := M) (φ p.1,p.2) (φ q.1,q.2) ≤ L * distance (M := M) p q := by
    unfold distance
    rw [mul_add]
    exact add_le_add (hl _ hp.1 _ hq.1) (le_mul_of_one_le_left (Real.sqrt_nonneg _) hL)
  refine ((ht s).diff _ (hm p hp) _ (hm q hq)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (distance_nonneg _ _) he ha.le) hs).trans_eq ?_
  rw [Real.mul_rpow h0.le (distance_nonneg _ _)]
  ring

lemma expand_linear (A : X M →L[ℝ] K) (v : X M) :
    A v = ∑ i, (v i : K) * A (axisVec M i) := by
  have he : v = ∑ i, v i • axisVec M i := by
    ext i
    simp [axisVec,Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [he,_root_.map_sum]
  simp only [map_smul,RCLike.real_smul_eq_coe_mul]

lemma partial_bound (A : X M →L[ℝ] K) (hH : 0 ≤ H) (hb : ∀ i, ‖A (axisVec M i)‖ ≤ H) :
    ‖A‖ ≤ M.dim * H := by
  apply A.opNorm_le_bound (by positivity)
  intro v
  rw [expand_linear (M := M)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖v‖ * H) ?_).trans_eq ?_)
  · intro i _
    rw [norm_mul,RCLike.norm_ofReal,← Real.norm_eq_abs]
    exact mul_le_mul (norm_le_pi_norm v i) (hb i) (norm_nonneg _) (norm_nonneg _)
  simp; ring

/-- Apply the mean value theorem after composition so that straight line
segments only need to stay in the output ball. -/
lemma pull_lower (h : Change M D z R φ) (ha : 0 < α) (ha' : α < 1)
    (hb : ∀ s, ∀ p ∈ D ×ˢ s.I, ‖F s p‖ ≤ s.H)
    (ht : ∀ s, TB M D s.I α (2*s.H) (F s))
    (hd : ∀ s, ∀ t ∈ s.I, ∀ x ∈ D, DifferentiableAt ℝ (fun y => F s (y,t)) x)
    (hg : ∀ s, ∀ i, ∀ p ∈ D ×ˢ s.I, ‖dx M i (F s) p‖ ≤ s.H) :
    Good (Metric.ball z R) True (pull φ F) := by
  obtain ⟨L,hL,hl,_⟩ := h.bound
  have h0 := zero_lt_one.trans_le hL
  let A : ℝ := M.dim * L
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A+2,by positivity,fun s => ?_⟩
  have hs := s.pos
  have hsv (p : X M × ℝ) (hp : p ∈ Metric.ball z R ×ˢ s.I) :
      ‖pull φ F s p‖ ≤ s.H := hb s _ ⟨h.mem hp.1,hp.2⟩
  have hc : 2*s.H ≤ (A+2)*s.H := mul_le_mul_of_nonneg_right (by linarith) hs
  have htime : TB M (Metric.ball z R) s.I α (2*s.H) (pull φ F s) :=
    fun _ hx => ht s _ (h.mem hx)
  refine ⟨⟨by positivity,fun p hp => (hsv p hp).trans (by linarith),?_⟩,fun _ => htime.mono hc⟩
  intro p hp q hq
  let d := distance (M := M) p q
  by_cases e : p = q
  · subst q; rw [sub_self,norm_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (distance_nonneg _ _) _)
  have hd0 : 0 < d := par_pos e
  by_cases hsmall : d ≤ 1
  · let u := fun y => F s (y,p.2)
    have hu (x) (hx : x ∈ Metric.ball z R) : DifferentiableAt ℝ u (φ x) :=
      hd s _ hp.2 _ (h.mem hx)
    have bound (x) (hx : x ∈ Metric.ball z R) : ‖fderiv ℝ (u ∘ φ) x‖ ≤ A * s.H := by
      rw [fderiv_comp _ (hu x hx) (h.deriv hx)]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact (mul_le_mul (partial_bound (M := M) _ hs
        (fun i => hg s i (φ x,p.2) ⟨h.mem hx,hp.2⟩)) (hl x hx)
        (norm_nonneg _) (by positivity)).trans_eq (by unfold A; ring)
    have hsp := (convex_ball z R).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hu x hx).comp x (h.deriv hx)) bound hq.1 hp.1
    have hx : ‖p.1 - q.1‖ ≤ d ^ α := by
      rw [← dist_eq_norm]
      exact (show dist p.1 q.1 ≤ d from le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
        ((Real.rpow_one d).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hd0 hsmall ha'.le))
    have hy : |p.2-q.2| ^ ((1+α)/2) ≤ d ^ α := by
      rw [show (1+α)/2 = (1/2:ℝ)*(1+α) by ring,Real.rpow_mul (abs_nonneg _),← Real.sqrt_eq_rpow]
      exact (Real.rpow_le_rpow (Real.sqrt_nonneg _)
        (show Real.sqrt |p.2-q.2| ≤ d from le_add_of_nonneg_left dist_nonneg) (by positivity :
          0 ≤ 1+α)).trans (Real.rpow_le_rpow_of_exponent_ge hd0 hsmall (by linarith))
    rw [add_mul,add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (pull φ F s (q.1,p.2)) _).trans
      (add_le_add (hsp.trans (mul_le_mul_of_nonneg_left hx (by positivity)))
        ((htime q.1 hq.1 _ hp.2 _ hq.2).trans (mul_le_mul_of_nonneg_left hy (by positivity))))
  exact (norm_sub_le _ _).trans ((add_le_add (hsv p hp) (hsv q hq)).trans
    ((show s.H + s.H ≤ (A+2)*s.H by linarith).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (le_of_not_ge hsmall) ha.le))))

lemma Input.value_time (hf : Input M D I α H f) (hH : 0 ≤ H) (hc : Convex ℝ I)
    (ha : 0 < α) (ha' : α < 1) : TB M D I α (2*H) f := by
  intro x hx t ht u hu
  by_cases e : t = u
  · subst u; rw [sub_self,norm_zero]; positivity
  have hd := abs_pos.mpr (sub_ne_zero.mpr e)
  by_cases hs : |t-u| ≤ 1
  · have he := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => f (x,r)) (f' := fun r => dt M I f (x,r))
      (fun r hr => ((hf.time x hx).differentiableOn (by simp) r hr).hasDerivWithinAt)
      (fun r hr => hf.vel.size (x,r) ⟨hx,hr⟩) hu ht
    rw [Real.norm_eq_abs] at he
    exact he.trans (mul_le_mul (by linarith)
      ((Real.rpow_one _).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_ge hd hs (by linarith))) hd.le (by positivity))
  exact (norm_sub_le _ _).trans ((add_le_add (hf.val (x,t) ⟨hx,ht⟩)
    (hf.val (x,u) ⟨hx,hu⟩)).trans ((two_mul H).symm.le.trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (le_of_not_ge hs) (by positivity)))))

def partialF (i : Ix M) (F : Sample M K m D α → Fn M K) := fun s => dx M i (F s)
def Spatial (U : Set (X M)) (F : Sample M K m D α → Fn M K) :=
  ∀ s, ∀ t ∈ s.I, ∀ x ∈ U, DifferentiableAt ℝ (fun y => F s (y,t)) x

structure First (U : Set (X M)) (F : Sample M K m D α → Fn M K) : Prop where
  deriv : Spatial U F
  val : Good U True F
  grad : ∀ i, Good U False (partialF i F)

lemma First.congr (h : First U F) (ho : IsOpen U)
    (he : ∀ s, EqOn (G' s) (F s) (U ×ˢ s.I)) : First U G' := by
  have he' (s : Sample M K m D α) (t) (ht : t ∈ s.I) (x) (hx : x ∈ U) :
      (fun y => G' s (y,t)) =ᶠ[𝓝 x] fun y => F s (y,t) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact he s (show (y,t) ∈ U ×ˢ s.I from ⟨hy,ht⟩)
  exact ⟨fun s t ht x hx => (h.deriv s t ht x hx).congr_of_eventuallyEq (he' s t ht x hx),
    h.val.congr he,fun i => (h.grad i).congr (fun s p hp =>
      DFunLike.congr_fun (he' s p.2 hp.2 p.1 hp.1).fderiv_eq _)⟩

lemma First.add (h : First U F) (k : First U G') :
    First U (fun s p => F s p + G' s p) := by
  refine ⟨fun s t ht x hx => (h.deriv s t ht x hx).add (k.deriv s t ht x hx),
    h.val.add k.val,fun i => ((h.grad i).add (k.grad i)).congr ?_⟩
  intro s p hp
  simp only [partialF,dx]
  rw [fderiv_fun_add (h.deriv s _ hp.2 _ hp.1) (k.deriv s _ hp.2 _ hp.1)]
  rfl

lemma first_sum {ι : Type} [Fintype ι] {A : ι → Sample M K m D α → Fn M K}
    (h : ∀ i, First U (A i)) : First U (fun s p => ∑ i, A i s p) := by
  refine ⟨fun s t ht x hx => DifferentiableAt.fun_sum
    (fun i _ => (h i).deriv s t ht x hx),good_sum (fun i => (h i).val),
    fun j => (good_sum (fun i => (h i).grad j)).congr ?_⟩
  intro s p hp
  simp only [partialF,dx]
  rw [fderiv_fun_sum (A := fun i x => A i s (x,p.2)) (fun i _ => (h i).deriv s _ hp.2 _ hp.1),
    _root_.sum_apply]

def dirWithin {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (U : Set (X M))
    (f : X M → W) (i : Ix M) := fun x => fderivWithin ℝ f U x (axisVec M i)

lemma dir_smooth {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {a : X M → W}
    (hr : 0 < R) (hw : ContDiffOn ℝ ∞ a (Metric.closedBall z R)) (i : Ix M) :
    ContDiffOn ℝ ∞ (dirWithin (M := M) (Metric.closedBall z R) a i) (Metric.closedBall z R) := by
  have ud : UniqueDiffOn ℝ (Metric.closedBall z R) := uniqueDiffOn_convex
    (convex_closedBall _ _) ⟨z,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hr)⟩
  exact (hw.fderivWithin ud (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiffOn_const

lemma First.mul (h : First (Metric.ball z R) F) (hr : 0 < R) (ha : 0 < α) (ha' : α < 1)
    (hw : ContDiffOn ℝ ∞ w (Metric.closedBall z R)) :
    First (Metric.ball z R) (fun s p => w p.1 * F s p) := by
  have dw (x) (hx : x ∈ Metric.ball z R) :=
    (hw.contDiffAt (Metric.closedBall_mem_nhds_of_mem hx)).differentiableAt (by simp)
  refine ⟨fun s t ht x hx => (dw x hx).mul (h.deriv s t ht x hx),h.val.mul ha ha' hw,
    fun i => (((h.grad i).mul ha ha' hw).add
      (h.val.weaken.mul ha ha' (dir_smooth hr hw i))).congr ?_⟩
  intro s p hp
  simp only [partialF,dx,dirWithin]
  rw [fderiv_fun_mul (dw _ hp.1) (h.deriv s _ hp.2 _ hp.1),
    fderivWithin_of_mem_nhds (Metric.closedBall_mem_nhds_of_mem hp.1),
    _root_.add_apply,_root_.smul_apply,_root_.smul_apply,
    smul_eq_mul,smul_eq_mul,mul_comm (F s p)]

def changeFactor (K : Type) [RCLike K] (U : Set (X M)) (φ : X M → X M) (i j : Ix M)
    (x : X M) : K := (dirWithin (M := M) U φ i x j : K)

lemma Change.factor (h : Change M D z R φ) (K : Type) [RCLike K] (i j : Ix M) :
    ContDiffOn ℝ ∞ (changeFactor (M := M) K (Metric.closedBall z R) φ i j)
      (Metric.closedBall z R) :=
  (RCLike.ofRealCLM (K := K)).contDiff.comp_contDiffOn
    ((ContinuousLinearMap.proj j : X M →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (dir_smooth h.pos h.smooth i))

lemma Change.chain (h : Change M D z R φ) (hd : Spatial D F) (i : Ix M)
    (s : Sample M K m D α) :
    EqOn (partialF i (pull φ F) s)
      (fun p => ∑ j, changeFactor (M := M) K (Metric.closedBall z R) φ i j p.1 *
        pull φ (partialF j F) s p) (Metric.ball z R ×ˢ s.I) := by
  intro p hp
  let u := fun x => F s (x,p.2)
  change fderiv ℝ (u ∘ φ) p.1 (axisVec M i) = _
  rw [fderiv_comp _ (hd s _ hp.2 _ (h.mem hp.1)) (h.deriv hp.1),
    ContinuousLinearMap.comp_apply, expand_linear (M := M)]
  simp only [changeFactor,dirWithin,fderivWithin_of_mem_nhds (Metric.closedBall_mem_nhds_of_mem hp.1)]
  rfl

lemma first_pull (h : Change M D z R φ) (ha : 0 < α) (ha' : α < 1)
    (hd : Spatial D F) (hv : Good (Metric.ball z R) True (pull φ F))
    (hg : ∀ i, Good (Metric.ball z R) False (pull φ (partialF i F))) :
    First (Metric.ball z R) (pull φ F) :=
  ⟨fun s t ht x hx => (hd s t ht _ (h.mem hx)).comp x (h.deriv hx),hv,fun i =>
    (good_sum (fun j => (hg j).mul ha ha' (h.factor K i j))).congr (h.chain hd i)⟩

structure Second (U : Set (X M)) (F : Sample M K m D α → Fn M K) : Prop where
  space : ∀ s, ∀ t ∈ s.I, ContDiffOn ℝ 2 (fun y => F s (y,t)) U
  time : ∀ s, ∀ x ∈ U, ContDiffOn ℝ 1 (fun t => F s (x,t)) s.I
  val : First U F
  grad : ∀ i, First U (partialF i F)
  vel : Good U False (fun s => dt M s.I (F s))

lemma Second.mul (h : Second (Metric.ball z R) F) (hr : 0 < R) (ha : 0 < α) (ha' : α < 1)
    (hw : ContDiffOn ℝ ∞ w (Metric.closedBall z R)) :
    Second (Metric.ball z R) (fun s p => w p.1 * F s p) := by
  have dw (x) (hx : x ∈ Metric.ball z R) :=
    (hw.contDiffAt (Metric.closedBall_mem_nhds_of_mem hx)).differentiableAt (by simp)
  refine ⟨fun s t ht => ((hw.mono Metric.ball_subset_closedBall).of_le
    (by simp : (2:ℕ∞ω) ≤ (∞ : ℕ∞ω))).mul (h.space s t ht),
    fun s x hx => (contDiffOn_const (c := w x)).mul (h.time s x hx),h.val.mul hr ha ha' hw,
    fun i => (((h.grad i).mul hr ha ha' hw).add
      (h.val.mul hr ha ha' (dir_smooth hr hw i))).congr Metric.isOpen_ball ?_,
    (h.vel.mul ha ha' hw).congr ?_⟩
  · intro s p hp
    simp only [partialF,dx,dirWithin]
    rw [fderiv_fun_mul (dw _ hp.1) (h.val.deriv s _ hp.2 _ hp.1),
      fderivWithin_of_mem_nhds (Metric.closedBall_mem_nhds_of_mem hp.1),
      _root_.add_apply,_root_.smul_apply,_root_.smul_apply,
      smul_eq_mul,smul_eq_mul,mul_comm (F s p)]
  intro s p hp
  exact derivWithin_const_mul (w p.1) ((h.time s _ hp.1).differentiableOn (by simp) _ hp.2)

lemma second_sum {ι : Type} [Fintype ι] {A : ι → Sample M K m D α → Fn M K}
    (ho : IsOpen U) (h : ∀ i, Second U (A i)) : Second U (fun s p => ∑ i, A i s p) := by
  refine ⟨fun s t ht => ContDiffOn.sum (fun i _ => (h i).space s t ht),
    fun s x hx => ContDiffOn.sum (fun i _ => (h i).time s x hx),
    first_sum (fun i => (h i).val),fun j =>
    (first_sum (fun i => (h i).grad j)).congr ho ?_,(good_sum (fun i => (h i).vel)).congr ?_⟩
  · intro s p hp
    simp only [partialF,dx]
    rw [fderiv_fun_sum (A := fun i x => A i s (x,p.2)) (fun i _ => (h i).val.deriv s _ hp.2 _ hp.1),
      _root_.sum_apply]
  intro s p hp
  simp only [dt]
  rw [derivWithin_fun_sum (A := fun i t => A i s (p.1,t))
    (fun i _ => ((h i).time s _ hp.1).differentiableOn (by simp) _ hp.2)]

lemma sample_pull (h : Change M D z R φ) (ha : 0 < α) (ha' : α < 1) (i : Fin m) :
    Second (Metric.ball z R) (pull φ (fun s : Sample M K m D α => s.f i)) := by
  let A := fun s : Sample M K m D α => s.f i
  have hd : Spatial D A := fun s t ht x hx =>
    (((s.ok i).space t ht).contDiffAt (h.op.mem_nhds hx)).differentiableAt (by simp)
  have hd' (j : Ix M) : Spatial D (partialF j A) := by
    intro s t ht x hx
    have hc := ((s.ok i).space t ht).fderiv_of_isOpen h.op
      (by norm_num : (1:ℕ∞ω) + 1 ≤ 2)
    exact ((hc.clm_apply (contDiffOn_const (c := axisVec M j))).contDiffAt
      (h.op.mem_nhds hx)).differentiableAt (by simp)
  have hv : Good (Metric.ball z R) True (pull φ A) :=
    pull_lower h ha ha' (fun s => (s.ok i).val)
      (fun s => (s.ok i).value_time s.pos s.cv ha ha') hd (fun s => (s.ok i).grad)
  have hg (j : Ix M) : First (Metric.ball z R) (pull φ (partialF j A)) := by
    refine first_pull h ha ha' (hd' j) (pull_lower h ha ha' (fun s => (s.ok i).grad j)
      (fun s => ((s.ok i).inc j).mono (by linarith [s.pos])) (hd' j)
      (fun s k => ((s.ok i).hess k j).size)) ?_
    exact fun k => pull_top h ha (fun s => (s.ok i).hess k j)
  refine ⟨fun s t ht => ((s.ok i).space t ht).comp
    ((h.smooth.mono Metric.ball_subset_closedBall).of_le (by simp)) (fun _ hx => h.mem hx),
    fun s x hx => (s.ok i).time _ (h.mem hx),
    first_pull h ha ha' hd hv (fun j => (hg j).val.weaken),?_,?_⟩
  · intro j
    exact (first_sum (fun k => (hg k).mul h.pos ha ha' (h.factor K j k))).congr
      Metric.isOpen_ball (h.chain hd j)
  exact pull_top (F := fun s : Sample M K m D α => dt M s.I (s.f i)) h ha
    (fun s => (s.ok i).vel)

lemma Second.data (h : Second U F) :
    ∃ C : ℝ, 0 < C ∧ ∀ s, Data M U s.I α (C*s.H) (F s) := by
  obtain ⟨A,hA,hv⟩ := h.val.val
  obtain ⟨B,hB,hg⟩ := uniform_finite (fun i => (h.grad i).val)
  obtain ⟨C,hC,hh⟩ := uniform_finite (fun ij : Ix M × Ix M => (h.grad ij.2).grad ij.1)
  obtain ⟨L,hL,ht⟩ := h.vel
  refine ⟨A+B+C+L,by positivity,fun s => ⟨h.space s,h.time s,
    (hv s).1.mono (mul_le_mul_of_nonneg_right (by linarith) s.pos),?_,?_,
    (ht s).1.mono (mul_le_mul_of_nonneg_right (by linarith) s.pos),?_⟩⟩
  · intro i
    obtain ⟨c,hc,hc'⟩ := hg i
    exact (hc' s).1.mono (mul_le_mul_of_nonneg_right (by linarith) s.pos)
  · intro i j
    obtain ⟨c,hc,hc'⟩ := hh (i,j)
    exact (hc' s).1.mono (mul_le_mul_of_nonneg_right (by linarith) s.pos)
  intro i
  obtain ⟨c,hc,hc'⟩ := hg i
  exact ((hc' s).2 trivial).mono (mul_le_mul_of_nonneg_right (by linarith) s.pos)

lemma HB.restrict_eq (h : HB M D I α H u) (hs : U ⊆ D) (he : EqOn v u (U ×ˢ I)) :
    HB M U I α H v := by
  have hsub : U ×ˢ I ⊆ D ×ˢ I := Set.prod_mono hs Subset.rfl
  exact ⟨h.pos, fun p hp => (congrArg norm (he hp)).le.trans (h.size p (hsub hp)),
    fun p hp q hq => by rw [he hp,he hq]; exact h.diff p (hsub hp) q (hsub hq)⟩

lemma dx_congr (ho : IsOpen U) (he : EqOn v u (U ×ˢ I)) (i : Ix M) :
    EqOn (dx M i v) (dx M i u) (U ×ˢ I) := by
  intro p hp
  have h : (fun x => v (x,p.2)) =ᶠ[𝓝 p.1] fun x => u (x,p.2) := by
    filter_upwards [ho.mem_nhds hp.1] with x hx
    exact he (show (x,p.2) ∈ U ×ˢ I from ⟨hx,hp.2⟩)
  exact DFunLike.congr_fun (h.fderiv_eq (𝕜 := ℝ)) _

lemma Data.restrict_eq (h : Data M D I α H u) (ho : IsOpen U) (hs : U ⊆ D)
    (he : EqOn v u (U ×ˢ I)) : Data M U I α H v := by
  refine ⟨fun t ht => ((h.space t ht).mono hs).congr (fun x hx =>
    he (show (x,t) ∈ U ×ˢ I from ⟨hx,ht⟩)),fun x hx =>
    (h.time x (hs hx)).congr (fun t ht => he (show (x,t) ∈ U ×ˢ I from ⟨hx,ht⟩)),
    h.val.restrict_eq hs he,fun i => (h.grad i).restrict_eq hs (dx_congr ho he i),
    fun i j => (h.hess i j).restrict_eq hs (dx_congr ho (dx_congr ho he j) i),
    h.vel.restrict_eq hs ?_,?_⟩
  · intro p hp
    exact derivWithin_congr (fun t ht => he (show (p.1,t) ∈ U ×ˢ I from ⟨hp.1,ht⟩)) (he hp)
  intro i x hx t ht s hs'
  rw [dx_congr ho he i (show (x,t) ∈ U ×ˢ I from ⟨hx,ht⟩),
    dx_congr ho he i (show (x,s) ∈ U ×ˢ I from ⟨hx,hs'⟩)]
  exact h.inc i x (hs hx) t ht s hs'

theorem pullback (N : Manifold) (V : Type) [RCLike V] (β T : ℝ)
    (ha : 0 < β) (ha' : β < 1) (_hT : 0 < T) : pullbackEstimate N V β T := by
  intro m D ho z R hr φ w hm hφ hw
  have h : Change N D z R φ := ⟨hr,ho,hm,hφ⟩
  have hsum := second_sum Metric.isOpen_ball (fun i =>
    (sample_pull (K := V) h ha ha' i).mul hr ha ha' (hw i))
  obtain ⟨C,hC,hc⟩ := hsum.data
  refine ⟨dataCost N * C,by unfold dataCost; positivity,?_⟩
  intro y r _ hs a b hab _ H hH f hf g he
  let s : Sample N V m D β :=
    ⟨Icc a b,convex_Icc _ _,uniqueDiffOn_Icc hab,H,hH,f,fun i =>
      input_data ho (uniqueDiffOn_Icc hab) hH (hf i)⟩
  rw [mul_assoc]
  exact ((hc s).restrict_eq (v := g) Metric.isOpen_ball hs he).control
    Metric.isOpen_ball s.ud ha

end Calculus
end Charts

theorem chart_control : chartControl := Charts.control_of_pullback Charts.pullback
theorem chart_assembly : chartAssembly := Charts.assembly_of_pullback Charts.pullback

end IndexGeometry.GEO12.Localization
