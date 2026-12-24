import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L211
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LChartLower
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Planar
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LChartLower
open Filter Function Set Topology
open scoped ENNReal

noncomputable section

namespace YeChenExp

open Specs.YeChenExp.L211
open Specs.YeChenExp.LChartLower
open Specs.YeChenExp.LLiftData (LiftAnnulusData liftDisk)
open Specs.YeChenExp.CReturnDef (returnStrip returnRectangle)

open private height_cells_finite baseHeight_strictMono from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
open private annulusBaseHeight_full annulusTime_lt returnRectangle_compact sliceInterpolation
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

open private rectangle_convex from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes

universe u

/-- A point of an effective prefix in the disk would bound the cutoff minimum below. -/
private theorem prefix_avoids {ι : Type u} {l : Filter ι} {param : ℂ}
    {r : ι → ℝ} {d : ι → ℕ} {D : ι → Set ℂ}
    (hr : ∀ᶠ i in l, 0 < r i)
    (hsmall : Tendsto (fun i => Specs.YeChenExp.Exp.b param (d i) / ENNReal.ofReal (r i)) l (𝓝 0))
    (hlower : ∃ ε > (0 : ℝ), ∀ᶠ i in l,
      ∀ z ∈ D i, ∀ j ≤ d i, ε * r i ≤ ‖((Specs.YeChenExp.Exp.f param)^[j]) z‖) :
    ∀ t : ι → ℕ,
      (∃ δ > (0 : ℝ), ∀ᶠ i in l, ENNReal.ofReal (δ * r i) ≤ Specs.YeChenExp.Exp.b param (t i)) →
      ∀ᶠ i in l, ∀ j ≤ t i, Specs.YeChenExp.Exp.a param j ∉ D i := by
  intro t ht
  obtain ⟨δ, hδ, ht⟩ := ht
  obtain ⟨ε, hε, hlower⟩ := hlower
  let η := min δ ε
  have hη : 0 < η := lt_min hδ hε
  have hlt := hsmall.eventually_lt_const (show (0 : ℝ≥0∞) < ENNReal.ofReal η by positivity)
  filter_upwards [hr, ht, hlower, hlt] with i hri hti hli hsi
  have hn : ENNReal.ofReal (r i) ≠ 0 := by positivity
  have hbound : Specs.YeChenExp.Exp.b param (d i) < ENNReal.ofReal (η * r i) := by
    rw [ENNReal.ofReal_mul hη.le]
    exact (ENNReal.div_lt_iff (Or.inl hn) (Or.inl ENNReal.ofReal_ne_top)).mp hsi
  intro j hj hz
  by_cases hj0 : j = 0
  · subst j
    have h := hli (Specs.YeChenExp.Exp.a param 0) hz 0 (Nat.zero_le _)
    have hpos : 0 < ε * r i := mul_pos hε hri
    simp [Specs.YeChenExp.Exp.a, hpos.not_ge] at h
  have hprefix : ENNReal.ofReal (η * r i) ≤ Specs.YeChenExp.Exp.b param j :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left ..) hri.le)).trans
      (hti.trans (b_antitone param hj))
  have hjd : j ≤ d i := by
    by_contra! hjd
    exact (hbound.not_ge (hprefix.trans (b_antitone param hjd.le)))
  refine hbound.not_ge (Finset.le_inf fun k hk => ?_)
  have hkd : k ≤ d i := (Finset.mem_Icc.mp hk).2
  by_cases hkj : k ≤ j
  · exact hprefix.trans (Finset.inf_le (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hkj⟩))
  · have heq : ((Specs.YeChenExp.Exp.f param)^[k - j]) (Specs.YeChenExp.Exp.a param j) = Specs.YeChenExp.Exp.a param k := by
      rw [Specs.YeChenExp.Exp.a, Specs.YeChenExp.Exp.a, ← iterate_add_apply, Nat.sub_add_cancel (le_of_not_ge hkj)]
    have h := hli _ hz (k - j) (by omega)
    rw [heq] at h
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right (min_le_right ..) hri.le).trans h)

/-- The connected spherical complement of a puzzle piece cannot enter a bounded
component cut off by a curve contained in the piece. -/
private theorem disk_in_piece {param : ℂ} {Γ : Set ℂ} {n : ℕ}
    {H X : ℝ} {Φ : ℝ → AddCircle H → ℂ} (hΓ : PuzzleBoundary param Γ)
    [Fact (0 < H)] (hΦ : Continuous (Φ X)) (havoid : range (Φ X) ⊆ (puzzleBoundaryAt param Γ n)ᶜ) :
    ∃ z, PuzzlePieceDefined param Γ n z ∧
      annulusInnerDisk Φ X ⊆ puzzlePiece param Γ n z := by
  let z := Φ X 0
  let P := puzzlePiece param Γ n z
  have hz : z ∈ range (Φ X) := mem_range_self 0
  have hd : PuzzlePieceDefined param Γ n z := havoid hz
  have hKP : range (Φ X) ⊆ P :=
    (isConnected_range hΦ).isPreconnected.subset_connectedComponentIn hz havoid
  obtain ⟨hP, hsc, _⟩ := puzzlePiece_domain hΓ hd
  refine ⟨z, hd, fun w hw => ?_⟩
  by_contra hwP
  let B := connectedComponentIn (range (Φ X))ᶜ w
  have hB : IsOpen B := (isCompact_range hΦ).isClosed.isOpen_compl.connectedComponentIn
  have hfront : frontier B ⊆ range (Φ X) := by
    intro v hv
    by_contra hnot
    let B' := connectedComponentIn (range (Φ X))ᶜ v
    have ho : IsOpen B' := (isCompact_range hΦ).isClosed.isOpen_compl.connectedComponentIn
    have hv' : v ∈ B' := mem_connectedComponentIn hnot
    obtain ⟨u, hu, huB⟩ := mem_closure_iff.mp (frontier_subset_closure hv) B' ho hv'
    have he : B = B' := (connectedComponentIn_eq huB).trans (connectedComponentIn_eq hu).symm
    exact hv.2 (hB.interior_eq.symm ▸ (he.symm ▸ hv'))
  let E := (D12Complex.sphereFinite '' P)ᶜ
  have hE : IsConnected E := (simplyConnected_iff_sphericalComplement_connected P hP).mp hsc
  let S := D12Complex.sphereFinite '' B
  let C := D12Complex.sphereFinite '' closure B
  have hem : Topology.IsOpenEmbedding D12Complex.sphereFinite := OnePoint.isOpenEmbedding_coe
  have hS : IsOpen S := hem.isOpenMap _ hB
  have hC : IsClosed C := (hw.2.isCompact_closure.image hem.continuous).isClosed
  have hSE : E ⊆ S ∪ Cᶜ := by
    intro v hv
    by_cases hvC : v ∈ C
    · obtain ⟨w', hw', rfl⟩ := hvC
      left
      refine ⟨w', ?_, rfl⟩
      by_contra hn
      exact hv ⟨w', hKP (hfront ⟨hw', by rwa [hB.interior_eq]⟩), rfl⟩
    · exact Or.inr hvC
  have hdis : Disjoint S Cᶜ := disjoint_compl_right_iff_subset.mpr (image_mono subset_closure)
  rcases hE.isPreconnected.subset_or_subset hS hC.isOpen_compl hdis hSE with hh | hh
  · have hi : D12Complex.sphereInfty ∈ E := by simp [E, D12Complex.sphereFinite, D12Complex.sphereInfty]
    simpa [S, D12Complex.sphereFinite, D12Complex.sphereInfty] using hh hi
  · have hw' : D12Complex.sphereFinite w ∈ E := by
      rintro ⟨v, hv, he⟩
      exact hwP (hem.injective he ▸ hv)
    exact hh hw' ⟨w, subset_closure (mem_connectedComponentIn hw.1), rfl⟩

private theorem point_on_slice {f chart : ℂ → ℂ} {U V : Set ℂ}
    {p q : ℕ} {a b X : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (y : AddCircle (returnHeight p q a b)) :
    ∃ j : ℤ, ∃ v ∈ Icc 0 (annulusSliceHeight p q a b j),
      annulusPhi f chart U V p q a b X y = annulusSliceMap f chart U V p q a b j X v := by
  obtain ⟨hH, hcells⟩ := height_cells_finite hp hq ha hb
  obtain ⟨j, v, hj, hv, hy⟩ := hcells y
  let B := annulusBaseHeight p q a b
  have hmono := baseHeight_strictMono (p := p) (q := q) ha hb
  have hstep : B ((j : ℤ) + 1) - B j = annulusSliceHeight p q a b j :=
    annulusBaseHeight_succ ..
  have hv' : B j + v ∈ Ico (B j) (B ((j : ℤ) + 1)) :=
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hmin : 0 ≤ B j := by simpa [B] using hmono.monotone (show (0 : ℤ) ≤ j by omega)
  have hmax : B ((j : ℤ) + 1) ≤ returnHeight p q a b := by
    rw [← annulusBaseHeight_full hp hq a b]
    exact hmono.monotone (show (j : ℤ) + 1 ≤ (returnSliceCount p q : ℤ) by omega)
  refine ⟨j, v, ⟨hv.1, hv.2.le⟩, ?_⟩
  rw [← hy, annulusPhi_on_slice ha hb hH hj ⟨by linarith [hv.1], hv'.2.trans_le hmax⟩ hv',
    add_sub_cancel_left]

private theorem section_in_compact_slices {ι : Type u} {l : Ultrafilter ι}
    {param : ℂ} {μ : ℂ → ℂ} {r : ι → ℝ} {I : Set ℝ} {chart : ι → ℂ → ℂ}
    {p q : ι → ℕ} {a b α γ X σ : ℝ} {U V : Set ℂ}
    {c : ι → ℂ} {φ ψ : ι → ℂ → ℂ}
    (h : LiftAnnulusData l param μ r I chart p q a b α γ X σ U V c φ ψ) :
    ∃ K, IsCompact K ∧ K ⊆ returnStrip I ∧
      ∀ᶠ i in l.toFilter, ∀ y : AddCircle (returnHeight (p i) (q i) a b),
        ∃ t < returnTime (p i) (q i), ∃ Z ∈ K,
          annulusPhi (Specs.YeChenExp.Exp.f param) (chart i) U V (p i) (q i) a b X y =
            ((Specs.YeChenExp.Exp.f param)^[t]) (chart i Z) := by
  obtain ⟨_, _, _, hret, hinterval, _, hX, _, _, _, hforward, hback, _⟩ := h
  obtain ⟨_, _, hI, _, _, ha, hb, hpq, _, _, _, _⟩ := hret
  have hXI : X ∈ I := hinterval.2 hX
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hI X hXI
  let e := η / 2
  have he : 0 < e := half_pos hη
  let K := returnRectangle (X - e) (X + e) (-e) (max a b + e)
  have hKs : K ⊆ returnStrip I := by
    intro w hw
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hw' := hw.1
    dsimp [e] at hw'
    constructor <;> linarith [hw'.1, hw'.2]
  refine ⟨K, returnRectangle_compact .., hKs, ?_⟩
  have hmark : (X : ℂ) ∈ Complex.ofReal '' Icc α γ := mem_image_of_mem _ hX
  have hfw := (Metric.tendstoUniformlyOn_iff.mp hforward) e he
  have hbw := (Metric.tendstoUniformlyOn_iff.mp hback) e he
  filter_upwards [hpq, hfw, hbw] with i hi hf hbck
  have hcenter (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ max a b) (W : ℂ)
      (hw : dist W ((X : ℂ) + (s : ℂ) * Complex.I) < e) : W ∈ K := by
    rw [dist_eq_norm] at hw
    have hre := (Complex.abs_re_le_norm _).trans_lt hw
    have him := (Complex.abs_im_le_norm _).trans_lt hw
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at hre him
    obtain ⟨hr₁, hr₂⟩ := abs_lt.mp hre
    obtain ⟨hi₁, hi₂⟩ := abs_lt.mp him
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  intro y
  obtain ⟨j, v, hv, hslice⟩ := point_on_slice hi.1 hi.2 ha hb y
  refine ⟨annulusTime (p i) (q i) j, annulusTime_lt (Nat.add_pos_left hi.1 _) j,
    annulusSliceCoordinate (Specs.YeChenExp.Exp.f param) (chart i) U V (p i) (q i) a b j X v, ?_, hslice⟩
  have h0 : (X : ℂ) ∈ K :=
    hcenter 0 le_rfl (ha.le.trans (le_max_left ..)) _ (by simpa using he)
  have h1 : annulusTransition (Specs.YeChenExp.Exp.f param) (chart i) U V (p i) (q i) j X ∈ K := by
    unfold annulusTransition Specs.YeChenExp.CAnnulusDef.annulusTransition
    split
    · exact hcenter a ha.le (le_max_left ..) _ (by simpa [dist_comm] using hf _ hmark)
    · exact hcenter b hb.le (le_max_right ..) _ (by simpa [dist_comm] using hbck _ hmark)
  have hpos : 0 < annulusSliceHeight (p i) (q i) a b j := by
    unfold annulusSliceHeight Specs.YeChenExp.CAnnulusDef.annulusSliceHeight
    split <;> assumption
  rw [sliceInterpolation, add_comm, ← AffineMap.lineMap_apply_module']
  exact (rectangle_convex ..).lineMap_mem h0 h1
    ⟨div_nonneg hv.1 hpos.le, (div_le_one hpos).mpr hv.2⟩

private theorem depth_piece_eventually {ι : Type u} {l : Ultrafilter ι} {param : ℂ}
    {μ : ℂ → ℂ} {Γ : Set ℂ} {r : ι → ℝ} {I : Set ℝ} {chart : ι → ℂ → ℂ}
    {p q : ι → ℕ} {a b α γ X σ : ℝ} {U V : Set ℂ}
    {c : ι → ℂ} {φ ψ : ι → ℂ → ℂ}
    (h : LiftAnnulusData l param μ r I chart p q a b α γ X σ U V c φ ψ)
    (hΓ : PuzzleBoundary param Γ)
    (hchart : ∀ K : Set ℂ, IsCompact K → K ⊆ returnStrip I →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l.toFilter, ∀ Z ∈ K, ‖chart i Z‖ ≤ C * r i) :
    ∀ᶠ i in l.toFilter, ∃ z, PuzzlePieceDefined param Γ (returnTime (p i) (q i)) z ∧
      liftDisk (Specs.YeChenExp.Exp.f param) (chart i) U V (p i) (q i) a b X ⊆
        puzzlePiece param Γ (returnTime (p i) (q i)) z := by
  obtain ⟨K, hK, hKI, hslices⟩ := section_in_compact_slices h
  obtain ⟨_, _, hr, hret, _, _, hX, _, _, _, _, _, hemb⟩ := h
  obtain ⟨_, _, hI, _, hord, ha, hb, hpq, hfamily, hp, hq, _⟩ := hret
  have h2 := returnMultiple_converges l (Specs.YeChenExp.Exp.f param) I chart p q a b hI hord hfamily hp hq 2
  obtain ⟨x₀, x₁, y₀, y₁, hRS, _, _, hdom, _⟩ := h2 hK hKI
  let R := returnRectangle x₀ x₁ y₀ y₁
  obtain ⟨C, hC, hchart⟩ := hchart R (returnRectangle_compact ..) hRS
  have hzero : (0 : ℂ) ∈ Γᶜ := hΓ.2.2.2.2.1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΓ.2.2.1.isOpen_compl 0 hzero
  have hr' := hr.eventually_lt_const (div_pos hδ hC)
  filter_upwards [hpq, hemb, hslices, hdom, hchart, hr'] with i hi he hs hd hc hri
  let Φ := annulusPhi (Specs.YeChenExp.Exp.f param) (chart i) U V (p i) (q i) a b
  have hins : Continuous (fun y : AddCircle (returnHeight (p i) (q i) a b) =>
      ((⟨X, hX⟩ : Icc α γ), y)) := continuous_const.prodMk continuous_id
  have hΦ : Continuous (Φ X) := by
    simpa only [Function.comp_def, Specs.YeChenExp.CAnnulusDef.annulusCylinderMap, Φ, annulusPhi]
      using he.2.2.2.1.continuous.comp hins
  let : Fact (0 < returnHeight (p i) (q i) a b) := ⟨(height_cells_finite hi.1 hi.2 ha hb).1⟩
  apply disk_in_piece hΓ hΦ
  rintro w ⟨y, rfl⟩
  obtain ⟨t, ht, Z, hZ, hy⟩ := hs y
  intro hw
  let T := returnTime (p i) (q i)
  change ((Specs.YeChenExp.Exp.f param)^[T]) (Φ X y) ∈ Γ at hw
  -- After a further `T - t` steps the point is on the second full return of the chart.
  have hw' := (hΓ.2.2.2.1.iterate (T - t)) hw
  change Φ X y = _ at hy
  rw [hy, ← iterate_add_apply, ← iterate_add_apply,
    show T - t + T + t = 2 * T by omega] at hw'
  obtain ⟨hM, hEq⟩ := returnMap_spec (hd hZ)
  rw [← hEq] at hw'
  have hmem : chart i (returnMap (Specs.YeChenExp.Exp.f param) (chart i) (interior R) (2 * T) Z) ∈
      Metric.ball 0 δ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (hc _ (interior_subset hM)).trans_lt (by
      have := (lt_div_iff₀ hC).mp hri
      rwa [mul_comm] at this)
  exact hball hmem hw'

private theorem location_of_bounds {ι : Type u} {l : Ultrafilter ι}
    {param : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {r : ι → ℝ} {I : Set ℝ} {chart : ι → ℂ → ℂ}
    {p q d : ι → ℕ} {a b α γ X σ : ℝ} {U V : Set ℂ}
    {c : ι → ℂ} {φ ψ : ι → ℂ → ℂ}
    (h : LiftAnnulusData l param μ r I chart p q a b α γ X σ U V c φ ψ)
    (hΓ : PuzzleBoundary param Γ)
    (hchart : ∀ K : Set ℂ, IsCompact K → K ⊆ returnStrip I →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l.toFilter, ∀ Z ∈ K, ‖chart i Z‖ ≤ C * r i)
    (hsmall : Tendsto (fun i => Specs.YeChenExp.Exp.b param (d i) / ENNReal.ofReal (r i)) l.toFilter (𝓝 0))
    (hbounds : InitialIterateBounds l param Γ r (returnStrip I) chart p q d U V a b X) :
    InnerDiskLocation l param Γ r chart p q U V a b X := by
  obtain ⟨_, ⟨C₁, hC₁, C₂, hC₂, hb⟩, hlower⟩ := hbounds
  refine ⟨depth_piece_eventually h hΓ hchart, ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩,
    prefix_avoids h.2.1 hsmall hlower⟩
  have hrec : Specs.YeChenExp.Exp.Recurs param := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    have hr := h.2.2.1
    have hrE : Tendsto (fun i => ENNReal.ofReal (r i)) l.toFilter (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hr
    obtain ⟨i, hpos, hri, hs⟩ :=
      (h.2.1.and ((hrE.eventually_lt_const hε).and
        (hsmall.eventually_lt_const (by simp : (0 : ℝ≥0∞) < 1)))).exists
    have hb₀ : Specs.YeChenExp.Exp.b param (d i) < ENNReal.ofReal (r i) := by
      have hs' := (ENNReal.div_lt_iff
        (Or.inl (ENNReal.ofReal_pos.mpr hpos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mp hs
      simpa using hs'
    exact eventually_atTop.mpr ⟨d i, fun n hn =>
      (b_antitone param hn).trans (hb₀.trans hri).le⟩
  filter_upwards [hb] with i hi
  refine ⟨recurs_centralOrbitAvoids hΓ hrec _, hi.1.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hi.2 hC₁.le

theorem parabolic_innerDisk_location_conditional
    (hlower : parabolic_initial_iterate_bounds_type.{u}) :
    parabolic_innerDisk_location_type.{u} := by
  intro ι l param μ Γ r chart p q d mark P Pinv a b α γ X U V c φ ψ h hΓ
  have hb := hlower h hΓ
  obtain ⟨hann, e, F, hF, hpara⟩ := h
  obtain ⟨hcomponent, hpair, _, hform, _⟩ := hpara
  have hsmall : Tendsto (fun i => Specs.YeChenExp.Exp.b param (d i) / ENNReal.ofReal (r i)) l.toFilter (𝓝 0) := by
    rw [← hF, Ultrafilter.coe_map, Filter.tendsto_map'_iff]
    exact hcomponent.2.2.2.2.2.1
  have hformula : ∀ᶠ i in l.toFilter, ∀ Z ∈ returnStrip (Ioi 0),
      chart i Z = (r i : ℂ) * P Z := by
    rw [← hF, Ultrafilter.coe_map, Filter.eventually_map]
    exact hform
  refine location_of_bounds hann hΓ ?_ hsmall hb
  intro K hK hKS
  have hnorm : ContinuousOn (fun Z => ‖P Z‖) K :=
    (fun Z hZ => (hpair.1.2 Z (hKS hZ)).continuousAt.continuousWithinAt.norm)
  obtain ⟨M, hM⟩ := hK.bddAbove_image hnorm
  refine ⟨max 1 M, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  filter_upwards [hann.2.1, hformula] with i hri hi
  intro Z hZ
  rw [hi Z (hKS hZ), norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hri, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hM (mem_image_of_mem _ hZ)).trans (le_max_right ..)) hri.le

theorem affine_innerDisk_location_conditional
    (hlower : affine_initial_iterate_bounds_type.{u}) :
    affine_innerDisk_location_type.{u} := by
  intro ι l param μ Γ r chart p q ζ ξ Z₀ s a b α γ X σ U V c φ ψ h hΓ
  have hb := hlower h hΓ
  obtain ⟨hann, haff⟩ := h
  obtain ⟨⟨⟨M, hM, hζ⟩, _⟩, hs, hform, hsmall, _⟩ := haff
  refine location_of_bounds hann hΓ ?_ hsmall hb
  intro K hK _
  obtain ⟨N, hN⟩ := hK.bddAbove_image (continuous_norm.continuousOn (s := K))
  let B := max 0 N
  refine ⟨M + B, add_pos_of_pos_of_nonneg hM (le_max_left ..), ?_⟩
  have hs' := hs.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hann.2.1, hζ, hform, hs'] with i hri hζi hi hsi
  intro Z hZ
  have hz : ‖Z‖ ≤ B := (hN (mem_image_of_mem _ hZ)).trans (le_max_right ..)
  rw [hi.2.2 Z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hri, mul_comm]
  apply mul_le_mul_of_nonneg_right _ hri.le
  calc
    ‖ζ i + (s i : ℂ) * ξ i * Z‖ ≤ ‖ζ i‖ + ‖(s i : ℂ) * ξ i * Z‖ := norm_add_le ..
    _ ≤ M + B := by
      rw [norm_mul, norm_mul, hi.2.1, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hi.1]
      exact add_le_add (by simpa using hζi) ((mul_le_of_le_one_left (norm_nonneg _) hsi.le).trans hz)

end YeChenExp

universe v8_closure_cc1ab3be18f353e4_u0
theorem _root_.«YeChenExp».«affine_innerDisk_location» : _root_.«Specs».«YeChenExp».«L211».«affine_innerDisk_location_type».{v8_closure_cc1ab3be18f353e4_u0} :=
  @_root_.«YeChenExp».«affine_innerDisk_location_conditional».{v8_closure_cc1ab3be18f353e4_u0} (@_root_.«YeChenExp».«affine_initial_iterate_bounds».{v8_closure_cc1ab3be18f353e4_u0})
theorem _root_.«YeChenExp».«parabolic_innerDisk_location» : _root_.«Specs».«YeChenExp».«L211».«parabolic_innerDisk_location_type».{v8_closure_cc1ab3be18f353e4_u0} :=
  @_root_.«YeChenExp».«parabolic_innerDisk_location_conditional».{v8_closure_cc1ab3be18f353e4_u0} (@_root_.«YeChenExp».«parabolic_initial_iterate_bounds».{v8_closure_cc1ab3be18f353e4_u0})
