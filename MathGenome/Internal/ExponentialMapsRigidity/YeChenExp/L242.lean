import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L242
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L241
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CExclude
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CClosest
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function Metric Set Asymptotics
open scoped Topology
open Specs.YeChenExp.L242
open Specs.YeChenExp.CAnnulus (AnnulusChartOn)
open Specs.YeChenExp.CNesting (AnnulusNestingOn)

namespace YeChenExp

open private height_cells height_cells_finite sliceHeight_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
open private annulusTime_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices
open private section_sides from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
open private section_in_chart from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CExclude

private theorem recordDirection_norm {α ε : ℝ} {w ξ : ℂ}
    (hα : 0 < α) (hε : ε = 1 ∨ ε = -1) (hw : ‖w‖ = α)
    (hξ : ξ = (ε : ℂ) * (w / (α : ℂ))) : ‖ξ‖ = 1 := by
  rw [hξ, norm_mul, norm_div, hw, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hα, div_self hα.ne', mul_one]
  rcases hε with rfl | rfl <;> norm_num

private theorem recordChart_avoidsZero {ι : Type} {l : Filter ι} {α ε : ℝ}
    {r s : ι → ℝ} {w ξ : ι → ℂ}
    (hα : 0 < α) (hε : ε = 1 ∨ ε = -1) (hs : Tendsto s l (𝓝 0))
    (hcoord : ∀ᶠ i in l, 0 < r i ∧ 0 < s i ∧ ‖w i‖ = α ∧
      ξ i = (ε : ℂ) * (w i / (α : ℂ))) :
    ∀ R > (0 : ℝ), ∀ᶠ i in l, ∀ z : ℂ, ‖z‖ ≤ R →
      recordChart (r i) (s i) (w i) (ξ i) z ≠ 0 := by
  intro R hR
  have hsmall : ∀ᶠ i in l, s i < α / R := hs.eventually (Iio_mem_nhds (div_pos hα hR))
  filter_upwards [hcoord, hsmall] with i hi hsi z hz
  have hr : (r i : ℂ) ≠ 0 := by exact_mod_cast hi.1.ne'
  have hξ := recordDirection_norm hα hε hi.2.2.1 hi.2.2.2
  change (r i : ℂ) * (w i + (s i : ℂ) * ξ i * z) ≠ 0
  refine mul_ne_zero hr fun h => ?_
  have he : (s i : ℂ) * ξ i * z = -w i := eq_neg_of_add_eq_zero_right h
  have hn := congrArg norm he
  rw [norm_mul, norm_mul, hξ, mul_one, norm_neg, hi.2.2.1,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hi.2.1] at hn
  exact ((mul_le_mul_of_nonneg_left hz hi.2.1.le).trans_lt
    ((lt_div_iff₀ hR).mp hsi)).ne hn

private theorem recordChart_avoidsRectangles {ι : Type} {l : Filter ι} {α ε : ℝ}
    {r s : ι → ℝ} {w ξ : ι → ℂ}
    (hα : 0 < α) (hε : ε = 1 ∨ ε = -1) (hs : Tendsto s l (𝓝 0))
    (hcoord : ∀ᶠ i in l, 0 < r i ∧ 0 < s i ∧ ‖w i‖ = α ∧
      ξ i = (ε : ℂ) * (w i / (α : ℂ))) :
    ∀ u v t d : ℝ, returnRectangle u v t d ⊆ returnStrip univ →
      ∀ᶠ i in l, ∀ z ∈ returnRectangle u v t d, recordChart (r i) (s i) (w i) (ξ i) z ≠ 0 := by
  intro u v t d _
  let R := |u| + |v| + |t| + |d| + 1
  filter_upwards [recordChart_avoidsZero hα hε hs hcoord R (by dsimp [R]; positivity)]
    with i hi z hz
  apply hi
  have hre : |z.re| ≤ |u| + |v| := abs_le.mpr
    ⟨by linarith [hz.1.1, neg_abs_le u, abs_nonneg v],
     by linarith [hz.1.2, le_abs_self v, abs_nonneg u]⟩
  have him : |z.im| ≤ |t| + |d| := abs_le.mpr
    ⟨by linarith [hz.2.1, neg_abs_le t, abs_nonneg d],
     by linarith [hz.2.2, le_abs_self d, abs_nonneg t]⟩
  dsimp [R]
  linarith [Complex.norm_le_abs_re_add_abs_im z]

private theorem annulusPhi_zero {f chart : ℂ → ℂ} {U V : Set ℂ}
    {p q : ℕ} {a b : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    annulusPhi f chart U V p q a b x (↑(0 : ℝ)) = chart (x : ℂ) := by
  obtain ⟨hH, hc⟩ := height_cells_finite hp hq ha hb
  obtain ⟨j, v, hj, _, _⟩ := hc (↑(0 : ℝ))
  have hB := annulusBaseHeight_succ p q a b 0
  rw [annulusBaseHeight_zero, sub_zero, zero_add] at hB
  have he : 0 < annulusSliceHeight p q a b 0 := by
    exact (lt_min ha hb).trans_le (sliceHeight_bounds p q a b 0).1
  have h := annulusPhi_on_slice (f := f) (chart := chart) (U := U) (V := V)
    (x := x) (j := 0) ha hb hH (lt_of_le_of_lt (Nat.zero_le j) hj)
    ⟨le_rfl, hH⟩ (by simp only [Nat.cast_zero, annulusBaseHeight_zero, zero_add]; exact ⟨le_rfl, hB ▸ he⟩)
  rw [h]
  simp [Specs.YeChenExp.CAnnulusDef.annulusSliceMap,
    Specs.YeChenExp.CAnnulusDef.annulusSliceCoordinate, annulusBaseHeight_zero,
    Specs.YeChenExp.CAnnulusDef.annulusIterateChart, Specs.YeChenExp.CAnnulusDef.annulusTime]

private theorem recordAnnulus_exists {ι : Type} {l : Ultrafilter ι}
    {f : ℂ → ℂ} {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b A B : ℝ}
    (hData : ReturnData l f univ chart p q a b) (hAB : A ≤ B) :
    ∃ (U V : ι → Set ℂ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      RecordAnnulusOn l f chart p q a b A B σ U V := by
  obtain ⟨U, V, σ, hσ, hn, hch, _, _⟩ := annulus hData ⟨hAB, subset_univ _⟩
  have hzero (i : ι) : ((0 : ℕ) : ℝ) ≤ 1 * (returnTime (p i) (q i) : ℝ) := by
    simp
  refine ⟨U, V, σ, hσ, ?_, ?_⟩
  · filter_upwards [hn 1 zero_lt_one, hData.2.2.2.2.2.2.2.1] with i hi ht
    refine ⟨by simpa only [iterate_zero] using hi 0 (hzero i), ?_⟩
    exact fun x _ => annulusPhi_zero ht.1 ht.2 hData.2.2.2.2.2.1 hData.2.2.2.2.2.2.1 x
  · intro x hx u v hu huv hv R hR η hη
    filter_upwards [hch A B Subset.rfl x hx 1 zero_lt_one u v hu huv hv R hR η hη] with i hi
    intro j
    simpa only [iterate_zero, id_eq] using hi 0 (hzero i) j

private theorem annulus_minimizer {ι : Type} {l : Ultrafilter ι}
    {f : ℂ → ℂ} {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b A B σ X : ℝ}
    {U V : ι → Set ℂ}
    (hData : ReturnData l f univ chart p q a b)
    (hAnn : RecordAnnulusOn l f chart p q a b A B σ U V) (hX : X ∈ Ioo A B) :
    let Φ := fun i => annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
    let Ξ := fun i => annulusIterateChart f (chart i) (p i) (q i)
    ∃ (M : ℝ) (j : ι → ℤ) (Z : ι → ℂ), ∀ᶠ i in l.toFilter,
      ‖Z i‖ ≤ M ∧ Ξ i (j i) (Z i) ∈ annulusCrossSection (Φ i) X ∧
      ∀ z ∈ annulusCrossSection (Φ i) X, ‖Ξ i (j i) (Z i)‖ ≤ ‖z‖ := by
  intro Φ Ξ
  obtain ⟨hf, _, hIo, hIne, hIord, ha, hb, hpos, hcharts, hp, hq, _⟩ := hData
  let u := (A + X) / 2
  let v := (X + B) / 2
  let R := max a b + 2
  let η := min 1 (min ((X - u) / 2) ((v - X) / 2))
  let K := returnRectangle u v (-R) R
  have hu : A < u := by dsimp [u]; linarith [hX.1]
  have hv : v < B := by dsimp [v]; linarith [hX.2]
  have huv : u ≤ v := by dsimp [u,v]; linarith [hX.1, hX.2]
  have hR : 0 < R := by dsimp [R]; linarith [le_max_left a b]
  have hη : 0 < η := lt_min zero_lt_one (lt_min (by dsimp [u]; linarith [hX.1])
    (by dsimp [v]; linarith [hX.2]))
  have hη₁ : η ≤ 1 := min_le_left ..
  have huη : u + η ≤ X := by
    have : η ≤ (X - u) / 2 := (min_le_right ..).trans (min_le_left ..)
    linarith
  have hvη : X + η ≤ v := by
    have : η ≤ (v - X) / 2 := (min_le_right ..).trans (min_le_right ..)
    linarith
  have hx' := Ioo_subset_Icc_self hX
  have hH := returnHeight_tendsto l p q a b ha hb
    (returnSliceCount_tendsto l f univ chart p q a b hIo hIne hIord ha hb hpos hcharts hp hq)
  have hHlarge := (tendsto_atTop.mp hH) (2 * (R + η) + 1)
  let M := |u| + |v| + R
  have he : ∀ᶠ i in l.toFilter, ∃ j : ℤ, ∃ Z : ℂ,
      ‖Z‖ ≤ M ∧ Ξ i j Z ∈ annulusCrossSection (Φ i) X ∧
      ∀ z ∈ annulusCrossSection (Φ i) X, ‖Ξ i j Z‖ ≤ ‖z‖ := by
    filter_upwards [hAnn.1, hAnn.2 X hX u v hu huv hv R hR η hη, hpos, hHlarge,
      hcharts u v (-R) R (fun _ _ => mem_univ _)] with i hn hch ht hHi ⟨W, hKW, hWhol⟩
    obtain ⟨hHi', hCells⟩ := height_cells ht.1 ht.2 ha hb
    let : Fact (0 < returnHeight (p i) (q i) a b) := ⟨hHi'⟩
    have hEmb : Topology.IsEmbedding (annulusCylinderMap (Φ i) A B) := hn.1.1
    have hCont : Continuous (Φ i X) :=
      hEmb.continuous.comp (continuous_const.prodMk continuous_id :
        Continuous fun y => ((⟨X, hx'⟩ : Icc A B), y))
    obtain ⟨m, hm, hmin⟩ := (isCompact_range hCont).exists_isMinOn (range_nonempty _)
      continuous_norm.continuousOn
    obtain ⟨y, hy⟩ := hm
    obtain ⟨j, z, hz, hy'⟩ := hCells y
    have hzmax := hz.2.le.trans (sliceHeight_bounds (p i) (q i) a b j).2
    have hΞ : ContinuousOn (Ξ i j) K :=
      ((hf.iterate _).continuous.comp_continuousOn
        (fun z hz => (hWhol.1.2 z (hKW hz)).continuousAt.continuousWithinAt))
    obtain ⟨Z, hZ, heq⟩ := section_in_chart hx' huη hvη hη (by linarith)
      hEmb hΞ (hch j) (by dsimp [R]; linarith [hz.1, le_max_left a b])
      (by dsimp [R]; linarith)
    rw [hy', hy] at heq
    refine ⟨j, Z, ?_, heq ▸ (show m ∈ annulusCrossSection (Φ i) X from ⟨y,hy⟩), ?_⟩
    · have hre : |Z.re| ≤ |u| + |v| := abs_le.mpr
        ⟨by linarith [hZ.1.1, neg_abs_le u, abs_nonneg v],
         by linarith [hZ.1.2, le_abs_self v, abs_nonneg u]⟩
      exact (Complex.norm_le_abs_re_add_abs_im Z).trans (add_le_add hre (abs_le.mpr hZ.2))
    · rw [heq]
      exact fun z hz => hmin hz
  classical
  let j (i : ι) : ℤ := if h : ∃ j : ℤ, ∃ Z : ℂ,
      ‖Z‖ ≤ M ∧ Ξ i j Z ∈ annulusCrossSection (Φ i) X ∧
      ∀ z ∈ annulusCrossSection (Φ i) X, ‖Ξ i j Z‖ ≤ ‖z‖ then h.choose else 0
  have hj : ∀ᶠ i in l.toFilter, ∃ Z : ℂ,
      ‖Z‖ ≤ M ∧ Ξ i (j i) Z ∈ annulusCrossSection (Φ i) X ∧
      ∀ z ∈ annulusCrossSection (Φ i) X, ‖Ξ i (j i) Z‖ ≤ ‖z‖ := by
    filter_upwards [he] with i hi
    simpa only [j, dite_eq_left hi] using hi.choose_spec
  let Z (i : ι) : ℂ := if h : ∃ Z : ℂ,
      ‖Z‖ ≤ M ∧ Ξ i (j i) Z ∈ annulusCrossSection (Φ i) X ∧
      ∀ z ∈ annulusCrossSection (Φ i) X, ‖Ξ i (j i) Z‖ ≤ ‖z‖ then h.choose else 0
  exact ⟨M, j, Z, hj.mono fun i hi => by simpa only [Z, dite_eq_left hi] using hi.choose_spec⟩

theorem recordAnnulusOrientation : recordAnnulusOrientation_type := by
  intro ι l c α ε r s w ξ p q a b A B σ U V hc hα hε hA hB hσ hs hcoord hbound chart hData hAnn
  by_contra hne
  have hop : σ = -ε := by
    rcases hσ with h | h <;> rcases hε with h' | h' <;> simp_all
  have hX : σ ∈ Ioo A B := by
    rcases hσ with h | h <;> rw [h] <;> constructor <;> linarith
  let Φ := fun i => annulusPhi (f c) (chart i) (U i) (V i) (p i) (q i) a b
  let Ξ := fun i => annulusIterateChart (f c) (chart i) (p i) (q i)
  have hInterval : IsAnnulusInterval univ A B := ⟨by linarith, subset_univ _⟩
  have hn := hAnn.1.mono fun i hi => hi.1
  have hAvoid := recordChart_avoidsRectangles hα hε hs hcoord
  have hout : ∀ᶠ i in l.toFilter, (0 : ℂ) ∉ closure (annulusInnerDisk (Φ i) σ) :=
    (annulus_exclusion hc hData hInterval hX hAvoid hn (hAnn.2 σ hX)).1 rfl
  have hO (R : ℝ) (hR : 0 < R) :
      ∀ᶠ i in l.toFilter, ∀ j : ℤ, (0 : ℂ) ∉ Ξ i j '' ball 0 R := by
    filter_upwards [recordChart_avoidsZero hα hε hs hcoord R hR] with i hi j
    rintro ⟨z, hz, he⟩
    change (f c)^[annulusTime (p i) (q i) j] (chart i z) = 0 at he
    by_cases ht : annulusTime (p i) (q i) j = 0
    · rw [ht, iterate_zero_apply] at he
      exact hi z ((mem_ball_zero_iff.mp hz).le) he
    · exact iterate_ne_zero hc (Nat.pos_of_ne_zero ht) _ he
  obtain ⟨M, j, Z, hmin⟩ := annulus_minimizer hData hAnn hX
  have hcl : ∀ᶠ i in l.toFilter,
      (0 : ℂ) ∉ closure (annulusInnerDisk (Φ i) σ) ∧
      Ξ i (j i) (Z i) ∈ annulusCrossSection (Φ i) σ ∧
      ∀ z ∈ annulusCrossSection (Φ i) σ, ‖Ξ i (j i) (Z i) - 0‖ ≤ ‖z - 0‖ := by
    filter_upwards [hout,hmin] with i ho hm
    refine ⟨ho, hm.2.1, fun z hz => ?_⟩
    simp only [sub_zero]
    exact hm.2.2 z hz
  obtain ⟨_, _, hlog⟩ := closestBoundaryPoint hData hX hσ hn (hAnn.2 σ hX)
    (fun _ => 0) hO j Z ⟨M, hmin.mono fun _ hi => hi.1⟩ hcl
  have hsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsmall : ∀ᶠ i in l.toFilter, s i < α := hs.eventually (Iio_mem_nhds hα)
  have hev : ∀ᶠ i in l.toFilter, False := by
    filter_upwards [hlog.bound (show (0 : ℝ) < 1/2 by norm_num), hmin, hcoord, hsmall,
      hAnn.1, hbound (1/2) (by norm_num), hData.2.2.2.2.2.2.2.1, hO (|M|+1) (by positivity)]
      with i hlogi hmi hi hsi hann hb ht ho
    have hnorm : ‖chart i (σ : ℂ)‖ = r i * (α - s i) := by
      have he : ξ i * (σ : ℂ) = -(w i / (α : ℂ)) := by
        rw [hi.2.2.2, hop]
        rcases hε with h | h <;> simp [h]
      have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
      change ‖(r i : ℂ) * (w i + (s i : ℂ) * ξ i * (σ : ℂ))‖ = _
      rw [mul_assoc (s i : ℂ), he, show w i + (s i : ℂ) * -(w i / (α : ℂ)) =
        (↑(α - s i) : ℂ) * (w i / (α : ℂ)) by push_cast; field_simp; ring]
      rw [norm_mul, norm_mul, norm_div, hi.2.2.1, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hi.1, abs_of_pos (sub_pos.mpr hsi), abs_of_pos hα, div_self hα.ne', mul_one]
    have hbdy : chart i (σ : ℂ) ∈ annulusCrossSection (Φ i) σ :=
      ⟨↑(0 : ℝ), hann.2 σ (Ioo_subset_Icc_self hX)⟩
    have hminle := (hmi.2.2 _ hbdy).trans_eq hnorm
    have hcenter : r i * (α - (1/2) * s i) ≤ ‖Ξ i (j i) 0‖ := by
      have ht' := annulusTime_lt (Nat.add_pos_left ht.1 (q i)) (j i)
      change r i * (α - (1/2) * s i) ≤
        ‖(f c)^[annulusTime (p i) (q i) (j i)] (chart i 0)‖
      have hzero : chart i 0 = (r i : ℂ) * w i := by
        simp [chart, Specs.YeChenExp.LRecordChart.recordChart]
      rw [hzero]
      exact hb _ ht'.le
    have hlt : ‖Ξ i (j i) (Z i)‖ < ‖Ξ i (j i) 0‖ :=
      hminle.trans_lt ((mul_lt_mul_of_pos_left (by linarith [hi.2.1]) hi.1).trans_le hcenter)
    have hzpos : 0 < ‖Ξ i (j i) (Z i)‖ := norm_pos_iff.mpr fun he =>
      ho (j i) ⟨Z i, mem_ball_zero_iff.mpr (by linarith [hmi.1, le_abs_self M]), he⟩
    have hneg := Real.log_neg (div_pos hzpos (hzpos.trans hlt))
      ((div_lt_one (hzpos.trans hlt)).mpr hlt)
    let L := ‖deriv (Ξ i (j i)) 0 / Ξ i (j i) 0‖
    change ‖Real.log (‖Ξ i (j i) (Z i) - 0‖ / ‖Ξ i (j i) 0 - 0‖) -
      σ * σ * ‖deriv (Ξ i (j i)) 0 / (Ξ i (j i) 0 - 0)‖‖ ≤
        (1/2 : ℝ) * ‖‖deriv (Ξ i (j i)) 0 / (Ξ i (j i) 0 - 0)‖‖ at hlogi
    have hlogi' : |Real.log (‖Ξ i (j i) (Z i)‖ / ‖Ξ i (j i) 0‖) - L| ≤ (1/2 : ℝ) * L := by
      simpa only [sub_zero, hsq, one_mul, Real.norm_of_nonneg (norm_nonneg (_ : ℂ)),
        Real.norm_eq_abs, L] using hlogi
    have hh := (abs_le.mp hlogi').1
    linarith [show 0 ≤ L from norm_nonneg _]
  exact hev.exists.choose_spec

private theorem recordInwardAnnuli_of_data {ι : Type} {l : Ultrafilter ι} {c : ℂ}
    {α ε a b : ℝ} {r s : ι → ℝ} {w ξ : ι → ℂ} {p q : ι → ℕ}
    (hc : c ≠ 0) (hα : 0 < α) (hε : ε = 1 ∨ ε = -1)
    (hs : Tendsto s l.toFilter (𝓝 0))
    (hcoord : ∀ᶠ i in l.toFilter, 0 < r i ∧ 0 < s i ∧ ‖w i‖ = α ∧
      ξ i = (ε : ℂ) * (w i / (α : ℂ)))
    (hbound : ∀ δ > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ t ≤ returnTime (p i) (q i),
      r i * (α - δ * s i) ≤ ‖(f c)^[t] ((r i : ℂ) * w i)‖)
    (hData : ReturnData l (f c) univ (fun i => recordChart (r i) (s i) (w i) (ξ i)) p q a b) :
    RecordInwardAnnuli l (f c) (fun i => recordChart (r i) (s i) (w i) (ξ i)) p q a b ε := by
  intro A B hA hB
  let chart i := recordChart (r i) (s i) (w i) (ξ i)
  have hAB : A ≤ B := by linarith
  obtain ⟨U,V,σ,hσ,hAnn⟩ := recordAnnulus_exists hData hAB
  have he := recordAnnulusOrientation l c α ε r s w ξ p q a b A B σ U V
    hc hα hε hA hB hσ hs hcoord hbound hData hAnn
  subst σ
  let Φ := fun i => annulusPhi (f c) (chart i) (U i) (V i) (p i) (q i) a b
  have hx₀ : (0 : ℝ) ∈ Ioo A B := ⟨by linarith, by linarith⟩
  have hEx := (annulus_exclusion hc hData ⟨hAB, subset_univ _⟩ hx₀
    (recordChart_avoidsRectangles hα hε hs hcoord)
    (hAnn.1.mono fun i hi => hi.1) (hAnn.2 0 hx₀)).1 rfl
  refine ⟨U,V,hAnn,?_⟩
  filter_upwards [hEx, hAnn.1, hData.2.2.2.2.2.2.2.1] with i hExi hi ht
  refine ⟨hExi, ?_⟩
  have hH := (height_cells ht.1 ht.2 hData.2.2.2.2.2.1 hData.2.2.2.2.2.2.1).1
  have hfront (x : ℝ) (hx : x ∈ Icc A B) :
      IsOpen (annulusInnerDisk (Φ i) x) ∧
      frontier (annulusInnerDisk (Φ i) x) = annulusCrossSection (Φ i) x := by
    obtain ⟨loop, hloop⟩ := hi.1.2.1 x hx
    simp only [id_eq] at hloop
    obtain ⟨htrace, _, hsides⟩ := section_sides hH hloop
    exact ⟨hsides.open_inside, hsides.frontier_inside.trans htrace⟩
  intro x hx
  have hmem : chart i (x : ℂ) ∈ frontier (annulusInnerDisk (Φ i) x) := by
    rw [(hfront x hx).2]
    exact ⟨↑(0 : ℝ), hi.2 x hx⟩
  have hnest := (hi.1.2.2.2 A ⟨le_rfl,hAB⟩ B ⟨hAB,le_rfl⟩ hAB).1.2
  exact ⟨fun h => hnest 0 (Ioo_subset_Icc_self hx₀) x hx (by simpa using h)
      (frontier_subset_closure hmem),
    fun h hmem₀ => by
      have hin := hnest x hx 0 (Ioo_subset_Icc_self hx₀) (by linarith only [h]) hmem₀
      rw [frontier, (hfront x hx).1.interior_eq] at hmem
      exact hmem.2 hin⟩

private theorem recordIterate_locallyUniformly {ι : Type} {l : Filter ι}
    {c : ℂ} {r s : ι → ℝ} {w ξ : ι → ℂ} {t : ι → ℕ} {d : ℝ}
    (hcoord : ∀ᶠ i in l, r i ≠ 0 ∧ s i ≠ 0 ∧ ξ i ≠ 0)
    (h : ReturnConverges l (returnStrip univ) (f c)
      (fun i => recordChart (r i) (s i) (w i) (ξ i)) t d) :
    TendstoLocallyUniformly (fun i => recordChartIterate c (r i) (s i) (w i) (ξ i) (t i))
      (fun z => z + (d : ℂ) * Complex.I) l := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨u,v,A,B,_,_,_,hdom,hlim⟩ := h hK (fun _ _ => mem_univ _)
  apply hlim.congr
  filter_upwards [hcoord, hdom] with i hi hdi z hz
  have he := (returnMap_spec (hdi hz)).2
  have hh := congrArg (recordChartInv (r i) (s i) (w i) (ξ i)) he
  rw [recordChart_leftInverse _ _ _ _ hi.1 hi.2.1 hi.2.2 _] at hh
  exact hh

open private compact_in_rectangle from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
open private returnData_congr_chart from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L241

private theorem recordIterate_returnConverges {ι : Type} {l : Filter ι}
    {c : ℂ} {r s : ι → ℝ} {w ξ : ι → ℂ} {t : ι → ℕ} {d : ℝ}
    (hcoord : ∀ᶠ i in l, r i ≠ 0 ∧ s i ≠ 0 ∧ ξ i ≠ 0)
    (h : TendstoLocallyUniformly (fun i => recordChartIterate c (r i) (s i) (w i) (ξ i) (t i))
      (fun z => z + (d : ℂ) * Complex.I) l) :
    ReturnConverges l (returnStrip univ) (f c)
      (fun i => recordChart (r i) (s i) (w i) (ξ i)) t d := by
  intro K hK _
  let G := fun z : ℂ => z + (d : ℂ) * Complex.I
  let M := fun i => recordChartIterate c (r i) (s i) (w i) (ξ i) (t i)
  have hK' : IsCompact (G '' K) := hK.image (by dsimp [G]; fun_prop)
  obtain ⟨u,v,A,B,hR,hcov⟩ := compact_in_rectangle isOpen_univ ordConnected_univ
    (hK.union hK') (fun _ _ => mem_univ _)
  let R := returnRectangle u v A B
  have hKR : K ⊆ interior R := subset_union_left.trans hcov
  have hK'R : G '' K ⊆ interior R := subset_union_right.trans hcov
  obtain ⟨δ,hδ,hthick⟩ := hK'.exists_thickening_subset_open isOpen_interior hK'R
  have hu : TendstoUniformlyOn M G l K := tendstoLocallyUniformly_iff_forall_isCompact.mp h K hK
  have hm : ∀ᶠ i in l, MapsTo (M i) K (interior R) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with i hi z hz
    exact hthick (mem_thickening_iff.mpr ⟨G z, mem_image_of_mem _ hz, by simpa [dist_comm] using hi z hz⟩)
  refine ⟨u,v,A,B,hR,hKR,fun z hz => hK'R (mem_image_of_mem _ hz),?_,?_⟩
  · filter_upwards [hm,hcoord] with i hi hg z hz
    refine ⟨hKR hz, M i z, hi hz, ?_⟩
    exact recordChart_rightInverse _ _ _ _ hg.1 hg.2.1 hg.2.2 _
  · apply hu.congr
    filter_upwards [hm,hcoord] with i hi hg z hz
    exact (returnMap_eq_of_eq (recordChart_leftInverse _ _ _ _ hg.1 hg.2.1 hg.2.2).injective.injOn
      (hi hz) (recordChart_rightInverse _ _ _ _ hg.1 hg.2.1 hg.2.2 _)).symm

private theorem recordIterate_change_direction {c : ℂ} {r s ε : ℝ} {w ξ ξ' : ℂ}
    (hε : ε = 1 ∨ ε = -1) (he : ξ = (ε : ℂ) * ξ') (t : ℕ) (z : ℂ) :
    recordChartIterate c r s w ξ' t z =
      (ε : ℂ) * recordChartIterate c r s w ξ t ((ε : ℂ) * z) := by
  rcases hε with rfl | rfl
  · simp [he]
  · have hn : ξ = -ξ' := by simpa using he
    rw [hn]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
    have h₁ : recordChart r s w (-ξ') (-z) = recordChart r s w ξ' z := by
      simp [Specs.YeChenExp.LRecordChart.recordChart]
    change recordChartInv r s w ξ' ((f c)^[t] (recordChart r s w ξ' z)) =
      -(recordChartInv r s w (-ξ') ((f c)^[t] (recordChart r s w (-ξ') (-z))))
    rw [h₁]
    simp [Specs.YeChenExp.LRecordChart.recordChartInv, div_neg]

private theorem recordChartLocallyUniformly_change_direction {ι : Type} {l : Filter ι}
    {c : ℂ} {r s : ι → ℝ} {w ξ ξ' : ι → ℂ} {t : ι → ℕ} {d ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (he : ∀ᶠ i in l, ξ i = (ε : ℂ) * ξ' i)
    (h : TendstoLocallyUniformly (fun i => recordChartIterate c (r i) (s i) (w i) (ξ i) (t i))
      (fun z => z + (d : ℂ) * Complex.I) l) :
    TendstoLocallyUniformly (fun i => recordChartIterate c (r i) (s i) (w i) (ξ' i) (t i))
      (fun z => z + ((ε * d : ℝ) : ℂ) * Complex.I) l := by
  let F := fun z : ℂ => (ε : ℂ) * z
  have hF : UniformContinuous F := uniformContinuous_const_smul (ε : ℂ)
  have hh := hF.comp_tendstoLocallyUniformly (h.comp F hF.continuous)
  have hsq : (ε : ℂ) * (ε : ℂ) = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hp (z : ℂ) : F ((fun z => z + (d : ℂ) * Complex.I) (F z)) =
      z + ((ε * d : ℝ) : ℂ) * Complex.I := by
    dsimp [F]
    rw [Complex.ofReal_mul, mul_add, ← mul_assoc, hsq, one_mul, mul_assoc]
  rw [show F ∘ ((fun z => z + (d : ℂ) * Complex.I) ∘ F) = _ from funext hp] at hh
  exact hh.congr_inseparable (he.mono fun i hi z =>
    .of_eq (recordIterate_change_direction hε hi (t i) z).symm)

private theorem returnOverlap_reflect {ι : Type} {l : Filter ι} {f : ℂ → ℂ}
    {chart chart' : ι → ℂ → ℂ} {p q : ι → ℕ} {a b : ℝ}
    (he : ∀ᶠ i in l, ∀ z, chart' i z = chart i (-z))
    (h : Specs.YeChenExp.CReturnDef.ReturnOverlap l (returnStrip univ) f chart p q a b) :
    Specs.YeChenExp.CReturnDef.ReturnOverlap l (returnStrip univ) f chart' q p b a := by
  intro K hK hKS
  obtain ⟨N,hN⟩ := h (hK.image continuous_neg) (fun _ _ => mem_univ _)
  refine ⟨N, fun δ hδ => ?_⟩
  filter_upwards [he, hN δ hδ] with i hei hi u v Z W hu hv hZ hW hEq
  have ht : returnTime (q i) (p i) = returnTime (p i) (q i) := Nat.add_comm ..
  change u < returnTime (q i) (p i) at hu
  change v < returnTime (q i) (p i) at hv
  rw [ht] at hu hv
  rw [hei, hei] at hEq
  obtain ⟨m,k,hmk,htime,herr⟩ :=
    hi u v (-Z) (-W) hu hv (mem_image_of_mem _ hZ) (mem_image_of_mem _ hW) hEq
  refine ⟨k,m,by simpa [add_comm] using hmk,by simpa [add_comm] using htime,?_⟩
  rw [← norm_neg]
  convert herr using 2
  push_cast
  ring

theorem recordInwardDirection : recordInwardDirection_type := by
  intro ι l c α β r s w ξ βrow p T yT hc hrep h q chart ξ' chart' M
  have hData := recordScaleOverlap l c α β r s w ξ βrow p T yT hc hrep h
  obtain ⟨hα,hβ,_,_,hs,hrow,hp,hT,_,hbounds⟩ := h
  have hsum : ∀ᶠ i in l.toFilter, returnTime (p i) (q i) = T i := hrow.mono fun i hi =>
    Nat.add_sub_of_le hi.2.2.2.2.2.2.le
  have hbound (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ i in l.toFilter, ∀ t ≤ T i,
      r i * (α - δ * s i) ≤ ‖(f c)^[t] ((r i : ℂ) * w i)‖ := by
    filter_upwards [hbounds δ hδ,hrow] with i hb hi t ht
    have hh := (hb.2 t ht).2
    rw [Specs.YeChenExp.Scales.rescaledIterate, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hi.1] at hh
    exact mul_comm (α - δ * s i) (r i) ▸ (le_div_iff₀ hi.1).mp hh
  have hforward (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ i in l.toFilter, ∀ t ≤ returnTime (p i) (q i),
      r i * (α - δ * s i) ≤ ‖(f c)^[t] ((r i : ℂ) * w i)‖ := by
    filter_upwards [hsum,hbound δ hδ] with i hi hb
    rwa [hi]
  have hforward' (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ i in l.toFilter, ∀ t ≤ returnTime (q i) (p i),
      r i * (α - δ * s i) ≤ ‖(f c)^[t] ((r i : ℂ) * w i)‖ :=
    (hforward δ hδ).mono fun i hi t ht =>
      hi t (show t ≤ p i + q i by
        change t ≤ q i + p i at ht
        rwa [Nat.add_comm])
  have he : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ᶠ i in l.toFilter, ξ i = (ε : ℂ) * ξ' i := by
    rcases Ultrafilter.eventually_or.mp (hrow.mono fun i hi => hi.2.2.2.1) with hp | hn
    · exact ⟨1, Or.inl rfl, hp.mono fun i hi => by simpa [ξ'] using hi⟩
    · exact ⟨-1, Or.inr rfl, hn.mono fun i hi => by simpa [ξ'] using hi⟩
  obtain ⟨ε,hε,he⟩ := he
  have hcoord : ∀ᶠ i in l.toFilter, 0 < r i ∧ 0 < s i ∧ ‖w i‖ = α ∧
      ξ i = (ε : ℂ) * ξ' i := by
    filter_upwards [hrow, he] with i hi hj
    exact ⟨hi.1,hi.2.1,hi.2.2.1,hj⟩
  have hcoord' : ∀ᶠ i in l.toFilter, 0 < r i ∧ 0 < s i ∧ ‖w i‖ = α ∧
      ξ' i = (↑(1 : ℝ) : ℂ) * ξ' i := hcoord.mono fun i hi => ⟨hi.1,hi.2.1,hi.2.2.1,by simp⟩
  have hne : ∀ᶠ i in l.toFilter, r i ≠ 0 ∧ s i ≠ 0 ∧ ξ i ≠ 0 := by
    filter_upwards [hcoord] with i hi
    exact ⟨hi.1.ne',hi.2.1.ne',norm_pos_iff.mp
      (by rw [recordDirection_norm hα hε hi.2.2.1 hi.2.2.2]; exact zero_lt_one)⟩
  have hne' : ∀ᶠ i in l.toFilter, r i ≠ 0 ∧ s i ≠ 0 ∧ ξ' i ≠ 0 := by
    filter_upwards [hcoord'] with i hi
    exact ⟨hi.1.ne',hi.2.1.ne',norm_pos_iff.mp
      (by rw [recordDirection_norm hα (Or.inl rfl) hi.2.2.1 hi.2.2.2]; exact zero_lt_one)⟩
  have hAnn := recordInwardAnnuli_of_data hc hα hε hs hcoord hforward hData
  obtain ⟨hf,hn,ho,hK,hor,ha,hb,hpos,hcharts,hpc,hqc,hov⟩ := hData
  have hpM := recordChartLocallyUniformly_change_direction hε he (recordIterate_locallyUniformly hne hpc)
  have hqM := recordChartLocallyUniformly_change_direction hε he (recordIterate_locallyUniformly hne hqc)
  have hTM := recordChartLocallyUniformly_change_direction hε he
    (d := -β) (by convert hT using 1; funext z; simp; ring)
  have hcharts' : Specs.YeChenExp.CReturnDef.ReturnChartFamily l.toFilter (returnStrip univ) chart' := by
    intro u v A B _
    filter_upwards [hne'] with i hi
    refine ⟨univ,subset_univ _,⟨⟨isOpen_univ, fun z _ => ?_⟩,
      (recordChart_leftInverse _ _ _ _ hi.1 hi.2.1 hi.2.2).injective.injOn⟩⟩
    unfold chart' Specs.YeChenExp.LRecordChart.recordChart
    fun_prop
  rcases hε with rfl | rfl
  · have hChartEq : chart =ᶠ[l.toFilter] chart' := he.mono fun i hi => by
      have hh : ξ i = ξ' i := by simpa using hi
      simp only [chart,chart',hh]
    have hData' : ReturnData l (f c) univ chart' p q 1 (1 + β) :=
      returnData_congr_chart hChartEq ⟨hf,hn,ho,hK,hor,ha,hb,hpos,hcharts,hpc,hqc,hov⟩
    refine ⟨1,1,1+β,p,q,Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩,he.and hsum,hAnn,hData',
      recordInwardAnnuli_of_data hc hα (Or.inl rfl) hs hcoord' hforward hData',?_,?_,?_⟩
    · simpa using hpM
    · convert hqM using 1
      funext z
      simp
      ring
    · convert hTM using 1
      funext z
      push_cast
      ring
  · have hreflect : ∀ᶠ i in l.toFilter, ∀ z, chart' i z = chart i (-z) := he.mono fun i hi z => by
      have hh : ξ i = -ξ' i := by simpa using hi
      simp [chart,chart',hh,Specs.YeChenExp.LRecordChart.recordChart]
    have hp' : TendstoLocallyUniformly (M q) (fun Z => Z + (↑(1 + β) : ℂ) * Complex.I) l.toFilter := by
      simpa using hqM
    have hq' : TendstoLocallyUniformly (M p) (fun Z => Z + (↑(-1 : ℝ) : ℂ) * Complex.I) l.toFilter := by
      simpa using hpM
    have hData' : ReturnData l (f c) univ chart' q p (1 + β) 1 :=
      ⟨hf,hn,ho,hK,hor,hb,ha,hpos.mono (fun _ hi => hi.symm),hcharts',
        recordIterate_returnConverges hne' hp',recordIterate_returnConverges hne' hq',
        returnOverlap_reflect hreflect hov⟩
    refine ⟨-1,1+β,1,q,p,Or.inr ⟨rfl,rfl,rfl,rfl,rfl⟩,
      he.and (hsum.mono fun i hi => (Nat.add_comm ..).trans hi),hAnn,hData',
      recordInwardAnnuli_of_data hc hα (Or.inl rfl) hs hcoord' hforward' hData',hp',?_,?_⟩
    · convert hq' using 1
      funext z
      simp
      ring
    · convert hTM using 1
      funext z
      push_cast
      ring

end YeChenExp
