import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LBandAvoid
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L203
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LIntermediate
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LPositiveTranslations
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LBandMargin
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L204
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.UniformSpace.UniformApproximation

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L203
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LIntermediate
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LPositiveTranslations
noncomputable section

open Filter Function Set Topology
open Specs.YeChenExp
open Specs.YeChenExp.CAnnulus CAnnulusDef CNesting CReturnDef LInnerKernel Limits Scales

namespace YeChenExp

open private annulus_preimage from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulus
open private section_sides period_positive diagonalChoice from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
open private rectangle_compact from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
open private height_cells sliceHeight_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
open private annulusTime_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

private theorem mem_cylinder_of_closed_band {H α γ l h : ℝ}
    {Φ : ℝ → AddCircle H → ℂ} {w : ℂ}
    (hH : 0 < H) (hn : AnnulusNestingOn Φ id α γ 1)
    (hl : l ∈ Icc α γ) (hh : h ∈ Icc α γ) (hlh : l ≤ h)
    (hw : w ∈ closure (annulusInnerDisk Φ l) \ annulusInnerDisk Φ h) :
    ∃ x ∈ Icc l h, ∃ y, w = Φ x y := by
  obtain ⟨cl, hcl⟩ := hn.2.1 l hl
  obtain ⟨ch, hch⟩ := hn.2.1 h hh
  obtain ⟨htl, _, hsl⟩ := section_sides hH (Φ := Φ) hcl
  obtain ⟨hth, _, hsh⟩ := section_sides hH (Φ := Φ) hch
  by_cases hlo : w ∈ annulusInnerDisk Φ l
  · by_cases hhi : w ∈ closure (annulusInnerDisk Φ h)
    · have hb : w ∈ frontier (annulusInnerDisk Φ h) :=
        ⟨hhi, fun hi => hw.2 (interior_subset hi)⟩
      rw [hsh.frontier_inside, hth] at hb
      obtain ⟨y, rfl⟩ := hb
      exact ⟨h, ⟨hlh, le_rfl⟩, y, rfl⟩
    · have hr := (hn.2.2.2 l hl h hh hlh).2.2
      simp only [ite_true, id_eq] at hr
      have hm := hr.symm ▸ (show w ∈ annulusInnerDisk Φ l \ closure (annulusInnerDisk Φ h)
        from ⟨hlo, hhi⟩)
      obtain ⟨⟨x, y⟩, rfl⟩ := hm
      exact ⟨x, Ioo_subset_Icc_self x.property, y, rfl⟩
  · have hb : w ∈ frontier (annulusInnerDisk Φ l) :=
      ⟨hw.1, fun hi => hlo (interior_subset hi)⟩
    rw [hsl.frontier_inside, htl] at hb
    obtain ⟨y, rfl⟩ := hb
    exact ⟨l, ⟨le_rfl, hlh⟩, y, rfl⟩

/-- A point of the closed band has a slice representative with uniformly
bounded height, and its real coordinate is arbitrarily close to the band. -/
private theorem closed_band_slice {U : FreeUltrafilter} {f : ℂ → ℂ}
    {chart : ℕ → ℂ → ℂ} {p q : ℕ → ℕ} {a b l x h : ℝ}
    {Φ : (n : ℕ) → ℝ → AddCircle (returnHeight (p n) (q n) a b) → ℂ}
    (hd : ReturnData U.1 f (Ioi 0) chart p q a b)
    (hl : 0 < l) (hlx : l < x) (hxh : x < h)
    (hAnn : IsSectionAnnulus U Φ chart f p q a b (Ioi 0) x 1) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ returnStrip (Ioi 0) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n in freeFilter U, ∀ w ∈
          closure (annulusInnerDisk (Φ n) l) \ annulusInnerDisk (Φ n) h,
        ∃ (j : ℤ) (Z : ℂ), Z ∈ K ∧ Z.re ∈ Icc (l - ε) (h + ε) ∧
          annulusTime (p n) (q n) j < returnTime (p n) (q n) ∧
          w = annulusIterateChart f (chart n) (p n) (q n) j Z := by
  obtain ⟨hf, _, hI, hne, hord, ha, hb, hpos, hcharts, hp, hq, _⟩ := hd
  let δ := l / 4
  let α := l - 2 * δ
  let γ := h + 2 * δ
  let R := max a b + δ + 1
  have hδ : 0 < δ := by positivity
  have hα : 0 < α := by dsimp [α, δ]; linarith
  have hR : 0 < R := by dsimp [R]; linarith [le_max_left a b]
  let K := returnRectangle (l - δ) (h + δ) (-R) R
  have hK : K ⊆ returnStrip (Ioi 0) := by
    intro z hz
    change 0 < z.re
    linarith [hz.1.1, hα]
  have hInt : IsAnnulusInterval (Ioi 0) α γ := by
    refine ⟨?_, fun _ hz => hα.trans_le hz.1⟩
    dsimp [α, γ]
    linarith
  have hx : x ∈ Ioo α γ := by
    dsimp [α, γ]
    constructor <;> linarith
  obtain ⟨hnest, hcoord⟩ := hAnn.2 α γ hInt hx
  have hUni := returnIterates_univalent U.1 f (Ioi 0) chart p q a b hf hI hord
    hcharts hp hq 1 zero_lt_one (l - δ) (h + δ) (-R) R hK
  have hHeight := returnHeight_tendsto U.1 p q a b ha hb
    (returnSliceCount_tendsto U.1 f (Ioi 0) chart p q a b hI hne hord ha hb hpos hcharts hp hq)
  refine ⟨K, rectangle_compact .., hK, ?_⟩
  intro ε hε
  let e := min (ε / 2) (δ / 4)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have heδ : e ≤ δ / 4 := min_le_right ..
  have heε : e ≤ ε / 2 := min_le_left ..
  have hle : l - δ < h + δ := by linarith
  filter_upwards [hpos, hnest, hUni,
    hcoord (l - δ) (h + δ) (by dsimp [α]; linarith) hle.le
      (by dsimp [γ]; linarith) R hR e he,
    (tendsto_atTop.mp hHeight) (δ + 2 * e + 1)] with n hpn hn hun hc hhgt
  intro w hw
  obtain ⟨s, hs, Y, rfl⟩ := mem_cylinder_of_closed_band
    (period_positive hpn.1 hpn.2 ha hb) hn
    (show l ∈ Icc α γ from ⟨by dsimp [α]; linarith, by dsimp [γ]; linarith⟩)
    (show h ∈ Icc α γ from ⟨by dsimp [α]; linarith, by dsimp [γ]; linarith⟩)
    (hlx.trans hxh).le hw
  obtain ⟨_, hcell⟩ := height_cells hpn.1 hpn.2 ha hb
  obtain ⟨j, v, hv, rfl⟩ := hcell Y
  have hvM := hv.2.le.trans (sliceHeight_bounds (p n) (q n) a b j).2
  have hSmall : returnRectangle (s - δ) (s + δ) (v - δ) (v + δ) ⊆ K := by
    intro z hz
    exact ⟨⟨by linarith [hs.1, hz.1.1], by linarith [hs.2, hz.1.2]⟩,
      ⟨by dsimp [R]; linarith [hv.1, hz.2.1, le_max_left a b],
        by dsimp [R]; linarith [hz.2.2]⟩⟩
  have ht := annulusTime_lt (Nat.add_pos_left hpn.1 (q n)) j
  have ht' : (annulusTime (p n) (q n) j : ℝ) ≤ 1 * returnTime (p n) (q n) := by
    rw [one_mul]
    exact_mod_cast ht.le
  obtain ⟨N, hKN, hN⟩ := hun
  obtain ⟨Z, hZ, hre, _, heq⟩ := annulus_preimage he (by linarith)
    (by linarith) (by dsimp [α]; linarith [hs.1]) (by dsimp [γ]; linarith [hs.2])
    (by simpa only [id_eq] using hn.1)
    ⟨N, hSmall.trans hKN, hN _ ht'⟩
    (fun z hz => (hc j).1 z (hSmall hz))
  exact ⟨j, Z, hSmall hZ, ⟨by linarith [hs.1, (abs_lt.mp hre).1],
    by linarith [hs.2, (abs_lt.mp hre).2]⟩, ht, heq.symm⟩



private theorem ultrafilter_compact_limit {U : FreeUltrafilter}
    {K : Set ℂ} (hK : IsCompact K) {z : ℕ → ℂ}
    (hz : ∀ᶠ n in freeFilter U, z n ∈ K) :
    ∃ Z ∈ K, Tendsto z (freeFilter U) (𝓝 Z) := by
  exact hK.ultrafilter_le_nhds (Ultrafilter.map z U.1) (Filter.le_principal_iff.mpr hz)

private theorem real_coordinate_of_return {c μ U r d v}
    (hD : LComponentData.LComponentData c μ U r d v)
    {T : AddSubgroup (SignedTime U)}
    (hT : (T : Set (SignedTime U)) = signedReturnTimes c U r (returnComponent c U r d v))
    {P Q : ℂ → ℂ} {β : T →+ ℝ}
    (hact : ∀ t : T, EqOn
      (Q ∘ LAut.toPlaneMap (returnAutomorphism c U r (returnComponent c U r d v) t) ∘ P)
        (fun z => z + (β t : ℂ) * Complex.I) (returnStrip (Ioi 0)))
    (H : returnGroup c U r (returnComponent c U r d v)) {z : ℂ}
    (hz : z ∈ returnStrip (Ioi 0)) :
    (Q (LAut.toPlaneMap H.val (P z))).re = z.re := by
  have hex : ∃ t : SignedTime U, SignedReturnLimit c U r (returnComponent c U r d v) t H.val := by
    by_cases h : H = 1
    · exact ⟨0, Or.inr (Or.inl ⟨rfl, by rw [h]; rfl⟩)⟩
    · obtain ⟨t, ht | ht⟩ := hD.2.2.2.2.2.2.2.2.2.2.2.2.1 H h
      · exact ⟨t, Or.inl ht⟩
      · exact ⟨-t, Or.inr (Or.inr (by rwa [neg_neg]))⟩
  obtain ⟨t, ht⟩ := hex
  obtain ⟨htm, he⟩ := returnAutomorphism_spec.mp ht
  have htT : t ∈ T := by
    change t ∈ (T : Set (SignedTime U))
    rwa [hT]
  have htrans := hact ⟨t, htT⟩ hz
  change Q (LAut.toPlaneMap (returnAutomorphism c U r (returnComponent c U r d v) t) (P z)) =
    z + ((β ⟨t, htT⟩ : ℝ) : ℂ) * Complex.I at htrans
  rw [he] at htrans
  simpa using congrArg Complex.re htrans

private theorem return_eval {c U r s A} {H : LAut.Aut A}
    (hA : IsOpen A)
    (h : TendstoLocallyUniformlyOn (rescaledIterate c r s) (LAut.toPlaneMap H) (freeFilter U) A)
    {z : ℕ → ℂ} {v : ℂ} (hv : v ∈ A) (hz : Tendsto z (freeFilter U) (𝓝 v)) :
    Tendsto (fun n => rescaledIterate c r s n (z n)) (freeFilter U) (𝓝 (LAut.toPlaneMap H v)) := by
  exact h.tendsto_comp ((Aut.biholomorphicPair hA H).1.2 v hv).continuousAt.continuousWithinAt
    hv (by rwa [hA.nhdsWithin_eq hv])

private theorem band_orbit_contradiction
    (hInter : Specs.YeChenExp.LIntermediate.intermediateIterate_returnLimit_type)
    {c μ U r d v} (hD : LComponentData.LComponentData c μ U r d v)
    {T : AddSubgroup (SignedTime U)}
    (hT : (T : Set (SignedTime U)) = signedReturnTimes c U r (returnComponent c U r d v))
    {P Q : ℂ → ℂ} {β : T →+ ℝ}
    (hP : D12Complex.BiholomorphicPair (returnStrip (Ioi 0)) (returnComponent c U r d v) P Q)
    (hact : ∀ t : T, EqOn
      (Q ∘ LAut.toPlaneMap (returnAutomorphism c U r (returnComponent c U r d v) t) ∘ P)
        (fun z => z + (β t : ℂ) * Complex.I) (returnStrip (Ioi 0)))
    {p q : ℕ → ℕ} {a b : ℝ}
    (heff : ∀ j : ℕ → ℕ, j ∈ effectiveTimes c U r ↔
      Asymptotics.IsBigO (freeFilter U) (fun n => (j n : ℝ))
        (fun n => ((p n + q n : ℕ) : ℝ)))
    (hpos : ∀ m n : ℕ, 0 < m → 0 < n →
      let s : ℕ → ℕ := fun k => m * p k + n * q k
      ∃ H : LAut.Aut (returnComponent c U r d v), PositiveTime U s ∧ s ∈ effectiveTimes c U r ∧
        TendstoLocallyUniformlyOn (rescaledIterate c r s) (LAut.toPlaneMap H) (freeFilter U)
          (returnComponent c U r d v) ∧
        EqOn (Q ∘ LAut.toPlaneMap H ∘ P)
          (fun z => z + ((((m : ℝ) * a - (n : ℝ) * b : ℝ)) : ℂ) * Complex.I)
          (returnStrip (Ioi 0)))
    (hdense : Dense {δ : ℝ | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ δ = (m : ℝ) * a - (n : ℝ) * b})
    {l h B η : ℝ} (hη : 0 < η)
    (hmarg : ∀ u ∈ Icc l h,
      sInf (range fun Y : ℝ => ‖P ((u : ℂ) + (Y : ℂ) * Complex.I)‖) < B - 2 * η)
    {N : Set ℂ} (hNc : IsCompact (closure N))
    (hN : closure N ⊆ P '' {Z : ℂ | h < Z.re})
    {x z : ℕ → ℂ} {k i t : ℕ → ℕ} {Z : ℂ}
    (hZ : Z ∈ returnStrip (Ioi 0)) (hZr : Z.re ∈ Icc l h)
    (hz : Tendsto z (freeFilter U) (𝓝 Z))
    (hbad : ∀ᶠ n in freeFilter U,
      i n ≤ k n ∧ t n < p n + q n ∧
      (Exp.f c)^[i n] (x n) = (Exp.f c)^[t n] ((r n : ℂ) * P (z n)) ∧
      (Exp.f c)^[k n] (x n) / (r n : ℂ) ∈ N ∧
      ∀ j ≤ k n, B - η ≤ ‖(Exp.f c)^[j] (x n)‖ / r n) :
    False := by
  let : (freeFilter U).NeBot := U.1.neBot
  let A := returnComponent c U r d v
  let g := Exp.f c
  have hr := hD.2.1
  have hPZ : P Z ∈ A := hP.2.2.1 hZ
  have hPz : Tendsto (fun n => P (z n)) (freeFilter U) (𝓝 (P Z)) :=
    ((hP.1.2 Z hZ).continuousAt.tendsto).comp hz
  let lag := fun n => k n - i n
  by_cases hshort : ∃ C : ℕ, ∀ᶠ n in freeFilter U, lag n ≤ C * (p n + q n)
  · obtain ⟨C, hC⟩ := hshort
    let s := fun n => lag n + t n
    have hs : s ∈ effectiveTimes c U r := (heff s).2 <| Asymptotics.IsBigO.of_bound (C + 1) (by
      filter_upwards [hC, hbad] with n hn hb
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (show s n ≤ (C + 1) * (p n + q n) by
        dsimp [s]
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add hn hb.2.1.le))
    let y := fun n => (g^[k n]) (x n) / (r n : ℂ)
    obtain ⟨Y, hYN, hY⟩ := ultrafilter_compact_limit hNc
      (z := y) (hbad.mono fun n hn => subset_closure hn.2.2.2.1)
    obtain ⟨W, hWh, rfl⟩ := hN hYN
    have hWS : W ∈ returnStrip (Ioi 0) := by
      change 0 < W.re
      exact (show 0 < Z.re from hZ).trans_le (hZr.2.trans hWh.le)
    have hEq : (fun n => rescaledIterate c r s n (P (z n))) =ᶠ[freeFilter U] y := by
      filter_upwards [hbad] with n hn
      change (g^[lag n + t n]) ((r n : ℂ) * P (z n)) / (r n : ℂ) = y n
      rw [iterate_add_apply, ← hn.2.2.1, ← iterate_add_apply, Nat.sub_add_cancel hn.1]
    have hLim := hY.congr' hEq.symm
    obtain ⟨H, hH⟩ := hInter hD hs hPZ (hP.2.2.1 hWS) hPz hLim
    have hlimH := return_eval hP.2.1.1 hH hPZ hPz
    have hEY := tendsto_nhds_unique hlimH hLim
    have hre := real_coordinate_of_return hD hT hact H hZ
    rw [hEY, hP.2.2.2.2.1 hWS] at hre
    exact (not_le_of_gt hWh) (hre.trans_le hZr.2)
  · obtain ⟨Y, hY⟩ : ∃ Y : ℝ,
        ‖P ((Z.re : ℂ) + (Y : ℂ) * Complex.I)‖ < B - 2 * η := by
      by_contra! hn
      exact (not_le_of_gt (hmarg Z.re hZr)) (le_csInf (range_nonempty _) (by
        rintro _ ⟨y, rfl⟩
        exact hn y))
    let Sδ := {δ : ℝ | 0 < (Z + (δ : ℂ) * Complex.I).re ∧
      ‖P (Z + (δ : ℂ) * Complex.I)‖ < B - η}
    let δ₀ := Y - Z.im
    have hcoord : Z + (δ₀ : ℂ) * Complex.I = (Z.re : ℂ) + (Y : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [δ₀]
    have hδ₀ : δ₀ ∈ Sδ := by
      change 0 < (Z + (δ₀ : ℂ) * Complex.I).re ∧
        ‖P (Z + (δ₀ : ℂ) * Complex.I)‖ < B - η
      refine ⟨by simpa using (show 0 < Z.re from hZ), ?_⟩
      rw [hcoord]
      linarith
    have hOpen : IsOpen Sδ := by
      apply isOpen_iff_mem_nhds.mpr
      intro δ hδ
      have hS : Z + (δ : ℂ) * Complex.I ∈ returnStrip (Ioi 0) := hδ.1
      have hcont : ContinuousAt (fun u : ℝ => Z + (u : ℂ) * Complex.I) δ := by fun_prop
      have hcont' : ContinuousAt (fun u : ℝ => ‖P (Z + (u : ℂ) * Complex.I)‖) δ :=
        (ContinuousAt.comp (f := fun u : ℝ => Z + (u : ℂ) * Complex.I)
          (g := P) (hP.1.2 _ hS).continuousAt hcont).norm
      exact inter_mem (Complex.continuous_re.continuousAt.comp hcont
        |>.preimage_mem_nhds (Ioi_mem_nhds hδ.1))
        (hcont'.preimage_mem_nhds (Iio_mem_nhds hδ.2))
    obtain ⟨δ, hδ, m, n, hm, hn, hδeq⟩ := hdense.inter_open_nonempty Sδ hOpen ⟨δ₀, hδ₀⟩
    obtain ⟨H, _, _, hH, hTrans⟩ := hpos m n hm hn
    let s := fun j => m * p j + n * q j
    have hpre : ∀ᶠ j in freeFilter U, (m + n) * (p j + q j) < lag j :=
      ((U.1.eventually_not).2 (fun he => hshort ⟨m + n, he⟩)).mono fun _ hj => lt_of_not_ge hj
    let W := Z + (δ : ℂ) * Complex.I
    have hW : W ∈ returnStrip (Ioi 0) := hδ.1
    have hlim := return_eval hP.2.1.1 hH hPZ hPz
    have hTrans' : Q (LAut.toPlaneMap H (P Z)) = W := by
      dsimp [W]
      rw [hδeq]
      exact hTrans hZ
    have hHW : LAut.toPlaneMap H (P Z) = P W := by
      rw [← hTrans', hP.2.2.2.2.2 (Aut.mapsTo H hPZ)]
    rw [hHW] at hlim
    have hlower : ∀ᶠ j in freeFilter U,
        B - η ≤ ‖rescaledIterate c r s j (P (z j))‖ := by
      filter_upwards [hpre, hbad] with j hj hb
      have ht : t j ≤ s j := hb.2.1.le.trans
        (Nat.add_le_add (by simpa using Nat.mul_le_mul_right (p j) hm)
          (by simpa using Nat.mul_le_mul_right (q j) hn))
      have hs : s j ≤ lag j := by
        apply le_trans _ hj.le
        dsimp [s]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      have hi : s j - t j + i j ≤ k j := by dsimp [lag] at hs; omega
      have heq : (g^[s j - t j + i j]) (x j) = (g^[s j]) ((r j : ℂ) * P (z j)) := by
        rw [iterate_add_apply, hb.2.2.1, ← iterate_add_apply, Nat.sub_add_cancel ht]
      change B - η ≤ ‖(g^[s j]) ((r j : ℂ) * P (z j)) / (r j : ℂ)‖
      rw [← heq, norm_div, Complex.norm_real, Real.norm_of_nonneg (hr.1 j).le]
      exact hb.2.2.2.2 (s j - t j + i j) hi
    exact (not_le_of_gt hδ.2) (ge_of_tendsto hlim.norm hlower)



set_option maxHeartbeats 1200000 in
theorem band_avoidance_conditional :
    Specs.YeChenExp.L203.return_chart_overlap_type →
    Specs.YeChenExp.LIntermediate.intermediateIterate_returnLimit_type →
    Specs.YeChenExp.LPositiveTranslations.positive_translations_type →
    Specs.YeChenExp.LBandAvoid.band_avoidance_type := by
  classical
  intro hOverlap hInter hTranslations c μ U r d v hD A I S T hT P Q β hP hinj hdisc hact
    basis p q hp hq hpe hqe ha hb hirr hcomp heff hsmall Z₀ l x h hl hlx hxh hh hxgap
    w f chart a b
  let : (freeFilter U).NeBot := U.1.neBot
  have hx : x ∈ I := hl.trans hlx
  have hData : ReturnData U.1 f I chart p q a b :=
    hOverlap hD T hT I P Q β (Or.inr rfl) hP hinj hdisc hact
      basis p q hp hq hpe hqe ha hb hcomp
  obtain ⟨V, W, σ, hAnn⟩ := section_annulus hData hx
  have hr := hD.2.1
  have hc := hD.1.1.1
  have hd := hD.2.2.2.1
  have hv := hD.2.2.2.2.1
  have hσ : σ = 1 :=
    (inward_annulus_kernel hc hr hd hv ⟨Q, hP⟩ hData hx hAnn).2.2.2 rfl
  subst σ
  obtain ⟨η, N, hη, hηw, hmarg, hNo, hwN, hNc, hN⟩ := band_margin P
    ⟨hP.1, hP.2.2.2.2.1.injOn⟩
    (fun z hz he => hD.2.2.2.2.2.2.2.2.1 (he ▸ hP.2.2.1 hz))
    Z₀ l x h hl hlx hxh hh hxgap
  obtain ⟨hpositive, hdense, _⟩ := hTranslations hD T hT S P Q β (Or.inr rfl)
    hP hinj hdisc hact basis p q hp hq hpe hqe ha hb hirr
  refine ⟨V, W, η, N, hAnn, hη, hηw, hmarg, hNo, hwN, hNc, hN, ?_⟩
  let Φ := fun n => annulusPhi f (chart n) (V n) (W n) (p n) (q n) a b
  let D := fun y n => annulusInnerDisk (Φ n) y
  let bad (n : ℕ) (u : ℂ) (k i : ℕ) :=
    (f^[k]) u / (r n : ℂ) ∈ N ∧
    (∀ j ≤ k, ‖(f^[j]) u‖ / r n ≥ ‖w‖ - η) ∧
    i ≤ k ∧ (f^[i]) u ∈ closure (D l n) \ D h n
  suffices hh : ∀ᶠ n in freeFilter U, ∀ u k i, ¬bad n u k i by
    filter_upwards [hh] with n hn
    exact fun u k hvisit hbound i hi hhit => hn u k i ⟨hvisit, hbound, hi, hhit⟩
  by_contra hnot
  have he : ∀ᶠ n in freeFilter U, ∃ u k i, bad n u k i := by
    have hn : ∀ᶠ n in freeFilter U, ¬∀ u k i, ¬bad n u k i :=
      (U.1.eventually_not).2 hnot
    exact hn.mono fun n h => by push Not at h; exact h
  have hchoose : ∀ n, ∃ u k i, (∃ u k i, bad n u k i) → bad n u k i := by
    intro n
    by_cases h : ∃ u k i, bad n u k i
    · obtain ⟨u, k, i, hi⟩ := h
      exact ⟨u, k, i, fun _ => hi⟩
    · exact ⟨0, 0, 0, fun hn => (h hn).elim⟩
  choose u k i huki using hchoose
  have hu : ∀ᶠ n in freeFilter U, bad n (u n) (k n) (i n) :=
    he.mono fun n hn => huki n hn
  obtain ⟨K, hK, hKS, hslice⟩ := closed_band_slice hData hl hlx hxh hAnn
  let e (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  let good (m n : ℕ) := ∃ (j : ℤ) (z : ℂ), z ∈ K ∧ z.re ∈ Icc (l - e m) (h + e m) ∧
    annulusTime (p n) (q n) j < returnTime (p n) (q n) ∧
    (f^[i n]) (u n) = annulusIterateChart f (chart n) (p n) (q n) j z
  have hgood (m : ℕ) : ∀ᶠ n in freeFilter U, good m n := by
    filter_upwards [hu, hslice (e m) (by dsimp [e]; positivity)] with n hn hs
    exact hs _ hn.2.2.2
  obtain ⟨level, hlevel, hgood'⟩ := diagonalChoice
    (show Tendsto id (freeFilter U) atTop from U.2) hgood
  have hchoose' : ∀ n, ∃ (j : ℤ) (z : ℂ), good (level n) n →
      z ∈ K ∧ z.re ∈ Icc (l - e (level n)) (h + e (level n)) ∧
      annulusTime (p n) (q n) j < returnTime (p n) (q n) ∧
      (f^[i n]) (u n) = annulusIterateChart f (chart n) (p n) (q n) j z := by
    intro n
    by_cases hn : good (level n) n
    · obtain ⟨j, z, hj⟩ := hn
      exact ⟨j, z, fun _ => hj⟩
    · exact ⟨0, 0, fun hh => (hn hh).elim⟩
  choose j z hz using hchoose'
  have hslice' := hgood'.mono fun n hn => hz n hn
  obtain ⟨Z, hZ, hlim⟩ := ultrafilter_compact_limit hK
    (hslice'.mono fun _ hn => hn.1)
  have hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in freeFilter U, e (level n) ≤ ε := by
    intro ε hε
    obtain ⟨B, hB⟩ := exists_nat_gt (1 / ε)
    filter_upwards [tendsto_atTop.mp hlevel B] with n hn
    have hn' : (B : ℝ) ≤ level n := by exact_mod_cast hn
    exact (div_le_iff₀ (by positivity : 0 < (level n : ℝ) + 1)).2 (by
      have hB' := (div_lt_iff₀ hε).1 hB
      nlinarith)
  have hre : Tendsto (fun n => (z n).re) (freeFilter U) (𝓝 Z.re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hlim
  have hZr : Z.re ∈ Icc l h := by
    constructor
    · apply le_of_forall_pos_le_add
      intro ε hε
      have hb := le_of_tendsto_of_tendsto tendsto_const_nhds hre
        (show ∀ᶠ n in freeFilter U, l - ε ≤ (z n).re from by
          filter_upwards [hclose ε hε, hslice'] with n hn hs
          linarith [hs.2.1.1])
      linarith
    · apply le_of_forall_pos_le_add
      intro ε hε
      exact le_of_tendsto hre (by
        filter_upwards [hclose ε hε, hslice'] with n hn hs
        linarith [hs.2.1.2])
  apply band_orbit_contradiction hInter hD hT hP hact heff hpositive hdense hη
    hmarg hNc hN (hKS hZ) hZr hlim
    (t := fun n => annulusTime (p n) (q n) (j n)) (x := u) (k := k) (i := i)
  filter_upwards [hu, hslice'] with n hn hs
  exact ⟨hn.2.2.1, hs.2.2.1, hs.2.2.2, hn.1, hn.2.1⟩

end YeChenExp

theorem _root_.«YeChenExp».«band_avoidance» : _root_.«Specs».«YeChenExp».«LBandAvoid».«band_avoidance_type» :=
  @_root_.«YeChenExp».«band_avoidance_conditional» (@_root_.«YeChenExp».«return_chart_overlap») (@_root_.«YeChenExp».«intermediateIterate_returnLimit») (@_root_.«YeChenExp».«positive_translations»)
