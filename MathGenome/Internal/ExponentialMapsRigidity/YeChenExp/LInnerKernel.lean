import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LInnerKernel
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CExclude
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInitial
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import Batteries.Tactic.OpenPrivate

open Set Filter Function D12Complex
open scoped Topology
open Specs.YeChenExp.LInnerKernel
open Specs.YeChenExp.CAnnulus (AnnulusChartOn)
open Specs.YeChenExp.CAnnulusDef
open Specs.YeChenExp.CReturnDef
open Specs.YeChenExp.CNesting (AnnulusNestingOn)
open Specs.YeChenExp.Geometry (IsNormalizedRiemannPair)
open Specs.YeChenExp.Scales (IsScale)

noncomputable section

namespace YeChenExp

open private compact_in_rectangle HasReturn HasReturn.converges from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
open private section_sides period_positive from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting

private theorem strip_holomorphic_image {S A T : Set ℂ} {P Q : ℂ → ℂ}
    (h : BiholomorphicPair S A P Q) (hT : IsOpen T) (hTS : T ⊆ S) :
    BiholomorphicPair T (P '' T) P Q := by
  have he : P '' T = A ∩ Q ⁻¹' T := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨h.2.2.1 (hTS hy), ?_⟩
      change Q (P y) ∈ T
      rwa [h.2.2.2.2.1 (hTS hy)]
    · intro hz
      exact ⟨Q z, hz.2, h.2.2.2.2.2 hz.1⟩
  have hsub : P '' T ⊆ A := fun _ ⟨y, hy, hz⟩ => hz ▸ h.2.2.1 (hTS hy)
  exact ⟨⟨hT, fun z hz => h.1.2 z (hTS hz)⟩,
    ⟨by
       rw [he]
       exact ContinuousOn.isOpen_inter_preimage
         (fun z hz => (h.2.1.2 z hz).continuousAt.continuousWithinAt) h.2.1.1 hT,
      fun z hz => h.2.1.2 z (hsub hz)⟩,
    fun z hz => mem_image_of_mem P hz, fun z hz => (he ▸ hz).2,
    h.2.2.2.2.1.mono hTS, h.2.2.2.2.2.mono hsub⟩

private theorem inward_open {I : Set ℝ} (hI : IsOpen I) (x σ : ℝ) :
    IsOpen (inwardStrip I x σ) :=
  (hI.preimage Complex.continuous_re).inter
    (isOpen_lt continuous_const (continuous_const.mul (Complex.continuous_re.sub continuous_const)))

private theorem inward_convex {I : Set ℝ} (hI : OrdConnected I) (x σ : ℝ) :
    Convex ℝ (inwardStrip I x σ) := by
  have hside : Convex ℝ {y : ℝ | 0 < σ * (y - x)} := by
    rw [convex_iff_ordConnected]
    constructor
    intro s hs t ht y hy
    change 0 < σ * (s - x) at hs
    change 0 < σ * (t - x) at ht
    change 0 < σ * (y - x)
    rcases le_or_gt 0 σ with hσ | hσ
    · exact hs.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right hy.1 _) hσ)
    · exact ht.trans_le (mul_le_mul_of_nonpos_left (sub_le_sub_right hy.2 _) hσ.le)
  exact ((convex_iff_ordConnected.mpr hI).inter hside).linear_preimage
    Complex.reCLM.toLinearMap

private theorem rectangle_bounds {I : Set ℝ} (hI : IsOpen I) (hord : OrdConnected I)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ returnStrip I) {x : ℝ} (hx : x ∈ I) :
    ∃ α γ s t R : ℝ, IsAnnulusInterval I α γ ∧ x ∈ Ioo α γ ∧
      α < s ∧ s ≤ t ∧ t < γ ∧ 0 < R ∧ K ⊆ returnRectangle s t (-R) R := by
  have hxS : (⟨x, 0⟩ : ℂ) ∈ returnStrip I := hx
  obtain ⟨s, t, lo, hi, hbox, hKin⟩ :=
    compact_in_rectangle hI hord (hK.insert ⟨x, 0⟩) (insert_subset hxS hKS)
  have hxbox : (⟨x, 0⟩ : ℂ) ∈ returnRectangle s t lo hi :=
    interior_subset (hKin (mem_insert _ _))
  have hst : s ≤ t := hxbox.1.1.trans hxbox.1.2
  have hsI : s ∈ I := hbox (show (⟨s, 0⟩ : ℂ) ∈ returnRectangle s t lo hi from
    ⟨⟨le_rfl, hst⟩, hxbox.2⟩)
  have htI : t ∈ I := hbox (show (⟨t, 0⟩ : ℂ) ∈ returnRectangle s t lo hi from
    ⟨⟨hst, le_rfl⟩, hxbox.2⟩)
  obtain ⟨α, u, _, hn, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (hI.mem_nhds hsI)
  obtain ⟨v, γ, _, hn', hsub'⟩ := exists_Icc_mem_subset_of_mem_nhds (hI.mem_nhds htI)
  have hs : s ∈ Ioo α u := by rwa [← interior_Icc, mem_interior_iff_mem_nhds]
  have ht : t ∈ Ioo v γ := by rwa [← interior_Icc, mem_interior_iff_mem_nhds]
  let R := max |lo| |hi| + 1
  refine ⟨α, γ, s, t, R, ⟨by linarith [hs.1, ht.2], ?_⟩,
    ⟨hs.1.trans_le hxbox.1.1, hxbox.1.2.trans_lt ht.2⟩, hs.1, hst, ht.2,
    by dsimp [R]; positivity, ?_⟩
  · exact hord.out (hsub ⟨le_rfl, hs.1.le.trans hs.2.le⟩)
      (hsub' ⟨ht.1.le.trans ht.2.le, le_rfl⟩)
  · intro z hz
    have hm := interior_subset (hKin (mem_insert_of_mem _ hz))
    exact ⟨hm.1, ⟨by dsimp [R]; linarith [le_max_left |lo| |hi|, neg_abs_le lo, hm.2.1],
      by dsimp [R]; linarith [le_max_right |lo| |hi|, le_abs_self hi, hm.2.2]⟩⟩

private theorem restrict_section_chart {H α γ α' γ' σ x s t s' t' R R' e ε B : ℝ}
    {Φ : ℝ → AddCircle H → ℂ} {F Ξ : ℂ → ℂ}
    (h : AnnulusChartOn Φ F Ξ B α' γ' σ x s' t' R' e)
    (hs : s' ≤ s) (ht : t ≤ t') (hR : R ≤ R')
    (he : e ≤ ε) (hl : e ≤ s - α) (hr : e ≤ γ - t) :
    AnnulusChartOn Φ F Ξ B α γ σ x s t R ε := by
  have hIm : Icc (-R) R ⊆ Icc (-R') R' := Icc_subset_Icc (neg_le_neg hR) hR
  have hRect : returnRectangle s t (-R) R ⊆ returnRectangle s' t' (-R') R' :=
    fun _ hz => ⟨Icc_subset_Icc hs ht hz.1, hIm hz.2⟩
  obtain ⟨hcoord, ⟨g, hgc, hg, ⟨n, lo, hi, br, hcover, hpieces⟩, hgraph⟩, hin⟩ := h
  refine ⟨?_, ⟨g, hgc.mono hIm, ?_, ?_, fun z hz => hgraph z (hRect hz)⟩, ?_⟩
  · intro z hz
    obtain ⟨X, Y, _, hX, hY, hEq⟩ := hcoord z (hRect hz)
    exact ⟨X, Y, ⟨by linarith [hz.1.1, (abs_lt.mp hX).1],
      by linarith [hz.1.2, (abs_lt.mp hX).2]⟩, hX.trans_le he, hY.trans_le he, hEq⟩
  · intro y hy
    exact ⟨(hg y (hIm hy)).1.trans_le he, (hg y (hIm hy)).2⟩
  · refine ⟨n, fun k => max (lo k) (-R), fun k => min (hi k) R, br, ?_, ?_⟩
    · intro y hy
      obtain ⟨k, hk⟩ := hcover y (hIm hy)
      exact ⟨k, max_le hk.1 hy.1, le_min hk.2 hy.2⟩
    · intro k
      have hsub : Icc (max (lo k) (-R)) (min (hi k) R) ⊆ Icc (lo k) (hi k) :=
        Icc_subset_Icc (le_max_left ..) (min_le_left ..)
      obtain ⟨_, heq, hd⟩ := hpieces k
      refine ⟨Icc_subset_Icc (le_max_right ..) (min_le_right ..), heq.mono hsub, ?_⟩
      intro y hy
      exact ⟨(hd y (hsub hy)).1, (hd y (hsub hy)).2.trans_le he⟩
  · intro z hz hm
    exact hin z (hRect hz) (he.trans hm)

open private intervalExhaustion diagonalChoice annulusNestingOn_mono from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting

theorem section_annulus : Specs.YeChenExp.LInnerKernel.section_annulus_type := by
  intro U f I chart p q a b x hData hx
  have hI := hData.2.2.1
  have hord := hData.2.2.2.2.1
  obtain ⟨lo, hi, hInterval, hCover⟩ := intervalExhaustion hI ⟨x, hx⟩ hord
  have hWide (k : ℕ) : ∃ A G : ℝ, IsAnnulusInterval I A G ∧ x ∈ Ioo A G ∧
      A < lo k ∧ hi k < G := by
    let z : ℂ := ⟨lo k, 0⟩
    let w : ℂ := ⟨hi k, 0⟩
    have hK : ({z, w} : Set ℂ) ⊆ returnStrip I := by
      intro u hu
      rcases hu with rfl | hu
      · exact (hInterval k).2 ⟨le_rfl, (hInterval k).1⟩
      · have he := mem_singleton_iff.mp hu
        rw [he]
        exact (hInterval k).2 ⟨(hInterval k).1, le_rfl⟩
    obtain ⟨A, G, s, t, R, hAG, hxAG, hs, _, ht, _, hsub⟩ :=
      rectangle_bounds hI hord ((isCompact_singleton (x := w)).insert z) hK hx
    exact ⟨A, G, hAG, hxAG, hs.trans_le (hsub (mem_insert z {w})).1.1,
      (hsub (mem_insert_of_mem z (mem_singleton w))).1.2.trans_lt ht⟩
  choose A G hAG hxAG hA hG using hWide
  choose V W sign hSign hNest hChart _ _ using fun k =>
    annulus (l := U.1) hData (hAG k)
  let Φ (k n : ℕ) := annulusPhi f (chart n) (V k n) (W k n) (p n) (q n) a b
  let radius (k : ℕ) : ℝ := (k : ℝ) + 1
  let error (k : ℕ) : ℝ := 1 / radius k
  have hRpos (k : ℕ) : 0 < radius k := by dsimp [radius]; positivity
  let good (k n : ℕ) : Prop :=
    AnnulusNestingOn (Φ k n) id (A k) (G k) (sign k) ∧
    ∀ j : ℤ, AnnulusChartOn (Φ k n) id
      (annulusIterateChart f (chart n) (p n) (q n) j)
      (annulusBaseHeight (p n) (q n) a b j) (A k) (G k) (sign k) x
      (lo k) (hi k) (radius k) (error k)
  have hGood (k : ℕ) : ∀ᶠ n in freeFilter U, good k n := by
    filter_upwards [hNest k 1 zero_lt_one,
      hChart k (A k) (G k) Subset.rfl x (hxAG k) 1 zero_lt_one
        (lo k) (hi k) (hA k) (hInterval k).1 (hG k) (radius k) (hRpos k)
        (error k) (one_div_pos.mpr (hRpos k))] with n hn hc
    have hu : ((0 : ℕ) : ℝ) ≤ 1 * (returnTime (p n) (q n) : ℝ) := by
      simpa only [Nat.cast_zero, one_mul] using (Nat.cast_nonneg (α := ℝ) (returnTime (p n) (q n)))
    simpa only [good, Φ, iterate_zero, id_eq] using And.intro (hn 0 hu) (hc 0 hu)
  -- At each index, choose branches from one successful exhaustion level.
  -- Every fixed test then uses a restriction of that very cylinder.
  obtain ⟨level, hLevel, hChosen⟩ :=
    diagonalChoice (show Tendsto id (freeFilter U) atTop from U.2) hGood
  have hOr : ∀ᶠ n in U.1.toFilter, sign (level n) = 1 ∨ sign (level n) = -1 :=
    Eventually.of_forall fun n => hSign (level n)
  obtain ⟨σ, hσ, hEq⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ᶠ n in freeFilter U, sign (level n) = σ := by
    rcases U.1.eventually_or.mp hOr with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, h⟩
  refine ⟨fun n => V (level n) n, fun n => W (level n) n, σ, hσ, ?_⟩
  intro α γ hInt hxInt
  obtain ⟨k, hk⟩ := hCover hInt
  have hSub (m : ℕ) (hm : k ≤ m) : Icc α γ ⊆ Icc (A m) (G m) :=
    (hk m hm).trans (Icc_subset_Icc (hA m).le (hG m).le)
  refine ⟨?_, ?_⟩
  · filter_upwards [hChosen, hEq, tendsto_atTop.mp hLevel k] with n hn he hn'
    exact he ▸ annulusNestingOn_mono hn.1 (hSub (level n) hn')
  · intro s t hs hst ht R hR ε hε
    let δ := min ε (min (s - α) (γ - t))
    have hδ : 0 < δ := lt_min hε (lt_min (sub_pos.mpr hs) (sub_pos.mpr ht))
    obtain ⟨m, hm⟩ := exists_nat_gt (max R (1 / δ))
    filter_upwards [hChosen, hEq, tendsto_atTop.mp hLevel k, tendsto_atTop.mp hLevel m]
      with n hn he hnk hnm
    intro j
    have hRad : (m : ℝ) ≤ radius (level n) := by
      have hc : (m : ℝ) ≤ (level n : ℝ) := by exact_mod_cast hnm
      dsimp [radius]
      linarith
    have herr : error (level n) ≤ δ := by
      simpa [error, one_div, inv_inv] using
        (inv_anti₀ (one_div_pos.mpr hδ) ((le_max_right R (1 / δ)).trans (hm.le.trans hRad)))
    have hs' : lo (level n) ≤ s :=
      (hk _ hnk (show s ∈ Icc α γ from ⟨hs.le, hst.trans ht.le⟩)).1
    have ht' : t ≤ hi (level n) :=
      (hk _ hnk (show t ∈ Icc α γ from ⟨hs.le.trans hst, ht.le⟩)).2
    exact he ▸ restrict_section_chart (hn.2 j) hs' ht'
      ((le_max_left R (1 / δ)).trans (hm.le.trans hRad))
      (herr.trans (min_le_left ..))
      (herr.trans ((min_le_right ..).trans (min_le_left ..)))
      (herr.trans ((min_le_right ..).trans (min_le_right ..)))

private theorem return_converges_identity {c : ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {d : ℕ → ℕ} {I : Set ℝ} {A : Set ℂ} {P Q : ℂ → ℂ}
    (hPair : BiholomorphicPair (returnStrip I) A P Q)
    (hI : IsOpen I) (hord : OrdConnected I)
    (hchart : ReturnChartFamily (freeFilter U) (returnStrip I) (fun n Z => (r n : ℂ) * P Z))
    (hr : ∀ n, 0 < r n)
    (hlim : TendstoLocallyUniformlyOn (rescaledIterate c r d) id (freeFilter U) A) :
    ReturnConverges (freeFilter U) (returnStrip I) (Specs.YeChenExp.Exp.f c)
      (fun n Z => (r n : ℂ) * P Z) d 0 := by
  apply HasReturn.converges _ hI hord hchart
  intro K hK hKS
  have hPK := hK.image_of_continuousOn
    (fun z hz => (hPair.1.2 z (hKS hz)).continuousAt.continuousWithinAt)
  have hPA : P '' K ⊆ A := image_subset_iff.mpr (hPair.2.2.1.mono_left hKS)
  obtain ⟨δ, hδ, hδA⟩ := hPK.exists_cthickening_subset_open hPair.2.1.1 hPA
  let B := Metric.cthickening δ (P '' K)
  have hBc : IsCompact B := hPK.cthickening
  have hQ : ContinuousOn Q B :=
    fun z hz => (hPair.2.1.2 z (hδA hz)).continuousAt.continuousWithinAt
  refine ⟨Q '' B, hBc.image_of_continuousOn hQ,
    image_subset_iff.mpr (hPair.2.2.2.1.mono_left hδA), ?_⟩
  intro ε hε
  obtain ⟨η, hη, hηQ⟩ :=
    Metric.uniformContinuousOn_iff.mp (hBc.uniformContinuousOn_of_continuous hQ) ε hε
  have hU := (tendstoLocallyUniformlyOn_iff_forall_isCompact hPair.2.1.1).mp hlim _ hPA hPK
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU _ (lt_min hδ hη)] with n hn z hz
  let y := rescaledIterate c r d n (P z)
  have hpz : P z ∈ P '' K := mem_image_of_mem P hz
  have hy : dist (P z) y < min δ η := hn _ hpz
  have hyB : y ∈ B := by
    apply Metric.thickening_subset_cthickening
    exact Metric.mem_thickening_iff.mpr ⟨P z, hpz, (dist_comm _ _).trans_lt ((lt_min_iff.mp hy).1)⟩
  have hpB : P z ∈ B := Metric.self_subset_cthickening _ hpz
  have hrn : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr n).ne'
  refine ⟨Q y, mem_image_of_mem _ hyB, ?_, ?_⟩
  · rw [hPair.2.2.2.2.2 (hδA hyB)]
    dsimp [y, rescaledIterate, Specs.YeChenExp.Scales.rescaledIterate]
    field_simp [hrn]
    rfl
  · have h := hηQ y hyB (P z) hpB (by rw [dist_comm]; exact (lt_min_iff.mp hy).2)
    rw [hPair.2.2.2.2.1 (hKS hz), dist_eq_norm] at h
    change ‖Q y - (z + (0 : ℝ) * Complex.I)‖ < ε
    simpa using h

private theorem zero_section_chart (f chart : ℂ → ℂ) (p q : ℕ) :
    Specs.YeChenExp.CAnnulusDef.annulusIterateChart f chart p q 0 = chart := by
  funext z
  change f^[(0 * (p : ℤ) % (Specs.YeChenExp.CReturnDef.returnTime p q : ℤ)).toNat] (chart z) = chart z
  simp

private theorem contains_inward_compact {U : FreeUltrafilter}
    {I : Set ℝ} {A : Set ℂ} {P Q f : ℂ → ℂ} {r : ℕ → ℝ}
    {p q : ℕ → ℕ} {a b x σ : ℝ} {H : ℕ → ℝ}
    {Φ : (n : ℕ) → ℝ → AddCircle (H n) → ℂ}
    (hPair : BiholomorphicPair (returnStrip I) A P Q)
    (hI : IsOpen I) (hord : OrdConnected I) (hx : x ∈ I)
    (hAnn : IsSectionAnnulus U Φ (fun n Z => (r n : ℂ) * P Z) f p q a b I x σ)
    {K : Set ℂ} (hK : IsCompact K) (hKG : K ⊆ P '' inwardStrip I x σ) :
    ∀ᶠ n in freeFilter U, K ⊆ rescaledDisk r (fun n => annulusInnerDisk (Φ n) x) n := by
  have hPair' := strip_holomorphic_image hPair (inward_open hI x σ)
    (show inwardStrip I x σ ⊆ returnStrip I from fun _ hz => hz.1)
  let L := Q '' K
  have hL : IsCompact L := hK.image_of_continuousOn
    (fun z hz => (hPair'.2.1.2 z (hKG hz)).continuousAt.continuousWithinAt)
  have hLS : L ⊆ inwardStrip I x σ := image_subset_iff.mpr (hPair'.2.2.2.1.mono_left hKG)
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall (fun _ => empty_subset _)
  obtain ⟨α, γ, s, t, R, hI', hx', hs, hst, ht, hR, hrect⟩ :=
    rectangle_bounds hI hord hL (fun _ hz => (hLS hz).1) hx
  obtain ⟨ε, hεmem, hεmin⟩ := (hL.image
    (continuous_const.mul (Complex.continuous_re.sub continuous_const))).exists_isLeast
      (hne.image Q |>.image (fun z => σ * (z.re - x)))
  have hε : 0 < ε := by
    obtain ⟨z, hz, rfl⟩ := hεmem
    exact (hLS hz).2
  filter_upwards [(hAnn.2 α γ hI' hx').2 s t hs hst ht R hR ε hε] with n hn z hz
  have hQz : Q z ∈ L := mem_image_of_mem Q hz
  have hh := (hn 0).2.2 (Q z) (hrect hQz) (hεmin (mem_image_of_mem _ hQz))
  rw [zero_section_chart, hPair'.2.2.2.2.2 (hKG hz), image_id] at hh
  exact hh

private theorem kernel_avoids_section {U : FreeUltrafilter}
    {I : Set ℝ} {P f : ℂ → ℂ} {r : ℕ → ℝ}
    {p q : ℕ → ℕ} {a b x σ : ℝ} {H : ℕ → ℝ}
    {Φ : (n : ℕ) → ℝ → AddCircle (H n) → ℂ}
    (hP : HolomorphicOn (returnStrip I) P)
    (hI : IsOpen I) (hord : OrdConnected I) (hx : x ∈ I)
    (hAnn : IsSectionAnnulus U Φ (fun n Z => (r n : ℂ) * P Z) f p q a b I x σ)
    {J : Set ℂ} (hJ : IsOpen J)
    (hK : ∀ K : Set ℂ, IsCompact K → K ⊆ J →
      ∀ᶠ n in freeFilter U, K ⊆ rescaledDisk r (fun n => annulusInnerDisk (Φ n) x) n)
    (y : ℝ) : P ⟨x, y⟩ ∉ J := by
  intro hy
  let Z : ℂ := ⟨x, y⟩
  have hZS : Z ∈ returnStrip I := hx
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hJ (P Z) hy
  let m : ℝ → ℂ := fun t => ⟨t, y⟩
  have hm : Continuous m := by
    have he : m = fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I := by
      funext t
      apply Complex.ext <;> simp [m, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    rw [he]
    exact Complex.continuous_ofReal.add continuous_const
  have hcont : ContinuousAt (P ∘ m) x := (show ContinuousAt P (m x) from (hP.2 Z hZS).continuousAt).comp (hm.continuousAt (x := x))
  obtain ⟨ε, hε, he⟩ := Metric.continuousAt_iff.mp hcont (ρ / 2) (half_pos hρ)
  obtain ⟨α, γ, s, t, R, hI', hx', hs, hst, ht, hR, hrect⟩ :=
    rectangle_bounds hI hord (isCompact_singleton (x := Z)) (singleton_subset_iff.mpr hZS) hx
  have hyR : y ∈ Icc (-R) R := (hrect (mem_singleton Z)).2
  have hbJ : Metric.closedBall (P Z) (ρ / 2) ⊆ J :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hevent : ∀ᶠ n in freeFilter U, False := by
    filter_upwards [(hAnn.2 α γ hI' hx').2 s t hs hst ht R hR ε hε,
      hK _ (isCompact_closedBall _ _) hbJ] with n hn hBn
    obtain ⟨g, _, hg, _, _⟩ := (hn 0).2.1
    obtain ⟨hclose, hsec⟩ := hg y hyR
    rw [zero_section_chart] at hsec
    have hPz : P (m (g y)) ∈ Metric.closedBall (P Z) (ρ / 2) :=
      Metric.mem_closedBall.mpr (he (by rwa [Real.dist_eq])).le
    have hmem := hBn hPz
    exact hmem.1 hsec
  let _ : (freeFilter U).NeBot := U.1.neBot
  exact hevent.exists.choose_spec

private theorem kernel_subset_component {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {d : ℕ → ℕ} {v w : ℂ} {D : ℕ → Set ℂ}
    (hzero : ∀ᶠ n in freeFilter U, (0 : ℂ) ∉ closure (D n))
    (hrel : ∀ ε > (0 : ℝ), ∀ᶠ n in freeFilter U, ∀ z ∈ D n,
      ‖rescaledIterate c r d n z / z - 1‖ < ε)
    (hw : w ∈ returnComponent c U r d v) {J : Set ℂ} (hJ : IsDomain J) (hwJ : w ∈ J)
    (hK : ∀ K : Set ℂ, IsCompact K → K ⊆ J → ∀ᶠ n in freeFilter U, K ⊆ D n) :
    J ⊆ returnComponent c U r d v := by
  -- The ratio estimate on the disks gives absolute error on every compact test set.
  have hlim : TendstoLocallyUniformlyOn (rescaledIterate c r d) id (freeFilter U) J := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hJ.2.1).mpr
    intro K hKJ hKc
    obtain ⟨M, hM, hBound⟩ := hKc.isBounded.exists_pos_norm_le
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hK K hKc hKJ, hzero, hrel (ε / M) (div_pos hε hM)] with n hn hn₀ hnr z hz
    have hz₀ : z ≠ 0 := fun e => hn₀ (subset_closure (e ▸ hn hz))
    have he : (rescaledIterate c r d n z / z - 1) * z = rescaledIterate c r d n z - z := by
      field_simp
    rw [dist_comm, dist_eq_norm]
    change ‖rescaledIterate c r d n z - z‖ < ε
    rw [← he, norm_mul]
    calc
      _ ≤ ‖rescaledIterate c r d n z / z - 1‖ * M := by gcongr; exact hBound z hz
      _ < ε / M * M := mul_lt_mul_of_pos_right (hnr z (hn hz)) hM
      _ = ε := div_mul_cancel₀ _ hM.ne'
  have hJS : J ⊆ identityConvergenceSet c U r d := by
    intro z hz
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hJ.2.1 z hz
    exact mem_sUnion_of_mem (Metric.mem_ball_self hρ) ⟨z, ρ, hρ, rfl, hlim.mono hsub⟩
  have hvw : connectedComponentIn (identityConvergenceSet c U r d) w =
      returnComponent c U r d v := (connectedComponentIn_eq hw).symm
  exact hvw ▸ hJ.2.2.subset_connectedComponentIn hwJ hJS

theorem inner_disk_kernel : Specs.YeChenExp.LInnerKernel.inner_disk_kernel_type := by
  intro c U r d p q I P a b x σ v V W A chart Φ D G hc hr hd hv ⟨Q, hPair⟩ hData hx hAnn
  have hData' := hData
  obtain ⟨_, _, hI, _, hord, _, _, _, hcharts, _, _, _⟩ := hData'
  have hP₀ := returnComponent_omits_zero hc hr hd hv
  have hr₀ (n : ℕ) : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr.1 n).ne'
  have hAvoid (s t lo hi : ℝ) (hsub : returnRectangle s t lo hi ⊆ returnStrip I) :
      ∀ᶠ n in freeFilter U, ∀ z ∈ returnRectangle s t lo hi, chart n z ≠ 0 :=
    Eventually.of_forall fun n z hz => mul_ne_zero (hr₀ n)
      (fun e => hP₀ (e ▸ hPair.2.2.1 (hsub hz)))
  -- Transfer the identity return into the strip before applying the annulus exclusion.
  have hAlim := (tendsto_identityConvergenceSet c U r d).mono
    (show A ⊆ identityConvergenceSet c U r d from connectedComponentIn_subset _ _)
  have hdchart := return_converges_identity hPair hI hord hcharts hr.1 hAlim
  obtain ⟨α, γ, _, _, _, hInt, hxInt, _, _, _, _, _⟩ :=
    rectangle_bounds hI hord (isCompact_empty (X := ℂ)) (empty_subset _) hx
  obtain ⟨hNest, hChart⟩ := hAnn.2 α γ hInt hxInt
  obtain ⟨h0, hrel⟩ := (annulus_exclusion hc hData hInt hxInt hAvoid hNest hChart).2 d hd hdchart
  have hzero : ∀ᶠ n in freeFilter U, (0 : ℂ) ∉ closure (D n) := by
    filter_upwards [h0] with n hn hmem
    have h : Continuous (fun z : ℂ => (r n : ℂ) * z) := continuous_const.mul continuous_id
    have hm := h.closure_preimage_subset (annulusInnerDisk (Φ n) x) hmem
    exact hn (by simpa only [mem_preimage, mul_zero] using hm)
  have hrelative : ∀ ε > (0 : ℝ), ∀ᶠ n in freeFilter U, ∀ z ∈ D n,
      ‖rescaledIterate c r d n z / z - 1‖ < ε := by
    intro ε hε
    filter_upwards [hrel ε hε] with n hn z hz
    have h := hn ((r n : ℂ) * z) (subset_closure hz)
    convert h using 2
    dsimp [rescaledIterate, Specs.YeChenExp.Scales.rescaledIterate]
    rw [div_div]
    rfl
  have hcont (K : Set ℂ) (hK : IsCompact K) (hKG : K ⊆ G) :=
    contains_inward_compact hPair hI hord hx hAnn hK hKG
  refine ⟨hzero, fun K hK hKG => hcont K hK hKG, ?_⟩
  intro w hw
  have hS : inwardStrip I x σ ⊆ returnStrip I := fun _ hz => hz.1
  have hGpair := strip_holomorphic_image hPair (inward_open hI x σ) hS
  have hG : IsDomain G := ⟨⟨w, hw⟩, hGpair.2.1.1,
    (inward_convex hord x σ).isPreconnected.image P
      (fun z hz => (hGpair.1.2 z hz).continuousAt.continuousWithinAt)⟩
  apply Subset.antisymm
  · intro z hz
    obtain ⟨J, ⟨hJ, hwJ, hJK⟩, hzJ⟩ := mem_sUnion.mp hz
    have hwA : w ∈ A := image_subset_iff.mpr (hPair.2.2.1.mono_left hS) hw
    have hJA := kernel_subset_component hzero hrelative hwA hJ hwJ hJK
    let F : ℂ → ℝ := fun z => σ * ((Q z).re - x)
    have hF : ContinuousOn F J := continuous_const.continuousOn.mul
      ((Complex.continuous_re.comp_continuousOn
        (fun z hz => (hPair.2.1.2 z (hJA hz)).continuousAt.continuousWithinAt)).sub
        continuous_const.continuousOn)
    have hFn : ∀ t ∈ J, F t ≠ 0 := by
      intro t ht ht₀
      have hQx : (Q t).re = x := by
        have hs₀ : σ ≠ 0 := by rcases hAnn.1 with h | h <;> simp [h]
        exact sub_eq_zero.mp ((mul_eq_zero.mp ht₀).resolve_left hs₀)
      have he : (⟨x, (Q t).im⟩ : ℂ) = Q t := Complex.ext hQx.symm rfl
      have hform := kernel_avoids_section hPair.1 hI hord hx hAnn hJ.2.1 hJK (Q t).im
      rw [he, hPair.2.2.2.2.2 (hJA ht)] at hform
      exact hform ht
    have hFw : 0 < F w := (hGpair.2.2.2.1 hw).2
    have hpos : F '' J ⊆ Ioi 0 := by
      have hsplit := (hJ.2.2.image F hF).subset_or_subset isOpen_Ioi isOpen_Iio
        (disjoint_left.mpr (fun y (hy : 0 < y) (hy' : y < 0) => (lt_asymm hy hy')))
        (show F '' J ⊆ Ioi 0 ∪ Iio 0 from fun _ ⟨t, ht, he⟩ =>
          he ▸ (lt_or_gt_of_ne (hFn t ht).symm))
      exact hsplit.resolve_right (fun hn => lt_asymm hFw (hn (mem_image_of_mem F hwJ)))
    exact ⟨Q z, ⟨hPair.2.2.2.1 (hJA hzJ), hpos (mem_image_of_mem F hzJ)⟩,
      hPair.2.2.2.2.2 (hJA hzJ)⟩
  · exact fun z hz => mem_sUnion_of_mem hz ⟨hG, hw, fun K hK hKG => hcont K hK hKG⟩

open private pair_deriv_mul deriv_eq_of_eqOn_open from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private unitDisk_hyperbolic disk_cover_at from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic

private theorem inside_simplyConnected {H : ℝ} (hH : 0 < H) {Φ : ℝ → AddCircle H → ℂ}
    {x : ℝ} {loop : Specs.YeChenExp.JordanSides.RegularJordanLoop}
    (hl : ∀ t : ℝ, loop.curve (t : Specs.YeChenExp.JordanSides.ParameterCircle) =
      Φ x (↑(H * t))) :
    IsOpen (annulusInnerDisk Φ x) ∧ IsSimplyConnected (annulusInnerDisk Φ x) := by
  obtain ⟨_, E, hside⟩ := section_sides hH hl
  obtain ⟨B, C, hs, hsc⟩ := regularJordanSeparation loop
  have hBC : B = annulusInnerDisk Φ x := by
    by_contra hne
    have hBu : B ∪ C = annulusInnerDisk Φ x ∪ E := hs.union_eq.trans hside.union_eq.symm
    rcases hs.connected_inside.isPreconnected.subset_or_subset
      hside.open_inside hside.open_outside hside.disjoint (hBu ▸ subset_union_left) with hb | hb
    · have hne' := hs.connected_inside.nonempty
      obtain ⟨z, hz⟩ := hne'
      have := hside.connected_inside.isPreconnected.subset_or_subset hs.open_inside hs.open_outside
        hs.disjoint (hBu.symm ▸ subset_union_left)
      exact hne (hb.antisymm (this.resolve_right (fun h => hs.disjoint.le_bot ⟨hz, h (hb hz)⟩)))
    · obtain ⟨z, hz⟩ := hs.connected_inside.nonempty
      have hsub := hside.connected_outside.isPreconnected.subset_or_subset hs.open_inside hs.open_outside
        hs.disjoint (hBu.symm ▸ subset_union_right)
      exact hside.unbounded_outside (hs.bounded_inside.subset
        (hsub.resolve_right (fun h => hs.disjoint.le_bot ⟨hz, h (hb hz)⟩)))
  exact ⟨hside.open_inside, hBC ▸ hsc⟩

private theorem rescaled_inner_riemann {U : FreeUltrafilter}
    {H : ℕ → ℝ} {Φ : (n : ℕ) → ℝ → AddCircle (H n) → ℂ} {α γ σ x : ℝ}
    {r : ℕ → ℝ} {w : ℂ}
    (hr : ∀ n, 0 < r n) (hx : x ∈ Icc α γ)
    (hH : ∀ᶠ n in freeFilter U, 0 < H n)
    (hnest : ∀ᶠ n in freeFilter U, AnnulusNestingOn (Φ n) id α γ σ)
    (hw : ∀ᶠ n in freeFilter U, w ∈ rescaledDisk r (fun n => annulusInnerDisk (Φ n) x) n)
    (h0 : ∀ᶠ n in freeFilter U, (0 : ℂ) ∉ closure
      (rescaledDisk r (fun n => annulusInnerDisk (Φ n) x) n)) :
    ∀ᶠ n in freeFilter U, IsOpen (rescaledDisk r (fun n => annulusInnerDisk (Φ n) x) n) ∧
      IsSimplyConnected (rescaledDisk r (fun n => annulusInnerDisk (Φ n) x) n) ∧
      (0 : ℂ) ∉ rescaledDisk r (fun n => annulusInnerDisk (Φ n) x) n ∧
      w ∈ rescaledDisk r (fun n => annulusInnerDisk (Φ n) x) n := by
  filter_upwards [hH, hnest, hw, h0] with n hHn hn hwn h0n
  obtain ⟨loop, hl⟩ := hn.2.1 x hx
  obtain ⟨ho, hs⟩ := inside_simplyConnected hHn hl
  let e : ℂ ≃ₜ ℂ := Homeomorph.smul (Units.mk0 (r n : ℂ) (Complex.ofReal_ne_zero.mpr (hr n).ne'))
  exact ⟨ho.preimage (continuous_const.mul continuous_id), e.isSimplyConnected_preimage.mpr hs,
    fun hz => h0n (subset_closure hz), hwn⟩

private theorem normalized_pair_on_domain {G : Set ℂ} {w : ℂ}
    (ho : IsOpen G) (hs : IsSimplyConnected G) (h0 : (0 : ℂ) ∉ G) (hw : w ∈ G) :
    let R := normalizedRiemannPair G w
    IsNormalizedRiemannPair G w R.1 R.2 ∧ BiholomorphicPair unitDisk G R.1 R.2 := by
  intro R
  have hp := normalized_riemann_pair (isRiemannComponent_of_domain ho hs
    (fun h => h0 (h ▸ mem_univ _)) hw)
  exact ⟨hp, (hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hw) ▸ hp.2.1⟩

private theorem tendsto_compact_eval {ι : Type} {l : Filter ι}
    {O : ι → Set ℂ} {S : Set ℂ} {f : ι → ℂ → ℂ} {g : ℂ → ℂ}
    (h : HolomorphicConvergesOn l O S f g) {y : ι → ℂ} {z : ℂ}
    (hz : z ∈ S) (hy : Tendsto y l (𝓝 z)) :
    (∀ᶠ i in l, y i ∈ O i) ∧ Tendsto (fun i => f i (y i)) l (𝓝 (g z)) := by
  obtain ⟨δ, hδ, hδS⟩ := Metric.isOpen_iff.mp h.1.1 z hz
  let K := Metric.closedBall z (δ / 2)
  have hKS : K ⊆ S := (Metric.closedBall_subset_ball (by linarith)).trans hδS
  have hyK : ∀ᶠ i in l, y i ∈ K :=
    hy.eventually (Metric.closedBall_mem_nhds _ (half_pos hδ))
  obtain ⟨hO, hU⟩ := h.2.2 (isCompact_closedBall z (δ / 2)) hKS
  exact ⟨(hyK.and hO).mono fun _ hi => hi.2 hi.1,
    hU.tendsto_comp (h.1.2 z hz).continuousAt.continuousWithinAt
      (tendsto_nhdsWithin_iff.mpr ⟨hy, hyK⟩)⟩

private theorem marked_positive_ultralimit (U : FreeUltrafilter) (O : ℕ → Set ℂ)
    (G : Set ℂ) (f : ℕ → ℂ → ℂ) (z b : ℂ) (lo hi : ℝ) (hlo : 0 < lo)
    (hG : IsDomain G) (hz : z ∈ G)
    (hf : ∀ᶠ n in freeFilter U, UnivalentOn (O n) (f n) ∧
      f n z = b ∧ ∃ t ∈ Icc lo hi, deriv (f n) z = (t : ℂ))
    (hK : ∀ K : Set ℂ, IsCompact K → K ⊆ G → ∀ᶠ n in freeFilter U, K ⊆ O n) :
    ∃ g : ℂ → ℂ, UnivalentOn G g ∧ g z = b ∧
      (∃ t : ℝ, 0 < t ∧ deriv g z = (t : ℂ)) ∧
      HolomorphicConvergesOn (freeFilter U) O G f g := by
  let B := ({b} : Set ℂ)
  let A := Complex.ofReal '' Icc lo hi
  have hA : IsCompact A := isCompact_Icc.image Complex.continuous_ofReal
  have hA₀ : (0 : ℂ) ∉ A := by
    rintro ⟨t, ht, he⟩
    exact (Complex.ofReal_ne_zero.mpr (hlo.trans_le ht.1).ne') he
  have hmarked : ∀ᶠ n in freeFilter U, UnivalentOn (O n) (f n) ∧
      f n z ∈ B ∧ deriv (f n) z ∈ A := by
    filter_upwards [hf] with n ⟨hn, he, t, ht, ht'⟩
    exact ⟨hn, he, t, ht, ht'.symm⟩
  obtain ⟨g, hg, hgz, ⟨t, ht, htd⟩, hlim⟩ :=
    koebe_marked_ultralimit U O G f (fun _ => z) z B A hG hz tendsto_const_nhds
      isCompact_singleton hA hA₀ hmarked hK
  exact ⟨g, hg, hgz, ⟨t, hlo.trans_le ht.1, htd.symm⟩, hlim⟩

private theorem riemann_slope_bounds {O : Set ℂ} {w : ℂ} {f g : ℂ → ℂ} {s t : ℝ}
    (hs : 0 < s) (hball : Metric.ball w s ⊆ O) (hO : (0 : ℂ) ∉ O)
    (h : BiholomorphicPair unitDisk O f g) (hfw : f 0 = w)
    (ht : 0 < t) (hft : deriv f 0 = (t : ℂ)) :
    t ∈ Icc s (4 * ‖w‖) ∧ deriv g w = ((t⁻¹ : ℝ) : ℂ) := by
  have hz : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hgw : g w = 0 := hfw ▸ h.2.2.2.2.1 hz
  have hd := pair_deriv_mul h hz
  rw [hfw, hft] at hd
  have hgd : deriv g w = ((t⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv]
    exact eq_inv_of_mul_eq_one_left hd
  have hle := Complex.norm_deriv_le_div_of_mapsTo_ball
    (f := g) (R₂ := 1) (fun z hz => (h.2.1.2 z (hball hz)).differentiableWithinAt)
      (fun z hz => by rw [hgw]; exact Metric.ball_subset_closedBall (h.2.2.2.1 (hball hz))) hs
  rw [hgd, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)] at hle
  have hLo : s ≤ t := by
    have h' := (div_le_div_iff₀ ht hs).mp (show 1 / t ≤ 1 / s by rwa [one_div])
    simpa using h'
  have hq := quarter f 0 1 zero_lt_one ⟨h.1, h.2.2.2.2.1.injOn⟩
  have hn : (0 : ℂ) ∉ Metric.ball w (t / 4) := by
    intro hmem
    apply hO
    have hmem' : (0 : ℂ) ∈ disk (f 0) (1 * ‖deriv f 0‖ / 4) := by
      rwa [hfw, hft, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, one_mul]
    exact image_subset_iff.mpr h.2.2.1 (hq hmem')
  have hh : t / 4 ≤ ‖w‖ := by simpa [Metric.mem_ball, dist_zero_left] using hn
  exact ⟨⟨hLo, by linarith⟩, hgd⟩

private theorem disk_normalized_unique {G : Set ℂ} {f g F Q : ℂ → ℂ} {w : ℂ}
    (hf : BiholomorphicPair unitDisk G f g) (hF : BiholomorphicPair unitDisk G F Q)
    (hf0 : f 0 = w) (hF0 : F 0 = w)
    (hdf : ∃ r : ℝ, 0 < r ∧ deriv f 0 = (r : ℂ))
    (hdF : ∃ r : ℝ, 0 < r ∧ deriv F 0 = (r : ℂ)) :
    EqOn f F unitDisk ∧ EqOn g Q G := by
  obtain ⟨c, hc, hfF, hgQ⟩ := riemann_pair_rotation hF hf hF0 hf0
  obtain ⟨s, hs, hds⟩ := hdf
  obtain ⟨t, ht, hdt⟩ := hdF
  have hz : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hd := deriv_eq_of_eqOn_open hf.1.1 hz hfF
  have hlin : HasDerivAt (fun z : ℂ => c * z) c 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul c
  have hFderiv : HasDerivAt F (deriv F 0) ((fun z : ℂ => c * z) 0) := by
    simpa only [mul_zero] using (hF.1.2 0 hz).hasDerivAt
  have hcomp := hFderiv.comp 0 hlin
  have he : (s : ℂ) = (t : ℂ) * c := by
    rw [hds] at hd
    refine hd.trans ?_
    simpa only [Function.comp_def, mul_zero, hdt] using hcomp.deriv
  have hst := congrArg norm he
  rw [norm_mul, hc, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos ht] at hst
  have hc₁ : c = 1 := by
    rw [hst] at he
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne') (he.symm.trans (mul_one _).symm)
  simpa only [hc₁, one_mul] using And.intro hfF hgQ.symm

private theorem mapsTo_disk_of_univalent_limit {U : FreeUltrafilter}
    {D : ℕ → Set ℂ} {G : Set ℂ} {φn : ℕ → ℂ → ℂ} {φ : ℂ → ℂ}
    (hG : IsDomain G) (hφ : UnivalentOn G φ)
    (hlim : HolomorphicConvergesOn (freeFilter U) D G φn φ)
    (hmap : ∀ᶠ n in freeFilter U, MapsTo (φn n) (D n) unitDisk) :
    MapsTo φ G unitDisk := by
  let _ : (freeFilter U).NeBot := U.1.neBot
  have hclosed : MapsTo φ G (Metric.closedBall 0 1) := by
    intro z hz
    obtain ⟨hzD, hzlim⟩ := tendsto_compact_eval hlim hz
      (tendsto_const_nhds (x := z))
    apply Metric.isClosed_closedBall.mem_of_tendsto hzlim
    filter_upwards [hzD, hmap] with n hn hmn
    exact Metric.ball_subset_closedBall (hmn hn)
  intro z hz
  obtain ⟨s, hs, hball⟩ := Metric.isOpen_iff.mp hG.2.1 z hz
  have hu : UnivalentOn (Metric.ball z s) φ :=
    ⟨⟨Metric.isOpen_ball, fun y hy => hφ.1.2 y (hball hy)⟩, hφ.2.mono hball⟩
  have hd := UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
    G φ hG hφ.1 hφ.2 z hz
  have hsub : Metric.ball (φ z) (s * ‖deriv φ z‖ / 4) ⊆ Metric.closedBall 0 1 :=
    (quarter φ z s hs hu).trans (image_subset_iff.mpr (hclosed.mono_left hball))
  have hpos : 0 < s * ‖deriv φ z‖ / 4 := by positivity
  have hmem := interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self hpos)
  rw [interior_closedBall _ (one_ne_zero : (1 : ℝ) ≠ 0)] at hmem
  exact hmem

private theorem normalized_kernel_convergence (U : FreeUltrafilter) (D : ℕ → Set ℂ)
    (G : Set ℂ) (w : ℂ) (ho : IsOpen G) (hs : IsSimplyConnected G)
    (h0 : (0 : ℂ) ∉ G) (hw : w ∈ G)
    (hD : ∀ᶠ n in freeFilter U, IsOpen (D n) ∧ IsSimplyConnected (D n) ∧
      (0 : ℂ) ∉ D n ∧ w ∈ D n)
    (hK : ∀ K : Set ℂ, IsCompact K → K ⊆ G → ∀ᶠ n in freeFilter U, K ⊆ D n)
    (hkernel : diskKernel (freeFilter U) D w = G) :
    let R := normalizedRiemannPair G w
    let Rn := fun n => normalizedRiemannPair (D n) w
    IsNormalizedRiemannPair G w R.1 R.2 ∧
    (∀ᶠ n in freeFilter U, IsNormalizedRiemannPair (D n) w (Rn n).1 (Rn n).2) ∧
    HolomorphicConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk (fun n => (Rn n).1) R.1 ∧
    HolomorphicConvergesOn (freeFilter U) D G (fun n => (Rn n).2) R.2 := by
  intro R Rn
  let _ : (freeFilter U).NeBot := U.1.neBot
  let ψn := fun n => (Rn n).1
  let φn := fun n => (Rn n).2
  obtain ⟨hR, hRpair⟩ := normalized_pair_on_domain ho hs h0 hw
  have hRn : ∀ᶠ n in freeFilter U,
      IsNormalizedRiemannPair (D n) w (ψn n) (φn n) ∧
      BiholomorphicPair unitDisk (D n) (ψn n) (φn n) := by
    filter_upwards [hD] with n ⟨hon, hsn, h0n, hwn⟩
    exact normalized_pair_on_domain hon hsn h0n hwn
  have hz : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hdisc : IsDomain unitDisk := ⟨⟨0, hz⟩, Metric.isOpen_ball, (convex_ball _ _).isPreconnected⟩
  have hG : IsDomain G := ⟨⟨w, hw⟩, ho, hs.isPathConnected.isConnected.isPreconnected⟩
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.mp ho w hw
  let s := ρ / 2
  let C := 4 * ‖w‖
  have hsp : 0 < s := half_pos hρ
  have hCp : 0 < C := by
    have hw₀ : w ≠ 0 := fun he => h0 (he ▸ hw)
    exact mul_pos (by norm_num) (norm_pos_iff.mpr hw₀)
  have hball : ∀ᶠ n in freeFilter U, Metric.ball w s ⊆ D n :=
    (hK _ (isCompact_closedBall w s) ((Metric.closedBall_subset_ball (by dsimp [s]; linarith)).trans hb)).mono
      fun _ h => Metric.ball_subset_closedBall.trans h
  have hbds : ∀ᶠ n in freeFilter U,
      (UnivalentOn unitDisk (ψn n) ∧ ψn n 0 = w ∧ ∃ t ∈ Icc s C, deriv (ψn n) 0 = (t : ℂ)) ∧
      (UnivalentOn (D n) (φn n) ∧ φn n w = 0 ∧
        ∃ t ∈ Icc C⁻¹ s⁻¹, deriv (φn n) w = (t : ℂ)) := by
    filter_upwards [hRn, hD, hball] with n ⟨hn, hp⟩ ⟨_, _, h0n, _⟩ hb
    obtain ⟨t, ht, hdt⟩ := hn.2.2.2
    obtain ⟨htI, hdg⟩ := riemann_slope_bounds hsp hb h0n hp hn.2.2.1 ht hdt
    refine ⟨⟨⟨hp.1, hp.2.2.2.2.1.injOn⟩, hn.2.2.1, t, htI, hdt⟩,
      ⟨hp.2.1, hp.2.2.2.2.2.injOn⟩, hn.2.2.1 ▸ hp.2.2.2.2.1 hz, t⁻¹, ?_, hdg⟩
    exact ⟨inv_anti₀ ht htI.2, inv_anti₀ hsp htI.1⟩
  obtain ⟨ψ, hψ, hψ0, hψd, hψlim⟩ :=
    marked_positive_ultralimit U (fun _ => unitDisk) unitDisk ψn 0 w s C hsp
      hdisc hz (hbds.mono fun _ h => h.1) (fun _ _ h => Eventually.of_forall fun _ => h)
  obtain ⟨φ, hφ, _, _, hφlim⟩ :=
    marked_positive_ultralimit U D G φn w 0 C⁻¹ s⁻¹ (inv_pos.mpr hCp)
      hG hw (hbds.mono fun _ h => h.2) hK
  have hφmap : MapsTo φ G unitDisk :=
    mapsTo_disk_of_univalent_limit hG hφ hφlim (hRn.mono fun _ hn => hn.2.2.2.2.1)
  obtain ⟨E, _, _, hEO, _, hinv, _, hinvlim, _⟩ :=
    inverseOnCompacta (freeFilter U) (fun _ => unitDisk) unitDisk ψn ψ hψlim hψ.2
  -- The images of the univalent approximants exhaust the image of the limit on compacta.
  have hψmap : MapsTo ψ unitDisk G := by
    have hImage : IsDomain (ψ '' unitDisk) :=
      ⟨hdisc.1.image _, hinv.2.1.1, hdisc.2.2.image ψ
        (fun z hz => (hψ.1.2 z hz).continuousAt.continuousWithinAt)⟩
    have hk' : ∀ K : Set ℂ, IsCompact K → K ⊆ ψ '' unitDisk → ∀ᶠ n in freeFilter U, K ⊆ D n := by
      intro K hK' hKS
      filter_upwards [(hinvlim.2.2 hK' hKS).1, hRn] with n hn hRn' z hz
      obtain ⟨u, hu, rfl⟩ := hn hz
      exact hRn'.2.2.2.1 ((hEO n hu).1)
    intro z hz
    rw [← hkernel]
    exact mem_sUnion_of_mem (mem_image_of_mem ψ hz) ⟨hImage, ⟨0, Metric.mem_ball_self zero_lt_one, hψ0⟩, hk'⟩
  have hleft : LeftInvOn φ ψ unitDisk := by
    intro z hz
    have ht := (tendsto_compact_eval hψlim hz tendsto_const_nhds).2
    have hcomp := (tendsto_compact_eval hφlim (hψmap hz) ht).2
    exact tendsto_nhds_unique_of_eventuallyEq hcomp tendsto_const_nhds
      (hRn.mono fun _ hn => hn.2.2.2.2.2.1 hz)
  have hright : RightInvOn φ ψ G := by
    intro z hz
    obtain ⟨hzn, ht⟩ := tendsto_compact_eval hφlim hz tendsto_const_nhds
    have hcomp := (tendsto_compact_eval hψlim (hφmap hz) ht).2
    exact tendsto_nhds_unique_of_eventuallyEq hcomp tendsto_const_nhds
      ((hRn.and hzn).mono fun _ hn => hn.1.2.2.2.2.2.2 hn.2)
  obtain ⟨hψeq, hφeq⟩ := disk_normalized_unique
    ⟨hψ.1, hφ.1, hψmap, hφmap, hleft, hright⟩ hRpair hψ0 hR.2.2.1 hψd hR.2.2.2
  refine ⟨hR, hRn.mono (fun _ h => h.1), ⟨hRpair.1, hψlim.2.1, ?_⟩,
    ⟨hRpair.2.1, hφlim.2.1, ?_⟩⟩
  · intro K hKc hKS
    obtain ⟨he, hl⟩ := hψlim.2.2 hKc hKS
    exact ⟨he, hl.congr_right (hψeq.mono hKS)⟩
  · intro K hKc hKS
    obtain ⟨he, hl⟩ := hφlim.2.2 hKc hKS
    exact ⟨he, hl.congr_right (hφeq.mono hKS)⟩

open private plane_cover_of_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
open private diskRadialPotential diskRadialPotential_deriv diskRadialPotential_eq from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic

private theorem hyperbolic_distance_in_disk_coordinates {G : Set ℂ} {ψ φ : ℂ → ℂ}
    (hs : IsSimplyConnected G) (hp : BiholomorphicPair unitDisk G ψ φ)
    {z w : ℂ} (hz : z ∈ G) (hw : w ∈ G) :
    hyperbolicDistance G z w = hyperbolicDistance unitDisk (φ z) (φ w) := by
  have hG : ∀ z ∈ G, IsHyperbolicComponent G z := by
    intro z hz
    have hcomp := hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hz
    refine ⟨hp.2.1.1, ψ ∘ DiskPhiInv (φ z), ?_⟩
    rw [hcomp]
    simpa only [hp.2.2.2.2.2 hz] using
      (disk_cover_at (plane_cover_of_pair hp) (hp.2.2.2.1 hz))
  have hle := hyperbolicDistance_contract hp.2.1 hp.2.2.2.1 hG unitDisk_hyperbolic
    (x := z) (y := w)
  have hge := hyperbolicDistance_contract hp.1 hp.2.2.1 unitDisk_hyperbolic hG
    (x := φ z) (y := φ w)
  rw [hp.2.2.2.2.2 hz, hp.2.2.2.2.2 hw] at hge
  exact le_antisymm hge hle

private theorem tendsto_hyperbolic_distance_disk {l : Filter ℕ} {u v : ℂ}
    {un vn : ℕ → ℂ} (hu : u ∈ unitDisk) (hv : v ∈ unitDisk)
    (huE : ∀ᶠ n in l, un n ∈ unitDisk) (hvE : ∀ᶠ n in l, vn n ∈ unitDisk)
    (huL : Tendsto un l (𝓝 u)) (hvL : Tendsto vn l (𝓝 v)) :
    Tendsto (fun n => hyperbolicDistance unitDisk (un n) (vn n)) l
      (𝓝 (hyperbolicDistance unitDisk u v)) := by
  have hnorm {z : ℂ} (hz : z ∈ unitDisk) : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hPhi {a z : ℂ} (ha : a ∈ unitDisk) (hz : z ∈ unitDisk) :
      ‖DiskPhi a z‖ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [norm_nonneg (DiskPhi a z)],
      hnorm ((DiskAutomorphisms.phi_biholomorphicPair a ha).2.2.1 hz)⟩
  have hden : 1 - star u * v ≠ 0 := by
    intro he
    have hn := congrArg norm (sub_eq_zero.mp he)
    rw [norm_mul, norm_star, norm_one] at hn
    have hh : ‖u‖ * ‖v‖ < 1 := by
      nlinarith [hnorm hu, hnorm hv, norm_nonneg u, norm_nonneg v,
        mul_lt_mul_of_pos_right (hnorm hv) (show (0 : ℝ) < 1 by norm_num),
        mul_le_mul_of_nonneg_right (hnorm hu).le (norm_nonneg v)]
    exact (ne_of_lt hh) hn.symm
  have hstar : Tendsto (fun n => star (un n)) l (𝓝 (star u)) :=
    (continuous_star.continuousAt.tendsto).comp huL
  have hphi : Tendsto (fun n => DiskPhi (un n) (vn n)) l (𝓝 (DiskPhi u v)) :=
    (hvL.sub huL).div (tendsto_const_nhds.sub (hstar.mul hvL)) hden
  have hL := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((diskRadialPotential_deriv (hPhi hu hv)).continuousAt.tendsto.comp hphi.norm)
  rw [diskRadialPotential_eq (hPhi hu hv), ← hyperbolicDistance_unitDisk hu hv] at hL
  apply hL.congr'
  filter_upwards [huE, hvE] with n hn hm
  change ENNReal.ofReal (diskRadialPotential ‖DiskPhi (un n) (vn n)‖) =
    Specs.YeChenExp.Geometry.hyperbolicDistance unitDisk (un n) (vn n)
  rw [hyperbolicDistance_unitDisk hn hm, diskRadialPotential_eq (hPhi hn hm)]

theorem inner_disk_riemann_limit : Specs.YeChenExp.LInnerKernel.inner_disk_riemann_limit_type := by
  intro c U r d p q I P a b x σ v V W A chart Φ D G hc hr hd hv hP hData hx hAnn w hw R Rn
  obtain ⟨hzero, hK, hkernel⟩ := inner_disk_kernel hc hr hd hv hP hData hx hAnn
  obtain ⟨Q, hPair⟩ := hP
  have hI := hData.2.2.1
  have hord := hData.2.2.2.2.1
  have hS : inwardStrip I x σ ⊆ returnStrip I := fun _ hz => hz.1
  have hGpair := strip_holomorphic_image hPair (inward_open hI x σ) hS
  have ho : IsOpen G := hGpair.2.1.1
  have hs : IsSimplyConnected G := by
    have hne : (inwardStrip I x σ).Nonempty := (nonempty_of_mem hw).of_image
    let _ := (inward_convex hord x σ).contractibleSpace hne
    exact (Aut.homeomorphOfPair hGpair).symm.toHomotopyEquiv.simplyConnectedSpace
  have h0 : (0 : ℂ) ∉ G := fun h =>
    returnComponent_omits_zero hc hr hd hv (image_subset_iff.mpr (hPair.2.2.1.mono_left hS) h)
  obtain ⟨α, γ, _, _, _, hInt, hxInt, _, _, _, _, _⟩ :=
    rectangle_bounds hI hord (isCompact_empty (X := ℂ)) (empty_subset _) hx
  have hpos := hData.2.2.2.2.2.2.2.1
  have hH : ∀ᶠ n in freeFilter U, 0 < returnHeight (p n) (q n) a b :=
    hpos.mono fun _ hn => period_positive hn.1 hn.2 hData.2.2.2.2.2.1 hData.2.2.2.2.2.2.1
  have hwD : ∀ᶠ n in freeFilter U, w ∈ D n :=
    (hK _ isCompact_singleton (singleton_subset_iff.mpr hw)).mono fun _ hn =>
      hn (mem_singleton w)
  have hD := rescaled_inner_riemann hr.1 (Ioo_subset_Icc_self hxInt) hH
    (hAnn.2 α γ hInt hxInt).1 hwD hzero
  obtain ⟨hR, hRn, hψ, hφ⟩ :=
    normalized_kernel_convergence U D G w ho hs h0 hw hD hK (hkernel w hw)
  refine ⟨hR, hRn, hψ, hφ, ?_⟩
  intro u v un vn hu hv huL hvL
  obtain ⟨huD, huφ⟩ := tendsto_compact_eval hφ hu huL
  obtain ⟨hvD, hvφ⟩ := tendsto_compact_eval hφ hv hvL
  have hp := (normalized_pair_on_domain ho hs h0 hw).2
  have hpE : ∀ᶠ n in freeFilter U, BiholomorphicPair unitDisk (D n) (Rn n).1 (Rn n).2 :=
    hD.mono fun _ ⟨hon, hsn, h0n, hwn⟩ => (normalized_pair_on_domain hon hsn h0n hwn).2
  have huE := (hpE.and huD).mono fun _ hn => hn.1.2.2.2.1 hn.2
  have hvE := (hpE.and hvD).mono fun _ hn => hn.1.2.2.2.1 hn.2
  have hdist := tendsto_hyperbolic_distance_disk (hp.2.2.2.1 hu) (hp.2.2.2.1 hv)
    huE hvE huφ hvφ
  rw [← hyperbolic_distance_in_disk_coordinates hs hp hu hv] at hdist
  apply hdist.congr'
  filter_upwards [hD, hpE, huD, hvD] with n hn hpn hun hvn
  exact (hyperbolic_distance_in_disk_coordinates hn.2.1 hpn hun hvn).symm

end YeChenExp
