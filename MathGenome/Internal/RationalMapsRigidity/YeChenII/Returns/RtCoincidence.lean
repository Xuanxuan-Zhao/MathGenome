import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCoincidence
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtTranslations
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtLocalPeriods
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import Batteries.Tactic.OpenPrivate

open Set Filter Function Metric
open scoped Topology

namespace YeChenII
open DiskSpec (S finiteChart sphereInfty)

open private normalized_affine univalent_deriv_ne from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe

private theorem diskDomain {r : ℝ} (hr : 0 < r) : DiskSpec.IsDomain (ball (0 : ℂ) r) :=
  ⟨⟨0, mem_ball_self hr⟩, isOpen_ball, (convex_ball _ _).isPreconnected⟩

private theorem scaledGrowth {r : ℝ} {F : ℂ → ℂ}
    (hr : 0 < r) (hF : DiskSpec.UnivalentOn (ball 0 r) F) {z : ℂ}
    (hz : z ∈ ball 0 r) :
    ‖z‖ * ‖deriv F 0‖ ≤ ‖F z - F 0‖ * (1 + ‖z‖ / r)^2 ∧
    ‖F z - F 0‖ * (1 - ‖z‖ / r)^2 ≤ ‖z‖ * ‖deriv F 0‖ := by
  have hne := univalent_deriv_ne hr hF (mem_ball_self hr)
  have hd : 0 < r * ‖deriv F 0‖ := mul_pos hr (norm_pos_iff.mpr hne)
  let u := z / (r : ℂ)
  have hu : ‖u‖ = ‖z‖ / r := by simp [u, abs_of_pos hr]
  have hu' : u ∈ DiskSpec.unitDisk := by
    change u ∈ ball 0 1
    rw [mem_ball_zero_iff, hu, div_lt_one hr]
    exact mem_ball_zero_iff.mp hz
  have he : (r : ℂ) * u = z := by
    dsimp [u]
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  have hh := koebeGrowth _ (normalized_affine hr hF).1 u hu'
  simp only [zero_add, he, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr, hu] at hh
  have hpos : 0 < (1 - ‖z‖ / r) := by
    rw [sub_pos, div_lt_one hr]
    exact mem_ball_zero_iff.mp hz
  have heq : ‖z‖ / r * (r * ‖deriv F 0‖) = ‖z‖ * ‖deriv F 0‖ := by
    field_simp
  constructor
  · have h := (le_div_iff₀ hd).mp hh.1
    rw [div_mul_eq_mul_div, heq] at h
    exact (div_le_iff₀ (by positivity)).mp h
  · have h := (div_le_iff₀ hd).mp hh.2
    rw [div_mul_eq_mul_div, heq] at h
    exact (le_div_iff₀ (pow_pos hpos 2)).mp h

theorem orderedChartTransition : RtCoincidenceSpec.orderedChartTransition_type := by
  intro r F G hr hF hG h0 hd
  let U := ball (0 : ℂ) (r / 16)
  -- The quarter theorem on this smaller disk also bounds the inverse images.
  let V := ball (0 : ℂ) (r / 3)
  have hsub : V ⊆ ball 0 r := ball_subset_ball (by linarith)
  have hGV : DiskSpec.UnivalentOn V G :=
    ⟨⟨isOpen_ball, fun _ hz => hG.1.2 _ (hsub hz)⟩, hG.2.mono hsub⟩
  have ha : 0 < ‖deriv G 0‖ :=
    norm_pos_iff.mpr (univalent_deriv_ne hr hG (mem_ball_self hr))
  have hFU : MapsTo F U (G '' V) := by
    intro z hz
    have hz' : ‖z‖ < r / 16 := mem_ball_zero_iff.mp hz
    have hzr : z ∈ ball 0 r := mem_ball_zero_iff.mpr (by linarith)
    have hs := (scaledGrowth hr hF hzr).2
    have hsq : (15 / 16 : ℝ)^2 ≤ (1 - ‖z‖ / r)^2 := by
      apply pow_le_pow_left₀ (by norm_num) _ 2
      have := (div_lt_iff₀ hr).mpr (show ‖z‖ < 1 / 16 * r by linarith)
      linarith
    have hbound : ‖F z - F 0‖ * (15 / 16 : ℝ)^2 ≤ r / 16 * ‖deriv G 0‖ :=
      calc
        _ ≤ ‖F z - F 0‖ * (1 - ‖z‖ / r)^2 :=
          mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
        _ ≤ ‖z‖ * ‖deriv F 0‖ := hs
        _ ≤ _ := mul_le_mul hz'.le hd (norm_nonneg _) (by positivity)
    apply quarter G 0 (r / 3) (by positivity) hGV
    change F z ∈ ball (G 0) _
    rw [mem_ball, dist_eq_norm, ← h0]
    nlinarith [mul_pos hr ha]
  obtain ⟨J, hJ, _⟩ :=
    D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_inverse V G
      (diskDomain (by positivity)) hGV.1 hGV.2
  let T := J ∘ F
  have hTV : MapsTo T U V := hJ.2.2.2.1.comp hFU
  have hGT : ∀ z ∈ U, G (T z) = F z := fun z hz => hJ.2.2.2.2.2 (hFU hz)
  have hzU : 0 ∈ U := mem_ball_self (by positivity)
  have hT0 : T 0 = 0 :=
    hGV.2 (hTV hzU) (mem_ball_self (by positivity)) ((hGT 0 hzU).trans h0)
  refine ⟨T, ⟨isOpen_ball, ?_⟩, hT0, fun _ hz => hsub (hTV hz), hGT, ?_⟩
  · intro z hz
    exact (hJ.2.1.2 _ (hFU hz)).comp z
      (hF.1.2 _ (ball_subset_ball (by linarith : r / 16 ≤ r) hz))
  · intro z hz
    have hz' : z ∈ U := mem_ball_zero_iff.mpr (by linarith)
    have hzr : z ∈ ball 0 r := mem_ball_zero_iff.mpr (by linarith)
    have h₁ := (scaledGrowth hr hG (hsub (hTV hz'))).1
    have h₂ := (scaledGrowth hr hF hzr).2
    rw [hGT z hz', ← h0] at h₁
    have hx : ‖T z‖ / r ≤ 1 / 3 :=
      (div_le_iff₀ hr).mpr (by
        have hv : ‖T z‖ < r / 3 := mem_ball_zero_iff.mp (hTV hz')
        linarith)
    have hy : ‖z‖ / r ≤ 1 / 64 := (div_le_iff₀ hr).mpr (by linarith)
    have hs₁ : (1 + ‖T z‖ / r)^2 ≤ (4 / 3 : ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hs₂ : (63 / 64 : ℝ)^2 ≤ (1 - ‖z‖ / r)^2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    have hh₁ := h₁.trans (mul_le_mul_of_nonneg_left hs₁ (norm_nonneg _))
    have hh₂ := (mul_le_mul_of_nonneg_left hs₂ (norm_nonneg _)).trans
      (h₂.trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _)))
    apply le_of_mul_le_mul_right _ ha
    nlinarith [mul_nonneg (norm_nonneg (F z - F 0)) (by norm_num : 0 ≤ (1 : ℝ))]


private theorem orderedPeriodicCharts {r M : ℝ} {A B : ℂ} {F G : ℂ → ℂ}
    (hM : 0 ≤ M) (hr : 256 * (M + 1) < r) (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M)
    (hind : TranslationDirectionsIndependent A B)
    (hF : DiskSpec.UnivalentOn (ball 0 r) F)
    (hG : DiskSpec.UnivalentOn (ball 0 r) G)
    (h0 : F 0 = G 0) (hd : ‖deriv F 0‖ ≤ ‖deriv G 0‖)
    (hstep : ∀ v, v = A ∨ v = B → ∀ x y : ℂ,
      x ∈ ball 0 r → x + v ∈ ball 0 r → y ∈ ball 0 r → y + v ∈ ball 0 r →
      F x = G y → F (x + v) = G (y + v)) :
    EqOn F G (ball 0 (r / 16)) := by
  have hr₀ : 0 < r := by linarith
  obtain ⟨T, hT, hT0, hmap, heq, hbound⟩ := orderedChartTransition r F G hr₀ hF hG h0 hd
  let P := {z : ℂ | ∃ u v : ℝ, u ∈ Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8) ∧
    v ∈ Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8) ∧ z = (0 : ℂ) + u • A + v • B}
  have hsmall : ∀ z ∈ P, ‖z‖ ≤ 3 * M := by
    rintro z ⟨u, v, hu, hv, rfl⟩
    have hu' : |u| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hv' : |v| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    simpa only [zero_add, norm_smul, Real.norm_eq_abs] using
      (norm_add_le (u • A) (v • B)).trans (show ‖u • A‖ + ‖v • B‖ ≤ 3 * M by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        linarith [mul_le_mul hu' hA (norm_nonneg A) (by norm_num),
          mul_le_mul hv' hB (norm_nonneg B) (by norm_num)])
  have hP : P ⊆ ball 0 (r / 16) := fun x hx =>
    mem_ball_zero_iff.mpr (by linarith [hsmall x hx])
  have hperiod : ∀ v, v = A ∨ v = B → ∀ x : ℂ,
      ‖x‖ ≤ r / 64 → x + v ∈ ball 0 (r / 16) → T (x + v) - (x + v) = T x - x := by
    intro v hv x hx hxv
    have hv' : ‖v‖ ≤ M := hv.elim (fun h => h ▸ hA) (fun h => h ▸ hB)
    have hx' : x ∈ ball (0 : ℂ) (r / 16) := mem_ball_zero_iff.mpr (by linarith)
    have ht : ‖T x‖ ≤ 2 * ‖x‖ := hbound x hx
    have hTxv : T x + v ∈ ball 0 r := mem_ball_zero_iff.mpr
      (by linarith [norm_add_le (T x) v])
    have hsub : ball (0 : ℂ) (r / 16) ⊆ ball 0 r := ball_subset_ball (by linarith)
    have hs := hstep v hv x (T x) (hsub hx') (hsub hxv)
      (hmap hx') hTxv (heq x hx').symm
    have hh := hG.2 (hmap hxv) hTxv ((heq (x + v) hxv).trans hs)
    rw [hh]
    abel
  have hh : DiskSpec.HolomorphicOn (ball 0 (r / 16)) (fun x => T x - x) :=
    ⟨isOpen_ball, fun x hx => (hT.2 _ hx).sub differentiableAt_id⟩
  have hc := eqOn_const_of_local_periods (ball 0 (r / 16)) (fun x => T x - x)
    0 A B (1 / 8) (diskDomain (by positivity)) hh hind (by norm_num) (by norm_num)
    hP
    (fun x hx hxa => hperiod A (Or.inl rfl) x (by linarith [hsmall x hx]) (hP hxa))
    (fun x hx hxb => hperiod B (Or.inr rfl) x (by linarith [hsmall x hx]) (hP hxb))
  intro x hx
  have ht : T x = x := sub_eq_zero.mp (by simpa [hT0] using hc hx)
  simpa only [ht] using (heq x hx).symm

private theorem sphereHolomorphic_iterate {d : ℕ} (f : Rat d) (j : ℕ) :
    GermSpec.Holomorphic (M := .sphere) (N := .sphere) univ (f.val^[j]) := by
  obtain ⟨g, hg⟩ := rat_iterate f j
  change g.val = f.val^[j] at hg
  rw [← hg]
  exact rat_holomorphic g

private theorem holomorphic_shift {U V : Set ℂ} {F : ℂ → S} {s : ℂ}
    (hU : IsOpen U) (hF : DiskSpec.PlaneSphereHolomorphicOn V F)
    (hs : MapsTo (fun x => x + s) U V) :
    DiskSpec.PlaneSphereHolomorphicOn U (fun x => F (x + s)) :=
  Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
    ⟨hU, fun _ _ => differentiableAt_id.add_const s⟩ hF hs

private theorem iterate_eqOn_overlap {d : ℕ} {f : Rat d} {Y : ℂ → S} {R : ℝ}
    {h : ℕ} {w : ℂ} (hh : 0 < h)
    (hY : DiskSpec.PlaneSphereHolomorphicOn (ball 0 R) Y)
    (hw : RecordedTranslation f.val R Y (h : ℤ) w) :
    ∀ x ∈ ball (0 : ℂ) R, x + w ∈ ball 0 R → (f.val^[h]) (Y x) = Y (x + w) := by
  obtain ⟨_, i, hi | hi⟩ := hw
  · have hie : h = i := by exact_mod_cast hi.1
    subst i
    obtain ⟨W, hW, ⟨x₀, hx₀⟩, he⟩ := hi.2
    let U := ball (0 : ℂ) R ∩ ball (-w) R
    have hU : IsOpen U := isOpen_ball.inter isOpen_ball
    have hshift : ∀ x : ℂ, x ∈ ball (-w) R ↔ x + w ∈ ball (0 : ℂ) R := by
      intro x
      simp [mem_ball, dist_eq_norm]
    have hWU : W ⊆ U := fun x hx => ⟨(he x hx).1, (hshift x).mpr (he x hx).2.1⟩
    have h₁ : GermSpec.Holomorphic (M := .plane) (N := .sphere) U ((f.val^[h]) ∘ Y) :=
      Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
        ⟨hU, fun _ hx => hY.2 _ hx.1⟩ (sphereHolomorphic_iterate f h) (mapsTo_univ _ _)
    have h₂ : GermSpec.Holomorphic (M := .plane) (N := .sphere) U (fun x => Y (x + w)) :=
      holomorphic_shift hU hY (fun _ hx => (hshift _).mp hx.2)
    have hpre : IsPreconnected U := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have hacc : AccPt x₀ (𝓟 W) := by
      simpa using (PerfectSpace.univ_preperfect (α := ℂ) x₀ (mem_univ _)).nhds_inter
        (hW.mem_nhds hx₀)
    intro x hx hxw
    exact Germs.identity (M := .plane) (N := .sphere) h₁ h₂ hpre hWU (hWU hx₀)
      hacc (fun _ hy => (he _ hy).2.2) ⟨hx, (hshift x).mpr hxw⟩
  · omega

open private coordinate_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private rat_componentwiseNonconstant from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram

private theorem not_critical_of_injOn {d : ℕ} (f : Rat d) {U : Set S}
    (hU : IsOpen U) (hi : InjOn f.val U) {x : S} (hx : x ∈ U) :
    x ∉ criticalSet univ f.val := by
  let c := GermSpec.chosenChart .sphere x
  let k := GermSpec.chosenChart .sphere (f.val x)
  let a := GermSpec.chart c x
  have hc : x ∈ (GermSpec.chart c).source := Germs.chart_valid .sphere x
  have hk : f.val x ∈ (GermSpec.chart k).source := Germs.chart_valid .sphere (f.val x)
  have hf : GermSpec.Holomorphic (M := .sphere) (N := .sphere) U f.val :=
    ⟨hU, fun z _ => (rat_holomorphic f).2 z (mem_univ z)⟩
  let V := (GermSpec.chart c).target ∩
    (GermSpec.chart c).symm ⁻¹' (U ∩ f.val ⁻¹' (GermSpec.chart k).source)
  have hV : DiskSpec.HolomorphicOn V (GermSpec.coordinateMap c k f.val) :=
    coordinate_holomorphic hf c k
  have ha : a ∈ V := ⟨(GermSpec.chart c).map_source hc, by
    change (GermSpec.chart c).symm ((GermSpec.chart c) x) ∈
      U ∩ f.val ⁻¹' (GermSpec.chart k).source
    rw [(GermSpec.chart c).left_inv hc]
    exact ⟨hx, hk⟩⟩
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hV.1 a ha
  have hdom : DiskSpec.IsDomain (ball a ρ) :=
    ⟨⟨a, mem_ball_self hρ⟩, isOpen_ball, (convex_ball _ _).isPreconnected⟩
  have hi' : InjOn (GermSpec.coordinateMap c k f.val) (ball a ρ) := by
    intro u hu v hv he
    have hu' := hsub hu
    have hv' := hsub hv
    exact (GermSpec.chart c).symm.injOn hu'.1 hv'.1
      (hi hu'.2.1 hv'.2.1 ((GermSpec.chart k).injOn hu'.2.2 hv'.2.2 he))
  have hn := D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
    (ball a ρ) _ hdom ⟨isOpen_ball, fun z hz => hV.2 z (hsub hz)⟩ hi' a (mem_ball_self hρ)
  have hcrit := (Germs.derivative_order (M := .sphere) (N := .sphere) c k
    (rat_holomorphic f) (rat_componentwiseNonconstant f) (mem_univ x) hc hk).2
  exact fun he => hn (hcrit.mp he)

open D12Complex.Mobius (Coefficients Regular mobiusMap)

private theorem coordinateOmitting (a : S) :
    ∃ C : S → ℂ, InjOn C ({a}ᶜ) ∧
      ∀ (U : Set ℂ) (F : ℂ → S), DiskSpec.PlaneSphereHolomorphicOn U F →
        MapsTo F U ({a}ᶜ) → DiskSpec.HolomorphicOn U (C ∘ F) := by
  have hm : ∃ M : Coefficients, Regular M ∧ mobiusMap M a = sphereInfty := by
    induction a using OnePoint.rec with
    | infty =>
      exact ⟨1, by simp [Regular], by rw [D12Complex.Mobius.mobiusMap_one]; rfl⟩
    | coe b =>
      let M : Coefficients := !![0, 1; 1, -b]
      have hM : Regular M := by
        change Matrix.det M ≠ 0
        simp [M, Matrix.det_fin_two]
      refine ⟨M, hM, ?_⟩
      have hp := D12Complex.Mobius.mobiusMap_pole M hM (by simp [M])
      have he : -M 1 1 / M 1 0 = b := by simp [M]
      rw [he] at hp
      exact hp
  obtain ⟨M, hM, hp⟩ := hm
  have hi := (D12Complex.Mobius.mobiusMap_bijective M hM).1
  have hfin : MapsTo (mobiusMap M) ({a}ᶜ) finiteChart.source :=
    fun _ hx he => hx (hi (he.trans hp.symm))
  refine ⟨finiteChart ∘ mobiusMap M, fun _ hx _ hy he => hi
    (finiteChart.injOn (hfin hx) (hfin hy) he), ?_⟩
  intro U F hF hmap
  have hg : GermSpec.Holomorphic (M := .plane) (N := .sphere) U (mobiusMap M ∘ F) :=
    Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      hF (D12Complex.Mobius.mobiusMap_holomorphic M hM) (mapsTo_univ _ _)
  have hh := (Germs.holomorphic_iff (M := .plane) (N := .sphere) U _).mp hg
  refine ⟨hh.1, fun z hz => ?_⟩
  exact ((hh.2 z hz).2 () .finite trivial (hfin (hmap hz))).differentiableAt

private theorem componentwiseNonconstant_of_injOn {F : ℂ → S} {U : Set ℂ}
    (hU : IsOpen U) (hi : InjOn F U) : GermSpec.ComponentwiseNonconstant U F := by
  intro x hx he
  have hc := connectedComponentIn_mem_nhds (hU.mem_nhds hx)
  have hh : connectedComponentIn U x ∩ ({x}ᶜ : Set ℂ) ∈ 𝓝[≠] x :=
    inter_mem (mem_nhdsWithin_of_mem_nhds hc) self_mem_nhdsWithin
  obtain ⟨y, hy, hyx⟩ := Filter.nonempty_of_mem hh
  exact hyx (hi (connectedComponentIn_subset U x hy) hx (he hy))

private theorem iterate_add_commute (f : S → S) (i j : ℕ) (x : S) :
    (f^[i]) ((f^[j]) x) = (f^[j]) ((f^[i]) x) := by
  rw [← iterate_add_apply f i j, ← iterate_add_apply f j i, Nat.add_comm]

theorem recordedTranslation_of_coincidence :
    RtCoincidenceSpec.recordedTranslation_of_coincidence_type := by
  intro d f hd l R Y p q A B M hR hdata K
  -- One radius threshold covers every choice of the bounded points, vector and times.
  have hlate : ∀ᶠ n in l,
      max (1024 * (|K| + |M| + 1)) ((2 * K)^2) < R n :=
    hR.eventually_gt_atTop _
  filter_upwards [hlate, hdata] with n hn hdata
  obtain ⟨hY, _, _, hA, hB, hind, hp, hq⟩ := hdata
  intro h j w z z' hw hz hz' hh hj hjh he
  let r := R n / 4
  let U := ball (0 : ℂ) (R n / 2)
  have hK : 0 ≤ K := (norm_nonneg z).trans hz
  have hM : 0 ≤ M := (norm_nonneg (A n)).trans hA
  have hn₁ := lt_of_le_of_lt (le_max_left _ _) hn
  have hn₂ := lt_of_le_of_lt (le_max_right _ _) hn
  rw [abs_of_nonneg hK, abs_of_nonneg hM] at hn₁
  have hr : 256 * (M + 1) < r := by dsimp [r]; linarith
  have hr₀ : 0 < r := by linarith
  have hUR : U ⊆ ball (0 : ℂ) (R n) := ball_subset_ball (by linarith)
  have hshiftU : ∀ s : ℂ, ‖s‖ ≤ K → MapsTo (fun x => x + s) (ball 0 r) U := by
    intro s hs x hx
    have hxx := mem_ball_zero_iff.mp hx
    exact mem_ball_zero_iff.mpr (by dsimp [r] at hxx; linarith [norm_add_le x s])
  let P (i : ℕ) (x : ℂ) := (f.val^[i]) (Y n x)
  have hP (i : ℕ) : DiskSpec.PlaneSphereHolomorphicOn U (P i) :=
    Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      ⟨isOpen_ball, fun _ hx => hY.1.2 _ (hUR hx)⟩
      (sphereHolomorphic_iterate f i) (mapsTo_univ _ _)
  have hPh : InjOn (P h) U := by
    have ht := iterate_eqOn_overlap (f := f) (R := R n) (by omega : 0 < h) hY.1 hh
    have hs {x : ℂ} (hx : x ∈ U) : x + w ∈ ball (0 : ℂ) (R n) := by
      have hx' : ‖x‖ < R n / 2 := mem_ball_zero_iff.mp hx
      exact mem_ball_zero_iff.mpr (by linarith [norm_add_le x w])
    intro x hx y hy hxy
    have hxy' : Y n (x + w) = Y n (y + w) :=
      (ht x (hUR hx) (hs hx)).symm.trans (hxy.trans (ht y (hUR hy) (hs hy)))
    exact add_right_cancel (hY.2 (hs hx) (hs hy) hxy')
  have hPi (i : ℕ) (hi : i ≤ h) : InjOn (P i) U := by
    intro x hx y hy hxy
    apply hPh hx hy
    have heq : h - i + i = h := Nat.sub_add_cancel hi
    simpa only [P, ← iterate_add_apply f.val (h - i) i, heq] using
      congrArg (f.val^[h - i]) hxy
  -- Each proper prefix followed by one more iterate is injective on U.
  obtain ⟨a, b, _, ha, _⟩ := rat_exists_two_critical hd f
  have homit (i : ℕ) (hi : i < h) : MapsTo (P i) U ({a}ᶜ) := by
    have hopen : IsOpen (P i '' U) :=
      Germs.open_image (M := .plane) (N := .sphere) (hP i)
        (componentwiseNonconstant_of_injOn isOpen_ball (hPi i hi.le)) isOpen_ball subset_rfl
    have hinj : InjOn f.val (P i '' U) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      apply congrArg (P i) (hPi (1 + i) (by omega) hx hy ?_)
      change (f.val^[1 + i]) (Y n x) = (f.val^[1 + i]) (Y n y)
      simpa [iterate_add_apply f.val 1 i, P] using hxy
    intro x hx heq
    exact not_critical_of_injOn f hopen hinj (mem_image_of_mem (P i) hx)
      (show P i x ∈ criticalSet univ f.val from heq.symm ▸ ha)
  obtain ⟨C, hCi, hCh⟩ := coordinateOmitting a
  let Z (i : ℕ) (s : ℂ) (x : ℂ) := P i (x + s)
  have hZmap (i : ℕ) (s : ℂ) (hi : i < h) (hs : ‖s‖ ≤ K) :
      MapsTo (Z i s) (ball 0 r) ({a}ᶜ) := (homit i hi).comp (hshiftU s hs)
  have hZ (i : ℕ) (s : ℂ) (hi : i < h) (hs : ‖s‖ ≤ K) :
      DiskSpec.UnivalentOn (ball 0 r) (C ∘ Z i s) := by
    refine ⟨hCh _ _ (holomorphic_shift isOpen_ball (hP i) (hshiftU s hs)) (hZmap i s hi hs),
      ?_⟩
    intro x hx y hy hxy
    apply add_right_cancel (b := s)
    exact hPi i hi.le (hshiftU s hs hx) (hshiftU s hs hy)
      (hCi (hZmap i s hi hs hx) (hZmap i s hi hs hy) hxy)
  -- Both shifted charts intertwine the same two translations with the same iterates.
  have hsteps (v : ℂ) (hv : v = A n ∨ v = B n) :
      ∃ t : ℕ, ∀ (i : ℕ) (s : ℂ), ‖s‖ ≤ K →
        ∀ x ∈ ball 0 r, x + v ∈ ball 0 r → (f.val^[t]) (Z i s x) = Z i s (x + v) := by
    have ⟨t, ht⟩ : ∃ t : ℕ, ∀ x ∈ ball (0 : ℂ) (R n),
        x + v ∈ ball 0 (R n) → (f.val^[t]) (Y n x) = Y n (x + v) := by
      rcases hv with rfl | rfl
      · exact ⟨p n, hp⟩
      · exact ⟨q n, hq⟩
    refine ⟨t, fun i s hs x hx hxv => ?_⟩
    have hxs := hUR (hshiftU s hs hx)
    have hxsv : x + s + v ∈ ball (0 : ℂ) (R n) := by
      rw [add_right_comm]
      exact hUR (hshiftU s hs hxv)
    change (f.val^[t]) ((f.val^[i]) (Y n (x + s))) = (f.val^[i]) (Y n (x + v + s))
    rw [iterate_add_commute f.val t i, ht _ hxs hxsv, add_right_comm x s v]
  let F := C ∘ Z j z
  let G := C ∘ Z 0 z'
  have h0 : F 0 = G 0 := by simpa [F, G, Z, P, RatdefsSpec.ratIterate, ratIterate] using congrArg C he
  have h0h : 0 < h := by omega
  have hstep : ∀ v, v = A n ∨ v = B n → ∀ x y : ℂ,
      x ∈ ball 0 r → x + v ∈ ball 0 r → y ∈ ball 0 r → y + v ∈ ball 0 r →
      F x = G y → F (x + v) = G (y + v) := by
    intro v hv x y hx hxv hy hyv hxy
    obtain ⟨t, ht⟩ := hsteps v hv
    have hxy' := hCi (hZmap j z hjh hz hx) (hZmap 0 z' h0h hz' hy) hxy
    exact congrArg C ((ht j z hz x hx hxv).symm.trans
      ((congrArg (f.val^[t]) hxy').trans (ht 0 z' hz' y hy hyv)))
  have heq : EqOn F G (ball 0 (r / 16)) := by
    rcases le_total ‖deriv F 0‖ ‖deriv G 0‖ with hd | hd'
    · exact orderedPeriodicCharts hM hr hA hB hind (hZ j z hjh hz) (hZ 0 z' h0h hz') h0 hd hstep
    · exact (orderedPeriodicCharts hM hr hA hB hind (hZ 0 z' h0h hz') (hZ j z hjh hz) h0.symm hd'
        (fun v hv x y hx hxv hy hyv hxy => (hstep v hv y x hy hyv hx hxv hxy.symm).symm)).symm
  refine ⟨?_, j, Or.inl ⟨rfl, {x : ℂ | x - z ∈ ball 0 (r / 16)}, ?_, ?_, ?_⟩⟩
  · apply le_trans (norm_sub_le z' z)
    apply le_trans (add_le_add hz' hz)
    exact (Real.le_sqrt (by positivity) (by linarith : 0 ≤ R n)).mpr (by nlinarith)
  · exact isOpen_ball.preimage (continuous_id.sub continuous_const)
  · exact ⟨z, by simpa using (mem_ball_self (by positivity) : (0 : ℂ) ∈ ball 0 (r / 16))⟩
  · intro x hx
    have hx' : x - z ∈ ball (0 : ℂ) r := ball_subset_ball (by linarith) hx
    have hs₁ := hUR (hshiftU z hz hx')
    have hs₂ := hUR (hshiftU z' hz' hx')
    have he' := hCi (hZmap j z hjh hz hx') (hZmap 0 z' h0h hz' hx') (heq hx)
    have hadd : x - z + z' = x + (z' - z) := by abel
    simp only [Z, P, sub_add_cancel, iterate_zero, id_eq, hadd] at he'
    simp only [sub_add_cancel, hadd] at hs₁ hs₂
    exact ⟨hs₁, hs₂, he'⟩

end YeChenII
