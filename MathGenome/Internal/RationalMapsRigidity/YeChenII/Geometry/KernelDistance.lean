import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.KernelDistance
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Kerneldefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Chart
import Mathlib.Topology.MetricSpace.Closeds
import Batteries.Tactic.OpenPrivate

open Filter Set
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII

open DiskSpec (S UnitPhase)
local notation "sphereFinite" => DiskSpec.sphereFinite
local notation "sphereInfty" => DiskSpec.sphereInfty
local notation "A" => DiskSpec.A
local notation "rotationAt" => DiskSpec.rotationAt
local notation "disk" => DiskSpec.disk
local notation "sphericalDist" => DiskSpec.sphericalDist
open KernelDistanceSpec (PointedScales)
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private half_le_arctan boundary_eq_infDist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness

attribute [local instance] sphericalSpace

private theorem sphere_dist (x y : S) : dist x y = DiskSpec.sphericalDist x y :=
  sphericalSpace_dist x y

set_option maxHeartbeats 800000

private theorem scaledChart_finite (c : SphereCoordinate) (u : UnitPhase) (x : S)
    (s : ℝ) (z : ℂ) : scaledSphereChart c u x s (sphereFinite z) = A c u x s z := rfl

private theorem scaledChart_surjective (c : SphereCoordinate) (u : UnitPhase) (x : S)
    {s : ℝ} (hs : 0 < s) : Function.Surjective (scaledSphereChart c u x s) := by
  intro p
  obtain ⟨q, rfl⟩ := (rotationAt_isometry c u x).1.surjective p
  induction q using OnePoint.rec with
  | infty => exact ⟨sphereInfty, rfl⟩
  | coe z =>
    refine ⟨sphereFinite (z / (s : ℂ)), ?_⟩
    have hn : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    simp only [scaledChart_finite, DiskSpec.A, mul_comm (s : ℂ), div_mul_cancel₀ _ hn]
    rfl

private theorem scaledChart_continuous (c : SphereCoordinate) (u : UnitPhase) (x : S)
    {s : ℝ} (hs : 0 < s) : Continuous (scaledSphereChart c u x s) := by
  let e : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (s : ℂ) (by exact_mod_cast hs.ne'))
  have hr : Isometry (rotationAt c u x) :=
    Isometry.of_dist_eq fun p q => by simp only [sphere_dist, (rotationAt_isometry c u x).2]
  have he : scaledSphereChart c u x s = rotationAt c u x ∘ OnePoint.map e := by
    funext p
    induction p using OnePoint.rec <;> rfl
  rw [he]
  exact hr.continuous.comp (e.onePointCongr.continuous)

private theorem thick_data {U : ℕ → Set S} {x : ℕ → S} {s : ℕ → ℝ}
    {c : ℕ → SphereCoordinate} (h : PointedScales U x s c) :
    (∀ n, IsOpen (U n) ∧ (U n)ᶜ.Nonempty) ∧
    ∃ L H : ℝ, 0 < L ∧ 0 < H ∧
      ∀ᶠ n in atTop, L * s n ≤ CoverdefsSpec.boundaryDistance (U n) (x n) ∧
        CoverdefsSpec.boundaryDistance (U n) (x n) ≤ H * s n := by
  obtain ⟨⟨σ, hσ, ht⟩, l, k, hl, hk, hU⟩ := h.1
  obtain ⟨a, b, ha, hb, hab⟩ := h.2.2.2
  refine ⟨fun n => ⟨(hU _ (mem_range_self n)).1, ?_⟩, l*a, k*b, by positivity, by positivity, ?_⟩
  · obtain ⟨p, hp, _⟩ := ht _ (mem_range_self n)
    exact ⟨p, hp⟩
  · filter_upwards [hab] with n hn
    have hh := (hU _ (mem_range_self n)).2 _ (h.2.1 n).1
    exact ⟨by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hn.1 hl.le).trans hh.1,
      by rw [mul_assoc]; exact hh.2.trans (mul_le_mul_of_nonneg_left hn.2 hk.le)⟩

/-- The same uniform thickness and scale comparison apply along a subsequence. -/
theorem KernelDistanceSpec.PointedScales.subsequence {U : ℕ → Set S} {x : ℕ → S}
    {s : ℕ → ℝ} {c : ℕ → SphereCoordinate} {φ : ℕ → ℕ}
    (h : PointedScales U x s c) (hφ : StrictMono φ) :
    PointedScales (U ∘ φ) (x ∘ φ) (s ∘ φ) (c ∘ φ) := by
  obtain ⟨⟨σ, hσ, ht⟩, l, k, hl, hk, hU⟩ := h.1
  have hsub : range (U ∘ φ) ⊆ range U := range_comp_subset_range _ _
  obtain ⟨a, b, ha, hb, hab⟩ := h.2.2.2
  exact ⟨⟨⟨σ, hσ, fun V hV => ht V (hsub hV)⟩, l, k, hl, hk,
    fun V hV => hU V (hsub hV)⟩, fun n => h.2.1 (φ n), h.2.2.1.comp hφ.tendsto_atTop,
    a, b, ha, hb, hφ.tendsto_atTop.eventually hab⟩

theorem scaledComplements_subsequence : KernelDistanceSpec.scaledComplements_subsequence_type := by
  intro U x s c u h
  let F (n : ℕ) : TopologicalSpace.NonemptyCompacts S := {
    carrier := scaledComplement (c n) (u n) (x n) (s n) (U n)
    isCompact' := ((thick_data h).1 n |>.1.isClosed_compl.preimage
      (scaledChart_continuous (c n) (u n) (x n) (h.2.1 n).2.2)).isCompact
    nonempty' := (thick_data h).1 n |>.2.preimage
      (scaledChart_surjective (c n) (u n) (x n) (h.2.1 n).2.2) }
  obtain ⟨E, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq F
  refine ⟨φ, (E : Set S), hφ, E.isCompact.isClosed, E.nonempty, ?_⟩
  intro ε hε
  filter_upwards [Metric.tendsto_atTop.mp hlim ε hε |> fun ⟨N, hN⟩ =>
    eventually_atTop.mpr ⟨N, hN⟩] with n hn
  rw [TopologicalSpace.NonemptyCompacts.dist_eq] at hn
  have hf : Metric.hausdorffEDist (F (φ n) : Set S) (E : Set S) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (F (φ n)).nonempty E.nonempty
      (F (φ n)).isCompact.isBounded E.isCompact.isBounded
  constructor
  · intro p hp
    simpa only [sphere_dist] using Metric.exists_dist_lt_of_hausdorffDist_lt hp hn hf
  · intro p hp
    obtain ⟨q, hq, hd⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hp hn hf
    exact ⟨q, hq, by rwa [← sphere_dist, dist_comm]⟩

private theorem mem_limit_of_tendsto {F : ℕ → Set S} {E : Set S} {p : ℕ → S} {q : S}
    (hE : IsClosed E) (hF : TendstoSphericalHausdorff atTop F E)
    (hp : ∀ᶠ n in atTop, p n ∈ F n) (hq : Tendsto p atTop (𝓝 q)) : q ∈ E := by
  apply hE.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have he := (Metric.tendsto_nhds.mp hq) (ε / 2) (half_pos hε)
  obtain ⟨n, hn, hm, he'⟩ := (hp.and ((hF _ (half_pos hε)).and he)).exists
  obtain ⟨y, hy, hy'⟩ := hm.1 _ hn
  refine ⟨y, hy, ?_⟩
  rw [← sphere_dist] at hy'
  rw [dist_comm] at he'
  linarith [dist_triangle q (p n) y]

private theorem finite_openEmbedding : Topology.IsOpenEmbedding (sphereFinite : ℂ → S) :=
  OnePoint.isOpenEmbedding_coe

private theorem limit_misses_disk {U : ℕ → Set S} {x : ℕ → S} {s : ℕ → ℝ}
    {c : ℕ → SphereCoordinate} {u : ℕ → UnitPhase} {E : Set S}
    (h : PointedScales U x s c)
    (he : TendstoSphericalHausdorff atTop
      (fun n => scaledComplement (c n) (u n) (x n) (s n) (U n)) E) :
    ∃ r > 0, ∀ z ∈ disk 0 r, sphereFinite z ∉ E := by
  obtain ⟨L, H, hL, _, hbound⟩ := (thick_data h).2
  have havoid : ∀ᶠ n in atTop, ∀ z ∈ disk 0 L,
      sphereFinite z ∉ scaledComplement (c n) (u n) (x n) (s n) (U n) := by
    filter_upwards [hbound] with n hn z hz hmem
    have hdist := Metric.infDist_le_dist_of_mem (x := x n)
      (show A (c n) (u n) (x n) (s n) z ∈ (U n)ᶜ from hmem)
    rw [← boundary_eq_infDist, sphere_dist,
      physicalChart_dist (c n) (u n) (x n) (h.2.1 n).2.1 (s n) (h.2.1 n).2.2] at hdist
    have hz' : ‖z‖ < L := by simpa [DiskSpec.disk, dist_zero_right] using hz
    have hle := Real.arctan_le_self (mul_nonneg (h.2.1 n).2.2.le (norm_nonneg z))
    nlinarith [mul_lt_mul_of_pos_left hz' (h.2.1 n).2.2, hn.1]
  refine ⟨L, hL, fun z hz hzE => ?_⟩
  have ho : IsOpen (sphereFinite '' disk 0 L) :=
    finite_openEmbedding.isOpenMap _ Metric.isOpen_ball
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho _ (mem_image_of_mem _ hz)
  obtain ⟨n, hn, hnear⟩ := (havoid.and (he ε hε)).exists
  obtain ⟨p, hp, hd⟩ := hnear.2 _ hzE
  have hp' : p ∈ Metric.ball (sphereFinite z) ε := by
    rw [Metric.mem_ball, dist_comm, sphere_dist]
    exact hd
  obtain ⟨w, hw, rfl⟩ := hball hp'
  exact hn w hw hp

private theorem limit_has_infty {U : ℕ → Set S} {x : ℕ → S} {s : ℕ → ℝ}
    {c : ℕ → SphereCoordinate} {u : ℕ → UnitPhase} {E : Set S}
    (h : PointedScales U x s c) (hE : IsClosed E)
    (he : TendstoSphericalHausdorff atTop
      (fun n => scaledComplement (c n) (u n) (x n) (s n) (U n)) E) :
    sphereInfty ∈ E := by
  obtain ⟨σ, hσ, ht⟩ := h.1.1
  have hfar (n : ℕ) : ∃ p ∈ (U n)ᶜ, σ / 2 ≤ dist (x n) p := by
    obtain ⟨a, ha, b, hb, d, hd, hab, _, _⟩ := ht _ (mem_range_self n)
    rw [← sphere_dist] at hab
    by_cases H : σ / 2 ≤ dist (x n) a
    · exact ⟨a, ha, H⟩
    · exact ⟨b, hb, by linarith [dist_triangle_left a b (x n)]⟩
  have hpre (n : ℕ) : ∃ p ∈ scaledComplement (c n) (u n) (x n) (s n) (U n),
      σ / 2 ≤ dist (x n) (scaledSphereChart (c n) (u n) (x n) (s n) p) := by
    obtain ⟨y, hy, hd⟩ := hfar n
    obtain ⟨p, rfl⟩ := scaledChart_surjective (c n) (u n) (x n) (h.2.1 n).2.2 y
    exact ⟨p, hy, hd⟩
  choose p hp hdist using hpre
  apply mem_limit_of_tendsto hE he (Eventually.of_forall hp)
  apply OnePoint.le_nhds_infty.mpr
  intro K _ hK
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  have hsmall : ∀ᶠ n in atTop, s n < σ / (2 * (max B 0 + 1)) :=
    Filter.Tendsto.eventually_lt_const (by positivity) h.2.2.1
  change ∀ᶠ n in atTop, p n ∈ (sphereFinite '' Kᶜ ∪ {sphereInfty})
  filter_upwards [hsmall] with n hn
  induction hpn : p n using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe z =>
    refine Or.inl ⟨z, ?_, rfl⟩
    intro hz
    have hd := hdist n
    rw [hpn, show (z : S) = sphereFinite z from rfl, scaledChart_finite, sphere_dist,
      physicalChart_dist (c n) (u n) (x n) (h.2.1 n).2.1 (s n) (h.2.1 n).2.2] at hd
    have hle := Real.arctan_le_self (mul_nonneg (h.2.1 n).2.2.le (norm_nonneg z))
    have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * (max B 0 + 1))).mp hn
    have hb := mul_le_mul_of_nonneg_left ((hB z hz).trans (le_max_left B 0)) (h.2.1 n).2.2.le
    have hs := (h.2.1 n).2.2
    nlinarith [hd.trans hle]

private theorem scaled_bounded_triples {U : ℕ → Set S} {x : ℕ → S} {s : ℕ → ℝ}
    {c : ℕ → SphereCoordinate} (u : ℕ → UnitPhase) (h : PointedScales U x s c) :
    ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ∀ᶠ n in atTop, ∃ a b d : ℂ,
      sphereFinite a ∈ scaledComplement (c n) (u n) (x n) (s n) (U n) ∧
      sphereFinite b ∈ scaledComplement (c n) (u n) (x n) (s n) (U n) ∧
      sphereFinite d ∈ scaledComplement (c n) (u n) (x n) (s n) (U n) ∧
      ‖a‖ ≤ B ∧ ‖b‖ ≤ B ∧ ‖d‖ ≤ B ∧ ε ≤ dist a b ∧ ε ≤ dist a d ∧ ε ≤ dist b d := by
  have hopen : ∀ V ∈ range U, IsOpen V := by
    intro V hV
    obtain ⟨n, rfl⟩ := hV
    exact ((thick_data h).1 n).1
  have hperfect := (uniformlyThick_iff_uniformlyPerfect_complements hopen h.1.1).mp h.1
  obtain ⟨ρ, η, B, hρ, hη, hB, ht⟩ := uniformPerfect_scaledComplementTriples hopen hperfect
  obtain ⟨L, H, hL, hH, hcomp⟩ := (thick_data h).2
  have hsmall : ∀ᶠ n in atTop, s n < ρ / H :=
    Filter.Tendsto.eventually_lt_const (div_pos hρ hH) h.2.2.1
  refine ⟨H * B, L * η, by positivity, by positivity, ?_⟩
  filter_upwards [hcomp, hsmall] with n hn hsn
  let r := CoverdefsSpec.boundaryDistance (U n) (x n)
  have hs := (h.2.1 n).2.2
  have hpos : 0 < r := (mul_pos hL hs).trans_le hn.1
  have hrρ : r < ρ := hn.2.trans_lt (by have hh := (lt_div_iff₀ hH).mp hsn; simpa [mul_comm] using hh)
  obtain ⟨a, b, d, ha, hb, hd, hna, hnb, hnd, hab, had, hbd⟩ :=
    ht (U n) (mem_range_self n) (x n) (h.2.1 n).1 hpos hrρ (c n) (u n) (h.2.1 n).2.1
  let k : ℝ := r / s n
  have hk : 0 < k := div_pos hpos hs
  have hlk : L ≤ k := (le_div_iff₀ hs).mpr hn.1
  have hkh : k ≤ H := (div_le_iff₀ hs).mpr hn.2
  have hm (z : ℂ) (hz : A (c n) (u n) (x n) r z ∈ (U n)ᶜ) :
      sphereFinite ((k : ℂ) * z) ∈ scaledComplement (c n) (u n) (x n) (s n) (U n) := by
    change A (c n) (u n) (x n) (s n) ((k : ℂ) * z) ∈ (U n)ᶜ
    have he : s n * k = r := by dsimp [k]; field_simp
    simpa only [DiskSpec.A, ← mul_assoc, ← Complex.ofReal_mul, he] using hz
  have hnorm (z : ℂ) (hz : ‖z‖ ≤ B) : ‖(k : ℂ) * z‖ ≤ H * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
    exact mul_le_mul hkh hz (norm_nonneg z) hH.le
  have hsep (z w : ℂ) (hz : η ≤ ‖z - w‖) : L * η ≤ dist ((k : ℂ) * z) ((k : ℂ) * w) := by
    rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
    exact mul_le_mul hlk hz hη.le hk.le
  exact ⟨_, _, _, hm a ha, hm b hb, hm d hd, hnorm a hna, hnorm b hnb, hnorm d hnd,
    hsep a b hab, hsep a d had, hsep b d hbd⟩

private theorem limit_has_triple {F : ℕ → Set S} {E : Set S} {B ε : ℝ}
    (hE : IsClosed E) (he : TendstoSphericalHausdorff atTop F E)
    (ht : ∀ᶠ n in atTop, ∃ a b d : ℂ,
      sphereFinite a ∈ F n ∧ sphereFinite b ∈ F n ∧ sphereFinite d ∈ F n ∧
      ‖a‖ ≤ B ∧ ‖b‖ ≤ B ∧ ‖d‖ ≤ B ∧ ε ≤ dist a b ∧ ε ≤ dist a d ∧ ε ≤ dist b d) :
    ∃ a b d : ℂ, sphereFinite a ∈ E ∧ sphereFinite b ∈ E ∧ sphereFinite d ∈ E ∧
      ‖a‖ ≤ B ∧ ‖b‖ ≤ B ∧ ‖d‖ ≤ B ∧ ε ≤ dist a b ∧ ε ≤ dist a d ∧ ε ≤ dist b d := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht
  choose a b d ham hbm hdm ha hb hd hab had hbd using fun n => hN (N + n) (Nat.le_add_right N n)
  let K := Metric.closedBall (0 : ℂ) B
  have hK : IsCompact K := isCompact_closedBall _ _
  have hc : IsCompact (K ×ˢ (K ×ˢ K)) := hK.prod (hK.prod hK)
  obtain ⟨p, hp, φ, hφ, hlim⟩ := hc.tendsto_subseq
    (x := fun n => (a n, b n, d n)) (by simpa [K, dist_zero_right] using fun n => ⟨ha n, hb n, hd n⟩)
  have hshift : Tendsto (fun n => N + φ n) atTop atTop :=
    (strictMono_id.const_add N |>.tendsto_atTop).comp hφ.tendsto_atTop
  have hhe : TendstoSphericalHausdorff atTop (fun n => F (N + φ n)) E :=
    fun δ hδ => hshift.eventually (he δ hδ)
  have hf := D12Complex.continuous_sphereFinite
  change Tendsto (fun n => (a (φ n), b (φ n), d (φ n))) atTop (𝓝 p) at hlim
  have hla : Tendsto (fun n => a (φ n)) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hlb : Tendsto (fun n => b (φ n)) atTop (𝓝 p.2.1) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hlim
  have hld : Tendsto (fun n => d (φ n)) atTop (𝓝 p.2.2) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hlim
  refine ⟨p.1, p.2.1, p.2.2,
    mem_limit_of_tendsto hE hhe (Eventually.of_forall fun n => ham (φ n)) (hf.continuousAt.tendsto.comp hla),
    mem_limit_of_tendsto hE hhe (Eventually.of_forall fun n => hbm (φ n)) (hf.continuousAt.tendsto.comp hlb),
    mem_limit_of_tendsto hE hhe (Eventually.of_forall fun n => hdm (φ n)) (hf.continuousAt.tendsto.comp hld),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [K, dist_zero_right] using hp.1
  · simpa [K, dist_zero_right] using hp.2.1
  · simpa [K, dist_zero_right] using hp.2.2
  · exact ge_of_tendsto (hla.dist hlb) (Eventually.of_forall fun n => hab (φ n))
  · exact ge_of_tendsto (hla.dist hld) (Eventually.of_forall fun n => had (φ n))
  · exact ge_of_tendsto (hlb.dist hld) (Eventually.of_forall fun n => hbd (φ n))

private theorem planeKernel_hyperbolic {E : Set S} (hE : IsClosed E)
    {a b : ℂ} (ha : sphereFinite a ∈ E) (hb : sphereFinite b ∈ E)
    (hab : a ≠ b) (hi : sphereInfty ∈ E) : CoverdefsSpec.IsPlaneHyperbolic (pointedKernel E) := by
  let V := Eᶜ
  have hv : V ⊆ (sphereCoordinate .finite).source := fun p hp hbad => hp (hbad ▸ hi)
  have hf : (sphereCoordinate .finite) '' V = planeComplement E := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' := (sphereCoordinate .finite).left_inv (hv hp)
      change sphereFinite (D12Complex.finiteCoordinate p) = p at hp'
      exact hp' ▸ hp
    · intro hz
      exact ⟨sphereFinite z, hz, rfl⟩
  have hV := isHyperbolic_of_omitsThree V hE.isOpen_compl
    ⟨sphereFinite a, by simpa [V] using ha, sphereFinite b, by simpa [V] using hb,
      sphereInfty, by simpa [V] using hi, D12Complex.sphereFinite_injective.ne hab,
      OnePoint.coe_ne_infty _, OnePoint.coe_ne_infty _⟩
  have hplane := (coveringRadius_coordinate .finite hV hv).1
  rw [hf] at hplane
  refine ⟨hplane.1.connectedComponentIn, fun z hz => ?_⟩
  obtain ⟨p, hp⟩ := hplane.2 z (connectedComponentIn_subset _ _ hz)
  have heq := connectedComponentIn_eq hz
  refine ⟨p, hz, ?_, hp.2.2⟩
  have hcc : connectedComponentIn (pointedKernel E) z = pointedKernel E :=
    IsPreconnected.connectedComponentIn isPreconnected_connectedComponentIn hz
  rw [hcc]
  change CoverdefsSpec.IsPlaneHolomorphicCover DiskSpec.unitDisk
    (connectedComponentIn (planeComplement E) 0) p
  rw [heq]
  exact hp.2.1

theorem scaledComplements_limit_geometry :
    KernelDistanceSpec.scaledComplements_limit_geometry_type := by
  intro U x s c u E h hE he
  obtain ⟨r, hr, hmiss⟩ := limit_misses_disk h he
  have hzero := hmiss 0 (Metric.mem_ball_self hr)
  have hi := limit_has_infty h hE he
  obtain ⟨B, ε, hB, hε, ht⟩ := scaled_bounded_triples u h
  obtain ⟨a, b, d, ha, hb, hd, hna, hnb, hnd, hab, had, hbd⟩ := limit_has_triple hE he ht
  have hne := dist_pos.mp (hε.trans_le hab)
  exact ⟨⟨r, hr, hmiss⟩, hi, ⟨B, ε, hB, hε, a, b, d, ha, hb, hd, hna, hnb, hnd, hab, had, hbd⟩,
    isDomain_pointedKernel E hE hzero, planeKernel_hyperbolic hE ha hb hne hi⟩

/-- Near a compact set of finite coordinates, spherical proximity implies
Euclidean proximity with a single tolerance for the entire compact set. -/
private theorem finite_proximity {K : Set ℂ} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ z ∈ K, ∀ p : S, sphericalDist (sphereFinite z) p < δ →
      ∃ w : ℂ, sphereFinite w = p ∧ dist z w < η := by
  by_contra! H
  have hb (n : ℕ) := H (1 / ((n : ℝ) + 1)) (by positivity)
  choose z hz p hp hbad using hb
  obtain ⟨z₀, hz₀, φ, hφ, hlim⟩ := hK.tendsto_subseq hz
  have h₁ : Tendsto (fun n => sphereFinite (z (φ n))) atTop (𝓝 (sphereFinite z₀)) :=
    D12Complex.continuous_sphereFinite.continuousAt.tendsto.comp hlim
  have h₂ : Tendsto (fun n => p (φ n)) atTop (𝓝 (sphereFinite z₀)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have ht : Tendsto (fun n => 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    filter_upwards [Metric.tendsto_nhds.mp h₁ (ε / 2) (half_pos hε),
      Filter.Tendsto.eventually_lt_const (half_pos hε) ht] with n hn hn'
    have hd := hp (φ n)
    rw [← sphere_dist, dist_comm] at hd
    linarith [dist_triangle (p (φ n)) (sphereFinite (z (φ n))) (sphereFinite z₀)]
  have ho : IsOpen (sphereFinite '' Metric.ball z₀ (η / 2)) :=
    finite_openEmbedding.isOpenMap _ Metric.isOpen_ball
  have hem := h₂.eventually (ho.mem_nhds (mem_image_of_mem _ (Metric.mem_ball_self (half_pos hη))))
  obtain ⟨n, hn, hp'⟩ := ((Metric.tendsto_nhds.mp hlim (η / 2) (half_pos hη)).and hem).exists
  obtain ⟨w, hw, hw'⟩ := hp'
  have hcontr := hbad (φ n) w hw'
  change dist (z (φ n)) z₀ < η / 2 at hn
  rw [Metric.mem_ball] at hw
  have ht := add_lt_add hn hw
  rw [← dist_comm z₀ w, add_halves] at ht
  exact (not_lt_of_ge hcontr) ((dist_triangle (z (φ n)) z₀ w).trans_lt ht)

private theorem kernel_distance_eq {E : Set S} (hE : IsClosed E)
    (hne : (sphereFinite ⁻¹' E).Nonempty) {z : ℂ} (hz : z ∈ pointedKernel E) :
    pointedKernelBoundaryDistance E z = Metric.infDist z (sphereFinite ⁻¹' E) := by
  let V := planeComplement E
  have hzV : z ∈ V := connectedComponentIn_subset V 0 hz
  have hclosed := hE.preimage D12Complex.continuous_sphereFinite
  have hp := (hclosed.notMem_iff_infDist_pos hne).mp hzV
  have hball : Metric.ball z (Metric.infDist z (sphereFinite ⁻¹' E)) ⊆ pointedKernel E := by
    rw [show pointedKernel E = connectedComponentIn V z from connectedComponentIn_eq hz]
    exact Metric.isPreconnected_ball.subset_connectedComponentIn (Metric.mem_ball_self hp)
      Metric.ball_infDist_subset_compl
  change Metric.infDist z (pointedKernel E)ᶜ = _
  have hsub : sphereFinite ⁻¹' E ⊆ (pointedKernel E)ᶜ :=
    fun w hw hw' => connectedComponentIn_subset V 0 hw' hw
  refine (Metric.infDist_le_infDist_of_subset hsub hne).antisymm ?_
  apply (Metric.le_infDist (hne.mono hsub)).mpr
  exact fun w hw => le_of_not_gt fun hd => hw (hball (Metric.mem_ball'.mpr hd))

/-- On the open pointed kernel the distance to its complement is the
Euclidean distance to its frontier. -/
theorem pointedKernelBoundaryDistance_eq_infDist_frontier {E : Set S} (hE : IsClosed E)
    (hne : (sphereFinite ⁻¹' E).Nonempty) {z : ℂ} (hz : z ∈ pointedKernel E) :
    pointedKernelBoundaryDistance E z = Metric.infDist z (frontier (pointedKernel E)) := by
  let O := pointedKernel E
  have ho : IsOpen O := ((hE.preimage D12Complex.continuous_sphereFinite).isOpen_compl).connectedComponentIn
  have hn : Oᶜ.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨p, fun h => connectedComponentIn_subset (planeComplement E) 0 h hp⟩
  obtain ⟨y, hy, hdist⟩ := exists_mem_frontier_infDist_compl_eq_dist hz (nonempty_compl.mp hn)
  have hsub : frontier O ⊆ Oᶜ := by
    rw [frontier_eq_closure_inter_closure, ho.isClosed_compl.closure_eq]
    exact inter_subset_right
  change Metric.infDist z Oᶜ = Metric.infDist z (frontier O)
  exact (Metric.infDist_le_infDist_of_subset hsub ⟨y, hy⟩).antisymm
    ((Metric.infDist_le_dist_of_mem hy).trans_eq hdist.symm)

private theorem physical_near_center {c : SphereCoordinate} {u : UnitPhase} {x p : S}
    (hx : x ∈ (sphereCoordinate c).source) {s M : ℝ} (hs : 0 < s)
    (hM : 0 < M) (hsmall : s * M ≤ 1) (hp : sphericalDist x p < s * M / 2) :
    ∃ w : ℂ, A c u x s w = p ∧ ‖w‖ < M := by
  have ht : 0 < Real.arctan (s * M) := Real.arctan_pos.mpr (mul_pos hs hM)
  have hmem : p ∈ DiskSpec.sphericalDisk x (Real.arctan (s * M)) :=
    hp.trans_le (half_le_arctan (mul_nonneg hs.le hM.le) hsmall)
  rw [← physicalChart_disk c u x hx s hs _ ht.le (Real.arctan_lt_pi_div_two _),
    Real.tan_arctan, mul_div_cancel_left₀ _ hs.ne'] at hmem
  obtain ⟨w, hw, heq⟩ := hmem
  exact ⟨w, heq, by simpa [DiskSpec.disk, dist_zero_right] using hw⟩

theorem scaledBoundaryDistance_tendsto : KernelDistanceSpec.scaledBoundaryDistance_tendsto_type := by
  intro U x s c u E h hE he
  let F (n : ℕ) := scaledComplement (c n) (u n) (x n) (s n) (U n)
  have he' : TendstoSphericalHausdorff atTop F E := he
  obtain ⟨⟨r, hr, hmiss⟩, _, ⟨B, η₀, _, _, a, b, d, ha, _⟩, _, _⟩ :=
    scaledComplements_limit_geometry U x s c u E h hE he
  have hzero := hmiss 0 (Metric.mem_ball_self hr)
  have hc := eventuallyContainsCompacts_pointedKernel hE hzero he'
  refine ⟨?_, ?_⟩
  · simpa only [F, scaledDomain_eq_planeComplement] using hc
  intro K hK hKO ε hε
  let C : Set ℂ := sphereFinite ⁻¹' E
  have hC : IsClosed C := hE.preimage D12Complex.continuous_sphereFinite
  have hnC : C.Nonempty := ⟨a, ha⟩
  obtain ⟨B₀, hB₀⟩ := hK.isBounded.exists_norm_le
  let T := max B₀ ‖a‖ + 1
  have hT : 0 < T := by dsimp [T]; linarith [le_max_right B₀ ‖a‖, norm_nonneg a]
  let M := 10 * (T + 1)
  have hM : 0 < M := by dsimp [M]; positivity
  have hKa : ∀ z ∈ K, ‖z‖ ≤ T := fun z hz => by
    dsimp [T]; linarith [hB₀ z hz, le_max_left B₀ ‖a‖]
  have haT : ‖a‖ ≤ T := by dsimp [T]; linarith [le_max_right B₀ ‖a‖]
  let η := min (ε / 4) 1
  have hη : 0 < η := lt_min (by positivity) one_pos
  have hη₁ : η ≤ 1 := min_le_right _ _
  have hηε : η ≤ ε / 4 := min_le_left _ _
  obtain ⟨δ, hδ, hnear⟩ :=
    finite_proximity (K := Metric.closedBall (0 : ℂ) M) (isCompact_closedBall _ _) hη
  obtain ⟨δ', hδ', hmetric⟩ :=
    physicalChart_scaledDist (Metric.closedBall (0 : ℂ) (M + 1)) (isCompact_closedBall _ _) η hη
  have hsv : ∀ᶠ n in atTop, s n < min δ' (1 / M) :=
    Filter.Tendsto.eventually_lt_const (lt_min hδ' (by positivity)) h.2.2.1
  filter_upwards [he' δ hδ, hsv] with n hn hsn z hz
  have hs := (h.2.1 n).2.2
  have hx := (h.2.1 n).2.1
  let P := A (c n) (u n) (x n) (s n)
  have hdist (v w : ℂ) (hv : ‖v‖ ≤ M + 1) (hw : ‖w‖ ≤ M + 1) :
      |dist (P v) (P w) / s n - dist v w| < η := by
    simpa only [sphere_dist] using hmetric (c n) (u n) (x n) (s n) hs
      (hsn.trans_le (min_le_left _ _)) v
      (by simpa [dist_zero_right] using hv) w (by simpa [dist_zero_right] using hw)
  have hzM : ‖z‖ ≤ M + 1 := by dsimp [M]; linarith [hKa z hz]
  let D := CoverdefsSpec.boundaryDistance (U n) (P z)
  obtain ⟨q, hq, hqmin⟩ := hC.exists_infDist_eq_dist hnC z
  have hqdist : dist z q ≤ 2 * T := by
    have hb := Metric.infDist_le_dist_of_mem (x := z) (show a ∈ C from ha)
    rw [hqmin] at hb
    linarith [dist_triangle z (0 : ℂ) a, show dist z (0 : ℂ) = ‖z‖ from dist_zero_right z,
      show dist (0 : ℂ) a = ‖a‖ from dist_zero_left a, hKa z hz]
  have hqM : q ∈ Metric.closedBall (0 : ℂ) M := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hh : ‖q‖ ≤ dist z q + ‖z‖ := by
      simpa [dist_zero_right, dist_comm q z] using dist_triangle q z (0 : ℂ)
    dsimp [M]; linarith [hKa z hz]
  obtain ⟨p, hp, hqp⟩ := hn.2 (sphereFinite q) hq
  obtain ⟨v, hv, hqv⟩ := hnear q hqM p hqp
  have hvF : P v ∈ (U n)ᶜ := show sphereFinite v ∈ F n from hv.symm ▸ hp
  have hvM : ‖v‖ ≤ M + 1 := by
    have hh : ‖v‖ ≤ dist q v + ‖q‖ := by
      simpa [dist_zero_right, dist_comm v q] using dist_triangle v q (0 : ℂ)
    have hq' : ‖q‖ ≤ M := by simpa [dist_zero_right] using hqM
    linarith
  have hupper : D / s n < dist z q + 2 * η := by
    have hh : D ≤ dist (P z) (P v) := by
      dsimp only [D]
      rw [boundary_eq_infDist]
      exact Metric.infDist_le_dist_of_mem hvF
    have hh' := div_le_div_of_nonneg_right hh hs.le
    have hclose := (abs_lt.mp (hdist z v hzM hvM)).2
    linarith [dist_triangle z q v]
  have hopen := ((thick_data h).1 n).1
  obtain ⟨y, hy, hymin⟩ := hopen.isClosed_compl.isCompact.exists_infDist_eq_dist
    ((thick_data h).1 n).2 (P z)
  have hyD : D = dist (P z) y := (boundary_eq_infDist (U n) (P z)).trans hymin
  have hxz : dist (x n) (P z) ≤ s n * T := by
    rw [sphere_dist, physicalChart_dist (c n) (u n) (x n) hx (s n) hs]
    exact (Real.arctan_le_self (by positivity)).trans
      (mul_le_mul_of_nonneg_left (hKa z hz) hs.le)
  have hxy : sphericalDist (x n) y < s n * M / 2 := by
    rw [← sphere_dist]
    have hD : D < (dist z q + 2 * η) * s n := (div_lt_iff₀ hs).mp hupper
    have hD' : D < (2 * T + 2) * s n := hD.trans_le
      (mul_le_mul_of_nonneg_right (by linarith) hs.le)
    have hm : (3 * T + 2) * s n < s n * M / 2 := by
      dsimp [M]; nlinarith [mul_pos hT hs]
    linarith [dist_triangle (x n) (P z) y]
  have hsM : s n * M ≤ 1 := by
    have hh := (lt_div_iff₀ hM).mp (hsn.trans_le (min_le_right _ _))
    exact hh.le
  obtain ⟨w, hw, hwM⟩ := physical_near_center (u := u n) hx hs hM hsM hxy
  have hwF : sphereFinite w ∈ F n := by
    change A (c n) (u n) (x n) (s n) w ∈ (U n)ᶜ
    rwa [hw]
  obtain ⟨p', hp', hwp⟩ := hn.1 (sphereFinite w) hwF
  obtain ⟨w', hw', hww'⟩ := hnear w (by simpa [dist_zero_right] using hwM.le) p' hwp
  have hw'C : w' ∈ C := show sphereFinite w' ∈ E from hw'.symm ▸ hp'
  have hlower : dist z q < D / s n + 2 * η := by
    have hh := Metric.infDist_le_dist_of_mem (x := z) hw'C
    rw [hqmin] at hh
    have hclose := (abs_lt.mp (hdist z w hzM (by linarith))).1
    rw [show P w = y from hw, ← hyD] at hclose
    linarith [dist_triangle z w w']
  change dist (D / s n) (pointedKernelBoundaryDistance E z) < ε
  rw [kernel_distance_eq hE hnC (hKO hz), hqmin, Real.dist_eq, abs_lt]
  constructor <;> linarith

end YeChenII
