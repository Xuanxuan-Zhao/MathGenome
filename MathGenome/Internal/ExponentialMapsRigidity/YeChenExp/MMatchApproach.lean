import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MMatchApproach
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M164
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MDeck
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MImageCover
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MCapRigid
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Scales
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M164
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MDeck
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImageCover
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImageField
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MMatchLifts
noncomputable section

open Filter Function Metric Set
open scoped Topology ENNReal

namespace YeChenExp.MMatchApproach

open Specs.YeChenExp
open Specs.YeChenExp.Base (unitDisk disk UnivalentOn)
open Specs.YeChenExp.Geometry (PlaneHolomorphicCover)
open Specs.YeChenExp.MCap (HasForbiddenCap IsNonconstantEffectiveSourceImageLimit)
open Specs.YeChenExp.MImages (SourceDiskData sourceImage IsSourceImageLimit)
open Specs.YeChenExp.MRegular (regularLocus)
open Specs.YeChenExp.MMatchLifts (IsMatchingLift)
open Specs.YeChenExp.MDeckCyclic (deckGroup)
open Specs.YeChenExp.Limits (HolomorphicConvergesOn)
open Specs.YeChenExp.Scales (effectiveTimes rescaledIterate)
open YeChenExp.Aut
open _root_.D12Complex (BiholomorphicPair HolomorphicOn upperHalfPlane)

open private chordal_finite_le_dist from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Normal
open private plane_cover_mapsTo plane_cover_holomorphic from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws

local notation "ℍ" => upperHalfPlane

private theorem disk_open : IsOpen 𝔻 := isOpen_ball
private theorem zero_mem_disk : (0 : ℂ) ∈ 𝔻 := mem_ball_self zero_lt_one

private theorem cover_lift {Ω : Set ℂ} {F G : ℂ → ℂ}
    (hsc : IsSimplyConnected 𝔻)
    (hF : PlaneHolomorphicCover 𝔻 Ω F) (hG : PlaneHolomorphicCover 𝔻 Ω G)
    {x y : ℂ} (hx : x ∈ 𝔻) (hy : y ∈ 𝔻) (hxy : F x = G y) :
    ∃ T : Aut 𝔻, toPlaneMap T x = y ∧ EqOn (G ∘ toPlaneMap T) F 𝔻 := by
  obtain ⟨p, q, hp, hq, hpm, hqm, hpx, _, hl, hr, he, _, _⟩ :=
    Cover.pointed_cover_equivalence Cover.plane_atlas Cover.plane_atlas Cover.plane_atlas
      hsc hsc hF hG hx hy hxy
  have hpair : BiholomorphicPair 𝔻 𝔻 p q :=
    ⟨(Cover.plane_holomorphic_iff _ _).mp hp, (Cover.plane_holomorphic_iff _ _).mp hq,
      hpm, hqm, hl, hr⟩
  obtain ⟨T, hT, _⟩ := exists_eqOn_of_biholomorphicPair hpair
  exact ⟨T, (hT hx).trans hpx, fun z hz => (congrArg G (hT hz)).trans (he hz)⟩

private theorem univalent_of_displaced_deck {F : ℂ → ℂ} {Ω E : Set ℂ}
    (hsc : IsSimplyConnected 𝔻) (hF : PlaneHolomorphicCover 𝔻 Ω F)
    (hE : IsOpen E) (hED : E ⊆ 𝔻)
    (hdisp : ∀ T ∈ deckGroup F, T ≠ 1 → Disjoint (toPlaneMap T '' E) E) :
    UnivalentOn E F := by
  refine ⟨⟨hE, fun z hz => (plane_cover_holomorphic hF).2 z (hED hz)⟩, ?_⟩
  intro x hx y hy hxy
  obtain ⟨T, hTy, hTF⟩ := cover_lift hsc hF hF (hED hx) (hED hy) hxy
  by_contra hne
  have hT : T ≠ 1 := by
    intro h
    rw [h, Aut.one_apply (hED hx)] at hTy
    exact hne hTy
  have hdeck : T ∈ deckGroup F := fun z => by
    simpa only [comp_apply, toPlaneMap_apply_coe] using hTF z.property
  exact Set.disjoint_left.mp (hdisp T hdeck hT) ⟨x, hx, hTy⟩ hy

private theorem exists_displaced_cap {S : Set (Aut 𝔻)} {G : ℂ → ℂ}
    (hsep : ∃ ε : ℝ≥0∞, 0 < ε ∧
      ∀ T ∈ S, T ≠ 1 → ε ≤ Geometry.hyperbolicDistance 𝔻 (toPlaneMap T 0) 0)
    (hcomm : deckGroup G = ⊥ → ∀ T ∈ S, ∀ D ∈ S, Commute T D)
    (haxis : ∀ (p q : ℂ → ℂ) (a : ℝ) (D : Aut 𝔻), deckGroup G = Subgroup.zpowers D →
      BiholomorphicPair 𝔻 ℍ p q → 0 < a → a ≠ 1 →
      EqOn (p ∘ toPlaneMap D) (fun z => (a : ℂ) * p z) 𝔻 →
      ∀ T ∈ S, (∃ b : ℝ, 0 < b ∧ EqOn (p ∘ toPlaneMap T) (fun z => (b : ℂ) * p z) 𝔻) ∨
        (∃ b : ℝ, 0 < b ∧ EqOn (p ∘ toPlaneMap T) (fun z => -(b : ℂ) / p z) 𝔻))
    (hdeck : deckGroup G = ⊥ ∨
      ∃ D : Aut 𝔻, deckGroup G = Subgroup.zpowers D ∧ ∃ (p q : ℂ → ℂ) (a : ℝ),
        BiholomorphicPair 𝔻 ℍ p q ∧ 0 < a ∧ a ≠ 1 ∧
        EqOn (p ∘ toPlaneMap D) (fun z => (a : ℂ) * p z) 𝔻) :
    ∃ ξ ∈ Base.T, ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      ∀ T ∈ S, T ≠ 1 → Disjoint (toPlaneMap T '' (𝔻 ∩ disk ξ s)) (𝔻 ∩ disk ξ s) := by
  classical
  have hf := YeChenExp.MCapRigid.common_displaced_cap S hsep
  obtain ⟨B, hB, _, hcaps⟩ := hf (by
    rcases hdeck with htriv | ⟨D, hD, p, q, a, hpq, ha, ha₁, hform⟩
    · by_cases hS : S ⊆ {1}
      · exact Or.inl hS
      · obtain ⟨D, hDS, hD⟩ := Set.not_subset.mp hS
        exact Or.inr (Or.inl ⟨D, by simpa using hD, fun T hT => hcomm htriv T hT D hDS⟩)
    · right
      right
      refine ⟨p, q, hpq, ?_⟩
      obtain ⟨e, _, _, he⟩ := YeChenExp.MAutomorphism.chart_conjugacy hpq
      intro T hT
      refine ⟨e T, (YeChenExp.MAutomorphism.axis_endpoint_stabilizer (e T)).mpr ?_, ?_⟩
      · rcases haxis p q a D hD hpq ha ha₁ hform T hT with ⟨b, hb, h⟩ | ⟨b, hb, h⟩
        · exact Or.inl ⟨b, hb, (he T _).mp h⟩
        · exact Or.inr ⟨b, hb, (he T _).mp h⟩
      · exact (he T _).mpr fun _ _ => rfl)
  have hi : Complex.I ≠ 1 := fun h => by simpa using congrArg Complex.im h
  have hj : Complex.I ≠ -1 := fun h => by simpa using congrArg Complex.im h
  let C : Finset ℂ := {Complex.I, 1, -1}
  have h₁ : (1 : ℂ) ≠ -1 := by norm_num
  have hC : C.card = 3 := by simp [C, hi, hj, h₁]
  obtain ⟨ξ, hξC, hξB⟩ := Finset.exists_mem_notMem_of_card_lt_card (show B.card < C.card by omega)
  have hξ : ξ ∈ Base.T := by
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hξC
    rcases hξC with rfl | rfl | rfl <;> simp [Base.T]
  exact ⟨ξ, hξ, hcaps ξ hξ hξB⟩

private theorem spherical_of_plane_limit {c : ℂ} {U : Limits.FreeUltrafilter}
    {r : ℕ → ℝ} {H : SourceDiskData} {i : ℕ → ℕ} {G : ℂ → ℂ}
    (hi : ∀ᶠ n in freeFilter U, i n ≤ H.q n)
    (hG : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (i n)) G
      (freeFilter U) 𝔻) :
    IsSourceImageLimit c U r H i (_root_.D12Complex.sphereFinite ∘ G) := by
  refine ⟨hi, fun K hK hKD ε hε => ?_⟩
  have h := (tendstoLocallyUniformlyOn_iff_forall_isCompact disk_open).mp hG K hKD hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn z hz
  exact (chordal_finite_le_dist (G z) (sourceImage c r H n (i n) z)).trans_lt (hn z hz)

private theorem plane_of_spherical_limit {c μ Γ U r m H i G}
    (hH : MImages.IsSourceDiskHistory c μ Γ U r m H)
    (hG : IsSourceImageLimit c U r H i (_root_.D12Complex.sphereFinite ∘ G)) :
    HolomorphicOn 𝔻 G ∧ TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (i n)) G
      (freeFilter U) 𝔻 := by
  have hdom : _root_.D12Complex.IsDomain 𝔻 :=
    ⟨⟨0, zero_mem_disk⟩, disk_open, isPreconnected_ball⟩
  have hh : ∀ᶠ n in freeFilter U, HolomorphicOn 𝔻 (sourceImage c r H n (i n)) := by
    filter_upwards [hH.2.2.2.1] with n hn
    have hchart := hn.2.2 (H.q n) le_rfl
    refine ⟨disk_open, fun z hz => ?_⟩
    have hdiff : Differentiable ℂ (Specs.YeChenExp.Exp.f c) :=
      Complex.differentiable_exp.const_mul c
    exact (((hdiff.iterate _ _).comp z (hchart.1.1.2 z hz))).div_const _
  obtain h | h := YeChenExp.finite_spherical_ultralimit U (fun _ => 𝔻) 𝔻
    (fun n => sourceImage c r H n (i n)) (_root_.D12Complex.sphereFinite ∘ G) hdom hh
    (fun K hK hKD => ⟨Eventually.of_forall fun _ => hKD, hG.2 K hK hKD⟩)
  · have he : EqOn (_root_.D12Complex.scalarFinitePart
        (_root_.D12Complex.sphereFinite ∘ G)) G 𝔻 := by
      intro z hz
      simp [_root_.D12Complex.scalarFinitePart]
    have hconv := (tendstoLocallyUniformlyOn_iff_forall_isCompact disk_open).mpr
      fun K hKD hK => (h.2.2.2 hK hKD).2
    refine ⟨⟨disk_open, fun z hz => ?_⟩, hconv.congr_right he⟩
    exact (h.2.1.2 z hz).congr_of_eventuallyEq
      (mem_of_superset (disk_open.mem_nhds hz) fun w hw => he hw)
  · exact (OnePoint.coe_ne_infty (G 0) (h zero_mem_disk)).elim

/-- Composing the finite image at the later lag with the earlier iterate gives
the image at the difference of the two lags. -/
private theorem source_image_difference {c : ℂ} {r : ℕ → ℝ} {H : SourceDiskData}
    {n i j : ℕ} (hr : r n ≠ 0) (hij : i ≤ j) (hj : j ≤ H.q n) :
    rescaledIterate c r (fun _ => i) n ∘ sourceImage c r H n j =
      sourceImage c r H n (j - i) := by
  ext z
  have hr' : (r n : ℂ) ≠ 0 := by exact_mod_cast hr
  let f := Specs.YeChenExp.Exp.f c
  let u := H.chart n (H.q n) z
  change f^[i] ((r n : ℂ) * (f^[H.q n - j] u / (r n : ℂ))) / (r n : ℂ) =
    f^[H.q n - (j - i)] u / (r n : ℂ)
  rw [mul_div_cancel₀ _ hr', ← Function.iterate_add_apply,
    show i + (H.q n - j) = H.q n - (j - i) by omega]

private theorem compose_plane_limits {U : Limits.FreeUltrafilter} {Ω : Set ℂ}
    {f g : ℕ → ℂ → ℂ} {F G : ℂ → ℂ}
    (hf : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) Ω f F)
    (hg : TendstoLocallyUniformlyOn g G (freeFilter U) 𝔻)
    (hG : ContinuousOn G 𝔻) (hm : MapsTo G 𝔻 Ω) :
    TendstoLocallyUniformlyOn (fun n => f n ∘ g n) (F ∘ G) (freeFilter U) 𝔻 := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact disk_open).mpr
  intro K hKD hK
  have hGK := hK.image_of_continuousOn (hG.mono hKD)
  obtain ⟨δ₁, hδ₁, hΩ⟩ := hGK.exists_cthickening_subset_open hf.1.1 (hm.mono_left hKD).image_subset
  obtain ⟨δ₂, hδ₂, hcomp⟩ := hGK.exists_isCompact_cthickening
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let L := cthickening δ (G '' K)
  have hLΩ : L ⊆ Ω := (cthickening_mono (min_le_left _ _) _).trans hΩ
  have hL : IsCompact L :=
    hcomp.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right _ _) _)
  have hFU := hL.uniformContinuousOn_of_continuous
    (fun z hz => (hf.1.2 z (hLΩ hz)).continuousAt.continuousWithinAt)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨η, hη, heta⟩ := Metric.uniformContinuousOn_iff.mp hFU (ε / 2) (half_pos hε)
  have hgu := (tendstoLocallyUniformlyOn_iff_forall_isCompact disk_open).mp hg K hKD hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hf.2.2 hL hLΩ).2 (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp hgu (min δ η) (lt_min hδ hη)] with n hn hgn z hz
  have hGz : G z ∈ G '' K := mem_image_of_mem _ hz
  have hgzL : g n z ∈ L := mem_cthickening_of_dist_le _ _ _ _ hGz
    (dist_comm (g n z) (G z) ▸ ((hgn z hz).trans_le (min_le_left _ _)).le)
  have hGzL : G z ∈ L := self_subset_cthickening _ hGz
  calc
    dist ((F ∘ G) z) ((f n ∘ g n) z) ≤
        dist (F (G z)) (F (g n z)) + dist (F (g n z)) (f n (g n z)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 :=
      add_lt_add (heta _ hGzL _ hgzL (lt_of_lt_of_le (hgn z hz) (min_le_right _ _))) (hn _ hgzL)
    _ = ε := add_halves ε

private theorem effective_difference {c : ℂ} {U : Limits.FreeUltrafilter} {r : ℕ → ℝ}
    (hr : Specs.YeChenExp.Scales.IsScale U r) {i j : ℕ → ℕ}
    (hj : j ∈ effectiveTimes c U r) :
    (fun n => j n - i n) ∈ effectiveTimes c U r := by
  rw [YeChenExp.mem_effectiveTimes_iff c U r _ hr] at hj ⊢
  obtain ⟨δ, hδ, hj⟩ := hj
  exact ⟨δ, hδ, hj.mono fun n hn k hk hk' => hn k hk (hk'.trans (Nat.sub_le ..))⟩

private theorem cover_matches {c μ U r} {H : SourceDiskData} {w G₀} {i j : ℕ → ℕ} {F G}
    (hr : Specs.YeChenExp.Scales.IsScale U r)
    (hij : ∀ᶠ n in freeFilter U, i n < j n)
    (hj : j ∈ effectiveTimes c U r) (hjq : ∀ᶠ n in freeFilter U, j n < H.q n)
    (hsc : IsSimplyConnected 𝔻)
    (hF : PlaneHolomorphicCover 𝔻 (connectedComponentIn (regularLocus U r μ) (F 0)) F)
    (hG : PlaneHolomorphicCover 𝔻 (connectedComponentIn (regularLocus U r μ) (G 0)) G)
    (hGlim : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (j n)) G
      (freeFilter U) 𝔻)
    {Q : ℂ → ℂ}
    (hQlim : HolomorphicConvergesOn (freeFilter U) (fun _ => univ)
      (connectedComponentIn (regularLocus U r μ) (F 0)) (rescaledIterate c r i) Q)
    (hQ : PlaneHolomorphicCover (connectedComponentIn (regularLocus U r μ) (F 0))
      (connectedComponentIn (regularLocus U r μ) w) Q)
    (hQF : EqOn (Q ∘ F) G₀ 𝔻)
    {x y : ℂ} (hx : x ∈ 𝔻) (hy : y ∈ 𝔻) (hxy : F x = G y) :
    ∃ T : Aut 𝔻, IsMatchingLift c μ U r H w G₀ (fun n => j n - i n) T ∧
      toPlaneMap T y = x := by
  let R := regularLocus U r μ
  let Ω := connectedComponentIn R (F 0)
  have hFx : F x ∈ Ω := plane_cover_mapsTo hF hx
  have hGy := plane_cover_mapsTo hG hy
  rw [← hxy] at hGy
  have hΩ : connectedComponentIn R (G 0) = Ω :=
    (connectedComponentIn_eq hGy).trans (connectedComponentIn_eq hFx).symm
  rw [hΩ] at hG
  obtain ⟨T, hT, he⟩ := cover_lift hsc hG hF hy hx hxy.symm
  refine ⟨T, ⟨effective_difference (i := i) hr hj,
    hjq.mono (fun n hn => (Nat.sub_le ..).trans_lt hn), ?_, ?_⟩, hT⟩
  · have hGc : ContinuousOn G 𝔻 := fun z hz =>
      ((plane_cover_holomorphic hG).2 z hz).continuousAt.continuousWithinAt
    have hcomp := compose_plane_limits hQlim hGlim hGc (plane_cover_mapsTo hG)
    refine (hcomp.congr_inseparable ?_).congr_right ?_
    · filter_upwards [hij, hjq] with n hni hnj
      intro z hz
      exact Inseparable.of_eq (congrFun (source_image_difference (hr.1 n).ne' hni.le hnj.le) z)
    · intro z hz
      exact (congrArg Q (he hz).symm).trans (hQF (T.mapsTo hz))
  · have hm : G₀ (toPlaneMap T 0) ∈ connectedComponentIn R w :=
      (hQF (T.mapsTo zero_mem_disk)) ▸ plane_cover_mapsTo hQ
        (plane_cover_mapsTo hF (T.mapsTo zero_mem_disk))
    exact (connectedComponentIn_eq hm).symm

private theorem terminal_limits_agree {c U r H} {F G : ℂ → ℂ}
    (hF : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0) F (freeFilter U) 𝔻)
    (hG : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0) G (freeFilter U) 𝔻) :
    EqOn F G 𝔻 := by
  let : (freeFilter U).NeBot := U.1.neBot
  intro z hz
  exact tendsto_nhds_unique (hF.tendsto_at hz) (hG.tendsto_at hz)

end YeChenExp.MMatchApproach

namespace YeChenExp

open MMatchApproach Specs.YeChenExp
open Specs.YeChenExp.Base (unitDisk disk UnivalentOn)
open Specs.YeChenExp.MCap (IsNonconstantEffectiveSourceImageLimit)
open Specs.YeChenExp.MMatchLifts (IsMatchingLift)
open Specs.YeChenExp.MDeckCyclic (deckGroup)
open YeChenExp.Aut

/-- The common-cap contradiction gives arbitrarily small displacements
for nonidentity matching lifts. -/
theorem source_matching_approach_conditional
    (hNoCap : M164.source_no_forbidden_cap_type)
    (hDeck : MDeck.source_deck_type)
    (hCover : MImageCover.source_image_cover_type)
    (hField : MImageField.source_image_field_type)
    (hLifts : MMatchLifts.source_matching_lifts_type) :
    Specs.YeChenExp.MMatchApproach.source_matching_approach_type := by
  classical
  intro c μ Γ U r m H w hH
  obtain ⟨G₀, hG₀, hG₀w, hcenter, hcomm, _, haxis⟩ := hLifts c μ Γ U r m H w hH
  obtain ⟨P₀, hP₀, _, hPcov, hsc, hC⟩ := hCover c μ Γ U r m H w hH
  obtain ⟨_, D₀, _, hD₀, hDeck⟩ := hDeck c μ Γ U r m H w hH
  have heP := terminal_limits_agree hP₀ hG₀
  have heD := terminal_limits_agree hD₀ hG₀
  have hDeckEq : deckGroup D₀ = deckGroup G₀ := by
    ext T
    change (∀ z : 𝔻, D₀ (T.val z : ℂ) = D₀ z) ↔
      (∀ z : 𝔻, G₀ (T.val z : ℂ) = G₀ z)
    exact forall_congr' fun z => by rw [heD (T.val z).property, heD z.property]
  have hGavoid : Disjoint (G₀ '' 𝔻) (MSingularSet.closedSingularSet c U r) := by
    obtain ⟨_, A₀, _, _, _, _, _, _, _, _, hA₀, _, hAavoid, _, _, _⟩ :=
      hField c μ Γ U r m H w hH
    rw [← (terminal_limits_agree hA₀ hG₀).image_eq]
    exact hAavoid
  let S : Set (Aut 𝔻) := {T | ∃ i, IsMatchingLift c μ U r H w G₀ i T}
  have hzero : ∀ᶠ n in freeFilter U, (0 : ℕ) < H.q n :=
    hH.1.2.2.2.1.mono fun _ hn => hn.1
  have hDeckMatches : ∀ T ∈ deckGroup G₀, T ∈ S := by
    intro T hT
    have he : EqOn G₀ (G₀ ∘ toPlaneMap T) 𝔻 := by
      intro z hz
      simpa only [comp_apply, toPlaneMap_apply_of_mem _ hz] using (hT ⟨z, hz⟩).symm
    refine ⟨fun _ => 0, YeChenExp.zero_mem_effectiveTimes c U r, hzero, hG₀.congr_right he, ?_⟩
    have ht : G₀ (toPlaneMap T 0) = w := (he zero_mem_disk).symm.trans hG₀w
    exact congrArg (connectedComponentIn (MRegular.regularLocus U r μ)) ht
  let displacement (T : Aut 𝔻) : ℝ≥0∞ :=
    Geometry.hyperbolicDistance 𝔻 (toPlaneMap T 0) 0
  let distances := displacement '' (S \ {1})
  refine ⟨G₀, hG₀, hG₀w, ?_⟩
  suffices hInf : sInf distances = 0 by
    intro ε hε
    have hlt : sInf distances < ε := hInf ▸ hε
    obtain ⟨d, ⟨T, hT, rfl⟩, hd⟩ := sInf_lt_iff.mp hlt
    obtain ⟨i, hi⟩ := hT.1
    exact ⟨i, T, hi, fun he => hT.2 (Set.mem_singleton_iff.mpr he), hd⟩
  by_contra hne
  have hInfPos : 0 < sInf distances := bot_lt_iff_ne_bot.mpr hne
  have hseps : ∀ T ∈ S, T ≠ 1 → sInf distances ≤ displacement T := by
    intro T hT hTne
    exact sInf_le (mem_image_of_mem displacement ⟨hT, fun he => hTne he⟩)
  obtain ⟨ξ, hξ, s, hs, hs₁, hdisp⟩ :=
    exists_displaced_cap ⟨sInf distances, hInfPos, hseps⟩
      (fun hd T ⟨i, hi⟩ D ⟨j, hj⟩ => hcomm hd i j T D hi hj)
      (fun p q a D hd hpq ha ha₁ he T ⟨i, hi⟩ => (haxis D p q a hd hpq ha ha₁ he i T hi).2)
      (by
        rw [← hDeckEq]
        rcases hDeck with h | ⟨D, hD, _, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨D, hD, h⟩)
  let E := 𝔻 ∩ disk ξ s
  have hE : IsOpen E := disk_open.inter isOpen_ball
  have hED : E ⊆ 𝔻 := inter_subset_left
  have hPd : ∀ T ∈ deckGroup P₀, T ≠ 1 → Disjoint (toPlaneMap T '' E) E := by
    intro T hT hn
    apply hdisp T (hDeckMatches T ?_) hn
    intro z
    exact (heP (T.val z).property).symm.trans ((hT z).trans (heP z.property))
  have hr := hH.1.2.2.1
  refine hNoCap c μ Γ U r m H G₀
    ⟨hH.1, ⟨hH.2.1, spherical_of_plane_limit (hzero.mono fun _ hn => hn.le) hG₀, hGavoid⟩,
      ξ, hξ, s, hs, hs₁, ?_, ?_, ?_⟩
  · have hP := univalent_of_displaced_deck hsc hPcov hE hED hPd
    have he := heP.mono hED
    refine ⟨⟨hE, fun z hz => (hP.1.2 z hz).congr_of_eventuallyEq ?_⟩, hP.2.congr he⟩
    exact mem_of_superset (hE.mem_nhds hz) fun x hx => (he hx).symm
  · intro i F hi
    have hFlim := (plane_of_spherical_limit hH.1 hi.2.2.1).2
    obtain ⟨Q, _, _, _, _, hF, hinc⟩ := hC i F hi.1 hi.2.1 hFlim hi.2.2.2
    apply univalent_of_displaced_deck hsc hF hE hED
    intro T hT hn
    apply hPd T ?_ hn
    have hTF : EqOn (F ∘ toPlaneMap T) F 𝔻 := fun z hz => by
      simpa only [comp_apply, toPlaneMap_apply_of_mem _ hz] using hT ⟨z, hz⟩
    have ht := hinc _ _ (biholomorphicPair disk_open T) hTF
    intro z
    simpa only [comp_apply, toPlaneMap_apply_coe] using ht z.property
  · have hordered : ∀ i j F G, IsNonconstantEffectiveSourceImageLimit c U r H i F →
          IsNonconstantEffectiveSourceImageLimit c U r H j G →
          (∀ᶠ n in freeFilter U, i n < j n) → Disjoint (F '' E) (G '' E) := by
      intro i j F G hi hj hij
      have hFlim := (plane_of_spherical_limit hH.1 hi.2.2.1).2
      have hGlim := (plane_of_spherical_limit hH.1 hj.2.2.1).2
      obtain ⟨Q, hQlim, hQ, _, hQP, hF, _⟩ := hC i F hi.1 hi.2.1 hFlim hi.2.2.2
      obtain ⟨_, _, _, _, _, hG, _⟩ := hC j G hj.1 hj.2.1 hGlim hj.2.2.2
      apply Set.disjoint_left.mpr
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      obtain ⟨T, hT, hTy⟩ := cover_matches hr hij hj.1 hj.2.1 hsc hF hG hGlim
        hQlim hQ (hQP.trans heP) (hED hx) (hED hy) hyx.symm
      have hn : T ≠ 1 := by
        intro ht
        have hk := (hcenter _ T hT (ht.symm ▸ Aut.one_apply zero_mem_disk)).1
        have hb : ∀ᶠ n in freeFilter U, False := by
          filter_upwards [hk, hij] with n hk hn
          have hkn : j n - i n = 0 := hk
          omega
        let : (freeFilter U).NeBot := U.1.neBot
        exact (eventually_false_iff_eq_bot.mp hb |> NeBot.ne inferInstance)
      exact Set.disjoint_left.mp (hdisp T ⟨_, hT⟩ hn) ⟨y, hy, hTy⟩ hx
    intro i j F G hi hj hne
    have hn : ∀ᶠ n in freeFilter U, i n ≠ j n :=
      (Ultrafilter.eventually_not (f := U.1)).mpr hne
    rcases (Ultrafilter.eventually_or (f := U.1)).mp
      (hn.mono fun _ hn => lt_or_gt_of_ne hn) with hij | hji
    · exact hordered i j F G hi hj hij
    · exact (hordered j i G F hj hi hji).symm

end YeChenExp

theorem _root_.«YeChenExp».«source_matching_approach» : _root_.«Specs».«YeChenExp».«MMatchApproach».«source_matching_approach_type» :=
  @_root_.«YeChenExp».«source_matching_approach_conditional» (@_root_.«YeChenExp».«source_no_forbidden_cap») (@_root_.«YeChenExp».«source_deck») (@_root_.«YeChenExp».«source_image_cover») (@_root_.«YeChenExp».«source_image_field») (@_root_.«YeChenExp».«source_matching_lifts»)
