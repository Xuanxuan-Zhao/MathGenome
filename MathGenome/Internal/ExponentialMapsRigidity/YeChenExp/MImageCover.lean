import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MImageCover
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M171
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImages
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Uniformization
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M171
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImageField
noncomputable section

open Filter Set Function Metric D12Complex
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.MImageCover
open Specs.YeChenExp.MImageField (source_image_field_type)
open Specs.YeChenExp.M171 (rescaledIterate_continuation_cover_type)
open Specs.YeChenExp.MMatchData (MatchingHypotheses)
open Specs.YeChenExp.Limits (HolomorphicConvergesOn)
open Specs.YeChenExp.Geometry (PlaneHolomorphicCover)
open private chordal_finite_le_dist from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Normal
open private evenlyCovered_of_sections openEmbedding_basis chart_basis
  locallyPathConnected_of_basis from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover
open private holomorphic_rescaled from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw
open private planar_cover_deriv_ne_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Uniformization

/-- A continuous factor between the total spaces of two coverings is a covering
when its target has a simply connected neighborhood basis. -/
private theorem cover_factor {E Y Z : Type} [TopologicalSpace E] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : E → Y} {q : Y → Z}
    (basis : Specs.YeChenExp.Cover.SimplyConnectedBasis Y)
    (hg : Continuous g) (hq : IsCoveringMap q) (hp : IsCoveringMap (q ∘ g))
    [PathConnectedSpace Y] (e₀ : E) :
    Surjective g ∧ IsCoveringMap g := by
  refine ⟨?_, fun y => ?_⟩
  · intro y
    let γ := (PathConnectedSpace.somePath (g e₀) y)
    obtain ⟨η, hη, hη₀⟩ := hp.exists_path_lifts (γ.map hq.continuous) e₀ (by
      simp [γ])
    have he : g ∘ η = γ := hq.eq_of_comp_eq (hg.comp η.continuous) γ.continuous
      hη 0 ((congrArg g hη₀).trans γ.source.symm)
    exact ⟨η 1, (congr_fun he 1).trans γ.target⟩
  · obtain ⟨D, hD, hy, _, hsc⟩ := basis y univ isOpen_univ trivial
    let : SimplyConnectedSpace D := hsc
    let : LocallyPathConnectedSpace Y := locallyPathConnected_of_basis basis
    let : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
    apply evenlyCovered_of_sections (IsLocalHomeomorph.of_comp hp.isLocalHomeomorph
      hq.isLocalHomeomorph hg) hD hy
    intro a e he
    let f : C(D, Z) := ⟨q ∘ Subtype.val, hq.continuous.comp continuous_subtype_val⟩
    obtain ⟨s, ⟨hs₀, hps⟩, hsu⟩ :=
      hp.existsUnique_continuousMap_lifts f a e (congrArg q he)
    have hgs : g ∘ s = Subtype.val :=
      hq.eq_of_comp_eq (hg.comp s.continuous) continuous_subtype_val hps a
        ((congrArg g hs₀).trans he)
    exact ⟨s, ⟨hs₀, hgs⟩, fun k hk =>
      hsu k ⟨hk.1, show q ∘ g ∘ k = f from congrArg (q ∘ ·) hk.2⟩⟩

private theorem source_holomorphic_convergence {U : FreeUltrafilter}
    {c : ℂ} {r : ℕ → ℝ} {H : SourceDiskData} {i : ℕ → ℕ} {G : ℂ → ℂ}
    {μ : ℂ → ℂ} {Γ : Set ℂ} {m : ℕ}
    (hist : IsSourceDiskHistory c μ Γ U r m H)
    (h : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (i n)) G
      (freeFilter U) unitDisk) :
    HolomorphicConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk
      (fun n => sourceImage c r H n (i n)) G := by
  have : (freeFilter U).NeBot := U.1.neBot
  have hD : IsOpen unitDisk := isOpen_ball
  have ha : ∀ᶠ n in freeFilter U, HolomorphicOn unitDisk (sourceImage c r H n (i n)) := by
    filter_upwards [hist.2.2.2.1] with n hn
    have hchart := (hn.2.2 _ le_rfl).1.1
    refine ⟨hD, fun z hz => ?_⟩
    exact ((((Complex.differentiable_exp.const_mul c :
      Differentiable ℂ (Specs.YeChenExp.Exp.f c)).iterate _ _).comp z
        (hchart.2 z hz)).div_const _)
  have hd := h.differentiableOn
    (ha.mono fun _ hn z hz => (hn.2 z hz).differentiableWithinAt) hD
  exact ⟨⟨hD, fun z hz => (hd z hz).differentiableAt (hD.mem_nhds hz)⟩, ha,
    fun {_} hK hsub => ⟨Eventually.of_forall fun _ => hsub,
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mp h _ hsub hK⟩⟩

private theorem composed_uniform_limit {l : Filter ℕ} {K L : Set ℂ}
    {f g : ℕ → ℂ → ℂ} {F G : ℂ → ℂ}
    (hf : TendstoUniformlyOn f F l L) (hg : TendstoUniformlyOn g G l K)
    (hc : UniformContinuousOn F L) (hm : MapsTo G K L)
    (hn : ∀ᶠ n in l, MapsTo (g n) K L) :
    TendstoUniformlyOn (fun n => f n ∘ g n) (F ∘ G) l K := by
  rw [Metric.tendstoUniformlyOn_iff] at hf hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, hcδ⟩ := Metric.uniformContinuousOn_iff.mp hc (ε / 2) (half_pos hε)
  filter_upwards [hf (ε / 2) (half_pos hε), hg δ hδ, hn] with n hf' hg' hn' x hx
  change dist (F (G x)) (f n (g n x)) < ε
  calc
    _ ≤ dist (F (G x)) (F (g n x)) + dist (F (g n x)) (f n (g n x)) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hcδ _ (hm hx) _ (hn' hx) (hg' x hx))
      (hf' _ (hn' hx))
    _ = ε := add_halves ε

/-- Local inversion turns the exact factorization of the source maps into
compact convergence of the rescaled iterates on a target disk. -/
private theorem factor_limit_on_disk {U : FreeUltrafilter} {c : ℂ} {r : ℕ → ℝ}
    {H : SourceDiskData} {i : ℕ → ℕ} {G G₀ : ℂ → ℂ} {Ω Ω₀ : Set ℂ}
    (hG : HolomorphicConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk
      (fun n => sourceImage c r H n (i n)) G)
    (hG₀ : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0) G₀
      (freeFilter U) unitDisk)
    (hcover : PlaneHolomorphicCover unitDisk Ω₀ G₀)
    (hΩ : IsOpen Ω) (hm : MapsTo G unitDisk Ω)
    (hr : ∀ n, 0 < r n) (hi : ∀ᶠ n in freeFilter U, i n < H.q n)
    (hnc : ∃ z ∈ unitDisk, ∃ v ∈ unitDisk, G z ≠ G v) :
    ∃ (z : ℂ) (ρ : ℝ) (A : ℂ → ℂ), 0 < ρ ∧ ball z ρ ⊆ Ω ∧
      (∃ x ∈ ball z ρ, ∃ y ∈ ball z ρ, A x ≠ A y) ∧
      HolomorphicConvergesOn (freeFilter U) (fun _ => univ) (ball z ρ)
        (rescaledIterate c r i) A := by
  have : (freeFilter U).NeBot := U.1.neBot
  have hD : IsOpen unitDisk := isOpen_ball
  have h₀ := (Cover.plane_holomorphic_iff _ _).mp hcover.2.1
  have hGdiff : DifferentiableOn ℂ G unitDisk :=
    fun z hz => (hG.1.2 z hz).differentiableWithinAt
  obtain ⟨a, ha, hda⟩ : ∃ a ∈ unitDisk, deriv G a ≠ 0 := by
    by_contra! h
    obtain ⟨x, hx, y, hy, hxy⟩ := hnc
    exact hxy (hD.is_const_of_deriv_eq_zero isPreconnected_ball hGdiff h hx hy)
  obtain ⟨d, ρ, hd, hρ, hclosed, k, kn, _, hkm, hkR, hka, hkn, hk, _⟩ :=
    regularInverseGermConvergence (freeFilter U) _ _ _ _ a (G ⁻¹' Ω ∩ unitDisk)
      hG ha hda (by
        rw [inter_comm]
        exact hGdiff.continuousOn.isOpen_inter_preimage hD hΩ) ⟨hm ha, ha⟩
  let D := ball (G a) ρ
  let B := closedBall a d
  have hB : B ⊆ unitDisk := hclosed.trans inter_subset_left
  have hkm' : MapsTo k D B := fun _ hx => ball_subset_closedBall (hkm hx)
  have hDΩ : D ⊆ Ω := by
    intro y hy
    have hyp := (hclosed (hkm' hy)).2.1
    rwa [mem_preimage, hkR hy] at hyp
  have hcenter : G a ∈ D := mem_ball_self hρ
  have hkd : deriv k (G a) ≠ 0 := by
    have he : G ∘ k =ᶠ[𝓝 (G a)] id :=
      mem_of_superset (ball_mem_nhds _ hρ) fun y hy => hkR hy
    have hchain := ((hG.1.2 (k (G a)) (hB (hkm' hcenter))).hasDerivAt.comp _
      (hk.1.2 _ hcenter).hasDerivAt).congr_of_eventuallyEq he.symm
    intro hz
    simpa [hz] using hchain.deriv.symm
  have hA : HolomorphicOn D (G₀ ∘ k) :=
    ⟨isOpen_ball, fun z hz => (h₀.2 _ (hB (hkm' hz))).comp z (hk.1.2 z hz)⟩
  have hAd : deriv (G₀ ∘ k) (G a) ≠ 0 := by
    rw [deriv_comp _ (h₀.2 _ (hB (hkm' hcenter))) (hk.1.2 _ hcenter)]
    exact mul_ne_zero (planar_cover_deriv_ne_zero hcover (hB (hkm' hcenter))) hkd
  refine ⟨G a, ρ, G₀ ∘ k, hρ, hDΩ, ?_, hA,
    Eventually.of_forall (holomorphic_rescaled c r i), ?_⟩
  · by_contra! he
    have hev : (G₀ ∘ k) =ᶠ[𝓝 (G a)] fun _ => (G₀ ∘ k) (G a) :=
      mem_of_superset (ball_mem_nhds _ hρ) fun y hy => he y hy _ hcenter
    apply hAd
    exact ((hasDerivAt_const (G a) ((G₀ ∘ k) (G a))).congr_of_eventuallyEq hev).deriv
  · intro K hK hKD
    refine ⟨Eventually.of_forall fun _ => subset_univ _, ?_⟩
    have h₀B := (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mp hG₀ B hB
      (isCompact_closedBall _ _)
    have hc := (isCompact_closedBall a d).uniformContinuousOn_of_continuous
      (hcover.2.1.2.1.mono hB)
    apply (composed_uniform_limit h₀B (hk.2.2 hK hKD).2 hc (hkm'.mono_left hKD)
      (hkn.mono fun _ hn _ hx => ball_subset_closedBall (hn.2.2.1 (hKD hx)))).congr
    filter_upwards [hi, hkn] with n hn hn' z hz
    have he := congrFun (sourceImage_factor c r H n (i n) (hr n).ne' hn.le) (kn n z)
    change sourceImage c r H n 0 (kn n z) =
      rescaledIterate c r i n (sourceImage c r H n (i n) (kn n z)) at he
    simpa only [comp_apply, hn'.2.2.2 (hKD hz)] using he

/-- The source-image covering, conditional on field transport and continuation. -/
theorem source_image_cover_conditional (continuation : rescaledIterate_continuation_cover_type)
    (image_field : source_image_field_type) : source_image_cover_type := by
  intro c μ Γ U r m H w h
  have : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨χ, G₀, ω, hχ, hχu, hχ₀, hχ', hω, hL1, hregular, hG₀, hG₀w, _, _, hp, hsc⟩ :=
    image_field c μ Γ U r m H w h
  have hist := h.1
  have hr := hist.2.2.1
  refine ⟨G₀, hG₀, hG₀w, hp, hsc, ?_⟩
  intro i G hi hiq hG hnc
  let R := regularLocus U r μ
  let Ω₀ := connectedComponentIn R w
  let Ω := connectedComponentIn R (G 0)
  change ∃ Q, HolomorphicConvergesOn (freeFilter U) (fun _ => univ) Ω
    (rescaledIterate c r i) Q ∧ PlaneHolomorphicCover Ω Ω₀ Q ∧
    (i =ᶠ[freeFilter U] (fun _ => 0) → Q = id) ∧ EqOn (Q ∘ G) G₀ unitDisk ∧
    PlaneHolomorphicCover unitDisk Ω G ∧
    ∀ T S, BiholomorphicPair unitDisk unitDisk T S →
      EqOn (G ∘ T) G unitDisk → EqOn (G₀ ∘ T) G₀ unitDisk
  have hD : IsOpen unitDisk := isOpen_ball
  have hzero : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hGhol := source_holomorphic_convergence hist hG
  have hGc := hGhol.1.2
  have hGcont : ContinuousOn G unitDisk :=
    fun z hz => (hGc z hz).continuousAt.continuousWithinAt
  have hR : G '' unitDisk ⊆ R := (hregular i G hiq ⟨hiq.mono fun _ hn => hn.le, by
    intro K hK hKD ε hε
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mp hG K hKD hK
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn z hz
    exact (chordal_finite_le_dist _ _).trans_lt (hn z hz)⟩ hnc).1
  have ha : G 0 ∈ R := hR (mem_image_of_mem _ hzero)
  have hm : MapsTo G unitDisk Ω := fun z hz =>
    (isPreconnected_ball.image G hGcont).subset_connectedComponentIn
      (mem_image_of_mem _ hzero) hR (mem_image_of_mem _ hz)
  have hΩ : IsOpen Ω := (isOpen_regularLocus U r μ).connectedComponentIn
  obtain ⟨a, ρ, A, hρ, hsub, hAnc, hAconv⟩ :=
    factor_limit_on_disk hGhol hG₀ hp hΩ hm hr.1 hiq hnc
  obtain ⟨b, Q, hb, _, hQ, hq⟩ := continuation c μ Γ U r (G 0) i a ρ A
    hist.1 hist.2.1 hr ha hi hρ hsub hAnc hAconv
  have hcompose : EqOn (Q ∘ G) G₀ unitDisk := by
    intro z hz
    have hzconv := hG.tendsto_at hz
    obtain ⟨s, hs, hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds (hm hz))
    have hlim := (hQ.2.2 (isCompact_closedBall (G z) s) hK).2.tendsto_comp
      (hQ.1.2 _ (hm hz)).continuousAt.continuousWithinAt
      (tendsto_nhdsWithin_iff.mpr ⟨hzconv, hzconv.eventually (closedBall_mem_nhds _ hs)⟩)
    have he : (fun n => rescaledIterate c r i n (sourceImage c r H n (i n) z))
        =ᶠ[freeFilter U] (fun n => sourceImage c r H n 0 z) := by
      filter_upwards [hiq] with n hn
      exact (congrFun (sourceImage_factor c r H n (i n) (hr.1 n).ne' hn.le) z).symm
    exact tendsto_nhds_unique (hlim.congr' he) (hG₀.tendsto_at hz)
  have hq₀ : PlaneHolomorphicCover Ω Ω₀ Q := by
    obtain ⟨hqm, _, _⟩ := hq.2.2.1
    have hw := hqm (hm hzero)
    change Q (G 0) ∈ connectedComponentIn R b at hw
    rw [show Q (G 0) = w from (hcompose hzero).trans hG₀w] at hw
    change PlaneHolomorphicCover Ω (connectedComponentIn R b) Q at hq
    rw [connectedComponentIn_eq hw] at hq
    exact hq
  obtain ⟨hqm, _, hqc⟩ := hq₀.2.2.1
  obtain ⟨hpm, _, hpc⟩ := hp.2.2.1
  let g := hm.restrict G unitDisk Ω
  let q := hqm.restrict Q Ω Ω₀
  have hcomm : q ∘ g = hpm.restrict G₀ unitDisk Ω₀ :=
    funext fun x => Subtype.ext (hcompose x.2)
  have hgc : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.mp hGcont).subtype_mk _
  let : PathConnectedSpace Ω := isPathConnected_iff_pathConnectedSpace.mp
    (hΩ.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr ha))
  have hΩbasis := openEmbedding_basis hΩ.isOpenEmbedding_subtypeVal (chart_basis Cover.plane_atlas)
  obtain ⟨hsurj, hcov⟩ := cover_factor hΩbasis hgc hqc (hcomm.symm ▸ hpc) ⟨0, hzero⟩
  have hGcov : PlaneHolomorphicCover unitDisk Ω G := by
    refine Cover.plane_cover_of_noncritical hΩ ⟨hGhol.1, ?_⟩ hm hsurj hcov
    intro z hz hd
    have he : Q ∘ G =ᶠ[𝓝 z] G₀ := mem_of_superset (hD.mem_nhds hz) fun x hx => hcompose hx
    have hchain := HasDerivAt.congr_of_eventuallyEq
      ((hQ.1.2 _ (hm hz)).hasDerivAt.comp z (hGc z hz).hasDerivAt) he.symm
    exact planar_cover_deriv_ne_zero hp hz (by simpa [hd] using hchain.deriv)
  have hdeck : ∀ T S, BiholomorphicPair unitDisk unitDisk T S →
      EqOn (G ∘ T) G unitDisk → EqOn (G₀ ∘ T) G₀ unitDisk := by
    intro T S hTS he z hz
    exact ((hcompose (hTS.2.2.1 hz)).symm.trans (congrArg Q (he hz))).trans (hcompose hz)
  by_cases hi₀ : i =ᶠ[freeFilter U] (fun _ => 0)
  · have hFid : rescaledIterate c r i =ᶠ[freeFilter U] fun _ => id := by
      filter_upwards [hi₀] with n hn
      calc
        rescaledIterate c r i n = rescaledIterate c r (fun _ => 0) n := by
          funext z
          simp only [rescaledIterate, show i n = 0 from hn]
        _ = id := rescaledIterate_zero_time c r n (hr.1 n).ne'
    have hQid : EqOn Q id Ω := by
      intro z hz
      have hu := (hQ.2.2 (isCompact_singleton (x := z)) (singleton_subset_iff.mpr hz)).2
      have ht := (hu.tendsto_at (mem_singleton z)).congr'
        (hFid.mono fun n hn => congrFun hn z)
      exact tendsto_nhds_unique ht tendsto_const_nhds
    have hid : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) Ω
        (rescaledIterate c r i) id :=
      ⟨⟨hΩ, fun _ _ => differentiableAt_id⟩, hQ.2.1, fun {_} hK hKΩ =>
        ⟨Eventually.of_forall fun _ => subset_univ _, (hQ.2.2 hK hKΩ).2.congr_right
          (hQid.mono hKΩ)⟩⟩
    have hqm' : MapsTo id Ω Ω₀ := fun z hz => hQid hz ▸ hqm hz
    have heq : hqm'.restrict id Ω Ω₀ = q := funext fun z => Subtype.ext (hQid z.2).symm
    obtain ⟨_, hqs, _⟩ := hq₀.2.2.1
    have hidcover : PlaneHolomorphicCover Ω Ω₀ id :=
      Cover.plane_cover_of_noncritical hp.1
        ⟨hid.1, fun _ _ => by simp⟩ hqm' (heq.symm ▸ hqs) (heq.symm ▸ hqc)
    refine ⟨id, hid, hidcover, fun _ => rfl, ?_, hGcov, hdeck⟩
    intro z hz
    exact ((hQid (hm hz)).symm.trans (hcompose hz))
  · exact ⟨Q, hQ, hq₀, fun hz => (hi₀ hz).elim, hcompose, hGcov, hdeck⟩

end YeChenExp

theorem _root_.«YeChenExp».«source_image_cover» : _root_.«Specs».«YeChenExp».«MImageCover».«source_image_cover_type» :=
  @_root_.«YeChenExp».«source_image_cover_conditional» (@_root_.«YeChenExp».«rescaledIterate_continuation_cover») (@_root_.«YeChenExp».«source_image_field»)
