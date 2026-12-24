import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.KernelSeries
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Lift
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Data.Finset.Preimage
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

open Set Filter Metric Function D12Complex InnerProductSpace
open scoped Topology BigOperators

noncomputable section

namespace YeChenII.KernelSeries

abbrev PoleFiber := KernelSeriesSpec.PoleFiber
abbrev IsLogPoleMajorant := KernelSeriesSpec.IsLogPoleMajorant

open private coordinate_open coordinate_exists coordinate_inverse_continuous
  from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic
open private harmonic_on_of_local harmonicAt_of_mem harmonic_continuousOn chart_mem restrict_pole
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic

private theorem disk_open : IsOpen unitDisk := isOpen_ball

private theorem cover_maps {U : Set S} {p : ℂ → S}
    (hp : IsPlaneSphereHolomorphicCover unitDisk U p) : MapsTo p unitDisk U := by
  obtain ⟨hm, _, _⟩ := hp.2.2.1
  exact hm

private theorem offFiber_open {U : Set S} {p : ℂ → S} {x : S}
    (hp : IsPlaneSphereHolomorphicCover unitDisk U p) :
    IsOpen (unitDisk \ p ⁻¹' {x}) :=
  ContinuousOn.isOpen_inter_preimage
    (fun z hz => (hp.1.2 z hz).1.continuousWithinAt) disk_open
    isClosed_singleton.isOpen_compl

private theorem cover_coordinate_pair {U : Set S} {p : ℂ → S}
    (hp : IsPlaneSphereHolomorphicCover unitDisk U p)
    {a : ℂ} (ha : a ∈ unitDisk) (c : SphereCoordinate)
    (hc : p a ∈ (sphereCoordinate c).source) :
    ∃ (W : Set ℂ) (Z : Set S) (g : S → ℂ),
      a ∈ W ∧ W ⊆ unitDisk ∧ p a ∈ Z ∧ Z ⊆ U ∧
      MapsTo p W (Z ∩ (sphereCoordinate c).source) ∧ RightInvOn g p Z ∧
      BiholomorphicPair W (sphereChartRegion c Z)
        (sphereCoordinate c ∘ p) (g ∘ (sphereCoordinate c).symm) := by
  obtain ⟨W, Z, g, hW, hZ, haW, haZ, hWD, hZU, hpZ, hgW, hgp, hpg, hg⟩ :=
    hp.2.2.2 a ha
  let e := sphereCoordinate c
  let V := W ∩ p ⁻¹' e.source
  have hV : IsOpen V := ContinuousOn.isOpen_inter_preimage
    (fun z hz => (hp.1.2 z (hWD hz)).1.continuousWithinAt) hW (coordinate_open c)
  have hF : HolomorphicOn V (e ∘ p) := by
    refine ⟨hV, fun z hz => ?_⟩
    have h := ((Germs.holomorphic_iff (M := .plane) (N := .sphere) unitDisk p).mp hp.1).2
      z (hWD hz.1)
    exact (h.2 () c (by trivial) hz.2).differentiableAt
  have hG : HolomorphicOn (sphereChartRegion c Z) (g ∘ e.symm) := by
    refine ⟨Harmonic.chartRegionOpen Z hZ c, fun w hw => ?_⟩
    have h := ((Germs.holomorphic_iff (M := .sphere) (N := .plane) Z g).mp hg).2
      (e.symm w) hw.2
    have hd := (h.2 c () (e.map_target hw.1) (by trivial)).differentiableAt
    change DifferentiableAt ℂ (g ∘ e.symm) (e (e.symm w)) at hd
    rwa [e.right_inv hw.1] at hd
  refine ⟨V, Z, g, ⟨haW, hc⟩, fun _ hz => hWD hz.1, haZ, hZU,
    fun _ hz => ⟨hpZ hz.1, hz.2⟩, hpg, ⟨hF, hG, ?_, ?_, ?_, ?_⟩⟩
  · exact fun _ hz => chart_mem (hpZ hz.1) hz.2
  · intro w hw
    change g (e.symm w) ∈ W ∩ p ⁻¹' e.source
    refine ⟨hgW hw.2, ?_⟩
    change p (g (e.symm w)) ∈ e.source
    rw [hpg hw.2]
    exact e.map_target hw.1
  · intro z hz
    exact (congrArg g (e.left_inv hz.2)).trans (hgp hz.1)
  · intro w hw
    exact (congrArg e (hpg hw.2)).trans (e.right_inv hw.1)

private theorem isolated_lift {U : Set S} {p : ℂ → S} {x a : _}
    (hp : IsPlaneSphereHolomorphicCover unitDisk U p)
    (ha : a ∈ unitDisk) (hax : p a = x) :
    ∃ r : ℝ, 0 < r ∧ ball a r ⊆ unitDisk ∧ ball a r \ {a} ⊆ unitDisk \ p ⁻¹' {x} := by
  obtain ⟨W, Z, g, hW, _, haW, _, hWD, _, _, _, hgp, _, _⟩ := hp.2.2.2 a ha
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hW a haW
  refine ⟨r, hr, hsub.trans hWD, fun z hz => ⟨hWD (hsub hz.1), ?_⟩⟩
  intro hzx
  apply hz.2
  calc
    z = g (p z) := (hgp (hsub hz.1)).symm
    _ = g (p a) := congrArg g ((show p z = x from hzx).trans hax.symm)
    _ = a := hgp haW

private theorem lift_harmonic {U : Set S} {p : ℂ → S} {u : S → ℝ} {x : S}
    (hp : IsPlaneSphereHolomorphicCover unitDisk U p)
    (hu : SphereHarmonicOn (U \ {x}) u) :
    HarmonicOn (unitDisk \ p ⁻¹' {x}) (u ∘ p) := by
  apply harmonic_on_of_local (offFiber_open hp)
  intro a ha
  obtain ⟨c, hc⟩ := coordinate_exists (p a)
  obtain ⟨W, Z, g, haW, _, _, _, hpW, _, hpair⟩ := cover_coordinate_pair hp ha.1 c hc
  let V := W ∩ (unitDisk \ p ⁻¹' {x})
  have hV := hpair.1.1.inter (offFiber_open (x := x) hp)
  refine ⟨V, ⟨haW, ha⟩, HarmonicRemovable.harmonicOn_congr
      (Harmonic.harmonicPullback _ V _ (sphereCoordinate c ∘ p) (hu.2 c)
        ⟨hV, fun z hz => hpair.1.2 z hz.1⟩ ?_) ?_⟩
  · intro z hz
    exact chart_mem ⟨cover_maps hp hz.2.1, hz.2.2⟩ (hpW hz.1).2
  · intro z hz
    exact congrArg u ((sphereCoordinate c).left_inv (hpW hz.1).2)

private theorem lift_pole {U : Set S} {p : ℂ → S} {u : S → ℝ} {x a : _}
    (hp : IsPlaneSphereHolomorphicCover unitDisk U p)
    (hu : HasSphereLogPole U x u) (ha : a ∈ unitDisk) (hax : p a = x) :
    HasNormalizedLogPole unitDisk a (u ∘ p) := by
  obtain ⟨c, hc, hpole⟩ := hu
  obtain ⟨W, Z, g, haW, hWD, haZ, _, hpW, _, hpair⟩ :=
    cover_coordinate_pair hp ha c (hax.symm ▸ hc)
  have haC : sphereCoordinate c x ∈ sphereChartRegion c Z := chart_mem (hax ▸ haZ) hc
  have hpoleZ := restrict_pole hpole hpair.2.1.1 haC
  rw [← hax] at hpoleZ
  obtain ⟨V, q, haV, hVW, hq, hn, hf⟩ := biholomorphic_local_factor hpair haW
  obtain ⟨r, hr, hsub, H, hH, heq⟩ :=
    GreenConformal.normalized_pole_pullback_of_factorization hpair haW haV hVW hq hn hf hpoleZ
  refine ⟨r, hr, hsub.trans hWD, H, hH, ?_⟩
  intro z hz
  simpa only [Function.comp_apply, (sphereCoordinate c).left_inv (hpW (hsub hz.1)).2]
    using heq hz

private theorem harmonic_finset_sum {ι : Type*} {V : Set ℂ} {f : ι → ℂ → ℝ}
    (hV : IsOpen V) (s : Finset ι) (hf : ∀ i ∈ s, HarmonicOn V (f i)) :
    HarmonicOn V (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hV).mpr
      (fun _ _ => by simp)
  | insert i s hi ih =>
    apply (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hV).mpr
    intro z hz
    simp only [Finset.sum_insert hi]
    exact (harmonicAt_of_mem (hf i (Finset.mem_insert_self _ _)) hz).add
      (harmonicAt_of_mem (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))) hz)

private theorem diskSum_boundary {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (ha : ∀ i ∈ s, a i ∈ unitDisk) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, r < 1 ∧ ∀ z ∈ unitDisk, r < ‖z‖ → (∑ i ∈ s, diskGreen (a i) z) < ε := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty => exact ⟨0, zero_lt_one, fun _ _ _ => by simpa using hε⟩
  | insert i s hi ih =>
    have hhalf : 0 < ε / 2 := by positivity
    obtain ⟨r, _, hr, hri⟩ := Harmonic.diskGreenBoundary _ (ha i (Finset.mem_insert_self _ _))
      _ hhalf
    obtain ⟨t, ht, hts⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)) hhalf
    refine ⟨max r t, max_lt hr ht, fun z hz hz' => ?_⟩
    rw [Finset.sum_insert hi]
    have h₁ := hri z hz ((le_max_left _ _).trans_lt hz')
    have h₂ := hts z hz ((le_max_right _ _).trans_lt hz')
    linarith [le_abs_self (diskGreen (a i) z)]

/-- Near a selected pole both logarithms cancel in the difference. -/
private theorem regular_at_selected {U : Set S} {p : ℂ → S} {x : S} {u : S → ℝ}
    (hp : IsPlaneSphereHolomorphicCover unitDisk U p) (hu : HasSphereLogPole U x u)
    (s : Finset (PoleFiber p x)) (a : PoleFiber p x) (ha : a ∈ s) :
    ∃ r : ℝ, 0 < r ∧ ball a.val r ⊆ unitDisk ∧
      ball a.val r \ {a.val} ⊆ unitDisk \ p ⁻¹' {x} ∧
      ∃ H : ℂ → ℝ, HarmonicOn (ball a.val r) H ∧
        EqOn H (fun z => (∑ b ∈ s, diskGreen b.val z) - u (p z))
          (ball a.val r \ {a.val}) := by
  classical
  obtain ⟨r, hr, hD, hV⟩ := isolated_lift hp a.property.1 a.property.2
  obtain ⟨t, ht, _, J, hJ, hJe⟩ := lift_pole hp hu a.property.1 a.property.2
  obtain ⟨w, hw, _, L, hL, hLe⟩ := Harmonic.diskGreenPole a.val a.property.1
  let δ := min r (min t w)
  have hδ : 0 < δ := lt_min hr (lt_min ht hw)
  have hδr : ball a.val δ ⊆ ball a.val r := ball_subset_ball (min_le_left _ _)
  have hδt : ball a.val δ ⊆ ball a.val t :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hδw : ball a.val δ ⊆ ball a.val w :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hsum := harmonic_finset_sum (f := fun b : PoleFiber p x => diskGreen b.val)
    (V := ball a.val δ) isOpen_ball (s.erase a) (fun b hb =>
      HarmonicRemovable.harmonicOn_mono (Harmonic.diskGreenHarmonic _ b.property.1)
        isOpen_ball (fun z hz => ⟨hD (hδr hz), fun hzb => by
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          have hza : z ≠ a.val := fun hza => hba (Subtype.ext (hzb.symm.trans hza))
          exact (hV ⟨hδr hz, hza⟩).2 (hzb.symm ▸ b.property.2)⟩))
  let H := fun z => L z + (∑ b ∈ s.erase a, diskGreen b.val z) - J z
  have hH : HarmonicOn (ball a.val δ) H := by
    apply (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ isOpen_ball).mpr
    intro z hz
    exact ((harmonicAt_of_mem hL (hδw hz)).add (harmonicAt_of_mem hsum hz)).sub
      (harmonicAt_of_mem hJ (hδt hz))
  refine ⟨δ, hδ, hδr.trans hD, fun z hz => hV ⟨hδr hz.1, hz.2⟩, H, hH, ?_⟩
  intro z hz
  dsimp [H]
  rw [hLe ⟨hδw hz.1, hz.2⟩, hJe ⟨hδt hz.1, hz.2⟩]
  rw [← Finset.sum_erase_add s (fun b => diskGreen b.val z) ha]
  simp only [Function.comp_apply]
  ring

private theorem log_norm_tendsto (a : ℂ) :
    Tendsto (fun z => Real.log ‖z - a‖) (𝓝[≠] a) atBot := by
  refine Real.tendsto_log_nhdsNE_zero.comp ?_
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Continuous fun z : ℂ => ‖z - a‖ := continuous_id.sub continuous_const |>.norm
    simpa using h.continuousAt (x := a) |>.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)

theorem finiteSum_le_majorant : KernelSeriesSpec.finiteSum_le_majorant := by
  classical
  intro U x p u hx hp hu s v hv hvx
  let V := unitDisk \ p ⁻¹' {x}
  let P := {z : ℂ | ∃ a ∈ s, (a : PoleFiber p x).val = z}
  let O := V ∪ P
  let f : ℂ → ℝ := fun z => (∑ b ∈ s, diskGreen b.val z) - u (p z)
  have hP : P ⊆ unitDisk := by
    rintro z ⟨a, _, rfl⟩
    exact a.property.1
  have hO : O ⊆ unitDisk := union_subset sdiff_subset hP
  have hlift := lift_harmonic hp hu.1
  have hf : HarmonicOn V f :=
    HarmonicRemovable.harmonicOn_sub (harmonic_finset_sum hlift.1 s (fun a _ =>
      HarmonicRemovable.harmonicOn_mono (Harmonic.diskGreenHarmonic _ a.property.1)
        hlift.1 (fun z hz => ⟨hz.1, fun he => hz.2 (he.symm ▸ a.property.2)⟩))) hlift
  choose r hr hrD hrV H hH hHe using
    fun (a : PoleFiber p x) (ha : a ∈ s) => regular_at_selected hp hu.2.1 s a ha
  let F : ℂ → ℝ := fun z =>
    if hz : z ∈ P then H (Classical.choose hz) (Classical.choose_spec hz).1 z else f z
  have hFV : EqOn F f V := by
    intro z hz
    have hzP : z ∉ P := by
      rintro ⟨a, _, rfl⟩
      exact hz.2 a.property.2
    exact dite_eq_right hzP
  have hball (a : PoleFiber p x) (ha : a ∈ s) : ball a.val (r a ha) ⊆ O := by
    intro z hz
    by_cases he : z = a.val
    · exact Or.inr ⟨a, ha, he.symm⟩
    · exact Or.inl (hrV a ha ⟨hz, he⟩)
  have hOo : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z (hz | ⟨a, ha, rfl⟩)
    · exact mem_of_superset (hf.1.mem_nhds hz) subset_union_left
    · exact mem_of_superset (ball_mem_nhds _ (hr a ha)) (hball a ha)
  have hF : HarmonicOn O F := by
    apply harmonic_on_of_local hOo
    rintro z (hz | ⟨a, ha, rfl⟩)
    · exact ⟨V, hz, HarmonicRemovable.harmonicOn_congr hf hFV.symm⟩
    refine ⟨ball a.val (r a ha), mem_ball_self (hr a ha),
      HarmonicRemovable.harmonicOn_congr (hH a ha) ?_⟩
    intro z hz
    by_cases he : z = a.val
    · subst z
      have hzP : a.val ∈ P := ⟨a, ha, rfl⟩
      have heq : Classical.choose hzP = a := Subtype.ext (Classical.choose_spec hzP).2
      simp only [F, dite_eq_left hzP, heq]
    · exact (hHe a ha ⟨hz, he⟩).trans (hFV (hrV a ha ⟨hz, he⟩)).symm
  have hlim : BoundaryLimsupLE O F 0 := by
    intro ξ hξ ε hε
    have hξO : ξ ∉ O := fun hm => hξ.2 (by rwa [hOo.interior_eq])
    have hB : ∀ᶠ z in 𝓝[O] ξ, F z ≤ ε := by
      by_cases hξD : ξ ∈ unitDisk
      · have hξx : p ξ = x := by
          by_contra hn
          exact hξO (Or.inl ⟨hξD, hn⟩)
        obtain ⟨r₁, hr₁, hDr₁, hvr⟩ := isolated_lift hp hξD hξx
        obtain ⟨r₂, hr₂, _, J, hJ, hJe⟩ := lift_pole hp hu.2.1 hξD hξx
        let R := min r₁ r₂
        have hR : 0 < R := lt_min hr₁ hr₂
        have hR₁ : ball ξ R ⊆ ball ξ r₁ := ball_subset_ball (min_le_left _ _)
        have hR₂ : ball ξ R ⊆ ball ξ r₂ := ball_subset_ball (min_le_right _ _)
        have hs := harmonic_finset_sum (f := fun a : PoleFiber p x => diskGreen a.val)
          (V := ball ξ R) isOpen_ball s (fun a ha =>
            HarmonicRemovable.harmonicOn_mono (Harmonic.diskGreenHarmonic _ a.property.1)
              isOpen_ball (fun z hz => ⟨hDr₁ (hR₁ hz), fun he => by
                have hza : z ≠ ξ := by
                  intro hzξ
                  exact hξO (Or.inr ⟨a, ha, he.symm.trans hzξ⟩)
                exact (hvr ⟨hR₁ hz, hza⟩).2 (he.symm ▸ a.property.2)⟩))
        let A := fun z => (∑ b ∈ s, diskGreen b.val z) - J z
        have hA : ContinuousAt A ξ :=
          (harmonicAt_of_mem hs (mem_ball_self hR)).1.continuousAt.sub
            (harmonicAt_of_mem hJ (mem_ball_self hr₂)).1.continuousAt
        have hN : 𝓝[O] ξ ≤ 𝓝[≠] ξ := nhdsWithin_mono _ (fun _ hz hn => hξO (hn ▸ hz))
        have hA' : ∀ᶠ z in 𝓝[O] ξ, A z < A ξ + 1 :=
          nhdsWithin_le_nhds (hA (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one)))
        have hlog : ∀ᶠ z in 𝓝[O] ξ, Real.log ‖z - ξ‖ ≤ ε - (A ξ + 1) :=
          (tendsto_atBot.mp (log_norm_tendsto ξ) _).filter_mono hN
        have hzN : ∀ᶠ z in 𝓝[O] ξ, z ∈ ball ξ R ∧ z ≠ ξ := by
          filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds _ hR),
            hN self_mem_nhdsWithin] with z hz hne
          exact ⟨hz, hne⟩
        filter_upwards [hA', hlog, hzN] with z hzA hzL hz
        rw [hFV (hvr ⟨hR₁ hz.1, hz.2⟩)]
        have hJz := hJe ⟨hR₂ hz.1, hz.2⟩
        change J z = u (p z) + Real.log ‖z - ξ‖ at hJz
        dsimp [A, f] at hzA ⊢
        linarith
      · have hξC : ξ ∈ closure unitDisk := closure_mono hO hξ.1
        have hξle : ‖ξ‖ ≤ 1 := by
          have h := closure_minimal (ball_subset_closedBall : unitDisk ⊆ closedBall 0 1)
            isClosed_closedBall hξC
          simpa only [mem_closedBall, dist_zero_right] using h
        have hξn : ‖ξ‖ = 1 :=
          le_antisymm hξle (le_of_not_gt (fun h => hξD (by
            simpa only [unitDisk, DiskSpec.unitDisk, DiskSpec.disk, mem_ball, dist_zero_right] using h)))
        obtain ⟨t, ht, hbound⟩ := diskSum_boundary s (fun a => a.val)
          (fun a _ => a.property.1) hε
        have hPclosed : IsClosed P := by
          have he : P = Subtype.val '' (↑s : Set (PoleFiber p x)) := rfl
          rw [he]
          exact (s.finite_toSet.image _).isClosed
        have havoid : ∀ᶠ z in 𝓝[O] ξ, z ∉ P :=
          nhdsWithin_le_nhds (hPclosed.isOpen_compl.mem_nhds (fun h => hξD (hP h)))
        have hnorm : ∀ᶠ z in 𝓝[O] ξ, t < ‖z‖ :=
          nhdsWithin_le_nhds (continuous_norm.continuousAt (Ioi_mem_nhds (hξn ▸ ht)))
        filter_upwards [self_mem_nhdsWithin, havoid, hnorm] with z hz hzp hzn
        have hzV := hz.resolve_right hzp
        rw [hFV hzV]
        have h := hbound z hzV.1 hzn
        have hu' := hu.2.2 (p z) ⟨cover_maps hp hzV.1, hzV.2⟩
        dsimp [f]
        linarith
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp (show
        {z | F z ≤ ε} ∈ 𝓝[O] ξ from hB)
    exact ⟨δ, hδ, fun z hz hd => by
      rw [zero_add]
      exact hsub ⟨hd, hz⟩⟩

  have hb : Bornology.IsBounded O := (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset hO
  have hle := BoundaryMaximum.harmonic_boundary_maximum O F 0 hb hF hlim v
    (Or.inl ⟨hv, hvx⟩)
  rw [hFV ⟨hv, hvx⟩] at hle
  exact sub_nonpos.mp hle


private theorem countable_poleFiber {U : Set S} {p : ℂ → S} {x : S}
    (hp : IsPlaneSphereHolomorphicCover unitDisk U p) : Countable (PoleFiber p x) := by
  let E : Set ℂ := {a | a ∈ unitDisk ∧ p a = x}
  let : DiscreteTopology E := discreteTopology_of_noAccPts fun a ha => by
    obtain ⟨r, hr, _, hsub⟩ := isolated_lift hp ha.1 ha.2
    intro hacc
    have hbot : ∀ᶠ z in 𝓝[≠] a ⊓ 𝓟 E, False := by
      have hl : 𝓝[≠] a ⊓ 𝓟 E ≤ 𝓝[≠] a := inf_le_left
      have hr' : 𝓝[≠] a ⊓ 𝓟 E ≤ 𝓟 E := inf_le_right
      filter_upwards [hl (nhdsWithin_le_nhds (ball_mem_nhds _ hr)),
        hl self_mem_nhdsWithin, hr' (mem_principal_self E)] with z hz hn hE
      exact (hsub ⟨hz, hn⟩).2 hE.2
    exact hacc.ne (eventually_false_iff_eq_bot.mp hbot)
  change Countable E
  exact countable_of_Lindelof_of_discrete

/-- Harnack convergence for the net of finite subsums of a countable family. -/
private theorem harmonic_tsum_of_nonneg {ι : Type*} [Countable ι]
    {W : Set ℂ} {f : ι → ℂ → ℝ} (hW : D12Complex.IsDomain W)
    (hf : ∀ i, HarmonicOn W (f i)) (hn : ∀ i z, z ∈ W → 0 ≤ f i z)
    {a : ℂ} (ha : a ∈ W) (hb : BddAbove (range (fun s : Finset ι => ∑ i ∈ s, f i a))) :
    (∀ z ∈ W, Summable (fun i => f i z)) ∧
    HarmonicOn W (fun z => ∑' i, f i z) ∧
    ∀ K : Set ℂ, IsCompact K → K ⊆ W →
      TendstoUniformlyOn (fun s : Finset ι => fun z => ∑ i ∈ s, f i z)
        (fun z => ∑' i, f i z) atTop K := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat ι
  let s := fun n => (Finset.range n).preimage e he.injOn
  have hs : Monotone s := fun m n h i hi =>
    Finset.mem_preimage.mpr (Finset.range_mono h (Finset.mem_preimage.mp hi))
  have hst := hs.tendsto_atTop_finset (fun i => ⟨e i + 1,
    Finset.mem_preimage.mpr (Finset.mem_range.mpr (Nat.lt_succ_self _))⟩)
  let F := fun (t : Finset ι) z => ∑ i ∈ t, f i z
  have hFn (z : ℂ) (hz : z ∈ W) : Monotone (fun t => F t z) :=
    Finset.sum_mono_set_of_nonneg (fun i => hn i z hz)
  have hseq : BddAbove (range (fun n => F (s n) a)) :=
    hb.mono (range_comp_subset_range s (fun t : Finset ι => F t a))
  obtain ⟨g, hg, hconv⟩ := (HarnackConvergence.bounded_iff_finite_limit W
    (fun n => F (s n)) hW
    (fun n => harmonic_finset_sum hW.2.1 _ (fun i _ => hf i))
    (fun z hz => (hFn z hz).comp hs) a ha).mp
    hseq
  have hpoint (z : ℂ) (hz : z ∈ W) :
      Tendsto (fun n => F (s n) z) atTop (𝓝 (g z)) :=
    (hconv {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at (mem_singleton _)
  have hbound (z : ℂ) (hz : z ∈ W) (t : Finset ι) : F t z ≤ g z := by
    apply ge_of_tendsto (hpoint z hz)
    exact (hst.eventually (eventually_ge_atTop t)).mono (fun _ hn => hFn z hz hn)
  have hsum (z : ℂ) (hz : z ∈ W) : Summable (fun i => f i z) :=
    summable_of_sum_le (fun i => hn i z hz) (hbound z hz)
  have heq : EqOn g (fun z => ∑' i, f i z) W := by
    intro z hz
    exact tendsto_nhds_unique (hpoint z hz) ((hsum z hz).hasSum.comp hst)
  refine ⟨hsum, HarmonicRemovable.harmonicOn_congr hg heq, fun K hK hKW => ?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp
    (hconv K hK hKW) ε hε).exists
  filter_upwards [eventually_ge_atTop (s n)] with t ht z hz
  have heqz : g z = ∑' i, f i z := heq (hKW hz)
  change dist (∑' i, f i z) (F t z) < ε
  rw [← heqz, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hbound z (hKW hz) t))]
  have hh := hn z hz
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hbound z (hKW hz) (s n)))] at hh
  exact (sub_le_sub_left (hFn z (hKW hz) ht) _).trans_lt hh

theorem kernel_convergence : KernelSeriesSpec.kernel_convergence := by
  classical
  intro U x p u hx hp hu
  let : Countable (PoleFiber p x) := countable_poleFiber hp
  let V := unitDisk \ p ⁻¹' {x}
  let G := fun v => ∑' a : PoleFiber p x, diskGreen a.val v
  have hV : IsOpen V := offFiber_open hp
  have hlocal (z : ℂ) (hz : z ∈ V) :
      ∃ r : ℝ, 0 < r ∧ ball z r ⊆ V ∧
        (∀ v ∈ ball z r, Summable (fun a : PoleFiber p x => diskGreen a.val v)) ∧
        HarmonicOn (ball z r) G ∧
        ∀ K : Set ℂ, IsCompact K → K ⊆ ball z r →
          TendstoUniformlyOn
            (fun s : Finset (PoleFiber p x) => fun v => ∑ a ∈ s, diskGreen a.val v)
            G atTop K := by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hV z hz
    have ha (a : PoleFiber p x) :
        ball z r ⊆ unitDisk \ {a.val} := fun v hv =>
      ⟨(hsub hv).1, fun he => (hsub hv).2 (he.symm ▸ a.property.2)⟩
    exact ⟨r, hr, hsub, harmonic_tsum_of_nonneg
      ⟨⟨z, mem_ball_self hr⟩, isOpen_ball, (convex_ball z r).isPreconnected⟩
      (fun a => HarmonicRemovable.harmonicOn_mono
        (Harmonic.diskGreenHarmonic _ a.property.1) isOpen_ball (ha a))
      (fun a v hv => (Harmonic.diskGreenPositive _ a.property.1 v (ha a hv)).le)
      (mem_ball_self hr) ⟨u (p z), forall_mem_range.mpr (fun s =>
        finiteSum_le_majorant hx hp hu s z hz.1 hz.2)⟩⟩
  have hsum (z : ℂ) (hz : z ∈ V) : Summable (fun a : PoleFiber p x => diskGreen a.val z) := by
    obtain ⟨r, hr, _, hs, _, _⟩ := hlocal z hz
    exact hs z (mem_ball_self hr)
  have hh : HarmonicOn V G := harmonic_on_of_local hV fun z hz => by
    obtain ⟨r, hr, _, _, h, _⟩ := hlocal z hz
    exact ⟨_, mem_ball_self hr, h⟩
  have huni : TendstoLocallyUniformlyOn
      (fun s : Finset (PoleFiber p x) => fun v => ∑ a ∈ s, diskGreen a.val v) G atTop V := by
    apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε hε z hz
    obtain ⟨r, hr, _, _, _, hconv⟩ := hlocal z hz
    have hhalf : 0 < r / 2 := by positivity
    have hsub : closedBall z (r / 2) ⊆ ball z r :=
      closedBall_subset_ball (by linarith)
    exact ⟨closedBall z (r / 2), nhdsWithin_le_nhds (closedBall_mem_nhds _ hhalf),
      Metric.tendstoUniformlyOn_iff.mp
        (hconv _ (isCompact_closedBall _ _) hsub) ε hε⟩
  refine ⟨hsum, hh, fun K hK hKV =>
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (huni.mono hKV), ?_⟩
  intro a
  obtain ⟨r, hr, hD, hsub⟩ := isolated_lift hp a.property.1 a.property.2
  let B := ball a.val r
  obtain ⟨b, hb, hba⟩ : (B \ {a.val}).Nonempty := by
    have ht : 0 < r / 2 := by positivity
    refine ⟨a.val + (r / 2 : ℝ), ?_, ?_⟩
    · change dist (a.val + (r / 2 : ℝ)) a.val < r
      rw [dist_eq_norm]
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      linarith
    · change a.val + (r / 2 : ℝ) ≠ a.val
      simp [hr.ne']
  let e : {i : PoleFiber p x // i ≠ a} ↪ PoleFiber p x := ⟨Subtype.val, Subtype.val_injective⟩
  have hB (i : {i : PoleFiber p x // i ≠ a}) : B ⊆ unitDisk \ {i.val.val} := by
    intro z hz
    refine ⟨hD hz, fun he => ?_⟩
    have hza : z ≠ a.val := fun hza => i.property (Subtype.ext (he.symm.trans hza))
    exact (hsub ⟨hz, hza⟩).2 (he.symm ▸ i.val.property.2)
  let T := fun z => ∑' i : {i : PoleFiber p x // i ≠ a}, diskGreen i.val.val z
  obtain ⟨_, hT, hconv⟩ := harmonic_tsum_of_nonneg
    (f := fun i : {i : PoleFiber p x // i ≠ a} => diskGreen i.val.val)
    ⟨⟨a.val, mem_ball_self hr⟩, isOpen_ball, (convex_ball a.val r).isPreconnected⟩
    (fun i => HarmonicRemovable.harmonicOn_mono
      (Harmonic.diskGreenHarmonic _ i.val.property.1) isOpen_ball (hB i))
    (fun i z hz => (Harmonic.diskGreenPositive _ i.val.property.1 z (hB i hz)).le)
    hb (by
      refine ⟨u (p b), forall_mem_range.mpr (fun s => ?_)⟩
      have h := finiteSum_le_majorant hx hp hu (s.map e) b (hD hb) (hsub ⟨hb, hba⟩).2
      rw [Finset.sum_map] at h
      exact h)
  refine ⟨r, hr, hD, hsub, T, hT, ?_, hconv⟩
  intro z hz
  have hs := hsum z (hsub hz)
  have heq := hs.sum_add_tsum_compl (s := ({a} : Finset (PoleFiber p x)))
  change T z = G z - diskGreen a.val z
  rw [Finset.sum_singleton] at heq
  let e' : {i : PoleFiber p x // i ≠ a} ≃
      ((↑({a} : Finset (PoleFiber p x)) : Set (PoleFiber p x))ᶜ : Set (PoleFiber p x)) :=
    Equiv.subtypeEquivRight (fun i => by simp)
  have he' := e'.tsum_eq (fun i => diskGreen i.val.val z)
  change T z = _ at he'
  rw [← he'] at heq
  change diskGreen a.val z + T z = G z at heq
  linarith


private theorem cover_has_preimage {U : Set S} {p : ℂ → S}
    (hp : IsPlaneSphereHolomorphicCover unitDisk U p) {y : S} (hy : y ∈ U) :
    ∃ v ∈ unitDisk, p v = y := by
  obtain ⟨hm, hs, _⟩ := hp.2.2.1
  obtain ⟨v, hv⟩ := hs ⟨y, hy⟩
  exact ⟨v, v.property, congrArg Subtype.val hv⟩

private theorem fiber_sum_invariant {U : Set S} {p : ℂ → S}
    (hp : IsPlaneSphereHolomorphicCover unitDisk U p) {x : S}
    {v w : ℂ} (hv : v ∈ unitDisk) (hw : w ∈ unitDisk)
    (hvx : p v ≠ x) (he : p v = p w) :
    (∑' a : PoleFiber p x, diskGreen a.val w) =
      ∑' a : PoleFiber p x, diskGreen a.val v := by
  obtain ⟨hm, hs, hcov⟩ := hp.2.2.1
  let q : unitDisk → U := fun a => ⟨p a, hm a.property⟩
  let : SimplyConnectedSpace unitDisk := Lift.unitDisk_simplyConnected
  let : LocallyPathConnectedSpace unitDisk := disk_open.locallyPathConnectedSpace
  obtain ⟨d, ⟨hdv, hdq⟩, _⟩ := Lift.deck_existsUnique (p := q) ⟨hs, hcov⟩
    ⟨v, hv⟩ ⟨w, hw⟩ (Subtype.ext he)
  have hdp (a : unitDisk) : p (d a).val = p a.val :=
    congrArg Subtype.val (congrFun hdq a)
  have hdp' (a : unitDisk) : p (d.symm a).val = p a.val := by
    simpa only [d.apply_symm_apply] using (hdp (d.symm a)).symm
  obtain ⟨f, g, hf, hg, hfe, hge⟩ :=
    Lift.holomorphic_deck (E := .plane) (B := .sphere) hp d hdp
  have hfD : MapsTo f unitDisk unitDisk := fun z hz =>
    (hfe ⟨z, hz⟩).symm ▸ (d ⟨z, hz⟩).property
  have hgD : MapsTo g unitDisk unitDisk := fun z hz =>
    (hge ⟨z, hz⟩).symm ▸ (d.symm ⟨z, hz⟩).property
  have hfg : IsBiholomorphism unitDisk unitDisk f := by
    refine ⟨g, hf, hg, hfD, hgD, ?_, ?_⟩
    · intro z hz
      rw [hfe ⟨z, hz⟩]
      exact (hge (d ⟨z, hz⟩)).trans (congrArg Subtype.val (d.symm_apply_apply _))
    · intro z hz
      rw [hge ⟨z, hz⟩]
      exact (hfe (d.symm ⟨z, hz⟩)).trans (congrArg Subtype.val (d.apply_symm_apply _))
  let e : PoleFiber p x ≃ PoleFiber p x :=
    { toFun := fun a => ⟨(d ⟨a.val, a.property.1⟩).val,
        (d ⟨a.val, a.property.1⟩).property,
        (hdp ⟨a.val, a.property.1⟩).trans a.property.2⟩
      invFun := fun a => ⟨(d.symm ⟨a.val, a.property.1⟩).val,
        (d.symm ⟨a.val, a.property.1⟩).property,
        (hdp' ⟨a.val, a.property.1⟩).trans a.property.2⟩
      left_inv := fun a => Subtype.ext (congrArg (fun z : unitDisk => z.val) (d.symm_apply_apply ⟨a.val, a.property.1⟩))
      right_inv := fun a => Subtype.ext (congrArg (fun z : unitDisk => z.val) (d.apply_symm_apply ⟨a.val, a.property.1⟩)) }
  have hfw : f v = w := (hfe ⟨v, hv⟩).trans (congrArg Subtype.val hdv)
  rw [← e.tsum_eq (fun a => diskGreen a.val w)]
  apply tsum_congr
  intro a
  change diskGreen (d ⟨a.val, a.property.1⟩).val w = _
  rw [← hfe ⟨a.val, a.property.1⟩, ← hfw]
  exact Harmonic.diskGreenInvariant f hfg a.val a.property.1 v
    ⟨hv, fun h => hvx (h.symm ▸ a.property.2)⟩

private theorem descended_harmonic {U : Set S} {p : ℂ → S} {x : S}
    (hp : IsPlaneSphereHolomorphicCover unitDisk U p)
    {G : ℂ → ℝ} {g : S → ℝ} (hG : HarmonicOn (unitDisk \ p ⁻¹' {x}) G)
    (he : EqOn (g ∘ p) G (unitDisk \ p ⁻¹' {x})) :
    SphereHarmonicOn (U \ {x}) g := by
  apply (Harmonic.sphereHarmonicLocal _ _ (hp.2.1.sdiff isClosed_singleton)).mpr
  intro y hy
  obtain ⟨v, hv, hvy⟩ := cover_has_preimage hp hy.1
  obtain ⟨c, hc⟩ := coordinate_exists y
  obtain ⟨W, Z, q, _, hWD, hvZ, hZU, _, hq, hpair⟩ :=
    cover_coordinate_pair hp hv c (hvy.symm ▸ hc)
  let V := sphereChartRegion c (Z \ {x})
  have hV : IsOpen V := by
    have heq : V = sphereChartRegion c Z ∩ (sphereCoordinate c).symm ⁻¹' ({x}ᶜ : Set S) := by
      ext z
      exact ⟨fun hz => ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩, fun hz => ⟨hz.1.1, hz.1.2, hz.2⟩⟩
    rw [heq]
    exact hpair.2.1.1.inter (isClosed_singleton.isOpen_compl.preimage
      (coordinate_inverse_continuous c))
  have hz : sphereCoordinate c y ∈ V := chart_mem ⟨hvy ▸ hvZ, hy.2⟩ hc
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hV _ hz
  have hsubC : ball (sphereCoordinate c y) r ⊆ sphereChartRegion c Z :=
    fun _ z => ⟨(hsub z).1, (hsub z).2.1⟩
  refine ⟨c, hc, r, hr, fun z hz => ⟨(hsub hz).1, hZU (hsub hz).2.1, (hsub hz).2.2⟩, ?_⟩
  have hmap : MapsTo (q ∘ (sphereCoordinate c).symm) (ball (sphereCoordinate c y) r)
      (unitDisk \ p ⁻¹' {x}) := by
    intro z hz
    refine ⟨hWD (hpair.2.2.2.1 (hsubC hz)), ?_⟩
    change p (q ((sphereCoordinate c).symm z)) ∉ ({x} : Set S)
    rw [hq (hsub hz).2.1]
    exact (hsub hz).2.2
  refine HarmonicRemovable.harmonicOn_congr
    (Harmonic.harmonicPullback _ _ _ _ hG
      ⟨isOpen_ball, fun _ hz => hpair.2.1.2 _ (hsubC hz)⟩ hmap) ?_
  intro z hz
  exact (he (hmap hz)).symm.trans (congrArg g (hq (hsub hz).2.1))

private theorem descended_pole {U : Set S} {p : ℂ → S} {x : S}
    (hp : IsPlaneSphereHolomorphicCover unitDisk U p)
    {G : ℂ → ℝ} {g : S → ℝ} {a : ℂ} (ha : a ∈ unitDisk) (hax : p a = x)
    (hG : HasNormalizedLogPole unitDisk a G)
    (he : EqOn (g ∘ p) G (unitDisk \ p ⁻¹' {x})) :
    HasSphereLogPole U x g := by
  obtain ⟨c, hc⟩ := coordinate_exists x
  obtain ⟨W, Z, q, haW, hWD, haZ, hZU, _, hq, hpair⟩ :=
    cover_coordinate_pair hp ha c (hax.symm ▸ hc)
  let e := sphereCoordinate c
  have haC : e x ∈ sphereChartRegion c Z := chart_mem (hax ▸ haZ) hc
  have hqxa : (q ∘ e.symm) (e x) = a := by
    rw [← hax]
    exact hpair.2.2.2.2.1 haW
  have hpW := restrict_pole hG hpair.1.1 haW
  rw [← hqxa] at hpW
  have hswap : BiholomorphicPair (sphereChartRegion c Z) W (q ∘ e.symm) (e ∘ p) :=
    ⟨hpair.2.1, hpair.1, hpair.2.2.2.1, hpair.2.2.1, hpair.2.2.2.2.2, hpair.2.2.2.2.1⟩
  obtain ⟨V, t, heV, hVW, ht, hn, hf⟩ := biholomorphic_local_factor hswap haC
  obtain ⟨r, hr, hsub, H, hH, hHe⟩ :=
    GreenConformal.normalized_pole_pullback_of_factorization hswap haC heV hVW ht hn hf hpW
  refine ⟨c, hc, r, hr, fun z hz => ⟨(hsub hz).1, hZU (hsub hz).2⟩, H, hH, ?_⟩
  intro z hz
  have hzZ := hsub hz.1
  have hpz : p (q (e.symm z)) = e.symm z := hq hzZ.2
  have hmem : (q ∘ e.symm) z ∈ unitDisk \ p ⁻¹' {x} := by
    refine ⟨hWD (hpair.2.2.2.1 hzZ), ?_⟩
    change p (q (e.symm z)) ≠ x
    rw [hpz]
    intro heq
    apply hz.2
    rw [← heq, e.right_inv hzZ.1]
    exact mem_singleton _
  have hez : G ((q ∘ e.symm) z) = g (e.symm z) :=
    (he hmem).symm.trans (congrArg g hpz)
  have hh := hHe hz
  change H z = G ((q ∘ e.symm) z) + Real.log ‖z - e x‖ at hh
  rw [hez] at hh
  exact hh


private theorem series_pole {p : ℂ → S} {x : S} {a : PoleFiber p x} {G : ℂ → ℝ}
    {r : ℝ} (hr : 0 < r) (hD : ball a.val r ⊆ unitDisk)
    {h : ℂ → ℝ} (hh : HarmonicOn (ball a.val r) h)
    (he : EqOn h (fun z => G z - diskGreen a.val z) (ball a.val r \ {a.val})) :
    HasNormalizedLogPole unitDisk a.val G := by
  obtain ⟨s, hs, _, L, hL, hLe⟩ := Harmonic.diskGreenPole a.val a.property.1
  let t := min r s
  have htr : ball a.val t ⊆ ball a.val r := ball_subset_ball (min_le_left _ _)
  have hts : ball a.val t ⊆ ball a.val s := ball_subset_ball (min_le_right _ _)
  refine ⟨t, lt_min hr hs, htr.trans hD, fun z => h z + L z, ?_, ?_⟩
  · apply (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ isOpen_ball).mpr
    exact fun z hz => (harmonicAt_of_mem hh (htr hz)).add (harmonicAt_of_mem hL (hts hz))
  · intro z hz
    change h z + L z = G z + Real.log ‖z - a.val‖
    rw [he ⟨htr hz.1, hz.2⟩, hLe ⟨hts hz.1, hz.2⟩]
    simp only
    ring

theorem green_eq_fiber_sum : KernelSeriesSpec.green_eq_fiber_sum := by
  classical
  intro U x p u hU hx hp hu
  obtain ⟨hsum, hG, _, hregular⟩ := kernel_convergence hx hp hu
  let G := fun v => ∑' a : PoleFiber p x, diskGreen a.val v
  have hpre : ∀ y ∈ U, ∃ v ∈ unitDisk, p v = y := fun _ hy => cover_has_preimage hp hy
  choose lift hlift hplift using hpre
  let g : S → ℝ := fun y => if hy : y ∈ U then G (lift y hy) else 0
  have he : EqOn (g ∘ p) G (unitDisk \ p ⁻¹' {x}) := by
    intro v hv
    have hpv := cover_maps hp hv.1
    change (if hy : p v ∈ U then G (lift (p v) hy) else 0) = G v
    rw [dite_eq_left hpv]
    exact fiber_sum_invariant hp hv.1 (hlift _ hpv) hv.2 (hplift _ hpv).symm
  let a : PoleFiber p x := ⟨lift x hx, hlift x hx, hplift x hx⟩
  obtain ⟨r, hr, hrD, _, h, hh, hhe, _⟩ := hregular a
  have hpole : HasNormalizedLogPole unitDisk a.val G := series_pole hr hrD hh hhe
  have hnonneg : ∀ v ∈ unitDisk \ p ⁻¹' {x}, ∀ b : PoleFiber p x,
      0 ≤ diskGreen b.val v := fun v hv b =>
    (Harmonic.diskGreenPositive b.val b.property.1 v
      ⟨hv.1, fun h => hv.2 (h.symm ▸ b.property.2)⟩).le
  have hpos : IsSpherePositiveGreen U x g := by
    refine ⟨hp.2.1, hx, descended_harmonic hp hG he,
      descended_pole hp a.property.1 a.property.2 hpole he, ?_⟩
    intro y hy
    obtain ⟨v, hv, hvy⟩ := cover_has_preimage hp hy.1
    have hvV : v ∈ unitDisk \ p ⁻¹' {x} := by
      refine ⟨hv, ?_⟩
      change p v ∉ ({x} : Set S)
      rw [hvy]
      exact hy.2
    have haPos := Harmonic.diskGreenPositive a.val a.property.1 v
      ⟨hv, fun h => hvV.2 (h.symm ▸ a.property.2)⟩
    have hle : diskGreen a.val v ≤ G v :=
      le_trans (by simp) ((hsum v hvV).sum_le_tsum {a} (fun i _ => hnonneg v hvV i))
    have hh := he hvV
    change g (p v) = G v at hh
    rw [hvy] at hh
    rw [hh]
    exact haPos.trans_le hle
  have hleast : IsSphereLeastPositiveGreen U x g := by
    refine ⟨hpos, fun f hf y hy => ?_⟩
    obtain ⟨v, hv, hvy⟩ := cover_has_preimage hp hy.1
    have hvV : v ∈ unitDisk \ p ⁻¹' {x} := by
      refine ⟨hv, ?_⟩
      change p v ∉ ({x} : Set S)
      rw [hvy]
      exact hy.2
    have hmajor : IsLogPoleMajorant U x f :=
      ⟨hf.2.2.1, hf.2.2.2.1, fun z hz => (hf.2.2.2.2 z hz).le⟩
    have hle : G v ≤ f (p v) := (hsum v hvV).tsum_le_of_sum_le
      (fun s => finiteSum_le_majorant hx hp hmajor s v hv hvV.2)
    have hh := he hvV
    change g (p v) = G v at hh
    rwa [← hh, hvy] at hle
  have hcomp := hU.2.connectedComponentIn hx
  have hg : HasSphereGreen U x := ⟨hp.2.1, hx, g, hcomp.symm ▸ hleast⟩
  have hgLeast : IsSphereLeastPositiveGreen U x (sphereGreen U x) := by
    simpa only [hcomp] using sphereGreen_isLeast hg
  refine ⟨hg, hgLeast, fun v hv hvx => ?_⟩
  have hgEq := sphereGreen_eqOn_of_isLeast hg (hcomp.symm ▸ hleast)
  have hpv : p v ∈ connectedComponentIn U x \ {x} := ⟨hcomp.symm ▸ cover_maps hp hv, hvx⟩
  exact (hgEq hpv).trans (he ⟨hv, hvx⟩)

end YeChenII.KernelSeries
