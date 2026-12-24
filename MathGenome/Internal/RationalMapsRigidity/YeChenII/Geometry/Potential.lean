import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Potential
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.KernelSeries
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Uniform
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch14.CanonicalGreen
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Complex.Liouville
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.FiniteSphericalLimits

open Set Filter Metric Function D12Complex Topology
open scoped Topology ComplexConjugate

noncomputable section
namespace YeChenII

open private sphere_locallyConnected restrict_pole spherePoleInChart
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic
open private cover_has_preimage cover_maps from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.KernelSeries

theorem sphereGreenUnique : PotentialSpec.sphereGreenUnique := by
  intro U x g h hg hh y hy
  exact le_antisymm (hg.2 h hh.1 y hy) (hh.2 g hg.1 y hy)

private theorem harmonic_restrict {U V : Set S} {u : S → ℝ}
    (h : SphereHarmonicOn V u) (hU : IsOpen U) (hUV : U ⊆ V) :
    SphereHarmonicOn U u :=
  ⟨hU, fun c =>
    HarmonicRemovable.harmonicOn_mono (h.2 c) (Harmonic.chartRegionOpen U hU c)
      (fun _ hz => ⟨hz.1, hUV hz.2⟩)⟩

private theorem sphere_pole_restrict {U V : Set S} {x : S} {u : S → ℝ}
    (h : HasSphereLogPole V x u) (hU : IsOpen U) (hx : x ∈ U) :
    HasSphereLogPole U x u := by
  obtain ⟨c, hc, hp⟩ := h
  refine ⟨c, hc, restrict_pole hp (Harmonic.chartRegionOpen U hU c) ?_⟩
  · exact ⟨(sphereCoordinate c).mapsTo hc, by
      change (sphereCoordinate c).symm (sphereCoordinate c x) ∈ U
      rwa [(sphereCoordinate c).left_inv hc]⟩

private theorem sphere_positive_restrict {U V : Set S} {x : S} {u : S → ℝ}
    (h : IsSpherePositiveGreen V x u) (hU : IsOpen U) (hx : x ∈ U) (hUV : U ⊆ V) :
    IsSpherePositiveGreen U x u := by
  have hsub : U \ {x} ⊆ V \ {x} := sdiff_subset_sdiff_left hUV
  exact ⟨hU, hx, harmonic_restrict h.2.2.1 (hU.sdiff isClosed_singleton) hsub,
    sphere_pole_restrict h.2.2.2.1 hU hx, fun y hy => h.2.2.2.2 y (hsub hy)⟩

open private zeroExtendedGreen from MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Green

private theorem green_nonnegative (U : Set S) (x y : S) : 0 ≤ sphereGreen U x y := by
  classical
  by_cases h : HasSphereGreen U x
  · by_cases hy : y ∈ connectedComponentIn U x \ {x}
    · exact ((sphereGreen_isLeast h).1.2.2.2.2 y hy).le
    · rw [sphereGreen_eq_zero hy]
  · by_cases hU : IsOpen U
    · by_cases hx : x ∈ U
      · have he : ¬ ∃ u, IsSphereLeastPositiveGreen (connectedComponentIn U x) x u :=
          fun he => h ⟨hU, hx, he⟩
        simp [sphereGreen, GreenSpec.sphereGreen, zeroExtendedGreen, hU, he]
      · rw [sphereGreen_eq_zero (fun hy => hx
          (connectedComponentIn_nonempty_iff.mp ⟨y, hy.1⟩))]
    · simp [sphereGreen, GreenSpec.sphereGreen, hU]

theorem sphereGreenMonotone : PotentialSpec.sphereGreenMonotone := by
  let : LocallyConnectedSpace S := sphere_locallyConnected
  intro U V x hU hUV hx hV
  obtain ⟨p, hp⟩ := hU.2 x hx
  have hCx := mem_connectedComponentIn hx
  have hC := isConnected_connectedComponentIn_iff.mpr hx
  have hsub : connectedComponentIn U x ⊆ connectedComponentIn V x :=
    connectedComponentIn_mono x hUV
  have hpos := sphere_positive_restrict (sphereGreen_isLeast hV).1 hp.2.1.2.1 hCx hsub
  obtain ⟨_, hleast, _⟩ := KernelSeries.green_eq_fiber_sum hC hCx hp.2.1
    ⟨hpos.2.2.1, hpos.2.2.2.1, fun y hy => (hpos.2.2.2.2 y hy).le⟩
  have hex : HasSphereGreen U x := ⟨hU.1, hx, _, hleast⟩
  refine ⟨hex, fun y => ?_⟩
  by_cases hy : y ∈ connectedComponentIn U x \ {x}
  · exact (sphereGreen_isLeast hex).2 _ hpos y hy
  · change sphereGreen U x y ≤ sphereGreen V x y
    rw [sphereGreen_eq_zero hy]
    exact green_nonnegative V x y

theorem planeGreenCanonical : PotentialSpec.planeGreenCanonical := by
  intro U x hU hb hx
  have hcomp := hU.2.2.connectedComponentIn hx
  have hex : HasPlaneGreen U x := ⟨hU.2.1, hx,
    hcomp.symm ▸ CanonicalGreen.canonical_green_exists U x hU hb hx⟩
  exact ⟨hex, CanonicalGreen.least_green_unique U x _ _
    (by simpa only [hcomp] using planeGreen_isLeast hex)
    (CanonicalGreen.canonical_green U x hU hb hx)⟩


open private offFiber_open countable_poleFiber harmonic_tsum_of_nonneg isolated_lift
  descended_harmonic descended_pole series_pole fiber_sum_invariant
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.KernelSeries
open KernelSeries (PoleFiber)

private theorem disk_kernel_comm (a b : ℂ) : diskGreen a b = diskGreen b a := by
  change Real.log ‖(1 - conj a * b) / (b - a)‖ =
    Real.log ‖(1 - conj b * a) / (a - b)‖
  rw [norm_div, norm_div, norm_sub_rev b a]
  have h : conj (1 - conj a * b) = 1 - conj b * a := by
    simp [mul_comm]
  rw [← h, Complex.norm_conj]

private theorem deck_kernel_invariant {U : Set S} {p : ℂ → S}
    (hp : IsPlaneSphereHolomorphicCover unitDisk U p)
    (d : unitDisk ≃ₜ unitDisk) (hd : ∀ w : unitDisk, p (d w).val = p w.val)
    (a b : unitDisk) (hab : b ≠ a) :
    diskGreen (d a).val (d b).val = diskGreen a.val b.val := by
  obtain ⟨f, g, hf, hg, hfe, hge⟩ :=
    Lift.holomorphic_deck (E := .plane) (B := .sphere) hp d hd
  have hfg : IsBiholomorphism unitDisk unitDisk f := by
    refine ⟨g, hf, hg, fun z hz => (hfe ⟨z, hz⟩).symm ▸ (d ⟨z, hz⟩).property,
      fun z hz => (hge ⟨z, hz⟩).symm ▸ (d.symm ⟨z, hz⟩).property, ?_, ?_⟩
    · intro z hz
      rw [hfe ⟨z, hz⟩]
      exact (hge (d ⟨z, hz⟩)).trans (congrArg Subtype.val (d.symm_apply_apply _))
    · intro z hz
      rw [hge ⟨z, hz⟩]
      exact (hfe (d.symm ⟨z, hz⟩)).trans (congrArg Subtype.val (d.apply_symm_apply _))
  rw [← hfe a, ← hfe b]
  exact Harmonic.diskGreenInvariant f hfg a.val a.property b.val
    ⟨b.property, fun h => hab (Subtype.ext h)⟩

/-- Inversion on the deck group matches each summand with its reverse. -/
private theorem fiber_kernel_reverse {U : Set S} {p : ℂ → S}
    (hp : IsPlaneSphereHolomorphicCover unitDisk U p)
    (v w : unitDisk) {x y : S} (hx : p v.val = x) (hy : p w.val = y) (hvw : x ≠ y) :
    ∃ e : PoleFiber p x ≃ PoleFiber p y,
      ∀ a, diskGreen a.val w.val = diskGreen (e a).val v.val := by
  classical
  subst x
  subst y
  obtain ⟨hm, hs, hc⟩ := hp.2.2.1
  let q : unitDisk → U := fun z => ⟨p z, hm z.property⟩
  let : SimplyConnectedSpace unitDisk := Lift.unitDisk_simplyConnected
  let : LocallyPathConnectedSpace unitDisk := (isOpen_ball : IsOpen unitDisk).locallyPathConnectedSpace
  let D (z : unitDisk) (a : PoleFiber p (p z.val)) :=
    Lift.deck_existsUnique (p := q) ⟨hs, hc⟩ z ⟨a.val, a.property.1⟩
      (Subtype.ext a.property.2.symm)
  let d (z : unitDisk) (a : PoleFiber p (p z.val)) : unitDisk ≃ₜ unitDisk :=
    Classical.choose (D z a)
  have hda (z) (a) : d z a z = ⟨a.val, a.property.1⟩ :=
    (Classical.choose_spec (D z a)).1.1
  have hdq (z) (a) : q ∘ d z a = q := (Classical.choose_spec (D z a)).1.2
  have hdp (z) (a) (b : unitDisk) : p (d z a b).val = p b.val :=
    congrArg Subtype.val (congrFun (hdq z a) b)
  have hdi (z) (a) : q ∘ (d z a).symm = q := by
    funext b
    simpa using (congrFun (hdq z a) ((d z a).symm b)).symm
  let flip (z t : unitDisk) (a : PoleFiber p (p z.val)) : PoleFiber p (p t.val) :=
    ⟨((d z a).symm t).val, ((d z a).symm t).property,
      congrArg Subtype.val (congrFun (hdi z a) t)⟩
  have hflip (z t : unitDisk) (a : PoleFiber p (p z.val)) :
      d t (flip z t a) = (d z a).symm :=
    ((Classical.choose_spec (D t (flip z t a))).2 _ ⟨rfl, hdi z a⟩).symm
  have hinv (z t : unitDisk) (a : PoleFiber p (p z.val)) : flip t z (flip z t a) = a := by
    apply Subtype.ext
    change ((d t (flip z t a)).symm z).val = a.val
    rw [hflip]
    exact congrArg Subtype.val (hda z a)
  refine ⟨⟨flip v w, flip w v, hinv v w, hinv w v⟩, fun a => ?_⟩
  have hne : (d v a).symm w ≠ v := by
    intro h
    exact hvw ((congrArg p (congrArg Subtype.val h)).symm.trans
      (congrArg Subtype.val (congrFun (hdi v a) w)))
  have he := deck_kernel_invariant hp (d v a) (hdp v a) v ((d v a).symm w) hne
  rw [hda, Homeomorph.apply_symm_apply] at he
  exact he.trans (disk_kernel_comm _ _)

private theorem punctured_cover_connected {U : Set S} {p : ℂ → S}
    (hp : IsPlaneSphereHolomorphicCover unitDisk U p) (x : S) :
    IsConnected (unitDisk \ p ⁻¹' {x}) := by
  let e : ℂ ≃ₜ unitDisk := Homeomorph.unitBall
  let f : ℂ → ℂ := Subtype.val ∘ e
  let A : Set ℂ := {z ∈ unitDisk | p z = x}
  have hA : A.Countable := countable_poleFiber hp
  have hcnt : (f ⁻¹' A).Countable :=
    hA.preimage (Subtype.val_injective.comp e.injective)
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  have he : f '' (f ⁻¹' A)ᶜ = unitDisk \ p ⁻¹' {x} := by
    ext z
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨(e b).property, fun h => hb ⟨(e b).property, h⟩⟩
    · intro hz
      obtain ⟨b, hb⟩ := e.surjective ⟨z, hz.1⟩
      have h : f b = z := congrArg Subtype.val hb
      exact ⟨b, fun hn => hz.2 (h ▸ hn.2), h⟩
  rw [← he]
  exact (hcnt.isConnected_compl_of_one_lt_rank hrank).image f
    (continuous_subtype_val.comp e.continuous).continuousOn

private theorem green_from_summable_fiber {U : Set S} {p : ℂ → S} {x : S}
    (hU : IsConnected U) (hx : x ∈ U) (hp : IsPlaneSphereHolomorphicCover unitDisk U p)
    {v : ℂ} (hv : v ∈ unitDisk \ p ⁻¹' {x})
    (hs : Summable fun a : PoleFiber p x => diskGreen a.val v) :
    HasSphereGreen U x ∧
    ∀ w ∈ unitDisk, p w ≠ x →
      sphereGreen U x (p w) = ∑' a : PoleFiber p x, diskGreen a.val w := by
  classical
  let : Countable (PoleFiber p x) := countable_poleFiber hp
  let V := unitDisk \ p ⁻¹' {x}
  let G (z : ℂ) := ∑' a : PoleFiber p x, diskGreen a.val z
  have hV : IsOpen V := offFiber_open hp
  have hsD (a : PoleFiber p x) : V ⊆ unitDisk \ {a.val} :=
    fun z hz => ⟨hz.1, fun ha => hz.2 (ha.symm ▸ a.property.2)⟩
  have hnon (a : PoleFiber p x) (z : ℂ) (hz : z ∈ V) : 0 ≤ diskGreen a.val z :=
    (Harmonic.diskGreenPositive _ a.property.1 _ (hsD a hz)).le
  obtain ⟨hsum, hG, _⟩ := harmonic_tsum_of_nonneg
    ⟨⟨v, hv⟩, hV, (punctured_cover_connected hp x).2⟩
    (fun a => HarmonicRemovable.harmonicOn_mono
      (Harmonic.diskGreenHarmonic _ a.property.1) hV (hsD a)) hnon hv
    ⟨G v, forall_mem_range.mpr (fun s => hs.sum_le_tsum s (fun a _ => hnon a v hv))⟩
  have hpre : ∀ y ∈ U, ∃ v ∈ unitDisk, p v = y := fun _ hy => cover_has_preimage hp hy
  choose lift hlift hplift using hpre
  let g : S → ℝ := fun y => if hy : y ∈ U then G (lift y hy) else 0
  have he : EqOn (g ∘ p) G V := by
    intro w hw
    have hwU := (cover_maps hp hw.1)
    change (if hy : p w ∈ U then G (lift (p w) hy) else 0) = G w
    rw [dite_eq_left hwU]
    exact fiber_sum_invariant hp hw.1 (hlift _ hwU) hw.2 (hplift _ hwU).symm
  let a : PoleFiber p x := ⟨lift x hx, hlift x hx, hplift x hx⟩
  obtain ⟨r, hr, hD, hsub⟩ := isolated_lift hp a.property.1 a.property.2
  let B := ball a.val r
  obtain ⟨b, hb, hba⟩ : (B \ {a.val}).Nonempty := by
    refine ⟨a.val + (r / 2 : ℝ), ?_, ?_⟩
    · change dist (a.val + (↑(r / 2) : ℂ)) a.val < r
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < r / 2)]
      linarith
    · change a.val + (↑(r / 2) : ℂ) ≠ a.val
      simp [hr.ne']
  have hB (i : {i : PoleFiber p x // i ≠ a}) : B ⊆ unitDisk \ {i.val.val} := by
    intro z hz
    refine ⟨hD hz, fun ee => ?_⟩
    have hn : z ≠ a.val := fun hza => i.property (Subtype.ext (ee.symm.trans hza))
    exact (hsub ⟨hz, hn⟩).2 (ee.symm ▸ i.val.property.2)
  let T (z : ℂ) := ∑' i : {i : PoleFiber p x // i ≠ a}, diskGreen i.val.val z
  have hs' : Summable (fun i : {i : PoleFiber p x // i ≠ a} => diskGreen i.val.val b) :=
    (hsum b (hsub ⟨hb, hba⟩)).subtype _
  obtain ⟨_, hT, _⟩ := harmonic_tsum_of_nonneg
    (f := fun i : {i : PoleFiber p x // i ≠ a} => diskGreen i.val.val)
    ⟨⟨a.val, mem_ball_self hr⟩, isOpen_ball, (convex_ball a.val r).isPreconnected⟩
    (fun i => HarmonicRemovable.harmonicOn_mono
      (Harmonic.diskGreenHarmonic _ i.val.property.1) isOpen_ball (hB i))
    (fun i z hz => (Harmonic.diskGreenPositive _ i.val.property.1 z (hB i hz)).le)
    hb ⟨T b, forall_mem_range.mpr (fun s => hs'.sum_le_tsum s
      (fun i _ => (Harmonic.diskGreenPositive _ i.val.property.1 b (hB i hb)).le))⟩
  have hreg : EqOn T (fun z => G z - diskGreen a.val z) (B \ {a.val}) := by
    intro z hz
    have heq := (hsum z (hsub hz)).sum_add_tsum_compl (s := ({a} : Finset (PoleFiber p x)))
    rw [Finset.sum_singleton] at heq
    let e : {i : PoleFiber p x // i ≠ a} ≃
        ((↑({a} : Finset (PoleFiber p x)) : Set (PoleFiber p x))ᶜ : Set (PoleFiber p x)) :=
      Equiv.subtypeEquivRight (fun i => by simp)
    have he' := e.tsum_eq (fun i => diskGreen i.val.val z)
    change T z = _ at he'
    rw [← he'] at heq
    change diskGreen a.val z + T z = G z at heq
    change T z = G z - diskGreen a.val z
    linarith
  have hmajor : KernelSeries.IsLogPoleMajorant U x g := by
    refine ⟨descended_harmonic hp hG he,
      descended_pole hp a.property.1 a.property.2 (series_pole hr hD hT hreg) he, ?_⟩
    intro y hy
    have hW : lift y hy.1 ∈ V := ⟨hlift y hy.1, fun hn => hy.2 ((hplift y hy.1) ▸ hn)⟩
    simpa only [g, dite_eq_left hy.1] using tsum_nonneg (fun i => hnon i _ hW)
  obtain ⟨hex, _, heq⟩ := KernelSeries.green_eq_fiber_sum hU hx hp hmajor
  exact ⟨hex, heq⟩


theorem sphereGreenSymmetric : PotentialSpec.sphereGreenSymmetric := by
  intro U x y hU hx hy hxG
  let C := connectedComponentIn U x
  by_cases hyC : y ∈ C
  · by_cases he : y = x
    · subst y
      exact ⟨fun _ => hxG, rfl⟩
    have he' : y ≠ x := he
    let hC : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
    have hxC : x ∈ C := mem_connectedComponentIn hx
    obtain ⟨p, hp⟩ := hU.2 x hx
    have hycomp : connectedComponentIn U y = C := (connectedComponentIn_eq hyC).symm
    have hcy : connectedComponentIn C y = C := hC.2.connectedComponentIn hyC
    have hxp := (sphereGreen_isLeast hxG).1
    obtain ⟨hxGC, hxLeast, hxSeries⟩ := KernelSeries.green_eq_fiber_sum hC hxC hp.2.1
      ⟨hxp.2.2.1, hxp.2.2.2.1, fun z hz => (hxp.2.2.2.2 z hz).le⟩
    obtain ⟨v, hv, hvx⟩ := cover_has_preimage hp.2.1 hxC
    obtain ⟨w, hw, hwy⟩ := cover_has_preimage hp.2.1 hyC
    obtain ⟨e, ee⟩ := fiber_kernel_reverse hp.2.1 ⟨v, hv⟩ ⟨w, hw⟩ hvx hwy he'.symm
    have hs := (KernelSeries.kernel_convergence hxC hp.2.1
      ⟨hxp.2.2.1, hxp.2.2.2.1, fun z hz => (hxp.2.2.2.2 z hz).le⟩).1 w
      ⟨hw, hwy.trans_ne he'⟩
    have hsrev : Summable (fun a : PoleFiber p y => diskGreen a.val v) := by
      apply (e.summable_iff).mp
      exact hs.congr ee
    have hsums : (∑' a : PoleFiber p x, diskGreen a.val w) =
        ∑' a : PoleFiber p y, diskGreen a.val v := by
      rw [← e.tsum_eq]
      exact tsum_congr ee
    obtain ⟨hyGC, hySeries⟩ := green_from_summable_fiber hC hyC hp.2.1
      (v := v) ⟨hv, hvx.trans_ne he'.symm⟩ hsrev
    have hyLeast : IsSphereLeastPositiveGreen C y (sphereGreen C y) := by
      simpa only [hcy] using sphereGreen_isLeast hyGC
    have hyG : HasSphereGreen U y := ⟨hU.1, hy, _, hycomp.symm ▸ hyLeast⟩
    refine ⟨fun _ => hyG, ?_⟩
    calc
      sphereGreen U x y = sphereGreen C x y :=
        sphereGreen_eqOn_of_isLeast hxG hxLeast ⟨hyC, he⟩
      _ = ∑' a : PoleFiber p x, diskGreen a.val w := by
        simpa only [hwy] using hxSeries w hw (hwy.trans_ne he)
      _ = ∑' a : PoleFiber p y, diskGreen a.val v := hsums
      _ = sphereGreen C y x := by
        simpa only [hvx] using (hySeries v hv (hvx.trans_ne he'.symm)).symm
      _ = sphereGreen U y x :=
        (sphereGreen_eqOn_of_isLeast hyG (hycomp.symm ▸ hyLeast)
          ⟨hycomp.symm ▸ hxC, he'.symm⟩).symm
  · have hxC' : x ∉ connectedComponentIn U y := fun h =>
      hyC (show y ∈ connectedComponentIn U x from
        connectedComponentIn_eq h ▸ mem_connectedComponentIn hy)
    exact ⟨fun h => (hyC h).elim,
      (sphereGreen_eq_zero fun h => hyC h.1).trans
        (sphereGreen_eq_zero fun h => hxC' h.1).symm⟩


open private exists_rotation_center physicalChart_holomorphic physicalChart_injective
  sphericalDisk_open dist_zero_finite dist_zero_infty from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private componentwiseNonconstant_of_injOn degree_one_of_injOn
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

private theorem spherical_disk_cover (a : S) {r : ℝ} (hr : 0 < r)
    (hr' : r < Real.pi / 2) :
    ∃ p : ℂ → S, IsPlaneSphereHolomorphicCover unitDisk (sphericalDisk a r) p ∧
      Injective p ∧ p 0 = a ∧
      ∀ v, sphericalDist a (p v) = Real.arctan (Real.tan r * ‖v‖) := by
  obtain ⟨c, u, hc, h0⟩ := exists_rotation_center a
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two hr hr'
  let p := DiskSpec.A c u a (Real.tan r)
  have hD : IsOpen unitDisk := isOpen_ball
  have hV : IsOpen (sphericalDisk a r) := sphericalDisk_open a r
  have hp : GermSpec.Holomorphic (M := .plane) (N := .sphere) univ p :=
    ⟨isOpen_univ, fun z _ => physicalChart_holomorphic c u a _ ht z⟩
  have hi : Injective p := physicalChart_injective c u a _ ht
  have hopen : IsOpenMap p := fun W hW => Germs.open_image hp
    (componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) isOpen_univ hi.injOn) hW (subset_univ W)
  have hcont : Continuous p := continuous_iff_continuousAt.mpr (fun z => (hp.2 z trivial).1)
  have hEmb := IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hi hopen
  have hImage : p '' unitDisk = sphericalDisk a r := by
    change DiskSpec.A c u a (Real.tan r) '' DiskSpec.disk 0 1 = DiskSpec.sphericalDisk a r
    simpa only [div_self ht.ne'] using physicalChart_disk c u a hc _ ht r hr.le hr'
  let E : unitDisk ≃ₜ sphericalDisk a r :=
    (hEmb.isEmbedding.homeomorphImage unitDisk).trans (Homeomorph.setCongr hImage)
  have hmaps : MapsTo p unitDisk (sphericalDisk a r) := fun z hz => (E ⟨z, hz⟩).2
  refine ⟨p, ⟨⟨hD, fun z _ => hp.2 z trivial⟩, hV, ⟨hmaps, E.surjective, ?_⟩, ?_⟩,
    hi, ?_, physicalChart_dist c u a hc _ ht⟩
  · have hid : IsCoveringMap (id : unitDisk → unitDisk) := by
      intro z
      have hh : IsEvenlyCovered (id : unitDisk → unitDisk) z PUnit.{1} :=
        ⟨inferInstance, univ, trivial, isOpen_univ, isOpen_univ.preimage continuous_id,
          (Homeomorph.prodPUnit _).symm, fun _ => rfl⟩
      exact hh.to_isEvenlyCovered_preimage
    exact hid.homeomorph_comp E
  · intro z hz
    have hpD : GermSpec.Holomorphic (M := .plane) (N := .sphere) unitDisk p :=
      ⟨hD, fun w _ => hp.2 w trivial⟩
    obtain ⟨W, V, g, hzW, hpV, hWD, hW, hg, hmaps', hgW, hl, hh⟩ :=
      Germs.local_inverse hpD hz (degree_one_of_injOn hpD hi.injOn hz)
    exact ⟨W, V, g, hW.1, hg.1, hzW, hpV, hWD,
      fun y hy => hh hy ▸ hmaps (hWD (hgW hy)), hmaps', hgW, hl, hh, hg⟩
  · change DiskSpec.rotationAt c u a (DiskSpec.sphereFinite ((↑(Real.tan r) : ℂ) * 0)) = a
    simpa only [mul_zero] using h0

private theorem disk_green_fiber {V : Set S} {p : ℂ → S}
    (hp : IsPlaneSphereHolomorphicCover unitDisk V p) (hi : Injective p)
    {x : S} (hx : x ∈ V) :
    HasSphereGreen V x ∧ ∀ {z w : ℂ}, z ∈ unitDisk → p z = x → w ∈ unitDisk →
      p w ≠ x → sphereGreen V x (p w) = diskGreen z w := by
  classical
  obtain ⟨z, hz, hzx⟩ := cover_has_preimage hp hx
  let a : PoleFiber p x := ⟨z, hz, hzx⟩
  let : Unique (PoleFiber p x) :=
    ⟨⟨a⟩, fun b => Subtype.ext (hi (b.property.2.trans hzx.symm))⟩
  obtain ⟨w, hw, hwx⟩ : ∃ w ∈ unitDisk, p w ≠ x := by
    by_cases h : p 0 = x
    · refine ⟨(1 / 2 : ℝ), ?_, fun e => ?_⟩
      · change dist ((↑(1 / 2 : ℝ) : ℂ)) 0 < 1
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        norm_num
      · have he : ((↑(1 / 2 : ℝ)) : ℂ) = 0 := hi (e.trans h.symm)
        norm_num at he
    · exact ⟨0, mem_ball_self one_pos, h⟩
  have hV : IsConnected V := by
    have hImage : p '' unitDisk = V :=
      subset_antisymm (fun _ ⟨v, hv, he⟩ => he ▸ cover_maps hp hv)
        (fun y hy => cover_has_preimage hp hy)
    rw [← hImage]
    exact (convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩
      |>.image p (fun v hv => (hp.1.2 v hv).1.continuousWithinAt)
  obtain ⟨hex, hs⟩ := green_from_summable_fiber hV hx hp ⟨hw, hwx⟩
    (HasSum.summable (hasSum_fintype (fun b : PoleFiber p x => diskGreen b.val w)))
  refine ⟨hex, fun {b t} hb hbx ht htx => ?_⟩
  rw [hs t ht htx]
  exact tsum_eq_single (f := fun j : PoleFiber p x => diskGreen j.val t)
    (⟨b, hb, hbx⟩ : PoleFiber p x)
    (fun j hj => (hj (Subtype.ext (hi (j.property.2.trans hbx.symm)))).elim)

theorem sphericalDiskGreen : PotentialSpec.sphericalDiskGreen := by
  intro a r hr hr'
  obtain ⟨p, hp, hi, hzero, hdist⟩ := spherical_disk_cover a hr hr'
  have haz : a ∈ sphericalDisk a r := hzero ▸ cover_maps hp (mem_ball_self one_pos)
  obtain ⟨hex, hf⟩ := disk_green_fiber hp hi haz
  refine ⟨hex, fun y hy => ?_⟩
  obtain ⟨w, hw, rfl⟩ := cover_has_preimage hp hy.1
  have hne : w ≠ 0 := fun e => hy.2 (e.symm ▸ hzero)
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two hr hr'
  change sphereGreen (sphericalDisk a r) a (p w) =
    Real.log (Real.tan r / Real.tan (sphericalDist a (p w)))
  rw [hf (mem_ball_self one_pos) hzero hw hy.2, hdist, Real.tan_arctan]
  change Real.log ‖(1 - conj (0 : ℂ) * w) / (w - 0)‖ = _
  rw [map_zero, zero_mul, sub_zero, sub_zero, norm_div, norm_one]
  congr 1
  field_simp [ht.ne', norm_ne_zero_iff.mpr hne]

private theorem spherical_disk_omits_three {a : S} {r : ℝ} (hr : 0 < r)
    (hr' : r < Real.pi / 2) : LoopSeparationSpec.OmitsThree (sphericalDisk a r) := by
  obtain ⟨c, u, hc, ha⟩ := exists_rotation_center a
  let E := DiskSpec.rotationAt c u a
  let R := Real.tan r + 1
  have hR : 0 < R := by dsimp [R]; linarith [Real.tan_pos_of_pos_of_lt_pi_div_two hr hr']
  have hi := (rotationAt_isometry c u a).1.injective
  have hd (q : S) : DiskSpec.sphericalDist a (E q) =
      DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) q := by
    rw [← ha]
    exact (rotationAt_isometry c u a).2 _ _
  refine ⟨E sphereInfty, ?_, E (sphereFinite (R : ℂ)), ?_,
    E (sphereFinite ((-R : ℝ) : ℂ)), ?_, ?_, ?_, ?_⟩
  · change ¬ DiskSpec.sphericalDist a (E sphereInfty) < r
    rw [hd]
    change ¬ DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) DiskSpec.sphereInfty < r
    rw [dist_zero_infty]
    exact not_lt_of_ge hr'.le
  · change ¬ DiskSpec.sphericalDist a (E (sphereFinite (R : ℂ))) < r
    rw [hd]
    change ¬ DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) (DiskSpec.sphereFinite _) < r
    rw [dist_zero_finite, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      ← Real.arctan_tan (by linarith [Real.pi_pos] : -(Real.pi / 2) < r) hr',
      Real.arctan_strictMono.lt_iff_lt]
    dsimp [R]
    linarith
  · change ¬ DiskSpec.sphericalDist a (E (sphereFinite ((-R : ℝ) : ℂ))) < r
    rw [hd]
    change ¬ DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) (DiskSpec.sphereFinite _) < r
    rw [dist_zero_finite, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hR,
      ← Real.arctan_tan (by linarith [Real.pi_pos] : -(Real.pi / 2) < r) hr',
      Real.arctan_strictMono.lt_iff_lt]
    dsimp [R]
    linarith
  · exact fun h => OnePoint.infty_ne_coe _ (hi h)
  · exact fun h => OnePoint.infty_ne_coe _ (hi h)
  · intro h
    have he := Complex.ofReal_injective (OnePoint.coe_injective (hi h))
    linarith

theorem sphereGreenInDisk : PotentialSpec.sphereGreenInDisk := by
  intro U a x r hU hr hr' hsub hx
  have hHyper : IsHyperbolic U := isHyperbolic_of_omitsThree U hU (by
    obtain ⟨b, hb, c, hc, d, hd, hbc, hbd, hcd⟩ := spherical_disk_omits_three (a := a) hr hr'
    exact ⟨b, fun h => hb (hsub h), c, fun h => hc (hsub h), d, fun h => hd (hsub h),
      hbc, hbd, hcd⟩)
  obtain ⟨p, hp, hi, _, _⟩ := spherical_disk_cover a hr hr'
  exact (sphereGreenMonotone hHyper hsub hx (disk_green_fiber hp hi (hsub hx)).1).1


open private locally_path_connected from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.PathSpace
open private chart_mem harmonicAt_of_mem
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic
open private coordinate_exists coordinate_open coordinate_inverse_continuous coordinate_continuousAt
  from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic

private theorem component_exhaustion (U : ℕ → Set S) (hU : Monotone U)
    (hOpen : ∀ n, IsOpen (U n)) {x : S} (hx : x ∈ U 0) :
    connectedComponentIn (⋃ n, U n) x = ⋃ n, connectedComponentIn (U n) x := by
  let V := ⋃ n, U n
  let C := connectedComponentIn V x
  let : LocallyConnectedSpace S := sphere_locallyConnected
  have hV : IsOpen V := isOpen_iUnion hOpen
  have hxV : x ∈ V := mem_iUnion.mpr ⟨0, hx⟩
  have hxC : x ∈ C := mem_connectedComponentIn hxV
  have hC : IsConnected C := isConnected_connectedComponentIn_iff.mpr hxV
  let : LocallyPathConnectedSpace C := locally_path_connected hV.connectedComponentIn
  let : ConnectedSpace C := isConnected_iff_connectedSpace.mp hC
  let : PathConnectedSpace C := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  apply Subset.antisymm
  · intro y hy
    obtain ⟨γ⟩ := (PathConnectedSpace.joined (⟨x, hxC⟩ : C) ⟨y, hy⟩)
    let f : unitInterval → S := Subtype.val ∘ γ
    have hf : Continuous f := continuous_subtype_val.comp γ.continuous
    have hfV : range f ⊆ V := fun _ ⟨t, ht⟩ =>
      ht ▸ connectedComponentIn_subset V x (γ t).property
    obtain ⟨n, hn⟩ := (isCompact_range hf).elim_directed_cover U hOpen hfV hU.directed_le
    let : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
    have hfc : IsPreconnected (range f) := (isPathConnected_range hf).isConnected.2
    have hfx : x ∈ range f := ⟨0, congrArg Subtype.val γ.source⟩
    have hfy : y ∈ range f := ⟨1, congrArg Subtype.val γ.target⟩
    exact mem_iUnion.mpr ⟨n, hfc.subset_connectedComponentIn hfx hn hfy⟩
  · intro y hy
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    exact connectedComponentIn_mono x (subset_iUnion U n) hn

private theorem local_sphere_harnack_limit {V : Set S} (hV : IsOpen V)
    (U : ℕ → Set S) (hU : Monotone U) (hOpen : ∀ n, IsOpen (U n))
    (hcover : V = ⋃ n, U n) (u : ℕ → S → ℝ) (g : S → ℝ)
    (hh : ∀ n, SphereHarmonicOn (U n) (u n))
    (hm : ∀ y, Monotone (fun n => u n y))
    (hb : ∀ n y, y ∈ V → u n y ≤ g y) :
    SphereHarmonicOn V (fun y => ⨆ n, u n y) ∧
    TendstoLocallyUniformlyOn u (fun y => ⨆ n, u n y) atTop V := by
  let L (y : S) := ⨆ n, u n y
  have hpw (y : S) (hy : y ∈ V) : Tendsto (fun n => u n y) atTop (𝓝 (L y)) :=
    tendsto_atTop_ciSup (hm y) ⟨g y, forall_mem_range.mpr fun n => hb n y hy⟩
  have hlocal (y : S) (hy : y ∈ V) :
      ∃ c : SphereCoordinate, y ∈ (sphereCoordinate c).source ∧
      ∃ r : ℝ, 0 < r ∧ ball (sphereCoordinate c y) r ⊆ sphereChartRegion c V ∧
        HarmonicOn (ball (sphereCoordinate c y) r) (L ∘ (sphereCoordinate c).symm) ∧
        TendstoUniformlyOn (fun n => u n ∘ (sphereCoordinate c).symm)
          (L ∘ (sphereCoordinate c).symm) atTop (closedBall (sphereCoordinate c y) (r / 2)) := by
    obtain ⟨N, hN⟩ := mem_iUnion.mp (hcover ▸ hy)
    obtain ⟨c, hc⟩ := coordinate_exists y
    let z := sphereCoordinate c y
    let e := sphereCoordinate c
    obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp (Harmonic.chartRegionOpen _ (hOpen N) c) z
      (chart_mem hN hc)
    have hsub : ball z r ⊆ sphereChartRegion c V :=
      fun _ ht => ⟨(hs ht).1, hcover.symm ▸ mem_iUnion.mpr ⟨N, (hs ht).2⟩⟩
    let f (n : ℕ) := u (n + N) ∘ e.symm
    have hball : D12Complex.IsDomain (ball z r) :=
      ⟨⟨z, mem_ball_self hr⟩, isOpen_ball, (convex_ball z r).isPreconnected⟩
    have hfh (n : ℕ) : HarmonicOn (ball z r) (f n) :=
      HarmonicRemovable.harmonicOn_mono ((hh (n + N)).2 c) isOpen_ball
        (fun _ ht => ⟨(hs ht).1, hU (Nat.le_add_left N n) (hs ht).2⟩)
    have hfmono (t : ℂ) (_ : t ∈ ball z r) : Monotone (fun n => f n t) :=
      fun i j hij => hm _ (Nat.add_le_add_right hij N)
    obtain ⟨k, hk, hkl⟩ :=
      (HarnackConvergence.bounded_iff_finite_limit (ball z r) f hball hfh hfmono z
        (mem_ball_self hr)).mp
        ⟨g (e.symm z), forall_mem_range.mpr (fun n => hb _ _ (hsub (mem_ball_self hr)).2)⟩
    have heq : EqOn k (L ∘ e.symm) (ball z r) := fun t ht =>
      tendsto_nhds_unique ((hkl {t} isCompact_singleton (singleton_subset_iff.mpr ht)).tendsto_at
        (mem_singleton t)) ((hpw _ (hsub ht).2).comp (tendsto_add_atTop_nat N))
    have hhK : closedBall z (r / 2) ⊆ ball z r := closedBall_subset_ball (by linarith)
    refine ⟨c, hc, r, hr, hsub, HarmonicRemovable.harmonicOn_congr hk heq, ?_⟩
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    let P := {n : ℕ | ∀ t ∈ closedBall z (r / 2), dist (L (e.symm t)) (u n (e.symm t)) < ε}
    suffices htail : Tendsto (fun n : ℕ => id (n + N)) atTop (𝓟 P) by
      exact tendsto_principal.mp ((tendsto_add_atTop_iff_nat N).mp htail)
    apply tendsto_principal.mpr
    change ∀ᶠ n in atTop, ∀ t ∈ closedBall z (r / 2), dist (L (e.symm t)) (f n t) < ε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hkl _ (isCompact_closedBall _ _) hhK)
      ε hε] with n hn t ht
    have hdt := hn t ht
    rw [heq (hhK ht)] at hdt
    exact hdt
  refine ⟨(Harmonic.sphereHarmonicLocal V L hV).mpr (fun y hy => ?_), ?_⟩
  · obtain ⟨c, hc, r, hr, hs, hharm, _⟩ := hlocal y hy
    exact ⟨c, hc, r, hr, hs, hharm⟩
  · apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε hε y hy
    obtain ⟨c, hc, r, hr, _, _, hconv⟩ := hlocal y hy
    let e := sphereCoordinate c
    let W := e.source ∩ e ⁻¹' closedBall (e y) (r / 2)
    have hW : W ∈ 𝓝 y := inter_mem ((coordinate_open c).mem_nhds hc)
      ((coordinate_continuousAt c y hc) (closedBall_mem_nhds _ (by positivity)))
    refine ⟨W, nhdsWithin_le_nhds hW, ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv ε hε] with n hn q hq
    have ht := hn (e q) hq.2
    change dist (L (e.symm (e q))) (u n (e.symm (e q))) < ε at ht
    rw [e.left_inv hq.1] at ht
    exact ht

private theorem logPole_of_sandwich {U V : Set S} {x : S} {g h f : S → ℝ}
    (hU : IsOpen U) (hx : x ∈ U) (hg : HasSphereLogPole U x g) (hh : HasSphereLogPole V x h)
    (hf : SphereHarmonicOn (V \ {x}) f)
    (hle : ∀ y ∈ U \ {x}, g y ≤ f y ∧ f y ≤ h y) :
    HasSphereLogPole V x f := by
  obtain ⟨c, hc, r, hr, hrV, H, hH, hHe⟩ := hh
  let e := sphereCoordinate c
  let z := e x
  obtain ⟨s, hs, hsU, G, hG, hGe⟩ := spherePoleInChart hU hx hg hc
  let t := min r s / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htR : closedBall z t ⊆ ball z r :=
    closedBall_subset_ball (by dsimp [t]; linarith [min_le_left r s])
  have htS : closedBall z t ⊆ ball z s :=
    closedBall_subset_ball (by dsimp [t]; linarith [min_le_right r s])
  obtain ⟨M, hM⟩ := (isCompact_closedBall z t).bddAbove_image
    ((hH.2.1.continuousOn.mono htR).abs.add (hG.2.1.continuousOn.mono htS).abs)
  have htf : ball z t \ {z} ⊆ sphereChartRegion c (V \ {x}) := by
    intro w hw
    have hwV := hrV (htR (ball_subset_closedBall hw.1))
    refine ⟨hwV.1, hwV.2, fun ee => hw.2 ?_⟩
    have he : e.symm w = x := ee
    change w = e x
    rw [← he, e.right_inv hwV.1]
  have hF : HarmonicOn (ball z t \ {z})
      (fun w => f (e.symm w) + Real.log ‖w - z‖) := by
    apply (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _
      (isOpen_ball.sdiff isClosed_singleton)).mpr
    intro w hw
    exact (harmonicAt_of_mem (hf.2 c) (htf hw)).add
      (HarmonicRemovable.harmonicAt_log_norm z w hw.2)
  have hb (w : ℂ) (hw : w ∈ ball z t \ {z}) :
      |f (e.symm w) + Real.log ‖w - z‖| ≤ M := by
    have hwC := ball_subset_closedBall hw.1
    have hlo := hGe ⟨htS hwC, hw.2⟩
    have hhi := hHe ⟨htR hwC, hw.2⟩
    have hbound := hle _ ⟨(hsU (htS hwC)).2, (htf hw).2.2⟩
    have h' := hM ⟨w, hwC, rfl⟩
    change |H w| + |G w| ≤ M at h'
    change G w = g (e.symm w) + Real.log ‖w - z‖ at hlo
    change H w = h (e.symm w) + Real.log ‖w - z‖ at hhi
    exact abs_le.mpr ⟨by linarith [neg_abs_le (G w), abs_nonneg (H w)],
      by linarith [le_abs_self (H w), abs_nonneg (G w)]⟩
  obtain ⟨F, hFh, hFe, _⟩ := HarmonicRemovable.bounded_harmonic_removable z t _ ht hF ⟨M, hb⟩
  exact ⟨c, hc, t, ht, fun _ hw => hrV (htR (ball_subset_closedBall hw)), F, hFh, hFe⟩

private theorem sphereGreenExhaustion_containing_pole
    (U : ℕ → Set S) (x : S) (hU : Monotone U) (hOpen : ∀ n, IsOpen (U n))
    (hx : x ∈ U 0) (hHyp : ∀ n, IsHyperbolic (U n))
    (hex : HasSphereGreen (⋃ n, U n) x) :
    TendstoLocallyUniformlyOn (fun n => sphereGreen (U n) x)
      (sphereGreen (⋃ n, U n) x) atTop (connectedComponentIn (⋃ n, U n) x \ {x}) := by
  let : LocallyConnectedSpace S := sphere_locallyConnected
  let V := ⋃ n, U n
  let C := connectedComponentIn V x
  let Cn (n : ℕ) := connectedComponentIn (U n) x
  let g := sphereGreen V x
  let u (n : ℕ) := sphereGreen (U n) x
  have hxU (n : ℕ) : x ∈ U n := hU (Nat.zero_le n) hx
  have hC : IsOpen C := (isOpen_iUnion hOpen).connectedComponentIn
  have hCn (n : ℕ) : IsOpen (Cn n) := (hOpen n).connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn (mem_iUnion.mpr ⟨0, hx⟩)
  have hcomp := component_exhaustion U hU hOpen hx
  have hs (n : ℕ) : HasSphereGreen (U n) x ∧ ∀ y, u n y ≤ g y :=
    sphereGreenMonotone (hHyp n) (subset_iUnion U n) (hxU n) hex
  have hm (y : S) : Monotone (fun n => u n y) := fun i j hij =>
    (sphereGreenMonotone (hHyp i) (hU hij) (hxU i) (hs j).1).2 y
  obtain ⟨hL, hconv⟩ := local_sphere_harnack_limit (hC.sdiff isClosed_singleton)
    (fun n => Cn n \ {x})
    (fun _ _ hij => sdiff_subset_sdiff_left (connectedComponentIn_mono x (hU hij)))
    (fun n => (hCn n).sdiff isClosed_singleton)
    (by rw [show C = ⋃ n, Cn n from hcomp, iUnion_sdiff])
    u g (fun n => (sphereGreen_isLeast (hs n).1).1.2.2.1) hm
    (fun n y _ => (hs n).2 y)
  let L (y : S) := ⨆ n, u n y
  have hbdd (y : S) : BddAbove (range (fun n => u n y)) :=
    ⟨g y, forall_mem_range.mpr (fun n => (hs n).2 y)⟩
  have hle (y : S) : L y ≤ g y := ciSup_le (fun n => (hs n).2 y)
  have hlow (n : ℕ) (y : S) : u n y ≤ L y := le_ciSup (hbdd y) n
  have hg := sphereGreen_isLeast hex
  have hp : HasSphereLogPole C x L :=
    logPole_of_sandwich (hCn 0) (mem_connectedComponentIn hx)
      (sphereGreen_isLeast (hs 0).1).1.2.2.2.1 hg.1.2.2.2.1 hL
      (fun y _ => ⟨hlow 0 y, hle y⟩)
  have hpos : IsSpherePositiveGreen C x L := by
    refine ⟨hC, hxC, hL, hp, fun y hy => ?_⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcomp ▸ (show y ∈ connectedComponentIn V x from hy.1))
    exact ((sphereGreen_isLeast (hs n).1).1.2.2.2.2 y ⟨hn, hy.2⟩).trans_le (hlow n y)
  have he : EqOn L g (C \ {x}) := fun y hy => le_antisymm (hle y) (hg.2 L hpos y hy)
  exact hconv.congr_right he


private theorem disk_cover_omits_three {U : Set S} {p : ℂ → S}
    (hp : IsPlaneSphereHolomorphicCover unitDisk U p) : LoopSeparationSpec.OmitsThree U := by
  classical
  by_contra h
  obtain ⟨a, b, hab, hU⟩ : ∃ a b : S, a ≠ b ∧ ∀ z, z ≠ a → z ≠ b → z ∈ U := by
    by_cases ha : ∃ a : S, a ∉ U
    · obtain ⟨a, ha⟩ := ha
      by_cases hb : ∃ b : S, b ∉ U ∧ b ≠ a
      · obtain ⟨b, hb, hba⟩ := hb
        exact ⟨a, b, hba.symm, fun z hza hzb =>
          by_contra fun hz => h ⟨a, ha, b, hb, z, hz, hba.symm, hza.symm, hzb.symm⟩⟩
      · obtain ⟨b, hba⟩ := exists_ne a
        exact ⟨a, b, hba.symm, fun z hza _ => by_contra fun hz => hb ⟨z, hz, hza⟩⟩
    · exact ⟨sphereInfty, sphereFinite 0, OnePoint.infty_ne_coe _, fun z _ _ =>
        by_contra fun hz => ha ⟨z, hz⟩⟩
  let : Infinite S := Infinite.of_injective DiskSpec.sphereFinite OnePoint.coe_injective
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({a, b} : Finset S)
  have hca : c ≠ a := fun he => hc (by simp [he])
  have hcb : c ≠ b := fun he => hc (by simp [he])
  let M := Mobius.normalizedCoefficients a c b
  have hM : Mobius.Regular M :=
    Mobius.normalizedCoefficients_regular a c b hca.symm hab hcb
  obtain ⟨ha0, _, hbi⟩ := Mobius.crossRatio_normalizes a c b hca.symm hab hcb
  let N := Mobius.inverseCoefficients M
  have hN := Mobius.regular_inverseCoefficients M hM
  have hInv := (Mobius.mobiusMap_inverse M hM).2
  let F : ℂ → S := Mobius.mobiusMap N ∘ (D12Complex.sphereFinite ∘ Complex.exp)
  have hF : GermSpec.Holomorphic (M := .plane) (N := .sphere) univ F :=
    Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      (FiniteSphericalLimits.finite_holomorphic_lift
        ⟨isOpen_univ, fun z _ => Complex.differentiableAt_exp⟩)
      (Mobius.mobiusMap_holomorphic N hN) (fun _ _ => trivial)
  have hfU : MapsTo F univ U := by
    intro z _
    apply hU
    · intro he
      have hh := congrArg (Mobius.mobiusMap M) he
      change Mobius.mobiusMap M (Mobius.mobiusMap N (D12Complex.sphereFinite (Complex.exp z))) =
        Mobius.mobiusMap M a at hh
      rw [hInv _, show Mobius.mobiusMap M a = _ from ha0] at hh
      exact Complex.exp_ne_zero z (OnePoint.coe_injective hh)
    · intro he
      have hh := congrArg (Mobius.mobiusMap M) he
      change Mobius.mobiusMap M (Mobius.mobiusMap N (D12Complex.sphereFinite (Complex.exp z))) =
        Mobius.mobiusMap M b at hh
      rw [hInv _, show Mobius.mobiusMap M b = _ from hbi] at hh
      exact OnePoint.coe_ne_infty _ hh
  obtain ⟨v, hv, hvF⟩ := cover_has_preimage hp (hfU (mem_univ 0))
  let : ContractibleSpace (univ : Set ℂ) := convex_univ.contractibleSpace univ_nonempty
  have hs : IsSimplyConnected (univ : Set ℂ) :=
    show SimplyConnectedSpace (univ : Set ℂ) from inferInstance
  obtain ⟨g, hg, hgD, _, hpg, _⟩ :=
    Lift.pointed_holomorphic_lift (A := .plane) (E := .plane) (B := .sphere)
      hs hp hF hfU (mem_univ 0) hv hvF
  have hbound : Bornology.IsBounded (range g) :=
    (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset (by
      rintro _ ⟨z, rfl⟩
      exact hgD (mem_univ z))
  have hconst : g 0 = g 1 :=
    (show Differentiable ℂ g from fun z => hg.2 z (mem_univ z)).apply_eq_apply_of_bounded hbound 0 1
  have he : F 0 = F 1 :=
    (hpg (mem_univ 0)).symm.trans ((congrArg p hconst).trans (hpg (mem_univ 1)))
  have hexp := OnePoint.coe_injective ((Mobius.mobiusMap_inverse M hM).2 |>.injective
    (show Mobius.mobiusMap N (D12Complex.sphereFinite (Complex.exp 0)) =
      Mobius.mobiusMap N (D12Complex.sphereFinite (Complex.exp 1)) from he))
  have hreal := congrArg Complex.re hexp
  rw [Complex.exp_zero, ← Complex.ofReal_one, ← Complex.ofReal_exp] at hreal
  exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne hreal

/-- Open subsets inherit hyperbolicity, even when the ambient set is disconnected. -/
private theorem hyperbolicOfSubset {U V : Set S} (hU : IsOpen U) (hUV : U ⊆ V)
    (hV : IsHyperbolic V) : IsHyperbolic U := by
  let : LocallyConnectedSpace S := sphere_locallyConnected
  refine ⟨hU, fun x hx => ?_⟩
  obtain ⟨p, hp⟩ := hV.2 x (hUV hx)
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := disk_cover_omits_three hp.2.1
  have hsub := connectedComponentIn_mono x hUV
  let W := connectedComponentIn U x
  have hxW : x ∈ W := mem_connectedComponentIn hx
  have hWC : IsConnected W := isConnected_connectedComponentIn_iff.mpr hx
  obtain ⟨q, hq⟩ := exists_pointed_disk_cover W hU.connectedComponentIn hWC
    ⟨a, fun hh => ha (hsub hh), b, fun hh => hb (hsub hh), c, fun hh => hc (hsub hh),
      hab, hac, hbc⟩ x hxW
  exact ⟨q, hx, by simpa only [hWC.2.connectedComponentIn hxW] using hq.2.1, hq.2.2⟩


theorem sphereGreenMonotoneOfAmbient : PotentialSpec.sphereGreenMonotoneOfAmbient := by
  intro U V x hU hV hUV hx hg
  exact sphereGreenMonotone (hyperbolicOfSubset hU hUV hV) hUV hx hg

theorem sphereGreenExhaustion : PotentialSpec.sphereGreenExhaustion := by
  intro U x hU hOpen hHyp hG
  let V := ⋃ n, U n
  have hHypU (n : ℕ) : IsHyperbolic (U n) :=
    hyperbolicOfSubset (hOpen n) (subset_iUnion U n) hHyp
  have hExists (n : ℕ) (hx : x ∈ U n) : HasSphereGreen (U n) x :=
    (sphereGreenMonotone (hHypU n) (subset_iUnion U n) hx hG).1
  refine ⟨hExists, fun y i j hij => ?_, ?_⟩
  · by_cases hxi : x ∈ U i
    · exact (sphereGreenMonotone (hHypU i) (hU hij) hxi (hExists j (hU hij hxi))).2 y
    · change sphereGreen (U i) x y ≤ sphereGreen (U j) x y
      have hzero : y ∉ connectedComponentIn (U i) x \ {x} := by
        rw [connectedComponentIn_eq_empty hxi, empty_sdiff]
        exact notMem_empty _
      rw [sphereGreen_eq_zero hzero]
      exact green_nonnegative (U j) x y
  · obtain ⟨N, hN⟩ := mem_iUnion.mp hG.2.1
    let W (n : ℕ) := U (n + N)
    have hW : (⋃ n, W n) = V := by
      apply Subset.antisymm
      · exact iUnion_subset (fun n => subset_iUnion U (n + N))
      · apply iUnion_subset
        intro n
        exact (hU (Nat.le_add_right n N)).trans (subset_iUnion W n)
    have htail := sphereGreenExhaustion_containing_pole W x
      (fun _ _ hij => hU (Nat.add_le_add_right hij N))
      (fun n => hOpen (n + N)) (by simpa [W] using hN)
      (fun n => hHypU (n + N)) (by rwa [hW])
    rw [hW] at htail
    apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε hε y hy
    obtain ⟨T, hT, hconv⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp htail ε hε y hy
    refine ⟨T, hT, ?_⟩
    let P := {n : ℕ | ∀ z ∈ T, dist (sphereGreen V x z) (sphereGreen (U n) x z) < ε}
    have htail' : Tendsto (fun n : ℕ => id (n + N)) atTop (𝓟 P) :=
      tendsto_principal.mpr hconv
    exact tendsto_principal.mp ((tendsto_add_atTop_iff_nat N).mp htail')

end YeChenII
