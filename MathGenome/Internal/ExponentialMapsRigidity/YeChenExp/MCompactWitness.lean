import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCompactWitness
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MTrapped
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FiniteArea
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Lebesgue
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MNonradial
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Normal
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MEndpointInjective
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Module.Connected

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MTrapped
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.Base (planeArea)
open Specs.YeChenExp.MEndpoint (endpointLimitSet)
open Specs.YeChenExp.MCompactSetup (CompactData IsPlanarDensityPoint RecurrentAt)

private theorem return_sequence {h : ℂ → ℂ} {x : ℂ} (hr : RecurrentAt h x) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
      Tendsto (fun k => h^[n k] x) atTop (𝓝 x) := by
  choose n hn hh using fun k : ℕ => hr (1 / ((k : ℝ) + 1)) (by positivity) k
  refine ⟨n, tendsto_atTop_mono hn tendsto_id, Metric.tendsto_atTop.mpr ?_⟩
  have hlim : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_atTop_add_const_right _ 1)
      tendsto_natCast_atTop_atTop)
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const hε)
  exact ⟨N, fun k hk => (Metric.mem_ball.mp (hh k)).trans (hN k hk)⟩

private theorem field_support_nullMeasurable {μ : ℂ → ℂ} {S : Set ℂ}
    (hμ : Specs.YeChenExp.Field.LineFieldOn S μ) :
    NullMeasurableSet {z | ‖μ z‖ = 1} planeArea := by
  exact hμ.1.norm.nullMeasurableSet_preimage (measurableSet_singleton (1 : ℝ))

/-- The trapped field yields positive field area in the endpoint set at half
the trapping threshold, using recurrence inside the trapping neighborhood. -/
theorem trapped_endpoint_positive
    (htrap : Specs.YeChenExp.MTrapped.exists_trapped_field_set_type)
    (lam : ℂ) (μ : ℂ → ℂ) (hs : Specs.YeChenExp.Standing.Standing_value lam μ)
    (hfail : ¬ ∀ᵐ x ∂planeArea, ‖μ x‖ = 1 →
      MapClusterPt (0 : ℂ) atTop (fun j : ℕ => (f lam)^[j] x)) :
    ∃ c : ℝ, 0 < c ∧ c < 1 / 4 ∧
      0 < planeArea (endpointLimitSet lam (c / 2) ∩ {z | ‖μ z‖ = 1}) := by
  obtain ⟨c, N, A, O, hc, hc', hN, _, _, _, _, _, _, hO, hbO, _, hmin, hinj, hpos⟩ :=
    htrap lam μ hs hfail
  let B : Set ℂ := ⋂ j : ℕ, ((f lam)^[j]) ⁻¹' O
  let E : Set ℂ := {z | ‖μ z‖ = 1} \ N
  have hcont : Continuous (f lam) := continuous_iff_continuousAt.mpr
    fun x => (hasDerivAt_f lam x).continuousAt
  have hB : MeasurableSet B :=
    MeasurableSet.iInter fun j =>
      hO.measurableSet.preimage (hcont.iterate j).measurable
  have hBE : NullMeasurableSet (B ∩ E) planeArea :=
    hB.nullMeasurableSet.inter ((field_support_nullMeasurable hs.2.2.2.1).diff
      (NullMeasurableSet.of_null hN))
  have hb (x : ℂ) (hx : x ∈ B) (j : ℕ) : (f lam)^[j] x ∈ O :=
    (mem_iInter.mp hx) j
  have hBO : B ⊆ O := fun x hx => by simpa using hb x hx 0
  have hmap : MapsTo (f lam) B B := by
    intro x hx
    exact mem_iInter.mpr fun j => by
      simpa only [mem_preimage, iterate_succ_apply] using hb x hx (j + 1)
  have hrec := ae_forward_recurrent hs.1 hs.2.1 B hB hmap (hinj.mono hBO)
  have htyp := ae_field_nonradial lam hs.1 μ hs.2.2.2
  have hsub : ∀ᵐ x ∂planeArea.restrict (B ∩ E),
      x ∈ endpointLimitSet lam (c / 2) ∩ {z | ‖μ z‖ = 1} := by
    filter_upwards [ae_restrict_mem₀ hBE,
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hrec,
      ae_restrict_of_ae htyp] with x hx hrecx htypx
    have hμx : ‖μ x‖ = 1 := hx.2.1
    refine ⟨?_, hμx⟩
    have hr : RecurrentAt (f lam) x := by
      intro r hr k
      obtain ⟨j, hj, hjx⟩ := hrecx _ (Metric.ball_mem_nhds x hr) k
      exact ⟨j, hj.le, hjx⟩
    obtain ⟨n, hn, hxlim⟩ := return_sequence hr
    have hbounded : Bornology.IsBounded (range fun k => (f lam)^[n k] x) :=
      hbO.subset (range_subset_iff.mpr fun k => hb x hx.1 (n k))
    have hrad := (htypx hμx).2.2.2.2.2 n hn hbounded
    refine ⟨fun _ => x, n, hn, ?_, hrad.2, hxlim⟩
    apply le_liminf_of_le
    · obtain ⟨R, hR⟩ := (isBounded_iff_forall_norm_le.mp hbO)
      apply isCoboundedUnder_ge_of_le atTop (x := R)
      intro k
      exact (Finset.inf'_le _ (Finset.mem_Iic.mpr
        (Nat.zero_le (n k)))).trans (hR x (hBO hx.1))
    · exact Eventually.of_forall fun k => Finset.le_inf' Finset.nonempty_Iic _ fun j _ =>
        (show c / 2 < ‖(f lam)^[j] x‖ from hmin (hb x hx.1 j)).le
  obtain ⟨P, hP, hPm, _, hPpos, hPsub⟩ :=
    exists_positive_compact_subset (B ∩ E) _ hBE hpos hsub
  exact ⟨c, hc, hc', hPpos.trans_le (measure_mono hPsub)⟩

private theorem no_bounded_iterates_on_open {lam : ℂ} (hJ : J lam = univ)
    {V : Set ℂ} (hV : IsOpen V) (hne : V.Nonempty)
    (M : ℝ) (hM : ∀ n : ℕ, ∀ z ∈ V, ‖(f lam)^[n] z‖ ≤ M) : False := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV z hz
  have hd : D12Complex.IsDomain (Metric.ball z r) :=
    ⟨⟨z, Metric.mem_ball_self hr⟩, Metric.isOpen_ball, (convex_ball z r).isPreconnected⟩
  have hn := normal_of_locally_bounded (Metric.ball z r) (range fun n : ℕ => (f lam)^[n])
    hd (by
      rintro _ ⟨n, rfl⟩
      exact ⟨Metric.isOpen_ball, fun x _ => (hasDerivAt_iterate lam n x).differentiableAt⟩)
    (by
      intro L _ hL
      refine ⟨max M 0, le_max_right _ _, ?_⟩
      rintro _ ⟨n, rfl⟩ x hx
      exact (hM n x (hrV (hL hx))).trans (le_max_left _ _))
  have hzF : z ∈ Specs.YeChenExp.Julia.Fatou lam := by
    refine ⟨z, r, Metric.mem_ball_self hr, ?_⟩
    change D12Complex.SphericalCompleteness.SphericallyNormal (Metric.ball z r)
      (range fun n : ℕ => D12Complex.sphereFinite ∘ (f lam)^[n])
    change D12Complex.SphericalCompleteness.SphericallyNormal (Metric.ball z r)
      ((fun g : ℂ → ℂ => D12Complex.sphereFinite ∘ g) '' (range fun n : ℕ => (f lam)^[n])) at hn
    rw [← range_comp] at hn
    exact hn
  have hzJ : z ∈ J lam := hJ.symm ▸ mem_univ z
  exact hzJ hzF

private theorem frontier_compl_component_subset {K : Set ℂ} (hK : IsClosed K)
    {x : ℂ} (hx : x ∈ Kᶜ) : frontier (connectedComponentIn Kᶜ x) ⊆ K := by
  have hopen := hK.isOpen_compl.connectedComponentIn (x := x)
  rw [frontier, hopen.interior_eq]
  intro z hz
  by_contra hzk
  let w : (Kᶜ : Set ℂ) := ⟨x, hx⟩
  let v : (Kᶜ : Set ℂ) := ⟨z, hzk⟩
  have hcl : (v : ℂ) ∈ closure ((Subtype.val : (Kᶜ : Set ℂ) → ℂ) '' connectedComponent w) := by
    rw [← connectedComponentIn_eq_image hx]
    exact hz.1
  have hv : v ∈ connectedComponent w :=
    Topology.IsInducing.subtypeVal.isClosed_iff'.mp isClosed_connectedComponent v hcl
  apply hz.2
  rw [connectedComponentIn_eq_image hx]
  exact mem_image_of_mem Subtype.val hv

private theorem invariant_compact_geometry {lam : ℂ} (hJ : J lam = univ)
    {K : Set ℂ} (hK : IsCompact K) (hmap : MapsTo (f lam) K K) :
    interior K = ∅ ∧ IsConnected Kᶜ := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  have hb n z (hz : z ∈ K) : ‖(f lam)^[n] z‖ ≤ M :=
    hM _ (hmap.iterate n hz)
  constructor
  · by_contra h
    exact no_bounded_iterates_on_open hJ isOpen_interior (nonempty_iff_ne_empty.mpr h) M
      (fun n z hz => hb n z (interior_subset hz))
  have hunbounded (x : ℂ) (hx : x ∈ Kᶜ) :
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ x) := by
    intro hbD
    exact no_bounded_iterates_on_open hJ hK.isClosed.isOpen_compl.connectedComponentIn
      ⟨x, mem_connectedComponentIn hx⟩ M (fun n z hz =>
        Complex.norm_le_of_forall_mem_frontier_norm_le hbD
          (show Differentiable ℂ ((f lam)^[n]) from fun a =>
            (hasDerivAt_iterate lam n a).differentiableAt).diffContOnCl
          (fun a ha => hb n a (frontier_compl_component_subset hK.isClosed hx ha))
          (subset_closure hz))
  let x : ℂ := (max M 0 + 1 : ℝ)
  have hx : x ∈ Kᶜ := by
    intro hxK
    have hle := hM x hxK
    dsimp [x] at hle
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
    linarith [le_max_left M 0]
  have hall : connectedComponentIn Kᶜ x = Kᶜ := by
    apply (connectedComponentIn_subset _ _).antisymm
    intro y hy
    let R := max M (max ‖x‖ ‖y‖) + 1
    have hMR : M < R := by dsimp [R]; linarith [le_max_left M (max ‖x‖ ‖y‖)]
    have hRx : ‖x‖ ≤ R := by
      dsimp [R]
      linarith [le_max_left ‖x‖ ‖y‖, le_max_right M (max ‖x‖ ‖y‖)]
    have hRy : ‖y‖ ≤ R := by
      dsimp [R]
      linarith [le_max_right ‖x‖ ‖y‖, le_max_right M (max ‖x‖ ‖y‖)]
    have hsphere : IsPreconnected (Metric.sphere (0 : ℂ) R) :=
      (isConnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
        0 (norm_nonneg x |>.trans hRx)).2
    have hsphereK : Metric.sphere (0 : ℂ) R ⊆ Kᶜ := by
      intro u hu huK
      rw [Metric.mem_sphere, dist_zero_right] at hu
      exact hMR.not_ge (hu ▸ hM u huK)
    have hhit (v : ℂ) (hv : v ∈ Kᶜ) (hvR : ‖v‖ ≤ R) :
        ∃ u ∈ connectedComponentIn Kᶜ v, u ∈ Metric.sphere (0 : ℂ) R := by
      obtain ⟨w, hw, hwR⟩ := not_forall.mp (show ¬ ∀ w ∈ connectedComponentIn Kᶜ v,
         ‖w‖ ≤ R from fun h => hunbounded v hv (isBounded_iff_forall_norm_le.mpr ⟨R, h⟩))
        |>.imp (fun w h => not_imp.mp h)
      obtain ⟨u, hu, huR⟩ := isPreconnected_connectedComponentIn.intermediate_value
        (mem_connectedComponentIn hv) hw continuous_norm.continuousOn ⟨hvR, le_of_not_ge hwR⟩
      exact ⟨u, hu, by simpa [Metric.mem_sphere, dist_zero_right] using huR⟩
    obtain ⟨a, ha, haS⟩ := hhit x hx hRx
    obtain ⟨b, hb', hbS⟩ := hhit y hy hRy
    have hbA := hsphere.subset_connectedComponentIn haS hsphereK hbS
    have hbX : b ∈ connectedComponentIn Kᶜ x := connectedComponentIn_eq ha ▸ hbA
    rw [connectedComponentIn_eq hbX, ← connectedComponentIn_eq hb']
    exact mem_connectedComponentIn hy
  rw [← hall]
  exact isConnected_connectedComponentIn_iff.mpr hx

private theorem inverse_of_injOn_open {lam : ℂ} (hlam : lam ≠ 0)
    {U : Set ℂ} (hU : IsOpen U) (hinj : InjOn (f lam) U) :
    ∃ g, D12Complex.BiholomorphicPair U (f lam '' U) (f lam) g := by
  let g := invFunOn (f lam) U
  have hleft : LeftInvOn g (f lam) U := hinj.leftInvOn_invFunOn
  have hsurj : SurjOn (f lam) U (f lam '' U) := subset_rfl
  have hright : RightInvOn g (f lam) (f lam '' U) := hsurj.rightInvOn_invFunOn
  have hopen : IsOpenMap (f lam) :=
    isOpenMap_of_hasStrictDerivAt (fun z => (Complex.hasStrictDerivAt_exp z).const_mul lam)
      (f_ne_zero hlam)
  have hV := hopen U hU
  have hg := (hopen.domRestrict hU).continuousOn_image_of_leftInvOn hleft
  refine ⟨g, ⟨hU, fun z _ => (hasDerivAt_f lam z).differentiableAt⟩,
    ⟨hV, ?_⟩, mapsTo_image _ _, ?_, hleft, hright⟩
  · intro y hy
    exact (HasDerivAt.of_local_left_inverse
      (hg.continuousAt (hV.mem_nhds hy)) (hasDerivAt_f lam (g y)) (f_ne_zero hlam _)
      (Filter.Eventually.mono (hV.mem_nhds hy) fun _ hz => hright hz)).differentiableAt
  · rintro _ ⟨z, hz, rfl⟩
    simpa only [hleft hz] using hz

private theorem field_locally_integrable {μ : ℂ → ℂ} {S : Set ℂ}
    (hμ : Specs.YeChenExp.Field.LineFieldOn S μ) : LocallyIntegrable μ planeArea := by
  obtain ⟨hm, E, _, _, _, hnorm⟩ := hμ
  have hbound : ∀ᵐ z ∂planeArea, ‖μ z‖ ≤ 1 := hnorm.mono fun z hz => by
    change ‖μ z‖ = _ at hz
    rw [hz]
    exact indicator_le_self' (fun _ _ => zero_le_one) z
  exact locallyIntegrable_iff.mpr fun L hL =>
    IntegrableOn.of_bound hL.measure_lt_top hm.aestronglyMeasurable.restrict 1
      (ae_restrict_of_ae hbound)

private theorem ae_planar_density_point {K : Set ℂ} (hK : NullMeasurableSet K planeArea) :
    ∀ᵐ x ∂planeArea.restrict K, IsPlanarDensityPoint K x := by
  filter_upwards [ae_density_one K hK] with x hx
  have hlim := ENNReal.tendsto_ofReal hx
  rw [ENNReal.ofReal_one] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hvol : planeArea (Metric.ball x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
    rw [show planeArea (Metric.ball x r) = volume (Metric.ball x r) from rfl,
      Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le,
      ENNReal.ofReal_pow hr.le, mul_comm, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  change ENNReal.ofReal (planeArea.real (K ∩ Metric.ball x r) / (Real.pi * r ^ 2)) = _
  rw [ENNReal.ofReal_div_of_pos (by positivity), Measure.real,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by rw [hvol]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)), hvol]

private theorem inverse_iterate_on_compact {lam : ℂ} {K U : Set ℂ}
    (hKU : K ⊆ U) (hbij : BijOn (f lam) K K) {g : ℂ → ℂ}
    (hleft : LeftInvOn g (f lam) U) (x : K) (n : ℕ) :
    (g^[n]) (x : ℂ) = (((hbij.equiv (f lam)).symm^[n]) x : K) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    let y := ((hbij.equiv (f lam)).symm^[n]) x
    let z := (hbij.equiv (f lam)).symm y
    have he : f lam (z : ℂ) = (y : ℂ) :=
      congrArg Subtype.val ((hbij.equiv (f lam)).apply_symm_apply y)
    change g (y : ℂ) = (z : ℂ)
    rw [← he, hleft (hKU z.property)]

/-- Assemble the marked compact data from the endpoint properties established
in the preceding portion of the source. -/
theorem compact_field_data_of_invariant_set
    {lam : ℂ} {μ : ℂ → ℂ} (hs : Specs.YeChenExp.Standing.Standing_value lam μ)
    {K U : Set ℂ} (hK : IsCompact K) (himage : f lam '' K = K)
    (haper : ∀ p z, z ∈ K → ¬ PeriodicPoint lam p z)
    (hU : IsOpen U) (hbU : Bornology.IsBounded U) (hKU : K ⊆ U)
    (hinj : InjOn (f lam) U) (hpos : 0 < planeArea (K ∩ {z | ‖μ z‖ = 1})) :
    ∃ d : CompactData lam μ, d.K = K := by
  have hbij : BijOn (f lam) K K :=
    ⟨image_subset_iff.mp himage.subset, hinj.mono hKU, himage.symm.subset⟩
  obtain ⟨hint, hcompl⟩ := invariant_compact_geometry hs.2.1 hK hbij.mapsTo
  obtain ⟨g, hg⟩ := inverse_of_injOn_open hs.1 hU hinj
  have hforward := ae_forward_recurrent hs.1 hs.2.1 K hK.measurableSet hbij.mapsTo hbij.injOn
  have hback := ae_backward_recurrent hs.1 hs.2.1 K hK.measurableSet hbij
  have hdensity := ae_planar_density_point hK.measurableSet.nullMeasurableSet
  have hloc := field_locally_integrable hs.2.2.2.1
  have hLebesgue := ae_lebesgue_point μ hloc
  let E : Set ℂ := K ∩ {z | ‖μ z‖ = 1}
  have hE : NullMeasurableSet E planeArea :=
    hK.measurableSet.nullMeasurableSet.inter (field_support_nullMeasurable hs.2.2.2.1)
  have hm : planeArea.restrict E ≤ planeArea.restrict K :=
    Measure.restrict_mono inter_subset_left le_rfl
  have : NeBot (ae (planeArea.restrict E)) := ae_restrict_neBot.mpr hpos.ne'
  obtain ⟨x, hx, hfx, hgx, hdx, hlx⟩ := (show ∀ᵐ x ∂planeArea.restrict E,
      x ∈ E ∧ RecurrentAt (f lam) x ∧ RecurrentAt g x ∧
        IsPlanarDensityPoint K x ∧ Specs.YeChenExp.Field.IsLebesguePoint μ x from by
    filter_upwards [ae_restrict_mem₀ hE, ae_mono hm hforward, ae_mono hm hback,
      ae_mono hm hdensity, ae_restrict_of_ae hLebesgue] with x hx hf hb hd hl
    refine ⟨hx, ?_, ?_, hd, ⟨⟨1, zero_lt_one, ?_⟩, hl⟩⟩
    · intro r hr N
      obtain ⟨j, hj, hmem⟩ := hf _ (Metric.ball_mem_nhds x hr) N
      exact ⟨j, hj.le, hmem⟩
    · intro r hr N
      obtain ⟨j, hj, hmem⟩ := hb hx.1 _ (Metric.ball_mem_nhds x hr) N
      exact ⟨j, hj.le, (inverse_iterate_on_compact hKU hbij hg.2.2.2.2.1 ⟨x, hx.1⟩ j).symm ▸
        hmem⟩
    · exact (hloc.integrableOn_isCompact (isCompact_closedBall x 1)).mono_set
        Metric.ball_subset_closedBall).exists
  exact ⟨⟨hs, K, hK, hint, hcompl, himage, haper, U, hbU, hKU, g, hg,
    x, hx.1, hfx, hgx, hdx, hlx, hx.2⟩, rfl⟩

/-- The compact witness follows from the trapped-set result and the endpoint
theorems at half the trapping threshold. -/
theorem exists_compact_field_witness_conditional
    (htrap : Specs.YeChenExp.MTrapped.exists_trapped_field_set_type) :
    Specs.YeChenExp.MCompactWitness.exists_compact_field_witness_type := by
  intro lam μ hs hfail
  obtain ⟨c, hc, hc', hpos⟩ := trapped_endpoint_positive htrap lam μ hs hfail
  have hhalf : 0 < c / 2 := half_pos hc
  have hhalf' : c / 2 < 1 / 4 := by linarith
  have hlam := hs.1
  have hJulia := hs.2.1
  have hrep := hs.2.2.1
  have hK := endpointLimitSet_compact lam (c / 2) hlam hJulia hrep hhalf hhalf'
  have himage := endpointLimitSet_image_eq lam (c / 2) hlam hJulia hrep hhalf hhalf'
  have haper : ∀ p z, z ∈ endpointLimitSet lam (c / 2) → ¬ PeriodicPoint lam p z := by
    intro p z hz
    exact (endpointLimitSet_aperiodic_recurrent lam (c / 2) hlam hJulia hrep hhalf hhalf' z hz).1 p
  obtain ⟨U, hU, hbU, hKU, hinj⟩ :=
    endpointLimitSet_injective_neighborhood lam (c / 2) hlam hJulia hrep hhalf hhalf'
  obtain ⟨d, hd⟩ :=
    compact_field_data_of_invariant_set hs hK himage haper hU hbU hKU hinj hpos
  exact ⟨c, hc, hc', d, hd, hd.symm ▸ hpos⟩

end YeChenExp

theorem _root_.«YeChenExp».«exists_compact_field_witness» : _root_.«Specs».«YeChenExp».«MCompactWitness».«exists_compact_field_witness_type» :=
  @_root_.«YeChenExp».«exists_compact_field_witness_conditional» (@_root_.«YeChenExp».«exists_trapped_field_set»)
