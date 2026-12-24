import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiShrinkInverse
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseRepelling
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.GeomDistortion
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.Montel

noncomputable section

set_option linter.style.haveILetI false

open Filter Set
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)
open D12Complex.Mobius

namespace YeChenII

open GermSpec CompactConvergenceSpec HiShrinkInverseSpec LimitSpec
open private sphericalSpace sphericalSpace_dist chart_pullback_holomorphic
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private affine_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Rescaling
open private iterate_mem_of_preimage from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Julia
open private orbit_step cycle_is_finite sphere_dist_pos sphere_dist_symm from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract
open private componentwiseNonconstant_of_injOn degree_one_of_injOn localCoverage pointwise_tendsto
  inverse_holomorphic compact_convergence_complex
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private holomorphic_restrict chart_open holomorphic_id from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private iterate_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private rat_componentwiseNonconstant from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram

private theorem physical_zero (c : SphereCoordinate) (v : UnitPhase) (p : S)
    (hp : p ∈ (sphereCoordinate c).source) (s : ℝ) : A c v p s 0 = p := by
  change rotationAt c v p (sphereFinite ((s : ℂ) * 0)) = p
  rw [mul_zero]
  exact rotationAt_center c v p hp

private theorem physical_inj (c : SphereCoordinate) (v : UnitPhase) (p : S)
    {s : ℝ} (hs : 0 < s) : Function.Injective (A c v p s) := by
  intro a b hab
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne')
  exact D12Complex.sphereFinite_injective ((rotationAt_isometry c v p).1.injective hab)

private theorem physical_holo (c : SphereCoordinate) (v : UnitPhase) (p : S) (s : ℝ) :
    Holomorphic (M := .plane) (N := .sphere) univ (A c v p s) := by
  obtain ⟨M, hM, hrot⟩ := rotationAt_mobius c v p
  have hT : Holomorphic (M := .plane) (N := .sphere) univ
      (rotationAt c v p ∘ sphereFinite) := by
    rw [hrot]
    exact chart_pullback_holomorphic (M := .sphere) (U := univ) (B := univ)
      .finite isOpen_univ (by rfl) (mapsTo_univ _ _) (mobiusMap_holomorphic M hM)
  change Holomorphic (M := .plane) (N := .sphere) univ
    (fun z => rotationAt c v p (sphereFinite ((s : ℂ) * z)))
  simpa only [Function.comp_def, zero_add] using (Germs.holomorphic_comp
    (affine_holomorphic 0 (s : ℂ)) hT (mapsTo_univ _ _))

private theorem finite_holo : Holomorphic (M := .plane) (N := .sphere) univ sphereFinite :=
  chart_pullback_holomorphic (M := .sphere) (U := univ) (B := univ)
    .finite isOpen_univ (by rfl) (mapsTo_univ _ _) holomorphic_id

private theorem physical_deriv (c : SphereCoordinate) (v : UnitPhase) (p : S)
    {s : ℝ} (hs : 0 < s) : planeSphericalDeriv (A c v p s) 0 = s := by
  have ht : GermSpec.Holomorphic (M := .plane) (N := .sphere) univ (A c v p s) :=
    physical_holo c v p s
  have hz : GermSpec.Holomorphic (M := .plane) (N := .sphere) univ
      (sphereFinite ∘ fun z : ℂ => (s : ℂ) * z) := by
    simpa only [zero_add] using (Germs.holomorphic_comp
      (affine_holomorphic 0 (s : ℂ)) finite_holo (mapsTo_univ _ _))
  have htlim := Germs.derivative_norm_distance_limit ht (mem_univ (0 : ℂ))
  have hzlim := Germs.derivative_norm_distance_limit hz (mem_univ (0 : ℂ))
  have heq : (fun z : ℂ => sphericalDist (A c v p s z) (A c v p s 0) / dist z 0) =
      (fun z : ℂ => sphericalDist (sphereFinite ((s : ℂ) * z))
        (sphereFinite ((s : ℂ) * 0)) / dist z 0) := by
    funext z
    rw [show A c v p s z = rotationAt c v p (sphereFinite ((s : ℂ) * z)) from rfl,
      show A c v p s 0 = rotationAt c v p (sphereFinite ((s : ℂ) * 0)) from rfl,
      show sphericalDist _ _ = _ from (rotationAt_isometry c v p).2 _ _]
  change Tendsto (fun z => sphericalDist (A c v p s z) (A c v p s 0) / dist z 0)
    _ (𝓝 (planeSphericalDeriv (A c v p s) 0)) at htlim
  rw [heq] at htlim
  have h := tendsto_nhds_unique htlim hzlim
  change planeSphericalDeriv (A c v p s) 0 = _ at h
  rw [h]
  change D12Complex.SphericalDerivative.sphericalDeriv
    (sphereFinite ∘ fun z : ℂ => (s : ℂ) * z) 0 = s
  rw [D12Complex.SphericalDerivative.sphericalDeriv_scalar]
  simp [D12Complex.SphericalDerivative.scalarDensity, abs_of_pos hs]

private theorem sphericalDisk_center {p : S} {r : ℝ} (hr : 0 < r) :
    p ∈ sphericalDisk p r := by
  letI := sphericalSpace
  change sphericalDist p p < r
  rw [← sphericalSpace_dist, dist_self]
  exact hr

private theorem physical_mapsTo {c : SphereCoordinate} {v : UnitPhase} {p : S}
    (hp : p ∈ (sphereCoordinate c).source) {B s : ℝ} (hs : 0 < s) :
    MapsTo (A c v p s) (disk 0 (1 / B)) (sphericalDisk p (s / B)) := by
  intro z hz
  change DiskSpec.sphericalDist p (DiskSpec.A c v p s z) < s / B
  rw [physicalChart_dist c v p hp s hs]
  have hz' : ‖z‖ < 1 / B := by simpa [disk, DiskSpec.disk, Metric.mem_ball, dist_eq_norm] using hz
  exact (Real.arctan_le_self (mul_nonneg hs.le (norm_nonneg _))).trans_lt
    (by simpa [div_eq_mul_inv, mul_assoc] using mul_lt_mul_of_pos_left hz' hs)

private theorem inverse_omits_critical {d : ℕ} {f : Rat d} {L : ℕ} (hL : 1 ≤ L)
    {U : Set S} {I : S → S} (hI : SphereUnivalentOn U I)
    (hinv : EqOn (ratIterate f L ∘ I) id U) :
    Disjoint (I '' U) (criticalSet univ f.val) := by
  refine disjoint_left.mpr ?_
  intro a ha hcrit
  have hIo := ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) U I).mp hI.1).1
  have hopen := Germs.open_image (M := .sphere) (N := .sphere) hI.1
    (componentwiseNonconstant_of_injOn (M := .sphere) (N := .sphere) hIo hI.2) hIo (Subset.rfl : U ⊆ U)
  have hinj : InjOn (ratIterate f L) (I '' U) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    have hxy : x = y := (hinv hx).symm.trans (he.trans (hinv hy))
    rw [hxy]
  have hdeg := degree_one_of_injOn
    (holomorphic_restrict (iterate_holomorphic f L) hopen (subset_univ _)) hinj ha
  obtain ⟨g, hg⟩ := rat_iterate f (L - 1)
  have he : ratIterate f L = g.val ∘ f.val := by
    rw [hg]
    change f.val^[L] = f.val^[L - 1] ∘ f.val
    rw [← Function.iterate_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hL]
  rw [he, Germs.degree_comp (M := .sphere) (N := .sphere) (P := .sphere) (rat_holomorphic f) (rat_holomorphic g) (mapsTo_univ _ _)
    (rat_componentwiseNonconstant f) (rat_componentwiseNonconstant g) (mem_univ a)] at hdeg
  have hcrit' : 1 < degree (M := .sphere) (N := .sphere) f.val a := hcrit.2
  exact (not_lt_of_ge (Nat.eq_one_of_dvd_one ⟨_, hdeg.symm⟩).le) hcrit'

/-- No repelling cycle meeting the selected neighborhood can be carried by an
iterate into sufficiently small disks at the branch's target. -/
private theorem periodic_obstruction {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    {p q : S} (hq : q ∈ juliaSet f) {V : Set S} (hV : V ∈ 𝓝 q) :
    ∃ a ∈ V, ∃ δ > (0 : ℝ), ∀ L : ℕ, δ ≤ sphericalDist (ratIterate f L a) p := by
  classical
  letI := sphericalSpace
  obtain ⟨W, hWV, hWo, hqW⟩ := mem_nhds_iff.mp hV
  obtain ⟨C, hC⟩ := (repellingCycles_infinite f hd hWo ⟨q, hqW, hq⟩ {p}).nonempty
  obtain ⟨a, haW, haC⟩ := hC.2.1
  have hpC : p ∉ C.val := by
    intro hp
    exact disjoint_left.mp (hC.2.2 p (Finset.mem_singleton_self p)) hp ⟨0, rfl⟩
  have hCo := (cycle_is_finite C).isClosed.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hCo p hpC
  obtain ⟨b, j, _, horbit⟩ := C.property
  refine ⟨a, hWV haW, δ, hδ, fun L => le_of_not_gt fun hh => ?_⟩
  exact hball (by rwa [Metric.mem_ball, sphericalSpace_dist]) (orbit_step horbit haC L)

theorem inverseBranchesShrink : inverseBranchesShrink_type := by
  intro d f p B hd hB _ hp u s L I hs hdata c v hc
  let l := freeFilter u
  haveI : l.NeBot := u.val.neBot
  let R := 1 / B
  let U := disk 0 R
  let F := fun n => I n ∘ A c v p (s n)
  have hB' : 0 < B := by linarith
  have hR : 0 < R := one_div_pos.mpr hB'
  have h0 : (0 : ℂ) ∈ U := Metric.mem_ball_self hR
  have hU : IsOpen U := Metric.isOpen_ball
  obtain ⟨a, b, hab, ha, hb⟩ := rat_exists_two_critical hd f
  let δ := sphericalDist a b
  have hδ : 0 < δ := sphere_dist_pos hab
  have hF : ∀ᶠ n in l, F n ∈ GeomDistortionSpec.family U δ := by
    filter_upwards [hdata] with n hn
    have hmap := physical_mapsTo (v := v) hc (B := B) hn.1
    have ho := inverse_omits_critical hn.2.1 hn.2.2.1 hn.2.2.2
    exact ⟨⟨Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      (holomorphic_restrict (physical_holo c v p (s n)) hU (subset_univ _))
      hn.2.2.1.1 hmap, hn.2.2.1.2.comp (physical_inj c v p hn.1).injOn hmap⟩,
      a, b, (fun ⟨z, hz, he⟩ => disjoint_left.mp ho ⟨_, hmap hz, he⟩ ha),
      (fun ⟨z, hz, he⟩ => disjoint_left.mp ho ⟨_, hmap hz, he⟩ hb), le_rfl⟩
  have hnorm := sphericalDistortionNormal 0 R δ hR hδ
  obtain ⟨g, _, hg, _⟩ := normalOn_ultralimit u F hnorm (fun G hG =>
    fun x hx => (hG.1.1.2 x hx).1.continuousWithinAt) hF
  have hconv : HolomorphicConvergence (M := .plane) (N := .sphere) l
      (fun _ => U) F U g := ⟨hU, hF.mono fun _ h => h.1.1, hg⟩
  have hcenter : ∀ᶠ n in l, F n 0 = I n p :=
    Eventually.of_forall fun n => congrArg (I n) (physical_zero c v p hc (s n))
  have hJ : ∀ᶠ n in l, I n p ∈ juliaSet f := by
    filter_upwards [hdata] with n hn
    apply (iterate_mem_of_preimage (juliaSet_preimage f) (L n) (I n p)).mp
    rwa [show ratIterate f (L n) (I n p) = p from
      hn.2.2.2 (sphericalDisk_center (div_pos hn.1 hB'))]
  have hq : g 0 ∈ juliaSet f :=
    (juliaSet_closed f).mem_of_tendsto
      (pointwise_tendsto (M := .plane) (N := .sphere) hg h0) (hJ.mp (hcenter.mono
        fun n he hj => he.symm ▸ hj))
  have hconstant : EqOn g (fun _ => g 0) U := by
    rcases injectiveOrConstantLimit hconv (convex_ball 0 R).isPreconnected
      (hF.mono fun _ h => h.1.2) with hi | ⟨q, hq'⟩
    · obtain ⟨V, hV, hcover⟩ := localCoverage hconv
        (componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) hU hi) h0 (univ_mem : univ ∈ 𝓝 (0 : ℂ))
      obtain ⟨z, hz, ε, hε, hsep⟩ := periodic_obstruction f hd hq hV
      have hsmall : ∀ᶠ n in l, s n / B < ε :=
        (show Tendsto (fun n => s n / B) l (𝓝 (0 / B)) from hs.div_const B).eventually
          (by simpa using gt_mem_nhds hε)
      obtain ⟨n, hcov, hn, hsm⟩ := (hcover.and (hdata.and hsmall)).exists
      obtain ⟨w, hw, he⟩ := hcov hz
      have hm := physical_mapsTo (v := v) hc (B := B) hn.1 hw.1
      have hright := hn.2.2.2 hm
      change ratIterate f (L n) (F n w) = A c v p (s n) w at hright
      rw [he] at hright
      rw [← hright] at hm
      have hm' : sphericalDist p (ratIterate f (L n) z) < s n / B := hm
      rw [sphere_dist_symm p] at hm'
      exact False.elim ((not_lt_of_ge (hsep (L n))) (hm'.trans hsm))
    · intro x hx
      exact (hq' hx).trans (hq' h0).symm
  have hscale : ∀ᶠ n in l, planeSphericalDeriv (F n) 0 =
      s n * sphereSphericalDeriv (I n) p := by
    filter_upwards [hdata] with n hn
    have hm := physical_mapsTo (v := v) hc (B := B) hn.1
    have h := Germs.derivative_norm_comp (M := .plane) (N := .sphere) (P := .sphere)
      (holomorphic_restrict (physical_holo c v p (s n)) hU (subset_univ _))
      hn.2.2.1.1 hm h0
    change planeSphericalDeriv (F n) 0 =
      sphereSphericalDeriv (I n) (A c v p (s n) 0) * planeSphericalDeriv (A c v p (s n)) 0 at h
    rw [physical_zero c v p hc, physical_deriv c v p hn.1, mul_comm] at h
    exact h
  have hgconst : TendstoLocallyUniformlyOn l sphericalDist (fun _ => U) F U
      (fun _ => g 0) :=
    ⟨hg.1, fun K hK hKU ε hε => (hg.2 K hK hKU ε hε).mono fun n hn z hz =>
      (hconstant (hKU hz)) ▸ hn z hz⟩
  have hcconv : HolomorphicConvergence (M := .plane) (N := .sphere) l
      (fun _ => U) F U (fun _ => g 0) := ⟨hU, hconv.2.1, hgconst⟩
  let e := chosenChart .sphere (g 0)
  have he : g 0 ∈ (chart e).source := Germs.chart_valid .sphere (g 0)
  have h0' : (0 : ℂ) ∈ coordinateDomain (M := .plane) () e U (fun _ => g 0) :=
    ⟨trivial, h0, he⟩
  have hder := coordinateDerivativeConvergence hcconv () e 1
  have ht := pointwise_tendsto (M := .plane) (N := .plane) hder h0'
  have ht' : Tendsto (fun n => ‖deriv (coordinateMap (M := .plane) () e (F n)) 0‖)
      l (𝓝 0) := by
    have hz : coordinateMap (M := .plane) () e (fun _ => g 0) =
        (fun _ => chart e (g 0)) := rfl
    simpa only [iteratedDeriv_one, hz, deriv_const, norm_zero] using ht.norm
  have happ := hder.1 {(0 : ℂ)} isCompact_singleton (singleton_subset_iff.mpr h0')
  have hbound : ∀ᶠ n in l, 0 ≤ planeSphericalDeriv (F n) 0 ∧
      planeSphericalDeriv (F n) 0 ≤ ‖deriv (coordinateMap (M := .plane) () e (F n)) 0‖ := by
    filter_upwards [happ, hconv.2.1] with n hn hfn
    have h := Germs.derivative_norm_in_charts () e hfn h0 trivial
      (hn (mem_singleton (0 : ℂ))).2.2
    change planeSphericalDeriv (F n) 0 = _ at h
    rw [h]
    simp only [density, div_one]
    exact ⟨by unfold DiskSpec.sphericalDensity; positivity,
      mul_le_of_le_one_right (norm_nonneg _) (by
        unfold DiskSpec.sphericalDensity
        rw [← one_div]
        exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))⟩
  have ht0 := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
  obtain ⟨⟨_, _, _, _, hpos⟩, _⟩ := sphericalDistortionDerivatives 0 0 R 0 δ hR
    le_rfl hδ (Metric.closedBall_subset_ball hR)
  refine ⟨?_, ht0.congr' hscale, g 0, hq, hgconst⟩
  filter_upwards [hJ, hF, hscale] with n hn hf he
  exact ⟨hn, he ▸ (hpos _ hf 0 (Metric.mem_closedBall_self le_rfl)).1⟩


private theorem bounded_plane_ultralimit (u : FreeUltrafilter) {U : Set ℂ}
    (hU : IsOpen U) (F : ℕ → ℂ → ℂ) (C : ℝ)
    (hF : ∀ᶠ n in freeFilter u, HolomorphicOn U (F n) ∧ ∀ z ∈ U, ‖F n z‖ ≤ C) :
    ∃ g : ℂ → ℂ, HolomorphicConvergence (M := .plane) (N := .plane)
      (freeFilter u) (fun _ => U) F U g := by
  classical
  haveI : (freeFilter u).NeBot := u.val.neBot
  let family : Set (ℂ → ℂ) := {f | HolomorphicOn U f ∧ ∀ z ∈ U, ‖f z‖ ≤ C}
  change ∀ᶠ n in freeFilter u, F n ∈ family at hF
  obtain ⟨n₀, hn₀⟩ := hF.exists
  have hhol : ∀ f ∈ family, HolomorphicOn U f := fun _ h => h.1
  have hb : Specs.D12Complex.Ch11.HolomorphicCompactness.LocallyBounded_value U family :=
    fun K hK hKU => ⟨max C 0, le_max_right _ _, fun f hf z hz =>
      (hf.2 z (hKU hz)).trans (le_max_left _ _)⟩
  obtain ⟨m, hm, hcompact⟩ :=
    (D12Complex.Ch11.Montel.locallyBounded_iff_compactClosure U family hU hhol).mp hb
  let mk (f : ℂ → ℂ) (hf : f ∈ family) :=
    (D12Complex.Ch11.HolomorphicComplete.restriction U f hf.1).choose
  let G (n : ℕ) := if hn : F n ∈ family then mk (F n) hn else mk (F n₀) hn₀
  have hG : ∀ᶠ n in freeFilter u, ∀ z : U, (G n).val z = F n z := by
    filter_upwards [hF] with n hn z
    rw [show G n = mk (F n) hn from dite_eq_left hn]
    exact (D12Complex.Ch11.HolomorphicComplete.restriction U (F n) hn.1).choose_spec z
  letI := m
  have hG' : ∀ᶠ n in freeFilter u,
      G n ∈ closure (D12Complex.Ch11.Montel.restrictedFamily U family) :=
    (hF.and hG).mono fun n hn => subset_closure ⟨F n, hn.1, hn.2⟩
  obtain ⟨g, _, hg⟩ := compactUltralimit u.val _ G hcompact hG'
  let g₀ := D12Complex.Ch11.extendFromOpen U g.val
  have hg₀ (z : U) : g₀ z = g.val z := by simp [g₀]
  have hdist : Tendsto (fun n => D12Complex.Ch11.compactOpenDistance U (G n).val g.val)
      (freeFilter u) (𝓝 0) := by
    simpa only [hm] using
      (tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le dist_nonneg,
        Metric.tendsto_nhds.mp hg⟩ :
        Tendsto (fun n => dist (G n) g) (freeFilter u) (𝓝 0))
  have hu := (D12Complex.Ch11.CompactOpenMetric.convergence U hU ℕ (freeFilter u)
    (fun n => (G n).val) g.val).mp hdist
  refine ⟨g₀, hU, hF.mono fun _ h => h.1, fun _ _ h => Eventually.of_forall fun _ => h, ?_⟩
  intro K hK hKU ε hε
  let K' : Set U := Subtype.val ⁻¹' K
  have hk' : IsCompact K' := by
    exact Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
      (by rwa [Subtype.range_coe])
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hu K' hk') ε hε, hG] with n hn he z hz
  have hh := hn ⟨z, hKU hz⟩ hz
  change dist (F n z) (g₀ z) < ε
  rw [hg₀ ⟨z, hKU hz⟩]
  simpa only [he, dist_comm] using hh

theorem inverseBranchesNormalize : inverseBranchesNormalize_type := by
  intro B hB
  have hB' : 0 < B := by linarith
  let R := 1 / B
  let θ := R / 2
  have hR : 0 < R := one_div_pos.mpr hB'
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθR : θ < R := by dsimp [θ]; linarith
  refine ⟨θ, hθ, hθR, ?_⟩
  intro d f p hd hpcrit hp u s L I hs hdata c v hc
  let l := freeFilter u
  haveI : l.NeBot := u.val.neBot
  let σ := fun n => s n * sphereSphericalDeriv (I n) p
  let F := fun n => I n ∘ A c v p (s n)
  let U := disk 0 R
  let V := disk 0 θ
  have h0 : (0 : ℂ) ∈ U := Metric.mem_ball_self hR
  have h0V : (0 : ℂ) ∈ V := Metric.mem_ball_self hθ
  have hU : IsOpen U := Metric.isOpen_ball
  have hV : IsOpen V := Metric.isOpen_ball
  obtain ⟨hJ, _, q, hqJ, hconv⟩ := inverseBranchesShrink f p B hd hB hpcrit hp u s L I
    hs hdata c v hc
  have hcenter : ∀ᶠ n in l, F n 0 = I n p :=
    Eventually.of_forall fun n => congrArg (I n) (physical_zero c v p hc (s n))
  have hq := (pointwise_tendsto (M := .plane) (N := .sphere) hconv h0).congr' hcenter
  refine ⟨q, hqJ, hq, ?_⟩
  intro c' v' hc'
  let T := fun n => A c' v' (I n p) (σ n)
  let G := fun n => chartInverse univ (T n) ∘ F n
  have hchart : ∀ᶠ n in l, I n p ∈ (sphereCoordinate c').source := by
    apply hq
    exact (chart_open (M := .sphere) c').mem_nhds hc'
  let W := disk (0 : ℂ) (3 * R / 4)
  have hW : IsOpen W := Metric.isOpen_ball
  have h0W : (0 : ℂ) ∈ W := Metric.mem_ball_self (by dsimp [R] at hR ⊢; linarith)
  have hKW : Metric.closedBall (0 : ℂ) (3 * R / 4) ⊆ U :=
    Metric.closedBall_subset_ball (by linarith)
  have hmaps : ∀ᶠ n in l, MapsTo (F n) W (T n '' univ) := by
    let t := Real.pi / 4
    have ht : 0 < t := by dsimp [t]; positivity
    have ht' : t < Real.pi / 2 := by dsimp [t]; linarith [Real.pi_pos]
    have he := hconv.2 _ (isCompact_closedBall _ _) hKW (t / 2) (by positivity)
    filter_upwards [he, hchart, hJ] with n hn hnchart hnJ z hz
    apply image_mono (subset_univ (disk 0 (Real.tan t / σ n)))
    rw [physicalChart_disk c' v' (I n p) hnchart (σ n) hnJ.2 t ht.le ht']
    change sphericalDist (I n p) (F n z) < t
    letI := sphericalSpace
    simp only [← sphericalSpace_dist]
    calc
      dist (I n p) (F n z) ≤ dist (I n p) q + dist (F n z) q := dist_triangle_right _ _ _
      _ < t := by
        rw [sphericalSpace_dist, sphericalSpace_dist, ← physical_zero c v p hc (s n)]
        exact (add_lt_add (hn 0 (Metric.mem_closedBall_self (by linarith)))
          (hn z (Metric.ball_subset_closedBall hz))).trans_eq (by ring)
  have hVW : V ⊆ W := Metric.ball_subset_ball (by dsimp [θ]; linarith)
  refine ⟨(hchart.and hmaps).mono (fun n hn => ⟨hn.1, hn.2.mono_left hVW⟩), ?_⟩
  have hgood : ∀ᶠ n in l, UnivalentOn W (G n) ∧ G n 0 = 0 ∧ ‖deriv (G n) 0‖ = 1 := by
    filter_upwards [hdata, hmaps, hchart, hJ] with n hn hmap hnchart hnJ
    have hinput := physical_mapsTo (v := v) hc (B := B) hn.1
    have hF : Holomorphic (M := .plane) (N := .sphere) W (F n) :=
      Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
        (holomorphic_restrict (physical_holo c v p (s n)) hW (subset_univ _))
        hn.2.2.1.1 (hinput.mono_left (Metric.ball_subset_ball (by linarith : 3 * R / 4 ≤ R)))
    have hT := physical_holo c' v' (I n p) (σ n)
    have hiT := (physical_inj c' v' (I n p) hnJ.2).injOn (s := univ)
    have hleft := hiT.leftInvOn_invFunOn
    have hright := (surjOn_image (T n) univ).rightInvOn_invFunOn
    have hG : Holomorphic (M := .plane) (N := .plane) W (G n) :=
      Germs.holomorphic_comp hF (inverse_holomorphic hT hiT) hmap
    have hEq : EqOn (T n ∘ G n) (F n) W := fun z hz => hright (hmap hz)
    have hG0 : G n 0 = 0 := by
      change chartInverse univ (T n) (I n (A c v p (s n) 0)) = 0
      rw [physical_zero c v p hc, ← physical_zero c' v' (I n p) hnchart (σ n)]
      exact hleft (mem_univ 0)
    refine ⟨⟨hG, ?_⟩, hG0, ?_⟩
    · intro z hz w hw he
      have he' := ((hEq hz).symm.trans (congrArg (T n) he)).trans (hEq hw)
      apply physical_inj c v p hn.1
      exact hn.2.2.1.2 (hinput (hKW (Metric.ball_subset_closedBall hz)))
        (hinput (hKW (Metric.ball_subset_closedBall hw))) he'
    · have hdF := Germs.derivative_norm_comp (M := .plane) (N := .sphere) (P := .sphere)
        (holomorphic_restrict (physical_holo c v p (s n)) hU (subset_univ _))
        hn.2.2.1.1 hinput h0
      change planeSphericalDeriv (F n) 0 =
        sphereSphericalDeriv (I n) (A c v p (s n) 0) * planeSphericalDeriv (A c v p (s n)) 0 at hdF
      rw [physical_zero c v p hc, physical_deriv c v p hn.1, mul_comm] at hdF
      have hdG := Germs.derivative_norm_comp hG hT (mapsTo_univ _ _) h0W
      change planeSphericalDeriv (T n ∘ G n) 0 =
        planeSphericalDeriv (T n) (G n 0) * ‖deriv (G n) 0‖ at hdG
      have hcongr : planeSphericalDeriv (T n ∘ G n) 0 = planeSphericalDeriv (F n) 0 :=
        D12Complex.SphericalDerivative.sphericalDeriv_congr
          ((show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ W from hW.mem_nhds h0W).mono fun z hz => hEq hz)
      rw [hcongr, hG0, physical_deriv c' v' (I n p) hnJ.2, hdF] at hdG
      exact mul_left_cancel₀ (ne_of_gt hnJ.2) (hdG.symm.trans (mul_one _).symm)
  obtain ⟨C, hC, hKoebe⟩ := koebeTwoPoint (2 / 3) (by norm_num) (by norm_num)
  have hbounded : ∀ᶠ n in l, HolomorphicOn V (G n) ∧ ∀ z ∈ V, ‖G n z‖ ≤ C * θ := by
    filter_upwards [hgood] with n hn
    refine ⟨holomorphic_restrict (M := .plane) (N := .plane) hn.1.1 hV hVW, ?_⟩
    intro z hz
    have he : 2 / 3 * (3 * R / 4) = θ := by dsimp [θ]; ring
    have hK := (hKoebe (G n) 0 (3 * R / 4) (by linarith) hn.1 z
      (he ▸ Metric.ball_subset_closedBall hz) 0
      (he ▸ Metric.ball_subset_closedBall h0V)).2.2.2
    rw [hn.2.1, hn.2.2, mul_one, sub_zero, sub_zero] at hK
    exact hK.trans (mul_le_mul_of_nonneg_left
      (le_of_lt (by simpa [V, disk, DiskSpec.disk, Metric.mem_ball, dist_eq_norm] using hz))
      (by linarith))
  obtain ⟨g, hg⟩ := bounded_plane_ultralimit u hV G (C * θ) hbounded
  have hgl := compact_convergence_complex hV hg.2.2
  have hg0 := tendsto_nhds_unique (hgl.tendsto_at h0V)
    (tendsto_const_nhds.congr' (hgood.mono fun _ h => h.2.1.symm))
  have hdiff : ∀ᶠ n in l, DifferentiableOn ℂ (G n) V :=
    hbounded.mono fun _ h z hz => (h.1.2 z hz).differentiableWithinAt
  have hder := (hgl.deriv hdiff hV).tendsto_at h0V
  have hnorm := tendsto_nhds_unique hder.norm
    (tendsto_const_nhds.congr' (hgood.mono fun _ h => h.2.2.symm))
  refine ⟨g, ⟨holomorphicLimit hg, ?_⟩, hg0, hnorm, hg⟩
  rcases injectiveOrConstantLimit hg (convex_ball 0 θ).isPreconnected
      (hgood.mono fun _ h => h.1.2.mono hVW) with hi | ⟨w, hw⟩
  · exact hi
  · have he : g =ᶠ[𝓝 (0 : ℂ)] fun _ => w := (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ V from hV.mem_nhds h0V).mono fun _ hz => hw hz
    rw [he.deriv_eq, deriv_const, norm_zero] at hnorm
    norm_num at hnorm

end YeChenII
