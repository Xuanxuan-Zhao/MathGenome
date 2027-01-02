import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LocalizedSobolevPullback
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.C1DomainExtension
noncomputable section
open MeasureTheory TopologicalSpace Filter ExpandedFA.Distributions ExpandedFA.Sobolev
open Specs.ExpandedFA.Sobolev.WeakDerivativeSpaces
open C1Extension C1Extension.Transport HalfSpace
open scoped ENNReal Topology
namespace IndexGeometry.GEO12.Support.LocalizedSobolevPullback
variable {K : Type} [RCLike K] {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {D U : Opens (Domain n)}
local notation "μ(" S ")" => volume.restrict (S : Set (Domain n))

private theorem multiplier (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : Domain n → K) (ha : ContinuousOn a U) (A : ℝ) (hA : ∀ x ∈ U, ‖a x‖ ≤ A) :
    ∃ M : DomainLp K U p →L[K] DomainLp K U p, ∀ u,
      M u =ᵐ[μ(U)] fun x => a x * u x := by
  have bound (u : DomainLp K U p) : ∀ᵐ x ∂μ(U), ‖a x * u x‖ ≤ A * ‖u x‖ := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hA x hx) (norm_nonneg _)
  let F (u : DomainLp K U p) : DomainLp K U p :=
    ((Lp.memLp u).of_le_mul (f := fun x => a x * u x) (c := A)
      ((ha.aestronglyMeasurable U.isOpen.measurableSet).mul (Lp.memLp u).aestronglyMeasurable)
      (bound u)).toLp _
  have he (u : DomainLp K U p) : F u =ᵐ[μ(U)] fun x => a x * u x := MemLp.coeFn_toLp _
  let L : DomainLp K U p →ₗ[K] DomainLp K U p :=
    { toFun := F
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [he (u+v), he u, he v, Lp.coeFn_add u v, Lp.coeFn_add (F u) (F v)]
          with x hs hu hv hh ht
        rw [hs, ht, hh]
        simp only [Pi.add_apply, hu, hv, mul_add]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [he (c • u), he u, Lp.coeFn_smul c u, Lp.coeFn_smul c (F u)]
          with x hs hu hh ht
        change F (c • u) x = (c • F u) x
        rw [hs, ht, hh]
        simp only [Pi.smul_apply, hu, smul_eq_mul, mul_left_comm] }
  refine ⟨L.mkContinuous A ?_, he⟩
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  change ∀ᵐ x ∂μ(U), ‖F u x‖ ≤ _
  filter_upwards [he u, bound u] with x hx hb
  rwa [hx]

private theorem extend (u : DomainLp K U p) (f : Domain n → K)
    (hu : u =ᵐ[μ(U)] f) (hz : ∀ x ∈ D, x ∉ U → f x = 0) :
    zeroLp D u =ᵐ[μ(D)] f := by
  apply (zeroLp_coe u).trans
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet,
    ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).mp hu)] with x hx he
  by_cases hx' : x ∈ U
  · exact (Set.indicator_of_mem hx' _).trans (he hx')
  · exact (Set.indicator_of_notMem hx' _).trans (hz x hx hx').symm

open private firstJetCoordinate firstJetCoordinate_spec firstJetCoordinate_coordinate
  from MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.HalfSpaceExtension

local notation "W" => SobolevSpace K n ⊤ 1 p

/-- Assemble the first jet and test graph membership on the dense smooth subspace. -/
private theorem assemble (hp : p ≠ ∞)
    (Z : W →L[K] DomainLp K D p) (G : Fin n → W →L[K] DomainLp K D p)
    (hs : ∀ u : W, ∀ f : Domain n → K, ContDiff ℝ (⊤ : ℕ∞) f →
      u.val (zeroIndex n 1) =ᵐ[volume] f →
      ∃ g : Domain n → K, ContDiffOn ℝ 1 g D ∧ Z u =ᵐ[μ(D)] g ∧
        ∀ j, G j u =ᵐ[μ(D)] fun x => fderiv ℝ g x (coordinateVector j)) :
    ∃ T : W →L[K] SobolevSpace K n D 1 p, ∀ u, (T u).val (zeroIndex n 1) = Z u := by
  classical
  let F (α : DerivativeIndex n 1) : W →L[K] DomainLp K D p :=
    if h : α = zeroIndex n 1 then Z else G (firstJetCoordinate α h)
  let L : W →L[K] DerivativeTuple K D 1 p :=
    (PiLp.continuousLinearEquiv 1 K (fun _ : DerivativeIndex n 1 =>
      DomainLp K D p)).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi F)
  have hz (u : W) : L u (zeroIndex n 1) = Z u := by
    change F (zeroIndex n 1) u = _
    simp [F]
  have hg (u : W) (j : Fin n) : L u (coordinateIndex j) = G j u := by
    change F (coordinateIndex j) u = _
    simp [F]
  have hc : IsClosed {u : W | L u ∈ derivativeGraph K D 1 p} :=
    Smoothing.derivativeGraph_isClosed.preimage L.continuous
  have hm (u : W) : L u ∈ derivativeGraph K D 1 p := by
    refine hc.closure_subset_iff.mpr ?_ (Smoothing.smooth_density K n ⊤ 1 p hp u)
    rintro v ⟨f,hf,hv⟩
    obtain ⟨g, h, h0, h1⟩ := hs v f (by simpa only [Opens.coe_top, contDiffOn_univ] using hf) (by simpa using hv)
    exact C1Extension.Classical.c1_firstJet_mem g h (L v) (by rw [hz]; exact h0)
      (fun j => by rw [hg]; exact h1 j)
  exact ⟨L.codRestrict _ hm, hz⟩

set_option maxHeartbeats 1200000 in
/-- Weighted pullback on an open overlap with relative vanishing off the overlap. -/
theorem localizedPullback :
    Specs.IndexGeometry.GEO12.Support.LocalizedSobolevPullback.localizedPullback := by
  intro K inst n p fact hp D U hUD a Φ ha hΦ hz A B C hA hB hC J hJ hm hmap
  classical
  have hmap' : Measure.map Φ (volume.restrict (U : Set (Domain n))) ≤ J • (volume.restrict ((⊤ : Opens (Domain n)) : Set (Domain n))) := by simpa using hmap
  let P (α : DerivativeIndex n 1) : (SobolevSpace K n ⊤ 1 p) →L[K] DomainLp K U p :=
    (pullLpCLM hm hJ hmap').comp ((PiLp.proj 1 (fun _ : DerivativeIndex n 1 =>
      DomainLp K (⊤ : Opens (Domain n)) p) α).comp (derivativeGraph K ⊤ 1 p).subtypeL)
  have he (α : DerivativeIndex n 1) (u : (SobolevSpace K n ⊤ 1 p)) (f : Domain n → K)
      (hu : u.val α =ᵐ[volume] f) : P α u =ᵐ[(volume.restrict (U : Set (Domain n)))] f ∘ Φ :=
    pullLp_coe_of_ae_eq hm hJ hmap' (u.val α) f (by simpa using hu.symm)
  let E : DomainLp K U p →L[K] DomainLp K D p :=
    (zeroLpLM D).mkContinuous 1 (fun u => by rw [one_mul]; exact (zeroLp_norm hUD u).le)
  obtain ⟨M,hM⟩ := multiplier p a (ha.continuousOn.mono hUD) A hA
  let da (j : Fin n) (x : Domain n) := fderiv ℝ a x (coordinateVector j)
  have hd (j : Fin n) : ContinuousOn (da j) U :=
    ((ha.continuousOn_fderiv_of_isOpen D.isOpen (by simp)).mono hUD).clm_apply continuousOn_const
  have hb (j : Fin n) (x : Domain n) (hx : x ∈ U) : ‖da j x‖ ≤ B := by
    apply ((fderiv ℝ a x).le_opNorm _).trans
    simpa only [coordinateVector, Pi.norm_single, norm_one, mul_one] using hB x hx
  choose N hN using fun j => multiplier p (da j) (hd j) B (hb j)
  let b (j k : Fin n) (x : Domain n) := fderiv ℝ Φ x (coordinateVector j) k
  have hm' (j k : Fin n) : AEStronglyMeasurable (b j k) (volume.restrict (U : Set (Domain n))) :=
    ((continuous_apply k).comp_continuousOn
      ((hΦ.continuousOn_fderiv_of_isOpen U.isOpen (by simp)).clm_apply
        continuousOn_const)).aestronglyMeasurable U.isOpen.measurableSet
  have hc (j k : Fin n) : ∀ᵐ x ∂(volume.restrict (U : Set (Domain n))), ‖b j k x‖ ≤ C := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    apply (norm_le_pi_norm (fderiv ℝ Φ x (coordinateVector j)) k).trans
    apply ((fderiv ℝ Φ x).le_opNorm _).trans
    simpa only [coordinateVector, Pi.norm_single, norm_one, mul_one] using hC x hx
  let R (j k : Fin n) : (SobolevSpace K n ⊤ 1 p) →L[K] DomainLp K U p :=
    (aeSmulLpCLM (b j k) (hm' j k) C (hc j k)).comp (P (coordinateIndex k))
  let Q (j : Fin n) : (SobolevSpace K n ⊤ 1 p) →L[K] DomainLp K U p := ∑ k, R j k
  let Z := E.comp (M.comp (P (zeroIndex n 1)))
  let G (j : Fin n) := E.comp (M.comp (Q j) + (N j).comp (P (zeroIndex n 1)))
  have outside (f : Domain n → K) (x : Domain n) (hx : x ∈ D) (hx' : x ∉ U) :
      a * (f ∘ Φ) =ᶠ[𝓝 x] Function.const (Domain n) (0 : K) := by
    have ht := hz x hx hx'
    rw [D.isOpen.nhdsWithin_eq hx] at ht
    filter_upwards [ht] with y hy
    simp [hy]
  have hZ (u : SobolevSpace K n ⊤ 1 p) (f : Domain n → K)
      (hu : u.val (zeroIndex n 1) =ᵐ[volume] f) :
      Z u =ᵐ[volume.restrict (D : Set (Domain n))] a * (f ∘ Φ) := by
    refine extend (D := D) (M (P (zeroIndex n 1) u)) _ ?_
      (fun x hx hx' => (outside f x hx hx').eq_of_nhds)
    filter_upwards [hM (P (zeroIndex n 1) u), he _ u f hu] with x h1 h2
    rw [h1, h2]
    rfl
  suffices h : ∃ T : SobolevSpace K n ⊤ 1 p →L[K] SobolevSpace K n D 1 p,
      ∀ u, (T u).val (zeroIndex n 1) = Z u by
    obtain ⟨T,hT⟩ := h
    refine ⟨T, fun u f _ hu => ?_⟩
    rw [hT]
    exact hZ u f hu
  apply assemble hp Z G
  intro u f hf hu
  refine ⟨a * (f ∘ Φ), ?_, hZ u f hu, ?_⟩
  · intro x hx
    apply ContDiffAt.contDiffWithinAt
    by_cases hx' : x ∈ U
    · exact ((ha.contDiffAt (D.isOpen.mem_nhds hx)).mul
        (hf.contDiffAt.comp x (hΦ.contDiffAt (U.isOpen.mem_nhds hx')))).of_le (by simp)
    · exact contDiffAt_const.congr_of_eventuallyEq (outside f x hx hx')
  intro j
  refine extend (D := D) (M (Q j u) + N j (P (zeroIndex n 1) u)) _ ?_ ?_
  · have hr (k : Fin n) : R j k u =ᵐ[volume.restrict (U : Set (Domain n))]
        fun x => b j k x • fderiv ℝ f (Φ x) (coordinateVector k) := by
      have hk := C1Extension.Classical.c1_representative_derivative u f
        (hf.of_le (by simp)).contDiffOn (by simpa using hu) k
      apply (aeSmulLp_coe (b j k) (hm' j k) C (hc j k) (P (coordinateIndex k) u)).trans
      have ht := he (coordinateIndex k) u (fun x => fderiv ℝ f x (coordinateVector k))
        (by simpa using hk)
      filter_upwards [ht] with x hx
      rw [hx]
      rfl
    have hq : Q j u =ᵐ[volume.restrict (U : Set (Domain n))]
        fun x => fderiv ℝ (f ∘ Φ) x (coordinateVector j) := by
      unfold Q
      rw [sum_apply]
      apply (Lp.coeFn_finsetSum _ _).trans
      filter_upwards [ae_all_iff.mpr hr, ae_restrict_mem U.isOpen.measurableSet] with x hxs hx
      rw [Finset.sum_apply, fderiv_comp x (hf.differentiable (by simp) _)
        ((hΦ.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp))]
      change (∑ k, R j k u x) = fderiv ℝ f (Φ x) (fderiv ℝ Φ x (coordinateVector j))
      rw [pi_eq_sum_univ' (fderiv ℝ Φ x (coordinateVector j)), map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul]
      exact hxs k
    filter_upwards [Lp.coeFn_add (M (Q j u)) (N j (P (zeroIndex n 1) u)),
      hM (Q j u), hN j (P (zeroIndex n 1) u), hq, he _ u f hu,
      ae_restrict_mem U.isOpen.measurableSet] with x hadd hm1 hn1 hq1 hp1 hx
    have hd1 := (ha.contDiffAt (D.isOpen.mem_nhds (hUD hx))).differentiableAt (by simp)
    have hd2 := (hf.differentiable (by simp) (Φ x)).comp x
      ((hΦ.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp))
    rw [hadd, Pi.add_apply, hm1, hn1, hq1, hp1, fderiv_mul hd1 hd2]
    simp only [add_apply, smul_apply, smul_eq_mul, da]
    rw [mul_comm (fderiv ℝ a x (coordinateVector j))]
  · intro x hx hx'
    rw [(outside f x hx hx').fderiv_eq, fderiv_const]
    rfl

end IndexGeometry.GEO12.Support.LocalizedSobolevPullback
