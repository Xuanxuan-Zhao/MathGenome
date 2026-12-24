import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRotations
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Angular
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.UnivalentHolomorphicInverse
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

open HiRotationsSpec GermSpec CompactConvergenceSpec
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private degree_one_of_chart_derivative from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
open private rat_localDegree_eq_one_of_injective from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
open private componentwiseNonconstant_of_injOn from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open D12Complex.Mobius (mobiusMap mobiusMap_holomorphic mobiusMap_bijective)

private theorem rotation_mem (r : ℝ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) (z : ℂ) :
    ξ * z ∈ disk 0 r ↔ z ∈ disk 0 r := by
  change dist (ξ * z) 0 < r ↔ dist z 0 < r
  simp [dist_zero_right, hξ]

private theorem norm_root {ξ : ℂ} {e : ℕ} (he : 0 < e) (h : ξ ^ e = 1) :
    ‖ξ‖ = 1 := by
  have hn : ‖ξ‖ ^ e = 1 := by simpa [norm_pow] using congrArg norm h
  exact (pow_left_inj₀ (norm_nonneg ξ) zero_le_one he.ne').mp (hn.trans (one_pow e).symm)

private theorem finite_lift {U : Set ℂ} {g : ℂ → ℂ}
    (hg : Holomorphic (M := .plane) (N := .plane) U g) :
    Holomorphic (M := .plane) (N := .sphere) U (sphereFinite ∘ g) := by
  refine ⟨hg.1, fun z hz => ?_⟩
  apply D12Complex.planeSphereHolomorphicAt_of_finite_germ
  · exact ⟨U, hz, hg⟩
  · exact Eventually.of_forall fun w => OnePoint.coe_ne_infty (g w)

private theorem physical_holomorphic (c : SphereCoordinate) (u : UnitPhase) (p : S) (s : ℝ) :
    Holomorphic (M := .plane) (N := .sphere) univ (A c u p s) := by
  obtain ⟨M, hM, he⟩ := rotationAt_mobius c u p
  have hlin : Holomorphic (M := .plane) (N := .plane) univ (fun z => (s : ℂ) * z) :=
    ⟨isOpen_univ, fun z _ => ((hasDerivAt_id z).const_mul (s : ℂ)).differentiableAt⟩
  have h := Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
    (finite_lift hlin) (mobiusMap_holomorphic M hM)
    (mapsTo_univ _ _)
  rw [← he] at h
  exact h

private theorem physical_injective (c : SphereCoordinate) (u : UnitPhase) (p : S)
    {s : ℝ} (hs : 0 < s) : Injective (A c u p s) := by
  obtain ⟨M, hM, he⟩ := rotationAt_mobius c u p
  intro x y hxy
  change rotationAt c u p (sphereFinite ((s : ℂ) * x)) =
    rotationAt c u p (sphereFinite ((s : ℂ) * y)) at hxy
  rw [he] at hxy
  exact mul_left_cancel₀ (by exact_mod_cast hs.ne')
    (OnePoint.coe_injective ((mobiusMap_bijective M hM).1 hxy))

/-- In the unscaled physical coordinate the local deck map is holomorphic,
fixes zero and has derivative equal to its rotation multiplier. -/
private theorem physical_symmetry {d : ℕ} (f : Rat d) (c : SphereCoordinate) (u : UnitPhase)
    (p : S) (hp : p ∈ (sphereCoordinate c).source)
    (ξ : ℂ) (hξ : ξ ^ localDegree f.val p = 1) (hn : ‖ξ‖ = 1) :
    ∃ (W : Set ℂ) (H : ℂ → ℂ),
      0 ∈ W ∧ Holomorphic (M := .plane) (N := .plane) W H ∧ InjOn H W ∧
      H 0 = 0 ∧ HasDerivAt H ξ 0 ∧
      EqOn (fun z => f.val (A c u p 1 (H z))) (fun z => f.val (A c u p 1 z)) W := by
  obtain ⟨M, hM, hrot⟩ := rotationAt_mobius c u p
  obtain ⟨R, hR⟩ := (degree_one_iff_mobius (rotationAt c u p)).mpr ⟨M, hM, hrot⟩
  let F := f.val ∘ R.val
  have hR0 : R.val (sphereFinite 0) = p := hR ▸ rotationAt_center c u p hp
  have hRinj : Injective R.val := by
    rw [hR, hrot]
    exact (mobiusMap_bijective M hM).1
  have hnR : ComponentwiseNonconstant (univ : Set S) R.val :=
    componentwiseNonconstant_of_injOn (M := .sphere) (N := .sphere) isOpen_univ hRinj.injOn
  have hnF : ComponentwiseNonconstant (univ : Set S) F := by
    intro x hx hconst
    have hcon : connectedComponentIn (univ : Set S) x = univ := by
      rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    rw [hcon] at hconst
    have hsR : Surjective R.val := by
      rw [hR, hrot]
      exact (mobiusMap_bijective M hM).2
    apply rat_nonconstant f
    refine ⟨f.val (R.val x), funext fun y => ?_⟩
    obtain ⟨a, rfl⟩ := hsR y
    exact hconst (mem_univ a)
  have hhF : Holomorphic (M := .sphere) (N := .sphere) univ F :=
    Germs.holomorphic_comp (M := .sphere) (N := .sphere) (P := .sphere)
      (rat_holomorphic R) (rat_holomorphic f) (mapsTo_univ _ _)
  have hnf : ComponentwiseNonconstant (univ : Set S) f.val := by
    intro x hx hh
    rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at hh
    exact rat_nonconstant f ⟨f.val x, funext fun z => hh (mem_univ z)⟩
  have hdeg : degree (M := .sphere) (N := .sphere) F (sphereFinite 0) = localDegree f.val p := by
    rw [show F = f.val ∘ R.val from rfl,
      Germs.degree_comp (M := .sphere) (N := .sphere) (P := .sphere)
        (rat_holomorphic R) (rat_holomorphic f) (mapsTo_univ _ _) hnR hnf (mem_univ _)]
    change localDegree R.val (sphereFinite 0) * localDegree f.val (R.val (sphereFinite 0)) = _
    rw [rat_localDegree_eq_one_of_injective R hRinj, one_mul, hR0]
  let x : S := sphereFinite 0
  let k := chosenChart .sphere (F x)
  have hx : x ∈ (chart (M := .sphere) .finite).source := OnePoint.coe_ne_infty 0
  obtain ⟨r, W, φ, ψ, hr, _, hW, hsub, hpair, hφ, hpow, _⟩ :=
    Germs.power_normal_form (M := .sphere) (N := .sphere) .finite k hhF hnF (mem_univ x)
      hx (Germs.chart_valid .sphere (F x))
  change (0 : ℂ) ∈ W at hW
  change φ 0 = 0 at hφ
  rw [hdeg] at hpow
  rcases hpair with ⟨hφhol, hψhol, hφmap, hψmap, hleft, hright⟩
  let H : ℂ → ℂ := fun z => ψ (ξ * φ z)
  have hmap (z : ℂ) (hz : z ∈ W) : ξ * φ z ∈ Metric.ball 0 r :=
    (rotation_mem r hn (φ z)).mpr (hφmap hz)
  have hHmap : MapsTo H W W := fun z hz => hψmap (hmap z hz)
  have hH0 : H 0 = 0 := by
    change ψ (ξ * φ 0) = 0
    rw [hφ, mul_zero]
    simpa [hφ] using hleft hW
  have hφH : ∀ z ∈ W, φ (H z) = ξ * φ z := fun z hz => hright (hmap z hz)
  have hξ0 : ξ ≠ 0 := fun h => by simp [h] at hn
  have hHol : Holomorphic (M := .plane) (N := .plane) W H :=
    ⟨hφhol.1, fun z hz => (hψhol.2 _ (hmap z hz)).comp z
      (((hφhol.2 z hz).hasDerivAt.const_mul ξ).differentiableAt)⟩
  refine ⟨W, H, hW, hHol, ?_, hH0, ?_, ?_⟩
  · intro z hz w hw he
    exact hleft.injOn hz hw (mul_left_cancel₀ hξ0 ((hφH z hz).symm.trans
      ((congrArg φ he).trans (hφH w hw))))
  · have hφ' := (hφhol.2 0 hW).hasDerivAt
    have hψ' : HasDerivAt ψ (deriv ψ 0) 0 :=
      (hψhol.2 _ (Metric.mem_ball_self hr)).hasDerivAt
    have hJ : HasDerivAt (ψ ∘ φ) (deriv ψ 0 * deriv φ 0) 0 :=
      (show HasDerivAt ψ (deriv ψ 0) (φ 0) by rw [hφ]; exact hψ').comp 0 hφ'
    have hid : ψ ∘ φ =ᶠ[𝓝 0] id :=
      (show ∀ᶠ z in 𝓝 0, z ∈ W from hφhol.1.mem_nhds hW).mono fun z hz => hleft hz
    have hprod : deriv ψ 0 * deriv φ 0 = 1 := by
      rw [← hJ.deriv, hid.deriv_eq]
      exact (hasDerivAt_id (0 : ℂ)).deriv
    have hK : HasDerivAt (fun z => ξ * φ z) (ξ * deriv φ 0) 0 := hφ'.const_mul ξ
    have hψ'' : HasDerivAt ψ (deriv ψ 0) (ξ * φ 0) := by simpa [hφ] using hψ'
    have heq : deriv ψ 0 * (ξ * deriv φ 0) = ξ := by
      calc
        _ = ξ * (deriv ψ 0 * deriv φ 0) := by ring
        _ = ξ := by rw [hprod, mul_one]
    rw [← heq]
    exact hψ''.comp 0 hK
  · intro z hz
    have h1 := hpow z hz
    have h2 := hpow (H z) (hHmap hz)
    rw [hφH z hz, mul_pow, hξ, one_mul] at h2
    have hEq := sub_left_inj.mp (h2.trans h1.symm)
    have he (w : ℂ) : F (sphereFinite w) = f.val (A c u p 1 w) := by
      simp [F, hR, DiskSpec.A]
    change f.val (A c u p 1 (H z)) = f.val (A c u p 1 z)
    rw [← he, ← he]
    apply (chart k).injOn (hsub (hHmap hz)).2.2 (hsub hz).2.2
    exact hEq

private theorem linear_holomorphic (a : ℂ) :
    Holomorphic (M := .plane) (N := .plane) univ (fun z => a * z) :=
  ⟨isOpen_univ, fun z _ => ((hasDerivAt_id z).const_mul a).differentiableAt⟩

private theorem scale_preimage_open (a : ℂ) {W : Set ℂ} (hW : IsOpen W) :
    IsOpen ((fun z => a * z) ⁻¹' W) :=
  hW.preimage (continuous_const.mul continuous_id)

private theorem scaled_symmetry_convergence {ι : Type*} {l : Filter ι}
    {s : ι → ℝ} (hs : Tendsto s l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < s i)
    {W U : Set ℂ} (hU : IsOpen U) {H : ℂ → ℂ}
    (hW : 0 ∈ W) (hhol : Holomorphic (M := .plane) (N := .plane) W H)
    {ξ : ℂ} (hH0 : H 0 = 0) (hH' : HasDerivAt H ξ 0) :
    HolomorphicConvergence (M := .plane) (N := .plane) l
      (fun i => (fun z : ℂ => (s i : ℂ) * z) ⁻¹' W)
      (fun i z => H ((s i : ℂ) * z) / (s i : ℂ)) U (fun z => ξ * z) := by
  have hsmall (K : Set ℂ) (hK : IsCompact K) {V : Set ℂ} (hV : V ∈ 𝓝 (0 : ℂ)) :
      ∀ᶠ i in l, ∀ z ∈ K, (s i : ℂ) * z ∈ V := by
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hK.isBounded
    let C := max 1 B
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hb (z : ℂ) (hz : z ∈ K) : ‖z‖ ≤ C :=
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hB hz : ‖z‖ ≤ B).trans
        (le_max_right _ _)
    filter_upwards [Metric.tendsto_nhds.mp hs (δ / C) (div_pos hδ hC)] with i hi z hz
    apply hδV
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real]
    have hi' : ‖s i‖ < δ / C := by simpa only [dist_zero_right] using hi
    exact ((mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg _)).trans_lt
      ((lt_div_iff₀ hC).mp hi'))
  refine ⟨hU, ?_, fun K hK _ => hsmall K hK (hhol.1.mem_nhds hW), ?_⟩
  · exact Eventually.of_forall fun i =>
      ⟨scale_preimage_open (s i : ℂ) hhol.1, fun z hz =>
        ((hhol.2 _ hz).comp z ((hasDerivAt_id z).const_mul (s i : ℂ)).differentiableAt).div_const _⟩
  · intro K hK _ ε hε
    obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hK.isBounded
    let C := max 1 B
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hb (z : ℂ) (hz : z ∈ K) : ‖z‖ ≤ C :=
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hB hz : ‖z‖ ≤ B).trans
        (le_max_right _ _)
    have hc : Tendsto (dslope H 0) (𝓝 0) (𝓝 ξ) := by
      simpa only [dslope_same, hH'.deriv] using
        (continuousAt_dslope_same.mpr hH'.differentiableAt).tendsto
    have hV : (dslope H 0) ⁻¹' Metric.ball ξ (ε / C) ∈ 𝓝 0 :=
      hc (Metric.ball_mem_nhds _ (div_pos hε hC))
    filter_upwards [hpos, hsmall K hK hV] with i hi hi' z hz
    have hi0 : (s i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
    have heq : H ((s i : ℂ) * z) / (s i : ℂ) = z * dslope H 0 ((s i : ℂ) * z) := by
      have heq := sub_smul_dslope_of_zero hH0 ((s i : ℂ) * z)
      change ((s i : ℂ) * z - 0) * dslope H 0 ((s i : ℂ) * z) = _ at heq
      rw [← heq, sub_zero, mul_assoc, mul_div_cancel_left₀ _ hi0]
    change dist _ _ < ε
    rw [heq, dist_eq_norm, mul_comm ξ z, ← mul_sub, norm_mul]
    have ht : ‖dslope H 0 ((s i : ℂ) * z) - ξ‖ < ε / C := by
      have hh : dslope H 0 ((s i : ℂ) * z) ∈ Metric.ball ξ (ε / C) := hi' z hz
      simpa only [Metric.mem_ball, dist_eq_norm] using hh
    exact (mul_le_mul_of_nonneg_right (hb z hz) (norm_nonneg _)).trans_lt
      (by simpa [mul_comm C] using (lt_div_iff₀ hC).mp ht)

set_option maxHeartbeats 800000 in
private theorem physical_field_symmetry {d : ℕ} (f : Rat d) (c : SphereCoordinate)
    (u : UnitPhase) (p : S) {s : ℝ} (hs : 0 < s) {U : Set ℂ} {J : ℂ → ℂ}
    (hJ : Holomorphic (M := .plane) (N := .plane) U J) (hiJ : InjOn J U)
    (hfJ : EqOn (f.val ∘ A c u p s ∘ J) (f.val ∘ A c u p s) U)
    {μ : SphereCoefficient univ} (hμ : CoefficientSpec.sphereCoefficientInvariant f.val μ) :
    planeSphereBeltramiPull (A c u p s) μ =ᵐ[planeArea.restrict U]
      coefficientPull (M := .plane) (N := .plane) J (planeSphereBeltramiPull (A c u p s) μ) := by
  let P := A c u p s
  have hP := physical_holomorphic c u p s
  have hiP := physical_injective c u p hs
  have hnP := componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) isOpen_univ hiP.injOn
  have hnJ := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hJ.1 hiJ
  have hf : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
  have hcomp := Germs.holomorphic_comp hP hf (mapsTo_univ _ _)
  let v : ℂ → ℂ := coefficientPull (M := .plane) (N := .sphere) P μ
  let w : ℂ → ℂ := coefficientPull (M := .plane) (N := .sphere) (f.val ∘ P) μ
  have hvw : w =ᵐ[planeArea.restrict univ] v := by
    refine (coefficientPull_comp (μ : S → ℂ) hP hnP hf (mapsTo_univ _ _)).trans ?_
    apply coefficientPull_ae hP hnP isOpen_univ (mapsTo_univ _ _)
    rw [coefficientPull_coordinates.2.2]
    exact hμ
  have hstep : coefficientPull (M := .plane) (N := .plane) J w =ᵐ[planeArea.restrict U] w := by
    refine (coefficientPull_comp (μ : S → ℂ) hJ hnJ hcomp (mapsTo_univ _ _)).symm.trans ?_
    apply (ae_restrict_mem hJ.1.measurableSet).mono
    intro z hz
    have he : ((f.val ∘ P) ∘ J) =ᶠ[𝓝 z] (f.val ∘ P) :=
      (show ∀ᶠ z in 𝓝 z, z ∈ U from hJ.1.mem_nhds hz).mono hfJ
    have hder : deriv (DiskSpec.finiteChart ∘ ((f.val ∘ P) ∘ J)) z =
        deriv (DiskSpec.finiteChart ∘ (f.val ∘ P)) z :=
      (he.fun_comp DiskSpec.finiteChart).deriv_eq
    change CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere)
      ((f.val ∘ P) ∘ J) μ z =
      CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) (f.val ∘ P) μ z
    rw [coefficientPull_coordinates.2.1, coefficientPull_coordinates.2.1]
    have hpt : ((f.val ∘ P) ∘ J) z = (f.val ∘ P) z := he.eq_of_nhds
    by_cases hz' : (f.val ∘ P) z = DiskSpec.sphereInfty
    · have hz'' : ((f.val ∘ P) ∘ J) z = DiskSpec.sphereInfty := hpt.trans hz'
      simp only [CoefficientSpec.planeSphereBeltramiPull,
        CoefficientSpec.planeSphereBeltramiFactor, ite_eq_left hz', ite_eq_left hz'', mul_zero]
    · have hz'' : ((f.val ∘ P) ∘ J) z ≠ DiskSpec.sphereInfty := fun h => hz' (hpt.symm.trans h)
      simp only [CoefficientSpec.planeSphereBeltramiPull,
        CoefficientSpec.planeSphereBeltramiFactor, ite_eq_right hz', ite_eq_right hz'', hpt, hder]
  have hchange : CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) J w
      =ᵐ[planeArea.restrict U]
        CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) J v :=
    coefficientPull_ae hJ hnJ isOpen_univ (mapsTo_univ _ _) hvw
  have hres := ae_restrict_of_ae_restrict_of_subset (subset_univ U) hvw
  have hEq : v =ᵐ[planeArea.restrict U] coefficientPull (M := .plane) (N := .plane) J v := by
    filter_upwards [hchange, hres, hstep] with z hz he hj
    exact he.symm.trans (hj.symm.trans hz)
  have hv : v = planeSphereBeltramiPull P μ := coefficientPull_coordinates.2.1 P μ
  rw [hv] at hEq
  exact hEq

private theorem localL1_congr {ι : Type*} {l : Filter ι} {U : Set ℂ}
    {v w : ι → ℂ → ℂ} {ν η : ℂ → ℂ}
    (h : CoefficientSpec.CoefficientTendstoLocallyL1 l (fun _ => univ) v U ν)
    (hw : ∀ᶠ i in l, v i =ᵐ[planeArea.restrict U] w i)
    (hη : ν =ᵐ[planeArea.restrict U] η) :
    BaseTransportSpec.ModelCoefficientTendstoLocallyL1 (M := .plane) l
      (fun _ => U) w U η := by
  refine ⟨fun K _ hKU => Eventually.of_forall fun _ => hKU, ?_⟩
  intro K hK hKU
  obtain ⟨hν, hv, ht⟩ := h.2 K hK hKU
  have hηK := ae_restrict_of_ae_restrict_of_subset hKU hη
  have hwK : ∀ᶠ i in l, v i =ᵐ[planeArea.restrict K] w i :=
    hw.mono fun i hi => ae_restrict_of_ae_restrict_of_subset hKU hi
  refine ⟨hν.congr hηK, ?_, ht.congr' ?_⟩
  · filter_upwards [hv, hwK] with i hv' hw'
    exact hv'.congr hw'
  · filter_upwards [hwK] with i hi
    apply integral_congr_ae
    filter_upwards [hi, hηK] with z hz hz'
    rw [hz, hz']

set_option maxHeartbeats 800000 in
theorem criticalField_rotation : criticalField_rotation_type := by
  intro ι l _ d hd f μ p c u s r ν hμ hp hc hpos hs hr hlim ξ hξ
  have hn := norm_root (Nat.zero_lt_of_lt hp) hξ
  have hξ0 : ξ ≠ 0 := by intro h; simp [h] at hn
  obtain ⟨W, H, hW, hhol, hinj, h0, hder, hsym⟩ := physical_symmetry f c u p hc ξ hξ hn
  let D := disk (0 : ℂ) r
  let domains : ι → Set ℂ := fun i => (fun z : ℂ => (s i : ℂ) * z) ⁻¹' W
  let J : ι → ℂ → ℂ := fun i z => H ((s i : ℂ) * z) / (s i : ℂ)
  let R : ℂ → ℂ := fun z => ξ * z
  let P : ι → ℂ → S := fun i => A c u p (s i)
  let v : ι → ℂ → ℂ := fun i => planeSphereBeltramiPull (P i) μ
  have hD : IsOpen D := Metric.isOpen_ball
  have hconv : HolomorphicConvergence (M := .plane) (N := .plane) l domains J D R :=
    scaled_symmetry_convergence hs hpos hD hW hhol h0 hder
  have hRhol : Holomorphic (M := .plane) (N := .plane) D R :=
    holomorphic_restrict (linear_holomorphic ξ) hD (subset_univ D)
  have hRmaps : MapsTo R D D := fun z hz => (rotation_mem r hn z).2 hz
  have hRder (z : ℂ) : deriv R z = ξ := by
    simp [R]
  have hdegree (z : ℂ) (hz : z ∈ D) : degree (M := .plane) (N := .plane) R z = 1 := by
    apply degree_one_of_chart_derivative (c := ()) (d := ()) hRhol hz (mem_univ _) (mem_univ _)
    change deriv R z ≠ 0
    rw [hRder]
    exact hξ0
  have hνm : AEStronglyMeasurable ν (planeArea.restrict D) :=
    ((locallyIntegrableOn_iff hD.isLocallyClosed).mpr
      (fun K hKD hK => (hlim.2 K hK hKD).1)).aestronglyMeasurable
  let η : PlaneCoefficient D := AEEqFun.mk ν hνm
  have hη : (η : ℂ → ℂ) =ᵐ[planeArea.restrict D] ν := AEEqFun.coeFn_mk _ _
  have hvmeas (i : ι) : AEStronglyMeasurable (v i) (planeArea.restrict D) := by
    have hPi := physical_holomorphic c u p (s i)
    have hm := coefficientPull_measurable (holomorphic_restrict hPi hD (subset_univ D))
    change AEStronglyMeasurable (fun z => μ (P i z) * CoefficientSpec.planeSphereBeltramiFactor (P i) z) _
    apply ((μ.measurable.comp_aemeasurable hm.1).mul ?_).aestronglyMeasurable
    have heq : CoefficientSpec.planeSphereBeltramiFactor (P i) =
        CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) (P i) (fun _ => 1) := by
      rw [coefficientPull_coordinates.2.1]
      funext z
      exact (one_mul _).symm
    rw [heq]
    exact hm.2
  let vv (i : ι) : PlaneCoefficient D := AEEqFun.mk (v i) (hvmeas i)
  have hvv (i : ι) : (vv i : ℂ → ℂ) =ᵐ[planeArea.restrict D] v i := AEEqFun.coeFn_mk _ _
  have hlim' := localL1_congr hlim (Eventually.of_forall fun i => (hvv i).symm) hη.symm
  have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ∀ᵐ y ∂(planeArea.restrict D), ‖vv i y‖ ≤ C := by
    refine ⟨1, zero_le_one, ?_⟩
    filter_upwards [hpos] with i hi
    have hP := physical_holomorphic c u p (s i)
    have hin := physical_injective c u p hi
    have hnon := componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere)
      isOpen_univ hin.injOn
    have hμbound : ∀ᵐ y ∂(sphericalArea.restrict univ), ‖μ y‖ ≤ 1 :=
      hμ.2.mono fun y hy => hy.elim (fun h => h ▸ zero_le_one) (fun h => h.le)
    have hb := (coefficientPull_norm μ hP hnon isOpen_univ (mapsTo_univ _ _)).2 1 hμbound
    rw [coefficientPull_coordinates.2.1] at hb
    filter_upwards [hvv i, ae_restrict_of_ae_restrict_of_subset (subset_univ D) hb] with y hy hy'
    exact hy ▸ hy'
  have hvlim : BaseTransportSpec.ModelCoefficientTendstoLocallyL1 (M := .plane) l
      (fun _ => D) v D ν :=
    localL1_congr hlim (Eventually.of_forall fun _ => EventuallyEq.rfl) EventuallyEq.rfl
  have hact : ∀ᶠ i in l, v i =ᵐ[planeArea.restrict (D ∩ (domains i ∩ J i ⁻¹' D))]
      coefficientPull (M := .plane) (N := .plane) (J i) (vv i) := by
    filter_upwards [hpos, hconv.2.1] with i hi hJi
    have hsi : (s i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
    have hJinj : InjOn (J i) (domains i) := by
      intro x hx y hy he
      apply mul_left_cancel₀ hsi
      apply hinj hx hy
      have h := congrArg ((s i : ℂ) * ·) he
      simpa only [J, mul_div_cancel₀ _ hsi] using h
    have hcomm : EqOn (f.val ∘ P i ∘ J i) (f.val ∘ P i) (domains i) := by
      intro z hz
      change f.val (A c u p (s i) (H ((s i : ℂ) * z) / (s i : ℂ))) =
        f.val (A c u p (s i) z)
      simpa only [DiskSpec.A, Complex.ofReal_one, one_mul, mul_div_cancel₀ _ hsi] using
        hsym hz
    have hfix := physical_field_symmetry f c u p hi hJi hJinj hcomm hμ.1.2.1
    let E := D ∩ (domains i ∩ J i ⁻¹' D)
    have hcont : ContinuousOn (J i) (domains i) :=
      fun z hz => (hJi.2 z hz).continuousAt.continuousWithinAt
    have hE : IsOpen E :=
      hD.inter (hcont.isOpen_inter_preimage hJi.1 hD)
    have hsubset : E ⊆ domains i := fun _ hz => hz.2.1
    have hJE := holomorphic_restrict hJi hE hsubset
    have hnJE := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hE
      (hJinj.mono hsubset)
    have hfix' := ae_restrict_of_ae_restrict_of_subset hsubset hfix
    have hae := coefficientPull_ae hJE hnJE hD (fun z hz => hz.2.2) (hvv i).symm
    filter_upwards [hfix', hae] with z hz hz'
    exact hz.trans hz'
  have heq := baseTransportIntertwining (M := .plane) (N := .plane) vv η v ν
    hconv hdegree hD hRmaps hbound hlim' hvlim hact
  have hRinj : InjOn R D := fun z w _ _ h => mul_left_cancel₀ hξ0 h
  have hRnon := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hD hRinj
  have heq' := heq.trans (coefficientPull_ae hRhol hRnon hD hRmaps hη)
  have hstar : ξ * star ξ = 1 := by
    change ξ * (starRingEnd ℂ) ξ = 1
    simp [Complex.mul_conj', hn]
  have hfactor : ξ ^ 2 * (star ξ / ξ) = 1 := by
    rw [pow_two, mul_assoc, mul_div_cancel₀ _ hξ0, hstar]
  rw [coefficientPull_coordinates.1] at heq'
  filter_upwards [heq'] with z hz
  have hz' : ν z = ν (R z) * (star ξ / ξ) := by
    simpa only [CoefficientSpec.planeBeltramiPull, CoefficientSpec.beltramiPullValue, hRder] using hz
  rw [hz', ← mul_assoc, mul_comm (ξ ^ 2) (ν (R z)), mul_assoc, hfactor, mul_one]


theorem criticalField_not_angular : criticalField_not_angular_type := by
  intro ι l _ d hd f μ p c u s hμ hp hc hs hzero hang
  obtain ⟨r, hr, τ, ν, hτ, hunit, _, hν, hlim⟩ := hang
  let e := localDegree f.val p
  have he : 1 < e := hp
  let ξ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑e)
  have hξ : IsPrimitiveRoot ξ e := Complex.isPrimitiveRoot_exp e (by omega)
  have hξ1 : ξ ≠ 1 := by
    intro h
    have := hξ.dvd_of_pow_eq_one 1 (by simp [h])
    exact (Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one he) this
  have hnorm := hξ.norm'_eq_one (by omega : e ≠ 0)
  have hnz : ξ ≠ 0 := by exact Complex.exp_ne_zero _
  have hrot := criticalField_rotation hμ hp hc hs hzero hr hlim ξ hξ.pow_eq_one
  let D := disk (0 : ℂ) r \ {0}
  have hD : IsOpen D := Metric.isOpen_ball.sdiff isClosed_singleton
  have hmaps : MapsTo (fun z => ξ * z) D D := by
    intro z hz
    exact ⟨(rotation_mem r hnorm z).2 hz.1,
      mul_ne_zero hnz hz.2⟩
  have hhol : Holomorphic (M := .plane) (N := .plane) D (fun z => ξ * z) :=
    ⟨hD, fun z _ => ((hasDerivAt_id z).const_mul ξ).differentiableAt⟩
  have hinj : InjOn (fun z : ℂ => ξ * z) D :=
    fun _ _ _ _ hz => mul_left_cancel₀ hnz hz
  have hnc := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hD hinj
  have hae := coefficientPull_ae (M := .plane) (N := .plane) hhol hnc hD hmaps hν
  have hder (z : ℂ) : deriv (fun z : ℂ => ξ * z) z = ξ := by
    simp
  simp only [coefficientPull_coordinates.1] at hae
  have hcomp : (fun z => ν (ξ * z)) =ᵐ[planeArea.restrict D]
      (fun z => (ξ * z - 0) / (‖ξ * z - 0‖ : ℂ) * τ (ξ * z)) := by
    filter_upwards [hae] with z hz
    have hstar : star ξ ≠ 0 := star_ne_zero.mpr hnz
    apply mul_right_cancel₀ (div_ne_zero hstar hnz)
    simpa only [CoefficientSpec.planeBeltramiPull, CoefficientSpec.beltramiPullValue, hder] using hz
  have hpunct : (fun z => τ (ξ * z)) =ᵐ[planeArea.restrict D] (fun z => ξ * τ z) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (sdiff_subset : D ⊆ disk 0 r) hrot,
      hν, hcomp, ae_restrict_mem hD.measurableSet] with z hz hzν hzν' hzD
    rw [hzν', hzν, sub_zero, sub_zero, norm_mul, hnorm, one_mul] at hz
    have hz0 : z ≠ 0 := hzD.2
    have hzn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz0
    apply mul_left_cancel₀ (mul_ne_zero hnz (div_ne_zero hz0 hzn))
    convert hz using 1 <;> ring
  have hrestrict : planeArea.restrict D = planeArea.restrict (disk 0 r) :=
    Measure.restrict_congr_set (by
      have hnull : ∀ᵐ z ∂planeArea, z ∉ ({0} : Set ℂ) := by simp [ae_iff, planeArea, DiskSpec.planeArea]
      filter_upwards [hnull] with z hz
      simp [D, hz])
  rw [hrestrict] at hpunct
  have hmaps' : MapsTo (fun z => ξ * z) (disk 0 r) (disk 0 r) :=
    fun z hz => (rotation_mem r hnorm z).2 hz
  have heq := Measure.eqOn_open_of_ae_eq (μ := volume) hpunct (Metric.isOpen_ball : IsOpen (disk 0 r))
    (hτ.comp (continuous_const.mul continuous_id).continuousOn hmaps')
    (continuousOn_const.mul hτ)
  have hz : (0 : ℂ) ∈ disk 0 r := Metric.mem_ball_self hr
  have hτ0 : τ 0 ≠ 0 := by
    intro h
    simpa [h] using hunit 0 hz
  have hh := heq hz
  simp only [mul_zero] at hh
  exact hξ1 (mul_right_cancel₀ hτ0 (hh.symm.trans (one_mul _).symm))

private theorem regular_limit_continuous {G : ℂ → ℂ} {r : ℝ} (ω : UnitPhase)
    (hr : 0 < r) (hG : UnivalentOn (disk 0 r) G) :
    ContinuousOn (planeBeltramiPull G (fun _ => (ω : ℂ))) (disk 0 r) := by
  have hdiff : DifferentiableOn ℂ G (disk 0 r) := fun z hz => (hG.1.2 z hz).differentiableWithinAt
  have hder := (hdiff.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn
  have hnz := D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
    (disk 0 r) G ⟨⟨0, Metric.mem_ball_self hr⟩, Metric.isOpen_ball,
      (convex_ball 0 r).isPreconnected⟩ hG.1 hG.2
  exact continuousOn_const.mul (hder.star.div hder hnz)

theorem criticalRegularField_degree_two_even : criticalRegularField_degree_two_even_type := by
  intro ι l _ d hd f μ p c u s r hμ hp hzero hreg
  obtain ⟨hc, hs, hr, ω, G, hG, hG0, hG1, hlim⟩ := hreg
  let e := localDegree f.val p
  have he : 1 < e := hp
  have equiv (ω : UnitPhase) (G : ℂ → ℂ) (hG : UnivalentOn (disk 0 r) G)
      (hlim : CoefficientSpec.CoefficientTendstoLocallyL1 l (fun _ => univ)
        (fun i => planeSphereBeltramiPull (A c u p (s i)) μ) (disk 0 r)
        (planeBeltramiPull G (fun _ => (ω : ℂ)))) (ξ : ℂ) (hξ : ξ ^ e = 1) :
      ∀ z ∈ disk 0 r, planeBeltramiPull G (fun _ => (ω : ℂ)) (ξ * z) =
        ξ ^ 2 * planeBeltramiPull G (fun _ => (ω : ℂ)) z := by
    have hcont := regular_limit_continuous ω hr hG
    exact Measure.eqOn_open_of_ae_eq (μ := volume) (criticalField_rotation hμ hp hc hs hzero hr hlim ξ hξ)
      Metric.isOpen_ball (hcont.comp (continuous_const.mul continuous_id).continuousOn
        (fun z hz => (rotation_mem r (norm_root (by omega : 0 < e) hξ) z).2 hz))
      (continuousOn_const.mul hcont)
  let ξ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑e)
  have hξ : IsPrimitiveRoot ξ e := Complex.isPrimitiveRoot_exp e (by omega)
  have hh := equiv ω G hG hlim ξ hξ.pow_eq_one 0 (Metric.mem_ball_self hr)
  simp only [mul_zero, CoefficientSpec.planeBeltramiPull, CoefficientSpec.beltramiPullValue,
    hG1, star_one, div_one, mul_one] at hh
  have hω : (ω : ℂ) ≠ 0 := by
    intro h
    simpa [h] using ω.property
  have hsq := mul_right_cancel₀ hω (hh.symm.trans (one_mul _).symm)
  have hdiv := hξ.dvd_of_pow_eq_one 2 hsq
  have he2 : e = 2 := by
    have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  refine ⟨he2, fun ω G hG _ _ hlim z hz => ?_⟩
  have hh := equiv ω G hG hlim (-1) (by simp [he2]) z hz
  simpa using hh

end YeChenII
