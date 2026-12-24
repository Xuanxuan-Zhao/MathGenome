import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L202
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M141
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M162
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M131
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CExpPull
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSingularSet
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.TwoBands
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LAut
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Measure.OpenPos

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LRotationEntry
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M141
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M162
noncomputable section

open Filter Function Set Metric MeasureTheory
open scoped Topology ENNReal

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.LRotationEntry
open Specs.YeChenExp.LReturns (returnComponent returnGroup PositiveReturnLimit)
open Specs.YeChenExp.M162 (IsMarkedInverse)
open Specs.YeChenExp.CPuzzleDef (lagPoint)
open Specs.YeChenExp.Field (pullback)
open D12Complex

private theorem exists_positive_rotation {c μ U r d a P Q}
    (hd : LComponentData.LComponentData c μ U r d a)
    (hPQ : RotationChart c U r (returnComponent c U r d a) P Q) :
    ∃ t H θ, PositiveReturnLimit c U r (returnComponent c U r d a) t H ∧
      EqOn (Q ∘ Specs.YeChenExp.LAut.toPlaneMap H ∘ P)
        (fun z => (Circle.exp θ : ℂ) * z) Base.unitDisk := by
  classical
  let A := returnComponent c U r d a
  let G := returnGroup c U r A
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hnondiscrete, _, hpositive, _⟩ := hd
  have hnontrivial : ∃ H : G, H ≠ 1 := by
    by_contra! h
    let : Subsingleton G := ⟨fun i j => (h i).trans (h j).symm⟩
    exact hnondiscrete inferInstance
  obtain ⟨H, hH⟩ := hnontrivial
  obtain ⟨t, ht | ht⟩ := hpositive H hH
  all_goals
    let L : G := ⟨_, Subgroup.subset_closure ⟨t, ht⟩⟩
    obtain ⟨u, hu, heq⟩ := hPQ.2 L
    let ζ : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective ζ
    refine ⟨t, _, θ, ht, ?_⟩
    simpa only [hθ] using heq

private theorem eventual_effective_orbit_avoids {c U r d a i}
    (hc : Specs.YeChenExp.Exp.Recurs c) (hr : Specs.YeChenExp.Scales.IsScale U r)
    (hi : i ∈ Specs.YeChenExp.Scales.effectiveTimes c U r) {K : Set ℂ}
    (hK : IsCompact K) (hKA : K ⊆ returnComponent c U r d a)
    (hA : returnComponent c U r d a = connectedComponentIn (closedSingularSet c U r)ᶜ a) :
    ∀ᶠ n in freeFilter U, ∀ j : ℕ, 1 ≤ j → j ≤ i n → rescaledOrbit c r (fun _ => j) n ∉ K := by
  classical
  by_contra hbad
  have hbad' : ∀ᶠ n in freeFilter U, ∃ j : ℕ, 1 ≤ j ∧ j ≤ i n ∧
      rescaledOrbit c r (fun _ => j) n ∈ K := by
    have hh := U.1.eventually_not.mpr hbad
    exact hh.mono fun n hn => by
      push Not at hn
      obtain ⟨j, h₁, h₂, h₃⟩ := hn
      exact ⟨j, h₁, h₂, h₃⟩
  choose j hj using (show ∀ n, ∃ j : ℕ, (∃ j, 1 ≤ j ∧ j ≤ i n ∧
      rescaledOrbit c r (fun _ => j) n ∈ K) →
      1 ≤ j ∧ j ≤ i n ∧ rescaledOrbit c r (fun _ => j) n ∈ K by
    intro n
    by_cases h : ∃ j, 1 ≤ j ∧ j ≤ i n ∧ rescaledOrbit c r (fun _ => j) n ∈ K
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun hn => (h hn).elim⟩)
  have hj' := hbad'.mono fun n hn => hj n hn
  have : NeBot (freeFilter U) := U.1.neBot
  obtain ⟨v, hvK, hv⟩ := hK.ultrafilter_le_nhds (U.1.map (rescaledOrbit c r j)) (by
    rw [Filter.le_principal_iff]
    exact hj'.mono (fun _ hn => hn.2.2))
  obtain ⟨δ, hδ, hiδ⟩ := hi
  have hje : j ∈ Specs.YeChenExp.Scales.effectiveTimes c U r :=
    ⟨δ, hδ, by
      filter_upwards [hiδ, hj'] with n hn hn'
      exact hn.trans (b_antitone c hn'.2.1)⟩
  have hvc : v ∈ singularCandidateSet c U r := by
    rw [singularCandidateSet_eq_effectiveLimits c U r hc hr]
    exact mem_insert_of_mem _ ⟨j, hje, hj'.mono (fun _ hn => hn.1), hv⟩
  have hva := hKA hvK
  rw [hA] at hva
  exact connectedComponentIn_subset _ _ hva (subset_closure hvc)

private theorem first_entry_excludes_width_drop {c U r x s Γ m v V}
    (hr : Specs.YeChenExp.Scales.IsScale U r) (hV : IsOpen V)
    (hv : v ∈ V) (hv0 : v ≠ 0)
    (hmark : Tendsto (fun n => normalizedOrbit c r x n (s n)) (freeFilter U) (𝓝 v))
    (hfirst : ∀ᶠ n in freeFilter U, ∀ j < s n, normalizedOrbit c r x n j ∉ V) :
    ¬ ∃ D, MWidthTail.IsWidthDropReturn U c Γ true x s m (fun _ => 1) D := by
  rintro ⟨D, _, hD, _, hsmall, _⟩
  have hsmall' : Tendsto (fun n =>
      (lagPoint c (x n) (s n) (D n) - lagPoint c (x n) (s n) 0) /
        lagPoint c (x n) (s n) 0) (freeFilter U) (𝓝 0) := by
    apply (Asymptotics.isLittleO_one_iff ℝ).mp
    exact hsmall
  have hprod := hsmall'.mul hmark
  rw [zero_mul] at hprod
  have hnear := hprod.add hmark
  rw [zero_add] at hnear
  have hlag : Tendsto (fun n => normalizedOrbit c r x n (s n - D n))
      (freeFilter U) (𝓝 v) := by
    apply hnear.congr'
    have hnonzero := hmark.eventually (isOpen_ne.mem_nhds hv0)
    filter_upwards [hnonzero] with n hn
    have hy : (Specs.YeChenExp.Exp.f c)^[s n] (x n) ≠ 0 := by
      intro hy
      apply hn
      simp [normalizedOrbit, hy]
    have hrn : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr.1 n).ne'
    simp only [normalizedOrbit, Specs.YeChenExp.CPuzzleDef.lagPoint, Nat.sub_zero]
    field_simp
    ring
  have hc := hlag.eventually (hV.mem_nhds hv)
  have : NeBot (freeFilter U) := U.1.neBot
  obtain ⟨n, hn, hp, hd⟩ := (hc.and (hfirst.and hD)).exists
  exact hp _ (by omega) hn


open private simplyConnected_of_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
open private pair_comp from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk

/-- Successive logarithms through a marked preimage, when the target disk
avoids the singular orbit up to the specified lag (starting with zero). -/
private theorem exists_biholomorphic_iterate_inverse {c : ℂ} (hc : c ≠ 0)
    (i : ℕ) {V : Set ℂ} (hV : IsOpen V) (hsc : IsSimplyConnected V)
    (havoid : ∀ j < i, Specs.YeChenExp.Exp.a c j ∉ V)
    {x : ℂ} (hx : (Specs.YeChenExp.Exp.f c)^[i] x ∈ V) :
    ∃ W J, x ∈ W ∧ BiholomorphicPair W V ((Specs.YeChenExp.Exp.f c)^[i]) J := by
  induction i generalizing x with
  | zero =>
    refine ⟨V, id, hx, ⟨⟨hV, fun z _ => differentiableAt_id⟩,
      ⟨hV, fun z _ => differentiableAt_id⟩, ?_, ?_, ?_, ?_⟩⟩
    all_goals exact fun _ hz => by simp_all
  | succ i ih =>
    have hxf : (Specs.YeChenExp.Exp.f c)^[i] (Specs.YeChenExp.Exp.f c x) ∈ V := by
      simpa only [iterate_succ_apply] using hx
    obtain ⟨W, I, hWI, hpair⟩ := ih (fun j hj => havoid j (by omega)) hxf
    have h0W : (0 : ℂ) ∉ W := fun h0 => havoid i (by omega) (hpair.2.2.1 h0)
    have hxW : x ∈ Specs.YeChenExp.Exp.f c ⁻¹' W := hWI
    obtain ⟨J, hJ⟩ := f_preimage_biholomorphic hc hpair.1.1
      (simplyConnected_of_pair hpair hsc)
      (fun he => h0W (he ▸ mem_univ _)) h0W x hxW
    refine ⟨_, J ∘ I, mem_connectedComponentIn hxW, ?_⟩
    simpa only [iterate_succ] using pair_comp hpair hJ

/-- The irrational angle condition makes the pullback action at the
fixed point nontrivial, even for unoriented lines. -/
private theorem circle_exp_not_real {θ : ℝ} (hi : Irrational (θ / (2 * Real.pi))) :
    starRingEnd ℂ (Circle.exp θ : ℂ) ≠ (Circle.exp θ : ℂ) := by
  intro heq
  have hsq : (Circle.exp θ : ℂ) * (Circle.exp θ : ℂ) = 1 := by
    calc
      _ = (Circle.exp θ : ℂ) * starRingEnd ℂ (Circle.exp θ : ℂ) := by rw [heq]
      _ = 1 := by
        rw [Complex.mul_conj, ← Complex.sq_norm]
        simp
  have hs : Circle.exp (θ + θ) = 1 := by
    apply Subtype.ext
    rw [Circle.exp_add]
    exact hsq
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (hs.trans Circle.exp_zero.symm)
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  apply hi
  refine ⟨(m : ℚ) / 2, ?_⟩
  push_cast
  symm
  apply (div_eq_iff hp).mpr
  linarith

private theorem continuous_field_fixed_point {D V : Set ℂ} {H ν : ℂ → ℂ} {p : ℂ}
    (hD : IsOpen D) (hp : p ∈ D) (hm : MapsTo H D V)
    (hH : ConformalOn D H) (hν : ContinuousOn ν V)
    (hpfix : H p = p) (hνp : ν p ≠ 0)
    (hinv : pullback H ν =ᵐ[Base.planeArea.restrict D] ν)
    (hsub : D ⊆ V) :
    starRingEnd ℂ (deriv H p) = deriv H p := by
  have hDdiff : DifferentiableOn ℂ H D := fun z hz => (hH.1.2 z hz).differentiableWithinAt
  have hd := (hDdiff.deriv hD).continuousOn
  have hconj : ContinuousOn (fun z => starRingEnd ℂ (deriv H z)) D :=
    Complex.continuous_conj.continuousOn.comp hd (mapsTo_univ _ _)
  have hpb : ContinuousOn (pullback H ν) D :=
    (hν.comp hDdiff.continuousOn hm).mul (hconj.div hd hH.2)
  have h := (Measure.eqOn_open_of_ae_eq hinv hD hpb (hν.mono hsub)) hp
  change ν (H p) * (starRingEnd ℂ (deriv H p) / deriv H p) = ν p at h
  rw [hpfix] at h
  have ht : starRingEnd ℂ (deriv H p) / deriv H p = 1 := by
    apply mul_left_cancel₀ hνp
    simpa only [mul_one] using h
  simpa using (div_eq_iff (hH.2 p hp)).mp ht


private theorem scale_pair {R : ℂ} (hR : R ≠ 0) :
    BiholomorphicPair univ univ (fun z => R * z) (fun z => z / R) := by
  refine ⟨⟨isOpen_univ, fun z _ => ?_⟩, ⟨isOpen_univ, fun z _ => ?_⟩,
    mapsTo_univ _ _, mapsTo_univ _ _, ?_, ?_⟩
  · exact differentiableAt_id.const_mul _
  · exact differentiableAt_id.div_const R
  · intro z _
    simp [mul_div_cancel_left₀ _ hR]
  · intro z _
    simp [mul_div_cancel₀ _ hR]

private theorem uniform_diskError_of_mean {μ : ℂ → ℂ} {x : ℕ → ℂ}
    (hμ : AEMeasurable μ Base.planeArea) (hbound : ∀ᵐ z ∂Base.planeArea, ‖μ z‖ ≤ 1)
    (hu : ∀ n, ‖μ (x n)‖ = 1)
    (hmean : ∀ ε > 0, ∃ δ > 0, ∀ n t, 0 < t → t < δ →
      Field.meanNormError μ (x n) t < ε) :
    M131.UniformDiskError μ x := by
  intro ε hε
  obtain ⟨δ, hδ, hmean⟩ := hmean ε hε
  refine ⟨δ, hδ, fun n t ht htδ => ?_⟩
  have hInt : IntegrableOn (fun z => μ z - μ (x n)) (Base.disk (x n) t) Base.planeArea := by
    apply (integrableOn_const (C := (2 : ℝ)) (measure_ball_lt_top (μ := Base.planeArea)).ne).mono'
    · exact (hμ.mono_measure Measure.restrict_le_self).sub aemeasurable_const |>.aestronglyMeasurable
    · filter_upwards [ae_restrict_of_ae hbound] with z hz
      exact (norm_sub_le _ _).trans (by rw [hu n]; linarith)
  rw [← ofReal_integral_norm_eq_lintegral_enorm hInt]
  have hlt := (div_lt_iff₀ (by positivity : 0 < Real.pi * t ^ 2)).mp (hmean n t ht htδ)
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by simpa [mul_comm] using hlt)

open private component_nonconstant pullback_eqOn_of_eqOn pullback_id from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws
open private chart_deriv_ne_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M131

private theorem iterate_preserves_coefficient {c : ℂ} {μ : ℂ → ℂ}
    (hc : c ≠ 0) (hμ : Field.InvariantCoefficient (Specs.YeChenExp.Exp.f c) μ) (s : ℕ) :
    pullback ((Specs.YeChenExp.Exp.f c)^[s]) μ =ᵐ[Base.planeArea.restrict univ] μ := by
  have hf := iterate_conformal hc 1
  have hf' : ConformalOn univ (Specs.YeChenExp.Exp.f c) := by
    change ConformalOn univ (f c)
    simpa only [iterate_one] using hf
  exact invariant_pullback_iterate univ _ μ hf'.1
    (component_nonconstant isOpen_univ hf'.2) (mapsTo_univ _ _)
    (by simpa [Field.InvariantCoefficient] using hμ) s

private theorem lift_pullback_eq {c : ℂ} {μ I S : ℂ → ℂ} {V : Set ℂ} {s : ℕ}
    (hc : c ≠ 0) (hμ : Field.InvariantCoefficient (Specs.YeChenExp.Exp.f c) μ)
    (hI : Base.UnivalentOn V I) (hS : EqOn ((Specs.YeChenExp.Exp.f c)^[s] ∘ I) S V) :
    pullback I μ =ᵐ[Base.planeArea.restrict V] pullback S μ := by
  have hcomp := pullback_comp V univ I ((Specs.YeChenExp.Exp.f c)^[s]) μ hI.1
    (iterate_conformal hc s).1 (mapsTo_univ _ _)
  have hcongr := pullback_congr_ae V univ I _ _ hI.1
    (component_nonconstant hI.1.1 (fun _ hz => chart_deriv_ne_zero hI hz))
    MeasurableSet.univ.nullMeasurableSet (mapsTo_univ _ _) (iterate_preserves_coefficient hc hμ s)
  apply hcongr.symm.trans
  exact (ae_restrict_iff' hI.1.1.measurableSet).mpr
    (Eventually.of_forall fun z hz =>
      (hcomp hz).symm.trans (pullback_eqOn_of_eqOn hI.1.1 hS hz))

private theorem field_contradiction_after_lifting
    {c : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {s t : ℕ → ℕ} {I : ℕ → ℂ → ℂ} {a : ℕ → ℂ} {V : Set ℂ}
    {v p : ℂ} {H : ℂ → ℂ}
    (hr : Specs.YeChenExp.Scales.IsScale U r)
    (hd : M131.ChartPullbackData (freeFilter U) c (fun _ => V) V I a v s μ)
    (hμ : Field.InvariantCoefficient (Specs.YeChenExp.Exp.f c) μ)
    (hlift : ∀ᶠ n in freeFilter U, EqOn ((Specs.YeChenExp.Exp.f c)^[s n] ∘ I n)
      (fun z => (r n : ℂ) * z) V)
    (hH : ConformalOn V H) (hm : MapsTo H V V)
    (hconv : TendstoLocallyUniformlyOn
      (Specs.YeChenExp.Scales.rescaledIterate c r t) H (freeFilter U) V)
    (hp : p ∈ V) (hfix : H p = p)
    (hdp : starRingEnd ℂ (deriv H p) ≠ deriv H p) : False := by
  let S (n : ℕ) (z : ℂ) := (r n : ℂ) * z
  let F := Specs.YeChenExp.Scales.rescaledIterate c r t
  let ν (n : ℕ) := pullback (S n) μ
  have hV := hH.1.1
  have : NeBot (freeFilter U) := U.1.neBot
  obtain ⟨Q, ω, _, _, hQ, _, _, hω, hlimit⟩ :=
    lebesgue_chart_pullback_ultralimit U c _ V I a v s μ hd
  have hI : ∀ᶠ n in freeFilter U, Base.UnivalentOn V (I n) := hd.2.2.2.2.1
  have hEq : ∀ᶠ n in freeFilter U, pullback (I n) μ =ᵐ[Base.planeArea.restrict V] ν n := by
    filter_upwards [hI, hlift] with n hn he
    exact lift_pullback_eq hd.1 hμ hn he
  have hL : Field.LocallyL1ConvergesOn (freeFilter U) (fun _ => V) V ν
      (M131.limitCoefficient Q ω) := by
    intro K hK hKV
    obtain ⟨hlim, hInt, ht⟩ := hlimit hK hKV
    have hEqK := hEq.mono fun _ h => ae_restrict_of_ae_restrict_of_subset hKV h
    refine ⟨hlim, ?_, ht.congr' ?_⟩
    · filter_upwards [hInt, hEqK] with n hn he
      exact ⟨hn.1, hn.2.congr he⟩
    · filter_upwards [hEqK] with n he
      exact integral_congr_ae (he.mono fun z hz => congrArg (fun z' =>
        ‖z' - M131.limitCoefficient Q ω z‖) hz)
  have hF (n : ℕ) : HolomorphicOn univ (F n) := by
    refine ⟨isOpen_univ, fun z _ => ?_⟩
    exact (((iterate_conformal hd.1 (t n)).1.2 _ (mem_univ _)).comp z
      (differentiableAt_id.const_mul _)).div_const _
  have hFc : Limits.HolomorphicConvergesOn (freeFilter U) (fun _ => V) V F H :=
    ⟨hH.1, Eventually.of_forall (fun n => ⟨hV, fun z _ => (hF n).2 z (mem_univ _)⟩),
      fun _ hK hKV => ⟨Eventually.of_forall (fun _ => hKV),
        (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).mp hconv _ hKV hK⟩⟩
  have hLp := pullback_locallyL1_of_conformal (freeFilter U) (fun _ => V) (fun _ => V)
    V V F H ν (M131.limitCoefficient Q ω) hFc hH.2 hV hm hL
  have hInv (n : ℕ) : pullback (F n) (ν n) =ᵐ[Base.planeArea.restrict univ] ν n := by
    have hn : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr.1 n).ne'
    apply (coordinate_invariance univ univ (S n) (fun z => z / (r n : ℂ))
      (F n) ((Specs.YeChenExp.Exp.f c)^[t n]) μ (scale_pair hn) (hF n)
      (mapsTo_univ _ _) (iterate_conformal hd.1 (t n)).1 (mapsTo_univ _ _) ?_).mp
      (iterate_preserves_coefficient hd.1 hμ _)
    intro z _
    change (r n : ℂ) * ((Specs.YeChenExp.Exp.f c)^[t n] ((r n : ℂ) * z) / (r n : ℂ)) = _
    exact mul_div_cancel₀ _ hn
  have hInvlim := ae_invariance_of_locallyL1 (freeFilter U) (fun _ => V) (fun _ => V)
    V V F H ν (M131.limitCoefficient Q ω) hV Subset.rfl hL hLp
    (Eventually.of_forall fun n => ae_restrict_of_ae_restrict_of_subset (subset_univ _) (hInv n))
  have hdQ := (show DifferentiableOn ℂ Q V from
    fun z hz => (hQ.1.2 z hz).differentiableWithinAt).deriv hV |>.continuousOn
  have hνcont : ContinuousOn (M131.limitCoefficient Q ω) V :=
    continuousOn_const.mul
      ((Complex.continuous_conj.continuousOn.comp hdQ (mapsTo_univ _ _)).div hdQ
        (fun _ hz => chart_deriv_ne_zero hQ hz))
  have hνp : M131.limitCoefficient Q ω p ≠ 0 :=
    mul_ne_zero (fun he => by simp [he] at hω)
      (div_ne_zero (map_ne_zero (starRingEnd ℂ) |>.mpr (chart_deriv_ne_zero hQ hp)) (chart_deriv_ne_zero hQ hp))
  exact hdp (continuous_field_fixed_point hV hp hm hH hνcont hfix hνp hInvlim Subset.rfl)


private theorem scaled_ball_chart {A : Set ℂ} {P Q : ℂ → ℂ}
    (hPQ : BiholomorphicPair Base.unitDisk A P Q) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    BiholomorphicPair Base.unitDisk (P '' ball 0 ρ)
      (fun z => P ((ρ : ℂ) * z)) (fun w => Q w / (ρ : ℂ)) := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hball : ball (0 : ℂ) ρ ⊆ Base.unitDisk := ball_subset_ball hρ₁
  have hmem (z : ℂ) (hz : z ∈ Base.unitDisk) : (ρ : ℂ) * z ∈ ball 0 ρ := by
    apply mem_ball_zero_iff.mpr
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.mp hz)
  have hopen : IsOpen (P '' ball 0 ρ) := by
    have he : P '' ball 0 ρ = A ∩ Q ⁻¹' ball 0 ρ := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨hPQ.2.2.1 (hball hz), ?_⟩
        change Q (P z) ∈ ball 0 ρ
        rwa [hPQ.2.2.2.2.1 (hball hz)]
      · rintro ⟨hw, hQw⟩
        exact ⟨Q w, hQw, hPQ.2.2.2.2.2 hw⟩
    rw [he]
    exact ContinuousOn.isOpen_inter_preimage
      (fun w hw => (hPQ.2.1.2 w hw).continuousAt.continuousWithinAt) hPQ.2.1.1 isOpen_ball
  refine ⟨⟨hPQ.1.1, ?_⟩, ⟨hopen, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (hPQ.1.2 _ (hball (hmem z hz))).comp z (differentiableAt_id.const_mul _)
  · rintro _ ⟨z, hz, rfl⟩
    exact (hPQ.2.1.2 _ (hPQ.2.2.1 (hball hz))).div_const _
  · exact fun z hz => ⟨_, hmem z hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    change Q (P z) / (ρ : ℂ) ∈ ball 0 1
    rw [mem_ball_zero_iff, hPQ.2.2.2.2.1 (hball hz), norm_div, Complex.norm_real,
      Real.norm_of_nonneg hρ.le, div_lt_iff₀ hρ, one_mul]
    exact mem_ball_zero_iff.mp hz
  · intro z hz
    change Q (P ((ρ : ℂ) * z)) / (ρ : ℂ) = z
    rw [hPQ.2.2.2.2.1 (hball (hmem z hz)), mul_div_cancel_left₀ _ hρc]
  · rintro _ ⟨z, hz, rfl⟩
    change P ((ρ : ℂ) * (Q (P z) / (ρ : ℂ))) = P z
    rw [hPQ.2.2.2.2.1 (hball hz), mul_div_cancel₀ _ hρc]

open private pair_symm deriv_eq_of_eqOn_open pair_deriv_mul from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk

private theorem diskImage_isSimplyConnected {V : Set ℂ} {P Q : ℂ → ℂ}
    (hPQ : BiholomorphicPair Base.unitDisk V P Q) : IsSimplyConnected V := by
  let : ContractibleSpace Base.unitDisk :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
  exact simplyConnected_of_pair (pair_symm hPQ) (inferInstance : SimplyConnectedSpace Base.unitDisk)

private theorem restrict_rotation_to_ball {A : Set ℂ} {P Q H : ℂ → ℂ}
    (hPQ : BiholomorphicPair Base.unitDisk A P Q) (hH : ConformalOn A H) (hm : MapsTo H A A)
    {θ ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (heq : EqOn (Q ∘ H ∘ P) (fun z => (Circle.exp θ : ℂ) * z) Base.unitDisk) :
    let V := P '' ball 0 ρ
    ConformalOn V H ∧ MapsTo H V V ∧ H (P 0) = P 0 ∧ deriv H (P 0) = (Circle.exp θ : ℂ) := by
  let u : ℂ := Circle.exp θ
  have h0 : (0 : ℂ) ∈ Base.unitDisk := mem_ball_self zero_lt_one
  have hnorm : ‖u‖ = 1 := by simp [u]
  have hmU : MapsTo (fun z => u * z) Base.unitDisk Base.unitDisk := by
    intro z hz
    change u * z ∈ ball 0 1
    simpa only [mem_ball_zero_iff, norm_mul, hnorm, one_mul] using (show z ∈ ball 0 1 from hz)
  have hforward : EqOn (H ∘ P) (P ∘ fun z => u * z) Base.unitDisk := by
    intro z hz
    have h := congrArg P (heq hz)
    exact (hPQ.2.2.2.2.2 (hm (hPQ.2.2.1 hz))).symm.trans h
  have hfix : H (P 0) = P 0 := by simpa using hforward h0
  have hVo := (scaled_ball_chart hPQ hρ hρ₁).2.1.1
  have hsub : P '' ball 0 ρ ⊆ A := image_subset_iff.mpr (fun _ hz => hPQ.2.2.1 (ball_subset_ball hρ₁ hz))
  refine ⟨⟨⟨hVo, fun z hz => hH.1.2 z (hsub hz)⟩, fun z hz => hH.2 z (hsub hz)⟩,
    ?_, hfix, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨u * z, ?_, (hforward (ball_subset_ball hρ₁ hz)).symm⟩
    simpa only [mem_ball_zero_iff, norm_mul, hnorm, one_mul] using hz
  · have he := deriv_eq_of_eqOn_open hPQ.1.1 h0 hforward
    rw [deriv_comp _ (hH.1.2 _ (hPQ.2.2.1 h0)) (hPQ.1.2 _ h0),
      deriv_comp _ (hPQ.1.2 _ (hmU h0)) (differentiableAt_id.const_mul u)] at he
    have he' : deriv H (P 0) * deriv P 0 = deriv P 0 * u := by
      simpa using he
    have hp : deriv P 0 ≠ 0 := by
      have hd := pair_deriv_mul hPQ h0
      exact fun h => by simp [h] at hd
    exact mul_right_cancel₀ hp (he'.trans (mul_comm _ _))


private theorem field_contradiction_from_marked_lifts
    {c : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {s t : ℕ → ℕ} {x a : ℕ → ℂ} {V : Set ℂ} {v p : ℂ} {H : ℂ → ℂ}
    (hr : Specs.YeChenExp.Scales.IsScale U r)
    (hStanding : Standing.Standing_value c μ)
    (hV : IsDomain V) (hv : v ∈ V) (ha : Tendsto a (freeFilter U) (𝓝 v))
    (hx : ∃ E : Set ℂ, Bornology.IsBounded E ∧ (∀ n, x n ∈ E) ∧
      (∀ p ∈ E, Field.IsLebesguePoint μ p ∧ ‖μ p‖ = 1) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ p ∈ E, ∀ t : ℝ, 0 < t → t < δ →
        Field.meanNormError μ p t < ε)
    (hlift : ∀ᶠ n in freeFilter U, ∃ I, I (a n) = x n ∧ Base.UnivalentOn V I ∧
      EqOn ((Specs.YeChenExp.Exp.f c)^[s n] ∘ I) (fun z => (r n : ℂ) * z) V)
    (hH : ConformalOn V H) (hm : MapsTo H V V)
    (hconv : TendstoLocallyUniformlyOn
      (Specs.YeChenExp.Scales.rescaledIterate c r t) H (freeFilter U) V)
    (hp : p ∈ V) (hfix : H p = p)
    (hdp : starRingEnd ℂ (deriv H p) ≠ deriv H p) : False := by
  classical
  choose I hI using (show ∀ n, ∃ I : ℂ → ℂ, I (a n) = x n ∧
      ((∃ J, J (a n) = x n ∧ Base.UnivalentOn V J ∧
        EqOn ((Specs.YeChenExp.Exp.f c)^[s n] ∘ J) (fun z => (r n : ℂ) * z) V) →
        Base.UnivalentOn V I ∧
        EqOn ((Specs.YeChenExp.Exp.f c)^[s n] ∘ I) (fun z => (r n : ℂ) * z) V) by
    intro n
    by_cases h : ∃ J, J (a n) = x n ∧ Base.UnivalentOn V J ∧
        EqOn ((Specs.YeChenExp.Exp.f c)^[s n] ∘ J) (fun z => (r n : ℂ) * z) V
    · obtain ⟨J, hmark, hg⟩ := h
      exact ⟨J, hmark, fun _ => hg⟩
    · exact ⟨fun _ => x n, rfl, fun he => (h he).elim⟩)
  have hIE := hlift.mono fun n hn => (hI n).2 hn
  have hS : TendstoLocallyUniformlyOn (fun n z => (r n : ℂ) * z) (fun _ => 0)
      (freeFilter U) V := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hV.2.1).mpr
    intro K _ hK
    obtain ⟨B, hB, hKb⟩ := hK.isBounded.exists_pos_norm_le
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hsmall := hr.2.eventually (gt_mem_nhds (div_pos hε hB))
    filter_upwards [hsmall] with n hn z hz
    have hmul := (lt_div_iff₀ hB).mp hn
    simpa [dist_eq_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le,
      norm_sub_rev] using (mul_le_mul_of_nonneg_left (hKb z hz) (hr.1 n).le).trans_lt hmul
  have hCollapse : TendstoLocallyUniformlyOn (fun n => (Specs.YeChenExp.Exp.f c)^[s n] ∘ I n)
      (fun _ => 0) (freeFilter U) V := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hV.2.1).mpr
    intro K hKV hK
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hV.2.1).mp hS K hKV hK) ε hε, hIE]
      with n hn he z hz
    simpa only [he.2 (hKV hz)] using hn z hz
  obtain ⟨E, hE, hxE, hLeb, hmean⟩ := hx
  obtain ⟨hμ, S, _, _, _, hnorm⟩ := hStanding.2.2.2.1
  have hμle : ∀ᵐ z ∂Base.planeArea, ‖μ z‖ ≤ 1 :=
    hnorm.mono fun z hz => by
      change ‖μ z‖ = S.indicator (fun _ => (1 : ℝ)) z at hz
      rw [hz]
      exact indicator_le_self' (fun _ _ => zero_le_one) z
  have hUnit (n : ℕ) : ‖μ (I n (a n))‖ = 1 := (hI n).1 ▸ (hLeb _ (hxE n)).2
  have hErr : M131.UniformDiskError μ (fun n => I n (a n)) :=
    uniform_diskError_of_mean hμ hμle hUnit
      (fun ε hε => by
        obtain ⟨δ, hδ, he⟩ := hmean ε hε
        exact ⟨δ, hδ, fun n t ht htδ => (hI n).1 ▸ he (x n) (hxE n) t ht htδ⟩)
  obtain ⟨B, _, hB⟩ := hE.exists_pos_norm_le
  have hData : M131.ChartPullbackData (freeFilter U) c (fun _ => V) V I a v s μ :=
    ⟨hStanding.1, hV, hv, fun _ _ h => Eventually.of_forall fun _ => h,
      hIE.mono (fun _ h => h.1), ha,
      Eventually.of_forall (fun n => by rw [hStanding.2.1]; trivial),
      ⟨B, Eventually.of_forall (fun n => (hI n).1 ▸ hB _ (hxE n))⟩,
      ⟨V, hV.2.1, hv, Or.inl hCollapse⟩, hμ, hUnit, hErr⟩
  exact field_contradiction_after_lifting hr hData hStanding.2.2.2.2
    (hIE.mono (fun _ h => h.2)) hH hm hconv hp hfix hdp


private theorem scale_pair_image {R : ℂ} (hR : R ≠ 0) {W : Set ℂ} (hW : IsOpen W) :
    BiholomorphicPair W ((fun z => R * z) '' W) (fun z => R * z) (fun z => z / R) := by
  have h := scale_pair hR
  refine ⟨⟨hW, fun z _ => h.1.2 z (mem_univ _)⟩, ⟨?_, fun z _ => h.2.1.2 z (mem_univ _)⟩,
    fun z hz => mem_image_of_mem _ hz, ?_, ?_, ?_⟩
  · exact (Homeomorph.mulLeft₀ R hR).isOpenMap W hW
  · rintro _ ⟨z, hz, rfl⟩
    simpa only [mul_div_cancel_left₀ _ hR] using hz
  · exact fun z _ => h.2.2.2.2.1 (mem_univ z)
  · exact fun z _ => h.2.2.2.2.2 (mem_univ z)

private theorem green_height_tendsto_atTop {U : FreeUltrafilter} {W : Set ℂ}
    (hW : Geometry.IsRiemannComponent W 0) {y : ℕ → ℂ}
    (hy : Tendsto y (freeFilter U) (𝓝 0)) (hy0 : ∀ᶠ n in freeFilter U, y n ≠ 0) :
    Tendsto (fun n => (Geometry.green W 0 (y n)).toReal) (freeFilter U) atTop := by
  classical
  obtain ⟨_, hpair, h0, _⟩ := normalized_riemann_pair hW
  let φ := (Geometry.normalizedRiemannPair W 0).2
  have h0W : (0 : ℂ) ∈ connectedComponentIn W 0 := mem_connectedComponentIn hW.2.1
  have hφ0 : φ 0 = 0 := by
    nth_rw 1 [← h0]
    exact hpair.2.2.2.2.1 (mem_ball_self zero_lt_one)
  have hφ := ((hpair.2.1.2 0 h0W).continuousAt.tendsto.comp hy).norm
  rw [show ‖φ 0‖ = 0 by rw [hφ0, norm_zero]] at hφ
  have hhits := hy.eventually (hpair.2.1.1.mem_nhds h0W)
  have hφnz : ∀ᶠ n in freeFilter U, 0 < ‖φ (y n)‖ := by
    filter_upwards [hhits, hy0] with n hn hn0
    exact norm_pos_iff.mpr fun h => hn0 ((hpair.2.2.2.2.2.injOn hn h0W)
      (h.trans hφ0.symm))
  have hlog := Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hφ, hφnz⟩)
  apply (tendsto_neg_atTop_iff.mpr hlog).congr'
  filter_upwards [hhits, hy0, hφnz] with n hn hn0 hnpos
  have hn₁ : ‖φ (y n)‖ < 1 := mem_ball_zero_iff.mp (hpair.2.2.2.1 hn)
  simp only [Geometry.green, hW.2.1, hn0, hW, not_true_eq_false, true_and, ↓reduceIte]
  split_ifs with hh
  swap
  · exact (hh hn).elim
  exact (ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos hnpos.le hn₁.le))).symm

private theorem effective_marked_inverse_scaled
    {c U r d a x i} {s : ℕ → ℕ} {W K : Set ℂ}
    (hc : c ≠ 0) (hrec : Specs.YeChenExp.Exp.Recurs c)
    (hr : Specs.YeChenExp.Scales.IsScale U r)
    (hi : i ∈ Specs.YeChenExp.Scales.effectiveTimes c U r)
    (hK : IsCompact K) (hKA : K ⊆ returnComponent c U r d a)
    (hA : returnComponent c U r d a = connectedComponentIn (closedSingularSet c U r)ᶜ a)
    (hW : IsOpen W) (hWsc : IsSimplyConnected W) (hWK : W ⊆ K) (hW0 : 0 ∉ W)
    (hz : ∀ᶠ n in freeFilter U, normalizedOrbit c r x n (s n) ∈ W)
    (his : ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ s n) :
    ∀ᶠ n in freeFilter U, ∃ J, IsMarkedInverse c (i n) ((fun z => (r n : ℂ) * z) '' W)
      (lagPoint c (x n) (s n) 0) (lagPoint c (x n) (s n) (i n)) J := by
  filter_upwards [eventual_effective_orbit_avoids hrec hr hi hK hKA hA, hz, his] with n hn hz his
  let R := (r n : ℂ)
  have hR : R ≠ 0 := Complex.ofReal_ne_zero.mpr (hr.1 n).ne'
  let V := (fun z => R * z) '' W
  have hzV : lagPoint c (x n) (s n) 0 ∈ V := by
    refine ⟨_, hz, ?_⟩
    change R * ((Specs.YeChenExp.Exp.f c)^[s n] (x n) / R) = _
    rw [mul_div_cancel₀ _ hR]
    rfl
  have hav : ∀ j < i n, Specs.YeChenExp.Exp.a c j ∉ V := by
    intro j hj
    rintro ⟨z, hzW, hzj⟩
    by_cases hj0 : j = 0
    · subst j
      have hz0 : z = 0 := (mul_eq_zero.mp hzj).resolve_left hR
      exact hW0 (hz0 ▸ hzW)
    · have hz' : rescaledOrbit c r (fun _ => j) n = z := by
        change Specs.YeChenExp.Exp.a c j / R = z
        rw [← hzj, mul_div_cancel_left₀ _ hR]
      exact hn j (by omega) hj.le (hz'.symm ▸ hWK hzW)
  have hforward : (Specs.YeChenExp.Exp.f c)^[i n] (lagPoint c (x n) (s n) (i n)) =
      lagPoint c (x n) (s n) 0 := by
    change (Specs.YeChenExp.Exp.f c)^[i n] ((Specs.YeChenExp.Exp.f c)^[s n - i n] (x n)) =
      (Specs.YeChenExp.Exp.f c)^[s n] (x n)
    rw [← iterate_add_apply, Nat.add_comm (i n), Nat.sub_add_cancel his.2]
  obtain ⟨O, J, hyO, hp⟩ := exists_biholomorphic_iterate_inverse hc (i n)
    (scale_pair_image hR hW).2.1.1
    ((Homeomorph.mulLeft₀ R hR).isSimplyConnected_image.mpr hWsc) hav (hforward ▸ hzV)
  exact ⟨J, hforward ▸ hp.2.2.2.2.1 hyO, ⟨hp.2.1, hp.2.2.2.2.2.injOn⟩, hp.2.2.2.2.2⟩


private theorem continue_first_entry_inverse {c μ U r d a x w v W K}
    {k s : ℕ → ℕ}
    (scale : M141.singular_orbit_scale_type)
    (extend : M162.continuation_on_hyperbolic_balls_type)
    (hd : LComponentData.LComponentData c μ U r d a)
    (hw : w ∈ returnComponent c U r d a)
    (hrec : ∀ ε > 0, ∀ᶠ n in freeFilter U, ∀ j ≤ k n,
      ‖w‖ - ε ≤ ‖normalizedOrbit c r x n j‖)
    (hfirst : ∀ᶠ n in freeFilter U, s n ≤ k n ∧
      ∀ j < s n, normalizedOrbit c r x n j ∉ W)
    (hpos : ∀ᶠ n in freeFilter U, 1 ≤ s n)
    (hmark : Tendsto (fun n => normalizedOrbit c r x n (s n)) (freeFilter U) (𝓝 v))
    (hvm : v ∈ W) (hK : IsCompact K) (hKA : K ⊆ returnComponent c U r d a)
    (hW : IsOpen W) (hWsc : IsSimplyConnected W) (hWK : W ⊆ K)
    (hR : ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ n in freeFilter U,
      let y := lagPoint c (x n) (s n) 0
      let V := (fun z => (r n : ℂ) * z) '' W
      b * ‖y‖ ≤ Geometry.conformalRadius V y ∧ Geometry.conformalRadius V y ≤ B * ‖y‖) :
    ∀ L > (0 : ℝ), ∀ᶠ n in freeFilter U, ∃ J,
      IsMarkedInverse c (s n)
        (Geometry.hyperbolicBall ((fun z => (r n : ℂ) * z) '' W)
          (lagPoint c (x n) (s n) 0) (ENNReal.ofReal L))
        (lagPoint c (x n) (s n) 0) (x n) J := by
  classical
  obtain ⟨hreg, hr, _, _, _, _, hA, _, hA0, _, _, _, _, _⟩ := hd
  have hc := hreg.1.1
  have hW0 : (0 : ℂ) ∉ W := fun h => hA0 (hKA (hWK h))
  have hv0 : v ≠ 0 := fun h => hW0 (h ▸ hvm)
  obtain ⟨_, _, _, _, _, _, b, _, hΓ, _, _⟩ := two_bands hc {0} isCompact_singleton
  let Γ := Specs.YeChenExp.TwoBands.highBandBoundary c b
  let U₀ := Specs.YeChenExp.CPuzzleDef.puzzlePiece c Γ 0 0
  have hz0def : Specs.YeChenExp.CPuzzleDef.PuzzlePieceDefined c Γ 0 0 := hΓ.2.2.2.2.1
  obtain ⟨hU₀, hU₀sc, hU₀proper⟩ := puzzlePiece_domain hΓ hz0def
  have hz0 : (0 : ℂ) ∈ U₀ := mem_connectedComponentIn hz0def
  have hU₀r := isRiemannComponent_of_domain hU₀.2.1 hU₀sc hU₀proper hz0
  let y (n : ℕ) (j : ℕ) := lagPoint c (x n) (s n) j
  let V (n : ℕ) := (fun z => (r n : ℂ) * z) '' W
  have hy (n : ℕ) (j : ℕ) : y n j =
      (r n : ℂ) * normalizedOrbit c r x n (s n - j) := by
    change _ = (r n : ℂ) * ((Specs.YeChenExp.Exp.f c)^[s n - j] (x n) / (r n : ℂ))
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hr.1 n).ne')]
    rfl
  have hy0 : Tendsto (fun n => y n 0) (freeFilter U) (𝓝 0) := by
    have hm := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr.2).mul hmark
    simpa only [Complex.ofReal_zero, zero_mul, hy, Nat.sub_zero, comp_apply] using hm
  have hy0ne : ∀ᶠ n in freeFilter U, y n 0 ≠ 0 :=
    hpos.mono fun n hn => iterate_ne_zero hc hn (x n)
  have hheight : Tendsto (fun n => (CHeightDef.lagHeight c Γ (x n) (s n) 0 0).toReal)
      (freeFilter U) atTop := by
    refine (green_height_tendsto_atTop hU₀r hy0 hy0ne).congr' ?_
    filter_upwards [hy0.eventually (hU₀.2.1.mem_nhds hz0)] with n hn
    change (Geometry.green U₀ 0 (y n 0)).toReal =
      (Geometry.green (Specs.YeChenExp.CPuzzleDef.puzzlePiece c Γ 0 (y n 0)) 0 (y n 0)).toReal
    rw [show Specs.YeChenExp.CPuzzleDef.puzzlePiece c Γ 0 (y n 0) = U₀ from (connectedComponentIn_eq hn).symm]
  have hzW := hmark.eventually (hW.mem_nhds hvm)
  have hyV : ∀ᶠ n in freeFilter U, y n 0 ∈ V n := by
    filter_upwards [hzW] with n hn
    exact ⟨_, hn, by rw [hy, Nat.sub_zero]⟩
  obtain ⟨B, hB, hKb⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU₀.2.1.mem_nhds hz0)
  have hVU₀ : ∀ᶠ n in freeFilter U, V n ⊆ U₀ := by
    filter_upwards [hr.2.eventually (gt_mem_nhds (div_pos hδ hB))] with n hn
    rintro _ ⟨z, hz, rfl⟩
    apply hδU
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le]
    exact (mul_le_mul_of_nonneg_left (hKb _ (hWK hz)) (hr.1 n).le).trans_lt
      ((lt_div_iff₀ hB).mp hn)
  have hhist : ∀ᶠ n in freeFilter U, 1 ≤ s n ∧
      Specs.YeChenExp.CPuzzleDef.PuzzleAdmissible c Γ (x n) (s n) 0 := by
    filter_upwards [hpos, hyV, hVU₀] with n hn hnv hsub
    exact ⟨hn, (puzzleAdmissible_iff c Γ (x n) (s n) 0).mpr
      (connectedComponentIn_subset _ _ (hsub hnv))⟩
  have hVdom : ∀ᶠ n in freeFilter U, IsOpen (V n) ∧ IsSimplyConnected (V n) ∧
      y n 0 ∈ V n ∧ V n ⊆ Specs.YeChenExp.CPuzzleDef.lagPiece c Γ (x n) (s n) 0 0 := by
    filter_upwards [hyV, hVU₀] with n hnv hsub
    have hRN := Complex.ofReal_ne_zero.mpr (hr.1 n).ne'
    refine ⟨(scale_pair_image hRN hW).2.1.1,
      (Homeomorph.mulLeft₀ _ hRN).isSimplyConnected_image.mpr hWsc, hnv, ?_⟩
    change V n ⊆ Specs.YeChenExp.CPuzzleDef.puzzlePiece c Γ 0 (y n 0)
    rw [show Specs.YeChenExp.CPuzzleDef.puzzlePiece c Γ 0 (y n 0) = U₀ from
      (connectedComponentIn_eq (hsub hnv)).symm]
    exact hsub
  let κ := ‖w‖ / 2
  have hκ : 0 < κ := half_pos (norm_pos_iff.mpr (fun he => hA0 (he ▸ hw)))
  have hlower : ∀ᶠ n in freeFilter U, ∀ j ≤ s n, κ * r n ≤ ‖y n j‖ := by
    filter_upwards [hrec κ hκ, hfirst] with n hn hsn j hj
    rw [hy, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le, mul_comm κ]
    apply mul_le_mul_of_nonneg_left _ (hr.1 n).le
    simpa only [show ‖w‖ - κ = κ by dsimp [κ]; ring] using hn _ (by omega)
  have hupper : ∀ᶠ n in freeFilter U, ‖y n 0‖ ≤ B * r n := by
    filter_upwards [hzW] with n hn
    rw [hy, Nat.sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hKb _ (hWK hn)) (hr.1 n).le
  let D := max 1 (B / κ)
  have hD : 1 ≤ D := le_max_left _ _
  obtain ⟨_, _, _, _, _, _, _, hbnd⟩ := scale c μ Γ hreg hΓ
  obtain ⟨M, hM, hheightBound⟩ := hbnd D hD
  have hheights : ∀ᶠ n in freeFilter U,
      (∀ i ∈ Finset.Ico 1 (s n), CHeightDef.lagHeight c Γ (x n) (s n) 0 i ≤ ENNReal.ofReal M) ∧
      (∀ i ∈ Finset.Ico 1 (s n), κ * r n ≤ ‖y n i‖) := by
    filter_upwards [hhist, hlower, hupper] with n hhn hln hun
    refine ⟨?_, fun i hi => hln i (Finset.mem_Ico.mp hi).2.le⟩
    intro i hi
    obtain ⟨hi₀, hi₁⟩ := Finset.mem_Ico.mp hi
    have hratio : ‖y n 0‖ ≤ D * ‖y n i‖ := by
      refine hun.trans ?_
      calc
        B * r n = (B / κ) * (κ * r n) := by field_simp
        _ ≤ D * (κ * r n) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hκ.le (hr.1 n).le)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hln i hi₁.le) (zero_le_one.trans hD)
    exact (hheightBound (x n) (s n) 0 i hhn.2 hi₀ hi₁.le (Or.inr hi₁) hratio).2
  obtain ⟨b₁, b₂, hb₁, hb₂, hcompare⟩ := hR
  have hrel : Tendsto (fun n => (CHeightDef.lagHeight c Γ (x n) (s n) 0 0).toReal)
      (freeFilter U) atTop ∧
      ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ n in freeFilter U, (1 : ℝ) = 1 ∧ 0 ∉ V n ∧
        b * ‖y n 0‖ ≤ Geometry.conformalRadius (V n) (y n 0) ∧
        Geometry.conformalRadius (V n) (y n 0) ≤ B * ‖y n 0‖ := by
    refine ⟨hheight, b₁, b₂, hb₁, hb₂, hcompare.mono fun n hn => ⟨rfl, ?_, hn⟩⟩
    rintro ⟨z, hz, he⟩
    have hz0 : z = 0 := (mul_eq_zero.mp he).resolve_left
      (Complex.ofReal_ne_zero.mpr (hr.1 n).ne')
    exact hW0 (hz0 ▸ hz)
  have heff (i : ℕ → ℕ) (hi : i ∈ Specs.YeChenExp.Scales.effectiveTimes c U r)
      (his : ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ s n) :=
    effective_marked_inverse_scaled hc hreg.2 hr hi hK hKA hA hW hWsc hWK hW0 hzW his
  have hnodrop := first_entry_excludes_width_drop (Γ := Γ) (m := fun _ => 0)
    hr hW hvm hv0 hmark (hfirst.mono fun _ h => h.2)
  intro L hL
  have hcont := extend c μ Γ U r (fun _ => 1) x s (fun _ => 0) true V
    hreg hΓ hr hhist M κ 1 hM.le hκ zero_lt_one hheights hVdom hrel heff hnodrop L hL
  simpa only [Specs.YeChenExp.CPuzzleDef.lagPoint, Nat.sub_self, iterate_zero, id_eq] using hcont


private theorem radius_image_formula {V : Set ℂ} {P Q : ℂ → ℂ}
    (hP : BiholomorphicPair Base.unitDisk V P Q) (hV : V ≠ univ)
    {z : ℂ} (hz : z ∈ Base.unitDisk) :
    Geometry.conformalRadius V (P z) = ‖deriv P z‖ * (1 - ‖z‖ ^ 2) := by
  have hpre : IsPreconnected V := (diskImage_isSimplyConnected hP).isPathConnected.isConnected.2
  have hconn : IsPreconnected Base.unitDisk := (convex_ball (0 : ℂ) 1).isPreconnected
  have hprop : Base.unitDisk ≠ univ := by
    intro h
    have hm : (1 : ℂ) ∈ Base.unitDisk := h.symm ▸ mem_univ _
    simp [Base.unitDisk, Base.disk, mem_ball_zero_iff] at hm
  have hr₁ := isRiemannComponent_of_domain hP.1.1
    (diskImage_isSimplyConnected (V := Base.unitDisk)
      (P := id) (Q := id) ⟨⟨hP.1.1, fun _ _ => differentiableAt_id⟩,
        ⟨hP.1.1, fun _ _ => differentiableAt_id⟩, mapsTo_id _, mapsTo_id _,
        leftInvOn_id _, rightInvOn_id _⟩) hprop hz
  have hpz := hP.2.2.1 hz
  have hr₂ := isRiemannComponent_of_domain hP.2.1.1 (diskImage_isSimplyConnected hP) hV hpz
  have he : IsBiholomorphism (connectedComponentIn Base.unitDisk z)
      (connectedComponentIn V (P z)) P := by
    rw [hconn.connectedComponentIn hz, hpre.connectedComponentIn hpz]
    exact ⟨Q, hP⟩
  rw [conformalRadius_covariance hr₁ hr₂ he, conformalRadius_unitDisk hz]

private theorem radii_scaled_comparable {U : FreeUltrafilter} {r : ℕ → ℝ} {a : ℕ → ℂ}
    {W K : Set ℂ} {P Q : ℂ → ℂ}
    (hr : Specs.YeChenExp.Scales.IsScale U r) (hP : BiholomorphicPair Base.unitDisk W P Q)
    (h0 : (0 : ℂ) ∉ W) (hK : IsCompact K) (hKn : K.Nonempty) (hKW : K ⊆ W)
    (ha : ∀ᶠ n in freeFilter U, a n ∈ K) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ n in freeFilter U,
      let y := (r n : ℂ) * a n
      let V := (fun z => (r n : ℂ) * z) '' W
      b * ‖y‖ ≤ Geometry.conformalRadius V y ∧ Geometry.conformalRadius V y ≤ B * ‖y‖ := by
  have hWproper : W ≠ univ := fun h => h0 (h ▸ mem_univ _)
  have hWsc := diskImage_isSimplyConnected hP
  have hPre := hWsc.isPathConnected.isConnected.2
  have hf : ContinuousOn (Geometry.conformalRadius W) W := by
    have hdiff : DifferentiableOn ℂ P Base.unitDisk := fun z hz =>
      (hP.1.2 z hz).differentiableWithinAt
    have hQ : ContinuousOn Q W := fun z hz => (hP.2.1.2 z hz).continuousAt.continuousWithinAt
    have hFormula : ContinuousOn (fun z => ‖deriv P (Q z)‖ * (1 - ‖Q z‖ ^ 2)) W :=
      ((hdiff.deriv hP.1.1).continuousOn.norm.comp hQ hP.2.2.2.1).mul
        (continuousOn_const.sub (hQ.norm.pow 2))
    refine hFormula.congr ?_
    intro z hz
    simpa only [hP.2.2.2.2.2 hz] using radius_image_formula hP hWproper (hP.2.2.2.1 hz)
  let g (z : ℂ) := Geometry.conformalRadius W z / ‖z‖
  have hg : ContinuousOn g W := hf.div continuous_norm.continuousOn
    (fun z hz => norm_ne_zero_iff.mpr (fun he => h0 (he ▸ hz)))
  have hgpos (z : ℂ) (hz : z ∈ W) : 0 < g z :=
    div_pos (conformalRadius_pos (isRiemannComponent_of_domain hP.2.1.1 hWsc hWproper hz))
      (norm_pos_iff.mpr (fun he => h0 (he ▸ hz)))
  obtain ⟨z, hz, hzmin⟩ := hK.exists_isMinOn hKn (hg.mono hKW)
  obtain ⟨w, hw, hwmax⟩ := hK.exists_isMaxOn hKn (hg.mono hKW)
  refine ⟨g z, g w, hgpos _ (hKW hz), hgpos _ (hKW hw), ?_⟩
  filter_upwards [ha] with n hn
  dsimp only
  let R := (r n : ℂ)
  let V := (fun z => R * z) '' W
  have hR : R ≠ 0 := Complex.ofReal_ne_zero.mpr (hr.1 n).ne'
  have hp := scale_pair_image hR hP.2.1.1
  have hVsc : IsSimplyConnected V := (Homeomorph.mulLeft₀ R hR).isSimplyConnected_image.mpr hWsc
  have hy : R * a n ∈ V := hp.2.2.1 (hKW hn)
  have hVproper : V ≠ univ := by
    intro h
    obtain ⟨z, hz, hz0⟩ := (show (0 : ℂ) ∈ V from h ▸ mem_univ _)
    exact h0 (((mul_eq_zero.mp hz0).resolve_left hR) ▸ hz)
  have hcov := conformalRadius_covariance
    (isRiemannComponent_of_domain hP.2.1.1 hWsc hWproper (hKW hn))
    (isRiemannComponent_of_domain hp.2.1.1 hVsc hVproper hy)
    (show IsBiholomorphism _ _ (fun z => R * z) from by
      change IsBiholomorphism (connectedComponentIn W (a n)) (connectedComponentIn V (R * a n)) _
      rw [hPre.connectedComponentIn (hKW hn), hVsc.isPathConnected.isConnected.2.connectedComponentIn hy]
      exact ⟨_, hp⟩)
  change g z * ‖R * a n‖ ≤ Geometry.conformalRadius V (R * a n) ∧
    Geometry.conformalRadius V (R * a n) ≤ g w * ‖R * a n‖
  rw [hcov, (by simp :
    deriv (fun z => R * z) (a n) = R), norm_mul]
  have hzle : g z * ‖a n‖ ≤ Geometry.conformalRadius W (a n) :=
    (le_div_iff₀ (norm_pos_iff.mpr fun he => h0 (he ▸ hKW hn))).mp (hzmin hn)
  have hwle : Geometry.conformalRadius W (a n) ≤ g w * ‖a n‖ :=
    (div_le_iff₀ (norm_pos_iff.mpr fun he => h0 (he ▸ hKW hn))).mp (hwmax hn)
  constructor <;> rw [mul_left_comm _ ‖R‖] <;> gcongr

open private plane_cover_of_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
open private disk_cover_at unitDisk_hyperbolic from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic

private theorem hyperbolic_ball_contains_compact_image {K : Set ℂ}
    (hK : IsCompact K) (hKne : K.Nonempty) (hKD : K ⊆ Base.unitDisk) :
    ∃ L : ℝ, 0 < L ∧ ∀ {V : Set ℂ} {P Q : ℂ → ℂ},
      BiholomorphicPair Base.unitDisk V P Q → ∀ a ∈ K,
        P '' K ⊆ Geometry.hyperbolicBall V (P a) (ENNReal.ofReal L) := by
  let g (p : ℂ × ℂ) := ‖DiskPhi p.1 p.2‖
  have hprod : IsCompact (K ×ˢ K) := hK.prod hK
  have hdenom (p : ℂ × ℂ) (hp : p ∈ K ×ˢ K) : 1 - star p.1 * p.2 ≠ 0 := by
    intro h
    have hmul := congrArg norm (sub_eq_zero.mp h).symm
    simp only [norm_one, norm_mul, norm_star] at hmul
    have h₁ : ‖p.1‖ < 1 := mem_ball_zero_iff.mp (hKD hp.1)
    have h₂ : ‖p.2‖ < 1 := mem_ball_zero_iff.mp (hKD hp.2)
    nlinarith [mul_nonneg (norm_nonneg p.1) (sub_nonneg.mpr h₂.le)]
  have hg : ContinuousOn g (K ×ˢ K) := by
    change ContinuousOn (fun p : ℂ × ℂ => ‖(p.2 - p.1) / (1 - star p.1 * p.2)‖) _
    exact ((continuous_snd.sub continuous_fst).continuousOn.div
      (continuous_const.sub ((continuous_star.comp continuous_fst).mul continuous_snd)).continuousOn
      hdenom).norm
  obtain ⟨q, hq, hmax⟩ := hprod.exists_isMaxOn (hKne.prod hKne) hg
  have hq₁ : g q < 1 := mem_ball_zero_iff.mp
    ((D12Complex.DiskAutomorphisms.phi_biholomorphicPair q.1 (hKD hq.1)).2.2.1 (hKD hq.2))
  obtain ⟨b, hgb, hb⟩ := exists_between hq₁
  have hb₀ : 0 < b := (norm_nonneg _).trans_lt hgb
  let L := 2 * Real.artanh b
  have hL : 0 < L := mul_pos two_pos (Real.artanh_pos ⟨hb₀, hb⟩)
  refine ⟨L, hL, ?_⟩
  intro V P Q hp a ha y hy
  obtain ⟨z, hz, rfl⟩ := hy
  have hhyper (x : ℂ) (hx : x ∈ V) : Geometry.IsHyperbolicComponent V x := by
    have hpx := hp.2.2.2.2.2 hx
    refine ⟨hp.2.1.1, P ∘ DiskPhiInv (Q x), ?_⟩
    rw [(diskImage_isSimplyConnected hp).isPathConnected.isConnected.2.connectedComponentIn hx]
    have hh := disk_cover_at (plane_cover_of_pair hp) (hp.2.2.2.1 hx)
    rwa [hpx] at hh
  refine (hyperbolicDistance_contract hp.1 hp.2.2.1 unitDisk_hyperbolic hhyper).trans_lt ?_
  rw [hyperbolicDistance_unitDisk (hKD ha) (hKD hz)]
  apply ENNReal.ofReal_lt_ofReal_iff hL |>.mpr
  exact mul_lt_mul_of_pos_left (Real.artanh_lt_artanh (neg_one_lt_zero.trans_le (norm_nonneg _)) hb
    ((hmax (show (a, z) ∈ K ×ˢ K from ⟨ha, hz⟩)).trans_lt hgb)) two_pos


theorem exclusion_of_rotations_conditional
    (irrational : positive_return_rotation_irrational_type)
    (entry : rotation_first_entry_type)
    (scale : M141.singular_orbit_scale_type)
    (extend : M162.continuation_on_hyperbolic_balls_type) :
    Specs.YeChenExp.L202.exclusion_of_rotations_type := by
  classical
  intro c μ U r d a x w k hd
  dsimp only
  intro hx hw hterminal hrecord
  rintro ⟨P, Q, hchart⟩
  let A := returnComponent c U r d a
  have hPQ := hchart.1
  obtain ⟨time, H, θ, htime, hθ⟩ := exists_positive_rotation hd hchart
  have hθirr := irrational hd hchart htime hθ
  obtain ⟨t, _, _, _, hforward⟩ := htime
  let G := Specs.YeChenExp.LAut.toPlaneMap H
  have hGpair : BiholomorphicPair A A G (Specs.YeChenExp.LAut.toPlaneMap H⁻¹) :=
    Aut.biholomorphicPair hPQ.2.1.1 H
  have hGA : ConformalOn A G :=
    ⟨hGpair.1, fun z hz => by
      have hm := pair_deriv_mul hGpair hz
      exact fun he => by simp [he] at hm⟩
  have hwD := hPQ.2.2.2.1 hw
  obtain ⟨ρ, hρw, hρ₁⟩ := exists_between (mem_ball_zero_iff.mp hwD)
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt hρw
  obtain ⟨_, s, R, hR₀, hRρ, hentry⟩ := entry hd hchart hx hw hterminal hrecord hρw hρ₁
  let W := P '' ball (0 : ℂ) ρ
  let K := P '' closedBall (0 : ℂ) ρ
  let K₀ := P '' closedBall (0 : ℂ) R
  let mark (n : ℕ) := normalizedOrbit c r x n (s n)
  have hReg := hd.1
  have hr := hd.2.1
  have hA0 : (0 : ℂ) ∉ A := hd.2.2.2.2.2.2.2.2.1
  have hKA : K ⊆ A := image_subset_iff.mpr
    (fun z hz => hPQ.2.2.1 (closedBall_subset_ball hρ₁ hz))
  have hWK : W ⊆ K := image_mono ball_subset_closedBall
  have hK₀W : K₀ ⊆ W := image_mono (closedBall_subset_ball hRρ)
  have hK (b : ℝ) (hb : b < 1) : IsCompact (P '' closedBall 0 b) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (fun z hz => (hPQ.1.2 z (closedBall_subset_ball hb hz)).continuousAt.continuousWithinAt)
  have hmarkK : ∀ᶠ n in freeFilter U, mark n ∈ K₀ := hentry.mono fun _ h => h.2.2
  have hmarkUl : U.1.map mark ≤ 𝓟 K₀ := le_principal_iff.mpr hmarkK
  obtain ⟨v, hvK, hv⟩ := (hK R (hRρ.trans hρ₁)).ultrafilter_le_nhds _ hmarkUl
  have hVlim : Tendsto mark (freeFilter U) (𝓝 v) := hv
  have hvm : v ∈ W := hK₀W hvK
  have hWchart := scaled_ball_chart hPQ hρ hρ₁.le
  have hW : IsOpen W := hWchart.2.1.1
  have hWsc := diskImage_isSimplyConnected hWchart
  have hfirst : ∀ᶠ n in freeFilter U, s n ≤ k n ∧
      ∀ j < s n, normalizedOrbit c r x n j ∉ W := hentry.mono fun _ h => ⟨h.1, h.2.1⟩
  obtain ⟨R', hRR', hR'ρ⟩ := exists_between hRρ
  have hR' : 0 < R' := hR₀.trans hRR'
  let V₀ := P '' ball (0 : ℂ) R'
  have hsub : V₀ ⊆ W := image_mono (ball_subset_ball hR'ρ.le)
  have hV₀pair := scaled_ball_chart hPQ hR' (hR'ρ.trans hρ₁).le
  have hp : P 0 ∈ V₀ := ⟨0, mem_ball_self hR', rfl⟩
  have hvV₀ : v ∈ V₀ := image_mono (closedBall_subset_ball hRR') hvK
  have hV₀ : IsDomain V₀ := ⟨⟨P 0, hp⟩, hV₀pair.2.1.1,
    (diskImage_isSimplyConnected hV₀pair).isPathConnected.isConnected.2⟩
  have hInvLift : ∀ᶠ n in freeFilter U, ∃ I, I (mark n) = x n ∧ Base.UnivalentOn V₀ I ∧
      EqOn ((Specs.YeChenExp.Exp.f c)^[s n] ∘ I) (fun z => (r n : ℂ) * z) V₀ := by
    by_cases hs0 : ∀ᶠ n in freeFilter U, s n = 0
    · filter_upwards [hs0] with n hn
      have hnR : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr.1 n).ne'
      refine ⟨_, ?_, ⟨⟨hV₀.2.1, fun z _ => differentiableAt_id.const_mul _⟩,
        fun z _ z' _ he => mul_left_cancel₀ hnR he⟩, ?_⟩
      · change (r n : ℂ) * ((Specs.YeChenExp.Exp.f c)^[s n] (x n) / (r n : ℂ)) = x n
        simp [hn, mul_div_cancel₀ _ hnR]
      · intro z _
        simp [hn]
    · have hs : ∀ᶠ n in freeFilter U, 1 ≤ s n :=
        (U.1.eventually_not.mpr hs0).mono fun _ hn => Nat.one_le_iff_ne_zero.mpr hn
      have hRadii := radii_scaled_comparable hr hWchart (fun h => hA0 (hKA (hWK h)))
        (hK R (hRρ.trans hρ₁)) ⟨P 0, ⟨0, mem_closedBall_self hR₀.le, rfl⟩⟩ hK₀W hmarkK
      have hRadii' : ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ n in freeFilter U,
          let y := lagPoint c (x n) (s n) 0
          let V := (fun z => (r n : ℂ) * z) '' W
          b * ‖y‖ ≤ Geometry.conformalRadius V y ∧ Geometry.conformalRadius V y ≤ B * ‖y‖ := by
        obtain ⟨b, B, hb, hB, h⟩ := hRadii
        refine ⟨b, B, hb, hB, h.mono fun n hn => ?_⟩
        have he : (r n : ℂ) * mark n = lagPoint c (x n) (s n) 0 := by
          change (r n : ℂ) * ((Specs.YeChenExp.Exp.f c)^[s n] (x n) / (r n : ℂ)) =
            (Specs.YeChenExp.Exp.f c)^[s n] (x n)
          exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hr.1 n).ne')
        simpa only [he] using hn
      let b := R' / ρ
      have hb₀ : 0 ≤ b := (div_pos hR' hρ).le
      have hb₁ : b < 1 := (div_lt_one hρ).mpr hR'ρ
      let K₁ := closedBall (0 : ℂ) b
      obtain ⟨L, hL, hmet⟩ := hyperbolic_ball_contains_compact_image
        (K := K₁) (isCompact_closedBall _ _) ⟨0, mem_closedBall_self hb₀⟩
        (closedBall_subset_ball hb₁)
      have hInv := continue_first_entry_inverse scale extend hd hw hrecord hfirst hs hVlim hvm
        (hK ρ hρ₁) hKA hW hWsc hWK hRadii' L hL
      filter_upwards [hInv, hmarkK] with n hn hnK
      let ζ := (r n : ℂ)
      let Vn := (fun z => ζ * z) '' W
      let y := lagPoint c (x n) (s n) 0
      have hζ : ζ ≠ 0 := Complex.ofReal_ne_zero.mpr (hr.1 n).ne'
      have hcomp := pair_comp (scale_pair_image hζ hW) hWchart
      have hy : ζ * mark n = y := by
        change ζ * ((Specs.YeChenExp.Exp.f c)^[s n] (x n) / ζ) = (Specs.YeChenExp.Exp.f c)^[s n] (x n)
        exact mul_div_cancel₀ _ hζ
      have hrescale (z : ℂ) : (ρ : ℂ) * (z / (ρ : ℂ)) = z :=
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hρ.ne')
      have hK₁ (z : ℂ) (hz : ‖z‖ ≤ R') : z / (ρ : ℂ) ∈ K₁ := by
        change z / (ρ : ℂ) ∈ closedBall 0 (R' / ρ)
        simpa only [mem_closedBall_zero_iff, norm_div, Complex.norm_real,
          Real.norm_of_nonneg hρ.le, div_le_div_iff_of_pos_right hρ] using hz
      obtain ⟨z, hz, hzmark⟩ := hnK
      have hzR := hK₁ _ ((mem_closedBall_zero_iff.mp hz).trans hRR'.le)
      have hychart : ((fun z => ζ * z) ∘ (fun z => P ((ρ : ℂ) * z))) (z / (ρ : ℂ)) = y := by
        simp only [comp_apply, hrescale, hzmark, hy]
      have hmet' := hmet hcomp _ hzR
      rw [hychart] at hmet'
      have hmaps : MapsTo (fun z => ζ * z) V₀ (Geometry.hyperbolicBall Vn y (ENNReal.ofReal L)) := by
        rintro _ ⟨w, hw, rfl⟩
        apply hmet'
        exact ⟨w / (ρ : ℂ), hK₁ _ (mem_ball_zero_iff.mp hw).le, by simp only [comp_apply, hrescale]⟩
      obtain ⟨J, hJm, hJhol, hJinv⟩ := hn
      refine ⟨J ∘ (fun z => ζ * z), ?_, ⟨⟨hV₀.2.1, ?_⟩, ?_⟩, ?_⟩
      · exact (congrArg J hy).trans hJm
      · intro z hz
        exact (hJhol.1.2 _ (hmaps hz)).comp z (differentiableAt_id.const_mul _)
      · intro u hu w hw he
        exact mul_left_cancel₀ hζ (hJhol.2 (hmaps hu) (hmaps hw) he)
      · intro z hz
        exact hJinv (hmaps hz)
  obtain ⟨hconf, hself, hfix, hderiv⟩ :=
    restrict_rotation_to_ball hPQ hGA hGpair.2.2.1 hR' (hR'ρ.trans hρ₁).le hθ
  have hlimG : TendstoLocallyUniformlyOn
      (Specs.YeChenExp.Scales.rescaledIterate c r t) G (freeFilter U) V₀ :=
    hforward.mono (hsub.trans (hWK.trans hKA))
  exact field_contradiction_from_marked_lifts hr hReg.1 hV₀ hvV₀ hVlim hx hInvLift
    hconf hself hlimG hp hfix (hderiv ▸ circle_exp_not_real hθirr)

end YeChenExp

theorem _root_.«YeChenExp».«exclusion_of_rotations» : _root_.«Specs».«YeChenExp».«L202».«exclusion_of_rotations_type» :=
  @_root_.«YeChenExp».«exclusion_of_rotations_conditional» (@_root_.«YeChenExp».«positive_return_rotation_irrational») (@_root_.«YeChenExp».«rotation_first_entry») (@_root_.«YeChenExp».«singular_orbit_scale») (@_root_.«YeChenExp».«continuation_on_hyperbolic_balls»)
