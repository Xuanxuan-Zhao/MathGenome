import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtTangent
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Dynamics.PeriodicPts.Defs
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open Filter Set RtTangentSpec
open scoped Topology
open Function (IsPeriodicPt minimalPeriod isPeriodicPt_minimalPeriod
  isPeriodicPt_iff_minimalPeriod_dvd)
open private iterate_holo iterate_cont iterate_fixed_finite
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract

theorem tangent_return_times : tangent_return_times_type := by
  intro d f a h hh
  let x := sphereFinite a
  let p := minimalPeriod f.val x
  have hfix : IsPeriodicPt f.val h x := hh.2.1
  have hp : 0 < p := hfix.minimalPeriod_pos hh.1
  have hpf : IsPeriodicPt f.val p x := isPeriodicPt_minimalPeriod f.val x
  have hperiod : HasExactPeriod f x p :=
    ⟨hp, hpf, fun m hm hmp hf => (IsPeriodicPt.minimalPeriod_le
      (f := f.val) (x := x) hm hf).not_gt hmp⟩
  let q := orderOf (returnMultiplier f x p)
  have classify : ∀ n : ℕ, IsTangentReturn f a n ↔ 0 < n ∧ p * q ∣ n := by
    intro n
    constructor
    · rintro ⟨hn, hf, hm⟩
      obtain ⟨k, rfl⟩ := (isPeriodicPt_iff_minimalPeriod_dvd (f := f.val) (x := x)).mp hf
      rw [multiplier_power f x p k hpf] at hm
      obtain ⟨b, rfl⟩ := orderOf_dvd_iff_pow_eq_one.mpr hm
      exact ⟨hn, ⟨b, mul_assoc p q b |>.symm⟩⟩
    · rintro ⟨hn, b, rfl⟩
      rw [mul_assoc]
      refine ⟨by simpa only [mul_assoc] using hn, ?_, ?_⟩
      · exact isPeriodicPt_iff_minimalPeriod_dvd.mpr ⟨q * b, rfl⟩
      · change returnMultiplier f x (p * (q * b)) = 1
        calc
          returnMultiplier f x (p * (q * b)) = returnMultiplier f x p ^ (q * b) :=
            multiplier_power f x p (q * b) hpf
          _ = 1 := by dsimp [q]; rw [pow_mul, pow_orderOf_eq_one, one_pow]
  have hl : 0 < p * q := by
    by_contra! hz
    have he : p * q = 0 := by omega
    have hh' := ((classify h).mp hh).2
    rw [he, zero_dvd_iff] at hh'
    exact hh.1.ne' hh'
  exact ⟨p, hperiod, hl, classify⟩

private theorem centered_zero {d : ℕ} (f : Rat d) (a : ℂ) (n : ℕ)
    (hf : ratIterate f n (sphereFinite a) = sphereFinite a) :
    centeredReturn f a n 0 = 0 := by
  change D12Complex.finiteCoordinate (ratIterate f n (sphereFinite (a + 0))) - a = 0
  rw [add_zero, hf]
  exact sub_self a

private theorem finite_coordinate_choice (a : ℂ) :
    DegreeDefsSpec.degreeCoordinate (DiskSpec.sphereFinite a) = .finite := by
  unfold DegreeDefsSpec.degreeCoordinate
  exact ite_eq_right (OnePoint.coe_ne_infty a)

private def affineReturn {d : ℕ} (f : Rat d) (n : ℕ) (z : ℂ) : ℂ :=
  D12Complex.finiteCoordinate (ratIterate f n (sphereFinite z))

private theorem affine_analytic {d : ℕ} (f : Rat d) (a : ℂ) (n : ℕ)
    (hf : ratIterate f n (sphereFinite a) = sphereFinite a) :
    AnalyticAt ℂ (affineReturn f n) a := by
  have hchart := Germs.chart_valid .sphere (sphereFinite a)
  change sphereFinite a ∈ (GermSpec.chart (M := .sphere)
    (DegreeDefsSpec.degreeCoordinate (DiskSpec.sphereFinite a))).source at hchart
  rw [finite_coordinate_choice] at hchart
  have hh := ((Germs.holomorphic_iff univ _).mp (iterate_holo f n)).2 _ (mem_univ (sphereFinite a))
  have hg := hh.2 .finite .finite hchart (hf.symm ▸ hchart)
  exact D12Complex.HolomorphicGermAt.analyticAt hg

private theorem centered_analytic {d : ℕ} (f : Rat d) (a : ℂ) (n : ℕ)
    (hf : ratIterate f n (sphereFinite a) = sphereFinite a) :
    AnalyticAt ℂ (centeredReturn f a n) 0 := by
  have ha : AnalyticAt ℂ (fun z : ℂ => a + z) 0 := by fun_prop
  have hh := (affine_analytic f a n hf).fun_comp_of_eq ha (add_zero a)
  exact hh.sub analyticAt_const

private theorem centered_deriv {d : ℕ} (f : Rat d) (a : ℂ) (n : ℕ)
    (hf : ratIterate f n (sphereFinite a) = sphereFinite a) :
    deriv (centeredReturn f a n) 0 = returnMultiplier f (sphereFinite a) n := by
  have he : returnMultiplier f (sphereFinite a) n = deriv (affineReturn f n) a := by
    change deriv (GermSpec.coordinateMap (M := .sphere) (N := .sphere)
        (DegreeDefsSpec.degreeCoordinate (DiskSpec.sphereFinite a))
        (DegreeDefsSpec.degreeCoordinate (DiskSpec.sphereFinite a)) (ratIterate f n))
      ((GermSpec.chart (M := .sphere) (DegreeDefsSpec.degreeCoordinate
        (DiskSpec.sphereFinite a))) (DiskSpec.sphereFinite a)) = _
    rw [finite_coordinate_choice]
    rfl
  rw [he]
  have hshift : HasDerivAt (fun z : ℂ => a + z) 1 0 :=
    (hasDerivAt_id (0 : ℂ)).const_add a
  have ha := (affine_analytic f a n hf).differentiableAt.hasDerivAt
  have hc := (ha.comp_of_eq 0 hshift (add_zero a).symm).sub_const a
  change deriv (fun z => affineReturn f n (a + z) - a) 0 = _
  simpa only [mul_one, Function.comp_def] using hc.deriv

private theorem finite_output_eventually {d : ℕ} (f : Rat d) (a : ℂ) (n : ℕ)
    (hf : ratIterate f n (sphereFinite a) = sphereFinite a) :
    ∀ᶠ z : ℂ in 𝓝 0, ratIterate f n (sphereFinite (a + z)) ≠ sphereInfty := by
  have hc : Continuous (fun z : ℂ => ratIterate f n (sphereFinite (a + z))) :=
    (iterate_cont f n).comp (OnePoint.continuous_coe.comp (continuous_const.add continuous_id))
  apply hc.continuousAt.eventually_ne
  rw [add_zero, hf]
  exact OnePoint.coe_ne_infty a

private theorem finite_output_eq {d : ℕ} (f : Rat d) (a : ℂ) (n : ℕ)
    (hf : ratIterate f n (sphereFinite a) = sphereFinite a) :
    ∀ᶠ z : ℂ in 𝓝 0,
      ratIterate f n (sphereFinite (a + z)) = sphereFinite (a + centeredReturn f a n z) := by
  filter_upwards [finite_output_eventually f a n hf] with z hz
  have h := D12Complex.sphere_eq_finiteCoordinate_of_ne_infty hz
  change _ = sphereFinite (a + (D12Complex.finiteCoordinate
    (ratIterate f n (sphereFinite (a + z))) - a))
  rw [add_comm a (_ - a), sub_add_cancel]
  exact h

private theorem centered_not_identity {d : ℕ} (f : Rat d) (hd : 2 ≤ d) (a : ℂ) (n : ℕ)
    (hn : 0 < n) (hf : ratIterate f n (sphereFinite a) = sphereFinite a) :
    ¬ centeredReturn f a n =ᶠ[𝓝 0] id := by
  intro h
  have hmem : {z : ℂ | ratIterate f n (sphereFinite (a + z)) = sphereFinite (a + z)} ∈ 𝓝 0 := by
    filter_upwards [finite_output_eq f a n hf, h] with z hz hi
    exact hz.trans (congrArg (fun w => sphereFinite (a + w)) hi)
  have hfin := (iterate_fixed_finite f hd n hn).preimage
    (f := fun z : ℂ => sphereFinite (a + z)) (show Function.Injective
      (fun z : ℂ => sphereFinite (a + z)) by
        intro z w hw
        have he : a + z = a + w := OnePoint.coe_injective hw
        exact add_left_cancel he).injOn
  have hopen := isOpen_singleton_of_finite_mem_nhds (0 : ℂ) hmem hfin
  exact singleton_ne_univ (0 : ℂ)
    (IsClopen.eq_univ ⟨isClosed_singleton, hopen⟩ (singleton_nonempty _))

private theorem expansion_iff_factor (F : ℂ → ℂ) (e : ℕ) (c : ℂ) :
    HasTangentExpansion F e c ↔
      ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧ Q 0 = c ∧
        F =ᶠ[𝓝 0] fun z => z + z ^ (e + 1) * Q z := by
  constructor
  · rintro ⟨R, hR, hF⟩
    refine ⟨fun z => c + z * R z, by fun_prop, by simp, ?_⟩
    filter_upwards [hF] with z hz
    rw [hz, show e + 2 = e + 1 + 1 by rfl, pow_succ]
    ring
  · rintro ⟨Q, hQ, hc, hF⟩
    obtain ⟨R, hR, hQR⟩ := hQ.exists_eventuallyEq_sum_add_pow_mul 1
    refine ⟨R, hR, ?_⟩
    filter_upwards [hF, hQR] with z hz hq
    simp [hc, smul_eq_mul] at hq
    rw [hz, hq, show e + 2 = e + 1 + 1 by rfl, pow_succ]
    ring

/-- The factored analytic remainder gives the big-O estimate in the
finite coordinate used for the return. -/
theorem RtTangentSpec.HasTangentExpansion.isBigO {F : ℂ → ℂ} {e : ℕ} {c : ℂ}
    (h : HasTangentExpansion F e c) :
    Asymptotics.IsBigO (𝓝 0) (fun z => F z - (z + c * z ^ (e + 1)))
      (fun z => z ^ (e + 2)) := by
  obtain ⟨R, hR, hF⟩ := h
  have hb := hR.continuousAt.tendsto.isBigO_one ℂ
  have hp := (Asymptotics.isBigO_refl (fun z : ℂ => z ^ (e + 2)) (𝓝 0)).mul hb
  apply hp.congr'
  · filter_upwards [hF] with z hz
    rw [hz]
    ring
  · exact Eventually.of_forall (fun z => mul_one (z ^ (e + 2)))

theorem tangent_return_expansion : tangent_return_expansion_type := by
  intro d f a l hd ht
  obtain ⟨hl, hf, hm⟩ := ht
  change ratIterate f l (sphereFinite a) = sphereFinite a at hf
  change returnMultiplier f (sphereFinite a) l = 1 at hm
  let F := centeredReturn f a l
  let D := fun z => F z - z
  have hF : AnalyticAt ℂ F 0 := centered_analytic f a l hf
  have hD : AnalyticAt ℂ D 0 := hF.sub analyticAt_id
  have hD0 : D 0 = 0 := by simp [D, F, centered_zero f a l hf]
  have hD' : deriv D 0 = 0 := by
    change deriv (fun z => F z - id z) 0 = _
    rw [deriv_fun_sub hF.differentiableAt differentiableAt_id, deriv_id,
      centered_deriv f a l hf, hm, sub_self]
  have hnt : analyticOrderAt D 0 ≠ ⊤ := by
    intro ht
    apply centered_not_identity f hd a l hl hf
    change ∀ᶠ z in 𝓝 0, F z = z
    simpa [D, sub_eq_zero] using analyticOrderAt_eq_top.mp ht
  let m := analyticOrderNatAt D 0
  have horder : analyticOrderAt D 0 = (m : ℕ∞) := (Nat.cast_analyticOrderNatAt hnt).symm
  have hm2 : 2 ≤ m := by
    by_contra! h
    have hd0 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hD (n := 2)).2
      (by intro i hi
          have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl
          · simpa using hD0
          · simpa using hD')
    rw [horder] at hd0
    exact h.not_ge (by exact_mod_cast hd0)
  obtain ⟨Q, hQ, hQ0, hDQ⟩ := (hD.analyticOrderAt_eq_natCast).mp horder
  refine ⟨m - 1, by omega, Q 0, hQ0, (expansion_iff_factor ..).2 ⟨Q, hQ, rfl, ?_⟩⟩
  filter_upwards [hDQ] with z hz
  have he : m - 1 + 1 = m := by omega
  rw [he]
  have hz' : F z - z = z ^ m * Q z := by simpa [D, smul_eq_mul] using hz
  linear_combination hz'

private theorem expansion_comp {F G : ℂ → ℂ} {e : ℕ} {c k : ℂ}
    (he : 1 ≤ e) (hF : HasTangentExpansion F e c) (hG : HasTangentExpansion G e k) :
    HasTangentExpansion (F ∘ G) e (c + k) := by
  obtain ⟨P, hP, hPc, hFP⟩ := (expansion_iff_factor ..).mp hF
  obtain ⟨Q, hQ, hQk, hGQ⟩ := (expansion_iff_factor ..).mp hG
  have hG0 : G 0 = 0 := by simpa using hGQ.self_of_nhds
  have hGa : AnalyticAt ℂ G 0 :=
    (show AnalyticAt ℂ (fun z : ℂ => z + z ^ (e + 1) * Q z) 0 by fun_prop).congr hGQ.symm
  let U := fun z : ℂ => 1 + z ^ e * Q z
  have hU : AnalyticAt ℂ U 0 := by dsimp [U]; fun_prop
  have hU0 : U 0 = 1 := by simp [U, zero_pow (show e ≠ 0 by omega)]
  have hPG : AnalyticAt ℂ (fun z => P (G z)) 0 := hP.fun_comp_of_eq hGa hG0
  apply (expansion_iff_factor ..).mpr
  refine ⟨fun z => Q z + U z ^ (e + 1) * P (G z), hQ.add ((hU.pow (e + 1)).mul hPG), ?_, ?_⟩
  · simp [hG0, hU0, hQk, hPc, add_comm]
  have hg : Tendsto G (𝓝 0) (𝓝 0) := by
    have hg := hGa.continuousAt
    rw [ContinuousAt, hG0] at hg
    exact hg
  filter_upwards [hFP.comp_tendsto hg, hGQ] with z hz hq
  have hm : G z = z * U z := by
    rw [hq, show U z = 1 + z ^ e * Q z from rfl, pow_succ]
    ring
  change F (G z) = _
  rw [show F (G z) = G z + G z ^ (e + 1) * P (G z) from hz]
  calc
    _ = (z + z ^ (e + 1) * Q z) + (z * U z) ^ (e + 1) * P (G z) := by
      rw [← hm, ← hq]
    _ = _ := by rw [mul_pow]; ring

private theorem centered_add {d : ℕ} (f : Rat d) (a : ℂ) (m n : ℕ)
    (hn : ratIterate f n (sphereFinite a) = sphereFinite a) :
    centeredReturn f a (m + n) =ᶠ[𝓝 0] centeredReturn f a m ∘ centeredReturn f a n := by
  filter_upwards [finite_output_eq f a n hn] with z hz
  unfold centeredReturn at hz
  change D12Complex.finiteCoordinate (ratIterate f (m + n) (sphereFinite (a + z))) - a =
    D12Complex.finiteCoordinate (ratIterate f m
      (sphereFinite (a + centeredReturn f a n z))) - a
  rw [show ratIterate f (m+n) = ratIterate f m ∘ ratIterate f n from
    Function.iterate_add f.val m n, Function.comp_apply]
  exact congrArg (fun w => D12Complex.finiteCoordinate (ratIterate f m w) - a) hz

theorem tangent_return_power_expansion : tangent_return_power_expansion_type := by
  intro d f a l e c ht he hc hF b hb
  refine ⟨?_, mul_ne_zero (Nat.cast_ne_zero.mpr hb.ne') hc⟩
  clear hb
  induction b with
  | zero =>
    refine ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun z => ?_⟩
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    change (a + z) - a = z
    exact add_sub_cancel_left a z
  | succ b ih =>
    have hf : IsPeriodicPt f.val (l * b) (sphereFinite a) :=
      (show IsPeriodicPt f.val l (sphereFinite a) from ht.2.1).mul_const b
    have hs := expansion_comp he hF ih
    rw [show c + (b : ℂ) * c = ((b + 1 : ℕ) : ℂ) * c by push_cast; ring] at hs
    rw [Nat.mul_succ, Nat.add_comm]
    obtain ⟨R, hR, h⟩ := hs
    exact ⟨R, hR, (centered_add f a l (l * b) hf).trans h⟩

end YeChenII
