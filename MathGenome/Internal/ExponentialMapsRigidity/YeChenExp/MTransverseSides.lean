import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MTransverseCurve
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JordanSides
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MTransverseSides
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ContDiff ENNReal

namespace YeChenExp.MTransverseSides

open Specs.YeChenExp.MCompactSetup Specs.YeChenExp.MTransverseCurve
open Specs.YeChenExp.MTransverseSides Specs.YeChenExp.Limits Specs.YeChenExp.JordanSides

variable {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}

private theorem real_volume_ball (x : ℂ) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le]
  simp [mul_comm]

/-- Density supplies a point in every disk of a fixed normalized radius
whose center ranges over a bounded set. -/
theorem density_in_chart_disks (d : CompactData c μ) (s : Rescaling ultra)
    {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 < ρ) :
    ∀ᶠ n in freeFilter ultra, ∀ w ∈ closedBall (0 : ℂ) R,
      ∃ z ∈ ball w ρ, tau d.x s n z ∈ d.K := by
  let H := R + ρ
  have hH : 0 < H := by dsimp [H]; linarith
  let δ := ρ ^ 2 / H ^ 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have he (n : ℕ) : 0 < ‖s.eta n‖ := norm_pos_iff.mpr (s.eta_ne_zero n)
  have hr : Tendsto (fun n => H * ‖s.eta n‖) (freeFilter ultra) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => mul_pos hH (he n)⟩
    simpa using s.tendsto_norm.const_mul H
  have hd := d.density_point.comp hr
  have hratio : Tendsto (fun n =>
      volume.real (d.K ∩ ball d.x (H * ‖s.eta n‖)) /
      volume.real (ball d.x (H * ‖s.eta n‖))) (freeFilter ultra) (𝓝 1) := by
    have hh := (ENNReal.continuousAt_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hd
    simpa only [Function.comp_def, Specs.YeChenExp.Base.planeArea, ENNReal.toReal_div,
      ENNReal.toReal_one, measureReal_def] using hh
  filter_upwards [hratio.eventually (Ioi_mem_nhds (show 1 - δ < 1 by linarith))] with n hn
  intro w hw
  have hw' : ‖w‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hw
  let A := ball d.x (H * ‖s.eta n‖)
  let B := ball (tau d.x s n w) (ρ * ‖s.eta n‖)
  have hτdist (z u : ℂ) :
      dist (tau d.x s n z) (tau d.x s n u) = ‖s.eta n‖ * dist z u := by
    rw [dist_eq_norm, dist_eq_norm, tau, tau]
    rw [show d.x + s.eta n * z - (d.x + s.eta n * u) = s.eta n * (z - u) by ring, norm_mul]
  have hτzero : tau d.x s n 0 = d.x := by simp [tau]
  have hBA : B ⊆ A := by
    intro y hy
    have hy' := mem_ball.mp hy
    have hcenter : dist (tau d.x s n w) d.x = ‖s.eta n‖ * ‖w‖ := by
      simpa only [hτzero, dist_zero_right] using hτdist w 0
    apply mem_ball.mpr
    calc
      dist y d.x ≤ dist y (tau d.x s n w) + dist (tau d.x s n w) d.x := dist_triangle ..
      _ < ρ * ‖s.eta n‖ + ‖s.eta n‖ * ‖w‖ := by rw [hcenter]; linarith
      _ ≤ H * ‖s.eta n‖ := by
        dsimp [H]
        nlinarith [mul_le_mul_of_nonneg_left hw' (he n).le]
  by_contra! hmiss
  have hdis : Disjoint (d.K ∩ A) B := by
    refine disjoint_left.mpr fun y hy hyB => ?_
    let z := tauInv d.x s n y
    have hzτ : tau d.x s n z = y := MCompactSetup.tau_tauInv ..
    have hz : z ∈ ball w ρ := by
      have hy' := mem_ball.mp hyB
      rw [← hzτ, hτdist, mul_comm ρ] at hy'
      exact mem_ball.mpr (lt_of_mul_lt_mul_left hy' (he n).le)
    exact hmiss z hz (hzτ ▸ hy.1)
  have hAfin : volume A ≠ ⊤ := measure_ball_ne_top
  have hBfin : volume B ≠ ⊤ := measure_ball_ne_top
  have hadd : volume.real (d.K ∩ A) + volume.real B ≤ volume.real A := by
    rw [← measureReal_union hdis measurableSet_ball
      (ne_top_of_le_ne_top hAfin (measure_mono inter_subset_right)) hBfin]
    exact measureReal_mono (union_subset inter_subset_right hBA) hAfin
  have hAreal : volume.real A = Real.pi * (H * ‖s.eta n‖) ^ 2 :=
    real_volume_ball _ (mul_pos hH (he n))
  have hBreal : volume.real B = Real.pi * (ρ * ‖s.eta n‖) ^ 2 :=
    real_volume_ball _ (mul_pos hρ (he n))
  have hApos : 0 < volume.real A := by rw [hAreal]; exact mul_pos Real.pi_pos (pow_pos (mul_pos hH (he n)) _)
  have hmul : δ * volume.real A = volume.real B := by
    rw [hAreal, hBreal]
    dsimp [δ]
    field_simp
  change 1 - δ < volume.real (d.K ∩ A) / volume.real A at hn
  have hstrict := (lt_div_iff₀ hApos).mp hn
  rw [sub_mul, one_mul, hmul] at hstrict
  linarith

open private Span mem_span Path Path.of_orbit Path.eval phi_differentiableAt
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAffineTimes

private theorem signed_segment_in_charts (d : CompactData c μ) (s : Rescaling ultra)
    {n : ℕ} {z : ℂ} {a b t k : ℤ}
    (ha : a ≤ 0) (hb : 0 ≤ b)
    (hz₁ : z ∈ orbitDomain d s n a) (hz₂ : z ∈ orbitDomain d s n b)
    (ht : t ∈ Icc a b) (htk : t + k ∈ Icc a b) :
    signedIterate (Specs.YeChenExp.Exp.f c) d.g k (phi d s n t z) =
      phi d s n (t + k) z := by
  let v := fun j => phi d s n j z
  have hleft : Path d 0 a v := Path.of_orbit hz₁
  have hright : Path d 0 b v := Path.of_orbit hz₂
  have hall : Path d a b v := by
    constructor
    · intro j hj
      rw [mem_span] at hj
      by_cases h : j ≤ 0
      · exact hleft.1 j (mem_span.mpr (by omega))
      · exact hright.1 j (mem_span.mpr (by omega))
    · intro j hj hj'
      rw [mem_span] at hj hj'
      by_cases h : j < 0
      · exact hleft.2 j (mem_span.mpr (by omega)) (mem_span.mpr (by omega))
      · exact hright.2 j (mem_span.mpr (by omega)) (mem_span.mpr (by omega))
  exact Path.eval hall t k (mem_span.mpr (Or.inl ht)) (mem_span.mpr (Or.inl htk))

private theorem signed_continuous_injective (d : CompactData c μ) (s : Rescaling ultra)
    {n : ℕ} {j : ℤ} {E : Set ℂ}
    (hE : ∀ x ∈ E, tauInv d.x s n x ∈ orbitDomain d s n j) :
    ContinuousOn (signedIterate (Specs.YeChenExp.Exp.f c) d.g j) E ∧
      InjOn (signedIterate (Specs.YeChenExp.Exp.f c) d.g j) E := by
  have hend : j ∈ intermediateTimes j := ⟨min_le_right .., le_max_right ..⟩
  constructor
  · intro x hx
    have hd := phi_differentiableAt d s n j _ (hE x hx) j hend
    have hτ : Continuous (tauInv d.x s n) := by unfold tauInv; fun_prop
    have hcomp := hd.continuousAt.comp (x := x) hτ.continuousAt
    have heq : phi d s n j ∘ tauInv d.x s n =
        signedIterate (Specs.YeChenExp.Exp.f c) d.g j := by
      funext y
      simp only [Function.comp_apply, phi, MCompactSetup.tau_tauInv]
    rw [heq] at hcomp
    exact hcomp.continuousWithinAt
  · have hleft (x : ℂ) (hx : x ∈ E) :
        signedIterate (Specs.YeChenExp.Exp.f c) d.g (-j)
          (signedIterate (Specs.YeChenExp.Exp.f c) d.g j x) = x := by
      let z := tauInv d.x s n x
      have hf := (MAffineTimes.reverse_orbit d s n j z (hE x hx)).2 (-j)
        (show -j ∈ intermediateTimes (-j) from ⟨min_le_right .., le_max_right ..⟩)
      simpa [normalizedReturn, phi, signedIterate, MCompactSetup.tau_tauInv, z] using hf
    intro x hx y hy he
    rw [← hleft x hx, ← hleft y hy, he]

private theorem max_time_affine (d : CompactData c μ) (s : Rescaling ultra)
    {p q : ℕ → ℤ} {a b : ℂ}
    (hp : HasAffineLimit d s p 1 a) (hq : HasAffineLimit d s q 1 b) :
    ∃ B, HasAffineLimit d s (fun n => max (p n) (q n)) 1 B := by
  have hc : ∀ᶠ n in freeFilter ultra,
      p n = max (p n) (q n) ∨ q n = max (p n) (q n) :=
    Eventually.of_forall fun n => (max_cases (p n) (q n)).imp
      (fun h => h.1.symm) (fun h => h.1.symm)
  rcases (Ultrafilter.eventually_or (f := ultra.1)).mp hc with h | h
  · exact ⟨a, MCompactSetup.HasAffineLimit.congr_time hp h⟩
  · exact ⟨b, MCompactSetup.HasAffineLimit.congr_time hq h⟩


private theorem short_orbits (d : CompactData c μ) (s : Rescaling ultra)
    {n : ℕ} {P t : ℤ} {z : ℂ} {ε : ℝ}
    (hP : 0 < P) (ht : 0 ≤ t ∧ t ≤ 2 * P)
    (hneg : z ∈ orbitDomain d s n (-P))
    (hpos : z ∈ orbitDomain d s n (3 * P))
    (hnear₁ : ∀ k ∈ intermediateTimes (-P), infDist (phi d s n k z) d.K < ε)
    (hnear₂ : ∀ k ∈ intermediateTimes (3 * P), infDist (phi d s n k z) d.K < ε) :
    let x := phi d s n t z
    (∀ k ∈ intermediateTimes P ∪ intermediateTimes (-P),
      signedIterate (Specs.YeChenExp.Exp.f c) d.g k x = phi d s n (t + k) z ∧
      signedIterate (Specs.YeChenExp.Exp.f c) d.g k x ∈ stepDomain d ∧
      infDist (signedIterate (Specs.YeChenExp.Exp.f c) d.g k x) d.K < ε) := by
  dsimp only
  intro k hk
  have hk' : -P ≤ k ∧ k ≤ P := by
    rcases hk with hk | hk <;>
      change min 0 _ ≤ k ∧ k ≤ max 0 _ at hk <;> omega
  have h := signed_segment_in_charts d s (by omega : -P ≤ 0) (by omega : 0 ≤ 3 * P)
    hneg hpos (show t ∈ Icc (-P) (3 * P) from ⟨by omega, by omega⟩)
    (show t + k ∈ Icc (-P) (3 * P) from ⟨by omega, by omega⟩)
  refine ⟨h, ?_⟩
  rw [h]
  by_cases htk : t + k ≤ 0
  · have hm : t + k ∈ intermediateTimes (-P) := by
      change min 0 (-P) ≤ t + k ∧ t + k ≤ max 0 (-P)
      omega
    exact ⟨hneg _ hm, hnear₁ _ hm⟩
  · have hm : t + k ∈ intermediateTimes (3 * P) := by
      change min 0 (3 * P) ≤ t + k ∧ t + k ≤ max 0 (3 * P)
      omega
    exact ⟨hpos _ hm, hnear₂ _ hm⟩

open private phi_comp_return from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MTransverseCurve

private theorem shift_in_chart (d : CompactData c μ) (s : Rescaling ultra)
    {n : ℕ} {j t : ℤ} {z : ℂ}
    (hj : z ∈ orbitDomain d s n j)
    (ht : normalizedReturn d s n j z ∈ orbitDomain d s n t) :
    phi d s n t (normalizedReturn d s n j z) = phi d s n (t + j) z := by
  have h := phi_comp_return d s (t := t + j) (u := t)
    (by simpa [add_comm t j] using hj) (by simpa [add_comm t j] using ht)
  simpa [add_comm t j] using h

open private subset_one_side trace_connected from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JordanSides

private theorem side_of_connected_image {γ : RegularJordanLoop} {A B E : Set ℂ}
    {F : ℂ → ℂ} (h : IsJordanSides γ A B)
    (hc : IsPreconnected E) (hF : ContinuousOn F E)
    (hdis : ∀ x ∈ E, F x ∉ γ.trace) {x : ℂ} (hx : x ∈ E) :
    (F x ∈ A → F '' E ⊆ A) ∧ (F x ∈ B → F '' E ⊆ B) := by
  have hin : F '' E ⊆ γ.traceᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    exact hdis z hz
  have hm : F x ∈ F '' E := mem_image_of_mem F hx
  rcases subset_one_side h (hc.image F hF) hin with hs | hs
  · exact ⟨fun _ => hs, fun hb => (disjoint_left.mp h.disjoint (hs hm) hb).elim⟩
  · exact ⟨fun ha => (disjoint_left.mp h.disjoint ha (hs hm)).elim, fun _ => hs⟩


/-- Along an oriented test path, once all trace crossings switch from the
first side to the second, the path stays on the second side after a crossing. -/
private theorem no_second_crossing
    {T A B : Set ℂ} {f : ℝ → ℂ} {a b : ℝ}
    (hT : IsClosed T) (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hu : A ∪ B = Tᶜ)
    (hf : ContinuousOn f (Icc a b)) (hab : a < b) (ha : f a ∈ T)
    (hcross : ∀ r ∈ Icc a b, f r ∈ T → ∃ δ > (0 : ℝ),
      MapsTo f (Ioo (r - δ) r) A ∧ MapsTo f (Ioo r (r + δ)) B) :
    MapsTo f (Ioc a b) B := by
  obtain ⟨δ, hδ, _, hright⟩ := hcross a ⟨le_rfl, hab.le⟩ ha
  intro y hy
  let x := (a + min y (a + δ)) / 2
  have hxmin : a < min y (a + δ) := lt_min hy.1 (by linarith)
  have hx : a < x ∧ x < y ∧ x < a + δ := by
    dsimp [x]
    exact ⟨by linarith, by linarith [min_le_left y (a + δ)], by linarith [min_le_right y (a + δ)]⟩
  have hxB : f x ∈ B := hright ⟨hx.1, hx.2.2⟩
  have hnotB (r : ℝ) (hr : f r ∈ B) : f r ∉ T := by
    have h : f r ∈ A ∪ B := Or.inr hr
    rwa [hu] at h
  have hinterval (u : ℝ) (hxu : x ≤ u)
      (hub : u ≤ b) (hfree : ∀ r ∈ Icc x u, f r ∉ T) : MapsTo f (Icc x u) B := by
    have hs : f '' Icc x u ⊆ A ∪ B := by
      rw [hu]
      rintro _ ⟨r, hr, rfl⟩
      exact hfree r hr
    rcases ((isPreconnected_Icc (a := x) (b := u)).image f (hf.mono (Icc_subset_Icc hx.1.le hub))).subset_or_subset
        hA hB hAB hs with hl | hr
    · exact (disjoint_left.mp hAB (hl ⟨x, ⟨le_rfl, hxu⟩, rfl⟩) hxB).elim
    · intro r hr'
      exact hr ⟨r, hr', rfl⟩
  by_cases hhit : (Icc x y ∩ f ⁻¹' T).Nonempty
  · let S := Icc x y ∩ f ⁻¹' T
    have hclosed : IsClosed S := (hf.mono (Icc_subset_Icc hx.1.le hy.2)).preimage_isClosed_of_isClosed isClosed_Icc hT
    obtain ⟨hm, hmin⟩ := hclosed.isLeast_csInf hhit ⟨x, fun r hr => hr.1.1⟩
    let m := sInf S
    change m ∈ S at hm
    have hxm : x < m := lt_of_le_of_ne hm.1.1 (fun h => hnotB x hxB (h.symm ▸ hm.2))
    obtain ⟨η, hη, hl, _⟩ := hcross m ⟨hx.1.le.trans hm.1.1, hm.1.2.trans hy.2⟩ hm.2
    let u := (max x (m - η) + m) / 2
    have hmax : max x (m - η) < m := max_lt hxm (by linarith)
    have hu' : x < u ∧ m - η < u ∧ u < m := by
      dsimp [u]
      exact ⟨by linarith [le_max_left x (m - η)], by linarith [le_max_right x (m - η)], by linarith⟩
    have huA : f u ∈ A := hl ⟨hu'.2.1, hu'.2.2⟩
    have huB : f u ∈ B := by
      apply hinterval u hu'.1.le (hu'.2.2.le.trans (hm.1.2.trans hy.2)) _ ⟨hu'.1.le, le_rfl⟩
      intro r hr htrace
      have hmem : r ∈ S := ⟨⟨hr.1, hr.2.trans (hu'.2.2.le.trans hm.1.2)⟩, htrace⟩
      exact (not_lt_of_ge (hmin hmem)) (hr.2.trans_lt hu'.2.2)
    exact (disjoint_left.mp hAB huA huB).elim
  · exact hinterval y hx.2.1.le hy.2 (fun r hr hm => hhit ⟨r, hr, hm⟩) ⟨hx.2.1.le, le_rfl⟩



open private planeCoordinates planeHomeomorph planeCurve preimage_planeTrace from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JordanSides
open P202Specs.PlanarRegionTopology (Plane realLift quarterTurn)
open P202.PlanarRegionComponents.SmoothNormal
open P202.PlanarRegionComponents.SmoothNormal.ChartSides

private theorem local_trace_crossing_smooth {γ : RegularJordanLoop} {A E : Set ℂ}
    (hA : IsOpen A) (hE : IsOpen E) (hAE : Disjoint A E) (hU : A ∪ E = γ.traceᶜ)
    (hFA : frontier A = γ.trace) (hFE : frontier E = γ.trace) (t : ℝ) (ht : (t : ParameterCircle) ∉ γ.joins)
    {f : ℝ → ℂ} {r α β : ℝ} (heq : f r = lift γ.curve t) (hβ : 0 < β)
    (hf : HasDerivAt f (α • deriv (lift γ.curve) t +
      β • (Complex.I * deriv (lift γ.curve) t)) r)
    (hnormal : ∃ ε > (0 : ℝ), ∀ h ∈ Ioo 0 ε,
      lift γ.curve t + h • (Complex.I * deriv (lift γ.curve) t) ∈ A) :
    ∃ δ > (0 : ℝ), MapsTo f (Ioo (r - δ) r) E ∧ MapsTo f (Ioo r (r + δ)) A := by
  let C := planeCurve γ
  let G := realLift C.parametrization
  let v := deriv G t
  let N := quarterTurn v
  let F : ℝ × ℝ → Plane := fun p => G p.1 + p.2 • N
  let q := (t, (0 : ℝ))
  have hv : v ≠ 0 := realLift_deriv_ne_zero C t ht
  have hd : HasDerivAt G v t :=
    ((C.smooth_off_joins t ht).differentiableAt (by simp)).hasDerivAt
  have hcoord : planeCoordinates (deriv (lift γ.curve) t) = v := by
    exact (planeCoordinates.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((γ.smooth_off_joins t ht).differentiableAt (by simp)).hasDerivAt).deriv.symm
  have hrot (w : ℂ) : planeCoordinates (Complex.I * w) = quarterTurn (planeCoordinates w) := by
    ext i
    fin_cases i <;> simp [quarterTurn, Complex.orthonormalBasisOneI_repr_apply, Complex.mul_re,
      Complex.mul_im]
  have hN : planeCoordinates (Complex.I * deriv (lift γ.curve) t) = N := by
    rw [hrot, hcoord]
  let M := normalFrame v hv
  have hF : HasFDerivAt F (M : (ℝ × ℝ) →L[ℝ] Plane) q := by
    have h₁ := hd.hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
    have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).smul_const N
    have heqM : (M : (ℝ × ℝ) →L[ℝ] Plane) =
        (ContinuousLinearMap.toSpanSingleton ℝ v).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight N := by
      apply ContinuousLinearMap.ext
      intro z
      rfl
    rw [heqM]
    exact h₁.add h₂
  obtain ⟨e, hq, he⟩ := normal_chart (C.smooth_off_joins t ht) hv
  have heF : (e : ℝ × ℝ → Plane) = F := funext he
  let Y := planeHomeomorph.symm ⁻¹' A
  let Z := planeHomeomorph.symm ⁻¹' E
  have hpre : planeHomeomorph.symm ⁻¹' γ.trace = C.trace := by
    rw [← preimage_planeTrace γ, preimage_preimage]
    ext x
    change planeHomeomorph (planeHomeomorph.symm x) ∈ C.trace ↔ x ∈ C.trace
    rw [planeHomeomorph.apply_symm_apply]
  have hunion : Y ∪ Z = C.traceᶜ := by
    rw [← preimage_union, hU, preimage_compl, hpre]
  have hY : IsOpen Y := hA.preimage planeHomeomorph.symm.continuous
  have hZ : IsOpen Z := hE.preimage planeHomeomorph.symm.continuous
  have hfront (S : Set ℂ) (hS : frontier S = γ.trace) :
      frontier (planeHomeomorph.symm ⁻¹' S) = C.trace := by
    rw [← planeHomeomorph.symm.preimage_frontier, hS, hpre]
  obtain ⟨u, w, hu, hw, hbox, htrace⟩ := trace_rectangle C t N e hq he
  have hcases := rectangle_sides e t u w hu hw hbox Y Z C.trace hY hZ
    (hAE.preimage _) hunion (hfront A hFA)
    (hfront E hFE) htrace
  have hcases' : e '' (Ioo (t-u) (t+u) ×ˢ Ioo 0 w) ⊆ Y ∧
      e '' (Ioo (t-u) (t+u) ×ˢ Ioo (-w) 0) ⊆ Z := by
    rcases hcases with h | h
    · exact h
    · obtain ⟨ε, hε, hnormal⟩ := hnormal
      let h0 := min ε w / 2
      have hp : h0 ∈ Ioo 0 ε := ⟨by dsimp [h0]; positivity,
        by dsimp [h0]; linarith [min_le_left ε w, lt_min hε hw]⟩
      have hq' : (t, h0) ∈ Ioo (t-u) (t+u) ×ˢ Ioo 0 w :=
        ⟨⟨by linarith, by linarith⟩, hp.1,
          by dsimp [h0]; linarith [min_le_right ε w, lt_min hε hw]⟩
      have hmemZ := h.1 (mem_image_of_mem e hq')
      have hpt : e (t, h0) =
          planeCoordinates (lift γ.curve t + h0 • (Complex.I * deriv (lift γ.curve) t)) := by
        rw [he, map_add, map_smul, hN]
        rfl
      rw [hpt] at hmemZ
      have hmemE : lift γ.curve t + h0 • (Complex.I * deriv (lift γ.curve) t) ∈ E := by
        change planeHomeomorph.symm (planeHomeomorph _) ∈ E at hmemZ
        rwa [Homeomorph.symm_apply_apply] at hmemZ
      exact (disjoint_left.mp hAE (hnormal h0 hp) hmemE).elim
  let g : ℝ → Plane := planeCoordinates ∘ f
  have hgr : g r = e q := by rw [he]; simp [g, q, heq, G, C, realLift, planeCurve, lift]
  have hgin : g r ∈ e.target := hgr ▸ e.map_source hq
  have hei : e.symm (g r) = q := hgr ▸ e.left_inv hq
  have hderiv : HasFDerivAt (e : ℝ × ℝ → Plane) (M : (ℝ × ℝ) →L[ℝ] Plane)
      (e.symm (g r)) := by rw [hei, heF]; exact hF
  have hinv := hderiv.of_local_left_inverse (e.continuousAt_symm hgin)
    (e.eventually_right_inverse hgin)
  have hg : HasDerivAt g (M (α, β)) r := by
    have hh := planeCoordinates.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r hf
    have heq' : M (α, β) = planeCoordinates
        (α • deriv (lift γ.curve) t + β • (Complex.I * deriv (lift γ.curve) t)) := by
      rw [map_add, map_smul, map_smul, hcoord, hN]
      rfl
    rw [heq']
    exact hh
  let k := e.symm ∘ g
  let l : ℝ → ℝ := Prod.snd ∘ k
  have hk : HasDerivAt k (α, β) r := by simpa [k] using hinv.comp_hasDerivAt r hg
  have hl : HasDerivAt l β r := (hasFDerivAt_snd (𝕜 := ℝ) (p := k r)).comp_hasDerivAt r hk
  have hkr : k r = q := hei
  have hlr : l r = 0 := congrArg Prod.snd hkr
  have hB : ∀ᶠ y in 𝓝 r, k y ∈ Ioo (t-u) (t+u) ×ˢ Ioo (-w) w :=
    hk.continuousAt.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      (show k r ∈ _ by rw [hkr]; exact ⟨⟨by linarith, by linarith⟩, by dsimp [q]; constructor <;> linarith⟩))
  have htarget : ∀ᶠ y in 𝓝 r, g y ∈ e.target :=
    hg.continuousAt.eventually (e.open_target.mem_nhds hgin)
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos (hl.deriv.symm ▸ hβ) hlr
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp (hB.and (htarget.and hsign))
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro y hy
    have hball : y ∈ ball r δ := by rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨hky, hgy, hsigny⟩ := hδ' hball
    have hly : l y < 0 := by
      rw [← sign_eq_neg_one_iff, hsigny, sign_eq_neg_one_iff]
      exact sub_neg.mpr hy.2
    have hmm := hcases'.2 (mem_image_of_mem e
      (show k y ∈ Ioo (t-u) (t+u) ×ˢ Ioo (-w) 0 from ⟨hky.1, hky.2.1, hly⟩))
    change e (e.symm (g y)) ∈ Z at hmm
    rw [e.right_inv hgy] at hmm
    simpa [Z, g, planeHomeomorph] using hmm
  · intro y hy
    have hball : y ∈ ball r δ := by rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨hky, hgy, hsigny⟩ := hδ' hball
    have hly : 0 < l y := by
      rw [← sign_eq_one_iff, hsigny, sign_eq_one_iff]
      exact sub_pos.mpr hy.1
    have hmm := hcases'.1 (mem_image_of_mem e
      (show k y ∈ Ioo (t-u) (t+u) ×ˢ Ioo 0 w from ⟨hky.1, hly, hky.2.2⟩))
    change e (e.symm (g y)) ∈ Y at hmm
    rw [e.right_inv hgy] at hmm
    simpa [Y, g, planeHomeomorph] using hmm


private def transverseProjection (D : ℂ) : ℂ →L[ℝ] ℝ :=
  D.im • Complex.reCLM - D.re • Complex.imCLM

private theorem transverseProjection_apply (D w : ℂ) :
    transverseProjection D w = (star w * D).im := by
  simp [transverseProjection, Complex.mul_im]
  ring

private theorem transverseProjection_self (D : ℂ) : transverseProjection D D = 0 := by
  simp [transverseProjection, mul_comm]

private theorem transverseProjection_neg (D w : ℂ) :
    transverseProjection (-D) w = -transverseProjection D w := by
  simp [transverseProjection_apply]

private theorem transverseProjection_normalize (D w : ℂ) :
    transverseProjection D (NormedSpace.normalize w) = ‖w‖⁻¹ * transverseProjection D w := by
  change transverseProjection D (‖w‖⁻¹ • w) = _
  rw [map_smul, smul_eq_mul]

private theorem chart_parameter_derivative {γ : RegularJordanLoop} {φ : ℂ → ℂ}
    {w : ℂ} {t δ : ℝ} {l : ℝ → ℂ} (hl : ContDiffOn ℝ ∞ l (Ioo (t-δ) (t+δ)))
    (hδ : 0 < δ) (hlw : l t = w) (he : EqOn (φ ∘ l) (lift γ.curve) (Icc (t-δ) t))
    (hφ : DifferentiableAt ℂ φ w) (ht : (t : ParameterCircle) ∉ γ.joins) :
    deriv (lift γ.curve) t = deriv φ w * deriv l t := by
  have htl : t-δ < t := by linarith
  have htI : t ∈ Ioo (t-δ) (t+δ) := ⟨htl, by linarith⟩
  have hlD := ((hl.contDiffAt (isOpen_Ioo.mem_nhds htI)).differentiableAt (by simp)).hasDerivAt
  have hcomp := (hφ.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq t hlD hlw.symm
  have hJ := (γ.smooth_off_joins t ht).differentiableAt (by simp)
  have hmem : t ∈ Icc (t-δ) t := ⟨htl.le, le_rfl⟩
  have hun := uniqueDiffOn_Icc htl t hmem
  have hh := hcomp.hasDerivWithinAt.congr (fun x hx => (he hx).symm) (he hmem).symm
  rw [← hJ.derivWithin hun, hh.derivWithin hun]
  simp [mul_comm]

private theorem complex_normal_components {w D : ℂ} (hw : w ≠ 0) :
    ∃ α β : ℝ, D = α • w + β • (Complex.I * w) ∧
      β = transverseProjection D w / Complex.normSq w := by
  let u := D / w
  refine ⟨u.re, u.im, ?_, ?_⟩
  · calc
      D = u * w := (div_mul_cancel₀ D hw).symm
      _ = u.re • w + u.im • (Complex.I * w) := by
        conv_lhs => rw [← Complex.re_add_im u]
        simp only [Complex.real_smul]
        ring
  · rw [transverseProjection_apply]
    change (D / w).im = _
    rw [Complex.div_im, ← sub_div]
    congr 1
    simp [Complex.mul_im]
    ring

private theorem tangent_sign_tolerance {v B : ℂ} (hv : v ≠ 0)
    (hvB : transverseProjection B v ≠ 0) :
    ∃ (σ δ : ℝ), (σ = 1 ∨ σ = -1) ∧ 0 < δ ∧
      ∀ D W : ℂ, ‖D - B‖ < δ → W ≠ 0 →
        ‖NormedSpace.normalize W - NormedSpace.normalize v‖ < δ →
        0 < σ * transverseProjection D W := by
  let N := NormedSpace.normalize v
  have hN : transverseProjection B N ≠ 0 := by
    rw [transverseProjection_normalize]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hv)) hvB
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      0 < σ * transverseProjection B N := by
    rcases lt_or_gt_of_ne hN with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hcont : Continuous (fun p : ℂ × ℂ => σ * transverseProjection p.1 p.2) := by
    simp only [transverseProjection_apply]
    fun_prop
  have hnhd : {p : ℂ × ℂ | 0 < σ * transverseProjection p.1 p.2} ∈ 𝓝 (B,N) :=
    (hcont.continuousAt (x := (B, N))).eventually (Ioi_mem_nhds hpos)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhd
  refine ⟨σ, δ, hσ, hδ, ?_⟩
  intro D W hD hW hWnorm
  have h := hball (show (D, NormedSpace.normalize W) ∈ ball (B,N) δ by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨hD, hWnorm⟩)
  change 0 < σ * transverseProjection D (NormedSpace.normalize W) at h
  rw [transverseProjection_normalize, mul_left_comm] at h
  exact pos_of_mul_pos_right h (inv_nonneg.mpr (norm_nonneg W))


/-- A small parallel displacement of the test line can be based at a trace
point and avoid the finite set of joins throughout the coordinate disk. -/
private theorem parallel_line_avoiding_joins {γ : RegularJordanLoop} {φ : ℂ → ℂ}
    {R : ℝ} {z D : ℂ} {O : Set ℂ} (hO : O ∈ 𝓝 z)
    (hinj : InjOn φ (ball 0 R)) (hzγ : φ z ∈ γ.trace)
    (hgerm : ∀ t : ℝ, φ z = lift γ.curve t →
      ∃ δ > (0 : ℝ), ∃ h : ℝ → ℂ, DifferentiableAt ℝ h t ∧ h t = z ∧
        EqOn (φ ∘ h) (lift γ.curve) (Icc t (t+δ)) ∧ transverseProjection D (deriv h t) ≠ 0) :
    ∃ w ∈ O, φ w ∈ γ.trace ∧
      ∀ y ∈ ball 0 R, transverseProjection D y = transverseProjection D w →
        ∀ t : ℝ, φ y = lift γ.curve t → (t : ParameterCircle) ∉ γ.joins := by
  classical
  let bad := transverseProjection D '' (ball 0 R ∩ φ ⁻¹' (γ.curve '' (γ.joins : Set ParameterCircle)))
  have hbad : bad.Finite := by
    apply Set.Finite.image
    exact Set.Finite.of_injOn (f := φ) (fun _ h => h.2) (hinj.mono inter_subset_left)
      (γ.joins.finite_toSet.image _)
  obtain ⟨u, hu⟩ := hzγ
  obtain ⟨t, rfl⟩ := Quotient.exists_rep u
  obtain ⟨δ, hδ, h, hdiff, ht, hEq, hnz⟩ := hgerm t hu.symm
  let q := transverseProjection D ∘ h
  have hq := (transverseProjection D).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
  have hd : ∀ᶠ r in 𝓝[>] t, q r ≠ q t :=
    (hq.eventually_ne (c := q t) hnz).filter_mono (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))
  have hnot : q t ∉ bad \ {q t} := by simp
  have hc : IsOpen (bad \ {q t})ᶜ := (hbad.subset sdiff_subset).isClosed.isOpen_compl
  have hout : ∀ᶠ r in 𝓝 t, q r ∈ (bad \ {q t})ᶜ :=
    hq.continuousAt.eventually (hc.mem_nhds hnot)
  have hhO : ∀ᶠ r in 𝓝 t, h r ∈ O :=
    hdiff.continuousAt.eventually (ht.symm ▸ hO)
  have hI : ∀ᶠ r in 𝓝[>] t, r ∈ Icc t (t+δ) := by
    have hh : ∀ᶠ r in 𝓝 t, r < t+δ := Iio_mem_nhds (by linarith)
    have hr := hh.filter_mono (nhdsWithin_le_nhds (s := Ioi t))
    filter_upwards [self_mem_nhdsWithin (s := Ioi t), hr] with r h₁ h₂
    exact ⟨(show t < r from h₁).le, h₂.le⟩
  obtain ⟨r, hr, hrO, hbad', hne⟩ := (hI.and
    ((hhO.filter_mono nhdsWithin_le_nhds).and ((hout.filter_mono nhdsWithin_le_nhds).and hd))).exists
  refine ⟨h r, hrO, ⟨(r : ParameterCircle), (hEq hr).symm⟩, ?_⟩
  intro y hy he x hx hxj
  have hh : transverseProjection D y ∈ bad :=
    ⟨y, ⟨hy, ⟨(x : ParameterCircle), hxj, hx.symm⟩⟩, rfl⟩
  exact hbad' ⟨by change transverseProjection D (h r) ∈ bad; rwa [← he], hne⟩

private theorem chart_line_at_smooth_crossing {γ : RegularJordanLoop} {φ : ℂ → ℂ}
    {R : ℝ} {w D : ℂ} {r t : ℝ} {l : ℝ → ℂ} {δ : ℝ}
    (hφ : UnivalentOn (ball 0 R) φ) (hpt : w + r • D ∈ ball 0 R)
    (ht : (t : ParameterCircle) ∉ γ.joins)
    (hl : ContDiffOn ℝ ∞ l (Ioo (t-δ) (t+δ))) (hδ : 0 < δ)
    (hw : l t = w + r • D) (he : EqOn (φ ∘ l) (lift γ.curve) (Icc (t-δ) t))
    (hnz : transverseProjection D (deriv l t) ≠ 0) :
    let f := fun s : ℝ => φ (w + s • D)
    ∃ α β : ℝ, f r = lift γ.curve t ∧
      HasDerivAt f (α • deriv (lift γ.curve) t + β • (Complex.I * deriv (lift γ.curve) t)) r ∧
      β = transverseProjection D (deriv l t) / Complex.normSq (deriv l t) := by
  let z := w + r • D
  have ht' : t ∈ Icc (t-δ) t := ⟨by linarith, le_rfl⟩
  have hφd := hφ.1.2 z hpt
  have hγd := chart_parameter_derivative hl hδ hw he hφd ht
  have hnon : deriv l t ≠ 0 := fun h => hnz (by simp [h])
  obtain ⟨α, β, hD, hβ⟩ := complex_normal_components (D := D) hnon
  have hp : HasDerivAt (fun s : ℝ => w + s • D) D r := by
    simpa using ((hasDerivAt_id r).smul_const D).const_add w
  have hh := (hφd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r hp
  refine ⟨α, β, ?_, ?_, hβ⟩
  · simpa [Function.comp_apply, hw] using he ht'
  · have heq : deriv φ z * D =
        α • deriv (lift γ.curve) t + β • (Complex.I * deriv (lift γ.curve) t) := by
      rw [hγd]
      change deriv φ z * D = α • (deriv φ z * deriv l t) +
        β • (Complex.I * (deriv φ z * deriv l t))
      nth_rw 1 [hD]
      simp only [Complex.real_smul]
      ring
    rw [← heq]
    change HasDerivAt (fun u : ℝ => φ (w + u • D)) (D * deriv φ z) r at hh
    rwa [mul_comm] at hh

private theorem local_trace_crossing_negative {γ : RegularJordanLoop} {A E : Set ℂ}
    (hA : IsOpen A) (hE : IsOpen E) (hAE : Disjoint A E) (hU : A ∪ E = γ.traceᶜ)
    (hFA : frontier A = γ.trace) (hFE : frontier E = γ.trace)
    (t : ℝ) (ht : (t : ParameterCircle) ∉ γ.joins)
    {f : ℝ → ℂ} {r α β : ℝ} (heq : f r = lift γ.curve t) (hβ : β < 0)
    (hf : HasDerivAt f (α • deriv (lift γ.curve) t +
      β • (Complex.I * deriv (lift γ.curve) t)) r)
    (hnormal : ∃ ε > (0 : ℝ), ∀ h ∈ Ioo 0 ε,
      lift γ.curve t + h • (Complex.I * deriv (lift γ.curve) t) ∈ A) :
    ∃ δ > (0 : ℝ), MapsTo f (Ioo (r - δ) r) A ∧ MapsTo f (Ioo r (r + δ)) E := by
  let rev (x : ℝ) := r + (r - x)
  have hr : rev r = r := by simp [rev]
  have hd : HasDerivAt rev (-1) r := by
    simpa [rev] using (((hasDerivAt_id r).const_sub r).const_add r)
  have hg := hf.scomp_of_eq r hd hr.symm
  have hg' : HasDerivAt (f ∘ rev) ((-α) • deriv (lift γ.curve) t +
      (-β) • (Complex.I * deriv (lift γ.curve) t)) r := by
    simpa [neg_smul, add_mul, mul_neg] using hg
  obtain ⟨δ, hδ, hL, hR⟩ := local_trace_crossing_smooth hA hE hAE hU hFA hFE t ht
    (show (f ∘ rev) r = lift γ.curve t by simpa only [Function.comp_apply, hr] using heq)
    (neg_pos.mpr hβ) hg' hnormal
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro x hx
    have hx' : rev x ∈ Ioo r (r+δ) := by
      dsimp [rev]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simpa [Function.comp_apply, rev] using hR hx'
  · intro x hx
    have hx' : rev x ∈ Ioo (r-δ) r := by
      dsimp [rev]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simpa [Function.comp_apply, rev] using hL hx'


/-- Perturb the test line parallel to itself near its starting point.
Any test point off the trace keeps its side under a sufficiently small
perturbation, and the perturbed line has crossings only on smooth arcs. -/
private theorem side_of_transverse_segment {γ : RegularJordanLoop} {A E : Set ℂ}
    (hA : IsOpen A) (hE : IsOpen E) (hAE : Disjoint A E) (hU : A ∪ E = γ.traceᶜ)
    (hFA : frontier A = γ.trace) (hFE : frontier E = γ.trace)
    (hnormal : ∀ t : ℝ, (t : ParameterCircle) ∉ γ.joins →
      ∃ ε > (0 : ℝ), ∀ h ∈ Ioo 0 ε,
        lift γ.curve t + h • (Complex.I * deriv (lift γ.curve) t) ∈ A)
    {φ : ℂ → ℂ} {R σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hφ : UnivalentOn (ball 0 R) φ) {z D : ℂ}
    (hz : z ∈ ball 0 R) (hzD : z + D ∈ ball 0 R) (hzγ : φ z ∈ γ.trace)
    (hbranches : ∀ w ∈ ball 0 R, ∀ t : ℝ, φ w = lift γ.curve t →
      ∃ δ > (0 : ℝ), ∃ l h : ℝ → ℂ,
        ContDiffOn ℝ ∞ l (Ioo (t-δ) (t+δ)) ∧ ContDiffOn ℝ ∞ h (Ioo (t-δ) (t+δ)) ∧
        l t = w ∧ h t = w ∧ EqOn (φ ∘ l) (lift γ.curve) (Icc (t-δ) t) ∧
          EqOn (φ ∘ h) (lift γ.curve) (Icc t (t+δ)) ∧
          0 < σ * transverseProjection D (deriv l t) ∧
          0 < σ * transverseProjection D (deriv h t))
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (havoid : φ (z + s • D) ∉ γ.trace) :
    φ (z+s • D) ∈ if σ = 1 then A else E := by
  let U := if σ = 1 then A else E
  let V := if σ = 1 then E else A
  have hV : IsOpen V := by dsimp [V]; split_ifs <;> assumption
  have hUo : IsOpen U := by dsimp [U]; split_ifs <;> assumption
  have hd : Disjoint U V := by dsimp [U, V]; split_ifs <;> first | exact hAE | exact hAE.symm
  have huv : V ∪ U = γ.traceᶜ := by dsimp [U, V]; split_ifs <;> simpa [union_comm] using hU
  by_contra! hmiss
  have hwrong : φ (z+s • D) ∈ V := by
    have hcomp : φ (z+s • D) ∈ V ∪ U := huv.symm ▸ havoid
    exact hcomp.resolve_right hmiss
  let O := {w : ℂ | w ∈ ball 0 R ∧ w+D ∈ ball 0 R ∧ φ (w+s • D) ∈ V}
  have hzS : z+s • D ∈ ball 0 R := by
    apply (convex_ball (0 : ℂ) R).add_smul_mem hz hzD
    exact ⟨hs.1.le, hs.2⟩
  have hO : O ∈ 𝓝 z := by
    have h₀ : ∀ᶠ w in 𝓝 z, w ∈ ball 0 R := isOpen_ball.mem_nhds hz
    have h₁ : ∀ᶠ w in 𝓝 z, w + D ∈ ball 0 R :=
      (continuous_id.add continuous_const).continuousAt.eventually (isOpen_ball.mem_nhds hzD)
    have h₂ : ∀ᶠ w in 𝓝 z, φ (w + s • D) ∈ V :=
      ((hφ.1.2 _ hzS).continuousAt.comp (x := z)
        (continuous_id.add continuous_const).continuousAt).eventually (hV.mem_nhds hwrong)
    exact h₀.and (h₁.and h₂)
  obtain ⟨w, hwO, hwγ, hwgood⟩ := parallel_line_avoiding_joins hO hφ.2 hzγ (D := D)
    (fun t ht => by
      obtain ⟨δ, hδ, l, h, hl, hh, hlt, hht, heL, heR, hlp, hhp⟩ := hbranches z hz t ht
      have hti : t ∈ Ioo (t-δ) (t+δ) := ⟨by linarith, by linarith⟩
      exact ⟨δ, hδ, h, (hh.contDiffAt (isOpen_Ioo.mem_nhds hti)).differentiableAt (by simp),
        hht, heR, fun he => by rw [he, mul_zero] at hhp; exact (lt_irrefl 0) hhp⟩)
  let f := fun r : ℝ => φ (w + r • D)
  have hpoint (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : w+r • D ∈ ball 0 R :=
    (convex_ball (0 : ℂ) R).add_smul_mem hwO.1 hwO.2.1 hr
  have hcont : ContinuousOn f (Icc 0 1) := by
    refine (show ContinuousOn φ (ball 0 R) from fun y hy =>
      (hφ.1.2 y hy).continuousAt.continuousWithinAt).comp ?_ hpoint
    exact (show Continuous (fun r : ℝ => w + r • D) by fun_prop).continuousOn
  have hcross : ∀ r ∈ Icc (0 : ℝ) 1, f r ∈ γ.trace → ∃ δ > (0 : ℝ),
      MapsTo f (Ioo (r-δ) r) V ∧ MapsTo f (Ioo r (r+δ)) U := by
    intro r hr hhit
    obtain ⟨u, hu⟩ := hhit
    obtain ⟨t, rfl⟩ := Quotient.exists_rep u
    have ht : f r = lift γ.curve t := hu.symm
    have hsame : transverseProjection D (w+r • D) = transverseProjection D w := by
      rw [map_add, map_smul, transverseProjection_self, smul_zero, add_zero]
    have hreg := hwgood _ (hpoint r hr) hsame t ht
    obtain ⟨δ, hδ, l, h, hl, hh, hlt, hht, heL, heR, hlp, hhp⟩ :=
      hbranches _ (hpoint r hr) t ht
    have hnz : transverseProjection D (deriv l t) ≠ 0 := by
      intro he
      rw [he, mul_zero] at hlp
      exact (lt_irrefl 0) hlp
    have hn : deriv l t ≠ 0 := fun he => hnz (by rw [he, map_zero])
    obtain ⟨α, β, he, hf, hβ⟩ := chart_line_at_smooth_crossing hφ (hpoint r hr)
      hreg hl hδ hlt heL hnz
    have hden := Complex.normSq_pos.mpr hn
    rcases hσ with hsg | hsg
    · have hβp : 0 < β := by rw [hβ]; exact div_pos (by simpa [hsg] using hlp) hden
      simpa only [U, V, hsg, ite_true] using
        local_trace_crossing_smooth hA hE hAE hU hFA hFE t hreg he hβp hf (hnormal t hreg)
    · have hsign : 0 < (-1 : ℝ) * transverseProjection D (deriv l t) := hsg ▸ hlp
      have hβn : β < 0 := by
        rw [hβ]
        exact div_neg_of_neg_of_pos (by linarith) hden
      have hn1 : σ ≠ 1 := by rw [hsg]; norm_num
      simpa only [U, V, ite_eq_right hn1] using
        local_trace_crossing_negative hA hE hAE hU hFA hFE t hreg he hβn hf (hnormal t hreg)
  have hclosed : IsClosed γ.trace := (isCompact_range γ.curve.continuous).isClosed
  have hside := no_second_crossing hclosed hV hUo hd.symm huv hcont zero_lt_one
    (by simpa [f] using hwγ) hcross
  exact disjoint_left.mp hd (hside hs) hwO.2.2

private theorem opposite_segments {v B : ℂ} (hv : v ≠ 0)
    (hind : (star v * B).im ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ (d : CompactData c μ) (s : Rescaling ultra)
      (n : ℕ) (t : ℤ) (R : ℝ) (γ : RegularJordanLoop) (A E : Set ℂ),
      IsJordanSides γ A E →
      UnivalentOn (ball 0 R) (phi d s n t) →
      (∀ w ∈ ball 0 R, ∀ r : ℝ, phi d s n t w = lift γ.curve r →
        HasChartTangents d s n γ t w r v δ) →
      ∀ z z₁ z₂ : ℂ, z ∈ ball 0 R → z₁ ∈ ball 0 R → z₂ ∈ ball 0 R →
        phi d s n t z ∈ γ.trace →
        ‖z₁ - z - B‖ < δ → ‖z₂ - z - (-B)‖ < δ →
        let path₁ := fun r : ℝ => phi d s n t (z + r • (z₁ - z))
        let path₂ := fun r : ℝ => phi d s n t (z + r • (z₂ - z))
        let OnSide (path : ℝ → ℂ) (S : Set ℂ) := ∀ r ∈ Ioc (0 : ℝ) 1, path r ∉ γ.trace → path r ∈ S
        ((OnSide path₁ A ∧ OnSide path₂ E) ∨ (OnSide path₁ E ∧ OnSide path₂ A)) := by
  obtain ⟨σ, δ, hσ, hδ, htol⟩ := tangent_sign_tolerance hv
    (show transverseProjection B v ≠ 0 by rwa [transverseProjection_apply])
  refine ⟨δ, hδ, ?_⟩
  intro d s n t R γ A E hside hφ hT z z₁ z₂ hz hz₁ hz₂ hzγ h₁ h₂
  let φ := phi d s n t
  let D₁ := z₁ - z
  let D₂ := z₂ - z
  have hnear₂ : ‖-D₂ - B‖ < δ := by
    rw [← norm_neg, show -(-D₂ - B) = D₂ - (-B) by ring]
    exact h₂
  have hsign₂ : -σ = 1 ∨ -σ = -1 := by
    rcases hσ with hs | hs <;> simp [hs]
  obtain ⟨_, k, hk, _, hnormal⟩ := YeChenExp.regularJordanWinding γ A E hside
  let S := if k = 1 then A else E
  let Q := if k = 1 then E else A
  have hSo : IsOpen S := by dsimp [S]; split_ifs <;> first | exact hside.open_inside | exact hside.open_outside
  have hQo : IsOpen Q := by dsimp [Q]; split_ifs <;> first | exact hside.open_inside | exact hside.open_outside
  have hSQ : Disjoint S Q := by dsimp [S,Q]; split_ifs <;> first | exact hside.disjoint | exact hside.disjoint.symm
  have hUnion : S ∪ Q = γ.traceᶜ := by dsimp [S,Q]; split_ifs <;> simpa [union_comm] using hside.union_eq
  have hFS : frontier S = γ.trace := by
    dsimp [S]; split_ifs <;> first | exact hside.frontier_inside | exact hside.frontier_outside
  have hFQ : frontier Q = γ.trace := by
    dsimp [Q]; split_ifs <;> first | exact hside.frontier_inside | exact hside.frontier_outside
  have hnormal' (r : ℝ) (hr : (r : ParameterCircle) ∉ γ.joins) :
      ∃ ε > (0 : ℝ), ∀ h ∈ Ioo 0 ε,
        lift γ.curve r + h • (Complex.I * deriv (lift γ.curve) r) ∈ S := by
    obtain ⟨e, he, hn⟩ := hnormal r hr
    exact ⟨e, he, fun h hh => (hn h hh).1⟩
  have hline (D : ℂ) (θ : ℝ) (hθ : θ = 1 ∨ θ = -1) (hD : z + D ∈ ball 0 R)
      (hdet : ∀ W : ℂ, W ≠ 0 → ‖NormedSpace.normalize W - NormedSpace.normalize v‖ < δ →
        0 < θ * transverseProjection D W) :
      ∀ r ∈ Ioc (0 : ℝ) 1, φ (z+r • D) ∉ γ.trace →
        φ (z+r • D) ∈ if θ = 1 then S else Q := by
    intro r hr ha
    apply side_of_transverse_segment hSo hQo hSQ hUnion hFS hFQ hnormal' hθ hφ hz hD hzγ _ hr ha
    intro w hw u hu
    obtain ⟨e, he, l, h, hl, hh, hlw, hhw, hel, heh, hln, hhn, hlclose, hhclose⟩ := hT w hw u hu
    exact ⟨e, he, l, h, hl, hh, hlw, hhw, hel, heh, hdet _ hln hlclose, hdet _ hhn hhclose⟩
  have hD₁ : z + D₁ ∈ ball 0 R := by simpa [D₁] using hz₁
  have hD₂ : z + D₂ ∈ ball 0 R := by simpa [D₂] using hz₂
  have hs₁ := hline D₁ σ hσ hD₁ (fun W hW hc => htol D₁ W h₁ hW hc)
  have hs₂ := hline D₂ (-σ) hsign₂ hD₂ (fun W hW hc => by
    have h := htol (-D₂) W hnear₂ hW hc
    rwa [transverseProjection_neg, mul_neg, ← neg_mul] at h)
  have hn : (-1 : ℝ) ≠ 1 := by norm_num
  rcases hσ with hσ | hσ <;> rcases hk with hk | hk
  · left
    refine ⟨?_, ?_⟩
    · simpa [hσ, S, Q, hk, hn] using hs₁
    · simpa [hσ, S, Q, hk, hn] using hs₂
  · right
    refine ⟨?_, ?_⟩
    · simpa [hσ, S, Q, hk, hn] using hs₁
    · simpa [hσ, S, Q, hk, hn] using hs₂
  · right
    refine ⟨?_, ?_⟩
    · simpa [hσ, S, Q, hk, hn] using hs₁
    · simpa [hσ, S, Q, hk, hn] using hs₂
  · left
    refine ⟨?_, ?_⟩
    · simpa [hσ, S, Q, hk, hn] using hs₁
    · simpa [hσ, S, Q, hk, hn] using hs₂

open private phi_univalent from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MOverlap
open private signed_maps_K from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAffineTimes

private theorem determinant_ne_zero_of_height (L : ℂ →ₗ[ℝ] ℝ) {v B : ℂ}
    (hv : v ≠ 0) (hLv : L v = 0) (hLB : L B = 1) : (star v * B).im ≠ 0 := by
  intro h
  let u := B / v
  have hu : u.im = 0 := by
    change (B / v).im = 0
    have h' : (star v * B).im = v.re * B.im - v.im * B.re := by
      simp [Complex.mul_im, sub_eq_add_neg]
    rw [h'] at h
    rw [Complex.div_im, ← sub_div]
    have he : B.im * v.re - B.re * v.im = 0 := by
      simpa [mul_comm B.im v.re, mul_comm B.re v.im] using h
    rw [he, zero_div]
  have hrepr : B = u.re • v := by
    have he : u * v = B := div_mul_cancel₀ B hv
    have hc : u = (u.re : ℂ) := by apply Complex.ext <;> simp [hu]
    calc B = u * v := he.symm
      _ = u.re • v := by rw [Complex.real_smul, ← hc]
  have he := congrArg L hrepr
  rw [map_smul, hLB, hLv, smul_zero] at he
  exact one_ne_zero he

private theorem height_lipschitz (L : ℂ →ₗ[ℝ] ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z w : ℂ, |L z - L w| ≤ K * ‖z - w‖ := by
  let A := L.toContinuousLinearMap
  refine ⟨‖A‖, norm_nonneg _, fun z w => ?_⟩
  change |A z - A w| ≤ _
  simpa only [map_sub, Real.norm_eq_abs] using A.le_opNorm (z - w)

/-- Positive and negative maximum-time returns lie on opposite sides of
the transverse loop. A disk about the inward midpoint supplies a point of
the invariant set in the bounded component. -/
theorem transverse_sides : transverse_sides_type := by
  intro c μ ultra d s p q a b hpq hp hq hind P ε hε
  let : (freeFilter ultra).NeBot := ultra.1.neBot
  obtain ⟨L, v, _, hv, hLv, hL, hover, hvlim⟩ :=
    MTransverseCurve.return_functional d s p q a b hpq hp hq hind
  have hP : ∀ᶠ n in freeFilter ultra, 0 < P n :=
    hpq.mono fun n hn => hn.1.trans_le (le_max_left ..)
  obtain ⟨B, hB⟩ := max_time_affine d s hp hq
  have htend : Tendsto (time_ratio P P) (freeFilter ultra) (𝓝 (1 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hP] with n hn
    have hn' : (0 : ℝ) < (P n : ℝ) := by exact_mod_cast hn
    simp [time_ratio, div_self hn'.ne']
  have hbounded : EventuallyBoundedBy (freeFilter ultra)
      (fun n => |(P n : ℝ)|) (fun n => (P n : ℝ)) := by
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [hP] with n hn
    have hn' : (0 : ℝ) < (P n : ℝ) := by exact_mod_cast hn
    simp [abs_of_pos hn']
  have hLB : L B = 1 := tendsto_nhds_unique (hL P B hB hbounded) htend
  have hneg : HasAffineLimit d s (fun n => -P n) 1 (-B) := by
    simpa using MAffineTimes.affine_neg d s P 1 B hB
  obtain ⟨δ, hδ, htrans⟩ := opposite_segments (c := c) (μ := μ) (ultra := ultra)
    hv (determinant_ne_zero_of_height L hv hLv hLB)
  obtain ⟨K, hK, hKlip⟩ := height_lipschitz L
  let ρ := 1 / (16 * (K + 1))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ₁ : ρ ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 16 * (K + 1))).mpr
    linarith
  have hρK : K * ρ ≤ 1 / 16 := by
    dsimp [ρ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 16 * (K + 1))]
    linarith
  let η := min ρ δ
  have hη : 0 < η := lt_min hρ hδ
  let e := min δ (1/16)
  have he : 0 < e := lt_min hδ (by norm_num)
  have heδ : e ≤ δ := min_le_left ..
  have he₁ : e ≤ 1 / 16 := min_le_right ..
  obtain ⟨R₀, hR₀, hcurve⟩ :=
    MTransverseCurve.transverse_curve d s p q a b hpq hp hq hind L v hv hLv hL hover hvlim
  let R := R₀ + ‖B‖ + 3
  have hR : 0 < R := by dsimp [R]; positivity
  have hR₀R : R₀ < R := by dsimp [R]; linarith [norm_nonneg B]
  obtain ⟨hdom₁, hlim₁⟩ := (MCompactSetup.normalizedConverges_iff_closedBall d s P _).mp
    hB.2.2 R hR
  obtain ⟨hdom₂, hlim₂⟩ := (MCompactSetup.normalizedConverges_iff_closedBall d s (fun n => -P n) _).mp
    hneg.2.2 R hR
  have hret₁ := (Metric.tendstoUniformlyOn_iff.mp hlim₁) η hη
  have hret₂ := (Metric.tendstoUniformlyOn_iff.mp hlim₂) η hη
  filter_upwards [hpq, hcurve 3 R e he, hdom₁, hdom₂, hret₁, hret₂,
    MOverlap.bounded_charts d s P 1 B hP hB 3 R ε hR hε,
    density_in_chart_disks d s hR.le (show 0 < ρ / 2 by positivity)] with n hpn hγ hd₁ hd₂ hf₁ hf₂ hcharts hdense
  obtain ⟨γ, hnative, htang⟩ := hγ
  obtain ⟨A, E, hside, hsimply⟩ := YeChenExp.regularJordanSeparation γ
  have hPn : 0 < P n := hpn.1.trans_le (le_max_left ..)
  have hPn' : (0 : ℝ) < (P n : ℝ) := by exact_mod_cast hPn
  have htime (t : ℤ) (ht₀ : 0 ≤ t) (ht₁ : t < p n + q n) : t ≤ 2 * P n := by
    have hp' : p n ≤ P n := le_max_left ..
    have hq' : q n ≤ P n := le_max_right ..
    omega
  have htime' (t : ℤ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 2 * P n) :
      |(t : ℝ)| ≤ 3 * (P n : ℝ) := by
    have ht₀' : 0 ≤ (t : ℝ) := by exact_mod_cast ht₀
    have ht₁' : (t : ℝ) ≤ 2 * (P n : ℝ) := by exact_mod_cast ht₁
    rw [abs_of_nonneg ht₀']
    linarith
  have hnegative := hcharts (-P n) (by rw [Int.cast_neg, abs_neg, abs_of_pos hPn']; linarith)
  have hpositive := hcharts (3 * P n) (by push_cast; rw [abs_of_pos (by positivity)])
  let plus := signedIterate (Specs.YeChenExp.Exp.f c) d.g (P n)
  let minus := signedIterate (Specs.YeChenExp.Exp.f c) d.g (-P n)
  have hshort {t : ℤ} {z : ℂ} (ht₀ : 0 ≤ t) (ht₁ : t < p n + q n)
      (hz : z ∈ closedBall (0 : ℂ) R₀) :=
    short_orbits d s hPn ⟨ht₀, htime t ht₀ ht₁⟩
      (hnegative.1 (closedBall_subset_closedBall hR₀R.le hz))
      (hpositive.1 (closedBall_subset_closedBall hR₀R.le hz))
      (fun k hk => hnegative.2.1 k hk _ (closedBall_subset_closedBall hR₀R.le hz))
      (fun k hk => hpositive.2.1 k hk _ (closedBall_subset_closedBall hR₀R.le hz))
  have hnear (x : ℂ) (hx : x ∈ γ.trace) :
      ∀ k ∈ intermediateTimes (P n) ∪ intermediateTimes (-P n),
        signedIterate (Specs.YeChenExp.Exp.f c) d.g k x ∈ stepDomain d ∧
          infDist (signedIterate (Specs.YeChenExp.Exp.f c) d.g k x) d.K < ε := by
    obtain ⟨t, z, hz, ht₀, ht₁, _, rfl, _⟩ := hnative x hx
    exact fun k hk => (hshort ht₀ ht₁ hz k hk).2
  have hcont {j : ℤ} (hj : intermediateTimes j ⊆
      intermediateTimes (P n) ∪ intermediateTimes (-P n)) :=
    signed_continuous_injective d s (n := n) (j := j) (E := γ.trace)
      (fun x hx k hk => by simpa [phi, MCompactSetup.tau_tauInv] using (hnear x hx k (hj hk)).1)
  have hplus := hcont (j := P n) subset_union_left
  have hminus := hcont (j := -P n) subset_union_right
  have htrace {t : ℤ} (ht : |(t : ℝ)| ≤ 3 * (P n : ℝ)) {w : ℂ}
      (hw : w ∈ closedBall (0 : ℂ) R) (hwγ : phi d s n t w ∈ γ.trace) :
      |chart_height L P n t w| < e := by
    obtain ⟨u, hu⟩ := hwγ
    obtain ⟨r, rfl⟩ := Quotient.exists_rep u
    exact (htang r t w ht hw hu.symm).1
  have hshift {t : ℤ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R₀)
      (ht₀ : 0 ≤ t) (ht₁ : t < p n + q n) :
      let z₁ := normalizedReturn d s n (P n) z
      let z₂ := normalizedReturn d s n (-P n) z
      z₁ ∈ ball 0 R ∧ z₂ ∈ ball 0 R ∧
        ‖z₁ - z - B‖ < η ∧ ‖z₂ - z - (-B)‖ < η ∧
        phi d s n t z₁ = plus (phi d s n t z) ∧
        phi d s n t z₂ = minus (phi d s n t z) := by
    let z₁ := normalizedReturn d s n (P n) z
    let z₂ := normalizedReturn d s n (-P n) z
    have hzR := closedBall_subset_closedBall hR₀R.le hz
    have hnz : ‖z‖ ≤ R₀ := by simpa [mem_closedBall, dist_zero_right] using hz
    have h₁ : ‖z₁ - (z + B)‖ < η := by
      simpa [dist_eq_norm, norm_sub_rev] using hf₁ z hzR
    have h₂ : ‖z₂ - (z + (-B))‖ < η := by
      simpa [dist_eq_norm, norm_sub_rev] using hf₂ z hzR
    have hη₁ : η ≤ 1 := (min_le_left ..).trans hρ₁
    have hbnd {w V : ℂ} (hV : ‖V‖ = ‖B‖) (hw : ‖w - (z + V)‖ < η) : w ∈ ball 0 R := by
      rw [mem_ball, dist_zero_right]
      have hh := norm_add_le (w - (z + V)) (z + V)
      rw [sub_add_cancel] at hh
      dsimp [R]
      linarith [norm_add_le z V]
    have hz₁ := hbnd rfl h₁
    have hz₂ := hbnd (norm_neg _) h₂
    have hct := hcharts t (htime' t ht₀ (htime t ht₀ ht₁))
    refine ⟨hz₁, hz₂, ?_, ?_, ?_, ?_⟩
    · simpa [sub_sub] using h₁
    · simpa only [sub_sub] using h₂
    · rw [shift_in_chart d s (hd₁ hzR) (hct.1 (ball_subset_closedBall hz₁))]
      exact (hshort ht₀ ht₁ hz _ (Or.inl ⟨min_le_right .., le_max_right ..⟩)).1.symm
    · rw [shift_in_chart d s (hd₂ hzR) (hct.1 (ball_subset_closedBall hz₂))]
      exact (hshort ht₀ ht₁ hz _ (Or.inr ⟨min_le_right .., le_max_right ..⟩)).1.symm
  have hcontrol {u w : ℂ} (h : ‖w - u‖ ≤ ρ) : |L w - L u| ≤ 1 / 16 :=
    (hKlip w u).trans ((mul_le_mul_of_nonneg_left h hK).trans hρK)
  have hheight {t : ℤ} {z : ℂ} (hz : |chart_height L P n t z| < e)
      {r : ℝ} {V : ℂ} (hV : L V = 1 ∨ L V = -1) (hrange : 1 / 2 ≤ r)
      {w : ℂ} (hw : ‖w - (z + r • V)‖ ≤ ρ) :
      e ≤ |chart_height L P n t w| := by
    have hc := abs_le.mp (hcontrol hw)
    have hz' := abs_lt.mp hz
    rw [map_add, map_smul, smul_eq_mul] at hc
    rcases hV with hV | hV <;> rw [hV] at hc
    · apply le_trans _ (le_abs_self _)
      unfold chart_height at hz' ⊢
      linarith [hc.1]
    · apply le_trans _ (neg_le_abs _)
      unfold chart_height at hz' ⊢
      linarith [hc.2]
  have havoids (x : ℂ) (hx : x ∈ γ.trace) : plus x ∉ γ.trace ∧ minus x ∉ γ.trace := by
    obtain ⟨t, z, hz, ht₀, ht₁, _, rfl, hez⟩ := hnative x hx
    obtain ⟨hb₁, hb₂, hh₁, hh₂, he₁', he₂'⟩ := hshift hz ht₀ ht₁
    rw [← he₁', ← he₂']
    have ht := htime' t ht₀ (htime t ht₀ ht₁)
    have hVneg : L (-B) = -1 := by simp [hLB]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · apply (not_lt_of_ge (hheight hez (Or.inl hLB) (by norm_num : 1 / 2 ≤ (1 : ℝ))
        ?_)) (htrace ht (ball_subset_closedBall hb₁) h)
      simpa [sub_sub] using (hh₁.le.trans (min_le_left ..))
    · apply (not_lt_of_ge (hheight hez (Or.inr hVneg) (by norm_num : 1 / 2 ≤ (1 : ℝ))
        ?_)) (htrace ht (ball_subset_closedBall hb₂) h)
      simpa only [sub_sub, one_smul] using (hh₂.le.trans (min_le_left ..))
  obtain ⟨x, hx⟩ := (trace_connected γ).nonempty
  obtain ⟨t, z, hz, ht₀, ht₁, _, hzt, hzh⟩ := hnative x hx
  let φ := phi d s n t
  let z₁ := normalizedReturn d s n (P n) z
  let z₂ := normalizedReturn d s n (-P n) z
  have ht := htime' t ht₀ (htime t ht₀ ht₁)
  have hchart := hcharts t ht
  obtain ⟨hz₁, hz₂, hclose₁, hclose₂, hshift₁, hshift₂⟩ := hshift hz ht₀ ht₁
  have hpaths := htrans d s n t R γ A E hside
    (phi_univalent d s n t (ball_subset_closedBall.trans hchart.1))
    (fun w hw r hr => by
      have hh := (htang r t w ht (ball_subset_closedBall hw) hr).2
      obtain ⟨r₀, hr₀, l, h, hl, hh, heq₁, heq₂, hL₁, hL₂, hn₁, hn₂, hd₁, hd₂⟩ := hh
      exact ⟨r₀, hr₀, l, h, hl, hh, heq₁, heq₂, hL₁, hL₂, hn₁, hn₂,
        hd₁.trans_le heδ, hd₂.trans_le heδ⟩)
    z z₁ z₂ (closedBall_subset_ball hR₀R hz) hz₁ hz₂ (hzt.symm ▸ hx)
    (hclose₁.trans_le (min_le_right ..)) (hclose₂.trans_le (min_le_right ..))
  have hmid {Z V : ℂ} (hV : L V = 1 ∨ L V = -1) (hnV : ‖V‖ = ‖B‖)
      (hclose : ‖Z - z - V‖ < η)
      (hm : φ (z + (1 / 2 : ℝ) • (Z - z)) ∈ A) : (A ∩ d.K).Nonempty := by
    let w := z + (1 / 2 : ℝ) • (Z - z)
    let w₀ := z + (1 / 2 : ℝ) • V
    have hdist : ‖w - w₀‖ ≤ ρ / 2 := by
      have heq : w - w₀ = (1 / 2 : ℝ) • (Z - z - V) := by
        simp only [w, w₀, add_sub_add_left_eq_sub, smul_sub]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
      linarith [(hclose.trans_le (min_le_left ρ δ))]
    have hsmall (y : ℂ) (hy : y ∈ ball w (ρ/2)) : ‖y - w₀‖ ≤ ρ := by
      rw [mem_ball, dist_eq_norm] at hy
      have hh := norm_add_le (y - w) (w - w₀)
      rw [sub_add_sub_cancel] at hh
      linarith
    have hnorm₀ : ‖w₀‖ ≤ R₀ + ‖B‖ := by
      have hnz : ‖z‖ ≤ R₀ := by simpa [mem_closedBall, dist_zero_right] using hz
      have hb := norm_add_le z ((1 / 2 : ℝ) • V)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/2), hnV] at hb
      change ‖z + (1 / 2 : ℝ) • V‖ ≤ _; linarith [norm_nonneg B]
    have hyR (y : ℂ) (hy : y ∈ ball w (ρ/2)) : y ∈ ball 0 R := by
      have hh := norm_add_le (y-w₀) w₀
      rw [sub_add_cancel] at hh
      rw [mem_ball, dist_zero_right]
      dsimp [R]
      linarith [hsmall y hy]
    have hwball : w ∈ ball w (ρ/2) := mem_ball_self (by positivity)
    have hmem := (side_of_connected_image hside (convex_ball w (ρ/2)).isPreconnected
      (fun y hy => (phi_univalent d s n t (ball_subset_closedBall.trans hchart.1)).1.2
        y (hyR y hy) |>.continuousAt.continuousWithinAt)
      (fun y hy h => (not_lt_of_ge (hheight hzh hV le_rfl (hsmall y hy)))
        (htrace ht (ball_subset_closedBall (hyR y hy)) h)) hwball).1 hm
    obtain ⟨y, hy, hyK⟩ := hdense w (ball_subset_closedBall (hyR w hwball))
    exact ⟨φ y, hmem ⟨y, hy, rfl⟩, signed_maps_K d t hyK⟩
  have hpathfree {Z V : ℂ} (hZ : Z ∈ ball 0 R) (hV : L V = 1 ∨ L V = -1)
      (hclose : ‖Z - z - V‖ < η) {r : ℝ} (hr : 1 / 2 ≤ r ∧ r ≤ 1) :
      φ (z + r • (Z - z)) ∉ γ.trace := by
    have hball : z + r • (Z-z) ∈ ball 0 R :=
      (convex_ball (0 : ℂ) R).add_smul_sub_mem (closedBall_subset_ball hR₀R hz) hZ
        ⟨by linarith [hr.1], hr.2⟩
    have hdiff : ‖z + r • (Z-z) - (z + r • V)‖ ≤ ρ := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hr.1] : 0 ≤ r)]
      calc
        r * ‖Z-z-V‖ ≤ 1 * ‖Z-z-V‖ := mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)
        _ ≤ ρ := by simpa only [one_mul] using hclose.le.trans (min_le_left ρ δ)
    exact fun h => (not_lt_of_ge (hheight hzh hV hr.1 hdiff))
      (htrace ht (ball_subset_closedBall hball) h)
  have hVneg : L (-B) = -1 := by simp [hLB]
  have hfree₁ {r : ℝ} (hr : 1/2 ≤ r ∧ r ≤ 1) := hpathfree hz₁ (Or.inl hLB) hclose₁ hr
  have hfree₂ {r : ℝ} (hr : 1/2 ≤ r ∧ r ≤ 1) := hpathfree hz₂ (Or.inr hVneg) hclose₂ hr
  have hends {Z : ℂ} {S : Set ℂ}
      (h : ∀ r ∈ Ioc (0 : ℝ) 1, φ (z+r • (Z-z)) ∉ γ.trace → φ (z+r • (Z-z)) ∈ S)
      (hfree : φ (z + (1 : ℝ) • (Z-z)) ∉ γ.trace) : φ Z ∈ S := by
    simpa using h 1 (show (1 : ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩) hfree
  have hpoint {j : ℤ} {S : Set ℂ} {w : ℂ} (hw : φ w = signedIterate (Specs.YeChenExp.Exp.f c) d.g j (φ z))
      (hwS : φ w ∈ S) : signedIterate (Specs.YeChenExp.Exp.f c) d.g j x ∈ S := by
    rw [← hzt, ← hw]
    exact hwS
  refine ⟨γ, A, E, hside, hsimply, ?_, hplus.1, hplus.2, hminus.1, hminus.2, ?_, hnear⟩
  · rcases hpaths with hpaths | hpaths
    · exact hmid (Or.inl hLB) rfl hclose₁ (hpaths.1 (1/2) (by norm_num) (hfree₁ (by norm_num)))
    · exact hmid (Or.inr (by simp [hLB])) (norm_neg _) hclose₂ (hpaths.2 (1/2) (by norm_num) (hfree₂ (by norm_num)))
  · have hpSide := side_of_connected_image hside (trace_connected γ).isPreconnected
      hplus.1 (fun y hy => (havoids y hy).1) hx
    have hmSide := side_of_connected_image hside (trace_connected γ).isPreconnected
      hminus.1 (fun y hy => (havoids y hy).2) hx
    rcases hpaths with ⟨hpA, hmE⟩ | ⟨hpE, hmA⟩
    · exact Or.inl ⟨hpSide.1 (hpoint hshift₁ (hends hpA (hfree₁ (by norm_num)))), hmSide.2 (hpoint hshift₂ (hends hmE (hfree₂ (by norm_num))))⟩
    · exact Or.inr ⟨hmSide.1 (hpoint hshift₂ (hends hmA (hfree₂ (by norm_num)))), hpSide.2 (hpoint hshift₁ (hends hpE (hfree₁ (by norm_num))))⟩

end YeChenExp.MTransverseSides
