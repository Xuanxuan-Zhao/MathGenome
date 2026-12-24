import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MAffineTimes
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MCompactSetup
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPullback
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CBlowup
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section

open Filter Set Function MeasureTheory Metric
open scoped Topology NNReal

namespace YeChenExp.MAffineTimes

open Specs.YeChenExp.MCompactSetup
local notation "expMap" => Specs.YeChenExp.Exp.f
open MCompactSetup (normalizedConverges_iff_closedBall tauInv_tau tau_tauInv)

variable {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}

private def Span (a b : ℤ) : Set ℤ := Icc (min a b) (max a b)

private theorem mem_span {a b k : ℤ} :
    k ∈ Span a b ↔ (a ≤ k ∧ k ≤ b) ∨ (b ≤ k ∧ k ≤ a) := by
  change min a b ≤ k ∧ k ≤ max a b ↔ _
  omega

private theorem left_mem_span (a b : ℤ) : a ∈ Span a b :=
  mem_span.mpr (by omega)

private theorem right_mem_span (a b : ℤ) : b ∈ Span a b :=
  mem_span.mpr (by omega)

private def Path (d : CompactData c μ) (a b : ℤ) (v : ℤ → ℂ) : Prop :=
  (∀ t ∈ Span a b, v t ∈ stepDomain d) ∧
    ∀ t, t ∈ Span a b → t + 1 ∈ Span a b → d.g (v t) = v (t + 1)

private theorem Path.forward {d : CompactData c μ} {a b : ℤ} {v : ℤ → ℂ}
    (h : Path d a b v) (t : ℤ) (ht : t ∈ Span a b) (ht' : t + 1 ∈ Span a b) :
    expMap c (v (t + 1)) = v t := by
  rw [← h.2 t ht ht']
  exact d.inversePair.2.2.2.2.2 (h.1 t ht).2

private theorem Path.backward_iterate {d : CompactData c μ} {a b : ℤ} {v : ℤ → ℂ}
    (h : Path d a b v) (t : ℤ) (ht : t ∈ Span a b) (m : ℕ)
    (hm : t + m ∈ Span a b) : (d.g^[m]) (v t) = v (t + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply', Nat.cast_succ, ← add_assoc] at ⊢
    rw [Nat.cast_succ, ← add_assoc] at hm
    have hm' : t + m ∈ Span a b := by
      rw [mem_span] at ht hm ⊢
      omega
    rw [ih hm']
    exact h.2 _ hm' hm

private theorem Path.forward_iterate {d : CompactData c μ} {a b : ℤ} {v : ℤ → ℂ}
    (h : Path d a b v) (t : ℤ) (ht : t ∈ Span a b) (m : ℕ)
    (hm : t - m ∈ Span a b) : ((expMap c)^[m]) (v t) = v (t - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply']
    have hm' : t - (m : ℤ) ∈ Span a b := by
      rw [mem_span] at ht hm ⊢
      omega
    rw [ih hm']
    have he : t - (↑(m + 1) : ℤ) + 1 = t - (↑m : ℤ) := by omega
    simpa only [he] using h.forward _ hm (he.symm ▸ hm')

private theorem Path.eval {d : CompactData c μ} {a b : ℤ} {v : ℤ → ℂ}
    (h : Path d a b v) (t k : ℤ) (ht : t ∈ Span a b) (hk : t + k ∈ Span a b) :
    signedIterate (expMap c) d.g k (v t) = v (t + k) := by
  by_cases hk' : 0 ≤ k
  · have he : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk'
    rw [signedIterate, ite_eq_left hk']
    exact (h.backward_iterate t ht k.toNat (by simpa only [he] using hk)).trans
      (by rw [he])
  · have he : t - ((-k).toNat : ℤ) = t + k := by omega
    rw [signedIterate, ite_eq_right hk']
    exact (h.forward_iterate t ht (-k).toNat (he.symm ▸ hk)).trans (congrArg v he)

private theorem signed_zero (d : CompactData c μ) (w : ℂ) :
    signedIterate (expMap c) d.g 0 w = w := by simp [signedIterate]

private theorem Path.of_orbit {d : CompactData c μ} {s : Rescaling ultra}
    {n : ℕ} {j : ℤ} {z : ℂ} (hz : z ∈ orbitDomain d s n j) :
    Path d 0 j (fun t => phi d s n t z) := by
  refine ⟨hz, ?_⟩
  intro t ht hu
  change d.g (signedIterate (expMap c) d.g t (tau d.x s n z)) =
    signedIterate (expMap c) d.g (t + 1) (tau d.x s n z)
  by_cases hp : 0 ≤ t
  · have he : (t + 1).toNat = t.toNat + 1 := by omega
    rw [signedIterate, ite_eq_left hp, signedIterate, ite_eq_left (by omega : 0 ≤ t + 1), he]
    exact (iterate_succ_apply' ..).symm
  · have hf : expMap c (phi d s n (t + 1) z) = phi d s n t z := by
      change expMap c (signedIterate (expMap c) d.g (t + 1) (tau d.x s n z)) =
        signedIterate (expMap c) d.g t (tau d.x s n z)
      by_cases h0 : t + 1 = 0
      · have ht' : t = -1 := by omega
        rw [h0, signed_zero, ht']
        simp [signedIterate]
      · have he : (-t).toNat = (-(t + 1)).toNat + 1 := by omega
        rw [signedIterate, ite_eq_right (by omega : ¬ 0 ≤ t + 1),
          signedIterate, ite_eq_right hp, he, iterate_succ_apply']
    change d.g (phi d s n t z) = phi d s n (t + 1) z
    rw [← hf]
    exact d.inversePair.2.2.2.2.1 (hz _ hu).1

private theorem Path.at_zero {d : CompactData c μ} {s : Rescaling ultra}
    {n : ℕ} {a b : ℤ} {v : ℤ → ℂ} (h : Path d a b v) {z : ℂ}
    (ha : a ∈ Span a b) (hval : v a = tau d.x s n z) (k : ℤ)
    (hk : a + k ∈ Span a b) :
    phi d s n k z = v (a + k) := by
  simpa only [phi, comp_apply, ← hval] using h.eval a k ha hk

theorem reverse_orbit : Specs.YeChenExp.MAffineTimes.reverse_orbit_type := by
  intro c μ ultra d s n j z hz
  let w := normalizedReturn d s n j z
  have hchart : phi d s n j z = tau d.x s n w := by
    simp only [w, normalizedReturn, comp_apply, tau_tauInv]
  have hp := Path.of_orbit hz
  have hr (k : ℤ) (hk : k ∈ intermediateTimes (-j)) :
      phi d s n k w = phi d s n (j + k) z := by
    have hkt : j + k ∈ Span 0 j := by
      change k ∈ Span 0 (-j) at hk
      rw [mem_span] at hk ⊢
      omega
    simpa only [phi, comp_apply, ← hchart] using hp.eval j k (right_mem_span 0 j) hkt
  refine ⟨fun k hk => ?_, hr⟩
  rw [hr k hk]
  apply hp.1
  change k ∈ Span 0 (-j) at hk
  rw [mem_span] at hk ⊢
  omega

private theorem compose_orbit_aux {d : CompactData c μ} {s : Rescaling ultra}
    {n : ℕ} {j k : ℤ} {z : ℂ} (hz : z ∈ orbitDomain d s n j)
    (hw : normalizedReturn d s n j z ∈ orbitDomain d s n k) :
    ∀ t ∈ intermediateTimes (j + k),
      phi d s n t z ∈ stepDomain d ∧
      (t ∈ intermediateTimes j ∨ t - j ∈ intermediateTimes k) ∧
      (t - j ∈ intermediateTimes k →
        phi d s n t z = phi d s n (t - j) (normalizedReturn d s n j z)) := by
  classical
  let w := normalizedReturn d s n j z
  let v : ℤ → ℂ := fun t => phi d s n t z
  let u : ℤ → ℂ := fun t => phi d s n (t - j) w
  have hv : Path d 0 j v := Path.of_orbit hz
  have hsub (t : ℤ) : t ∈ Span j (j + k) ↔ t - j ∈ Span 0 k := by
    rw [mem_span, mem_span]
    omega
  have hu : Path d j (j + k) u := by
    have h := Path.of_orbit hw
    refine ⟨fun t ht => h.1 _ ((hsub t).mp ht), ?_⟩
    intro t ht ht'
    have he : t + 1 - j = t - j + 1 := by omega
    simpa only [u, he] using h.2 (t - j) ((hsub t).mp ht)
      (he ▸ (hsub (t + 1)).mp ht')
  have hvu : v j = u j := by
    simp only [v, u, sub_self, phi, comp_apply, signed_zero, w, normalizedReturn, tau_tauInv]
  -- On the overlap, both paths can be evaluated from the common mark at time j.
  have hagree (t : ℤ) (hvt : t ∈ Span 0 j) (hut : t ∈ Span j (j + k)) : v t = u t := by
    have he : j + (t - j) = t := by omega
    have hv' := hv.eval j (t - j) (right_mem_span 0 j) (he.symm ▸ hvt)
    have hu' := hu.eval j (t - j) (left_mem_span j (j + k)) (he.symm ▸ hut)
    rw [he, hvu] at hv'
    rwa [he, hv'] at hu'
  let p : ℤ → ℂ := fun t => if t ∈ Span 0 j then v t else u t
  have hpv (t : ℤ) (ht : t ∈ Span 0 j) : p t = v t := ite_eq_left ht
  have hpu (t : ℤ) (ht : t ∈ Span j (j + k)) : p t = u t := by
    by_cases ht' : t ∈ Span 0 j
    · exact (hpv t ht').trans (hagree t ht' ht)
    · exact ite_eq_right ht'
  have hcover (t : ℤ) (ht : t ∈ Span 0 (j + k)) :
      t ∈ Span 0 j ∨ t ∈ Span j (j + k) := by
    rw [mem_span] at ht
    simp only [mem_span]
    omega
  have hp : Path d 0 (j + k) p := by
    constructor
    · intro t ht
      rcases hcover t ht with ht' | ht'
      · rw [hpv t ht']
        exact hv.1 t ht'
      · rw [hpu t ht']
        exact hu.1 t ht'
    · intro t ht ht'
      have hpair : (t ∈ Span 0 j ∧ t + 1 ∈ Span 0 j) ∨
          (t ∈ Span j (j + k) ∧ t + 1 ∈ Span j (j + k)) := by
        rw [mem_span] at ht ht'
        simp only [mem_span]
        omega
      rcases hpair with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · rw [hpv t h₁, hpv (t + 1) h₂]
        exact hv.2 t h₁ h₂
      · rw [hpu t h₁, hpu (t + 1) h₂]
        exact hu.2 t h₁ h₂
  intro t ht
  have hzero : p 0 = tau d.x s n z := by
    rw [hpv 0 (left_mem_span 0 j)]
    exact signed_zero d _
  have hpt : phi d s n t z = p t := by
    simpa only [zero_add] using hp.at_zero (left_mem_span 0 (j+k)) hzero t
      (by simpa only [zero_add] using (show t ∈ Span 0 (j + k) from ht))
  exact ⟨hpt ▸ hp.1 t ht, (hcover t ht).imp id ((hsub t).mp),
    fun ht' => hpt.trans (hpu t ((hsub t).mpr ht'))⟩

theorem compose_orbit : Specs.YeChenExp.MAffineTimes.compose_orbit_type := by
  intro c μ ultra d s n j k z hz hw
  have h := compose_orbit_aux hz hw
  refine ⟨fun t ht => (h t ht).1, ?_⟩
  have hk : j + k - j ∈ intermediateTimes k := by
    rw [add_sub_cancel_left]
    exact right_mem_span 0 k
  simpa only [normalizedReturn, comp_apply, add_sub_cancel_left] using congrArg (tauInv d.x s n)
    ((h (j + k) (right_mem_span 0 (j + k))).2.2 hk)

private theorem phi_differentiableAt (d : CompactData c μ) (s : Rescaling ultra)
    (n : ℕ) (j : ℤ) (z : ℂ) (hz : z ∈ orbitDomain d s n j)
    (t : ℤ) (ht : t ∈ intermediateTimes j) :
    DifferentiableAt ℂ (phi d s n t) z := by
  have hτ : DifferentiableAt ℂ (tau d.x s n) z := by
    exact (differentiableAt_const d.x).add ((differentiableAt_const (s.eta n)).mul differentiableAt_id)
  have ht' : t ∈ Span 0 j := ht
  change DifferentiableAt ℂ (signedIterate (expMap c) d.g t ∘ tau d.x s n) z
  by_cases hp : 0 ≤ t
  · rw [signedIterate, ite_eq_left hp]
    have h (m : ℕ) (hm : m ≤ t.toNat) :
        DifferentiableAt ℂ (d.g^[m] ∘ tau d.x s n) z := by
      induction m with
      | zero => exact hτ
      | succ m ih =>
        rw [iterate_succ', comp_assoc]
        have hm' : (m : ℤ) ∈ Span 0 j := by
          rw [mem_span] at ht' ⊢
          omega
        have hφ : (d.g^[m]) (tau d.x s n z) = phi d s n (m : ℤ) z := by
          simp [phi, signedIterate]
        exact (d.inversePair.2.1.2 _ (by simpa only [comp_apply, ← hφ] using (hz _ hm').2)).comp z (ih (by omega))
    exact h t.toNat le_rfl
  · rw [signedIterate, ite_eq_right hp]
    exact (((differentiable_const (c := c)).mul Complex.differentiable_exp).iterate _).differentiableAt.comp z hτ

private theorem stepDomain_open (d : CompactData c μ) : IsOpen (stepDomain d) :=
  d.inversePair.1.1.inter d.inversePair.2.1.1

private theorem orbitDomain_open (d : CompactData c μ) (s : Rescaling ultra)
    (n : ℕ) (j : ℤ) : IsOpen (orbitDomain d s n j) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hf : (intermediateTimes j).Finite := finite_Icc _ _
  apply hf.eventually_all.mpr
  intro t ht
  exact (phi_differentiableAt d s n j z hz t ht).continuousAt.eventually_mem
    ((stepDomain_open d).mem_nhds (hz t ht))

private theorem normalized_holomorphic (d : CompactData c μ) (s : Rescaling ultra)
    (n : ℕ) (j : ℤ) :
    D12Complex.HolomorphicOn (orbitDomain d s n j) (normalizedReturn d s n j) := by
  refine ⟨orbitDomain_open d s n j, fun z hz => ?_⟩
  have h : Differentiable ℂ (tauInv d.x s n) := by
    exact (differentiable_id.sub_const _).div_const _
  exact h.differentiableAt.comp z (phi_differentiableAt d s n j z hz j (right_mem_span _ _))

private theorem affine_holomorphic (a b : ℂ) :
    D12Complex.HolomorphicOn univ (fun z : ℂ => a * z + b) :=
  ⟨isOpen_univ, fun _ _ => ((differentiableAt_const a).mul differentiableAt_id).add_const _⟩

private theorem affine_deriv (a b z : ℂ) :
    deriv (fun w : ℂ => a * w + b) z = a := by
  simp

private theorem holomorphicConverges {d : CompactData c μ} {s : Rescaling ultra}
    {j : ℕ → ℤ} {a b : ℂ} (h : NormalizedConverges d s j (fun z => a * z + b)) :
    HolomorphicConvergesOn (freeFilter ultra) (fun n => orbitDomain d s n (j n)) univ
      (fun n => normalizedReturn d s n (j n)) (fun z => a * z + b) :=
  ⟨affine_holomorphic a b, Eventually.of_forall fun n => normalized_holomorphic d s n (j n), h⟩

private theorem near_zero (d : CompactData c μ) (s : Rescaling ultra) :
    IntermediateNear d s (fun _ => 0) := by
  intro R hR ε hε
  have he := (tendsto_order.mp s.tendsto_norm).2 _ (div_pos hε hR)
  filter_upwards [he] with n hn k hk z hz
  have hk' : k = 0 := by
    change k ∈ Span 0 0 at hk
    rw [mem_span] at hk
    omega
  rw [hk']
  change infDist (tau d.x s n z) d.K < ε
  refine (infDist_le_dist_of_mem d.x_mem_K).trans_lt ?_
  rw [dist_eq_norm]
  change ‖d.x + s.eta n * z - d.x‖ < ε
  rw [add_sub_cancel_left, norm_mul]
  have hzr : ‖z‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hz
  calc
    ‖s.eta n‖ * ‖z‖ ≤ ‖s.eta n‖ * R := mul_le_mul_of_nonneg_left hzr (norm_nonneg _)
    _ < ε := (lt_div_iff₀ hR).mp hn

private theorem near_domain {d : CompactData c μ} {s : Rescaling ultra}
    {j : ℕ → ℤ} (h : IntermediateNear d s j) (R : ℝ) (hR : 0 < R) :
    ∀ᶠ n in freeFilter ultra, closedBall 0 R ⊆ orbitDomain d s n (j n) := by
  obtain ⟨ε, hε, hsub⟩ := d.isCompact_K.exists_thickening_subset_open
    (stepDomain_open d) (MCompactSetup.CompactData.subset_stepDomain d)
  exact (h R hR ε hε).mono fun n hn z hz t ht =>
    hsub ((mem_thickening_iff_infDist_lt ⟨d.x, d.x_mem_K⟩).mpr (hn t ht z hz))

@[simp] private theorem normalized_zero (d : CompactData c μ) (s : Rescaling ultra)
    (n : ℕ) (z : ℂ) : normalizedReturn d s n 0 z = z := by
  simp only [normalizedReturn, phi, comp_apply, signed_zero, tauInv_tau]

theorem affine_zero : Specs.YeChenExp.MAffineTimes.affine_zero_type := by
  intro c μ ultra d s
  refine ⟨one_ne_zero, near_zero d s, (normalizedConverges_iff_closedBall ..).mpr ?_⟩
  intro R hR
  refine ⟨near_domain (near_zero d s) R hR, tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  exact Eventually.of_forall fun n z _ => by simpa using hε

private theorem eventually_image_ball {d : CompactData c μ} {s : Rescaling ultra}
    {j : ℕ → ℤ} {a b : ℂ} (h : NormalizedConverges d s j (fun z => a * z + b))
    (R : ℝ) (hR : 0 < R) :
    ∃ S : ℝ, 0 < S ∧
      ∀ᶠ n in freeFilter ultra, MapsTo (normalizedReturn d s n (j n))
        (closedBall 0 R) (closedBall 0 S) := by
  let S := ‖a‖ * R + ‖b‖ + 1
  refine ⟨S, by dsimp [S]; positivity, ?_⟩
  have hlim := ((normalizedConverges_iff_closedBall ..).mp h R hR).2
  filter_upwards [tendstoUniformlyOn_iff.mp hlim 1 zero_lt_one] with n hn z hz
  have herr := hn z hz
  rw [dist_comm, dist_eq_norm] at herr
  rw [mem_closedBall, dist_zero_right] at hz ⊢
  calc
    ‖normalizedReturn d s n (j n) z‖ ≤
        ‖normalizedReturn d s n (j n) z - (a * z + b)‖ + ‖a * z + b‖ := norm_le_norm_sub_add _ _
    _ ≤ S := by
      have hb := (norm_add_le (a * z) b).trans
        (by rw [norm_mul]; gcongr : ‖a * z‖ + ‖b‖ ≤ ‖a‖ * R + ‖b‖)
      dsimp [S]
      linarith

theorem affine_add : Specs.YeChenExp.MAffineTimes.affine_add_type := by
  intro c μ ultra d s j k a b A B hj hk
  have hjlim := (normalizedConverges_iff_closedBall ..).mp hj.2.2
  have hklim := (normalizedConverges_iff_closedBall ..).mp hk.2.2
  refine ⟨mul_ne_zero hk.1 hj.1, ?_, (normalizedConverges_iff_closedBall ..).mpr ?_⟩
  · intro R hR ε hε
    obtain ⟨S, hS, hmap⟩ := eventually_image_ball hj.2.2 R hR
    filter_upwards [hmap, (hjlim R hR).1, (hklim S hS).1, hj.2.1 R hR ε hε,
      hk.2.1 S hS ε hε] with n hm hd hd' hn hn' t ht z hz
    obtain ⟨_, ht', heq⟩ := compose_orbit_aux (hd hz) (hd' (hm hz)) t ht
    rcases ht' with ht' | ht'
    · exact hn t ht' z hz
    · rw [heq ht']
      exact hn' (t - j n) ht' _ (hm hz)
  · intro R hR
    obtain ⟨S, hS, hmap⟩ := eventually_image_ball hj.2.2 R hR
    have hc := hmap.and ((hjlim R hR).1.and (hklim S hS).1)
    have hcomp : ∀ᶠ n in freeFilter ultra, ∀ z ∈ closedBall (0 : ℂ) R,
        z ∈ orbitDomain d s n (j n + k n) ∧ normalizedReturn d s n (j n + k n) z =
          normalizedReturn d s n (k n) (normalizedReturn d s n (j n) z) :=
      hc.mono fun n ⟨hm, hd, hd'⟩ z hz =>
        compose_orbit d s n (j n) (k n) z (hd hz) (hd' (hm hz))
    refine ⟨hcomp.mono fun n hn z hz => (hn z hz).1, tendstoUniformlyOn_iff.mpr ?_⟩
    intro ε hε
    let δ := (ε / 2) / (‖A‖ + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    filter_upwards [hmap, hcomp, tendstoUniformlyOn_iff.mp (hjlim R hR).2 δ hδ,
      tendstoUniformlyOn_iff.mp (hklim S hS).2 (ε / 2) (by positivity)] with n hm hc' hj' hk' z hz
    let w := normalizedReturn d s n (j n) z
    change dist ((A * a) * z + (A * b + B)) (normalizedReturn d s n (j n + k n) z) < ε
    rw [(hc' z hz).2]
    have he : ((A * a) * z + (A * b + B)) = A * (a * z + b) + B := by ring
    rw [he]
    refine (dist_triangle _ (A * w + B) _).trans_lt ?_
    have hh : dist (A * (a * z + b) + B) (A * w + B) ≤ ε / 2 := by
      rw [dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul]
      have herr : ‖a * z + b - w‖ < δ := by simpa only [dist_eq_norm] using hj' z hz
      refine (mul_le_mul_of_nonneg_left herr.le (norm_nonneg A)).trans ?_
      calc
        ‖A‖ * δ ≤ (‖A‖ + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
        _ = ε / 2 := mul_div_cancel₀ _ (by positivity : ‖A‖ + 1 ≠ 0)
    have hsecond := hk' w (hm hz)
    linarith

private theorem affine_surjective {a b : ℂ} (ha : a ≠ 0) :
    Surjective (fun z : ℂ => a * z + b) := by
  intro z
  refine ⟨a⁻¹ * (z - b), ?_⟩
  dsimp
  rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, sub_add_cancel]

private theorem affine_injective {a b : ℂ} (ha : a ≠ 0) :
    Injective (fun z : ℂ => a * z + b) := by
  intro z w h
  exact mul_left_cancel₀ ha (add_right_cancel h)

theorem affine_neg : Specs.YeChenExp.MAffineTimes.affine_neg_type := by
  intro c μ ultra d s j a b hj
  have : (freeFilter ultra).NeBot := ultra.1.neBot
  let F := fun z : ℂ => a * z + b
  let A := fun w : ℂ => a⁻¹ * w + -(a⁻¹ * b)
  have hsurj : F '' univ = univ := image_univ_of_surjective (affine_surjective hj.1)
  obtain ⟨V, g, G, hV, _, hg, hG, hconv, _⟩ :=
    YeChenExp.inverseOnCompacta (freeFilter ultra) (fun n => orbitDomain d s n (j n))
      univ (fun n => normalizedReturn d s n (j n)) F (holomorphicConverges hj.2.2)
      (affine_injective hj.1).injOn
  have hgA : g = A := by
    funext w
    apply affine_injective (b := b) hj.1
    change F (g w) = F (A w)
    have hw : w ∈ F '' univ := hsurj.symm ▸ mem_univ w
    rw [hg.2.2.2.2.2 hw]
    dsimp [F, A]
    rw [← sub_eq_add_neg, ← mul_sub, ← mul_assoc, mul_inv_cancel₀ hj.1, one_mul, sub_add_cancel]
  -- A compact target disk has inverse images in a bounded source disk.
  have hball (R : ℝ) (hR : 0 < R) :
      ∃ S : ℝ, 0 < S ∧
        ∀ᶠ n in freeFilter ultra, ∀ w ∈ closedBall (0 : ℂ) R,
          G n w ∈ closedBall (0 : ℂ) S ∧ G n w ∈ orbitDomain d s n (j n) ∧
          normalizedReturn d s n (j n) (G n w) = w := by
    let S := ‖a⁻¹‖ * R + ‖-(a⁻¹ * b)‖ + 1
    refine ⟨S, by dsimp [S]; positivity, ?_⟩
    obtain ⟨hdom, hlim⟩ := hconv.2.2 (isCompact_closedBall (0 : ℂ) R)
      (by rw [hsurj]; exact subset_univ _)
    rw [hgA] at hlim
    filter_upwards [hG, hdom, tendstoUniformlyOn_iff.mp hlim 1 zero_lt_one] with n hn hd hl w hw
    have hw' := hd hw
    refine ⟨?_, (hV n (hn.2.2.2.1 hw')).1, hn.2.2.2.2.2 hw'⟩
    have herr := hl w hw
    rw [dist_comm, dist_eq_norm] at herr
    rw [mem_closedBall, dist_zero_right] at hw ⊢
    calc
      ‖G n w‖ ≤ ‖G n w - A w‖ + ‖A w‖ := norm_le_norm_sub_add _ _
      _ ≤ S := by
        have hb : ‖A w‖ ≤ ‖a⁻¹‖ * R + ‖-(a⁻¹ * b)‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul]; gcongr)
        dsimp [S]
        linarith
  have hrev (n : ℕ) (w z : ℂ) (hz : z ∈ orbitDomain d s n (j n))
      (hw : normalizedReturn d s n (j n) z = w) :
      w ∈ orbitDomain d s n (-j n) ∧
        (∀ t ∈ intermediateTimes (-j n), phi d s n t w = phi d s n (j n + t) z) ∧
        normalizedReturn d s n (-j n) w = z := by
    have hr := reverse_orbit d s n (j n) z hz
    change _ ∈ orbitDomain d s n (-j n) ∧ _ at hr
    rw [hw] at hr
    refine ⟨hr.1, hr.2, ?_⟩
    have he := hr.2 (-j n) (right_mem_span _ _)
    rw [normalizedReturn, comp_apply, he, add_neg_cancel, phi, comp_apply, signed_zero]
    exact tauInv_tau d.x s n z
  refine ⟨inv_ne_zero hj.1, ?_, (normalizedConverges_iff_closedBall ..).mpr ?_⟩
  · intro R hR ε hε
    obtain ⟨S, hS, hs⟩ := hball R hR
    filter_upwards [hs, hj.2.1 S hS ε hε] with n hn hn' t ht w hw
    obtain ⟨hb, ho, hf⟩ := hn w hw
    rw [(hrev n w (G n w) ho hf).2.1 t ht]
    have h := ht
    change t ∈ Span 0 (-j n) at h
    apply hn' (j n + t) _ (G n w) hb
    change j n + t ∈ Span 0 (j n)
    rw [mem_span] at h ⊢
    omega
  · intro R hR
    obtain ⟨S, _, hs⟩ := hball R hR
    have hrg := hs.mono fun n hn (w : ℂ) hw => hrev n w (G n w) (hn w hw).2.1 (hn w hw).2.2
    have hlim := (hconv.2.2 (isCompact_closedBall (0 : ℂ) R)
      (by rw [hsurj]; exact subset_univ _)).2
    rw [hgA] at hlim
    exact ⟨hrg.mono fun n hn w hw => (hn w hw).1,
      hlim.congr (hrg.mono fun n hn w hw => (hn w hw).2.2.symm)⟩

private theorem normalized_limit_unique {d : CompactData c μ} {s : Rescaling ultra}
    {j : ℕ → ℤ} {H I : ℂ → ℂ} (hH : NormalizedConverges d s j H)
    (hI : NormalizedConverges d s j I) : H = I := by
  let : (freeFilter ultra).NeBot := ultra.1.neBot
  funext z
  exact tendsto_nhds_unique
    ((hH (isCompact_singleton (x := z)) (subset_univ _)).2.tendsto_at (mem_singleton z))
    ((hI (isCompact_singleton (x := z)) (subset_univ _)).2.tendsto_at (mem_singleton z))

private theorem signed_maps_K (d : CompactData c μ) (j : ℤ) :
    MapsTo (signedIterate (expMap c) d.g j) d.K d.K := by
  by_cases hj : 0 ≤ j
  · rw [signedIterate, ite_eq_left hj]
    exact (show MapsTo d.g d.K d.K from
      fun x hx => MCompactSetup.CompactData.inverse_image_K d ▸ mem_image_of_mem d.g hx).iterate _
  · rw [signedIterate, ite_eq_right hj]
    exact (show MapsTo (expMap c) d.K d.K from
      fun x hx => d.image_K ▸ mem_image_of_mem (expMap c) hx).iterate _

private theorem signed_fixed_periodic (d : CompactData c μ) (j : ℤ) (hj : j ≠ 0)
    (z : ℂ) (hz : z ∈ d.K) (hfix : signedIterate (expMap c) d.g j z = z) : False := by
  by_cases hp : 0 ≤ j
  · let v : ℤ → ℂ := fun t => signedIterate (expMap c) d.g t z
    have hp' : Path d 0 j v := by
      -- Build the segment directly from its values in K.
      refine ⟨fun t _ => MCompactSetup.CompactData.subset_stepDomain d (signed_maps_K d t hz), ?_⟩
      intro t ht ht'
      rw [mem_span] at ht ht'
      change d.g (signedIterate (expMap c) d.g t z) =
        signedIterate (expMap c) d.g (t + 1) z
      have he : (t + 1).toNat = t.toNat + 1 := by omega
      rw [signedIterate, ite_eq_left (by omega : 0 ≤ t), signedIterate,
        ite_eq_left (by omega : 0 ≤ t + 1), he, iterate_succ_apply']
    have h := hp'.forward_iterate j (right_mem_span _ _) j.toNat
      (by rw [Int.toNat_of_nonneg hp, sub_self]; exact left_mem_span _ _)
    have hzero : v (j - (j.toNat : ℤ)) = z := by
      rw [Int.toNat_of_nonneg hp, sub_self]
      exact signed_zero d _
    exact d.no_periodic j.toNat z hz
      ⟨by omega, by simpa only [v, hfix, hzero] using h⟩
  · rw [signedIterate, ite_eq_right hp] at hfix
    exact d.no_periodic (-j).toNat z hz ⟨by omega, hfix⟩

theorem no_contracting_limit : Specs.YeChenExp.MAffineTimes.no_contracting_limit_type := by
  intro c μ ultra d s j a b hj hconv
  by_contra hn
  have ha : ‖a‖ < 1 := lt_of_not_ge hn
  let : (freeFilter ultra).NeBot := ultra.1.neBot
  let R : ℝ := (‖b‖ + 2) / (1 - ‖a‖)
  have hR : 0 < R := div_pos (by positivity) (sub_pos.mpr ha)
  let D := closedBall (0 : ℂ) R
  let F := fun n => normalizedReturn d s n (j n)
  obtain ⟨hdom, hlim⟩ := (normalizedConverges_iff_closedBall ..).mp hconv R hR
  let q : ℝ≥0 := ⟨(1 + ‖a‖) / 2, by positivity⟩
  have hq : (q : ℝ) < 1 := by
    change (1 + ‖a‖) / 2 < 1
    linarith
  have hd := iteratedDeriv_compactConvergesOn (freeFilter ultra)
    (fun n => orbitDomain d s n (j n)) univ F (fun z => a * z + b)
    (holomorphicConverges hconv) 1 (isCompact_closedBall (0 : ℂ) R) (subset_univ _)
  have hclose : ∀ᶠ n in freeFilter ultra, ∀ z ∈ D, ‖deriv (F n) z - a‖ < (1 - ‖a‖) / 2 := by
    simpa only [D, iteratedDeriv_one, affine_deriv, dist_eq_norm, norm_sub_rev] using
      tendstoUniformlyOn_iff.mp hd.2 ((1 - ‖a‖) / 2) (by linarith)
  obtain ⟨n, hjn, hdn, hln, hcn⟩ := (hj.and (hdom.and
    ((tendstoUniformlyOn_iff.mp hlim 1 zero_lt_one).and hclose))).exists
  have hmap : MapsTo (F n) D D := by
    intro z hz
    have he := hln z hz
    rw [dist_comm, dist_eq_norm] at he
    simp only [D, mem_closedBall, dist_zero_right] at hz ⊢
    have hR' : R * (1 - ‖a‖) = ‖b‖ + 2 := div_mul_cancel₀ _ (by linarith)
    have hb : ‖a * z + b‖ ≤ ‖a‖ * R + ‖b‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul]; gcongr)
    have hadd := norm_le_norm_sub_add (F n z) (a * z + b)
    linarith
  have hlip : LipschitzOnWith q (F n) D := by
    refine (convex_closedBall (0 : ℂ) R).lipschitzOnWith_of_nnnorm_deriv_le
      (fun z hz => (normalized_holomorphic d s n (j n)).2 z (hdn hz)) ?_
    intro z hz
    change ‖deriv (F n) z‖ ≤ (1 + ‖a‖) / 2
    have h := hcn z hz
    have hnorm := norm_le_norm_sub_add (deriv (F n) z) a
    linarith
  have hctr : ContractingWith q (hmap.restrict (F n) D D) :=
    ⟨by exact_mod_cast hq, fun u v => hlip u.property v.property⟩
  obtain ⟨w, hw, hfix, hto, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hmap hctr
    (mem_closedBall_self hR.le : (0 : ℂ) ∈ D) (edist_ne_top _ _)
  let T := tau d.x s n
  have hτ : Continuous T := by fun_prop [T, tau]
  have hcomm (z : ℂ) : T (F n z) = signedIterate (expMap c) d.g (j n) (T z) := by
    simp only [F, T, normalizedReturn, comp_apply, tau_tauInv, phi]
  have hK (m : ℕ) : T (((F n)^[m]) 0) ∈ d.K := by
    induction m with
    | zero => simpa [T, tau] using d.x_mem_K
    | succ m ih =>
      rw [iterate_succ_apply', hcomm]
      exact signed_maps_K d _ ih
  have hwK : T w ∈ d.K :=
    d.isCompact_K.isClosed.mem_of_tendsto ((hτ.tendsto w).comp hto) (Eventually.of_forall hK)
  apply signed_fixed_periodic d (j n) hjn (T w) hwK
  rw [← hcomm, show F n w = w from hfix]

theorem affine_translation : Specs.YeChenExp.MAffineTimes.affine_translation_type := by
  intro c μ ultra d s j b hj hb k A B hk
  have h₁ := affine_add d s j k 1 b A B hj hk
  have hswap := affine_add d s k j A B 1 b hk hj
  have ht : (fun n => k n + j n) =ᶠ[freeFilter ultra] (fun n => j n + k n) :=
    Eventually.of_forall fun _ => add_comm _ _
  have h₂ := MCompactSetup.HasAffineLimit.congr_time hswap ht
  have he := congrFun (normalized_limit_unique h₁.2.2 h₂.2.2) (0 : ℂ)
  simp only [mul_zero, zero_add, one_mul] at he
  have hprod : (A - 1) * b = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero]
    exact add_right_cancel (he.trans (add_comm B b))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hb)

theorem affine_time_group : Specs.YeChenExp.MAffineTimes.affine_time_group_type := by
  intro c μ ultra d s
  let G : AddSubgroup (Time (freeFilter ultra) ℤ) :=
    { carrier := affineTimes d s
      zero_mem' := ⟨fun _ => 0, ⟨1, 0, affine_zero d s⟩, rfl⟩
      add_mem' := by
        rintro _ _ ⟨j, ⟨a, b, hj⟩, rfl⟩ ⟨k, ⟨A, B, hk⟩, rfl⟩
        exact ⟨fun n => j n + k n, ⟨_, _, affine_add d s j k a b A B hj hk⟩, rfl⟩
      neg_mem' := by
        rintro _ ⟨j, ⟨a, b, hj⟩, rfl⟩
        exact ⟨fun n => -j n, ⟨_, _, affine_neg d s j a b hj⟩, rfl⟩ }
  refine ⟨G, rfl, ?_⟩
  have hrep (t : G) : ∃ (j : ℕ → ℤ) (a b : ℂ),
      Germ.ofFun j = t.val ∧ HasAffineLimit d s j a b := by
    obtain ⟨j, ⟨a, b, hj⟩, ht⟩ := t.property
    exact ⟨j, a, b, ht, hj⟩
  choose j a b htime hlim using hrep
  let P (t : G) : Equiv.Perm ℂ := Equiv.ofBijective (fun z => a t * z + b t)
    ⟨affine_injective (hlim t).1, affine_surjective (hlim t).1⟩
  have hP (t : G) (k : ℕ → ℤ) (A B : ℂ) (hk : HasAffineLimit d s k A B)
      (he : Germ.ofFun k = t.val) (z : ℂ) : P t z = A * z + B := by
    have htime' : j t =ᶠ[freeFilter ultra] k := Quotient.exact ((htime t).trans he.symm)
    exact congrFun (normalized_limit_unique
      (MCompactSetup.HasAffineLimit.congr_time (hlim t) htime').2.2 hk.2.2) z
  refine ⟨{ toFun := fun t => P t.toAdd
            map_one' := ?_
            map_mul' := ?_ }, ?_⟩
  · ext z
    change P (0 : G) z = z
    simpa using hP (0 : G) (fun _ => 0) 1 0 (affine_zero d s) rfl z
  · intro u v
    ext z
    let U := u.toAdd
    let V := v.toAdd
    change P (U + V) z = P U (P V z)
    have hsum : Germ.ofFun (fun n => j V n + j U n) = (U + V).val := by
      change Germ.ofFun (j V) + Germ.ofFun (j U) = U.val + V.val
      rw [htime, htime, add_comm]
    rw [hP (U + V) _ _ _ (affine_add d s (j V) (j U) (a V) (b V) (a U) (b U)
      (hlim V) (hlim U)) hsum z]
    change (a U * a V) * z + (a U * b V + b U) = a U * (a V * z + b V) + b U
    ring
  · intro k A B hk he z
    exact hP ⟨Germ.ofFun k, he⟩ k A B hk rfl z


open private component_nonconstant pullback_eqOn_of_eqOn from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws
open Specs.YeChenExp.Field (pullback IsLebesguePoint)

private theorem tau_deriv (x : ℂ) (s : Rescaling ultra) (n : ℕ) (z : ℂ) :
    deriv (tau x s n) z = s.eta n := by
  unfold tau
  simpa only [id_eq, mul_one] using (((hasDerivAt_id z).const_mul (s.eta n)).const_add x).deriv

private theorem tau_holomorphic (x : ℂ) (s : Rescaling ultra) (n : ℕ) :
    D12Complex.HolomorphicOn univ (tau x s n) :=
  ⟨isOpen_univ, fun z _ => (((hasDerivAt_id z).const_mul (s.eta n)).const_add x).differentiableAt⟩

private theorem tau_nonconstant (x : ℂ) (s : Rescaling ultra) (n : ℕ) :
    ∀ z ∈ (univ : Set ℂ), ∃ w ∈ connectedComponentIn univ z, tau x s n w ≠ tau x s n z :=
  component_nonconstant isOpen_univ fun z _ => tau_deriv x s n z ▸ s.eta_ne_zero n

private theorem ae_norm_le (d : CompactData c μ) : ∀ᵐ z ∂planeArea, ‖μ z‖ ≤ 1 := by
  obtain ⟨_, E, _, _, _, hE⟩ := d.standing.2.2.2.1
  filter_upwards [hE] with z hz
  change ‖μ z‖ = E.indicator (fun _ => (1 : ℝ)) z at hz
  by_cases he : z ∈ E <;> simp [hz, he]

theorem rescaled_field : Specs.YeChenExp.MAffineTimes.rescaled_field_type := by
  intro c μ ultra d s
  have : (freeFilter ultra).NeBot := ultra.1.neBot
  -- The blowup theorem uses a representative bounded everywhere.
  let ν := fun z => if ‖μ z‖ ≤ 1 then μ z else 0
  have hν : ν =ᵐ[planeArea] μ := (ae_norm_le d).mono fun z hz => ite_eq_left hz
  have hb (z : ℂ) : ‖ν z‖ ≤ 1 := by
    dsimp [ν]
    split <;> simp_all
  have hx : ν d.x = μ d.x := ite_eq_left (by rw [d.norm_coefficient])
  have hLeb : IsLebesguePoint ν d.x := by
    obtain ⟨⟨r, hr, hri⟩, hL⟩ := d.lebesgue_point
    refine ⟨⟨r, hr, hri.congr (ae_restrict_of_ae hν.symm)⟩, ?_⟩
    have he : Specs.YeChenExp.Field.meanNormError ν d.x = Specs.YeChenExp.Field.meanNormError μ d.x := by
      funext r
      unfold Specs.YeChenExp.Field.meanNormError
      rw [hx]
      congr 1
      apply integral_congr_ae
      exact (ae_restrict_of_ae hν).mono fun _ hz => congrArg (fun w : ℂ => ‖w - μ d.x‖) hz
    rwa [he]
  have hμm : AEMeasurable μ planeArea := d.standing.2.2.2.1.1
  have hη : Tendsto s.eta (freeFilter ultra) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr s.tendsto_norm
  have hn : ∀ n, (fun _ : ℕ => d.x) n ∈ ({d.x} : Set ℂ) := fun _ => rfl
  obtain ⟨e, ω, he, hω, hphase, hlim⟩ := affine_blowup ultra ν {d.x}
    (hμm.congr hν.symm) hb (uniformDifferentiationOn_singleton ν d.x hLeb (hx ▸ d.norm_coefficient))
    (fun _ => d.x) s.eta s.eta_ne_zero hη
    ⟨1, zero_lt_one, Eventually.of_forall fun n => by
      simp [infDist_zero_of_mem (hn n), norm_nonneg]⟩
  have heq (n : ℕ) : e n = d.x := (he n).1
  let q := (μ d.x)⁻¹ * ω
  have hμ0 : μ d.x ≠ 0 := by
    intro h
    simpa [h] using d.norm_coefficient
  have hμq : μ d.x * q = ω := by
    dsimp [q]
    rw [← mul_assoc, mul_inv_cancel₀ hμ0, one_mul]
  refine ⟨q, by simp [q, d.norm_coefficient, hω], ?_, ?_⟩
  · have hc := (tendsto_const_nhds (x := (μ d.x)⁻¹)).mul hphase
    apply hc.congr
    intro n
    rw [heq, hx, ← mul_assoc, inv_mul_cancel₀ hμ0, one_mul]
  · rw [hμq]
    intro K hK _
    have hae (n : ℕ) : pullback (tau d.x s n) ν =ᵐ[planeArea.restrict K]
        pullback (tau d.x s n) μ := by
      apply ae_restrict_of_ae_restrict_of_subset (subset_univ _)
      exact pullback_congr_ae univ univ (tau d.x s n) ν μ
        (tau_holomorphic d.x s n) (tau_nonconstant d.x s n)
        MeasurableSet.univ.nullMeasurableSet (mapsTo_univ _ _) (ae_restrict_of_ae hν)
    obtain ⟨hi, hνi, hνlim⟩ := hlim hK (subset_univ _)
    refine ⟨hi, hνi.mono fun n hn => ⟨hn.1, hn.2.congr (hae n)⟩, ?_⟩
    apply hνlim.congr
    intro n
    exact integral_congr_ae ((hae n).mono fun z hz => congrArg (fun a : ℂ => ‖a - ω‖) hz)

private theorem exp_holo (c : ℂ) : D12Complex.HolomorphicOn univ (expMap c) :=
  ⟨isOpen_univ, fun z _ => ((Complex.hasDerivAt_exp z).const_mul c).differentiableAt⟩

private theorem exp_iterate_holo (c : ℂ) (m : ℕ) :
    D12Complex.HolomorphicOn univ ((expMap c)^[m]) :=
  ⟨isOpen_univ, fun _ _ =>
    (Differentiable.iterate (f := expMap c) (fun z => (exp_holo c).2 z (mem_univ z)) m).differentiableAt⟩

private theorem exp_iterate_invariant (d : CompactData c μ) (m : ℕ) :
    pullback ((expMap c)^[m]) μ =ᵐ[planeArea.restrict univ] μ :=
  invariant_pullback_iterate univ (expMap c) μ (exp_holo c)
    (component_nonconstant isOpen_univ fun z _ => by
      change deriv (fun y => c * Complex.exp y) z ≠ 0
      rw [((Complex.hasDerivAt_exp z).const_mul c).deriv]
      exact mul_ne_zero d.standing.1 (Complex.exp_ne_zero _))
    (mapsTo_univ _ _) (ae_restrict_of_ae d.standing.2.2.2.2) m

private theorem normalized_invariant (d : CompactData c μ) (s : Rescaling ultra)
    (n : ℕ) (j : ℤ) :
    pullback (normalizedReturn d s n j) (pullback (tau d.x s n) μ)
      =ᵐ[planeArea.restrict (orbitDomain d s n j)] pullback (tau d.x s n) μ := by
  let O := orbitDomain d s n j
  let T := tau d.x s n
  let F := normalizedReturn d s n j
  let P := phi d s n j
  have hO : IsOpen O := orbitDomain_open d s n j
  have hP : D12Complex.HolomorphicOn O P :=
    ⟨hO, fun z hz => phi_differentiableAt d s n j z hz j (right_mem_span _ _)⟩
  have hT : D12Complex.HolomorphicOn univ T := tau_holomorphic d.x s n
  have hTF : T ∘ F = P := by
    funext z
    simp only [T, F, P, normalizedReturn, comp_apply, tau_tauInv]
  have h1 := pullback_comp O univ F T μ (normalized_holomorphic d s n j) hT (mapsTo_univ _ _)
  rw [hTF] at h1
  have he : pullback P μ =ᵐ[planeArea.restrict O] pullback F (pullback T μ) :=
    (ae_restrict_mem hO.measurableSet).mono fun z hz => h1 hz
  refine he.symm.trans ?_
  by_cases hj : 0 ≤ j
  · let E := (expMap c)^[j.toNat]
    have hE := exp_iterate_holo c j.toNat
    have hleft : EqOn (E ∘ P) T O := by
      intro z hz
      have hrev := reverse_orbit d s n j z hz
      have hh := hrev.2 (-j) (right_mem_span _ _)
      by_cases h0 : j = 0
      · subst j
        simp [E, P, phi, signedIterate, T]
      · have hj' : ¬ 0 ≤ -j := by omega
        simp only [add_neg_cancel, phi, comp_apply, signedIterate, ite_eq_right hj',
          neg_neg, normalizedReturn, tau_tauInv] at hh
        exact hh
    have hPnc := component_nonconstant hO (f := P) (fun z hz => by
      have hd : deriv (E ∘ P) z = deriv T z :=
        (show E ∘ P =ᶠ[𝓝 z] T from
          (show ∀ᶠ v in 𝓝 z, v ∈ O from hO.mem_nhds hz).mono fun _ hv => hleft hv).deriv_eq
      rw [deriv_comp z (hE.2 _ (mem_univ _)) (hP.2 z hz)] at hd
      intro hzero
      change deriv E (P z) * deriv P z = deriv (tau d.x s n) z at hd
      rw [hzero, mul_zero, tau_deriv] at hd
      exact s.eta_ne_zero n hd.symm)
    have h2 := pullback_congr_ae O univ P (pullback E μ) μ hP hPnc
      MeasurableSet.univ.nullMeasurableSet (mapsTo_univ _ _) (exp_iterate_invariant d j.toNat)
    have h3 := pullback_comp O univ P E μ hP hE (mapsTo_univ _ _)
    filter_upwards [h2, ae_restrict_mem hO.measurableSet] with z hz hzO
    exact hz.symm.trans ((h3 hzO).symm.trans (pullback_eqOn_of_eqOn hO hleft hzO))
  · let E := (expMap c)^[(-j).toNat]
    have hE := exp_iterate_holo c (-j).toNat
    have hPE : P = E ∘ T := by funext z; simp [P, E, T, phi, signedIterate, hj]
    have h2 := pullback_congr_ae univ univ T (pullback E μ) μ hT
      (tau_nonconstant d.x s n) MeasurableSet.univ.nullMeasurableSet (mapsTo_univ _ _)
      (exp_iterate_invariant d (-j).toNat)
    have h3 := pullback_comp univ univ T E μ hT hE (mapsTo_univ _ _)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (subset_univ O) h2] with z hz
    exact (hPE ▸ h3 (mem_univ z)).trans hz

theorem affine_slope_real : Specs.YeChenExp.MAffineTimes.affine_slope_real_type := by
  intro c μ ultra d s j a b h
  have : (freeFilter ultra).NeBot := ultra.1.neBot
  obtain ⟨q, hq, _, hL⟩ := rescaled_field d s
  let ω := μ d.x * q
  let O := fun n => orbitDomain d s n (j n)
  let F := fun n => normalizedReturn d s n (j n)
  let A := fun z : ℂ => a * z + b
  let ν := fun n => pullback (tau d.x s n) μ
  have hcont := pullback_locallyL1_of_conformal (freeFilter ultra) O (fun _ => univ) univ univ
    F A ν (fun _ => ω) (holomorphicConverges h.2.2) (by simp [A, affine_deriv, h.1])
    isOpen_univ (mapsTo_univ _ _) hL
  have hinv := ae_invariance_of_locallyL1 (freeFilter ultra) O (fun _ => univ) univ univ
    F A ν (fun _ => ω) isOpen_univ Subset.rfl hL hcont
    (Eventually.of_forall fun n => by simpa only [inter_univ] using normalized_invariant d s n (j n))
  have he : ω * (starRingEnd ℂ a / a) = ω := by
    rw [Measure.restrict_univ] at hinv
    obtain ⟨z, hz⟩ := hinv.exists
    simpa only [Specs.YeChenExp.Field.pullback, A, affine_deriv] using hz
  have hω : ω ≠ 0 := by
    apply norm_pos_iff.mp
    simp [ω, d.norm_coefficient, hq]
  have hs : starRingEnd ℂ a = a :=
    (div_eq_one_iff_eq h.1).mp (mul_left_cancel₀ hω (he.trans (mul_one ω).symm))
  have him := congrArg Complex.im hs
  simp at him
  linarith
theorem affine_slope_sign :
    Specs.YeChenExp.MAffineTimes.affine_slope_sign_type := by
  intro c μ ultra d s j a b h
  rcases ultra.1.em (fun n => j n = 0) with hz | hn
  · have he := normalized_limit_unique (MCompactSetup.HasAffineLimit.congr_time h hz).2.2
      (affine_zero d s).2.2
    have he₀ := congrFun he (0 : ℂ)
    have he₁ := congrFun he (1 : ℂ)
    simp at he₀ he₁
    exact Or.inl (by simpa [he₀] using he₁)
  · have hle := no_contracting_limit d s j a b hn h.2.2
    have hi := affine_neg d s j a b h
    have hn' : ∀ᶠ n in freeFilter ultra, -j n ≠ 0 := hn.mono fun n hn => neg_ne_zero.mpr hn
    have hge := no_contracting_limit d s (fun n => -j n) a⁻¹ (-(a⁻¹ * b)) hn' hi.2.2
    rw [norm_inv] at hge
    have hnorm : ‖a‖ = 1 :=
      le_antisymm ((one_le_inv₀ (norm_pos_iff.mpr h.1)).mp hge) hle
    have hr := affine_slope_real d s j a b h
    have he : a = (a.re : ℂ) := by
      apply Complex.ext <;> simp [hr]
    have habs : |a.re| = 1 := calc
      |a.re| = ‖(a.re : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖a‖ := congrArg norm he.symm
      _ = 1 := hnorm
    rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at habs
    rcases habs with h₁ | h₂
    · exact Or.inl (he.trans (by rw [h₁]; norm_num))
    · exact Or.inr (he.trans (by rw [h₂]; norm_num))

end YeChenExp.MAffineTimes
