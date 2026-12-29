import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C06_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GKinematicExpansion
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GDiskLimit
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C06_04
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Topology
open scoped Pointwise
namespace A056.Geometry.C06_05
open private embed unitValue from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C06_04
open private scale_set from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GKinematicValuation
variable {n j k : ℕ}

private lemma hasPlane (hk : k ≤ n) : Nonempty (G n k) := by
  have h : Module.finrank ℝ (E k) ≤ Module.finrank ℝ (E n) := by simpa using hk
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp h
  obtain ⟨V,_⟩ := plane_exists f.range (m := k) (by rw [LinearMap.finrank_range_of_inj hf]; simp)
  exact ⟨V⟩

private def D (V : G n k) :=
  (planeSubspace V).subtype '' (unitBody (planeSubspace V) : Set (planeSubspace V))

private lemma diskValue (V : G n k) (i : ℕ) :
    intrinsicVolumeSet i (D V) = intrinsicVolume i (unitBody (planeSubspace V)) := by
  simpa [D] using embed (j := i) (planeSubspace V) 0 (unitBody (planeSubspace V))

private lemma diskTop (V : G n k) :
    intrinsicVolumeSet k (D V) = (κ k).toReal := by
  rw [diskValue, unitValue (show Module.finrank ℝ (planeSubspace V) = k from V.property.2) le_rfl]
  simp [κ_zero]

private lemma diskAbove (V : G n k) {i : ℕ} (hi : k < i) :
    intrinsicVolumeSet i (D V) = 0 := by
  rw [diskValue]
  apply C04_06.intrinsicVolume_above_dim
  exact lt_of_le_of_lt (Submodule.finrank_le _) (by
    rw [show Module.finrank ℝ (planeSubspace V) = k from V.property.2]
    exact hi)

private lemma termLimit (V : G n k) (i : ℕ) (hi : i ≤ n) (b : ℝ) :
    Tendsto (fun r : ℝ => b * intrinsicVolumeSet i (r • D V) /
      ((κ k).toReal * r^k)) atTop (𝓝 (if i = k then b else 0)) := by
  have hc : IsCompact (D V) :=
    (unitBody (planeSubspace V)).isCompact.image (planeSubspace V).subtypeₗᵢ.continuous
  have hv : Convex ℝ (D V) :=
    (unitBody (planeSubspace V)).convex.linear_image (planeSubspace V).subtype
  rw [tendsto_congr' (show (fun r : ℝ => b * intrinsicVolumeSet i (r • D V) /
      ((κ k).toReal * r^k)) =ᶠ[atTop] (fun r : ℝ =>
        b * intrinsicVolumeSet i (D V) / (κ k).toReal * (r^i / r^k)) from by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    rw [scale_set hi hc hv hr, div_mul_div_comm]
    ring)]
  rcases lt_trichotomy i k with h | rfl | h
  · rw [if_neg h.ne]
    simpa using (tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) h).const_mul
      (b * intrinsicVolumeSet i (D V) / (κ k).toReal)
  · rw [if_pos rfl, diskTop, mul_div_cancel_right₀ _ (kappaReal_pos _).ne']
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [div_self (pow_ne_zero _ hr.ne'), mul_one]
  · simp [diskAbove V h, h.ne']

private lemma identify (hj : j ≤ k) (hk : k ≤ n) (K : ConvexBody (E n))
    (b : ℕ → ℝ) (hb : ∀ L : Set (E n), IsCompact L → Convex ℝ L →
      kinematicIntegral j K L = ∑ i ∈ Finset.Icc j n, b i * intrinsicVolumeSet i L) :
    b k = ((k.choose j : ℝ) * (κ k).toReal * (κ (n-k+j)).toReal /
        ((n.choose (k-j) : ℝ) * (κ n).toReal * (κ j).toReal)) *
      intrinsicVolumeSet (n-k+j) (K : Set (E n)) := by
  obtain ⟨V⟩ := hasPlane hk
  have hc : IsCompact (D V) :=
    (unitBody (planeSubspace V)).isCompact.image (planeSubspace V).subtypeₗᵢ.continuous
  have hv : Convex ℝ (D V) :=
    (unitBody (planeSubspace V)).convex.linear_image (planeSubspace V).subtype
  have ht : Tendsto (fun r : ℝ => ∑ i ∈ Finset.Icc j n,
      b i * intrinsicVolumeSet i (r • D V) / ((κ k).toReal * r^k)) atTop
      (𝓝 (∑ i ∈ Finset.Icc j n, if i = k then b i else 0)) :=
    tendsto_finsetSum _ fun i hi => termLimit V i (Finset.mem_Icc.mp hi).2 (b i)
  rw [Finset.sum_ite_eq' _ k b, if_pos (Finset.mem_Icc.mpr ⟨hj,hk⟩)] at ht
  rw [intrinsicVolumeSet_coe, ← C06_04.crofton hj hk V K]
  refine tendsto_nhds_unique ht ((GDiskLimit.disk_limit hj hk V K K.isCompact K.convex).congr ?_)
  intro r
  change kinematicIntegral j K (r • D V) / _ = _
  rw [hb _ (hc.smul _) (hv.smul _), Finset.sum_div]

theorem principalKinematic : C06_05Spec.principalKinematic := by
  intro n j hj K L hc hv hl vl
  obtain ⟨a,ha⟩ := GKinematicExpansion.expansion hj
  rw [ha K L hc hv hl vl]
  refine Finset.sum_congr rfl fun k hk => ?_
  rcases K.eq_empty_or_nonempty with rfl | hn
  · simp [intrinsicVolumeSet_empty]
  let B : ConvexBody (E n) := ⟨K,hv,hc,hn⟩
  exact congrArg (· * intrinsicVolumeSet k L)
    (identify (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 B
      (fun i => a i * intrinsicVolumeSet (n-i+j) K) (fun S => ha K S hc hv))

end A056.Geometry.C06_05
