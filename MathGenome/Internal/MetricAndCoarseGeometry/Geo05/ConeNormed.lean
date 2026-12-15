import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Cone
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Filter
open scoped Topology

namespace Geo05

universe u

private theorem dist_normalized {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : ℝ} (hs : 0 < s) (o x y : V) :
    dist (s⁻¹ • (x - o)) (s⁻¹ • (y - o)) = dist x y / s := by
  rw [dist_smul₀, dist_sub_right, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
    div_eq_mul_inv, mul_comm]

/-- A finite-dimensional real normed space is isometric to each of its
asymptotic cones, with the cone origin sent to zero. -/
theorem coneNormed (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω : Ultrafilter ℕ) (o : ℕ → V) (r : ℕ → ℝ)
    (hω : FreeUltrafilter ω) (hr : ∀ i, 0 < r i) (hrInf : Tendsto r atTop atTop) :
    ∃ e : Cone ω V o r hω hr hrInf ≃ᵢ V,
      e (coneOrigin ω o hω hr hrInf) = 0 ∧
      ∀ x : ConeSequence V o r,
        Tendsto (fun i => (r i)⁻¹ • (x.val i - o i)) ω.toFilter
          (𝓝 (e (coneMk ω hω hr hrInf x))) := by
  let mk : ConeSequence V o r → Cone ω V o r hω hr hrInf := coneMk ω hω hr hrInf
  let coordinates (x : ConeSequence V o r) (i : ℕ) : V := (r i)⁻¹ • (x.val i - o i)
  let limit (x : ConeSequence V o r) : V := limUnder ω.toFilter (coordinates x)
  have hlimit (x : ConeSequence V o r) :
      Tendsto (coordinates x) ω.toFilter (𝓝 (limit x)) := by
    obtain ⟨B, hB⟩ := x.property
    have hball (i : ℕ) : dist (coordinates x i) (0 : V) ≤ B := by
      calc
        dist (coordinates x i) (0 : V) =
            dist (coordinates x i) ((r i)⁻¹ • (o i - o i)) := by simp
        _ = dist (x.val i) (o i) / r i := dist_normalized (hr i) _ _ _
        _ ≤ B := hB i
    obtain ⟨v, hv, _⟩ := existsUniqueUltraLimitOfBounded ω (coordinates x) 0 B hball
    exact tendsto_nhds_limUnder ⟨v, hv.2⟩
  have hdist (x y : ConeSequence V o r) :
      dist (limit x) (limit y) = dist (mk x) (mk y) := by
    have h := (hlimit x).dist (hlimit y)
    simp only [coordinates, dist_normalized (hr _)] at h
    exact tendsto_nhds_unique h (tendstoConeDist ω hω hr hrInf x y)
  let representative := Function.surjInv (coneMkSurjective (X := V) (o := o) ω hω hr hrInf)
  have hrep : Function.RightInverse representative mk :=
    Function.rightInverse_surjInv _
  let f (p : Cone ω V o r hω hr hrInf) : V := limit (representative p)
  have hf : Isometry f := Isometry.of_dist_eq fun p q => by
    change dist (limit (representative p)) (limit (representative q)) = dist p q
    rw [hdist, hrep p, hrep q]
  have hmk (x : ConeSequence V o r) : f (mk x) = limit x := by
    apply dist_eq_zero.mp
    change dist (limit (representative (mk x))) (limit x) = 0
    rw [hdist, hrep (mk x), dist_self]
  have constantCoordinates (v : V) (i : ℕ) :
      (r i)⁻¹ • ((o i + r i • v) - o i) = v := by
    rw [add_sub_cancel_left, inv_smul_smul₀ (hr i).ne']
  let lift (v : V) : ConeSequence V o r :=
    ⟨fun i => o i + r i • v, ‖v‖, fun i => by
      have h := dist_normalized (hr i) (o i) (o i + r i • v) (o i)
      rw [constantCoordinates, sub_self, smul_zero, dist_zero_right] at h
      exact h.ge⟩
  have hlift (v : V) : limit (lift v) = v := by
    have h := hlimit (lift v)
    simp only [coordinates, lift, constantCoordinates] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  let e : Cone ω V o r hω hr hrInf ≃ᵢ V :=
    IsometryEquiv.mk' f (mk ∘ lift) (fun v => (hmk (lift v)).trans (hlift v)) hf
  refine ⟨e, ?_, fun x => ?_⟩
  · rw [coneOriginEqMk]
    let x : ConeSequence V o r := ⟨o, ⟨0, by simp⟩⟩
    change f (mk x) = 0
    rw [hmk]
    have h := hlimit x
    simp only [coordinates, x, sub_self, smul_zero] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · change Tendsto (coordinates x) ω.toFilter (𝓝 (f (mk x)))
    rw [hmk]
    exact hlimit x

end Geo05
