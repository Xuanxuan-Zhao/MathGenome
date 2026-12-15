import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Cone
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Coarse
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.ConeEmbedding
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

open Filter
open scoped Topology NNReal

namespace Geo05

universe u v

private theorem tendsto_const_div {r : ℕ → ℝ} (hrInf : Tendsto r atTop atTop) (C : ℝ) :
    Tendsto (fun i => C / r i) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using hrInf.inv_tendsto_atTop.const_mul C

/-- At common scales and ultrafilter, a quasi-isometric embedding acts
coordinatewise on cone classes and gives a pointed bilipschitz embedding. -/
theorem existsConeEmbedding {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (lam ε : ℝ) (o : ℕ → X) (r : ℕ → ℝ)
    (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω) (hr : ∀ i, 0 < r i)
    (hrInf : Tendsto r atTop atTop) (hf : IsQuasiIsometricEmbeddingWith lam ε f) :
    ∃ F : Cone ω X o r hω hr hrInf → Cone ω Y (f ∘ o) r hω hr hrInf,
      (∀ x : ConeSequence X o r,
        ∃ y : ConeSequence Y (f ∘ o) r,
          (∀ i, y.val i = f (x.val i)) ∧
          F (coneMk ω hω hr hrInf x) = coneMk ω hω hr hrInf y) ∧
      F (coneOrigin ω o hω hr hrInf) = coneOrigin ω (f ∘ o) hω hr hrInf ∧
      Function.Injective F ∧
      (∀ a b, dist a b / lam ≤ dist (F a) (F b) ∧ dist (F a) (F b) ≤ lam * dist a b) ∧
      (IsCoarselySurjective f → Function.Surjective F) := by
  have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one hf.1
  have ωle : ω.toFilter ≤ atTop := hω.trans_eq Nat.cofinite_eq_atTop
  have errorLimit (C : ℝ) : Tendsto (fun i => C / r i) ω.toFilter (𝓝 0) :=
    (tendsto_const_div hrInf C).mono_left ωle
  have errorBound (C : ℝ) : ∃ B : ℝ, ∀ i, C / r i ≤ B := by
    obtain ⟨B, hB⟩ := (tendsto_const_div hrInf C).bddAbove_range
    exact ⟨B, fun i => hB (Set.mem_range_self i)⟩
  obtain ⟨E, hE⟩ := errorBound ε
  let image : ConeSequence X o r → ConeSequence Y (f ∘ o) r := fun x =>
    ⟨fun i => f (x.val i), by
      obtain ⟨B, hB⟩ := x.property
      refine ⟨lam * B + E, fun i => ?_⟩
      change dist (f (x.val i)) (f (o i)) / r i ≤ _
      calc
        _ ≤ (lam * dist (x.val i) (o i) + ε) / r i :=
          div_le_div_of_nonneg_right (hf.2.2 _ _).2 (hr i).le
        _ = lam * (dist (x.val i) (o i) / r i) + ε / r i := by
          rw [add_div, mul_div_assoc]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hB i) hlam.le) (hE i)⟩
  let mkX := coneMk (X := X) (o := o) ω hω hr hrInf
  let mkY := coneMk (X := Y) (o := f ∘ o) ω hω hr hrInf
  have bounds (x y : ConeSequence X o r) :
      dist (mkX x) (mkX y) / lam ≤ dist (mkY (image x)) (mkY (image y)) ∧
        dist (mkY (image x)) (mkY (image y)) ≤ lam * dist (mkX x) (mkX y) := by
    have hx := tendstoConeDist ω hω hr hrInf x y
    have hy := tendstoConeDist ω hω hr hrInf (image x) (image y)
    constructor
    · rw [div_eq_mul_inv, mul_comm _ lam⁻¹, ← sub_zero (lam⁻¹ * _)]
      apply le_of_tendsto_of_tendsto' ((hx.const_mul lam⁻¹).sub (errorLimit ε)) hy
      intro i
      change lam⁻¹ * (dist (x.val i) (y.val i) / r i) - ε / r i ≤
        dist (f (x.val i)) (f (y.val i)) / r i
      rw [← mul_div_assoc, ← sub_div]
      exact div_le_div_of_nonneg_right (hf.2.2 _ _).1 (hr i).le
    · rw [← add_zero (lam * _)]
      apply le_of_tendsto_of_tendsto' hy ((hx.const_mul lam).add (errorLimit ε))
      intro i
      change dist (f (x.val i)) (f (y.val i)) / r i ≤
        lam * (dist (x.val i) (y.val i) / r i) + ε / r i
      rw [← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right (hf.2.2 _ _).2 (hr i).le
  have hmkX : Function.Surjective mkX := coneMkSurjective ω hω hr hrInf
  let F : Cone ω X o r hω hr hrInf → Cone ω Y (f ∘ o) r hω hr hrInf :=
    fun a => mkY (image (Function.surjInv hmkX a))
  have F_mk (x : ConeSequence X o r) : F (mkX x) = mkY (image x) := by
    have h := (bounds (Function.surjInv hmkX (mkX x)) x).2
    change dist (F (mkX x)) (mkY (image x)) ≤ _ at h
    rw [Function.rightInverse_surjInv hmkX _, dist_self, mul_zero] at h
    exact dist_le_zero.mp h
  have F_bounds (a b : Cone ω X o r hω hr hrInf) :
      dist a b / lam ≤ dist (F a) (F b) ∧ dist (F a) (F b) ≤ lam * dist a b := by
    obtain ⟨x, rfl⟩ := hmkX a
    obtain ⟨y, rfl⟩ := hmkX b
    simpa only [F_mk] using bounds x y
  have F_injective : Function.Injective F := by
    intro a b hab
    have h := (F_bounds a b).1
    rw [hab, dist_self, div_le_iff₀ hlam, zero_mul] at h
    exact dist_le_zero.mp h
  refine ⟨F, fun x => ⟨image x, fun _ => rfl, F_mk x⟩, ?_, F_injective, F_bounds, ?_⟩
  · rw [coneOriginEqMk ω hω hr hrInf, coneOriginEqMk ω hω hr hrInf]
    exact F_mk ⟨o, ⟨0, by simp⟩⟩
  · intro hfSurj
    obtain ⟨D, hD⟩ := isCoarselySurjective_iff.mp hfSurj
    intro b
    obtain ⟨y, rfl⟩ := coneMkSurjective ω hω hr hrInf b
    choose preimage hpreimage using fun i => hD (y.val i)
    obtain ⟨B, hB⟩ := y.property
    obtain ⟨A, hA⟩ := errorBound ((D : ℝ) + ε)
    have hxBound (i : ℕ) : dist (preimage i) (o i) / r i ≤ lam * (B + A) := by
      have hlower := (hf.2.2 (preimage i) (o i)).1
      have htriangle := dist_triangle (f (preimage i)) (y.val i) (f (o i))
      have h : lam⁻¹ * dist (preimage i) (o i) ≤
          dist (y.val i) (f (o i)) + ((D : ℝ) + ε) := by
        linarith [hpreimage i]
      have hdiv := div_le_div_of_nonneg_right h (hr i).le
      rw [mul_comm lam⁻¹, ← div_eq_mul_inv, div_right_comm, add_div] at hdiv
      rw [mul_comm lam, ← div_le_iff₀ hlam]
      exact hdiv.trans (add_le_add (hB i) (hA i))
    let x : ConeSequence X o r := ⟨preimage, ⟨lam * (B + A), hxBound⟩⟩
    refine ⟨mkX x, (F_mk x).trans ?_⟩
    apply dist_le_zero.mp
    apply le_of_tendsto_of_tendsto' (tendstoConeDist ω hω hr hrInf (image x) y)
      (errorLimit (D : ℝ))
    intro i
    exact div_le_div_of_nonneg_right (hpreimage i) (hr i).le

end Geo05
