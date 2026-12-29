import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GVolumePolynomial
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyVolumeInduction
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyApprox
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolynomialGrid
import Batteries.Tactic.OpenPrivate

open MeasureTheory MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace A056.Geometry
open private pointVol intervalVol linSupport linEval from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyVolumeInduction

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {m : ℕ}

private lemma weighted_volume_continuous (t : Fin m → ℝ) (ht : ∀ i, 0 ≤ t i) :
    Continuous (fun K : Fin m → ConvexBody V =>
      volume.real ((∑ i, t i • K i : ConvexBody V) : Set V)) := by
  have hc (s : Finset (Fin m)) :
      Continuous (fun K : Fin m → ConvexBody V => ∑ i ∈ s, t i • K i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact continuous_body_add.comp ((continuous_body_smul.comp
        ((continuous_const (y := (⟨t i, ht i⟩ : ℝ≥0))).prodMk (continuous_apply i))).prodMk ih)
  rw [continuous_iff_continuousAt]
  intro K
  exact (ENNReal.tendsto_toReal (∑ i, t i • K i : ConvexBody V).isCompact.measure_lt_top.ne).comp
    ((continuous_body_volume.comp (hc Finset.univ)).tendsto K)

/-- Minkowski volume polynomials in the Hausdorff topology. -/
theorem volume_polynomial {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (m : ℕ) :
    ∃ P : (Fin m → ConvexBody V) → MvPolynomial (Fin m) ℝ,
      (∀ K, (P K).IsHomogeneous (Module.finrank ℝ V)) ∧
      (∀ K (t : Fin m → ℝ), (∀ i, 0 ≤ t i) →
        volume.real ((∑ i, t i • K i : ConvexBody V) : Set V) = eval t (P K)) ∧
      (∀ K (q : MvPolynomial (Fin m) ℝ), q.IsHomogeneous (Module.finrank ℝ V) →
        (∀ t : Fin m → ℝ, (∀ i, 0 < t i) →
          volume.real ((∑ i, t i • K i : ConvexBody V) : Set V) = eval t q) → q = P K) ∧
      (∀ d, Continuous (fun K => (P K).coeff d)) ∧
      (Module.finrank ℝ V = 0 → ∀ K, P K = 1) ∧
      (Module.finrank ℝ V = 1 → ∀ K, P K = ∑ i, C (volume.real (K i : Set V)) * X i) := by
  classical
  let n := Module.finrank ℝ V
  let S : Fin m → Finset ℝ := fun _ => (Finset.range (n + 1)).image Nat.cast
  have hc (i : Fin m) : (S i).card = n + 1 := by
    unfold S
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hn (i : Fin m) (a : ℝ) (ha : a ∈ S i) : 0 ≤ a := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
    exact Nat.cast_nonneg _
  let T := (i : Fin m) → ↥(S i)
  let x (z : T) (i : Fin m) := (z i).val
  have hx (z : T) (i : Fin m) : 0 ≤ x z i := hn i _ (z i).property
  have existsPoly (K : Fin m → ConvexBody V) :
      ∃ p : MvPolynomial (Fin m) ℝ, p.IsHomogeneous n ∧
        ∀ t : Fin m → ℝ, (∀ i, 0 ≤ t i) →
          volume.real ((∑ i, t i • K i : ConvexBody V) : Set V) = eval t p := by
    choose A hA hlim using fun i => exists_polytopes_withInterior (K i)
    let B (j : ℕ) (i : Fin m) := A i j
    have hB : Tendsto B atTop (𝓝 K) := tendsto_pi_nhds.mpr hlim
    choose p hp he using fun j => polytope_volume_polynomial (B j) (fun i => (hA i j).1)
    have hv (t : Fin m → ℝ) (ht : ∀ i, 0 ≤ t i) :
        Tendsto (fun j => eval t (p j)) atTop
          (𝓝 (volume.real ((∑ i, t i • K i : ConvexBody V) : Set V))) := by
      exact (((weighted_volume_continuous t ht).tendsto K).comp hB).congr'
        (Eventually.of_forall fun j => he j t ht)
    obtain ⟨q, hq, _, _, hqeval⟩ := PolynomialGrid.convergence S hc hn p hp
      (fun z => volume.real ((∑ i, x z i • K i : ConvexBody V) : Set V))
      (fun z => hv (x z) (hx z))
    exact ⟨q, hq, fun t ht => tendsto_nhds_unique (hv t ht) (hqeval t)⟩
  choose P hP hEval using existsPoly
  have unique (K : Fin m → ConvexBody V) (q : MvPolynomial (Fin m) ℝ)
      (hq : q.IsHomogeneous n)
      (he : ∀ t : Fin m → ℝ, (∀ i, 0 < t i) →
        volume.real ((∑ i, t i • K i : ConvexBody V) : Set V) = eval t q) : q = P K :=
    PolynomialGrid.uniqueness hq (hP K) fun t ht =>
      (he t ht).symm.trans (hEval K t fun i => (ht i).le)
  refine ⟨P, hP, hEval, unique, ?_, ?_, ?_⟩
  · intro d
    obtain ⟨w, hw⟩ := PolynomialGrid.coefficients S hc hn
    have eq (K : Fin m → ConvexBody V) : (P K).coeff d =
        ∑ z : T, w d z * volume.real ((∑ i, x z i • K i : ConvexBody V) : Set V) := by
      rw [hw _ (hP K) d]
      exact Finset.sum_congr rfl fun z _ => congrArg (w d z * ·) (hEval K (x z) (hx z)).symm
    simp_rw [eq]
    exact continuous_finsetSum _ fun z _ =>
      continuous_const.mul (weighted_volume_continuous (x z) (hx z))
  · intro hd K
    symm
    apply unique
    · unfold n
      rw [hd]
      exact isHomogeneous_one _ _
    · intro t _
      rw [pointVol hd, map_one]
  · intro hd K
    symm
    apply unique
    · unfold n
      rw [hd]
      exact IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _
    · intro t ht
      let e : V ≃ₗᵢ[ℝ] ℝ := ((stdOrthonormalBasis ℝ V).reindex
        (finCongr (hd.trans (Module.finrank_self ℝ).symm))).repr.trans
          (stdOrthonormalBasis ℝ ℝ).repr.symm
      have ht' (i) := (ht i).le
      rw [intervalVol e, ← linEval K _ t ht', ← linEval K _ t ht', ← map_add]
      apply congrArg (eval t)
      unfold linSupport
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [intervalVol e, map_add, add_mul]

end A056.Geometry
