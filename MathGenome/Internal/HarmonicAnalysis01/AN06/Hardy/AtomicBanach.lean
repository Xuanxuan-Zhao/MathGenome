import MathGenome.Internal.HarmonicAnalysis01.AN06.Hardy.AtomicData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.AtomicBanach

/-! Completeness, atomic series, and finite-sum density for Euclidean atomic H¹. -/

open MeasureTheory
open ExpandedFA.Hardy

namespace AN06.Hardy

variable {d : ℕ}

theorem hardy_complete (d : ℕ) : CompleteSpace (H1 d) :=
  AtomicHardySpace.hardy_complete (volume : Measure (Fourier.Euclidean d))

theorem embedding_injective (d : ℕ) : Function.Injective (embedding d) :=
  (AtomicHardySpace.embedding_properties (volume : Measure (Fourier.Euclidean d))).1

theorem embedding_norm_le (h : H1 d) : ‖embedding d h‖ ≤ ‖h‖ :=
  (AtomicHardySpace.embedding_properties (volume : Measure (Fourier.Euclidean d))).2 h

theorem integral_zero (h : H1 d) : (∫ x, embedding d h x) = 0 :=
  AtomicHardySpace.integral_zero (volume : Measure (Fourier.Euclidean d)) h

/-- The image in L¹ consists of the sums of absolutely summable atomic series. -/
theorem atomic_series_iff (f : L1 d) :
    (∃ h : H1 d, embedding d h = f) ↔
      ∃ (a : ℕ → Atom d) (c : ℕ → ℂ),
        Summable (fun j => ‖c j‖) ∧ HasSum (fun j => c j • (a j).val) f :=
  AtomicHardySpace.euclidean_sequence_range d f

/-- An absolutely summable coefficient sequence gives a unique H¹ element,
even if some of the atoms are repeated. -/
theorem atomic_series_existsUnique (a : ℕ → Atom d) (c : ℕ → ℂ)
    (hc : Summable (fun j => ‖c j‖)) :
    ∃! h : H1 d, HasSum (fun j => c j • (a j).val) (embedding d h) := by
  obtain ⟨h, hsum, _⟩ :=
    AtomicHardySpace.sequence_series (volume : Measure (Fourier.Euclidean d)) a c hc
  exact ⟨h, hsum, fun g hg => embedding_injective d (hg.unique hsum)⟩

theorem atomic_norm_eq_inf (h : H1 d) :
    ‖h‖ = sInf {r : ℝ | ∃ (a : ℕ → Atom d) (c : ℕ → ℂ),
      Summable (fun j => ‖c j‖) ∧
      HasSum (fun j => c j • (a j).val) (embedding d h) ∧
      (∑' j, ‖c j‖) = r} :=
  AtomicHardySpace.euclidean_sequence_norm d h

/-- Finite partial sums of an atomic representation approximate its limit in H¹. -/
theorem finite_atomic_sums_dense (d : ℕ) :
    Dense {h : H1 d | ∃ (n : ℕ) (a : Fin n → Atom d) (c : Fin n → ℂ),
      embedding d h = ∑ j, c j • (a j).val} := by
  intro h
  obtain ⟨a, c, hc, hsum⟩ := (atomic_series_iff (embedding d h)).mp ⟨h, rfl⟩
  let μ : Measure (Fourier.Euclidean d) := volume
  let u : ℕ → H1 d := fun j => c j • AtomicHardySpace.atomElement μ (a j)
  have hatom (j : ℕ) : embedding d (AtomicHardySpace.atomElement μ (a j)) = (a j).val :=
    AtomicHardySpace.embedding_atomElement μ (a j)
  have hs : Summable u := by
    apply hc.of_norm_bounded
    intro j
    simp only [u, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (AtomicHardySpace.atomElement_norm μ (a j))
  have hmap : HasSum (fun j => c j • (a j).val) (embedding d (∑' j, u j)) := by
    simpa only [u, map_smul, hatom] using hs.hasSum.mapL (embedding d)
  have hlimit : (∑' j, u j) = h := embedding_injective d (hmap.unique hsum)
  have hu : HasSum u h := hlimit ▸ hs.hasSum
  refine mem_closure_of_tendsto hu.tendsto_sum_nat (Filter.Eventually.of_forall fun n => ?_)
  refine ⟨n, fun j => a j, fun j => c j, ?_⟩
  rw [map_sum, Fin.sum_univ_eq_sum_range (fun j => c j • (a j).val) n]
  exact Finset.sum_congr rfl (fun j _ => by simp only [u, map_smul, hatom])

end AN06.Hardy
