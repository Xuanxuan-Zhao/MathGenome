import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleData
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Core

namespace ArithmeticShiftLaws

open MeasureTheory

noncomputable section

abbrev supportedValueSpan := @ScaleDataSpec.supportedValueSpan
abbrev SupportedValueBasis := @ScaleDataSpec.SupportedValueBasis
abbrev scaleClip := ScaleDataSpec.scaleClip
abbrev scaleComponent := @ScaleDataSpec.scaleComponent
abbrev scaleMean := @ScaleDataSpec.scaleMean
abbrev clippedScale := @ScaleDataSpec.clippedScale
abbrev ScaleForm := @ScaleDataSpec.ScaleForm

variable {A : Type*} [CommRing A] [Algebra ℂ A]

theorem exists_supportedValueBasis [FiniteDimensional ℂ A] (V : ℕ → A) (Q : Finset ℕ) :
    Nonempty (SupportedValueBasis V Q) := by
  classical
  let S : Set A := {x | ∃ s : ℕ, 0 < s ∧ SupportedOnPrimes s Q ∧ V s = x}
  obtain ⟨f, hf, hspan, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  choose label hpos hsupp hval using hf
  have heq : V ∘ label = f := funext hval
  refine ⟨⟨_, label, hpos, hsupp, ?_, ?_⟩⟩
  · rw [heq]
    exact hind
  · rw [heq]
    exact hspan

variable {V : ℕ → A} {Q : Finset ℕ} {W : Subalgebra ℂ A} {m : ℕ}
variable (B : SupportedValueBasis V Q) (e : Fin m → W)
    (G : ℕ → W) (N : ℕ)

theorem scaleMean_eq_integral (hN : 0 < N) (L : A →ₗ[ℂ] ℂ)
    (i : Fin B.count) (j : Fin m) :
    scaleMean B e G N L i j =
      ∫ n, scaleClip ‖scaleComponent B e G L i j n‖ ∂(uniformPrefix N hN : Measure ℕ) :=
  prefixAverage_eq_integral N hN _

theorem clippedScale_le_iff (L : A →ₗ[ℂ] ℂ) (r : ℝ) :
    clippedScale B e G N L ≤ r ↔ 0 ≤ r ∧ ∀ i j, scaleMean B e G N L i j ≤ r := by
  let f (p : Option (Fin B.count × Fin m)) : ℝ :=
    p.elim 0 (fun ij => scaleMean B e G N L ij.1 ij.2)
  have hn : (Finset.univ : Finset (Option (Fin B.count × Fin m))).Nonempty :=
    ⟨none, Finset.mem_univ _⟩
  have hsup : clippedScale B e G N L ≤ r ↔ ∀ p ∈ Finset.univ, f p ≤ r :=
    Finset.sup'_le_iff (H := hn) (f := f)
  refine hsup.trans ?_
  constructor
  · intro h
    exact ⟨h none (Finset.mem_univ _), fun i j => h (some (i, j)) (Finset.mem_univ _)⟩
  · rintro ⟨h0, h⟩ p _
    cases p with
    | none => exact h0
    | some p => exact h p.1 p.2

theorem clippedScale_nonneg (L : A →ₗ[ℂ] ℂ) : 0 ≤ clippedScale B e G N L :=
  ((clippedScale_le_iff B e G N L _).mp le_rfl).1

theorem scaleMean_le_clippedScale (L : A →ₗ[ℂ] ℂ)
    (i : Fin B.count) (j : Fin m) :
    scaleMean B e G N L i j ≤ clippedScale B e G N L :=
  ((clippedScale_le_iff B e G N L _).mp le_rfl).2 i j

theorem clippedScale_empty (L : A →ₗ[ℂ] ℂ) (h : IsEmpty (Fin B.count × Fin m)) :
    clippedScale B e G N L = 0 := by
  apply le_antisymm _ (clippedScale_nonneg B e G N L)
  exact (clippedScale_le_iff B e G N L 0).mpr ⟨le_rfl, fun i j => (h.false (i, j)).elim⟩

theorem clippedScale_of_finrank_zero [FiniteDimensional ℂ W] {m : ℕ}
    (B : SupportedValueBasis V Q) (e : Fin m → W) (G : ℕ → W) (N : ℕ)
    (L : A →ₗ[ℂ] ℂ) (hW : Module.finrank ℂ W = 0) :
    clippedScale B e G N L = 0 := by
  have : Subsingleton W := Module.finrank_zero_iff.mp hW
  have he (j : Fin m) : e j = 0 := Subsingleton.elim _ _
  apply le_antisymm _ (clippedScale_nonneg B e G N L)
  refine (clippedScale_le_iff B e G N L 0).mpr ⟨le_rfl, fun i j => ?_⟩
  simp [scaleMean, ScaleDataSpec.scaleMean, CoreSpec.prefixAverage,
    ScaleDataSpec.scaleClip, ScaleDataSpec.scaleComponent, he]

theorem clippedScale_zero : clippedScale B e G N 0 = 0 := by
  apply le_antisymm _ (clippedScale_nonneg B e G N 0)
  exact (clippedScale_le_iff B e G N 0 0).mpr ⟨le_rfl, fun i j => by
    simp [scaleMean, ScaleDataSpec.scaleMean, CoreSpec.prefixAverage,
      ScaleDataSpec.scaleClip, ScaleDataSpec.scaleComponent]⟩

private theorem scaleMean_nonneg (L : A →ₗ[ℂ] ℂ) (i : Fin B.count) (j : Fin m) :
    0 ≤ scaleMean B e G N L i j :=
  div_nonneg (Finset.sum_nonneg fun _ _ => le_min zero_le_one (norm_nonneg _))
    (Nat.cast_nonneg _)

theorem clippedScale_eq_max (L : A →ₗ[ℂ] ℂ)
    (h : (Finset.univ : Finset (Fin B.count × Fin m)).Nonempty) :
    clippedScale B e G N L = Finset.univ.sup' h (fun p => scaleMean B e G N L p.1 p.2) := by
  let f (p : Fin B.count × Fin m) : ℝ := scaleMean B e G N L p.1 p.2
  let maxMean := Finset.univ.sup' h f
  change clippedScale B e G N L = maxMean
  have hle (p : Fin B.count × Fin m) : f p ≤ maxMean :=
    (Finset.sup'_le_iff (H := h) (f := f)).mp (le_refl maxMean) p (Finset.mem_univ p)
  apply le_antisymm
  · have hm : 0 ≤ maxMean := by
      obtain ⟨p, _⟩ := h
      exact (scaleMean_nonneg B e G N L p.1 p.2).trans (hle p)
    exact (clippedScale_le_iff B e G N L maxMean).mpr ⟨hm, fun i j => hle (i, j)⟩
  · exact Finset.sup'_le h f fun p _ => scaleMean_le_clippedScale B e G N L p.1 p.2

theorem clippedScale_continuous :
    Continuous (fun L : ScaleForm A => clippedScale B e G N L) := by
  unfold clippedScale ScaleDataSpec.clippedScale
  apply Continuous.finset_sup'_apply
  intro p _
  cases p with
  | none => exact continuous_const
  | some p =>
    change Continuous (fun L : ScaleForm A => scaleMean B e G N L p.1 p.2)
    unfold scaleMean ScaleDataSpec.scaleMean CoreSpec.prefixAverage
    apply Continuous.div_const
    apply continuous_finsetSum
    intro n _
    change Continuous (fun L : ScaleForm A =>
      min 1 ‖(show A →ₗ[ℂ] ℂ from L) (V (B.label p.1) * (e p.2 : A) * (G n : A))‖)
    exact continuous_const.min ((WeakBilin.eval_continuous
      (LinearMap.id : (A →ₗ[ℂ] ℂ) →ₗ[ℂ] A →ₗ[ℂ] ℂ) _).norm)

private theorem scaleClip_norm_add_le (x y : ℂ) :
    scaleClip ‖x + y‖ ≤ scaleClip ‖x‖ + scaleClip ‖y‖ := by
  change min 1 ‖x + y‖ ≤ min 1 ‖x‖ + min 1 ‖y‖
  by_cases hx : ‖x‖ ≤ 1
  · by_cases hy : ‖y‖ ≤ 1
    · rw [min_eq_right hx, min_eq_right hy]
      exact (min_le_right _ _).trans (norm_add_le _ _)
    · rw [min_eq_right hx, min_eq_left (le_of_not_ge hy)]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left (norm_nonneg _))
  · rw [min_eq_left (le_of_not_ge hx)]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one (norm_nonneg _)))

theorem clippedScale_add_le (L M : A →ₗ[ℂ] ℂ) :
    clippedScale B e G N (L + M) ≤ clippedScale B e G N L + clippedScale B e G N M := by
  refine (clippedScale_le_iff B e G N (L + M) _).mpr ⟨add_nonneg
    (clippedScale_nonneg B e G N L) (clippedScale_nonneg B e G N M), fun i j => ?_⟩
  refine le_trans ?_ (add_le_add (scaleMean_le_clippedScale B e G N L i j)
    (scaleMean_le_clippedScale B e G N M i j))
  unfold scaleMean ScaleDataSpec.scaleMean CoreSpec.prefixAverage
  rw [← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => ?_) (Nat.cast_nonneg _)
  exact scaleClip_norm_add_le (scaleComponent B e G L i j n) (scaleComponent B e G M i j n)

theorem clippedScale_smul_le (L : A →ₗ[ℂ] ℂ) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    clippedScale B e G N (c • L) ≤ clippedScale B e G N L := by
  refine (clippedScale_le_iff B e G N (c • L) _).mpr
    ⟨clippedScale_nonneg B e G N L, fun i j => ?_⟩
  refine le_trans ?_ (scaleMean_le_clippedScale B e G N L i j)
  unfold scaleMean ScaleDataSpec.scaleMean CoreSpec.prefixAverage
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => ?_) (Nat.cast_nonneg _)
  change min 1 ‖c * scaleComponent B e G L i j n‖ ≤ min 1 ‖scaleComponent B e G L i j n‖
  rw [norm_mul]
  exact min_le_min le_rfl (mul_le_of_le_one_left (norm_nonneg _) hc)

theorem clippedScale_smul_eq (L : A →ₗ[ℂ] ℂ) (c : ℂ) (hc : ‖c‖ = 1) :
    clippedScale B e G N (c • L) = clippedScale B e G N L := by
  unfold clippedScale ScaleDataSpec.clippedScale
  congr 1
  funext p
  cases p with
  | none => rfl
  | some p =>
    change scaleMean B e G N (c • L) p.1 p.2 = scaleMean B e G N L p.1 p.2
    simp only [scaleMean, ScaleDataSpec.scaleMean,
      ScaleDataSpec.scaleComponent, LinearMap.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]

end

end ArithmeticShiftLaws
