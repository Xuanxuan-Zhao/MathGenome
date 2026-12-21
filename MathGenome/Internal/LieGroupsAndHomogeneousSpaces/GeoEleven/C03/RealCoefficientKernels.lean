import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.RealCoefficientKernels
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.PeterWeyl
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace GeoEleven.C03.RealCoefficientKernels

open AN06.Groups SchurOrthogonalitySpecs
open Specs.GeoEleven.C03.RealCoefficientKernels
open scoped BigOperators

noncomputable section

universe u

variable {G : Type u} [TopologicalSpace G] [Group G]

abbrev IsRealCoefficientKernel (p : C(G, ℝ)) : Prop :=
  Specs.GeoEleven.C03.RealCoefficientKernels.IsRealCoefficientKernel p

variable [IsTopologicalGroup G]

abbrev translate (a : G) (f : C(G, ℝ)) : C(G, ℝ) :=
  Specs.GeoEleven.C03.RealCoefficientKernels.translate a f

abbrev kernelSection (p : C(G, ℝ)) (k : G) : C(G, ℝ) :=
  Specs.GeoEleven.C03.RealCoefficientKernels.kernelSection p k

/-- Taking real parts of Peter–Weyl approximants preserves the uniform error bound. -/
theorem uniformApproximation [T2Space G] [CompactSpace G] (f : C(G, ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : C(G, ℝ), IsRealCoefficientKernel p ∧ ‖p - f‖ < ε := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let fℂ : C(G, ℂ) := ⟨fun g => (f g : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hdense := PeterWeyl.uniformDensity (G := G)
  obtain ⟨q, hq, hdist⟩ := Metric.mem_closure_iff.mp (hdense fℂ) ε hε
  let p : C(G, ℝ) := ⟨fun g => (q g).re, Complex.continuous_re.comp q.continuous⟩
  refine ⟨p, ⟨q, ?_, fun _ => rfl⟩, ?_⟩
  · apply Submodule.span_mono (t := Set.range fun i : ModelEntry G =>
        modelCoefficient i.1 i.2.1 i.2.2) _ hq
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.1.representative, i.2⟩, rfl⟩
  · have hqf : ‖q - fℂ‖ < ε := by
      rwa [dist_comm, dist_eq_norm] at hdist
    apply ((p - f).norm_lt_iff hε).2
    intro g
    have heq : (p - f) g = ((q - fℂ) g).re := by simp [p, fℂ, Complex.sub_re]
    rw [heq, Real.norm_eq_abs]
    exact ((Complex.abs_re_le_norm _).trans ((q - fℂ).norm_coe_le_norm g)).trans_lt hqf

private def translateLinear (a : G) : C(G, ℝ) →ₗ[ℝ] C(G, ℝ) where
  toFun := translate a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def IsLeftInvariant (D : Submodule ℝ C(G, ℝ)) : Prop :=
  ∀ (a : G) (f : C(G, ℝ)), f ∈ D → translate a f ∈ D

private def HasTranslationExpansion (p : G → ℝ) : Prop :=
  ∃ D : Submodule ℝ C(G, ℝ), FiniteDimensional ℝ D ∧ IsLeftInvariant D ∧
    ∃ (n : ℕ) (φ : Fin n → D) (c : Fin n → C(G, ℝ)),
      ∀ g k : G, p (g⁻¹ * k) = ∑ i, c i k * (φ i : C(G, ℝ)) g

private theorem hasTranslationExpansion_zero : HasTranslationExpansion (0 : G → ℝ) := by
  refine ⟨⊥, inferInstance, ?_, 0, Fin.elim0, Fin.elim0, by simp⟩
  intro a f hf
  rw [(Submodule.mem_bot ℝ).mp hf]
  exact (Submodule.mem_bot ℝ).mpr (map_zero (translateLinear a))

private theorem HasTranslationExpansion.add {p q : G → ℝ}
    (hp : HasTranslationExpansion p) (hq : HasTranslationExpansion q) :
    HasTranslationExpansion (p + q) := by
  obtain ⟨D, hD, hDinv, n, φ, c, hp⟩ := hp
  obtain ⟨F, hF, hFinv, m, ψ, d, hq⟩ := hq
  let φ' (i : Fin n) : (D ⊔ F : Submodule ℝ C(G, ℝ)) :=
    Submodule.inclusion le_sup_left (φ i)
  let ψ' (i : Fin m) : (D ⊔ F : Submodule ℝ C(G, ℝ)) :=
    Submodule.inclusion le_sup_right (ψ i)
  refine ⟨D ⊔ F, inferInstance, ?_, n + m, Fin.append φ' ψ', Fin.append c d, ?_⟩
  · intro a f hf
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hf
    change translateLinear a (v + w) ∈ D ⊔ F
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_, hDinv a v hv, _, hFinv a w hw, rfl⟩
  · intro g k
    change p (g⁻¹ * k) + q (g⁻¹ * k) = _
    rw [hp g k, hq g k, Fin.sum_univ_add]
    simp [φ', ψ']

omit [IsTopologicalGroup G] in
private theorem modelCoefficient_mul (π : IrreducibleMatrixModel G) (i j : Fin π.dim)
    (x y : G) :
    modelCoefficient π i j (x * y) =
      ∑ l, modelCoefficient π i l x * modelCoefficient π l j y := by
  change (π.representation (x * y)).val i j = _
  rw [map_mul]
  exact Matrix.mul_apply

private theorem modelCoefficient_hasTranslationExpansion (π : IrreducibleMatrixModel G)
    (i j : Fin π.dim) (z : ℂ) :
    HasTranslationExpansion (fun x => (z * modelCoefficient π i j x).re) := by
  let row (l : Fin π.dim) : C(G, ℂ) :=
    ⟨fun g => modelCoefficient π i l g⁻¹, (modelCoefficient π i l).continuous.comp continuous_inv⟩
  let reRow (l : Fin π.dim) : C(G, ℝ) :=
    ⟨fun g => (row l g).re, Complex.continuous_re.comp (row l).continuous⟩
  let imRow (l : Fin π.dim) : C(G, ℝ) :=
    ⟨fun g => (row l g).im, Complex.continuous_im.comp (row l).continuous⟩
  let generators := Fin.append reRow imRow
  let D := Submodule.span ℝ (Set.range generators)
  let reCoeff (z : ℂ) (j l : Fin π.dim) : C(G, ℝ) :=
    ⟨fun k => (z * modelCoefficient π l j k).re,
      Complex.continuous_re.comp (continuous_const.mul (modelCoefficient π l j).continuous)⟩
  let negImCoeff (z : ℂ) (j l : Fin π.dim) : C(G, ℝ) :=
    ⟨fun k => -(z * modelCoefficient π l j k).im,
      (Complex.continuous_im.comp (continuous_const.mul (modelCoefficient π l j).continuous)).neg⟩
  let c (z : ℂ) (j : Fin π.dim) := Fin.append (reCoeff z j) (negImCoeff z j)
  have expand (z : ℂ) (j : Fin π.dim) (g k : G) :
      (z * modelCoefficient π i j (g⁻¹ * k)).re =
        ∑ l, c z j l k * generators l g := by
    rw [modelCoefficient_mul, Finset.mul_sum, Fin.sum_univ_add]
    simp only [c, generators, Fin.append_left, Fin.append_right]
    rw [Complex.re_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    simp only [reCoeff, negImCoeff, reRow, imRow, row, ContinuousMap.coe_mk,
      Complex.mul_re, Complex.mul_im]
    ring
  have hmem (l) : generators l ∈ D := Submodule.subset_span (Set.mem_range_self l)
  have hsum (z : ℂ) (j : Fin π.dim) (a : G) :
      (⟨fun g => (z * modelCoefficient π i j (g⁻¹ * a)).re,
        Complex.continuous_re.comp (continuous_const.mul
          ((modelCoefficient π i j).continuous.comp (continuous_inv.mul continuous_const)))⟩
        : C(G, ℝ)) ∈ D := by
    have heq :
        (⟨fun g => (z * modelCoefficient π i j (g⁻¹ * a)).re,
          Complex.continuous_re.comp (continuous_const.mul
            ((modelCoefficient π i j).continuous.comp (continuous_inv.mul continuous_const)))⟩
          : C(G, ℝ)) = ∑ l, c z j l a • generators l := by
      ext g
      simpa only [ContinuousMap.coe_mk, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
        smul_eq_mul] using expand z j g a
    rw [heq]
    exact D.sum_mem fun l _ => D.smul_mem _ (hmem l)
  refine ⟨D, FiniteDimensional.span_of_finite ℝ (Set.finite_range generators), ?_,
    π.dim + π.dim, fun l => ⟨generators l, hmem l⟩, c z j, expand z j⟩
  intro a f hf
  change translateLinear a f ∈ D
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨l, rfl⟩
    refine Fin.addCases (m := π.dim) (n := π.dim) ?_ ?_ l
    · intro l
      change translate a (generators (Fin.castAdd π.dim l)) ∈ D
      simp only [generators, Fin.append_left]
      convert hsum 1 l a using 1
      ext g
      change (modelCoefficient π i l ((a⁻¹ * g)⁻¹)).re =
        (1 * modelCoefficient π i l (g⁻¹ * a)).re
      rw [mul_inv_rev, inv_inv, one_mul]
    · intro l
      change translate a (generators (Fin.natAdd π.dim l)) ∈ D
      simp only [generators, Fin.append_right]
      convert hsum (-Complex.I) l a using 1
      ext g
      change (modelCoefficient π i l ((a⁻¹ * g)⁻¹)).im =
        (-Complex.I * modelCoefficient π i l (g⁻¹ * a)).re
      simp [mul_inv_rev, Complex.mul_re]
  · rw [map_zero]
    exact D.zero_mem
  · intro v w _ _ hv hw
    rw [map_add]
    exact D.add_mem hv hw
  · intro r v _ hv
    rw [map_smul]
    exact D.smul_mem r hv

/-- The kernel sections belong to one finite-dimensional left-invariant space and
have a finite expansion with continuous coefficient functions of the second variable. -/
theorem finiteTranslationExpansion (p : C(G, ℝ)) (hp : IsRealCoefficientKernel p) :
    ∃ D : Submodule ℝ C(G, ℝ), FiniteDimensional ℝ D ∧
      (∀ (a : G) (f : C(G, ℝ)), f ∈ D → translate a f ∈ D) ∧
      (∀ k : G, kernelSection p k ∈ D) ∧
      ∃ (n : ℕ) (φ : Fin n → D) (c : Fin n → C(G, ℝ)),
        ∀ g k : G, p (g⁻¹ * k) = ∑ i, c i k * (φ i : C(G, ℝ)) g := by
  obtain ⟨q, hq, hp⟩ := hp
  have h : ∀ z : ℂ, HasTranslationExpansion (fun g => (z * q g).re) := by
    clear hp
    induction hq using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨⟨π, i, j⟩, rfl⟩ := hf
      exact modelCoefficient_hasTranslationExpansion π i j
    | zero =>
      intro z
      simpa only [ContinuousMap.zero_apply, mul_zero, Complex.zero_re, Pi.zero_def]
        using (hasTranslationExpansion_zero (G := G))
    | add f h _ _ hf hh =>
      intro z
      simpa only [ContinuousMap.add_apply, mul_add, Complex.add_re, Pi.add_def] using (hf z).add (hh z)
    | smul r f _ hf =>
      intro z
      simpa only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc] using hf (z * r)
  obtain ⟨D, hD, hDinv, n, φ, c, hexp⟩ := h 1
  have hexp' (g k : G) : p (g⁻¹ * k) = ∑ i, c i k * (φ i : C(G, ℝ)) g := by
    simpa only [one_mul, hp] using hexp g k
  refine ⟨D, hD, hDinv, ?_, n, φ, c, hexp'⟩
  intro k
  have heq : kernelSection p k = ∑ i, c i k • (φ i : C(G, ℝ)) := by
    ext g
    change p (g⁻¹ * k) = _
    simpa only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul] using hexp' g k
  rw [heq]
  exact D.sum_mem fun i _ => D.smul_mem _ (φ i).property

end

end GeoEleven.C03.RealCoefficientKernels
