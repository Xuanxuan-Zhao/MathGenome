import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C02_RATIONAL_PERTURBATION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C02_RATIONAL_DEFINITION
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace JointExpansions.AN13
open Polynomial Module

variable {a b : ℝ} {m n : ℕ} {f : C(Set.Icc a b, ℝ)} {p q : ℝ[X]}

private abbrev PolyBound (k : ℕ) := degreeLT ℝ (k + 1)

private theorem bounded {k : ℕ} {u : ℝ[X]} :
    u ∈ PolyBound k ↔ u.natDegree ≤ k := by
  rw [PolyBound, degreeLT_succ_eq_degreeLE, mem_degreeLE, natDegree_le_iff_degree_le]

private theorem boundDim (k : ℕ) : finrank ℝ (PolyBound k) = k + 1 := by
  rw [PolyBound, (degreeLTEquiv ℝ (k + 1)).finrank_eq, finrank_pi, Fintype.card_fin]

private theorem boundFinite (k : ℕ) : Module.Finite ℝ (PolyBound k) :=
  Module.Finite.of_surjective _ (degreeLTEquiv ℝ (k + 1)).symm.surjective

private def variation (m n : ℕ) (p q : ℝ[X]) :
    (PolyBound m × PolyBound n) →ₗ[ℝ] ℝ[X] where
  toFun z := z.1.val * q - p * z.2.val
  map_add' x y := by simp [add_mul, mul_add, sub_add_sub_comm]
  map_smul' c x := by simp [smul_mul_assoc, mul_smul_comm, smul_sub]

private def multiples {d : ℕ} (hp : p.natDegree + d ≤ m) (hq : q.natDegree + d ≤ n) :
    PolyBound d →ₗ[ℝ] (PolyBound m × PolyBound n) where
  toFun h :=
    (⟨p * h.val, bounded.mpr (natDegree_mul_le.trans
      ((Nat.add_le_add_left (bounded.mp h.property) _).trans hp))⟩,
     ⟨q * h.val, bounded.mpr (natDegree_mul_le.trans
      ((Nat.add_le_add_left (bounded.mp h.property) _).trans hq))⟩)
  map_add' x y := by apply Prod.ext <;> apply Subtype.ext <;> simp [mul_add]
  map_smul' c x := by apply Prod.ext <;> apply Subtype.ext <;> simp [mul_smul_comm]

private theorem variationNullity (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n)
    (cp : IsCoprime p q) (pn : p ≠ 0) (qn : q ≠ 0) :
    finrank ℝ (LinearMap.ker (variation m n p q)) =
      min (m - p.natDegree) (n - q.natDegree) + 1 := by
  let d := min (m - p.natDegree) (n - q.natDegree)
  have dp : p.natDegree + d ≤ m := by unfold d; omega
  have dq : q.natDegree + d ≤ n := by unfold d; omega
  have inj : Function.Injective (multiples dp dq) := by
    intro x y e
    apply Subtype.ext
    apply mul_left_cancel₀ pn
    exact congrArg (fun z : PolyBound m × PolyBound n => z.1.val) e
  have eq : LinearMap.ker (variation m n p q) = LinearMap.range (multiples dp dq) := by
    ext z
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    change z.1.val * q - p * z.2.val = 0 ↔ _
    rw [sub_eq_zero]
    constructor
    · intro e
      obtain ⟨t, ht⟩ := cp.dvd_of_dvd_mul_right (show p ∣ z.1.val * q by
        rw [e]; exact dvd_mul_right _ _)
      have et : z.2.val = q * t := by
        apply mul_left_cancel₀ pn
        rw [← e, ht, mul_assoc, mul_comm t q]
      have td : t.natDegree ≤ d := by
        by_cases h : t = 0
        · simp [h]
        have hu := bounded.mp z.1.property
        have hv := bounded.mp z.2.property
        rw [ht, natDegree_mul pn h] at hu
        rw [et, natDegree_mul qn h] at hv
        unfold d
        omega
      exact ⟨⟨t, bounded.mpr td⟩, Prod.ext (Subtype.ext ht.symm) (Subtype.ext et.symm)⟩
    · rintro ⟨t, rfl⟩
      change p * t.val * q = p * (q * t.val)
      rw [mul_assoc, mul_comm t.val q]
  rw [eq, LinearMap.finrank_range_of_inj inj, boundDim]

private theorem variationImage (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n)
    (cp : IsCoprime p q) (pn : p ≠ 0) (qn : q ≠ 0) :
    LinearMap.range (variation m n p q) =
      PolyBound (m + n - min (m - p.natDegree) (n - q.natDegree)) := by
  letI := boundFinite m
  letI := boundFinite n
  letI := boundFinite (m + n - min (m - p.natDegree) (n - q.natDegree))
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨z, rfl⟩
    apply bounded.mpr
    change (z.1.val * q - p * z.2.val).natDegree ≤ _
    have hu := bounded.mp z.1.property
    have hv := bounded.mp z.2.property
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  · have dim := (variation m n p q).finrank_range_add_finrank_ker
    rw [variationNullity hp hq cp pn qn, finrank_prod, boundDim, boundDim] at dim
    rw [boundDim]
    omega

theorem rationalVariationRange (hab : a < b) {m n : ℕ} {f : C(Set.Icc a b, ℝ)}
    {p q : ℝ[X]} (h : ReducedRatio m n f p q) (w : ℝ[X]) :
    w.natDegree ≤ m + n - ratioDefect m n p q ↔
      ∃ u v : ℝ[X], u.natDegree ≤ m ∧ v.natDegree ≤ n ∧ u * q - p * v = w := by
  classical
  by_cases pn : p = 0
  · have eq := h.2.2.2.2.2 pn
    simp only [pn, eq, ratioDefect, if_true, Nat.add_sub_cancel, mul_one, zero_mul, sub_zero]
    constructor
    · exact fun hw => ⟨w, 0, hw, by simp, rfl⟩
    · rintro ⟨u, v, hu, _, rfl⟩
      exact hu
  have qn : q ≠ 0 := by
    intro e
    exact (h.2.2.1 ⟨a, le_rfl, hab.le⟩).1 (by simp [e])
  rw [ratioDefect, if_neg pn, ← bounded, ← variationImage h.1 h.2.1 h.2.2.2.1 pn qn,
    LinearMap.mem_range]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨_, _, bounded.mp z.1.property, bounded.mp z.2.property, hz⟩
  · rintro ⟨u, v, hu, hv, e⟩
    exact ⟨(⟨u, bounded.mpr hu⟩, ⟨v, bounded.mpr hv⟩), e⟩

private theorem sign_div_positive (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Real.sign (x / y) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg (div_neg_of_neg_of_pos hx hy), Real.sign_of_neg hx]
  · rw [zero_div]
  · rw [Real.sign_of_pos (div_pos hx hy), Real.sign_of_pos hx]

theorem rationalVariationSign (hab : a < b) {m n : ℕ} {f : C(Set.Icc a b, ℝ)}
    {p q : ℝ[X]} (h : ReducedRatio m n f p q) (g : C(Set.Icc a b, ℝ))
    (hg : g ∈ rationalClass a b m n) :
    ∃ w : ℝ[X], w.natDegree ≤ m + n - ratioDefect m n p q ∧
      ∀ x : Set.Icc a b, Real.sign (g x - f x) = Real.sign (w.eval x.val) := by
  obtain ⟨u, v, k⟩ := hg
  refine ⟨u * q - p * v, (rationalVariationRange hab h _).mpr ⟨u, v, k.1, k.2.1, rfl⟩, ?_⟩
  intro x
  have hv := k.2.2.2.2.1 x
  have hq := h.2.2.2.2.1 x
  rw [(k.2.2.1 x).2, (h.2.2.1 x).2, div_sub_div _ _ hv.ne' hq.ne',
    sign_div_positive _ (mul_pos hv hq), eval_sub, eval_mul, eval_mul,
    mul_comm (v.eval x.val) (p.eval x.val)]

end JointExpansions.AN13
