import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A07_Cones

namespace JointGeometry.GEO02_D03_A07_Cones

open MvPolynomial
open JointGeometry.GroebnerCones

abbrev Cone := JointGeometry.GroebnerCones.Cone
noncomputable abbrev submodule := @JointGeometry.GroebnerCones.Cone.submodule
abbrev dimension := @JointGeometry.GroebnerCones.Cone.dimension
abbrev baseDegree := @JointGeometry.GroebnerCones.Cone.baseDegree
abbrev IsConeDecomposition := @JointGeometry.GroebnerCones.IsConeDecomposition
abbrev IsStandard := @JointGeometry.GroebnerCones.IsStandard
abbrev IsExact := @JointGeometry.GroebnerCones.IsExact
noncomputable abbrev endpoint := @JointGeometry.GroebnerCones.endpoint

variable {K : Type*} [Field K] {n : ℕ} {ι : Type*}

private theorem homogeneousComponent_mul_of_homogeneous {h : MvPolynomial (Fin n) K}
    {b : ℕ} (hh : h.IsHomogeneous b) (d : ℕ) (q : MvPolynomial (Fin n) K) :
    homogeneousComponent d (h * q) =
      if b ≤ d then h * homogeneousComponent (d - b) q else 0 := by
  induction q using MvPolynomial.induction_on' with
  | monomial a c =>
    have ha : (monomial a c : MvPolynomial (Fin n) K).IsHomogeneous a.degree :=
      isHomogeneous_monomial c rfl
    rw [homogeneousComponent_of_mem (hh.mul ha), homogeneousComponent_of_mem ha]
    by_cases hbd : b ≤ d
    · rw [ite_eq_left hbd]
      have heq : d = b + a.degree ↔ d - b = a.degree := by omega
      simp [heq, mul_ite]
    · rw [ite_eq_right hbd, ite_eq_right (by omega)]
  | add p q hp hq =>
    rw [mul_add, map_add, hp, hq, map_add, mul_add]
    split <;> simp

/-- The degree decomposition of an element of the cone stays in the cone. -/
theorem submodule_graded (C : Cone K n) {p : MvPolynomial (Fin n) K} (hp : p ∈ C.submodule)
    (d : ℕ) : homogeneousComponent d p ∈ C.submodule := by
  change ∃ q : MvPolynomial (↥C.freeVars) K, C.base * C.includeVariables q = p at hp
  obtain ⟨q, rfl⟩ := hp
  rw [homogeneousComponent_mul_of_homogeneous C.base_homogeneous]
  split
  · refine ⟨homogeneousComponent (d - C.baseDegree) q, ?_⟩
    change C.base * rename Subtype.val (homogeneousComponent (d - C.baseDegree) q) =
      C.base * homogeneousComponent (d - C.baseDegree) (rename Subtype.val q)
    rw [rename_homogeneousComponent]
  · exact C.submodule.zero_mem

/-- In the absence of eligible cones the endpoint is the starting degree. -/
theorem endpoint_eq_start_of_empty [Fintype ι] (s : ℕ) (cones : ι → Cone K n) (i : ℕ)
    (h : ∀ j, (cones j).dimension < i) : endpoint s cones i = s := by
  classical
  have hn (j : ι) : ¬ i ≤ (cones j).dimension := Nat.not_le.mpr (h j)
  simp [JointGeometry.GroebnerCones.endpoint, hn]

/-- A nonempty collection of eligible cones attains its maximum base degree. -/
theorem endpoint_attained [Fintype ι] (s : ℕ) (cones : ι → Cone K n) (i : ℕ)
    (h : ∃ j, i ≤ (cones j).dimension) :
    ∃ k, i ≤ (cones k).dimension ∧ endpoint s cones i = (cones k).baseDegree + 1 ∧
      ∀ j, i ≤ (cones j).dimension → (cones j).baseDegree ≤ (cones k).baseDegree := by
  classical
  let degrees := (Finset.univ.filter (fun j => i ≤ (cones j).dimension)).image
    (fun j => (cones j).baseDegree)
  have mem_degrees {d : ℕ} :
      d ∈ degrees ↔ ∃ j, i ≤ (cones j).dimension ∧ (cones j).baseDegree = d := by
    simp [degrees]
  obtain ⟨j, hj⟩ := h
  have hne : degrees.Nonempty := ⟨_, mem_degrees.mpr ⟨j, hj, rfl⟩⟩
  obtain ⟨k, hk, hdegree⟩ := mem_degrees.mp (degrees.max'_mem hne)
  refine ⟨k, hk, ?_, ?_⟩
  · change (if he : degrees.Nonempty then degrees.max' he + 1 else s) =
      (cones k).baseDegree + 1
    rw [dite_eq_left hne, hdegree]
  · intro l hl
    rw [hdegree]
    exact degrees.le_max' _ (mem_degrees.mpr ⟨l, hl, rfl⟩)

/-- No variable subset has dimension at least `n + 1`. -/
theorem endpoint_last [Fintype ι] (s : ℕ) (cones : ι → Cone K n) :
    endpoint s cones (n + 1) = s := by
  apply endpoint_eq_start_of_empty
  intro j
  have hj : (cones j).dimension ≤ n := by
    simpa [JointGeometry.GroebnerCones.Cone.dimension] using
      (cones j).freeVars.card_le_univ
  exact Nat.lt_succ_of_le hj

end JointGeometry.GEO02_D03_A07_Cones
