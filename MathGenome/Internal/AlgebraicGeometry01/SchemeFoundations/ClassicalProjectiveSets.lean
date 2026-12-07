import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalProjectiveSets
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveDehomogenization

namespace SchemeFoundations.ClassicalProjectiveSets

noncomputable section

universe u

open MvPolynomial
open ProjectiveDehomogenization (PolynomialRing Coordinates)
open Set

attribute [local instance] MvPolynomial.gradedAlgebra

export Specs.SchemeFoundations.ClassicalProjectiveSets (ProjectiveIdeal AffinePoint)

abbrev Point := @Specs.SchemeFoundations.ClassicalProjectiveSets.Point
abbrev project := @Specs.SchemeFoundations.ClassicalProjectiveSets.project
abbrev irrelevantIdeal := @Specs.SchemeFoundations.ClassicalProjectiveSets.irrelevantIdeal
abbrev zeroLocus := @Specs.SchemeFoundations.ClassicalProjectiveSets.zeroLocus
abbrev vanishingIdeal := @Specs.SchemeFoundations.ClassicalProjectiveSets.vanishingIdeal
abbrev saturation := @Specs.SchemeFoundations.ClassicalProjectiveSets.saturation
abbrev IsSaturated := @Specs.SchemeFoundations.ClassicalProjectiveSets.IsSaturated
abbrev coordinateOpen := @Specs.SchemeFoundations.ClassicalProjectiveSets.coordinateOpen
abbrev normalize := @Specs.SchemeFoundations.ClassicalProjectiveSets.normalize
abbrev chartCoordinates := @Specs.SchemeFoundations.ClassicalProjectiveSets.chartCoordinates
abbrev insertOne := @Specs.SchemeFoundations.ClassicalProjectiveSets.insertOne
abbrev chartPoint := @Specs.SchemeFoundations.ClassicalProjectiveSets.chartPoint
abbrev chartIdeal := @Specs.SchemeFoundations.ClassicalProjectiveSets.chartIdeal
abbrev chartCoordinateRing := @Specs.SchemeFoundations.ClassicalProjectiveSets.chartCoordinateRing

instance zariskiTopology (k : Type u) [Field k] (n : ℕ) : TopologicalSpace (Point k n) :=
  Specs.SchemeFoundations.ClassicalProjectiveSets.zariskiTopology k n

variable {k : Type u} [Field k] {n : ℕ}

theorem project_eq_iff (x y : Fin (n + 1) → k) (hx : x ≠ 0) (hy : y ≠ 0) :
    project x hx = project y hy ↔ ∃ a : kˣ, a • y = x :=
  Projectivization.mk_eq_mk_iff k x y hx hy

private theorem exists_unit_smul_project_rep (x : Fin (n + 1) → k) (hx : x ≠ 0) :
    ∃ a : kˣ, a • x = (project x hx).rep :=
  Projectivization.exists_smul_eq_mk_rep k x hx

theorem eval_smul {H : PolynomialRing k n} {d : ℕ} (hH : H.IsHomogeneous d)
    (a : k) (x : Fin (n + 1) → k) : eval (a • x) H = a ^ d * eval x H := by
  classical
  conv_lhs => rw [H.as_sum, map_sum]
  conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [eval_monomial, eval_monomial]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hH.degree_eq_sum_deg_support hs]
  ac_rfl

theorem irrelevantIdeal_isHomogeneous (k : Type u) [Field k] (n : ℕ) :
    (irrelevantIdeal k n).IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) k) := by
  apply Ideal.homogeneous_span
  rintro _ ⟨i, rfl⟩
  exact ⟨1, isHomogeneous_X k i⟩

private theorem le_evalKer_iff (J : ProjectiveIdeal k n) (x : Fin (n + 1) → k) :
    J.toIdeal ≤ RingHom.ker (eval x) ↔ ∀ (H : PolynomialRing k n) (d : ℕ),
      H ∈ J → H.IsHomogeneous d → eval x H = 0 := by
  refine ⟨fun h _ _ hJ _ ↦ h hJ, ?_⟩
  intro h
  obtain ⟨s, hs⟩ := (Ideal.IsHomogeneous.iff_exists _ _).mp J.isHomogeneous
  rw [hs, Ideal.span_le]
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨d, hd⟩ := f.property
  have hmem : (f : PolynomialRing k n) ∈ J.toIdeal := by
    rw [hs]
    exact Ideal.subset_span ⟨f, hf, rfl⟩
  exact h f d hmem hd

theorem mem_zeroLocus_iff {J : ProjectiveIdeal k n} {p : Point k n} :
    p ∈ zeroLocus J ↔ ∀ (H : PolynomialRing k n) (d : ℕ),
      H ∈ J → H.IsHomogeneous d → eval p.rep H = 0 :=
  le_evalKer_iff J p.rep

theorem mem_zeroLocus_mk {J : ProjectiveIdeal k n} (x : Fin (n + 1) → k) (hx : x ≠ 0) :
    project x hx ∈ zeroLocus J ↔ ∀ H ∈ J, eval x H = 0 := by
  change J.toIdeal ≤ RingHom.ker (eval (project x hx).rep) ↔ J.toIdeal ≤ RingHom.ker (eval x)
  rw [le_evalKer_iff, le_evalKer_iff]
  obtain ⟨a, ha⟩ := exists_unit_smul_project_rep x hx
  have he (H : PolynomialRing k n) (d : ℕ) (hd : H.IsHomogeneous d) :
      eval (project x hx).rep H = 0 ↔ eval x H = 0 := by
    rw [← ha, Units.smul_def, eval_smul hd, mul_eq_zero]
    exact or_iff_right (pow_ne_zero _ a.ne_zero)
  exact ⟨fun h H d hH hd ↦ (he H d hd).mp (h H d hH hd),
    fun h H d hH hd ↦ (he H d hd).mpr (h H d hH hd)⟩

theorem mem_vanishingIdeal_iff {W : Set (Point k n)} {H : PolynomialRing k n} {d : ℕ}
    (hH : H.IsHomogeneous d) :
    H ∈ vanishingIdeal W ↔ ∀ p ∈ W, eval p.rep H = 0 := by
  constructor
  · intro h p hp
    have hle : (vanishingIdeal W).toIdeal ≤ RingHom.ker (eval p.rep) := by
      apply Ideal.span_le.mpr
      intro f hf
      exact hf.2 p hp
    exact hle h
  · intro h
    exact Ideal.subset_span ⟨⟨d, hH⟩, h⟩

@[simp] theorem zeroLocus_top : zeroLocus (⊤ : ProjectiveIdeal k n) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have h : (1 : PolynomialRing k n) ∈ RingHom.ker (eval p.rep) := hp (by simp)
  simp at h

theorem zeroLocus_mul (J K : ProjectiveIdeal k n) :
    zeroLocus (J * K) = zeroLocus J ∪ zeroLocus K := by
  ext p
  change J.toIdeal * K.toIdeal ≤ RingHom.ker (eval p.rep) ↔
    J.toIdeal ≤ RingHom.ker (eval p.rep) ∨ K.toIdeal ≤ RingHom.ker (eval p.rep)
  constructor
  · intro h
    by_cases hJ : J.toIdeal ≤ RingHom.ker (eval p.rep)
    · exact Or.inl hJ
    · right
      have ⟨a, ha, hfa⟩ : ∃ a ∈ J.toIdeal, a ∉ RingHom.ker (eval p.rep) := by
        by_contra! h'
        exact hJ h'
      intro b hb
      have hzero := RingHom.mem_ker.mp (Ideal.mul_le.mp h a ha b hb)
      rw [map_mul, mul_eq_zero] at hzero
      exact RingHom.mem_ker.mpr (hzero.resolve_left (fun he ↦ hfa (RingHom.mem_ker.mpr he)))
  · rintro (h | h)
    · exact Ideal.mul_le_left.trans h
    · exact Ideal.mul_le_right.trans h

theorem zeroLocus_iSup {ι : Sort*} (J : ι → ProjectiveIdeal k n) :
    zeroLocus (⨆ j, J j) = ⋂ j, zeroLocus (J j) := by
  ext p
  change (⨆ j, J j).toIdeal ≤ RingHom.ker (eval p.rep) ↔ _
  simp only [HomogeneousIdeal.toIdeal_iSup, iSup_le_iff, Set.mem_iInter]
  rfl

theorem isClosed_iff (W : Set (Point k n)) :
    IsClosed W ↔ ∃ J : ProjectiveIdeal k n, W = zeroLocus J := by
  constructor
  · intro h
    have aux {U : Set (Point k n)}
        (hU : TopologicalSpace.GenerateOpen
          {V | ∃ J : ProjectiveIdeal k n, V = (zeroLocus J)ᶜ} U) :
        ∃ J : ProjectiveIdeal k n, Uᶜ = zeroLocus J := by
      induction hU with
      | basic U hU =>
        obtain ⟨J, rfl⟩ := hU
        exact ⟨J, compl_compl _⟩
      | univ =>
        exact ⟨⊤, by simp⟩
      | inter U V _ _ ihU ihV =>
        obtain ⟨J, hJ⟩ := ihU
        obtain ⟨K, hK⟩ := ihV
        exact ⟨J * K, by rw [compl_inter, hJ, hK, zeroLocus_mul]⟩
      | sUnion S _ ih =>
        choose J hJ using fun U : S ↦ ih U U.property
        refine ⟨⨆ U : S, J U, ?_⟩
        rw [zeroLocus_iSup, Set.sUnion_eq_iUnion, Set.compl_iUnion]
        exact Set.iInter_congr hJ
    simpa using aux h.isOpen_compl
  · rintro ⟨J, rfl⟩
    exact ⟨TopologicalSpace.isOpen_generateFrom_of_mem ⟨J, rfl⟩⟩

theorem mem_saturation_iff {J : Ideal (PolynomialRing k n)} {a : PolynomialRing k n} :
    a ∈ saturation J ↔ ∃ N : ℕ, ∀ b ∈ irrelevantIdeal k n ^ N, b * a ∈ J := by
  let colons (N : ℕ) : Ideal (PolynomialRing k n) :=
    Submodule.colon J (↑(irrelevantIdeal k n ^ N) : Set (PolynomialRing k n))
  have hmono : Monotone colons :=
    fun _ _ h ↦ Submodule.colon_mono le_rfl (Ideal.pow_le_pow_right h)
  change a ∈ (⨆ N, colons N) ↔ _
  rw [Submodule.mem_iSup_of_directed colons hmono.directed_le]
  simp only [colons, Submodule.mem_colon, SetLike.mem_coe, smul_eq_mul, mul_comm a]

theorem isOpen_coordinateOpen (i : Fin (n + 1)) : IsOpen (coordinateOpen (k := k) i) := by
  let J : ProjectiveIdeal k n :=
    ⟨Ideal.span {X i}, Ideal.homogeneous_span _ _ (by
      intro f hf
      rw [Set.mem_singleton_iff] at hf
      exact ⟨1, hf ▸ isHomogeneous_X k i⟩)⟩
  have h : coordinateOpen (k := k) i = (zeroLocus J)ᶜ := by
    ext p
    change p.rep i ≠ 0 ↔ ¬(Ideal.span {X i} ≤ RingHom.ker (eval p.rep))
    simp
  rw [h]
  exact ((isClosed_iff _).2 ⟨J, rfl⟩).isOpen_compl

theorem mem_coordinateOpen_mk (i : Fin (n + 1)) (x : Fin (n + 1) → k) (hx : x ≠ 0) :
    project x hx ∈ coordinateOpen i ↔ x i ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_unit_smul_project_rep x hx
  change (project x hx).rep i ≠ 0 ↔ x i ≠ 0
  rw [← ha, Units.smul_def, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff]
  simp [a.ne_zero]

theorem exists_mem_coordinateOpen (p : Point k n) : ∃ i, p ∈ coordinateOpen i := by
  by_contra! h
  apply p.rep_nonzero
  funext i
  exact not_ne_iff.mp (h i)

theorem normalize_mk (i : Fin (n + 1)) (x : Fin (n + 1) → k) (hx : x ≠ 0)
    (j : Fin (n + 1)) :
    normalize i (project x hx) j = x j / x i := by
  obtain ⟨a, ha⟩ := exists_unit_smul_project_rep x hx
  change (project x hx).rep j / (project x hx).rep i = x j / x i
  simp only [← ha, Units.smul_def, Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ a.ne_zero

theorem normalize_at {i : Fin (n + 1)} {p : Point k n} (hp : p ∈ coordinateOpen i) :
    normalize i p i = 1 :=
  div_self hp

private theorem tuple_ne_zero_of_coord_eq_one {i : Fin (n + 1)} {x : Fin (n + 1) → k}
    (hx : x i = 1) : x ≠ 0 := by
  intro h
  simp [h] at hx

private theorem project_normalize (i : Fin (n + 1)) (p : Point k n)
    (h : normalize i p ≠ 0) : project (normalize i p) h = p := by
  calc
    project (normalize i p) h = project p.rep p.rep_nonzero := by
      refine (Projectivization.mk_eq_mk_iff' k _ _ _ _).2 ⟨(p.rep i)⁻¹, ?_⟩
      funext j
      change (p.rep i)⁻¹ * p.rep j = p.rep j / p.rep i
      rw [div_eq_mul_inv, mul_comm]
    _ = p := p.mk_rep

theorem normalizedRepresentative {i : Fin (n + 1)} {p : Point k n} (hp : p ∈ coordinateOpen i) :
    ∃! x : Fin (n + 1) → k, x i = 1 ∧ ∃ hx : x ≠ 0, project x hx = p := by
  have h := tuple_ne_zero_of_coord_eq_one (normalize_at hp)
  refine ⟨normalize i p, ⟨normalize_at hp, h, project_normalize i p h⟩, ?_⟩
  rintro x ⟨hxi, hx, hpx⟩
  funext j
  rw [← hpx, normalize_mk, hxi, div_one]

@[simp] theorem insertOne_self (i : Fin (n + 1)) (t : AffinePoint k i) :
    insertOne i t i = 1 := by
  simp [Specs.SchemeFoundations.ClassicalProjectiveSets.insertOne]

@[simp] theorem insertOne_of_ne {i j : Fin (n + 1)} (t : AffinePoint k i) (hj : j ≠ i) :
    insertOne i t j = t ⟨j, hj⟩ := by
  simp [Specs.SchemeFoundations.ClassicalProjectiveSets.insertOne, hj]

theorem chartPoint_mem (i : Fin (n + 1)) (t : AffinePoint k i) :
    chartPoint i t ∈ coordinateOpen i := by
  change project (insertOne i t) _ ∈ coordinateOpen i
  rw [mem_coordinateOpen_mk]
  simp

theorem chartCoordinates_chartPoint {i : Fin (n + 1)} (t : AffinePoint k i)
    (h : chartPoint i t ∈ coordinateOpen i) : chartCoordinates i ⟨chartPoint i t, h⟩ = t := by
  funext j
  change normalize i (project (insertOne i t) _) j.1 = t j
  rw [normalize_mk]
  simp [j.property]

theorem chartPoint_chartCoordinates {i : Fin (n + 1)} (p : coordinateOpen (k := k) i) :
    chartPoint i (chartCoordinates i p) = p.1 := by
  have h : insertOne i (chartCoordinates i p) = normalize i p.1 := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [normalize_at p.2]
    · rw [insertOne_of_ne _ hj]
      rfl
  have hn := tuple_ne_zero_of_coord_eq_one (normalize_at p.2)
  calc
    chartPoint i (chartCoordinates i p) = project (normalize i p.1) hn := by
      refine (Projectivization.mk_eq_mk_iff' k _ _ _ _).2 ⟨1, ?_⟩
      simpa using h.symm
    _ = p.1 := project_normalize i p.1 hn

theorem eval_dehomogenize (i : Fin (n + 1)) (t : AffinePoint k i) (H : PolynomialRing k n) :
    eval t (ProjectiveDehomogenization.dehomogenize k i H) = eval (insertOne i t) H := by
  have h : (aeval t : Coordinates k i →ₐ[k] k).comp
      (ProjectiveDehomogenization.dehomogenize k i) = aeval (insertOne i t) := by
    ext j
    simp only [AlgHom.comp_apply, ProjectiveDehomogenization.dehomogenize_X, aeval_X]
    by_cases hj : j = i
    · simp [Specs.SchemeFoundations.ProjectiveDehomogenization.coordinate, hj]
    · simp [Specs.SchemeFoundations.ProjectiveDehomogenization.coordinate, hj]
  exact DFunLike.congr_fun h H

end

end SchemeFoundations.ClassicalProjectiveSets
