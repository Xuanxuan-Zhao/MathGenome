import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvTwoVariableObservable
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvTwoVariableLattice
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvExtension
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace LocalUniformity.InvTwoVariableObservable

open InvTwoVariableSpec InvTagsSpec GradedSpec InvMultidegreeDataSpec
open InvRankDataSpec.Filtration InvTwoVariableLattice
open InvSizeSpec InvExtensionSpec InvTwoVariableLatticeSpec InvTwoVariableObservableSpec

open private shear_properties from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvTwoVariableLattice

noncomputable section

universe u v

theorem cutoff_bounds (a x : ℝ) : 0 ≤ cutoff a x ∧ cutoff a x ≤ 1 := by
  unfold cutoff
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem cutoff_lipschitz (a : ℝ) : LipschitzWith 8 (cutoff a) := by
  have hleft : LipschitzWith 8 (fun x : ℝ => 8 * (x - a) - 1) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq,
      show 8 * (x - a) - 1 - (8 * (y - a) - 1) = 8 * (x - y) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
    norm_num
  have hright : LipschitzWith 8 (fun x : ℝ => 7 - 8 * (x - a)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq,
      show 7 - 8 * (x - a) - (7 - 8 * (y - a)) = -8 * (x - y) by ring,
      abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
    norm_num
  unfold cutoff
  convert ((hleft.min hright).const_min 1).const_max 0 using 1
  exact (max_self _).symm

theorem cutoff_zero (a x : ℝ) (hx : x ≤ a + 1 / 8 ∨ a + 7 / 8 ≤ x) :
    cutoff a x = 0 := by
  apply max_eq_left
  apply (min_le_right _ _).trans
  rcases hx with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem cutoff_one (a x : ℝ) (hx : x ∈ Set.Icc (a + 1/4) (a + 3/4)) :
    cutoff a x = 1 := by
  have hl := hx.1
  have hu := hx.2
  unfold cutoff
  rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right (by norm_num)]

theorem representative_mem (a x : ℝ) : representative a x ∈ Set.Ico a (a + 1) := by
  exact ⟨by unfold representative; linarith [Int.fract_nonneg (x-a)],
    by unfold representative; linarith [Int.fract_lt_one (x-a)]⟩

theorem representative_eq_sub_floor (a x : ℝ) :
    representative a x = x - (⌊x - a⌋ : ℝ) := by
  unfold representative Int.fract
  ring

theorem representative_eq_self {a x : ℝ} (hx : x ∈ Set.Ico a (a + 1)) :
    representative a x = x := by
  unfold representative
  rw [Int.fract_eq_self.mpr ⟨sub_nonneg.mpr hx.1, by linarith [hx.2]⟩]
  ring

theorem selected_chart (lo hi x : ℝ) (hlen : hi - lo ≤ 1 / 20)
    (hx : x ∈ Set.Icc lo hi) (hx' : x ∈ Set.Icc 0 1) :
    x ∈ Set.Icc (chartLower lo hi + 1 / 4) (chartLower lo hi + 3 / 4) := by
  obtain ⟨hl, hu⟩ := hx
  obtain ⟨h0, h1⟩ := hx'
  unfold chartLower
  constructor
  · have h := max_le (show (0 : ℝ) ≤ x + 1 / 4 by linarith)
      ((min_le_right 1 ((lo + hi) / 2)).trans (show (lo + hi) / 2 ≤ x + 1 / 4 by linarith))
    linarith
  · have h : x - 1 / 4 ≤ max 0 (min 1 ((lo + hi) / 2)) := le_max_of_le_right (le_min (show x - 1 / 4 ≤ (1 : ℝ) by linarith)
      (show x - 1 / 4 ≤ (lo + hi) / 2 by linarith))
    linarith

theorem cutoff_properties : cutoffStatement := by
  refine ⟨cutoff_bounds, cutoff_lipschitz, cutoff_zero, ?_⟩
  intro lo hi x hlen hx hx'
  have hm := selected_chart lo hi x hlen hx hx'
  refine ⟨hm, representative_eq_self ⟨by linarith [hm.1], by linarith [hm.2]⟩,
    cutoff_one _ _ hm⟩

theorem tagged_coordinates_injective
    {N : NilpotentLieGroup.{u,v}} {t : ℕ} {F : FilteredLieGroup N t}
    {L : Filtration N (totalDegreeSet 2 t)}
    {b : ComponentBases L} {q : ℕ} (G : GridModel b q (squareZeroSupport : Set _))
    {g g' : G.group.G} {U V : PositiveLayers F}
    (hg : HasTwoTagCoordinates G g U V) (hg' : HasTwoTagCoordinates G g' U V) :
    g = g' := by
  apply (Bch.diffeomorphism G.group).2.1.injective
  apply G.coordinates.symm.injective
  apply Subtype.ext
  funext a
  by_cases ha : index a ∈ squareZeroSupport
  · apply Subtype.ext
    exact (hg a (tag_layer a) (tag_layer_degree a) ha).trans
      (hg' a (tag_layer a) (tag_layer_degree a) ha).symm
  · rw [off_support_zero _ a ha, off_support_zero _ a ha]


section Quotient

variable {N : NilpotentLieGroup.{u,v}} {t m C : ℕ} {A : ℝ}
  {F : FilteredLieGroup N t} {L : Filtration N (totalDegreeSet 2 t)}
  {b : ComponentBases L} {q : ℕ}
  {G : GridModel b q (squareZeroSupport : Set _)}
  (H : SemidirectModel (F := F) G m A C)

private theorem tagExp_zero : H.tagExp 0 = 1 := by
  apply Subtype.ext
  rw [H.exp_tag]
  change H.group.exp (H.coordinates 0) = 1
  rw [map_zero]
  exact (ExpDerivative.exponential H.group).1.1

theorem integer_shift_mem_lattice (x : Fin m → ℝ)
    (hx : ∀ j, ∃ k : ℤ, x j = (k : ℝ)) :
    H.T (Multiplicative.ofAdd x) ∈ H.space.lattice := by
  have hz := (H.lattice_coordinates x 0).mpr
    ⟨hx, fun _ _ => ⟨0, by simp⟩, fun _ _ _ => ⟨0, by simp⟩, fun _ _ => ⟨0, by simp⟩⟩
  rwa [H.split_apply, tagExp_zero H, OneMemClass.coe_one, mul_one] at hz

/-- Multiplication in T-left coordinates. In a left radial step only the
old shift coordinate is needed to compute the new tag displacement. -/
theorem multiply_split (x y : Fin m → ℝ) (g g' : H.tagGroup) :
    H.split (x,g) * H.split (y,g') =
      H.split (x+y, H.tagExp (shear y (H.tagExp.symm g)) * g') := by
  simp only [H.split_apply, Subgroup.coe_mul, H.conjugation, Equiv.apply_symm_apply]
  have ht : H.T (Multiplicative.ofAdd (x+y)) =
      H.T (Multiplicative.ofAdd x) * H.T (Multiplicative.ofAdd y) :=
    map_mul H.T _ _
  rw [ht]
  group

/-- Changing the representative of the T coordinate by an integer right
translation sends the tag coordinate through the shear. -/
theorem reduce_shift_coset (x y : Fin m → ℝ) (U : TaggedCoordinates F m)
    (hxy : ∀ j, ∃ k : ℤ, y j - x j = (k : ℝ)) :
    (QuotientGroup.mk ((H.tagExp U : H.group.G) * H.T (Multiplicative.ofAdd x)) :
      H.space.Quotient) =
      QuotientGroup.mk (H.split (y, H.tagExp (shear y U))) := by
  have hz := integer_shift_mem_lattice H (y - x) hxy
  have hT : H.T (Multiplicative.ofAdd x) * H.T (Multiplicative.ofAdd (y - x)) =
      H.T (Multiplicative.ofAdd y) := by
    rw [← map_mul]
    congr 1
    exact congrArg Multiplicative.ofAdd (by abel : x + (y - x) = y)
  have h := QuotientGroup.mk_mul_of_mem
    ((H.tagExp U : H.group.G) * H.T (Multiplicative.ofAdd x)) hz
  rw [mul_assoc, hT] at h
  rw [H.split_apply, H.conjugation]
  simpa only [← mul_assoc, mul_inv_cancel, one_mul] using h.symm

private theorem normalize_chart (a x : Fin m → ℝ) (g : H.tagGroup) :
    ∃ g' : H.tagGroup,
      (QuotientGroup.mk (H.split (x,g)) : H.space.Quotient) =
        QuotientGroup.mk (H.split ((fun j => representative (a j) (x j)),g')) := by
  let y := fun j => representative (a j) (x j)
  let U := shear (-x) (H.tagExp.symm g)
  have hs : shear x U = H.tagExp.symm g := by
    have h := shear_properties x (-x) (H.tagExp.symm g)
    exact h.2.1.symm.trans (by simpa only [add_neg_cancel] using h.1)
  have hx := reduce_shift_coset H x x U (fun j => ⟨0, by simp⟩)
  have hy := reduce_shift_coset H x y U (fun j => ⟨-⌊x j - a j⌋, by
    dsimp [y]
    rw [representative_eq_sub_floor, Int.cast_neg]
    ring⟩)
  rw [hs, Equiv.apply_symm_apply] at hx
  exact ⟨_, hx.symm.trans hy⟩

private theorem chart_surjective (a : Fin m → ℝ) (z : H.space.Quotient) :
    ∃ (x : Fin m → ℝ) (g : H.tagGroup), (∀ j, x j ∈ Set.Ico (a j) (a j + 1)) ∧
      QuotientGroup.mk (H.split (x,g)) = z := by
  refine Quotient.inductionOn z fun p => ?_
  obtain ⟨⟨x,g⟩,rfl⟩ := H.split.surjective p
  obtain ⟨g',he⟩ := normalize_chart H a x g
  exact ⟨_,g',fun j => representative_mem (a j) (x j),he.symm⟩

/-- Two representatives in the same unit chart have the same base
coordinate, and their tag coordinates project to the same base coset. -/
private theorem chart_unique (a x y : Fin m → ℝ) (g g' : H.tagGroup)
    (hx : ∀ j, x j ∈ Set.Ico (a j) (a j + 1))
    (hy : ∀ j, y j ∈ Set.Ico (a j) (a j + 1))
    (he : (QuotientGroup.mk (H.split (x,g)) : H.space.Quotient) =
      QuotientGroup.mk (H.split (y,g'))) :
    x = y ∧ (QuotientGroup.mk (H.projection g) : G.space.Quotient) =
      QuotientGroup.mk (H.projection g') := by
  have hm := QuotientGroup.eq.mp he
  have hconj : (H.T (Multiplicative.ofAdd (y - x)))⁻¹ *
        (g : H.group.G)⁻¹ * H.T (Multiplicative.ofAdd (y - x)) ∈ H.tagGroup := by
    let U := H.tagExp.symm (g⁻¹)
    have h := H.conjugation (y - x) U
    rw [show (H.tagExp U : H.group.G) = (g : H.group.G)⁻¹ by
      change ((H.tagExp (H.tagExp.symm (g⁻¹)) : H.tagGroup) : H.group.G) = _
      simp] at h
    exact h ▸ (H.tagExp (shear (y - x) U)).property
  let k : H.tagGroup := ⟨_, hconj⟩
  have hT : (H.T (Multiplicative.ofAdd x))⁻¹ * H.T (Multiplicative.ofAdd y) =
      H.T (Multiplicative.ofAdd (y - x)) := by
    rw [← map_inv, ← map_mul]
    congr 1
    exact congrArg Multiplicative.ofAdd (neg_add_eq_sub x y)
  have heq : (H.split (x,g))⁻¹ * H.split (y,g') = H.split (y-x,k*g') := by
    rw [H.split_apply, H.split_apply, H.split_apply, mul_inv_rev]
    simp only [Subgroup.coe_mul, k]
    calc
      _ = (g : H.group.G)⁻¹ *
          ((H.T (Multiplicative.ofAdd x))⁻¹ * H.T (Multiplicative.ofAdd y)) *
          (g' : H.group.G) := by group
      _ = _ := by rw [hT]; group
  rw [heq] at hm
  have hi := ((H.lattice_coordinates (y - x) (H.tagExp.symm (k*g'))).mp
    (by simpa only [Equiv.apply_symm_apply] using hm)).1
  have hxy : x = y := by
    funext j
    obtain ⟨z, hz⟩ := hi j
    have hxj := hx j
    have hyj := hy j
    change y j - x j = (z : ℝ) at hz
    have h1 : (-1 : ℝ) < (z : ℝ) := by linarith [hxj.2, hyj.1]
    have h2 : (z : ℝ) < 1 := by linarith [hxj.1, hyj.2]
    have h1' : (-1 : ℤ) < z := by exact_mod_cast h1
    have h2' : z < (1 : ℤ) := by exact_mod_cast h2
    have hz0 : z = 0 := by omega
    simpa [hz0, sub_eq_zero, eq_comm] using hz
  subst y
  refine ⟨rfl, QuotientGroup.eq.mpr ?_⟩
  rw [H.split_apply, H.split_apply] at he
  have hh : (g⁻¹ * g' : H.tagGroup) ∈ H.space.lattice.subgroupOf H.tagGroup := by
    have hmem := QuotientGroup.eq.mp he
    change (g : H.group.G)⁻¹ * (g' : H.group.G) ∈ H.space.lattice
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hmem
  simpa only [Subgroup.mem_comap, map_mul, map_inv] using H.projection_lattice hh

/-- The chart formula descends globally, since all chart representatives of
one coset give the same projected coset. -/
theorem exists_chart_observable (a : Fin m → ℝ) (f : G.space.Quotient → ℂ) :
    ∃ O : H.space.Quotient → ℂ,
      ∀ x (g : H.tagGroup), (∀ j, x j ∈ Set.Ico (a j) (a j + 1)) →
        O (QuotientGroup.mk (H.split (x,g))) =
          (∏ j, (cutoff (a j) (x j) : ℂ)) * f (QuotientGroup.mk (H.projection g)) := by
  choose x g hx he using fun z => chart_surjective H a z
  refine ⟨fun z => (∏ j, (cutoff (a j) (x z j) : ℂ)) *
    f (QuotientGroup.mk (H.projection (g z))), ?_⟩
  intro y v hy
  let z : H.space.Quotient := QuotientGroup.mk (H.split (y,v))
  obtain ⟨hxy, hgv⟩ := chart_unique H a (x z) y (g z) v (hx z) hy (he z)
  dsimp only
  change (∏ j, (cutoff (a j) (x z j) : ℂ)) * f (QuotientGroup.mk (H.projection (g z))) = _
  rw [hxy, hgv]

/-- The cutoff does not increase the supremum bound of a coordinate test. -/
theorem chart_observable_bound (a : Fin m → ℝ) (f : G.space.Quotient → ℂ)
    (O : H.space.Quotient → ℂ) (B : ℝ) (hB : ∀ z, ‖f z‖ ≤ B)
    (hO : ∀ x (g : H.tagGroup), (∀ j, x j ∈ Set.Ico (a j) (a j + 1)) →
      O (QuotientGroup.mk (H.split (x,g))) =
        (∏ j, (cutoff (a j) (x j) : ℂ)) * f (QuotientGroup.mk (H.projection g))) :
    ∀ z, ‖O z‖ ≤ B := by
  intro z
  obtain ⟨x,g,hx,rfl⟩ := chart_surjective H a z
  rw [hO _ _ hx, norm_mul, norm_prod]
  have hm : (∏ j, ‖(cutoff (a j) (x j) : ℂ)‖) ≤ 1 := by
    apply Finset.prod_le_one₀ (fun j _ => norm_nonneg _)
    intro j _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutoff_bounds _ _).1]
    exact (cutoff_bounds _ _).2
  exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans (by simpa using hB _)

/-- On the selected shifts the product of the cutoffs equals one. -/
theorem chart_observable_agrees (lo hi x : Fin m → ℝ) (U : TaggedCoordinates F m)
    (f : G.space.Quotient → ℂ) (O : H.space.Quotient → ℂ)
    (hO : ∀ y (g : H.tagGroup), (∀ j, y j ∈ Set.Ico (chartLower (lo j) (hi j))
      (chartLower (lo j) (hi j) + 1)) →
      O (QuotientGroup.mk (H.split (y,g))) =
        (∏ j, (cutoff (chartLower (lo j) (hi j)) (y j) : ℂ)) *
          f (QuotientGroup.mk (H.projection g)))
    (hlen : ∀ j, hi j - lo j ≤ 1 / 20)
    (hx : ∀ j, Int.fract (x j) ∈ Set.Icc (lo j) (hi j)) :
    O (QuotientGroup.mk ((H.tagExp U : H.group.G) * H.T (Multiplicative.ofAdd x))) =
      f (QuotientGroup.mk (H.projection (H.tagExp (shear (fun j => Int.fract (x j)) U)))) := by
  let y := fun j => Int.fract (x j)
  have hxy : ∀ j, ∃ k : ℤ, y j - x j = (k : ℝ) := fun j => ⟨-⌊x j⌋, by
    dsimp [y]
    rw [Int.fract, Int.cast_neg]
    ring⟩
  have hw j := selected_chart (lo j) (hi j) (y j) (hlen j) (hx j)
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  rw [reduce_shift_coset H x y U hxy, hO y _ (fun j =>
    ⟨by linarith [(hw j).1], by linarith [(hw j).2]⟩)]
  simp only [fun j => cutoff_one _ _ (hw j), Complex.ofReal_one, Finset.prod_const_one, one_mul]
  rfl

open InvMultidegreeDataSpec in
/-- Only the last coefficient of the e₀ tag survives in bidegree (1,t). -/
theorem top_coordinates {x : Fin m → ℝ} {U : TaggedCoordinates F m}
    (ht : 0 < t) (hZ : H.coordinates (x,U) ∈ H.filtration.layer (bidegree 1 t)) :
    x = 0 ∧ U.1 = 0 ∧ U.2.1 = 0 ∧ ∀ i, i.val + 1 < t → U.2.2 i = 0 := by
  obtain ⟨hx, hu, hv⟩ := (H.layer_coordinates 1 t x U).mp hZ
  refine ⟨hx (.inr ht), funext (fun i => (hu i (.inl Nat.one_pos)).1),
    funext (fun j => funext (fun i => (hu i (.inl Nat.one_pos)).2 j)), ?_⟩
  exact fun i hi => hv i (.inr hi)

private theorem gradedBracket_zero_left {U V : PositiveLayers F}
    (hU : ∀ j, j.val + 1 < t → U j = 0) (i : Fin t) :
    gradedBracket U V i = 0 := by
  unfold gradedBracket
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k _
  split_ifs with hjk
  · rw [hU j (by omega), Submodule.coe_zero, zero_lie]
  · rfl

@[simp] private theorem gradedBracket_zero {V : PositiveLayers F} (i : Fin t) :
    gradedBracket (0 : PositiveLayers F) V i = 0 :=
  gradedBracket_zero_left (fun _ _ => rfl) i

theorem top_central (ht : 0 < t) (Z : H.filtration.layer (bidegree 1 t))
    (X : H.group.Algebra) : ⁅(Z : H.group.Algebra), X⁆ = 0 := by
  have hZ := Z.property
  generalize h : (Z : H.group.Algebra) = z at *
  obtain ⟨⟨x, U⟩, rfl⟩ := H.coordinates.surjective z
  obtain ⟨⟨y, V⟩, rfl⟩ := H.coordinates.surjective X
  obtain ⟨hx, hU, hV, hlast⟩ := top_coordinates H ht hZ
  apply H.coordinates.symm.injective
  rw [map_zero]
  obtain ⟨hw, hc⟩ := H.bracket_coordinates x y U V
  apply Prod.ext hw
  refine Prod.ext (funext (fun i => Subtype.ext ?_)) (Prod.ext
    (funext (fun j => funext (fun i => Subtype.ext ?_)))
    (funext (fun i => Subtype.ext ?_)))
  · rw [(hc i).1, hU]
    simp
  · rw [(hc i).2.1, hU, hV]
    simp
  · rw [(hc i).2.2, hU, hV, hx, gradedBracket_zero_left hlast]
    simp

open private logFunctions logFunctions_bch from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti

private theorem monomial_log_mem {P : NilpotentLieGroup.{u,v}} {r : ℕ}
    {D : DegreeSet r} (J : Filtration P D) (α : Fin r → ℕ) (hα : α ∈ D.indices)
    (X : P.Algebra) (hX : X ∈ J.layer α) :
    (fun x => InvPolySpec.monomial α x • X) ∈ logFunctions J := by
  classical
  let a : InvPolySpec.MultiIndex r D.bound := ⟨α, D.totalDegree_le _ hα⟩
  let p : Trajectory J := ⟨fun i => if i = a then X else 0, by
    intro i
    by_cases hi : i = a
    · subst i
      split_ifs with he
      · exact hX
      · exact (he rfl).elim
    · simp [hi]⟩
  refine ⟨p, ?_⟩
  funext x
  unfold Trajectory.logPolynomial
  rw [Finset.sum_eq_single a]
  · dsimp only [p]
    rw [ite_eq_left (Eq.refl a)]
  · intro i _ hi
    simp [p, hi]
  · simp

private theorem monomial_bidegree (a b : ℕ) (x : Fin 2 → ℝ) :
    InvPolySpec.monomial (bidegree a b) x = x 0 ^ a * x 1 ^ b := by
  simp [InvPolySpec.monomial, bidegree, Fin.prod_univ_two]

private theorem bidegree_mem {t a b : ℕ} (ha : a ≤ 1) (hb : b ≤ t) :
    bidegree a b ∈ (tupleDegreeSet (bidegree 1 t)).indices := by
  change bidegree a b ≤ bidegree 1 t
  intro j
  fin_cases j <;> simpa [bidegree]

/-- The product of the n-polynomial in the tagged group and the linear
T trajectory has the bidegree in the source, even for unbounded coefficients. -/
theorem adapted_trajectory (base : PositiveLayers F) (amp : Fin m → PositiveLayers F)
    (β : Fin m → ℝ) :
    ∃ p : Trajectory H.filtration, ∀ h n : ℝ,
      p.eval ![h,n] = (H.tagExp (fun i => n ^ (i.val + 1) • base i,
        fun j i => n ^ (i.val + 1) • amp j i, 0) : H.group.G) *
        H.T (Multiplicative.ofAdd (fun j => β j * h)) := by
  classical
  let single (i : Fin t) : TaggedCoordinates F m :=
    (fun k => if k = i then base k else 0,
      fun j k => if k = i then amp j k else 0, 0)
  have hsingle (i : Fin t) : H.coordinates (0,single i) ∈
      H.filtration.layer (bidegree 0 (i.val + 1)) := by
    apply (H.layer_coordinates 0 (i.val + 1) _ _).mpr
    refine ⟨fun _ => rfl, ?_, fun _ _ => rfl⟩
    intro k hk
    have hki : k ≠ i := by rcases hk with hk | hk <;> (intro he; subst k; omega)
    simp [single, hki]
  have hT : H.coordinates (β,0) ∈ H.filtration.layer (bidegree 1 0) := by
    apply (H.layer_coordinates 1 0 _ _).mpr
    refine ⟨?_, fun _ _ => ⟨rfl, fun _ => rfl⟩, fun _ _ => rfl⟩
    omega
  let f (z : Fin 2 → ℝ) := H.coordinates (0, (fun i => z 1 ^ (i.val+1) • base i,
    fun j i => z 1 ^ (i.val+1) • amp j i, 0))
  let g (z : Fin 2 → ℝ) := H.coordinates (fun j => β j * z 0, 0)
  have hf : f ∈ logFunctions H.filtration := by
    have hsum : (∑ i : Fin t, fun z => InvPolySpec.monomial (bidegree 0 (i.val + 1)) z •
        H.coordinates (0,single i)) ∈ logFunctions H.filtration :=
      Submodule.sum_mem _ (fun i _ =>
        monomial_log_mem _ _ (bidegree_mem (by omega) (Nat.succ_le_of_lt i.isLt)) _ (hsingle i))
    refine (show _ = f from ?_) ▸ hsum
    funext z
    rw [Finset.sum_apply]
    simp only [monomial_bidegree, pow_zero, one_mul, ← map_smul, ← map_sum]
    apply congrArg H.coordinates
    apply Prod.ext
    · simp [Prod.fst_sum]
    · refine Prod.ext (funext (fun i => ?_)) (Prod.ext (funext (fun j => funext (fun i => ?_))) ?_)
      · simp [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, single, smul_ite]
      · simp [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, single, smul_ite]
      · simp [Prod.snd_sum, single]
  have hg : g ∈ logFunctions H.filtration := by
    have hm := monomial_log_mem H.filtration (bidegree 1 0)
      (bidegree_mem le_rfl (Nat.zero_le t)) _ hT
    refine (show _ = g from ?_) ▸ hm
    funext z
    simp only [monomial_bidegree, pow_one, pow_zero, mul_one, ← map_smul, g]
    congr 1
    refine Prod.ext (funext (fun j => ?_)) (by simp)
    change z 0 * β j = β j * z 0
    exact mul_comm _ _
  obtain ⟨p, hp⟩ := logFunctions_bch (t + 1) hf hg
  refine ⟨p, fun h n => ?_⟩
  rw [Trajectory.eval, congrFun hp]
  rw [H.exp_tag, H.exp_T]
  apply (Bch.diffeomorphism H.group).2.1.injective
  rw [(Bch.diffeomorphism H.group).1, Bch.coordinateLaw _ (t+1) H.class_bound,
    (Bch.diffeomorphism H.group).1, (Bch.diffeomorphism H.group).1]
  rfl

/-- Twisting the untagged and e_j polynomial by the shift coordinates
recovers the existing two-tag model on the selected shifts. -/
theorem realize_on_charts (base : PositiveLayers F) (amp : Fin m → PositiveLayers F)
    (β lo hi : Fin m → ℝ) (hlen : ∀ j, hi j - lo j ≤ 1/20)
    (f : G.space.Quotient → ℂ)
    (p : Trajectory H.filtration) (O : H.space.Quotient → ℂ)
    (hp : ∀ h n : ℝ, p.eval ![h,n] = (H.tagExp (fun i => n ^ (i.val + 1) • base i,
        fun j i => n ^ (i.val + 1) • amp j i, 0) : H.group.G) *
        H.T (Multiplicative.ofAdd (fun j => β j * h)))
    (hO : ∀ x (g : H.tagGroup), (∀ j, x j ∈ Set.Ico (chartLower (lo j) (hi j))
        (chartLower (lo j) (hi j) + 1)) →
        O (QuotientGroup.mk (H.split (x,g))) =
          (∏ j, (cutoff (chartLower (lo j) (hi j)) (x j) : ℂ)) *
            f (QuotientGroup.mk (H.projection g))) :
      ∀ (h : ℤ), (∀ j, Int.fract (β j * (h : ℝ)) ∈ Set.Icc (lo j) (hi j)) →
        ∀ n g, HasTwoTagCoordinates G g
          (fun i => n ^ (i.val + 1) • base i)
          (fun i => ∑ j, Int.fract (β j * (h : ℝ)) • (n ^ (i.val + 1) • amp j i)) →
          O (QuotientGroup.mk (p.eval ![(h : ℝ),n])) = f (QuotientGroup.mk g) := by
  intro h hh n g hg
  rw [hp, chart_observable_agrees H lo hi (fun j => β j * (h : ℝ)) _ f O hO hlen hh]
  congr 2
  apply tagged_coordinates_injective G _ hg
  have h := H.projection_log (shear (fun j => Int.fract (β j * (h : ℝ)))
    (fun i => n ^ (i.val + 1) • base i, fun j i => n ^ (i.val + 1) • amp j i, 0))
  intro a i hi ha
  simpa only [shear, zero_add, Finset.sum_apply, Pi.smul_apply] using h a i hi ha

open private projectedLog projectedLog_entry from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvTwoVariableLattice

private theorem projectedLog_mem_top (ht : 0 < t) (Z : H.filtration.layer (bidegree 1 t)) :
    projectedLog H (H.coordinates.symm (Z : H.group.Algebra)).2 ∈
      lieLayerSpace G.space.toFilteredLieGroup t := by
  let w := H.coordinates.symm (Z : H.group.Algebra)
  have hw : H.coordinates (w.1,w.2) ∈ H.filtration.layer (bidegree 1 t) := by
    change H.coordinates w ∈ _
    simp [w]
  obtain ⟨_, hu, _, hv⟩ := top_coordinates H ht hw
  let U := G.coordinates.symm (projectedLog H w.2)
  have hU : (U : Model L) ∈ ordinaryTail L t := by
    change project L {a | max 1 t ≤ InvPolySpec.totalDegree a}ᶜ (U : Model L) = 0
    funext a
    simp only [project, LinearMap.pi_apply]
    by_cases ha : max 1 t ≤ InvPolySpec.totalDegree (index a)
    · have hh : index a ∉ {a | max 1 t ≤ InvPolySpec.totalDegree a}ᶜ := not_not_intro ha
      rw [ite_eq_right hh]
      rfl
    · have hh : index a ∈ {a | max 1 t ≤ InvPolySpec.totalDegree a}ᶜ := ha
      rw [ite_eq_left hh]
      by_cases hh : index a ∈ squareZeroSupport
      · apply Subtype.ext
        change ((G.coordinates.symm (G.group.log (H.projection (H.tagExp w.2))) :
          Model L) a : N.Algebra) = 0
        rw [projectedLog_entry H w.2 a hh]
        have hi : (tag_layer a).val + 1 < t := by
          have hn := tag_layer_degree a
          change InvPolySpec.totalDegree (index a) = _ at hn
          rwa [max_eq_right ht, hn, not_le] at ha
        simp [hu, hv _ hi]
      · exact off_support_zero U a hh
  apply Submodule.subset_span
  change projectedLog H w.2 ∈ G.space.lieLayer t
  simpa only [U, LinearEquiv.apply_symm_apply] using (G.ordinary_coordinates t U).mpr hU

/-- The phase on the two-variable top layer is the old central phase evaluated
on its e₀ component. -/
def topProjection (ht : 0 < t) :
    H.filtration.layer (bidegree 1 t) →ₗ[ℝ] lieLayerSpace G.space.toFilteredLieGroup t :=
  ((projectedLog H).comp
      ((LinearMap.snd ℝ (Fin m → ℝ) (TaggedCoordinates F m)).comp
        (H.coordinates.symm.toLinearMap.comp
          (H.filtration.layer (bidegree 1 t)).subtype))).codRestrict _ (projectedLog_mem_top H ht)

theorem exp_topProjection (ht : 0 < t) (Z : H.filtration.layer (bidegree 1 t)) :
    G.group.exp (topProjection H ht Z : G.group.Algebra) =
      H.projection (H.tagExp (H.coordinates.symm (Z : H.group.Algebra)).2) :=
  (Bch.diffeomorphism G.group).2.1 _

private theorem exp_top_tag (ht : 0 < t) (Z : H.filtration.layer (bidegree 1 t)) :
    H.group.exp (Z : H.group.Algebra) =
      (H.tagExp (H.coordinates.symm (Z : H.group.Algebra)).2 : H.group.G) := by
  let U := H.coordinates.symm (Z : H.group.Algebra)
  have hZ : H.coordinates (U.1,U.2) ∈ H.filtration.layer (bidegree 1 t) := by
    change H.coordinates U ∈ _
    simp [U]
  have h₀ := (top_coordinates H ht hZ).1
  rw [H.exp_tag]
  apply congrArg H.group.exp
  change (Z : H.group.Algebra) = H.coordinates (0,U.2)
  rw [← h₀]
  exact (H.coordinates.apply_symm_apply _).symm

/-- The chart construction preserves the vertical character from the e₀ layer. -/
theorem chart_vertical (ht : 0 < t) (a : Fin m → ℝ)
    (ξ : lieLayerSpace G.space.toFilteredLieGroup t →ₗ[ℝ] ℝ)
    (f : G.space.Quotient → ℂ) (hf : InvPolySpec.HasVerticalFrequency G.space ξ f)
    (O : H.space.Quotient → ℂ)
    (hO : ∀ x (g : H.tagGroup), (∀ j, x j ∈ Set.Ico (a j) (a j + 1)) →
      O (QuotientGroup.mk (H.split (x,g))) =
        (∏ j, (cutoff (a j) (x j) : ℂ)) * f (QuotientGroup.mk (H.projection g))) :
    InvPolySpec.HasVerticalFrequency H.space (ξ.comp (topProjection H ht)) O := by
  refine ⟨top_central H ht, ?_, ?_⟩
  · intro Z hZ
    apply hf.2.1 (topProjection H ht Z)
    rw [exp_topProjection]
    apply H.projection_lattice
    change (H.tagExp (H.coordinates.symm (Z : H.group.Algebra)).2 : H.group.G) ∈ H.space.lattice
    rwa [← exp_top_tag H ht Z]
  · intro Z z
    obtain ⟨x, g, hx, rfl⟩ := chart_surjective H a z
    let U := H.coordinates.symm (Z : H.group.Algebra)
    let u := H.tagExp U.2
    have hZ : H.coordinates (U.1,U.2) ∈ H.filtration.layer (bidegree 1 t) := by
      change H.coordinates U ∈ _
      simp [U]
    have h₀ := (top_coordinates H ht hZ).2.2.1
    have hs : shear x U.2 = U.2 := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change U.2.2.2 + ∑ j, x j • U.2.2.1 j = _
      rw [h₀]
      simp
    have hc : (u : H.group.G) * H.split (x,g) = H.split (x,u*g) := by
      have h := H.conjugation x U.2
      rw [hs] at h
      rw [H.split_apply, H.split_apply, Subgroup.coe_mul, ← mul_assoc, ← mul_assoc]
      congr 1
      change (H.tagExp U.2 : H.group.G) * _ = _ * (H.tagExp U.2 : H.group.G)
      conv_rhs => rw [h]
      group
    change O (QuotientGroup.mk (H.group.exp (Z : H.group.Algebra) * H.split (x,g))) = _
    rw [exp_top_tag H ht Z]
    change O (QuotientGroup.mk ((u : H.group.G) * H.split (x,g))) = _
    rw [hc, hO _ _ hx, hO _ _ hx, map_mul]
    rw [← exp_topProjection H ht Z]
    exact (congrArg ((∏ j, (cutoff (a j) (x j) : ℂ)) * ·)
      (hf.2.2 (topProjection H ht Z) (QuotientGroup.mk (H.projection g)))).trans (by rw [LinearMap.comp_apply]; ring)

open private product_difference from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvExtension
open private orderedChart_one quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
open private chainDistance_le_step quotientDistance_le_chain
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti

private theorem cutoff_product_bound (a x : Fin m → ℝ) :
    ‖∏ j, (cutoff (a j) (x j) : ℂ)‖ ≤ 1 := by
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro j _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutoff_bounds _ _).1]
  exact (cutoff_bounds _ _).2

private theorem cutoff_product_difference (a x τ : Fin m → ℝ) (R : ℝ)
    (hτ : ∀ j, |τ j| ≤ R) :
    ‖(∏ j, (cutoff (a j) ((τ + x) j) : ℂ)) -
      (∏ j, (cutoff (a j) (x j) : ℂ))‖ ≤ (m : ℝ) * (8 * R) := by
  rw [← Complex.ofReal_prod, ← Complex.ofReal_prod, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  refine (product_difference _ _ _ (fun j => cutoff_bounds _ _) (fun j => cutoff_bounds _ _)).trans ?_
  calc
    _ ≤ ∑ _j : Fin m, 8 * R := by
      apply Finset.sum_le_sum
      intro j _
      have h := (cutoff_lipschitz (a j)).dist_le_mul ((τ + x) j) (x j)
      simp only [Real.dist_eq, Pi.add_apply, add_sub_cancel_right] at h
      exact h.trans (by exact_mod_cast mul_le_mul_of_nonneg_left (hτ j) (by norm_num : (0 : ℝ) ≤ 8))
    _ = _ := by simp

private theorem chart_crossing {a x τ : ℝ} (hx : x ∈ Set.Ico a (a+1))
    (hτ : |τ| ≤ 1/8) (hy : τ+x ∉ Set.Ico a (a+1)) :
    cutoff a x = 0 ∧ cutoff a (representative a (τ+x)) = 0 := by
  have hτ' := abs_le.mp hτ
  have hl := hx.1
  have hu := hx.2
  rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hy
  rcases hy with h | h
  · have he : ⌊τ+x-a⌋ = (-1 : ℤ) := Int.floor_eq_iff.mpr (by
      constructor <;> push_cast <;> linarith)
    refine ⟨cutoff_zero _ _ (Or.inl (by linarith)), cutoff_zero _ _ (Or.inr ?_)⟩
    rw [representative_eq_sub_floor, he]
    push_cast
    linarith
  · have he : ⌊τ+x-a⌋ = (1 : ℤ) := Int.floor_eq_iff.mpr (by
      constructor <;> push_cast <;> linarith)
    refine ⟨cutoff_zero _ _ (Or.inr (by linarith)), cutoff_zero _ _ (Or.inl ?_)⟩
    rw [representative_eq_sub_floor, he]
    push_cast
    linarith

/-- The effect of a left step only depends on the shift coordinate for the
change in cutoffs, and on the projected sheared step for the base distance. -/
private theorem chart_step (a : Fin m → ℝ) (f : G.space.Quotient → ℂ)
    (O : H.space.Quotient → ℂ)
    (hO : ∀ x (g : H.tagGroup), (∀ j, x j ∈ Set.Ico (a j) (a j + 1)) →
      O (QuotientGroup.mk (H.split (x,g))) =
        (∏ j, (cutoff (a j) (x j) : ℂ)) * f (QuotientGroup.mk (H.projection g)))
    (l : ℝ) (hl : 0 ≤ l) (hf₁ : ∀ z, ‖f z‖ ≤ 1)
    (hf₂ : ∀ z w, ‖f z - f w‖ ≤ l * G.basis.quotientDistance z w)
    (τ : Fin m → ℝ) (U : TaggedCoordinates F m) (R S : ℝ) (hS : 0 ≤ S) (hR : 0 ≤ R)
    (hsmall : ∀ j, |τ j| ≤ 1/8) (hτ : ∀ j, |τ j| ≤ R)
    (hstep : ∀ x, (∀ j, x j ∈ Set.Ico (a j) (a j + 1)) →
      ‖G.basis.orderedChart (H.projection (H.tagExp (shear x U)))‖ ≤ S)
    (z : H.group.G) :
    ‖O (QuotientGroup.mk (H.split (τ,H.tagExp U) * z)) - O (QuotientGroup.mk z)‖ ≤
      (m : ℝ) * (8 * R) + l * S := by
  obtain ⟨x,g,hx,he⟩ := chart_surjective H a (QuotientGroup.mk z)
  have he' : (QuotientGroup.mk (H.split (τ,H.tagExp U) * H.split (x,g)) : H.space.Quotient) =
      QuotientGroup.mk (H.split (τ,H.tagExp U) * z) :=
    congrArg (fun u : H.space.Quotient => H.split (τ,H.tagExp U) • u) he
  rw [← he', ← he, multiply_split, Equiv.symm_apply_apply]
  let v := H.tagExp (shear x U)
  change ‖O (QuotientGroup.mk (H.split (τ+x,v*g))) - O (QuotientGroup.mk (H.split (x,g)))‖ ≤ _
  by_cases hy : ∀ j, (τ+x) j ∈ Set.Ico (a j) (a j+1)
  · rw [hO _ _ hy, hO _ _ hx, map_mul]
    let c : ℂ := ∏ j, (cutoff (a j) ((τ+x) j) : ℂ)
    let e : ℂ := ∏ j, (cutoff (a j) (x j) : ℂ)
    let F := f (QuotientGroup.mk (H.projection v * H.projection g))
    let E := f (QuotientGroup.mk (H.projection g))
    change ‖c*F - e*E‖ ≤ _
    rw [show c*F-e*E = (c-e)*F + e*(F-E) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_left (hf₁ _) (norm_nonneg _)).trans
        (by simpa [c,e] using cutoff_product_difference a x τ R hτ)
    · have hd := (quotientDistance_le_chain G.basis
          (H.projection v * H.projection g) (H.projection g)).trans (chainDistance_le_step _ _ _)
      have hd' : G.basis.quotientDistance (QuotientGroup.mk (H.projection v * H.projection g))
          (QuotientGroup.mk (H.projection g)) ≤ S := by
        refine hd.trans ?_
        unfold AdaptedIntegralBasis.stepCost
        refine (min_le_left _ _).trans ?_
        rw [mul_inv_cancel_right]
        exact hstep x hx
      exact (mul_le_mul_of_nonneg_right (cutoff_product_bound a x) (norm_nonneg _)).trans
        (by simpa only [one_mul] using (hf₂ _ _).trans (mul_le_mul_of_nonneg_left hd' hl))
  · obtain ⟨j,hj⟩ := not_forall.mp hy
    obtain ⟨hj₀,hj₁⟩ := chart_crossing (hx j) (hsmall j) hj
    obtain ⟨g',he''⟩ := normalize_chart H a (τ+x) (v*g)
    rw [he'', hO _ _ (fun j => representative_mem _ _), hO _ _ hx]
    have hprod₀ : (∏ k, (cutoff (a k) (x k) : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj₀])
    have hprod₁ : (∏ k, (cutoff (a k) (representative (a k) ((τ+x) k)) : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [Pi.add_apply, hj₁, Complex.ofReal_zero])
    rw [hprod₀, hprod₁]
    simp only [zero_mul, sub_self, norm_zero]
    positivity

open InvGridSpec
open private logAbelianHom basis_linear_bound from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvTwoVariableLattice
open private filtration_nilpotent from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra
open private coordPair coordPair_norm logCoords_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
open private Q_mono Q_mul_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid

private def shiftProjection : H.group.Algebra →ₗ⁅ℝ⁆ AbelianDirections (Fin m → ℝ) where
  toLinearMap := (LinearMap.fst ℝ _ _).comp H.coordinates.symm.toLinearMap
  map_lie' {X Y} := by
    obtain ⟨⟨x,U⟩,rfl⟩ := H.coordinates.surjective X
    obtain ⟨⟨y,V⟩,rfl⟩ := H.coordinates.surjective Y
    exact (H.bracket_coordinates x y U V).1

private theorem radial_split (Y : H.group.Algebra) (s : ℝ) :
    let τ := s • (H.coordinates.symm Y).1
    ∃ U : TaggedCoordinates F m, H.group.exp (s • Y) = H.split (τ,H.tagExp U) ∧
      H.group.log (H.group.exp (H.coordinates (-τ,0)) * H.group.exp (s • Y)) =
        H.coordinates (0,U) := by
  let τ := s • (H.coordinates.symm Y).1
  let f := logAbelianHom H.group H.class_bound (shiftProjection H)
  obtain ⟨⟨x,g⟩,he⟩ := H.split.surjective (H.group.exp (s • Y))
  let U := H.tagExp.symm g
  have hg : H.tagExp U = g := H.tagExp.apply_symm_apply g
  have hsplit : H.group.exp (s • Y) = H.T (Multiplicative.ofAdd x) * (H.tagExp U : H.group.G) := by
    rw [hg, ← H.split_apply, he]
  have h := congrArg f hsplit
  rw [map_mul, H.exp_T, H.exp_tag] at h
  have hf (Z : ShiftCoordinates F m) : f (H.group.exp (H.coordinates Z)) =
      Multiplicative.ofAdd (show AbelianDirections (Fin m → ℝ) from Z.1) := by
    change Multiplicative.ofAdd (H.coordinates.symm (H.group.log (H.group.exp (H.coordinates Z)))).1 = _
    rw [(Bch.diffeomorphism H.group).1, H.coordinates.symm_apply_apply]
    rfl
  rw [hf, hf] at h
  change f (H.group.exp (s • Y)) = Multiplicative.ofAdd (show AbelianDirections (Fin m → ℝ) from x) * 1 at h
  rw [mul_one] at h
  have hx : τ = x := by
    change Multiplicative.ofAdd (H.coordinates.symm (H.group.log (H.group.exp (s • Y)))).1 = _ at h
    rw [(Bch.diffeomorphism H.group).1, map_smul] at h
    exact congrArg Multiplicative.toAdd h
  refine ⟨U, ?_, ?_⟩
  · change H.group.exp (s • Y) = H.split (τ,H.tagExp U)
    rw [hx, H.split_apply]
    exact hsplit
  change H.group.log (H.group.exp (H.coordinates (-τ,0)) * H.group.exp (s • Y)) = _
  rw [← H.exp_T, hsplit, hx, ← mul_assoc, ← map_mul]
  change H.group.log (H.T (Multiplicative.ofAdd (-x+x)) * (H.tagExp U : H.group.G)) = _
  rw [neg_add_cancel, show Multiplicative.ofAdd (0 : Fin m → ℝ) = 1 from rfl,
    map_one, one_mul, H.exp_tag, (Bch.diffeomorphism H.group).1]

private theorem controlled_map_lipschitz {I : Type} [Fintype I] {d C D k : ℕ}
    {u : (I → ℝ) → Fin d → ℝ}
    (h : ControlledCoordinateMap A C D k u) :
    ∀ x y, ‖x‖ ≤ Q A C → ‖y‖ ≤ Q A C →
      ‖u x - u y‖ ≤ Q A D * ‖x-y‖ := by
  obtain ⟨_,_,_,_,_,h⟩ := h
  let S := Metric.closedBall (0 : I → ℝ) (Q A C)
  have hmem (z : I → ℝ) : z ∈ S ↔ ‖z‖ ≤ Q A C := by
    change dist z 0 ≤ _ ↔ _
    rw [dist_zero_right]
  have hder z (hz : z ∈ S) : DifferentiableAt ℝ u z ∧ ‖fderiv ℝ u z‖ ≤ Q A D := by
    obtain ⟨L,hL,hB⟩ := (h z ((hmem z).mp hz)).2
    exact ⟨hL.differentiableAt, hL.fderiv ▸ hB⟩
  intro x y hx hy
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz => (hder z hz).1) (fun z hz => (hder z hz).2)
    (convex_closedBall _ _) ((hmem y).mpr hy) ((hmem x).mpr hx)

private theorem fromCoords_equivFun {d : ℕ} {P : NilpotentLieGroup.{u,v}}
    (b : Module.Basis (Fin d) ℝ P.Algebra) (X : P.Algebra) :
    ChartSpec.fromCoords b (b.equivFun X) = X := b.sum_repr X

private theorem power_le_Q (C : ℕ) : power A C ≤ Q A C := by
  have h := Real.add_one_le_exp (power A C)
  unfold Q
  linarith

private theorem one_le_Q (hA : 2 ≤ A) (C : ℕ) : 1 ≤ Q A C := by
  have h := Real.add_one_le_exp (power A C)
  have h' : 0 ≤ power A C := by unfold power; positivity
  unfold Q
  linarith

private theorem chartLower_bound (lo hi : ℝ) : |chartLower lo hi| ≤ 1/2 := by
  unfold chartLower
  rw [abs_le]
  constructor
  · linarith [le_max_left (0 : ℝ) (min 1 ((lo+hi)/2))]
  · linarith [max_le (by norm_num : (0 : ℝ) ≤ 1) (min_le_left 1 ((lo+hi)/2))]

private theorem chart_coordinate_bound (lo hi : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ico (chartLower lo hi) (chartLower lo hi+1)) : |x| ≤ 2 := by
  have h := abs_le.mp (chartLower_bound lo hi)
  exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem ordered_bound_of_laws {P : NilpotentLieGroup.{u,v}} {d k I J D : ℕ}
    {Y : FilteredNilmanifold P k} (B : AdaptedIntegralBasis Y d)
    (h : ∃ g : (Fin d → ℝ) → Fin d → ℝ,
      Function.LeftInverse g (fun x => ChartSpec.logCoords B.basis (orderedExponential B.basis x)) ∧
      Function.RightInverse g (fun x => ChartSpec.logCoords B.basis (orderedExponential B.basis x)) ∧
      ControlledCoordinateMap A I J D (fun x => ChartSpec.logCoords B.basis (orderedExponential B.basis x)) ∧
      ControlledCoordinateMap A I J D g) :
    ∀ u : P.G, ‖ChartSpec.logCoords B.basis u‖ ≤ Q A I →
      ‖B.orderedChart u‖ ≤ Q A J * ‖ChartSpec.logCoords B.basis u‖ := by
  obtain ⟨g, hg, _, _, hB⟩ := h
  have he (u : P.G) : g (ChartSpec.logCoords B.basis u) = B.orderedChart u := by
    conv_lhs => rw [← B.orderedChart.symm_apply_apply u]
    exact hg _
  intro u hu
  have h₀ : ‖(0 : Fin d → ℝ)‖ ≤ Q A I := by rw [norm_zero]; exact (Real.exp_pos _).le
  have hzero : g 0 = 0 := by
    calc
      g 0 = g (ChartSpec.logCoords B.basis 1) := congrArg g (logCoords_one B.basis).symm
      _ = B.orderedChart 1 := he 1
      _ = 0 := orderedChart_one B
  simpa only [he,hzero,sub_zero] using
    controlled_map_lipschitz hB (ChartSpec.logCoords B.basis u) 0 hu h₀

set_option maxHeartbeats 450000 in
private theorem radial_bounds (t c C : ℕ) : ∃ J : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ {N : NilpotentLieGroup.{u,v}} {m : ℕ} {F : FilteredLieGroup N t}
      {L : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases L} {q : ℕ}
      (G : GridModel b q (squareZeroSupport : Set _))
      (H : SemidirectModel (F := F) G m A C),
      ControlledCount A c m → ControlledModel G.basis A c → CoordinateBounds H →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ (i : Fin H.dim) (s : ℝ), |s| ≤ ε →
          ∃ (τ : Fin m → ℝ) (U : TaggedCoordinates F m),
            H.group.exp (s • H.basis.basis i) = H.split (τ,H.tagExp U) ∧
            (∀ j, |τ j| ≤ 1/8 ∧ |τ j| ≤ Q A J * |s|) ∧
            ∀ x : Fin m → ℝ, (∀ j, |x j| ≤ 2) →
              ‖G.basis.orderedChart (H.projection (H.tagExp (shear x U)))‖ ≤ Q A J * |s| := by
  let I := max c C + 2
  obtain ⟨J₁,_,_,_,_,h₁⟩ := InvGrid.coordinateLaws.{0,0} (t+1) (t+1) I
  obtain ⟨J₂,_,_,_,_,h₂⟩ := InvGrid.coordinateLaws.{0,0} t t c
  let K := max (max I J₁) (max c J₂)
  refine ⟨K+4, ?_⟩
  intro A hA N m F L b q G H hm hG hH
  obtain ⟨hτB,hTB,hP⟩ := hH
  obtain ⟨hdH,M,hM,hMQ,hBH⟩ := H.control
  obtain ⟨hdG,M',hM',hM'Q,hBG⟩ := hG
  have hCI : C ≤ I := by dsimp [I]; omega
  have hIK : I ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hCK : C ≤ K := hCI.trans hIK
  have hcK : c ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hJ₁K : J₁ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hJ₂K : J₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hdHI : ControlledCount A I H.dim :=
    hdH.trans (pow_le_pow_right₀ (by linarith) hCI)
  have hR : 0 < Q A K := Real.exp_pos _
  have hRK : 1 ≤ Q A K := one_le_Q hA _
  have hmQ : (m : ℝ) ≤ Q A c := hm.trans (power_le_Q _)
  have hdQ : (H.dim : ℝ) ≤ Q A C := hdH.trans (power_le_Q _)
  have hmulH := (h₁ A hA H.group H.dim H.basis.basis H.class_bound hdHI
    (fun i j k => by
      obtain ⟨z,hz,h⟩ := hBH i j k
      exact ⟨z,hz,h.trans (hMQ.trans (Q_mono hA hCI))⟩)).1.1
  have hordG := (h₂ A hA G.group G.dim G.basis.basis
    (filtration_nilpotent G.space.toFilteredLieGroup) hdG
    (fun i j k => by
      obtain ⟨z,hz,h⟩ := hBG i j k
      exact ⟨z,hz,h.trans hM'Q⟩)).2.2 G.space.toFilteredLieGroup
        (fun i => ⟨_, (G.basis.adapted_tail i).choose_spec.2⟩)
  let R := Q A K
  let ε := 1 / (8 * R ^ 6)
  refine ⟨ε, by dsimp [ε,R,Q]; positivity, ?_⟩
  intro i s hs
  have hs' := (le_div_iff₀ (by dsimp [R,Q]; positivity : 0 < 8 * R ^ 6)).mp hs
  have hsk : |s| * R ^ 6 ≤ 1/8 := by linarith
  have hpow (n : ℕ) (hn : n ≤ 6) : R ^ n * |s| ≤ 1/8 := by
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hRK hn) (abs_nonneg _)).trans
      ((mul_comm _ _).le.trans hsk)
  have hs₁ : |s| ≤ 1 := by simpa using (hpow 0 (by decide)).trans (by norm_num : (1 : ℝ)/8 ≤ 1)
  let Y := H.basis.basis i
  let τ : Fin m → ℝ := s • (H.coordinates.symm Y).1
  obtain ⟨U,hsplit,hlog⟩ := radial_split H Y s
  have hτ j : |τ j| ≤ Q A C * |s| := by
    dsimp [τ]
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hτB i j) (abs_nonneg _)
  refine ⟨τ,U,hsplit,fun j => ⟨(hτ j).trans ?_,(hτ j).trans ?_⟩,?_⟩
  · have hz : Q A K * |s| ≤ 1/8 := by simpa only [pow_one] using hpow 1 (by decide)
    exact (mul_le_mul_of_nonneg_right (Q_mono hA hCK) (abs_nonneg s)).trans hz
  · exact mul_le_mul_of_nonneg_right (Q_mono hA (by omega)) (abs_nonneg _)
  intro x hx
  let X := H.coordinates (-τ,0)
  have hXeq : X = ∑ j, (-τ j) • H.coordinates (Pi.single j (1 : ℝ), 0) := by
    simp only [← H.coordinates.map_smul]
    rw [← map_sum H.coordinates]
    refine congrArg H.coordinates (Prod.ext ?_ ?_)
    · funext k
      simp only [Prod.fst_sum, Finset.sum_apply, Pi.neg_apply]
      rw [Finset.sum_eq_single k] <;> simp_all
    · simp [Prod.snd_sum]
  have hX : ‖H.basis.basis.equivFun X‖ ≤ ((m : ℝ) * Q A C * Q A C) * |s| := by
    apply (pi_norm_le_iff_of_nonneg (by dsimp only [R,Q]; positivity)).mpr
    intro k
    rw [Real.norm_eq_abs, Module.Basis.equivFun_apply, hXeq, map_sum, Finsupp.finsetSum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin m, (Q A C * |s|) * Q A C := by
        apply Finset.sum_le_sum
        intro j _
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul, abs_neg]
        exact mul_le_mul (hτ j) (hTB j k) (abs_nonneg _) (by dsimp only [R,Q]; positivity)
      _ = _ := by simp; ring
  have hXX : ‖H.basis.basis.equivFun X‖ ≤ R^3 * |s| := by
    refine hX.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [pow_succ, pow_succ, pow_one]
    exact mul_le_mul (mul_le_mul (hmQ.trans (Q_mono hA hcK)) (Q_mono hA hCK)
      (by dsimp only [R,Q]; positivity) hR.le) (Q_mono hA hCK) (by dsimp only [R,Q]; positivity) (by dsimp only [R,Q]; positivity)
  have hbox : ‖H.basis.basis.equivFun X‖ ≤ Q A I := by
    have hsX := mul_le_mul_of_nonneg_left hs₁
      (show 0 ≤ (m : ℝ) * Q A C * Q A C by unfold Q; positivity)
    rw [mul_one] at hsX
    refine hX.trans (hsX.trans ?_)
    · have h₁ := mul_le_mul_of_nonneg_right hmQ (by dsimp only [R,Q]; positivity : 0 ≤ Q A C)
      have h₂ := Q_mul_le hA c C
      have h₃ := Q_mul_le hA (max c C+1) C
      exact ((mul_le_mul_of_nonneg_right (h₁.trans h₂) (by dsimp only [R,Q]; positivity)).trans h₃).trans
        (Q_mono hA (by dsimp [I]; omega))
  have hY : ‖H.basis.basis.equivFun (s • Y)‖ ≤ |s| := by
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro k
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs]
    change |s| * |H.basis.basis.repr (H.basis.basis i) k| ≤ _
    rw [Module.Basis.repr_self]
    by_cases hk : k = i <;> simp [hk, abs_nonneg]
  let p := coordPair (H.basis.basis.equivFun X) (H.basis.basis.equivFun (s • Y))
  have hnorm : ‖p‖ ≤ R^3 * |s| :=
    coordPair_norm _ _ _ (by dsimp only [R,Q]; positivity) hXX
      (hY.trans (by simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hRK) (abs_nonneg s)))
  have hp : ‖p‖ ≤ Q A I := coordPair_norm _ _ _ (by dsimp only [R,Q]; positivity) hbox
    (hY.trans (hs₁.trans (one_le_Q hA _)))
  have hz := controlled_map_lipschitz hmulH p 0 hp (by rw [norm_zero]; exact (Real.exp_pos _).le)
  have hp₀ (k : Fin H.dim) : p (0,k) = H.basis.basis.equivFun X k := by simp [p,coordPair]
  have hp₁ (k : Fin H.dim) : p (1,k) = H.basis.basis.equivFun (s • Y) k := by simp [p,coordPair]
  have ht₀ : ChartSpec.fromCoords H.basis.basis (fun _ => 0) = 0 := by
    simp only [ChartSpec.fromCoords,zero_smul,Finset.sum_const_zero]
  simp only [hp₀, hp₁, fromCoords_equivFun, Pi.zero_apply, ht₀,
    (ExpDerivative.exponential H.group).1.1, mul_one, logCoords_one, sub_zero] at hz
  change H.group.log (H.group.exp X * H.group.exp (s • Y)) = H.coordinates (0,U) at hlog
  unfold ChartSpec.logCoords at hz
  rw [hlog] at hz
  have hUZ : ‖H.basis.basis.equivFun (H.coordinates (0,U))‖ ≤ R^4 * |s| := by
    change ‖fun k => H.basis.basis.repr (H.coordinates (0,U)) k‖ ≤ _
    refine hz.trans ?_
    calc
      _ ≤ R * (R^3 * |s|) := mul_le_mul (Q_mono hA hJ₁K) hnorm (norm_nonneg _) hR.le
      _ = _ := by ring
  obtain ⟨P,hP,hPB⟩ := hP x
  have hPu : ChartSpec.logCoords G.basis.basis (H.projection (H.tagExp (shear x U))) =
      G.basis.basis.equivFun (P (H.coordinates (0,U))) := by
    rw [hP, H.coordinates.symm_apply_apply]
    rfl
  have hPU : ‖ChartSpec.logCoords G.basis.basis
      (H.projection (H.tagExp (shear x U)))‖ ≤ R^6 * |s| := by
    rw [hPu]
    apply (pi_norm_le_iff_of_nonneg (by dsimp only [R,Q]; positivity)).mpr
    intro j
    rw [Real.norm_eq_abs, Module.Basis.equivFun_apply]
    have hb := basis_linear_bound H.basis.basis (G.basis.basis.coord j ∘ₗ P)
      (H.coordinates (0,U)) (by dsimp only [R,Q]; positivity : 0 ≤ R^4 * |s|)
      (fun k => (by simpa only [Real.norm_eq_abs, Module.Basis.equivFun_apply] using
        (norm_le_pi_norm (H.basis.basis.equivFun (H.coordinates (0,U))) k).trans hUZ))
      (fun k => hPB hx k j)
    simp only [Fintype.card_fin, LinearMap.comp_apply, Module.Basis.coord_apply] at hb
    refine hb.trans ?_
    calc
      _ ≤ R * (R^4 * |s| * R) :=
        mul_le_mul (hdQ.trans (Q_mono hA hCK))
          (mul_le_mul_of_nonneg_left (Q_mono hA hCK) (by dsimp only [R,Q]; positivity)) (by dsimp only [R,Q]; positivity) hR.le
      _ = _ := by ring
  -- Shrinking the radius also keeps the projected step in the ordered-coordinate box.
  have hPuBox : ‖ChartSpec.logCoords G.basis.basis
      (H.projection (H.tagExp (shear x U)))‖ ≤ Q A c := by
    exact (hPU.trans (hpow 6 (by decide))).trans ((by norm_num : (1 : ℝ)/8 ≤ 1).trans (one_le_Q hA _))
  have hbnd := ordered_bound_of_laws G.basis hordG _ hPuBox
  refine hbnd.trans ?_
  calc
    _ ≤ R * (R^6 * |s|) := mul_le_mul (Q_mono hA hJ₂K) hPU (norm_nonneg _) hR.le
    _ = R^7 * |s| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      have h₂ : R^2 ≤ Q A (K+1) := by simpa [R,pow_two] using Q_mul_le hA K K
      have h₄ : R^4 ≤ Q A (K+2) := by
        rw [show R^4 = R^2 * R^2 by ring]
        exact (mul_le_mul h₂ h₂ (by dsimp only [R,Q]; positivity) (by dsimp only [R,Q]; positivity)).trans
          (by simpa [Nat.add_assoc] using Q_mul_le hA (K+1) (K+1))
      have h₈ : R^8 ≤ Q A (K+3) := by
        rw [show R^8 = R^4 * R^4 by ring]
        exact (mul_le_mul h₄ h₄ (by dsimp only [R,Q]; positivity) (by dsimp only [R,Q]; positivity)).trans
          (by simpa [Nat.add_assoc] using Q_mul_le hA (K+2) (K+2))
      exact (pow_le_pow_right₀ hRK (by decide : 7 ≤ 8)).trans
        (h₈.trans (Q_mono hA (by omega)))) (abs_nonneg _)

open private prod_ofFn_eq_at_index from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

private theorem radial_quotient_distance {P : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {Y : FilteredNilmanifold P k} (B : AdaptedIntegralBasis Y d)
    (i : Fin d) (s : ℝ) (z : P.G) :
    B.quotientDistance (QuotientGroup.mk (P.exp (s • B.basis i) * z))
      (QuotientGroup.mk z) ≤ |s| := by
  refine ((quotientDistance_le_chain B _ _).trans (chainDistance_le_step B _ _)).trans ?_
  refine (min_le_left _ _).trans ?_
  rw [mul_inv_cancel_right]
  have h : orderedExponential B.basis (Pi.single i s) = P.exp (s • B.basis i) := by
    unfold orderedExponential
    rw [prod_ofFn_eq_at_index _ i]
    · simp
    · intro j hj
      simp [Pi.single_eq_of_ne hj, (ExpDerivative.exponential P).1.1]
  rw [← h, show B.orderedChart (orderedExponential B.basis (Pi.single i s)) =
      Pi.single i s from B.orderedChart.apply_symm_apply _]
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro j
  by_cases hj : j = i
  · subst j; simp
  · simp [Pi.single_eq_of_ne hj, abs_nonneg]

private theorem phase_half : additivePhase (1/2) = -1 := by
  unfold additivePhase
  rw [show (2 * Real.pi * (1/2) : ℝ) = Real.pi by ring]
  exact Complex.exp_pi_mul_I

private theorem frequency_bound
    {r : ℕ} (Θ : G.space.Quotient → EuclideanSpace ℂ (Fin r))
    (hΘ : IsUnitVectorObservable Θ)
    (η : H.filtration.layer (bidegree 1 t) →ₗ[ℝ] ℝ)
    (O : Fin r → H.space.Quotient → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ a x y, ‖O a x - O a y‖ ≤ L * H.basis.quotientDistance x y)
    (hVert : ∀ a, InvPolySpec.HasVerticalFrequency H.space η (O a))
    (hO : ∀ a, O a (QuotientGroup.mk (H.split (0,1))) = Θ (QuotientGroup.mk 1) a)
    (i : Fin H.dim) (hi : H.basis.basis i ∈ H.filtration.layer (bidegree 1 t)) :
    |η ⟨H.basis.basis i,hi⟩| ≤ (r : ℝ) * L := by
  let Z : H.filtration.layer (bidegree 1 t) := ⟨H.basis.basis i,hi⟩
  let ν := η Z
  change |ν| ≤ _
  by_cases hn : ν = 0
  · rw [hn,abs_zero]; positivity
  let s := 1 / (2 * ν)
  let z := H.split (0,1)
  let v := Θ (QuotientGroup.mk 1)
  have hv : ‖v‖ = 1 := hΘ _
  have hphase : additivePhase (η (s • Z)) = -1 := by
    rw [map_smul, smul_eq_mul, show s * η Z = 1/2 by dsimp [s,ν] at *; field_simp, phase_half]
  have hcoord a : 2 * ‖v a‖ ≤ L * |s| := by
    have h := (hVert a).2.2 (s • Z) (QuotientGroup.mk z)
    change O a (QuotientGroup.mk (H.group.exp (s • H.basis.basis i) * z)) = _ at h
    rw [hphase, hO a, neg_one_mul] at h
    have hl := hLip a (QuotientGroup.mk (H.group.exp (s • H.basis.basis i) * z))
      (QuotientGroup.mk z)
    change ‖O a (QuotientGroup.mk (H.group.exp (s • H.basis.basis i) * z)) -
      O a (QuotientGroup.mk (H.split (0,1)))‖ ≤ _ at hl
    rw [h,hO a,show -v a-v a = (-2 : ℂ) * v a by ring, norm_mul,
      show ‖(-2 : ℂ)‖ = 2 by norm_num] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (radial_quotient_distance H.basis i s z) hL)
  have hsum : 1 ≤ ∑ a : Fin r, ‖v a‖ := by
    have h : ∑ a : Fin r, ‖v a‖ ^ 2 = 1 := by
      rw [← PiLp.norm_sq_eq_of_L2, hv, one_pow]
    rw [← h]
    exact Finset.sum_le_sum fun a _ => by
      have ha := (PiLp.norm_apply_le v a).trans hv.le
      nlinarith [norm_nonneg (v a)]
  have hsum' : 2 ≤ (r : ℝ) * (L * |s|) := by
    calc
      _ ≤ 2 * ∑ a : Fin r, ‖v a‖ := by linarith
      _ = ∑ a : Fin r, 2 * ‖v a‖ := Finset.mul_sum ..
      _ ≤ ∑ _ : Fin r, L * |s| := Finset.sum_le_sum fun j _ => hcoord j
      _ = _ := by simp
  have hν : 0 < |ν| := abs_pos.mpr hn
  have hs : |s| = 1 / (2 * |ν|) := by
    simp [s, abs_mul]
  rw [hs, ← mul_assoc, mul_one_div] at hsum'
  have hh := (le_div_iff₀ (by positivity : 0 < 2 * |ν|)).mp hsum'
  linarith

private theorem chart_controlled {c J : ℕ}
    (ε : ℝ) (hε : 0 < ε)
    (hRad : ∀ (i : Fin H.dim) (s : ℝ), |s| ≤ ε →
          ∃ (τ : Fin m → ℝ) (U : TaggedCoordinates F m),
            H.group.exp (s • H.basis.basis i) = H.split (τ,H.tagExp U) ∧
            (∀ j, |τ j| ≤ 1/8 ∧ |τ j| ≤ Q A J * |s|) ∧
            ∀ x : Fin m → ℝ, (∀ j, |x j| ≤ 2) →
              ‖G.basis.orderedChart (H.projection (H.tagExp (shear x U)))‖ ≤ Q A J * |s|)
    (lo hi : Fin m → ℝ) (f : G.space.Quotient → ℂ)
    (hf₁ : ∀ z, ‖f z‖ ≤ 1)
    (hf₂ : ∀ z w, ‖f z - f w‖ ≤ Q A c * G.basis.quotientDistance z w) :
    ∃ O : H.space.Quotient → ℂ,
      (∀ z, ‖O z‖ ≤ 1) ∧
      (∀ z w, ‖O z - O w‖ ≤
        ((H.dim : ℝ) * ((m : ℝ) * 8 + Q A c) * Q A J) * H.basis.quotientDistance z w) ∧
      ∀ x (g : H.tagGroup), (∀ j, x j ∈ Set.Ico (chartLower (lo j) (hi j))
        (chartLower (lo j) (hi j) + 1)) →
      O (QuotientGroup.mk (H.split (x,g))) =
        (∏ j, (cutoff (chartLower (lo j) (hi j)) (x j) : ℂ)) *
          f (QuotientGroup.mk (H.projection g)) := by
  let a := fun j => chartLower (lo j) (hi j)
  obtain ⟨O,hO⟩ := exists_chart_observable H a f
  refine ⟨O,chart_observable_bound H a f O 1 hf₁ hO,?_,hO⟩
  let K := ((m : ℝ) * 8 + Q A c) * Q A J
  have hK : 0 ≤ K := by dsimp [K,Q]; positivity
  intro z w
  have hL := InvMulti.observableLipschitzFromRadial H.basis O ε K hε hK ?_ z w
  · simpa only [K, mul_assoc] using hL
  intro i s hs z
  obtain ⟨τ,U,he,hτ,hq⟩ := hRad i s hs
  rw [he]
  have hR : 0 ≤ Q A J * |s| := by unfold Q; positivity
  refine (chart_step H a f O hO (Q A c) (Real.exp_pos _).le hf₁ hf₂
    τ U _ _ hR hR (fun j => (hτ j).1) (fun j => (hτ j).2)
    (fun x hx => hq x (fun j => chart_coordinate_bound _ _ (hx j))) z).trans_eq ?_
  dsimp [K]
  ring

open private two_mul_q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti

theorem observable : observableStatement.{u,v} := by
  intro t c C
  obtain ⟨J,hJ⟩ := radial_bounds.{u,v} t c C
  let E := max (max c C) J
  refine ⟨E+10,?_⟩
  intro A hA N d M B L b q G ht hG m hm H hH r Θ ξ hctrl hunit hfreq
  obtain ⟨ε,hε,hRad⟩ := hJ A hA G H hm hG hH
  obtain ⟨hr,S,l,hS,hl,hSl,_,hLip⟩ := hctrl
  have hLq : l ≤ Q A c := by linarith
  have fbound (a : Fin r) (z : G.space.Quotient) : ‖Θ z a‖ ≤ 1 :=
    (PiLp.norm_apply_le (Θ z) a).trans (hunit z).le
  have flip (a : Fin r) (z w : G.space.Quotient) :
      ‖Θ z a - Θ w a‖ ≤ Q A c * G.basis.quotientDistance z w := by
    refine (PiLp.norm_apply_le (Θ z - Θ w) a).trans ((hLip z w).trans
      (mul_le_mul_of_nonneg_right hLq ?_))
    exact quotientDistance_nonneg G.basis z w
  have hFreq (a : Fin r) : InvPolySpec.HasVerticalFrequency G.space ξ (fun z => Θ z a) :=
    ⟨hfreq.1,hfreq.2.1,fun Z z => hfreq.2.2 Z z a⟩
  let η := ξ.comp (topProjection H ht)
  let K := (H.dim : ℝ) * ((m : ℝ) * 8 + Q A c) * Q A J
  have hK₀ : 0 ≤ K := by dsimp [K,Q]; positivity
  have hK : K ≤ Q A (E+6) := by
    have hCE : C ≤ E := by dsimp [E]; omega
    have hcE : c ≤ E := by dsimp [E]; omega
    have hJE : J ≤ E := le_max_right _ _
    have hdim : (H.dim : ℝ) ≤ Q A E :=
      H.control.1.trans ((power_le_Q _).trans (Q_mono hA hCE))
    have hmE : (m : ℝ) ≤ Q A E := hm.trans ((power_le_Q _).trans (Q_mono hA hcE))
    have hmid : (m : ℝ)*8+Q A c ≤ Q A (E+4) := by
      have h8 : 8 * Q A E ≤ Q A (E+3) := by
        linarith [two_mul_q hA E, two_mul_q hA (E+1), two_mul_q hA (E+2)]
      have h8' : 8 * (m : ℝ) ≤ Q A (E+3) := by linarith
      have hl' := Q_mono hA (show c ≤ E+3 by omega)
      linarith [two_mul_q hA (E+3)]
    calc
      K ≤ Q A E * Q A (E+4) * Q A E :=
        mul_le_mul (mul_le_mul hdim hmid (by unfold Q; positivity) (Real.exp_pos _).le)
          (Q_mono hA hJE) (Real.exp_pos _).le (by unfold Q; positivity)
      _ ≤ Q A (E+5) * Q A E := mul_le_mul_of_nonneg_right
        ((Q_mul_le hA E (E+4)).trans (Q_mono hA (by omega))) (Real.exp_pos _).le
      _ ≤ _ := (Q_mul_le hA (E+5) E).trans (Q_mono hA (by omega))
  have hKgrowth : 1 + K ≤ Q A (E+10) := by
    have h₁ := one_le_Q hA (E+6)
    exact (show 1+K ≤ 2 * Q A (E+6) by linarith).trans
      ((two_mul_q hA _).trans (Q_mono hA (by omega)))
  have hmake (lo hi : Fin m → ℝ) (a : Fin r) :=
    chart_controlled H (c := c) ε hε hRad lo hi (fun z => Θ z a) (fbound a) (flip a)
  refine ⟨η,fun Z => ⟨topProjection H ht Z,exp_topProjection H ht Z,rfl⟩,?_,?_⟩
  · choose O hO₁ hO₂ hO₃ using hmake 0 0
    have hvert a := chart_vertical H ht (fun j => chartLower 0 0)
      ξ (fun z => Θ z a) (hFreq a) (O a) (hO₃ a)
    have hcenter (a : Fin r) : O a (QuotientGroup.mk (H.split (0,1))) = Θ (QuotientGroup.mk 1) a := by
      have hh := hO₃ a 0 1 (by intro j; norm_num [chartLower])
      norm_num [chartLower,cutoff] at hh
      exact hh
    intro i hi
    refine (frequency_bound H Θ hunit η O K hK₀ hO₂ hvert hcenter i hi).trans ?_
    refine (mul_le_mul hr hK hK₀ (Real.exp_pos _).le).trans ?_
    exact (Q_mul_le hA c (E+6)).trans (Q_mono hA (by dsimp [E]; omega))
  · intro s constant amplitude β lo hi hw
    let base : PositiveLayers M.toFilteredLieGroup :=
      fun i => s.lift i.succ (constant i.succ)
    let amp : Fin m → PositiveLayers M.toFilteredLieGroup :=
      fun j i => s.lift i.succ (amplitude i.succ j)
    obtain ⟨p,hp⟩ := adapted_trajectory H base amp β
    refine ⟨p,hp,?_⟩
    intro a
    obtain ⟨O,hO₁,hO₂,hO₃⟩ := hmake lo hi a
    refine ⟨O,⟨1,K,by norm_num,hK₀,hKgrowth,hO₁,hO₂⟩,
      chart_vertical H ht _ ξ _ (hFreq a) O hO₃,hO₃,?_⟩
    exact realize_on_charts H base amp β lo hi hw (fun z => Θ z a) p O hp hO₃

end Quotient

end

end LocalUniformity.InvTwoVariableObservable
