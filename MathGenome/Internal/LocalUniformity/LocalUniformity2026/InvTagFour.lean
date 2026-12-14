import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvTagFour
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvTags
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Abel

open scoped BigOperators Matrix

namespace LocalUniformity.InvTagFour

open Classical InvTagFourSpec GradedSpec InvTagsSpec InvMultidegreeDataSpec
open InvRankDataSpec.Filtration

noncomputable section

universe u v
variable {N : NilpotentLieGroup.{u,v}} {t : ℕ}
  {L : Filtration N (totalDegreeSet 2 t)}

/-- The unsigned and signed equations in a single tag. -/
def RectangleEquation (tag : ℕ) (z : Fin 4 → N.Algebra) : Prop :=
  if tag = 0 then ∀ j, z j = z 0 else z 0 + z 1 = z 2 + z 3

private theorem rectangleEquations_add {tag : ℕ} {z w : Fin 4 → N.Algebra}
    (hz : RectangleEquation tag z) (hw : RectangleEquation tag w) :
    RectangleEquation tag (z + w) := by
  by_cases ht : tag = 0
  · simp only [RectangleEquation, ht, ite_true] at hz hw ⊢
    intro j
    simp only [Pi.add_apply, hz j, hw j]
  · simp only [RectangleEquation, ht, ite_false, Pi.add_apply] at hz hw ⊢
    calc
      (z 0 + w 0) + (z 1 + w 1) = (z 0 + z 1) + (w 0 + w 1) := by abel
      _ = (z 2 + z 3) + (w 2 + w 3) := by rw [hz, hw]
      _ = (z 2 + w 2) + (z 3 + w 3) := by abel

private theorem rectangleEquation_smul {tag : ℕ} {z : Fin 4 → N.Algebra} (r : ℝ)
    (hz : RectangleEquation tag z) : RectangleEquation tag (r • z) := by
  by_cases ht : tag = 0
  · simp only [RectangleEquation, ht, ite_true] at hz ⊢
    intro j
    simp only [Pi.smul_apply, hz j]
  · simp only [RectangleEquation, ht, ite_false, Pi.smul_apply] at hz ⊢
    rw [← smul_add, ← smul_add, hz]

private theorem rectangleEquation_zero (tag : ℕ) :
    RectangleEquation tag (0 : Fin 4 → N.Algebra) := by
  simp [RectangleEquation]

private theorem rectangleEquation_sum {ι : Type*} (s : Finset ι) {tag : ℕ}
    (z : ι → Fin 4 → N.Algebra) (hz : ∀ a ∈ s, RectangleEquation tag (z a)) :
    RectangleEquation tag (∑ a ∈ s, z a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rectangleEquation_zero (N := N) tag
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact rectangleEquations_add (hz _ (Finset.mem_insert_self ..))
      (ih fun b hb => hz b (Finset.mem_insert_of_mem hb))

private theorem rectangleEquation_lie {i j : ℕ} {z w : Fin 4 → N.Algebra}
    (hi : RectangleEquation i z) (hj : RectangleEquation j w) (h : i + j ≤ 1) :
    RectangleEquation (i + j) (fun a => ⁅z a, w a⁆) := by
  by_cases hi0 : i = 0
  · subst i
    simp only [zero_add, RectangleEquation, ite_true] at hi h ⊢
    by_cases hj0 : j = 0
    · simp only [RectangleEquation, hj0, ite_true] at hj ⊢
      intro a
      rw [hi a, hj a]
    · simp only [RectangleEquation, hj0, ite_false] at hj ⊢
      rw [hi 1, hi 2, hi 3, ← lie_add, ← lie_add, hj]
  · have hj0 : j = 0 := by omega
    subst j
    simp only [RectangleEquation, add_zero, hi0, ite_false, ite_true] at hi hj ⊢
    rw [hj 1, hj 2, hj 3, ← add_lie, ← add_lie, hi]

section RectangleCoordinates

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Integer coordinate change for the diagonal and signed-sum equations. -/
def rectangleCoordinates (tag : ℕ) : (Fin 4 → V) ≃ₗ[ℝ] (Fin 4 → V) where
  toFun z := if tag = 0 then ![z 0, z 1 - z 0, z 2 - z 0, z 3 - z 0]
    else ![z 0, z 1, z 2, z 3 + z 2 - (z 0 + z 1)]
  invFun z := if tag = 0 then ![z 0, z 1 + z 0, z 2 + z 0, z 3 + z 0]
    else ![z 0, z 1, z 2, z 3 - z 2 + (z 0 + z 1)]
  left_inv z := by
    funext j
    by_cases h : tag = 0 <;> fin_cases j <;> simp [h] <;> abel
  right_inv z := by
    funext j
    by_cases h : tag = 0 <;> fin_cases j <;> simp [h] <;> abel
  map_add' z w := by
    funext j
    by_cases h : tag = 0 <;> fin_cases j <;> simp [h] <;> abel
  map_smul' r z := by
    funext j
    by_cases h : tag = 0 <;> fin_cases j <;> simp [h, smul_add, smul_sub]

theorem rectangleEquation_iff_coordinates (tag : ℕ) (z : Fin 4 → N.Algebra) :
    RectangleEquation tag z ↔
      ∀ j : Fin 4, (if tag = 0 then j ≠ 0 else j = 3) → rectangleCoordinates tag z j = 0 := by
  by_cases ht : tag = 0
  · simp only [RectangleEquation, ht, ite_true]
    constructor
    · intro hz j hj
      fin_cases j <;> simp_all [rectangleCoordinates]
    · intro hz j
      have h1 : z 1 = z 0 := by
        simpa [rectangleCoordinates, ht, sub_eq_zero] using hz 1 (by decide)
      have h2 : z 2 = z 0 := by
        simpa [rectangleCoordinates, ht, sub_eq_zero] using hz 2 (by decide)
      have h3 : z 3 = z 0 := by
        simpa [rectangleCoordinates, ht, sub_eq_zero] using hz 3 (by decide)
      fin_cases j <;> first | rfl | exact h1 | exact h2 | exact h3
  · simp only [RectangleEquation, ht, ite_false]
    constructor
    · rintro he j rfl
      simp [rectangleCoordinates, ht, he, add_comm]
    · intro he
      have h : z 3 + z 2 = z 0 + z 1 := by
        simpa [rectangleCoordinates, ht, sub_eq_zero] using he 3 rfl
      exact h.symm.trans (add_comm _ _)

end RectangleCoordinates

/-- The rectangle subspace in the square-zero model, expressed before
transport through the exponential coordinates of the grid model. -/
def rectangleSpace (L : Filtration N (totalDegreeSet 2 t)) :
    Submodule ℝ (Fin 4 → supported L (squareZeroSupport : Set _)) where
  carrier := {z | ∀ a : Tag (totalDegreeSet 2 t), RectangleEquation (index a 1)
    (fun j => ((z j : Model L) a : N.Algebra))}
  zero_mem' a := rectangleEquation_zero (index a 1)
  add_mem' hz hw a := rectangleEquations_add (hz a) (hw a)
  smul_mem' r _ hz a := rectangleEquation_smul r (hz a)

private theorem projectAt (S : Set (Fin 2 → ℕ)) (z : Model L)
    (a : Tag (totalDegreeSet 2 t)) :
    project L S z a = if index a ∈ S then z a else 0 := by
  by_cases ha : index a ∈ S <;> simp [project, ha]

private theorem bracketAt (z w : Model L) (a : Tag (totalDegreeSet 2 t)) :
    (bracket L z w a : N.Algebra) =
      ∑ b : Tag (totalDegreeSet 2 t), ∑ c : Tag (totalDegreeSet 2 t),
        if index b + index c = index a then ⁅(z b : N.Algebra), (w c : N.Algebra)⁆ else 0 :=
  rfl

/-- In a surviving bracket component at least one input tag is untagged.
This is the square-zero mechanism for the four rectangle equations. -/
theorem rectangleSpace_project_bracket {z w : Fin 4 → supported L (squareZeroSupport : Set _)}
    (hz : z ∈ rectangleSpace L) (hw : w ∈ rectangleSpace L) :
    ∀ a : Tag (totalDegreeSet 2 t), RectangleEquation (index a 1)
      (fun j => (project L (squareZeroSupport : Set _) (bracket L (z j) (w j)) a : N.Algebra)) := by
  classical
  intro a
  by_cases ha : index a ∈ (squareZeroSupport : Set _)
  · simp only [projectAt, ha, ite_true, bracketAt]
    have hs : RectangleEquation (index a 1) (∑ b : Tag _, ∑ c : Tag _,
      (fun j => if index b + index c = index a then
        ⁅((z j : Model L) b : N.Algebra), ((w j : Model L) c : N.Algebra)⁆ else 0)) := by
      apply rectangleEquation_sum
      intro b _
      apply rectangleEquation_sum
      intro c _
      by_cases hbc : index b + index c = index a
      · have h1 : index b 1 + index c 1 = index a 1 := congrFun hbc 1
        have ha1 : index a 1 ≤ 1 := ha
        simp only [hbc, ite_true]
        rw [← h1]
        exact rectangleEquation_lie (hz b) (hw c) (h1.trans_le ha1)
      · simp only [hbc, ite_false]
        exact rectangleEquation_zero (N := N) (index a 1)
    convert hs using 1
    funext j
    simp only [Finset.sum_apply]
  · simp only [projectAt, ha, ite_false, Submodule.coe_zero]
    exact rectangleEquation_zero (N := N) (index a 1)

/-- The alternating sum of the four evaluations vanishes on the rectangle
space. The statement applies in every homogeneous degree. -/
theorem evaluate_add_eq {z : Fin 4 → supported L (squareZeroSupport : Set _)}
    (hz : z ∈ rectangleSpace L) :
    evaluate L (z 0) + evaluate L (z 1) = evaluate L (z 2) + evaluate L (z 3) := by
  classical
  simp only [evaluate, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.subtype_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have he := hz a
  by_cases ha : index a 1 = 0
  · simp only [RectangleEquation, ha, ite_true] at he
    rw [he 1, he 2, he 3]
  · simpa only [RectangleEquation, ha, ite_false] using he

/-- The ambient degree tail in all four copies of the supported tag model. -/
def rectangleTail (L : Filtration N (totalDegreeSet 2 t)) (i : ℕ) :
    Submodule ℝ (Fin 4 → supported L (squareZeroSupport : Set _)) where
  carrier := {z | ∀ a : Tag (totalDegreeSet 2 t), (tagDegree a).val < i →
    ∀ j, ((z j : Model L) a : N.Algebra) = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hz hw a ha j := by
    change ((_: N.Algebra) + _) = 0
    rw [hz a ha j, hw a ha j, add_zero]
  smul_mem' r _ hz a ha j := by
    change r • ((_: N.Algebra)) = 0
    rw [hz a ha j, smul_zero]

/-- Multiplying individual tag components by real scalars preserves the
square-zero support. -/
def scaleTags (z : supported L (squareZeroSupport : Set _))
    (r : Tag (totalDegreeSet 2 t) → ℝ) : supported L (squareZeroSupport : Set _) :=
  ⟨fun a => r a • (z : Model L) a, by
    change project L (squareZeroSupport : Set _)ᶜ (fun a => r a • (z : Model L) a) = 0
    funext a
    rw [projectAt]
    split
    next ha =>
      have hz : project L (squareZeroSupport : Set _)ᶜ (z : Model L) = 0 := z.property
      have he := congrFun hz a
      rw [projectAt, ite_eq_left ha] at he
      rw [he]
      exact smul_zero _
    next => rfl⟩

/-- The original filtration layer is characterized by vanishing below its
weight and the rectangle equations at its weight. -/
theorem mem_rectangleLayer (i : ℕ) (z : Fin 4 → supported L (squareZeroSupport : Set _)) :
    z ∈ (rectangleSpace L ⊓ rectangleTail L i) ⊔ rectangleTail L (i + 1) ↔
      z ∈ rectangleTail L i ∧
      ∀ a : Tag (totalDegreeSet 2 t), (tagDegree a).val = i →
        RectangleEquation (index a 1) (fun j => ((z j : Model L) a : N.Algebra)) := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y, ⟨hy, hyi⟩, w, hw, rfl⟩
    refine ⟨(rectangleTail L i).add_mem hyi (fun a ha => hw a (by omega)), ?_⟩
    intro a ha
    have hzero : ∀ j, ((w j : Model L) a : N.Algebra) = 0 := hw a (by omega)
    change RectangleEquation (index a 1) (fun j => ((y j : Model L) a : N.Algebra) +
      ((w j : Model L) a : N.Algebra))
    simpa only [hzero, add_zero] using hy a
  · rintro ⟨hzi, hz⟩
    let y := fun j => scaleTags (z j) (fun a => if (tagDegree a).val = i then 1 else 0)
    refine ⟨y, ⟨?_, ?_⟩, z - y, ?_, by abel⟩
    · intro a
      change RectangleEquation (index a 1)
        (fun j => (if (tagDegree a).val = i then (1 : ℝ) else 0) • ((z j : Model L) a : N.Algebra))
      by_cases ha : (tagDegree a).val = i
      · simpa only [ha, ite_true, one_smul] using hz a ha
      · simp only [ha, ite_false, zero_smul]
        exact rectangleEquation_zero (N := N) (index a 1)
    · intro a ha j
      change (if (tagDegree a).val = i then (1 : ℝ) else 0) • ((z j : Model L) a : N.Algebra) = 0
      simp [show (tagDegree a).val ≠ i by omega]
    · intro a ha j
      change ((z j : Model L) a : N.Algebra) -
        (if (tagDegree a).val = i then (1 : ℝ) else 0) • ((z j : Model L) a : N.Algebra) = 0
      by_cases he : (tagDegree a).val = i
      · simp [he]
      · simp [he, hzi a (by omega) j]

/-- An ambient coordinate loses one filtration weight exactly when the
rectangle equation requires it to vanish in its original weight. -/
def rectangleWeight (a : Tag (totalDegreeSet 2 t)) (j : Fin 4) : ℕ :=
  if (if index a 1 = 0 then j ≠ 0 else j = 3) then (tagDegree a).val - 1 else (tagDegree a).val

theorem mem_rectangleLayer_iff_coordinates (i : ℕ)
    (z : Fin 4 → supported L (squareZeroSupport : Set _)) :
    z ∈ (rectangleSpace L ⊓ rectangleTail L i) ⊔ rectangleTail L (i + 1) ↔
      ∀ (a : Tag (totalDegreeSet 2 t)) (j : Fin 4), rectangleWeight a j < i →
        rectangleCoordinates (index a 1) (fun k => ((z k : Model L) a : N.Algebra)) j = 0 := by
  rw [mem_rectangleLayer]
  constructor
  · rintro ⟨hzero, heq⟩ a j hj
    by_cases ha : (tagDegree a).val < i
    · have hz : (fun k => ((z k : Model L) a : N.Algebra)) = 0 := funext (hzero a ha)
      rw [hz, map_zero]
      rfl
    · have hc : (if index a 1 = 0 then j ≠ 0 else j = 3) := by
        by_contra hn
        simp [rectangleWeight, hn, ha] at hj
      have hd : (tagDegree a).val = i := by
        by_cases hi : i = 0
        · simp [hi] at hj
        · simp only [rectangleWeight, hc, ite_true] at hj
          omega
      exact (rectangleEquation_iff_coordinates _ _).mp (heq a hd) j hc
  · intro h
    constructor
    · intro a ha
      have hzero : rectangleCoordinates (index a 1)
          (fun k => ((z k : Model L) a : N.Algebra)) = 0 := by
        funext j
        apply h
        unfold rectangleWeight
        split <;> split <;> omega
      intro j
      have hz := (rectangleCoordinates (V := N.Algebra) (index a 1)).injective
        (hzero.trans ((rectangleCoordinates (V := N.Algebra) (index a 1)).map_zero).symm)
      exact congrFun hz j
    · intro a ha
      apply (rectangleEquation_iff_coordinates _ _).mpr
      intro j hj
      apply h
      simp only [rectangleWeight, hj, ite_true]
      have hpos : (tagDegree a).val ≠ 0 := by
        intro h
        apply a.property.2
        funext v
        have hsum : ∑ j, index a j = 0 := h
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hsum v (Finset.mem_univ v)
      omega

theorem rectangleTail_above_degree {i : ℕ} (hi : t < i) : rectangleTail L i = ⊥ := by
  apply bot_unique
  intro z hz
  rw [Submodule.mem_bot]
  funext j
  apply Subtype.ext
  funext a
  apply Subtype.ext
  exact hz a ((Nat.le_of_lt_succ (tagDegree a).isLt).trans_lt hi) j

private theorem tagDegree_add {a b c : Tag (totalDegreeSet 2 t)}
    (h : index a + index b = index c) :
    (tagDegree a).val + (tagDegree b).val = (tagDegree c).val := by
  change (∑ j, index a j) + (∑ j, index b j) = ∑ j, index c j
  rw [← Finset.sum_add_distrib, ← h]
  rfl

/-- Every positive layer has the bracket required of a degree filtration. -/
theorem rectangleLayer_project_bracket {z w : Fin 4 → supported L (squareZeroSupport : Set _)}
    {i j : ℕ} (hz : z ∈ (rectangleSpace L ⊓ rectangleTail L i) ⊔ rectangleTail L (i + 1))
    (hw : w ∈ (rectangleSpace L ⊓ rectangleTail L j) ⊔ rectangleTail L (j + 1))
    (y : Fin 4 → supported L (squareZeroSupport : Set _))
    (hy : ∀ k, (y k : Model L) =
      project L (squareZeroSupport : Set _) (bracket L (z k) (w k))) :
    y ∈ (rectangleSpace L ⊓ rectangleTail L (i + j)) ⊔ rectangleTail L (i + j + 1) := by
  classical
  obtain ⟨hz0, hzi⟩ := (mem_rectangleLayer i z).mp hz
  obtain ⟨hw0, hwj⟩ := (mem_rectangleLayer j w).mp hw
  rw [mem_rectangleLayer]
  constructor
  · intro a ha k
    rw [hy, projectAt]
    by_cases hs : index a ∈ (squareZeroSupport : Set _)
    · rw [ite_eq_left hs, bracketAt]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases he : index b + index c = index a
      · have hd := tagDegree_add he
        rw [ite_eq_left he]
        by_cases hb : (tagDegree b).val < i
        · rw [hz0 b hb k, zero_lie]
        · rw [hw0 c (by omega) k, lie_zero]
      · exact ite_eq_right he
    · rw [ite_eq_right hs]
      rfl
  · intro a ha
    by_cases hs : index a ∈ (squareZeroSupport : Set _)
    · simp only [hy, projectAt, hs, ite_true, bracketAt]
      have heq : RectangleEquation (index a 1) (∑ b : Tag _, ∑ c : Tag _,
        (fun k => if index b + index c = index a then
          ⁅((z k : Model L) b : N.Algebra), ((w k : Model L) c : N.Algebra)⁆ else 0)) := by
        apply rectangleEquation_sum
        intro b _
        apply rectangleEquation_sum
        intro c _
        by_cases he : index b + index c = index a
        · simp only [he, ite_true]
          by_cases hb : (tagDegree b).val < i
          · simp only [hz0 b hb, zero_lie]
            exact rectangleEquation_zero (N := N) (index a 1)
          · by_cases hc : (tagDegree c).val < j
            · simp only [hw0 c hc, lie_zero]
              exact rectangleEquation_zero (N := N) (index a 1)
            · have hd := tagDegree_add he
              have h1 : index b 1 + index c 1 = index a 1 := congrFun he 1
              have hs1 : index a 1 ≤ 1 := hs
              rw [← h1]
              exact rectangleEquation_lie (hzi b (by omega)) (hwj c (by omega)) (h1.trans_le hs1)
        · simp only [he, ite_false]
          exact rectangleEquation_zero (N := N) (index a 1)
      convert heq using 1
      funext k
      simp only [Finset.sum_apply]
    · simp only [hy, projectAt, hs, ite_false, Submodule.coe_zero]
      exact rectangleEquation_zero (N := N) (index a 1)

/-- Binomial expansion in each tag gives exact coefficients for the translated
logarithms. At its own weight a tag retains its untranslated value. -/
def translatedModelCoefficients (z : Fin 4 → supported L (squareZeroSupport : Set _))
    (x : ℝ) (i : ℕ) : Fin 4 → supported L (squareZeroSupport : Set _) :=
  fun j => scaleTags (z j) fun a =>
    if i ≤ (tagDegree a).val then
      (Nat.choose (tagDegree a).val i : ℝ) * rectangleOffset x j ^ ((tagDegree a).val - i)
    else 0

theorem translatedModelCoefficients_mem (z : Fin 4 → supported L (squareZeroSupport : Set _))
    (hz : z ∈ rectangleSpace L) (x : ℝ) (i : ℕ) :
    translatedModelCoefficients z x i ∈
      (rectangleSpace L ⊓ rectangleTail L i) ⊔ rectangleTail L (i + 1) := by
  rw [mem_rectangleLayer]
  constructor
  · intro a ha j
    change (if i ≤ (tagDegree a).val then
      (Nat.choose (tagDegree a).val i : ℝ) * rectangleOffset x j ^ ((tagDegree a).val - i)
      else 0) • ((z j : Model L) a : N.Algebra) = 0
    simp [show ¬ i ≤ (tagDegree a).val by omega]
  · intro a ha
    change RectangleEquation (index a 1) (fun j =>
      (if i ≤ (tagDegree a).val then
        (Nat.choose (tagDegree a).val i : ℝ) * rectangleOffset x j ^ ((tagDegree a).val - i)
        else 0) • ((z j : Model L) a : N.Algebra))
    simpa only [ha, le_refl, ite_true, Nat.choose_self, Nat.cast_one, Nat.sub_self,
      pow_zero, mul_one, one_smul] using hz a

/-- The unshifted monomial vectors satisfy the tag equations coefficientwise. -/
theorem model_mem_rectangleSpace {d : ℕ} {M : FilteredNilmanifold N t}
    {B : AdaptedIntegralBasis M d} {A : ℝ} {c : ℕ} (s : CoefficientLifts B A c)
    {b : ComponentBases L} {q : ℕ} (G : GridModel b q (squareZeroSupport : Set _))
    {m : ℕ} (constant : ∀ i : Fin (t + 1), CoefficientSpace M.toFilteredLieGroup i)
    (amplitude : ∀ i : Fin (t + 1), Fin m → CoefficientSpace M.toFilteredLieGroup i)
    (β : Fin m → ℝ) (h : Fin 4 → ℤ) (p : Fin 4 → G.space.AdaptedPolynomial)
    (hfract : ∀ j, Int.fract (β j * (h 0 : ℝ)) + Int.fract (β j * (h 1 : ℝ)) =
      Int.fract (β j * (h 2 : ℝ)) + Int.fract (β j * (h 3 : ℝ)))
    (hp : ∀ j, IsModelTrajectory s G constant amplitude β (h j) (p j)) (n : ℝ) :
    (fun j => G.coordinates.symm (∑ i : Fin (t + 1), n ^ i.val • (p j).coefficient i))
      ∈ rectangleSpace L := by
  intro a
  let z : Fin 4 → supported L (squareZeroSupport : Set _) :=
    fun j => G.coordinates.symm (∑ i : Fin (t + 1), n ^ i.val • (p j).coefficient i)
  change RectangleEquation (index a 1) (fun j => ((z j : Model L) a : N.Algebra))
  by_cases ha : index a ∈ (squareZeroSupport : Set _)
  · by_cases ha0 : index a 1 = 0
    · simp only [RectangleEquation, ha0, ite_true]
      intro j
      rw [hp j n a ha, hp 0 n a ha]
      simp [ha0]
    · simp only [RectangleEquation, ha0, ite_false]
      rw [hp 0 n a ha, hp 1 n a ha, hp 2 n a ha, hp 3 n a ha]
      simp only [ha0, ite_false]
      rw [← smul_add, ← smul_add]
      congr 1
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_smul, ← add_smul, hfract]
  · have hz (j : Fin 4) : ((z j : Model L) a : N.Algebra) = 0 := by
      have he : project L (squareZeroSupport : Set _)ᶜ (z j : Model L) = 0 := (z j).property
      have he' := congrFun he a
      rw [projectAt, ite_eq_left (show index a ∈ (squareZeroSupport : Set _)ᶜ from ha)] at he'
      rw [he']
      rfl
    simp only [hz]
    exact rectangleEquation_zero (index a 1)

private theorem sum_choose_shift (n x : ℝ) (d t : ℕ) (h : d ≤ t) :
    (∑ i : Fin (t + 1), n ^ i.val *
      (if i.val ≤ d then (Nat.choose d i.val : ℝ) * x ^ (d - i.val) else 0)) =
      (n + x) ^ d := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => n ^ i *
    (if i ≤ d then (Nat.choose d i : ℝ) * x ^ (d - i) else 0))]
  rw [add_pow]
  calc
    _ = ∑ i ∈ Finset.range (d + 1), n ^ i *
        (if i ≤ d then (Nat.choose d i : ℝ) * x ^ (d - i) else 0) := by
      apply Eq.symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i hi hni
      rw [ite_eq_right (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hni), mul_zero]
    _ = _ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      ring

set_option maxHeartbeats 800000 in
/-- The coefficients give the translated logarithm exactly for every real
translation and every value of the polynomial variable. -/
theorem translatedModelCoefficients_eval {d : ℕ} {M : FilteredNilmanifold N t}
    {B : AdaptedIntegralBasis M d} {A : ℝ} {c : ℕ} (s : CoefficientLifts B A c)
    {b : ComponentBases L} {q : ℕ} (G : GridModel b q (squareZeroSupport : Set _))
    {m : ℕ} (constant : ∀ i : Fin (t + 1), CoefficientSpace M.toFilteredLieGroup i)
    (amplitude : ∀ i : Fin (t + 1), Fin m → CoefficientSpace M.toFilteredLieGroup i)
    (β : Fin m → ℝ) (h : Fin 4 → ℤ) (p : Fin 4 → G.space.AdaptedPolynomial)
    (hp : ∀ j, IsModelTrajectory s G constant amplitude β (h j) (p j))
    (n x : ℝ) (j : Fin 4) :
    let z := fun j : Fin 4 => G.coordinates.symm (∑ i : Fin (t + 1), (p j).coefficient i)
    (∑ i : Fin (t + 1), n ^ i.val • translatedModelCoefficients z x i.val j) =
      G.coordinates.symm (∑ i : Fin (t + 1),
        (n + rectangleOffset x j) ^ i.val • (p j).coefficient i) := by
  dsimp only
  apply Subtype.ext
  funext a
  apply Subtype.ext
  let z (k : Fin 4) := G.coordinates.symm (∑ i : Fin (t + 1), (p k).coefficient i)
  let f : supported L (squareZeroSupport : Set _) →ₗ[ℝ] N.Algebra :=
    ((L.layer (index a)).subtype.comp (LinearMap.proj a)).comp
      (supported L (squareZeroSupport : Set _)).subtype
  change f (∑ i : Fin (t + 1), n ^ i.val • translatedModelCoefficients z x i.val j) = _
  rw [map_sum f]
  simp only [map_smul f]
  change (∑ i : Fin (t + 1), n ^ i.val •
    ((if i.val ≤ (tagDegree a).val then
      (Nat.choose (tagDegree a).val i.val : ℝ) *
        rectangleOffset x j ^ ((tagDegree a).val - i.val) else 0) •
      ((z j : Model L) a : N.Algebra))) = _
  simp only [smul_smul, ← Finset.sum_smul]
  rw [sum_choose_shift n (rectangleOffset x j) (tagDegree a).val t (Nat.le_of_lt_succ (tagDegree a).isLt)]
  by_cases ha : index a ∈ (squareZeroSupport : Set _)
  · have hz := hp j 1 a ha
    simp only [one_pow, one_smul] at hz
    change ((z j : Model L) a : N.Algebra) = _ at hz
    rw [hz, hp j (n + rectangleOffset x j) a ha]
  · have vanish (w : supported L (squareZeroSupport : Set _)) : ((w : Model L) a : N.Algebra) = 0 := by
      have hw : project L (squareZeroSupport : Set _)ᶜ (w : Model L) = 0 := w.property
      have hwa := congrFun hw a
      rw [projectAt, ite_eq_left (show index a ∈ (squareZeroSupport : Set _)ᶜ from ha)] at hwa
      rw [hwa]
      rfl
    rw [vanish, smul_zero, vanish]

private theorem fourPhases {a b c d : ℝ} (h : a + b = c + d) (u v w z : ℂ) :
    (additivePhase a * u) * (additivePhase b * v) *
      conjugate ((additivePhase c * w) * (additivePhase d * z)) =
    u * v * conjugate (w * z) := by
  have hphase (x y : ℝ) : additivePhase x * additivePhase y = additivePhase (x + y) := by
    unfold additivePhase
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hunit (x : ℝ) : additivePhase x * conjugate (additivePhase x) = 1 := by
    have hn : ‖additivePhase x‖ = 1 := by
      unfold additivePhase
      rw [Complex.norm_exp]
      simp [Complex.mul_re, Complex.mul_im]
    change additivePhase x * (starRingEnd ℂ) (additivePhase x) = 1
    rw [Complex.mul_conj', hn]
    norm_num
  calc
    _ = (additivePhase a * additivePhase b) * (u * v) *
      conjugate ((additivePhase c * additivePhase d) * (w * z)) := by
        rw [show additivePhase a * u * (additivePhase b * v) =
          additivePhase a * additivePhase b * (u * v) by ring,
          show additivePhase c * w * (additivePhase d * z) =
          additivePhase c * additivePhase d * (w * z) by ring]
    _ = (additivePhase (c + d) * conjugate (additivePhase (c + d))) *
      (u * v * conjugate (w * z)) := by
        rw [hphase, hphase, h]
        simp only [conjugate, star_mul]
        ring
    _ = _ := by rw [hunit, one_mul]

/-- The signed product of any four components is invariant under a rectangle
of top-layer central translations. -/
theorem observable_cancel {b : ComponentBases L} {q k : ℕ}
    (G : GridModel b q (squareZeroSupport : Set _))
    (ηplus : N.Algebra →ₗ[ℝ] ℝ)
    (ξ : lieLayerSpace G.space.toFilteredLieGroup t →ₗ[ℝ] ℝ)
    (Θ : G.space.Quotient → EuclideanSpace ℂ (Fin k)) (hΘ : HasVectorVerticalFrequency ξ Θ)
    (hξ : ∀ Z : lieLayerSpace G.space.toFilteredLieGroup t,
      ξ Z = ηplus (evaluate L (G.coordinates.symm (Z : G.group.Algebra))))
    (Z : Fin 4 → lieLayerSpace G.space.toFilteredLieGroup t)
    (hZ : (fun j => G.coordinates.symm (Z j : G.group.Algebra)) ∈ rectangleSpace L)
    (a : Fin 4 → Fin k) (x : Fin 4 → G.space.Quotient) :
    let w := fun j : Fin 4 => Θ (G.group.exp (Z j : G.group.Algebra) • x j) (a j)
    let v := fun j : Fin 4 => Θ (x j) (a j)
    w 0 * w 1 * conjugate (w 2 * w 3) = v 0 * v 1 * conjugate (v 2 * v 3) := by
  dsimp
  simp only [hΘ.2.2]
  apply fourPhases
  simp_rw [hξ]
  rw [← map_add ηplus, ← map_add ηplus, evaluate_add_eq hZ]

section LowerDegree

variable {P : NilpotentLieGroup.{u,v}} {k d : ℕ}
  {Y : FilteredNilmanifold P (k + 1)} (hY : Y.layer (k + 1) = ⊥)

/-- The same nilmanifold with the vacuous highest layer removed from its degree
bound. The lattice, filtration subgroups, and ordered coordinates stay equal. -/
def lowerDegree : FilteredNilmanifold P k where
  lattice := Y.lattice
  isLattice := Y.isLattice
  layer := Y.layer
  layer_zero := Y.layer_zero
  layer_one := Y.layer_one
  decreasing := Y.decreasing
  trivial _ hi := bot_unique ((Y.decreasing (Nat.succ_le_of_lt hi)).trans hY.le)
  commutator_le := Y.commutator_le
  closed := Y.closed
  connected := Y.connected
  rational := Y.rational

def lowerDegreeBasis (B : AdaptedIntegralBasis Y d) : AdaptedIntegralBasis (lowerDegree hY) d where
  basis := B.basis
  ideal_tail := B.ideal_tail
  adapted_tail := B.adapted_tail
  bijective := B.bijective
  integral := B.integral

def lowerDegreePolynomial (p : Y.AdaptedPolynomial) :
    (lowerDegree hY).AdaptedPolynomial where
  coefficient i := p.coefficient i.castSucc
  mem_layer i := p.mem_layer i.castSucc

theorem lowerDegreePolynomial_eval (p : Y.AdaptedPolynomial) (n : ℝ) :
    (lowerDegreePolynomial hY p).eval (lowerDegree hY) n = p.eval Y n := by
  have hz : p.coefficient (Fin.last (k + 1)) = 0 := by
    have hm : P.exp (p.coefficient (Fin.last (k + 1))) ∈ Y.layer (k + 1) :=
      p.mem_layer (Fin.last (k + 1))
    rw [hY, Subgroup.mem_bot] at hm
    apply (Bch.diffeomorphism P).1.injective
    exact hm.trans (ExpDerivative.exponential P).1.1.symm
  change P.exp (∑ i : Fin (k + 1), n ^ i.val • p.coefficient i.castSucc) =
    P.exp (∑ i : Fin (k + 2), n ^ i.val • p.coefficient i)
  congr 1
  conv_rhs => rw [Fin.sum_univ_castSucc, hz, smul_zero, add_zero]
  rfl

end LowerDegree

open InvSizeSpec InvExtensionSpec

open private lipConstants optimal_lipConstant from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra
open private q_le_q q_mul_q budget_ge_height ceil_q two_le_q two_mul_q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti

/-- Remove a final filtration layer when the scalar test is invariant along
its central orbits, with the quantitative bound in the inverse convention. -/
theorem descendLastLayer (k c : ℕ) : ∃ C : ℕ,
    ∀ (A : ℝ), 2 ≤ A →
    ∀ {G : NilpotentLieGroup.{u,v}} {d : ℕ}
      {X : FilteredNilmanifold G (k+1)} (B : AdaptedIntegralBasis X d)
      (p : X.AdaptedPolynomial) (F : X.Quotient → ℂ),
      ControlledModel B A c → ControlledObservable B A c F →
      (∀ z ∈ lieLayerSpace X.toFilteredLieGroup (k+1), ∀ x,
        F (G.exp z • x) = F x) →
      ∃ (P : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold P k)
        (e : ℕ) (E : AdaptedIntegralBasis Y e) (r : Y.AdaptedPolynomial)
        (f : Y.Quotient → ℂ), ControlledModel E A C ∧ ControlledObservable E A C f ∧
        ∀ n : ℝ, f (QuotientGroup.mk (r.eval Y n)) = F (QuotientGroup.mk (p.eval X n)) := by
  obtain ⟨D, hD⟩ := InvRankAlgebra.quotient.{u,v} (k+1)
  obtain ⟨Bnd, hBnd⟩ := Grids.budget.2.2 D c c
  refine ⟨max c Bnd + 1, ?_⟩
  intro A hA G d X B p F hB hF hinv
  obtain ⟨hd, M, hM, hMA, hB⟩ := hB
  have hBD := hBnd A d M hA hM hd hMA
  have hB1 : 1 ≤ GridsSpec.budget d M D := hM.trans (budget_ge_height d M D hM)
  obtain ⟨P, Y, e, E, π, lin, he, hh, _, _, hsurj, _, _, _, _, hrank, hpoly, hobs⟩ :=
    hD G d M X B 1 hM hB Nat.one_pos
  have htop : lieLayerSpace Y.toFilteredLieGroup (k+1) = ⊥ := by
    rw [← (InvRankAlgebra.lastSpaces P (k+1) Y.toFilteredLieGroup).1]
    exact hrank
  have hY : Y.layer (k+1) = ⊥ := by
    refine bot_unique fun g hg => ?_
    have hl : P.log g ∈ lieLayerSpace Y.toFilteredLieGroup (k+1) := by
      rw [← SetLike.mem_coe, InvRankAlgebra.layer P (k+1) Y.toFilteredLieGroup]
      change P.exp (P.log g) ∈ Y.layer (k+1)
      rwa [(Bch.diffeomorphism P).2.1]
    rw [htop, Submodule.mem_bot] at hl
    rw [Subgroup.mem_bot, ← (Bch.diffeomorphism P).2.1 g, hl]
    exact (ExpDerivative.exponential P).1.1
  obtain ⟨r, hr⟩ := hpoly p
  obtain ⟨s, l, hs, hl, hsl, hsup, hlip⟩ := hF
  have hLF : B.LipschitzObservable F := ⟨l, hl, hlip⟩
  have hz : ∀ z ∈ lastBracketSpace X.toFilteredLieGroup 1, ∀ x, F (G.exp z • x) = F x := by
    rw [(InvRankAlgebra.lastSpaces G (k+1) X.toFilteredLieGroup).1]
    exact hinv
  obtain ⟨f, hf, hfn, hfs, hbound⟩ := hobs F hLF hz
  have htopF : (⨆ x, ‖F x‖) ≤ s := ciSup_le hsup
  have hoptF : sInf (lipConstants B F) ≤ l :=
    csInf_le ⟨0, fun _ h => h.1⟩ ⟨hl, hlip⟩
  have hNormF : B.lipschitzNorm F ≤ Q A c :=
    (add_le_add htopF hoptF).trans hsl
  have hfsup (y : Y.Quotient) : ‖f y‖ ≤ s := by
    refine Quotient.inductionOn' y fun g => ?_
    obtain ⟨x, rfl⟩ := hsurj g
    rw [hfn]
    exact hsup _
  let SF := ⨆ x : Y.Quotient, ‖f x‖
  have hSF : 0 ≤ SF := by
    exact (norm_nonneg _).trans (le_ciSup (f := fun y : Y.Quotient => ‖f y‖)
      ⟨s, Set.forall_mem_range.mpr hfsup⟩ (QuotientGroup.mk (1 : P.G)))
  have hopt := optimal_lipConstant E f hf
  let Y' := lowerDegree hY
  let E' := lowerDegreeBasis hY E
  refine ⟨P, Y', e, E', lowerDegreePolynomial hY r, f, ?_, ?_, ?_⟩
  · refine ⟨?_, GridsSpec.budget d M D, hB1, hBD.trans (q_le_q hA (by omega)), hh⟩
    exact (show (e : ℝ) ≤ d by exact_mod_cast he).trans
      (hd.trans (pow_le_pow_right₀ (by linarith) (by omega)))
  · refine ⟨SF, sInf (lipConstants E f), hSF, hopt.1, ?_, ?_, ?_⟩
    · have hFn0 : 0 ≤ B.lipschitzNorm F := by
        have hbdd : BddAbove (Set.range fun x : X.Quotient => ‖F x‖) :=
          ⟨s, Set.forall_mem_range.mpr hsup⟩
        have h0 := le_ciSup hbdd (QuotientGroup.mk (1 : G.G) : X.Quotient)
        exact add_nonneg ((norm_nonneg _).trans h0) (optimal_lipConstant B F hLF).1
      change _ ≤ Q A (max c Bnd + 1)
      change (GridsSpec.budget d M D : ℝ) ≤ Q A Bnd at hBD
      exact (hbound.trans (mul_le_mul hBD hNormF hFn0 (Real.exp_nonneg _))).trans
        (by simpa only [max_comm] using q_mul_q hA Bnd c)
    · intro y
      exact le_ciSup (f := fun z : Y.Quotient => ‖f z‖) ⟨s, Set.forall_mem_range.mpr hfsup⟩ y
    · have hc (v : List P.G) (x y : P.G) : E'.chainCost x v y = E.chainCost x v y := by
        induction v generalizing x with
        | nil => rfl
        | cons z v ih =>
          simp only [AdaptedIntegralBasis.chainCost, ih]
          rfl
      intro x y
      have heq : E'.quotientDistance x y = E.quotientDistance x y := by
        unfold AdaptedIntegralBasis.quotientDistance AdaptedIntegralBasis.chainDistance
        simp only [hc]
        rfl
      rw [heq]
      exact hopt.2 x y
  · intro n
    change f (QuotientGroup.mk ((lowerDegreePolynomial hY r).eval Y' n)) = _
    rw [lowerDegreePolynomial_eval, hr, hfn]

open scoped GradedSpec

private local instance powerBracket (G : NilpotentLieGroup.{0,0}) :
    InvBCHSpec.RealLieBracket (Fin 4 → G.Algebra) where
  bracket x y j := ⁅x j, y j⁆
  add_lie x y z := funext fun j => add_lie (x j) (y j) (z j)
  lie_add x y z := funext fun j => lie_add (x j) (y j) (z j)
  lie_self x := funext fun j => lie_self (x j)
  leibniz_lie x y z := funext fun j => leibniz_lie (x j) (y j) (z j)
  lie_smul r x y := funext fun j => lie_smul r (x j) (y j)

private local instance powerLieRingModule (G : NilpotentLieGroup.{0,0}) :
    LieRingModule (Fin 4 → G.Algebra) (Fin 4 → G.Algebra) :=
  lieRingSelfModule

private def powerProjection (G : NilpotentLieGroup.{0,0}) (j : Fin 4) :
    (Fin 4 → G.Algebra) →ₗ⁅ℝ⁆ G.Algebra where
  toLinearMap := LinearMap.proj j
  map_lie' := rfl

private theorem powerNilpotent (G : NilpotentLieGroup.{0,0}) (s : ℕ)
    (hG : G.lowerCentral (s+1) = ⊥) :
    (LieModule.lowerCentralSeries ℝ (Fin 4 → G.Algebra) (Fin 4 → G.Algebra) s :
      LieIdeal ℝ (Fin 4 → G.Algebra)) = ⊥ := by
  change LieModule.lowerCentralSeries ℝ G.Algebra G.Algebra s = ⊥ at hG
  apply bot_unique
  intro v hv
  change v = 0
  funext j
  let f := powerProjection G j
  have hm := LieIdeal.lowerCentralSeries_map_eq s (f := f)
    (show Function.Surjective f from fun y => ⟨fun _ => y, rfl⟩)
  have hj := LieIdeal.mem_map (f := f) hv
  have hm0 := hm.trans hG
  exact (Eq.mp (congrArg (fun I : LieIdeal ℝ G.Algebra => f v ∈ I) hm0) hj : f v = 0)

private def powerBasis {G : NilpotentLieGroup.{0,0}} {d : ℕ} (b : Module.Basis (Fin d) ℝ G.Algebra) :
    Module.Basis (Fin (Fintype.card (Σ _ : Fin 4, Fin d))) ℝ (Fin 4 → G.Algebra) :=
  (Pi.basis fun _ : Fin 4 => b).reindex (Fintype.equivFin _)

private theorem powerBasis_repr {G : NilpotentLieGroup.{0,0}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ G.Algebra) (x : Fin 4 → G.Algebra) (i : Σ _ : Fin 4, Fin d) :
    (powerBasis b).repr x (Fintype.equivFin _ i) = b.repr (x i.1) i.2 := by
  simp [powerBasis]

private theorem powerBasis_apply {G : NilpotentLieGroup.{0,0}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ G.Algebra) (i : Σ _ : Fin 4, Fin d) :
    powerBasis b (Fintype.equivFin _ i) = Pi.single i.1 (b i.2) := by
  simp [powerBasis]

open private layer_one layer_bracket layer_trivial layer_antitone filtration_nilpotent
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra

private def powerLayer {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    (F : FilteredLieGroup G k) (i : ℕ) :
    LieSubalgebra ℝ (Fin 4 → G.Algebra) where
  toSubmodule := Submodule.pi Set.univ (fun _ => lieLayerSpace F i)
  lie_mem' {x y} hx hy := by
    intro j hj
    exact layer_antitone F (Nat.le_add_right i i)
      (layer_bracket (hx j hj) (hy j hj))

private theorem powerLayer_top {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    (F : FilteredLieGroup G k) (i : ℕ) (hi : i ≤ 1) :
    powerLayer F i = ⊤ := by
  have h : lieLayerSpace F i = ⊤ := top_unique (layer_one F ▸ layer_antitone F hi)
  apply top_unique
  intro x _ j _
  rw [h]
  trivial

private theorem powerLayer_span {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d) (i : ℕ)
    (r : ℕ) (hr : X.lieLayer i = (basisTail (fun j => B.basis j) r : Set G.Algebra)) :
    (powerLayer X.toFilteredLieGroup i).toSubmodule =
      Submodule.span ℝ (powerBasis B.basis '' {j | r ≤
        ((Fintype.equivFin (Σ _ : Fin 4, Fin d)).symm j).2.val}) := by
  have hL : lieLayerSpace X.toFilteredLieGroup i = basisTail (fun j => B.basis j) r :=
    SetLike.coe_injective ((InvRankAlgebra.layer G k X.toFilteredLieGroup i).trans hr)
  apply le_antisymm
  · intro z hz
    have hz' (j : Fin 4) : z j ∈ basisTail (fun j => B.basis j) r :=
      hL ▸ hz j trivial
    suffices hOne : ∀ j : Fin 4, Pi.single j (z j) ∈
        Submodule.span ℝ (powerBasis B.basis '' {j | r ≤
          ((Fintype.equivFin (Σ _ : Fin 4, Fin d)).symm j).2.val}) by
      rw [← Finset.univ_sum_single z]
      exact Submodule.sum_mem _ fun j _ => hOne j
    intro j
    suffices H : ∀ x ∈ basisTail (fun j => B.basis j) r, Pi.single j x ∈
        Submodule.span ℝ (powerBasis B.basis '' {l | r ≤
          ((Fintype.equivFin (Σ _ : Fin 4, Fin d)).symm l).2.val}) by
      exact H _ (hz' j)
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      apply Submodule.subset_span
      refine ⟨Fintype.equivFin _ (⟨j, l⟩ : Σ _ : Fin 4, Fin d), ?_, powerBasis_apply _ _⟩
      simpa using hl
    | zero => simp
    | add x y hx hy hx' hy' =>
      rw [Pi.single_add]
      exact Submodule.add_mem _ hx' hy'
    | smul c x hx hx' =>
      rw [Pi.single_smul]
      exact Submodule.smul_mem _ _ hx'
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨a, rfl⟩ := (Fintype.equivFin (Σ _ : Fin 4, Fin d)).surjective a
    rw [powerBasis_apply]
    intro j _
    rw [hL]
    by_cases h : a.1 = j
    · have ha' : r ≤ a.2.val := by simpa using ha
      let v : Fin 4 → G.Algebra := Pi.single a.1 (B.basis a.2)
      have he : v j = B.basis a.2 := by simp [v, h]
      change v j ∈ _
      rw [he]
      exact Submodule.subset_span ⟨a.2, ha', rfl⟩
    · rw [Pi.single_eq_of_ne (Ne.symm h)]
      exact Submodule.zero_mem _

set_option maxHeartbeats 1000000 in
/-- A controlled common covering nilmanifold for four copies of one model.
Its projection maps preserve the original evaluation and lattice. -/
private theorem powerModel (k c : ℕ) : ∃ C : ℕ, ∀ (A : ℝ), 2 ≤ A →
    ∀ {G : NilpotentLieGroup.{0,0}} {d : ℕ}
      {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d),
      ControlledModel B A c →
      ∃ (P : NilpotentLieGroup.{0,0}) (Y : FilteredNilmanifold P k)
        (e : ℕ) (E : AdaptedIntegralBasis Y e)
        (a : (Fin 4 → G.Algebra) ≃ₗ⁅ℝ⁆ P.Algebra) (f : Fin 4 → P.G →* G.G),
        ControlledModel E A C ∧
        (∀ i z, a z ∈ Y.lieLayer i ↔ ∀ j, z j ∈ X.lieLayer i) ∧
        (∀ j z, f j (P.exp (a z)) = G.exp (z j)) ∧
        (∀ j, Y.lattice ≤ X.lattice.comap (f j)) ∧
        (∀ j i l, RationalEntryHeightAtMost (B.basis.repr (a.symm (E.basis i) j) l) (Q A C)) ∧
        (∀ i j l, RationalEntryHeightAtMost
          (E.basis.repr (a (Pi.single j (B.basis i))) l) (Q A C)) := by
  let c₁ := c + 2
  obtain ⟨D, hD⟩ := InvGrid.latticeOfLieAlgebra.{0,0,0} k k c₁
  refine ⟨max c₁ (D+1), ?_⟩
  intro A hA G d X B hB
  obtain ⟨hd, M, hM, hMA, hb⟩ := hB
  let b := powerBasis B.basis
  let S := powerLayer X.toFilteredLieGroup
  have hq : Q A c ≤ Q A c₁ := q_le_q hA (by dsimp [c₁]; omega)
  have hq1 : 1 ≤ Q A c₁ := by
    unfold Q power
    rw [← Real.exp_zero, Real.exp_le_exp]
    positivity
  have hzero : RationalEntryHeightAtMost 0 (Q A c₁) :=
    ⟨0, by simp, by simpa [rationalHeight] using hq1⟩
  have hone : RationalEntryHeightAtMost 1 (Q A c₁) :=
    ⟨1, by simp, by simpa [rationalHeight] using hq1⟩
  have hA0 : 0 ≤ A := by linarith
  have hA4 : (4 : ℝ) ≤ A ^ 2 := by nlinarith
  have hcount : ControlledCount A c₁ (Fintype.card (Σ _ : Fin 4, Fin d)) := by
    simp only [ControlledCount, power, Fintype.card_sigma, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    rw [show c₁ = c + 2 from rfl, pow_add, mul_comm (A ^ c)]
    exact mul_le_mul hA4 hd (Nat.cast_nonneg _) (by positivity)
  have hc4 : ControlledCount A c₁ 4 := by
    exact hA4.trans (pow_le_pow_right₀ (by linarith) (by dsimp [c₁]; omega))
  have hdc : ControlledCount A c₁ d :=
    hd.trans (pow_le_pow_right₀ (by linarith) (by dsimp [c₁]; omega))
  have hG := filtration_nilpotent X.toFilteredLieGroup
  have hH {x : ℝ} {R T : ℝ} (hx : RationalEntryHeightAtMost x R) (hr : R ≤ T) :
      RationalEntryHeightAtMost x T := by
    obtain ⟨r, he, hh⟩ := hx
    exact ⟨r, he, hh.trans hr⟩
  have hspan (i : ℕ) (_ : i ≤ k) :
      ∃ (m : ℕ) (v : Fin m → Fin 4 → G.Algebra), LinearIndependent ℝ v ∧
        Submodule.span ℝ (Set.range v) = (S i).toSubmodule ∧
        ∀ j l, RationalEntryHeightAtMost (b.repr (v j) l) (Q A c₁) := by
    obtain ⟨r, _, hr⟩ := B.adapted_tail i
    let I : Set (Fin (Fintype.card (Σ _ : Fin 4, Fin d))) :=
      {j | r ≤ ((Fintype.equivFin (Σ _ : Fin 4, Fin d)).symm j).2.val}
    letI : Fintype I := Fintype.ofFinite _
    let e := (Fintype.equivFin I).symm
    let v (j : Fin (Fintype.card I)) := b (e j).val
    refine ⟨_, v, b.linearIndependent.comp _ (Subtype.val_injective.comp e.injective), ?_, ?_⟩
    · rw [powerLayer_span B i r hr]
      congr 1
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨(e j).val, (e j).property, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        let z : I := ⟨j,hj⟩
        refine ⟨e.symm z, ?_⟩
        change b (e (e.symm z)).val = b z.val
        rw [e.apply_symm_apply]
    · intro j l
      rw [show v j = b (e j).val from rfl, Module.Basis.repr_self_apply]
      split <;> assumption
  have hb' (i j l : Fin (Fintype.card (Σ _ : Fin 4, Fin d))) :
      RationalEntryHeightAtMost (b.repr ⁅b i,b j⁆ l) (Q A c₁) := by
    obtain ⟨i, rfl⟩ := (Fintype.equivFin (Σ _ : Fin 4, Fin d)).surjective i
    obtain ⟨j, rfl⟩ := (Fintype.equivFin (Σ _ : Fin 4, Fin d)).surjective j
    obtain ⟨l, rfl⟩ := (Fintype.equivFin (Σ _ : Fin 4, Fin d)).surjective l
    change RationalEntryHeightAtMost ((powerBasis B.basis).repr
      ⁅powerBasis B.basis (Fintype.equivFin _ i), powerBasis B.basis (Fintype.equivFin _ j)⁆
        (Fintype.equivFin _ l)) _
    rw [powerBasis_repr, powerBasis_apply, powerBasis_apply]
    let vi : Fin 4 → G.Algebra := Pi.single i.1 (B.basis i.2)
    let vj : Fin 4 → G.Algebra := Pi.single j.1 (B.basis j.2)
    change RationalEntryHeightAtMost (B.basis.repr ⁅vi l.1, vj l.1⁆ l.2) _
    by_cases hi : l.1 = i.1
    · by_cases hj : i.1 = j.1
      · simpa [vi, vj, hi, hj, Pi.single_apply] using hH (hb i.2 j.2 l.2) (hMA.trans hq)
      · simpa [vi, vj, hi, hj, Pi.single_apply] using hzero
    · simpa [vi, vj, hi, Pi.single_apply] using hzero
  have hT (j : Fin 4) :
      G.lowerCentral (k+1) = ⊥ ∧ ControlledCount A c₁ d ∧
      B.structureConstantsHeightAtMost (Q A c₁) ∧
      ∀ i l, RationalEntryHeightAtMost (B.basis.repr (powerProjection G j (b i)) l) (Q A c₁) := by
    refine ⟨hG, hdc, fun i j l => hH (hb i j l) (hMA.trans hq), ?_⟩
    intro i l
    obtain ⟨i, rfl⟩ := (Fintype.equivFin (Σ _ : Fin 4, Fin d)).surjective i
    change RationalEntryHeightAtMost (B.basis.repr
      (powerBasis B.basis (Fintype.equivFin _ i) j) l) _
    rw [powerBasis_apply]
    by_cases hi : j = i.1
    · rw [hi, Pi.single_eq_same, Module.Basis.repr_self_apply]
      split <;> assumption
    · rw [Pi.single_eq_of_ne hi, map_zero, Finsupp.zero_apply]
      exact hzero
  have hFD : FiniteDimensional ℝ (Fin 4 → G.Algebra) := b.finiteDimensional_of_finite
  obtain ⟨P, φ, a, q, Y, E, _, hφ, _, _, hΓ, hF, hE, hforward, hreverse, hmaps⟩ :=
    @hD A hA (Fin 4 → G.Algebra) inferInstance inferInstance hFD (powerBracket G) _ 4
      b S (fun _ : Fin 4 => G) (fun _ => d) (fun _ => X) (fun _ => B)
      (powerProjection G) (powerNilpotent G k hG)
      (powerLayer_top X.toFilteredLieGroup 0 (by decide)) (powerLayer_top X.toFilteredLieGroup 1 le_rfl)
      (fun i j hij z hz l hl => layer_antitone X.toFilteredLieGroup hij (hz l hl))
      (fun i hi => bot_unique fun z hz => funext fun j => by
        have hh : z j ∈ lieLayerSpace X.toFilteredLieGroup i := hz j trivial
        rw [layer_trivial X.toFilteredLieGroup hi, Submodule.mem_bot] at hh
        exact hh)
      (fun i j _ _ hz ht l hl => layer_bracket (hz l hl) (ht l hl))
      hcount hc4 hb' hspan hT
  have hP := filtration_nilpotent Y.toFilteredLieGroup
  let f (j : Fin 4) := Graded.exponentialMap k k hP hG ((powerProjection G j).comp a.symm.toLieHom)
  have hf j z : f j (P.exp (a z)) = G.exp (z j) := by
    rw [show f j = Graded.exponentialMap k k hP hG ((powerProjection G j).comp a.symm.toLieHom) from rfl,
      Graded.exponentialMap_exp]
    change G.exp ((a.symm (a z)) j) = _
    rw [a.symm_apply_apply]
  have hC : Q A D ≤ Q A (max c₁ (D+1)) := q_le_q hA (by omega)
  obtain ⟨hCeil, hCeil'⟩ := ceil_q hA D
  refine ⟨P,Y,_,E,a,f,⟨hcount.trans (pow_le_pow_right₀ (by linarith) (by omega)),
    ⌈Q A D⌉₊, hCeil, hCeil'.trans (q_le_q hA (le_max_right ..)),
    fun i j l => hH (hE i j l) (Nat.le_ceil _)⟩, ?_, hf, ?_, ?_, ?_⟩
  · intro i z
    rw [hF]
    change (∀ j : Fin 4, j ∈ (Set.univ : Set (Fin 4)) → z j ∈ lieLayerSpace X.toFilteredLieGroup i) ↔ _
    have he := InvRankAlgebra.layer G k X.toFilteredLieGroup i
    constructor
    · intro h j
      exact Eq.mp (congrArg (fun S : Set G.Algebra => z j ∈ S) he) (h j trivial)
    · intro h j _
      exact Eq.mpr (congrArg (fun S : Set G.Algebra => z j ∈ S) he) (h j)
  · intro j g hg
    change f j g ∈ X.lattice
    change g ∈ (Y.lattice : Set P.G) at hg
    rw [hΓ] at hg
    obtain ⟨z, hz, rfl⟩ := hg
    have hh := (congrArg (f j) (hφ (b.equivFun.symm z))).symm.trans (hf j (b.equivFun.symm z))
    exact Eq.mpr (congrArg (fun w : G.G => w ∈ X.lattice) hh) (hmaps j z hz)
  · intro j i l
    apply hH _ hC
    rw [← powerBasis_repr B.basis _ ⟨j,l⟩]
    exact hforward _ _
  · intro i j l
    apply hH _ hC
    rw [← powerBasis_apply B.basis ⟨j,i⟩]
    exact hreverse _ _

section RectangleFiltration

variable {b : ComponentBases L} {q : ℕ}
  (G : GridModel b q (squareZeroSupport : Set _)) {P : NilpotentLieGroup.{0,0}}
  (a : (Fin 4 → G.group.Algebra) ≃ₗ⁅ℝ⁆ P.Algebra)

private def productTagCoordinates :
    P.Algebra ≃ₗ[ℝ] (Fin 4 → supported L (squareZeroSupport : Set _)) :=
  a.toLinearEquiv.symm.trans (LinearEquiv.piCongrRight fun _ => G.coordinates.symm)

private def rectangleLayer (L : Filtration N (totalDegreeSet 2 t)) (i : ℕ) :
    Submodule ℝ (Fin 4 → supported L (squareZeroSupport : Set _)) :=
  (rectangleSpace L ⊓ rectangleTail L i) ⊔ rectangleTail L (i+1)

private theorem rectangleLayer_antitone : Antitone (rectangleLayer L) := by
  intro i j hij z hz
  obtain ⟨h1,h2⟩ := (mem_rectangleLayer j z).mp hz
  refine (mem_rectangleLayer i z).mpr ⟨fun b hb => h1 b (hb.trans_le hij), ?_⟩
  intro b hb
  by_cases h : i = j
  · exact h2 b (hb.trans h)
  · have hz₀ : (fun k => ((z k : Model L) b : N.Algebra)) = 0 :=
      funext (h1 b (by omega))
    rw [hz₀]
    exact rectangleEquation_zero (index b 1)

open private tag_degree_pos mem_supported from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

private theorem rectangleLayer_zero : rectangleLayer L 0 = ⊤ := by
  apply top_unique
  intro z _
  apply (mem_rectangleLayer 0 z).mpr
  refine ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun b hb => ?_⟩
  have hp : 1 ≤ (tagDegree b).val := tag_degree_pos b
  omega

set_option maxHeartbeats 550000 in
private def relativeFiltration : Filtration P (totalDegreeSet 1 t) where
  layer β := (rectangleLayer L (β 0)).comap (productTagCoordinates G a).toLinearMap
  layer_zero := by
    change (rectangleLayer L 0).comap _ = _
    rw [rectangleLayer_zero, Submodule.comap_top]
  decreasing _ _ hab := Submodule.comap_mono (rectangleLayer_antitone (hab 0))
  trivial β hβ := by
    have hdeg : t < β 0 := by
      by_contra! hn
      apply hβ
      simpa [totalDegreeSet, InvPolySpec.totalDegree] using hn
    have hh : rectangleLayer L (β 0) = ⊥ := by
      simp only [rectangleLayer, rectangleTail_above_degree hdeg,
        rectangleTail_above_degree (hdeg.trans (Nat.lt_succ_self _)), inf_bot_eq, bot_sup_eq]
    rw [hh]
    apply bot_unique
    intro z hz
    change productTagCoordinates G a z = 0 at hz
    exact (productTagCoordinates G a).injective (hz.trans (map_zero _).symm)
  bracket_mem {α β x y} hx hy := by
    change productTagCoordinates G a ⁅x,y⁆ ∈ rectangleLayer L (α 0 + β 0)
    apply rectangleLayer_project_bracket hx hy
    intro j
    change (G.coordinates.symm (a.symm ⁅x, y⁆ j) : Model L) = _
    rw [a.symm.map_lie]
    change (G.coordinates.symm ⁅a.symm x j, a.symm y j⁆ : Model L) =
      project L (squareZeroSupport : Set _) (bracket L
        (G.coordinates.symm (a.symm x j)) (G.coordinates.symm (a.symm y j)))
    simpa only [LinearEquiv.apply_symm_apply] using
      G.bracket_coordinates (G.coordinates.symm (a.symm x j)) (G.coordinates.symm (a.symm y j))

private theorem relativeFiltration_totalLayer (i : ℕ) (hi : 0 < i) :
    InvMultiSpec.totalLayer (relativeFiltration G a) i =
      (rectangleLayer L i).comap (productTagCoordinates G a).toLinearMap := by
  apply le_antisymm
  · refine iSup_le fun β => iSup_le fun _ => iSup_le fun h => ?_
    have hh : i ≤ β 0 := by
      simpa only [InvPolySpec.totalDegree, Fin.sum_univ_one] using (le_max_right 1 i).trans h
    exact Submodule.comap_mono (rectangleLayer_antitone hh)
  · by_cases ht : i ≤ t
    · let β : Fin 1 → ℕ := fun _ => i
      have hb : β ∈ (totalDegreeSet 1 t).indices := by
        simpa [β, totalDegreeSet, InvPolySpec.totalDegree] using ht
      have hw : max 1 i ≤ InvPolySpec.totalDegree β := by
        simpa [β, InvPolySpec.totalDegree] using (max_eq_right (Nat.succ_le_of_lt hi)).le
      exact le_iSup_of_le β (le_iSup_of_le hb (le_iSup_of_le hw le_rfl))
    · have hh := rectangleTail_above_degree (L := L) (not_le.mp ht)
      have hh' := rectangleTail_above_degree (L := L) ((not_le.mp ht).trans (Nat.lt_succ_self _))
      simp only [rectangleLayer, hh, hh', inf_bot_eq, bot_sup_eq]
      intro z hz
      change productTagCoordinates G a z = 0 at hz
      have hz0 := (productTagCoordinates G a).injective (hz.trans (map_zero _).symm)
      rw [hz0]
      exact Submodule.zero_mem _

private theorem relative_top {Z : P.Algebra}
    (hZ : Z ∈ InvMultiSpec.totalLayer (relativeFiltration G a) t) (ht : 0 < t) :
    productTagCoordinates G a Z ∈ rectangleSpace L ∧
      ∀ j, a.symm Z j ∈ lieLayerSpace G.space.toFilteredLieGroup t := by
  rw [relativeFiltration_totalLayer G a t ht] at hZ
  change productTagCoordinates G a Z ∈ rectangleLayer L t at hZ
  simp only [rectangleLayer, rectangleTail_above_degree (Nat.lt_succ_self t), sup_bot_eq] at hZ
  refine ⟨hZ.1, fun j => ?_⟩
  refine Eq.mpr (congrArg (fun S : Set G.group.Algebra => a.symm Z j ∈ S)
    (InvRankAlgebra.layer G.group t G.space.toFilteredLieGroup t)) ?_
  let z := G.coordinates.symm (a.symm Z j)
  have he : G.coordinates z = a.symm Z j := G.coordinates.apply_symm_apply _
  refine Eq.mp (congrArg (fun w : G.group.Algebra => w ∈ G.space.lieLayer t) he)
    ((G.ordinary_coordinates t z).mpr ?_)
  apply mem_supported.mpr
  intro b hb
  have hd : (tagDegree b).val < t := by
    change ¬ max 1 t ≤ (tagDegree b).val at hb
    omega
  apply Subtype.ext
  exact hZ.2 b hd j

private def unaryIndex (t : ℕ) : InvPolySpec.MultiIndex 1 t ≃ Fin (t+1) where
  toFun β := ⟨β.val 0, Nat.lt_succ_of_le (by simpa [InvPolySpec.totalDegree] using β.property)⟩
  invFun i := ⟨fun _ => i.val, by simpa [InvPolySpec.totalDegree] using Nat.le_of_lt_succ i.isLt⟩
  left_inv β := Subtype.ext (funext fun j => by have h : j = 0 := Subsingleton.elim ..; simp [h])
  right_inv _ := rfl

private def relativeTrajectory (z : Fin 4 → supported L (squareZeroSupport : Set _))
    (hz : z ∈ rectangleSpace L) (x : ℝ) : Trajectory (relativeFiltration G a) where
  coefficient β := (productTagCoordinates G a).symm (translatedModelCoefficients z x (β.val 0))
  mem_layer β := by
    change (productTagCoordinates G a) ((productTagCoordinates G a).symm
      (translatedModelCoefficients z x (β.val 0))) ∈ rectangleLayer L (β.val 0)
    rw [LinearEquiv.apply_symm_apply]
    exact translatedModelCoefficients_mem z hz x (β.val 0)

private theorem relativeTrajectory_log (z : Fin 4 → supported L (squareZeroSupport : Set _))
    (hz : z ∈ rectangleSpace L) (x n : ℝ) :
    productTagCoordinates G a ((relativeTrajectory G a z hz x).logPolynomial (fun _ => n)) =
      fun j => ∑ i : Fin (t+1), n ^ i.val • translatedModelCoefficients z x i.val j := by
  rw [Trajectory.logPolynomial, map_sum]
  simp only [map_smul, relativeTrajectory, LinearEquiv.apply_symm_apply, InvPolySpec.monomial,
    Fin.prod_univ_one]
  funext j
  rw [Finset.sum_apply]
  exact Fintype.sum_equiv (unaryIndex t) _ _ (fun _ => rfl)

end RectangleFiltration

section ProductObservable

variable {P G : NilpotentLieGroup.{0,0}} {k d e m : ℕ}
  {X : FilteredNilmanifold G k} {Y : FilteredNilmanifold P k}
  (f : Fin 4 → P.G →* G.G) (hf : ∀ j, Y.lattice ≤ X.lattice.comap (f j))
  (Θ : X.Quotient → EuclideanSpace ℂ (Fin m)) (a : Fin 4 → Fin m)

private def rectangleProduct (y : Y.Quotient) : ℂ :=
  let w := fun j => Θ (cosetMap (f j) (hf j) y) (a j)
  w 0 * w 1 * conjugate (w 2 * w 3)

private theorem mul_sub_bound (u v x y : ℂ) (hu : ‖u‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖u*v - x*y‖ ≤ ‖u-x‖ + ‖v-y‖ := by
  rw [show u*v - x*y = (u-x)*y + u*(v-y) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h1 := mul_le_mul_of_nonneg_left hy (norm_nonneg (u-x))
  have h2 := mul_le_mul_of_nonneg_right hu (norm_nonneg (v-y))
  linarith

/-- Transfer the unit-vector observable to the fourfold common covering. -/
private theorem rectangleProduct_control
    (B : AdaptedIntegralBasis X d) (E : AdaptedIntegralBasis Y e)
    {A : ℝ} {C D : ℕ} (hA : 2 ≤ A)
    (hΘ : ControlledObservable B A C Θ) (hu : IsUnitVectorObservable Θ)
    (hmetric : ∀ j x y, B.quotientDistance (cosetMap (f j) (hf j) x) (cosetMap (f j) (hf j) y) ≤
      Q A D * E.quotientDistance x y) :
    ControlledObservable E A (max C D + 4) (rectangleProduct f hf Θ a) := by
  obtain ⟨s,l,hs,hl,hsl,_,hLip⟩ := hΘ
  have hv (y : X.Quotient) (j : Fin m) : ‖Θ y j‖ ≤ 1 :=
    (PiLp.norm_apply_le (Θ y) j).trans_eq (hu y)
  have hv₁ (x y : X.Quotient) (j : Fin m) :
      ‖Θ x j - Θ y j‖ ≤ l * B.quotientDistance x y :=
    (PiLp.norm_apply_le (Θ x - Θ y) j).trans (hLip x y)
  have hQ : 4 * (l * Q A D) ≤ Q A (max C D + 3) := by
    have hp : l * Q A D ≤ Q A (max C D + 1) :=
      (mul_le_mul_of_nonneg_right (by linarith : l ≤ Q A C) (Real.exp_nonneg _)).trans
        (q_mul_q hA C D)
    have h2 := two_mul_q hA (max C D + 1)
    have h3 := two_mul_q hA (max C D + 2)
    linarith
  refine ⟨1, 4 * (l * Q A D), by norm_num, mul_nonneg (by norm_num) (mul_nonneg hl (Real.exp_nonneg _)), ?_, ?_, ?_⟩
  · have h2 := two_mul_q hA (max C D + 3)
    have h1 := two_le_q hA (max C D + 3)
    linarith
  · intro x
    unfold rectangleProduct conjugate
    simp only [norm_mul, norm_star]
    have h1 := mul_le_one₀ (hv (cosetMap (f 0) (hf 0) x) (a 0))
      (norm_nonneg (Θ (cosetMap (f 1) (hf 1) x) (a 1))) (hv _ _)
    have h2 := mul_le_one₀ (hv (cosetMap (f 2) (hf 2) x) (a 2))
      (norm_nonneg (Θ (cosetMap (f 3) (hf 3) x) (a 3))) (hv _ _)
    exact mul_le_one₀ h1 (by positivity) h2
  · intro x y
    let u (j : Fin 4) := Θ (cosetMap (f j) (hf j) x) (a j)
    let v (j : Fin 4) := Θ (cosetMap (f j) (hf j) y) (a j)
    have hdiff (j : Fin 4) :
        ‖u j - v j‖ ≤ l * (Q A D * E.quotientDistance x y) :=
      (hv₁ _ _ _).trans (mul_le_mul_of_nonneg_left (hmetric j x y) hl)
    change ‖u 0 * u 1 * star (u 2 * u 3) - v 0 * v 1 * star (v 2 * v 3)‖ ≤ _
    refine (mul_sub_bound _ _ _ _
      (by rw [norm_mul]; exact mul_le_one₀ (hv _ _) (norm_nonneg _) (hv _ _))
      (by rw [norm_star, norm_mul]; exact mul_le_one₀ (hv _ _) (norm_nonneg _) (hv _ _))).trans ?_
    rw [← star_sub, norm_star]
    have h₁ := mul_sub_bound (u 0) (u 1) (v 0) (v 1) (hv _ _) (hv _ _)
    have h₂ := mul_sub_bound (u 2) (u 3) (v 2) (v 3) (hv _ _) (hv _ _)
    simp only [mul_assoc]
    linarith [hdiff 0, hdiff 1, hdiff 2, hdiff 3]

end ProductObservable

/-- Restrict a unary test to the first layer, then remove a top layer on
which the original test is invariant. The bounded normalization is supplied
by the quantitative restriction theorem. -/
private theorem restrictAndDescend (k c : ℕ) : ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ {G : NilpotentLieGroup.{0,0}} {d : ℕ}
      {X : FilteredNilmanifold G (k+1)} (B : AdaptedIntegralBasis X d)
      (L : Filtration G (totalDegreeSet 1 (k+1)))
      (F : ScalarTest L X),
      G.lowerCentral (k+2) = ⊥ → F.IsControlled B A c →
      (∀ z ∈ InvMultiSpec.totalLayer L (k+1), (∀ x : G.Algebra, ⁅z,x⁆ = 0) ∧
        ∀ y : X.Quotient, F.observable (G.exp z • y) = F.observable y) →
      ∃ (P : NilpotentLieGroup.{0,0}) (Y : FilteredNilmanifold P k)
        (e : ℕ) (E : AdaptedIntegralBasis Y e) (r : Y.AdaptedPolynomial)
        (f : Y.Quotient → ℂ), ControlledModel E A C ∧ ControlledObservable E A C f ∧
        ∀ n : ℝ, f (QuotientGroup.mk (r.eval Y n)) = F.eval (fun _ => n) := by
  obtain ⟨D, hD⟩ := InvMulti.restrictTotal.{0,0,0} 1 (k+1) (k+1) (k+1) c
  obtain ⟨C, hC⟩ := descendLastLayer.{0,0} k (D+1)
  refine ⟨C, ?_⟩
  intro A hA G d X B L F hG hF hi
  obtain ⟨H, P, Y, e, E, f, S, l, a, γ, q, p, F', hS, hH, _, _, _, hexp, hLat, hLayer,
    _, hcount, hconst, _, _, _, _, _, _, _, _, hobs, hF', heval, hcenter⟩ :=
    hD X B L A F le_rfl hG hA hF
  let p' : Y.AdaptedPolynomial :=
    ⟨fun i => p.coefficient ((unaryIndex (k+1)).symm i), fun i => by
      have hh := p.mem_layer ((unaryIndex (k+1)).symm i)
      change _ ∈ Y.lieLayer (InvPolySpec.totalDegree ((unaryIndex (k+1)).symm i).val) at hh
      rw [show InvPolySpec.totalDegree ((unaryIndex (k+1)).symm i).val = i.val from
        Fin.sum_univ_one _] at hh
      exact hh⟩
  have hp' (n : ℝ) : p'.eval Y n = p.eval (fun _ => n) := by
    change P.exp (∑ i : Fin (k+2), n ^ i.val • p.coefficient ((unaryIndex (k+1)).symm i)) =
      P.exp (∑ β, InvPolySpec.monomial β.val (fun _ => n) • p.coefficient β)
    apply congrArg P.exp
    refine Fintype.sum_equiv (unaryIndex (k+1)).symm _ _ fun i => ?_
    rw [show InvPolySpec.monomial ((unaryIndex (k+1)).symm i).val (fun _ => n) =
      n ^ i.val from Fin.prod_univ_one _]
  have hModel : ControlledModel E A (D+1) := by
    obtain ⟨h1,h2⟩ := ceil_q hA D
    refine ⟨hcount.trans (pow_le_pow_right₀ (by linarith) (by omega)), ⌈Q A D⌉₊, h1, h2, ?_⟩
    intro i j l
    obtain ⟨x, hx, hh⟩ := hconst i j l
    exact ⟨x, hx, hh.trans (Nat.le_ceil _)⟩
  have hF'' : ControlledObservable E A (D+1) F' := by
    obtain ⟨s,l,hs,hl,hsl,hb,hp⟩ := hF'
    exact ⟨s,l,hs,hl,hsl.trans (q_le_q hA (by omega)),hb,hp⟩
  have hz (z) (hz : z ∈ lieLayerSpace Y.toFilteredLieGroup (k+1)) (x : Y.Quotient) :
      F' (P.exp z • x) = F' x := by
    have hz' : z ∈ Y.lieLayer (k+1) := by
      exact (InvRankAlgebra.layer P (k+1) Y.toFilteredLieGroup (k+1) ▸ hz :
        z ∈ Y.toFilteredLieGroup.lieLayer (k+1))
    obtain ⟨hc, ho⟩ := hi _ ((hLayer (k+1) z).mp hz')
    refine Quotient.inductionOn' x fun g => ?_
    change F' (QuotientGroup.mk (P.exp z * g)) = F' (QuotientGroup.mk g)
    rw [(hcenter (l z : G.Algebra) hc z rfl).2.2 g, ho, hobs]
  obtain ⟨R, W, j, A', r', f', hm, hfo, heq⟩ := hC A hA E p' F' hModel hF'' hz
  refine ⟨R,W,j,A',r',f',hm,hfo,fun n => ?_⟩
  exact (heq n).trans ((congrArg (fun g : P.G => F' (QuotientGroup.mk g)) (hp' n)).trans
    (heval (fun _ => n)))

open private coordinate_norm_le norm_le_entryHeight from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra

/-- Projection along an exponential-coordinate Lie map has controlled
Lipschitz constant whenever its matrix has controlled height. -/
private theorem controlledCosetMap (k c : ℕ) : ∃ D : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ {P G : NilpotentLieGroup.{0,0}} {d e : ℕ}
      {X : FilteredNilmanifold G k} {Y : FilteredNilmanifold P k}
      (B : AdaptedIntegralBasis X d) (E : AdaptedIntegralBasis Y e)
      (f : P.G →* G.G) (hf : Y.lattice ≤ X.lattice.comap f)
      (T : P.Algebra →ₗ[ℝ] G.Algebra),
      ControlledModel B A c → ControlledModel E A c →
      (∀ z, f (P.exp z) = G.exp (T z)) →
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (T (E.basis i)) j) (Q A c)) →
      ∀ x y, B.quotientDistance (cosetMap f hf x) (cosetMap f hf y) ≤
        Q A D * E.quotientDistance x y := by
  obtain ⟨D, hD⟩ := ChainMetric.lieMapComparison.{0,0} k k k k
  obtain ⟨C, hC⟩ := Grids.budget.2.2 D (c+1) (c+2)
  refine ⟨C, ?_⟩
  intro A hA P G d e X Y B E f hf T hB hE hexp hT
  obtain ⟨hd, M, hM, hMQ, hB⟩ := hB
  obtain ⟨he, M', hM', hMQ', hE⟩ := hE
  let H := ⌈Q A (c+1)⌉₊
  have hq : Q A c ≤ H := (q_le_q hA (by omega)).trans (Nat.le_ceil _)
  obtain ⟨hH, hHQ⟩ := ceil_q hA (c+1)
  have heQ : (e : ℝ) ≤ Q A c := by
    have h := Real.add_one_le_exp (power A c)
    change (e : ℝ) ≤ power A c at he
    unfold Q
    linarith
  have hN : (e : ℝ) * Q A c ≤ (H : ℝ) :=
    calc
      _ ≤ Q A c * Q A c := mul_le_mul_of_nonneg_right heQ (Real.exp_nonneg _)
      _ ≤ Q A (c+1) := by simpa only [max_self] using q_mul_q hA c c
      _ ≤ _ := Nat.le_ceil _
  have hEH : ChartSpec.RationalBasis E.basis H := fun i j l => by
    obtain ⟨x, hx, hh⟩ := hE i j l
    exact ⟨x,hx,hh.trans (hMQ'.trans hq)⟩
  have hBH : ChartSpec.RationalBasis B.basis H := fun i j l => by
    obtain ⟨x, hx, hh⟩ := hB i j l
    exact ⟨x,hx,hh.trans (hMQ.trans hq)⟩
  let U : (Fin e → ℝ) →ₗ[ℝ] (Fin d → ℝ) := B.basis.equivFun.toLinearMap.comp
    (T.comp E.basis.equivFun.symm.toLinearMap)
  let V := U.toContinuousLinearMap
  have hV : ‖V‖ ≤ (H : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _)
    intro x
    have h := coordinate_norm_le E.basis B.basis T (Real.exp_nonneg (power A c))
      (fun i j => norm_le_entryHeight (hT i j)) (E.basis.equivFun.symm x)
    change ‖U x‖ ≤ _
    change ‖B.basis.equivFun (T (E.basis.equivFun.symm x))‖ ≤ _ at h
    change _ ≤ (e * Q A c) * ‖E.basis.equivFun (E.basis.equivFun.symm x)‖ at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _))
  have hlog (g : P.G) : ChartSpec.logCoords B.basis (f g) = V (ChartSpec.logCoords E.basis g) := by
    have hg : G.log (f g) = T (P.log g) := by
      have hh := hexp (P.log g)
      rw [(Bch.diffeomorphism P).2.1] at hh
      rw [hh, (Bch.diffeomorphism G).1]
    change B.basis.equivFun (G.log (f g)) =
      B.basis.equivFun (T (E.basis.equivFun.symm (E.basis.equivFun (P.log g))))
    rw [hg, LinearEquiv.symm_apply_apply]
  have hDim : ((e+d : ℕ) : ℝ) ≤ A ^ (c+1) := by
    rw [Nat.cast_add, pow_succ]
    have hh := mul_le_mul_of_nonneg_left hA (show 0 ≤ A ^ c by positivity)
    change (e : ℝ) ≤ A ^ c at he
    change (d : ℝ) ≤ A ^ c at hd
    linarith
  have hbd : ChainMetricSpec.budget (e+d) H D ≤ Q A C :=
    hC A (e+d) H hA hH hDim hHQ
  have hdq (x y : Y.Quotient) : 0 ≤ E.quotientDistance x y :=
    by
      obtain ⟨m, _, hm⟩ := (ChainMetric.quotientMetric P k e Y E).1
      letI := m
      rw [← hm]
      exact dist_nonneg
  intro x y
  refine Quotient.inductionOn₂' x y fun g h => ?_
  have hp := (hD P G e d H Y X E B (filtration_nilpotent Y.toFilteredLieGroup)
    (filtration_nilpotent X.toFilteredLieGroup) hH hEH hBH f V hV hlog hf).2 g h
  exact hp.trans (mul_le_mul_of_nonneg_right hbd (hdq _ _))

section RectangleTest

variable {b : ComponentBases L} {q : ℕ}
  (G : GridModel b q (squareZeroSupport : Set _)) {P : NilpotentLieGroup.{0,0}}
  {Y : FilteredNilmanifold P t}
  (a : (Fin 4 → G.group.Algebra) ≃ₗ⁅ℝ⁆ P.Algebra)
  (f : Fin 4 → P.G →* G.group.G) (hf : ∀ j, Y.lattice ≤ G.space.lattice.comap (f j))
  {m : ℕ} (Θ : G.space.Quotient → EuclideanSpace ℂ (Fin m)) (j₀ : Fin 4 → Fin m)

private theorem rectangleTest_central
    (hproj : ∀ j z, f j (P.exp (a z)) = G.group.exp (z j))
    (ξ : lieLayerSpace G.space.toFilteredLieGroup t →ₗ[ℝ] ℝ)
    (ηplus : N.Algebra →ₗ[ℝ] ℝ)
    (hξ : ∀ Z : lieLayerSpace G.space.toFilteredLieGroup t,
      ξ Z = ηplus (evaluate L (G.coordinates.symm (Z : G.group.Algebra))))
    (hΘ : HasVectorVerticalFrequency ξ Θ) (ht : 0 < t)
    (Z : P.Algebra) (hZ : Z ∈ InvMultiSpec.totalLayer (relativeFiltration G a) t) :
    (∀ x : P.Algebra, ⁅Z,x⁆ = 0) ∧
    (∀ y : Y.Quotient, rectangleProduct f hf Θ j₀ (P.exp Z • y) =
      rectangleProduct f hf Θ j₀ y) := by
  obtain ⟨hK, htop⟩ := relative_top G a hZ ht
  let z (j : Fin 4) : lieLayerSpace G.space.toFilteredLieGroup t := ⟨a.symm Z j, htop j⟩
  have hc (j : Fin 4) (x : G.group.Algebra) : ⁅a.symm Z j,x⁆ = 0 := hΘ.1 (z j) x
  constructor
  · intro x
    apply a.symm.injective
    change a.symm ⁅Z, x⁆ = a.symm 0
    rw [a.symm.map_lie, show a.symm 0 = 0 from a.symm.toLinearEquiv.map_zero]
    funext j
    exact hc j (a.symm x j)
  · intro y
    refine Quotient.inductionOn' y fun g => ?_
    have hfZ (j : Fin 4) : f j (P.exp Z) = G.group.exp (z j : G.group.Algebra) := by
      have h := hproj j (a.symm Z)
      rwa [a.apply_symm_apply] at h
    have he (j : Fin 4) :
        cosetMap (f j) (hf j) (P.exp Z • (QuotientGroup.mk g : Y.Quotient)) =
          G.group.exp (z j : G.group.Algebra) • (QuotientGroup.mk (f j g) : G.space.Quotient) := by
      change (QuotientGroup.mk (f j (P.exp Z * g)) : G.space.Quotient) = _
      rw [map_mul, hfZ]
      rfl
    have he' (j : Fin 4) :
        cosetMap (f j) (hf j) (QuotientGroup.mk g) = (QuotientGroup.mk (f j g) : G.space.Quotient) := rfl
    have hrect : (fun j => G.coordinates.symm (z j : G.group.Algebra)) ∈ rectangleSpace L := hK
    change rectangleProduct f hf Θ j₀ (P.exp Z • (QuotientGroup.mk g : Y.Quotient)) =
      rectangleProduct f hf Θ j₀ (QuotientGroup.mk g)
    let obs (y : Fin 4 → G.space.Quotient) : ℂ :=
      Θ (y 0) (j₀ 0) * Θ (y 1) (j₀ 1) * conjugate (Θ (y 2) (j₀ 2) * Θ (y 3) (j₀ 3))
    change obs (fun j => cosetMap (f j) (hf j) (P.exp Z • (QuotientGroup.mk g : Y.Quotient))) =
      obs (fun j => cosetMap (f j) (hf j) (QuotientGroup.mk g))
    exact (congrArg obs (funext he)).trans
      ((observable_cancel G ηplus ξ Θ hΘ hξ z hrect j₀ (fun j => QuotientGroup.mk (f j g))).trans
        (congrArg obs (funext he')).symm)

set_option maxHeartbeats 750000 in
private theorem rectangleTest_eval
    (hproj : ∀ j z, f j (P.exp (a z)) = G.group.exp (z j))
    {d : ℕ} {M : FilteredNilmanifold N t} {B : AdaptedIntegralBasis M d}
    {A : ℝ} {c : ℕ} (s : CoefficientLifts B A c)
    {r : ℕ} (constant : ∀ i : Fin (t+1), CoefficientSpace M.toFilteredLieGroup i)
    (amplitude : ∀ i : Fin (t+1), Fin r → CoefficientSpace M.toFilteredLieGroup i)
    (β : Fin r → ℝ) (h : Fin 4 → ℤ) (p : Fin 4 → G.space.AdaptedPolynomial)
    (hp : ∀ j, IsModelTrajectory s G constant amplitude β (h j) (p j))
    (x n : ℝ) (z : Fin 4 → supported L (squareZeroSupport : Set _))
    (hz : z = fun j => G.coordinates.symm (∑ i : Fin (t+1), (p j).coefficient i))
    (hK : z ∈ rectangleSpace L) :
    let value := fun j : Fin 4 => Θ
      (QuotientGroup.mk ((p j).eval G.space (n + rectangleOffset x j))) (j₀ j)
    (⟨relativeTrajectory G a z hK x, rectangleProduct f hf Θ j₀⟩ :
      ScalarTest (relativeFiltration G a) Y).eval (fun _ => n) =
      value 0 * value 1 * conjugate (value 2 * value 3) := by
  let trajectory := relativeTrajectory G a z hK x
  have he (j : Fin 4) :
      f j (trajectory.eval (fun _ => n)) = (p j).eval G.space (n + rectangleOffset x j) := by
    let Z := trajectory.logPolynomial (fun _ => n)
    change f j (P.exp Z) = _
    rw [← a.apply_symm_apply Z, hproj]
    apply congrArg G.group.exp
    apply G.coordinates.symm.injective
    change productTagCoordinates G a Z j = _
    rw [show Z = trajectory.logPolynomial (fun _ => n) from rfl]
    rw [relativeTrajectory_log]
    change (∑ i : Fin (t+1), n ^ i.val • translatedModelCoefficients z x i.val j) = _
    subst z
    exact translatedModelCoefficients_eval s G constant amplitude β h p hp n x j
  have he' (j : Fin 4) :
      cosetMap (f j) (hf j) (QuotientGroup.mk (trajectory.eval (fun _ => n))) =
        QuotientGroup.mk ((p j).eval G.space (n + rectangleOffset x j)) :=
    congrArg QuotientGroup.mk (he j)
  let obs (y : Fin 4 → G.space.Quotient) : ℂ :=
    Θ (y 0) (j₀ 0) * Θ (y 1) (j₀ 1) * conjugate (Θ (y 2) (j₀ 2) * Θ (y 3) (j₀ 3))
  exact congrArg obs (funext he')

end RectangleTest

/-- The degree reduction once the product nilmanifold and the rational
rectangle filtration have been controlled in the observable coordinates. -/
private theorem fourFactorFromGeometry (t c : ℕ) : ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ} {M : FilteredNilmanifold N t}
      (B : AdaptedIntegralBasis M d) {c₀ : ℕ} (s : CoefficientLifts B A c₀)
      {L : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases L} {q : ℕ}
      (G : GridModel b q (squareZeroSupport : Set _))
      {P : NilpotentLieGroup.{0,0}} {Y : FilteredNilmanifold P t} {e : ℕ}
      (E : AdaptedIntegralBasis Y e)
      (a : (Fin 4 → G.group.Algebra) ≃ₗ⁅ℝ⁆ P.Algebra)
      (f : Fin 4 → P.G →* G.group.G) (hf : ∀ j, Y.lattice ≤ G.space.lattice.comap (f j)),
      0 < t →
      ControlledFiltration E A c (relativeFiltration G a) →
      (∀ j z, f j (P.exp (a z)) = G.group.exp (z j)) →
      (∀ j x y, G.basis.quotientDistance (cosetMap (f j) (hf j) x) (cosetMap (f j) (hf j) y) ≤
        Q A c * E.quotientDistance x y) →
      ∀ {m : ℕ} (Θ : G.space.Quotient → EuclideanSpace ℂ (Fin m))
        (ηplus : N.Algebra →ₗ[ℝ] ℝ) (ξ : lieLayerSpace G.space.toFilteredLieGroup t →ₗ[ℝ] ℝ),
      ControlledObservable G.basis A c Θ → IsUnitVectorObservable Θ →
      HasVectorVerticalFrequency ξ Θ →
      (∀ Z : lieLayerSpace G.space.toFilteredLieGroup t,
        ξ Z = ηplus (evaluate L (G.coordinates.symm (Z : G.group.Algebra)))) →
      ∀ {r : ℕ} (constant : ∀ i : Fin (t+1), CoefficientSpace M.toFilteredLieGroup i)
        (amplitude : ∀ i : Fin (t+1), Fin r → CoefficientSpace M.toFilteredLieGroup i)
        (β : Fin r → ℝ) (h : Fin 4 → ℤ) (p : Fin 4 → G.space.AdaptedPolynomial),
        (∀ j, Int.fract (β j * (h 0 : ℝ)) + Int.fract (β j * (h 1 : ℝ)) =
          Int.fract (β j * (h 2 : ℝ)) + Int.fract (β j * (h 3 : ℝ))) →
        (∀ j, IsModelTrajectory s G constant amplitude β (h j) (p j)) →
        ∀ (j₀ : Fin 4 → Fin m) (x : ℝ),
        ∃ (R : NilpotentLieGroup.{0,0}) (W : FilteredNilmanifold R (t-1))
          (j : ℕ) (D : AdaptedIntegralBasis W j) (p' : W.AdaptedPolynomial)
          (F : W.Quotient → ℂ), ControlledModel D A C ∧ ControlledObservable D A C F ∧
          ∀ n : ℝ,
            let value := fun j : Fin 4 => Θ
              (QuotientGroup.mk ((p j).eval G.space (n + rectangleOffset x j))) (j₀ j)
            F (QuotientGroup.mk (p'.eval W n)) = value 0 * value 1 * conjugate (value 2 * value 3) := by
  cases t with
  | zero =>
    refine ⟨0, ?_⟩
    intro A hA N d M B c₀ s L b q G P Y e E a f hf ht
    omega
  | succ t =>
    obtain ⟨C, hC⟩ := restrictAndDescend t (c+4)
    refine ⟨C, ?_⟩
    intro A hA N d M B c₀ s L b q G P Y e E a f hf ht hFil hproj hmetric
      m Θ ηplus ξ hΘ hunit hfreq hξ r constant amplitude β h p hfract hp j₀ x
    let z := fun j : Fin 4 => G.coordinates.symm (∑ i : Fin (t+2), (p j).coefficient i)
    have hK : z ∈ rectangleSpace L := by
      simpa only [one_pow, one_smul] using model_mem_rectangleSpace s G constant amplitude β h p hfract hp 1
    let T : ScalarTest (relativeFiltration G a) Y :=
      ⟨relativeTrajectory G a z hK x, rectangleProduct f hf Θ j₀⟩
    have hTc : T.IsControlled E A (c+4) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨he, hh, hs⟩ := hFil
        have hQ := q_le_q hA (show c ≤ c+4 by omega)
        have hA' : 1 ≤ A := by linarith
        have hPow : power A c ≤ power A (c+4) := pow_le_pow_right₀ hA' (by omega)
        refine ⟨he.trans hPow, ?_, ?_⟩
        · intro i j k
          obtain ⟨u, hu, hU⟩ := hh i j k
          exact ⟨u, hu, hU.trans hQ⟩
        · intro α hα
          obtain ⟨d, M, hd, hd', hM, hi, hS⟩ := hs α hα
          exact ⟨d, M, hd.trans hPow, hd'.trans hPow, fun i j => (hM i j).trans hQ, hi, hS⟩
      · simpa only [max_self] using rectangleProduct_control f hf Θ j₀ G.basis E hA hΘ hunit hmetric
    obtain ⟨R,W,j,D,p',F,hD,hF,he⟩ :=
      hC A hA E (relativeFiltration G a) T (filtration_nilpotent Y.toFilteredLieGroup) hTc
        (rectangleTest_central G a f hf Θ j₀ hproj ξ ηplus hξ hfreq ht)
    exact ⟨R,W,j,D,p',F,hD,hF,fun n => (he n).trans
      (rectangleTest_eval G a f hf Θ j₀ hproj s constant amplitude β h p hp x n z rfl hK)⟩

open private ComponentIndex packed_repr controlled_reference_span mem_supported from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
open private componentBasisVector_eq_packedBasis sumProductHeight from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvTags

variable {b : ComponentBases L} {q : ℕ} {P : NilpotentLieGroup.{0,0}}

private abbrev RectangleComponent (b : ComponentBases L) :=
  ComponentIndex b (squareZeroSupport : Set _)

private def transposeCoordinates (I J : Type*) :
    (I → J → ℝ) ≃ₗ[ℝ] (J → I → ℝ) where
  toFun x j i := x i j
  invFun x i j := x j i
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def rectangleChart (b : ComponentBases L) :
    (Fin 4 → supported L (squareZeroSupport : Set _)) ≃ₗ[ℝ] (RectangleComponent b → Fin 4 → ℝ) :=
  (LinearEquiv.piCongrRight fun _ : Fin 4 => (Graded.packedBasis b _).equivFun).trans
    ((transposeCoordinates _ _).trans
      (LinearEquiv.piCongrRight fun k : RectangleComponent b => rectangleCoordinates (index k.1.val 1)))

private theorem rectangleCoordinates_map {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) (tag : ℕ)
    (x : Fin 4 → V) (j : Fin 4) :
    rectangleCoordinates tag (fun l => f (x l)) j = f (rectangleCoordinates tag x j) := by
  by_cases h : tag = 0 <;> fin_cases j <;> simp [rectangleCoordinates, h]

set_option maxHeartbeats 800000 in
private theorem mem_rectangleLayer_iff_chart (b : ComponentBases L) (i : ℕ)
    (z : Fin 4 → supported L (squareZeroSupport : Set _)) :
    z ∈ rectangleLayer L i ↔
      ∀ (k : RectangleComponent b) (j : Fin 4), rectangleWeight k.1.val j < i →
        rectangleChart b z k j = 0 := by
  rw [rectangleLayer, mem_rectangleLayer_iff_coordinates]
  let tagVector (a : Tag (totalDegreeSet 2 t)) : Fin 4 → L.layer (index a) :=
    fun j => (z j).val a
  have hval (a : Tag (totalDegreeSet 2 t)) (j : Fin 4) :
      rectangleCoordinates (V := N.Algebra) (index a 1)
        (fun l => ((z l).val a : N.Algebra)) j =
        ((rectangleCoordinates (index a 1) (tagVector a) j : L.layer (index a)) : N.Algebra) :=
    rectangleCoordinates_map (L.layer (index a)).subtype _ _ _
  have hrow (k : RectangleComponent b) (j : Fin 4) :
      rectangleChart b z k j =
        (b.basis k.1.val).repr (rectangleCoordinates (index k.1.val 1) (tagVector k.1.val) j) k.2 := by
    change rectangleCoordinates (V := ℝ) (index k.1.val 1)
      (fun h => (Graded.packedBasis b (squareZeroSupport : Set _)).equivFun (z h) k) j = _
    simp only [Module.Basis.equivFun_apply, packed_repr]
    exact rectangleCoordinates_map ((b.basis k.1.val).coord k.2) _ _ _
  constructor
  · intro hz k j hj
    have he := hz k.1.val j hj
    rw [hval] at he
    have hh : rectangleCoordinates (index k.1.val 1) (tagVector k.1.val) j = 0 :=
      Submodule.coe_eq_zero.mp he
    rw [hrow, hh, map_zero, Finsupp.zero_apply]
  · intro hz a j hj
    by_cases ha : index a ∈ squareZeroSupport
    · have hh : rectangleCoordinates (index a 1) (tagVector a) j = 0 := by
        apply (b.basis a).repr.injective
        ext l
        rw [map_zero, Finsupp.zero_apply]
        exact (hrow ⟨⟨a, ha⟩, l⟩ j).symm.trans (hz ⟨⟨a, ha⟩, l⟩ j hj)
      rw [hval, hh]
      rfl
    · have he : (fun l => ((z l).val a : N.Algebra)) = 0 :=
        funext fun l => congrArg Subtype.val (mem_supported.mp (z l).property a ha)
      rw [he, map_zero]
      rfl

private abbrev RectangleIndex (b : ComponentBases L) := Σ _ : RectangleComponent b, Fin 4

private def rectangleBasis (G : GridModel b q (squareZeroSupport : Set _))
    (a : (Fin 4 → G.group.Algebra) ≃ₗ⁅ℝ⁆ P.Algebra) :
    Module.Basis (Fin (Fintype.card (RectangleIndex b))) ℝ P.Algebra :=
  (((Pi.basis fun _ : RectangleComponent b => Pi.basisFun ℝ (Fin 4)).map
    ((productTagCoordinates G a).trans (rectangleChart b)).symm).reindex (Fintype.equivFin _))

private theorem rectangleBasis_repr (G : GridModel b q (squareZeroSupport : Set _))
    (a : (Fin 4 → G.group.Algebra) ≃ₗ⁅ℝ⁆ P.Algebra) (z : P.Algebra)
    (k : RectangleIndex b) :
    (rectangleBasis G a).repr z (Fintype.equivFin _ k) = rectangleChart b (productTagCoordinates G a z) k.1 k.2 := by
  simp [rectangleBasis, Pi.basisFun_repr]

private theorem rectangleBasis_span (G : GridModel b q (squareZeroSupport : Set _))
    (a : (Fin 4 → G.group.Algebra) ≃ₗ⁅ℝ⁆ P.Algebra) (i : ℕ) :
    (rectangleLayer L i).comap (productTagCoordinates G a).toLinearMap =
      Submodule.span ℝ (rectangleBasis G a '' {j |
        let k := (Fintype.equivFin (RectangleIndex b)).symm j
        i ≤ rectangleWeight k.1.1.val k.2}) := by
  ext z
  change productTagCoordinates G a z ∈ rectangleLayer L i ↔ _
  rw [mem_rectangleLayer_iff_chart, Module.Basis.mem_span_image]
  constructor
  · intro hz j hj
    obtain ⟨k, rfl⟩ := (Fintype.equivFin (RectangleIndex b)).surjective j
    have hn := Finsupp.mem_support_iff.mp hj
    rw [rectangleBasis_repr] at hn
    have hh : i ≤ rectangleWeight k.1.1.val k.2 := le_of_not_gt fun hk => hn (hz k.1 k.2 hk)
    simpa using hh
  · intro hz k j hj
    by_contra h
    let l : RectangleIndex b := ⟨k, j⟩
    have hh := hz (Finsupp.mem_support_iff.mpr ((rectangleBasis_repr G a z l).trans_ne h))
    change i ≤ rectangleWeight ((Fintype.equivFin (RectangleIndex b)).symm
      ((Fintype.equivFin (RectangleIndex b)) l)).1.1.val _ at hh
    rw [Equiv.symm_apply_apply] at hh
    exact (not_lt_of_ge hh) hj

private def rectangleColumn (tag : ℕ) (j : Fin 4) : Fin 4 → ℝ :=
  (rectangleCoordinates tag).symm (Pi.single j 1)

private theorem rectangleColumn_height {A : ℝ} {c : ℕ} (hA : 2 ≤ A) (tag : ℕ) (j l : Fin 4) :
    RationalEntryHeightAtMost (rectangleColumn tag j l) (Q A c) := by
  have hQ : 1 ≤ Q A c := by
    unfold Q
    rw [← Real.exp_zero, Real.exp_le_exp]
    unfold power
    positivity
  have h0 : RationalEntryHeightAtMost 0 (Q A c) :=
    ⟨0, by simp, by simpa [rationalHeight] using hQ⟩
  have h1 : RationalEntryHeightAtMost 1 (Q A c) :=
    ⟨1, by simp, by simpa [rationalHeight] using hQ⟩
  have hm : RationalEntryHeightAtMost (-1) (Q A c) :=
    ⟨-1, by norm_num, by norm_num [rationalHeight] ; exact hQ⟩
  by_cases h : tag = 0 <;> fin_cases j <;> fin_cases l <;>
    norm_num [rectangleColumn, rectangleCoordinates, h, Pi.single_apply] <;> assumption

private theorem rectangleBasis_apply (G : GridModel b q (squareZeroSupport : Set _))
    (a : (Fin 4 → G.group.Algebra) ≃ₗ⁅ℝ⁆ P.Algebra) (k : RectangleIndex b) :
    rectangleBasis G a (Fintype.equivFin _ k) =
      a (fun j => rectangleColumn (index k.1.1.val 1) k.2 j •
        G.coordinates (Graded.packedBasis b _ k.1)) := by
  rw [rectangleBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply]
  apply ((productTagCoordinates G a).trans (rectangleChart b)).injective
  rw [LinearEquiv.apply_symm_apply]
  ext l j
  change (Pi.basis fun _ : RectangleComponent b => Pi.basisFun ℝ (Fin 4)) k l j =
    rectangleChart b (productTagCoordinates G a
      (a (fun j => rectangleColumn (index k.1.1.val 1) k.2 j •
        G.coordinates (Graded.packedBasis b _ k.1)))) l j
  have hx (j : Fin 4) : productTagCoordinates G a
      (a (fun j => rectangleColumn (index k.1.1.val 1) k.2 j •
        G.coordinates (Graded.packedBasis b _ k.1))) j =
      rectangleColumn (index k.1.1.val 1) k.2 j • Graded.packedBasis b _ k.1 := by
    change G.coordinates.symm ((a.toLinearEquiv.symm (a.toLinearEquiv
      (fun j => rectangleColumn (index k.1.1.val 1) k.2 j •
        G.coordinates (Graded.packedBasis b _ k.1)))) j) = _
    rw [LinearEquiv.symm_apply_apply, map_smul, LinearEquiv.symm_apply_apply]
  rw [Pi.basis_apply]
  change (Pi.single k.1 (Pi.basisFun ℝ (Fin 4) k.2) : RectangleComponent b → Fin 4 → ℝ) l j =
    rectangleCoordinates (index l.1.val 1) (fun h =>
      (Graded.packedBasis b _).equivFun (productTagCoordinates G a
        (a (fun j => rectangleColumn (index k.1.1.val 1) k.2 j •
          G.coordinates (Graded.packedBasis b _ k.1))) h) l) j
  by_cases hl : l = k.1
  · subst l
    simp only [hx, Pi.single_eq_same, Pi.basisFun_apply]
    have he (h : Fin 4) : (Graded.packedBasis b _).equivFun
        (rectangleColumn (index k.1.1.val 1) k.2 h • Graded.packedBasis b _ k.1) k.1 =
        rectangleColumn (index k.1.1.val 1) k.2 h := by
      simp [Module.Basis.equivFun_apply]
    have hfun := funext he
    rw [hfun]
    exact (congrFun ((rectangleCoordinates (V := ℝ) (index k.1.1.val 1)).apply_symm_apply
      (Pi.single k.2 1)) j).symm
  · have hh : ∀ h : Fin 4, (Graded.packedBasis b _).equivFun
        (rectangleColumn (index k.1.1.val 1) k.2 h • Graded.packedBasis b _ k.1) l = 0 := by
      intro h
      simp [Module.Basis.equivFun_apply, Ne.symm hl]
    simp only [hx, hh, Pi.single_eq_of_ne hl]
    exact (congrFun (map_zero (rectangleCoordinates (V := ℝ) (index l.1.val 1))) j).symm


private theorem entryHeight_mono {x H K : ℝ} (hx : RationalEntryHeightAtMost x H) (h : H ≤ K) :
    RationalEntryHeightAtMost x K := by
  obtain ⟨r, hr, hb⟩ := hx
  exact ⟨r, hr, hb.trans h⟩

private theorem count_mono {A : ℝ} (hA : 2 ≤ A) {c C d : ℕ} (h : c ≤ C)
    (hd : ControlledCount A c d) : ControlledCount A C d :=
  hd.trans (pow_le_pow_right₀ (by linarith) h)

private theorem controlledModel_mono {G : NilpotentLieGroup} {k d : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d} {A : ℝ}
    (hA : 2 ≤ A) {c C : ℕ} (h : c ≤ C) (hB : ControlledModel B A c) : ControlledModel B A C := by
  obtain ⟨hd, M, hM, hMQ, hb⟩ := hB
  exact ⟨count_mono hA h hd, M, hM, hMQ.trans (q_le_q hA h), hb⟩

private theorem controlledFiltration_mono {G : NilpotentLieGroup} {k d r : ℕ}
    {D : DegreeSet r} {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d}
    {S : Filtration G D} {A : ℝ} (hA : 2 ≤ A) {c C : ℕ} (h : c ≤ C)
    (hS : ControlledFiltration B A c S) : ControlledFiltration B A C S := by
  obtain ⟨hd, hb, hS⟩ := hS
  have hQ := q_le_q hA h
  refine ⟨count_mono hA h hd, fun i j l => entryHeight_mono (hb i j l) hQ, ?_⟩
  intro α hα
  obtain ⟨e, M, hd, he, hh, hi, hs⟩ := hS α hα
  exact ⟨e, M, count_mono hA h hd, count_mono hA h he, fun i j => (hh i j).trans hQ, hi, hs⟩

set_option maxHeartbeats 1000000 in
private theorem controlledRectangleFiltration (c : ℕ) : ∃ C : ℕ, ∀ (A : ℝ), 2 ≤ A →
    ∀ {N : NilpotentLieGroup.{u,v}} {t : ℕ} {L : Filtration N (totalDegreeSet 2 t)}
      {b : ComponentBases L} {q : ℕ} (G : GridModel b q (squareZeroSupport : Set _))
      {P : NilpotentLieGroup.{0,0}} {Y : FilteredNilmanifold P t} {e : ℕ}
      (E : AdaptedIntegralBasis Y e)
      (a : (Fin 4 → G.group.Algebra) ≃ₗ⁅ℝ⁆ P.Algebra),
      ControlledCount A c G.dim → ControlledModel E A c →
      ControlledComponentCoordinates G A c →
      (∀ i j l, RationalEntryHeightAtMost (E.basis.repr (a (Pi.single j (G.basis.basis i))) l)
        (Q A c)) →
      ControlledFiltration E A C (relativeFiltration G a) := by
  obtain ⟨c₁, h₁⟩ := sumProductHeight c c
  obtain ⟨c₂, h₂⟩ := sumProductHeight c₁ 2
  let C := max c c₂
  refine ⟨C, ?_⟩
  intro A hA N t L b q G P Y e E a hd hE hG hcopy
  have hcomponent (k : RectangleComponent b) (j : Fin 4) (l : Fin e) :
      RationalEntryHeightAtMost
        (E.basis.repr (a (Pi.single j (G.coordinates (Graded.packedBasis b _ k)))) l) (Q A c₁) := by
    let x := G.coordinates (Graded.packedBasis b _ k)
    let T := a.toLinearEquiv.toLinearMap.comp (LinearMap.single ℝ (fun _ : Fin 4 => G.group.Algebra) j)
    have hT : (∑ i, G.basis.basis.repr x i * E.basis.repr (T (G.basis.basis i)) l) =
        E.basis.repr (T x) l := by
      conv_rhs => rw [← G.basis.basis.sum_repr x]
      simp only [map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
    change RationalEntryHeightAtMost (E.basis.repr (T x) l) _
    rw [← hT]
    exact h₁ A hA G.dim hd _ _ (fun i => by
      dsimp only [x]
      rw [← componentBasisVector_eq_packedBasis b k.1.val k.1.property k.2]
      exact hG k.1.val k.1.property k.2 i) (fun i => hcopy i j l)
  have hcolumns (k : RectangleIndex b) (l : Fin e) :
      RationalEntryHeightAtMost (E.basis.repr (rectangleBasis G a (Fintype.equivFin _ k)) l) (Q A C) := by
    rw [rectangleBasis_apply]
    let x := fun j => rectangleColumn (index k.1.1.val 1) k.2 j •
      G.coordinates (Graded.packedBasis b _ k.1)
    let T : (Fin 4 → G.group.Algebra) →ₗ[ℝ] ℝ := (E.basis.coord l).comp a.toLinearEquiv.toLinearMap
    change RationalEntryHeightAtMost (T x) _
    have hsum := map_sum T (fun j => Pi.single j (x j)) Finset.univ
    rw [Finset.univ_sum_single] at hsum
    rw [hsum]
    have he (j : Fin 4) : T (Pi.single j (x j)) =
        rectangleColumn (index k.1.1.val 1) k.2 j *
          E.basis.repr (a (Pi.single j (G.coordinates (Graded.packedBasis b _ k.1)))) l := by
      dsimp only [x]
      rw [Pi.single_smul, map_smul, smul_eq_mul]
      rfl
    simp only [he]
    have h4 : ControlledCount A 2 4 := by
      change (4 : ℝ) ≤ A ^ 2
      nlinarith
    exact entryHeight_mono (h₂ A hA 4 h4 _ _ (fun j => rectangleColumn_height hA _ _ _)
      (fun j => hcomponent k.1 j l)) (q_le_q hA (le_max_right _ _))
  have he : ControlledCount A C e := count_mono hA (le_max_left _ _) hE.1
  obtain ⟨_, H, _, hHQ, hB⟩ := hE
  refine ⟨he, fun i j l => entryHeight_mono (hB i j l)
    (hHQ.trans (q_le_q hA (le_max_left _ _))), ?_⟩
  intro α _
  change ControlledSubspace A C (((rectangleLayer L (α 0)).comap
    (productTagCoordinates G a).toLinearMap).map E.basis.equivFun.toLinearMap)
  rw [rectangleBasis_span]
  have heq : Fintype.card (RectangleIndex b) = e := by
    simpa using ((Module.finrank_eq_card_basis (rectangleBasis G a)).symm.trans
      (Module.finrank_eq_card_basis E.basis))
  subst e
  exact controlled_reference_span (rectangleBasis G a) E.basis _ he
    (fun i l => by
      obtain ⟨k, rfl⟩ := (Fintype.equivFin (RectangleIndex b)).surjective i
      exact hcolumns k l)

set_option maxHeartbeats 1000000 in
/-- The four factors of the tagged model give an exact lower-degree test for every real translate. -/
theorem fourFactor : fourFactorStatement.{u,v} := by
  intro t c
  obtain ⟨cP, hP⟩ := powerModel t c
  let d := max c cP
  obtain ⟨cF, hF⟩ := controlledRectangleFiltration.{u,v} d
  obtain ⟨cM, hM⟩ := controlledCosetMap t d
  let e := max d (max cF cM)
  obtain ⟨C, hC⟩ := fourFactorFromGeometry.{u,v} t e
  refine ⟨C, ?_⟩
  intro A hA N n X B s L b q G ηplus ξ m Θ ht _ _ _ _ hG hcomp hξ _ hΘ hu hf
    r _ constant amplitude β h p _ hfract hp j₀ x
  obtain ⟨P, Y, l, E, a, f, hE, _, hProj, hLat, hForward, hReverse⟩ := hP A hA G.basis hG
  have hc : c ≤ d := le_max_left _ _
  have hcp : cP ≤ d := le_max_right _ _
  have hde : d ≤ e := le_max_left _ _
  have hce : c ≤ e := hc.trans hde
  have hFil := hF A hA G E a (count_mono hA hc hG.1) (controlledModel_mono hA hcp hE)
    (fun tag ha i j => entryHeight_mono (hcomp tag ha i j) (q_le_q hA hc))
    (fun i j l => entryHeight_mono (hReverse i j l) (q_le_q hA hcp))
  have hDist (j : Fin 4) (y z : Y.Quotient) :
      G.basis.quotientDistance (cosetMap (f j) (hLat j) y) (cosetMap (f j) (hLat j) z) ≤
        Q A e * E.quotientDistance y z := by
    let T : P.Algebra →ₗ[ℝ] G.group.Algebra :=
      (LinearMap.proj j).comp a.symm.toLinearEquiv.toLinearMap
    have hExp (z : P.Algebra) : f j (P.exp z) = G.group.exp (T z) := by
      change f j (P.exp z) = G.group.exp (a.symm z j)
      simpa only [LieEquiv.apply_symm_apply] using hProj j (a.symm z)
    have hdist := hM A hA G.basis E (f j) (hLat j) T (controlledModel_mono hA hc hG)
      (controlledModel_mono hA hcp hE) hExp
      (fun i l => entryHeight_mono (hForward j i l) (q_le_q hA hcp)) y z
    obtain ⟨m, _, hm⟩ := (ChainMetric.quotientMetric P t _ Y E).1
    letI := m
    have hn : 0 ≤ E.quotientDistance y z := by rw [← hm]; exact dist_nonneg
    exact hdist.trans (mul_le_mul_of_nonneg_right (q_le_q hA (by dsimp [e]; omega)) hn)
  obtain ⟨S, K, k, D, p', F, hD, hObs, hEq⟩ :=
    hC A hA B s G E a f hLat ht
      (controlledFiltration_mono hA (by dsimp [e]; omega) hFil) hProj hDist Θ ηplus ξ
      (by
        obtain ⟨s, l, hs, hl, hsl, hb, hp⟩ := hΘ.2
        exact ⟨s, l, hs, hl, hsl.trans (q_le_q hA hce), hb, hp⟩)
      hu hf hξ constant amplitude β h p hfract hp j₀ x
  exact ⟨S, K, k, D, p', F, hD, hObs, hEq⟩


end

end LocalUniformity.InvTagFour
