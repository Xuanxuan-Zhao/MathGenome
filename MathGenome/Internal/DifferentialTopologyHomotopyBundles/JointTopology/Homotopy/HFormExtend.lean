import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFormExtend
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

noncomputable section
open CategoryTheory SimplexCategory
open scoped Simplicial
namespace JointTopology.Homotopy.HFormExtend
open PL

variable (S : SimplexSystem) {l m n : SimplexCategory}

/-- Affine substitution also works for unordered vertex maps. -/
private theorem affine_exists (f : Vert m → Vert n) :
    ∃! F : CDGA.Hom (S.form n).A (S.form m).A, ∀ i,
      F.toAlgHom ((S.form n).t i) =
        ∑ j : Vert m, if f j = i then (S.form m).t j else 0 := by
  apply (S.form n).universal
  · intro i
    apply Submodule.sum_mem
    intro j _
    split
    · exact (S.form m).deg _
    · exact zero_mem _
  · rw [Finset.sum_comm]
    simpa using (S.form m).total

private def affine (f : Vert m → Vert n) := (affine_exists S f).choose

private theorem ordered (f : m ⟶ n) :
    affine S (m := m) (n := n) f.toOrderHom = S.pull f :=
  ((affine_exists S (m := m) (n := n) f.toOrderHom).choose_spec.2 _ (S.coord f)).symm

private theorem composite (f : Vert l → Vert m) (g : Vert m → Vert n) (a : (S.form n).A) :
    (affine S f).toAlgHom ((affine S g).toAlgHom a) =
      (affine S (m := l) (n := n) (g ∘ f)).toAlgHom a := by
  let F := affine S f
  let G := affine S g
  let H : CDGA.Hom (S.form n).A (S.form l).A :=
    ⟨F.toAlgHom.comp G.toAlgHom, fun h => F.graded (G.graded h),
      fun b => by simp only [AlgHom.comp_apply, G.chain, F.chain]⟩
  have e : H = affine S (m := l) (n := n) (g ∘ f) := by
    apply (affine_exists S (m := l) (n := n) (g ∘ f)).choose_spec.2
    intro i
    change (affine S f).toAlgHom ((affine S g).toAlgHom ((S.form n).t i)) = _
    rw [show (affine S g).toAlgHom ((S.form n).t i) = _ from
      (affine_exists S g).choose_spec.1 i, map_sum]
    trans ∑ k : Vert m, ∑ j : Vert l, if g k = i then
        (if f j = k then (S.form l).t j else 0) else 0
    · apply Finset.sum_congr rfl
      intro k _
      by_cases h : g k = i
      · simp only [h, ite_true]
        exact (affine_exists S f).choose_spec.1 k
      · simp [h]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single (f j)]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  exact congrArg (fun T : CDGA.Hom (S.form n).A (S.form l).A => T.toAlgHom a) e

/-- Vanishing on a face implies vanishing along any vertex map into it. -/
private theorem vanish (k : Vert n) (a : (S.form n).A)
    (h : ∀ p (g : p ⟶ n), Misses g k → (S.pull g).toAlgHom a = 0)
    (f : Vert m → Vert n) (hf : ∀ x, f x ≠ k) :
    (affine S f).toAlgHom a = 0 := by
  obtain ⟨_|r⟩ := n
  · exact (hf 0 (Subsingleton.elim (α := Fin 1) _ _)).elim
  have he : ∀ x, ∃ y : Vert ⦋r⦌, k.succAbove y = f x :=
    fun x => Fin.exists_succAbove_eq (hf x)
  choose u hu using he
  have e : f = (δ k).toOrderHom ∘ u := funext fun x => (hu x).symm
  rw [e, ← composite S (m := ⦋r⦌) u (δ k).toOrderHom, ordered,
    h _ (δ k) (Fin.succAbove_ne k), map_zero]

variable {r : ℕ}

private def collapse (i : Fin (r+2)) (j : Vert ⦋r⦌) : Vert ⦋r+1⦌ → Vert ⦋r⦌ :=
  Function.extend i.succAbove id (fun _ => j)

private theorem section_eq (i : Fin (r+2)) (j x : Vert ⦋r⦌) :
    collapse i j (i.succAbove x) = x :=
  Fin.succAbove_right_injective.extend_apply _ _ _

private theorem on_face (i : Fin (r+2)) (j : Vert ⦋r⦌) (a : (S.form ⦋r⦌).A) :
    (S.pull (δ i)).toAlgHom ((affine S (collapse i j)).toAlgHom a) = a := by
  have e : collapse i j ∘ (δ i).toOrderHom = SimplexCategory.Hom.toOrderHom (𝟙 ⦋r⦌) :=
    funext (section_eq i j)
  rw [← ordered, composite, e, ordered, S.identity]

private theorem collapse_ne (i : Fin (r+2)) (j k : Vert ⦋r⦌)
    (h : j ≠ k) (x : Vert ⦋r+1⦌) (hx : x ≠ i.succAbove k) :
    collapse i j x ≠ k := by
  by_cases e : x = i
  · subst x
    unfold collapse Function.extend
    rw [dite_eq_right (by rintro ⟨y, hy⟩; exact Fin.succAbove_ne i y hy)]
    exact h
  obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq e
  rw [section_eq]
  exact fun he => hx (congrArg _ he)

private theorem weight (i : Fin (r+2)) (j : Vert ⦋r⦌) :
    (S.pull (δ i)).toAlgHom ((S.form ⦋r+1⦌).t (i.succAbove j)) = (S.form ⦋r⦌).t j := by
  rw [S.coord]
  change (∑ x : Fin (r+1), if i.succAbove x = i.succAbove j then
    (S.form ⦋r⦌).t x else 0) = _
  simp

/-- Redistribute the omitted coordinate to each remaining vertex in turn,
weighting each pullback by that vertex's barycentric coordinate. -/
private def correction (i : Fin (r+2)) (a : (S.form ⦋r⦌).A) : (S.form ⦋r+1⦌).A :=
  ∑ j : Vert ⦋r⦌, (S.form ⦋r+1⦌).t (i.succAbove j) *
    (affine S (collapse i j)).toAlgHom a

private theorem correction_grade (i : Fin (r+2)) {d : ℕ} {a : (S.form ⦋r⦌).A}
    (ha : a ∈ (S.form ⦋r⦌).A.grade d) :
    correction S i a ∈ (S.form ⦋r+1⦌).A.grade d := by
  apply Submodule.sum_mem
  intro j _
  simpa only [zero_add] using SetLike.mul_mem_graded ((S.form ⦋r+1⦌).deg (i.succAbove j))
    ((affine S (collapse i j)).graded ha)

private theorem correction_face (i : Fin (r+2)) (a : (S.form ⦋r⦌).A) :
    (S.pull (δ i)).toAlgHom (correction S i a) = a := by
  unfold correction
  simp only [map_sum, map_mul, weight, on_face, ← Finset.sum_mul, (S.form ⦋r⦌).total, one_mul]

private theorem correction_zero (i : Fin (r+2)) (k : Vert ⦋r⦌) (a : (S.form ⦋r⦌).A)
    (h : ∀ p (g : p ⟶ ⦋r⦌), Misses g k → (S.pull g).toAlgHom a = 0)
    (f : m ⟶ ⦋r+1⦌) (hf : Misses f (i.succAbove k)) :
    (S.pull f).toAlgHom (correction S i a) = 0 := by
  unfold correction
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_mul]
  by_cases e : j = k
  · subst j
    rw [S.coord]
    simp [show ∀ x, f.toOrderHom x ≠ i.succAbove k from hf]
  · rw [← ordered S f, composite, vanish S k a h (collapse i j ∘ f.toOrderHom) (fun x => collapse_ne i j k e _ (hf x)),
      mul_zero]

theorem extension : extensionSpec := by
  intro S n
  obtain ⟨_|r⟩ := n
  · intro d a _ _
    refine ⟨0, zero_mem _, ?_⟩
    rintro m f ⟨i, hi⟩
    exact (hi 0 (Subsingleton.elim (α := Fin 1) _ _)).elim
  intro d a ha compat
  have partialExtension (s : Finset (Fin (r+2))) :
      ∃ b ∈ (S.form ⦋r+1⦌).A.grade d,
        ∀ i ∈ s, ∀ m (f : m ⟶ ⦋r+1⦌) (h : Misses f i),
          (S.pull f).toAlgHom b = a m f ⟨i, h⟩ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, zero_mem _, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨b, hb, old⟩ := ih
      have bd : Boundary (δ i) := ⟨i, Fin.succAbove_ne i⟩
      let z := a ⦋r⦌ (δ i) bd - (S.pull (δ i)).toAlgHom b
      have hz : z ∈ (S.form ⦋r⦌).A.grade d :=
        Submodule.sub_mem _ (ha _ _ _) ((S.pull (δ i)).graded hb)
      refine ⟨b + correction S i z, Submodule.add_mem _ hb (correction_grade S i hz), ?_⟩
      intro j hj m f hf
      rcases Finset.mem_insert.mp hj with rfl | hj
      · obtain ⟨g, rfl⟩ := eq_comp_δ_of_not_surjective' f j hf
        rw [S.composition, map_add, correction_face]
        unfold z
        rw [add_sub_cancel, compat g (δ j) bd]
      · have ne : j ≠ i := by intro e; exact hi (e ▸ hj)
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ne
        rw [map_add, old _ hj _ f hf, correction_zero S i k z _ f hf, add_zero]
        intro p g hg
        have miss : Misses (g ≫ δ i) (i.succAbove k) :=
          fun x => fun he => hg x (Fin.succAbove_right_injective he)
        unfold z
        rw [map_sub, compat g (δ i) bd, ← S.composition, old _ hj _ _ miss, sub_self]
  obtain ⟨b, hb, h⟩ := partialExtension Finset.univ
  refine ⟨b, hb, ?_⟩
  rintro m f ⟨i, hi⟩
  exact h i (Finset.mem_univ _) m f hi

end JointTopology.Homotopy.HFormExtend
