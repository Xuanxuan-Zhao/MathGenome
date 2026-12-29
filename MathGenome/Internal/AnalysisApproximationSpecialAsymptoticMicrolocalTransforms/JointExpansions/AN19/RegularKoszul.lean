import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.RegularKoszul
import Mathlib.Data.List.Induction

noncomputable section
universe u
namespace JointExpansions.AN19.Koszul
variable {R : Type u} [CommRing R]

lemma complex_append (xs : List R) (a : R) :
    complex (xs ++ [a]) = cone (complex xs) a := by
  simp [complex]

lemma cone_square (C : Data R) (a : R) (h : C.SquareZero) : (cone C a).SquareZero := by
  constructor
  · rintro ⟨x,y⟩
    change C.first (C.higher 0 x + a • y) + a • (0 + -C.first y) = 0
    simp [h.1]
  · intro n
    cases n with
    | zero =>
      rintro ⟨x,y⟩
      change (C.higher 0 (C.higher 1 x + a • y) + a • (0 + -C.higher 0 y),
        (0 : R) + -C.first (0 + -C.higher 0 y)) = (0,0)
      simp [h.1,h.2]
    | succ n =>
      rintro ⟨x,y⟩
      change (C.higher (n+1) (C.higher (n+2) x + a • y) + a • (0 + -C.higher (n+1) y),
        (0 : C.pos n) + -C.higher n (0 + -C.higher (n+1) y)) = (0,0)
      simp [h.2]

theorem squareZero (R : Type u) [CommRing R] (xs : List R) : (complex xs).SquareZero := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | append_singleton xs a ih =>
    rw [complex_append]
    exact cone_square _ _ ih

lemma cone_range (C : Data R) (xs : List R) (a : R)
    (h : LinearMap.range C.first = symbols xs) :
    LinearMap.range (cone C a).first = symbols (xs ++ [a]) := by
  have hs : {r | r ∈ xs ++ [a]} = insert a {r | r ∈ xs} := by
    ext
    simp [or_comm]
  ext r
  rw [symbols, hs, Ideal.mem_span_insert]
  change (∃ x : C.pos 0 × R, C.first x.1 + a * x.2 = r) ↔
    ∃ b, ∃ z ∈ symbols xs, r = b * a + z
  rw [← h]
  constructor
  · rintro ⟨⟨x,b⟩,rfl⟩
    exact ⟨b, C.first x, ⟨x,rfl⟩, by simp [mul_comm,add_comm]⟩
  · rintro ⟨b,_,⟨x,rfl⟩,rfl⟩
    exact ⟨(x,b), by simp [mul_comm,add_comm]⟩

theorem range_first (R : Type u) [CommRing R] (xs : List R) :
    LinearMap.range (complex xs).first = symbols xs := by
  induction xs using List.reverseRecOn with
  | nil =>
    change LinearMap.range (0 : (Fin 0 → R) →ₗ[R] R) = _
    simp [symbols]
  | append_singleton xs a ih =>
    rw [complex_append]
    exact cone_range _ _ _ ih

/-- Once the second coordinate has a lift, correct the first coordinate by
that lift times the new generator, and use exactness of the old complex. -/
private lemma lift_pair {M N P : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P]
    (f : M →ₗ[R] N) (g : P →ₗ[R] M)
    (he : ∀ x, f x = 0 → ∃ w, g w = x)
    (a : R) (x : M) (y : N) (hx : f x + a • y = 0) (hy : ∃ z, f z = y) :
    ∃ p : P × M, (g p.1 + a • p.2, (0 : N) + -f p.2) = (x,y) := by
  obtain ⟨z,rfl⟩ := hy
  obtain ⟨w,hw⟩ := he (x + a • z) (by rw [map_add, map_smul, hx])
  exact ⟨(w,-z), by simp [hw]⟩

lemma cone_exact (C : Data R) (a : R) (he : C.ExactPositive)
    (ha : ∀ b, a * b ∈ LinearMap.range C.first → b ∈ LinearMap.range C.first) :
    (cone C a).ExactPositive := by
  constructor
  · rintro ⟨x,y⟩ hx
    change C.first x + a * y = 0 at hx
    apply lift_pair C.first (C.higher 0) he.1 a x y hx
    apply ha
    refine ⟨-x, ?_⟩
    rw [map_neg, eq_neg_of_add_eq_zero_left hx, neg_neg]
  · intro n
    cases n with
    | zero =>
      rintro ⟨x,y⟩ hx
      change (C.higher 0 x + a • y, (0 : R) + -C.first y) = (0,0) at hx
      simp only [Prod.mk.injEq, zero_add, neg_eq_zero] at hx
      exact lift_pair (C.higher 0) (C.higher 1) (he.2 0) a x y hx.1 (he.1 y hx.2)
    | succ n =>
      rintro ⟨x,y⟩ hx
      change (C.higher (n+1) x + a • y, (0 : C.pos n) + -C.higher n y) = (0,0) at hx
      simp only [Prod.mk.injEq, zero_add, neg_eq_zero] at hx
      exact lift_pair (C.higher (n+1)) (C.higher (n+2)) (he.2 (n+1)) a x y hx.1
        (he.2 n y hx.2)

theorem exactPositive (R : Type u) [CommRing R] (xs : List R)
    (h : regular xs) : (complex xs).ExactPositive := by
  induction xs using List.reverseRecOn with
  | nil =>
    change (empty R).ExactPositive
    constructor
    · intro x _
      exact ⟨0, funext fun i => Fin.elim0 i⟩
    · intro n x _
      exact ⟨0, funext fun i => Fin.elim0 i⟩
  | append_singleton xs a ih =>
    have hp : regular xs := by
      intro l b t ht
      apply h l b (t ++ [a])
      rw [ht, List.append_assoc, List.cons_append]
    rw [complex_append]
    apply cone_exact _ _ (ih hp)
    rw [range_first]
    exact h xs a [] rfl

end JointExpansions.AN19.Koszul
