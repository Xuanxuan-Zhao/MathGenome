import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.Presentation

/-! The graded unital universal property of the Milnor algebra. -/

namespace KTheoryFoundations.MilnorAlgebra

universe u v

section

variable (F : Type u) [Field F] (A : Type v) [Ring A]
variable (B : ℕ → Submodule ℤ A)

theorem ringHom_apply_symbol_and_intCast (f : Additive Fˣ →+ B 1) (g : MilnorAlgebra F →+* A)
    (hg : ∀ a : Additive Fˣ, g (generator F a : MilnorAlgebra F) = (f a : A)) :
    (∀ (n : ℕ) (a : Fin n → Fˣ),
      g (symbol F a : MilnorAlgebra F) =
        (List.ofFn fun i => (f (Additive.ofMul (a i)) : A)).prod) ∧
    (∀ z : ℤ, g (z : MilnorAlgebra F) = (z : A)) := by
  refine ⟨?_, map_intCast g⟩
  intro n a
  simp only [coe_symbol, map_list_prod, List.map_ofFn]
  apply congrArg (fun p : Fin n → A => (List.ofFn p).prod)
  funext i
  exact hg _

private theorem orderedProduct_mem [GradedAlgebra B] (f : Additive Fˣ →+ B 1) :
    ∀ (n : ℕ) (a : Fin n → Fˣ),
      (List.ofFn fun i => (f (Additive.ofMul (a i)) : A)).prod ∈ B n := by
  intro n
  induction n with
  | zero =>
      intro a
      rw [List.ofFn_zero, List.prod_nil]
      exact SetLike.one_mem_graded B
  | succ n ih =>
      intro a
      rw [List.ofFn_succ, List.prod_cons]
      simpa only [Nat.add_comm 1 n] using
        SetLike.mul_mem_graded (f (Additive.ofMul (a 0))).property (ih fun i => a i.succ)

/-- The universal property, with degree preservation measured on the quotient components. -/
theorem existsUnique_gradedRingHom [GradedAlgebra B] (f : Additive Fˣ →+ B 1)
    (hf : ∀ a : SteinbergIndex F,
      (f (Additive.ofMul (leftUnit a)) : A) * (f (Additive.ofMul (rightUnit a)) : A) = 0) :
    ∃! g : MilnorAlgebra F →+* A,
      (∀ (n : ℕ) (x : MilnorK F n), g (x : MilnorAlgebra F) ∈ B n) ∧
      (∀ a : Additive Fˣ, g (generator F a : MilnorAlgebra F) = (f a : A)) := by
  let t : Tensor F →ₐ[ℤ] A := TensorAlgebra.lift ℤ ((B 1).subtype.comp f.toIntLinearMap)
  have ht (a : Additive Fˣ) : t (TensorAlgebra.ι ℤ a) = (f a : A) :=
    TensorAlgebra.lift_ι_apply _ _
  have hSteinberg (a : SteinbergIndex F) : t (steinbergGenerator a) = 0 := by
    change t (TensorAlgebra.ι ℤ (Additive.ofMul (leftUnit a)) *
      TensorAlgebra.ι ℤ (Additive.ofMul (rightUnit a))) = 0
    rw [map_mul, ht, ht]
    exact hf a
  let g := lift t hSteinberg
  have hg (a : Additive Fˣ) : g (generator F a : MilnorAlgebra F) = (f a : A) := by
    rw [coe_generator, lift_quotient, ht]
  refine ⟨g.toRingHom, ⟨?_, hg⟩, ?_⟩
  · intro n x
    let gn : MilnorK F n →ₗ[ℤ] A := g.toLinearMap.comp (component F n).subtype
    have hSpan : Submodule.span ℤ (Set.range (symbol F (n := n))) ≤ (B n).comap gn := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      change g.toRingHom (symbol F a : MilnorAlgebra F) ∈ B n
      rw [(ringHom_apply_symbol_and_intCast F A B f g.toRingHom hg).1 n a]
      exact orderedProduct_mem F A B f n a
    rw [symbols_span] at hSpan
    exact hSpan (Submodule.mem_top (x := x))
  · intro g' hg'
    have hcomp : g'.toIntAlgHom.comp (quotient F) = t := by
      apply TensorAlgebra.hom_ext
      ext1 a
      change g' (quotient F (TensorAlgebra.ι ℤ a)) = t (TensorAlgebra.ι ℤ a)
      rw [← coe_generator, hg'.2 a, ht]
    ext1 x
    obtain ⟨y, rfl⟩ := quotient_surjective F x
    exact (DFunLike.congr_fun hcomp y).trans (lift_quotient t hSteinberg y).symm

end

/-- Restriction along the degree-one generators recovers the Steinberg relation. -/
theorem existsUnique_gradedRingHom_restriction (F : Type u) [Field F] (A : Type v) [Ring A]
    (B : ℕ → Submodule ℤ A) [GradedAlgebra B] (g : MilnorAlgebra F →+* A)
    (hg : ∀ (n : ℕ) (x : MilnorK F n), g (x : MilnorAlgebra F) ∈ B n) :
    ∃! f : Additive Fˣ →+ B 1,
      (∀ a : Additive Fˣ, g (generator F a : MilnorAlgebra F) = (f a : A)) ∧
      (∀ a : SteinbergIndex F,
        (f (Additive.ofMul (leftUnit a)) : A) * (f (Additive.ofMul (rightUnit a)) : A) = 0) := by
  let φ := g.toIntAlgHom.toLinearMap.comp ((component F 1).subtype.comp (generator F))
  let f := (φ.codRestrict (B 1) (fun a => hg 1 (generator F a))).toAddMonoidHom
  have hf (a : Additive Fˣ) : g (generator F a : MilnorAlgebra F) = (f a : A) := rfl
  refine ⟨f, ⟨hf, ?_⟩, ?_⟩
  · intro a
    rw [← hf, ← hf, ← map_mul, coe_generator, coe_generator, ← map_mul]
    change g (quotient F (steinbergGenerator a)) = 0
    rw [quotient_steinberg, map_zero]
  · intro f' hf'
    apply DFunLike.ext f' f
    intro a
    apply Subtype.ext
    exact (hf'.1 a).symm.trans (hf a)

end KTheoryFoundations.MilnorAlgebra
