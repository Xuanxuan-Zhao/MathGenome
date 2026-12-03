import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.Algebra

/-!
# Milnor symbols and field maps

This file exports the common quotient and its homogeneous components, and proves
the formulas for concatenation and for maps induced by unital field homomorphisms.
-/

namespace KTheoryFoundations

universe u v w

open Specs.KTheoryFoundations

abbrev MilnorAlgebra (F : Type u) [Field F] : Type u := Milnor.algebra F

abbrev MilnorK (F : Type u) [Field F] (n : ℕ) : Type u := Milnor.group F n

namespace MilnorAlgebra

variable (F : Type u) [Field F]

abbrev Tensor := Milnor.Tensor F
abbrev SteinbergIndex := Milnor.SteinbergIndex F

variable {F}

abbrev leftUnit := @Milnor.leftUnit
abbrev rightUnit := @Milnor.rightUnit
abbrev steinbergGenerator := @Milnor.steinbergGenerator

variable (F)

abbrev steinbergIdeal := Milnor.steinbergIdeal F
abbrev quotient := Milnor.quotient F
abbrev tensorComponent := Milnor.tensorComponent F
abbrev component := Milnor.component F

theorem quotient_surjective : Function.Surjective (quotient F) :=
  (steinbergIdeal F).ringCon.mkₐ_surjective

@[simp]
theorem quotient_eq_zero_iff (x : Tensor F) :
    quotient F x = 0 ↔ x ∈ steinbergIdeal F :=
  Milnor.quotient_eq_zero_iff F x

@[simp]
theorem quotient_steinberg (a : SteinbergIndex F) :
    quotient F (steinbergGenerator a) = 0 :=
  (quotient_eq_zero_iff F _).2 (TwoSidedIdeal.subset_span ⟨a, rfl⟩)

theorem component_eq_pow (n : ℕ) : component F n = (component F 1) ^ n :=
  Milnor.component_eq_pow F n

theorem mul_mem_component {r s : ℕ} {x y : MilnorAlgebra F}
    (hx : x ∈ component F r) (hy : y ∈ component F s) :
    x * y ∈ component F (r + s) :=
  Milnor.mul_mem_component F hx hy

abbrev mul (r s : ℕ) : MilnorK F r →ₗ[ℤ] MilnorK F s →ₗ[ℤ] MilnorK F (r + s) :=
  Milnor.mul F r s

@[simp]
theorem coe_mul {r s : ℕ} (x : MilnorK F r) (y : MilnorK F s) :
    (mul F r s x y : MilnorAlgebra F) = (x : MilnorAlgebra F) * (y : MilnorAlgebra F) :=
  rfl

abbrev tensorSymbol {n : ℕ} (a : Fin n → Fˣ) : Tensor F := Milnor.tensorSymbol F a

theorem tensorSymbol_mem {n : ℕ} (a : Fin n → Fˣ) : tensorSymbol F a ∈ tensorComponent F n :=
  Milnor.tensorSymbol_mem F a

abbrev quotientDegree (n : ℕ) : tensorComponent F n →ₗ[ℤ] MilnorK F n :=
  Milnor.quotientDegree F n

@[simp]
theorem coe_quotientDegree {n : ℕ} (x : tensorComponent F n) :
    (quotientDegree F n x : MilnorAlgebra F) = quotient F x :=
  rfl

theorem quotientDegree_surjective (n : ℕ) : Function.Surjective (quotientDegree F n) := by
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

abbrev symbol {n : ℕ} (a : Fin n → Fˣ) : MilnorK F n := Milnor.symbol F a

theorem coe_symbol_eq_quotient {n : ℕ} (a : Fin n → Fˣ) :
    (symbol F a : MilnorAlgebra F) = quotient F (tensorSymbol F a) :=
  rfl

abbrev one : MilnorK F 0 := Milnor.one F

@[simp]
theorem coe_one : (one F : MilnorAlgebra F) = 1 := by
  rw [show one F = symbol F Fin.elim0 from rfl, coe_symbol_eq_quotient]
  simp [Milnor.tensorSymbol]

@[simp]
theorem symbol_empty (a : Fin 0 → Fˣ) : symbol F a = one F :=
  congrArg (symbol F) (Subsingleton.elim a Fin.elim0)

abbrev generator : Additive Fˣ →ₗ[ℤ] MilnorK F 1 := Milnor.generator F

@[simp]
theorem coe_generator (a : Additive Fˣ) :
    (generator F a : MilnorAlgebra F) = quotient F (TensorAlgebra.ι ℤ a) :=
  rfl

theorem coe_symbol {n : ℕ} (a : Fin n → Fˣ) :
    (symbol F a : MilnorAlgebra F) =
      (List.ofFn fun i => (generator F (Additive.ofMul (a i)) : MilnorAlgebra F)).prod := by
  simp only [coe_symbol_eq_quotient, Milnor.tensorSymbol, map_list_prod, List.map_ofFn, coe_generator]
  rfl

theorem mul_generator_steinberg (a : SteinbergIndex F) :
    mul F 1 1 (generator F (Additive.ofMul (leftUnit a)))
      (generator F (Additive.ofMul (rightUnit a))) = 0 := by
  apply Subtype.ext
  change quotient F (TensorAlgebra.ι ℤ (Additive.ofMul (leftUnit a))) *
    quotient F (TensorAlgebra.ι ℤ (Additive.ofMul (rightUnit a))) = 0
  rw [← map_mul]
  exact quotient_steinberg F a

theorem tensorSymbol_append {r s : ℕ} (a : Fin r → Fˣ) (b : Fin s → Fˣ) :
    tensorSymbol F (Fin.append a b) = tensorSymbol F a * tensorSymbol F b := by
  let ι : Fˣ → Tensor F := fun u => TensorAlgebra.ι ℤ (Additive.ofMul u)
  change (List.ofFn (ι ∘ Fin.append a b)).prod =
    (List.ofFn (ι ∘ a)).prod * (List.ofFn (ι ∘ b)).prod
  rw [← List.map_ofFn (g := ι), List.ofFn_fin_append, List.map_append, List.prod_append]
  simp only [List.map_ofFn]

theorem symbol_append {r s : ℕ} (a : Fin r → Fˣ) (b : Fin s → Fˣ) :
    symbol F (Fin.append a b) = mul F r s (symbol F a) (symbol F b) := by
  apply Subtype.ext
  simp only [coe_mul, coe_symbol_eq_quotient, tensorSymbol_append, map_mul]

variable {F} {G : Type v} [Field G] {H : Type w} [Field H]

abbrev tensorMap (f : F →+* G) : Tensor F →ₐ[ℤ] Tensor G := Milnor.tensorMap f

@[simp]
theorem tensorMap_ι (f : F →+* G) (a : Fˣ) :
    tensorMap f (TensorAlgebra.ι ℤ (Additive.ofMul a)) =
      TensorAlgebra.ι ℤ (Additive.ofMul (Units.map f.toMonoidHom a)) :=
  Milnor.tensorMap_ι f a

theorem tensorMap_id : tensorMap (RingHom.id F) = AlgHom.id ℤ (Tensor F) := by
  apply TensorAlgebra.hom_ext
  ext1 a
  change tensorMap (RingHom.id F) (TensorAlgebra.ι ℤ (Additive.ofMul (Additive.toMul a))) =
    TensorAlgebra.ι ℤ a
  rw [tensorMap_ι]
  rfl

theorem tensorMap_comp (f : F →+* G) (g : G →+* H) :
    tensorMap (g.comp f) = (tensorMap g).comp (tensorMap f) := by
  apply TensorAlgebra.hom_ext
  ext1 a
  change tensorMap (g.comp f) (TensorAlgebra.ι ℤ (Additive.ofMul (Additive.toMul a))) =
    tensorMap g (tensorMap f (TensorAlgebra.ι ℤ (Additive.ofMul (Additive.toMul a))))
  simp only [tensorMap_ι]
  rfl

theorem tensorMap_tensorSymbol (f : F →+* G) {n : ℕ} (a : Fin n → Fˣ) :
    tensorMap f (tensorSymbol F a) = tensorSymbol G (fun i => Units.map f.toMonoidHom (a i)) := by
  simp only [Milnor.tensorSymbol, map_list_prod, List.map_ofFn]
  apply congrArg (fun f : Fin n → Tensor G => (List.ofFn f).prod)
  funext i
  exact tensorMap_ι f (a i)

/-- Descend a tensor-algebra homomorphism that kills the Steinberg generators. -/
abbrev lift {A : Type v} [Semiring A] [Algebra ℤ A]
    (g : Tensor F →ₐ[ℤ] A) (h : ∀ a, g (steinbergGenerator a) = 0) :
    MilnorAlgebra F →ₐ[ℤ] A :=
  Milnor.lift g h

@[simp]
theorem lift_quotient {A : Type v} [Semiring A] [Algebra ℤ A]
    (g : Tensor F →ₐ[ℤ] A) (h : ∀ a, g (steinbergGenerator a) = 0) (x : Tensor F) :
    lift g h (quotient F x) = g x :=
  rfl

abbrev map (f : F →+* G) : MilnorAlgebra F →ₐ[ℤ] MilnorAlgebra G := Milnor.map f

@[simp]
theorem map_quotient (f : F →+* G) (x : Tensor F) :
    map f (quotient F x) = quotient G (tensorMap f x) :=
  rfl

@[simp]
theorem map_id : map (RingHom.id F) = AlgHom.id ℤ (MilnorAlgebra F) := by
  ext1 x
  obtain ⟨y, rfl⟩ := quotient_surjective F x
  simp only [map_quotient, tensorMap_id, AlgHom.id_apply]

theorem map_comp (f : F →+* G) (g : G →+* H) :
    map (g.comp f) = (map g).comp (map f) := by
  ext1 x
  obtain ⟨y, rfl⟩ := quotient_surjective F x
  simp only [map_quotient, AlgHom.comp_apply, tensorMap_comp]

@[simp]
theorem map_symbol (f : F →+* G) {n : ℕ} (a : Fin n → Fˣ) :
    map f (symbol F a : MilnorAlgebra F) =
      (symbol G (fun i => Units.map f.toMonoidHom (a i)) : MilnorAlgebra G) := by
  simp only [coe_symbol_eq_quotient, map_quotient, tensorMap_tensorSymbol]

abbrev mapDegree (f : F →+* G) (n : ℕ) : MilnorK F n →ₗ[ℤ] MilnorK G n :=
  Milnor.mapDegree f n

@[simp]
theorem coe_mapDegree (f : F →+* G) {n : ℕ} (x : MilnorK F n) :
    (mapDegree f n x : MilnorAlgebra G) = map f (x : MilnorAlgebra F) :=
  rfl

@[simp]
theorem mapDegree_id (n : ℕ) : mapDegree (RingHom.id F) n = LinearMap.id := by
  ext1 x
  apply Subtype.ext
  simp only [coe_mapDegree, map_id, AlgHom.id_apply, LinearMap.id_coe, id_eq]

theorem mapDegree_comp (f : F →+* G) (g : G →+* H) (n : ℕ) :
    mapDegree (g.comp f) n = (mapDegree g n).comp (mapDegree f n) := by
  ext1 x
  apply Subtype.ext
  simp only [coe_mapDegree, LinearMap.comp_apply, map_comp, AlgHom.comp_apply]

@[simp]
theorem mapDegree_symbol (f : F →+* G) {n : ℕ} (a : Fin n → Fˣ) :
    mapDegree f n (symbol F a) = symbol G (fun i => Units.map f.toMonoidHom (a i)) :=
  Subtype.ext (map_symbol f a)

theorem mapDegree_mul (f : F →+* G) {r s : ℕ} (x : MilnorK F r) (y : MilnorK F s) :
    mapDegree f (r + s) (mul F r s x y) = mul G r s (mapDegree f r x) (mapDegree f s y) := by
  apply Subtype.ext
  simp only [coe_mapDegree, coe_mul, map_mul]

end MilnorAlgebra
end KTheoryFoundations
