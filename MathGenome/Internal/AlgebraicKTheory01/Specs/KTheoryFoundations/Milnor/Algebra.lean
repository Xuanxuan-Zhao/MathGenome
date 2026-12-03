import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.TensorAlgebra.Grading
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# The Milnor algebra of a field (E01.Def)

The underlying additive group of the tensor generators is `Additive Fˣ`.
The components below are images of the homogeneous tensor submodules. Their
internal direct-sum property belongs to the quotient grading.
-/

namespace Specs.KTheoryFoundations.Milnor

universe u v w

variable (F : Type u) [Field F]

abbrev Tensor : Type u := TensorAlgebra ℤ (Additive Fˣ)

abbrev SteinbergIndex : Type u := {a : F // a ≠ 0 ∧ a ≠ 1}

variable {F}

def leftUnit (a : SteinbergIndex F) : Fˣ := Units.mk0 a.1 a.2.1

def rightUnit (a : SteinbergIndex F) : Fˣ :=
  Units.mk0 (1 - a.1) (sub_ne_zero.mpr a.2.2.symm)

def steinbergGenerator (a : SteinbergIndex F) : Tensor F :=
  TensorAlgebra.ι ℤ (Additive.ofMul (leftUnit a)) *
    TensorAlgebra.ι ℤ (Additive.ofMul (rightUnit a))

variable (F)

def steinbergIdeal : TwoSidedIdeal (Tensor F) :=
  TwoSidedIdeal.span (Set.range (steinbergGenerator (F := F)))

def algebra : Type u := (steinbergIdeal F).ringCon.Quotient
deriving Ring, Algebra ℤ

def quotient : Tensor F →ₐ[ℤ] algebra F := RingCon.mkₐ ℤ (steinbergIdeal F).ringCon

def tensorComponent (n : ℕ) : Submodule ℤ (Tensor F) :=
  LinearMap.range (TensorAlgebra.ι ℤ : Additive Fˣ →ₗ[ℤ] Tensor F) ^ n

def component (n : ℕ) : Submodule ℤ (algebra F) :=
  (tensorComponent F n).map (quotient F).toLinearMap

abbrev group (n : ℕ) : Type u := ↥(component F n)

theorem component_eq_pow (n : ℕ) :
    component F n = (component F 1) ^ n := by
  simp only [component, tensorComponent, pow_one]
  exact Submodule.map_pow _ (quotient F) n

theorem mul_mem_component {r s : ℕ} {x y : algebra F}
    (hx : x ∈ component F r) (hy : y ∈ component F s) :
    x * y ∈ component F (r + s) := by
  rw [component_eq_pow] at hx hy ⊢
  rw [pow_add]
  exact Submodule.mul_mem_mul hx hy

def mul (r s : ℕ) : group F r →ₗ[ℤ] group F s →ₗ[ℤ] group F (r + s) :=
  LinearMap.mk₂ ℤ (fun x y => ⟨x.1 * y.1, mul_mem_component F x.2 y.2⟩)
    (fun x y z => Subtype.ext (add_mul x.1 y.1 z.1))
    (fun c x y => Subtype.ext (smul_mul_assoc c x.1 y.1))
    (fun x y z => Subtype.ext (mul_add x.1 y.1 z.1))
    (fun c x y => Subtype.ext (mul_smul_comm c x.1 y.1))

def tensorSymbol {n : ℕ} (a : Fin n → Fˣ) : Tensor F :=
  (List.ofFn fun i => TensorAlgebra.ι ℤ (Additive.ofMul (a i))).prod

theorem tensorSymbol_mem {n : ℕ} (a : Fin n → Fˣ) :
    tensorSymbol F a ∈ tensorComponent F n := by
  induction n with
  | zero =>
      simp only [tensorSymbol, List.ofFn_zero, List.prod_nil, tensorComponent, pow_zero]
      exact (map_one (algebraMap ℤ (Tensor F))) ▸ Submodule.algebraMap_mem (1 : ℤ)
  | succ n ih =>
      simp only [tensorSymbol, List.ofFn_succ, List.prod_cons, tensorComponent, pow_succ']
      exact Submodule.mul_mem_mul
        (LinearMap.mem_range_self (TensorAlgebra.ι ℤ) (Additive.ofMul (a 0)))
        (ih fun i => a i.succ)

def quotientDegree (n : ℕ) : tensorComponent F n →ₗ[ℤ] group F n :=
  ((quotient F).toLinearMap.domRestrict (tensorComponent F n)).codRestrict (component F n)
    fun x => Submodule.mem_map_of_mem x.2

def symbol {n : ℕ} (a : Fin n → Fˣ) : group F n :=
  quotientDegree F n ⟨tensorSymbol F a, tensorSymbol_mem F a⟩

def one : group F 0 := symbol F Fin.elim0

def generator : Additive Fˣ →ₗ[ℤ] group F 1 :=
  (quotientDegree F 1).comp ((TensorAlgebra.ι ℤ).codRestrict (tensorComponent F 1) fun a => by
    simpa only [tensorComponent, pow_one] using LinearMap.mem_range_self (TensorAlgebra.ι ℤ) a)

theorem quotient_eq_zero_iff (x : Tensor F) :
    quotient F x = 0 ↔ x ∈ steinbergIdeal F := by
  change ((x : (steinbergIdeal F).ringCon.Quotient) = (0 : Tensor F)) ↔ _
  exact (steinbergIdeal F).ringCon.eq

theorem quotient_steinberg (a : SteinbergIndex F) : quotient F (steinbergGenerator a) = 0 :=
  (quotient_eq_zero_iff F _).2 (TwoSidedIdeal.subset_span ⟨a, rfl⟩)

variable {F} {G : Type v} [Field G]

def unitsLinearMap (f : F →+* G) : Additive Fˣ →ₗ[ℤ] Additive Gˣ :=
  (Units.map f.toMonoidHom).toAdditive.toIntLinearMap

def tensorMap (f : F →+* G) : Tensor F →ₐ[ℤ] Tensor G :=
  TensorAlgebra.lift ℤ ((TensorAlgebra.ι ℤ).comp (unitsLinearMap f))

theorem tensorMap_ι (f : F →+* G) (a : Fˣ) :
    tensorMap f (TensorAlgebra.ι ℤ (Additive.ofMul a)) =
      TensorAlgebra.ι ℤ (Additive.ofMul (Units.map f.toMonoidHom a)) :=
  TensorAlgebra.lift_ι_apply _ _

def mapSteinbergIndex (f : F →+* G) (a : SteinbergIndex F) : SteinbergIndex G :=
  ⟨f a.1, fun h => a.2.1 (f.injective (h.trans (map_zero f).symm)),
    fun h => a.2.2 (f.injective (h.trans (map_one f).symm))⟩

theorem tensorMap_steinberg (f : F →+* G) (a : SteinbergIndex F) :
    tensorMap f (steinbergGenerator a) = steinbergGenerator (mapSteinbergIndex f a) := by
  have left : Units.map f.toMonoidHom (leftUnit a) = leftUnit (mapSteinbergIndex f a) :=
    Units.ext rfl
  have right : Units.map f.toMonoidHom (rightUnit a) = rightUnit (mapSteinbergIndex f a) :=
    Units.ext (by simp [rightUnit, mapSteinbergIndex])
  simp only [steinbergGenerator, map_mul, tensorMap_ι, left, right]

variable {A : Type w} [Semiring A] [Algebra ℤ A]

def lift (g : Tensor F →ₐ[ℤ] A) (h : ∀ a, g (steinbergGenerator a) = 0) :
    algebra F →ₐ[ℤ] A :=
  (steinbergIdeal F).ringCon.liftₐ g <| by
    apply (TwoSidedIdeal.ringCon_le_iff (I := steinbergIdeal F)
      (J := TwoSidedIdeal.ofRingCon (RingCon.ker g.toRingHom))).mp
    apply TwoSidedIdeal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    change g (steinbergGenerator a) = g 0
    rw [h a, map_zero]

def map (f : F →+* G) : algebra F →ₐ[ℤ] algebra G :=
  lift ((quotient G).comp (tensorMap f)) <| by
    intro a
    rw [AlgHom.comp_apply, tensorMap_steinberg]
    exact quotient_steinberg G _

theorem map_quotient (f : F →+* G) (x : Tensor F) :
    map f (quotient F x) = quotient G (tensorMap f x) :=
  rfl

theorem tensorMap_mem_component (f : F →+* G) {n : ℕ} {x : Tensor F}
    (hx : x ∈ tensorComponent F n) : tensorMap f x ∈ tensorComponent G n := by
  have h₁ : (tensorComponent F 1).map (tensorMap f).toLinearMap ≤ tensorComponent G 1 := by
    simp only [tensorComponent, pow_one]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨unitsLinearMap f a, (tensorMap_ι f (Additive.toMul a)).symm⟩
  have hₙ : (tensorComponent F n).map (tensorMap f).toLinearMap ≤ tensorComponent G n := by
    simp only [tensorComponent, pow_one] at h₁ ⊢
    rw [Submodule.map_pow _ (tensorMap f)]
    exact pow_le_pow_left' h₁ n
  exact hₙ (Submodule.mem_map_of_mem hx)

def mapDegree (f : F →+* G) (n : ℕ) : group F n →ₗ[ℤ] group G n :=
  ((map f).toLinearMap.domRestrict (component F n)).codRestrict (component G n) <| by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨tensorMap f x, tensorMap_mem_component f hx, (map_quotient f x).symm⟩


/-! ## Expected types of the constructions -/

def tensorType := ∀ (F : Type u) [Field F], Type u

def steinbergIndexType := ∀ (F : Type u) [Field F], Type u

def steinbergUnitType := ∀ {F : Type u} [Field F], SteinbergIndex F → Fˣ

def steinbergGeneratorType := ∀ {F : Type u} [Field F], SteinbergIndex F → Tensor F

def steinbergIdealType := ∀ (F : Type u) [Field F], TwoSidedIdeal (Tensor F)

def algebraType := ∀ (F : Type u) [Field F], Type u

def quotientType := ∀ (F : Type u) [Field F], Tensor F →ₐ[ℤ] algebra F

def tensorComponentType := ∀ (F : Type u) [Field F], ℕ → Submodule ℤ (Tensor F)

def componentType := ∀ (F : Type u) [Field F], ℕ → Submodule ℤ (algebra F)

def groupType := ∀ (F : Type u) [Field F], ℕ → Type u

def mulType := ∀ (F : Type u) [Field F] (r s : ℕ),
  group F r →ₗ[ℤ] group F s →ₗ[ℤ] group F (r + s)

def tensorSymbolType := ∀ (F : Type u) [Field F] {n : ℕ}, (Fin n → Fˣ) → Tensor F

def quotientDegreeType := ∀ (F : Type u) [Field F] (n : ℕ),
  tensorComponent F n →ₗ[ℤ] group F n

def symbolType := ∀ (F : Type u) [Field F] {n : ℕ}, (Fin n → Fˣ) → group F n

def oneType := ∀ (F : Type u) [Field F], group F 0

def generatorType := ∀ (F : Type u) [Field F], Additive Fˣ →ₗ[ℤ] group F 1

section

-- The types below allow source and target fields in independent universes.
set_option linter.checkUnivs false

def tensorMapType := ∀ {F : Type u} [Field F] {G : Type v} [Field G],
  (F →+* G) → (Tensor F →ₐ[ℤ] Tensor G)

def liftType := ∀ {F : Type u} [Field F] {A : Type v} [Semiring A] [Algebra ℤ A]
  (g : Tensor F →ₐ[ℤ] A), (∀ a, g (steinbergGenerator a) = 0) → (algebra F →ₐ[ℤ] A)

def mapType := ∀ {F : Type u} [Field F] {G : Type v} [Field G],
  (F →+* G) → (algebra F →ₐ[ℤ] algebra G)

def mapDegreeType := ∀ {F : Type u} [Field F] {G : Type v} [Field G],
  (F →+* G) → ∀ n : ℕ, group F n →ₗ[ℤ] group G n

end

/-! ## Statement specifications -/

def quotientSurjective : Prop :=
  ∀ (F : Type u) [Field F], Function.Surjective (quotient F)

def quotientEqZeroIff : Prop :=
  ∀ (F : Type u) [Field F] (x : Tensor F), quotient F x = 0 ↔ x ∈ steinbergIdeal F

def quotientSteinberg : Prop :=
  ∀ (F : Type u) [Field F] (a : SteinbergIndex F), quotient F (steinbergGenerator a) = 0

def componentEqPow : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ), component F n = (component F 1) ^ n

def mulMemComponent : Prop :=
  ∀ (F : Type u) [Field F] {r s : ℕ} {x y : algebra F},
    x ∈ component F r → y ∈ component F s → x * y ∈ component F (r + s)

def coeMul : Prop :=
  ∀ (F : Type u) [Field F] {r s : ℕ} (x : group F r) (y : group F s),
    (mul F r s x y : algebra F) = (x : algebra F) * (y : algebra F)

def tensorSymbolMem : Prop :=
  ∀ (F : Type u) [Field F] {n : ℕ} (a : Fin n → Fˣ), tensorSymbol F a ∈ tensorComponent F n

def coeQuotientDegree : Prop :=
  ∀ (F : Type u) [Field F] {n : ℕ} (x : tensorComponent F n),
    (quotientDegree F n x : algebra F) = quotient F x

def quotientDegreeSurjective : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ), Function.Surjective (quotientDegree F n)

def coeSymbolEqQuotient : Prop :=
  ∀ (F : Type u) [Field F] {n : ℕ} (a : Fin n → Fˣ),
    (symbol F a : algebra F) = quotient F (tensorSymbol F a)

def coeOne : Prop :=
  ∀ (F : Type u) [Field F], (one F : algebra F) = 1

def symbolEmpty : Prop :=
  ∀ (F : Type u) [Field F] (a : Fin 0 → Fˣ), symbol F a = one F

def coeGenerator : Prop :=
  ∀ (F : Type u) [Field F] (a : Additive Fˣ),
    (generator F a : algebra F) = quotient F (TensorAlgebra.ι ℤ a)

def coeSymbol : Prop :=
  ∀ (F : Type u) [Field F] {n : ℕ} (a : Fin n → Fˣ),
    (symbol F a : algebra F) =
      (List.ofFn fun i => (generator F (Additive.ofMul (a i)) : algebra F)).prod

def mulGeneratorSteinberg : Prop :=
  ∀ (F : Type u) [Field F] (a : SteinbergIndex F),
    mul F 1 1 (generator F (Additive.ofMul (leftUnit a)))
      (generator F (Additive.ofMul (rightUnit a))) = 0

def tensorSymbolAppend : Prop :=
  ∀ (F : Type u) [Field F] {r s : ℕ} (a : Fin r → Fˣ) (b : Fin s → Fˣ),
    tensorSymbol F (Fin.append a b) = tensorSymbol F a * tensorSymbol F b

def symbolAppend : Prop :=
  ∀ (F : Type u) [Field F] {r s : ℕ} (a : Fin r → Fˣ) (b : Fin s → Fˣ),
    symbol F (Fin.append a b) = mul F r s (symbol F a) (symbol F b)

def tensorMapIota : Prop :=
  ∀ {F : Type u} [Field F] {G : Type v} [Field G] (f : F →+* G) (a : Fˣ),
    tensorMap f (TensorAlgebra.ι ℤ (Additive.ofMul a)) =
      TensorAlgebra.ι ℤ (Additive.ofMul (Units.map f.toMonoidHom a))

def tensorMapId : Prop :=
  ∀ {F : Type u} [Field F], tensorMap (RingHom.id F) = AlgHom.id ℤ (Tensor F)

def tensorMapComp : Prop :=
  ∀ {F : Type u} [Field F] {G : Type v} [Field G] {H : Type w} [Field H]
    (f : F →+* G) (g : G →+* H), tensorMap (g.comp f) = (tensorMap g).comp (tensorMap f)

def tensorMapTensorSymbol : Prop :=
  ∀ {F : Type u} [Field F] {G : Type v} [Field G] (f : F →+* G) {n : ℕ} (a : Fin n → Fˣ),
    tensorMap f (tensorSymbol F a) = tensorSymbol G (fun i => Units.map f.toMonoidHom (a i))

def liftQuotient : Prop :=
  ∀ {F : Type u} [Field F] {A : Type v} [Semiring A] [Algebra ℤ A]
    (g : Tensor F →ₐ[ℤ] A) (h : ∀ a, g (steinbergGenerator a) = 0) (x : Tensor F),
    lift g h (quotient F x) = g x

def mapQuotient : Prop :=
  ∀ {F : Type u} [Field F] {G : Type v} [Field G] (f : F →+* G) (x : Tensor F),
    map f (quotient F x) = quotient G (tensorMap f x)

def mapId : Prop :=
  ∀ {F : Type u} [Field F], map (RingHom.id F) = AlgHom.id ℤ (algebra F)

def mapComp : Prop :=
  ∀ {F : Type u} [Field F] {G : Type v} [Field G] {H : Type w} [Field H]
    (f : F →+* G) (g : G →+* H), map (g.comp f) = (map g).comp (map f)

def mapSymbol : Prop :=
  ∀ {F : Type u} [Field F] {G : Type v} [Field G] (f : F →+* G) {n : ℕ} (a : Fin n → Fˣ),
    map f (symbol F a : algebra F) =
      (symbol G (fun i => Units.map f.toMonoidHom (a i)) : algebra G)

def coeMapDegree : Prop :=
  ∀ {F : Type u} [Field F] {G : Type v} [Field G] (f : F →+* G) {n : ℕ} (x : group F n),
    (mapDegree f n x : algebra G) = map f (x : algebra F)

def mapDegreeId : Prop :=
  ∀ {F : Type u} [Field F] (n : ℕ), mapDegree (RingHom.id F) n = LinearMap.id

def mapDegreeComp : Prop :=
  ∀ {F : Type u} [Field F] {G : Type v} [Field G] {H : Type w} [Field H]
    (f : F →+* G) (g : G →+* H) (n : ℕ),
    mapDegree (g.comp f) n = (mapDegree g n).comp (mapDegree f n)

def mapDegreeSymbol : Prop :=
  ∀ {F : Type u} [Field F] {G : Type v} [Field G] (f : F →+* G) {n : ℕ} (a : Fin n → Fˣ),
    mapDegree f n (symbol F a) = symbol G (fun i => Units.map f.toMonoidHom (a i))

def mapDegreeMul : Prop :=
  ∀ {F : Type u} [Field F] {G : Type v} [Field G] (f : F →+* G)
    {r s : ℕ} (x : group F r) (y : group F s),
    mapDegree f (r + s) (mul F r s x y) = mul G r s (mapDegree f r x) (mapDegree f s y)

end Specs.KTheoryFoundations.Milnor
