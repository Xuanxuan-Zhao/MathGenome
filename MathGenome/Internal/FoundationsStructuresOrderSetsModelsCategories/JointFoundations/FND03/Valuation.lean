import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Valuation

noncomputable section
namespace JointFoundations.FND03
universe u v
abbrev Residue : Valued.Types.ResidueType.{u} := @Valued.Residue
abbrev maximalIdeal : Valued.Types.maximalIdealType.{u} := @Valued.maximalIdeal
abbrev Gamma : Valued.Types.GammaType.{u} := @Valued.Gamma
abbrev finiteValue : Valued.Types.finiteValueType.{u} := @Valued.finiteValue
abbrev value : Valued.Types.valueType.{u} := @Valued.value
abbrev residue : Valued.Types.residueType.{u} := @Valued.residue
abbrev Divides : Valued.Types.DividesType.{u} := @Valued.Divides
abbrev IsValuedEmbedding : Valued.Types.IsValuedEmbeddingType.{u,v} := @Valued.IsValuedEmbedding
abbrev Extends : Valued.Types.ExtendsType.{u,v} := @Valued.Extends
abbrev Henselian : Valued.Types.HenselianType.{u} := @Valued.Henselian
abbrev IsAngularComponent : Valued.Types.IsAngularComponentType.{u} := @Valued.IsAngularComponent
abbrev integralMap : Valued.Types.integralMapType.{u,v} := @Valued.integralMap
abbrev residueMap : Valued.Types.residueMapType.{u,v} := @Valued.residueMap
abbrev valueMap : Valued.Types.valueMapType.{u,v} := @Valued.valueMap
abbrev Immediate : Valued.Types.ImmediateType.{u,v} := @Valued.Immediate
end JointFoundations.FND03

namespace JointFoundations.FND03.Valued

variable {K L : Type*} [Field K] [Field L]
variable (A : ValuationSubring K)

@[simp] theorem value_zero : value A 0 = ⊤ := by simp [value]

@[simp] theorem value_one : value A 1 = 0 := by
  rw [value, dite_eq_right one_ne_zero]
  change (↑(finiteValue A (Units.mk0 1 one_ne_zero)) : WithTop (Gamma A)) = ↑(0 : Gamma A)
  apply congrArg WithTop.some
  change Units.map A.valuation.toMonoidHom (Units.mk0 1 one_ne_zero) = 1
  exact Units.ext (map_one A.valuation)

theorem divides_iff_value_le (x y : K) :
    Divides A x y ↔ value A x ≤ value A y := by
  by_cases hy : y = 0
  · simp [hy, Divides]
  by_cases hx : x = 0
  · simp [hx, Divides, value, hy]
  rw [value, value, dite_eq_right hx, dite_eq_right hy, WithTop.coe_le_coe]
  rfl

theorem mem_iff_value_nonneg (x : K) : x ∈ A ↔ 0 ≤ value A x := by
  simpa [Divides] using divides_iff_value_le A 1 x

theorem mem_maximalIdeal_iff_value_pos (x : A) :
    x ∈ maximalIdeal A ↔ 0 < value A x := by
  rw [A.valuation_lt_one_iff, ← not_le, ← not_le (a := value A x), ← value_one A,
    ← divides_iff_value_le]
  simp [Divides]

theorem finiteValue_mul (x y : Kˣ) :
    finiteValue A (x*y) = finiteValue A x + finiteValue A y := by
  exact Units.ext (map_mul A.valuation (x : K) (y : K))

variable {A} {B : ValuationSubring L} {f : K →+* L}

theorem valueMap_add (h : IsValuedEmbedding A B f) (g d : Gamma A) :
    valueMap h (g+d) = valueMap h g + valueMap h d := by
  obtain ⟨x,rfl⟩ := finiteValue_surjective A g
  obtain ⟨y,rfl⟩ := finiteValue_surjective A d
  rw [← finiteValue_mul, valueMap_finiteValue, map_mul, finiteValue_mul,
    valueMap_finiteValue, valueMap_finiteValue]

theorem valueMap_le_iff (h : IsValuedEmbedding A B f) (g d : Gamma A) :
    valueMap h g ≤ valueMap h d ↔ g ≤ d := by
  obtain ⟨x,rfl⟩ := finiteValue_surjective A g
  obtain ⟨y,rfl⟩ := finiteValue_surjective A d
  rw [valueMap_finiteValue, valueMap_finiteValue]
  exact (h x y).symm

theorem residueMap_residue (h : IsValuedEmbedding A B f) (x : K) :
    residueMap h (residue A x) = residue B (f x) := by
  by_cases hx : x ∈ A
  · rw [residue, residue, dite_eq_left hx, dite_eq_left ((h.mem_iff x).mp hx)]
    exact IsLocalRing.ResidueField.map_residue (integralMap h) ⟨x,hx⟩
  rw [residue, residue, dite_eq_right hx, dite_eq_right (mt (h.mem_iff x).mpr hx), map_zero]


theorem divides_iff_div_mem {x y : K} (hx : x ≠ 0) :
    Divides A x y ↔ y / x ∈ A := by
  rw [Divides, A.valuation_le_iff]
  constructor
  · rintro ⟨a, rfl⟩
    rw [mul_div_cancel_right₀ _ hx]
    exact a.property
  · exact fun h => ⟨⟨_,h⟩, div_mul_cancel₀ y hx⟩

theorem extends_iff_comap : Extends A B f ↔ B.comap f = A := by
  constructor
  · intro h
    exact SetLike.ext fun x => (IsValuedEmbedding.mem_iff h x).symm
  · intro he x y
    by_cases hx : x = 0
    · simp [Divides, hx]
    rw [divides_iff_div_mem hx, divides_iff_div_mem (show f x ≠ 0 by simpa using hx),
      ← map_div₀, ← ValuationSubring.mem_comap, he]

end JointFoundations.FND03.Valued
