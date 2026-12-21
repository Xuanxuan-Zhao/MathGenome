import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.IntegralDatum

open scoped TensorProduct

namespace GeoEleven.D02

universe u v

/-- The reduced integral root datum of Result D02.08, in cocharacter-lattice coordinates. -/
abbrev IntegralDatum (Λ : Type u) [AddCommGroup Λ] [Module ℤ Λ] :=
  IntegralRootDatum Λ

namespace IntegralDatum

open IntegralRootDatum

variable {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ]
variable {Λ' : Type v} [AddCommGroup Λ'] [Module ℤ Λ']

/-- An isomorphism of integral root data. -/
abbrev Iso (D : IntegralDatum Λ) (D' : IntegralDatum Λ') :=
  IntegralRootDatum.Iso D D'

/-- The integral span of the coroots. -/
def corootLattice (D : IntegralDatum Λ) : Submodule ℤ Λ :=
  Submodule.span ℤ D.coroots

/-- A direction is regular if it lies in none of the root hyperplanes. -/
def IsRegular (D : IntegralDatum Λ) (x : Realification Λ) : Prop :=
  ∀ α ∈ D.roots, realRoot α x ≠ 0

/-- The positive roots are those taking positive values on the regular direction. -/
def positiveRoots (D : IntegralDatum Λ) (x : {x : Realification Λ // IsRegular D x}) :
    Set (Module.Dual ℤ Λ) :=
  {α | α ∈ D.roots ∧ 0 < realRoot α x.val}

/-- The simple roots are the positive roots indecomposable as sums of positive roots. -/
def simpleRoots (D : IntegralDatum Λ) (x : {x : Realification Λ // IsRegular D x}) :
    Set (Module.Dual ℤ Λ) :=
  {α | α ∈ positiveRoots D x ∧
    ¬ ∃ β ∈ positiveRoots D x, ∃ γ ∈ positiveRoots D x, α = β + γ}

end IntegralDatum

namespace IntegralRootDatum

variable {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ]

@[simp]
theorem realRoot_toReal (α : Module.Dual ℤ Λ) (x : Λ) :
    realRoot α (toReal x) = (α x : ℝ) := by
  change realRoot α ((1 : ℝ) ⊗ₜ[ℤ] x) = _
  rw [realRoot, LinearMap.liftBaseChange_one_tmul]
  rfl

/-- Passing to the coroot span preserves the identity of each root. -/
theorem restrictRoot_injOn (D : IntegralRootDatum Λ) :
    Set.InjOn (restrictRoot D.coroots) D.roots := by
  intro α hα β hβ hrestrict
  have hext : realRoot α = realRoot β := by
    apply LinearMap.ext
    intro y
    have hy : y ∈ corootSpan D.coroots ⊔ rootKernel D.roots := by
      rw [D.isCompl.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨s, hs, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
    have hαz : realRoot α z = 0 :=
      LinearMap.mem_ker.mp ((iInf_le (fun γ : D.roots => (realRoot γ.val).ker) ⟨α, hα⟩) hz)
    have hβz : realRoot β z = 0 :=
      LinearMap.mem_ker.mp ((iInf_le (fun γ : D.roots => (realRoot γ.val).ker) ⟨β, hβ⟩) hz)
    rw [map_add, map_add, hαz, hβz, add_zero, add_zero]
    exact LinearMap.congr_fun hrestrict ⟨s, hs⟩
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun hext (toReal x)
  simpa only [realRoot_toReal, Int.cast_inj] using hx

/-- The empty root system is allowed on every finite free cocharacter lattice. -/
theorem exists_empty [Module.Free ℤ Λ] [Module.Finite ℤ Λ] :
    ∃ D : IntegralRootDatum Λ, D.roots = ∅ ∧ D.coroots = ∅ := by
  have hspan : corootSpan (∅ : Set Λ) = ⊥ := by simp [corootSpan]
  have hkernel : rootKernel (∅ : Set (Module.Dual ℤ Λ)) = ⊤ := by
    simp [rootKernel]
  have dual_zero (α : Module.Dual ℝ (corootSpan (∅ : Set Λ))) : α = 0 := by
    apply LinearMap.ext
    intro x
    have hx : x = 0 := by
      apply Subtype.ext
      exact (Submodule.mem_bot ℝ).mp ((le_of_eq hspan) x.property)
    simp [hx]
  let pairing : (∅ : Set (Module.Dual ℤ Λ)) ≃ (∅ : Set Λ) :=
    Equiv.equivOfIsEmpty _ _
  refine ⟨{
    free := inferInstance
    finite := inferInstance
    roots := ∅
    coroots := ∅
    roots_finite := Set.finite_empty
    pairing := pairing
    isCompl := by rw [hspan, hkernel]; exact isCompl_bot_top
    euclidean := ?_ }, rfl, rfl⟩
  let metric : InnerProductSpace.Core ℝ (Module.Dual ℝ (corootSpan (∅ : Set Λ))) :=
    { inner := fun _ _ => 0
      conj_inner_symm := by simp
      re_inner_nonneg := by simp
      add_left := by simp
      smul_left := by simp
      definite := fun α _ => dual_zero α }
  let := metric
  let : NormedAddCommGroup (Module.Dual ℝ (corootSpan (∅ : Set Λ))) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ (Module.Dual ℝ (corootSpan (∅ : Set Λ))))
  refine ⟨metric, ?_, ?_⟩
  · have hempty : restrictedRoots ∅ (∅ : Set Λ) = ∅ := by simp [restrictedRoots]
    rw [hempty]
    refine
      { finite := Set.finite_empty
        nonzero := by simp
        reflection_mem := by simp
        integral := by simp
        reduced := by simp
        span_eq_top := ?_ }
    rw [Submodule.span_empty]
    exact eq_top_iff.mpr fun α _ => (Submodule.mem_bot ℝ).mpr (dual_zero α)
  · intro α
    exact False.elim α.property

end IntegralRootDatum
end GeoEleven.D02
