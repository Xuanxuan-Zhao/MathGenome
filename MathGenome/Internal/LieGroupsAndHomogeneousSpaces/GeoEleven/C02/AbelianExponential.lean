import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.AbelianExponential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpLocal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ComponentGeneration
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.TranslationCalculus
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieFunctor
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.VectorGroup

open Function Set
open scoped ContDiff Manifold Topology GeoEleven.VectorGroup

namespace GeoEleven.AbelianExponential

set_option linter.overlappingInstances false

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CommGroup G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "expG" => (fun X : E => Exponential.exp (G := G) X)

/-- The product of the one-parameter subgroups of two vectors has their sum
as its initial velocity. -/
theorem exp_add (X Y : TangentSpace I (1 : G)) :
    Exponential.exp (X + Y) = Exponential.exp X * Exponential.exp Y := by
  let α := Exponential.gamma X
  let β := Exponential.gamma Y
  obtain ⟨hα, hα0, hαadd, hαvel⟩ := Exponential.gamma_hasInitialVelocity X
  obtain ⟨hβ, hβ0, hβadd, hβvel⟩ := Exponential.gamma_hasInitialVelocity Y
  change α 0 = 1 at hα0
  change β 0 = 1 at hβ0
  change (∀ s t, α (s + t) = α s * α t) at hαadd
  change (∀ s t, β (s + t) = β s * β t) at hβadd
  change mfderiv R I α 0 (1 : ℝ) = X at hαvel
  change mfderiv R I β 0 (1 : ℝ) = Y at hβvel
  let γ : ℝ → G := fun t => α t * β t
  have hγ : Specs.GeoEleven.OneParameter.HasInitialVelocity (X + Y) γ := by
    refine ⟨hα.mul hβ, ?_, ?_, ?_⟩
    · change α 0 * β 0 = 1
      rw [hα0, hβ0, one_mul]
    · intro s t
      change α (s + t) * β (s + t) = (α s * β s) * (α t * β t)
      rw [hαadd, hβadd, mul_mul_mul_comm]
    · let p : ℝ → G × G := fun t => (α t, β t)
      let m : G × G → G := fun z => z.1 * z.2
      have hp0 : p 0 = (1, 1) := Prod.ext hα0 hβ0
      have hm : MDifferentiableAt (ModelWithCorners.prod I I) I m (1, 1) :=
        (contMDiff_mul I ∞).mdifferentiableAt (by simp)
      have hα' : MDifferentiableAt R I α (0 : ℝ) := hα.mdifferentiableAt (by simp)
      have hβ' : MDifferentiableAt R I β (0 : ℝ) := hβ.mdifferentiableAt (by simp)
      have hp' : MDifferentiableAt R (ModelWithCorners.prod I I) p (0 : ℝ) :=
        hα'.prodMk hβ'
      let w : TangentSpace R (0 : ℝ) := (1 : ℝ)
      change mfderiv R I (m ∘ p) 0 w = X + Y
      rw [mfderiv_comp_apply_of_eq 0 hm hp' hp0]
      change mfderiv (ModelWithCorners.prod I I) I m (1, 1) (mfderiv R (ModelWithCorners.prod I I) p 0 w) = _
      have hp := hα'.mfderiv_prod hβ'
      change mfderiv R (ModelWithCorners.prod I I) p 0 = (mfderiv R I α 0).prod (mfderiv R I β 0) at hp
      change mfderiv R I α 0 w = X at hαvel
      change mfderiv R I β 0 w = Y at hβvel
      have hPair : (mfderiv R I α 0 w, mfderiv R I β 0 w) = (X, Y) :=
        Prod.ext hαvel hβvel
      rw [hp]
      exact (congrArg (fun z : E × E => mfderiv (ModelWithCorners.prod I I) I m (1, 1) z)
        hPair).trans (mfderiv_mul_one_apply X Y)
  have h := congrFun (Exponential.gamma_unique (X + Y) γ hγ) 1
  exact h.symm

private noncomputable def expHom : Multiplicative E →* G where
  toFun X := expG X.toAdd
  map_one' := Exponential.exp_zero
  map_mul' X Y := exp_add (G := G) X.toAdd Y.toAdd

private theorem contMDiff_expHom : ContMDiff I I ∞ (expHom (E := E) (G := G)) :=
  Exponential.contMDiff_exp

theorem exists_expHom [ConnectedSpace G] :
    ∃ f : Multiplicative E →* G,
      (∀ X : TangentSpace I (1 : G), f (Multiplicative.ofAdd (show E from X)) =
        Exponential.exp X) ∧
      ContMDiff I I ∞ f ∧ Surjective f ∧ DiscreteTopology f.ker := by
  let f := expHom (E := E) (G := G)
  obtain ⟨d, h0, h1, _, hLeft, hRight, _⟩ := ExpLocal.exists_localLog (E := E) (G := G)
  refine ⟨f, fun _ => rfl, contMDiff_expHom, ?_, ?_⟩
  · have hSub : d.target ⊆ (f.range : Set G) :=
      fun x hx => ⟨Multiplicative.ofAdd (d.symm x), hRight hx⟩
    have hGen := closure_eq_top_of_connectedLieGroup (E := E) (G := G)
      (d.open_target.mem_nhds h1)
    have hTop : f.range = ⊤ := by
      apply top_unique
      rw [← hGen]
      exact (Subgroup.closure_le f.range).mpr hSub
    exact MonoidHom.range_eq_top.mp hTop
  · let : IsTopologicalGroup (Multiplicative E) :=
      topologicalGroup_of_lieGroup I ∞
    apply discreteTopology_of_isOpen_singleton_one
    apply isOpen_induced_iff.mpr
    refine ⟨d.source, d.open_source, ?_⟩
    ext x
    constructor
    · intro hx
      have hx0 := hLeft (show x.val.toAdd ∈ d.source from hx)
      have hOne := hLeft h0
      change d.symm (f x) = x.val.toAdd at hx0
      change d.symm (f 1) = (0 : E) at hOne
      rw [MonoidHom.mem_ker.mp x.property] at hx0
      rw [map_one] at hOne
      exact Set.mem_singleton_iff.mpr (Subtype.ext (hx0.symm.trans hOne))
    · rintro (rfl : x = 1)
      exact h0

theorem bracket_eq_zero (X Y : GroupLieAlgebra I G) : ⁅X, Y⁆ = 0 := by
  let f := expHom (E := E) (G := G)
  let : T2Space (Multiplicative E) := (VectorGroup.topology (E := E)).1
  let : SecondCountableTopology (Multiplicative E) := (VectorGroup.topology (E := E)).2
  obtain ⟨D, hD⟩ := exists_lieHomDifferential (E := E) (F := E) f contMDiff_expHom
  have hId (v : GroupLieAlgebra I (Multiplicative E)) : (D v : E) = v := by
    have hd := hD v
    change D v = groupHomDifferential f v at hd
    rw [hd, groupHomDifferential_apply]
    change (mfderiv I I expG 0 v : E) = v
    rw [ExpLocal.mfderiv_exp_zero]
    rfl
  let u : GroupLieAlgebra I (Multiplicative E) := X
  let v : GroupLieAlgebra I (Multiplicative E) := Y
  have hu : D u = X := hId u
  have hv : D v = Y := hId v
  rw [← hu, ← hv, ← D.map_lie, VectorGroup.bracket_eq_zero, map_zero]

end GeoEleven.AbelianExponential
