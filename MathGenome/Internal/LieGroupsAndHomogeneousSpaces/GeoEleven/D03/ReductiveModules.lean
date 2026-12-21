import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.ReductiveModules
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.ComplexLieBaseChange
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

namespace GeoEleven.ReductiveModules

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct
open GeoEleven (Complexification)

abbrev split := @Specs.GeoEleven.D03.ReductiveModules.split
abbrev restrict := @Specs.GeoEleven.D03.ReductiveModules.restrict
abbrev IsSimple := @Specs.GeoEleven.D03.ReductiveModules.IsSimple
abbrev HasCentralCharacter := @Specs.GeoEleven.D03.ReductiveModules.HasCentralCharacter
abbrev Isomorphic := @Specs.GeoEleven.D03.ReductiveModules.Isomorphic

universe uZ uS uG uV uW uL

variable {Z : Type uZ} [LieRing Z] [LieAlgebra ℝ Z]
variable {S : Type uS} [LieRing S] [LieAlgebra ℝ S]
variable {G : Type uG} [LieRing G] [LieAlgebra ℝ G]
variable {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable {W : Type uW} [AddCommGroup W] [Module ℂ W]

private theorem simple_iff (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) :
    IsSimple ρ ↔ Nontrivial V ∧
      ∀ U : Submodule ℂ V, (∀ x v, v ∈ U → ρ x v ∈ U) → U = ⊥ ∨ U = ⊤ := by
  let action := LieRingModule.compLieHom V ρ
  change IsSimpleOrder (LieSubmodule ℂ L V) ↔ _
  constructor
  · intro h
    let := h
    refine ⟨(LieSubmodule.nontrivial_iff ℂ L V).mp inferInstance, ?_⟩
    intro U hU
    let U' : LieSubmodule ℂ L V := { U with lie_mem := fun {x v} hv => hU x v hv }
    rcases IsSimpleOrder.eq_bot_or_eq_top U' with hbot | htop
    · exact Or.inl (congrArg LieSubmodule.toSubmodule hbot)
    · exact Or.inr (congrArg LieSubmodule.toSubmodule htop)
  · rintro ⟨hV, h⟩
    let := hV
    apply LieModule.IsIrreducible.mk
    intro U hU
    rcases h U.toSubmodule (fun x v hv => U.lie_mem (x := x) hv) with hbot | htop
    · exact (hU (LieSubmodule.toSubmodule_injective hbot)).elim
    · exact LieSubmodule.toSubmodule_injective htop

variable (e : G ≃ₗ⁅ℝ⁆ (Z × S))

private theorem restrict_apply (ρ : Complexification G →ₗ⁅ℂ⁆ Module.End ℂ V)
    (s : Complexification S) : restrict e ρ s = ρ ((split e).symm (0, s)) := rfl

private theorem action_eq (ρ : Complexification G →ₗ⁅ℂ⁆ Module.End ℂ V)
    {χ : Complexification Z →ₗ[ℂ] ℂ} (hχ : HasCentralCharacter e ρ χ)
    (x : Complexification G) (v : V) :
    ρ x v = χ (split e x).1 • v + restrict e ρ (split e x).2 v := by
  have hx : (((split e x).1, 0) : Complexification Z × Complexification S) +
      (0, (split e x).2) = split e x := by ext <;> simp
  have h := congrArg (fun y => ρ ((split e).symm y) v) hx
  simp only [map_add, LinearMap.add_apply, LieEquiv.symm_apply_apply] at h
  exact h.symm.trans (congrArg (· + restrict e ρ (split e x).2 v) (hχ _ v))

private theorem complexification_abelian [IsLieAbelian Z]
    (z w : Complexification Z) : ⁅z, w⁆ = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    induction w using TensorProduct.inductionOn with
    | tmul b y =>
      rw [Complexification.bracket_tmul, LieModule.IsTrivial.trivial, TensorProduct.tmul_zero]
    | add w₁ w₂ h₁ h₂ => rw [LieRing.lie_add, h₁, h₂, add_zero]
  | add z₁ z₂ h₁ h₂ => rw [LieRing.add_lie, h₁, h₂, add_zero]

private theorem central_bracket [IsLieAbelian Z]
    (z : Complexification Z) (x : Complexification G) :
    ⁅(split e).symm (z, 0), x⁆ = 0 := by
  apply (split e).injective
  change (split e) ⁅(split e).symm (z, 0), x⁆ = (split e) 0
  rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply, map_zero]
  change (⁅z, (split e x).1⁆, ⁅(0 : Complexification S), (split e x).2⁆) = (0, 0)
  rw [complexification_abelian, zero_lie]

private theorem scalar_of_central [FiniteDimensional ℂ V] [IsLieAbelian Z]
    (ρ : Complexification G →ₗ⁅ℂ⁆ Module.End ℂ V) (hρ : IsSimple ρ)
    (z : Complexification Z) : ∃ c : ℂ, ∀ v, ρ ((split e).symm (z, 0)) v = c • v := by
  obtain ⟨hV, h⟩ := (simple_iff ρ).mp hρ
  let := hV
  let T := ρ ((split e).symm (z, 0))
  obtain ⟨c, hc⟩ := T.exists_eigenvalue
  have hstable (x : Complexification G) (v : V) (hv : v ∈ T.eigenspace c) :
      ρ x v ∈ T.eigenspace c := by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have hbr : ⁅T, ρ x⁆ = 0 := by
      change ⁅ρ ((split e).symm (z, 0)), ρ x⁆ = 0
      rw [← LieHom.map_lie, central_bracket, map_zero]
    have hcomm : T (ρ x v) = ρ x (T v) := by
      apply sub_eq_zero.mp
      exact congrArg (fun f : Module.End ℂ V => f v) hbr
    rw [hcomm, hv, map_smul]
  have htop := (h (T.eigenspace c) hstable).resolve_left hc
  exact ⟨c, fun v => Module.End.mem_eigenspace_iff.mp (htop.symm ▸ Submodule.mem_top)⟩

private theorem simple_iff_restrict (ρ : Complexification G →ₗ⁅ℂ⁆ Module.End ℂ V)
    {χ : Complexification Z →ₗ[ℂ] ℂ} (hχ : HasCentralCharacter e ρ χ) :
    IsSimple ρ ↔ IsSimple (restrict e ρ) := by
  rw [simple_iff, simple_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h U hU
    apply h U
    intro x v hv
    rw [action_eq e ρ hχ]
    exact U.add_mem (U.smul_mem _ hv) (hU _ _ hv)
  · intro h U hU
    apply h U
    intro s v hv
    exact hU ((split e).symm (0, s)) v hv

theorem simple_restriction : Specs.GeoEleven.D03.ReductiveModules.simple_restriction_type := by
  classical
  intro Z _ _ S _ _ G _ _ _ V _ _ _ _ e ρ hρ
  let := ((simple_iff ρ).mp hρ).1
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  choose c hc using scalar_of_central e ρ hρ
  have hinj : Function.Injective (fun a : ℂ => a • v₀) := smul_left_injective ℂ hv₀
  let f : Complexification Z →ₗ⁅ℂ⁆ Module.End ℂ V :=
    ρ.comp ((split e).symm.toLieHom.comp (LieHom.inl ℂ (Complexification Z) (Complexification S)))
  have hf (z : Complexification Z) : f z v₀ = c z • v₀ := hc z v₀
  let χ : Complexification Z →ₗ[ℂ] ℂ :=
    { toFun := c
      map_add' := fun z w => hinj (by
        change c (z + w) • v₀ = (c z + c w) • v₀
        rw [← hf (z + w), map_add, LinearMap.add_apply, hf z, hf w, add_smul])
      map_smul' := fun a z => hinj (by
        change c (a • z) • v₀ = (a * c z) • v₀
        rw [← hf (a • z), map_smul, LinearMap.smul_apply, hf z, mul_smul]) }
  have hχ : HasCentralCharacter e ρ χ := hc
  refine ⟨⟨χ, hχ, ?_⟩, (simple_iff_restrict e ρ hχ).mp hρ⟩
  intro ψ hψ
  apply LinearMap.ext
  intro z
  exact hinj ((hψ z v₀).symm.trans (hχ z v₀))

private noncomputable def extendProduct [IsLieAbelian Z]
    (σ : Complexification S →ₗ⁅ℂ⁆ Module.End ℂ V)
    (χ : Complexification Z →ₗ[ℂ] ℂ) :
    Complexification Z × Complexification S →ₗ⁅ℂ⁆ Module.End ℂ V where
  toLinearMap :=
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (LinearMap.id : V →ₗ[ℂ] V)).comp
      (χ.comp (LinearMap.fst ℂ (Complexification Z) (Complexification S))) +
    σ.toLinearMap.comp (LinearMap.snd ℂ (Complexification Z) (Complexification S))
  map_lie' := by
    rintro ⟨z, s⟩ ⟨w, t⟩
    apply LinearMap.ext
    intro v
    change χ ⁅z, w⁆ • v + σ ⁅s, t⁆ v =
      (χ z • (LinearMap.id : V →ₗ[ℂ] V) + σ s) ((χ w • (LinearMap.id : V →ₗ[ℂ] V) + σ t) v) -
      (χ w • (LinearMap.id : V →ₗ[ℂ] V) + σ t) ((χ z • (LinearMap.id : V →ₗ[ℂ] V) + σ s) v)
    rw [complexification_abelian, map_zero, zero_smul, zero_add, LieHom.map_lie]
    change σ s (σ t v) - σ t (σ s v) = _
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe,
      id_eq, smul_add, map_add, map_smul, smul_smul]
    rw [mul_comm (χ z) (χ w)]
    abel

theorem simple_extension : Specs.GeoEleven.D03.ReductiveModules.simple_extension_type := by
  intro Z _ _ S _ _ G _ _ _ V _ _ _ _ e σ χ hσ
  let π := (extendProduct σ χ).comp (split e).toLieHom
  have hπ (x : Complexification G) (v : V) :
      π x v = χ (split e x).1 • v + σ (split e x).2 v := rfl
  have hχ : HasCentralCharacter e π χ := by
    intro z v
    rw [hπ, LieEquiv.apply_symm_apply]
    simp
  have hr : restrict e π = σ := by
    apply LieHom.ext
    intro s
    apply LinearMap.ext
    intro v
    rw [restrict_apply, hπ, LieEquiv.apply_symm_apply]
    simp
  refine ⟨π, ⟨hχ, hr, (simple_iff_restrict e π hχ).mpr (hr.symm ▸ hσ)⟩, ?_⟩
  rintro τ ⟨hτ, hτr, _⟩
  apply LieHom.ext
  intro x
  apply LinearMap.ext
  intro v
  change restrict e τ = σ at hτr
  rw [action_eq e τ hτ, hτr, hπ]

theorem isomorphic_iff : Specs.GeoEleven.D03.ReductiveModules.isomorphic_iff_type := by
  intro Z _ _ S _ _ G _ _ _ V _ _ _ _ W _ _ _ e ρ σ χ ψ hρ _ hχ hψ
  constructor
  · rintro ⟨A, hA⟩
    let := ((simple_iff ρ).mp hρ).1
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine ⟨LinearMap.ext fun z => ?_, ⟨A, fun s w => hA ((split e).symm (0, s)) w⟩⟩
    have h := hA ((split e).symm (z, 0)) v
    rw [hχ, hψ, map_smul] at h
    exact smul_left_injective ℂ (fun hz => hv (A.injective (hz.trans A.map_zero.symm))) h
  · rintro ⟨rfl, A, hA⟩
    refine ⟨A, fun x v => ?_⟩
    rw [action_eq e ρ hχ, action_eq e σ hψ, map_add, map_smul, hA]

end GeoEleven.ReductiveModules
