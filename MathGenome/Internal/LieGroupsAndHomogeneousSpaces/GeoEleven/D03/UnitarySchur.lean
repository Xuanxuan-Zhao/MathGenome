import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.UnitarySchur
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace GeoEleven.D03

open AN06.Groups Representation
open Specs.GeoEleven.D03.ComplexActions Specs.GeoEleven.D03.UnitarySchur
open scoped InnerProductSpace ComplexConjugate

universe u v w

theorem intertwinerBijective_conditional : intertwinerBijectiveProp.{u, v, w} := by
  intro G V W _ _ _ _ _ _ _ ρ σ _ _ T hT
  exact (Representation.IsIrreducible.bijective_or_eq_zero T).resolve_right hT

theorem intertwinerScalar_conditional : intertwinerScalarProp.{u, v} := by
  intro G V _ _ _ _ ρ _ T
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2 T
  exact ⟨c, fun x => (congrArg (fun S : Hom ρ ρ => S x) hc).symm⟩

theorem unitaryIrreducibleIff_conditional : unitaryIrreducibleIffProp.{u, v} := by
  intro G V _ _ _ _ _ ρ
  constructor
  · intro ⟨hV, hρ⟩
    let : Nontrivial V := hV
    let : Nontrivial (Subrepresentation (unitaryToRepresentation ρ)) :=
      nontrivial_of_ne ⊥ ⊤ (fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h))
    refine ⟨fun S => ?_⟩
    rcases hρ S.toSubmodule S.toSubmodule.closed_of_finiteDimensional
        (fun g _ hv => S.apply_mem_toSubmodule g hv) with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)
  · intro hρ
    refine ⟨?_, ?_⟩
    · by_contra! hV
      let : Subsingleton V := hV
      apply IsSimpleOrder.bot_ne_top (α := Subrepresentation (unitaryToRepresentation ρ))
      apply Subrepresentation.toSubmodule_injective
      exact Subsingleton.elim _ _
    · intro S _ hS
      let S' : Subrepresentation (unitaryToRepresentation ρ) := ⟨S, fun g x hv => hS g x hv⟩
      exact (eq_bot_or_eq_top S').imp
        (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)

private theorem unitaryEquivalentOfIntertwiningLinearEquiv
    {G : Type u} {V : Type v} {W : Type w} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (ρ : UnitaryRepresentation G V) (σ : UnitaryRepresentation G W) (hρ : ρ.IsIrreducible)
    (e : V ≃ₗ[ℂ] W) (he : ∀ g x, e (ρ g x) = σ g (e x)) : ρ.Equivalent σ := by
  let := (unitaryIrreducibleIff_conditional ρ).mp hρ
  let : Nontrivial V := hρ.1
  let A := e.toLinearMap
  let gram := A.adjoint ∘ₗ A
  have hgram (g : G) (x : V) : gram (ρ g x) = ρ g (gram x) := by
    apply ext_inner_right ℂ
    intro z
    obtain ⟨y, rfl⟩ := (ρ g).surjective z
    change ⟪A.adjoint (A (ρ g x)), ρ g y⟫_ℂ = ⟪ρ g (gram x), ρ g y⟫_ℂ
    rw [LinearMap.adjoint_inner_left, (ρ g).inner_map_map]
    change ⟪e (ρ g x), e (ρ g y)⟫_ℂ = ⟪A.adjoint (A x), y⟫_ℂ
    rw [he, he, (σ g).inner_map_map, LinearMap.adjoint_inner_left]
    rfl
  let T := gram.intertwiningMap_of_isIntertwiningMap
    (unitaryToRepresentation ρ) (unitaryToRepresentation ρ) hgram
  obtain ⟨c, hc⟩ := intertwinerScalar_conditional (unitaryToRepresentation ρ) T
  have hinner (x y : V) : ⟪A x, A y⟫_ℂ = c * ⟪x, y⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right]
    change ⟪x, T y⟫_ℂ = _
    rw [hc, inner_smul_right]
  let i : Fin (Module.finrank ℂ V) := ⟨0, Module.finrank_pos⟩
  let b := stdOrthonormalBasis ℂ V i
  have hb : ⟪b, b⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [b]
  have hb0 : b ≠ 0 := by
    intro h
    simp [h] at hb
  let r := ‖A b‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr (fun h => hb0 (e.injective (by
    change A b = e 0
    rw [h, map_zero])))
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hcr : c = (r : ℂ) ^ 2 := by
    calc
      c = ⟪A b, A b⟫_ℂ := by simpa only [hb, mul_one] using (hinner b b).symm
      _ = (r : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  let s : ℂ := (r : ℂ)⁻¹
  have hs : s ≠ 0 := inv_ne_zero hrc
  let U : V →ₗ[ℂ] W := s • A
  have hU (x y : V) : ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ := by
    simp only [U, LinearMap.smul_apply, inner_smul_left, inner_smul_right, hinner, hcr,
      s, map_inv₀, Complex.conj_ofReal]
    field_simp
  have hUsurj : Function.Surjective U := by
    intro y
    obtain ⟨x, hx⟩ := e.surjective (s⁻¹ • y)
    change A x = s⁻¹ • y at hx
    exact ⟨x, by change s • A x = y; rw [hx, smul_inv_smul₀ hs]⟩
  refine ⟨LinearIsometryEquiv.ofSurjective (U.isometryOfInner hU) hUsurj, fun g x => ?_⟩
  change s • e (ρ g x) = σ g (s • e x)
  rw [he, map_smul]

theorem unitaryEquivalentIff_conditional : unitaryEquivalentIffProp.{u, v, w} := by
  intro G V W _ _ _ _ _ _ _ _ ρ σ hρ _
  constructor
  · rintro ⟨⟨e, he⟩⟩
    exact unitaryEquivalentOfIntertwiningLinearEquiv ρ σ hρ e he
  · rintro ⟨U, hU⟩
    exact ⟨⟨U.toLinearEquiv, hU⟩⟩

theorem unitaryHomFinrank_conditional : unitaryHomFinrankProp.{u, v, w} := by
  intro G V W _ _ _ _ _ _ _ _ ρ σ hρ hσ
  let R := unitaryToRepresentation ρ
  let S := unitaryToRepresentation σ
  let : R.IsIrreducible := (unitaryIrreducibleIff_conditional ρ).mp hρ
  let : S.IsIrreducible := (unitaryIrreducibleIff_conditional σ).mp hσ
  change (ρ.Equivalent σ → Module.finrank ℂ (Hom R S) = 1) ∧
    (¬ ρ.Equivalent σ → Module.finrank ℂ (Hom R S) = 0)
  constructor
  · rintro ⟨U, hU⟩
    let E : R.Equiv S := Representation.Equiv.mk U.toLinearEquiv
      (fun g => LinearMap.ext (hU g))
    let F : Hom R R ≃ₗ[ℂ] Hom R S :=
      { IntertwiningMap.llcomp R R S E.toIntertwiningMap with
        invFun := fun T => E.symm.toIntertwiningMap.comp T
        left_inv := fun T => IntertwiningMap.ext (LinearMap.ext fun x => E.left_inv (T x))
        right_inv := fun T => IntertwiningMap.ext (LinearMap.ext fun x => E.right_inv (T x)) }
    rw [← F.finrank_eq]
    exact Representation.IsIrreducible.finrank_intertwiningMap_self R
  · intro h
    let : IsEmpty (R.Equiv S) :=
      ⟨fun E => h (unitaryEquivalentOfIntertwiningLinearEquiv ρ σ hρ E.toLinearEquiv
        E.toIntertwiningMap.isIntertwining)⟩
    exact Module.finrank_zero_of_subsingleton

end GeoEleven.D03

universe v8_closure_c1e66be9cfab97d9_u0 v8_closure_c1e66be9cfab97d9_u1 v8_closure_c1e66be9cfab97d9_u2
theorem _root_.«GeoEleven».«D03».«intertwinerBijective» : _root_.«Specs».«GeoEleven».«D03».«UnitarySchur».«intertwinerBijectiveProp».{v8_closure_c1e66be9cfab97d9_u0, v8_closure_c1e66be9cfab97d9_u1, v8_closure_c1e66be9cfab97d9_u2} :=
  @_root_.«GeoEleven».«D03».«intertwinerBijective_conditional».{v8_closure_c1e66be9cfab97d9_u0, v8_closure_c1e66be9cfab97d9_u1, v8_closure_c1e66be9cfab97d9_u2}
theorem _root_.«GeoEleven».«D03».«intertwinerScalar» : _root_.«Specs».«GeoEleven».«D03».«UnitarySchur».«intertwinerScalarProp».{v8_closure_c1e66be9cfab97d9_u0, v8_closure_c1e66be9cfab97d9_u1} :=
  @_root_.«GeoEleven».«D03».«intertwinerScalar_conditional».{v8_closure_c1e66be9cfab97d9_u0, v8_closure_c1e66be9cfab97d9_u1}
theorem _root_.«GeoEleven».«D03».«unitaryEquivalentIff» : _root_.«Specs».«GeoEleven».«D03».«UnitarySchur».«unitaryEquivalentIffProp».{v8_closure_c1e66be9cfab97d9_u0, v8_closure_c1e66be9cfab97d9_u1, v8_closure_c1e66be9cfab97d9_u2} :=
  @_root_.«GeoEleven».«D03».«unitaryEquivalentIff_conditional».{v8_closure_c1e66be9cfab97d9_u0, v8_closure_c1e66be9cfab97d9_u1, v8_closure_c1e66be9cfab97d9_u2}
theorem _root_.«GeoEleven».«D03».«unitaryHomFinrank» : _root_.«Specs».«GeoEleven».«D03».«UnitarySchur».«unitaryHomFinrankProp».{v8_closure_c1e66be9cfab97d9_u0, v8_closure_c1e66be9cfab97d9_u1, v8_closure_c1e66be9cfab97d9_u2} :=
  @_root_.«GeoEleven».«D03».«unitaryHomFinrank_conditional».{v8_closure_c1e66be9cfab97d9_u0, v8_closure_c1e66be9cfab97d9_u1, v8_closure_c1e66be9cfab97d9_u2}
theorem _root_.«GeoEleven».«D03».«unitaryIrreducibleIff» : _root_.«Specs».«GeoEleven».«D03».«UnitarySchur».«unitaryIrreducibleIffProp».{v8_closure_c1e66be9cfab97d9_u0, v8_closure_c1e66be9cfab97d9_u1} :=
  @_root_.«GeoEleven».«D03».«unitaryIrreducibleIff_conditional».{v8_closure_c1e66be9cfab97d9_u0, v8_closure_c1e66be9cfab97d9_u1}
