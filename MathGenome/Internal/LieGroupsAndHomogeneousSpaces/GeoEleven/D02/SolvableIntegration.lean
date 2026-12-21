import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.SolvableIntegration
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.SplitKernel
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LieII
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.VectorGroup
import Mathlib.Algebra.Module.Projective

open scoped ContDiff Manifold GeoEleven.VectorGroup

namespace GeoEleven.SolvableIntegration

open Specs.GeoEleven.TangentLie
open LieAlgebra (derivedSeries derivedSeriesOfIdeal)

universe u v

set_option linter.overlappingInstances false in
set_option backward.isDefEq.respectTransparency false in
private theorem solvable_of_derivedSeries_eq_bot (n : ℕ) :
    ∀ {E : Type u} {G : Type v}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
      [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
      [SimplyConnectedSpace G],
      letI := tangentLieRingValue (E := E) (G := G)
      letI := tangentLieAlgebraValue (E := E) (G := G)
      derivedSeries ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) n = ⊥ → Group.IsSolvable G := by
  induction n with
  | zero =>
    intro E G _ _ _ _ _ _ _ _ _ _ _ h
    let := tangentLieRingValue (E := E) (G := G)
    let := tangentLieAlgebraValue (E := E) (G := G)
    have hzero (x : GroupLieAlgebra 𝓘(ℝ, E) G) : x = 0 := by
      have hx : x ∈ (⊥ : LieIdeal ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) := by
        rw [← h]
        exact LieSubmodule.mem_top x
      exact (LieSubmodule.mem_bot x).mp hx
    -- A connected Lie group with zero identity tangent is trivial by homomorphism uniqueness.
    have heq : MonoidHom.id G = (1 : G →* G) :=
      hom_eq_of_differential_eq (E := E) (F := E) _ _ contMDiff_id contMDiff_const
        (ContinuousLinearMap.ext fun x => by rw [hzero x, map_zero, map_zero])
    have : Subsingleton G :=
      ⟨fun x y => (DFunLike.congr_fun heq x).trans (DFunLike.congr_fun heq y).symm⟩
    infer_instance
  | succ n ih =>
    intro E G _ _ _ _ _ _ _ _ _ _ _ h
    let := tangentLieRingValue (E := E) (G := G)
    let := tangentLieAlgebraValue (E := E) (G := G)
    let I := 𝓘(ℝ, E)
    let V := GroupLieAlgebra I G
    let J : LieIdeal ℝ V := derivedSeries ℝ V 1
    -- Realize the abelianization in its finite-dimensional vector coordinates.
    let Q := V ⧸ J.toSubmodule
    let F := Fin (Module.finrank ℝ Q) → ℝ
    let coords : Q ≃ₗ[ℝ] F := (Module.finBasis ℝ Q).equivFun
    let p : V →ₗ[ℝ] F := coords.toLinearMap.comp J.toSubmodule.mkQ
    have hp : Function.Surjective p := coords.surjective.comp J.toSubmodule.mkQ_surjective
    have hp_zero (x : V) : p x = 0 ↔ x ∈ J := by
      change coords (J.toSubmodule.mkQ x) = 0 ↔ x ∈ J
      rw [← coords.map_zero, coords.injective.eq_iff]
      exact Submodule.Quotient.mk_eq_zero J.toSubmodule
    have hbracket (x y : V) : p ⁅x, y⁆ = 0 := by
      apply (hp_zero _).mpr
      rw [show J = ⁅(⊤ : LieIdeal ℝ V), (⊤ : LieIdeal ℝ V)⁆ from rfl]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
    let A := Multiplicative F
    let B := 𝓘(ℝ, F)
    let : T2Space A := (VectorGroup.topology (E := F)).1
    let : SecondCountableTopology A := (VectorGroup.topology (E := F)).2
    let := tangentLieRingValue (E := F) (G := A)
    let := tangentLieAlgebraValue (E := F) (G := A)
    let P : V →ₗ⁅ℝ⁆ GroupLieAlgebra B A :=
      { p with
        map_lie' := fun {x y} =>
          (hbracket x y).trans (VectorGroup.bracket_eq_zero (p x) (p y)).symm }
    obtain ⟨q, hdq, _, _⟩ := LieII.existsUnique_integratingHom (E := E) (G := G)
      (F := F) (H := A) P
    obtain ⟨b, hb⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
    have hsplit (a : F) : p (b a) = a := DFunLike.congr_fun hb a
    let bE : F →ₗ[ℝ] E := b
    let t (a : A) : G := Exponential.exp (E := E) (b a.toAdd)
    have hq : ContMDiff I B ∞ q.val := q.property
    have ht : ContMDiff B I ∞ t :=
      (Exponential.contMDiff_exp (E := E) (G := G)).comp
        (bE.toContinuousLinearMap.contDiff.contMDiff :
          ContMDiff B I ∞ (fun a : A => bE a.toAdd))
    have hsection : Function.RightInverse t q.val := by
      intro a
      change q.val (Exponential.exp (E := E) (b a.toAdd)) = a
      rw [Exponential.map_exp q.val hq, hdq]
      change Exponential.exp (E := F) (G := A) (P (b a.toAdd)) = a
      rw [VectorGroup.exp_eq (E := F)]
      exact congrArg Multiplicative.ofAdd (hsplit a.toAdd)
    have hone : t 1 = 1 := by
      change Exponential.exp (E := E) (b 0) = 1
      rw [map_zero, Exponential.exp_zero]
    -- The section retracts the group onto the kernel, whose tangent algebra is the first derived ideal.
    obtain ⟨_, L, hL, c, m, g, _, ⟨e, _⟩, _, _, hsc⟩ :=
      SplitKernel.decomposition (E := E) (G := G) (F := F) (A := A)
        q.val t hq ht hsection hone
    have hL' : L = J.toLieSubalgebra := by
      apply SetLike.ext
      intro x
      change x ∈ L.toSubmodule ↔ x ∈ J
      rw [hL]
      change (Specs.GeoEleven.LieGroups.groupHomDifferentialValue (E := E) (F := F) q.val x =
        0) ↔ _
      rw [hdq]
      exact hp_zero x
    let K : Submodule ℝ E := L.toSubmodule
    let N := q.val.ker
    let : SecondCountableTopology N := inferInstanceAs
      (SecondCountableTopology (↥(q.val.ker : Set G)))
    let : ChartedSpace K N := c
    let : IsManifold 𝓘(ℝ, K) ∞ N := m
    let : LieGroup 𝓘(ℝ, K) ∞ N := g
    let : SimplyConnectedSpace N := hsc inferInstance
    let := tangentLieRingValue (E := K) (G := N)
    let := tangentLieAlgebraValue (E := K) (G := N)
    have hJ : derivedSeries ℝ J n = ⊥ := by
      rw [LieIdeal.derivedSeries_eq_bot_iff]
      change derivedSeriesOfIdeal ℝ V n (derivedSeriesOfIdeal ℝ V 1 ⊤) = ⊥
      rw [← LieAlgebra.derivedSeriesOfIdeal_add]
      exact h
    have hLn : derivedSeries ℝ L n = ⊥ := by
      rw [hL']
      exact hJ
    have hN : derivedSeries ℝ (GroupLieAlgebra 𝓘(ℝ, K) N) n = ⊥ := by
      apply LieIdeal.bot_of_map_eq_bot (f := e.toLieHom) e.injective
      rw [LieIdeal.derivedSeries_map_eq n e.surjective, hLn]
    let : Group.IsSolvable N := ih (E := K) (G := N) hN
    let : Group.IsSolvable A := inferInstanceAs (Group.IsSolvable (Multiplicative F))
    exact Group.isSolvable_of_ker_le_range q.val.ker.subtype q.val q.val.ker.range_subtype.ge

/-- A simply connected Lie group with solvable Lie algebra is abstractly solvable. -/
theorem isSolvable : Specs.GeoEleven.SolvableIntegration.isSolvableType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ h
  let := tangentLieRingValue (E := E) (G := G)
  let := tangentLieAlgebraValue (E := E) (G := G)
  let := h
  obtain ⟨n, hn⟩ := LieAlgebra.IsSolvable.solvable ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)
  exact solvable_of_derivedSeries_eq_bot n (E := E) (G := G) hn

end GeoEleven.SolvableIntegration
