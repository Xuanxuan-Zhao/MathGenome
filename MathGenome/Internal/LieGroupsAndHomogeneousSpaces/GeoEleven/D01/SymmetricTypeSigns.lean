import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IrreducibleRicci
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.SemisimpleAlgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricTypeSigns
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold
open Specs.GeoEleven.EffectiveSymmetricAlgebra
open Specs.GeoEleven.CurvatureDefs

namespace GeoEleven.D01.SymmetricTypeSigns

open Specs.GeoEleven.D01.SymmetricTypeSigns
open private tangentCore from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricKilling

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] in
private theorem gram_nonneg (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)) (q : M)
    (X Y : TangentSpace 𝓘(ℝ, E) q) :
    0 ≤ g.inner q X X * g.inner q Y Y - (g.inner q X Y) ^ 2 := by
  let V := TangentSpace 𝓘(ℝ, E) q
  let core : InnerProductSpace.Core ℝ V := tangentCore g q
  let : NormedAddCommGroup V := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ V := .ofCore inferInstance
  apply sub_nonneg.mpr
  rw [pow_two]
  exact real_inner_mul_inner_self_le X Y

private theorem pointwiseSigns
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (R : CurvatureTensorData (M := M) 𝓘(ℝ, E)) (q : M) (c : ℝ)
    (D : Model (R.val q) (fun x y ↦ g.inner q x y))
    (hc : c ≠ 0) (hRic : ∀ X Y, ricciValue R q X Y = c * g.inner q X Y) :
    PointwiseSigns g R q c D := by
  let V := TangentSpace 𝓘(ℝ, E) q
  let L := D.isotropy × V
  let : LieRing L := D.lieRing
  let : LieAlgebra ℝ L := D.lieAlgebra
  let B : LinearMap.BilinForm ℝ L := Specs.GeoEleven.SymmetricKilling.killingForm D
  have hcomm (u v : L) : B u v = B v u := LieModule.traceForm_comm ℝ L L u v
  have horth (A : D.isotropy) (X : V) : B (A, 0) (0, X) = 0 :=
    GeoEleven.SymmetricKilling.orthogonal D A X
  have hk (A : D.isotropy) (hA : A ≠ 0) : B (A, 0) (A, 0) < 0 :=
    GeoEleven.SymmetricKilling.negative g R q D A hA
  have hp (X Y : V) : B (0, X) (0, Y) = -2 * (c * g.inner q X Y) := by
    rw [← hRic]
    exact GeoEleven.SymmetricKilling.ricci g R q D X Y
  have hk₀ (A : D.isotropy) : B (A, 0) (A, 0) ≤ 0 := by
    by_cases hA : A = 0
    · subst A
      change B 0 0 ≤ 0
      simp
    · exact (hk A hA).le
  have hsplit (A : D.isotropy) (X : V) :
      (A, X) = (A, (0 : V)) + ((0 : D.isotropy), X) := by simp
  have hdiag (A : D.isotropy) (X : V) :
      B (A, X) (A, X) = B (A, 0) (A, 0) + B (0, X) (0, X) := by
    rw [hsplit A X]
    simp only [map_add, LinearMap.add_apply, horth, zero_add]
    rw [hcomm (0, X) (A, 0), horth, add_zero]
  -- Pair against each summand to detect both components of a radical vector.
  have hnd : B.Nondegenerate := by
    refine (LieModule.traceForm_isSymm ℝ L L).isRefl.nondegenerate_iff_separatingLeft.mpr ?_
    rintro ⟨A, X⟩ h
    have hA := h (A, 0)
    have hX := h (0, X)
    rw [hsplit A X, map_add, LinearMap.add_apply, hcomm (0, X) (A, 0),
      horth, add_zero] at hA
    rw [hsplit A X, map_add, LinearMap.add_apply, horth, zero_add, hp] at hX
    have hA₀ : A = 0 := by
      by_contra hn
      exact (hk A hn).ne hA
    have hX₀ : X = 0 := by
      by_contra hn
      have hne := mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0)
        (mul_ne_zero hc (g.pos q X hn).ne')
      exact hne hX
    exact Prod.ext hA₀ hX₀
  have hss : LieAlgebra.radical ℝ L = ⊥ :=
    (D02.SemisimpleAlgebra.semisimple_iff_killingForm_nondegenerate ℝ L).mpr hnd
  have hbr (X Y : V) :
      D.bracket (0, X) (0, Y) = ((D.bracket (0, X) (0, Y)).1, 0) := by
    apply Prod.ext
    · rfl
    · simp [D.bracket_second]
  have hformula (X Y : V) : curvatureFormValue g R q X Y Y X =
      -B (D.bracket (0, X) (0, Y)) (D.bracket (0, X) (0, Y)) / (2 * c) := by
    let A := (D.bracket (0, X) (0, Y)).1
    have hA : A.val = -R.val q X Y := by
      dsimp only [A]
      rw [D.bracket_first]
      simp
    have hY : D.bracket (0, Y) (D.bracket (0, X) (0, Y)) = (0, R.val q X Y Y) := by
      rw [hbr X Y]
      change D.bracket (0, Y) (A, 0) = _
      apply Prod.ext
      · apply Subtype.ext
        rw [D.bracket_first]
        simp
      · rw [D.bracket_second, hA]
        simp
    -- Invariance replaces the second copy of the bracket by the tangent curvature.
    have h := LieModule.traceForm_apply_lie_apply ℝ L L (0, X) (0, Y)
      (D.bracket (0, X) (0, Y))
    change B (D.bracket (0, X) (0, Y)) (D.bracket (0, X) (0, Y)) =
      B (0, X) (D.bracket (0, Y) (D.bracket (0, X) (0, Y))) at h
    rw [hY, hp, g.symm q X _] at h
    apply (eq_div_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hc)).mpr
    rw [h]
    unfold curvatureFormValue
    ring
  have hnum (X Y : V) :
      0 ≤ -B (D.bracket (0, X) (0, Y)) (D.bracket (0, X) (0, Y)) := by
    rw [hbr X Y]
    exact neg_nonneg.mpr (hk₀ _)
  refine ⟨hss, hformula, ?_, ?_⟩
  · intro hcpos
    have hneg (X : V) (hX : X ≠ 0) : B (0, X) (0, X) < 0 := by
      rw [hp]
      exact mul_neg_of_neg_of_pos (by norm_num) (mul_pos hcpos (g.pos q X hX))
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨A, X⟩ hn
      rw [hdiag]
      by_cases hX : X = 0
      · subst X
        have hA : A ≠ 0 := fun h ↦ hn (Prod.ext h rfl)
        change B (A, 0) (A, 0) + B 0 0 < 0
        simpa using hk A hA
      · exact add_neg_of_nonpos_of_neg (hk₀ A) (hneg X hX)
    · intro X hX
      rw [hRic]
      exact mul_pos hcpos (g.pos q X hX)
    · intro X Y hXY
      unfold sectionalCurvatureValue
      rw [hformula]
      exact div_nonneg (div_nonneg (hnum X Y) (mul_nonneg (by norm_num) hcpos.le))
        (gram_nonneg g q X Y)
  · intro hcneg
    have hpos (X : V) (hX : X ≠ 0) : 0 < B (0, X) (0, X) := by
      rw [hp]
      exact mul_pos_of_neg_of_neg (by norm_num) (mul_neg_of_neg_of_pos hcneg (g.pos q X hX))
    refine ⟨hk, hpos, ?_, ?_, ?_⟩
    · refine ⟨⟨hss, D.involution, ?_, ?_⟩, rfl⟩
      · intro u
        change (u.1, - -u.2) = u
        simp
      · rintro ⟨A, X⟩ hn
        change 0 < -B (A, X) (A, -X)
        have hs : (A, -X) = (A, (0 : V)) - ((0 : D.isotropy), X) := by simp
        rw [hsplit A X, hs, map_add, LinearMap.add_apply, map_sub, map_sub,
          horth, hcomm (0, X) (A, 0), horth, sub_zero, zero_sub, ← sub_eq_add_neg]
        by_cases hX : X = 0
        · subst X
          have hA : A ≠ 0 := fun h ↦ hn (Prod.ext h rfl)
          change 0 < -(B (A, 0) (A, 0) - B 0 0)
          simpa using neg_pos.mpr (hk A hA)
        · exact neg_pos.mpr (sub_neg.mpr ((hk₀ A).trans_lt (hpos X hX)))
    · intro X hX
      rw [hRic]
      exact mul_neg_of_neg_of_pos hcneg (g.pos q X hX)
    · intro X Y hXY
      unfold sectionalCurvatureValue
      rw [hformula]
      exact div_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonneg_of_nonpos (hnum X Y) (mul_nonpos_of_nonneg_of_nonpos
          (by norm_num) hcneg.le)) (gram_nonneg g q X Y)

theorem classification : classificationType := by
  intro E M _ _ _ _ _ _ _ _ _ g C R hC hrep hpar hnonflat p hp
  obtain ⟨c, hc, hRic⟩ := IrreducibleRicci.scalar g C R hC hrep hpar hnonflat p hp
  refine ⟨c, hc, hRic, fun q ↦ ?_⟩
  obtain ⟨D⟩ := EffectiveSymmetricAlgebra.construction g C R hC hrep hpar q
  exact ⟨D, pointwiseSigns g R q c D hc (hRic q)⟩

end GeoEleven.D01.SymmetricTypeSigns
