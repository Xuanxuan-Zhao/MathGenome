import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CartanAlgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.RestrictedRootDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedRoots
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Algebra.Module.Torsion.Free

/-! The restricted weight spaces of a real Cartan decomposition. -/

namespace GeoEleven.D01.RestrictedRoots

open CartanData CartanAlgebra RestrictedRootDefs
open Specs.GeoEleven.D01.RestrictedRoots
open Specs.GeoEleven.D01.CartanData (normedAddCommGroup innerProductSpace)
open scoped Function

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L]

theorem exists_maximal_abelian : ExistsMaximalAbelian.{u} := by
  intro L _ _ _ d
  let candidates : Set (Submodule ℝ L) :=
    {a | a ≤ p L d ∧ isAbelianSubspace L a}
  have hbot : (⊥ : Submodule ℝ L) ∈ candidates := by
    refine ⟨bot_le, ?_⟩
    intro x hx y _
    have hx0 : x = 0 := (Submodule.mem_bot (R := ℝ)).mp hx
    rw [hx0, zero_lie]
  let a := Function.argmaxOn id candidates ⟨⊥, hbot⟩
  have ha : a ∈ candidates := Function.argmaxOn_mem _ _ _
  refine ⟨a, ha.1, ha.2, ?_⟩
  intro b hb hbComm hab
  by_contra hba
  exact Function.not_argmaxOn_lt id candidates (a := b) ⟨hb, hbComm⟩
    (lt_of_le_not_ge hab hba)

private theorem cartanForm_ad_symmetric [FiniteDimensional ℝ L] (d : Data L)
    {H : L} (hH : H ∈ p L d) (x y : L) :
    cartanForm L d.theta ⁅H, x⁆ y = cartanForm L d.theta x ⁅H, y⁆ := by
  have h : LieAlgebra.ad ℝ L H = adjoint L d (LieAlgebra.ad ℝ L H) := by
    have had := ad_adjoint d H
    rw [(mem_p_iff d).mp hH, map_neg, neg_neg] at had
    exact had.symm
  exact (CartanData.adjoint_iff L d _ _).mp h x y

private theorem weight_exists_linear {a : Submodule ℝ L} (χ : a → ℝ)
    (hne : (⨅ H : a, Module.End.eigenspace (LieAlgebra.ad ℝ L (H : L)) (χ H)) ≠ ⊥) :
    ∃ ψ : a →ₗ[ℝ] ℝ, ⇑ψ = χ := by
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have heq (H : a) : ⁅(H : L), z⁆ = χ H • z :=
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hz H)
  have hinj := smul_left_injective (R := ℝ) hz0
  refine ⟨{ toFun := χ, map_add' := ?_, map_smul' := ?_ }, rfl⟩
  · intro H J
    apply hinj
    change χ (H + J) • z = (χ H + χ J) • z
    rw [add_smul, ← heq H, ← heq J, ← heq (H + J), Submodule.coe_add, add_lie]
  · intro r H
    change χ (r • H) = r * χ H
    apply hinj
    change χ (r • H) • z = (r * χ H) • z
    rw [← smul_smul, ← heq H, ← heq (r • H), Submodule.coe_smul, smul_lie]

theorem rootSpace_directSum : RootSpaceDirectSum.{u} := by
  classical
  intro L _ _ _ d a ha
  let := normedAddCommGroup d
  let := innerProductSpace d
  let T : a → Module.End ℝ L := fun H => LieAlgebra.ad ℝ L (H : L)
  have hSymm (H : a) : (T H).IsSymmetric := cartanForm_ad_symmetric d (ha.1 H.2)
  have hComm : Pairwise (Commute on T) := by
    intro H J _
    change T H * T J = T J * T H
    ext z
    change ⁅(H : L), ⁅(J : L), z⁆⁆ = ⁅(J : L), ⁅(H : L), z⁆⁆
    rw [leibniz_lie, ha.2.1 H H.2 J J.2, zero_lie, zero_add]
  let joint (χ : a → ℝ) := ⨅ H, Module.End.eigenspace (T H) (χ H)
  have hJoint : DirectSum.IsInternal joint :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hSymm hComm
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact hJoint.submodule_iSupIndep.comp (f := fun χ : a →ₗ[ℝ] ℝ => ⇑χ)
      DFunLike.coe_injective
  · rw [← hJoint.submodule_iSup_eq_top]
    apply le_antisymm
    · exact iSup_le fun χ => le_iSup joint (⇑χ)
    · apply iSup_le
      intro χ
      by_cases hχ : joint χ = ⊥
      · rw [hχ]
        exact bot_le
      · obtain ⟨ψ, rfl⟩ := weight_exists_linear χ hχ
        exact le_iSup (rootSpace L a) ψ

theorem finite_restrictedRoots : FiniteRestrictedRoots.{u} := by
  classical
  intro L _ _ _ d a ha
  have hi := rootSpace_directSum L d a ha
  exact (Submodule.finite_ne_bot_of_iSupIndep hi.submodule_iSupIndep).subset
    fun _ hχ => hχ.2

theorem rootSpace_orthogonal : RootSpaceOrthogonal.{u} := by
  intro L _ _ _ d a ha χ ψ hχψ x hx y hy
  obtain ⟨H, hH⟩ := Function.ne_iff.mp (fun h => hχψ (DFunLike.coe_injective h))
  have h := cartanForm_ad_symmetric d (ha.1 H.2) x y
  rw [mem_rootSpace.mp hx H, mem_rootSpace.mp hy H, map_smul, LinearMap.smul_apply,
    map_smul, smul_eq_mul, smul_eq_mul] at h
  change cartanForm L d.theta x y = 0
  exact (mul_eq_zero.mp (show (χ H - ψ H) * cartanForm L d.theta x y = 0 by
    rw [sub_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hH)

private theorem theta_mem_rootSpace (d : Data L) {a : Submodule ℝ L}
    (ha : a ≤ p L d) {χ : a →ₗ[ℝ] ℝ} {z : L} (hz : z ∈ rootSpace L a χ) :
    d.theta z ∈ rootSpace L a (-χ) := by
  apply mem_rootSpace.mpr
  intro H
  have h := congrArg d.theta (mem_rootSpace.mp hz H)
  rw [d.theta.map_lie, (mem_p_iff d).mp (ha H.2), neg_lie, map_smul] at h
  simpa only [LinearMap.neg_apply, neg_smul, neg_neg] using congrArg Neg.neg h

theorem theta_rootSpace : ThetaRootSpace.{u} := by
  intro L _ _ _ d a ha χ
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact theta_mem_rootSpace d ha.1 hz
  · intro z hz
    refine ⟨d.theta z, ?_, d.involutive z⟩
    change d.theta z ∈ rootSpace L a χ
    simpa only [neg_neg] using theta_mem_rootSpace d ha.1 hz

theorem bracket_rootSpace : BracketRootSpace.{u} := by
  intro L _ _ _ d a ha χ ψ x y hx hy
  apply mem_rootSpace.mpr
  intro H
  rw [leibniz_lie, mem_rootSpace.mp hx H, mem_rootSpace.mp hy H, smul_lie, lie_smul,
    LinearMap.add_apply, add_smul]

private theorem mem_zero_rootSpace {a : Submodule ℝ L} {z : L} :
    z ∈ rootSpace L a 0 ↔ ∀ H : a, ⁅(H : L), z⁆ = 0 := by
  simp only [mem_rootSpace, LinearMap.zero_apply, zero_smul]

private theorem zero_rootSpace_inf_p (d : Data L) {a : Submodule ℝ L}
    (ha : isMaximalAbelian L d a) : rootSpace L a 0 ⊓ p L d = a := by
  apply le_antisymm
  · rintro z ⟨hz, hp⟩
    let b := a ⊔ ℝ ∙ z
    have hab : a ≤ b := le_sup_left
    have hspan : ℝ ∙ z ≤ p L d := (Submodule.span_singleton_le_iff_mem _ _).mpr hp
    have hb : b ≤ p L d := sup_le ha.1 hspan
    have hzComm (x : L) (hx : x ∈ a) : ⁅x, z⁆ = 0 := mem_zero_rootSpace.mp hz ⟨x, hx⟩
    have hzComm' (x : L) (hx : x ∈ a) : ⁅z, x⁆ = 0 := by
      rw [← lie_skew, hzComm x hx, neg_zero]
    have hbComm : isAbelianSubspace L b := by
      intro x hx y hy
      obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
      simp only [add_lie, lie_add, smul_lie, lie_smul, ha.2.1 x₀ hx₀ y₀ hy₀,
        hzComm x₀ hx₀, hzComm' y₀ hy₀, lie_self, smul_zero, add_zero]
    exact ha.2.2 b hb hbComm hab ((le_sup_right : ℝ ∙ z ≤ b) (Submodule.mem_span_singleton_self z))
  · intro z hz
    exact ⟨mem_zero_rootSpace.mpr fun H => ha.2.1 H H.2 z hz, ha.1 hz⟩

theorem zero_rootSpace : ZeroRootSpace.{u} := by
  intro L _ _ _ d a ha
  have hNeg := zero_rootSpace_inf_p d ha
  have hCompl := eigenspaces_complementary d
  refine ⟨hNeg, ?_, ?_⟩
  · exact (hCompl.disjoint.symm.mono_left ha.1).mono_right inf_le_left
  · apply le_antisymm
    · have hle : a ≤ rootSpace L a 0 := by
        conv_lhs => rw [← hNeg]
        exact inf_le_left
      exact sup_le hle inf_le_right
    · intro z hz
      have hθz : d.theta z ∈ rootSpace L a 0 := by
        simpa only [neg_zero] using theta_mem_rootSpace d ha.1 hz
      let zPlus := (1 / 2 : ℝ) • (z + d.theta z)
      let zMinus := (1 / 2 : ℝ) • (z - d.theta z)
      have hPlus : zPlus ∈ k L d := by
        apply (mem_k_iff d).mpr
        dsimp [zPlus]
        rw [map_smul, map_add, d.involutive z, add_comm (d.theta z)]
      have hMinus : zMinus ∈ p L d := by
        apply (mem_p_iff d).mpr
        dsimp [zMinus]
        rw [map_smul, map_sub, d.involutive z, ← smul_neg, neg_sub]
      have hMinusA : zMinus ∈ a :=
        hNeg ▸ ⟨(rootSpace L a 0).smul_mem _ ((rootSpace L a 0).sub_mem hz hθz), hMinus⟩
      refine Submodule.mem_sup.mpr ⟨zMinus, hMinusA, zPlus,
        ⟨hPlus, (rootSpace L a 0).smul_mem _ ((rootSpace L a 0).add_mem hz hθz)⟩, ?_⟩
      dsimp [zPlus, zMinus]
      rw [← smul_add, show (z - d.theta z) + (z + d.theta z) = (2 : ℝ) • z by
        rw [two_smul]; abel, smul_smul]
      norm_num

end GeoEleven.D01.RestrictedRoots
