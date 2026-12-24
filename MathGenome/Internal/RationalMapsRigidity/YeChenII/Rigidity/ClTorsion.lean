import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClTorsion
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClLattice
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section

namespace YeChenII

abbrev flatAffine := ClTorsionSpec.flatAffine

private theorem flatProjection_mul_add (Λ : FullLattice) (n : ℕ) (z b : ℂ) :
    flatProjection Λ ((n : ℂ) * z + b) =
      flatAffine Λ n (flatProjection Λ b) (flatProjection Λ z) := by
  rw [← nsmul_eq_mul, map_add, map_nsmul]
  rfl

theorem flatAffine_lift_derivative : ClTorsionSpec.flatAffine_lift_derivative_type := by
  intro Λ n b
  refine ⟨funext fun z => flatProjection_mul_add Λ n z b, fun z => ?_⟩
  exact (hasDerivAt_const_mul (x := z) (n : ℂ)).add_const b

private theorem flatProjection_onto (Λ : FullLattice) :
    Function.Surjective (flatProjection Λ) :=
  QuotientAddGroup.mk_surjective

theorem flatAffine_holomorphic : ClTorsionSpec.flatAffine_holomorphic_type := by
  intro Λ n β
  obtain ⟨b, rfl⟩ := flatProjection_onto Λ β
  refine ⟨isOpen_univ, fun z _ => ⟨fun w => (n : ℂ) * w + b, ?_, ?_⟩⟩
  · exact (analyticAt_const.mul analyticAt_id).add analyticAt_const
  · exact Filter.Eventually.of_forall fun w => flatProjection_mul_add Λ n w b

theorem flatAffine_surjective : ClTorsionSpec.flatAffine_surjective_type := by
  intro Λ n hn β v
  obtain ⟨z, hz⟩ := flatProjection_onto Λ (v - β)
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨flatProjection Λ (z / (n : ℂ)), ?_⟩
  change n • flatProjection Λ (z / (n : ℂ)) + β = v
  rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn', hz, sub_add_cancel]

theorem flatTorsion_coordinates : ClTorsionSpec.flatTorsion_coordinates_type := by
  intro Λ b hb n hn
  let B := flatBasisEquiv Λ b hb
  let coord : (Fin 2 → ZMod n) →+ UnitAddTorus (Fin 2) :=
    { toFun := fun k i => ZMod.toAddCircle (k i)
      map_zero' := by ext i; exact map_zero ZMod.toAddCircle
      map_add' := by intro k l; ext i; exact map_add ZMod.toAddCircle (k i) (l i) }
  let lift := B.symm.toAddMonoidHom.comp coord
  have hB (k : Fin 2 → ZMod n) (i : Fin 2) :
      B (lift k) i = ZMod.toAddCircle (k i) := by
    change B (B.symm (coord k)) i = _
    rw [B.apply_symm_apply]
    rfl
  have hk (k : Fin 2 → ZMod n) :
      lift k ∈ (nsmulAddMonoidHom (α := FlatTorus Λ) n).ker := by
    change n • lift k = 0
    apply B.injective
    rw [map_nsmul, map_zero]
    funext i
    change n • B (lift k) i = 0
    rw [hB, ← map_nsmul]
    simp
  let f := lift.codRestrict _ hk
  have hinj : Function.Injective f := by
    intro k l h
    have h' : lift k = lift l := congrArg Subtype.val h
    funext i
    apply ZMod.toAddCircle_injective n
    rw [← hB k i, ← hB l i, h']
  have hsurj : Function.Surjective f := by
    intro u
    have hu : n • (u : FlatTorus Λ) = 0 := u.property
    have hcoord (i : Fin 2) : n • B (u : FlatTorus Λ) i = 0 := by
      have h := congrFun (congrArg B hu) i
      rw [map_nsmul, map_zero] at h
      exact h
    have hrep (i : Fin 2) :
        ∃ j : ℕ, ((j / (n : ℝ) : ℝ) : UnitAddCircle) = B (u : FlatTorus Λ) i := by
      obtain ⟨j, _, hj⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos n)).mp (hcoord i)
      exact ⟨j, by simpa only [mul_one] using hj⟩
    choose j hj using hrep
    refine ⟨fun i => (j i : ZMod n), Subtype.ext (B.injective ?_)⟩
    funext i
    change B (lift (fun i => (j i : ZMod n))) i = _
    rw [hB, ZMod.toAddCircle_natCast, hj]
  exact ⟨AddEquiv.ofBijective f ⟨hinj, hsurj⟩, hB⟩

theorem flatTorsion_card : ClTorsionSpec.flatTorsion_card_type := by
  intro Λ n hn
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨b, hb⟩ := exists_flatLatticeBasis Λ
  obtain ⟨e, _⟩ := flatTorsion_coordinates Λ b hb n
  change Nat.card ((nsmulAddMonoidHom (α := FlatTorus Λ) n).ker) = n ^ 2
  rw [← Nat.card_congr e.toEquiv, Nat.card_pi]
  simp [pow_two]

theorem flatAffine_fiber : ClTorsionSpec.flatAffine_fiber_type := by
  intro Λ n β u
  ext v
  change (n • v + β = n • u + β) ↔
    ∃ t : FlatTorus Λ, n • t = 0 ∧ u + t = v
  constructor
  · intro h
    refine ⟨v - u, ?_, by abel⟩
    rw [nsmul_sub, sub_eq_zero.mpr (add_right_cancel h)]
  · rintro ⟨t, ht, rfl⟩
    rw [nsmul_add, ht, add_zero]

theorem flatAffine_fiber_card : ClTorsionSpec.flatAffine_fiber_card_type := by
  intro Λ n hn β v
  obtain ⟨u, rfl⟩ := flatAffine_surjective Λ n hn β v
  rw [flatAffine_fiber]
  have hinj : Function.Injective (fun t : FlatTorus Λ => u + t) :=
    fun _ _ h => add_left_cancel h
  rw [← Nat.card_congr (Equiv.Set.image _ _ hinj)]
  exact flatTorsion_card Λ n hn

theorem flatAffine_neg : ClTorsionSpec.flatAffine_neg_type := by
  intro Λ n β hβ u
  have h : β = -β := eq_neg_of_add_eq_zero_left (by simpa only [two_nsmul] using hβ)
  change n • (-u) + β = -(n • u + β)
  rw [smul_neg, neg_add, ← h]

end YeChenII
