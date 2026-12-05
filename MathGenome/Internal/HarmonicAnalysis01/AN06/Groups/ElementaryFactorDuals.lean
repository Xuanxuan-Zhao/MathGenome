import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.RealDual
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.ElementaryFactorDuals

/-! The positive Fourier pairings for the circle, lattice and finite cyclic groups. -/

open Function Multiplicative Topology

namespace AN06.Groups

/-- Parametrize the characters of the period-one circle by integers. -/
noncomputable def circleCharacter :
    Multiplicative ℤ →* AddCharacterGroup (AddCircle (1 : ℝ)) :=
  Specs.AN06.Groups.circleCharacter

/-- Parametrize the characters of the integer lattice by the period-one circle. -/
noncomputable def latticeCharacter :
    Multiplicative (AddCircle (1 : ℝ)) →* AddCharacterGroup ℤ :=
  Specs.AN06.Groups.latticeCharacter

/-- Parametrize the characters of a positive-order cyclic group by the group itself. -/
noncomputable def cyclicCharacter (N : ℕ) [NeZero N] :
    Multiplicative (ZMod N) →* AddCharacterGroup (ZMod N) :=
  Specs.AN06.Groups.cyclicCharacter N

theorem circleCharacter_apply (n : Multiplicative ℤ)
    (t : Multiplicative (AddCircle (1 : ℝ))) :
    circleCharacter n t = AddCircle.toCircle (n.toAdd • t.toAdd) :=
  rfl

theorem latticeCharacter_apply (t : Multiplicative (AddCircle (1 : ℝ)))
    (n : Multiplicative ℤ) :
    latticeCharacter t n = AddCircle.toCircle (n.toAdd • t.toAdd) :=
  rfl

theorem circleCharacter_apply_coe (n : ℤ) (t : ℝ) :
    circleCharacter (ofAdd n) (ofAdd (t : AddCircle (1 : ℝ))) =
      Circle.exp (2 * Real.pi * (n : ℝ) * t) := by
  change AddCircle.toCircle (n • (t : AddCircle (1 : ℝ))) = _
  rw [← AddCircle.coe_zsmul, AddCircle.toCircle_apply_mk, div_one, zsmul_eq_mul]
  simp only [mul_assoc]

theorem latticeCharacter_apply_coe (t : ℝ) (n : ℤ) :
    latticeCharacter (ofAdd (t : AddCircle (1 : ℝ))) (ofAdd n) =
      Circle.exp (2 * Real.pi * (n : ℝ) * t) :=
  circleCharacter_apply_coe n t

theorem cyclicCharacter_apply_intCast (N : ℕ) [NeZero N] (j k : ℤ) :
    cyclicCharacter N (ofAdd (j : ZMod N)) (ofAdd (k : ZMod N)) =
      Circle.exp (2 * Real.pi * ((j : ℝ) * (k : ℝ) / (N : ℝ))) :=
  AddChar.zmod_intCast N j k

theorem cyclicCharacter_apply_comm (N : ℕ) [NeZero N] (j k : Multiplicative (ZMod N)) :
    cyclicCharacter N j k = cyclicCharacter N k j := by
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective j.toAdd
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective k.toAdd
  change ofAdd (a : ZMod N) = j at ha
  change ofAdd (b : ZMod N) = k at hb
  rw [← ha, ← hb, cyclicCharacter_apply_intCast, cyclicCharacter_apply_intCast,
    mul_comm (a : ℝ) (b : ℝ)]

private def circleQuotient : Multiplicative ℝ →ₜ* Multiplicative (AddCircle (1 : ℝ)) where
  toFun x := ofAdd (x.toAdd : AddCircle (1 : ℝ))
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_quot_mk

private theorem circleCharacter_pullback (n : ℤ) :
    PontryaginDual.map circleQuotient (circleCharacter (ofAdd n)) =
      realCharacter (ofAdd (n : ℝ)) := by
  refine PontryaginDual.ext fun x => ?_
  change circleCharacter (ofAdd n) (ofAdd (x.toAdd : AddCircle (1 : ℝ))) = _
  rw [circleCharacter_apply_coe, realCharacter_apply]
  change Circle.exp (2 * Real.pi * (n : ℝ) * x.toAdd) =
    Circle.exp (2 * Real.pi * x.toAdd * (n : ℝ))
  rw [mul_right_comm]

private theorem bijective_circleCharacter :
    Bijective (circleCharacter : Multiplicative ℤ → AddCharacterGroup (AddCircle (1 : ℝ))) := by
  constructor
  · intro m n h
    have hp := congrArg (PontryaginDual.map circleQuotient) h
    change PontryaginDual.map circleQuotient (circleCharacter (ofAdd m.toAdd)) =
      PontryaginDual.map circleQuotient (circleCharacter (ofAdd n.toAdd)) at hp
    rw [circleCharacter_pullback, circleCharacter_pullback] at hp
    have hcast : (m.toAdd : ℝ) = (n.toAdd : ℝ) :=
      congrArg (fun x : Multiplicative ℝ => x.toAdd) (isHomeomorph_realCharacter.injective hp)
    exact toAdd.injective (Int.cast_injective hcast)
  · intro χ
    -- The pullback along the quotient has a real frequency and is trivial at the period.
    obtain ⟨u, hu⟩ := isHomeomorph_realCharacter.surjective (PontryaginDual.map circleQuotient χ)
    have hperiod : Circle.exp (2 * Real.pi * 1 * u.toAdd) = 1 := by
      have h := DFunLike.congr_fun hu (ofAdd (1 : ℝ))
      change Circle.exp (2 * Real.pi * 1 * u.toAdd) =
        χ (ofAdd ((1 : ℝ) : AddCircle (1 : ℝ))) at h
      rw [AddCircle.coe_period, ofAdd_zero] at h
      exact h.trans (map_one χ)
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hperiod
    have hu_int : u.toAdd = (n : ℝ) := by
      apply mul_left_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
      simpa only [mul_one, mul_comm (n : ℝ) (2 * Real.pi)] using hn
    refine ⟨ofAdd n, PontryaginDual.ext fun t => ?_⟩
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective t.toAdd
    have hx' : circleQuotient (ofAdd x) = t := hx
    rw [← hx']
    change PontryaginDual.map circleQuotient (circleCharacter (ofAdd n)) (ofAdd x) =
      PontryaginDual.map circleQuotient χ (ofAdd x)
    rw [circleCharacter_pullback, ← hu, ← hu_int]
    rfl

theorem isHomeomorph_circleCharacter :
    IsHomeomorph (circleCharacter : Multiplicative ℤ → AddCharacterGroup (AddCircle (1 : ℝ))) := by
  let : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  exact ⟨continuous_of_discreteTopology, fun _ _ => isOpen_discrete _, bijective_circleCharacter⟩

private theorem latticeCharacter_one (t : Multiplicative (AddCircle (1 : ℝ))) :
    latticeCharacter t (ofAdd (1 : ℤ)) = AddCircle.toCircle t.toAdd := by
  change AddCircle.toCircle ((1 : ℤ) • t.toAdd) = _
  rw [one_zsmul]

private theorem bijective_latticeCharacter :
    Bijective (latticeCharacter : Multiplicative (AddCircle (1 : ℝ)) → AddCharacterGroup ℤ) := by
  constructor
  · intro s t h
    apply toAdd.injective
    apply AddCircle.injective_toCircle one_ne_zero
    simpa only [latticeCharacter_one] using DFunLike.congr_fun h (ofAdd (1 : ℤ))
  · intro χ
    obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle one_ne_zero).surjective (χ (ofAdd (1 : ℤ)))
    rw [AddCircle.homeomorphCircle_apply] at ht
    refine ⟨ofAdd t, PontryaginDual.ext fun n => ?_⟩
    have hn : ofAdd (1 : ℤ) ^ n.toAdd = n := by
      rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one]
      rfl
    rw [← hn, map_zpow, map_zpow, latticeCharacter_one]
    change AddCircle.toCircle t ^ n.toAdd = _
    rw [ht]

theorem isHomeomorph_latticeCharacter :
    IsHomeomorph (latticeCharacter : Multiplicative (AddCircle (1 : ℝ)) → AddCharacterGroup ℤ) := by
  let : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  refine isHomeomorph_iff_continuous_bijective.mpr ⟨?_, bijective_latticeCharacter⟩
  refine ContinuousMonoidHom.continuous_of_continuous_uncurry
    (fun t : Multiplicative (AddCircle (1 : ℝ)) => latticeCharacter t) ?_
  apply continuous_prod_of_discrete_right.mpr
  intro n
  change Continuous (fun t : Multiplicative (AddCircle (1 : ℝ)) =>
    AddCircle.toCircle (n.toAdd • t.toAdd))
  exact AddCircle.continuous_toCircle.comp ((continuous_const_smul n.toAdd).comp continuous_toAdd)

/-- On a discrete group every circle-valued homomorphism is continuous. -/
private noncomputable def discreteAddCharEquiv (A : Type*) [AddMonoid A]
    [TopologicalSpace A] [DiscreteTopology A] : AddChar A Circle ≃ AddCharacterGroup A where
  toFun ψ :=
    { __ := ψ.toMonoidHom
      continuous_toFun := continuous_of_discreteTopology }
  invFun χ := AddChar.toMonoidHomEquiv.symm (χ : Multiplicative A →ₜ* Circle).toMonoidHom
  left_inv ψ := AddChar.toMonoidHomEquiv.symm_apply_apply ψ
  right_inv _ := PontryaginDual.ext fun _ => rfl

private theorem bijective_cyclicCharacter (N : ℕ) [NeZero N] :
    Bijective (cyclicCharacter N : Multiplicative (ZMod N) → AddCharacterGroup (ZMod N)) := by
  have hz : Bijective (AddChar.zmod N) := by
    refine ⟨AddChar.zmod_injective, fun ψ => ?_⟩
    obtain ⟨j, hj⟩ := AddChar.zmodAddEquiv.surjective (AddChar.circleEquivComplex ψ)
    exact ⟨j, AddChar.circleEquivComplex.injective (by
      simpa only [AddChar.zmodAddEquiv_apply] using hj)⟩
  exact (discreteAddCharEquiv (ZMod N)).bijective.comp (hz.comp toAdd.bijective)

theorem isHomeomorph_cyclicCharacter (N : ℕ) [NeZero N] :
    IsHomeomorph (cyclicCharacter N : Multiplicative (ZMod N) → AddCharacterGroup (ZMod N)) :=
  ⟨continuous_of_discreteTopology, fun _ _ => isOpen_discrete _, bijective_cyclicCharacter N⟩

/-- The topological group isomorphism from integer frequencies onto the circle dual. -/
noncomputable def circleDualEquiv :
    Multiplicative ℤ ≃ₜ* AddCharacterGroup (AddCircle (1 : ℝ)) where
  __ := isHomeomorph_circleCharacter.homeomorph circleCharacter
  map_mul' := map_mul circleCharacter

/-- The topological group isomorphism from the period-one circle onto the lattice dual. -/
noncomputable def latticeDualEquiv :
    Multiplicative (AddCircle (1 : ℝ)) ≃ₜ* AddCharacterGroup ℤ where
  __ := isHomeomorph_latticeCharacter.homeomorph latticeCharacter
  map_mul' := map_mul latticeCharacter

/-- The topological group isomorphism onto the dual of a positive-order cyclic group. -/
noncomputable def cyclicDualEquiv (N : ℕ) [NeZero N] :
    Multiplicative (ZMod N) ≃ₜ* AddCharacterGroup (ZMod N) where
  __ := (isHomeomorph_cyclicCharacter N).homeomorph (cyclicCharacter N)
  map_mul' := map_mul (cyclicCharacter N)

@[simp] theorem circleDualEquiv_apply (n : Multiplicative ℤ) :
    circleDualEquiv n = circleCharacter n :=
  rfl

@[simp] theorem latticeDualEquiv_apply (t : Multiplicative (AddCircle (1 : ℝ))) :
    latticeDualEquiv t = latticeCharacter t :=
  rfl

@[simp] theorem cyclicDualEquiv_apply (N : ℕ) [NeZero N] (j : Multiplicative (ZMod N)) :
    cyclicDualEquiv N j = cyclicCharacter N j :=
  rfl

end AN06.Groups
