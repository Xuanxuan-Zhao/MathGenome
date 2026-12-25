import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_01_Multipliers
import Mathlib.RingTheory.Noetherian.Basic

namespace JointGeometry.Multipliers

abbrev multipliers := @MultiplierSpecs.multipliers
abbrev colonFractions := @MultiplierSpecs.colonFractions

variable {A K : Type*} [CommRing A] [IsDomain A]
  [Field K] [Algebra A K] [IsFractionRing A K]

omit [IsDomain A] [IsFractionRing A K] in
/-- A field element belongs to the multiplier algebra exactly when it preserves the ideal. -/
theorem mem_multipliers_iff {J : Ideal A} {x : K} :
    x ∈ multipliers K J ↔
      ∀ b ∈ J, ∃ c ∈ J, algebraMap A K c = x * algebraMap A K b :=
  Iff.rfl

omit [IsDomain A] in
private theorem map_ne_zero {a : A} (ha : a ≠ 0) : algebraMap A K a ≠ 0 := by
  intro h
  apply ha
  apply IsFractionRing.injective A K
  simpa only [map_zero] using h

private noncomputable def act {J : Ideal A} (x : multipliers K J) (b : J) : J :=
  let h := (mem_multipliers_iff.mp x.property) (b : A) b.property
  ⟨h.choose, h.choose_spec.1⟩

omit [IsDomain A] [IsFractionRing A K] in
private theorem act_spec {J : Ideal A} (x : multipliers K J) (b : J) :
    algebraMap A K (act x b : A) = (x : K) * algebraMap A K (b : A) :=
  ((mem_multipliers_iff.mp x.property) (b : A) b.property).choose_spec.2

private noncomputable def actionHom (J : Ideal A) : multipliers K J →ₐ[A] Module.End A J :=
  AlgHom.ofLinearMap
    { toFun := fun x =>
        { toFun := act x
          map_add' := fun b c => by
            apply Subtype.ext
            apply IsFractionRing.injective A K
            change algebraMap A K (act x (b + c) : A) =
              algebraMap A K ((act x b : A) + (act x c : A))
            simp only [act_spec, Submodule.coe_add, map_add, mul_add]
          map_smul' := fun r b => by
            apply Subtype.ext
            apply IsFractionRing.injective A K
            change algebraMap A K (act x (r • b) : A) =
              algebraMap A K (r * (act x b : A))
            rw [act_spec, Submodule.coe_smul, smul_eq_mul, map_mul, map_mul, act_spec]
            exact mul_left_comm _ _ _ }
      map_add' := fun x y => by
        ext b
        apply IsFractionRing.injective A K
        change algebraMap A K (act (x + y) b : A) =
          algebraMap A K ((act x b : A) + (act y b : A))
        simp only [act_spec, map_add, Subalgebra.coe_add, add_mul]
      map_smul' := fun r x => by
        ext b
        apply IsFractionRing.injective A K
        change algebraMap A K (act (r • x) b : A) =
          algebraMap A K (r * (act x b : A))
        rw [act_spec, map_mul, act_spec, Subalgebra.coe_smul, Algebra.smul_def, mul_assoc] }
    (by
      ext b
      apply IsFractionRing.injective A K
      change algebraMap A K (act 1 b : A) = algebraMap A K (b : A)
      rw [act_spec, Subalgebra.coe_one, one_mul])
    (by
      intro x y
      ext b
      apply IsFractionRing.injective A K
      change algebraMap A K (act (x * y) b : A) = algebraMap A K (act x (act y b) : A)
      rw [act_spec, act_spec, act_spec, Subalgebra.coe_mul, mul_assoc])

omit [IsDomain A] [IsFractionRing A K] in
private theorem cross_mul {J : Ideal A} (f : Module.End A J) (a b : J) :
    (a : A) * (f b : A) = (b : A) * (f a : A) := by
  have h : (a : A) • b = (b : A) • a := Subtype.ext (mul_comm _ _)
  calc
    (a : A) * (f b : A) = (f ((a : A) • b) : A) :=
      (congrArg Subtype.val (f.map_smul (a : A) b)).symm
    _ = (f ((b : A) • a) : A) := by rw [h]
    _ = (b : A) * (f a : A) := congrArg Subtype.val (f.map_smul (b : A) a)

omit [IsDomain A] in
private theorem end_ratio_mul {J : Ideal A} (f : Module.End A J) (a : J)
    (ha : (a : A) ≠ 0) (b : J) :
    (algebraMap A K (f a : A) / algebraMap A K (a : A)) * algebraMap A K (b : A) =
      algebraMap A K (f b : A) := by
  rw [div_mul_eq_mul_div, div_eq_iff (map_ne_zero (K := K) ha)]
  simpa only [map_mul, mul_comm] using congrArg (algebraMap A K) (cross_mul f a b).symm

omit [IsDomain A] in
private theorem actionHom_bijective {J : Ideal A} (a : J) (ha : (a : A) ≠ 0) :
    Function.Bijective (actionHom (K := K) J) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply mul_right_cancel₀ (map_ne_zero (K := K) ha)
    have h' : act x a = act y a := congrArg (fun f : Module.End A J => f a) h
    simpa only [act_spec] using congrArg (fun b : J => algebraMap A K (b : A)) h'
  · intro f
    let x : multipliers K J :=
      ⟨_, mem_multipliers_iff.mpr fun b hb =>
        ⟨(f ⟨b, hb⟩ : A), (f ⟨b, hb⟩).property, (end_ratio_mul f a ha ⟨b, hb⟩).symm⟩⟩
    refine ⟨x, ?_⟩
    ext b
    apply IsFractionRing.injective A K
    change algebraMap A K (act x b : A) = algebraMap A K (f b : A)
    rw [act_spec]
    exact end_ratio_mul f a ha b

section

omit [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- Endomorphisms act on the ideal by multiplication by a unique fraction. -/
theorem endEquivMultipliers :
    MultiplierSpecs.EndEquivMultipliersStatement := by
  intro A _ _ K _ _ _ J a ha
  let e := AlgEquiv.ofBijective (actionHom (K := K) J) (actionHom_bijective a ha)
  refine ⟨e.symm, ?_, fun x b => act_spec x b⟩
  intro f
  apply (eq_div_iff (map_ne_zero (K := K) ha)).mpr
  have h : act (e.symm f) a = f a :=
    congrArg (fun g : Module.End A J => g a) (e.apply_symm_apply f)
  simpa only [act_spec] using congrArg (fun b : J => algebraMap A K (b : A)) h

/-- The multiplier fractions have numerators exactly in the colon ideal. -/
theorem multipliersEqColonFractions :
    MultiplierSpecs.MultipliersEqColonFractionsStatement := by
  intro A _ _ K _ _ _ J a ha
  have haK := map_ne_zero (K := K) ha
  ext x
  constructor
  · intro hx
    obtain ⟨c, _, hc⟩ := (mem_multipliers_iff.mp hx) (a : A) a.property
    refine ⟨c, Submodule.mem_colon.mpr ?_, (eq_div_iff haK).mpr hc.symm⟩
    intro b hb
    obtain ⟨d, hd, hxd⟩ := (mem_multipliers_iff.mp hx) b hb
    change c * b ∈ Ideal.span {(a : A)} * J
    refine Ideal.mem_span_singleton_mul.mpr ⟨d, hd, ?_⟩
    apply IsFractionRing.injective A K
    rw [map_mul, map_mul, hc, hxd]
    simp only [mul_left_comm, mul_comm]
  · rintro ⟨c, hc, rfl⟩
    apply mem_multipliers_iff.mpr
    intro b hb
    have h : c * b ∈ Ideal.span {(a : A)} * J := Submodule.mem_colon.mp hc b hb
    obtain ⟨d, hd, hdb⟩ := Ideal.mem_span_singleton_mul.mp h
    refine ⟨d, hd, ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff haK, mul_comm (algebraMap A K d)]
    simpa only [map_mul] using congrArg (algebraMap A K) hdb

theorem rangeSubsetMultipliers :
    MultiplierSpecs.RangeSubsetMultipliersStatement := by
  intro A _ K _ _ J x hx
  obtain ⟨r, hr⟩ := hx
  rw [← hr]
  exact (multipliers K J).algebraMap_mem r

/-- The finite-module determinant trick makes each multiplier integral over the base. -/
theorem multipliersLeIntegralClosure :
    MultiplierSpecs.MultipliersLeIntegralClosureStatement := by
  intro A _ _ K _ _ _ _ J a ha x hx
  obtain ⟨e, _, _⟩ := endEquivMultipliers (A := A) K J a ha
  let y : multipliers K J := ⟨x, hx⟩
  have h : IsIntegral A (e.symm y) := Algebra.IsIntegral.isIntegral _
  have h' := (h.map e.toAlgHom).map (multipliers K J).val
  change IsIntegral A (e (e.symm y) : K) at h'
  rwa [e.apply_symm_apply] at h'

end

end JointGeometry.Multipliers
