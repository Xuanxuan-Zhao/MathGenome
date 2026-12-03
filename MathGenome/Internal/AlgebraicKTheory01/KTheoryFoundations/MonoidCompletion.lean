import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.MonoidCompletion

namespace KTheoryFoundations

universe u v

/-- The additive group completion of a commutative monoid. -/
abbrev MonoidCompletion (M : Type u) [AddCommMonoid M] : Type u :=
  Algebra.GrothendieckAddGroup M

namespace MonoidCompletion

variable {M : Type u} [AddCommMonoid M]
variable {A : Type v} [AddCommGroup A]

/-- The class of the pair `(a, b)`. -/
def mk (a b : M) : MonoidCompletion M :=
  AddLocalization.mk a ⟨b, AddSubmonoid.mem_top b⟩

/-- The canonical additive homomorphism into the completion. -/
abbrev of : M →+ MonoidCompletion M :=
  Algebra.GrothendieckAddGroup.of

/-- The extension of an additive monoid homomorphism to the completion. -/
noncomputable def lift (h : M →+ A) : MonoidCompletion M →+ A :=
  Algebra.GrothendieckAddGroup.lift h

theorem exists_mk (x : MonoidCompletion M) : ∃ a b : M, x = mk a b := by
  refine AddLocalization.ind (p := fun x => ∃ a b : M, x = mk a b) ?_ x
  rintro ⟨a, ⟨b, hb⟩⟩
  exact ⟨a, b, rfl⟩

/-- Equality of pair classes is precisely equality after adding a common summand. -/
theorem mk_eq_mk_iff {a b c d : M} :
    mk a b = mk c d ↔ ∃ t : M, a + d + t = b + c + t := by
  simp [mk, AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists,
    add_left_comm, add_comm]

@[simp]
theorem mk_zero_zero : mk (0 : M) 0 = 0 :=
  AddLocalization.mk_zero

theorem mk_add_mk (a b c d : M) : mk a b + mk c d = mk (a + c) (b + d) :=
  AddLocalization.mk_add a c _ _

@[simp]
theorem neg_mk (a b : M) : -mk a b = mk b a :=
  Algebra.GrothendieckAddGroup.neg_mk a _

theorem of_eq_mk (a : M) : of a = mk a 0 :=
  rfl

theorem of_eq_of_iff {a b : M} : of a = of b ↔ ∃ t : M, a + t = b + t := by
  simp only [of_eq_mk, mk_eq_mk_iff, zero_add, add_zero]

theorem mk_eq_sub (a b : M) : mk a b = of a - of b := by
  rw [of_eq_mk a, of_eq_mk b, sub_eq_add_neg, neg_mk, mk_add_mk, add_zero, zero_add]

@[simp]
theorem lift_comp_of (h : M →+ A) : (lift h).comp of = h :=
  Algebra.GrothendieckAddGroup.lift.symm_apply_apply h

@[simp]
theorem lift_mk (h : M →+ A) (a b : M) : lift h (mk a b) = h a - h b := by
  rw [mk_eq_sub, map_sub]
  exact congrArg₂ (· - ·) (DFunLike.congr_fun (lift_comp_of h) a)
    (DFunLike.congr_fun (lift_comp_of h) b)

theorem lift_unique (h : M →+ A) (f : MonoidCompletion M →+ A)
    (hf : f.comp of = h) : f = lift h := by
  apply Algebra.GrothendieckAddGroup.lift.symm.injective
  exact hf.trans (lift_comp_of h).symm

theorem of_injective_iff : Function.Injective (of (M := M)) ↔ IsCancelAdd M := by
  constructor
  · intro hinj
    let : IsRightCancelAdd M :=
      ⟨fun t a b hab => hinj (of_eq_of_iff.mpr ⟨t, hab⟩)⟩
    exact { add_left_cancel := fun t a b hab =>
      add_right_cancel (by simpa only [add_comm t] using hab) }
  · intro h
    exact Algebra.GrothendieckAddGroup.of_injective

end MonoidCompletion
end KTheoryFoundations
