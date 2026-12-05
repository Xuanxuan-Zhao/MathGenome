import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ExteriorAlgebra

/-! The determinant-normalized exterior algebra of covectors. -/

set_option autoImplicit false

noncomputable section

namespace Geo06.ExteriorAlgebra

open Module Set

universe u

/-- Evaluate a covariant exterior form on an ordered tuple of vectors. -/
def evaluate (V : Type u) [AddCommGroup V] [Module ℝ V] (k : ℕ) :
    Fiber V k →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin k) :=
  Specs.Geo06.ExteriorAlgebra.evaluateValue V k

/-- Multiply the two homogeneous elements in the exterior algebra. -/
abbrev wedge {V : Type u} [AddCommGroup V] [Module ℝ V] {k l : ℕ} :
    Fiber V k →ₗ[ℝ] Fiber V l →ₗ[ℝ] Fiber V (k + l) :=
  exteriorPower.wedge ℝ (Module.Dual ℝ V) k l

/-- The basis given by the ordered exterior products of the covector basis. -/
def increasingBasis {V : Type u} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (b : Basis (Fin n) ℝ (Module.Dual ℝ V)) (k : ℕ) :
    Basis (Index n k) ℝ (Fiber V k) :=
  b.exteriorPower k

/-- Identify degree zero with the scalars, with the empty product sent to one. -/
def degreeZero (V : Type u) [AddCommGroup V] [Module ℝ V] :
    Fiber V 0 ≃ₗ[ℝ] ℝ :=
  exteriorPower.zeroEquiv ℝ (Module.Dual ℝ V)

theorem alternating_interpretation (V : Type u) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (k : ℕ) :
    Function.Bijective (evaluate V k) := by
  exact exteriorPower.alternatingMapLinearEquiv.symm.bijective.comp
    (exteriorPower.bijective_pairingDual ℝ V k)

theorem determinant_normalization (V : Type u) [AddCommGroup V] [Module ℝ V]
    (k : ℕ) (α : Fin k → Module.Dual ℝ V) (v : Fin k → V) :
    evaluate V k (exteriorPower.ιMulti ℝ k α) v =
      (Matrix.of (fun i j => α i (v j))).det := by
  change exteriorPower.pairingDual ℝ V k (exteriorPower.ιMulti ℝ k α)
    (exteriorPower.ιMulti ℝ k v) = _
  rw [exteriorPower.pairingDual_ιMulti_ιMulti, ← Matrix.det_transpose]
  rfl

theorem increasingBasis_apply {V : Type u} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (b : Basis (Fin n) ℝ (Module.Dual ℝ V)) (k : ℕ) (I : Index n k) :
    increasingBasis b k I =
      exteriorPower.ιMulti ℝ k (fun j => b (Set.powersetCard.ofFinEmbEquiv.symm I j)) :=
  exteriorPower.basis_apply ℝ k b I

theorem wedge_decomposable (V : Type u) [AddCommGroup V] [Module ℝ V] (k l : ℕ)
    (α : Fin k → Module.Dual ℝ V) (β : Fin l → Module.Dual ℝ V) :
    wedge (exteriorPower.ιMulti ℝ k α) (exteriorPower.ιMulti ℝ l β) =
      exteriorPower.ιMulti ℝ (k + l) (Fin.append α β) :=
  Subtype.ext (ExteriorAlgebra.ιMulti_mul_ιMulti α β)

private theorem coe_cast_fiber {V : Type u} [AddCommGroup V] [Module ℝ V]
    {i j : ℕ} (h : i = j) (α : Fiber V i) :
    ((cast (congrArg (Fiber V) h) α : Fiber V j) : ExteriorAlgebra ℝ (Module.Dual ℝ V)) =
      α := by
  subst j
  rfl

theorem wedge_assoc {V : Type u} [AddCommGroup V] [Module ℝ V] {k l m : ℕ}
    (α : Fiber V k) (β : Fiber V l) (γ : Fiber V m) :
    wedge (wedge α β) γ =
      cast (congrArg (Fiber V) (Nat.add_assoc k l m).symm) (wedge α (wedge β γ)) := by
  apply Subtype.ext
  rw [coe_cast_fiber (Nat.add_assoc k l m).symm]
  exact mul_assoc α.val β.val γ.val

theorem wedge_comm {V : Type u} [AddCommGroup V] [Module ℝ V] {k l : ℕ}
    (α : Fiber V k) (β : Fiber V l) :
    wedge α β =
      (-1 : ℝ) ^ (k * l) • cast (congrArg (Fiber V) (Nat.add_comm l k)) (wedge β α) := by
  apply Subtype.ext
  rw [Submodule.coe_smul, coe_cast_fiber (Nat.add_comm l k)]
  change α.val * β.val = (-1 : ℝ) ^ (k * l) • (β.val * α.val)
  have mem_span {d : ℕ} (x : Fiber V d) :
      x ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ d)) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  -- Each factor is a linear combination of wedges of one-forms.
  refine Submodule.span_induction₂
    (p := fun a b _ _ => a.val * b.val = (-1 : ℝ) ^ (k * l) • (b.val * a.val))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (mem_span α) (mem_span β)
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    simpa only [exteriorPower.ιMulti_apply_coe, Nat.mul_comm k l, Units.smul_def,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← Int.cast_smul_eq_zsmul ℝ,
      Int.cast_pow, Int.cast_neg, Int.cast_one] using
      (ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm (R := ℝ) a b)
  · intros
    simp
  · intros
    simp
  · intro a a' b _ _ _ hab ha'b
    simp only [Submodule.coe_add, add_mul, mul_add, smul_add, hab, ha'b]
  · intro a b b' _ _ _ hab hab'
    simp only [Submodule.coe_add, mul_add, add_mul, smul_add, hab, hab']
  · intro r a b _ _ hab
    rw [Submodule.coe_smul, smul_mul_assoc, mul_smul_comm, hab, smul_comm r]
  · intro r a b _ _ hab
    rw [Submodule.coe_smul, mul_smul_comm, smul_mul_assoc, hab, smul_comm r]

theorem degreeZero_evaluation (V : Type u) [AddCommGroup V] [Module ℝ V]
    (α : Fiber V 0) (v : Fin 0 → V) :
    evaluate V 0 α v = degreeZero V α := by
  let emptyCovectors : Fin 0 → Module.Dual ℝ V := fun i => Fin.elim0 i
  let unitForm := exteriorPower.ιMulti ℝ 0 emptyCovectors
  have hunit : degreeZero V unitForm = 1 :=
    exteriorPower.zeroEquiv_ιMulti emptyCovectors
  have hα : degreeZero V α • unitForm = α := by
    apply (degreeZero V).injective
    rw [map_smul, hunit, smul_eq_mul, mul_one]
  calc
    evaluate V 0 α v = evaluate V 0 (degreeZero V α • unitForm) v :=
      congrArg (fun x => evaluate V 0 x v) hα.symm
    _ = degreeZero V α := by
      rw [map_smul, smul_apply, determinant_normalization V 0 emptyCovectors v,
        Matrix.det_isEmpty, smul_eq_mul, mul_one]

theorem above_dimension (V : Type u) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (k : ℕ) (h : Module.finrank ℝ V < k) (α : Fiber V k) :
    α = 0 := by
  have dimension : Module.finrank ℝ (Fiber V k) = 0 := by
    change Module.finrank ℝ (⋀[ℝ]^k (Module.Dual ℝ V)) = 0
    rw [exteriorPower.finrank_eq, Subspace.dual_finrank_eq, Nat.choose_eq_zero_of_lt h]
  exact (finrank_zero_iff_forall_zero.mp dimension) α

end Geo06.ExteriorAlgebra
