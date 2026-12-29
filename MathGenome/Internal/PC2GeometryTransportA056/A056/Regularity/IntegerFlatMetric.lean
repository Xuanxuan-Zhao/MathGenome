import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.IntegerFlatMetric
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PolyhedralOperations

noncomputable section
open TopologicalSpace
open scoped ENNReal
namespace A056.IntegerFlatMetric

variable {N : ℕ} {m : ℤ}

private theorem cast_apply {i j : ℤ} (h : i = j) (g : i+1 = j+1)
    (T : Current (⊤ : Opens (E N)) (j+1)) (α : Test N j) :
    (h ▸ (T.comp (Eq.mp (congrArg (fun r => Test N i →L[ℝ] Test N r) g)
      (formD ⊤ i))) : Current (⊤ : Opens (E N)) j) α = T (formD ⊤ j α) := by
  subst i
  rfl

theorem fill_apply (C : PolyhedralChain N (m+1)) (α : Test N m) :
    fillingBoundary (m := m) C α = C.val (formD ⊤ m α) :=
  cast_apply (add_sub_cancel_right m 1) (sub_add_cancel (m+1) 1) C.val α

theorem flat_le (A B : PolyhedralChain N m) (C : PolyhedralChain N (m+1))
    (h : ∀ α : Test N m, A.val α = B.val α + C.val (formD ⊤ m α)) :
    polyhedralFlat A ≤ polyhedralMass B + polyhedralMass C := by
  refine iInf_le_of_le B (iInf_le_of_le C (iInf_le_of_le ?_ le_rfl))
  apply ContinuousLinearMap.ext
  intro α
  rw [add_apply, fill_apply, h]

theorem mass_zero : polyhedralMass (0 : PolyhedralChain N m) = 0 := by
  simp [polyhedralMass, currentMass, currentMassOn]

theorem flat_le_mass (A : PolyhedralChain N m) : polyhedralFlat A ≤ polyhedralMass A := by
  simpa only [mass_zero, add_zero] using flat_le A A 0 (by intro α; simp)

theorem mass_finite (A : PolyhedralChain N m) : polyhedralMass A < ∞ :=
  (PolyhedralOperations.support A).2.1

theorem finite (A : PolyhedralChain N m) : polyhedralFlat A < ∞ :=
  (flat_le_mass A).trans_lt (mass_finite A)

private theorem unit_le (A : PolyhedralChain N m) (α : Test N m)
    (h : ∀ x, comass (α x) ≤ 1) : ENNReal.ofReal (A.val α) ≤ polyhedralMass A :=
  le_iSup_of_le α (le_iSup_of_le (Set.subset_univ _) (le_iSup_of_le h le_rfl))

theorem mass_add (A B : PolyhedralChain N m) :
    polyhedralMass (A+B) ≤ polyhedralMass A + polyhedralMass B := by
  refine iSup_le fun α => iSup_le fun _ => iSup_le fun h => ?_
  change ENNReal.ofReal (A.val α + B.val α) ≤ _
  exact ENNReal.ofReal_add_le.trans (add_le_add (unit_le A α h) (unit_le B α h))

private theorem mass_neg_le (A : PolyhedralChain N m) : polyhedralMass (-A) ≤ polyhedralMass A := by
  refine iSup_le fun α => iSup_le fun _ => iSup_le fun h => ?_
  change ENNReal.ofReal (-A.val α) ≤ _
  rw [← map_neg]
  apply unit_le
  intro x
  change comass (-α x) ≤ 1
  simpa only [comass_eq_norm, norm_neg] using! h x

private theorem neg_le_flat (A : PolyhedralChain N m) : polyhedralFlat (-A) ≤ polyhedralFlat A := by
  refine le_iInf fun B => le_iInf fun C => le_iInf fun h => ?_
  refine (flat_le (-A) (-B) (-C) ?_).trans (add_le_add (mass_neg_le B) (mass_neg_le C))
  intro α
  change -A.val α = -B.val α + -C.val (formD ⊤ m α)
  rw [h, add_apply, fill_apply, neg_add]

theorem flat_neg (A : PolyhedralChain N m) : polyhedralFlat (-A) = polyhedralFlat A :=
  le_antisymm (neg_le_flat A) (by simpa only [neg_neg] using neg_le_flat (-A))

theorem triangle (A D : PolyhedralChain N m) :
    polyhedralFlat (A+D) ≤ polyhedralFlat A + polyhedralFlat D := by
  unfold polyhedralFlat
  simp only [ENNReal.iInf_add]
  simp only [ENNReal.add_iInf]
  refine le_iInf fun B => le_iInf fun C => le_iInf fun h =>
    le_iInf fun E => le_iInf fun F => le_iInf fun g => ?_
  refine (flat_le (A+D) (B+E) (C+F) ?_).trans ((add_le_add (mass_add B E)
    (mass_add C F)).trans_eq (add_add_add_comm _ _ _ _))
  intro α
  change A.val α + D.val α = (B.val α + E.val α) + (C.val _ + F.val _)
  rw [h, g, add_apply, add_apply, fill_apply,
    fill_apply, add_add_add_comm]

theorem norm_le_sup (α : Test N m) (x : E N) : ‖α x‖ ≤ ⨆ y, comass (α y) := by
  simp only [comass_eq_norm]
  obtain ⟨r, hr⟩ := α.continuous.bounded_above_of_compact_support α.hasCompactSupport
  exact le_ciSup (f := fun y => ‖α y‖) ⟨r, by rintro _ ⟨y,rfl⟩; exact hr y⟩ x

theorem mass_bound (A : PolyhedralChain N m) (α : Test N m) {r : ℝ}
    (h : ∀ x, ‖α x‖ ≤ r) : |A.val α| ≤ (polyhedralMass A).toReal * r := by
  rcases ((norm_nonneg _).trans (h 0)).eq_or_lt with hz|hr
  · subst r
    have he : α = 0 := TestFunction.ext fun x => norm_le_zero_iff.mp (h x)
    simp [he]
  have aux (a : ℝ) (ha : |a| = r⁻¹) : a * A.val α ≤ (polyhedralMass A).toReal := by
    rw [← smul_eq_mul, ← map_smul, ← ENNReal.ofReal_le_iff_le_toReal (mass_finite A).ne]
    apply unit_le
    intro x
    change comass (a • α x) ≤ 1
    rw [comass_eq_norm, norm_smul, Real.norm_eq_abs, ha, inv_mul_le_iff₀ hr, mul_one]
    exact h x
  rw [mul_comm, ← inv_mul_le_iff₀ hr, ← abs_of_pos (inv_pos.mpr hr), ← abs_mul, abs_le]
  exact ⟨neg_le.mp (by rw [← neg_mul]; exact aux _ (by rw [abs_neg,abs_of_pos (inv_pos.mpr hr)])),
    aux _ (abs_of_pos (inv_pos.mpr hr))⟩

theorem testBound_nonneg (α : Test N m) : 0 ≤ testBound α :=
  (norm_nonneg _).trans ((norm_le_sup α 0).trans (le_max_left _ _))

theorem estimate : Spec.estimate := by
  intro N m A α
  have hα (x : E N) : ‖α x‖ ≤ testBound α := (norm_le_sup α x).trans (le_max_left _ _)
  have hd (x : E N) : ‖formD ⊤ m α x‖ ≤ testBound α :=
    (norm_le_sup (formD ⊤ m α) x).trans (le_max_right _ _)
  rcases (testBound_nonneg α).eq_or_lt with hz|hr
  · simpa only [← hz, mul_zero] using mass_bound A α hα
  rw [← div_le_iff₀ hr, ← ENNReal.ofReal_le_iff_le_toReal (finite A).ne]
  refine le_iInf fun B => le_iInf fun C => le_iInf fun h => ?_
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.mpr
    ⟨(mass_finite B).ne,(mass_finite C).ne⟩), div_le_iff₀ hr,
    ENNReal.toReal_add (mass_finite B).ne (mass_finite C).ne, add_mul, h, add_apply, fill_apply]
  exact (abs_add_le _ _).trans (add_le_add (mass_bound B α hα) (mass_bound C _ hd))

theorem flat_zero_iff (A : PolyhedralChain N m) : polyhedralFlat A = 0 ↔ A = 0 := by
  constructor
  · intro h
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro α
    have he := estimate A α
    rw [h, ENNReal.toReal_zero, zero_mul] at he
    exact abs_nonpos_iff.mp he
  · rintro rfl
    exact le_bot_iff.mp ((flat_le_mass _).trans_eq mass_zero)

theorem laws : Spec.laws := fun A =>
  ⟨flat_le_mass A, finite A, flat_neg A, flat_zero_iff A, triangle A⟩

def boundary (N : ℕ) (m : ℤ) : PolyhedralChain N m →+ PolyhedralChain N (m-1) where
  toFun A := ⟨currentBoundary A.val, PolyhedralOperations.boundary A.property⟩
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)
  map_add' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)

private lemma lift_chain {i j : ℤ} (h : i+1 = j) (A : PolyhedralChain N j) :
    ∃ C : PolyhedralChain N (i+1), polyhedralMass C = polyhedralMass A ∧
      ∀ α : Test N i, C.val (formD ⊤ i α) =
        A.val ((Eq.mp (congrArg (fun r => Test N i →L[ℝ] Test N r) h) (formD ⊤ i)) α) := by
  subst j
  exact ⟨A,rfl,fun _ => rfl⟩

theorem boundary_mass (A : PolyhedralChain N m) :
    polyhedralFlat (boundary N m A) ≤ polyhedralMass A := by
  obtain ⟨C,hC,h⟩ := lift_chain (sub_add_cancel m 1) A
  refine (flat_le _ 0 C ?_).trans_eq (by rw [mass_zero,zero_add,hC])
  intro α
  rw [h]
  exact (zero_add _).symm

private lemma square_cast {j : ℤ} (h : j-1 = m) (C : PolyhedralChain N j) :
    currentBoundary (h ▸ currentBoundary C.val : Current (⊤ : Opens (E N)) m) = 0 := by
  subst m
  exact currentBoundary_square _

theorem contraction (A : PolyhedralChain N m) :
    polyhedralFlat (boundary N m A) ≤ polyhedralFlat A := by
  refine le_iInf fun B => le_iInf fun C => le_iInf fun h => ?_
  have e : boundary N m A = boundary N m B := by
    apply Subtype.ext
    change currentBoundary A.val = currentBoundary B.val
    rw [h]
    change currentBoundary B.val + currentBoundary (fillingBoundary C) = _
    rw [show currentBoundary (fillingBoundary C) = 0 from
      square_cast (add_sub_cancel_right m 1) C, add_zero]
  rw [e]
  exact (boundary_mass B).trans le_self_add

def flatNorm (N : ℕ) (m : ℤ) : AddGroupNorm (PolyhedralChain N m) where
  toFun A := (polyhedralFlat A).toReal
  map_zero' := by rw [(flat_zero_iff _).mpr rfl, ENNReal.toReal_zero]
  neg' A := by rw [flat_neg]
  add_le' A B := (ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨(finite A).ne,(finite B).ne⟩) (triangle A B)).trans
      ENNReal.toReal_add_le
  eq_zero_of_map_eq_zero' A h := (flat_zero_iff A).mp
    (((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right (finite A).ne)

scoped instance flatGroup (N : ℕ) (m : ℤ) : NormedAddCommGroup (PolyhedralChain N m) :=
  (flatNorm N m).toNormedAddCommGroup

-- The ambient current subtype already has a topology and a uniformity.
-- Opening this scope selects the flat ones for completion.
scoped instance flatUniformity (N : ℕ) (m : ℤ) : UniformSpace (PolyhedralChain N m) :=
  (flatGroup N m).toMetricSpace.toPseudoMetricSpace.toUniformSpace

scoped instance flatTopology (N : ℕ) (m : ℤ) : TopologicalSpace (PolyhedralChain N m) :=
  (flatUniformity N m).toTopologicalSpace

scoped instance flatUniformAddGroup (N : ℕ) (m : ℤ) : IsUniformAddGroup (PolyhedralChain N m) :=
  inferInstance

theorem distance (A B : PolyhedralChain N m) :
    dist A B = (polyhedralFlat (A-B)).toReal := by
  rw [dist_eq_norm]
  rfl

theorem boundary_lipschitz : LipschitzWith 1 (boundary N m) := by
  apply LipschitzWith.of_dist_le_mul
  intro A B
  rw [distance, distance, ← map_sub, NNReal.coe_one, one_mul]
  exact ENNReal.toReal_mono (finite _).ne (contraction _)

theorem test_lipschitz (α : Test N m) :
    LipschitzWith ⟨testBound α, testBound_nonneg α⟩ (fun A : PolyhedralChain N m => A.val α) := by
  apply LipschitzWith.of_dist_le_mul
  intro A B
  rw [Real.dist_eq, distance, mul_comm]
  exact estimate (A-B) α

theorem metric : Spec.metric := by
  intro N
  exact ⟨flatNorm N, boundary N, fun m =>
    ⟨inferInstance, distance, fun A => ⟨rfl, contraction A⟩,
      boundary_lipschitz.uniformContinuous, fun α => (test_lipschitz α).uniformContinuous⟩⟩

end A056.IntegerFlatMetric
