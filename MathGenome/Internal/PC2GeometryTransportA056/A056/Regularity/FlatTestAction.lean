import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FlatTestAction
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_FLAT

noncomputable section
open UniformSpace TopologicalSpace Filter MeasureTheory
open scoped Topology
namespace A056.Flat
open IntegerFlatMetric (Test testBound)
variable {N : ℕ} {m : ℤ}

private def evalPoly (α : Test N m) : PolyhedralChain N m →+ ℝ where
  toFun P := P.val α
  map_zero' := rfl
  map_add' _ _ := rfl

def pairing (α : Test N m) : Chain N m →+ ℝ :=
  (evalPoly α).extension (IntegerFlatMetric.test_lipschitz α).continuous

theorem pairing_continuous (α : Test N m) : Continuous (pairing α) :=
  (evalPoly α).continuous_extension _

theorem pairing_embed (α : Test N m) (P : PolyhedralChain N m) :
    pairing α (embed P) = P.val α :=
  (evalPoly α).extension_coe (IntegerFlatMetric.test_lipschitz α).continuous P

theorem pairing_bound (α : Test N m) (A : Chain N m) :
    |pairing α A| ≤ ‖A‖ * testBound α := by
  refine Completion.induction_on A
    (isClosed_le (pairing_continuous α).abs (continuous_norm.mul continuous_const)) ?_
  intro P
  rw [Completion.norm_coe]
  change |pairing α (embed P)| ≤ _
  rw [pairing_embed]
  exact IntegerFlatMetric.estimate P α

private def actionLinear (A : Chain N m) : Test N m →ₗ[ℝ] ℝ where
  toFun α := pairing α A
  map_add' α β := by
    refine Completion.induction_on A (isClosed_eq (pairing_continuous _)
      ((pairing_continuous α).add (pairing_continuous β))) ?_
    intro P
    change pairing (α+β) (embed P) = pairing α (embed P) + pairing β (embed P)
    simp only [pairing_embed, map_add]
  map_smul' c α := by
    refine Completion.induction_on A (isClosed_eq (pairing_continuous _)
      ((continuous_const (y := c)).smul (pairing_continuous α))) ?_
    intro P
    change pairing (c • α) (embed P) = c • pairing α (embed P)
    simp only [pairing_embed, map_smul]

private theorem sup_cont : Continuous (fun α : Test N m => ⨆ x, comass (α x)) := by
  simp only [comass_eq_norm]
  have h := (TestFunction.toBoundedContinuousFunctionCLM ℝ
    (Ω := (⊤ : Opens (E N))) (F := Covector N m) (n := ⊤)).continuous.norm
  simp only [BoundedContinuousFunction.norm_eq_iSup_norm] at h
  exact h

private theorem action_cont (A : Chain N m) : Continuous (actionLinear A) := by
  have h : Continuous (testBound (N := N) (m := m)) :=
    sup_cont.max (sup_cont.comp (formD ⊤ m).continuous)
  have hz : testBound (0 : Test N m) = 0 := by
    simp [testBound, comass_eq_norm]
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun α : Test N m => ‖A‖ * testBound α) (fun _ => norm_nonneg _) (fun α => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact pairing_bound α A
  · have ht : Continuous (fun α : Test N m => ‖A‖ * testBound α) := continuous_const.mul h
    have ht0 := ht.tendsto (0 : Test N m)
    rw [hz, mul_zero] at ht0
    exact ht0

def toCurrent (N : ℕ) (m : ℤ) : Chain N m →+ Current (⊤ : Opens (E N)) m where
  toFun A := ⟨actionLinear A, action_cont A⟩
  map_zero' := ContinuousLinearMap.ext fun α => map_zero (pairing α)
  map_add' A B := ContinuousLinearMap.ext fun α => map_add (pairing α) A B

theorem toCurrent_embed (P : PolyhedralChain N m) : toCurrent N m (embed P) = P.val :=
  ContinuousLinearMap.ext fun α => pairing_embed α P

theorem toCurrent_boundary (A : Chain N m) :
    toCurrent N (m-1) (boundary A) = currentBoundary (toCurrent N m A) := by
  apply ContinuousLinearMap.ext
  intro α
  change pairing α (boundary A) = pairing (boundaryD ⊤ m α) A
  refine Completion.induction_on A (isClosed_eq
    ((pairing_continuous α).comp boundary_lipschitz.continuous) (pairing_continuous _)) ?_
  intro P
  change pairing α (boundary (embed P)) = pairing _ (embed P)
  rw [boundary_embed, pairing_embed, pairing_embed]
  rfl

theorem boundary_square (A : Chain N m) : boundary (boundary A) = 0 := by
  refine Completion.induction_on A (isClosed_eq
    (boundary_lipschitz.continuous.comp boundary_lipschitz.continuous) continuous_const) ?_
  intro P
  change boundary (boundary (embed P)) = 0
  rw [boundary_embed, boundary_embed,
    show polyBoundary N (m-1) (polyBoundary N m P) = 0 from
      Subtype.ext (currentBoundary_square P.val)]
  exact Completion.coe_zero

theorem boundary_norm_le (A : Chain N m) : norm (boundary A) ≤ norm A := by
  have hz : boundary (0 : Chain N m) = 0 := by
    simpa using (boundary_add (0 : Chain N m) 0).symm
  have h := boundary_lipschitz.dist_le_mul A 0
  rw [hz, dist_zero_right, dist_zero_right, NNReal.coe_one, one_mul] at h
  exact ENNReal.ofReal_le_ofReal h

private theorem off_poly {K : Set (E N)} {V : Opens (E N)}
    (hd : Disjoint (V : Set (E N)) K) {T : Current (⊤ : Opens (E N)) m}
    (ht : T ∈ polyhedralIn K m) (α : Test N m) (ha : tsupport α ⊆ (V : Set (E N))) :
    T α = 0 := by
  cases m with
  | negSucc k =>
    rw [(current_outside (U := (⊤ : Opens (E N))) (Or.inl (Int.negSucc_lt_zero k))).elim T 0]
    rfl
  | ofNat k =>
    obtain ⟨C,_,hc,hm⟩ := PolyhedralOperations.finite_pieces (k := k) ht
    clear ht
    induction hm using AddSubgroup.closure_induction with
    | mem T h =>
      obtain ⟨p,hp,rfl⟩ := h
      exact p.off (V := V) (hd.mono_right (hc p hp)) α ha
    | zero => rfl
    | neg S _ ih => change -(S α) = 0; rw [ih, neg_zero]
    | add S R _ _ ih ik => change S α + R α = 0; rw [ih, ik, add_zero]

theorem toCurrent_support {K : Set (E N)} (hk : IsClosed K) {A : Chain N m}
    (ha : A ∈ inSet K m) : currentSupport (toCurrent N m A) ⊆ K := by
  intro x hx
  by_contra h
  let V : Opens (E N) := ⟨Kᶜ,hk.isOpen_compl⟩
  apply hx.2 V h
  intro α hα
  change A ∈ (pairing α).ker
  refine AddSubgroup.topologicalClosure_minimal _ ((AddSubgroup.closure_le _).mpr ?_)
    (isClosed_eq (pairing_continuous α) continuous_const) ha
  rintro _ ⟨P,hp,rfl⟩
  change pairing α (embed P) = 0
  rw [pairing_embed]
  exact off_poly (V := V) disjoint_compl_left hp α hα

theorem testAction : Spec.testAction := by
  refine ⟨metricLaws, boundaryClosed, fun N => ⟨toCurrent N, fun m =>
    ⟨fun A => ⟨boundary_square A, boundary_norm_le A, toCurrent_boundary A⟩,
      toCurrent_embed, fun α => ⟨pairing_continuous α, fun A => ?_⟩, ?_⟩⟩⟩
  · rw [norm, ENNReal.toReal_ofReal (norm_nonneg _)]
    exact pairing_bound α A
  · rintro K ⟨a,b,_,rfl⟩ A ha
    apply toCurrent_support _ ha
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop)

end A056.Flat
