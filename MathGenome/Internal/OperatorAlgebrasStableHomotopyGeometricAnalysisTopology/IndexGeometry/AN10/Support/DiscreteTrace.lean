import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.DiscreteTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Bicommutant

noncomputable section
namespace IndexGeometry.AN10.DiscreteTrace
open Spec ContinuousLinearMap
open scoped InnerProductSpace Classical ComplexOrder
universe u

abbrev algebra : Spec.algebraType.{u} := Spec.algebra

variable {G : Type u} [Group G]

omit [Group G] in
theorem shift_star (e : Equiv.Perm G) : star (shift e) = shift e.symm := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro g
  rw [ContinuousLinearMap.star_eq_adjoint, adjoint_inner_left, lp.inner_eq_tsum,
    lp.inner_eq_tsum]
  rw [← e.tsum_eq (fun i => ⟪shift e.symm f i, g i⟫_ℂ)]
  apply tsum_congr
  intro i
  change ⟪f i, g (e i)⟫_ℂ = ⟪f (e.symm (e i)), g (e i)⟫_ℂ
  rw [e.symm_apply_apply]

theorem carrier (G : Type u) [Group G] :
    (Spec.algebra G : Set (B G)) = Set.centralizer (Set.centralizer (Set.range (left G))) := by
  have hs : ∀ x ∈ Set.range (left G), star x ∈ Set.range (left G) := by
    rintro _ ⟨s, rfl⟩
    refine ⟨s⁻¹, ?_⟩
    unfold left
    rw [shift_star]
    rfl
  ext T
  rw [SetLike.mem_coe, Spec.algebra, StarSubalgebra.mem_centralizer_iff,
    Set.mem_centralizer_iff]
  refine ⟨fun h g hg => (h g hg).1, fun h g hg => ⟨h g hg, h _ ?_⟩⟩
  intro x hx
  simpa using (congrArg star (hg (star x) (hs x hx))).symm

def right (s : G) : B G := shift (Equiv.mulRight s)

theorem commute (T : Spec.algebra G) (s : G) : right s * T.val = T.val * right s := by
  have ht : T.val ∈ (Spec.algebra G : Set (B G)) := T.property
  rw [carrier] at ht
  apply ht (right s)
  rintro _ ⟨t,rfl⟩
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext x
  change f ((t⁻¹ * x) * s) = f (t⁻¹ * (x * s))
  rw [mul_assoc]

theorem column (T : Spec.algebra G) (s : G) :
    T.val (delta G s) = right s⁻¹ (T.val (delta G 1)) := by
  have h : right s⁻¹ (delta G 1) = delta G s := by
    apply lp.ext
    funext x
    change delta G 1 (x * s⁻¹) = delta G s x
    simp [delta, lp.single_apply, Pi.single_apply, mul_inv_eq_one]
  rw [← h]
  exact (congrArg (fun A : B G => A (delta G 1)) (commute T s⁻¹)).symm

omit [Group G] in
theorem coord (s : G) (f : H G) : ⟪delta G s, f⟫_ℂ = f s := by
  simp [delta, lp.inner_single_left]

theorem coefficient (T : Spec.algebra G) (s : G) :
    (star T).val (delta G 1) s = star (T.val (delta G 1) s⁻¹) := by
  rw [← coord]
  change ⟪delta G s, adjoint T.val (delta G 1)⟫_ℂ = _
  rw [adjoint_inner_right, column, ← inner_conj_symm, coord]
  change star (T.val (delta G 1) (1 * s⁻¹)) = _
  rw [one_mul]

theorem separating (T : Spec.algebra G) (h : T.val (delta G 1) = 0) : T = 0 := by
  have ha : (star T).val (delta G 1) = 0 := by
    apply lp.ext
    funext s
    rw [coefficient, h]
    simp
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext s
  change T.val x s = 0
  rw [← coord, ← adjoint_inner_left]
  change ⟪(star T).val (delta G s), x⟫_ℂ = 0
  rw [column, ha, map_zero, inner_zero_left]

theorem product (T S : Spec.algebra G) :
    ⟪delta G 1, (T*S).val (delta G 1)⟫_ℂ =
      ∑' s : G, S.val (delta G 1) s * T.val (delta G 1) s⁻¹ := by
  change ⟪delta G 1, T.val (S.val (delta G 1))⟫_ℂ = _
  rw [← adjoint_inner_left]
  change ⟪(star T).val (delta G 1), S.val (delta G 1)⟫_ℂ = _
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro s
  rw [coefficient]
  simp [RCLike.inner_apply]

theorem cyclic (T S : Spec.algebra G) :
    ⟪delta G 1, (T*S).val (delta G 1)⟫_ℂ =
    ⟪delta G 1, (S*T).val (delta G 1)⟫_ℂ := by
  rw [product, product, ← (Equiv.inv G).tsum_eq
    (fun s => T.val (delta G 1) s * S.val (delta G 1) s⁻¹)]
  apply tsum_congr
  intro s
  simp [mul_comm]

theorem normal (v : H G) :
    @Continuous (Spec.algebra G) ℂ
      (.induced Subtype.val (C05.Spec.ultraweak (H G))) inferInstance
      (fun T => ⟪v, T.val v⟫_ℂ) := by
  let F := fun (T : Spec.algebra G) (p : C05.Spec.Vectors (H G) × C05.Spec.Vectors (H G)) =>
    ∑' j, ⟪p.2 j, T.val (p.1 j)⟫_ℂ
  let w : C05.Spec.Vectors (H G) := lp.single 2 0 v
  have h : (fun T : Spec.algebra G => ⟪v, T.val v⟫_ℂ) = fun T => F T (w,w) := by
    funext T
    dsimp [F]
    rw [tsum_eq_single 0]
    · simp [w, lp.single_apply]
    · intro i hi
      simp [w, lp.single_apply, hi]
  rw [h]
  unfold C05.Spec.ultraweak
  rw [induced_compose]
  let _ : TopologicalSpace (Spec.algebra G) := .induced F Pi.topologicalSpace
  have hc : Continuous F := continuous_induced_dom
  exact (continuous_apply (w,w)).comp hc

theorem discreteTrace : Spec.discreteTrace.{u} := by
  intro G inst
  refine ⟨carrier G, ?_, separating, ?_⟩
  · apply (C05.isVonNeumann_iff_bicommutant (H G) (Spec.algebra G)).mpr
    change (Spec.algebra G : Set (B G)) =
      Set.centralizer (Set.centralizer (Spec.algebra G : Set (B G)))
    rw [carrier, Set.centralizer_centralizer_centralizer]
  let v := delta G 1
  have hv : ‖v‖ = 1 := by
    unfold v delta
    rw [lp.norm_single (by norm_num), norm_one]
  let l : Spec.algebra G →ₗ[ℂ] ℂ := {
    toFun := fun T => ⟪v, T.val v⟫_ℂ
    map_add' := fun T S => inner_add_right v (T.val v) (S.val v)
    map_smul' := fun c T => inner_smul_right v (T.val v) c
  }
  have bound (T : Spec.algebra G) : ‖l T‖ ≤ 1 * ‖T‖ := by
    calc
      _ ≤ ‖v‖ * ‖T.val v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖T.val‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (T.val.le_opNorm v) (norm_nonneg _)
      _ = _ := by rw [hv, mul_one]; rfl
  let τ := l.mkContinuous 1 bound
  have hs (T : Spec.algebra G) : τ (star T * T) = ⟪T.val v, T.val v⟫_ℂ :=
    adjoint_inner_right T.val v (T.val v)
  have hp : C03.States.Spec.IsPositiveFunctional (Spec.algebra G) τ := by
    intro T
    rw [hs, inner_self_eq_norm_sq_to_K]
    exact pow_nonneg (Complex.zero_le_real.mpr (norm_nonneg (T.val v))) 2
  refine ⟨τ, fun _ => rfl, normal v, ⟨hp, ?_⟩, ⟨hp, ?_⟩, cyclic⟩
  · intro T h
    rw [hs, inner_self_eq_zero] at h
    exact separating T h
  · apply le_antisymm (τ.opNorm_le_bound zero_le_one bound)
    have h1 : τ 1 = 1 := by
      change ⟪v, v⟫_ℂ = 1
      simp [inner_self_eq_norm_sq_to_K, hv]
    have h := τ.le_opNorm 1
    have hn : ‖(1 : Spec.algebra G)‖ = 1 := by
      have : Nontrivial (H G) := ⟨v, 0, fun he => by simp [he] at hv⟩
      change ‖(1 : B G)‖ = 1
      exact norm_one
    rw [h1, norm_one, hn, mul_one] at h
    exact h

end IndexGeometry.AN10.DiscreteTrace
