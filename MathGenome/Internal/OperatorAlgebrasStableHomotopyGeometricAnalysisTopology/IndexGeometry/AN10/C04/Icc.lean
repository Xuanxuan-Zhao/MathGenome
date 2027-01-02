import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C04.Icc
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.DiscreteTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Projections

noncomputable section
namespace IndexGeometry.AN10.C04.Icc
open DiscreteTrace.Spec
open scoped Classical
universe u
variable {G : Type u} [Group G]

lemma left_mem (s : G) : left G s ∈ (algebra G : Set (B G)) := by
  rw [DiscreteTrace.carrier]
  exact Set.subset_centralizer_centralizer ⟨s, rfl⟩

lemma left_delta (s : G) : left G s (delta G 1) = delta G s := by
  apply lp.ext
  funext x
  change delta G 1 (s⁻¹ * x) = delta G s x
  simp [delta, lp.single_apply, Pi.single_apply, inv_mul_eq_one, eq_comm]

lemma scalar_of_support (T : algebra G)
    (h : ∀ s : G, s ≠ 1 → T.val (delta G 1) s = 0) :
    T.val ∈ Set.range (fun c : ℂ => c • (1 : B G)) := by
  let c := T.val (delta G 1) 1
  refine ⟨c, ?_⟩
  have he : T - c • (1 : algebra G) = 0 := by
    apply DiscreteTrace.separating
    change T.val (delta G 1) - c • delta G 1 = 0
    apply sub_eq_zero.mpr
    apply lp.ext
    funext s
    change T.val (delta G 1) s = c * delta G 1 s
    by_cases hs : s = 1
    · subst s
      simp [delta, c]
    · rw [h s hs]
      simp [delta, lp.single_apply, hs]
  exact congrArg Subtype.val (sub_eq_zero.mp he).symm

lemma factor_of_infinite
    (hi : ∀ s : G, s ≠ 1 → (Set.range fun t : G => t * s * t⁻¹).Infinite) :
    Projections.Spec.isFactor (H G) (algebra G) := by
  refine ⟨(DiscreteTrace.discreteTrace G).2.1, ?_, Set.Subset.antisymm ?_ ?_⟩
  · intro he
    have e := congrArg (fun A : B G => A (delta G 1) 1) he
    change delta G 1 1 = 0 at e
    simp [delta] at e
  · rintro A ⟨ha, hc⟩
    let T : algebra G := ⟨A, ha⟩
    apply scalar_of_support T
    intro s hs
    let f := T.val (delta G 1)
    have hinv (t : G) : f (t * s * t⁻¹) = f s := by
      have e := congrArg (fun X : B G => X (delta G 1)) (hc _ (left_mem t))
      change T.val (left G t (delta G 1)) = left G t f at e
      rw [left_delta, DiscreteTrace.column] at e
      have ee := congrArg (fun v : H G => v (t * s)) e
      change f (t * s * t⁻¹) = f (t⁻¹ * (t * s)) at ee
      simpa using ee
    change f s = 0
    by_contra hn
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    have he := ((lp.memℓp f).summable hp).tendsto_cofinite_zero.eventually_lt_const
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) (2 : ENNReal).toReal)
    apply hi s hs
    apply (Filter.eventually_cofinite.mp he).subset
    rintro _ ⟨t, rfl⟩
    exact not_lt.mpr (le_of_eq (congrArg (fun z : ℂ => ‖z‖ ^ (2 : ENNReal).toReal)
      (hinv t).symm))
  · rintro _ ⟨c, rfl⟩
    refine ⟨(algebra G).smul_mem (algebra G).one_mem c, ?_⟩
    intro A _
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

lemma left_mul (a b : G) : left G a * left G b = left G (a * b) := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext x
  change f (b⁻¹ * (a⁻¹ * x)) = f ((a * b)⁻¹ * x)
  simp [mul_assoc]

lemma infinite_of_factor (hf : Projections.Spec.isFactor (H G) (algebra G))
    (s : G) (hs : s ≠ 1) : (Set.range fun t : G => t * s * t⁻¹).Infinite := by
  intro h
  let F := h.toFinset
  have mem (x : G) : x ∈ F ↔ ∃ t : G, t * s * t⁻¹ = x := h.mem_toFinset
  have stable (t x : G) (hx : x ∈ F) : t * x * t⁻¹ ∈ F := by
    obtain ⟨u, rfl⟩ := (mem x).mp hx
    exact (mem _).mpr ⟨t * u, by simp [mul_assoc]⟩
  let A := ∑ x ∈ F, left G x
  have ha : A ∈ algebra G := by
    exact sum_mem (fun x _ => left_mem x)
  have hc : A ∈ Set.centralizer (Set.range (left G)) := by
    rintro _ ⟨t, rfl⟩
    unfold A
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_bij' (fun x _ => t * x * t⁻¹) (fun x _ => t⁻¹ * x * t)
      (stable t) (fun x hx => by simpa using stable t⁻¹ x hx) ?_ ?_ ?_
    · intros
      simp [mul_assoc]
    · intros
      simp [mul_assoc]
    · intros
      simp [left_mul, mul_assoc]
  have hscalar : A ∈ Set.range (fun c : ℂ => c • (1 : B G)) := by
    rw [← hf.2.2]
    refine ⟨ha, ?_⟩
    intro X hx
    rw [DiscreteTrace.carrier] at hx
    exact hx A hc
  obtain ⟨c, he⟩ := hscalar
  have hsF : s ∈ F := (mem s).mpr ⟨1, by simp⟩
  have e := congrArg (fun X : B G => X (delta G 1) s) he
  change c * delta G 1 s = (∑ x ∈ F, left G x) (delta G 1) s at e
  simp only [ContinuousLinearMap.sum_apply, left_delta, lp.coeFn_sum, Finset.sum_apply] at e
  simp [delta, lp.single_apply, Pi.single_apply, hs, Ne.symm hs, hsF] at e

theorem icc : Spec.icc.{u} := by
  intro G inst
  refine ⟨DiscreteTrace.discreteTrace G, fun _ => ⟨infinite_of_factor, factor_of_infinite⟩, ?_⟩
  intro h
  apply Set.Subset.antisymm
  · intro A ha
    exact scalar_of_support ⟨A, ha⟩ fun s hs => (hs (h.elim s 1)).elim
  · rintro _ ⟨c, rfl⟩
    exact (algebra G).smul_mem (algebra G).one_mem c

end IndexGeometry.AN10.C04.Icc
