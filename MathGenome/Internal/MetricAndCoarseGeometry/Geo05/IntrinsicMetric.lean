import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Intrinsic
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.PathOps
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.IntrinsicMetric

/-! The extended path metric and its finite-distance restrictions. -/

open scoped ENNReal

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

theorem edist_le_intrinsicDist (x y : X) : edist x y ≤ intrinsicDist x y := by
  apply le_sInf
  rintro _ ⟨a, b, γ, hγ, rfl, rfl, rfl⟩
  exact edist_le_curveLength γ hγ.1

@[simp] theorem intrinsicDist_self (x : X) : intrinsicDist x x = 0 := by
  apply le_antisymm _ (show (0 : ℝ≥0∞) ≤ intrinsicDist x x from zero_le)
  simpa only [curveLength_self] using
    (intrinsicDist_le_curveLength (γ := fun _ => x) (a := 0) (b := 0)
      ⟨le_rfl, continuousOn_const⟩)

@[simp] theorem intrinsicDist_eq_zero_iff (x y : X) : intrinsicDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    exact edist_le_zero.mp (h ▸ edist_le_intrinsicDist x y)
  · rintro rfl
    exact intrinsicDist_self x

theorem intrinsicDist_le_pathLength {x y : X} (p : Path x y) :
    intrinsicDist x y ≤ pathLength p := by
  simpa only [pathLength, Path.extend_zero, Path.extend_one] using
    (intrinsicDist_le_curveLength (γ := p.extend)
      ⟨zero_le_one, p.continuous_extend.continuousOn⟩)

theorem intrinsicDist_eq_iInf_pathLength (x y : X) :
    intrinsicDist x y = ⨅ p : Path x y, pathLength p := by
  apply le_antisymm (le_iInf intrinsicDist_le_pathLength)
  apply le_sInf
  rintro _ ⟨a, b, γ, hγ, hx, hy, rfl⟩
  let p : Path x y := (normalizePath γ hγ.1 hγ.2).cast hx.symm hy.symm
  have hp : pathLength p = curveLength γ a b := by
    unfold p
    rw [pathLength, Path.extend_cast]
    exact pathLength_normalizePath γ hγ.1 hγ.2
  exact hp ▸ iInf_le pathLength p

theorem intrinsicDist_comm (x y : X) : intrinsicDist x y = intrinsicDist y x := by
  have le_reverse (x y : X) : intrinsicDist x y ≤ intrinsicDist y x := by
    rw [intrinsicDist_eq_iInf_pathLength y x]
    refine le_iInf fun p => ?_
    simpa only [pathLength_symm] using intrinsicDist_le_pathLength p.symm
  exact le_antisymm (le_reverse x y) (le_reverse y x)

theorem intrinsicDist_triangle (x y z : X) :
    intrinsicDist x z ≤ intrinsicDist x y + intrinsicDist y z := by
  rw [intrinsicDist_eq_iInf_pathLength x y, intrinsicDist_eq_iInf_pathLength y z,
    ENNReal.iInf_add]
  refine le_iInf fun p => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q => ?_
  simpa only [pathLength_trans] using intrinsicDist_le_pathLength (p.trans q)

/-- The ambient points with the intrinsic extended metric. -/
abbrev IntrinsicCopy := Specs.Geo05.IntrinsicMetric.Copy

noncomputable instance intrinsicEMetricSpace : EMetricSpace (IntrinsicCopy X) where
  edist x y := intrinsicDist x.point y.point
  edist_self x := intrinsicDist_self x.point
  edist_comm x y := intrinsicDist_comm x.point y.point
  edist_triangle x y z := intrinsicDist_triangle x.point y.point z.point
  eq_of_edist_eq_zero := by
    rintro ⟨x⟩ ⟨y⟩ h
    exact congrArg Specs.Geo05.IntrinsicMetric.Copy.mk ((intrinsicDist_eq_zero_iff x y).mp h)

@[simp] theorem edist_intrinsicCopy (x y : IntrinsicCopy X) :
    edist x y = intrinsicDist x.point y.point := rfl

theorem exists_intrinsicEMetricSpace {X : Type u} [MetricSpace X] :
    ∃ m : EMetricSpace (IntrinsicCopy X), letI := m
      ∀ x y : IntrinsicCopy X, edist x y = intrinsicDist x.point y.point :=
  ⟨intrinsicEMetricSpace, edist_intrinsicCopy⟩

theorem intrinsicDist_lt_top_of_mem_component {o : X} (x y : finiteDistanceComponent o) :
    intrinsicDist (x : X) (y : X) < ⊤ := by
  have hx : intrinsicDist o (x : X) < ⊤ := x.property
  have hy : intrinsicDist o (y : X) < ⊤ := y.property
  rw [intrinsicDist_comm o (x : X)] at hx
  exact (intrinsicDist_triangle (x : X) o (y : X)).trans_lt (ENNReal.add_lt_top.mpr ⟨hx, hy⟩)

/-- The finite-distance component of `o` inside the intrinsic copy. -/
abbrev IntrinsicComponent (o : X) := {p : IntrinsicCopy X // p.point ∈ finiteDistanceComponent o}

noncomputable instance intrinsicComponentMetricSpace (o : X) :
    MetricSpace (IntrinsicComponent o) :=
  EMetricSpace.toMetricSpace fun x y =>
    (intrinsicDist_lt_top_of_mem_component (o := o) ⟨x.val.point, x.property⟩
      ⟨y.val.point, y.property⟩).ne

@[simp] theorem edist_intrinsicComponent {o : X} (x y : IntrinsicComponent o) :
    edist x y = intrinsicDist x.val.point y.val.point := rfl

@[simp] theorem dist_intrinsicComponent {o : X} (x y : IntrinsicComponent o) :
    dist x y = (intrinsicDist x.val.point y.val.point).toReal := rfl

theorem lipschitzWith_intrinsicComponent_point (o : X) :
    LipschitzWith 1 (fun x : IntrinsicComponent o => x.val.point) := by
  intro x y
  simpa only [edist_intrinsicComponent, ENNReal.coe_one, one_mul] using
    edist_le_intrinsicDist x.val.point y.val.point

theorem exists_intrinsicComponentMetric (o : X) :
    ∃ m : MetricSpace (IntrinsicComponent o),
      (∀ x y : IntrinsicComponent o,
        m.dist x y = (intrinsicDist x.val.point y.val.point).toReal ∧
        m.toEDist.edist x y = intrinsicDist x.val.point y.val.point) ∧
      @LipschitzWith _ _ m.toPseudoEMetricSpace inferInstance 1
        (fun x : IntrinsicComponent o => x.val.point) :=
  ⟨intrinsicComponentMetricSpace o, (fun _ _ => ⟨rfl, rfl⟩),
    lipschitzWith_intrinsicComponent_point o⟩

/-- If every pair has finite intrinsic distance, metrize the entire intrinsic copy. -/
@[instance_reducible] noncomputable def intrinsicMetricSpace (h : ∀ x y : X, intrinsicDist x y < ⊤) :
    MetricSpace (IntrinsicCopy X) :=
  EMetricSpace.toMetricSpace fun x y => (h x.point y.point).ne

theorem exists_intrinsicMetricSpace (h : ∀ x y : X, intrinsicDist x y < ⊤) :
    ∃ m : MetricSpace (IntrinsicCopy X),
      ∀ x y : IntrinsicCopy X, m.dist x y = (intrinsicDist x.point y.point).toReal ∧
        m.toEDist.edist x y = intrinsicDist x.point y.point :=
  ⟨intrinsicMetricSpace h, fun _ _ => ⟨rfl, rfl⟩⟩

theorem curveLength_subtype_val (S : Set X) (γ : ℝ → S) (a b : ℝ) :
    curveLength (Subtype.val ∘ γ : ℝ → X) a b = curveLength γ a b :=
  curveLength_comp_isometry γ isometry_subtype_coe a b

theorem intrinsicDist_subtype_eq_iInf_ambientLength {S : Set X} (x y : S) :
    intrinsicDist x y = ⨅ p : Path x y, curveLength (Subtype.val ∘ p.extend : ℝ → X) 0 1 := by
  simp only [curveLength_subtype_val, intrinsicDist_eq_iInf_pathLength, pathLength]

end Geo05
