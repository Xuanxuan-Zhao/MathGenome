import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NuclearQuotient
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.NuclearNorm
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C06_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C06_04
import Mathlib.Topology.Algebra.InfiniteSum.Module

noncomputable section
open scoped TensorProduct
namespace JointAnalysis.AN08.NuclearQuotient
open AN07 C06_01 C06_03

variable (𝕜 X Y : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [CompleteSpace X] [CompleteSpace Y]

abbrev Domain := Projective 𝕜 (X →L[𝕜] 𝕜) Y

def J : Domain 𝕜 X Y →L[𝕜] (X →L[𝕜] Y) :=
  (approximable 𝕜 X Y).subtypeL.comp (projectiveJ 𝕜 X Y)

omit [CompleteSpace X] in
theorem J_inclusion (t : (X →L[𝕜] 𝕜) ⊗[𝕜] Y) :
    J 𝕜 X Y (inclusion true 𝕜 (X →L[𝕜] 𝕜) Y t) = FiniteRankTensor.J 𝕜 X Y t :=
  projectiveJ_inclusion 𝕜 X Y t

variable {𝕜 X Y}

omit [CompleteSpace X] in
theorem evaluate_series {φ : ℕ → X →L[𝕜] 𝕜} {y : ℕ → Y} {u : Domain 𝕜 X Y}
    (hs : HasSum (fun i => inclusion true 𝕜 (X →L[𝕜] 𝕜) Y (φ i ⊗ₜ[𝕜] y i)) u)
    (x : X) : HasSum (fun i => φ i x • y i) (J 𝕜 X Y u x) := by
  have h := (J 𝕜 X Y).hasSum hs
  refine HasSum.congr_fun ((ContinuousLinearMap.apply 𝕜 Y x).hasSum h) (fun i => ?_)
  simp only [ContinuousLinearMap.apply_apply, J_inclusion, FiniteRankTensor.J_tmul]

theorem lift_series (T : X →L[𝕜] Y) (φ : ℕ → X →L[𝕜] 𝕜) (y : ℕ → Y)
    (h : IsNuclearRepresentation T φ y) :
    ∃ u, HasSum (fun i => inclusion true 𝕜 (X →L[𝕜] 𝕜) Y (φ i ⊗ₜ[𝕜] y i)) u ∧
      J 𝕜 X Y u = T ∧ ‖u‖ ≤ nuclearCost φ y := by
  let j := inclusion true 𝕜 (X →L[𝕜] 𝕜) Y
  have hb (i : ℕ) : ‖j (φ i ⊗ₜ[𝕜] y i)‖ ≤ ‖φ i‖ * ‖y i‖ := by
    refine (j.norm_map _).le.trans ?_
    exact TensorEstimates.projective_le_cost (normSeminorm 𝕜 (X →L[𝕜] 𝕜)) (normSeminorm 𝕜 Y)
      (TensorEstimates.single_cost _ _ (φ i) (y i))
  have hs := (Summable.of_norm_bounded h.1 hb).hasSum
  refine ⟨_, hs, ?_, hs.norm_le_of_bounded h.1.hasSum hb⟩
  exact ContinuousLinearMap.ext fun x => (evaluate_series (φ := φ) (y := y) hs x).unique (h.2 x)

theorem near_series (u : Domain 𝕜 X Y) (η : ℝ) (hη : 0 < η) :
    ∃ φ y, IsNuclearRepresentation (J 𝕜 X Y u) φ y ∧
      HasSum (fun i => inclusion true 𝕜 (X →L[𝕜] 𝕜) Y (φ i ⊗ₜ[𝕜] y i)) u ∧
      nuclearCost φ y < ‖u‖ + η := by
  obtain ⟨φ,y,hs,hc,ht⟩ := PiSeries.exists_series 𝕜 (X →L[𝕜] 𝕜) Y u η hη
  exact ⟨φ,y,⟨hc,evaluate_series hs⟩,hs,ht⟩

theorem mem_range (T : X →L[𝕜] Y) :
    T ∈ LinearMap.range (J 𝕜 X Y).toLinearMap ↔ IsNuclearMap T := by
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨φ,y,h,_⟩ := near_series u 1 one_pos
    exact ⟨φ,y,h⟩
  · rintro ⟨φ,y,h⟩
    obtain ⟨u,_,hu,_⟩ := lift_series T φ y h
    exact ⟨u,hu⟩

/-- A lower bound on all preimage norms bounds the quotient norm. -/
private theorem le_quotient {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E →ₗ[𝕜] F)
    (q : E ⧸ LinearMap.ker f) (b : ℝ)
    (h : ∀ u, f u = (f.quotKerEquivRange q).val → b ≤ ‖u‖) : b ≤ ‖q‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨u,hu,hlt⟩ := Submodule.Quotient.norm_mk_lt q hε
  exact (h u (by rw [← hu]; rfl)).trans hlt.le

theorem quotient_norm (q : Domain 𝕜 X Y ⧸ LinearMap.ker (J 𝕜 X Y).toLinearMap) :
    let T := ((J 𝕜 X Y).toLinearMap.quotKerEquivRange q).val
    ‖T‖ ≤ ‖q‖ ∧ ∃ hn : IsNuclearMap T, nuclearNorm ⟨T, hn⟩ = ‖q‖ := by
  intro T
  let f := (J 𝕜 X Y).toLinearMap
  have hn : IsNuclearMap T := (mem_range T).mp (f.quotKerEquivRange q).property
  have hg := isGLB_nuclearNorm ⟨T,hn⟩
  refine ⟨le_quotient f q _ ?_, hn, le_antisymm (le_quotient f q _ ?_) (hg.2 ?_)⟩
  · intro u hu
    change f u = T at hu
    rw [← hu]
    exact projectiveJ_bound 𝕜 X Y u
  · intro u hu
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨φ,y,hr,_,ht⟩ := near_series u η hη
    change IsNuclearRepresentation (f u) φ y at hr
    rw [hu] at hr
    exact (hg.1 ⟨φ,y,hr,rfl⟩).trans ht.le
  · rintro _ ⟨φ,y,hr,rfl⟩
    obtain ⟨u,_,hu,hb⟩ := lift_series T φ y hr
    have he : (LinearMap.ker f).mkQ u = q :=
      f.quotKerEquivRange.injective (Subtype.ext hu)
    exact he ▸ (show ‖(LinearMap.ker f).mkQ u‖ ≤ nuclearCost φ y from
      (Submodule.Quotient.norm_mk_le _ u).trans hb)

theorem identification : NuclearQuotientSpec.identification := by
  intro K E F _ _ _ _ _ _ _
  refine ⟨D03_02.tensorCore true K (E →L[K] K) F,
    D03_02.tensorTopology_eq true K (E →L[K] K) F,
    J K E F, J_inclusion K E F, ?_, mem_range, lift_series, near_series,
    (J K E F).toLinearMap.quotKerEquivRange, fun _ => rfl, quotient_norm⟩
  exact fun u => ⟨(projectiveJ K E F u).property, projectiveJ_bound K E F u⟩

end JointAnalysis.AN08.NuclearQuotient
