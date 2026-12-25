import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_UniversalClassifying
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_UniversalClassifying_Projective
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_Core
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_PullbackHomotopy
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_Classification
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RPInfinite
import Mathlib.Topology.Homeomorph.Quotient
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.UniversalClassifying

open Specs.JointGeometry.GEO13_UniversalClassifying
open Specs.JointGeometry.GEO13_UniversalClassifying_Projective
open Function Topology
open UniversalBundle (BO colimitDesc coordinateInclusion ofStage Tautological)
open RPInfinite.Specs (Sphere Projective sphereStage coordinates antipode projection stage
  antipodalSetoid)
open P202Specs.SpheresDisks (sphere)
open P202Specs.RealProjectiveHomology (antipodal quotientMap)
open P202Specs.RealProjectiveRing (standardSphereInclusion)

noncomputable section

abbrev stiefelSpace : framesType := coreStiefelSpace

def frameProjection : spanType := coreFrameProjection

theorem compactFramesFactor : compactFramesFactorType :=
  coreCompactFramesFactor

theorem weaklyContractibleFrames : weaklyContractibleFramesType :=
  coreWeaklyContractibleFrames

theorem principalFrameBundle : principalFrameBundleType :=
  corePrincipalFrameBundle

theorem associatedTautological : associatedTautologicalType :=
  coreAssociatedTautological

theorem frameFlagQuotient : frameFlagQuotientType :=
  coreFrameFlagQuotient

theorem flagComparison : flagComparisonType :=
  coreFlagComparison

theorem homotopicPullbacks : homotopicPullbacksType :=
  homotopicPullbacksProof

theorem bundleClassification : bundleClassificationType :=
  bundleClassificationProof

open private advance ofStage_advance from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann
open private advanceFrame_apply includeFrame_apply finiteEval_step
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_Core
open private continuousOfStage continuousLimit_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle

private def sphereColumn (m : ℕ) (v : sphere m) : FiniteFrames 1 (m + 1) :=
  ⟨Matrix.of (fun i _ => v.val i), by
    have hv : ‖v.val‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using v.property
    have h := EuclideanSpace.real_norm_sq_eq v.val
    rw [hv, one_pow] at h
    apply Matrix.ext
    intro i j
    rw [Subsingleton.elim j i, Matrix.one_apply_eq]
    simpa [Matrix.mul_apply, pow_two] using h.symm⟩

private def columnSphere (m : ℕ) (A : FiniteFrames 1 (m + 1)) : sphere m :=
  ⟨WithLp.toLp 2 (fun i => A.val i 0), by
    rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq]
    simpa [Matrix.mul_apply, pow_two] using
      congrArg (fun B : Matrix (Fin 1) (Fin 1) ℝ => B 0 0) A.property⟩

private theorem columnSphere_sphereColumn (m : ℕ) (v : sphere m) :
    columnSphere m (sphereColumn m v) = v := by
  apply Subtype.ext
  ext i
  rfl

private theorem sphereColumn_columnSphere (m : ℕ) (A : FiniteFrames 1 (m + 1)) :
    sphereColumn m (columnSphere m A) = A := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  rw [Subsingleton.elim j (0 : Fin 1)]
  rfl

private theorem continuous_sphereColumn (m : ℕ) : Continuous (sphereColumn m) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  exact (PiLp.continuous_apply (p := 2) (β := fun _ : Fin (m + 1) => ℝ) i).comp
    continuous_subtype_val

private theorem continuous_columnSphere (m : ℕ) : Continuous (columnSphere m) := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)).comp
  exact continuous_pi fun i => continuous_subtype_val.matrix_elem i 0

private theorem sphereColumn_step (m : ℕ) (v : sphere m) :
    sphereColumn (m + 1) (standardSphereInclusion m (m + 1) (Nat.le_succ m) v) =
      includeFrame 1 (m + 1) (sphereColumn m v) := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  rw [includeFrame_apply]
  have h := congrArg (fun x : Sphere => x.val i.val)
    (RPInfinite.sphereStage_compatible m (m + 1) (Nat.le_succ m) v)
  simpa only [sphereColumn, Matrix.of_apply, sphereStage, coordinates, dite_eq_left i.isLt] using h

private theorem sphereColumn_span (m : ℕ) (v : sphere m) (i j : Fin (m + 1)) :
    (finiteSpan (sphereColumn m v)).val i j = v.val i * v.val j := by
  simp [finiteSpan, sphereColumn, Matrix.mul_apply]

private theorem no_rankOneFrame_zero (A : FiniteFrames 1 0) : False := by
  have h := (finiteSpan A).property.2.2
  simp [Matrix.trace] at h

/-- Read the only column of a frame in positive ambient dimension. The projector
trace rules out a rank-one stage in ambient dimension zero. -/
private def frameToSphereStage : ∀ N, FiniteFrames 1 N → Sphere
  | 0, A => (no_rankOneFrame_zero A).elim
  | m + 1, A => sphereStage m (columnSphere m A)

private theorem frameToSphereStage_column (m : ℕ) (v : sphere m) :
    frameToSphereStage (m + 1) (sphereColumn m v) = sphereStage m v := by
  change sphereStage m (columnSphere m (sphereColumn m v)) = _
  rw [columnSphere_sphereColumn]

private def frameToSphere : Frames 1 → Sphere :=
  colimitDesc frameToSphereStage (by
    intro N A
    cases N with
    | zero => exact (no_rankOneFrame_zero A).elim
    | succ m =>
      rw [← sphereColumn_columnSphere m A, ← sphereColumn_step,
        frameToSphereStage_column, frameToSphereStage_column]
      exact RPInfinite.sphereStage_compatible m (m + 1) (Nat.le_succ m) (columnSphere m A))

private theorem frameToSphere_column (m : ℕ) (v : sphere m) :
    frameToSphere (ofStage (includeFrame 1) (m + 1) (sphereColumn m v)) = sphereStage m v :=
  frameToSphereStage_column m v

private theorem continuous_frameToSphere : Continuous frameToSphere := by
  refine (continuousLimit_iff frameToSphere).2 fun N => ?_
  cases N with
  | zero => exact continuous_iff_continuousAt.2 fun A => (no_rankOneFrame_zero A).elim
  | succ m =>
    exact (RPInfinite.Specs.continuous_sphereStage m).comp (continuous_columnSphere m)

private theorem exists_sphereColumnStage (A : Frames 1) :
    ∃ (m : ℕ) (v : sphere m), ofStage (includeFrame 1) (m + 1) (sphereColumn m v) = A := by
  induction A using Quot.inductionOn with
  | _ p =>
    obtain ⟨N, A⟩ := p
    cases N with
    | zero => exact (no_rankOneFrame_zero A).elim
    | succ m =>
      refine ⟨m, columnSphere m A, ?_⟩
      exact congrArg (ofStage (includeFrame 1) (m + 1)) (sphereColumn_columnSphere m A)

private theorem frameToSphere_bijective : Bijective frameToSphere := by
  constructor
  · intro A B h
    obtain ⟨m, v, rfl⟩ := exists_sphereColumnStage A
    obtain ⟨k, w, rfl⟩ := exists_sphereColumnStage B
    rw [frameToSphere_column, frameToSphere_column] at h
    -- Compare the two zero-padded columns in a common ambient space.
    let N := max (m + 1) (k + 1)
    have hm : m + 1 ≤ N := le_max_left _ _
    have hk : k + 1 ≤ N := le_max_right _ _
    have h' : advance (includeFrame 1) hm (sphereColumn m v) =
        advance (includeFrame 1) hk (sphereColumn k w) := by
      apply Subtype.ext
      apply Matrix.ext
      intro i j
      rw [advanceFrame_apply, advanceFrame_apply]
      exact congrArg (fun x : Sphere => x.val i.val) h
    exact (ofStage_advance (includeFrame 1) hm _).symm.trans
      ((congrArg (ofStage (includeFrame 1) N) h').trans (ofStage_advance (includeFrame 1) hk _))
  · intro x
    obtain ⟨m, v, h⟩ := x.property
    exact ⟨ofStage (includeFrame 1) (m + 1) (sphereColumn m v),
      (frameToSphere_column m v).trans (Subtype.ext h)⟩

private def sphereFrameHomeomorph : Sphere ≃ₜ Frames 1 := by
  let e := Equiv.ofBijective frameToSphere frameToSphere_bijective
  refine ⟨e.symm, RPInfinite.continuous_fromSphere.mpr ?_, continuous_frameToSphere⟩
  intro m
  exact ((continuousOfStage (f := includeFrame 1) (m + 1)).comp
    (continuous_sphereColumn m)).congr fun v => e.injective
      ((frameToSphere_column m v).trans (e.apply_symm_apply (sphereStage m v)).symm)

private theorem sphereFrameHomeomorph_stage (m : ℕ) (v : sphere m) :
    sphereFrameHomeomorph (sphereStage m v) =
      ofStage (includeFrame 1) (m + 1) (sphereColumn m v) :=
  sphereFrameHomeomorph.symm.injective <|
    (sphereFrameHomeomorph.symm_apply_apply _).trans (frameToSphere_column m v).symm

private theorem orthogonalOne_cases (g : Orthogonal 1) : g = 1 ∨ g = -1 := by
  have hg := (Matrix.mem_orthogonalGroup_iff' (Fin 1) ℝ).mp g.property
  have h : (g.val 0 0) ^ 2 = (1 : ℝ) ^ 2 := by
    simpa [Matrix.mul_apply, pow_two] using
      congrArg (fun B : Matrix (Fin 1) (Fin 1) ℝ => B 0 0) hg
  have hExt (s : Orthogonal 1) (hs : g.val 0 0 = s.val 0 0) : g = s := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    rwa [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1)]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).imp
    (fun h => hExt 1 (by simpa using h))
    (fun h => hExt (-1) (by
      change g.val 0 0 = (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
      simpa only [Matrix.neg_apply, Matrix.one_apply_eq] using h))

private theorem sphereFrameHomeomorph_antipode (x : Sphere) :
    sphereFrameHomeomorph (antipode x) = act (sphereFrameHomeomorph x) (-1 : Orthogonal 1) := by
  obtain ⟨m, v, h⟩ := x.property
  rw [← (Subtype.ext h : sphereStage m v = x), RPInfinite.antipode_stage,
    sphereFrameHomeomorph_stage, sphereFrameHomeomorph_stage]
  change ofStage (includeFrame 1) (m + 1) (sphereColumn m (antipodal m v)) =
    ofStage (includeFrame 1) (m + 1) (finiteAction (sphereColumn m v) (-1 : Orthogonal 1))
  apply congrArg (ofStage (includeFrame 1) (m + 1))
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change -v.val i = ((sphereColumn m v).val * -(1 : Matrix (Fin 1) (Fin 1) ℝ)) i j
  rw [Matrix.mul_neg, Matrix.mul_one]
  rfl

private theorem sphereSpan_eq_iff (x y : Sphere) :
    span 1 (sphereFrameHomeomorph x) = span 1 (sphereFrameHomeomorph y) ↔
      x = y ∨ x = antipode y := by
  constructor
  · intro h
    obtain ⟨g, hg, _⟩ := existsUnique_frameAction _ _ h.symm
    rcases orthogonalOne_cases g with rfl | rfl
    · exact Or.inl (sphereFrameHomeomorph.injective (hg.symm.trans (act_one _)))
    · exact Or.inr (sphereFrameHomeomorph.injective
        (hg.symm.trans (sphereFrameHomeomorph_antipode y).symm))
  · rintro (rfl | rfl)
    · rfl
    · rw [sphereFrameHomeomorph_antipode, span_act]

private theorem isQuotientMap_sphereSpan : IsQuotientMap (span 1 ∘ sphereFrameHomeomorph) :=
  (principalFrameBundle 1).1.comp sphereFrameHomeomorph.isQuotientMap

/-- The antipodal relation is the kernel of the quotient map from the sphere to spans. -/
private def projectiveRankOne : Projective ≃ₜ BO 1 :=
  let f : C(Sphere, BO 1) := ⟨_, isQuotientMap_sphereSpan.continuous⟩
  let q : Projective ≃ₜ Quotient (Setoid.ker f) :=
    Homeomorph.Quotient.congrRight fun x y =>
      (show projection x = projection y ↔ antipodalSetoid.r x y from Quotient.eq).symm.trans
        ((RPInfinite.projection_eq_iff x y).trans (sphereSpan_eq_iff x y).symm)
  q.trans (Topology.IsQuotientMap.homeomorph (f := f) isQuotientMap_sphereSpan)

private theorem projectiveRankOne_projection (x : Sphere) :
    projectiveRankOne (projection x) = span 1 (sphereFrameHomeomorph x) := rfl

/-- The antipodal quotient of the coordinate spheres is the rank-one projector colimit. -/
theorem rankOneProjectiveComparison : rankOneProjectiveComparisonType := by
  refine ⟨projectiveRankOne, sphereColumn, sphereFrameHomeomorph, ?_,
    sphereFrameHomeomorph_antipode, sphereSpan_eq_iff, projectiveRankOne_projection⟩
  intro m v
  refine ⟨fun _ => rfl, sphereColumn_span m v, sphereColumn_step m v, ?_,
    sphereFrameHomeomorph_stage m v, ?_⟩
  · dsimp only
    rw [sphereColumn_step]
    exact congrArg (fun p : Tautological 1 (Fin (m + 1 + 1)) => p.val.1)
      (finiteEval_step (sphereColumn m v) 0)
  · change projectiveRankOne (projection (sphereStage m v)) = _
    rw [projectiveRankOne_projection, sphereFrameHomeomorph_stage]
    rfl

/-- Each ordered line of the flag is classified by its point in the same projective space. -/
theorem projectiveFlagComparison : projectiveFlagComparisonType := by
  obtain ⟨e, he⟩ := rankOneProjectiveComparison
  refine ⟨e, he, fun n => ?_⟩
  obtain ⟨g, hg⟩ := flagComparison n
  let p : (Fin n → BO 1) ≃ₜ (Fin n → Projective) :=
    Homeomorph.piCongrRight fun _ => e.symm
  exact ⟨g.trans p.toHomotopyEquiv, fun L i =>
    congrArg (fun f : Fin n → BO 1 => e.symm (f i)) (hg L)⟩

end

end JointGeometry.UniversalClassifying
