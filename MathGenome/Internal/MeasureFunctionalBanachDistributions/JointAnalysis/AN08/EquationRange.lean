import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.EquationRange
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace JointAnalysis.AN08

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem splitLinear {E F : Type*} [AddCommGroup E] [Module 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] (a : E →ₗ[𝕜] F) :
    ∃ d : F →ₗ[𝕜] E, ∀ x, a (d (a x)) = a x := by
  obtain ⟨r, hr⟩ := a.rangeRestrict.exists_rightInverse_of_surjective a.range_rangeRestrict
  obtain ⟨d, hd⟩ := r.exists_extend
  refine ⟨d, fun x => ?_⟩
  have h : d (a x) = r (a.rangeRestrict x) :=
    LinearMap.congr_fun hd (a.rangeRestrict x)
  rw [h]
  exact congrArg Subtype.val (LinearMap.congr_fun hr (a.rangeRestrict x))

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {N m k s : ℕ}

private noncomputable def act (A : Matrix (Fin m) (Fin N) 𝕜) :
    (Fin N → X) →L[𝕜] (Fin m → X) :=
  ContinuousLinearMap.pi fun i => ∑ j, A i j •
    (ContinuousLinearMap.proj j : (Fin N → X) →L[𝕜] X)

private theorem act_apply (A : Matrix (Fin m) (Fin N) 𝕜) (x : Fin N → X) (i : Fin m) :
    act A x i = ∑ j, A i j • x j := by
  simp [act]

private theorem act_mul (A : Matrix (Fin m) (Fin N) 𝕜)
    (D : Matrix (Fin N) (Fin k) 𝕜) (x : Fin k → X) :
    act (A * D) x = act A (act D x) := by
  funext i
  simp only [act_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

private theorem splitAct (A : Matrix (Fin m) (Fin N) 𝕜) :
    ∃ d : (Fin m → X) →L[𝕜] (Fin N → X), ∀ x, act A (d (act A x)) = act A x := by
  obtain ⟨r, hr⟩ := splitLinear (Matrix.toLin' A)
  let D := Matrix.toLin'.symm r
  have h : A * D * A = A := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, show Matrix.toLin' D = r from
      Matrix.toLin'.apply_symm_apply r]
    exact LinearMap.ext hr
  exact ⟨act D, fun x => by rw [← act_mul, ← act_mul, h]⟩

private theorem splitProd {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [FiniteDimensional 𝕜 G] (a : E →L[𝕜] F) (b : E →L[𝕜] G)
    (d : F →L[𝕜] E) (hd : ∀ x, a (d (a x)) = a x) :
    ∃ q : (F × G) →L[𝕜] E, ∀ x, (a.prod b) (q (a x, b x)) = (a x, b x) := by
  let K := LinearMap.ker a.toLinearMap
  obtain ⟨r, hr⟩ := splitLinear (b.toLinearMap.comp K.subtype)
  let R : G →L[𝕜] K := ⟨r, r.continuous_of_finiteDimensional⟩
  let u := d.comp (ContinuousLinearMap.fst 𝕜 F G)
  let v := ContinuousLinearMap.snd 𝕜 F G - b.comp u
  refine ⟨u + K.subtypeL.comp (R.comp v), fun x => ?_⟩
  let z : K := ⟨x - d (a x), by
    change a (x - d (a x)) = 0
    rw [map_sub, hd, sub_self]⟩
  have h : b (R (b z.val)).val = b z.val := hr z
  change b (R (b (x - d (a x)))).val = b (x - d (a x)) at h
  rw [map_sub] at h
  let w := R (b x - b (d (a x)))
  change (a (d (a x) + w.val), b (d (a x) + w.val)) = _
  have hw : a w.val = 0 := w.property
  rw [map_add, hd, hw, add_zero, map_add, show b w.val = _ from h, add_sub_cancel]

private theorem closedSplit {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (L : E →L[𝕜] F)
    (q : F →L[𝕜] E) (hq : ∀ x, L (q (L x)) = L x) :
    IsClosed (Set.range L) ∧ ∃ Q : L.range →L[𝕜] E, ∀ w, L (Q w) = w.val := by
  have he : Set.range L = {y | L (q y) = y} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact hq x
    · exact fun h => ⟨q y, h⟩
  constructor
  · rw [he]
    exact isClosed_eq (L.continuous.comp q.continuous) continuous_id
  · refine ⟨q.comp L.range.subtypeL, fun w => ?_⟩
    exact Set.ext_iff.mp he w.val |>.mp w.property

theorem equationRange : EquationRangeSpec := by
  intro 𝕜 X _ _ _ N m s A f
  let b : (Fin N → X) →L[𝕜] (Fin s → 𝕜) :=
    ContinuousLinearMap.pi fun l => ∑ j, (f l j).comp
      (ContinuousLinearMap.proj j : (Fin N → X) →L[𝕜] X)
  obtain ⟨d, hd⟩ := splitAct (X := X) A
  obtain ⟨q, hq⟩ := splitProd (act A) b d hd
  refine ⟨(act A).prod b, ?_, closedSplit _ q hq⟩
  intro x
  apply Prod.ext
  · funext i
    exact act_apply A x i
  · funext l
    simp [b]

end JointAnalysis.AN08
