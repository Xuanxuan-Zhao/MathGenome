import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PT_Straightening
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PT_FiniteStages
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Matrix.Order

/-! Tubular straightening of a transverse finite-stage Thom map. -/

namespace JointGeometry.PT

open JointGeometry.PT.Specs
open JointGeometry.PTCollapse.Specs JointGeometry.MO.Specs JointGeometry.Spectra.Specs
open JointGeometry.UniversalBundle JointGeometry.RelativeSmoothing
open SmoothManifolds.EuclideanTubularData (NormalTotal normalAddition)
open SmoothManifolds.ModelData (Euclidean)
open Matrix Set Topology
open scoped unitInterval

open private diskClass_eq_basepoint_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann
open private continuous_cubePoint continuous_finiteDiskClass continuous_squaredLength normalMap_length
  ClosedDisk closedDisk_compact diskAddition diskAddition_injective innerImage innerImage_open
  gauss tube projectorMatrix projectorMatrix_mulVec
  cubePoint_boundary from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PTCollapse_Closed
open private finiteThom_t2 from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO
open private normalDerivative_range from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PT_FiniteStages

section PolarNormalMap

open scoped MatrixOrder Matrix.Norms.L2Operator

private noncomputable def normalGram {q N : ℕ}
    (P : Matrix (Fin q) (Fin q) ℝ) (D : Matrix (Fin N) (Fin q) ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  Dᵀ * D + (1 - P)

private theorem normalGram_posDef {q n N : ℕ} (P : Grassmannian n q)
    (D : Matrix (Fin N) (Fin q) ℝ) (hD : ∀ v ∈ plane P, D *ᵥ v = 0 → v = 0) :
    (normalGram P.val D).PosDef := by
  let R := 1 - P.val
  have hRs : Rᵀ = R := by simp [R, P.property.1]
  have hRR : Rᵀ * R = R := by
    rw [hRs]
    dsimp [R]
    rw [sub_mul, one_mul, mul_sub, mul_one, P.property.2.1, sub_self, sub_zero]
  have hG : normalGram P.val D = Dᵀ * D + Rᵀ * R := by
    rw [hRR]
    rfl
  rw [hG]
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact (Matrix.posSemidef_conjTranspose_mul_self D).isHermitian.add
      (Matrix.posSemidef_conjTranspose_mul_self R).isHermitian
  · intro v hv
    change 0 < v ⬝ᵥ ((Dᵀ * D + Rᵀ * R) *ᵥ v)
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec v Dᵀ D, ← mulVec_mulVec v Rᵀ R,
      dotProduct_mulVec v Dᵀ, dotProduct_mulVec v Rᵀ,
      ← mulVec_transpose Dᵀ v, ← mulVec_transpose Rᵀ v, transpose_transpose, transpose_transpose]
    have hsum (w : Fin q → ℝ) : w ⬝ᵥ w = squaredLength w := by
      simp [dotProduct, squaredLength, pow_two]
    have hsum' (w : Fin N → ℝ) : w ⬝ᵥ w = squaredLength w := by
      simp [dotProduct, squaredLength, pow_two]
    rw [hsum, hsum']
    have h₁ := squaredLength_nonneg (D *ᵥ v)
    have h₂ := squaredLength_nonneg (R *ᵥ v)
    by_contra h
    push Not at h
    have hhD : D *ᵥ v = 0 := (squaredLength_eq_zero_iff _).1 (by linarith)
    have hhR : R *ᵥ v = 0 := (squaredLength_eq_zero_iff _).1 (by linarith)
    have hvP : v ∈ plane P := by
      dsimp [R] at hhR
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at hhR
      exact (UniversalBundle.memPlane _ _).2 hhR.symm
    exact hv (hD _ hvP hhD)

private noncomputable def polarNormalMatrix {q N : ℕ}
    (P : Matrix (Fin q) (Fin q) ℝ) (D : Matrix (Fin N) (Fin q) ℝ) :
    Matrix (Fin N) (Fin q) ℝ :=
  D * (CFC.sqrt (normalGram P D))⁻¹

private theorem continuous_polarNormalMatrix {X : Type*} [TopologicalSpace X] {q N : ℕ}
    {P : X → Matrix (Fin q) (Fin q) ℝ} {D : X → Matrix (Fin N) (Fin q) ℝ}
    (hP : Continuous P) (hD : Continuous D) (hG : ∀ x, (normalGram (P x) (D x)).PosDef) :
    Continuous (fun x => polarNormalMatrix (P x) (D x)) := by
  have hg : Continuous (fun x => normalGram (P x) (D x)) :=
    (hD.matrix_transpose.matrix_mul hD).add (continuous_const.sub hP)
  have hs := CFC.continuousOn_sqrt.comp_continuous hg (fun x => (hG x).posSemidef.nonneg)
  apply hD.matrix_mul
  apply continuous_iff_continuousAt.mpr
  intro x
  have hu : IsUnit (CFC.sqrt (normalGram (P x) (D x))) :=
    (CFC.isUnit_sqrt_iff _ (hG x).posSemidef.nonneg).2 (hG x).isUnit
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hd : ContinuousAt Ring.inverse (CFC.sqrt (normalGram (P x) (D x))).det := by
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  exact (continuousAt_matrix_inv _ hd).comp (x := x) (hs.continuousAt (x := x))

private theorem polarNormalMatrix_data {q n N : ℕ} (P : Grassmannian n q)
    (Q : Grassmannian n N) (D : Matrix (Fin N) (Fin q) ℝ)
    (hDP : D * P.val = D)
    (hD : ∀ v ∈ plane P, D *ᵥ v = 0 → v = 0)
    (hR : Set.range D.mulVec = (plane Q : Set (Fin N → ℝ))) :
    let A := polarNormalMatrix P.val D
    Aᵀ * A = P.val ∧ A * Aᵀ = Q.val ∧
    ∀ t : I,
      let L (v : plane P) := (1 - (t : ℝ)) • (D *ᵥ v.val) + (t : ℝ) • (A *ᵥ v.val)
      Function.Injective L ∧ Set.range L = (plane Q : Set (Fin N → ℝ)) := by
  let C := normalGram P.val D
  let S := CFC.sqrt C
  let T := S⁻¹
  let A := D * T
  have hC : C.PosDef := normalGram_posDef P D hD
  have hs : 0 ≤ S := CFC.sqrt_nonneg C
  have hS : S * S = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  have hSu : IsUnit S := (CFC.isUnit_sqrt_iff _ hC.posSemidef.nonneg).mpr hC.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hSu
  have hTS : T * S = 1 := Matrix.nonsing_inv_mul _ hSdet
  have hST : S * T = 1 := Matrix.mul_nonsing_inv _ hSdet
  have hTs : Tᵀ = T := by
    have hsymm : Sᵀ = S := by simpa using hs.posSemidef.isHermitian.eq
    rw [show T = S⁻¹ from rfl, Matrix.transpose_nonsing_inv, hsymm]
  have hPD : P.val * Dᵀ = Dᵀ := by
    simpa [Matrix.transpose_mul, P.property.1] using congrArg Matrix.transpose hDP
  have hCP : Commute C P.val := by
    change (Dᵀ * D + (1 - P.val)) * P.val = P.val * (Dᵀ * D + (1 - P.val))
    rw [add_mul, mul_add, Matrix.mul_assoc Dᵀ D, hDP, ← Matrix.mul_assoc P.val Dᵀ, hPD,
      sub_mul, mul_sub, one_mul, mul_one, P.property.2.1, sub_self]
  have hSP : S * P.val = P.val * S :=
    (hCP.cfcₙ_nnreal NNReal.sqrt).eq
  have hTP : T * P.val = P.val * T := by
    calc
      T * P.val = T * (P.val * S) * T := by rw [Matrix.mul_assoc T (P.val * S) T, Matrix.mul_assoc P.val S T, hST, Matrix.mul_one]
      _ = P.val * T := by rw [← hSP, ← Matrix.mul_assoc T S P.val, hTS, one_mul]
  have hAP : A * P.val = A := by
    change D * T * P.val = D * T
    rw [Matrix.mul_assoc, hTP, ← Matrix.mul_assoc, hDP]
  have hAA : Aᵀ * A = P.val := by
    have hAP' : Aᵀ * A * P.val = Aᵀ * A := by rw [Matrix.mul_assoc, hAP]
    have hCP' : (Dᵀ * D) * P.val = C * P.val := by
      change _ = (Dᵀ * D + (1 - P.val)) * P.val
      rw [add_mul, sub_mul, one_mul, P.property.2.1, sub_self, add_zero]
    have hTCT : T * C * T = 1 := by
      rw [← hS, ← Matrix.mul_assoc T, hTS, one_mul, hST]
    calc
      Aᵀ * A = Aᵀ * A * P.val := hAP'.symm
      _ = T * ((Dᵀ * D) * P.val) * T := by
        change (D * T)ᵀ * (D * T) * P.val = _
        simp only [Matrix.transpose_mul, hTs, Matrix.mul_assoc, hTP]
      _ = T * C * T * P.val := by
        rw [hCP']
        simp only [Matrix.mul_assoc, hTP]
      _ = P.val := by rw [hTCT, one_mul]
  have hAS : A * S = D := by change D * T * S = D; rw [Matrix.mul_assoc, hTS, Matrix.mul_one]
  have hAR : Set.range A.mulVec = Set.range D.mulVec := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨T *ᵥ x, Matrix.mulVec_mulVec x D T⟩
    · rintro ⟨x, rfl⟩
      exact ⟨S *ᵥ x, (Matrix.mulVec_mulVec _ _ _).trans (by rw [hAS])⟩
  have hQA : Q.val * A = A := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec]
    apply (UniversalBundle.memPlane _ _).mp
    change A *ᵥ x ∈ (plane Q : Set (Fin N → ℝ))
    rw [← hR, ← hAR]
    exact ⟨x, rfl⟩
  have hAQ : A * Aᵀ = Q.val := by
    have hQAA : Q.val * (A * Aᵀ) = A * Aᵀ := by rw [← Matrix.mul_assoc, hQA]
    have hAAQ : A * Aᵀ * Q.val = A * Aᵀ := by
      simpa [Matrix.transpose_mul, P.property.1, Q.property.1, ← Matrix.mul_assoc] using
        congrArg Matrix.transpose hQAA
    apply Matrix.mulVec_injective
    funext x
    have hx : Q.val *ᵥ x ∈ plane Q :=
      (UniversalBundle.memPlane _ _).mpr (by rw [Matrix.mulVec_mulVec, Q.property.2.1])
    obtain ⟨y, hy⟩ : Q.val *ᵥ x ∈ Set.range A.mulVec := (hAR.trans hR).symm ▸ hx
    change (A * Aᵀ) *ᵥ x = Q.val *ᵥ x
    rw [← hAAQ, ← Matrix.mulVec_mulVec, ← hy, Matrix.mulVec_mulVec, Matrix.mul_assoc, hAA, hAP]
  refine ⟨hAA, hAQ, ?_⟩
  intro t
  let M := (1 - (t : ℝ)) • S + (t : ℝ) • (1 : Matrix (Fin q) (Fin q) ℝ)
  have hMc : Commute P.val M := by
    change P.val * M = M * P.val
    simp [M, mul_add, add_mul, hSP]
  have hM : M.PosDef := by
    have hSd := hs.posSemidef.posDef_iff_isUnit.mpr hSu
    have ht₀ := t.property.1
    have ht₁ := t.property.2
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · exact ((hs.posSemidef.smul (sub_nonneg.mpr ht₁)).add
        (Matrix.PosSemidef.one.smul ht₀)).isHermitian
    · intro x hx
      have h₁ := hSd.dotProduct_mulVec_pos hx
      have h₂ := (Matrix.PosDef.one : (1 : Matrix (Fin q) (Fin q) ℝ).PosDef).dotProduct_mulVec_pos hx
      change 0 < star x ⬝ᵥ (((1 - (t : ℝ)) • S + (t : ℝ) • 1) *ᵥ x)
      rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
      change 0 < (1 - (t : ℝ)) * (star x ⬝ᵥ (S *ᵥ x)) + (t : ℝ) * (star x ⬝ᵥ (1 *ᵥ x))
      rcases eq_or_lt_of_le ht₀ with ht | ht
      · have ht' : (t : ℝ) = 0 := ht.symm
        simpa [ht'] using h₁
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht₁) h₁.le) (mul_pos ht h₂)
  have hMu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  have hMplane (v) (hv : v ∈ plane P) : M *ᵥ v ∈ plane P := by
    rw [UniversalBundle.memPlane] at hv ⊢
    rw [Matrix.mulVec_mulVec, hMc.eq, ← Matrix.mulVec_mulVec, hv]
  have hAinj {v w} (hv : v ∈ plane P) (hw : w ∈ plane P) (h : A *ᵥ v = A *ᵥ w) :
      v = w := by
    have hh := congrArg (Aᵀ *ᵥ ·) h
    simpa only [Matrix.mulVec_mulVec, hAA, (UniversalBundle.memPlane _ _).mp hv,
      (UniversalBundle.memPlane _ _).mp hw] using hh
  have hfactor (v : plane P) :
      (1 - (t : ℝ)) • (D *ᵥ v.val) + (t : ℝ) • (A *ᵥ v.val) = (A * M) *ᵥ v.val := by
    simp [M, Matrix.mul_add, Matrix.mul_smul, hAS, Matrix.add_mulVec, Matrix.smul_mulVec]
  refine ⟨?_, ?_⟩
  · intro v w he
    apply Subtype.ext
    change (1 - (t : ℝ)) • (D *ᵥ v.val) + (t : ℝ) • (A *ᵥ v.val) =
      (1 - (t : ℝ)) • (D *ᵥ w.val) + (t : ℝ) • (A *ᵥ w.val) at he
    simp only [hfactor, ← Matrix.mulVec_mulVec] at he
    have hh := hAinj (hMplane _ v.property) (hMplane _ w.property) he
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMu, Matrix.one_mulVec]
      using congrArg (M⁻¹ *ᵥ ·) hh
  · ext y
    constructor
    · rintro ⟨v, rfl⟩
      change ((1 - (t : ℝ)) • (D *ᵥ v.val) + (t : ℝ) • (A *ᵥ v.val)) ∈ plane Q
      rw [hfactor]
      change (A * M) *ᵥ v.val ∈ (plane Q : Set (Fin N → ℝ))
      rw [← hR, ← hAR]
      exact ⟨M *ᵥ v.val, Matrix.mulVec_mulVec v.val A M⟩
    · intro hy
      obtain ⟨w, hw⟩ : y ∈ Set.range A.mulVec := (hAR.trans hR).symm ▸ hy
      let p := P.val *ᵥ w
      have hp : p ∈ plane P :=
        (UniversalBundle.memPlane _ _).mpr (by rw [Matrix.mulVec_mulVec, P.property.2.1])
      let v := M⁻¹ *ᵥ p
      have hv : v ∈ plane P := by
        apply (UniversalBundle.memPlane _ _).mpr
        have hc : M *ᵥ (P.val *ᵥ v) = M *ᵥ v := by
          rw [Matrix.mulVec_mulVec, ← hMc.eq, ← Matrix.mulVec_mulVec]
          have hv' : M *ᵥ v = p := by
            change M *ᵥ (M⁻¹ *ᵥ p) = _
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMu, Matrix.one_mulVec]
          rw [hv', (UniversalBundle.memPlane _ _).mp hp]
        simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc M⁻¹ M, Matrix.nonsing_inv_mul _ hMu, one_mul, Matrix.one_mulVec]
          using congrArg (M⁻¹ *ᵥ ·) hc
      refine ⟨⟨v, hv⟩, ?_⟩
      change (1 - (t : ℝ)) • (D *ᵥ v) + (t : ℝ) • (A *ᵥ v) = y
      rw [hfactor ⟨v, hv⟩, ← Matrix.mulVec_mulVec]
      change A *ᵥ (M *ᵥ (M⁻¹ *ᵥ (P.val *ᵥ w))) = y
      rw [Matrix.mulVec_mulVec _ M M⁻¹, Matrix.mul_nonsing_inv _ hMu, Matrix.one_mulVec,
        Matrix.mulVec_mulVec, hAP]
      exact hw

/-- Orthogonalize the extracted normal derivative in the same target
finite stage. The straight-line comparison remains an isomorphism
onto the pulled-back tautological plane. -/
theorem exists_isometric_normalDerivative {d n : ℕ} {f : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f) :
    ∃ (G : GaussMap F.preimage) (A : NormalMap G F.ambientDim),
      A.classifying = transverseClassifying F ∧
      ∀ (x : F.preimage.carrier) (t : I),
        let L (v : JointGeometry.Smooth.normalFiber F.preimage.manifold Subtype.val x) :=
          (1 - (t : ℝ)) • normalDerivative F.loop x.val v.val +
            (t : ℝ) • (A.matrix x *ᵥ v.val)
        Function.Injective L ∧ Set.range L = (plane (A.classifying x) : Set _) := by
  let G := gauss F.preimage
  let Q := transverseClassifying F
  let D (x : F.preimage.carrier) := ((normalDerivative F.loop x.val).toLinearMap).toMatrix'
  have hDvec (x : F.preimage.carrier) (v : Fin (d + n) → ℝ) :
      D x *ᵥ v = normalDerivative F.loop x.val v := by
    change (D x).toLin' v = _
    simp [D]
  have hcont : Continuous D := by
    apply continuous_matrix
    intro i j
    change Continuous (fun x : F.preimage.carrier => normalDerivative F.loop x.val (Pi.single j 1) i)
    exact (continuous_apply i).comp
      ((continuous_normalDerivative F).clm_apply continuous_const)
  have hDP (x : F.preimage.carrier) : D x * (G.toContinuousMap x).val = D x := by
    apply Matrix.mulVec_injective
    funext v
    let P := (tube F.preimage).projector x
    let T := JointGeometry.Smooth.ambientTangent F.preimage.manifold Subtype.val x
    let N := JointGeometry.Smooth.normalFiber F.preimage.manifold Subtype.val x
    let H := T.prodEquivOfIsCompl N (SmoothManifolds.EuclideanTubular.isCompl_dotOrthogonal T)
    let z := H.symm v
    have hv : z.1.val + z.2.val = v := H.apply_symm_apply v
    have ht : normalDerivative F.loop x.val z.1.val = 0 :=
      LinearMap.mem_ker.mp (F.tangent_eq x ▸ z.1.property)
    have hp : P v = z.2.val := by
      rw [← hv, map_add, (tube F.preimage).isProjector.2.1 x _ z.1.property,
        (tube F.preimage).isProjector.2.2.1 x _ z.2.property, zero_add]
    change (D x * projectorMatrix F.preimage x) *ᵥ v = _
    rw [← Matrix.mulVec_mulVec, projectorMatrix_mulVec, hp, hDvec, hDvec, ← hv, map_add, ht, zero_add]
  have hinj (x : F.preimage.carrier) (v : Fin (d + n) → ℝ)
      (hv : v ∈ plane (G.toContinuousMap x)) (hv₀ : D x *ᵥ v = 0) : v = 0 := by
    have hn : v ∈ JointGeometry.Smooth.normalFiber F.preimage.manifold Subtype.val x :=
      G.plane_eq x ▸ hv
    have ht : v ∈ JointGeometry.Smooth.ambientTangent F.preimage.manifold Subtype.val x :=
      (F.tangent_eq x).symm ▸ LinearMap.mem_ker.mpr ((hDvec x v).symm.trans hv₀)
    exact (SmoothManifolds.EuclideanTubular.isCompl_dotOrthogonal
      (JointGeometry.Smooth.ambientTangent F.preimage.manifold Subtype.val x)).disjoint.le_bot
        ⟨ht, hn⟩
  have hR (x : F.preimage.carrier) :
      Set.range (D x).mulVec = (plane (Q x) : Set (Fin F.ambientDim → ℝ)) := by
    have h := (normalDerivative_range F x).choose_spec.2.2
    change LinearMap.range (normalDerivative F.loop x.val).toLinearMap = plane (Q x) at h
    rw [← h]
    ext v
    exact exists_congr (fun w => by change D x *ᵥ w = v ↔ normalDerivative F.loop x.val w = v; rw [hDvec])
  let A : NormalMap G F.ambientDim :=
    { classifying := Q
      matrix := ⟨fun x => polarNormalMatrix (G.toContinuousMap x).val (D x),
        continuous_polarNormalMatrix
          (continuous_subtype_val.comp G.toContinuousMap.continuous) hcont
          (fun x => normalGram_posDef (G.toContinuousMap x) (D x) (hinj x))⟩
      initial := fun x => (polarNormalMatrix_data (G.toContinuousMap x) (Q x)
        (D x) (hDP x) (hinj x) (hR x)).1
      final := fun x => (polarNormalMatrix_data (G.toContinuousMap x) (Q x)
        (D x) (hDP x) (hinj x) (hR x)).2.1 }
  refine ⟨G, A, rfl, fun x t => ?_⟩
  let e : JointGeometry.Smooth.normalFiber F.preimage.manifold Subtype.val x ≃ₗ[ℝ]
      plane (G.toContinuousMap x) := LinearEquiv.ofEq _ _ (G.plane_eq x).symm
  let k (v : plane (G.toContinuousMap x)) :=
    (1 - (t : ℝ)) • (D x *ᵥ v.val) + (t : ℝ) • (A.matrix x *ᵥ v.val)
  have he (v : JointGeometry.Smooth.normalFiber F.preimage.manifold Subtype.val x) :
      (e v).val = v.val := rfl
  have hk : Function.Injective k ∧ Set.range k = (plane (Q x) : Set _) :=
    (polarNormalMatrix_data (G.toContinuousMap x) (Q x) (D x) (hDP x) (hinj x) (hR x)).2.2 t
  have hEq : (fun v : JointGeometry.Smooth.normalFiber F.preimage.manifold Subtype.val x =>
    (1 - (t : ℝ)) • normalDerivative F.loop x.val v.val + (t : ℝ) • (A.matrix x *ᵥ v.val)) =
      k ∘ e := by
    funext v
    change _ = (1 - (t : ℝ)) • (D x *ᵥ (e v).val) + (t : ℝ) • (A.matrix x *ᵥ (e v).val)
    rw [he, hDvec]
  let L (v : JointGeometry.Smooth.normalFiber F.preimage.manifold Subtype.val x) :=
    (1 - (t : ℝ)) • normalDerivative F.loop x.val v.val + (t : ℝ) • (A.matrix x *ᵥ v.val)
  change Function.Injective L ∧ Set.range L = (plane (Q x) : Set (Fin F.ambientDim → ℝ))
  have hL : L = k ∘ e := hEq
  rw [hL]
  exact ⟨hk.1.comp e.injective, (Set.range_comp k e).trans
    (by rw [e.surjective.range_eq, Set.image_univ, hk.2])⟩

end PolarNormalMap

section RadialCutoff

private noncomputable def radialTautological {n N : ℕ} (r : ℝ) (hr : 0 < r) (p : Tautological n (Fin N)) :
    Disk n (Fin N) :=
  let a := max r (Real.sqrt (squaredLength p.val.2))
  ⟨scaleTotal a⁻¹ p, by
    have ha : 0 < a := hr.trans_le (le_max_left _ _)
    have hsq : squaredLength p.val.2 ≤ a ^ 2 := by
      calc
        _ = (Real.sqrt (squaredLength p.val.2)) ^ 2 :=
          (Real.sq_sqrt (squaredLength_nonneg _)).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    change squaredLength (a⁻¹ • p.val.2) ≤ 1
    rw [squaredLength_smul]
    calc
      _ ≤ a⁻¹ ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ ha.ne', one_pow]⟩

private noncomputable def radialDisk {n N : ℕ} (r : ℝ) (hr : 0 < r)
    (p : Disk n (Fin N)) : Disk n (Fin N) :=
  radialTautological r hr p.val

private theorem radialDisk_onSphere {n N : ℕ} {r : ℝ} (hr : 0 < r) {p : Disk n (Fin N)}
    (hp : r ≤ Real.sqrt (squaredLength p.val.val.2)) : onSphere (radialDisk r hr p) := by
  have ha := hr.trans_le hp
  change squaredLength ((max r (Real.sqrt (squaredLength p.val.val.2)))⁻¹ • p.val.val.2) = 1
  rw [max_eq_right hp, squaredLength_smul]
  calc
    _ = (Real.sqrt (squaredLength p.val.val.2))⁻¹ ^ 2 *
        (Real.sqrt (squaredLength p.val.val.2)) ^ 2 := by rw [Real.sq_sqrt (squaredLength_nonneg _)]
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ ha.ne', one_pow]

private theorem radialDisk_one {n N : ℕ} (p : Disk n (Fin N)) :
    radialDisk 1 one_pos p = p := by
  have ha : Real.sqrt (squaredLength p.val.val.2) ≤ 1 := by
    exact (Real.sqrt_le_sqrt p.property).trans_eq Real.sqrt_one
  apply Subtype.ext
  apply Subtype.ext
  change (p.val.val.1, (max 1 (Real.sqrt (squaredLength p.val.val.2)))⁻¹ • p.val.val.2) = p.val.val
  rw [max_eq_left ha, inv_one, one_smul]

private noncomputable def cutoffRadius (r : ℝ) (t : I) : ℝ :=
  1 - (t : ℝ) + (t : ℝ) * r

private theorem cutoffRadius_mem {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (t : I) :
    cutoffRadius r t ∈ Ioc (0 : ℝ) 1 := by
  have h₀ := t.property.1
  have h₁ := t.property.2
  change 0 < 1 - (t : ℝ) + (t : ℝ) * r ∧ 1 - (t : ℝ) + (t : ℝ) * r ≤ 1
  exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hr')],
    by nlinarith [mul_nonneg h₀ (sub_nonneg.mpr hr')]⟩

private noncomputable def radialDiskFamily {n N : ℕ} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    C(I × Disk n (Fin N), Disk n (Fin N)) :=
  ⟨fun z => radialDisk (cutoffRadius r z.1) (cutoffRadius_mem hr hr' z.1).1 z.2, by
    let a (z : I × Disk n (Fin N)) := max (cutoffRadius r z.1)
      (Real.sqrt (squaredLength z.2.val.val.2))
    have h : Continuous (fun z : I × Disk n (Fin N) => z.2.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    have ha : Continuous a := by
      have ht : Continuous (fun z : I × Disk n (Fin N) => cutoffRadius r z.1) := by
        unfold cutoffRadius
        fun_prop
      exact ht.max (Real.continuous_sqrt.comp (continuous_squaredLength.comp h.snd))
    have hne (z : I × Disk n (Fin N)) : a z ≠ 0 :=
      ((cutoffRadius_mem hr hr' z.1).1.trans_le (le_max_left _ _)).ne'
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact h.fst.prodMk ((ha.inv₀ hne).smul h.snd)⟩

/-- A based radial homotopy on the finite Thom quotient. At the final time
points with radius at least the cutoff become the basepoint, and the
remaining fiber coordinates are scaled by the inverse cutoff radius. -/
theorem exists_radial_cutoff {n N : ℕ} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ H : C(I × FiniteThom n (Fin N), FiniteThom n (Fin N)),
      (∀ y, H (0, y) = y) ∧ (∀ t, H (t, basepoint onSphere) = basepoint onSphere) ∧
      ∀ p : Disk n (Fin N),
        H (1, diskClass onSphere p) = diskClass onSphere (radialDisk r hr p) := by
  let K : C(I × Disk n (Fin N), FiniteThom n (Fin N)) :=
    ⟨fun z => diskClass onSphere (radialDiskFamily hr hr' z),
      (continuous_finiteDiskClass n N).comp (radialDiskFamily hr hr').continuous⟩
  let G (z : Unit ⊕ Disk n (Fin N)) : C(I, FiniteThom n (Fin N)) :=
    match z with
    | .inl _ => ContinuousMap.const _ (basepoint onSphere)
    | .inr p => K.comp ⟨fun t => (t, p), continuous_id.prodMk continuous_const⟩
  have hG : Continuous G := by
    apply continuous_sum_dom.mpr
    refine ⟨continuous_const, ?_⟩
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact K.continuous.comp continuous_swap
  let L : C(I × (Unit ⊕ Disk n (Fin N)), FiniteThom n (Fin N)) :=
    ⟨fun z => G z.2 z.1,
      (ContinuousMap.continuous_uncurry_of_continuous ⟨G, hG⟩).comp continuous_swap⟩
  have hL (t : I) (p : Unit ⊕ Disk n (Fin N)) (hp : Sum.elim (fun _ => True) onSphere p) :
      L (t, p) = basepoint onSphere := by
    cases p with
    | inl z => rfl
    | inr p =>
      change squaredLength p.val.val.2 = 1 at hp
      apply (diskClass_eq_basepoint_iff _).mpr
      apply radialDisk_onSphere (cutoffRadius_mem hr hr' t).1
      simpa [hp] using (cutoffRadius_mem hr hr' t).2
  let H := liftInterval (r := basedCollapseRel onSphere) L (fun t p q hpq => (hL t p hpq.1).trans (hL t q hpq.2).symm)
  have hend (t : I) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) (he : cutoffRadius r t = s)
      (p : Disk n (Fin N)) :
      H (t, diskClass onSphere p) = diskClass onSphere (radialDisk s hs.1 p) := by
    change diskClass onSphere (radialDisk (cutoffRadius r t) (cutoffRadius_mem hr hr' t).1 p) = _
    exact congrArg (fun a : Ioc (0 : ℝ) 1 => diskClass onSphere (radialDisk a.val a.property.1 p))
      (Subtype.ext he : (⟨_, cutoffRadius_mem hr hr' t⟩ : Ioc (0 : ℝ) 1) = ⟨s, hs⟩)
  refine ⟨H, ?_, fun _ => rfl, fun p => hend 1 r ⟨hr, hr'⟩ (by simp [cutoffRadius]) p⟩
  · intro y
    induction y using Quot.inductionOn with
    | _ y =>
      cases y with
      | inl z => cases z; rfl
      | inr p =>
        change H (0, diskClass onSphere p) = diskClass onSphere p
        rw [hend 0 1 ⟨one_pos, le_rfl⟩ (by simp [cutoffRadius]), radialDisk_one]

private noncomputable def fiberRadiusSq {n N : ℕ} (y : FiniteThom n (Fin N)) : ℝ :=
  1 - (coordinates y).1

private theorem fiberRadiusSq_disk {n N : ℕ} (p : Disk n (Fin N)) :
    fiberRadiusSq (diskClass onSphere p) = squaredLength p.val.val.2 := by
  exact sub_sub_cancel 1 _

private theorem fiberRadiusSq_basepoint {n N : ℕ} :
    fiberRadiusSq (basepoint (@onSphere n (Fin N) _)) = 1 := sub_zero _

private theorem fiberRadiusSq_pos {n N : ℕ} {y : FiniteThom n (Fin N)}
    (hy : y ∉ zeroSection n N) : 0 < fiberRadiusSq y := by
  revert hy
  refine Quot.inductionOn y ?_
  rintro (⟨⟩ | p) h
  · exact lt_of_lt_of_eq one_pos fiberRadiusSq_basepoint.symm
  · change 0 < fiberRadiusSq (diskClass onSphere p)
    rw [fiberRadiusSq_disk]
    exact lt_of_le_of_ne (squaredLength_nonneg _) fun hz =>
      h ((diskClass_mem_zeroSection_iff p).mpr ((squaredLength_eq_zero_iff _).mp hz.symm))

/-- Compact subsets disjoint from the zero section have a common positive
radial cutoff. Both the collapsed point and ordinary disk vectors are
allowed in the compact subset. -/
theorem exists_positive_radial_bound {n N : ℕ} {K : Set (FiniteThom n (Fin N))}
    (hK : IsCompact K) (hz : Disjoint K (zeroSection n N)) :
    ∃ r > (0 : ℝ), r ≤ 1 ∧ ∀ y ∈ K, r ^ 2 ≤ fiberRadiusSq y := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, le_rfl, fun y hy => (Set.notMem_empty y hy).elim⟩
  have hcont : Continuous (fiberRadiusSq (n := n) (N := N)) :=
    continuous_const.sub (continuousCoordinates n N).fst
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  have hp : 0 < fiberRadiusSq y := fiberRadiusSq_pos (fun h => Set.disjoint_left.mp hz hy h)
  let r : ℝ := min 1 (Real.sqrt (fiberRadiusSq y))
  have hr : 0 < r := lt_min one_pos (Real.sqrt_pos.2 hp)
  refine ⟨r, hr, min_le_left _ _, fun z hz' => ?_⟩
  calc
    r^2 ≤ (Real.sqrt (fiberRadiusSq y))^2 := pow_le_pow_left₀ hr.le (min_le_right _ _) _
    _ = fiberRadiusSq y := Real.sq_sqrt hp.le
    _ ≤ fiberRadiusSq z := hmin hz'

/-- A sufficiently small radial homotopy sends a given compact subset
disjoint from the zero section to the basepoint at its final time. -/
theorem exists_supported_radial_cutoff {n N : ℕ} {K : Set (FiniteThom n (Fin N))}
    (hK : IsCompact K) (hz : Disjoint K (zeroSection n N)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r : ℝ) (hr : 0 < r), r < δ ∧
      ∃ H : C(I × FiniteThom n (Fin N), FiniteThom n (Fin N)),
        (∀ y, H (0, y) = y) ∧ (∀ t, H (t, basepoint onSphere) = basepoint onSphere) ∧
        (∀ y ∈ K, H (1, y) = basepoint onSphere) ∧
        ∀ p : Disk n (Fin N),
          H (1, diskClass onSphere p) = diskClass onSphere (radialDisk r hr p) := by
  obtain ⟨a, ha, ha₁, hKbound⟩ := exists_positive_radial_bound hK hz
  let r := min a (δ / 2)
  have hr : 0 < r := lt_min ha (half_pos hδ)
  obtain ⟨H, H₀, Hb, H₁⟩ := exists_radial_cutoff (n := n) (N := N) hr ((min_le_left _ _).trans ha₁)
  refine ⟨r, hr, (min_le_right _ _).trans_lt (half_lt_self hδ), H, H₀, Hb, ?_, ?_⟩
  · intro y
    induction y using Quot.inductionOn with
    | _ y =>
      cases y with
      | inl z => cases z; intro _; exact Hb 1
      | inr p =>
        intro hp
        change H (1, diskClass onSphere p) = basepoint onSphere
        rw [H₁ p, diskClass_eq_basepoint_iff]
        apply radialDisk_onSphere hr
        apply (sq_le_sq₀ hr.le (Real.sqrt_nonneg _)).mp
        rw [Real.sq_sqrt (squaredLength_nonneg _), ← fiberRadiusSq_disk p]
        exact (pow_le_pow_left₀ hr.le (min_le_left _ _) _).trans (hKbound _ hp)
  · exact H₁

end RadialCutoff

section Secant

open scoped ContDiff
open Filter

variable {X E V : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private noncomputable def radialSecant (u : E → V) (b : X → E) (p : X × E × ℝ) : V :=
  if p.2.2 = 0 then fderiv ℝ u (b p.1) p.2.1
  else p.2.2⁻¹ • (u (b p.1 + p.2.2 • p.2.1) - u (b p.1))

/-- A radial difference quotient extends continuously across the zero
parameter whenever the basepoints lie in a smooth region. The strict
derivative estimate controls both endpoints as the basepoint varies. -/
theorem continuous_radialSecant {u : E → V} {b : X → E}
    (hu : Continuous u) (hb : Continuous b)
    (hsm : ∀ x, ContDiffAt ℝ (⊤ : ℕ∞) u (b x)) :
    Continuous (radialSecant u b) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x, v, s⟩
  by_cases hs : s = 0
  · subst s
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let p : X × E × ℝ := (x, v, 0)
    let D := fderiv ℝ u (b x)
    let c := ε / (2 * (‖v‖ + 1))
    have hc : 0 < c := by dsimp [c]; positivity
    have hpair : Tendsto (fun z : X × E × ℝ => (b z.1 + z.2.2 • z.2.1, b z.1))
        (𝓝 p) (𝓝 (b x, b x)) := by
      have hcont : Continuous (fun z : X × E × ℝ => (b z.1 + z.2.2 • z.2.1, b z.1)) := by fun_prop
      simpa [p] using (hcont.continuousAt (x := p)).tendsto
    have hsmall := ((hsm x).hasStrictFDerivAt (by decide)).isLittleO.bound hc
    have hh := hpair.eventually hsmall
    have hv : ∀ᶠ z : X × E × ℝ in 𝓝 p, ‖z.2.1‖ < ‖v‖ + 1 := by
      have h : Continuous (fun z : X × E × ℝ => ‖z.2.1‖) := by fun_prop
      exact (h.continuousAt.tendsto) (eventually_lt_nhds (by dsimp [p]; linarith))
    have hlin : ∀ᶠ z : X × E × ℝ in 𝓝 p, dist (D z.2.1) (D v) < ε / 2 :=
      Metric.tendsto_nhds.mp ((D.continuous.comp (continuous_fst.comp continuous_snd)).continuousAt
        (x := p).tendsto) _ (half_pos hε)
    have hder : ContinuousAt (fun z : X × E × ℝ => fderiv ℝ u (b z.1) z.2.1) p :=
      (((hsm x).continuousAt_fderiv (by decide)).comp (x := p)
        (hb.comp continuous_fst).continuousAt).clm_apply (continuous_fst.comp continuous_snd).continuousAt
    have hzero := Metric.tendsto_nhds.mp hder.tendsto ε hε
    filter_upwards [hh, hv, hlin, hzero] with z hz hvz hl hz₀
    have hval : radialSecant u b p = D v := ite_eq_left rfl
    rw [hval]
    by_cases ht : z.2.2 = 0
    · simpa [radialSecant, ht, p, D] using hz₀
    · rw [radialSecant, ite_eq_right ht]
      have hn : ‖z.2.2‖ ≠ 0 := norm_ne_zero_iff.mpr ht
      have hsub : b z.1 + z.2.2 • z.2.1 - b z.1 = z.2.2 • z.2.1 := by abel
      change ‖u (b z.1 + z.2.2 • z.2.1) - u (b z.1) -
        D (b z.1 + z.2.2 • z.2.1 - b z.1)‖ ≤ c * ‖b z.1 + z.2.2 • z.2.1 - b z.1‖ at hz
      rw [hsub, map_smul, norm_smul] at hz
      have hsec : dist (z.2.2⁻¹ • (u (b z.1 + z.2.2 • z.2.1) - u (b z.1))) (D z.2.1) ≤
          c * ‖z.2.1‖ := by
        rw [dist_eq_norm, ← inv_smul_smul₀ ht (D z.2.1), ← smul_sub, norm_smul, norm_inv]
        calc
          _ ≤ ‖z.2.2‖⁻¹ * (c * (‖z.2.2‖ * ‖z.2.1‖)) :=
            mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr (norm_nonneg _))
          _ = c * ‖z.2.1‖ := by field_simp
      have hbound : c * ‖z.2.1‖ ≤ ε / 2 := by
        calc
          _ ≤ c * (‖v‖ + 1) := mul_le_mul_of_nonneg_left hvz.le hc.le
          _ = ε / 2 := by dsimp [c]; field_simp
      exact (dist_triangle _ (D z.2.1) _).trans_lt (by linarith [hsec.trans hbound])
  · have h : ∀ᶠ z : X × E × ℝ in 𝓝 (x, v, s), z.2.2 ≠ 0 :=
      (continuous_snd.comp continuous_snd).continuousAt.eventually_ne hs
    apply ContinuousAt.congr_of_eventuallyEq _ (h.mono fun z hz => ite_eq_right hz)
    apply ContinuousAt.smul
    · exact (continuous_snd.comp continuous_snd).continuousAt.inv₀ hs
    · fun_prop

end Secant

section LocalTube

open Filter SmoothManifolds.ModelData
open scoped ContDiff Matrix.Norms.Elementwise

private theorem uniform_near_zero {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {W : Set (X × ℝ)} (hW : IsOpen W) (h₀ : ∀ x, (x, (0 : ℝ)) ∈ W) :
    ∃ r > (0 : ℝ), ∀ x t, |t| ≤ r → (x, t) ∈ W := by
  obtain ⟨U, V, _, hV, hU, h0V, hUV⟩ :=
    generalized_tube_lemma (s := (univ : Set X)) isCompact_univ
      (t := ({0} : Set ℝ)) isCompact_singleton hW (fun (x, y) h => by
        obtain rfl := mem_singleton_iff.mp h.2
        exact h₀ x)
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.mp hV 0 (h0V (mem_singleton 0))
  refine ⟨e / 2, half_pos he, fun x t ht => hUV ⟨hU (mem_univ _), hball ?_⟩⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht.trans_lt (half_lt_self he)

private noncomputable def cutoffWeight {N : ℕ} (c : ThomCoordinates N) := max (1 / 2 : ℝ) c.1

private noncomputable def localThomVector {q n N : ℕ}
    (f : CubicalLoop q (finiteThomStage n N)) (x : Euclidean q) : Fin N → ℝ :=
  (cutoffWeight (coordinateMap f x))⁻¹ • (coordinateMap f x).2.2

private noncomputable def localThomProjector {q n N : ℕ}
    (f : CubicalLoop q (finiteThomStage n N)) (x : Euclidean q) : Matrix (Fin N) (Fin N) ℝ :=
  (cutoffWeight (coordinateMap f x))⁻¹ • (coordinateMap f x).2.1

private theorem continuous_coordinateMap {q n N : ℕ}
    (f : CubicalLoop q (finiteThomStage n N)) : Continuous (coordinateMap f) :=
  (continuousCoordinates n N).comp (f.val.continuous.comp
    (continuous_pi fun i => continuous_projIcc.comp
      (((continuous_apply i).add continuous_const).div_const _)))

private theorem continuous_weight {q n N : ℕ} (f : CubicalLoop q (finiteThomStage n N)) :
    Continuous (fun x => (cutoffWeight (coordinateMap f x))⁻¹) :=
  (continuous_const.max (continuous_coordinateMap f).fst).inv₀ fun _ =>
    (half_pos one_pos |>.trans_le (le_max_left _ _)).ne'

private theorem raw_coordinates_disk {q n N : ℕ} (f : CubicalLoop q (finiteThomStage n N))
    (x : Euclidean q) (p : Disk n (Fin N)) (h : f (toCube x) = diskClass onSphere p)
    (ha : (1 / 2 : ℝ) < (coordinateMap f x).1) :
    localThomProjector f x = p.val.val.1.val ∧ localThomVector f x = p.val.val.2 := by
  have he : coordinateMap f x = diskCoordinates p := congrArg coordinates h
  rw [he] at ha
  have hn : (diskCoordinates p).1 ≠ 0 := ((half_pos one_pos).trans ha).ne'
  have hP : (diskCoordinates p).2.1 = (diskCoordinates p).1 • p.val.val.1.val := rfl
  have hv : (diskCoordinates p).2.2 = (diskCoordinates p).1 • p.val.val.2 := rfl
  simp only [localThomProjector, localThomVector, cutoffWeight, he, max_eq_right ha.le,
    hP, hv, smul_smul, inv_mul_cancel₀ hn, one_smul, and_self]

private theorem exists_localThomDisk {q n N : ℕ} (f : CubicalLoop q (finiteThomStage n N))
    (x : Euclidean q) (ha : (1 / 2 : ℝ) < (coordinateMap f x).1) :
    ∃ p : Disk n (Fin N), f (toCube x) = diskClass onSphere p ∧
      localThomProjector f x = p.val.val.1.val ∧ localThomVector f x = p.val.val.2 := by
  have h : f (toCube x) ≠ basepoint onSphere := by
    intro h
    change (1 / 2 : ℝ) < (coordinates (f (toCube x))).1 at ha
    rw [h] at ha
    norm_num at ha
  obtain ⟨p, hp, _⟩ := exists_nonboundary_disk h
  exact ⟨p, hp, raw_coordinates_disk f x p hp ha⟩

private theorem localThomCoordinates_smooth_derivative {q n N : ℕ}
    (f : CubicalLoop q (finiteThomStage n N)) (x : Euclidean q)
    (hc : ContDiffAt ℝ (⊤ : ℕ∞) (coordinateMap f) x)
    (ha : (coordinateMap f x).1 = 1) (hz : (coordinateMap f x).2.2 = 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (localThomProjector f) x ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (localThomVector f) x ∧
      fderiv ℝ (localThomVector f) x = normalDerivative f x := by
  have hNear : ∀ᶠ y in 𝓝 x, (1 / 2 : ℝ) < (coordinateMap f y).1 :=
    hc.fst.continuousAt.tendsto (eventually_gt_nhds (by rw [ha]; norm_num))
  have he : localThomVector f =ᶠ[𝓝 x]
      (fun y => ((coordinateMap f y).1)⁻¹ • (coordinateMap f y).2.2) :=
    hNear.mono fun y hy => by simp only [localThomVector, cutoffWeight, max_eq_right hy.le]
  have hi := hc.fst.inv (by rw [ha]; exact one_ne_zero)
  have hProjector : localThomProjector f =ᶠ[𝓝 x]
      (fun y => ((coordinateMap f y).1)⁻¹ • (coordinateMap f y).2.1) :=
    hNear.mono fun y hy => by simp only [localThomProjector, cutoffWeight, max_eq_right hy.le]
  refine ⟨(hi.smul hc.snd.fst).congr_of_eventuallyEq hProjector,
    (hi.smul hc.snd.snd).congr_of_eventuallyEq he, ?_⟩
  have hD := (hi.differentiableAt (by decide)).hasFDerivAt.smul
    (hc.snd.snd.differentiableAt (by decide)).hasFDerivAt
  have hh : HasFDerivAt (fun y => ((coordinateMap f y).1)⁻¹ • (coordinateMap f y).2.2)
      (normalDerivative f x) x := by
    simpa [normalDerivative, ha, hz] using hD
  exact (hh.congr_of_eventuallyEq he).fderiv

end LocalTube

section TubeAssembly

open SmoothManifolds.ModelData (Euclidean)

private theorem continuous_radialTautological {n N : ℕ} {r : ℝ} (hr : 0 < r) :
    Continuous (radialTautological (n := n) (N := N) r hr) := by
  let a (z : Tautological n (Fin N)) := max r (Real.sqrt (squaredLength z.val.2))
  have hp : Continuous (fun z : Tautological n (Fin N) => z.val) := continuous_subtype_val
  have ha : Continuous a :=
    continuous_const.max (Real.continuous_sqrt.comp (continuous_squaredLength.comp hp.snd))
  have hn (z) : a z ≠ 0 := (hr.trans_le (le_max_left _ _)).ne'
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact hp.fst.prodMk ((ha.inv₀ hn).smul hp.snd)

private theorem radialTautological_onSphere {n N : ℕ} {r : ℝ} (hr : 0 < r)
    {z : Tautological n (Fin N)} (h : r ≤ Real.sqrt (squaredLength z.val.2)) :
    onSphere (radialTautological r hr z) := by
  change squaredLength ((max r (Real.sqrt (squaredLength z.val.2)))⁻¹ • z.val.2) = 1
  rw [max_eq_right h, squaredLength_smul]
  calc
    _ = (Real.sqrt (squaredLength z.val.2))⁻¹ ^ 2 *
        (Real.sqrt (squaredLength z.val.2)) ^ 2 := by rw [Real.sq_sqrt (squaredLength_nonneg _)]
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ (hr.trans_le h).ne', one_pow]

private theorem exists_positive_lowerBound {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {h : X → ℝ} (hh : Continuous h)
    (hpos : ∀ x ∈ K, 0 < h x) :
    ∃ r > (0 : ℝ), ∀ x ∈ K, r ≤ h x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => (Set.notMem_empty x hx).elim⟩
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hh.continuousOn
    exact ⟨h x, hpos x hx, hmin⟩

/-- Glue a homotopy of tubular fiber coordinates into the based Thom map.
At time zero the family must describe the original map on the closed
normal disk, and at time one it must be the isometric normal map applied
to the normal vector. A boundary family with no zeros has a common
radial cutoff by compactness. -/
theorem collapse_of_tube_homotopy {d n : ℕ} {f : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f) (G : GaussMap F.preimage) (U : Placement F.preimage)
    (A : NormalMap G F.ambientDim) (hU : U.extent = 1)
    (B : C(I × ClosedDisk F.preimage U.radius, Tautological n (Fin F.ambientDim)))
    (h₀ : ∀ z : ClosedDisk F.preimage U.radius, ∃ p : Disk n (Fin F.ambientDim),
      p.val = B (0, z) ∧ F.loop (toCube (diskAddition U z)) = diskClass onSphere p)
    (h₁ : ∀ z : ClosedDisk F.preimage U.radius,
      (B (1, z)).val = (A.classifying z.val.val.1, A.matrix z.val.val.1 *ᵥ z.val.val.2))
    (hside : ∀ (t : I) (z : ClosedDisk F.preimage U.radius),
      squaredLength z.val.val.2 = U.radius ^ 2 → (B (t, z)).val.2 ≠ 0) :
    ∃ (V : Placement F.preimage) (g : CubicalLoop (d + n) (thomStage n)),
      V.extent = 1 ∧ IsCollapse V A g ∧ GenLoop.Homotopic f g := by
  let D := ClosedDisk F.preimage U.radius
  let : CompactSpace D := closedDisk_compact G U.radius_pos.le
  let S : Set (I × D) := {z | squaredLength z.2.val.val.2 = U.radius ^ 2}
  have hs : IsCompact S := by
    apply IsClosed.isCompact
    apply isClosed_eq _ continuous_const
    exact continuous_squaredLength.comp
      (continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨a, ha, haS⟩ := exists_positive_lowerBound hs
    (Real.continuous_sqrt.comp (continuous_squaredLength.comp (continuous_snd.comp
      (continuous_subtype_val.comp B.continuous)))) (by
      rintro ⟨t, z⟩ hz
      apply Real.sqrt_pos.2
      apply lt_of_le_of_ne (squaredLength_nonneg _)
      exact fun h => hside t z hz ((squaredLength_eq_zero_iff _).mp h.symm))
  let C : Set (Fin (d + n) → I) := (cubePoint U.extent) ⁻¹' (innerImage U)ᶜ
  have hC : IsCompact C :=
    ((innerImage_open U).isClosed_compl.preimage (continuous_cubePoint U.extent)).isCompact
  have hdis : Disjoint (F.loop '' C) (zeroSection n F.ambientDim) := by
    apply Set.disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ hy
    have hE : cubePoint 1 x ∈ F.preimage.carrier := F.carrier_eq.symm ▸ ⟨x, hy, rfl⟩
    let z : NormalTotal F.preimage.manifold Subtype.val :=
      ⟨(⟨cubePoint 1 x, hE⟩, 0), (JointGeometry.Smooth.normalFiber F.preimage.manifold
        Subtype.val ⟨cubePoint 1 x, hE⟩).zero_mem⟩
    apply hx
    refine ⟨z, ?_, ?_⟩
    · simpa [z, squaredLength] using sq_pos_of_pos U.radius_pos
    · simp [z, hU, normalAddition]
  obtain ⟨r, hr, hrLt, H, H₀, Hb, Hsupport, H₁⟩ :=
    exists_supported_radial_cutoff (hC.image F.loop.val.continuous) hdis
      (lt_min U.radius_pos ha)
  have hrU : r < U.radius := hrLt.trans_le (min_le_left _ _)
  have hra : r ≤ a := hrLt.le.trans (min_le_right _ _)
  let V : Placement F.preimage :=
    ⟨U.tube, r, hr, hrU.trans U.radius_lt, U.extent, U.extent_pos,
     fun z hz i => U.inside z (hz.trans (pow_le_pow_left₀ hr.le hrU.le 2)) i⟩
  obtain ⟨g, hg⟩ := PTCollapse.collapseExists V A
  let inc := finiteToUniversalThom n F.ambientDim
  have hinc : Continuous inc := (continuousThomInclusion n F.ambientDim).2
  let f' : CubicalLoop (d + n) (thomStage n) :=
    ⟨⟨fun x => inc (H (1, F.loop x)), hinc.comp (H.continuous.comp
      (continuous_const.prodMk F.loop.val.continuous))⟩, fun x hx => by
        change inc (H (1, F.loop x)) = _
        rw [GenLoop.boundary F.loop x hx]
        exact congrArg inc (Hb 1)⟩
  have hff' : GenLoop.Homotopic f f' := by
    refine ⟨{ toFun := fun p => inc (H (p.1, F.loop p.2))
              continuous_toFun := hinc.comp (H.continuous.comp
                (continuous_fst.prodMk (F.loop.val.continuous.comp continuous_snd)))
              map_zero_left := fun x => (congrArg inc (H₀ (F.loop x))).trans (F.lifts x)
              map_one_left := fun x => rfl
              prop' := ?_ }⟩
    intro t x hx
    change inc (H (t, F.loop x)) = f x
    rw [GenLoop.boundary F.loop x hx, GenLoop.boundary f x hx]
    exact congrArg inc (Hb t)
  let addTube : C(I × D, I × Euclidean (d + n)) :=
    ⟨fun z => (z.1, diskAddition U z.2),
      continuous_fst.prodMk ((diskAddition U).continuous.comp continuous_snd)⟩
  have hTube : Function.Injective addTube := by
    intro z w h
    have h' : (z.1, diskAddition U z.2) = (w.1, diskAddition U w.2) := h
    exact Prod.ext (congrArg (fun p : I × Euclidean (d + n) => p.1) h')
      (diskAddition_injective U (congrArg (fun p : I × Euclidean (d + n) => p.2) h'))
  let W : Set (I × Euclidean (d + n)) := univ ×ˢ innerImage U
  let b : C(I × D, thomStage n) :=
    ⟨fun z => inc (diskClass onSphere (radialTautological r hr (B z))),
      hinc.comp ((continuous_finiteDiskClass n F.ambientDim).comp
        ((continuous_radialTautological hr).comp B.continuous))⟩
  have hInner {z : NormalTotal F.preimage.manifold Subtype.val} (hz : squaredLength z.val.2 < r ^ 2) :
      squaredLength z.val.2 ≤ U.radius ^ 2 :=
    hz.le.trans (pow_le_pow_left₀ hr.le hrU.le 2)
  refine ⟨V, g, hU, hg, hff'.trans ?_⟩
  apply PTCollapse.Closed.homotopic_of_slab_disk U.extent addTube hTube W
    (isOpen_univ.prod (innerImage_open U)) ?_ b ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨t, x⟩ ⟨_, z, hz, hzx⟩
    exact ⟨(t, ⟨z, hz.le⟩), Prod.ext rfl hzx.symm⟩
  · rintro ⟨t, z⟩ hz
    have hd : squaredLength z.val.val.2 = U.radius ^ 2 :=
      z.property.antisymm (le_of_not_gt fun hh => hz ⟨mem_univ _, z.val, hh, rfl⟩)
    have hh : r ≤ Real.sqrt (squaredLength (B (t, z)).val.2) := hra.trans (haS _ hd)
    exact congrArg inc ((diskClass_eq_basepoint_iff _).mpr (radialTautological_onSphere hr hh))
  · intro t x hx h
    obtain ⟨z, hz, he⟩ := h.2
    obtain ⟨i, hi⟩ := cubePoint_boundary U.extent_pos hx
    have hlt := U.inside z hz.le i
    rw [← he, hi] at hlt
    exact lt_irrefl _ hlt
  · rintro x ⟨t, z⟩ h
    have ht : t = 0 := congrArg Prod.fst h
    have hx : diskAddition U z = cubePoint U.extent x := congrArg Prod.snd h
    obtain ⟨p, hp, hzp⟩ := h₀ z
    change inc (diskClass onSphere (radialTautological r hr (B (t, z)))) =
      inc (H (1, F.loop x))
    have hx' : toCube (diskAddition U z) = x := by rw [hx, hU, toCube_cubePoint]
    rw [hx'] at hzp
    rw [ht, ← hp, hzp, H₁]
    rfl
  · rintro x ⟨t, z⟩ h
    have ht : t = 1 := congrArg Prod.fst h
    have hx : diskAddition U z = cubePoint U.extent x := congrArg Prod.snd h
    change inc (diskClass onSphere (radialTautological r hr (B (t, z)))) = g x
    rw [ht]
    have hl : squaredLength (B (1, z)).val.2 = squaredLength z.val.val.2 :=
      (congrArg (fun p : Grassmannian n F.ambientDim × (Fin F.ambientDim → ℝ) =>
        squaredLength p.2) (h₁ z)).trans (normalMap_length A z.val)
    by_cases hz : squaredLength z.val.val.2 ≤ r ^ 2
    · obtain ⟨p, hpP, hpv, hpx⟩ := hg.1 x z.val hz hx.symm
      have hsmall : Real.sqrt (squaredLength (B (1, z)).val.2) ≤ r := by
        rw [hl]
        exact (Real.sqrt_le_sqrt hz).trans_eq (Real.sqrt_sq hr.le)
      have hp : radialTautological r hr (B (1, z)) = p := by
        apply Subtype.ext
        apply Subtype.ext
        change ((B (1, z)).val.1, (max r (Real.sqrt (squaredLength (B (1, z)).val.2)))⁻¹ •
          (B (1, z)).val.2) = p.val.val
        rw [max_eq_left hsmall, h₁]
        exact Prod.ext hpP.symm hpv.symm
      rw [hp]
      exact hpx.symm
    · have hlarge : r ≤ Real.sqrt (squaredLength (B (1, z)).val.2) := by
        rw [hl, ← Real.sqrt_sq hr.le]
        exact Real.sqrt_le_sqrt (le_of_not_ge hz)
      have hxg : g x = (thomStage n).point := hg.2 x (by
        rintro ⟨w, hw, he⟩
        have heq : diskAddition U (⟨w, hInner hw⟩ : D) = diskAddition U z := he.symm.trans hx.symm
        have hzw := congrArg Subtype.val (diskAddition_injective U heq)
        exact hz (hzw ▸ hw.le))
      rw [hxg]
      exact congrArg inc ((diskClass_eq_basepoint_iff _).mpr (radialTautological_onSphere hr hlarge))
  · intro x hx
    exact congrArg inc (Hsupport _ ⟨x, fun hy => hx ⟨mem_univ _, hy⟩, rfl⟩)
  · intro x hx
    apply hg.2 x
    rintro ⟨z, hz, he⟩
    exact hx ⟨mem_univ _, z, hz.trans (pow_lt_pow_left₀ hrU hr.le (by decide)), he⟩

end TubeAssembly


section Straightening

open scoped ContDiff Matrix.Norms.Elementwise

private def contraction (t : I) : ℝ := max (1 - 2 * (t : ℝ)) 0

private def interpolation (t : I) : I :=
  ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _,
    max_le (by linarith [t.property.2]) zero_le_one⟩

private theorem continuous_contraction : Continuous contraction :=
  (continuous_const.sub (continuous_const.mul continuous_subtype_val)).max continuous_const

private theorem continuous_interpolation : Continuous fun t => (interpolation t : ℝ) :=
  ((continuous_const.mul continuous_subtype_val).sub continuous_const).max continuous_const

private noncomputable def unitNormalDisk {d n : ℕ} {E : Embedded d n} {r : ℝ}
    (hr : 0 < r) (z : ClosedDisk E r) : ClosedDisk E 1 :=
  ⟨⟨(z.val.val.1, r⁻¹ • z.val.val.2),
      (JointGeometry.Smooth.normalFiber E.manifold Subtype.val z.val.val.1).smul_mem _ z.val.property⟩,
    by
      change squaredLength (r⁻¹ • z.val.val.2) ≤ 1 ^ 2
      rw [squaredLength_smul]
      calc
        _ ≤ (r⁻¹)^2 * r^2 := mul_le_mul_of_nonneg_left z.property (sq_nonneg _)
        _ = 1 ^ 2 := by rw [← mul_pow, inv_mul_cancel₀ hr.ne']⟩

private theorem continuous_unitNormalDisk {d n : ℕ} {E : Embedded d n} {r : ℝ}
    (hr : 0 < r) : Continuous (unitNormalDisk (E := E) hr) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
    (continuous_const (y := r⁻¹).smul (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))

/-- The tube is traversed with a variable radial parameter. Dividing by
that parameter first extends the family to the unit normal sphere at
radius zero, where the fiber comparison gives uniform nonvanishing. -/
private theorem exists_straightening_tube {d n : ℕ} {f : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f) (G : GaussMap F.preimage) (A : NormalMap G F.ambientDim)
    (hA : A.classifying = transverseClassifying F)
    (hcomparison : ∀ (x : F.preimage.carrier) (t : I),
        let L (v : JointGeometry.Smooth.normalFiber F.preimage.manifold Subtype.val x) :=
          (1 - (t : ℝ)) • normalDerivative F.loop x.val v.val +
            (t : ℝ) • (A.matrix x *ᵥ v.val)
        Function.Injective L ∧ Set.range L = (plane (A.classifying x) : Set _)) :
    ∃ (U : Placement F.preimage) (g : CubicalLoop (d + n) (thomStage n)),
      U.extent = 1 ∧ IsCollapse U A g ∧ GenLoop.Homotopic f g := by
  classical
  let E := F.preimage
  let D := ClosedDisk E 1
  let : CompactSpace D := closedDisk_compact G zero_le_one
  let X := I × D
  let c (z : D) : E.carrier := z.val.val.1
  let v (z : D) : Euclidean (d + n) := z.val.val.2
  have hc : Continuous c := continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hv : Continuous v := continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  let u := localThomVector F.loop
  let P := localThomProjector F.loop
  have hu : Continuous u := (continuous_weight F.loop).smul (continuous_coordinateMap F.loop).snd.snd
  have hP : Continuous P := (continuous_weight F.loop).smul (continuous_coordinateMap F.loop).snd.fst
  obtain ⟨V, hV, hsub, hinterior, hsmooth, _⟩ := F.transverse
  have hcenter (x : E.carrier) : x.val ∈ V := hsub (F.carrier_eq ▸ x.property)
  have hzero (x : E.carrier) :
      (coordinateMap F.loop x.val).1 = 1 ∧ (coordinateMap F.loop x.val).2.2 = 0 := by
    obtain ⟨p, hp, _, hx⟩ := transverseClassifying_at_zero F x
    change (coordinates (F.loop (toCube x.val))).1 = 1 ∧
      (coordinates (F.loop (toCube x.val))).2.2 = 0
    rw [hx]
    change (diskCoordinates p).1 = 1 ∧ (diskCoordinates p).2.2 = 0
    simp [diskCoordinates, hp, squaredLength]
  have hraw (x : E.carrier) : P x.val = (A.classifying x).val ∧ u x.val = 0 := by
    obtain ⟨p, hp, he, hx⟩ := transverseClassifying_at_zero F x
    have hw : (1 / 2 : ℝ) < (coordinateMap F.loop x.val).1 := by rw [(hzero x).1]; norm_num
    obtain ⟨hpP, hpv⟩ := raw_coordinates_disk F.loop x.val p hx hw
    exact ⟨by dsimp only [P]; rw [hpP, he, hA], hpv.trans hp⟩
  have hdu (x : E.carrier) : ContDiffAt ℝ (⊤ : ℕ∞) u x.val ∧
      fderiv ℝ u x.val = normalDerivative F.loop x.val :=
    (localThomCoordinates_smooth_derivative F.loop x.val
      (hsmooth.contDiffAt (hV.mem_nhds (hcenter x))) (hzero x).1 (hzero x).2).2
  let y (p : X × ℝ) : Euclidean (d + n) :=
    (c p.1.2).val + (contraction p.1.1 * p.2) • v p.1.2
  have hy : Continuous y := by
    dsimp only [y]
    exact (continuous_subtype_val.comp (hc.comp (continuous_snd.comp continuous_fst))).add
      (((continuous_contraction.comp (continuous_fst.comp continuous_fst)).mul continuous_snd).smul
        (hv.comp (continuous_snd.comp continuous_fst)))
  let W : Set (Euclidean (d + n)) := V ∩ {z | (1 / 2 : ℝ) < (coordinateMap F.loop z).1}
  have hW : IsOpen W :=
    hV.inter (isOpen_lt continuous_const (continuous_coordinateMap F.loop).fst)
  obtain ⟨a, ha, hnear⟩ := uniform_near_zero (X := X) (hW.preimage hy) (by
    rintro ⟨t, z⟩
    change y ((t, z), 0) ∈ W
    have he : y ((t, z), 0) = (c z).val := by simp [y]
    rw [he]
    refine ⟨hcenter (c z), ?_⟩
    change (1 / 2 : ℝ) < (coordinateMap F.loop (c z).val).1
    rw [(hzero (c z)).1]
    norm_num)
  let S := radialSecant u (Subtype.val : E.carrier → Euclidean (d + n))
  have hS : Continuous S := continuous_radialSecant hu continuous_subtype_val (fun x => (hdu x).1)
  let blend (p : X × ℝ) : Fin F.ambientDim → ℝ :=
    (1 - (interpolation p.1.1 : ℝ)) •
        S (c p.1.2, v p.1.2, contraction p.1.1 * p.2) +
      (interpolation p.1.1 : ℝ) • (A.matrix (c p.1.2) *ᵥ v p.1.2)
  have hblend : Continuous blend := by
    have hx := hc.comp (continuous_snd.comp (continuous_fst : Continuous (Prod.fst : X × ℝ → X)))
    have hw := hv.comp (continuous_snd.comp (continuous_fst : Continuous (Prod.fst : X × ℝ → X)))
    have ht := continuous_fst.comp (continuous_fst : Continuous (Prod.fst : X × ℝ → X))
    have hk := continuous_interpolation.comp ht
    exact ((continuous_const.sub hk).smul
      (hS.comp (hx.prodMk (hw.prodMk ((continuous_contraction.comp ht).mul continuous_snd))))).add
      (hk.smul ((A.matrix.continuous.comp hx).matrix_mulVec hw))
  let Bvec (p : X × ℝ) := P (y p) *ᵥ blend p
  have hBvec : Continuous Bvec := (hP.comp hy).matrix_mulVec hblend
  let Sphere := {z : D // squaredLength (v z) = 1}
  have : CompactSpace Sphere := isCompact_iff_compactSpace.mp
    ((isClosed_eq (continuous_squaredLength.comp hv) continuous_const).isCompact :
      IsCompact {z : D | squaredLength (v z) = 1})
  let incl : (I × Sphere) × ℝ → X × ℝ :=
    fun p => ((p.1.1, p.1.2.val), p.2)
  have hincl : Continuous incl :=
    ((continuous_fst.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd
  obtain ⟨b, hb, hnonzero⟩ := uniform_near_zero
    (isOpen_ne_fun (hBvec.comp hincl) continuous_const) (by
      rintro ⟨t, z⟩
      let x := c z.val
      let w : JointGeometry.Smooth.normalFiber E.manifold Subtype.val x :=
        ⟨v z.val, z.val.val.property⟩
      let L (w : JointGeometry.Smooth.normalFiber E.manifold Subtype.val x) :=
        (1 - (interpolation t : ℝ)) • normalDerivative F.loop x.val w.val +
          (interpolation t : ℝ) • (A.matrix x *ᵥ w.val)
      have hmem : L w ∈ plane (A.classifying x) := by
        change L w ∈ (plane (A.classifying x) : Set _)
        rw [← (hcomparison x (interpolation t)).2]
        exact ⟨w, rfl⟩
      have hww : w ≠ 0 := by
        intro hw
        have hw' : v z.val = 0 := congrArg Subtype.val hw
        have hz := z.property
        rw [hw'] at hz
        simp [squaredLength] at hz
      have hL0 : L 0 = 0 := by simp [L]
      change Bvec ((t, z.val), 0) ≠ 0
      have he : Bvec ((t, z.val), 0) = (A.classifying x).val *ᵥ L w := by
        simp only [Bvec, y, blend, mul_zero, zero_smul, add_zero]
        change P x.val *ᵥ ((1 - (interpolation t : ℝ)) • S (x, w.val, 0) +
          (interpolation t : ℝ) • (A.matrix x *ᵥ w.val)) = _
        rw [(hraw x).1]
        simp [S, radialSecant, (hdu x).2, L]
      rw [he, (memPlane _ _).mp hmem]
      exact fun hz => hww ((hcomparison x (interpolation t)).1 (hz.trans hL0.symm)))
  let T := tube E
  let r := min a (min b (T.radius / 2))
  have hr : 0 < r := lt_min ha (lt_min hb (half_pos T.positive))
  have hra : |r| ≤ a := (abs_of_pos hr).trans_le (min_le_left _ _)
  have hrb : |r| ≤ b := (abs_of_pos hr).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrT : r < T.radius := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
    (half_lt_self T.positive)
  let unit := unitNormalDisk (E := E) hr
  have hscale (z : ClosedDisk E r) : r • v (unit z) = z.val.val.2 :=
    smul_inv_smul₀ hr.ne' _
  have hsideUnit (z : ClosedDisk E r) (hz : squaredLength z.val.val.2 = r ^ 2) :
      squaredLength (v (unit z)) = 1 := by
    change squaredLength (r⁻¹ • z.val.val.2) = 1
    rw [squaredLength_smul, hz, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
  have hy0 (z : ClosedDisk E r) : y ((0, unit z), r) = z.val.val.1.val + z.val.val.2 := by
    change z.val.val.1.val + (contraction 0 * r) • v (unit z) = _
    have h : contraction 0 = 1 := by norm_num [contraction]
    rw [h, one_mul, hscale]
  have hy1 (z : ClosedDisk E r) : y ((1, unit z), r) = (c (unit z)).val := by
    have h : contraction 1 = 0 := by norm_num [contraction]
    simp [y, h]
  let U : Placement E :=
    ⟨T, r, hr, hrT, 1, one_pos, fun z hz i => by
      have h := hinterior _ (hnear (0, unit ⟨z, hz⟩) r hra).1
      rw [hy0] at h
      exact h.1 i⟩
  let param (z : I × ClosedDisk E r) : X × ℝ := ((z.1, unit z.2), r)
  have hparam : Continuous param :=
    (continuous_fst.prodMk ((continuous_unitNormalDisk hr).comp continuous_snd)).prodMk continuous_const
  have hdisk (z : I × ClosedDisk E r) := exists_localThomDisk F.loop (y (param z))
    (hnear (z.1, unit z.2) r hra).2
  let disk (z : I × ClosedDisk E r) := (hdisk z).choose
  let Q (z : I × ClosedDisk E r) : Grassmannian n F.ambientDim := (disk z).val.val.1
  have hQ (z : I × ClosedDisk E r) : P (y (param z)) = (Q z).val :=
    (hdisk z).choose_spec.2.1
  have hQc : Continuous Q := by
    apply Continuous.subtype_mk
    exact ((hP.comp hy).comp hparam).congr fun z => hQ z
  have hfixed (z : I × ClosedDisk E r) :
      (Q z).val *ᵥ (r • Bvec (param z)) = r • Bvec (param z) := by
    simp only [Matrix.mulVec_smul, Bvec, hQ, Matrix.mulVec_mulVec, (Q z).property.2.1]
  let B : C(I × ClosedDisk E r, Tautological n (Fin F.ambientDim)) :=
    ⟨fun z => ⟨(Q z, r • Bvec (param z)), hfixed z⟩,
      (hQc.prodMk (continuous_const (y := r).smul (hBvec.comp hparam))).subtype_mk hfixed⟩
  apply collapse_of_tube_homotopy F G U A rfl B
  · intro z
    let p := disk (0, z)
    have hpc := (hdisk (0, z)).choose_spec
    have hvec : r • Bvec ((0, unit z), r) = p.val.val.2 := by
      have h₀ : (interpolation 0 : ℝ) = 0 := by norm_num [interpolation]
      have hs : contraction 0 = 1 := by norm_num [contraction]
      have hP' : P (y ((0, unit z), r)) = p.val.val.1.val := hpc.2.1
      have hu' : u (y ((0, unit z), r)) = p.val.val.2 := hpc.2.2
      change r • (P (y ((0, unit z), r)) *ᵥ blend ((0, unit z), r)) = _
      rw [hP']
      simp only [blend, h₀, hs, sub_zero, one_smul, zero_smul, add_zero, one_mul]
      have he : S (c (unit z), v (unit z), r) = r⁻¹ • p.val.val.2 := by
        simp only [S, radialSecant, hr.ne', ite_false, (hraw (c (unit z))).2, sub_zero]
        exact congrArg (fun w : Fin F.ambientDim → ℝ => r⁻¹ • w) (by
          simpa only [y, hs, one_mul] using hu')
      rw [he, Matrix.mulVec_smul, p.val.property, smul_inv_smul₀ hr.ne']
    refine ⟨p, Subtype.ext (Prod.ext rfl hvec.symm), ?_⟩
    have he : y (param (0, z)) = diskAddition U z := hy0 z
    exact he ▸ hpc.1
  · intro z
    have h₁ : (interpolation 1 : ℝ) = 1 := by norm_num [interpolation]
    have he : Q (1, z) = A.classifying (c (unit z)) := by
      apply Subtype.ext
      rw [← hQ, show y (param (1, z)) = (c (unit z)).val from hy1 z, (hraw _).1]
    change (Q (1, z), r • Bvec ((1, unit z), r)) =
      (A.classifying (c (unit z)), A.matrix (c (unit z)) *ᵥ z.val.val.2)
    refine Prod.ext he ?_
    have hP' : P (y ((1, unit z), r)) = (A.classifying (c (unit z))).val := by
      rw [hy1, (hraw _).1]
    change r • (P (y ((1, unit z), r)) *ᵥ blend ((1, unit z), r)) = _
    rw [hP']
    simp only [blend, h₁, sub_self, zero_smul, one_smul, zero_add]
    rw [← A.final, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec (v (unit z)) (A.matrix (c (unit z)))ᵀ (A.matrix (c (unit z))), A.initial]
    have hw : (G.toContinuousMap (c (unit z))).val *ᵥ v (unit z) = v (unit z) := by
      apply (memPlane _ _).mp
      rw [G.plane_eq]
      exact (unit z).val.property
    rw [hw, ← Matrix.mulVec_smul, hscale]
  · intro t z hz
    change r • Bvec ((t, unit z), r) ≠ 0
    exact smul_ne_zero hr.ne' (hnonzero (t, ⟨unit z, hsideUnit z hz⟩) r hrb)

end Straightening

/-- A transverse finite-stage representative is based homotopic to collapse
on its own normal tube, retaining its classifying planes at the zeros. -/
theorem Straightening.normalForm : normalFormType := by
  intro d n f F
  obtain ⟨G, A, hA, hcomparison⟩ := exists_isometric_normalDerivative F
  obtain ⟨U, g, hU, hg, hhom⟩ := exists_straightening_tube F G A hA hcomparison
  refine ⟨G, U, A, g, hU, hg, hhom, fun x => ⟨?_, hcomparison x⟩⟩
  obtain ⟨p, hp, hP, hx⟩ := transverseClassifying_at_zero F x
  exact ⟨p, by rw [hA]; exact hP, hp, hx⟩

end JointGeometry.PT
