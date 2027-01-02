import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MiddleTangentAdjustment
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped unitInterval ComplexOrder
namespace IndexGeometry.TOP08.MiddleTangentAdjustment
open TOP05.BordismSpec NormalSpec NormalMapSpec MiddleSpec
open Matrix JointTopology.Bundles
open private JointTopology.Bundles.Projection.gram from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjection
set_option maxHeartbeats 1200000
variable {B : Type} [TopologicalSpace B] {m n r : ℕ}

/-- Normal coordinates via the left inverse of the column matrix. -/
private theorem coordinates (N : B → V r →ₗ[ℝ] V n)
    (c : Continuous fun x => (N x).toContinuousLinearMap)
    (h : ∀ x, Function.Injective (N x)) :
    ∃ C : B → V n →ₗ[ℝ] V r, Continuous (fun p : B × V n => C p.1 p.2) ∧
      (∀ x w, C x (N x w) = w) ∧
      ∀ x v, (∀ w, Frames.pairing v (N x w) = 0) → C x v = 0 := by
  let A := fun x => LinearMap.toMatrix' (N x)
  have ca : Continuous A := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply i).comp (c.clm_apply (continuous_const (y := (Pi.single j 1 : V r))))
  have eq (x) (w : V r) : A x *ᵥ w = N x w := LinearMap.toMatrix'_mulVec _ _
  have inj (x) : Function.Injective (A x).mulVec := by
    intro v w e
    exact h x ((eq x v).symm.trans (e.trans (eq x w)))
  have unit (x) : IsUnit ((A x)ᴴ * A x).det := JointTopology.Bundles.Projection.gram (inj x)
  have ci : Continuous (fun x => ((A x)ᴴ * A x)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    refine (continuousAt_matrix_inv ((A x)ᴴ * A x) ?_).comp (f := fun z => (A z)ᴴ * A z)
      (ca.matrix_conjTranspose.matrix_mul ca).continuousAt
    simp only [funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (unit x).ne_zero
  refine ⟨fun x => (((A x)ᴴ * A x)⁻¹ * (A x)ᴴ).mulVecLin,
    ((ci.matrix_mul ca.matrix_conjTranspose).comp continuous_fst).matrix_mulVec continuous_snd,
    fun x w => ?_, fun x v hv => ?_⟩
  · rw [mulVecLin_apply, ← eq, mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (unit x), one_mulVec]
  · have hz : (A x)ᴴ *ᵥ v = 0 := by
      apply dotProduct_star_self_eq_zero.mp
      generalize hw : (A x)ᴴ *ᵥ v = w
      have e := hv w
      rw [← eq] at e
      have e' : star (A x *ᵥ w) ⬝ᵥ v = 0 := by
        simpa [Frames.pairing, dotProduct, mul_comm] using e
      rwa [star_mulVec, ← dotProduct_mulVec, hw] at e'
    rw [mulVecLin_apply, ← mulVec_mulVec, hz, mulVec_zero]

private def block (e : m+r = n) : (V m × V r) ≃ₗ[ℝ] V n := by
  subst n
  exact { NormalBundles.join with
    invFun := (Fin.appendEquiv m r).symm
    left_inv := (Fin.appendEquiv m r).left_inv
    right_inv := (Fin.appendEquiv m r).right_inv }

private lemma block_apply (e : m+r = n) (v : V m) (w : V r) :
    block e (v,w) = resize e (Fin.append v w) := by
  subst n
  rfl

private def shear (D : V m →ₗ[ℝ] V r) (a : ℝ) : (V m × V r) ≃ₗ[ℝ] (V m × V r) where
  toFun p := (p.1, p.2 - a • D p.1)
  invFun p := (p.1, p.2 + a • D p.1)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by simp [smul_add]; abel
  map_smul' t p := by simp [smul_sub, smul_comm a t]

theorem adjust : MiddleTangentAdjustmentSpec.adjust := by
  intro k _ X A R B _ _ _ F r same T ct ht Z L K hK hZ
  let := R.compact
  obtain ⟨C,cc,left,kill⟩ := coordinates T.tail ct (fun x => (ht x).1)
  have ker (x : B) (v : V R.b.ambient) :
      C x v = 0 ↔ v ∈ Set.range (derivative R.M R.b.emb (F.u x)) := by
    have zero (y : GEO12.Tangent R.M (F.u x)) :
        C x (derivative R.M R.b.emb (F.u x) y) = 0 := by
      apply kill
      intro w
      have hn : T.tail x w ∈ normal R.M R.b.emb (F.u x) := by
        rw [← (ht x).2]
        exact ⟨w,rfl⟩
      exact hn _ ⟨y,rfl⟩
    constructor
    · intro hv
      obtain ⟨E,hE⟩ := ((NormalBundles.ambient R.M).2 _ _ R.b.regular).2 (F.u x)
      obtain ⟨⟨y,b⟩,e⟩ := E.surjective v
      rw [hE] at e
      have hb : b.val ∈ LinearMap.range (T.tail x) := (ht x).2.symm ▸ b.property
      obtain ⟨w,hw⟩ := hb
      rw [← hw] at e
      rw [← e,map_add,zero,left,zero_add] at hv
      exact ⟨y,by simpa [hv] using e⟩
    · rintro ⟨y,rfl⟩
      exact zero y
  let J := block T.size
  have top (x : B) (v : V (2*k)) (w : V r) :
      K (1,x) (J (v,w)) = L x v + T.tail x w := by
    rw [show J (v,w) = _ from block_apply T.size v w]
    exact hK.2.2 x v w
  have cL : Continuous (fun p : B × V (2*k) => L p.1 p.2) := by
    have e (p : B × V (2*k)) : K (1,p.1) (J (p.2,0)) = L p.1 p.2 := by simp [top]
    exact (hK.1.comp ((continuous_const.prodMk continuous_fst).prodMk
      (J.toLinearMap.continuous_of_finiteDimensional.comp
        (continuous_snd.prodMk continuous_const)))).congr e
  let D := fun x => (C x).comp (L x)
  let L' : B → Columns R := fun x => L x - (T.tail x).comp (D x)
  let H : PathGL (B := B) R := fun p =>
    ((J.symm.trans (shear (D p.2) p.1.val)).trans J).trans (K p)
  have eval (a : I) (x : B) (v : V (2*k)) (w : V r) :
      H (a,x) (J (v,w)) = K (a,x) (J (v,w - a.val • D x v)) := by
    simp only [H,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    rfl
  have endEq (x : B) (v : V (2*k)) (w : V r) :
      H (1,x) (J (v,w)) = L' x v + T.tail x w := by
    rw [eval,top, map_sub]
    simp only [show (1 : I).val = 1 from rfl,one_smul,L',LinearMap.sub_apply,LinearMap.comp_apply]
    abel
  have cD : Continuous (fun p : B × V (2*k) => D p.1 p.2) :=
    cc.comp (continuous_fst.prodMk cL)
  refine ⟨L',H,⟨cL.sub ((ct.comp continuous_fst).clm_apply cD),fun x => ?_⟩,
    ⟨?_,?_,?_⟩,?_⟩
  · have e (v) : H (1,x) (J (v,0)) = L' x v := by simp [endEq]
    refine ⟨fun v w h => congrArg Prod.fst (J.injective ((H (1,x)).injective
      ((e v).trans (h.trans (e w).symm)))), Set.ext fun z => ?_⟩
    rw [← ker]
    constructor
    · rintro ⟨v,rfl⟩
      change C x (L x v - T.tail x (D x v)) = 0
      rw [map_sub,left]
      exact sub_self _
    · intro hz
      obtain ⟨u,rfl⟩ := (H (1,x)).surjective z
      obtain ⟨⟨v,w⟩,rfl⟩ := J.surjective u
      rw [endEq] at hz ⊢
      have h0 : C x (L' x v) = 0 := by
        change C x (L x v - T.tail x (D x v)) = 0
        rw [map_sub,left]
        exact sub_self _
      rw [map_add,h0,left,zero_add] at hz
      exact ⟨v,by simp [hz]⟩
  · have cj := J.symm.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_snd (X := (I × B)) (Y := V R.b.ambient))
    exact hK.1.comp (continuous_fst.prodMk
      (J.toLinearMap.continuous_of_finiteDimensional.comp
        (cj.fst.prodMk (cj.snd.sub ((continuous_subtype_val.comp continuous_fst.fst).smul
          (cD.comp (continuous_fst.snd.prodMk cj.fst)))))))
  · intro x u
    obtain ⟨⟨v,w⟩,rfl⟩ := J.surjective u
    rw [eval,show (0 : I).val = 0 from rfl,zero_smul,sub_zero,hK.2.1]
  · intro x v w
    rw [← block_apply]
    exact endEq x v w
  · intro x hx
    have dz (v) : D x v = 0 := (ker x _).2 (by rw [← hZ x hx]; exact ⟨v,rfl⟩)
    constructor
    · apply LinearMap.ext
      intro v
      change L x v - T.tail x (D x v) = L x v
      simp [dz]
    · intro a
      apply LinearEquiv.ext
      intro u
      obtain ⟨⟨v,w⟩,rfl⟩ := J.surjective u
      rw [eval,dz,smul_zero,sub_zero]

end IndexGeometry.TOP08.MiddleTangentAdjustment
