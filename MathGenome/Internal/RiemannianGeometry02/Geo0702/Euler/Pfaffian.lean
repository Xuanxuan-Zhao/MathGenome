import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.Pfaffian

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Geo0702.Euler.Pfaffian

open Specs.Geo0702.Euler.Pfaffian
open Specs.Geo0702.Euler.ExteriorCalculus
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.BundleData SmoothManifolds.BundleMetricData SmoothManifolds.TangentData
  SmoothManifolds.CovectorData SmoothManifolds.ExteriorData
open scoped BigOperators Topology

def unitForm : unitFormType := @unitFormValue
def wedgeProduct : wedgeProductType := @wedgeProductValue
def isSkew : isSkewType := @isSkewValue
def polarizedPfaffian : polarizedPfaffianType := @polarizedPfaffianValue
def pfaffian : pfaffianType := @pfaffianValue
def curvatureMatrix : curvatureMatrixType := @curvatureMatrixValue
def eulerForm : eulerFormType := @eulerFormValue
def frameDomain : frameDomainType := @frameDomainValue
def connectionMatrix : connectionMatrixType := @connectionMatrixValue
def isPositiveOrthonormal : isPositiveOrthonormalType := @isPositiveOrthonormalValue
def localEulerForm : localEulerFormType := @localEulerFormValue

universe u v

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

private theorem wedge_swap_one (α β : smoothFormValue S 1) :
    wedgeValue α β = -wedgeValue β α := by
  apply Subtype.ext
  funext p
  apply Subtype.ext
  change (wedge (V := TangentSpace S p) (α.val p) (β.val p) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TangentSpace S p))) =
    -(wedge (V := TangentSpace S p) (β.val p) (α.val p) :
      ExteriorAlgebra ℝ (Module.Dual ℝ (TangentSpace S p)))
  simpa only [pow_one, one_mul, neg_one_smul] using
    (SmoothManifolds.ExteriorAlgebraResults.wedge_comm (TangentSpace S p) 1 1
      (α.val p) (β.val p))

private theorem wedge_neg_neg {k l : ℕ} (α : smoothFormValue S k)
    (β : smoothFormValue S l) : wedgeValue (-α) (-β) = wedgeValue α β := by
  apply Subtype.ext
  funext p
  change wedge (V := TangentSpace S p) (-α.val p) (-β.val p) =
    wedge (V := TangentSpace S p) (α.val p) (β.val p)
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

private theorem wedge_zero_left {k l : ℕ} (β : smoothFormValue S l) :
    wedgeValue (0 : smoothFormValue S k) β = 0 := by
  apply Subtype.ext
  funext p
  change wedge (V := TangentSpace S p) (0 : Fiber (TangentSpace S p) k) (β.val p) = 0
  simp

private theorem wedge_zero_right {k l : ℕ} (α : smoothFormValue S k) :
    wedgeValue α (0 : smoothFormValue S l) = 0 := by
  apply Subtype.ext
  funext p
  change wedge (V := TangentSpace S p) (α.val p) (0 : Fiber (TangentSpace S p) l) = 0
  exact map_zero _

theorem curvatureMatrix_skew : curvatureMatrix_skewType.{u} := by
  intro n a M _ S r A hA i j
  change exteriorDerivativeValue S 1 (A i j) + (∑ k, wedgeValue (A i k) (A k j)) =
    -(exteriorDerivativeValue S 1 (A j i) + (∑ k, wedgeValue (A j k) (A k i)))
  have hsum : (∑ k, wedgeValue (A i k) (A k j)) =
      ∑ k, -wedgeValue (A j k) (A k i) := by
    apply Finset.sum_congr rfl
    intro k _
    calc
      wedgeValue (A i k) (A k j) = wedgeValue (-A k i) (-A j k) :=
        congrArg₂ wedgeValue (hA i k) (hA k j)
      _ = wedgeValue (A k i) (A j k) := wedge_neg_neg _ _
      _ = -wedgeValue (A j k) (A k i) := wedge_swap_one _ _
  calc
    _ = -(exteriorDerivativeValue S 1 (A j i)) + -(∑ k, wedgeValue (A j k) (A k i)) :=
      congrArg₂ (· + ·)
        ((congrArg (exteriorDerivativeValue S 1) (hA i j)).trans
          (map_neg (exteriorDerivativeValue S 1) (A j i)))
        (hsum.trans (Finset.sum_neg_distrib (fun k => wedgeValue (A j k) (A k i))))
    _ = _ := (neg_add (exteriorDerivativeValue S 1 (A j i))
      (∑ k, wedgeValue (A j k) (A k i))).symm

private theorem skew_diagonal_zero {r : ℕ} {A : formMatrixValue S 1 (Fin r) (Fin r)}
    (hA : isSkewValue A) (i : Fin r) : A i i = 0 := by
  have hz : (2 : ℝ) • A i i = 0 := by
    calc
      (2 : ℝ) • A i i = A i i + A i i := two_smul ℝ (A i i)
      _ = A i i + -A i i := congrArg (fun x => A i i + x) (hA i i)
      _ = 0 := add_neg_cancel (A i i)
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem curvatureMatrix_rankTwo : curvatureMatrix_rankTwoType.{u} := by
  intro n a M _ S A hA
  change exteriorDerivativeValue S 1 (A 0 1) + (∑ k, wedgeValue (A 0 k) (A k 1)) =
    -exteriorDerivativeValue S 1 (A 1 0)
  rw [hA 0 1, map_neg (exteriorDerivativeValue S 1) (A 1 0), Fin.sum_univ_two, skew_diagonal_zero hA 0, skew_diagonal_zero hA 1,
    wedge_zero_left, wedge_zero_right, add_zero, add_zero]

section Connection
open P202.ConnectionData
open P202.Geometry.ConnectionForms (local_frame_representative section_evaluation_surjective
  pointDerivative_congr pointDerivative_global scalarDerivative_representative)

variable {r : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {U : Set M} {hU : IsOpen U}

private theorem coefficient_eq_pairing (g : SmoothFiberMetric B) (b : LocalFrame B U hU)
    (p : U) (h : ∀ i j, g.form p.val (b.basis p i) (b.basis p j) =
      if i = j then 1 else 0) (v : E p.val) (i : Fin r) :
    (b.basis p).equivFun v i = g.form p.val v (b.basis p i) := by
  symm
  calc
    g.form p.val v (b.basis p i) =
        g.form p.val (∑ j, (b.basis p).equivFun v j • b.basis p j) (b.basis p i) :=
      congrArg (fun w => g.form p.val w (b.basis p i)) ((b.basis p).sum_equivFun v).symm
    _ = (b.basis p).equivFun v i := by
      simp only [LinearMap.BilinForm.sum_left, LinearMap.BilinForm.smul_left, h,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem connectionMatrix_apply : connectionMatrix_applyType.{u,v} := by
  intro n a M _ S r ι E _ _ _ B U hU g o C b hb p i j X
  change (exteriorPower.oneEquiv ℝ _
    ((exteriorPower.oneEquiv ℝ _).symm ((connectionForm C b p i j).comp _))) X = _
  rw [LinearEquiv.apply_symm_apply]
  exact coefficient_eq_pairing g b p (hb p).1 _ i

/-- Metric compatibility differentiates the constant Gram entries of an
orthonormal frame, using global representatives only for their germs. -/
theorem connectionMatrix_skew : connectionMatrix_skewType.{u,v} := by
  classical
  intro n a M _ S r ι E _ _ _ B U hU g o C hC b hb i j
  apply Subtype.ext
  funext p
  let O := frameDomainValue S U hU
  let T := O.manifold
  change (connectionMatrixValue C b i j).val p = -(connectionMatrixValue C b j i).val p
  apply (exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TangentSpace T p))).injective
  rw [map_neg]
  apply LinearMap.ext
  intro Y
  rw [LinearMap.neg_apply, connectionMatrix_apply (B := B) g o C b hb p i j Y,
    connectionMatrix_apply (B := B) g o C b hb p j i Y]
  let L := SmoothManifolds.differential T S Subtype.val O.smooth_inclusion
  obtain ⟨X, hX⟩ := section_evaluation_surjective (tangentBundle S) p.val (L p Y)
  obtain ⟨e, he⟩ := local_frame_representative B b p
  have hgerm (k : Fin r) : ∀ᶠ q in 𝓝 p.val, (e k).val q =
      SmoothManifolds.SectionExtension.totalSection (b.section_ k) q := he k
  have heq (k : Fin r) : (e k).val p.val = b.basis p k := by
    simpa only [SmoothManifolds.SectionExtension.totalSection_of_mem _ _ p.property, b.basis_eq]
      using (hgerm k).self_of_nhds
  have hd (k : Fin r) :
      pointDerivative C (SmoothManifolds.SectionExtension.totalSection (b.section_ k)) p.val
        (L p Y) = (C.cov X (e k)).val p.val := by
    rw [← hX]
    have hh : pointDerivative C (e k).val p.val =
        pointDerivative C (SmoothManifolds.SectionExtension.totalSection (b.section_ k)) p.val :=
      pointDerivative_congr B C (e k).val _ p.val
        ⟨e k, Filter.Eventually.of_forall (fun _ => rfl)⟩ (hgerm k)
    exact (congrArg (fun D : TangentSpace S p.val →ₗ[ℝ] E p.val => D (X.val p.val))
      hh.symm).trans (pointDerivative_global B C (e k) p.val X)
  have hconst : (fun q => g.form q ((e j).val q) ((e i).val q)) =ᶠ[𝓝 p.val]
      (fun _ => if j = i then 1 else 0) := by
    filter_upwards [hU.mem_nhds p.property, hgerm j, hgerm i] with q hq hj hi
    rw [hj, hi, SmoothManifolds.SectionExtension.totalSection_of_mem _ _ hq,
      SmoothManifolds.SectionExtension.totalSection_of_mem _ _ hq,
      ← b.basis_eq, ← b.basis_eq]
    exact (hb ⟨q, hq⟩).1 j i
  let c : ℝ := if j = i then 1 else 0
  let f : SmoothManifolds.GlobalSmooth S := algebraMap ℝ _ c
  have hz : scalarDerivative S (fun q => g.form q ((e j).val q) ((e i).val q))
      p.val (X.val p.val) = 0 := by
    rw [scalarDerivative_representative _ f p.val hconst.symm]
    change (X.val p.val).val
      (SmoothManifolds.globalToGerm S p.val (algebraMap ℝ (SmoothManifolds.GlobalSmooth S) c)) = 0
    rw [(SmoothManifolds.globalToGerm S p.val).commutes]
    exact SmoothManifolds.derivation_kills_constants _ _ c
  have hm := hC X (e j) (e i) p.val
  rw [hz, heq i, heq j, g.symmetric p.val (b.basis p j)] at hm
  change g.form p.val
    (pointDerivative C (SmoothManifolds.SectionExtension.totalSection (b.section_ j))
      p.val (L p Y)) (b.basis p i) = _
  rw [hd j, hd i, ← add_eq_zero_iff_eq_neg]
  exact hm.symm

end Connection

end Geo0702.Euler.Pfaffian
