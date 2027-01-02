import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import Mathlib.Analysis.Matrix.Normed
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DolbeaultSquare
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.KahlerConnection
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef

noncomputable section
open scoped Manifold ContDiff Matrix ComplexOrder
namespace IndexGeometry.GEO12.Kahler
open Geometry Forms
variable {M : Manifold} {A : ComplexAtlas M} {E : SmoothBundle M ℂ} {n : ℕ}

set_option maxHeartbeats 800000

private def localPair (E : SmoothBundle M ℂ) (a x : M) (v w : E.fiber x) :=
  E.coord a x v ⬝ᵥ star (E.coord a x w)

private lemma pair_pos (a x : M) (v : E.fiber x) (hv : v ≠ 0) :
    0 < (localPair E a x v v).re := by
  have hp : 0 < localPair E a x v v :=
    Matrix.dotProduct_self_star_pos_iff.mpr ((map_ne_zero_iff _ (E.coord a x).injective).mpr hv)
  simpa using (Complex.lt_def.mp hp).1

/-- Glue the coordinate pairings with locally finite smooth weights. The smoothness test only uses sections on their given open set. -/
theorem metricExists : Specs.IndexGeometry.GEO12.Kahler.metricExists := by
  intro M E
  let := M.model.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace
    (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) M
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ
    E.patch E.opened (fun x _ => Set.mem_iUnion.mpr ⟨x,E.covers x⟩)
  refine ⟨⟨fun x v w => ∑ a ∈ ρ.finsupport x, ρ a x • localPair E a x v w,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x u v w
    simp [localPair,add_dotProduct,smul_add,Finset.sum_add_distrib]
  · intro x c v w
    simp only [localPair,map_smul,smul_dotProduct,Finset.mul_sum,smul_eq_mul,Complex.real_smul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro x v w
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [star_smul, star_trivial, localPair, localPair, Matrix.dotProduct_star (E.coord i x w)]
  · intro x v hv
    change 0 < Complex.re (∑ a ∈ ρ.finsupport x, ρ a x • localPair E a x v v)
    simp only [Complex.re_sum,Complex.smul_re,smul_eq_mul]
    obtain ⟨a,ha⟩ := ρ.exists_pos_of_mem (Set.mem_univ x)
    exact Finset.sum_pos' (fun i _ => mul_nonneg (ρ.nonneg i x) (pair_pos i x v hv).le)
      ⟨a,(ρ.mem_finsupport x).mpr ha.ne',mul_pos ha (pair_pos a x v hv)⟩
  · intro U hU s t hs ht x hx
    let φ := fun a y => localPair E a y (s y) (t y)
    have eq : (fun y => ∑ a ∈ ρ.finsupport y, ρ a y • φ a y) =
        fun y => ∑ᶠ a, ρ a y • φ a y :=
      funext fun y => ρ.sum_finsupport_smul_eq_finsum y φ
    apply ContMDiffAt.contMDiffWithinAt
    rw [show (fun y => ∑ a ∈ ρ.finsupport y, ρ a y • localPair E a y (s y) (t y)) =
      (fun y => ∑ᶠ a, ρ a y • φ a y) from eq]
    apply ρ.contMDiffAt_finsum
    intro a ha
    have h := (hU.inter (E.opened a)).mem_nhds (show x ∈ U ∩ E.patch a from ⟨hx,hρ a ha⟩)
    unfold φ localPair dotProduct
    apply ContMDiffAt.sum
    intro i _
    exact ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.contMDiffAt.comp x
      ((hs a i).contMDiffAt h)).clm_apply
        (Complex.conjCLE.toContinuousLinearMap.contMDiff.contMDiffAt.comp x
          ((ht a i).contMDiffAt h))

open private chartInv from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DolbeaultSquare
open Support.DolbeaultSquare

lemma complex_sq (A : ComplexAtlas M) (x : M) (v : Tangent M x) :
    complexStructure A x (complexStructure A x v) = -v := by
  let L : Tangent M x →L[ℝ] Space A.n := mfderiv M.model 𝓘(ℝ, Space A.n) (A.chart x) x
  have hi : L.IsInvertible := chartInv x x (A.cover x)
  change L.inverse (Complex.I • L (L.inverse (Complex.I • L v))) = -v
  apply hi.inverse_apply_eq.mpr
  have e : Complex.I • L v = L (L.inverse (Complex.I • L v)) := hi.inverse_apply_eq.mp rfl
  rw [← e, map_neg, smul_smul, Complex.I_mul_I, neg_one_smul]

private lemma combine (P Q : Mat n) :
    (2 : ℂ)⁻¹ • (P + Q - Complex.I • (-(Complex.I • P) + Complex.I • Q)) = Q := by
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,smul_eq_mul]
  linear_combination ((P i j - Q i j) / 2) * Complex.I_sq

/-- Subtract i times the metric equation at Jv from the equation at v to eliminate the adjoint. -/
theorem forced {H : M → Mat n} {x : M} {B : Tangent M x → Mat n}
    (hu : IsUnit (H x).det) (hb : ChernAt A H x B) : B = form A H x := by
  funext v
  unfold form
  rw [(hb v).1, (hb _).1, (hb v).2, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_I, neg_smul, neg_mul, Matrix.smul_mul,
    Matrix.mul_smul (H x), combine, Matrix.nonsing_inv_mul_cancel_left _ _ hu]

theorem solution {H : M → Mat n} {x : M}
    (hu : IsUnit (H x).det) (hh : (H x)ᴴ = H x)
    (hd : ∀ v, (differential H x v)ᴴ = differential H x v) :
    ChernAt A H x (form A H x) := by
  intro v
  have hf : H x * form A H x v = (2 : ℂ)⁻¹ • (differential H x v -
      Complex.I • differential H x (complexStructure A x v)) :=
    Matrix.mul_nonsing_inv_cancel_left _ _ hu
  constructor
  · have ht := congrArg Matrix.conjTranspose hf
    rw [Matrix.conjTranspose_mul,hh, Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul,hd,hd] at ht
    rw [ht,hf]
    simp only [Complex.star_def,map_inv₀,map_ofNat,Complex.conj_I,neg_smul,sub_neg_eq_add]
    ext i j
    simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
    ring
  · have hn : differential H x (-v) = -differential H x v := by
      ext i j
      exact map_neg (mfderiv M.model 𝓘(ℝ, ℂ) (fun y => H y i j) x) v
    unfold form
    rw [complex_sq, hn, ← Matrix.mul_smul, smul_comm Complex.I (2 : ℂ)⁻¹,
      smul_sub Complex.I,smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul,smul_neg]
    simp only [sub_neg_eq_add,add_comm]

variable (F : HolomorphicBundle A E) (h : E.Metric)

lemma gramHermitian (a x : M) : (gramH F h a x)ᴴ = gramH F h a x := by
  ext i j
  exact (h.hermitian x _ _).symm

lemma gramSmooth (a : M) (i j : Fin E.rank) :
    ScalarOn M (F.patch a) (fun y => gramH F h a y i j) :=
  h.smooth _ (F.opened a) (fun y => (F.coord a y).symm (Pi.single j 1))
    (fun y => (F.coord a y).symm (Pi.single i 1))
    (fun b k => F.inverseSmooth a b _ k) (fun b k => F.inverseSmooth a b _ k)

lemma gramDifferential (a x : M) (hx : x ∈ F.patch a) (v : Tangent M x) :
    (differential (gramH F h a) x v)ᴴ = differential (gramH F h a) x v := by
  ext i j
  let f := fun y => gramH F h a y j i
  let c := Complex.conjCLE.toContinuousLinearMap
  have he : (fun y => gramH F h a y i j) = c ∘ f :=
    funext fun y => h.hermitian y _ _
  have hf : MDifferentiableAt M.model 𝓘(ℝ, ℂ) f x :=
    ((gramSmooth F h a j i).contMDiffAt ((F.opened a).mem_nhds hx)).mdifferentiableAt (by simp)
  change star (@id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) f x v)) = @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) (fun y => gramH F h a y i j) x v)
  rw [he, mfderiv_comp x c.mdifferentiableAt hf, c.mfderiv_eq]
  rfl

lemma expandPair (a x : M) (u : Space E.rank) (w : E.fiber x) :
    h.h x ((F.coord a x).symm u) w =
      ∑ j, u j * h.h x ((F.coord a x).symm (Pi.single j 1)) w := by
  let l : Space E.rank →ₗ[ℂ] ℂ :=
    { toFun := fun z => h.h x ((F.coord a x).symm z) w
      map_add' := by intros; rw [map_add,h.add]
      map_smul' := by intros; rw [map_smul,h.linear]; rfl }
  have he := congrArg l ((Pi.basisFun ℂ (Fin E.rank)).sum_repr u)
  simp only [map_sum,map_smul,Pi.basisFun_repr,Pi.basisFun_apply,smul_eq_mul] at he
  exact he.symm

lemma gramPair (a x : M) (u v : Space E.rank) :
    h.h x ((F.coord a x).symm u) ((F.coord a x).symm v) =
      star v ⬝ᵥ (gramH F h a x).mulVec u := by
  rw [h.hermitian,expandPair F h a,star_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [star_mul,← h.hermitian, expandPair F h a,mul_comm]
  simp only [Pi.star_apply,Matrix.mulVec,dotProduct,gramH,Matrix.of_apply,mul_comm]

lemma gramUnit (a x : M) : IsUnit (gramH F h a x).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.PosDef.isUnit
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (gramHermitian F h a x)
  intro u hu
  rw [← gramPair F h a x]
  let w := (F.coord a x).symm u
  have hw : w ≠ 0 := (map_ne_zero_iff _ (F.coord a x).symm.injective).mpr hu
  have him := congrArg Complex.im (h.hermitian x w w)
  simp only [Complex.star_def,Complex.conj_im] at him
  apply Complex.lt_def.mpr
  refine ⟨h.positive x w hw, ?_⟩
  change (0 : ℂ).im = (h.h x w w).im
  rw [Complex.zero_im]
  linarith

theorem chernInFrame (a x : M) (hx : x ∈ F.patch a) (B : Tangent M x → Mat E.rank) :
    ChernAt A (gramH F h a) x B ↔ B = form A (gramH F h a) x := by
  refine ⟨forced (gramUnit F h a x), ?_⟩
  rintro rfl
  exact solution (gramUnit F h a x) (gramHermitian F h a x) (gramDifferential F h a x hx)

open scoped Matrix.Norms.Operator
local instance matTop (n : ℕ) : TopologicalSpace (Mat n) :=
  (inferInstance : NormedAddCommGroup (Mat n)).toUniformSpace.toTopologicalSpace
variable {H : M → Mat n} {x : M}

lemma gramDiff (a x : M) (hx : x ∈ F.patch a) :
    MDifferentiableAt M.model 𝓘(ℝ, Mat E.rank) (gramH F h a) x := by
  let L : (Fin E.rank → Space E.rank) →L[ℝ] Mat E.rank :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  exact L.mdifferentiableAt.comp x (f := fun y i j => gramH F h a y i j)
    (mdifferentiableAt_pi_space.mpr fun i => mdifferentiableAt_pi_space.mpr fun j =>
      ((gramSmooth F h a i j).contMDiffAt ((F.opened a).mem_nhds hx)).mdifferentiableAt (by simp))

lemma differential_eq (hH : MDifferentiableAt M.model 𝓘(ℝ, Mat n) H x)
    (v : Tangent M x) :
    differential H x v = @id (Mat n) (mfderiv M.model 𝓘(ℝ, Mat n) H x v) := by
  ext i j
  let L := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  change @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) (L ∘ H) x v) = _
  rw [mfderiv_comp x L.mdifferentiableAt hH,L.mfderiv_eq]
  rfl

lemma inverseDiff (hH : MDifferentiableAt M.model 𝓘(ℝ, Mat n) H x)
    (hu : IsUnit (H x).det) (v : Tangent M x) :
    differential (fun y => (H y)⁻¹) x v =
      -((H x)⁻¹ * differential H x v * (H x)⁻¹) := by
  have hU := (Matrix.isUnit_iff_isUnit_det _).mpr hu
  have hi := (differentiableAt_inverse (𝕜 := ℝ) hU).mdifferentiableAt
  have e : (fun y => (H y)⁻¹) = Ring.inverse ∘ H := funext fun y => Matrix.nonsing_inv_eq_ringInverse _
  rw [e,differential_eq (hi.comp x hH),mfderiv_comp x hi hH,mfderiv_eq_fderiv,
    differential_eq hH,Matrix.nonsing_inv_eq_ringInverse]
  have hd := fderiv_inverse (𝕜 := ℝ) hU.unit
  rw [show (↑hU.unit : Mat n) = H x from rfl] at hd
  rw [hd, ← Ring.inverse_unit hU.unit]
  rfl

lemma dualChern {B : Tangent M x → Mat n}
    (hH : MDifferentiableAt M.model 𝓘(ℝ, Mat n) H x)
    (hu : IsUnit (H x).det) (hb : ChernAt A H x B) :
    ChernAt A (fun y => ((H y)⁻¹)ᵀ) x (fun v => -(B v)ᵀ) := by
  intro v
  constructor
  · change (differential (fun y => (H y)⁻¹) x v)ᵀ = _
    rw [inverseDiff hH hu, (hb v).1, mul_add,add_mul,
      ← Matrix.mul_assoc (H x)⁻¹ (B v)ᴴ, Matrix.mul_nonsing_inv_cancel_right _ _ hu,
      Matrix.nonsing_inv_mul_cancel_left _ _ hu,Matrix.transpose_neg,Matrix.transpose_add,
      Matrix.transpose_mul,Matrix.transpose_mul,Matrix.conjTranspose_neg,
      Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, neg_mul,mul_neg,neg_add]
  · dsimp only
    rw [(hb v).2,Matrix.transpose_smul,smul_neg]

private def detRows (n : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin n => Space n) ℂ :=
  ⟨Matrix.detRowAlternating.toMultilinearMap, by
    let L : (Fin n → Space n) →L[ℂ] Mat n :=
      (Matrix.ofLinearEquiv ℂ).toLinearMap.toContinuousLinearMap
    exact L.continuous.matrix_det⟩

/-- Expand each differentiated row of P in the original rows with coefficients from Q P⁻¹. -/
lemma jacobi (P Q : Mat n) (hu : IsUnit P.det) :
    fderiv ℝ (Matrix.det : Mat n → ℂ) P Q = (Q * P⁻¹).trace * P.det := by
  let L : Mat n →L[ℂ] (Fin n → Space n) :=
    (Matrix.ofLinearEquiv ℂ).symm.toLinearMap.toContinuousLinearMap
  have hd := (((detRows n).hasFDerivAt (L P)).comp P L.hasFDerivAt).restrictScalars ℝ
  change fderiv ℝ (detRows n ∘ L) P Q = _
  rw [hd.fderiv]
  change (detRows n).linearDeriv (L P) (L Q) = _
  rw [ContinuousMultilinearMap.linearDeriv_apply,Matrix.trace,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (P.updateRow i (Q i)).det = (Q * P⁻¹) i i * P.det
  have e : Q i = ∑ k, (Q * P⁻¹) i k • P k := by
    funext j
    have hh := congrArg (fun R : Mat n => R i j) (Matrix.nonsing_inv_mul_cancel_right P Q hu)
    simpa only [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hh.symm
  rw [e,Matrix.det_updateRow_sum,smul_eq_mul]

lemma detDiff (hH : MDifferentiableAt M.model 𝓘(ℝ, Mat n) H x)
    (hu : IsUnit (H x).det) (v : Tangent M x) :
    @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) (fun y => (H y).det) x v) =
      (differential H x v * (H x)⁻¹).trace * (H x).det := by
  let L : Mat n →L[ℂ] (Fin n → Space n) :=
    (Matrix.ofLinearEquiv ℂ).symm.toLinearMap.toContinuousLinearMap
  have hd : DifferentiableAt ℝ (Matrix.det : Mat n → ℂ) (H x) :=
    ((((detRows n).hasFDerivAt (L (H x))).comp (H x) L.hasFDerivAt).restrictScalars ℝ).differentiableAt
  change @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) (Matrix.det ∘ H) x v) = _
  rw [mfderiv_comp x hd.mdifferentiableAt hH,mfderiv_eq_fderiv,differential_eq hH]
  exact jacobi _ _ hu

lemma detChern {B : Tangent M x → Mat n}
    (hH : MDifferentiableAt M.model 𝓘(ℝ, Mat n) H x)
    (hu : IsUnit (H x).det) (hb : ChernAt A H x B) :
    ChernAt A (fun y => Matrix.of fun (_ _ : Fin 1) => (H y).det) x
      (fun v => Matrix.of fun (_ _ : Fin 1) => (B v).trace) := by
  intro v
  constructor
  · ext i j
    simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_one]
    change @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) (fun y => (H y).det) x v) =
      star (B v).trace * (H x).det + (H x).det * (B v).trace
    rw [detDiff hH hu,(hb v).1,add_mul,Matrix.trace_add,
      Matrix.mul_nonsing_inv_cancel_right _ _ hu, Matrix.trace_conjTranspose,
      Matrix.trace_mul_cycle,Matrix.nonsing_inv_mul _ hu,one_mul,add_mul,mul_comm (B v).trace]
  · ext i j
    change (B (complexStructure A x v)).trace = Complex.I • (B v).trace
    rw [(hb v).2,Matrix.trace_smul]

theorem inducedInFrame (a x : M) (hx : x ∈ F.patch a) :
    induced A (gramH F h a) x (form A (gramH F h a) x) := by
  have hb := (chernInFrame F h a x hx _).mpr rfl
  exact ⟨dualChern (gramDiff F h a x hx) (gramUnit F h a x) hb,
    detChern (gramDiff F h a x hx) (gramUnit F h a x) hb⟩

open Filter Topology
def change (a b x : M) : Mat E.rank :=
  Matrix.of fun i j => F.coord a x ((F.coord b x).symm (Pi.single j 1)) i

lemma gramChange (a b : M) :
    (fun y => gramH F h a y * change F a b y) =
      (fun y => (change F b a y)ᴴ * gramH F h b y) := by
  funext y
  ext i j
  let u := (F.coord b y).symm (Pi.single j 1)
  let w := (F.coord a y).symm (Pi.single i 1)
  have h1 := expandPair F h a y (F.coord a y u) w
  have h2 := congrArg star (expandPair F h b y (F.coord b y w) u)
  rw [LinearEquiv.symm_apply_apply] at h1
  rw [LinearEquiv.symm_apply_apply,← h.hermitian,star_sum] at h2
  simp only [star_mul,← h.hermitian] at h2
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine Eq.trans ?_ ((h1.symm.trans h2).trans ?_)
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma changeDiff {a b : M} (ha : x ∈ F.patch a) (hb : x ∈ F.patch b) :
    MDifferentiableAt M.model 𝓘(ℝ, Mat E.rank) (change F a b) x ∧
    ∀ v, differential (change F a b) x (complexStructure A x v) =
      Complex.I • differential (change F a b) x v := by
  let c := A.chart x
  let G := change F a b
  let L : (Fin E.rank → Space E.rank) →L[ℂ] Mat E.rank :=
    (Matrix.ofLinearEquiv ℂ).toLinearMap.toContinuousLinearMap
  have hc : x ∈ c.source := A.cover x
  have hd : DifferentiableAt ℂ (G ∘ c.symm) (c x) := by
    apply L.differentiableAt.comp (c x) (f := fun z i j => G (c.symm z) i j)
    refine differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => ?_
    apply (F.holomorphic a b x (Pi.single j 1) i).differentiableAt
    apply inter_mem (c.open_target.mem_nhds (c.map_source hc))
    apply (c.continuousAt_symm (c.map_source hc)).preimage_mem_nhds
    apply ((F.opened a).inter (F.opened b)).mem_nhds
    rw [c.left_inv hc]
    exact ⟨ha,hb⟩
  have hc' := ((A.smooth x).contMDiffAt (c.open_source.mem_nhds hc)).mdifferentiableAt (by simp)
  have he : (G ∘ c.symm) ∘ c =ᶠ[𝓝 x] G := by
    filter_upwards [c.open_source.mem_nhds hc] with y hy
    exact congrArg G (c.left_inv hy)
  have hg := (hd.restrictScalars ℝ).mdifferentiableAt
  have hG : MDifferentiableAt M.model 𝓘(ℝ, Mat E.rank) G x :=
    (hg.comp x hc').congr_of_eventuallyEq he.symm
  refine ⟨hG,fun v => ?_⟩
  have eq := he.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ, Mat E.rank))
  rw [mfderiv_comp _ hg hc',mfderiv_eq_fderiv,hd.fderiv_restrictScalars ℝ] at eq
  rw [differential_eq hG,differential_eq hG]
  let D := fderiv ℂ (G ∘ c.symm) (c x)
  have ec (w : Tangent M x) : D (push A x x w) = @id (Mat E.rank) (mfderiv M.model 𝓘(ℝ, Mat E.rank) G x w) :=
    congrArg (fun (T : Tangent M x →L[ℝ] TangentSpace 𝓘(ℝ, Mat E.rank) (((G ∘ c.symm) ∘ c) x)) => @id (Mat E.rank) (T w)) eq
  rw [← ec,← ec,pushJ A hc,map_smul]

lemma diffProduct {K : M → Mat n}
    (hH : MDifferentiableAt M.model 𝓘(ℝ, Mat n) H x)
    (hK : MDifferentiableAt M.model 𝓘(ℝ, Mat n) K x) (v : Tangent M x) :
    differential (fun y => H y * K y) x v =
      H x * differential K x v + differential H x v * K x := by
  let L := ContinuousLinearMap.mul ℝ (Mat n)
  let P := fun y => (H y,K y)
  have hd := L.isBoundedBilinearMap.hasFDerivAt (P x)
  have hp := hH.prodMk_space hK
  change differential ((fun z : Mat n × Mat n => L z.1 z.2) ∘ P) x v = _
  rw [differential_eq (hd.differentiableAt.mdifferentiableAt.comp x hp),
    mfderiv_comp x hd.differentiableAt.mdifferentiableAt hp,mfderiv_eq_fderiv,
    hd.fderiv,differential_eq hH,differential_eq hK]
  have ep : HasMFDerivAt M.model 𝓘(ℝ, Mat n × Mat n) P x
      ((mfderiv M.model 𝓘(ℝ, Mat n) H x).prod (mfderiv M.model 𝓘(ℝ, Mat n) K x)) :=
    ⟨hp.continuousAt,hH.hasMFDerivAt.2.prodMk hK.hasMFDerivAt.2⟩
  rw [ep.mfderiv]
  rfl


def holPart (A : ComplexAtlas M) (H : M → Mat n) (x : M) (v : Tangent M x) :=
  (2 : ℂ)⁻¹ • (differential H x v - Complex.I • differential H x (complexStructure A x v))

lemma partProduct {K : M → Mat n}
    (hH : MDifferentiableAt M.model 𝓘(ℝ, Mat n) H x)
    (hK : MDifferentiableAt M.model 𝓘(ℝ, Mat n) K x) (v : Tangent M x) :
    holPart A (fun y => H y * K y) x v =
      H x * holPart A K x v + holPart A H x v * K x := by
  unfold holPart
  rw [diffProduct hH hK,diffProduct hH hK, Matrix.mul_smul, Matrix.smul_mul,
    mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul,smul_add,
    add_sub_add_comm,smul_add]

lemma adjointDiff (hH : MDifferentiableAt M.model 𝓘(ℝ, Mat n) H x) :
    MDifferentiableAt M.model 𝓘(ℝ, Mat n) (fun y => (H y)ᴴ) x ∧
    ∀ v, differential (fun y => (H y)ᴴ) x v = (differential H x v)ᴴ := by
  let l : Mat n →ₗ[ℝ] Mat n :=
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := by intros; rw [Matrix.conjTranspose_smul,star_trivial]; rfl }
  let L := l.toContinuousLinearMap
  have he : (fun y => (H y)ᴴ) = L ∘ H := rfl
  rw [he]
  have hl := L.mdifferentiableAt.comp x hH
  refine ⟨hl,fun v => ?_⟩
  rw [differential_eq hl,mfderiv_comp _ L.mdifferentiableAt hH,L.mfderiv_eq,differential_eq hH]
  rfl

/-- Differentiate the Gram transformation in type (1,0). The adjoint of the reverse transition contributes zero. -/
lemma gauge {a b : M} (ha : x ∈ F.patch a) (hb : x ∈ F.patch b) (v : Tangent M x) :
    differential (change F a b) x v + form A (gramH F h a) x v * change F a b x =
      change F a b x * form A (gramH F h b) x v := by
  obtain ⟨hg,hg'⟩ := changeDiff F ha hb
  obtain ⟨hk,hk'⟩ := changeDiff F hb ha
  obtain ⟨ht,ht'⟩ := adjointDiff hk
  have e := congrArg (fun U => holPart A U x v) (gramChange F h a b)
  rw [partProduct (gramDiff F h a x ha) hg,partProduct ht (gramDiff F h b x hb)] at e
  have e1 : holPart A (change F a b) x v = differential (change F a b) x v := by
    unfold holPart
    rw [hg',smul_smul,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add,← two_smul ℂ,
      inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  have e2 : holPart A (fun y => (change F b a y)ᴴ) x v = 0 := by
    unfold holPart
    rw [ht',ht',hk',Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_I,
      smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul,sub_self,smul_zero]
  have ep (c : M) : holPart A (gramH F h c) x v =
      gramH F h c x * form A (gramH F h c) x v :=
    (Matrix.mul_nonsing_inv_cancel_left _ _ (gramUnit F h c x)).symm
  have eq := congrFun (gramChange F h a b) x
  rw [e1,e2,zero_mul,add_zero,ep a,ep b,← Matrix.mul_assoc _ (gramH F h b x),
    ← eq,Matrix.mul_assoc,Matrix.mul_assoc,← mul_add] at e
  exact ((Matrix.isUnit_iff_isUnit_det _).mpr (gramUnit F h a x)).mul_left_cancel e

abbrev Diff (x : M) (f : M → ℂ) := MDifferentiableAt M.model 𝓘(ℝ, ℂ) f x
abbrev Sm (x : M) (f : M → ℂ) := ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞ f x
abbrev dd (f : M → ℂ) (x : M) (v : Tangent M x) := mvfderiv M.model f x v

lemma smMul {f g : M → ℂ} (hf : Sm x f) (hg : Sm x g) : Sm x (fun y => f y * g y) :=
  ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.contMDiffAt.comp x hf).clm_apply hg

lemma mulRule {f g : M → ℂ} (hf : Diff x f) (hg : Diff x g) (v : Tangent M x) :
    dd (fun y => f y * g y) x v = f x * dd g x v + dd f x v * g x := by
  let L := ContinuousLinearMap.mul ℝ ℂ
  let P := fun y => (f y,g y)
  have hd := L.isBoundedBilinearMap.hasFDerivAt (P x)
  have hp := hf.prodMk_space hg
  have ep : HasMFDerivAt M.model 𝓘(ℝ, ℂ × ℂ) P x
      ((mfderiv M.model 𝓘(ℝ, ℂ) f x).prod (mfderiv M.model 𝓘(ℝ, ℂ) g x)) :=
    ⟨hp.continuousAt,hf.hasMFDerivAt.2.prodMk hg.hasMFDerivAt.2⟩
  change @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) ((fun z : ℂ × ℂ => L z.1 z.2) ∘ P) x v) = _
  rw [mfderiv_comp x hd.differentiableAt.mdifferentiableAt hp,mfderiv_eq_fderiv,hd.fderiv,
    ep.mfderiv]
  rfl

lemma sumRule {ι : Type} (I : Finset ι) (f : ι → M → ℂ)
    (hf : ∀ i, Sm x (f i)) (v : Tangent M x) :
    dd (fun y => ∑ i ∈ I, f i y) x v = ∑ i ∈ I, dd (f i) x v := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [dd,mvfderiv,mfderiv_const]; rfl
  | insert i t hi ih =>
    have ht : Sm x (fun y => ∑ j ∈ t, f j y) := ContMDiffAt.sum fun j _ => hf j
    simp only [Finset.sum_insert hi]
    unfold dd at *
    rw [mvfderiv_fun_add ((hf i).mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp)),
      add_apply,ih]

def coords (a : M) (s : Sec E) (y : M) := F.coord a y (s y)

lemma coordSm {U : Set M} (ho : IsOpen U) {s : Sec E} (hs : E.SectionOn U s)
    {a : M} (hx : x ∈ U) (ha : x ∈ F.patch a) (i : Fin E.rank) :
    Sm x (fun y => coords F a s y i) := by
  let b := Pi.basisFun ℂ (Fin E.rank)
  have he : (fun y => coords F a s y i) = fun y => ∑ j,
      E.coord x y (s y) j * F.coord a y ((E.coord x y).symm (b j)) i := by
    funext y
    have hh := congrArg (fun w => F.coord a y ((E.coord x y).symm w) i)
      (b.sum_repr (E.coord x y (s y)))
    simpa [map_sum,map_smul,Finset.sum_apply,b,coords] using hh.symm
  rw [he]
  exact ContMDiffAt.sum fun j _ => smMul
    ((hs x j).contMDiffAt ((ho.inter (E.opened x)).mem_nhds ⟨hx,E.covers x⟩))
    ((F.smooth a x (b j) i).contMDiffAt (((F.opened a).inter (E.opened x)).mem_nhds
      ⟨ha,E.covers x⟩))

lemma changeVec (a b y : M) (u : E.fiber y) :
    F.coord a y u = (change F a b y).mulVec (F.coord b y u) := by
  funext i
  have hh := congrArg (fun w => F.coord a y ((F.coord b y).symm w) i)
    ((Pi.basisFun ℂ (Fin E.rank)).sum_repr (F.coord b y u))
  simpa [map_sum,map_smul,Finset.sum_apply,change,Matrix.mulVec,dotProduct,mul_comm] using hh.symm

def localD (a : M) (s : Sec E) (x : M) (v : Tangent M x) : Space E.rank :=
  (fun i => dd (fun y => coords F a s y i) x v) +
    (form A (gramH F h a) x v).mulVec (coords F a s x)

lemma transformD {U : Set M} (ho : IsOpen U) {s : Sec E} (hs : E.SectionOn U s)
    {a b : M} (hx : x ∈ U) (ha : x ∈ F.patch a) (hb : x ∈ F.patch b) (v : Tangent M x) :
    localD F h a s x v = (change F a b x).mulVec (localD F h b s x v) := by
  have hs' := coordSm F ho hs hx hb
  have hg (i j : Fin E.rank) : Sm x (fun y => change F a b y i j) :=
    coordSm F (F.opened b) (s := fun y => (F.coord b y).symm (Pi.single j 1))
      (fun c k => F.inverseSmooth b c _ k) hb ha i
  have ec : coords F a s = fun y => (change F a b y).mulVec (coords F b s y) :=
    funext fun y => changeVec F a b y _
  unfold localD
  rw [ec,Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← gauge F h ha hb,
    Matrix.add_mulVec,← add_assoc]
  congr 1
  funext i
  exact (sumRule Finset.univ (fun j y => change F a b y i j * coords F b s y j)
    (fun j => smMul (hg i j) (hs' j)) v).trans (by
      simp only [Pi.add_apply,Matrix.mulVec,dotProduct]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => mulRule ((hg i j).mdifferentiableAt (by simp))
        ((hs' j).mdifferentiableAt (by simp)) v)

lemma smoothJ (A : ComplexAtlas M) {U : Set M} (ho : IsOpen U) {X : TangentField M}
    (hX : VectorFieldOn M U X) :
    VectorFieldOn M U (fun y => complexStructure A y (X y)) := by
  intro x hx
  let c := A.chart x
  let V : ∀ z : Space A.n, TangentSpace 𝓘(ℝ, Space A.n) z :=
    fun z => Complex.I • localField A x X z
  have hv : ContMDiffAt 𝓘(ℝ, Space A.n)
      (𝓘(ℝ, Space A.n).prod 𝓘(ℝ, Space A.n)) ∞
      (fun z => (⟨z, V z⟩ : TangentBundle 𝓘(ℝ, Space A.n) (Space A.n))) (c x) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      ((contDiffAt_const (c := Complex.I)).smul (fieldSmooth A ho hx hX))
  have hs := hv.mpullback_vectorField_preimage
    ((A.smooth x).contMDiffAt (c.open_source.mem_nhds (A.cover x)))
    (chartInv x x (A.cover x)) (by simp)
  apply ContMDiffAt.contMDiffWithinAt
  apply hs.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds (A.cover x)] with y hy
  have eq : complexStructure A y (X y) = chartVector A x y (Complex.I • localField A x X (c y)) := by
    symm
    apply (chartInv x y hy).inverse_apply_eq.mpr
    unfold localField
    rw [c.left_inv hy]
    exact (pushJ A hy _).symm
  rw [eq]
  rfl

lemma invSmooth (a : M) (ha : x ∈ F.patch a) (i j : Fin E.rank) :
    Sm x (fun y => (gramH F h a y)⁻¹ i j) := by
  let L : (Fin E.rank → Space E.rank) →L[ℝ] Mat E.rank :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hg : ContMDiffAt M.model 𝓘(ℝ, Mat E.rank) ∞ (gramH F h a) x :=
    L.contMDiff.contMDiffAt.comp x (f := fun y i j => gramH F h a y i j)
      (contMDiffAt_pi_module_iff.mpr fun k => contMDiffAt_pi_module_iff.mpr fun l =>
        (gramSmooth F h a k l).contMDiffAt ((F.opened a).mem_nhds ha))
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (gramUnit F h a x)
  have hi : ContDiffAt ℝ ∞ Ring.inverse (gramH F h a x) := contDiffAt_ringInverse ℝ hu.unit
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contMDiff.contMDiffAt.comp x
    (hi.contMDiffAt.comp x hg)

lemma dirSm {f : M → ℂ} {X : TangentField M} {U : Set M}
    (ho : IsOpen U) (hx : x ∈ U) (hX : VectorFieldOn M U X)
    (hf : Sm x f) : Sm x (fun y => dd f y (X y)) := by
  have ht := hf.contMDiffAt_tangentMap (X := (⟨x, X x⟩ : TangentBundle M.model M))
    (m := ∞) (by simp)
  exact (contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ) (n := ∞)).contMDiffAt.comp x
    (ht.comp x (hX.contMDiffAt (ho.mem_nhds hx)))

lemma localSmooth {U : Set M} (ho : IsOpen U) {s : Sec E} (hs : E.SectionOn U s)
    {X : TangentField M} (hX : VectorFieldOn M U X)
    {a : M} (hx : x ∈ U) (ha : x ∈ F.patch a) (i : Fin E.rank) :
    Sm x (fun y => localD F h a s y (X y) i) := by
  have h₁ := coordSm F ho hs hx ha
  have h₂ (j k) := (gramSmooth F h a j k).contMDiffAt ((F.opened a).mem_nhds ha)
  apply (dirSm ho hx hX (h₁ i)).add
  unfold Matrix.mulVec dotProduct
  apply ContMDiffAt.sum
  intro j _
  apply smMul _ (h₁ j)
  simp only [form,Matrix.mul_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  exact ContMDiffAt.sum fun k _ => smMul (invSmooth F h a ha i k)
    (smMul contMDiffAt_const ((dirSm ho hx hX (h₂ k j)).sub
      (smMul contMDiffAt_const (dirSm ho hx (smoothJ A ho hX) (h₂ k j)))))

/-- Compute the derivative in the frame centered at the evaluation point. The overlap law gives the expression in any other admissible frame. -/
def direction (s : Sec E) (x : M) :
    Tangent M x →ₗ[ℝ] RestrictScalars ℝ ℂ (E.fiber x) where
  toFun v := (F.coord x x).symm (localD F h x s x v)
  map_add' u v := by
    have hd (p q : Tangent M x) : differential (gramH F h x) x (p+q) =
        differential (gramH F h x) x p + differential (gramH F h x) x q := by
      ext i j
      exact map_add (mvfderiv M.model (fun y => gramH F h x y i j) x) p q
    have hf : form A (gramH F h x) x (u+v) = form A (gramH F h x) x u +
        form A (gramH F h x) x v := by
      unfold form
      rw [map_add,hd,hd,smul_add,add_sub_add_comm,smul_add,mul_add]
    change (F.coord x x).symm _ = (F.coord x x).symm _ + (F.coord x x).symm _
    rw [← map_add]
    apply congrArg (F.coord x x).symm
    unfold localD
    rw [hf,Matrix.add_mulVec,add_add_add_comm]
    simp only [dd,map_add,Pi.add_def]
  map_smul' r v := by
    have hd (p : Tangent M x) : differential (gramH F h x) x (r • p) =
        r • differential (gramH F h x) x p := by
      ext i j
      exact map_smul (mvfderiv M.model (fun y => gramH F h x y i j) x) r p
    have hf : form A (gramH F h x) x (r • v) = r • form A (gramH F h x) x v := by
      unfold form
      rw [map_smul,hd,hd,smul_comm Complex.I r,← smul_sub,smul_comm _ r,Matrix.mul_smul]
    change (F.coord x x).symm _ = (r : ℂ) • (F.coord x x).symm _
    rw [← map_smul,show (r : ℂ) • localD F h x s x v = r • localD F h x s x v by
      ext i; simp [Complex.real_smul]]
    apply congrArg (F.coord x x).symm
    unfold localD
    rw [hf,Matrix.smul_mulVec,smul_add]
    simp only [dd,map_smul,Pi.smul_def]

lemma directionCoord {U : Set M} (ho : IsOpen U) {s : Sec E} (hs : E.SectionOn U s)
    {a : M} (hx : x ∈ U) (ha : x ∈ F.patch a) (v : Tangent M x) :
    F.coord a x (direction F h s x v) = localD F h a s x v := by
  change F.coord a x ((F.coord x x).symm (localD F h x s x v)) = _
  rw [changeVec F a x,transformD F h ho hs hx ha (F.cover x)]
  exact congrArg _ ((F.coord x x).apply_symm_apply _)

lemma directionSmooth {U : Set M} (ho : IsOpen U) {s : Sec E} (hs : E.SectionOn U s)
    {X : TangentField M} (hX : VectorFieldOn M U X) :
    E.SectionOn U (fun y => direction F h s y (X y)) := by
  intro b i x hx
  let e := Pi.basisFun ℂ (Fin E.rank)
  have hl : Sm x (fun y => ∑ j, localD F h x s y (X y) j *
      E.coord b y ((F.coord x y).symm (e j)) i) :=
    ContMDiffAt.sum fun j _ => smMul (localSmooth F h ho hs hX hx.1 (F.cover x) j)
      ((F.inverseSmooth x b (e j) i).contMDiffAt
        (((F.opened x).inter (E.opened b)).mem_nhds ⟨F.cover x,hx.2⟩))
  apply ContMDiffAt.contMDiffWithinAt
  apply hl.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hx.1,(F.opened x).mem_nhds (F.cover x)] with y hy ha
  rw [← directionCoord F h ho hs hy ha]
  have he := congrArg (fun w => E.coord b y ((F.coord x y).symm w) i)
    (e.sum_repr (F.coord x y (@id (E.fiber y) (direction F h s y (X y)))))
  simpa [map_sum,map_smul,Finset.sum_apply,e] using! he.symm

def connection : E.Connection where
  D := direction F h
  smooth := fun _ ho _ _ hs hX => directionSmooth F h ho hs hX
  locality := by
    intro U ho s t _ _ he x hx
    apply LinearMap.ext
    intro v
    apply congrArg (F.coord x x).symm
    unfold localD
    rw [show coords F x s x = coords F x t x from congrArg (F.coord x x) (he x hx)]
    congr 1
    funext i
    have e : (fun y => coords F x s y i) =ᶠ[𝓝 x] (fun y => coords F x t y i) :=
      (Filter.eventually_mem_set.mpr (ho.mem_nhds hx)).mono fun y hy => by simp [coords,he y hy]
    have ee := e.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ, ℂ))
    exact congrArg (fun T => @id ℂ (T v)) ee
  add := by
    intro U ho s t hs ht x hx
    apply LinearMap.ext
    intro v
    change (F.coord x x).symm (localD F h x (fun y => s y + t y) x v) =
      (F.coord x x).symm (localD F h x s x v) + (F.coord x x).symm (localD F h x t x v)
    rw [← map_add]
    apply congrArg (F.coord x x).symm
    have ec : coords F x (fun y => s y + t y) = fun y => coords F x s y + coords F x t y :=
      funext fun y => map_add _ _ _
    unfold localD
    rw [ec,Matrix.mulVec_add,add_add_add_comm]
    congr 1
    funext i
    simp only [Pi.add_apply,dd]
    rw [mvfderiv_fun_add ((coordSm F ho hs hx (F.cover x) i).mdifferentiableAt (by simp))
      ((coordSm F ho ht hx (F.cover x) i).mdifferentiableAt (by simp))]
    rfl
  leibniz := by
    intro U ho f s hf hs x hx v
    apply (F.coord x x).injective
    change F.coord x x ((F.coord x x).symm (localD F h x (fun y => f y • s y) x v)) =
      F.coord x x (dd f x v • s x + f x • (F.coord x x).symm (localD F h x s x v))
    rw [LinearEquiv.apply_symm_apply,map_add,map_smul,map_smul,LinearEquiv.apply_symm_apply]
    have ec : coords F x (fun y => f y • s y) = fun y => f y • coords F x s y :=
      funext fun y => map_smul _ _ _
    unfold localD
    rw [ec,Matrix.mulVec_smul,smul_add,← add_assoc]
    congr 1
    funext i
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    rw [mulRule ((hf.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))
      ((coordSm F ho hs hx (F.cover x) i).mdifferentiableAt (by simp)),add_comm]
    rfl

theorem representsConnection :
    Represents F (connection F h) (fun a => form A (gramH F h a)) := by
  intro a U ho s hs x hx v i
  exact congrFun (directionCoord F h ho hs hx.1 hx.2 v) i

lemma pairCoords (a y : M) (u w : E.fiber y) :
    h.h y u w = star (F.coord a y w) ⬝ᵥ (gramH F h a y).mulVec (F.coord a y u) := by
  rw [← gramPair,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

lemma metricAlgebra (P B S : Mat n) (u w du dw : Space n)
    (he : S = Bᴴ * P + P * B) :
    star w ⬝ᵥ (P.mulVec du + S.mulVec u) + star dw ⬝ᵥ P.mulVec u =
      star w ⬝ᵥ P.mulVec (du + B.mulVec u) + star (dw + B.mulVec w) ⬝ᵥ P.mulVec u := by
  rw [he,Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.mulVec_add,star_add,add_dotProduct,Matrix.star_mulVec,← Matrix.dotProduct_mulVec]
  simp only [dotProduct_add]
  abel

lemma diffPair {S T : M → Space n} (hS : ∀ i, Sm x (fun y => S y i))
    (hT : ∀ i, Sm x (fun y => T y i)) (v : Tangent M x) :
    dd (fun y => star (T y) ⬝ᵥ S y) x v =
      star (T x) ⬝ᵥ (fun i => dd (fun y => S y i) x v) +
      star (fun i => dd (fun y => T y i) x v) ⬝ᵥ S x := by
  let c := Complex.conjCLE.toContinuousLinearMap
  have ht (i) : Sm x (fun y => star (T y i)) := c.contMDiff.contMDiffAt.comp x (hT i)
  unfold dotProduct
  simp only [Pi.star_apply]
  rw [sumRule _ (fun i y => star (T y i) * S y i) (fun i => smMul (ht i) (hS i)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulRule ((ht i).mdifferentiableAt (by simp)) ((hS i).mdifferentiableAt (by simp))]
  have hc : dd (fun y => star (T y i)) x v = star (dd (fun y => T y i) x v) := by
    change @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) (c ∘ (fun y => T y i)) x v) = _
    rw [mfderiv_comp x c.mdifferentiableAt ((hT i).mdifferentiableAt (by simp)),c.mfderiv_eq]
    rfl
  rw [hc]

lemma diffAction {S : M → Space n} (hS : ∀ i, Sm x (fun y => S y i))
    (hP : ∀ i j, Sm x (fun y => H y i j)) (v : Tangent M x) :
    (fun i => dd (fun y => (H y).mulVec (S y) i) x v) =
    (H x).mulVec (fun i => dd (fun y => S y i) x v) + (differential H x v).mulVec (S x) := by
  funext i
  simp only [Pi.add_apply,Matrix.mulVec,dotProduct]
  rw [sumRule _ (fun j y => H y i j * S y j) (fun j => smMul (hP i j) (hS j)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => mulRule ((hP i j).mdifferentiableAt (by simp))
    ((hS j).mdifferentiableAt (by simp)) v

theorem connectionMetric : Integration.Compatible (connection F h) h := by
  intro s t L x v
  have hs := coordSm F isOpen_univ s.property (Set.mem_univ x) (F.cover x)
  have ht := coordSm F isOpen_univ t.property (Set.mem_univ x) (F.cover x)
  have hp (i j) := (gramSmooth F h x i j).contMDiffAt ((F.opened x).mem_nhds (F.cover x))
  have hps (i) : Sm x (fun y => (gramH F h x y).mulVec (coords F x s.val y) i) :=
    ContMDiffAt.sum (t := Finset.univ) fun j _ => smMul (hp i j) (hs j)
  let f := fun y => h.h y (s.val y) (t.val y)
  have hf : Diff x f := ((h.smooth _ isOpen_univ _ _ s.property t.property).contMDiffAt
    (isOpen_univ.mem_nhds (Set.mem_univ x))).mdifferentiableAt (by simp)
  change @id ℝ (mfderiv M.model 𝓘(ℝ, ℝ) (L ∘ f) x v) = _
  rw [mfderiv_comp x L.mdifferentiableAt hf,L.mfderiv_eq,← map_add]
  change L (dd f x v) = _
  apply congrArg L
  have ef : f = fun y => star (coords F x t.val y) ⬝ᵥ
      (gramH F h x y).mulVec (coords F x s.val y) := funext fun y => pairCoords F h x y _ _
  have ec (u : E.Section) : F.coord x x (covD (connection F h) u.val x v) = localD F h x u.val x v :=
    (F.coord x x).apply_symm_apply _
  rw [ef,diffPair hps ht,diffAction hs hp,pairCoords F h x,pairCoords F h x,ec s,ec t]
  exact metricAlgebra _ _ _ _ _ _ _ (((chernInFrame F h x x (F.cover x) _).mpr rfl v).1)

theorem chern : Specs.IndexGeometry.GEO12.Kahler.chern := by
  intro M A E F h
  exact ⟨⟨connection F h,connectionMetric F h,representsConnection F h⟩,
    fun a x hx => ⟨chernInFrame F h a x hx,inducedInFrame F h a x hx⟩⟩


open TensorCalculus
open private chartField from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DolbeaultSquare
variable (A : ComplexAtlas M) (g : RiemannianMetric M)

def J (X : TangentField M) : TangentField M := fun y => complexStructure A y (X y)
def field (a : M) (u : Space A.n) : TangentField M := fun y => chartVector A a y u

lemma skewJ (hk : IsKahler A g) (x : M) (u w : Tangent M x) :
    g.g x (complexStructure A x u) w = -g.g x (complexStructure A x w) u := by
  have he := hk.1 x w (complexStructure A x u)
  rw [complex_sq,map_neg,g.symm x w] at he
  exact he.symm

lemma fieldBracket {a : M} (ha : x ∈ (A.chart a).source) (u w : Space A.n) :
    bracket (field A a u) (field A a w) x = 0 := by
  let V (z : Space A.n) : ∀ y : Space A.n, TangentSpace 𝓘(ℝ, Space A.n) y := fun _ => z
  have hv (z : Space A.n) : MDifferentiableAt 𝓘(ℝ, Space A.n)
      (𝓘(ℝ, Space A.n).prod 𝓘(ℝ, Space A.n))
      (fun y => (⟨y, V z y⟩ : TangentBundle 𝓘(ℝ, Space A.n) (Space A.n))) (A.chart a x) :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr (contDiffAt_const (n := ∞) (c := z))).mdifferentiableAt
      (by simp)
  have : IsManifold M.model (minSmoothness ℝ 2) M := M.regular.of_le (by simp)
  refine (VectorField.mpullback_mlieBracket (hv u) (hv w)
    ((A.smooth a).contMDiffAt ((A.chart a).open_source.mem_nhds ha)) (by simp)).symm.trans ?_
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  have hh (z : Space A.n) : fderivWithin ℝ (V z) Set.univ (A.chart a x) = 0 := by
    change fderivWithin ℝ (fun _ : Space A.n => z) Set.univ (A.chart a x) = 0
    simp
  simp only [VectorField.mpullback,VectorField.lieBracketWithin,hh]
  change (push A a x).inverse (0 - 0) = 0
  rw [sub_zero,map_zero]

def ConstAt (x : M) (X : TangentField M) :=
  ∃ u, X =ᶠ[𝓝 x] field A x u

lemma constJ {X : TangentField M} (hx : ConstAt A x X) : ConstAt A x (J A X) := by
  obtain ⟨u,hu⟩ := hx
  refine ⟨Complex.I • u,?_⟩
  filter_upwards [hu,(A.chart x).open_source.mem_nhds (A.cover x)] with y hy hy'
  unfold J
  rw [hy]
  exact (vectorJ A hy' u).symm

lemma constBracket {X Y : TangentField M} (hx : ConstAt A x X) (hy : ConstAt A x Y) :
    bracket X Y x = 0 := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨w,hw⟩ := hy
  exact (hu.mlieBracket_vectorField_eq hw).trans (fieldBracket A (A.cover x) u w)

lemma constSwap {U : Set M} (ho : IsOpen U) (hx : x ∈ U)
    {X Y : TangentField M} (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (cx : ConstAt A x X) (cy : ConstAt A x Y) :
    nabla g X Y x = nabla g Y X x :=
  sub_eq_zero.mp ((torsionFree M g U ho X Y hX hY x hx).trans (constBracket A cx cy))

lemma closedCoord (hk : IsKahler A g) {X Y Z : TangentField M}
    (cx : ConstAt A x X) (cy : ConstAt A x Y) (cz : ConstAt A x Z)
    {U : Set M} (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    d (fun y => g.g y (J A Y y) (Z y)) x (X x) +
    d (fun y => g.g y (J A Z y) (X y)) x (Y x) -
    d (fun y => g.g y (J A Y y) (X y)) x (Z x) = 0 := by
  have he := hk.2 U ho X Y Z hX hY hZ x hx
  have e : (fun y => g.g y (complexStructure A y (X y)) (Y y)) =
      (fun y => -g.g y (J A Y y) (X y)) := funext fun y => skewJ A g hk y _ _
  simp only [constBracket A cx cy,constBracket A cy cz,constBracket A cz cx,
    map_zero,LinearMap.zero_apply,add_zero,e,d_neg] at he
  rw [sub_eq_add_neg]
  exact he


/-- Apply closedness to (X,Y,Z) and (X,JY,JZ). Torsion freeness cancels the mixed terms in commuting coordinates. -/
lemma coordK (hk : IsKahler A g) {X Y Z : TangentField M}
    (cx : ConstAt A x X) (cy : ConstAt A x Y) (cz : ConstAt A x Z)
    {U : Set M} (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    g.g x (nabla g X (J A Y) x) (Z x) + g.g x (J A Z x) (nabla g X Y x) = 0 := by
  have hy : VectorFieldOn M U (J A Y) := smoothJ A ho hY
  have hz : VectorFieldOn M U (J A Z) := smoothJ A ho hZ
  have jy := constJ A cy
  have jz := constJ A cz
  have e := closedCoord A g hk cx cy cz ho hx hX hY hZ
  have f := closedCoord A g hk cx jy jz ho hx hX hy hz
  have j2 (T : TangentField M) (y : M) : J A (J A T) y = -(T y) := complex_sq A y _
  simp only [j2,map_neg,LinearMap.neg_apply,d_neg] at f
  have comp {P Q R : TangentField M} (hp : VectorFieldOn M U P)
      (hq : VectorFieldOn M U Q) (hr : VectorFieldOn M U R) :=
    compatible M g U ho P Q R hp hq hr x hx
  rw [comp hX hy hZ,comp hY hz hX,comp hZ hy hX,
    constSwap A g ho hx hY hX cy cx,constSwap A g ho hx hZ hX cz cx] at e
  rw [comp hX hY hz,comp hy hZ hX,comp hz hY hX,
    constSwap A g ho hx hy hZ jy cz,constSwap A g ho hx hz hY jz cy,
    constSwap A g ho hx hy hX jy cx,constSwap A g ho hx hz hX jz cx,
    g.symm x (Y x),g.symm x (Z x),g.symm x (nabla g X Y x)] at f
  linarith only [e,f]

lemma fieldValue (x : M) (v : Tangent M x) : field A x (push A x x v) x = v :=
  (chartInv x x (A.cover x)).inverse_apply_eq.mpr rfl

lemma pairingExt {u w : Tangent M x} (he : ∀ z, g.g x u z = g.g x w z) : u = w := by
  by_contra h
  have hp := g.positive x (u-w) (sub_ne_zero.mpr h)
  rw [map_sub (g.g x),LinearMap.sub_apply,he,sub_self] at hp
  exact lt_irrefl _ hp

lemma coordParallel (hk : IsKahler A g) (x : M) (v : Tangent M x) (u : Space A.n) :
    leviCivita g (J A (field A x u)) x v =
      complexStructure A x (leviCivita g (field A x u) x v) := by
  apply pairingExt g
  intro w
  have c (p : Space A.n) : ConstAt A x (field A x p) := ⟨p,EventuallyEq.rfl⟩
  have hs (p : Space A.n) : VectorFieldOn M (A.chart x).source (field A x p) := chartField x p
  have he := coordK A g hk (c (push A x x v)) (c u) (c (push A x x w))
    (A.chart x).open_source (A.cover x) (hs _) (hs _) (hs _)
  unfold nabla J at he
  rw [fieldValue,fieldValue] at he
  rw [skewJ A g hk]
  exact eq_neg_of_add_eq_zero_left he

/-- Differentiate skew symmetry against a coordinate field to extend parallelism to arbitrary smooth local fields. -/
theorem parallelJ (hk : IsKahler A g) {U : Set M} (ho : IsOpen U) {Y : TangentField M}
    (hY : VectorFieldOn M U Y) (hx : x ∈ U) (v : Tangent M x) :
    leviCivita g (J A Y) x v = complexStructure A x (leviCivita g Y x v) := by
  apply pairingExt g
  intro w
  let W := U ∩ (A.chart x).source
  have hw := ho.inter (A.chart x).open_source
  have hi : x ∈ W := ⟨hx,A.cover x⟩
  let X := field A x (push A x x v)
  let Z := field A x (push A x x w)
  have hX : VectorFieldOn M W X := (chartField (A := A) x _).mono Set.inter_subset_right
  have hZ : VectorFieldOn M W Z := (chartField (A := A) x _).mono Set.inter_subset_right
  have hy : VectorFieldOn M W Y := hY.mono Set.inter_subset_left
  have e := compatible M g W hw X (J A Y) Z hX (smoothJ A hw hy) hZ x hi
  have f := compatible M g W hw X (J A Z) Y hX (smoothJ A hw hZ) hy x hi
  have eq : (fun y => g.g y (J A Y y) (Z y)) = (fun y => -g.g y (J A Z y) (Y y)) :=
    funext fun y => skewJ A g hk y _ _
  have ex : X x = v := fieldValue A x v
  have ez : Z x = w := fieldValue A x w
  unfold nabla at e f
  rw [eq,d_neg,ex,ez] at e
  rw [ex,show leviCivita g (J A Z) x v = complexStructure A x (leviCivita g Z x v) from
    coordParallel A g hk x v _,skewJ A g hk] at f
  rw [skewJ A g hk]
  change -d _ x v = _ + g.g x (complexStructure A x (Y x)) _ at e
  change d _ x v = _ + g.g x (complexStructure A x (Z x)) _ at f
  rw [ez] at f
  linarith only [e,f]

variable {a : M}
def herm (x : M) (u w : Tangent M x) : ℂ :=
  ((g.g x u w : ℂ) - Complex.I * g.g x (complexStructure A x u) w) / 2

lemma hermSymm (hk : IsKahler A g) (u w : Tangent M x) :
    herm A g x w u = star (herm A g x u w) := by
  unfold herm
  rw [g.symm x w u,skewJ A g hk x w u]
  simp

lemma hermLinear (ha : x ∈ (A.chart a).source) (w : Tangent M x) :
    ∃ l : Space A.n →ₗ[ℂ] ℂ, ∀ z, l z = herm A g x (chartVector A a x z) w := by
  refine ⟨{ toFun := fun z => herm A g x (chartVector A a x z) w
            map_add' := ?_
            map_smul' := ?_ },fun _ => rfl⟩
  · intro u v
    have ea : chartVector A a x (u+v) = chartVector A a x u + chartVector A a x v :=
      map_add (push A a x).inverse u v
    simp only [ea,herm,map_add,LinearMap.add_apply,Complex.ofReal_add]
    ring
  · intro c u
    have e : c • u = c.re • u + c.im • (Complex.I • u) := by
      funext i
      simp only [Pi.smul_apply,Pi.add_apply,Complex.real_smul,smul_eq_mul]
      linear_combination -(u i) * c.re_add_im
    have ec : chartVector A a x (c • u) = c.re • chartVector A a x u +
        c.im • complexStructure A x (chartVector A a x u) := by
      rw [e,← vectorJ A ha]
      change (push A a x).inverse _ = c.re • (push A a x).inverse u + c.im • (push A a x).inverse (Complex.I • u)
      rw [map_add,map_smul,map_smul]
    rw [ec]
    simp only [herm,map_add,map_smul,complex_sq,map_neg,LinearMap.add_apply,
      LinearMap.smul_apply,LinearMap.neg_apply,smul_eq_mul,Complex.ofReal_add,
      Complex.ofReal_mul,Complex.ofReal_neg,RingHom.id_apply]
    apply Complex.ext <;> simp <;> ring

lemma pushBack (ha : x ∈ (A.chart a).source) (u : Tangent M x) :
    chartVector A a x (push A a x u) = u := (chartInv a x ha).inverse_apply_eq.mpr rfl

lemma hermExpand (ha : x ∈ (A.chart a).source) (w : Tangent M x) (z : Space A.n) :
    herm A g x (chartVector A a x z) w =
      ∑ i, z i * herm A g x (axis A a i x) w := by
  obtain ⟨l,hl⟩ := hermLinear A g ha w
  have he := congrArg l ((Pi.basisFun ℂ (Fin A.n)).sum_repr z)
  rw [map_sum] at he
  simp only [map_smul,smul_eq_mul] at he
  simpa only [map_sum,map_smul,smul_eq_mul,Pi.basisFun_repr,Pi.basisFun_apply,hl,axis] using he.symm

lemma tangentAction (ha : x ∈ (A.chart a).source) (z : Space A.n) (i : Fin A.n) :
    (tangentGram A g a x).mulVec z i = herm A g x (chartVector A a x z) (axis A a i x) := by
  rw [hermExpand A g ha]
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm (herm A g x (axis A a j x) (axis A a i x)) (z j)

lemma tangentUnit (hk : IsKahler A g) (ha : x ∈ (A.chart a).source) :
    IsUnit (tangentGram A g a x).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u w he
  have he' (i) := congrFun he i
  simp only [tangentAction A g ha] at he'
  have eq : chartVector A a x u = chartVector A a x w := by
    apply pairingExt g
    intro z
    have hz : herm A g x z (chartVector A a x u) = herm A g x z (chartVector A a x w) := by
      conv_lhs => arg 4; rw [← pushBack A ha z]
      conv_rhs => arg 4; rw [← pushBack A ha z]
      rw [hermExpand A g ha,hermExpand A g ha]
      apply Finset.sum_congr rfl
      intro i _
      rw [hermSymm A g hk (chartVector A a x u),hermSymm A g hk (chartVector A a x w),he']
    rw [hermSymm A g hk,hermSymm A g hk _ z] at hz
    have hr := congrArg Complex.re (star_injective hz)
    simpa [herm] using hr
  exact ((chartInv a x ha).inverse_apply_eq.mp eq).trans
    ((chartInv a x ha).inverse_apply_eq.mp (rfl : chartVector A a x w = _)).symm


lemma fieldSwap (ha : x ∈ (A.chart a).source) (u w : Space A.n) :
    nabla g (field A a u) (field A a w) x = nabla g (field A a w) (field A a u) x :=
  sub_eq_zero.mp ((torsionFree M g _ (A.chart a).open_source _ _
    (chartField a u) (chartField a w) x ha).trans (fieldBracket A ha u w))

/-- Torsion freeness lets us move J to the differentiated coordinate field and use parallelism there. -/
lemma restrictionJ (hk : IsKahler A g) (ha : x ∈ (A.chart a).source) (v : Tangent M x) :
    restriction A g a x (complexStructure A x v) = Complex.I • restriction A g a x v := by
  let p := push A a x v
  have e : field A a (Complex.I • p) =ᶠ[𝓝 x] J A (field A a p) := by
    filter_upwards [(A.chart a).open_source.mem_nhds ha] with y hy
    exact vectorJ A hy p
  have ep : field A a p x = v := pushBack A ha v
  ext i j
  let w : Space A.n := Pi.single j 1
  change push A a x (leviCivita g (field A a w) x (complexStructure A x v)) i =
    (Complex.I • push A a x (leviCivita g (field A a w) x v)) i
  have eq : field A a (Complex.I • p) x = complexStructure A x v := by
    rw [e.self_of_nhds]
    unfold J
    rw [ep]
  have h₁ := fieldSwap A g ha (Complex.I • p) w
  rw [nabla_congr g (field A a w) e] at h₁
  have h₂ := fieldSwap A g ha w p
  unfold nabla at h₁ h₂
  rw [eq,parallelJ A g hk (Y := field A a p) (A.chart a).open_source (chartField a p) ha,h₂,ep] at h₁
  rw [h₁,pushJ A ha]

def combineReal : ℝ × ℝ →L[ℝ] ℂ :=
  (2 : ℂ)⁻¹ • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) -
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

lemma combineReal_apply (p q : ℝ) :
    combineReal (p,q) = ((p : ℂ) - Complex.I * q) / 2 := by
  change (2 : ℂ)⁻¹ * ((p : ℂ) - Complex.I * q) = _
  ring

lemma tangentEntry (hk : IsKahler A g) (ha : x ∈ (A.chart a).source)
    (i j : Fin A.n) (v : Tangent M x) :
    Diff x (fun y => tangentGram A g a y i j) ∧
    differential (tangentGram A g a) x v i j =
      herm A g x (leviCivita g (axis A a j) x v) (axis A a i x) +
      herm A g x (axis A a j x) (leviCivita g (axis A a i) x v) := by
  let Y := axis A a j
  let Z := axis A a i
  let X := field A a (push A a x v)
  let p := fun y => g.g y (Y y) (Z y)
  let q := fun y => g.g y (J A Y y) (Z y)
  have ho := (A.chart a).open_source
  have hY : VectorFieldOn M (A.chart a).source Y := chartField a _
  have hZ : VectorFieldOn M (A.chart a).source Z := chartField a _
  have hX : VectorFieldOn M (A.chart a).source X := chartField a _
  have hj : VectorFieldOn M (A.chart a).source (J A Y) := smoothJ A ho hY
  have hp : MDifferentiableAt M.model 𝓘(ℝ, ℝ) p x :=
    ((g.smooth _ ho Y Z hY hZ).contMDiffAt (ho.mem_nhds ha)).mdifferentiableAt (by simp)
  have hq : MDifferentiableAt M.model 𝓘(ℝ, ℝ) q x :=
    ((g.smooth _ ho _ Z hj hZ).contMDiffAt (ho.mem_nhds ha)).mdifferentiableAt (by simp)
  let P := fun y => (p y,q y)
  have hP := hp.prodMk_space hq
  have ep : HasMFDerivAt M.model 𝓘(ℝ, ℝ × ℝ) P x
      ((mfderiv M.model 𝓘(ℝ, ℝ) p x).prod (mfderiv M.model 𝓘(ℝ, ℝ) q x)) :=
    ⟨hP.continuousAt,hp.hasMFDerivAt.2.prodMk hq.hasMFDerivAt.2⟩
  have e : (fun y => tangentGram A g a y i j) = combineReal ∘ P :=
    funext fun y => (combineReal_apply (p y) (q y)).symm
  constructor
  · rw [e]
    exact combineReal.mdifferentiableAt.comp x hP
  · change dd (fun y => tangentGram A g a y i j) x v = _
    rw [e]
    change @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) (combineReal ∘ P) x v) = _
    rw [mfderiv_comp x combineReal.mdifferentiableAt hP,combineReal.mfderiv_eq,ep.mfderiv]
    change combineReal (d p x v,d q x v) = _
    have ex : X x = v := pushBack A ha v
    have e1 := compatible M g _ ho X Y Z hX hY hZ x ha
    have e2 := compatible M g _ ho X (J A Y) Z hX hj hZ x ha
    unfold nabla at e1 e2
    rw [ex] at e1 e2
    rw [parallelJ A g hk ho hY ha] at e2
    rw [combineReal_apply]
    unfold p q
    rw [e1,e2]
    simp only [herm,Y,Z,J,Complex.ofReal_add]
    ring

lemma tangentMetric (hk : IsKahler A g) (ha : x ∈ (A.chart a).source) :
    ChernAt A (tangentGram A g a) x (restriction A g a x) := by
  intro v
  refine ⟨?_,restrictionJ A g hk ha v⟩
  let P := tangentGram A g a x
  let B := restriction A g a x v
  have e (i j : Fin A.n) :
      (P * B) i j = herm A g x (leviCivita g (axis A a j) x v) (axis A a i x) := by
    change (tangentGram A g a x).mulVec (push A a x (leviCivita g (axis A a j) x v)) i = _
    rw [tangentAction A g ha,pushBack A ha]
  have hp : Pᴴ = P := by
    ext i j
    exact (hermSymm A g hk (axis A a i x) (axis A a j x)).symm
  have eb : Bᴴ * P = (P * B)ᴴ := by rw [Matrix.conjTranspose_mul,hp]
  change differential (tangentGram A g a) x v = Bᴴ * P + P * B
  rw [eb]
  ext i j
  rw [Matrix.add_apply,Matrix.conjTranspose_apply,e,e,(tangentEntry A g hk ha i j v).2,
    ← hermSymm A g hk,add_comm]

theorem parallel : Specs.IndexGeometry.GEO12.Kahler.parallel := by
  intro M A g hk
  refine ⟨fun _ ho _ hY _ hx v => parallelJ A g hk ho hY hx v,?_⟩
  intro a x ha
  have hb := tangentMetric A g hk ha
  have hu := tangentUnit A g hk ha
  have hd : MDifferentiableAt M.model 𝓘(ℝ, Mat A.n) (tangentGram A g a) x := by
    let L : (Fin A.n → Space A.n) →L[ℝ] Mat A.n :=
      (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
    exact L.mdifferentiableAt.comp x (f := fun y i j => tangentGram A g a y i j)
      (mdifferentiableAt_pi_space.mpr fun i => mdifferentiableAt_pi_space.mpr fun j =>
        (tangentEntry A g hk ha i j 0).1)
  exact ⟨forced hu hb,hb,dualChern hd hu hb,detChern hd hu hb⟩

end IndexGeometry.GEO12.Kahler
