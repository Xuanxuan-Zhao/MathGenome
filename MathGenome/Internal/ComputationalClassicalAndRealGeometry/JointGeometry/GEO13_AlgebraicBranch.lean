import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_AlgebraicBranch
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_NormalData
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpectralProjector
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_NormalGraph
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_LabeledUnion
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.AlgebraicBranch

open Specs.JointGeometry.AlgebraicBranch
open Specs.JointGeometry.RealAffine
open Specs.JointGeometry.SpectralProjector
open Set Matrix MvPolynomial Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

noncomputable section

private abbrev polynomialMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (Poly (n + n*n)) :=
  fun i j => X (Fin.natAdd n (finProdFinEquiv (i,j)))

private theorem eval_lift {n : ℕ} (y : Ambient n) (p : Poly n) :
    eval y (rename (Fin.castAdd (n*n)) p) = eval (basePoint y) p :=
  eval_rename _ _ _

private theorem matrix_equations {n : ℕ} (y : Ambient n)
    (B : Matrix (Fin n) (Fin n) (Poly (n + n*n))) :
    (∀ p ∈ range (fun ij : Fin n × Fin n => B ij.1 ij.2), eval y p = 0) ↔
      (eval y).mapMatrix B = 0 := by
  simp only [Set.forall_mem_range, Prod.forall]
  exact ⟨fun h => Matrix.ext h, fun h i j => congrFun (congrFun h i) j⟩

theorem clearedEquations : ClearedEquations := by
  intro n k F hF y
  let A := polynomialMatrix n
  let N := F.matrixNumerator.map (rename (Fin.castAdd (n*n)))
  let V := fun i => rename (Fin.castAdd (n*n)) (F.vectorNumerator i)
  let B := matrixPoint y
  let x := basePoint y
  let e : Matrix (Fin n) (Fin n) (Poly (n+n*n)) →+* Mat n := (eval y).mapMatrix
  have hA : e A = B := by
    ext i j
    exact eval_X _
  have hAt : e Aᵀ = Bᵀ := congrArg Matrix.transpose hA
  have hN : e N = eval x F.matrixDenominator • F.Q x := by
    ext i j
    change eval y (rename (Fin.castAdd (n*n)) (F.matrixNumerator i j)) = _
    rw [eval_lift]
    change _ = eval x F.matrixDenominator *
      (eval x (F.matrixNumerator i j) / eval x F.matrixDenominator)
    field_simp [(hF.2.1 x).ne']
    rfl
  have hV : (eval y ∘ V) = eval x F.vectorDenominator • F.v x := by
    funext i
    change eval y (rename (Fin.castAdd (n*n)) (F.vectorNumerator i)) = _
    rw [eval_lift]
    change _ = eval x F.vectorDenominator *
      (eval x (F.vectorNumerator i) / eval x F.vectorDenominator)
    field_simp [(hF.2.2 x).ne']
    rfl
  have ht : eval y (A.trace - C (k : ℝ)) = B.trace - (k : ℝ) := by
    rw [map_sub, AddMonoidHom.map_trace, eval_C]
    exact congrArg (fun D : Mat n => D.trace - (k : ℝ)) hA
  have hv : (∀ p ∈ range (A *ᵥ V), eval y p = 0) ↔ B *ᵥ F.v x = 0 := by
    rw [Set.forall_mem_range]
    have heV : (eval y) ∘ (A *ᵥ V) = B *ᵥ (eval x F.vectorDenominator • F.v x) := by
      funext i
      exact (RingHom.map_mulVec (eval y) A V i).trans (by
        rw [show A.map (eval y) = B from hA, hV])
    change (∀ i, ((eval y) ∘ (A *ᵥ V)) i = 0) ↔ _
    rw [heV, Matrix.mulVec_smul]
    constructor
    · intro h
      exact (smul_eq_zero.mp (funext h)).resolve_left (hF.2.2 x).ne'
    · intro h
      simp [h]
  change (∀ p ∈ equations k F, eval y p = 0) ↔ _
  change (∀ p ∈ (range (fun ij : Fin n × Fin n => (Aᵀ - A) ij.1 ij.2) ∪
    range (fun ij : Fin n × Fin n => (A * A - A) ij.1 ij.2) ∪
    range (fun ij : Fin n × Fin n => (A * N - N * A) ij.1 ij.2) ∪
    {A.trace - C (k : ℝ)}) ∪ range (A *ᵥ V), eval y p = 0) ↔
    IsProjector k B ∧ Commute (F.Q x) B ∧ B *ᵥ F.v x = 0
  simp only [Set.forall_mem_union, matrix_equations, Set.forall_mem_singleton, hv, ht]
  change (((e (Aᵀ - A) = 0 ∧ e (A * A - A) = 0) ∧ e (A * N - N * A) = 0) ∧
    B.trace - (k : ℝ) = 0) ∧ B *ᵥ F.v x = 0 ↔ _
  simp only [map_sub, map_mul, hAt, hA, hN, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
    smul_eq_zero, (hF.2.1 x).ne', false_or, sub_eq_zero, IsProjector, Commute, SemiconjBy]
  constructor
  · rintro ⟨⟨⟨⟨hs, hi⟩, hc⟩, ht⟩, hv⟩
    exact ⟨⟨hs, hi, ht⟩, hc.symm, hv⟩
  · rintro ⟨⟨hs, hi, ht⟩, hc, hv⟩
    exact ⟨⟨⟨⟨hs, hi⟩, hc.symm⟩, ht⟩, hv⟩

open private existsIndependentRows gram_det_ne_zero_of_independent gram_range_rank
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_NormalData

private theorem rank_of_projector {n k : ℕ} {A : Mat n} (hA : IsProjector k A) :
    Module.finrank ℝ (LinearMap.range A.toLin') = k := by
  let f := A.mulVecLin
  have hf : IsIdempotentElem f := by
    change f * f = f
    exact (mulVecLin_mul A A).symm.trans (congrArg Matrix.mulVecLin hA.2.1)
  have ht := LinearMap.IsProj.trace (LinearMap.IsIdempotentElem.isProj_range f hf)
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n))] at ht
  change (LinearMap.toMatrix' (Matrix.toLin' A)).trace =
      (Module.finrank ℝ (LinearMap.range A.toLin') : ℝ) at ht
  rw [LinearMap.toMatrix'_toLin', hA.2.2] at ht
  exact_mod_cast ht.symm

private theorem frame_range {n k : ℕ} {A : Mat n} (hA : IsProjector k A)
    (J : Fin k ↪ Fin n) (hu : IsUnit ((columnFrame J A)ᵀ * columnFrame J A)) :
    LinearMap.range (columnFrame J A).toLin' = LinearMap.range A.toLin' := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Matrix.range_toLin', Matrix.range_toLin']
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨J i, rfl⟩
  · rw [rank_of_projector hA]
    have hd := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
    have hr := gram_range_rank (columnFrame J A)ᵀ (by
      simpa only [Specs.JointGeometry.NormalData.gram, transpose_transpose] using hd)
    rw [transpose_transpose] at hr
    exact hr.ge

private theorem frame_left_inverse {n k : ℕ} (D : Matrix (Fin n) (Fin k) ℝ)
    (hu : IsUnit (Dᵀ * D)) (u : Point k) :
    ((Dᵀ * D)⁻¹ * Dᵀ) *ᵥ (D *ᵥ u) = u := by
  rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    one_mulVec]

private def matrixToCLM {n k : ℕ} :
    Matrix (Fin k) (Fin n) ℝ →L[ℝ] (Point n →L[ℝ] Point k) :=
  (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv.toContinuousLinearMap

open Asymptotics in
private theorem hasFDerivAt_continuous_apply_of_zero
    {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {L : E → G →L[ℝ] H} {f : E → G} {D : E →L[ℝ] G} {z : E}
    (hL : ContinuousAt L z) (hf : HasFDerivAt f D z) (hz : f z = 0) :
    HasFDerivAt (fun x => L x (f x)) ((L z).comp D) z := by
  have hL0 : Tendsto (fun x => L x - L z) (𝓝 z) (𝓝 (0 : G →L[ℝ] H)) := by
    simpa only [sub_self] using hL.tendsto.sub (tendsto_const_nhds (x := L z))
  have hLo := (isLittleO_one_iff ℝ).mpr hL0
  have hfo : f =O[𝓝 z] (· - z) := by simpa only [hz, sub_zero] using hf.isBigO_sub
  have herr : (fun x => (L x - L z) (f x)) =o[𝓝 z] (· - z) := by
    refine (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := G) (F := H)).isBigO_comp.trans_isLittleO ?_
    simpa only [one_mul, isLittleO_norm_right] using hLo.norm_left.mul_isBigO hfo.norm_right.norm_left
  have hconst := (L z).hasFDerivAt.comp z hf
  apply HasFDerivAt.of_isLittleO
  refine (herr.add hconst.isLittleO).congr_left ?_
  intro x
  simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    hz, map_zero, sub_zero]
  abel

theorem frameRank : FrameRank := by
  intro n k E _ _ A v z hAc hz hproj hzero hdiff hrange
  obtain ⟨J, hJ⟩ := existsIndependentRows (A z).col
    (by rw [← Matrix.range_toLin', rank_of_projector hz])
  let C := fun x => columnFrame J (A x)
  let G := fun x => (C x)ᵀ * C x
  have hG : IsUnit (G z) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    have h := gram_det_ne_zero_of_independent (C z)ᵀ (by
      rw [transpose_transpose]
      exact hJ)
    simpa only [Specs.JointGeometry.NormalData.gram, transpose_transpose] using h
  have hCc : ContinuousAt C z := by
    exact (continuous_id.matrix_submatrix id J).continuousAt.comp hAc
  have hGc : ContinuousAt G z :=
    ((continuous_fst.matrix_mul continuous_snd).continuousAt.comp
      ((continuous_id.matrix_transpose.continuousAt.comp hCc).prodMk hCc))
  have hdet : (G z).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hG).ne_zero
  have hGnear : ∀ᶠ x in 𝓝 z, IsUnit (G x) := by
    filter_upwards [(continuous_id.matrix_det.continuousAt.comp hGc).eventually_ne hdet] with x hx
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx)
  refine ⟨J, hG, ?_, ?_⟩
  · filter_upwards [hGnear, hproj] with x hg hx
    have hR := frame_range hx J hg
    have hm : A x *ᵥ v x ∈ LinearMap.range (C x).toLin' :=
      hR.symm ▸ ⟨v x, rfl⟩
    obtain ⟨u, hu⟩ := hm
    change C x *ᵥ u = _ at hu
    change ((G x)⁻¹ * (C x)ᵀ) *ᵥ (A x *ᵥ v x) = 0 ↔ _
    rw [← hu, frame_left_inverse (C x) hg u]
    exact ⟨fun h => by simp [h], fun h => by
      simpa only [h, mulVec_zero] using (frame_left_inverse (C x) hg u).symm⟩
  · let L := fun x => matrixToCLM ((G x)⁻¹ * (C x)ᵀ)
    have hGi : ContinuousAt (fun x => (G x)⁻¹) z :=
      (continuousAt_matrix_inv (G z) (by
        simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet)).comp hGc
    have hL : ContinuousAt L z :=
      matrixToCLM.continuous.continuousAt.comp ((continuous_fst.matrix_mul continuous_snd).continuousAt.comp
        (hGi.prodMk (continuous_id.matrix_transpose.continuousAt.comp hCc)))
    have hf := hasFDerivAt_continuous_apply_of_zero hL hdiff.hasFDerivAt hzero
    change HasFDerivAt (fun x => frameCoordinates J (A x) (v x)) _ z at hf
    rw [hf.fderiv]
    intro u
    have hm : C z *ᵥ u ∈ LinearMap.range (A z).toLin' :=
      frame_range hz J hG ▸ ⟨u, rfl⟩
    rw [← hrange] at hm
    obtain ⟨e, he⟩ := hm
    refine ⟨e, ?_⟩
    change ((G z)⁻¹ * (C z)ᵀ) *ᵥ (fderiv ℝ (fun x => A x *ᵥ v x) z e) = u
    change fderiv ℝ (fun x => A x *ᵥ v x) z e = _ at he
    rw [he, frame_left_inverse (C z) hG u]

private theorem common_denominator {n : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → Point n → ℝ) (hf : ∀ i, Specs.JointGeometry.NormalData.PositiveQuotient (f i)) :
    ∃ (p : ι → Poly n) (q : Poly n), (∀ x, 0 < eval x q) ∧
      ∀ i x, f i x = eval x (p i) / eval x q := by
  classical
  choose p q hq he using hf
  let Q := ∏ i, q i
  refine ⟨fun i => p i * ∏ j ∈ Finset.univ.erase i, q j, Q, ?_, ?_⟩
  · intro x
    rw [show Q = ∏ i, q i from rfl, map_prod]
    exact Finset.prod_pos (fun i _ => hq i x)
  · intro i x
    let s := ∏ j ∈ Finset.univ.erase i, eval x (q j)
    have hs : 0 < s := Finset.prod_pos (fun j _ => hq j x)
    rw [he, map_mul, show Q = ∏ j, q j from rfl, map_prod, map_prod,
      ← Finset.prod_erase_mul _ (fun j => eval x (q j)) (Finset.mem_univ i)]
    change eval x (p i) / eval x (q i) =
      (eval x (p i) * s) / (s * eval x (q i))
    field_simp [(hq i x).ne', hs.ne']

private theorem normal_quotients {n : ℕ} (Q : Point n → Mat n) (v : Point n → Point n)
    (hS : ∀ x, (Q x).IsSymm)
    (hQ : ∀ i j, Specs.JointGeometry.NormalData.PositiveQuotient (fun x => Q x i j))
    (hv : ∀ i, Specs.JointGeometry.NormalData.PositiveQuotient (fun x => v x i)) :
    ∃ F : NormalQuotients n, F.Valid ∧ F.Q = Q ∧ F.v = v := by
  obtain ⟨N, q, hq, hN⟩ := common_denominator (fun ij : Fin n × Fin n => fun x => Q x ij.1 ij.2)
    (fun ij => hQ ij.1 ij.2)
  obtain ⟨V, r, hr, hV⟩ := common_denominator (fun i : Fin n => fun x => v x i) hv
  let F : NormalQuotients n :=
    ⟨fun i j => (N (i,j) + N (j,i)) * C (1 / 2), q, V, r⟩
  refine ⟨F, ⟨?_, hq, hr⟩, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    change (N (j,i) + N (i,j)) * C (1 / 2) = (N (i,j) + N (j,i)) * C (1 / 2)
    rw [add_comm]
  · funext x i j
    change eval x ((N (i,j) + N (j,i)) * C (1 / 2)) / eval x q = Q x i j
    have hs : Q x j i = Q x i j := congrFun (congrFun (hS x) i) j
    rw [map_mul, map_add, eval_C]
    calc
      (eval x (N (i,j)) + eval x (N (j,i))) * (1 / 2) / eval x q =
          (eval x (N (i,j)) / eval x q + eval x (N (j,i)) / eval x q) * (1 / 2) := by ring
      _ = _ := by rw [← hN (i,j) x, ← hN (j,i) x, hs]; ring
  · funext x i
    exact (hV i x).symm

private theorem pair_base {n : ℕ} (x : Point n) (A : Mat n) :
    basePoint (pairPoint x A) = x := by
  funext i
  simp only [basePoint, pairPoint, Fin.append_left]

private theorem pair_matrix {n : ℕ} (x : Point n) (A : Mat n) :
    matrixPoint (pairPoint x A) = A := by
  ext i j
  simp only [matrixPoint, pairPoint, Fin.append_right, Equiv.symm_apply_apply]

private theorem pair_coordinates {n : ℕ} (y : Ambient n) :
    pairPoint (basePoint y) (matrixPoint y) = y := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [pairPoint, basePoint]
  · simp only [pairPoint, matrixPoint, Fin.append_right, Prod.mk.eta, Equiv.apply_symm_apply]

private theorem smooth_pair {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Point n} {g : E → Mat n} {x : E} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun z => pairPoint (f z) (g z)) x := by
  rw [contDiffAt_pi] at hf ⊢
  change ContDiffAt ℝ ∞ (fun z i j => g z i j) x at hg
  simp only [contDiffAt_pi] at hg
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [pairPoint, Fin.append_left] using hf j
  · simpa only [pairPoint, Fin.append_right] using
      hg (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

private theorem smooth_eval {n : ℕ} (p : Poly n) :
    ContDiff ℝ ∞ (fun x => eval x p) :=
  (AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℝ (Point n)) p).contDiff

private theorem smooth_Q {n : ℕ} (F : NormalQuotients n) (hF : F.Valid) :
    ContDiff ℝ ∞ F.Q := by
  change ContDiff ℝ ∞ (fun x i j =>
    eval x (F.matrixNumerator i j) / eval x F.matrixDenominator)
  simp only [contDiff_pi]
  intro i j
  exact (smooth_eval _).div (smooth_eval _) (fun x => (hF.2.1 x).ne')

private theorem smooth_v {n : ℕ} (F : NormalQuotients n) (hF : F.Valid) :
    ContDiff ℝ ∞ F.v := by
  rw [contDiff_pi]
  intro i
  exact (smooth_eval _).div (smooth_eval _) (fun x => (hF.2.2 x).ne')

private theorem preserved_graph {n : ℕ} (P : Set (Point n)) (F : NormalQuotients n)
    (hF : F.Valid) (hc : IsCompact P) (ha : isAlgebraic P) (hn : isNonsingular P) :
    let G := (fun x => pairPoint x (F.Q x)) '' P
    IsCompact G ∧ isAlgebraic G ∧ isNonsingular G := by
  let p : Fin (n*n) → Poly n :=
    fun ij => F.matrixNumerator (finProdFinEquiv.symm ij).1 (finProdFinEquiv.symm ij).2
  let q : Fin (n*n) → Poly n := fun _ => F.matrixDenominator
  have hgraph : (fun x => pairPoint x (F.Q x)) '' P =
      Specs.JointGeometry.LabeledUnion.graph P p q := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, fun i => ?_⟩
      · change basePoint (pairPoint x (F.Q x)) ∈ P
        rwa [pair_base]
      · change pairPoint x (F.Q x) (Fin.natAdd n i) =
          eval (basePoint (pairPoint x (F.Q x))) (p i) /
            eval (basePoint (pairPoint x (F.Q x))) (q i)
        rw [pair_base]
        simp only [pairPoint, Fin.append_right, p, q, NormalQuotients.Q]
    · rintro ⟨hx, hy⟩
      refine ⟨basePoint y, hx, ?_⟩
      have hM : F.Q (basePoint y) = matrixPoint y := by
        ext i j
        simpa only [p, q, NormalQuotients.Q, matrixPoint, Equiv.symm_apply_apply]
          using (show eval (basePoint y) (p (finProdFinEquiv (i,j))) /
            eval (basePoint y) (q (finProdFinEquiv (i,j))) =
            y (Fin.natAdd n (finProdFinEquiv (i,j))) from (hy _).symm)
      change pairPoint (basePoint y) (F.Q (basePoint y)) = y
      rw [hM, pair_coordinates]
  obtain ⟨ha', hn', _⟩ := JointGeometry.LabeledUnion.quotientGraph P p q ha hn
    (fun x _ _ => (hF.2.1 x).ne')
  refine ⟨hc.image_of_continuousOn ?_, hgraph ▸ ha', hgraph ▸ hn'⟩
  exact fun x _ => (smooth_pair contDiffAt_id (smooth_Q F hF).contDiffAt).continuousAt.continuousWithinAt

open Specs.JointGeometry.GEO13_Tube (UniformTube normalDisk)
open Specs.JointGeometry.GEO13_NormalGraph
open Specs.JointGeometry.NormalData (heightSlice IsProductAlong)
open _root_.JointGeometry.Smooth (Manifold IsSmoothEmbedding)
open _root_.SmoothManifolds.EmbeddedData (euclideanChart)
open _root_.SmoothManifolds.EuclideanTubularData (normalFiber)

open private normalAddition_data closedTube_add displacement_in_fiber base_on projector_on
  projector_at_base smooth_base smooth_projector_family closedTube_compact
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_NormalGraph
open private projectorSymm projectorIdem slice_algebraic slice_nonsingular slice_eq_image
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_NormalData
open private spectralSelection gapDomain gapDomain_open spectralSelection_contDiffOn
  spectralSelection_rank_near projector_mem_gapDomain projector_spectralSelection
  upperProjector_equations upperProjector_spec sym sym_eq_self sym_isHermitian
  compact_composition_control spectralSelection_local
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpectralProjector

private theorem projectorMatrix_eq {n : ℕ} (B : Point n →L[ℝ] Point n) :
    projectorMatrix B = LinearMap.toMatrix' B.toLinearMap := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  rfl

private theorem toCLM_projectorMatrix {n : ℕ} (B : Point n →L[ℝ] Point n) :
    matrixToCLM (projectorMatrix B) = B := by
  apply ContinuousLinearMap.coe_injective
  change Matrix.toLin' (projectorMatrix B) = _
  rw [projectorMatrix_eq, Matrix.toLin'_toMatrix']

private def matrixCLMEquiv (n : ℕ) : Mat n ≃L[ℝ] (Point n →L[ℝ] Point n) :=
  (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

private theorem matrixCLMEquiv_symm {n : ℕ} (B : Point n →L[ℝ] Point n) :
    (matrixCLMEquiv n).symm B = projectorMatrix B := by
  apply (matrixCLMEquiv n).injective
  exact ((matrixCLMEquiv n).apply_symm_apply B).trans (toCLM_projectorMatrix B).symm

private theorem tube_projector_matrix {d n : ℕ} {S : Set (Point n)}
    {M : Manifold d .euclidean S} {T : Manifold n .euclidean (Point n)}
    (U : UniformTube M T) (p : S) : IsProjector (n - d) (projectorMatrix (U.projector p)) := by
  have hi := projectorIdem U p
  have hs := projectorSymm U p
  rw [← projectorMatrix_eq] at hi hs
  let A := projectorMatrix (U.projector p)
  refine ⟨hs, hi, ?_⟩
  let f := A.mulVecLin
  have hf : IsIdempotentElem f := by
    change f * f = f
    exact (mulVecLin_mul A A).symm.trans (congrArg Matrix.mulVecLin hi)
  have ht := LinearMap.IsProj.trace (LinearMap.IsIdempotentElem.isProj_range f hf)
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n))] at ht
  change (LinearMap.toMatrix' (Matrix.toLin' A)).trace =
    (Module.finrank ℝ (LinearMap.range (Matrix.toLin' A)) : ℝ) at ht
  rw [LinearMap.toMatrix'_toLin', show Matrix.toLin' A = (U.projector p).toLinearMap from
    congrArg ContinuousLinearMap.toLinearMap (toCLM_projectorMatrix (U.projector p)),
    U.projectorRank] at ht
  exact ht

private theorem closedTube_eq {d n : ℕ} {S : Set (Point n)}
    {M : Manifold d .euclidean S} {T : Manifold n .euclidean (Point n)}
    (U : UniformTube M T) (r : ℝ) :
    Specs.JointGeometry.NormalData.closedTube U r = closedTube U r := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(U.addition z).property, ?_⟩
    have hb : U.base (U.addition z) = z.val.val.1 := by
      rw [U.base_eq, U.addition.symm_apply_apply]
    have he : displacement U (U.addition z).val = z.val.val.2 := by
      rw [displacement, base_on U (U.addition z), hb, U.addition_eq]
      exact add_sub_cancel_left _ _
    rwa [he]
  · intro hx
    let x' : U.neighborhood := ⟨x, hx.1⟩
    let z := U.addition.symm x'
    have he : (U.addition z).val = x := congrArg Subtype.val (U.addition.apply_symm_apply x')
    refine ⟨z, ?_, he⟩
    have hb : U.base x' = z.val.val.1 := U.base_eq x'
    have hd : displacement U x = z.val.val.2 := by
      rw [displacement, base_on U x', hb, ← he, U.addition_eq]
      exact add_sub_cancel_left _ _
    change dotProduct z.val.val.2 z.val.val.2 ≤ r ^ 2
    rw [← hd]
    exact hx.2

private theorem c1_pi_bound {ι E G : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {f g : E → ι → G} {ε : ℝ} (hε : 0 < ε)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h : ∀ i, ‖f x i - g x i‖ ≤ ε ∧
      ‖fderiv ℝ (fun y => f y i) x - fderiv ℝ (fun y => g y i) x‖ ≤ ε) :
    ‖f x - g x‖ ≤ ε ∧ ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ ε := by
  refine ⟨(pi_norm_le_iff_of_nonneg hε.le).mpr (fun i => (h i).1), ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ hε.le
  intro u
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hε.le (norm_nonneg u))).mpr
  intro i
  have he : ((fderiv ℝ f x - fderiv ℝ g x) u) i =
      (fderiv ℝ (fun y => f y i) x - fderiv ℝ (fun y => g y i) x) u := by
    rw [fderiv_apply hf, fderiv_apply hg]
    rfl
  rw [he]
  exact ((fderiv ℝ (fun y => f y i) x - fderiv ℝ (fun y => g y i) x).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (h i).2 (norm_nonneg _))

private theorem c1_postcomp {n : ℕ} {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] G) {K : Set (Point n)} {f g : Point n → E} {δ : ℝ}
    (hf : ∀ x ∈ K, DifferentiableAt ℝ f x)
    (hg : ∀ x ∈ K, DifferentiableAt ℝ g x)
    (hfg : C1CloseOn K (δ / (‖L‖ + 1)) f g) :
    C1CloseOn K δ (L ∘ f) (L ∘ g) := by
  intro x hx
  have bound (a : ℝ) (ha : 0 ≤ a) (h : a < δ / (‖L‖ + 1)) : ‖L‖ * a < δ := by
    have h' := (lt_div_iff₀ (by positivity : 0 < ‖L‖ + 1)).mp h
    nlinarith [norm_nonneg L]
  constructor
  · change ‖L (f x) - L (g x)‖ < δ
    rw [← map_sub]
    exact (L.le_opNorm _).trans_lt (bound _ (norm_nonneg _) (hfg x hx).1)
  · rw [(L.hasFDerivAt.comp x (hf x hx).hasFDerivAt).fderiv,
      (L.hasFDerivAt.comp x (hg x hx).hasFDerivAt).fderiv, ← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt (bound _ (norm_nonneg _) (hfg x hx).2)

open private upperProjector_unique commutingResidual_eq_zero from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpectralProjector

private theorem Q_symmetric {n : ℕ} (F : NormalQuotients n) (hF : F.Valid) (x : Point n) :
    (F.Q x)ᵀ = F.Q x := by
  ext i j
  exact congrArg (fun p : Poly n => eval x p / eval x F.matrixDenominator)
    (congrFun (congrFun hF.1 i) j)

private theorem basePoint_linear {n : ℕ} :
    ∃ L : Ambient n →L[ℝ] Point n, ⇑L = basePoint := by
  let L : Ambient n →ₗ[ℝ] Point n :=
    { toFun := basePoint, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact ⟨LinearMap.toContinuousLinearMap L, rfl⟩

private theorem matrixPoint_continuous {n : ℕ} :
    Continuous (matrixPoint (n := n)) :=
  continuous_matrix (fun _ _ => continuous_apply _)

private theorem openTube_open {d n : ℕ} {S : Set (Point n)}
    {M : Manifold d .euclidean S} {T : Manifold n .euclidean (Point n)}
    (U : UniformTube M T) (ht : euclideanChart n ∈ T.smoothStructure.val)
    (hj : IsSmoothEmbedding M T Subtype.val) (r : ℝ) :
    IsOpen (openTube U r) := by
  have hd : ContinuousOn (displacement U) U.neighborhood :=
    continuous_id.continuousOn.sub (smooth_base U ht hj).continuousOn
  have hc : ContinuousOn (fun x => dotProduct (displacement U x) (displacement U x)) U.neighborhood :=
    ((continuous_fst.dotProduct continuous_snd).comp_continuousOn (hd.prodMk hd))
  exact hc.isOpen_inter_preimage U.openNeighborhood isOpen_Iio

private theorem selected_branch_open {d n : ℕ} {S : Set (Point n)}
    {M : Manifold d .euclidean S} {T : Manifold n .euclidean (Point n)}
    (U : UniformTube M T) (ht : euclideanChart n ∈ T.smoothStructure.val)
    (hj : IsSmoothEmbedding M T Subtype.val) (r : ℝ) (F : NormalQuotients n) (hF : F.Valid)
    (Ω : Set (Point n)) (hΩ : openTube U r ⊆ Ω)
    (hgap : ∀ x ∈ Ω, F.Q x ∈ gapDomain n) :
    IsOpen {y : locus (n - d) F |
      basePoint y.val ∈ openTube U r ∧ matrixPoint y.val = spectralSelection (F.Q (basePoint y.val))} := by
  obtain ⟨L, hL⟩ := basePoint_linear (n := n)
  have hc : Continuous (basePoint (n := n)) := hL ▸ L.continuous
  rw [isOpen_iff_mem_nhds]
  intro y hy
  change basePoint y.val ∈ openTube U r ∧
    matrixPoint y.val = spectralSelection (F.Q (basePoint y.val)) at hy
  let Q := fun z : locus (n - d) F => F.Q (basePoint z.val)
  let A := fun z : locus (n - d) F => matrixPoint z.val
  have hQ : Continuous Q := (smooth_Q F hF).continuous.comp (hc.comp continuous_subtype_val)
  have hA : Continuous A := matrixPoint_continuous.comp continuous_subtype_val
  have hlocal := (spectralSelection_local (Q y) (hgap _ (hΩ hy.1))).2
  have hp : Tendsto (fun z => (Q z, A z)) (𝓝 y) (𝓝 (Q y, spectralSelection (Q y))) := by
    rw [← show A y = spectralSelection (Q y) from hy.2]
    exact (hQ.prodMk hA).continuousAt
  have hopen : ∀ᶠ z in 𝓝 y, basePoint z.val ∈ openTube U r :=
    (hc.comp continuous_subtype_val).continuousAt ((openTube_open U ht hj r).mem_nhds hy.1)
  filter_upwards [hp.eventually hlocal, hopen] with z hz hzt
  refine ⟨hzt, hz.mp ?_⟩
  have hmem := (clearedEquations F hF z.val).mp z.property
  rw [sym_eq_self (Q_symmetric F hF _)]
  exact commutingResidual_eq_zero hmem.1 hmem.2.1

private theorem graph_geometry {d n : ℕ} {S : Set (Point n)}
    {M : Manifold d .euclidean S} {T : Manifold n .euclidean (Point n)}
    (U : UniformTube M T) (hS : IsCompact S) (ht : euclideanChart n ∈ T.smoothStructure.val)
    (hj : IsSmoothEmbedding M T Subtype.val) (r : ℝ) (hr : 0 < r) (hru : r < U.radius)
    (F : NormalQuotients n) (hF : F.Valid) (Ω : Set (Point n)) (hΩ : IsOpen Ω)
    (hKΩ : closedTube U r ⊆ Ω) (hgap : ∀ x ∈ Ω, F.Q x ∈ gapDomain n)
    (hproj : ∀ x ∈ Ω, IsProjector (n - d) (spectralSelection (F.Q x)) ∧
      Commute (F.Q x) (spectralSelection (F.Q x)))
    (w : Point n → Point n) (hw : ContDiffOn ℝ ∞ w U.neighborhood)
    (hfiber : ∀ p : S, w p.val ∈ normalFiber M Subtype.val p ∧ dotProduct (w p.val) (w p.val) < r ^ 2)
    (hzero : ∀ (p : S) (z : Point n), z ∈ normalFiber M Subtype.val p →
      dotProduct z z ≤ r ^ 2 →
      (spectralSelection (F.Q (p.val + z)) *ᵥ F.v (p.val + z) = 0 ↔ z = w p.val)) :
    let A := spectralSelection ∘ F.Q
    let g : Point n → Ambient n := fun x => pairPoint (x + w x) (A (x + w x))
    let S' := g '' S
    let Z := locus (n - d) F
    S' = {y ∈ Z | basePoint y ∈ openTube U r ∧ matrixPoint y = A (basePoint y)} ∧
    IsCompact S' ∧ S' ⊆ Z ∧ IsClopen (Subtype.val ⁻¹' S' : Set Z) ∧
    (∃ e : S ≃ₜ S', (∀ p, (e p).val = g p.val) ∧
      (∀ y, ∃ hy : basePoint y.val ∈ U.neighborhood,
        e.symm y = U.base ⟨basePoint y.val, hy⟩) ∧
      (∀ p : S, ContDiffAt ℝ ∞ g p.val) ∧
      (∀ y : S', ContDiffAt ℝ ∞ (base U ∘ basePoint) y.val)) := by
  dsimp only
  let A := spectralSelection ∘ F.Q
  let g : Point n → Ambient n := fun x => pairPoint (x + w x) (A (x + w x))
  let S' := g '' S
  let Z := locus (n - d) F
  have hOpenK : openTube U r ⊆ closedTube U r :=
    fun _ hx => ⟨hx.1, hx.2.le⟩
  have hxs (p : S) : p.val + w p.val ∈ openTube U r ∧ base U (p.val + w p.val) = p.val := by
    obtain ⟨hn, hd⟩ := hfiber p
    have hh := normalAddition_data U hn (hd.trans ((sq_lt_sq₀ hr.le U.positive.le).mpr hru))
    exact ⟨⟨hh.1, hh.2.2.2.symm ▸ hd⟩, hh.2.1⟩
  have heq : S' = {y ∈ Z | basePoint y ∈ openTube U r ∧ matrixPoint y = A (basePoint y)} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      let p : S := ⟨x, hx⟩
      have hxt := (hxs p).1
      have hPr := hproj _ (hKΩ (hOpenK hxt))
      have hz := (hzero p (w p.val) (hfiber p).1 (hfiber p).2.le).mpr rfl
      change g x ∈ Z ∧ basePoint (g x) ∈ openTube U r ∧ matrixPoint (g x) = A (basePoint (g x))
      simp only [g, pair_base, pair_matrix]
      exact ⟨(clearedEquations F hF _).mpr (by simpa only [pair_base, pair_matrix] using ⟨hPr.1, hPr.2, hz⟩),
        hxt, trivial⟩
    · rintro ⟨hy, hxt, hA⟩
      let x : U.neighborhood := ⟨basePoint y, hxt.1⟩
      let p := U.base x
      let z := displacement U x.val
      have hz : z ∈ normalFiber M Subtype.val p := displacement_in_fiber U x
      have hx : p.val + z = basePoint y := by
        change p.val + (x.val - base U x.val) = x.val
        rw [base_on U x]
        abel
      have hzero' := (clearedEquations F hF y).mp hy |>.2.2
      rw [hA, ← hx] at hzero'
      have hzw : z = w p.val := (hzero p z hz hxt.2.le).mp hzero'
      refine ⟨p.val, p.property, ?_⟩
      change pairPoint (p.val + w p.val) (A (p.val + w p.val)) = y
      rw [← hzw, hx, ← hA, pair_coordinates]
  have hs : ContDiffOn ℝ ∞ A Ω :=
    ((spectralSelection_contDiffOn n).of_le le_top).comp (smooth_Q F hF).contDiffOn hgap
  have hg (p : S) : ContDiffAt ℝ ∞ g p.val := by
    have hw' := hw.contDiffAt (U.openNeighborhood.mem_nhds (U.containsBase p.property))
    have hx' := hΩ.mem_nhds (hKΩ (hOpenK (hxs p).1))
    have hpos : ContDiffAt ℝ ∞ (fun x => x + w x) p.val := contDiffAt_id.add hw'
    have hcomp : ContDiffAt ℝ ∞ (A ∘ fun x => x + w x) p.val :=
      (hs.contDiffAt hx').comp p.val hpos
    exact smooth_pair hpos hcomp
  have hsub : S' ⊆ Z := fun y hy => (show y ∈ {z ∈ Z | basePoint z ∈ openTube U r ∧
    matrixPoint z = A (basePoint z)} from heq ▸ hy).1
  have hcomp : IsCompact S' := hS.image_of_continuousOn
    (fun x hx => (hg ⟨x, hx⟩).continuousAt.continuousWithinAt)
  refine ⟨heq, hcomp, hsub, ⟨hcomp.isClosed.preimage continuous_subtype_val, ?_⟩, ?_⟩
  · change IsOpen (Subtype.val ⁻¹' S' : Set Z)
    rw [heq]
    convert selected_branch_open U ht hj r F hF Ω (hOpenK.trans hKΩ) hgap using 1
    ext y
    exact and_iff_right y.property
  · have hbase (p : S) : base U (basePoint (g p.val)) = p.val := by
      rw [show basePoint (g p.val) = p.val + w p.val from pair_base _ _]
      exact (hxs p).2
    let e : S ≃ S' :=
      Equiv.ofBijective (fun p => ⟨g p.val, p.val, p.property, rfl⟩)
      ⟨fun p q h => Subtype.ext ((hbase p).symm.trans (by
        rw [congrArg (fun y : S' => base U (basePoint y.val)) h]
        exact hbase q)), by
        rintro ⟨y, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩⟩
    have hce : Continuous e := by
      apply Continuous.subtype_mk
      exact (continuousOn_iff_continuous_domRestrict.mp
        (fun x hx => (hg ⟨x, hx⟩).continuousAt.continuousWithinAt))
    let : CompactSpace S := isCompact_iff_compactSpace.mp hS
    let E := hce.homeoOfEquivCompactToT2
    refine ⟨E, fun _ => rfl, ?_, hg, ?_⟩
    · intro y
      let p := e.symm y
      have he : g p.val = y.val := congrArg Subtype.val (e.apply_symm_apply y)
      have hx : basePoint y.val ∈ U.neighborhood := by
        rw [← he, show basePoint (g p.val) = p.val + w p.val from pair_base _ _]
        exact (hxs p).1.1
      refine ⟨hx, Subtype.ext ?_⟩
      change p.val = _
      calc
        p.val = base U (basePoint (g p.val)) := (hbase p).symm
        _ = base U (basePoint y.val) := congrArg (base U ∘ basePoint) he
        _ = _ := base_on U ⟨basePoint y.val, hx⟩
    · rintro ⟨y, x, hx, rfl⟩
      have hm : basePoint (g x) ∈ U.neighborhood := by
        rw [show basePoint (g x) = x + w x from pair_base _ _]
        exact (hxs ⟨x, hx⟩).1.1
      obtain ⟨L, hL⟩ := basePoint_linear (n := n)
      have hl : ContDiffAt ℝ ∞ (basePoint (n := n)) (g x) := hL ▸ L.contDiff.contDiffAt
      exact ((smooth_base U ht hj).contDiffAt (U.openNeighborhood.mem_nhds hm)).comp _ hl

open private exists_normal_split polynomialMap_hasFDerivAt polynomialMap_eq_zero
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCharts
open private residualPolynomials eval_residualPolynomials matrixEuclidean commutingResidual
  commutingDerivative commutingDerivative_injective commutingResidual_hasFDerivAt
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpectralProjector

private theorem regular_of_submersion {n k : ℕ} {Z : Set (Point n)}
    (y : Z) (p : Fin k → Poly n) (hZ : isAlgebraic Z)
    (hp : ∀ i, p i ∈ vanishingIdeal Z)
    (hzero : ∀ᶠ x in 𝓝 ((JointGeometry.Nash.coordinates n).symm y.val),
      JointGeometry.Nash.coordinates n x ∈ Z ↔ JointGeometry.Nash.polynomialMap p x = 0)
    (hD : Function.Surjective (fderiv ℝ (JointGeometry.Nash.polynomialMap p)
      ((JointGeometry.Nash.coordinates n).symm y.val))) :
    localDimension (evalPoint y) = ((n - k : ℕ) : WithBot ℕ∞) ∧ isNonsingularAt y := by
  obtain ⟨U, hU, hUo, hyU⟩ := mem_nhds_iff.mp hzero
  let y' := (JointGeometry.Nash.coordinates n).symm y.val
  let D := fderiv ℝ (JointGeometry.Nash.polynomialMap p) y'
  obtain ⟨s, hs⟩ := exists_normal_split D hD
  refine JointGeometry.RealAffine.fullRankLocalEquations y s p 1 U
    (ContinuousLinearEquiv.refl ℝ _) hZ (by simp) (by simpa using hp) hUo hyU hU ?_
  let a := s y'
  have hh := s.symm.toContinuousLinearMap.hasFDerivAt.comp a.2
    (hasFDerivAt_prodMk_right a.1 a.2)
  have hD' : HasFDerivAt (JointGeometry.Nash.polynomialMap p) D (s.symm (a.1, a.2)) := by
    rw [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]
    exact (polynomialMap_hasFDerivAt p y').differentiableAt.hasFDerivAt
  have hcomp := hD'.comp a.2 hh
  have he : D.comp (s.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (JointGeometry.Nash.Euclidean (n - k))
        (JointGeometry.Nash.Euclidean k))) =
      (ContinuousLinearEquiv.refl ℝ (JointGeometry.Nash.Euclidean k)).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro b
    exact hs 0 b
  rw [he] at hcomp
  exact hcomp

private theorem fderiv_pair_surjective
    {E F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup N] [NormedSpace ℝ N]
    {f : E → F} {g : E → G} {φ : N → E} {z : N}
    (hf : DifferentiableAt ℝ f (φ z)) (hg : DifferentiableAt ℝ g (φ z))
    (hφ : DifferentiableAt ℝ φ z) (h1 : Function.Surjective (fderiv ℝ f (φ z)))
    (h0 : f ∘ φ =ᶠ[𝓝 z] fun _ => 0)
    (h2 : Function.Surjective (fderiv ℝ (g ∘ φ) z)) :
    Function.Surjective (fderiv ℝ (fun x => (f x, g x)) (φ z)) := by
  have h := (hf.hasFDerivAt.prodMk hg.hasFDerivAt).fderiv
  rw [h]
  intro ⟨a, b⟩
  obtain ⟨v, hv⟩ := h1 a
  obtain ⟨w, hw⟩ := h2 (b - fderiv ℝ g (φ z) v)
  rw [fderiv_comp z hg hφ] at hw
  have hw0 : fderiv ℝ f (φ z) (fderiv ℝ φ z w) = 0 := by
    have he := h0.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z hf hφ, fderiv_const_apply (0 : F)] at he
    exact DFunLike.congr_fun he w
  refine ⟨v + fderiv ℝ φ z w, ?_⟩
  change (fderiv ℝ f (φ z) (v + fderiv ℝ φ z w),
    fderiv ℝ g (φ z) (v + fderiv ℝ φ z w)) = (a, b)
  simp only [map_add, hw0, hv, add_zero,
    show fderiv ℝ g (φ z) (fderiv ℝ φ z w) = b - fderiv ℝ g (φ z) v from hw,
    add_sub_cancel]

private def frameResidualPolys {n k : ℕ} (J : Fin k ↪ Fin n) (F : NormalQuotients n) :
    Fin k → Poly (n + n*n) :=
  let M := polynomialMatrix n
  let C : Matrix (Fin n) (Fin k) (Poly (n + n*n)) := fun i j => M i (J j)
  Cᵀ *ᵥ (M *ᵥ fun i => rename (Fin.castAdd (n*n)) (F.vectorNumerator i))

private def frameResidual {n k : ℕ} (J : Fin k ↪ Fin n) (F : NormalQuotients n)
    (y : Ambient n) : Point k :=
  eval (basePoint y) F.vectorDenominator •
    ((columnFrame J (matrixPoint y))ᵀ *ᵥ (matrixPoint y *ᵥ F.v (basePoint y)))

private theorem eval_frameResidualPolys {n k : ℕ} (J : Fin k ↪ Fin n)
    (F : NormalQuotients n) (hF : F.Valid) (y : Ambient n) (i : Fin k) :
    eval y (frameResidualPolys J F i) = frameResidual J F y i := by
  let A := polynomialMatrix n
  let B := matrixPoint y
  let C : Matrix (Fin n) (Fin k) (Poly (n + n*n)) := fun i j => A i (J j)
  let V := fun i => rename (Fin.castAdd (n*n)) (F.vectorNumerator i)
  let x := basePoint y
  have hA : A.map (eval y) = B := Matrix.ext fun _ _ => eval_X _
  have hC : Cᵀ.map (eval y) = (columnFrame J B)ᵀ := Matrix.ext fun _ _ => eval_X _
  have hv : eval y ∘ V = eval x F.vectorDenominator • F.v x := by
    funext j
    change eval y (rename (Fin.castAdd (n*n)) (F.vectorNumerator j)) = _
    rw [eval_lift]
    change _ = eval x F.vectorDenominator *
      (eval x (F.vectorNumerator j) / eval x F.vectorDenominator)
    field_simp [(hF.2.2 x).ne']
    rfl
  have hm : eval y ∘ (A *ᵥ V) = B *ᵥ (eval x F.vectorDenominator • F.v x) := by
    funext j
    rw [Function.comp_apply, RingHom.map_mulVec, hA, hv]
  change eval y ((Cᵀ *ᵥ (A *ᵥ V)) i) = _
  rw [RingHom.map_mulVec, hC, hm, Matrix.mulVec_smul, Matrix.mulVec_smul]
  rfl

private theorem frameResidual_eq_zero {n k : ℕ} (J : Fin k ↪ Fin n)
    (F : NormalQuotients n) (hF : F.Valid) (y : Ambient n)
    (hA : IsProjector k (matrixPoint y))
    (hJ : IsUnit ((columnFrame J (matrixPoint y))ᵀ * columnFrame J (matrixPoint y))) :
    frameResidual J F y = 0 ↔ matrixPoint y *ᵥ F.v (basePoint y) = 0 := by
  let D := columnFrame J (matrixPoint y)
  let u := matrixPoint y *ᵥ F.v (basePoint y)
  have hu : u ∈ LinearMap.range D.toLin' := frame_range hA J hJ ▸ ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := hu
  change D *ᵥ t = u at ht
  change eval (basePoint y) F.vectorDenominator • (Dᵀ *ᵥ u) = 0 ↔ u = 0
  rw [smul_eq_zero, or_iff_right (hF.2.2 _).ne']
  refine ⟨fun hz => ?_, fun hz => by rw [hz, mulVec_zero]⟩
  have ht0 : t = 0 := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr hJ
    rw [mulVec_zero, ← mulVec_mulVec, ht, hz]
  rw [← ht, ht0, mulVec_zero]

private theorem regular_of_normal_rank {n k : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : NormalQuotients n) (hF : F.Valid) (Ω : Set (Point n)) (hΩ : IsOpen Ω)
    (hgap : ∀ x ∈ Ω, F.Q x ∈ gapDomain n)
    (hproj : ∀ x ∈ Ω, IsProjector k (spectralSelection (F.Q x)) ∧
      Commute (F.Q x) (spectralSelection (F.Q x)))
    (x : E → Point n) (z : E) (hx : DifferentiableAt ℝ x z) (hz : x z ∈ Ω)
    (y : locus k F) (hy : y.val = pairPoint (x z) (spectralSelection (F.Q (x z))))
    (hrank : LinearMap.range
      (fderiv ℝ (fun t => spectralSelection (F.Q (x t)) *ᵥ F.v (x t)) z).toLinearMap =
      LinearMap.range (spectralSelection (F.Q (x z))).toLin') :
    localDimension (evalPoint y) = ((n - k : ℕ) : WithBot ℕ∞) ∧ isNonsingularAt y := by
  let A := spectralSelection ∘ F.Q
  let x₀ := x z
  let P := A x₀
  let Q₀ := F.Q x₀
  let φ := fun t => pairPoint (x t) (A (x t))
  have hφy : φ z = y.val := hy.symm
  have hQ₀ : Q₀ᵀ = Q₀ := Q_symmetric F hF _
  have hA : ContDiffOn ℝ ∞ A Ω :=
    ((spectralSelection_contDiffOn n).of_le le_top).comp (smooth_Q F hF).contDiffOn hgap
  have hAt : ContDiffAt ℝ ∞ A x₀ := hA.contDiffAt (hΩ.mem_nhds hz)
  have hAx : DifferentiableAt ℝ (A ∘ x) z := (hAt.differentiableAt (by simp)).comp z hx
  have hφ : DifferentiableAt ℝ φ z := by
    apply differentiableAt_pi.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [φ, pairPoint, Fin.append_left] using differentiableAt_pi.mp hx j
    · simpa only [φ, pairPoint, Fin.append_right, Function.comp_apply] using
        differentiableAt_pi.mp (differentiableAt_pi.mp hAx (finProdFinEquiv.symm j).1)
          (finProdFinEquiv.symm j).2
  have hnear : ∀ᶠ t in 𝓝 z, x t ∈ Ω := hx.continuousAt (hΩ.mem_nhds hz)
  have hzero : A x₀ *ᵥ F.v x₀ = 0 := by
    have hh := (clearedEquations F hF y.val).mp y.property |>.2.2
    rw [hy, pair_base, pair_matrix] at hh
    exact hh
  have hAv : DifferentiableAt ℝ (fun t => A (x t) *ᵥ F.v (x t)) z :=
    (matrixToCLM.differentiableAt.comp z hAx).clm_apply
      (((smooth_v F hF).contDiffAt.differentiableAt (by simp)).comp z hx)
  obtain ⟨J, hJ, _, hJrank⟩ := frameRank (A ∘ x) (F.v ∘ x) z
    hAx.continuousAt (hproj _ hz).1 (hnear.mono (fun t ht => (hproj _ ht).1))
    hzero hAv hrank
  let H₁ : Ambient n → Mat n := fun u =>
    eval (basePoint u) F.matrixDenominator • commutingResidual P (F.Q (basePoint u)) (matrixPoint u)
  let H₂ := frameResidual J F
  let p₁ := residualPolynomials F.matrixNumerator F.matrixDenominator P
  let p₂ := frameResidualPolys J F
  let p := Fin.append p₁ p₂
  have he₁ (u : Ambient n) (i j : Fin n) :
      eval u (p₁ (finProdFinEquiv (i,j))) = H₁ u i j :=
    eval_residualPolynomials F.matrixNumerator F.matrixDenominator P u
      (hF.2.1 _).ne' i j
  have he₂ (u : Ambient n) (i : Fin k) : eval u (p₂ i) = H₂ u i :=
    eval_frameResidualPolys J F hF u i
  have hH₁ : DifferentiableAt ℝ H₁ (φ z) := by
    apply differentiableAt_pi.mpr
    intro i
    apply differentiableAt_pi.mpr
    intro j
    simpa only [he₁] using
      (smooth_eval (p₁ (finProdFinEquiv (i,j)))).contDiffAt.differentiableAt (by simp)
  have hH₂ : DifferentiableAt ℝ H₂ (φ z) := by
    apply differentiableAt_pi.mpr
    intro i
    simpa only [he₂] using (smooth_eval (p₂ i)).contDiffAt.differentiableAt (by simp)
  have h1 : Function.Surjective (fderiv ℝ H₁ (φ z)) := by
    let ψ := fun R : Mat n => pairPoint x₀ R
    have hψ : DifferentiableAt ℝ ψ P :=
      (smooth_pair contDiffAt_const contDiffAt_id).differentiableAt (by simp)
    let D := commutingDerivative P Q₀
    have hQh : Q₀.IsHermitian := by
      simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ₀
    have hupper : IsUpperProjector Q₀ P := by
      have hh := upperProjector_spec (sym_isHermitian Q₀)
      change IsUpperProjector (sym Q₀) P at hh
      rwa [sym_eq_self hQ₀] at hh
    have hD : Function.Surjective D :=
      LinearMap.injective_iff_surjective.mp
        (commutingDerivative_injective (hproj _ hz).1 hQh (hproj _ hz).2 hupper)
    let r := eval x₀ F.matrixDenominator
    have hr : r ≠ 0 := (hF.2.1 x₀).ne'
    have hder : HasFDerivAt (H₁ ∘ ψ) (r • D) P := by
      have he : H₁ ∘ ψ = fun R => r • commutingResidual P Q₀ R := by
        funext R
        simp only [Function.comp_apply, ψ, H₁, pair_base, pair_matrix]
        rfl
      rw [he]
      exact (commutingResidual_hasFDerivAt P Q₀).const_smul r
    have hdiff : DifferentiableAt ℝ H₁ (ψ P) := hH₁
    have hd := (fderiv_comp P hdiff hψ).symm.trans hder.fderiv
    intro v
    obtain ⟨u, hu⟩ := hD (r⁻¹ • v)
    refine ⟨fderiv ℝ ψ P u, ?_⟩
    change ((fderiv ℝ H₁ (ψ P)).comp (fderiv ℝ ψ P)) u = v
    calc
      _ = (r • D) u := DFunLike.congr_fun hd u
      _ = v := by rw [_root_.smul_apply, hu, smul_smul, mul_inv_cancel₀ hr, one_smul]
  have h0 : H₁ ∘ φ =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hnear] with t ht
    simp only [Function.comp_apply, H₁, φ, pair_base, pair_matrix]
    have hr : commutingResidual P (F.Q (x t)) (A (x t)) = 0 :=
      commutingResidual_eq_zero (hproj _ ht).1 (hproj _ ht).2
    rw [hr, smul_zero]
  have h2 : Function.Surjective (fderiv ℝ (H₂ ∘ φ) z) := by
    let G := fun t => (columnFrame J (A (x t)))ᵀ * columnFrame J (A (x t))
    let g := fun t => frameCoordinates J (A (x t)) (F.v (x t))
    let a := fun t => eval (x t) F.vectorDenominator
    let L := fun t => a t • matrixToCLM (G t)
    have hG : ContinuousAt G z := by
      have hC := (continuous_id.matrix_submatrix id J).continuousAt.comp hAx.continuousAt
      exact (continuous_fst.matrix_mul continuous_snd).continuousAt.comp
        ((continuous_id.matrix_transpose.continuousAt.comp hC).prodMk hC)
    have hL : ContinuousAt L z :=
      ((smooth_eval F.vectorDenominator).continuous.continuousAt.comp hx.continuousAt).smul
        (matrixToCLM.continuous.continuousAt.comp hG)
    have hGn : ∀ᶠ t in 𝓝 z, IsUnit (G t) := by
      have hn := ((Matrix.isUnit_iff_isUnit_det _).mp hJ).ne_zero
      filter_upwards [(continuous_id.matrix_det.continuousAt.comp hG).eventually_ne hn] with t ht
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht)
    have heq : H₂ ∘ φ =ᶠ[𝓝 z] fun t => L t (g t) := by
      filter_upwards [hGn] with t ht
      simp only [Function.comp_apply, H₂, frameResidual, φ, pair_base, pair_matrix]
      change _ = a t • (G t *ᵥ
        (((G t)⁻¹ * (columnFrame J (A (x t)))ᵀ) *ᵥ (A (x t) *ᵥ F.v (x t))))
      conv_rhs =>
        rw [mulVec_mulVec, ← Matrix.mul_assoc,
          mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ht), Matrix.one_mul]
    have hgz : g z = 0 := by
      change _ *ᵥ (A x₀ *ᵥ F.v x₀) = 0
      rw [hzero, mulVec_zero]
    have hdiff : DifferentiableAt ℝ g z := by
      let C := fun t => columnFrame J (A (x t))
      let L' := fun t => matrixToCLM ((G t)⁻¹ * (C t)ᵀ)
      have hc : ContinuousAt C z := (continuous_id.matrix_submatrix id J).continuousAt.comp hAx.continuousAt
      have hden : (G z).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hJ).ne_zero
      have hinv : ContinuousAt Ring.inverse (G z).det := by
        simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hden
      have hGi : ContinuousAt (fun t => (G t)⁻¹) z :=
        (continuousAt_matrix_inv (G z) hinv).comp hG
      have hL' : ContinuousAt L' z :=
        matrixToCLM.continuous.continuousAt.comp ((continuous_fst.matrix_mul continuous_snd).continuousAt.comp
          (hGi.prodMk (continuous_id.matrix_transpose.continuousAt.comp hc)))
      exact (hasFDerivAt_continuous_apply_of_zero hL' hAv.hasFDerivAt hzero).differentiableAt
    have hd := hasFDerivAt_continuous_apply_of_zero hL hdiff.hasFDerivAt hgz
    rw [heq.fderiv_eq, hd.fderiv]
    have hGs : Function.Surjective (matrixToCLM (G z)) :=
      LinearMap.injective_iff_surjective.mp (Matrix.mulVec_injective_iff_isUnit.mpr hJ)
    have hLz : Function.Surjective (L z) := by
      intro b
      obtain ⟨v, hv⟩ := hGs ((a z)⁻¹ • b)
      refine ⟨v, ?_⟩
      change a z • matrixToCLM (G z) v = _
      rw [hv, smul_smul, mul_inv_cancel₀ (hF.2.2 _).ne', one_smul]
    exact hLz.comp hJrank
  have hD := fderiv_pair_surjective hH₁ hH₂ hφ h1 h0 h2
  let e : JointGeometry.Nash.Euclidean (n*n+k) ≃L[ℝ] (Mat n × Point k) :=
    EuclideanSpace.finAddEquivProd.trans
      ((matrixEuclidean n).prodCongr (JointGeometry.Nash.coordinates k))
  let c := JointGeometry.Nash.coordinates (n+n*n)
  have heq (u : JointGeometry.Nash.Euclidean (n+n*n)) :
      e (JointGeometry.Nash.polynomialMap p u) = (H₁ (c u), H₂ (c u)) := by
    apply Prod.ext
    · ext i j
      change (JointGeometry.Nash.coordinates (n*n+k) (JointGeometry.Nash.polynomialMap p u))
        (Fin.castAdd k (finProdFinEquiv (i,j))) = _
      simpa only [JointGeometry.Nash.polynomialMap, ContinuousLinearEquiv.apply_symm_apply, p,
        Fin.append_left] using he₁ (c u) i j
    · funext i
      change (JointGeometry.Nash.coordinates (n*n+k) (JointGeometry.Nash.polynomialMap p u))
        (Fin.natAdd (n*n) i) = _
      simpa only [JointGeometry.Nash.polynomialMap, ContinuousLinearEquiv.apply_symm_apply, p,
        Fin.append_right] using he₂ (c u) i
  have hvanish : ∀ i, p i ∈ vanishingIdeal (locus k F) := by
    intro i
    apply RealAffine.mem_vanishingIdeal.mpr
    intro u hu
    obtain ⟨hp, hc, hv⟩ := (clearedEquations F hF u).mp hu
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · obtain ⟨⟨a,b⟩, rfl⟩ := finProdFinEquiv.surjective j
      rw [show p (Fin.castAdd k (finProdFinEquiv (a,b))) = p₁ (finProdFinEquiv (a,b)) from
        Fin.append_left _ _ _, he₁]
      have h := commutingResidual_eq_zero (P := P) hp hc
      simp only [H₁, h, smul_zero, Matrix.zero_apply]
    · rw [show p (Fin.natAdd (n*n) j) = p₂ j from Fin.append_right _ _ _, he₂]
      simp only [H₂, frameResidual, hv, mulVec_zero, smul_zero, Pi.zero_apply]
  have hlocal : ∀ᶠ u in 𝓝 y.val, u ∈ locus k F ↔ H₁ u = 0 ∧ H₂ u = 0 := by
    have hs := (spectralSelection_local Q₀ (hgap _ hz)).2
    obtain ⟨b, hb⟩ := basePoint_linear (n := n)
    have hbc : Continuous (basePoint (n := n)) := hb ▸ b.continuous
    have hcQ : Continuous (F.Q ∘ basePoint) := (smooth_Q F hF).continuous.comp hbc
    have hby : basePoint y.val = x₀ := by rw [hy, pair_base]
    have hmy : matrixPoint y.val = P := by
      rw [hy, pair_matrix]
      rfl
    have hc : Tendsto (fun u : Ambient n => (F.Q (basePoint u), matrixPoint u)) (𝓝 y.val)
        (𝓝 (Q₀, P)) := by
      rw [← hmy, show Q₀ = F.Q (basePoint y.val) by rw [hby]]
      exact (hcQ.prodMk matrixPoint_continuous).continuousAt
    let C := fun u : Ambient n => columnFrame J (matrixPoint u)
    have hcC : Continuous C := matrixPoint_continuous.matrix_submatrix id J
    have hJ' : IsUnit ((C y.val)ᵀ * C y.val) := by
      change IsUnit ((columnFrame J (matrixPoint y.val))ᵀ * columnFrame J (matrixPoint y.val))
      rw [hmy]
      exact hJ
    have hJn : ∀ᶠ u in 𝓝 y.val, IsUnit ((C u)ᵀ * C u) := by
      filter_upwards [(hcC.matrix_transpose.matrix_mul hcC).matrix_det.continuousAt.eventually_ne
        (((Matrix.isUnit_iff_isUnit_det _).mp hJ').ne_zero)] with u hu
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu)
    have hbyΩ : basePoint y.val ∈ Ω := hby.symm ▸ hz
    filter_upwards [hc.eventually hs, hJn, hbc.continuousAt (hΩ.mem_nhds hbyΩ)]
      with u hs' hj' hu
    have he : IsProjector k (matrixPoint u) ∧ Commute (F.Q (basePoint u)) (matrixPoint u) ↔ H₁ u = 0 := by
      change _ ↔ eval (basePoint u) F.matrixDenominator •
        commutingResidual P (F.Q (basePoint u)) (matrixPoint u) = 0
      rw [smul_eq_zero, or_iff_right (hF.2.1 _).ne']
      rw [sym_eq_self (Q_symmetric F hF _)] at hs'
      exact ⟨fun h => commutingResidual_eq_zero h.1 h.2, fun h => by
        rw [hs'.mp h]
        exact hproj _ hu⟩
    constructor
    · intro h
      obtain ⟨ha, hc, hv⟩ := (clearedEquations F hF u).mp h
      exact ⟨he.mp ⟨ha, hc⟩, (frameResidual_eq_zero J F hF u ha hj').mpr hv⟩
    · rintro ⟨h₁, h₂⟩
      obtain ⟨ha, hc⟩ := he.mpr h₁
      exact (clearedEquations F hF u).mpr ⟨ha, hc, (frameResidual_eq_zero J F hF u ha hj').mp h₂⟩
  let u₀ := c.symm y.val
  have hu₀ : c u₀ = φ z := (c.apply_symm_apply _).trans hφy.symm
  have hnearZ : ∀ᶠ u in 𝓝 u₀, c u ∈ locus k F ↔ JointGeometry.Nash.polynomialMap p u = 0 := by
    have hc : Tendsto c (𝓝 u₀) (𝓝 y.val) := by
      simpa only [u₀, ContinuousLinearEquiv.apply_symm_apply] using
        (c.continuous.continuousAt (x := u₀)).tendsto
    filter_upwards [hc.eventually hlocal] with u hu
    rw [← e.map_eq_zero_iff, heq]
    simpa only [Prod.mk_eq_zero] using hu
  have hDs : Function.Surjective (fderiv ℝ (JointGeometry.Nash.polynomialMap p) u₀) := by
    let H := fun u => (H₁ u, H₂ u)
    have hHd : HasFDerivAt H (fderiv ℝ H (φ z)) (c u₀) := by
      rw [hu₀]
      exact (hH₁.prodMk hH₂).hasFDerivAt
    have hd := e.symm.toContinuousLinearMap.hasFDerivAt.comp u₀
      (hHd.comp u₀ c.toContinuousLinearMap.hasFDerivAt)
    have hp' : HasFDerivAt (JointGeometry.Nash.polynomialMap p)
        (e.symm.toContinuousLinearMap.comp ((fderiv ℝ H (φ z)).comp c.toContinuousLinearMap)) u₀ := by
      apply hd.congr_of_eventuallyEq
      filter_upwards with u
      exact (e.symm_apply_apply _).symm.trans (congrArg e.symm (heq u))
    rw [hp'.fderiv]
    exact e.symm.surjective.comp (hD.comp c.surjective)
  have hn := regular_of_submersion y p ⟨equations k F, rfl⟩ hvanish hnearZ hDs
  simpa only [show n + n*n - (n*n+k) = n - k by omega] using hn

private theorem scalar_opNorm_le {n : ℕ} (τ : ℝ) (hτ : 0 ≤ τ)
    (D : Point n →L[ℝ] ℝ) (hD : ∀ i, ‖D (Pi.single i 1)‖ ≤ τ) :
    ‖D‖ ≤ (n : ℝ) * τ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  conv_lhs => rw [pi_eq_sum_univ' u]
  rw [map_sum]
  calc
    ‖∑ i : Fin n, D (u i • Pi.single i 1)‖ ≤ ∑ i : Fin n, ‖D (u i • Pi.single i 1)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ‖u‖ * τ := Finset.sum_le_sum fun i _ => by
      rw [map_smul, norm_smul]
      exact mul_le_mul (norm_le_pi_norm u i) (hD i) (norm_nonneg _) (norm_nonneg _)
    _ = (n : ℝ) * τ * ‖u‖ := by simp; ring

private theorem approximants {d n m : ℕ} {S : Set (Point (n + 1))}
    {M : Manifold (d + 1) .euclidean S} {T : Manifold (n + 1) .euclidean (Point (n + 1))}
    (U : UniformTube M T) (L : Set (Point n)) (p : Fin m → Poly n)
    (hS : IsCompact S) (ht : euclideanChart (n + 1) ∈ T.smoothStructure.val)
    (hj : IsSmoothEmbedding M T Subtype.val) (hd : d < n)
    (hLc : IsCompact L) (hLa : isAlgebraic L) (hLn : isNonsingular L)
    (hp : Ideal.span (range p) = vanishingIdeal L) (hprod : IsProductAlong S L)
    (r a : ℝ) (hr : 0 < r) (hru : r < U.radius) (ha : 0 < a) :
    ∃ F : NormalQuotients (n + 1), F.Valid ∧
      C1CloseOn (closedTube U r) a F.Q (projectorMatrix ∘ projector U) ∧
      C1CloseOn (closedTube U r) a F.v (displacement U) ∧
      ∀ x ∈ heightSlice L, x ∈ U.neighborhood ∧
        F.Q x = projectorMatrix (projector U x) ∧ F.v x = 0 := by
  let τ := (a / 2) / (n + 1 : ℝ)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ' : τ ≤ a / 2 := div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hτmul : (↑(n + 1) : ℝ) * τ = a / 2 := by
    push_cast
    dsimp [τ]
    field_simp
  obtain ⟨b, u, Q, v, hb, hu, hQs, hQp, hvp, hfix, hQ, hv⟩ :=
    JointGeometry.NormalData.productCollarNormalApproximation M T U L p hS ht hj hd
      hLc hLa hLn hp hprod r hr hru τ hτ
  obtain ⟨F, hF, hFQ, hFv⟩ := normal_quotients Q v hQs hQp hvp
  let B := projectorMatrix ∘ projector U
  have hB : ContDiffOn ℝ ∞ B U.neighborhood := by
    have he : B = (matrixCLMEquiv (n + 1)).symm ∘ projector U :=
      funext (fun x => (matrixCLMEquiv_symm _).symm)
    rw [he]
    exact (matrixCLMEquiv (n + 1)).symm.contDiff.comp_contDiffOn (smooth_projector_family U ht)
  have hU : ContDiffOn ℝ ∞ (displacement U) U.neighborhood :=
    contDiffOn_id.sub (smooth_base U ht hj)
  have hbEq (x : Point (n + 1)) (hx : x ∈ U.neighborhood) : b x = B x := by
    rw [show B x = projectorMatrix (projector U x) from rfl, projector_on U ⟨x, hx⟩]
    exact Matrix.ext (hb ⟨x, hx⟩)
  have huEq (x : Point (n + 1)) (hx : x ∈ U.neighborhood) : u x = displacement U x := by
    rw [displacement, base_on U ⟨x, hx⟩]
    exact hu ⟨x, hx⟩
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · intro x hx
    have hK : x ∈ Specs.JointGeometry.NormalData.closedTube U r := (closedTube_eq U r).symm ▸ hx
    have hB' := (hB.contDiffAt (U.openNeighborhood.mem_nhds hx.1)).differentiableAt (by simp)
    have hQ' := ((smooth_Q F hF).contDiffAt (x := x)).differentiableAt (by simp)
    have hc : ‖F.Q x - B x‖ ≤ a / 2 ∧
        ContinuousLinearMap.opNorm (fderiv ℝ F.Q x - fderiv ℝ B x) ≤ a / 2 := by
      apply c1_pi_bound (by positivity) hQ' hB'
      intro i
      apply c1_pi_bound (by positivity) (differentiableAt_pi.mp hQ' i) (differentiableAt_pi.mp hB' i)
      intro j
      have hbe : (fun y => b y i j) =ᶠ[𝓝 x] (fun y => B y i j) := by
        filter_upwards [U.openNeighborhood.mem_nhds hx.1] with y hy
        exact congrFun (congrFun (hbEq y hy) i) j
      rw [hFQ, ← hbe.eq_of_nhds, ← hbe.fderiv_eq]
      refine ⟨(by rw [Real.norm_eq_abs]; exact (hQ i j x hK).1.le.trans hτ'), ?_⟩
      rw [← hτmul]
      apply scalar_opNorm_le τ hτ.le
      intro l
      simpa only [_root_.sub_apply, Real.norm_eq_abs] using ((hQ i j x hK).2 l).le
    exact ⟨hc.1.trans_lt (by linarith), hc.2.trans_lt (by linarith)⟩
  · intro x hx
    have hK : x ∈ Specs.JointGeometry.NormalData.closedTube U r := (closedTube_eq U r).symm ▸ hx
    have hu' := (hU.contDiffAt (U.openNeighborhood.mem_nhds hx.1)).differentiableAt (by simp)
    have hv' := ((smooth_v F hF).contDiffAt (x := x)).differentiableAt (by simp)
    have hc : ‖F.v x - displacement U x‖ ≤ a / 2 ∧
        ‖fderiv ℝ F.v x - fderiv ℝ (displacement U) x‖ ≤ a / 2 := by
      apply c1_pi_bound (by positivity) hv' hu'
      intro i
      have hue : (fun y => u y i) =ᶠ[𝓝 x] (fun y => displacement U y i) := by
        filter_upwards [U.openNeighborhood.mem_nhds hx.1] with y hy
        exact congrFun (huEq y hy) i
      rw [hFv, ← hue.eq_of_nhds, ← hue.fderiv_eq]
      refine ⟨(by rw [Real.norm_eq_abs]; exact (hv i x hK).1.le.trans hτ'), ?_⟩
      rw [← hτmul]
      apply scalar_opNorm_le τ hτ.le
      intro l
      simpa only [_root_.sub_apply, Real.norm_eq_abs] using ((hv i x hK).2 l).le
    exact ⟨hc.1.trans_lt (by linarith), hc.2.trans_lt (by linarith)⟩
  · intro x hx
    have hxs : x ∈ S := by
      have hs := (hprod ⟨x ∘ Fin.castSucc, hx.1⟩).self_of_nhds
      have he : Fin.snoc (x ∘ Fin.castSucc) 0 = x := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using hx.2.symm
        · simp
      rw [he] at hs
      exact hs.mpr hx.1
    have hxu := U.containsBase hxs
    exact ⟨hxu, (congrFun hFQ x).trans ((hfix x hx).1.trans (hbEq x hxu)),
      (congrFun hFv x).trans (hfix x hx).2⟩

theorem algebraicBranch : Construction := by
  intro d n m S M T U L p hS ht hj hd hLc hLa hLn hp hPS hprod r hr hru ε hε
  let k := n + 1 - (d + 1)
  let K := closedTube U r
  let B : Point (n + 1) → Mat (n + 1) := projectorMatrix ∘ projector U
  let CL := (matrixCLMEquiv (n + 1)).toContinuousLinearMap
  obtain ⟨δ, hδ, hnormal⟩ := JointGeometry.NormalGraph.normalGraph M T hS ht hj U r ε hr hru hε
  let a := δ / (ContinuousLinearMap.opNorm CL + 1)
  have ha : 0 < a := div_pos hδ (add_pos_of_nonneg_of_pos (ContinuousLinearMap.opNorm_nonneg CL) zero_lt_one)
  let V : Set (Mat (n + 1)) := {Q | Q ∈ gapDomain (n + 1) ∧ (spectralSelection Q).trace = k}
  have hV : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro Q hQ
    change Q ∈ gapDomain (n + 1) ∧ (spectralSelection Q).trace = k at hQ
    filter_upwards [(gapDomain_open _).mem_nhds hQ.1, spectralSelection_rank_near hQ.1 hQ.2]
      with Q' hQ' ht'
    exact ⟨hQ', ht'.2.2⟩
  have hBpr : ∀ x ∈ U.neighborhood, IsProjector k (B x) := by
    intro x hx
    change IsProjector k (projectorMatrix (projector U x))
    rw [projector_on U ⟨x, hx⟩]
    exact tube_projector_matrix U (U.base ⟨x, hx⟩)
  have hBV : B '' K ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' := hBpr x hx.1
    exact ⟨projector_mem_gapDomain hx', by rw [projector_spectralSelection hx', hx'.2.2]⟩
  have hB : ContDiffOn ℝ ∞ B U.neighborhood := by
    have he : B = (matrixCLMEquiv (n + 1)).symm ∘ projector U :=
      funext (fun x => (matrixCLMEquiv_symm _).symm)
    rw [he]
    exact (matrixCLMEquiv (n + 1)).symm.contDiff.comp_contDiffOn (smooth_projector_family U ht)
  have hBK : ∀ x ∈ K, spectralSelection ∘ B =ᶠ[𝓝 x] B := by
    intro x hx
    filter_upwards [U.openNeighborhood.mem_nhds hx.1] with y hy
    exact projector_spectralSelection (hBpr y hy)
  obtain ⟨b, hb, hclose⟩ := compact_composition_control (closedTube_compact U hS ht hr hru)
    U.openNeighborhood (show K ⊆ U.neighborhood from fun _ hx => hx.1) (hB.of_le (by simp))
    hV hBV ((spectralSelection_contDiffOn (n + 1)).mono (fun _ hx => hx.1)) hBK ha
  let t := min b δ
  have ht' : 0 < t := lt_min hb hδ
  obtain ⟨F, hF, hQC, hvC, hfix⟩ := approximants U L p hS ht hj hd hLc hLa hLn hp hprod r t hr hru ht'
  let Ω := F.Q ⁻¹' V
  let A : Point (n + 1) → Mat (n + 1) := spectralSelection ∘ F.Q
  have hΩ : IsOpen Ω := hV.preimage (smooth_Q F hF).continuous
  have hQA (x : Point (n + 1)) (hx : x ∈ K) :=
    hclose F.Q ((smooth_Q F hF).contDiffOn.of_le (by simp)) x hx
      ((hQC x hx).1.trans_le (min_le_left _ _)) ((hQC x hx).2.trans_le (min_le_left _ _))
  have hKΩ : K ⊆ Ω := fun x hx => (hQA x hx).1
  have hgap (x : Point (n + 1)) (hx : x ∈ Ω) : F.Q x ∈ gapDomain (n + 1) := hx.1
  have hA : ContDiffOn ℝ ∞ A Ω :=
    ((spectralSelection_contDiffOn (n + 1)).of_le le_top).comp (smooth_Q F hF).contDiffOn hgap
  have hAprop (x : Point (n + 1)) (hx : x ∈ Ω) :
      IsProjector k (A x) ∧ Commute (F.Q x) (A x) ∧
      (1 / 2 : ℝ) ∉ spectrum ℝ (F.Q x) ∧ IsUpperProjector (F.Q x) (A x) := by
    have hs := Q_symmetric F hF x
    obtain ⟨h1, h2, h3⟩ := upperProjector_equations (sym_isHermitian (F.Q x))
    have h4 : (1 / 2 : ℝ) ∉ spectrum ℝ (sym (F.Q x)) := hx.1
    have h5 := upperProjector_spec (sym_isHermitian (F.Q x))
    change Commute (sym (F.Q x)) (A x) at h3
    change IsUpperProjector (sym (F.Q x)) (A x) at h5
    rw [sym_eq_self hs] at h3 h4 h5
    exact ⟨⟨h1, h2, hx.2⟩, h3, h4, h5⟩
  have hCL : C1CloseOn K δ (CL ∘ A) (projector U) := by
    have he : CL ∘ B = projector U := funext (fun _ => toCLM_projectorMatrix _)
    rw [← he]
    apply c1_postcomp CL (fun x hx => (hA.contDiffAt (hΩ.mem_nhds (hKΩ hx))).differentiableAt (by simp))
      (fun x hx => (hB.contDiffAt (U.openNeighborhood.mem_nhds hx.1)).differentiableAt (by simp))
    exact fun x hx => (hQA x hx).2
  have hAA : ∀ x ∈ Ω, ∀ y, CL (A x) (CL (A x) y) = CL (A x) y := by
    intro x hx y
    change A x *ᵥ (A x *ᵥ y) = A x *ᵥ y
    rw [mulVec_mulVec, (hAprop x hx).1.2.1]
  obtain ⟨_, _, w, hw, hW⟩ := hnormal Ω hΩ hKΩ (CL ∘ A) F.v
    (CL.contDiff.comp_contDiffOn hA) (smooth_v F hF).contDiffOn hAA hCL
    (fun x hx => ⟨(hvC x hx).1.trans_le (min_le_right _ _), (hvC x hx).2.trans_le (min_le_right _ _)⟩)
  have hzero (p : S) (z : Point (n + 1)) (hz : z ∈ normalFiber M Subtype.val p)
      (hzz : dotProduct z z ≤ r ^ 2) :
      A (p.val + z) *ᵥ F.v (p.val + z) = 0 ↔ z = w p.val := (hW p).2.2.2.2.1 z hz hzz
  obtain ⟨heq, hSc, hSZ, hcl, he⟩ := graph_geometry U hS ht hj r hr hru F hF Ω hΩ hKΩ hgap
    (fun x hx => ⟨(hAprop x hx).1, (hAprop x hx).2.1⟩) w hw
    (fun p => ⟨(hW p).1, (hW p).2.1⟩) hzero
  have hP (p : S) (hp : p.val ∈ heightSlice L) :
      w p.val = 0 ∧ A p.val = projectorMatrix (U.projector p) ∧
      F.Q p.val = projectorMatrix (U.projector p) ∧ F.v p.val = 0 := by
    obtain ⟨_, hq, hv⟩ := hfix p.val hp
    rw [projector_at_base U p] at hq
    have ha' : A p.val = projectorMatrix (U.projector p) := by
      change spectralSelection (F.Q p.val) = _
      rw [hq, projector_spectralSelection (tube_projector_matrix U p)]
    have hw' := (hW p).2.2.2.2.2.2.1 (by
      change CL (A p.val) = _
      rw [ha']
      exact toCLM_projectorMatrix _) hv
    exact ⟨hw', ha', hq, hv⟩
  have hPc : IsCompact (heightSlice L) := by
    rw [slice_eq_image L]
    apply hLc.image
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using (continuous_const : Continuous (fun _ : Point n => (0 : ℝ)))
    · simpa only [Fin.snoc_castSucc] using (continuous_apply j : Continuous (fun x : Point n => x j))
  obtain ⟨hP'c, hP'a, hP'n⟩ :=
    preserved_graph (heightSlice L) F hF hPc (slice_algebraic hLa) (slice_nonsingular hLn)
  refine ⟨F, hF, Ω, A, w, hΩ, hKΩ, hA, hw, hAprop,
    fun p => ⟨(hW p).1, (hW p).2.1, (hW p).2.2.1, (hW p).2.2.2.1⟩, hP,
    heq, hSc, hSZ, hcl, ?_, he, ?_, ?_, hP'c, hP'a, hP'n⟩
  · intro y hy
    obtain ⟨x, hx, he⟩ := hy
    let p : S := ⟨x, hx⟩
    let z : normalFiber M Subtype.val p := ⟨w x, (hW p).1⟩
    let xfun : normalFiber M Subtype.val p → Point (n + 1) := fun u => p.val + u.val
    have hxd : DifferentiableAt ℝ xfun z :=
      (differentiableAt_const p.val).add (Submodule.subtypeL _).differentiableAt
    have hxΩ : xfun z ∈ Ω :=
      hKΩ (closedTube_add U hr hru (hW p).1 (hW p).2.1.le)
    have hrank := (hW p).2.2.2.2.2.1 z rfl
    obtain ⟨hdim, hreg⟩ := regular_of_normal_rank F hF Ω hΩ hgap
      (fun x hx => ⟨(hAprop x hx).1, (hAprop x hx).2.1⟩) xfun z hxd hxΩ y he.symm hrank
    exact ⟨hreg, hdim.trans (by congr 1; dsimp [k]; omega)⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      let q : {p : S // p.val ∈ heightSlice L} := ⟨⟨x, hPS hx⟩, hx⟩
      exact ⟨q, mem_univ _, congrArg (pairPoint x) (hP q.val hx).2.2.1.symm⟩
    · rintro ⟨q, _, rfl⟩
      exact ⟨q.val.val, q.property, congrArg (pairPoint q.val.val) (hP q.val q.property).2.2.1⟩
  · rintro _ ⟨x, hx, rfl⟩
    let q : S := ⟨x, hPS hx⟩
    obtain ⟨h1, h2, h3, _⟩ := hP q hx
    refine ⟨x, q.property, ?_⟩
    change pairPoint (q.val + w q.val) (A (q.val + w q.val)) = pairPoint q.val (F.Q q.val)
    rw [h1, add_zero, h2, h3]


end
end JointGeometry.AlgebraicBranch
