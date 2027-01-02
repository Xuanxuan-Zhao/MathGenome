import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.FiniteCorners
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Compacts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.MatrixNorm
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.HilbertTensor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C02.Permanence

noncomputable section
namespace IndexGeometry.AN10.FiniteCorners
open Compacts Filter
open Compacts.Spec (H tensorSpace stableAlgebra)
open MatrixNorm.Spec (Mat)
open Spec (trunc U)
open scoped CStarAlgebra Topology
universe u
set_option maxHeartbeats 800000
variable (A : Type u) [NonUnitalCStarAlgebra A]

/-- The first m coordinates of the fixed faithful representation. -/
def embed (m : ℕ) : Mat m A →⋆ₙₐ[ℂ] B A where
  toFun X := ⟨finiteCorner A m (CStarMatrix.ofMatrix.symm X),
    NonUnitalStarSubalgebra.le_topologicalClosure _
      (NonUnitalStarAlgebra.subset_adjoin ℂ (Compacts.Spec.finiteCorners A)
        (Set.mem_iUnion.mpr ⟨m, _, rfl⟩))⟩
  map_zero' := by
    apply Subtype.ext
    change finiteCorner A m 0 = 0
    simp [finiteCorner, Compacts.Spec.finiteCorner]
  map_add' X Y := by
    apply Subtype.ext
    change finiteCorner A m (CStarMatrix.ofMatrix.symm X + CStarMatrix.ofMatrix.symm Y) =
      finiteCorner A m _ + finiteCorner A m _
    simp [finiteCorner, Compacts.Spec.finiteCorner, block_add, Finset.sum_add_distrib]
  map_smul' z X := by
    apply Subtype.ext
    change finiteCorner A m (z • CStarMatrix.ofMatrix.symm X) = z • finiteCorner A m _
    simp [finiteCorner, Compacts.Spec.finiteCorner, block_smul, Finset.smul_sum]
  map_mul' X Y := Subtype.ext (finiteCorner_mul A (CStarMatrix.ofMatrix.symm X)
    (CStarMatrix.ofMatrix.symm Y))
  map_star' X := by
    apply Subtype.ext
    change finiteCorner A m (star (CStarMatrix.ofMatrix.symm X)) = star (finiteCorner A m _)
    simp [finiteCorner, Compacts.Spec.finiteCorner, Matrix.star_apply, star_sum, block_star]
    exact Finset.sum_comm

lemma recover {m : ℕ} (X : Matrix (Fin m) (Fin m) A) (i j : Fin m) (x : H A) :
    finiteCorner A m X (lp.single 2 j.val x) i.val = representation A (X i j) x := by
  simp only [finiteCorner, Compacts.Spec.finiteCorner, sum_apply, lp.coeFn_sum,
    Finset.sum_apply, block_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne (mt Fin.ext hk)]
    · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne (mt Fin.ext (Ne.symm hk))]
  · simp

lemma embed_inj (m : ℕ) : Function.Injective (embed A m) := by
  intro X Y h
  have he : finiteCorner A m (CStarMatrix.ofMatrix.symm X) =
      finiteCorner A m (CStarMatrix.ofMatrix.symm Y) := congrArg Subtype.val h
  apply CStarMatrix.ext
  intro i j
  apply (faithful A).injective
  apply ContinuousLinearMap.ext
  intro x
  exact (recover A (CStarMatrix.ofMatrix.symm X) i j x).symm.trans
    (by rw [he, recover]; rfl)

theorem nesting : Spec.Nesting.{u} := by
  intro A _
  letI := CStarAlgebra.spectralOrder A
  letI := CStarAlgebra.spectralOrderedRing A
  refine ⟨embed A, fun m => NonUnitalStarAlgHom.isometry _ (embed_inj A m), fun _ _ => rfl, ?_⟩
  rintro m k h _ ⟨X,rfl⟩
  obtain ⟨Y,hy⟩ := nested A h (Set.mem_range_self (f := finiteCorner A m)
    (CStarMatrix.ofMatrix.symm X))
  exact ⟨CStarMatrix.ofMatrix Y, Subtype.ext hy⟩

abbrev Ops := Star.Spec.Operator (tensorSpace A)

def coord (i : ℕ) : Ops A :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => H A) 2 i).comp
    (lp.evalCLM ℂ (fun _ : ℕ => H A) 2 i)

lemma coord_apply (i : ℕ) (x : tensorSpace A) :
    coord A i x = lp.single 2 i (x i) := rfl

lemma coord_star (i : ℕ) : star (coord A i) = coord A i := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  rw [coord_apply, coord_apply, lp.inner_single_left, lp.inner_single_right]

lemma trunc_sum (m : ℕ) : trunc A m = ∑ i : Fin m, coord A i := rfl

lemma trunc_single {m : ℕ} (i : Fin m) (x : H A) :
    trunc A m (lp.single 2 i.val x) = lp.single 2 i.val x := by
  rw [trunc_sum, sum_apply, Finset.sum_eq_single i]
  · simp [coord_apply]
  · intro j _ h
    simp [coord_apply, Pi.single_eq_of_ne (mt Fin.ext h)]
  · simp

lemma trunc_star (m : ℕ) : star (trunc A m) = trunc A m := by
  simp [trunc_sum, star_sum, coord_star]

lemma trunc_coord {m : ℕ} (i : Fin m) : trunc A m * coord A i = coord A i := by
  apply ContinuousLinearMap.ext
  intro x
  exact trunc_single A i (x i.val)

lemma trunc_idem (m : ℕ) : trunc A m * trunc A m = trunc A m := by
  conv_lhs => rhs; rw [trunc_sum]
  rw [Finset.mul_sum]
  simp_rw [trunc_coord]
  rfl

lemma trunc_fix {m : ℕ} (X : Ops A) (h : X ∈ Set.range (finiteCorner A m)) :
    trunc A m * X * trunc A m = X := by
  obtain ⟨x,rfl⟩ := h
  have left (y : Matrix (Fin m) (Fin m) A) :
      trunc A m * finiteCorner A m y = finiteCorner A m y := by
    unfold finiteCorner Compacts.Spec.finiteCorner
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    apply ContinuousLinearMap.ext
    intro z
    rw [ContinuousLinearMap.mul_apply, block_apply, trunc_single]
  rw [left]
  apply star_injective
  rw [star_mul, trunc_star]
  have hs : star (finiteCorner A m x) = finiteCorner A m (star x) := by
    simp [finiteCorner, Compacts.Spec.finiteCorner, star_sum, block_star, Matrix.star_apply]
    exact Finset.sum_comm
  rw [hs, left]

lemma finite_range_closed (m : ℕ) : IsClosed (Set.range (finiteCorner A m)) := by
  letI := CStarAlgebra.spectralOrder A
  letI := CStarAlgebra.spectralOrderedRing A
  have hi : Isometry (fun X : Mat m A => (embed A m X).val) :=
    isometry_subtype_coe.comp (NonUnitalStarAlgHom.isometry _ (embed_inj A m))
  exact hi.isClosedEmbedding.isClosed_range

lemma trunc_mem (m : ℕ) (X : B A) :
    trunc A m * X.val * trunc A m ∈ Set.range (finiteCorner A m) := by
  have hx := X.property
  change X.val ∈ (stableAlgebra A : Set (Ops A)) at hx
  rw [stable_eq] at hx
  refine closure_minimal (s := Compacts.Spec.finiteCorners A)
    (t := (fun Y : Ops A => trunc A m * Y * trunc A m) ⁻¹' Set.range (finiteCorner A m))
    ?_ ((finite_range_closed A m).preimage (by fun_prop)) hx
  intro Y hy
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hy
  obtain ⟨x,rfl⟩ := nested A (le_max_left k m) hk
  let e : Fin m → Fin (max k m) := Fin.castLE (le_max_right k m)
  refine ⟨fun i j => x (e i) (e j), ?_⟩
  dsimp only
  rw [trunc_sum, Finset.sum_mul, Finset.sum_mul]
  unfold finiteCorner Compacts.Spec.finiteCorner
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  apply ContinuousLinearMap.ext
  intro z
  exact congrArg (lp.single 2 i.val) (recover A x (e i) (e j) (z j.val)).symm

def entryCut (m : ℕ) : B A →ₗ[ℂ] B A where
  toFun X := ⟨trunc A m * X.val * trunc A m,
    NonUnitalStarSubalgebra.le_topologicalClosure _
      (NonUnitalStarAlgebra.subset_adjoin ℂ (Compacts.Spec.finiteCorners A)
        (Set.mem_iUnion.mpr ⟨m, trunc_mem A m X⟩))⟩
  map_add' X Y := by
    apply Subtype.ext
    change trunc A m * (X.val + Y.val) * trunc A m = _ + _
    rw [mul_add, add_mul]
  map_smul' z X := by
    apply Subtype.ext
    change trunc A m * (z • X.val) * trunc A m = z • _
    rw [mul_smul_comm, smul_mul_assoc]

section
variable {D : Type*} [CStarAlgebra D] (n : ℕ)
def diag (p : D) : Mat n D :=
  CStarMatrix.ofMatrix fun i j => if i = j then p else 0

lemma diag_apply (p : D) (i j : Fin n) : diag n p i j = if i = j then p else 0 := rfl

lemma diag_mul (p : D) (X : Mat n D) (i j : Fin n) :
    (diag n p * X) i j = p * X i j := by
  simp [CStarMatrix.mul_apply, diag_apply, ite_mul]

lemma mul_diag (p : D) (X : Mat n D) (i j : Fin n) :
    (X * diag n p) i j = X i j * p := by
  simp [CStarMatrix.mul_apply, diag_apply, mul_ite]

lemma diag_bound [PartialOrder D] [StarOrderedRing D] (p : D)
    (hs : star p = p) (hi : p * p = p) : ‖diag n p‖ ≤ 1 := by
  have h : star (diag n p) = diag n p := by
    apply CStarMatrix.ext
    intro i j
    simp [CStarMatrix.star_apply, diag_apply, apply_ite star, hs, eq_comm]
  have h' : diag n p * diag n p = diag n p := by
    apply CStarMatrix.ext
    intro i j
    rw [diag_mul]
    simp [diag_apply, mul_ite, hi]
  have he := CStarRing.norm_star_mul_self (x := diag n p)
  rw [h,h'] at he
  nlinarith [norm_nonneg (diag n p)]
end

def inc (n : ℕ) : Mat n (B A) →⋆ₙₐ[ℂ] Mat n (Ops A) :=
  CStarMatrix.mapₙₐ (NonUnitalStarSubalgebraClass.subtype (stableAlgebra A))

section
variable [PartialOrder (B A)] [StarOrderedRing (B A)]
lemma cut_bound (n m : ℕ) (X : Mat n (B A)) :
    ‖CStarMatrix.mapₗ (entryCut A m) X‖ ≤ 1 * ‖X‖ := by
  letI := CStarAlgebra.spectralOrder (Ops A)
  letI := CStarAlgebra.spectralOrderedRing (Ops A)
  have hi : Function.Injective (inc A n) := by
    intro Y Z he
    exact CStarMatrix.ext fun i j => Subtype.ext (congrArg (fun M : Mat n (Ops A) => M i j) he)
  have hn := NonUnitalStarAlgHom.norm_map (inc A n) hi
  let P := diag n (trunc A m)
  have hp : ‖P‖ ≤ 1 := diag_bound n _ (trunc_star A m) (trunc_idem A m)
  have he : inc A n (CStarMatrix.mapₗ (entryCut A m) X) = P * inc A n X * P := by
    apply CStarMatrix.ext
    intro i j
    unfold P
    rw [mul_diag, diag_mul]
    rfl
  rw [← hn, he, ← hn X]
  calc
    _ ≤ ‖P * inc A n X‖ * ‖P‖ := norm_mul_le _ _
    _ ≤ ‖P * inc A n X‖ := mul_le_of_le_one_right (norm_nonneg _) hp
    _ ≤ ‖P‖ * ‖inc A n X‖ := norm_mul_le _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)

end

lemma contract_uniform {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (c : ℕ → D →L[ℂ] D) (hc : ∀ m, ‖c m‖ ≤ 1)
    (ht : ∀ x, Tendsto (fun m => c m x) atTop (𝓝 x)) (S : Set D) (hs : IsCompact S) :
    TendstoUniformlyOn (fun m x => c m x) id atTop S := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hs).mp
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x _
  have hp : 0 < ε / 3 := by positivity
  refine ⟨Metric.ball x (ε / 3), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hp), ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (ht x) _ hp] with m hm
  intro y hy
  have hxy := Metric.mem_ball.mp hy
  have he : dist (c m y) (c m x) ≤ dist y x := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact ((c m).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hc m))
  change dist y (c m y) < ε
  rw [dist_comm]
  linarith [dist_triangle (c m y) (c m x) x, dist_triangle (c m y) x y, dist_comm x y]

lemma entry_tendsto (X : B A) : Tendsto (fun m => entryCut A m X) atTop (𝓝 X) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hx := X.property
  change X.val ∈ (stableAlgebra A : Set (Ops A)) at hx
  rw [stable_eq] at hx
  obtain ⟨Y,hy,hd⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (by positivity)
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hy
  filter_upwards [eventually_ge_atTop k] with m hm
  change dist (trunc A m * X.val * trunc A m) X.val < ε
  have he := trunc_fix A Y (nested A hm hk)
  have hp : ‖trunc A m‖ ≤ 1 := by
    have hh := CStarRing.norm_star_mul_self (x := trunc A m)
    rw [trunc_star, trunc_idem] at hh
    nlinarith [norm_nonneg (trunc A m)]
  have h : dist (trunc A m * X.val * trunc A m) Y ≤ dist X.val Y := by
    rw [dist_eq_norm, dist_eq_norm]
    conv_lhs => arg 1; rhs; rw [← he]
    rw [← sub_mul, ← mul_sub]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hp)))
  linarith [dist_triangle (trunc A m * X.val * trunc A m) Y X.val, dist_comm Y X.val]

lemma matrix_contract {D : Type*} [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (n : ℕ) (T : ℕ → D →ₗ[ℂ] D)
    (hb : ∀ m (X : Mat n D), ‖CStarMatrix.mapₗ (T m) X‖ ≤ 1 * ‖X‖)
    (ht : ∀ x, Tendsto (fun m => T m x) atTop (𝓝 x)) :
    ∃ c : ℕ → Mat n D →L[ℂ] Mat n D, (∀ m, ‖c m‖ ≤ 1) ∧
      (∀ m X i j, c m X i j = T m (X i j)) ∧
      ∀ S, IsCompact S → TendstoUniformlyOn (fun m X => c m X) id atTop S := by
  let c : ℕ → Mat n D →L[ℂ] Mat n D := fun m =>
    (CStarMatrix.mapₗ (m := Fin n) (n := Fin n) (T m)).mkContinuous 1 (hb m)
  have hc : ∀ m, ‖c m‖ ≤ 1 := fun m => LinearMap.mkContinuous_norm_le _ zero_le_one (hb m)
  refine ⟨c, hc, fun _ _ _ _ => rfl, contract_uniform _ hc ?_⟩
  intro X
  change Tendsto (fun m i j => T m (X i j)) atTop (𝓝 (fun i j => X i j))
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ht (X i j)

theorem compression : Spec.Compression.{u} := by
  intro A _ n
  letI := CStarAlgebra.spectralOrder (B A)
  letI := CStarAlgebra.spectralOrderedRing (B A)
  obtain ⟨c,hb,he,ht⟩ := matrix_contract n (entryCut A) (cut_bound A n) (entry_tendsto A)
  refine ⟨c,hb,?_,?_,ht⟩
  · intro m X i j
    rw [he]
    exact ⟨rfl, trunc_mem A m (X i j)⟩
  · intro m X h
    apply CStarMatrix.ext
    intro i j
    rw [he]
    exact Subtype.ext (trunc_fix A _ (h i j))

section
variable {D F : Type*} [CStarAlgebra D] [CStarAlgebra F]

lemma respects_of_injective (g : D →⋆ₐ[ℂ] F) (hg : Function.Injective g) :
    Spec.respects g := by
  have hi := NonUnitalStarAlgHom.isometry g hg
  refine ⟨hi, fun x => ⟨fun hx => ?_, fun h => h.map g⟩, ?_⟩
  · let e := StarAlgEquiv.ofInjective g hg
    have hs : spectrum ℂ (e x) = spectrum ℂ (g x) :=
      C02.Permanence.spectral_permanence F g.range hi.isClosedEmbedding.isClosed_range (e x)
    have hu : IsUnit (e x) := (spectrum.zero_notMem_iff (R := ℂ)).mp
      (hs.symm ▸ (spectrum.zero_notMem_iff (R := ℂ)).mpr hx)
    simpa using hu.map e.symm
  · intro x hx f hf
    have hn : IsStarNormal (g x) := by
      constructor
      rw [← map_star]
      exact hx.star_comm_self.map g
    exact g.map_cfc f x hf hi.continuous hx hn

end
section
variable {D F : Type*} [Ring D] [StarRing D] [Algebra ℂ D] [Ring F] [StarRing F] [Algebra ℂ F]
def unital (g : D →⋆ₙₐ[ℂ] F) (h : g 1 = 1) : D →⋆ₐ[ℂ] F where
  toFun := g
  map_zero' := map_zero g
  map_one' := h
  map_mul' := map_mul g
  map_add' := map_add g
  map_star' := map_star g
  commutes' z := by rw [Algebra.algebraMap_eq_smul_one, map_smul, h, Algebra.algebraMap_eq_smul_one]

def onMat (n : ℕ) (g : D →⋆ₐ[ℂ] F) : Mat n D →⋆ₐ[ℂ] Mat n F :=
  unital (D := Mat n D) (F := Mat n F) (CStarMatrix.mapₙₐ g.toNonUnitalStarAlgHom) (by
    apply CStarMatrix.ext
    intro i j
    change g ((1 : Mat n D) i j) = _
    simp [CStarMatrix.one_apply, apply_ite g])

def flatten (n m : ℕ) : Mat n (Mat m D) →⋆ₐ[ℂ] Mat (n*m) D :=
  unital (D := Mat n (Mat m D)) (F := Mat (n*m) D) {
    toFun := MatrixNorm.Spec.flat
    map_add' := by intros; apply CStarMatrix.ext; intros; rfl
    map_smul' := by intros; apply CStarMatrix.ext; intros; rfl
    map_zero' := by apply CStarMatrix.ext; intros; rfl
    map_star' := by intros; apply CStarMatrix.ext; intros; rfl
    map_mul' := by
      intro X Y
      apply CStarMatrix.ext
      intro i j
      let a := finProdFinEquiv.symm i
      let b := finProdFinEquiv.symm j
      change (X * Y) a.1 b.1 a.2 b.2 = _
      rw [CStarMatrix.mul_apply, CStarMatrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv,
        Fintype.sum_prod_type]
      let ev : Mat m D →+ D := {
        toFun := fun Z => Z a.2 b.2
        map_zero' := rfl
        map_add' := by intros; rfl }
      change ev (∑ k, X a.1 k * Y k b.1) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (X a.1 k * Y k b.1) a.2 b.2 = _
      rw [CStarMatrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [MatrixNorm.Spec.flat, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
        Equiv.symm_apply_apply]
      rfl
  } (by
    apply CStarMatrix.ext
    intro i j
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨c,d⟩,rfl⟩ := finProdFinEquiv.surjective j
    change MatrixNorm.Spec.flat (1 : Mat n (Mat m D)) _ _ = _
    simp only [MatrixNorm.Spec.flat, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
      Equiv.symm_apply_apply, CStarMatrix.one_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    split_ifs <;> simp_all [CStarMatrix.one_apply, CStarMatrix.zero_apply])
end

section
variable [PartialOrder A] [StarOrderedRing A]
def sourceMap (n m : ℕ) : Mat n (U (Mat m A)) →⋆ₐ[ℂ] Mat n (U (B A)) :=
  onMat n (Unitization.starMap (embed A m))

def targetMap (n m : ℕ) : Mat n (U (Mat m A)) →⋆ₐ[ℂ] Mat (n*m) (U A) :=
  (flatten n m).comp (onMat n (Unitization.starLift
    (CStarMatrix.mapₙₐ (Star.Spec.inclusion A))))

lemma source_inj (n m : ℕ) : Function.Injective (sourceMap A n m) := by
  intro X Y h
  exact CStarMatrix.ext fun i j => Unitization.starMap_injective (embed_inj A m)
    (congrArg (fun Z : Mat n (U (B A)) => Z i j) h)

lemma src_fst {n m : ℕ} (X : Mat n (U (Mat m A))) (i j : Fin n) :
    (sourceMap A n m X i j).fst = (X i j).fst := by
  change (Unitization.starMap (embed A m) (X i j)).fst = _
  simp; rfl

lemma src_snd {n m : ℕ} (X : Mat n (U (Mat m A))) (i j : Fin n) :
    (sourceMap A n m X i j).snd = embed A m (X i j).snd := by
  change (Unitization.starMap (embed A m) (X i j)).snd = _
  simp; rfl

lemma tgt_apply {n m : ℕ} (X : Mat n (U (Mat m A))) (i j : Fin n) (a b : Fin m) :
    targetMap A n m X (finProdFinEquiv (i,a)) (finProdFinEquiv (j,b)) =
      (Unitization.inl (if a = b then (X i j).fst else 0) : U A) +
      (Unitization.inr ((X i j).snd a b) : U A) := by
  let g : Mat m A →⋆ₙₐ[ℂ] Mat m (U A) := CStarMatrix.mapₙₐ (Star.Spec.inclusion A)
  change Unitization.starLift g
    (X (finProdFinEquiv.symm (finProdFinEquiv (i,a))).1
      (finProdFinEquiv.symm (finProdFinEquiv (j,b))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (i,a))).2
    (finProdFinEquiv.symm (finProdFinEquiv (j,b))).2 = _
  simp only [Equiv.symm_apply_apply]
  change (algebraMap ℂ (Mat m (U A)) (X i j).fst + g (X i j).snd) a b = _
  rw [CStarMatrix.add_apply, CStarMatrix.algebraMap_apply]
  split <;> rfl

lemma tgt_fst {n m : ℕ} (X : Mat n (U (Mat m A))) (i j : Fin n) (a b : Fin m) :
    (targetMap A n m X (finProdFinEquiv (i,a)) (finProdFinEquiv (j,b))).fst =
      if a = b then (X i j).fst else 0 := by
  rw [tgt_apply, Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero]

lemma tgt_snd {n m : ℕ} (X : Mat n (U (Mat m A))) (i j : Fin n) (a b : Fin m) :
    (targetMap A n m X (finProdFinEquiv (i,a)) (finProdFinEquiv (j,b))).snd =
      (X i j).snd a b := by
  rw [tgt_apply, Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr, zero_add]

lemma tgt_inj (n m : ℕ) (hm : 0 < m) : Function.Injective (targetMap A n m) := by
  intro X Y h
  apply CStarMatrix.ext
  intro i j
  apply Unitization.ext
  · let a : Fin m := ⟨0,hm⟩
    simpa using (tgt_fst A X i j a a).symm.trans (by rw [h, tgt_fst, if_pos rfl])
  · apply CStarMatrix.ext
    intro a b
    rw [← tgt_snd, h, tgt_snd]

lemma src_range (n m : ℕ) (Y : Mat n (U (B A))) :
    Y ∈ (sourceMap A n m).range ↔
      ∀ i j, (Y i j).snd.val ∈ Set.range (finiteCorner A m) := by
  change Y ∈ Set.range (sourceMap A n m) ↔ _
  constructor
  · rintro ⟨X,rfl⟩ i j
    rw [src_snd]
    exact ⟨CStarMatrix.ofMatrix.symm (X i j).snd, rfl⟩
  · intro h
    choose x hx using h
    let X : Mat n (U (Mat m A)) := CStarMatrix.ofMatrix fun i j =>
      ⟨(Y i j).fst, CStarMatrix.ofMatrix (x i j)⟩
    refine ⟨X, CStarMatrix.ext fun i j => Unitization.ext ?_ ?_⟩
    · exact src_fst A X i j
    · rw [src_snd]
      exact Subtype.ext (hx i j)

lemma tgt_range (n m : ℕ) (Y : Mat (n*m) (U A)) :
    Y ∈ Set.range (targetMap A n m) ↔ ∃ P : Mat n ℂ, ∀ i j (a b : Fin m),
      (Y (finProdFinEquiv (i,a)) (finProdFinEquiv (j,b))).fst =
        if a = b then P i j else 0 := by
  constructor
  · rintro ⟨X,rfl⟩
    exact ⟨CStarMatrix.ofMatrix fun i j => (X i j).fst, tgt_fst A X⟩
  · rintro ⟨P,hP⟩
    let X : Mat n (U (Mat m A)) := CStarMatrix.ofMatrix fun i j =>
      ⟨P i j, CStarMatrix.ofMatrix fun a b =>
        (Y (finProdFinEquiv (i,a)) (finProdFinEquiv (j,b))).snd⟩
    refine ⟨X, CStarMatrix.ext ?_⟩
    intro k l
    obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective k
    obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective l
    exact Unitization.ext ((tgt_fst A X i j a b).trans (hP i j a b).symm) (tgt_snd A X i j a b)
end

lemma range_comparison {D F G : Type*} [CStarAlgebra D] [CStarAlgebra F] [CStarAlgebra G]
    (s : D →⋆ₐ[ℂ] F) (t : D →⋆ₐ[ℂ] G) (hs : Function.Injective s)
    (ht : Function.Injective t) :
    ∃ h : IsClosed (s.range : Set F),
      letI := h
      ∃ φ : s.range →⋆ₐ[ℂ] G, Spec.respects (D := ↥s.range) (F := F) s.range.subtype ∧
        Spec.respects (D := ↥s.range) (F := G) φ ∧
        (∀ X : s.range, ∃ x, X.val = s x ∧ φ X = t x) ∧ Set.range φ = Set.range t := by
  have h : IsClosed (s.range : Set F) := (NonUnitalStarAlgHom.isometry s hs).isClosedEmbedding.isClosed_range
  letI := h
  let e := (StarAlgEquiv.ofInjective s hs).symm
  refine ⟨h, t.comp e.toStarAlgHom, respects_of_injective _ Subtype.val_injective,
    respects_of_injective _ (ht.comp e.injective), fun X => ⟨e X, ?_, rfl⟩, ?_⟩
  · exact congrArg Subtype.val ((StarAlgEquiv.ofInjective s hs).apply_symm_apply X).symm
  · exact e.surjective.range_comp t

theorem comparison : Spec.Comparison.{u} := by
  intro A _ n m hm
  letI := CStarAlgebra.spectralOrder A
  letI := CStarAlgebra.spectralOrderedRing A
  letI := CStarAlgebra.spectralOrder (U (Mat m A))
  letI := CStarAlgebra.spectralOrderedRing (U (Mat m A))
  letI := CStarAlgebra.spectralOrder (U A)
  letI := CStarAlgebra.spectralOrderedRing (U A)
  letI := CStarAlgebra.spectralOrder (U (B A))
  letI := CStarAlgebra.spectralOrderedRing (U (B A))
  obtain ⟨hc,φ,hs,ht,hx,hr⟩ := range_comparison (sourceMap A n m) (targetMap A n m)
    (source_inj A n m) (tgt_inj A n m hm)
  refine ⟨_,hc,src_range A n m,φ,hs,ht,?_,?_⟩
  · intro X i j x h a b
    obtain ⟨Y,hy,hφ⟩ := hx X
    rw [hy, src_snd] at h
    have he : (Y i j).snd = CStarMatrix.ofMatrix x := embed_inj A m (Subtype.ext h)
    rw [hφ, tgt_apply, hy, src_fst, he]
    rfl
  · intro Y
    rw [hr]
    exact tgt_range A n m Y

abbrev SeqOp := Star.Spec.Operator SequenceSpace
def unitOp (i j : ℕ) : SeqOp :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 i).comp
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j)

lemma unit_apply (i j : ℕ) (x : SequenceSpace) : unitOp i j x = lp.single 2 i (x j) := rfl

lemma unit_mul (i j k l : ℕ) :
    unitOp i j * unitOp k l = if j = k then unitOp i l else 0 := by
  apply ContinuousLinearMap.ext
  intro x
  by_cases h : j = k
  · subst k
    simp [mul_apply_eq_comp, unit_apply]
  · simp [mul_apply_eq_comp, unit_apply, h, Pi.single_eq_of_ne h]

lemma unit_star (i j : ℕ) : star (unitOp i j) = unitOp j i := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  rw [unit_apply, unit_apply]
  rw [lp.inner_single_left, lp.inner_single_right]

def scalarMat (m : ℕ) : Mat m ℂ →⋆ₙₐ[ℂ] SeqOp where
  toFun X := ∑ i, ∑ j, X i j • unitOp i.val j.val
  map_zero' := by simp [CStarMatrix.zero_apply, zero_smul]
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum, smul_smul]
  map_star' X := by
    simp [star_sum, star_smul, unit_star, CStarMatrix.star_apply]
    exact Finset.sum_comm
  map_mul' X Y := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [CStarMatrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, unit_mul, Fin.val_inj,
      smul_ite, smul_smul, mul_comm]

lemma scalar_apply (m : ℕ) (X : Mat m ℂ) :
    scalarMat m X = ∑ i, ∑ j, X i j • unitOp i.val j.val := rfl

lemma scalar_recover (m : ℕ) (X : Mat m ℂ) (i j : Fin m) :
    scalarMat m X (lp.single 2 j.val 1) i.val = X i j := by
  rw [scalar_apply]
  simp only [sum_apply, ContinuousLinearMap.smul_apply, lp.coeFn_sum, Finset.sum_apply,
    lp.coeFn_smul, Pi.smul_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [unit_apply]
    · intro k _ hk
      simp [unit_apply, Pi.single_eq_of_ne (mt Fin.ext hk)]
    · simp
  · intro k _ hk
    simp [unit_apply, Pi.single_eq_of_ne (mt Fin.ext (Ne.symm hk))]
  · simp

lemma scalar_inj (m : ℕ) : Function.Injective (scalarMat m) := by
  intro X Y h
  apply CStarMatrix.ext
  intro i j
  rw [← scalar_recover m X, h, scalar_recover]

lemma scalar_compact (m : ℕ) (X : Mat m ℂ) : IsCompactOperator (scalarMat m X) := by
  rw [scalar_apply]
  change _ ∈ compactOperator (RingHom.id ℂ) SequenceSpace SequenceSpace
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  exact (isCompactOperator_of_locallyCompactSpace_dom
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j.val)).clm_comp
      (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 i.val)

def scalarK (m : ℕ) : Mat m ℂ →⋆ₙₐ[ℂ] K :=
  (scalarMat m).codRestrict _ fun X => (compact_iff _).mpr (scalar_compact m X)

lemma scalarK_inj (m : ℕ) : Function.Injective (scalarK m) :=
  fun _ _ h => scalar_inj m (congrArg Subtype.val h)

lemma scalar_pad (m : ℕ) (X : Mat m ℂ) :
    scalarK (m+1) (CStarMatrix.ofMatrix (pad ℂ (CStarMatrix.ofMatrix.symm X))) =
      scalarK m X := by
  apply Subtype.ext
  change scalarMat (m+1) _ = scalarMat m _
  simp [scalar_apply, zero_smul, Fin.sum_univ_castSucc, pad, CStarMatrix.ofMatrix_apply,
    CStarMatrix.ofMatrix_symm_apply]

/-- The closure of the union of paired finite corners is a graph. Equal norms
make its coordinate projections isometries, and density makes them onto. -/
lemma paired_closures {D F : Type*} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra F]
    (s : ∀ m, Mat m ℂ →⋆ₙₐ[ℂ] D) (t : ∀ m, Mat m ℂ →⋆ₙₐ[ℂ] F)
    (hs : ∀ m, Function.Injective (s m)) (ht : ∀ m, Function.Injective (t m))
    (hn : ∀ m X, ∃ Y, s (m+1) Y = s m X ∧ t (m+1) Y = t m X)
    (ds : Dense (⋃ m, Set.range (s m))) (dt : Dense (⋃ m, Set.range (t m))) :
    ∃ g : D →⋆ₙₐ[ℂ] F, Isometry g ∧ Function.Surjective g ∧ ∀ m X, g (s m X) = t m X := by
  let P := fun m => ((s m).prod (t m)).range
  have hm : Monotone P := by
    apply monotone_nat_of_le_succ
    rintro m _ ⟨X,rfl⟩
    obtain ⟨Y,hy,hz⟩ := hn m X
    exact ⟨Y, Prod.ext hy hz⟩
  let G := (⨆ m, P m).topologicalClosure
  haveI : IsClosed (G : Set (D × F)) := NonUnitalStarSubalgebra.isClosed_topologicalClosure _
  have mem (m : ℕ) (X : Mat m ℂ) : (s m X, t m X) ∈ G :=
    NonUnitalStarSubalgebra.le_topologicalClosure _ ((le_iSup P m) (show (s m X,t m X) ∈ P m from ⟨X,rfl⟩))
  have eq (x : G) : ‖x.val.1‖ = ‖x.val.2‖ := by
    have h : x.val ∈ closure (↑(iSup P) : Set (D × F)) :=
      x.property
    rw [NonUnitalStarSubalgebra.coe_iSup_of_directed hm.directed_le] at h
    refine closure_minimal (t := {y : D × F | ‖y.1‖ = ‖y.2‖}) ?_
      (isClosed_eq continuous_fst.norm continuous_snd.norm) h
    intro y hy
    obtain ⟨m,X,rfl⟩ := Set.mem_iUnion.mp hy
    letI := CStarAlgebra.spectralOrder ℂ
    letI := CStarAlgebra.spectralOrderedRing ℂ
    exact (NonUnitalStarAlgHom.norm_map (s m) (hs m) X).trans
      (NonUnitalStarAlgHom.norm_map (t m) (ht m) X).symm
  let p := (NonUnitalStarAlgHom.fst ℂ D F).comp (NonUnitalStarSubalgebraClass.subtype G)
  let q := (NonUnitalStarAlgHom.snd ℂ D F).comp (NonUnitalStarSubalgebraClass.subtype G)
  have hp : Isometry p := by
    apply AddMonoidHomClass.isometry_of_norm
    intro x
    change ‖x.val.1‖ = max ‖x.val.1‖ ‖x.val.2‖
    rw [eq, max_self]
  have hq : Isometry q := by
    apply AddMonoidHomClass.isometry_of_norm
    intro x
    change ‖x.val.2‖ = max ‖x.val.1‖ ‖x.val.2‖
    rw [eq, max_self]
  have sp : Function.Surjective p := by
    intro y
    refine closure_minimal (t := Set.range p) ?_ hp.isClosedEmbedding.isClosed_range (ds y)
    intro x hx
    obtain ⟨m,X,rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨_,mem m X⟩, rfl⟩
  have sq : Function.Surjective q := by
    intro y
    refine closure_minimal (t := Set.range q) ?_ hq.isClosedEmbedding.isClosed_range (dt y)
    intro x hx
    obtain ⟨m,X,rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨_,mem m X⟩, rfl⟩
  let e := StarAlgEquiv.ofBijective (R := ℂ) p ⟨hp.injective,sp⟩
  let g := q.comp e.symm.toNonUnitalStarAlgHom
  refine ⟨g, NonUnitalStarAlgHom.isometry g (hq.injective.comp e.symm.injective),
    sq.comp e.symm.surjective, ?_⟩
  intro m X
  exact congrArg q (e.symm_apply_apply (⟨_,mem m X⟩ : G))

def proj (m : ℕ) : SeqOp := scalarMat m 1

lemma proj_sum (m : ℕ) : proj m = ∑ i : Fin m, unitOp i.val i.val := by
  simp [proj, scalar_apply, CStarMatrix.one_apply, ite_smul]

lemma proj_star (m : ℕ) : star (proj m) = proj m := by
  rw [proj, ← map_star, star_one]

lemma proj_bound (m : ℕ) : ‖proj m‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := proj m)
  rw [proj_star, proj, ← map_mul, one_mul] at h
  unfold proj
  nlinarith [norm_nonneg (scalarMat m 1)]

lemma proj_tendsto (x : SequenceSpace) : Tendsto (fun m => proj m x) atTop (𝓝 x) := by
  have he (m : ℕ) : proj m x = ∑ i ∈ Finset.range m, lp.single 2 i (x i) := by
    rw [proj_sum, sum_apply, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => unit_apply i.val i.val x
  simp_rw [he]
  exact (lp.hasSum_single ENNReal.ofNat_ne_top x).comp tendsto_finset_range

/-- Strong convergence becomes norm convergence after composition on the
right with a compact operator. The adjoint gives the other side. -/
lemma left_approx (T : K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ‖proj m * T.val - T.val‖ ≤ ε := by
  let S := closure (T.val '' Metric.closedBall (0 : SequenceSpace) 1)
  have hc : IsCompact S := ((compact_iff _).mp T.property).isCompact_closure_image_closedBall 1
  have hu := contract_uniform proj proj_bound proj_tendsto S hc
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with m hm
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hε.le
  intro x hx
  have h : T.val x ∈ S := subset_closure ⟨x, by simp [Metric.mem_closedBall, hx], rfl⟩
  have hl := hm _ h
  rw [dist_comm, dist_eq_norm] at hl
  exact hl.le

lemma unit_sandwich (T : SeqOp) (i j : ℕ) :
    unitOp i i * T * unitOp j j = (T (lp.single 2 j 1) i) • unitOp i j := by
  apply ContinuousLinearMap.ext
  intro x
  have he : (lp.single 2 j (x j) : SequenceSpace) = x j • lp.single 2 j (1 : ℂ) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  simp only [mul_apply_eq_comp, unit_apply, ContinuousLinearMap.smul_apply]
  rw [he, map_smul, lp.coeFn_smul, Pi.smul_apply, ← lp.single_smul, smul_eq_mul,
    smul_eq_mul, mul_comm]

lemma proj_range (T : K) (m : ℕ) :
    ∃ Y ∈ Set.range (scalarK m), Y.val = proj m * T.val * proj m := by
  let X : Mat m ℂ := CStarMatrix.ofMatrix fun i j => T.val (lp.single 2 j.val 1) i.val
  refine ⟨scalarK m X, Set.mem_range_self X, ?_⟩
  change scalarMat m X = _
  rw [proj_sum, Finset.sum_mul, Finset.sum_mul, scalar_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (unit_sandwich _ _ _).symm

lemma scalar_dense : Dense (⋃ m, Set.range (scalarK m)) := by
  intro T
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨m,hl,hr⟩ := ((left_approx T hp).and (left_approx (star T) hp)).exists
  obtain ⟨Y,hy,hY⟩ := proj_range T m
  refine ⟨Y,Set.mem_iUnion.mpr ⟨m,hy⟩,?_⟩
  change dist T.val Y.val < ε
  rw [hY, dist_comm, dist_eq_norm]
  change ‖proj m * star T.val - star T.val‖ ≤ ε / 3 at hr
  rw [← norm_star, star_sub, star_mul, star_star, proj_star] at hr
  have hh := (norm_mul_le (proj m * T.val - T.val) (proj m)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (proj_bound m)).trans hl)
  rw [sub_mul] at hh
  exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (T.val * proj m) _)
    (by linarith)

lemma stable_dense : Dense (⋃ m, Set.range (embed ℂ m)) := by
  intro T
  have hx := T.property
  change T.val ∈ (stableAlgebra ℂ : Set (Ops ℂ)) at hx
  rw [stable_eq] at hx
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨Y,hy,hd⟩ := Metric.mem_closure_iff.mp hx ε hε
  obtain ⟨m,X,rfl⟩ := Set.mem_iUnion.mp hy
  exact ⟨embed ℂ m (CStarMatrix.ofMatrix X),Set.mem_iUnion.mpr ⟨m,Set.mem_range_self _⟩,hd⟩

theorem scalars : Spec.Scalars := by
  obtain ⟨g,hg,hs,he⟩ := paired_closures (embed ℂ) scalarK (embed_inj ℂ) scalarK_inj
    (fun m X => ⟨CStarMatrix.ofMatrix (pad ℂ (CStarMatrix.ofMatrix.symm X)),
      Subtype.ext (pad_eq ℂ _), scalar_pad m X⟩) stable_dense scalar_dense
  refine ⟨g,hg,hs,?_⟩
  intro z
  let X : Mat 1 ℂ := CStarMatrix.ofMatrix fun _ _ => z
  change (g (embed ℂ 1 X)).val = z • unitOp 0 0
  rw [he]
  change scalarMat 1 X = _
  simp [scalar_apply]
  rfl

/-- On elementary tensors a block acts as a matrix unit on the sequence
factor and by the given faithful representation on the coefficient factor. -/
lemma tensor_action :
    ∃ W : HilbertTensor.Tensor (HilbertTensor.Scalar ℕ) (H A) ≃ₗᵢ[ℂ] tensorSpace A,
      (∀ i x, W (HilbertTensor.simple (HilbertTensor.delta i) x) = lp.single 2 i x) ∧
      ∀ (i j k : ℕ) (a : A) (x : H A),
        block A i j a (W (HilbertTensor.simple (HilbertTensor.delta k) x)) =
          if k = j then W (HilbertTensor.simple (HilbertTensor.delta i)
            (representation A a x)) else 0 := by
  obtain ⟨W,hW⟩ := HilbertTensor.identification ℕ (H A)
  have dec : (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat :=
    Subsingleton.elim _ _
  rw [dec] at hW
  refine ⟨W,hW,?_⟩
  intro i j k a x
  rw [hW, hW, block_apply]
  by_cases h : k = j
  · subst k
    simp
  · simp [h, Pi.single_eq_of_ne (Ne.symm h)]

end IndexGeometry.AN10.FiniteCorners
