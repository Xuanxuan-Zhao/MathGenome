import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Curvature.FormData
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.RoughOperator

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Geo0702.FormData

open Specs.Geo0702.Curvature.FormData
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData

abbrev Form := @FormValue
def exteriorDerivative := @exteriorDerivativeValue
def formPairing := @formPairingValue
def insert := @insertValue
def covariantAt := @covariantAtValue
def codifferentialField := @codifferentialFieldValue
def codifferential := @codifferentialValue
def codifferentialZero := @codifferentialZeroValue
def hodgeLaplacian := @hodgeLaplacianValue
def dualConnection := @dualConnectionValue
def differential := @differentialValue
def ricciAction := @ricciActionValue
def scalarLaplacian := @scalarLaplacianValue
def hessian := @hessianValue
def roughOneForm := @roughOneFormValue

theorem hessian_covariant : HessianCovariant := by
  intro n a M _ S g L hL f X Y p
  have hdiff (q : M) (v : TangentSpace S q) :
      (differentialValue f).val q v = scalarDerivative S f.val q v := by
    have hu := (SmoothManifolds.mem_globalSmoothAlgebra_iff S f.val).mp f.property
    change SmoothManifolds.CovectorData.dFunction S f.val hu q v = _
    unfold scalarDerivative scalarGerm
    rw [dite_eq_left (hu q)]
    rfl
  have heval : (fun q => (differentialValue f).val q (Y.val q)) = (act S Y f).val := by
    funext q
    rw [hdiff, P202.Geometry.ConnectionForms.scalarDerivative_global]
  rw [P202.Geometry.ScalarCalculus.hessian_derivation_formula g L hL]
  have hdual := P202.Geometry.InducedConnections.dualConnection_rule
    (tangentBundle S) (cotangentDual S) L X (differentialValue f) Y p
  change ((dualConnectionValue L).cov X (differentialValue f)).val p (Y.val p) =
    scalarDerivative S (fun q => (differentialValue f).val q (Y.val q)) p (X.val p) -
      (differentialValue f).val p ((L.cov X Y).val p) at hdual
  rw [hdual, heval, hdiff, P202.Geometry.ConnectionForms.scalarDerivative_global,
    P202.Geometry.ConnectionForms.scalarDerivative_global]

theorem formPairing_orthonormal : FormPairingOrthonormal := by
  classical
  intro n a M _ S g p k b hb I J
  let sharp := (P202.ScalarData.musical g p).symm
  have hsharp (i : Fin n) : sharp (b.dualBasis i) = b i := by
    apply (P202.ScalarData.musical g p).injective
    rw [LinearEquiv.apply_symm_apply]
    apply b.ext
    intro j
    rw [P202.Geometry.ScalarCalculus.musical_apply, hb i j]
    simp [Finsupp.single_apply, eq_comm]
  let metric : LinearMap.BilinForm ℝ (Module.Dual ℝ (TangentSpace S p)) :=
    (pairing g p).compl₁₂ sharp.toLinearMap sharp.toLinearMap
  have hfamily : (metric ∘ ⇑b.dualBasis) = (b.dualBasis).coord := by
    funext i
    apply b.dualBasis.ext
    intro j
    change pairing g p (sharp (b.dualBasis i)) (sharp (b.dualBasis j)) = _
    rw [hsharp, hsharp, hb i j]
    simp [Module.Basis.coord_apply, Finsupp.single_apply]
  change metric.exteriorPower k (b.dualBasis.exteriorPower k I)
    (b.dualBasis.exteriorPower k J) = _
  unfold LinearMap.BilinForm.exteriorPower
  simp only [LinearMap.comp_apply, exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family, hfamily]
  change exteriorPower.ιMultiDual ℝ k b.dualBasis I
    (exteriorPower.ιMulti_family ℝ k b.dualBasis J) = _
  split_ifs with h
  · subst J
    exact exteriorPower.ιMultiDual_apply_diag ℝ k b.dualBasis I
  · exact exteriorPower.ιMultiDual_apply_nondiag ℝ k b.dualBasis I J h

open SmoothManifolds.MapData SmoothManifolds.ExteriorData
  SmoothManifolds.BundleOperationsData SmoothManifolds.FrameData
open P202.Geometry.ConnectionForms (local_frame_representative)
open Filter
open scoped Topology

universe u
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

@[simp] theorem evaluationEquiv_apply (p : M) (k : ℕ) (ω : Specs.Geo0702.Curvature.FormData.Fiber (S := S) p k) :
    evaluationEquiv p k ω = evaluate (TangentSpace S p) k ω := rfl

private theorem realization_independence {C D : CotangentBundle S} {k : ℕ}
    (A : FormBundle C k) (B : FormBundle D k) (ω : SmoothManifolds.ExteriorData.Field S k)
    (h : IsForm B ω) : IsForm A ω := by
  have hid : IsSmoothMap S S id :=
    SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) S.smoothStructure.val S.smoothStructure.property.1
  have hp := SmoothManifolds.FormPullbackResults.pullback_smooth S S C D id hid
    (fun _ => LinearMap.id) (SmoothManifolds.differential_id S) k A B ω h
  rwa [SmoothManifolds.FormPullbackResults.pullback_id S _
    (SmoothManifolds.differential_id S)] at hp

private theorem evaluation_smooth {C : CotangentBundle S} {k : ℕ} {B : FormBundle C k}
    {ω : SmoothManifolds.ExteriorData.Field S k} (hω : IsForm B ω)
    (Y : Fin k → P202.ConnectionData.Field S) :
    (fun p => evaluate (TangentSpace S p) k (ω p) (fun i => (Y i).val p)) ∈
      SmoothManifolds.globalSmoothAlgebra S := by
  let D := P202.VolumeData.cotangentBundle S
  let A : ∀ l, FormBundle D l := fun l =>
    Classical.choice (SmoothManifolds.ExteriorAlgebraResults.exists_formBundle D l)
  exact (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mpr
    (SmoothManifolds.CartanResults.fieldEvaluation_smooth D A k ω
      (fun i => originalField S (Y i)) (realization_independence (A k) B ω hω))

private theorem smooth_of_evaluation {C : CotangentBundle S} {k : ℕ} (B : FormBundle C k)
    (ω : SmoothManifolds.ExteriorData.Field S k)
    (h : ∀ Y : Fin k → P202.ConnectionData.Field S,
      (fun p => evaluate (TangentSpace S p) k (ω p) (fun i => (Y i).val p)) ∈
        SmoothManifolds.globalSmoothAlgebra S) : IsForm B ω := by
  classical
  apply (SmoothManifolds.ExteriorAlgebraResults.smooth_iff_coefficients C k B ω).2
  intro c hc I p
  let j : TangentIndex S := ⟨c, hc⟩
  let T := tangentBundle S
  let R := P202.MetricData.tangentRealization S
  have hbase : T.baseSet j = c.source := R.baseSet j
  let b := SmoothManifolds.ConstantRankBundles.trivializationFrame T j
  let pb : T.baseSet j := ⟨p.val, by rw [hbase]; exact p.property⟩
  obtain ⟨Y, hY⟩ := local_frame_representative T b pb
  let index := Set.powersetCard.ofFinEmbEquiv.symm I
  let f : M → ℝ :=
    fun q => evaluate (TangentSpace S q) k (ω q) (fun i => (Y (index i)).val q)
  have hs : VectorSmoothAt S.smoothStructure.val f p.val :=
    (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).1
      ((SmoothManifolds.mem_globalSmoothAlgebra_iff S f).1 (h (fun i => Y (index i))) p.val)
  apply (SmoothManifolds.ExteriorDerivativeResults.vectorSmoothAt_restrict
    S.smoothStructure.val c.source c.open_source f p hs).congr
  have hy : ∀ᶠ q : c.source in 𝓝 p,
      ∀ l, (Y l).val q.val =
        SmoothManifolds.SectionExtension.totalSection (b.section_ l) q.val :=
    have ht : Tendsto (Subtype.val : c.source → M) (𝓝 p) (𝓝 p.val) :=
      continuous_subtype_val.continuousAt
    ht.eventually (Filter.eventually_all.mpr hY)
  filter_upwards [hy] with q hq
  rw [SmoothManifolds.CartanResults.coefficients_eq_evaluate]
  unfold f
  apply congrArg (evaluate (TangentSpace S q.val) k (ω q.val))
  funext i
  have hq' : q.val ∈ T.baseSet j := by rw [hbase]; exact q.property
  rw [hq (index i), SmoothManifolds.SectionExtension.totalSection_of_mem _ q.val hq']
  change ((Pi.basisFun ℝ (Fin n)).map (T.fiberCoordinates j q.val hq').symm) (index i) =
    (C.tangent.fiberCoordinates.equiv c hc q.val q.property).symm (Pi.single (index i) 1)
  rw [Module.Basis.map_apply, Pi.basisFun_apply]
  have hcoords : T.fiberCoordinates j q.val hq' =
      (P202.MetricData.tangentStructure S).fiberCoordinates.equiv c hc q.val q.property := by
    apply LinearEquiv.ext
    intro v
    exact R.coordinates j q.val q.property v
  rw [hcoords, SmoothManifolds.TangentBundle.chartCoordinates_unique
    ((P202.MetricData.tangentStructure S).fiberCoordinates.isCoordinates c hc q.val q.property)
    (C.tangent.fiberCoordinates.isCoordinates c hc q.val q.property)]

private theorem oneForm_eval (α : ∀ p : M, SmoothManifolds.ExteriorData.Fiber (TangentSpace S p) 1)
    (p : M) (v : Fin 1 → TangentSpace S p) :
    evaluate (TangentSpace S p) 1 (α p) v =
      ((AlternatingMap.ofSubsingleton ℝ (TangentSpace S p) ℝ (0 : Fin 1)).symm
        (evaluationEquiv p 1 (α p))) (v 0) := by
  let e := AlternatingMap.ofSubsingleton ℝ (TangentSpace S p) ℝ (0 : Fin 1)
  have he := congrArg (fun A : AlternatingMap ℝ (TangentSpace S p) ℝ (Fin 1) => A v)
    (e.apply_symm_apply (evaluationEquiv p 1 (α p)))
  exact he.symm

theorem oneForm_identification : OneFormIdentification := by
  intro n a M _ S α
  let C := Specs.Geo0702.Euler.ExteriorCalculus.cotangentValue S
  let B := Specs.Geo0702.Euler.ExteriorCalculus.formBundleValue S 1
  let E := fun p =>
    (AlternatingMap.ofSubsingleton ℝ (TangentSpace S p) ℝ (0 : Fin 1)).symm
      (evaluationEquiv p 1 (α p))
  change IsForm B α ↔ SmoothManifolds.SectionExtensionData.SmoothSection (cotangentBundle S) E
  constructor
  · intro h
    apply P202.Geometry.InducedConnections.dual_smooth_of_evaluations (tangentBundle S) (cotangentDual S)
    intro Y p
    have hs := evaluation_smooth h (fun _ : Fin 1 => Y)
    simp only [oneForm_eval] at hs
    exact (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).1
      ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).1 hs p)
  · intro h
    apply smooth_of_evaluation B α
    intro Y
    simp only [oneForm_eval]
    exact (P202.Geometry.InducedConnections.pairing (tangentBundle S) (cotangentDual S)
      ⟨E, h⟩ (Y 0)).property

open scoped BigOperators

private def covariantEvaluationLinear (L : Connection (tangentBundle S)) {k : ℕ}
    (α : Form S k) (Y : Fin k → P202.ConnectionData.Field S) (p : M) :
    P202.ConnectionData.Field S →ₗ[ℝ] ℝ :=
  let E := P202.Geometry.InducedConnections.sectionEvaluation (tangentBundle S) p
  let A := ((evaluationEquiv p k (α.val p)).toMultilinearMap)
  let f := fun q => evaluationEquiv q k (α.val q) (fun i => (Y i).val q)
  (scalarDerivative S f p).comp E -
    ∑ j, (A.toLinearMap (fun i => (Y i).val p) j).comp (E.comp (L.cov.flip (Y j)))

private theorem covariantEvaluationLinear_apply (L : Connection (tangentBundle S)) {k : ℕ}
    (α : Form S k) (Y : Fin k → P202.ConnectionData.Field S) (p : M)
    (X : P202.ConnectionData.Field S) :
    covariantEvaluationLinear L α Y p X = covariantEvaluation L α X Y p := by
  simp only [covariantEvaluationLinear, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.flip_apply, covariantEvaluation]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (evaluationEquiv p k (α.val p))
  funext i
  exact (Function.apply_update (fun _ (W : P202.ConnectionData.Field S) => W.val p)
    Y j (L.cov X (Y j)) i).symm

/-- The induced derivative is linear in its direction at the point. -/
def covariantAtLinear (L : Connection (tangentBundle S)) {k : ℕ}
    (α : Form S k) (p : M) : TangentSpace S p →ₗ[ℝ] Specs.Geo0702.Curvature.FormData.Fiber (S := S) p k :=
  letI : FiniteDimensional ℝ (TangentSpace S p) := (SmoothManifolds.tangent_dimension S p).1
  letI : Module.Free ℝ (TangentSpace S p) := Module.Free.of_divisionRing ℝ (TangentSpace S p)
  let b := Module.finBasis ℝ (TangentSpace S p)
  let lift := P202.Geometry.CurvatureAlgebra.fieldLift (S := S) p
  ∑ I : Index (Module.finrank ℝ (TangentSpace S p)) k,
    ((covariantEvaluationLinear L α
      (fun i => lift (b (Set.powersetCard.ofFinEmbEquiv.symm I i))) p).comp lift).smulRight
        ((b.dualBasis.exteriorPower k) I)

@[simp] theorem covariantAtLinear_apply (L : Connection (tangentBundle S)) {k : ℕ}
    (α : Form S k) (p : M) (v : TangentSpace S p) :
    covariantAtLinear L α p v = covariantAtValue L α p v := by
  simp only [covariantAtLinear, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, covariantEvaluationLinear_apply, covariantAtValue]

private def insertionBilinear (p : M) (k : ℕ) :
    TangentSpace S p →ₗ[ℝ] Specs.Geo0702.Curvature.FormData.Fiber (S := S) p (k + 1) →ₗ[ℝ] Specs.Geo0702.Curvature.FormData.Fiber (S := S) p k :=
  ((AlternatingMap.curryLeftLinearMap.comp (evaluationEquiv p (k + 1)).toLinearMap).compr₂
    (evaluationEquiv p k).symm.toLinearMap).flip

theorem codifferential_orthonormal : CodifferentialOrthonormal := by
  intro n a M _ S g L k α p b hb
  let A := (insertionBilinear (S := S) p k).compl₂ (covariantAtLinear L α p)
  have h := Geo0702.bundleMetricTrace_orthonormal g p A b hb
  have hn := congrArg (fun z => -z) h
  simpa only [Geo0702.RoughData.metricTrace, A, LinearMap.compl₂_apply,
    covariantAtLinear_apply, insertionBilinear, LinearMap.flip_apply, LinearMap.compr₂_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, AlternatingMap.curryLeftLinearMap,
    LinearMap.coe_mk, AddHom.coe_mk, insertValue, codifferentialFieldValue] using hn

/-- The intrinsic cotangent section underlying an exterior one-form. -/
def toCovector (α : Form S 1) : CovectorSection S :=
  ⟨fun p => (AlternatingMap.ofSubsingleton ℝ (TangentSpace S p) ℝ (0 : Fin 1)).symm
    (evaluationEquiv p 1 (α.val p)),
    (oneForm_identification α.val).1
      (((Specs.Geo0702.Euler.ExteriorCalculus.canonicalCalculusValue S).val.mem_forms 1 α.val).1
        α.property)⟩

/-- The exterior one-form corresponding to a smooth cotangent section. -/
def ofCovector (s : CovectorSection S) : Form S 1 := by
  let α := fun p => (evaluationEquiv p 1).symm
    (AlternatingMap.ofSubsingleton ℝ (TangentSpace S p) ℝ (0 : Fin 1) (s.val p))
  refine ⟨α, ((Specs.Geo0702.Euler.ExteriorCalculus.canonicalCalculusValue S).val.mem_forms 1 α).2 ?_⟩
  apply (oneForm_identification α).2
  have hs : SmoothManifolds.SectionExtensionData.SmoothSection (cotangentBundle S) s.val := s.property
  simpa only [α, LinearEquiv.apply_symm_apply, Equiv.symm_apply_apply] using hs

/-- A smooth scalar function as a degree-zero exterior form. -/
def ofFunction (f : GlobalSmooth S) : Form S 0 :=
  let C := Specs.Geo0702.Euler.ExteriorCalculus.cotangentValue S
  let B := Specs.Geo0702.Euler.ExteriorCalculus.formBundleValue S 0
  let K := (Specs.Geo0702.Euler.ExteriorCalculus.canonicalCalculusValue S).val
  let ω := SmoothManifolds.FormPullbackData.scalarField S f.val
  ⟨ω, (K.mem_forms 0 ω).2
    (SmoothManifolds.ExteriorDerivativeResults.scalarField_form C B f.val
      ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp f.property))⟩

/-- The empty evaluation identifies a smooth degree-zero form with a smooth
scalar function. -/
def toFunction (α : Form S 0) : GlobalSmooth S :=
  let K := (Specs.Geo0702.Euler.ExteriorCalculus.canonicalCalculusValue S).val
  ⟨fun p => evaluate (TangentSpace S p) 0 (α.val p) Fin.elim0,
    evaluation_smooth ((K.mem_forms 0 α.val).1 α.property) Fin.elim0⟩

@[simp] theorem toFunction_ofFunction (f : GlobalSmooth S) : toFunction (ofFunction f) = f := by
  apply Subtype.ext
  funext p
  change evaluate (TangentSpace S p) 0
    (SmoothManifolds.FormPullbackData.scalarField S f.val p) Fin.elim0 = f.val p
  rw [SmoothManifolds.CartanResults.evaluate_degree_zero
    (V := TangentSpace S p)]
  exact LinearEquiv.apply_symm_apply _ _

theorem differential_eq_exteriorDerivative (f : GlobalSmooth S) :
    toCovector (exteriorDerivative S 0 (ofFunction f)) = differential f := by
  let K := (Specs.Geo0702.Euler.ExteriorCalculus.canonicalCalculusValue S).val
  let α := exteriorDerivative S 0 (ofFunction f)
  have hf := (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp f.property
  apply Subtype.ext
  funext p
  apply LinearMap.ext
  intro v
  change (AlternatingMap.ofSubsingleton ℝ (TangentSpace S p) ℝ (0 : Fin 1)).symm
      (evaluationEquiv p 1 (α.val p)) v = SmoothManifolds.CovectorData.dFunction S f.val hf p v
  have hd : α.val p =
      (exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TangentSpace S p))).symm
        (SmoothManifolds.CovectorData.dFunction S f.val hf p) :=
    K.axioms.function_rule f.val hf p
  rw [← oneForm_eval α.val p (fun _ => v), hd,
    SmoothManifolds.CartanResults.evaluate_degree_one (V := TangentSpace S p),
    LinearEquiv.apply_symm_apply]

/-- The Ricci action on smooth exterior one-forms, using the same covector
identification as the dual connection. -/
def ricciOneForm (g : RiemannianMetric S) (R : P202.CurvatureData.CurvatureTensor S)
    (α : Form S 1) : Form S 1 := by
  let s := toCovector α
  let e := SmoothManifolds.MetricSplittings.metricIso (tangentBundle S) g (cotangentDual S)
  let X : P202.ConnectionData.Field S :=
    ⟨fun p => (P202.ScalarData.musical g p).symm (s.val p), fun p =>
      SmoothManifolds.manifoldContDiffAt_comp
        (cotangentBundle S).totalManifold.smoothStructure.property.1.1
        (s.property p) (e.inverse_smooth ⟨p, s.val p⟩)⟩
  refine ofCovector ⟨fun p => ricciAction g R p (s.val p), ?_⟩
  apply P202.Geometry.InducedConnections.dual_smooth_of_evaluations (tangentBundle S) (cotangentDual S)
  intro Y p
  exact (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
    ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp
      (P202.Geometry.RicciScalarBianchi.ricci_smooth R X Y) p)

private def finDecEq (k : ℕ) : DecidableEq (Fin k) := inferInstance

private def slotAction {V : Type u} [AddCommMonoid V] [Module ℝ V] {k : ℕ}
    (F : V →ₗ[ℝ] V) (ω : AlternatingMap ℝ V ℝ (Fin k)) :
    AlternatingMap ℝ V ℝ (Fin k) where
  toFun v := ∑ i, ω (Function.update v i (F (v i)))
  map_update_add' := by
    intro dec v i x y
    have hd : dec = finDecEq k := Subsingleton.elim _ _
    subst dec
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · subst j
      simp only [Function.update_self, Function.update_idem, map_add, AlternatingMap.map_update_add]
    · have hj : j ≠ i := Ne.symm h
      simp only [Function.update_of_ne hj]
      rw [Function.update_comm h, Function.update_comm h, Function.update_comm h,
        AlternatingMap.map_update_add]
  map_update_smul' := by
    intro dec v i c x
    have hd : dec = finDecEq k := Subsingleton.elim _ _
    subst dec
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · subst j
      simp only [Function.update_self, Function.update_idem, map_smul, AlternatingMap.map_update_smul]
    · have hj : j ≠ i := Ne.symm h
      simp only [Function.update_of_ne hj]
      rw [Function.update_comm h, Function.update_comm h, AlternatingMap.map_update_smul]
  map_eq_zero_of_eq' v i j hv hij := by
    classical
    let f := fun l => ω (Function.update v l (F (v l)))
    change (∑ l, f l) = 0
    have hi : i ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
    have hj : j ∈ (Finset.univ : Finset (Fin k)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
    rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ _ hj]
    have hz : ∀ l ∈ ((Finset.univ : Finset (Fin k)).erase i).erase j, f l = 0 := by
      intro l hl
      obtain ⟨hlj, hli⟩ := Finset.mem_erase.mp hl
      exact ω.map_eq_zero_of_eq _
        (by rw [Function.update_of_ne (Finset.mem_erase.mp hli).1.symm,
          Function.update_of_ne hlj.symm, hv]) hij
    rw [Finset.sum_eq_zero hz, zero_add]
    have hswap : Function.update v j (F (v j)) = Function.update v i (F (v i)) ∘ Equiv.swap i j := by
      funext l
      by_cases hli : l = i
      · subst l
        simp [hij, Ne.symm hij, hv]
      by_cases hlj : l = j
      · subst l
        simp [hv]
      simp [Function.update_of_ne hlj, Function.update_of_ne hli, Equiv.swap_apply_of_ne_of_ne hli hlj]
    change ω (Function.update v j (F (v j))) + ω (Function.update v i (F (v i))) = 0
    rw [hswap]
    exact ω.map_swap_add _ hij

private theorem scalarAction_eq_scalarDerivative (f : GlobalSmooth S) (p : M)
    (X : P202.ConnectionData.Field S) :
    SmoothManifolds.CartanData.scalarAction X.val f.val p =
      scalarDerivative S f.val p (X.val p) := by
  classical
  have hf := (SmoothManifolds.mem_globalSmoothAlgebra_iff S f.val).1 f.property p
  have hg : ∃ g : SmoothGerm S p, g.val = Filter.Germ.ofFun f.val :=
    ⟨⟨Filter.Germ.ofFun f.val, Algebra.subset_adjoin ⟨f.val, hf, rfl⟩⟩, rfl⟩
  rw [SmoothManifolds.CartanData.scalarAction, dite_eq_left hg, scalarDerivative, scalarGerm, dite_eq_left hf]
  change (X.val p).val (Classical.choose hg) =
    (X.val p).val ⟨Filter.Germ.ofFun f.val, _⟩
  congr 1
  exact Subtype.ext (Classical.choose_spec hg)

theorem covariantAt_rule : CovariantAtRule := by
  classical
  intro n a M _ S L k α X Y p
  let C := P202.VolumeData.cotangentBundle S
  let B : ∀ l, FormBundle C l := fun l =>
    Classical.choice (SmoothManifolds.ExteriorAlgebraResults.exists_formBundle C l)
  let K := (Specs.Geo0702.Euler.ExteriorCalculus.canonicalCalculusValue S).val
  have hω := (K.mem_forms k α.val).1 α.property
  have hωC : IsForm (B k) α.val := realization_independence (B k) _ _ hω
  let bOp := P202.TorsionMetricData.originalBracket (S := S)
  have hbOp : SmoothManifolds.LieBracketData.BracketOperation bOp :=
    (Classical.choose_spec (SmoothManifolds.LieBrackets.bracket_exists S (P202.MetricData.tangentStructure S))).1
  obtain ⟨T, hT, _⟩ := P202.Geometry.TorsionAndMetric.torsion_tensor_exists_unique L
  let fiber (Z : P202.ConnectionData.Field S) :
      AlternatingMap ℝ (TangentSpace S p) ℝ (Fin k) :=
    evaluationEquiv p k (SmoothManifolds.CartanData.lieDerivative C Z.val k α.val p) -
      slotAction (V := TangentSpace S p) (pointDerivative L Z.val p + T.val p (Z.val p)) (evaluationEquiv p k (α.val p))
  have heval (Z : P202.ConnectionData.Field S) (W : Fin k → P202.ConnectionData.Field S) :
      fiber Z (fun i => (W i).val p) = covariantEvaluation L α Z W p := by
    have hLie := (SmoothManifolds.CartanResults.lie_evaluation C B bOp hbOp
      (originalField S Z) k α.val (fun i => originalField S (W i)) hωC).2 p
    let f : GlobalSmooth S := ⟨_, evaluation_smooth hω W⟩
    have hscalar : SmoothManifolds.CartanData.scalarAction (originalField S Z).val
        (SmoothManifolds.CartanData.fieldEvaluation k α.val (fun i => (originalField S (W i)).val)) p =
        scalarDerivative S f.val p (Z.val p) := scalarAction_eq_scalarDerivative f p Z
    rw [hscalar] at hLie
    have hF (i : Fin k) :
        (pointDerivative L Z.val p + T.val p (Z.val p)) ((W i).val p) =
          (L.cov Z (W i)).val p - (P202.TorsionMetricData.bracket Z (W i)).val p := by
      rw [LinearMap.add_apply, P202.Geometry.ConnectionForms.pointDerivative_global,
        hT, P202.Geometry.TorsionAndMetric.torsion_apply]
      abel
    unfold fiber
    rw [sub_apply]
    change SmoothManifolds.CartanData.fieldEvaluation k
      (SmoothManifolds.CartanData.lieDerivative C (originalField S Z).val k α.val)
      (fun i => (originalField S (W i)).val) p - _ = _
    rw [hLie]
    have hslot : slotAction (pointDerivative L Z.val p + T.val p (Z.val p))
        (evaluationEquiv p k (α.val p)) (fun i => (W i).val p) =
        ∑ i, evaluationEquiv p k (α.val p) (Function.update (fun j => (W j).val p) i
          ((pointDerivative L Z.val p + T.val p (Z.val p)) ((W i).val p))) := rfl
    rw [hslot]
    simp_rw [hF]
    dsimp only [covariantEvaluation]
    rw [← sub_add_eq_sub_sub, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    let A := evaluationEquiv p k (α.val p)
    let v := fun j => (W j).val p
    let a := (L.cov Z (W i)).val p
    let b := (P202.TorsionMetricData.bracket Z (W i)).val p
    have hbr : (fun j => (Function.update (fun r => originalField S (W r)) i
        (bOp (originalField S Z) (originalField S (W i))) j).val p) =
        Function.update v i b := by
      funext j
      by_cases hji : j = i
      · subst j
        simp only [Function.update_self]
        rfl
      · simp only [Function.update_of_ne hji]
        rfl
    have hco : (fun j => (Function.update W i (L.cov Z (W i)) j).val p) =
        Function.update v i a := by
      funext j
      exact Function.apply_update (fun _ (U : P202.ConnectionData.Field S) => U.val p)
        W i (L.cov Z (W i)) j
    change A _ + A (Function.update v i (a - b)) = A _
    rw [hbr, hco]
    have ha : a = b + (a - b) := by abel
    conv_rhs => rw [ha, AlternatingMap.map_update_add]
  let lift := P202.Geometry.CurvatureAlgebra.fieldLift (S := S) p
  have hdir (Z : P202.ConnectionData.Field S) (hZ : Z.val p = X.val p)
      (W : Fin k → P202.ConnectionData.Field S) :
      covariantEvaluation L α Z W p = covariantEvaluation L α X W p := by
    dsimp only [covariantEvaluation]
    rw [hZ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hc : (L.cov Z (W i)).val p = (L.cov X (W i)).val p := by
      rw [← P202.Geometry.ConnectionForms.pointDerivative_global (tangentBundle S) L (W i) p Z,
        ← P202.Geometry.ConnectionForms.pointDerivative_global (tangentBundle S) L (W i) p X, hZ]
    apply congrArg (evaluationEquiv p k (α.val p))
    funext j
    by_cases hij : j = i
    · subst j
      simp [hc]
    · simp [Function.update_of_ne hij]
  letI : FiniteDimensional ℝ (TangentSpace S p) := (SmoothManifolds.tangent_dimension S p).1
  letI : Module.Free ℝ (TangentSpace S p) := Module.Free.of_divisionRing ℝ (TangentSpace S p)
  let b := Module.finBasis ℝ (TangentSpace S p)
  let D := (evaluationEquiv p k).symm (fiber X)
  have hD : covariantAtValue L α p (X.val p) = D := by
    conv_rhs => rw [← (b.dualBasis.exteriorPower k).sum_repr D]
    unfold covariantAtValue
    apply Finset.sum_congr rfl
    intro I _
    congr 1
    rw [SmoothManifolds.CartanResults.exterior_coefficient_evaluation
      (V := TangentSpace S p) b k D I]
    change covariantEvaluation L α (lift (X.val p))
        (fun i => lift (b (Set.powersetCard.ofFinEmbEquiv.symm I i))) p = _
    rw [hdir _ (P202.Geometry.CurvatureAlgebra.fieldLift_value p _)]
    rw [← heval]
    change fiber X _ = evaluationEquiv p k D _
    rw [show evaluationEquiv p k D = fiber X from LinearEquiv.apply_symm_apply _ _]
    simp only [lift, P202.Geometry.CurvatureAlgebra.fieldLift_value]
  rw [hD, LinearEquiv.apply_symm_apply]
  exact heval X Y

/-- In degree one the alternating-form derivative agrees with the dual
connection under intrinsic cotangent evaluation. -/
theorem covariantAt_oneForm (L : Connection (tangentBundle S)) (α : Form S 1)
    (X : P202.ConnectionData.Field S) (p : M) :
    covariantAt L α p (X.val p) =
      (ofCovector ((dualConnection L).cov X (toCovector α))).val p := by
  apply (evaluationEquiv p 1).injective
  apply AlternatingMap.ext
  intro v
  let Y := fun i => P202.Geometry.CurvatureAlgebra.fieldLift (S := S) p (v i)
  have hv : (fun i => (Y i).val p) = v :=
    funext fun i => P202.Geometry.CurvatureAlgebra.fieldLift_value p (v i)
  rw [← hv]
  change evaluationEquiv p 1 (covariantAtValue L α p (X.val p)) (fun i => (Y i).val p) =
    evaluationEquiv p 1 ((ofCovector ((dualConnection L).cov X (toCovector α))).val p)
      (fun i => (Y i).val p)
  rw [covariantAt_rule L 1 α X Y p]
  simp only [ofCovector, LinearEquiv.apply_symm_apply]
  have h := P202.Geometry.InducedConnections.dualConnection_rule
    (tangentBundle S) (cotangentDual S) L X (toCovector α) (Y 0) p
  change (((dualConnection L).cov X (toCovector α)).val p) ((Y 0).val p) =
      scalarDerivative S (fun q => (toCovector α).val q ((Y 0).val q)) p (X.val p) -
        (toCovector α).val p ((L.cov X (Y 0)).val p) at h
  dsimp only [covariantEvaluation]
  simp only [evaluationEquiv_apply, oneForm_eval, Fin.sum_univ_one, Function.update_self]
  exact h.symm

private theorem metricTrace_smooth (g : RiemannianMetric S)
    (A : ∀ p : M, LinearMap.BilinForm ℝ (TangentSpace S p))
    (hA : ∀ X Y : P202.ConnectionData.Field S,
      (fun p => A p (X.val p) (Y.val p)) ∈ SmoothManifolds.globalSmoothAlgebra S) :
    (fun p => P202.ScalarData.metricTrace g p (A p)) ∈ SmoothManifolds.globalSmoothAlgebra S := by
  let F := fun p => (P202.ScalarData.musical g p).symm.toLinearMap.comp (A p)
  apply P202.Geometry.RicciScalarBianchi.trace_smooth F
  intro X
  let lam := fun p => A p (X.val p)
  have h : SmoothManifolds.SectionExtensionData.SmoothSection (cotangentBundle S) lam := by
    apply P202.Geometry.InducedConnections.dual_smooth_of_evaluations (tangentBundle S) (cotangentDual S)
    intro Y p
    exact (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
      ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp (hA X Y) p)
  let e := SmoothManifolds.MetricSplittings.metricIso (tangentBundle S) g (cotangentDual S)
  intro p
  exact SmoothManifolds.manifoldContDiffAt_comp
    (cotangentBundle S).totalManifold.smoothStructure.property.1.1
    (h p) (e.inverse_smooth ⟨p, lam p⟩)

/-- Once the tensor evaluation rule is known, smoothness of the contraction
follows by testing on vector fields and taking a smooth metric trace. -/
theorem codifferential_exists_of_covariantAt_rule (hRule : CovariantAtRule.{u}) :
    CodifferentialExists.{u} := by
  classical
  intro n a M _ S g L _ k α
  let K := (Specs.Geo0702.Euler.ExteriorCalculus.canonicalCalculusValue S).val
  let B := Specs.Geo0702.Euler.ExteriorCalculus.formBundleValue S
  refine ⟨⟨codifferentialFieldValue g L α, (K.mem_forms _ _).2 ?_⟩, rfl⟩
  apply smooth_of_evaluation (B k)
  intro Y
  let eval (p : M) : Specs.Geo0702.Curvature.FormData.Fiber (S := S) p k →ₗ[ℝ] ℝ :=
    { toFun := fun ω => evaluationEquiv p k ω (fun i => (Y i).val p)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let A (p : M) : LinearMap.BilinForm ℝ (TangentSpace S p) :=
    ((insertionBilinear (S := S) p k).compl₂ (covariantAtLinear L α p)).flip.compr₂ (eval p)
  have hA (p : M) (x y : TangentSpace S p) :
      A p x y = evaluationEquiv p (k + 1) (covariantAtValue L α p x)
        (Fin.cons y (fun i => (Y i).val p)) := by
    unfold A
    simp only [LinearMap.compr₂_apply,
      LinearMap.flip_apply, LinearMap.compl₂_apply, covariantAtLinear_apply]
    change evaluationEquiv p k (insertValue p k y (covariantAtValue L α p x)) _ = _
    rw [insertValue, LinearEquiv.apply_symm_apply]
    exact AlternatingMap.curryLeft_apply_apply _ _ _
  have hω := (K.mem_forms (k + 1) α.val).1 α.property
  have hAs (X Z : P202.ConnectionData.Field S) :
      (fun p => A p (X.val p) (Z.val p)) ∈ SmoothManifolds.globalSmoothAlgebra S := by
    let V : Fin (k + 1) → P202.ConnectionData.Field S := Fin.cons Z Y
    have he (p : M) : A p (X.val p) (Z.val p) = covariantEvaluation L α X V p := by
      rw [hA, ← hRule L _ α X V p]
      congr 1
      funext i
      cases i using Fin.cases <;> simp [V]
    simp only [he]
    let f : GlobalSmooth S := ⟨_, evaluation_smooth hω V⟩
    have hf (p : M) : covariantEvaluation L α X V p =
        ((act S X) f).val p -
          ∑ j, evaluate (TangentSpace S p) (k + 1) (α.val p)
            (fun i => (Function.update V j (L.cov X (V j)) i).val p) := by
      unfold covariantEvaluation
      rw [← P202.Geometry.ConnectionForms.scalarDerivative_global f X p]
      rfl
    simp only [hf]
    apply Subalgebra.sub_mem _ ((act S X) f).property
    let F (j : Fin (k + 1)) : M → ℝ := fun p =>
      evaluate (TangentSpace S p) (k + 1) (α.val p)
        (fun i => (Function.update V j (L.cov X (V j)) i).val p)
    change (fun p => ∑ j, F j p) ∈ SmoothManifolds.globalSmoothAlgebra S
    have hsum : (∑ j, F j) = fun p => ∑ j, F j p := funext fun p => by rw [Finset.sum_apply]
    rw [← hsum]
    exact Subalgebra.sum_mem _ (fun j _ => evaluation_smooth hω (Function.update V j (L.cov X (V j))))
  have hs := (SmoothManifolds.globalSmoothAlgebra S).neg_mem (metricTrace_smooth g A hAs)
  convert hs using 1
  funext p
  let b := Classical.choose (P202.Geometry.RicciScalarBianchi.exists_orthonormal_basis g p)
  have hb : P202.RicciData.IsOrthonormalBasis g p b :=
    Classical.choose_spec (P202.Geometry.RicciScalarBianchi.exists_orthonormal_basis g p)
  change evaluationEquiv p k (codifferentialFieldValue g L α p) _ =
    -P202.RicciData.metricTrace g p (A p)
  rw [P202.Geometry.RicciScalarBianchi.metricTrace_orthonormal g p b hb]
  change eval p (-(∑ i, insertValue p k (b i) (covariantAtValue L α p (b i)))) = _
  rw [map_neg, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hA]
  change evaluationEquiv p k (insertValue p k (b i) (covariantAtValue L α p (b i))) _ = _
  rw [insertValue, LinearEquiv.apply_symm_apply]
  exact AlternatingMap.curryLeft_apply_apply _ _ _

theorem codifferential_exists : CodifferentialExists.{u} :=
  codifferential_exists_of_covariantAt_rule covariantAt_rule

theorem codifferential_apply : CodifferentialEvaluation := by
  intro n a M _ S g L hL k α
  have h := codifferential_exists g L hL k α
  unfold codifferentialValue
  rw [dite_eq_left h]
  exact h.choose_spec

end Geo0702.FormData
