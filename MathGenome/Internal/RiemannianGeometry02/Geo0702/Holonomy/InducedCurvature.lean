import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.InducedCurvature
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Induced
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.BundleCurvature
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Geo0702.Holonomy.InducedCurvature

open SmoothManifolds (ModelKind differential differential_spec globalToGerm)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ModelData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData
  SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData SmoothManifolds.FrameData
  SmoothManifolds.SectionExtensionData SmoothManifolds.LieBracketData
open SmoothManifolds.ExteriorData (evaluate wedge fieldWedge)
open SmoothManifolds.VectorFieldData (SmoothField)
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.AssociatedBundle
open Specs.Geo0702.Holonomy.PrincipalDifferential Specs.Geo0702.Holonomy.Induced
open Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Holonomy.InducedCurvature
open P202.ConnectionData P202.TorsionMetricData P202.Geometry
open scoped BigOperators

universe u

private def evalForm {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (p : M) (v : Fin k → TangentSpace S p) :
    smoothFormValue S k →ₗ[ℝ] ℝ where
  toFun α := evaluate _ k (α.val p) v
  map_add' α β := by change evaluate _ k (α.val p + β.val p) v = _; rw [map_add]; rfl
  map_smul' c α := by change evaluate _ k (c • α.val p) v = _; rw [map_smul]; rfl

private theorem evalForm_pullback {n m k : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N] {S : SmoothManifold n a M}
    {T : SmoothManifold m b N} (f : M → N) (hf : IsSmoothMap S T f)
    (α : smoothFormValue T k) (p : M) (v : Fin k → TangentSpace S p) :
    evalForm p v (pullbackValue f hf k α) =
      evalForm (f p) (fun i => differential S T f hf p (v i)) α :=
  SmoothManifolds.FormPullbackResults.pullback_apply S T f (differential S T f hf) k α.val p v

private theorem d_pullback {n m k : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N] {S : SmoothManifold n a M}
    {T : SmoothManifold m b N} (f : M → N) (hf : IsSmoothMap S T f)
    (α : smoothFormValue T k) :
    exteriorDerivativeValue S k (pullbackValue f hf k α) =
      pullbackValue f hf (k+1) (exteriorDerivativeValue T k α) :=
  ((Geo06.DeRhamComplex.pullback (canonicalCalculusValue S)
    (canonicalCalculusValue T) f hf).comm k α).symm

private theorem eval_weighted_pullback {n m k d : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N] {S : SmoothManifold n a M}
    {T : SmoothManifold m b N} (f : M → N) (hf : IsSmoothMap S T f)
    (α : Fin d → smoothFormValue T k) (w : Fin d → ℝ) (p : M)
    (v : Fin k → TangentSpace S p) :
    evalForm p v (∑ i, w i • pullbackValue f hf k (α i)) =
      ∑ i, w i * evalForm (f p) (fun j => differential S T f hf p (v j)) (α i) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, evalForm_pullback, smul_eq_mul]

private def fieldWithStructure {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M} {B C : TangentBundleStructure S}
    (X : SmoothField B) : SmoothField C where
  val := X.val
  smooth := by
    have hi := SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) _ S.smoothStructure.property.1
    have hm := SmoothManifolds.TangentBundle.map_smooth S S B C id hi
      (fun _ => LinearMap.id) (SmoothManifolds.differential_id S)
    intro p
    letI := B.topology
    exact @SmoothManifolds.manifoldContDiffAt_comp _ _ _ _ _ _ M _ _ _ B.topology C.topology
      _ _ _ _ B.manifold.smoothStructure.property.1.1 _ _ _
      (X.smooth p) (hm ⟨p, X.val p⟩)

private theorem d_eval_one {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M}
    (α : smoothFormValue S 1) (X Y : Field S) :
    ∃ f g : GlobalSmooth S,
      (∀ p, f.val p = evalForm p (fun _ => X.val p) α) ∧
      (∀ p, g.val p = evalForm p (fun _ => Y.val p) α) ∧
      ∀ p, evalForm p ![X.val p, Y.val p] (exteriorDerivativeValue S 1 α) =
        (X.val p).val (globalToGerm S p g) - (Y.val p).val (globalToGerm S p f) -
        evalForm p (fun _ => (bracket X Y).val p) α := by
  let C := cotangentValue S
  let K := (canonicalCalculusValue S).val
  let XX : SmoothField C.tangent := fieldWithStructure (originalField S X)
  let YY : SmoothField C.tangent := fieldWithStructure (originalField S Y)
  let Z : Fin 2 → SmoothField C.tangent := ![XX, YY]
  obtain ⟨b, hb, _⟩ := SmoothManifolds.LieBrackets.bracket_exists S C.tangent
  have hα := (K.mem_forms 1 α.val).mp α.property
  obtain ⟨f, hf, hval, hd⟩ :=
    SmoothManifolds.InvariantExteriorFormulaResults.invariant_positive C 0
      (formBundleValue S 1) α.val (exteriorDerivativeValue S 1 α).val hα
      (K.coordinates 1 α.val hα) b hb Z
  let G (i : Fin 2) : GlobalSmooth S :=
    ⟨f i, (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mpr (hf i)⟩
  have hz (p : M) : (fun i => (Z i).val p) = ![X.val p, Y.val p] := by
    funext i
    fin_cases i <;> rfl
  have h0 (p : M) : (0 : Fin 2).removeNth (fun i => (Z i).val p) = fun _ => Y.val p := by
    funext i
    fin_cases i
    rfl
  have h1 (p : M) : (1 : Fin 2).removeNth (fun i => (Z i).val p) = fun _ => X.val p := by
    funext i
    fin_cases i
    rfl
  refine ⟨G 1, G 0, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · have he := hval 1 p
    rw [h1] at he
    exact he
  · have he := hval 0 p
    rw [h0] at he
    exact he
  have hbr : (b XX YY).val p = (bracket X Y).val p := by
    apply SmoothManifolds.LieBrackets.tangent_ext_global
    intro s
    have hx : SmoothManifolds.VectorFieldData.Represents XX (act S X) :=
      SmoothManifolds.VectorFields.derivationOfField_represents S _ (originalField S X)
    have hy : SmoothManifolds.VectorFieldData.Represents YY (act S Y) :=
      SmoothManifolds.VectorFields.derivationOfField_represents S _ (originalField S Y)
    rw [SmoothManifolds.LieBrackets.represents_eval (hb XX YY _ _ hx hy),
      ← ConnectionForms.act_apply]
    exact (LeviCivita.bracket_action X Y s p).symm
  have hgerm (i : Fin 2) :
      SmoothManifolds.CovectorData.functionGerm S (f i) (hf i) p = globalToGerm S p (G i) :=
    Subtype.ext rfl
  have hI : Finset.Ici (0 : Fin 1) = {0} := by ext i; fin_cases i; simp
  have hbvec :
      Matrix.vecCons ((b (Z (0 : Fin 1).castSucc) (Z (0 : Fin 1).succ)).val p)
        ((0 : Fin 1).removeNth ((0 : Fin 1).castSucc.removeNth (fun j => (Z j).val p))) =
        (fun _ : Fin 1 => (bracket X Y).val p) := by
    funext i
    fin_cases i
    exact hbr
  have hh := hd p
  rw [Fin.sum_univ_two, Fin.sum_univ_one, hI, Finset.sum_singleton, hbvec] at hh
  rw [hz] at hh
  simp only [hgerm] at hh
  let u := (X.val p).val (globalToGerm S p (G 0))
  let v := (Y.val p).val (globalToGerm S p (G 1))
  let w := evalForm p (fun _ => (bracket X Y).val p) α
  change evalForm p ![X.val p, Y.val p] (exteriorDerivativeValue S 1 α) =
    ((-1 : ℝ)^0 * u + (-1 : ℝ)^1 * v) + (-1 : ℝ)^(0+0+1) * w at hh
  rw [hh]
  ring


private theorem wedge_one_eval {V : Type u} [AddCommGroup V] [Module ℝ V]
    (α β : SmoothManifolds.ExteriorData.Fiber V 1) (x y : V) :
    evaluate V 2 (wedge α β) ![x, y] =
      evaluate V 1 α (fun _ => x) * evaluate V 1 β (fun _ => y) -
      evaluate V 1 α (fun _ => y) * evaluate V 1 β (fun _ => x) := by
  let e := exteriorPower.oneEquiv ℝ (Module.Dual ℝ V)
  have hone (v : Module.Dual ℝ V) : e.symm v = exteriorPower.ιMulti ℝ 1 (fun _ => v) := by
    apply e.injective
    simp [e, exteriorPower.oneEquiv_ιMulti]
  have hα := (e.symm_apply_apply α).symm.trans (hone (e α))
  have hβ := (e.symm_apply_apply β).symm.trans (hone (e β))
  conv_lhs =>
    rw [hα, hβ, ← hone (e α)]
  have hw := SmoothManifolds.InvariantExteriorFormulaResults.one_wedge_decomposable
    (e α) (fun _ : Fin 1 => e β)
  have hw' : wedge (e.symm (e α)) (exteriorPower.ιMulti ℝ 1 (fun _ => e β)) =
      exteriorPower.ιMulti ℝ 2 (Fin.cons (e α) (fun _ => e β)) := hw
  rw [hw', SmoothManifolds.ExteriorAlgebraResults.determinant_normalization, Matrix.det_fin_two]
  conv_rhs =>
    rw [hα, hβ]
  have ev (l : Module.Dual ℝ V) (z : V) :
      evaluate V 1 (exteriorPower.ιMulti ℝ 1 (fun _ => l)) (fun _ => z) = l z := by
    rw [SmoothManifolds.ExteriorAlgebraResults.determinant_normalization, Matrix.det_fin_one]
    rfl
  rw [ev, ev, ev, ev]
  rfl

private theorem sum_weighted_commutators {ι : Type*} [Fintype ι] {A : Type*}
    [Ring A] [Algebra ℝ A] (B : ι → A) (x y : ι → ℝ) :
    (1 / 2 : ℝ) • (∑ i, ∑ j,
        (x i * y j - y i * x j) • (B i * B j - B j * B i)) =
      (∑ i, x i • B i) * (∑ j, y j • B j) -
        (∑ i, y i • B i) * (∑ j, x j • B j) := by
  let Q (x y : ι → ℝ) := ∑ i, ∑ j, (x i * y j) • (B i * B j)
  have hprod (x y : ι → ℝ) :
      (∑ i, x i • B i) * (∑ j, y j • B j) = Q x y := by
    simp only [Q]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hswap (x y : ι → ℝ) :
      (∑ i, ∑ j, (x i * y j) • (B j * B i)) = Q y x := by
    rw [Finset.sum_comm]
    simp only [Q, mul_comm (x _) (y _)]
  simp only [sub_smul, smul_sub, Finset.sum_sub_distrib]
  rw [hswap, hswap, hprod, hprod]
  module

private theorem eval_coordinates {E : Type u} [AddCommMonoid E] [Module ℝ E]
    {d : ℕ} (e : E ≃ₗ[ℝ] Euclidean d) (v : Euclidean d) :
    e.symm v = ∑ i, v i • e.symm (Pi.single i 1) := by
  have h := congrArg e.symm ((Pi.basisFun ℝ (Fin d)).sum_equivFun v)
  simpa only [map_sum, map_smul, Pi.basisFun_equivFun, LinearEquiv.refl_apply,
    Pi.basisFun_apply] using h.symm

private theorem commutator_entry {r : ℕ} {A B A' B' : Matrix (Fin r) (Fin r) ℝ}
    (hA : A = A') (hB : B = B') (i j : Fin r) :
    (∑ l, (A i l * B l j - B i l * A l j)) = (A' * B' - B' * A') i j := by
  subst A' B'
  simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_sub_distrib]

section Principal

open private modelBasis modelMatrix modelBasis_coordinates modelMatrix_entry modelMatrix_action
  exists_representative_equiv cast_fiber_equiv cast_fiber_equiv_apply
  openTangentEquiv openTangentEquiv_differential restrict_tangent_field
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Induced

variable {n d r : ℕ} {a : ModelKind} {M P G F : Type u}
    [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G] [Group G]
    {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {D : SmoothPrincipalBundle S L H P}

private def lieMatrix (e : F ≃L[ℝ] Euclidean r)
    (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F)) :
    PrincipalLieAlgebra L →ₗ[ℝ] Matrix (Fin r) (Fin r) ℝ :=
  (modelMatrix e).toLinearMap.comp (representationDifferential ρ)

private theorem oneForm_coordinates (ω : PrincipalConnection D) (p : P)
    (x : TangentSpace D.totalManifold p) :
    principalOneForm D ω.form p x =
      (principalLieCoordinates L).symm (fun i => evalForm p (fun _ => x) (ω.form i)) := rfl

private theorem principal_matrix_curvature (e : F ≃L[ℝ] Euclidean r)
    (ω : PrincipalConnection D) (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F))
    (p : P) (x y : TangentSpace D.totalManifold p) :
    let B := lieMatrix e ρ
    let V := fun i => (principalLieCoordinates L).symm (Pi.single i 1)
    let X := B (principalOneForm D ω.form p x)
    let Y := B (principalOneForm D ω.form p y)
    B (principalFormEval D (principalCurvature D ω) p ![x,y]) =
      (∑ i, evalForm p ![x,y] (exteriorDerivativeValue _ 1 (ω.form i)) • B (V i)) +
        (X * Y - Y * X) := by
  dsimp only
  let B := lieMatrix e ρ
  let V := fun i => (principalLieCoordinates L).symm (Pi.single i 1)
  let fx := fun i => evalForm p (fun _ => x) (ω.form i)
  let fy := fun i => evalForm p (fun _ => y) (ω.form i)
  have hX : B (principalOneForm D ω.form p x) = ∑ i, fx i • B (V i) := by
    rw [oneForm_coordinates, eval_coordinates (principalLieCoordinates L), map_sum]
    simp only [map_smul]
    rfl
  have hY : B (principalOneForm D ω.form p y) = ∑ i, fy i • B (V i) := by
    rw [oneForm_coordinates, eval_coordinates (principalLieCoordinates L), map_sum]
    simp only [map_smul]
    rfl
  change B _ = _ + (B (principalOneForm D ω.form p x) * B (principalOneForm D ω.form p y) -
    B (principalOneForm D ω.form p y) * B (principalOneForm D ω.form p x))
  rw [hX, hY, ← sum_weighted_commutators (fun i => B (V i)) fx fy]
  have hb (i j : Fin d) : B (principalLieBracket H (V i) (V j)) =
      B (V i) * B (V j) - B (V j) * B (V i) := by
    change modelMatrix e (representationDifferential ρ _) = _
    rw [Geo0702.PrincipalDifferential.representationDifferential_bracket H ρ,
      map_sub, map_mul, map_mul]
    rfl
  have hw (i j : Fin d) : evalForm p ![x,y] (wedgeValue (ω.form i) (ω.form j)) =
      fx i * fy j - fy i * fx j := by
    change evaluate _ 2 (wedge (k := 1) (l := 1) ((ω.form i).val p) ((ω.form j).val p)) ![x,y] = _
    rw [wedge_one_eval]
    change fx i * fy j - fy i * fx j = _
    rfl
  let E := principalLieCoordinates L
  let lin := B.comp E.symm.toLinearMap
  let δ (i : Fin d) := evalForm p ![x,y] (exteriorDerivativeValue _ 1 (ω.form i))
  let W (i j : Fin d) := fx i * fy j - fy i * fx j
  have hd : lin δ = ∑ i, δ i • B (V i) := by
    change B (E.symm δ) = _
    rw [eval_coordinates E δ, map_sum]
    simp only [map_smul]
    rfl
  have hfield : (fun i => evalForm p ![x,y] (principalCurvature D ω i)) =
      δ + (1 / 2 : ℝ) • ∑ i, ∑ j, W i j • E (principalLieBracket H (V i) (V j)) := by
    funext k
    simp only [Specs.Geo0702.Core.Principal.principalCurvature,
      Specs.Geo0702.Core.Principal.connectionFormBracket, map_add, map_smul, map_sum,
      Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hw]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change E (principalLieBracket H (V i) (V j)) k * W i j =
      W i j * E (principalLieBracket H (V i) (V j)) k
    exact mul_comm _ _
  change lin (fun i => evalForm p ![x,y] (principalCurvature D ω i)) =
    (∑ i, δ i • B (V i)) + (1 / 2 : ℝ) • ∑ i, ∑ j, W i j • _
  rw [hfield, map_add, map_smul, hd]
  simp only [map_sum, map_smul]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change W i j • B (E.symm (E (principalLieBracket H (V i) (V j)))) = _
  rw [E.symm_apply_apply, hb]

variable {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 F]
    {R : Representation 𝕜 G F} {e : F ≃L[ℝ] Euclidean r}

set_option maxHeartbeats 3000000 in
theorem curvature : curvatureType.{u} := by
  intro n d r a M P G F _ _ _ _ S L H 𝕜 _ _ _ _ _ D R e A ω ρ hρ
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  intro C K hK hC U hU σ hσ hπ hι p x y v
  dsimp only
  obtain ⟨b, hb⟩ := Geo0702.Holonomy.Induced.exists_adapted_frame A ρ hρ U hU σ hσ hπ
  let T := openManifold S U hU
  let I := differential T S Subtype.val hι
  let J := differential T D.totalManifold σ hσ
  let B := lieMatrix e ρ
  let V := fun i => (principalLieCoordinates L).symm (Pi.single i 1)
  let Q (q : U) (z : TangentSpace T q) := B (principalOneForm D ω.form (σ q) (J q z))
  have hmat (q : U) (z : TangentSpace T q) : connectionMatrix C b q (I q z) = Q q z := by
    ext i j
    have h := congrFun (hC U hU σ hσ hπ hι b hb q z ((Pi.basisFun ℝ (Fin r)) j)) i
    rw [← modelMatrix_entry] at h
    simp only [Pi.basisFun_apply, Matrix.mulVec_single_one, Matrix.col_apply] at h
    exact h
  obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p.val (I p x)
  obtain ⟨Y, hY⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p.val (I p y)
  let XX := restrict_tangent_field U hU X
  let YY := restrict_tangent_field U hU Y
  have hI (q : U) : I q = (openTangentEquiv U hU hι q).toLinearMap :=
    openTangentEquiv_differential U hU hι q
  have hXX (q : U) : I q (XX.val q) = X.val q.val := by
    rw [hI]
    exact (openTangentEquiv U hU hι q).apply_symm_apply _
  have hYY (q : U) : I q (YY.val q) = Y.val q.val := by
    rw [hI]
    exact (openTangentEquiv U hU hι q).apply_symm_apply _
  have hbr (q : U) : I q ((bracket XX YY).val q) = (bracket X Y).val q.val :=
    LeviCivita.bracket_related_at Subtype.val hι I (fun z => differential_spec T S _ hι z)
      XX YY X Y q (Filter.Eventually.of_forall hXX) (Filter.Eventually.of_forall hYY)
  have hxp : XX.val p = x := by
    have h := (hXX p).trans hX
    rw [hI] at h
    exact (openTangentEquiv U hU hι p).injective h
  have hyp : YY.val p = y := by
    have h := (hYY p).trans hY
    rw [hI] at h
    exact (openTangentEquiv U hU hι p).injective h
  let α (i j : Fin r) : smoothFormValue T 1 :=
    ∑ k, (B (V k) i j) • pullbackValue σ hσ 1 (ω.form k)
  have hα (i j : Fin r) (q : U) (z : TangentSpace T q) :
      evalForm q (fun _ => z) (α i j) = connectionForm C b q i j (I q z) := by
    have h := congrArg (fun m : Matrix (Fin r) (Fin r) ℝ => m i j) (hmat q z)
    change _ = connectionMatrix C b q (I q z) i j
    calc
      _ = ∑ k, B (V k) i j * evalForm (σ q) (fun _ => J q z) (ω.form k) :=
        eval_weighted_pullback σ hσ ω.form (fun k => B (V k) i j) q (fun _ => z)
      _ = Q q z i j := by
        have he : Q q z =
            ∑ k, evalForm (σ q) (fun _ => J q z) (ω.form k) • B (V k) := by
          change B (principalOneForm D ω.form (σ q) (J q z)) = _
          rw [oneForm_coordinates, eval_coordinates (principalLieCoordinates L), map_sum]
          simp only [map_smul]
          rfl
        rw [he, Matrix.sum_apply]
        apply Finset.sum_congr rfl
        intro k _
        rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
      _ = _ := h.symm
  let W := representationDifferential ρ
    (principalFormEval D (principalCurvature D ω) (σ p) ![J p x,J p y])
  have hcurv (i j : Fin r) :
      (b.basis p).equivFun (K.val p.val (I p x) (I p y) (b.basis p j)) i =
        modelMatrix e W i j := by
    obtain ⟨f, g, hf, hg, hd⟩ := d_eval_one (α i j) XX YY
    have hf' : f.val = fun q => connectionForm C b q i j (X.val q.val) :=
      funext fun q => by rw [hf, hα, hXX]
    have hg' : g.val = fun q => connectionForm C b q i j (Y.val q.val) :=
      funext fun q => by rw [hg, hα, hYY]
    have hD := hd p
    have dg := Geo0702.Holonomy.Induced.derivative_totalize U hU hι g p (XX.val p)
    have df := Geo0702.Holonomy.Induced.derivative_totalize U hU hι f p (YY.val p)
    change scalarDerivative S (totalize g.val) p.val (I p (XX.val p)) = _ at dg
    change scalarDerivative S (totalize f.val) p.val (I p (YY.val p)) = _ at df
    rw [hg', hXX] at dg
    rw [hf', hYY] at df
    have hthird : evalForm p (fun _ => (bracket XX YY).val p) (α i j) =
        connectionForm C b p i j ((bracket X Y).val p.val) :=
      (hα i j p _).trans (congrArg (connectionForm C b p i j) (hbr p))
    have hderiv : evalForm p ![x,y] (exteriorDerivativeValue T 1 (α i j)) =
        scalarDerivative S (totalize (fun q => connectionForm C b q i j (Y.val q.val)))
          p.val (X.val p.val) -
        scalarDerivative S (totalize (fun q => connectionForm C b q i j (X.val q.val)))
          p.val (Y.val p.val) - connectionForm C b p i j ((bracket X Y).val p.val) := by
      calc
        _ = evalForm p ![XX.val p, YY.val p] (exteriorDerivativeValue T 1 (α i j)) :=
          congrArg (fun z => evalForm p ![z, y] (exteriorDerivativeValue T 1 (α i j))) hxp.symm
            |>.trans (congrArg (fun z => evalForm p ![XX.val p, z]
              (exteriorDerivativeValue T 1 (α i j))) hyp.symm)
        _ = _ := hD.trans (congrArg₂ (· - ·)
          (congrArg₂ (· - ·) dg.symm df.symm) hthird)
    have hc := Geo0702.BundleCurvature.frame_formula C K hK b X Y p i j
    dsimp only at hc
    rw [← hderiv, hX, hY] at hc
    have hm := congrArg (fun m : Matrix (Fin r) (Fin r) ℝ => m i j)
      (principal_matrix_curvature e ω ρ (σ p) (J p x) (J p y))
    change modelMatrix e W i j = _ at hm
    refine hc.trans (Eq.trans ?_ hm.symm)
    have hdα : evalForm p ![x,y] (exteriorDerivativeValue T 1 (α i j)) =
        (∑ k, evalForm (σ p) ![J p x,J p y] (exteriorDerivativeValue _ 1 (ω.form k)) •
          B (V k)) i j := by
      have h : exteriorDerivativeValue T 1 (α i j) =
          ∑ k, B (V k) i j • pullbackValue σ hσ 2 (exteriorDerivativeValue _ 1 (ω.form k)) := by
        change exteriorDerivativeValue T 1 (∑ k, B (V k) i j • pullbackValue σ hσ 1 (ω.form k)) = _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [map_smul, d_pullback]
      rw [h, eval_weighted_pullback, Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.smul_apply, smul_eq_mul]
      have hvec : (fun l => J p (![x,y] l)) = ![J p x,J p y] := by
        funext l
        fin_cases l <;> rfl
      change B (V k) i j * evalForm (σ p) (fun l => J p (![x,y] l)) _ = _
      rw [hvec, mul_comm]
    exact congrArg₂ (· + ·) hdα (commutator_entry
      (hmat p x) (hmat p y) i j)
  obtain ⟨f, hf⟩ := exists_representative_equiv A ρ hρ (σ p)
  let m := f.trans (cast_fiber_equiv (hπ p))
  have hm (z : F) : m z = (hπ p ▸ representative A (σ p) z) := by
    change cast_fiber_equiv (hπ p) (f z) = _
    rw [cast_fiber_equiv_apply, hf]
  have hbp : (modelBasis e).map m = b.basis p := by
    apply Module.Basis.eq_of_apply_eq
    intro j
    rw [Module.Basis.map_apply, hm, b.basis_eq, hb]
    rfl
  let U₀ : Module.End ℝ F :=
    m.symm.toLinearMap.comp ((K.val p.val (I p x) (I p y)).comp m.toLinearMap)
  have hU₀ : U₀ = W := by
    apply (modelMatrix e).injective
    ext i j
    change LinearMap.toMatrix (modelBasis e) (modelBasis e) U₀ i j = _
    rw [LinearMap.toMatrix_apply, ← Module.Basis.equivFun_apply, ← hcurv]
    rw [← hbp, Module.Basis.map_equivFun, Module.Basis.map_apply]
    rfl
  have hv := congrArg (fun g : Module.End ℝ F => m (g v)) hU₀
  change m (m.symm (K.val p.val (I p x) (I p y) (m v))) = m (W v) at hv
  rw [m.apply_symm_apply, hm, hm] at hv
  exact hv

end Principal

end Geo0702.Holonomy.InducedCurvature
