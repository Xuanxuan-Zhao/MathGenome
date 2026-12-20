import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.FrameCurvature
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Horizontal
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.BundleCurvature
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.InvariantExteriorFormula

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

noncomputable section

namespace Geo0702.Holonomy.FrameCurvature

open Bundle Set Filter Matrix
open _root_.SmoothManifolds (ModelKind differential differential_spec)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.BundleMetricData _root_.SmoothManifolds.BundleOperationsData
open _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.FrameData (VectorSmoothAt totalize totalize_of_mem)
open _root_.SmoothManifolds.LieBracketData (LieGroupStructure BracketOperation)
open _root_.SmoothManifolds.ExteriorData (evaluate fieldWedge)
open P202.ConnectionData P202.TorsionMetricData
open Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat dim)
open Specs.Geo0702.Core.BundleCurvature (Tensor Represents FrameFormula)
open Specs.Geo0702.Holonomy.Horizontal
open Geo0702.FrameData
open scoped Topology Matrix

universe u v

abbrev curvatureMatrix := @Specs.Geo0702.Holonomy.FrameCurvature.curvatureMatrix
abbrev verticalPart := @Specs.Geo0702.Holonomy.FrameCurvature.verticalPart

section Exterior

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

private def formField (K : CotangentBundle S) (X : Field S) :
    SmoothManifolds.VectorFieldData.SmoothField K.tangent := by
  let B := P202.MetricData.tangentStructure S
  letI := B.topology
  exact ⟨X.val, fun p => @SmoothManifolds.manifoldContDiffAt_comp
    n (n+n) (n+n) a a a M _ _ _ B.topology K.tangent.topology ⊤
    S.smoothStructure.val B.smoothAtlas K.tangent.smoothAtlas
    B.manifold.smoothStructure.property.1.1
    (fun q => ⟨q, X.val q⟩) id p
    ((originalField S X).smooth p)
    (SmoothManifolds.TangentBundle.identity_smooth S B K.tangent ⟨p, X.val p⟩)⟩

private theorem formField_bracket (K : CotangentBundle S)
    (b : SmoothManifolds.VectorFieldData.SmoothField K.tangent →
      SmoothManifolds.VectorFieldData.SmoothField K.tangent →
      SmoothManifolds.VectorFieldData.SmoothField K.tangent)
    (hb : BracketOperation b) (X Y : Field S) (p : M) :
    (b (formField K X) (formField K Y)).val p = (bracket X Y).val p := by
  refine SmoothManifolds.LieBrackets.tangent_ext_global p fun g => ?_
  have hr (W : Field S) :
      SmoothManifolds.VectorFieldData.Represents (formField K W) (act S W) :=
    SmoothManifolds.VectorFields.derivationOfField_represents S
      (P202.MetricData.tangentStructure S) (originalField S W)
  calc
    _ = ((⁅act S X, act S Y⁆) g).val p :=
      SmoothManifolds.LieBrackets.represents_eval
        (hb (formField K X) (formField K Y) (act S X) (act S Y) (hr X) (hr Y)) p g
    _ = (act S (bracket X Y) g).val p :=
      (P202.Geometry.LeviCivita.bracket_action X Y g p).symm
    _ = _ := P202.Geometry.ConnectionForms.act_apply _ _ _

private theorem exteriorDerivative_horizontal_field
    (K : CotangentBundle S) (B₁ : SmoothManifolds.ExteriorData.FormBundle K 1)
    (α : SmoothManifolds.ExteriorData.Field S 1)
    (η : SmoothManifolds.ExteriorData.Field S 2)
    (hα : SmoothManifolds.ExteriorData.IsForm B₁ α)
    (hη : SmoothManifolds.ExteriorDerivativeData.HasExteriorDerivative K α η)
    (X Y : Field S)
    (hX : ∀ p, evaluate (TangentSpace S p) 1 (α p) (fun _ => X.val p) = 0)
    (hY : ∀ p, evaluate (TangentSpace S p) 1 (α p) (fun _ => Y.val p) = 0)
    (p : M) :
    evaluate (TangentSpace S p) 2 (η p) ![X.val p, Y.val p] =
      -evaluate (TangentSpace S p) 1 (α p) (fun _ => (bracket X Y).val p) := by
  let hb := SmoothManifolds.LieBrackets.bracket_exists S K.tangent
  let b := hb.choose
  let Z : Fin 2 → SmoothManifolds.VectorFieldData.SmoothField K.tangent :=
    ![formField K X, formField K Y]
  obtain ⟨f, hf, hval, he⟩ :=
    SmoothManifolds.InvariantExteriorFormulaResults.invariant_positive K 0
      B₁ α η hα hη b hb.choose_spec.1 Z
  have hzero (i : Fin 2) : f i = 0 := by
    funext q
    rw [hval]
    fin_cases i
    · have htu : (0 : Fin 2).removeNth (fun j => (Z j).val q) = fun _ => Y.val q := by
        funext j
        fin_cases j
        rfl
      change evaluate (TangentSpace S q) 1 (α q)
        ((0 : Fin 2).removeNth (fun j => (Z j).val q)) = 0
      exact (congrArg (evaluate (TangentSpace S q) 1 (α q)) htu).trans (hY q)
    · have htu : (1 : Fin 2).removeNth (fun j => (Z j).val q) = fun _ => X.val q := by
        funext j
        fin_cases j
        rfl
      change evaluate (TangentSpace S q) 1 (α q)
        ((1 : Fin 2).removeNth (fun j => (Z j).val q)) = 0
      exact (congrArg (evaluate (TangentSpace S q) 1 (α q)) htu).trans (hX q)
  have hd (i : Fin 2) :
      ((Z i).val p).val (SmoothManifolds.CovectorData.functionGerm S (f i) (hf i) p) = 0 := by
    have hz : SmoothManifolds.CovectorData.functionGerm S (f i) (hf i) p = 0 := by
      apply Subtype.ext
      change Filter.Germ.ofFun (f i) = Filter.Germ.ofFun (0 : M → ℝ)
      rw [hzero i]
    rw [hz, map_zero]
  have hbr : (b (Z 0) (Z 1)).val p = (bracket X Y).val p :=
    formField_bracket K b hb.choose_spec.1 X Y p
  have hv : (fun j : Fin 2 => (Z j).val p) = ![X.val p, Y.val p] := by
    funext j
    fin_cases j <;> rfl
  rw [← hv]
  rw [he p]
  simp only [hd, mul_zero, Finset.sum_const_zero, zero_add]
  let term (i j : Fin 1) : ℝ :=
    (-1 : ℝ) ^ (i.val + j.val + 1) * evaluate (TangentSpace S p) 1 (α p)
      (Matrix.vecCons ((b (Z i.castSucc) (Z j.succ)).val p)
        (j.removeNth (i.castSucc.removeNth fun l => (Z l).val p)))
  change (∑ i : Fin 1, ∑ j ∈ Finset.Ici i, term i j) = _
  have hi : Finset.Ici (0 : Fin 1) = Finset.univ := by ext i; simp
  rw [Fin.sum_univ_one, hi, Fin.sum_univ_one]
  dsimp only [term]
  have hb0 : (b (Z ((0 : Fin 1).castSucc)) (Z ((0 : Fin 1).succ))).val p =
      (bracket X Y).val p := hbr
  rw [hb0]
  have ht : Matrix.vecCons ((bracket X Y).val p)
      ((0 : Fin 1).removeNth ((0 : Fin 1).castSucc.removeNth fun l => (Z l).val p)) =
      (fun _ : Fin 1 => (bracket X Y).val p) := by
    funext l
    fin_cases l
    rfl
  rw [ht]
  change (-1 : ℝ) ^ 1 * evaluate (TangentSpace S p) 1 (α p)
    (fun _ => (bracket X Y).val p) = _
  rw [pow_one, neg_one_mul]

private theorem exteriorDerivative_horizontal
    (α : smoothFormValue S 1) (X Y : Field S)
    (hX : ∀ p, evaluate (TangentSpace S p) 1 (α.val p) (fun _ => X.val p) = 0)
    (hY : ∀ p, evaluate (TangentSpace S p) 1 (α.val p) (fun _ => Y.val p) = 0)
    (p : M) :
    evaluate (TangentSpace S p) 2 ((exteriorDerivativeValue S 1 α).val p)
      ![X.val p, Y.val p] =
      -evaluate (TangentSpace S p) 1 (α.val p) (fun _ => (bracket X Y).val p) := by
  let K := cotangentValue S
  let D := (canonicalCalculusValue S).val
  have hα := (D.mem_forms 1 α.val).mp α.property
  exact exteriorDerivative_horizontal_field K (formBundleValue S 1) α.val
    (D.D 1 α.val) hα (D.coordinates 1 α.val hα) X Y hX hY p

end Exterior
section Principal

variable {n d : ℕ} {a : ModelKind} {M P G : Type u}
  [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G] [Group G]
  {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G}
  {H : LieGroupStructure L}

private theorem wedge_evaluate_fiber {V : Type u} [AddCommGroup V] [Module ℝ V]
    (α β : SmoothManifolds.ExteriorData.Fiber V 1) (x y : V) :
    evaluate V 2 (exteriorPower.wedge ℝ (Module.Dual ℝ V) 1 1 α β) ![x, y] =
      evaluate V 1 α (fun _ => x) * evaluate V 1 β (fun _ => y) -
        evaluate V 1 α (fun _ => y) * evaluate V 1 β (fun _ => x) := by
  let e := exteriorPower.oneEquiv ℝ (Module.Dual ℝ V)
  have he : exteriorPower.wedge ℝ (Module.Dual ℝ V) 1 1 (α) (β) =
      exteriorPower.ιMulti ℝ 2 ![e (α), e (β)] := by
    conv_lhs =>
      rw [← e.symm_apply_apply (α), ← e.symm_apply_apply (β)]
    dsimp only [e]
    rw [exteriorPower.oneEquiv_symm_apply, exteriorPower.oneEquiv_symm_apply]
    exact (Geo06.ExteriorAlgebra.wedge_decomposable V 1 1
      (fun _ => e (α)) (fun _ => e (β))).trans
      (congrArg (exteriorPower.ιMulti ℝ 2) (by
        funext j
        fin_cases j <;> rfl))
  rw [he]
  have hd := Geo06.ExteriorAlgebra.determinant_normalization V 2
    ![e (α), e (β)] ![x, y]
  change evaluate V 2 _ _ = _ at hd
  rw [hd, Matrix.det_fin_two]
  simp only [SmoothManifolds.CartanResults.evaluate_degree_one, Matrix.of_apply]
  rfl

private def evaluateAt {V : Type u} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (x : Fin k → V) : AlternatingMap ℝ V ℝ (Fin k) →ₗ[ℝ] ℝ where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem curvature_horizontal_bracket (D : SmoothPrincipalBundle S L H P)
    (ω : PrincipalConnection D) (X Y : Field D.totalManifold)
    (hX : ∀ p, principalOneForm D ω.form p (X.val p) = 0)
    (hY : ∀ p, principalOneForm D ω.form p (Y.val p) = 0) (p : P) :
    principalFormEval D (principalCurvature D ω) p ![X.val p, Y.val p] =
      -principalOneForm D ω.form p ((bracket X Y).val p) := by
  have hz (Z : Field D.totalManifold)
      (hZ : ∀ p, principalOneForm D ω.form p (Z.val p) = 0) (i : Fin d) (q : P) :
      evaluate (TangentSpace D.totalManifold q) 1 ((ω.form i).val q) (fun _ => Z.val q) = 0 := by
    have h := congrArg (fun z => principalLieCoordinates L z i) (hZ q)
    simpa only [Geo0702.principalOneForm_apply, Specs.Geo0702.Core.Principal.principalFormEval,
      LinearEquiv.apply_symm_apply, map_zero, Pi.zero_apply] using h
  apply (principalLieCoordinates L).injective
  ext i
  change principalLieCoordinates L _ i =
    principalLieCoordinates L (-(principalOneForm D ω.form p ((bracket X Y).val p))) i
  have hn (z : PrincipalLieAlgebra L) :
      principalLieCoordinates L (-z) = -principalLieCoordinates L z :=
    (principalLieCoordinates L).map_neg z
  rw [hn, Geo0702.principalOneForm_apply]
  simp only [Specs.Geo0702.Core.Principal.principalFormEval, LinearEquiv.apply_symm_apply,
    Pi.neg_apply]
  let T := D.totalManifold
  let K := (canonicalCalculusValue T).val
  let ev : smoothFormValue T 2 →ₗ[ℝ] ℝ :=
    (evaluateAt ![X.val p, Y.val p]).comp
      ((evaluate (TangentSpace T p) 2).comp ((LinearMap.proj p).comp (K.forms 2).subtype))
  change ev (exteriorDerivativeValue D.totalManifold 1 (ω.form i) +
    (1 / 2 : ℝ) • connectionFormBracket D ω i) = _
  have hd : ev (exteriorDerivativeValue D.totalManifold 1 (ω.form i)) =
      -evaluate (TangentSpace D.totalManifold p) 1 ((ω.form i).val p)
        (fun _ => (bracket X Y).val p) :=
    exteriorDerivative_horizontal (ω.form i) X Y (hz X hX i) (hz Y hY i) p
  have hw : ev (connectionFormBracket D ω i) = 0 := by
    change ev (∑ j : Fin d, ∑ k : Fin d,
      (principalLieCoordinates L (principalLieBracket H
        ((principalLieCoordinates L).symm (Pi.single j 1))
        ((principalLieCoordinates L).symm (Pi.single k 1))) i) •
          wedgeValue (ω.form j) (ω.form k)) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [ev.map_smul]
    have hwedge : ev (wedgeValue (ω.form j) (ω.form k)) = 0 := by
      change evaluate (TangentSpace D.totalManifold p) 2
        ((wedgeValue (ω.form j) (ω.form k)).val p) ![X.val p, Y.val p] = 0
      change evaluate (TangentSpace D.totalManifold p) 2
        (exteriorPower.wedge ℝ (Module.Dual ℝ (TangentSpace D.totalManifold p)) 1 1
          ((ω.form j).val p) ((ω.form k).val p)) ![X.val p, Y.val p] = 0
      rw [wedge_evaluate_fiber, hz X hX j, hz Y hY j, zero_mul, zero_mul, sub_zero]
    rw [hwedge, smul_zero]
  rw [ev.map_add, ev.map_smul, hd, hw, smul_zero, add_zero]

end Principal

section ScalarCalculus

open P202.Geometry.ScalarCalculus (scalarDerivative_congr scalarGerm_val vectorSmooth_mul)
open P202.Geometry.ConnectionForms (scalarDerivative_global)
open P202.Geometry.LeviCivita (bracket_action)

variable {n m : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold m b N}

private theorem derivative_comp {f : M → N} (hf : IsSmoothMap S T f)
    {g : N → ℝ} {p : M} (hg : VectorSmoothAt T.smoothStructure.val g (f p))
    (v : TangentSpace S p) :
    scalarDerivative S (g ∘ f) p v =
      scalarDerivative T g (f p) (differential S T f hf p v) :=
  ((differential_spec S T f hf p) v (scalarGerm T g (f p))
    (scalarGerm S (g ∘ f) p) g (scalarGerm_val hg).symm
    (scalarGerm_val (hg.comp T.smoothStructure.property.1.1 (hf p))).symm).symm

private theorem scalarBracket (f : M → ℝ) (p : M)
    (hf : VectorSmoothAt S.smoothStructure.val f p) (X Y : Field S) :
    scalarDerivative S f p ((bracket X Y).val p) =
      scalarDerivative S (fun q => scalarDerivative S f q (Y.val q)) p (X.val p) -
      scalarDerivative S (fun q => scalarDerivative S f q (X.val q)) p (Y.val p) := by
  obtain ⟨g, hg, he⟩ := SmoothManifolds.exists_global_representative S p f
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr hf)
  let g' : GlobalSmooth S := ⟨g, (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mpr hg⟩
  have h (Z W : Field S) :
      scalarDerivative S (act S Z g').val p (W.val p) =
        scalarDerivative S (fun q => scalarDerivative S f q (Z.val q)) p (W.val p) := by
    apply scalarDerivative_congr
      ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
        ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp (act S Z g').property p))
    filter_upwards [he.eventuallyEq_nhds] with q hq
    rw [← scalarDerivative_global]
    have hq' : g'.val =ᶠ[𝓝 q] f := hq
    exact scalarDerivative_congr
      ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (hg q)) hq' (Z.val q)
  have he' : f =ᶠ[𝓝 p] g'.val := he.symm
  rw [← h Y X, ← h X Y, scalarDerivative_congr hf he',
    scalarDerivative_global, scalarDerivative_global, scalarDerivative_global,
    bracket_action]

private def matrixDerivative {r : ℕ} (α : M → Mat r) (p : M)
    (v : TangentSpace S p) : Mat r :=
  fun i j => scalarDerivative S (fun q => α q i j) p v

private theorem matrixDerivative_mul {r : ℕ} (α β : M → Mat r) (p : M)
    (hα : ∀ i j, VectorSmoothAt S.smoothStructure.val (fun q => α q i j) p)
    (hβ : ∀ i j, VectorSmoothAt S.smoothStructure.val (fun q => β q i j) p)
    (v : TangentSpace S p) :
    matrixDerivative (fun q => α q * β q) p v =
      α p * matrixDerivative β p v + matrixDerivative α p v * β p := by
  ext i j
  exact FrameConnectionForm.scalarDerivative_matrix_mul α β hα hβ v i j

private theorem matrixDerivative_neg {r : ℕ} (α : M → Mat r) (p : M)
    (hα : ∀ i j, VectorSmoothAt S.smoothStructure.val (fun q => α q i j) p)
    (v : TangentSpace S p) :
    matrixDerivative (fun q => -α q) p v = -matrixDerivative α p v := by
  ext i j
  change v.val (scalarGerm S (fun q => -(α q i j)) p) =
    -(v.val (scalarGerm S (fun q => α q i j) p))
  rw [← map_neg]
  congr 1
  apply Subtype.ext
  change (scalarGerm S (fun q => -(α q i j)) p).val =
    -(scalarGerm S (fun q => α q i j) p).val
  rw [scalarGerm_val (hα i j), scalarGerm_val ((hα i j).postcomp contDiff_neg)]
  rfl

end ScalarCalculus

section Comparison

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {G : Type u} [Group G] [TopologicalSpace G]
  {L : SmoothManifold (dim r) .euclidean G} {H : LieGroupStructure L}
  {A : G → Mat r} {carrier : FrameTotal g → Prop}
  {F : FramePrincipal A g carrier L H} {C : Connection B}

local notation "P" => {p : FrameTotal g // carrier p}

open Specs.Geo0702.Holonomy.FrameCurvature (HorizontalCurvature VerticalBracket)

private def liftField (ω : FrameConnection F C) (X : Field S) :
    letI := F.topology
    Field F.bundle.totalManifold := by
  letI := F.topology
  let V : Set M := Set.univ
  let hV : IsOpen V := isOpen_univ
  let X' := restrictGlobalSection X V hV
  refine ⟨fun p => (ω.horizontalLift p (X.val (F.bundle.proj p))).val, ?_⟩
  have h := (SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞)
    F.bundle.totalManifold.smoothStructure.val
    (tangentBundle F.bundle.totalManifold).totalManifold.smoothStructure.val
    (fun p => (⟨p, (ω.horizontalLift p (X.val (F.bundle.proj p))).val⟩ :
      TotalSpace (Euclidean (n + dim r)) (TangentSpace F.bundle.totalManifold)))
    (F.bundle.proj ⁻¹' V) (hV.preimage F.bundle.continuous_proj)).mpr
    (ω.horizontalLift_smooth X')
  exact fun p => h p (Set.mem_univ _)

private theorem verticalBracket (ω : FrameConnection F C) : VerticalBracket ω := by
  letI := F.topology
  intro X Y Xh Yh hX hY p
  have hx q : principalOneForm F.bundle ω.connection.form q (Xh.val q) = 0 :=
    (hX q).symm ▸ (ω.horizontalLift q (X.val (F.bundle.proj q))).property
  have hy q : principalOneForm F.bundle ω.connection.form q (Yh.val q) = 0 :=
    (hY q).symm ▸ (ω.horizontalLift q (Y.val (F.bundle.proj q))).property
  change principalFundamental F.bundle p
    (principalOneForm F.bundle ω.connection.form p ((bracket Xh Yh).val p)) = _
  have h := curvature_horizontal_bracket F.bundle ω.connection Xh Yh hx hy p
  exact congrArg (principalFundamental F.bundle p) (Eq.symm (by
    calc
      -principalFormEval F.bundle (principalCurvature F.bundle ω.connection)
          p ![Xh.val p, Yh.val p] =
        -(-principalOneForm F.bundle ω.connection.form p ((bracket Xh Yh).val p)) :=
          congrArg Neg.neg h
      _ = _ := @neg_neg (TangentSpace L (1 : G)) _
        (principalOneForm F.bundle ω.connection.form p ((bracket Xh Yh).val p))))

open P202.Geometry.ScalarCalculus (scalarDerivative_congr vectorSmooth_mul)

private theorem connectionEvaluation_smooth {U : Set M} {hU : IsOpen U}
    (e : LocalFrame B U hU) (X : Field S) (p : U) (i j : Fin r) :
    VectorSmoothAt S.smoothStructure.val
      (totalize (fun q : U => connectionMatrix C e q (X.val q.val) i j)) p.val := by
  let K : CotangentBundle S :=
    ⟨P202.MetricData.tangentStructure S, P202.MetricData.tangentRealization S, cotangentDual S⟩
  let α := SmoothManifolds.SectionExtension.totalSection
    (E := fun p => Module.Dual ℝ (TangentSpace S p)) (fun q : U => connectionForm C e q i j)
  have h := SmoothManifolds.Covectors.evaluation_smoothAt S K id α X.val p.val
    (SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) _ S.smoothStructure.property.1)
    (P202.Geometry.ConnectionForms.connectionForm_smooth B C hU e i j p.val p.property)
    ((originalField S X).smooth p.val)
  apply h.congr
  filter_upwards [hU.mem_nhds p.property] with q hq
  rw [totalize_of_mem _ q hq]
  exact congrArg (fun t : Module.Dual ℝ (TangentSpace S q) => t (X.val q))
    (SmoothManifolds.SectionExtension.totalSection_of_mem _ q hq)

private theorem horizontalGauge (ω : FrameConnection F C)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h)
    {U : Set M} {hU : IsOpen U} (e : LocalFrame B U hU)
    (he : ∀ x : U, ∀ i j, g.form x.val (e.basis x i) (e.basis x j) =
      if i = j then 1 else 0) :
    letI := F.topology
    ∀ (p : ↥(F.bundle.proj ⁻¹' U)) (X Y : Field S) (Xh Yh : Field F.bundle.totalManifold),
    (∀ q, Xh.val q = (ω.horizontalLift q (X.val (F.bundle.proj q))).val) →
    (∀ q, Yh.val q = (ω.horizontalLift q (Y.val (F.bundle.proj q))).val) →
    let x : U := ⟨F.bundle.proj p.val, p.property⟩
    let BZ := fun Z : Field S => fun q : M => Matrix.of (fun i j =>
      totalize (fun t : U => connectionMatrix C e t (Z.val t.val) i j) q)
    let K := matrixDerivative (BZ Y) x.val (X.val x.val) -
      matrixDerivative (BZ X) x.val (Y.val x.val) - BZ (bracket X Y) x.val +
      BZ X x.val * BZ Y x.val - BZ Y x.val * BZ X x.val
    curvatureMatrix ω p.val (Xh.val p.val) (Yh.val p.val) =
      (frameCoordinates F e p)ᵀ * K * frameCoordinates F e p := by
  letI := F.topology
  intro p X Y Xh Yh hX hY x BZ K
  let T := F.bundle.totalManifold
  let proj := F.bundle.proj
  let a : P → Mat r := fun q => Matrix.of (fun i j =>
    totalize (fun z : ↥(proj ⁻¹' U) => frameCoordinates F e z i j) q)
  let AZ := fun Z : Field S => BZ Z ∘ proj
  have ha (q : ↥(proj ⁻¹' U)) : a q.val = frameCoordinates F e q := by
    ext i j
    exact totalize_of_mem (U := proj ⁻¹' U)
      (fun z => frameCoordinates F e z i j) q.val q.property
  have hb (Z : Field S) (q : U) : BZ Z q.val = connectionMatrix C e q (Z.val q.val) := by
    ext i j
    exact totalize_of_mem (U := U) (fun t => connectionMatrix C e t (Z.val t.val) i j)
      q.val q.property
  have has (i j : Fin r) : VectorSmoothAt T.smoothStructure.val (fun q => a q i j) p.val :=
    FrameConnectionForm.frameCoordinates_smoothAt F hA e p i j
  have hbs (Z : Field S) (i j : Fin r) :
      VectorSmoothAt S.smoothStructure.val (fun q => BZ Z q i j) x.val :=
    connectionEvaluation_smooth e Z x i j
  have hAs (Z : Field S) (i j : Fin r) :
      VectorSmoothAt T.smoothStructure.val (fun q => AZ Z q i j) p.val :=
    (hbs Z i j).comp (g := proj) S.smoothStructure.property.1.1 (F.bundle.smooth_proj p.val)
  have hder (q : ↥(proj ⁻¹' U)) (v : TangentSpace T q.val) :
      matrixDerivative a q.val v = frameCoordinateDerivative F e q v := rfl
  have hhor (Z : Field S) (Zh : Field T)
      (hZ : ∀ q, Zh.val q = (ω.horizontalLift q (Z.val (proj q))).val)
      (q : ↥(proj ⁻¹' U)) :
      matrixDerivative a q.val (Zh.val q.val) = -(AZ Z q.val * a q.val) := by
    have hz : principalOneForm F.bundle ω.connection.form q.val (Zh.val q.val) = 0 :=
      (hZ q.val).symm ▸ (ω.horizontalLift q.val (Z.val (proj q.val))).property
    have h := ω.local_formula e he q (Zh.val q.val)
    rw [hz, map_zero, Submodule.coe_zero, hZ q.val, ω.horizontalLift_projects] at h
    have horth := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp
      (FrameConnectionForm.frameCoordinates_orthogonal F e he q)
    have hm := congrArg (frameCoordinates F e q * ·) h
    have hmul (B D : Mat r) :
        frameCoordinates F e q * ((frameCoordinates F e q)ᵀ * B * frameCoordinates F e q +
          (frameCoordinates F e q)ᵀ * D) = B * frameCoordinates F e q + D := by
      rw [mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc (frameCoordinates F e q)
        (frameCoordinates F e q)ᵀ B, horth, one_mul, ← Matrix.mul_assoc, horth, one_mul]
    rw [mul_zero, hmul] at hm
    rw [hder, ha, show AZ Z q.val = _ from hb Z ⟨proj q.val, q.property⟩, hZ q.val]
    exact eq_neg_of_add_eq_zero_right hm.symm
  have hchain (Z W : Field S) (Wh : Field T)
      (hW : ∀ q, Wh.val q = (ω.horizontalLift q (W.val (proj q))).val) :
      matrixDerivative (AZ Z) p.val (Wh.val p.val) =
        matrixDerivative (BZ Z) x.val (W.val x.val) := by
    ext i j
    change scalarDerivative T ((fun q => BZ Z q i j) ∘ proj) p.val (Wh.val p.val) = _
    rw [derivative_comp F.bundle.smooth_proj (hbs Z i j)]
    change scalarDerivative S _ x.val (projectionDifferential F p.val (Wh.val p.val)) = _
    rw [hW p.val, ω.horizontalLift_projects]
    rfl
  have hcomm (Z W : Field S) (Zh Wh : Field T)
      (hZ : ∀ q, Zh.val q = (ω.horizontalLift q (Z.val (proj q))).val)
      (hW : ∀ q, Wh.val q = (ω.horizontalLift q (W.val (proj q))).val) :
      matrixDerivative (fun q => matrixDerivative a q (Wh.val q)) p.val (Zh.val p.val) =
        -(AZ W p.val * matrixDerivative a p.val (Zh.val p.val) +
          matrixDerivative (AZ W) p.val (Zh.val p.val) * a p.val) := by
    rw [← matrixDerivative_mul _ _ _ (hAs W) has, ← matrixDerivative_neg]
    · ext i j
      apply Eq.symm
      apply scalarDerivative_congr
        ((VectorSmoothAt.sum fun k => vectorSmooth_mul (hAs W i k) (has k j)).postcomp
          contDiff_neg)
      filter_upwards [(hU.preimage F.bundle.continuous_proj).mem_nhds p.property] with q hq
      exact (congrArg (fun m : Mat r => m i j) (hhor W Wh hW ⟨q, hq⟩)).symm
    · intro i j
      exact VectorSmoothAt.sum fun k => vectorSmooth_mul (hAs W i k) (has k j)
  have hbrDiff :
      matrixDerivative a p.val ((bracket Xh Yh).val p.val) =
        (-(matrixDerivative (BZ Y) x.val (X.val x.val) -
          matrixDerivative (BZ X) x.val (Y.val x.val) +
          BZ X x.val * BZ Y x.val - BZ Y x.val * BZ X x.val)) * a p.val := by
    have hd : matrixDerivative a p.val ((bracket Xh Yh).val p.val) =
        matrixDerivative (fun q => matrixDerivative a q (Yh.val q)) p.val (Xh.val p.val) -
        matrixDerivative (fun q => matrixDerivative a q (Xh.val q)) p.val (Yh.val p.val) := by
      ext i j
      exact scalarBracket _ _ (has i j) Xh Yh
    rw [hd, hcomm X Y Xh Yh hX hY, hcomm Y X Yh Xh hY hX,
      hchain Y X Xh hX, hchain X Y Yh hY, hhor X Xh hX p, hhor Y Yh hY p]
    change -(_ : Mat r) - _ = _
    simp only [AZ, Function.comp_apply]
    noncomm_ring
  have hproj : projectionDifferential F p.val ((bracket Xh Yh).val p.val) =
      (bracket X Y).val x.val := by
    apply P202.Geometry.LeviCivita.bracket_related_at proj F.bundle.smooth_proj
      (projectionDifferential F)
      (differential_spec T S proj F.bundle.smooth_proj) Xh Yh X Y
    · exact Eventually.of_forall fun q => by rw [hX q, ω.horizontalLift_projects]
    · exact Eventually.of_forall fun q => by rw [hY q, ω.horizontalLift_projects]
  have hx q : principalOneForm F.bundle ω.connection.form q (Xh.val q) = 0 :=
    (hX q).symm ▸ (ω.horizontalLift q (X.val (proj q))).property
  have hy q : principalOneForm F.bundle ω.connection.form q (Yh.val q) = 0 :=
    (hY q).symm ▸ (ω.horizontalLift q (Y.val (proj q))).property
  change (ω.lieMatrix (principalFormEval F.bundle (principalCurvature F.bundle ω.connection)
    p.val ![Xh.val p.val, Yh.val p.val]) : Mat r) = _
  have hΩ := curvature_horizontal_bracket F.bundle ω.connection Xh Yh hx hy p.val
  have hneg (v : TangentSpace L (1 : G)) :
      (ω.lieMatrix (-v) : Mat r) = -(ω.lieMatrix v : Mat r) :=
    congrArg (fun s : Specs.Geo0702.Core.OrthogonalGroup.Skew r => (s : Mat r))
      (ω.lieMatrix.map_neg v)
  rw [hΩ, hneg, ω.local_formula e he p, hproj, ← hder, hbrDiff, ha p,
    ← hb (bracket X Y) x]
  dsimp only [K]
  noncomm_ring


open private chartFrame_orthonormal evaluatedMetricFrame evaluatedMetricFrame_apply
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameConnectionForm

private theorem horizontalCurvature (ω : FrameConnection F C) (R : Tensor B)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h)
    (hR : Represents C R) : HorizontalCurvature ω R := by
  letI := F.topology
  intro p x y i j
  let T := F.bundle.totalManifold
  let proj := F.bundle.proj
  let c := Specs.Geo0702.Holonomy.FrameConnectionForm.chartAt F p
  let e := Specs.Geo0702.Holonomy.FrameConnectionForm.chartAt_frame F p
  have hc := (Specs.Geo0702.Holonomy.FrameConnectionForm.exists_chartFrame F p).choose_spec
  have he := chartFrame_orthonormal F c e hc.2.2.choose_spec
  let q : ↥(proj ⁻¹' c.baseSet) := ⟨p, hc.2.1⟩
  let z : c.baseSet := ⟨proj p, hc.2.1⟩
  obtain ⟨X, hX⟩ :=
    P202.Geometry.ConnectionForms.section_evaluation_surjective (B := tangentBundle S) (proj p) x
  obtain ⟨Y, hY⟩ :=
    P202.Geometry.ConnectionForms.section_evaluation_surjective (B := tangentBundle S) (proj p) y
  let Xh := liftField ω X
  let Yh := liftField ω Y
  have hg := horizontalGauge ω hA e he q X Y Xh Yh (fun _ => rfl) (fun _ => rfl)
  let Rz := R.val (proj p) (X.val (proj p)) (Y.val (proj p))
  let m : Mat r := Matrix.of (fun k l => (e.basis z).equivFun (Rz (e.basis z l)) k)
  let a := frameCoordinates F e q
  have hm : curvatureMatrix ω p (Xh.val p) (Yh.val p) = aᵀ * m * a := by
    rw [hg]
    congr 1
    congr 1
    ext k l
    have hf := Geo0702.BundleCurvature.frame_formula C R hR e X Y z k l
    let f (Z : Field S) (i j : Fin r) := fun t : c.baseSet =>
      connectionMatrix C e t (Z.val t.val) i j
    change scalarDerivative S (totalize (f Y k l)) z.val (X.val z.val) -
      scalarDerivative S (totalize (f X k l)) z.val (Y.val z.val) -
      totalize (f (bracket X Y) k l) z.val +
      ∑ h, totalize (f X k h) z.val * totalize (f Y h l) z.val -
      ∑ h, totalize (f Y k h) z.val * totalize (f X h l) z.val =
      (e.basis z).equivFun (Rz (e.basis z l)) k
    simp only [totalize_of_mem _ _ z.property]
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    exact hf.symm
  have hxe : Xh.val p = (ω.horizontalLift p x).val := by
    change (ω.horizontalLift p (X.val (proj p))).val = _
    rw [hX]
  have hye : Yh.val p = (ω.horizontalLift p y).val := by
    change (ω.horizontalLift p (Y.val (proj p))).val = _
    rw [hY]
  change curvatureMatrix ω p (ω.horizontalLift p x).val (ω.horizontalLift p y).val i j = _
  rw [← hxe, ← hye, hm]
  change _ = g.form (proj p) (R.val (proj p) x y (frameColumn F p j)) (frameColumn F p i)
  rw [← hX, ← hY]
  have hRz : (e.basis z).equivFun.toLinearMap.comp
      (Rz.comp (e.basis z).equivFun.symm.toLinearMap) = m.toLin' := by
    apply (Pi.basisFun ℝ (Fin r)).ext
    intro l
    rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, Matrix.toLin'_apply, Matrix.mulVec_single_one]
    have hb : (e.basis z).equivFun.symm (Pi.single l 1) = e.basis z l := by
      apply (e.basis z).equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      ext k
      simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
    rw [hb]
    rfl
  have hmap (v : Euclidean r) : (e.basis z).equivFun
      (Rz (evaluateFrame F p v)) = m *ᵥ (a *ᵥ v) := by
    rw [FrameConnectionForm.evaluateFrame_eq_mulVec F e q]
    exact congrArg (fun f : Euclidean r →ₗ[ℝ] Euclidean r => f (a *ᵥ v)) hRz
  have hback : Rz (frameColumn F p j) =
      evaluateFrame F p ((aᵀ * m * a) *ᵥ Pi.single j 1) := by
    apply (e.basis z).equivFun.injective
    change (e.basis z).equivFun (Rz (evaluateFrame F p (Pi.single j 1))) = _
    rw [hmap, FrameConnectionForm.evaluateFrame_eq_mulVec F e q, LinearEquiv.apply_symm_apply]
    have ha : a * aᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp
      (FrameConnectionForm.frameCoordinates_orthogonal F e he q)
    change m *ᵥ (a *ᵥ Pi.single j 1) = a *ᵥ ((aᵀ * m * a) *ᵥ Pi.single j 1)
    rw [mulVec_mulVec, mulVec_mulVec]
    have hmat : a * (aᵀ * m * a) = m * a := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ha, one_mul]
    rw [hmat]
  rw [hback]
  change _ = g.form (proj p) (evaluateFrame F p ((aᵀ * m * a) *ᵥ Pi.single j 1))
    (evaluateFrame F p (Pi.single i 1))
  rw [← evaluatedMetricFrame_apply F, ← evaluatedMetricFrame_apply F,
    (evaluatedMetricFrame F p).property, Matrix.mulVec_single_one, dotProduct_single]
  simp

theorem comparison : Specs.Geo0702.Holonomy.FrameCurvature.comparisonType.{u,v} := by
  intro n r a M _ S ι E _ _ _ B g G _ _ L H A carrier F C ω R hA hR
  exact ⟨horizontalCurvature ω R hA hR, verticalBracket ω,
    Geo0702.BundleCurvature.frame_formula C R hR⟩

end Comparison

open private exists_frameConnection from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Horizontal

theorem frameCurvature_exists : Specs.Geo0702.Holonomy.FrameCurvature.existsType.{u,v} := by
  intro n r a M _ S ι E _ _ _ B g C hC R hR
  let orthogonal := Geo0702.OrthogonalGroup.orthogonalAtlas r
  let specialOrthogonal := Geo0702.OrthogonalGroup.specialOrthogonalAtlas r
  obtain ⟨L, H, F, hd, hu, _, oriented⟩ :=
    Geo0702.Core.Frames.smoothFrameBundles g orthogonal specialOrthogonal
  letI := F.topology
  obtain ⟨J, hJ⟩ := FrameConnectionForm.orthogonalLiftedLieMatrix L hd hu
  have hs := FrameConnectionForm.cayleyLiftedMatrix_smoothAt orthogonal hd
  obtain ⟨conn, hEval⟩ := exists_frameConnection F C hC hs
    (fun _ _ => rfl) (fun _ => rfl) J hJ
  refine ⟨L, H, F, conn, horizontalCurvature conn R hs hR, verticalBracket conn, ?_⟩
  intro o
  obtain ⟨L₀, H₀, F₀, hd₀, hu₀, hi, _⟩ := oriented o
  letI := F₀.topology
  obtain ⟨J₀, hJ₀⟩ := FrameConnectionForm.specialOrthogonalLiftedLieMatrix L₀ hd₀ hu₀
  have hs₀ := FrameConnectionForm.cayleyLiftedMatrix_smoothAt specialOrthogonal hd₀
  obtain ⟨conn₀, hEval₀⟩ := exists_frameConnection F₀ C hC hs₀
    (fun _ _ => rfl) (fun _ => rfl) J₀ hJ₀
  refine ⟨L₀, H₀, F₀, conn₀, horizontalCurvature conn₀ R hs₀ hR,
    verticalBracket conn₀, hi, ?_⟩
  intro p w
  rw [hEval₀, hEval]
  exact (FrameConnectionForm.matrixConnectionForm_positiveFrames C o F F₀ hd hd₀ hi p w).symm

end Geo0702.Holonomy.FrameCurvature
