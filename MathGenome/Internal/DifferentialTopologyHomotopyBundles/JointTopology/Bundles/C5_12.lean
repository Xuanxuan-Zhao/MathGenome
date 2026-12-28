import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BChernFlagLines
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BInduced
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BChernDiagonalLie
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSmoothFrames
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_16
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C5_12

noncomputable section
namespace JointTopology.Bundles.FlatObstructions
open Frames FrameEquivalence SmoothFrames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
open Specs.Geo0702.Euler.DeRhamBridge (comparisonValue)
open FormData InvariantData
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
universe u v

private theorem castZero {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    {S : Manifold n .euclidean M} (e : k = l) :
    cast (congrArg (smoothFormValue S) e) 0 = 0 := by subst l; rfl

private theorem wedgeZero {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : Manifold n .euclidean M} (hk : 0 < k) :
    wedgeProductValue (S := S) (fun _ : Fin k => 2) (fun _ => 0) = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    rw [wedgeProductValue]
    have h (l : ℕ) (a : smoothFormValue S l) : wedgeValue (0 : smoothFormValue S 2) a = 0 :=
      by
        apply Subtype.ext
        funext p
        exact LinearMap.congr_fun (map_zero (SmoothManifolds.ExteriorData.wedge (V := SmoothManifolds.TangentData.TangentSpace S p) (k := 2) (l := l))) (a.val p)
    rw [h]
    exact castZero (Fin.sum_univ_succ (fun _ : Fin (k+1) => 2)).symm

theorem flatCharacteristic {n d k : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G]
    [Group G] [TopologicalSpace P] {S : Manifold n .euclidean M}
    {L : Manifold d .euclidean G} {H : LieStructure L}
    {B : SmoothPrincipalBundle S L H P} {ω : PrincipalConnection B}
    (h : principalCurvature B ω = 0) (Q : homogeneous H k) (hk : 0 < k) :
    characteristicForm Q ω.form = 0 := by
  change localCurvature H ω.form = 0 at h
  unfold characteristicForm polarizedForm multilinearWedge
  simp only [h, Pi.zero_apply, wedgeZero hk, smul_zero, Finset.sum_const_zero]
  exact castZero (show (∑ _ : Fin k, (2:ℕ)) = 2*k by simp [Nat.mul_comm])

theorem flatForm {n d k : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G]
    [Group G] [TopologicalSpace P] {S : Manifold n .euclidean M}
    {L : Manifold d .euclidean G} {H : LieStructure L}
    {B : SmoothPrincipalBundle S L H P} {ω : PrincipalConnection B}
    (h : GaugeData.IsFlat B ω) (D : ChernWeil.Assignment B)
    (Q : homogeneous H k) (hk : 0 < k) : D.form k Q ω = 0 := by
  apply Subtype.ext
  apply ChernWeil.projectionInjective B
  change pullbackValue _ B.smooth_proj _ (D.form k Q ω).val = pullbackValue _ B.smooth_proj _ 0
  rw [D.projects,map_zero]
  exact flatCharacteristic (B := B) (ω := ω) h Q hk

theorem chern_conditional (cmp : NormalizedForms.comparisonType.{0,0}) : chernType := by
  rintro n X _ S V A ⟨r,C,m,P,t,B,J,hJ,ω,h⟩ μ F j hj
  obtain ⟨Q,hQ⟩ := (cmp.1 r C j).1
  obtain ⟨D⟩ := (ChernWeil.result B).1
  rw [← (cmp.1 r C j).2 Q hQ A m B J hJ ω D μ F,flatForm h D Q hj,map_zero,map_zero]

theorem euler_conditional (cmp : NormalizedForms.comparisonType.{u,v}) : eulerType.{u,v} := by
  obtain ⟨_,_,_,_,ev,od⟩ := cmp
  refine ⟨?_,od⟩
  intro n m M _ S ι E _ _ _ B hm g o C hC flat t ht F
  have h := (ev hm g o C hC).2.2 t ht F 0
  have hz : Specs.Geo0702.Euler.PfaffianAlgebra.IsEulerForm hm g o C hC 0 := by
    intro U hU e he
    rw [map_zero,localEulerFormValue,flat U hU e he]
    unfold eulerFormValue pfaffianValue polarizedPfaffianValue
    simp only [Matrix.zero_apply,wedgeZero hm,smul_zero,Finset.sum_const_zero]
    rw [castZero (show (∑ _ : Fin m, (2:ℕ)) = 2*m by simp [Nat.mul_comm]), smul_zero]
  rw [← h hz,map_zero,map_zero]

open P202Specs.CupProduct P202Specs.CohomologyPairs Geo0702.Cohomology.Spec

theorem firstPrimitive (cw : ChernWeil.resultType.{0}) (cmp : NormalizedForms.comparisonType.{0,0})
    {n : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    {S : Manifold n .euclidean X} {V : VBundle ℂ X} (A : Lift S V)
    (μ : NaturalCohomologyRing.{0,0} ℤ)
    (F : CoefficientMaps.{0,0} (Int.castRingHom ℝ).toAddMonoidHom)
    (hz : absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom F (TopCat.of X)
      2 (Characteristic.chern μ V 1) = 0)
    {r : ℕ} (C : ChernForm.Model r) (m : V.Metric) (B : Principal C S P)
    (J : Link (ChernForm.U r).subtype B.toPrincipalBundle V (some m))
    (hJ : Evaluates (B := B) A J) (ω : PrincipalConnection B)
    (Q : homogeneous C.H 1) (hQ : ChernForm.Normalized C 1 Q) :
    ∃ a : smoothFormValue S 1, exteriorDerivativeValue B.totalManifold 1
      (pullbackValue B.proj B.smooth_proj 1 a) = characteristicForm Q ω.form := by
  let D := (cw B).1.some
  have hc : deRhamClassValue S 2 (D.form 1 Q ω) = 0 := by
    apply (comparisonValue S 2).injective
    rw [map_zero]
    exact ((cmp.1 r C 1).2 Q hQ A m B J hJ ω D μ F).trans hz
  have ex : ∃ a : smoothFormValue S 1, exteriorDerivativeValue S 1 a = (D.form 1 Q ω).val :=
    (Geo06.DeRhamComplex.class_zero_iff_exact
      (canonicalCalculusValue S).val 2 (D.form 1 Q ω)).mp hc
  let a := ex.choose
  have ha := ex.choose_spec
  refine ⟨a,?_⟩
  have h := (Geo06.DeRhamComplex.pullback (canonicalCalculusValue B.totalManifold)
    (canonicalCalculusValue S) B.proj B.smooth_proj).comm 1 a
  exact h.symm.trans ((congrArg (pullbackValue B.proj B.smooth_proj 2) ha).trans
    (D.projects 1 Q ω))

theorem lineForward (cmp : NormalizedForms.comparisonType.{0,0})
    {n : ℕ} {X : Type} [TopologicalSpace X] {S : Manifold n .euclidean X}
    {V : VBundle ℂ X} (A : Lift S V) (ha : HasFlat A)
    (μ : NaturalCohomologyRing.{0,0} ℤ)
    (F : CoefficientMaps.{0,0} (Int.castRingHom ℝ).toAddMonoidHom) :
    absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom F
      (TopCat.of X) 2 (Characteristic.chern μ V 1) = 0 :=
  chern_conditional cmp A ha μ F 1 Nat.one_pos

open ConnectionCharts
open private test_comp test_cast test_const test_eq from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BConnectionCharts
open private smooth_orbit smooth_rightAction from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal
open private smooth_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open SmoothManifolds

private lemma differential_cancel {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : AtlasData.SmoothManifold n kind M) (x y : smoothFormValue S 1)
    (he : exteriorDerivativeValue S 1 y = exteriorDerivativeValue S 1 x) :
    exteriorDerivativeValue S 1 (x + -y) = 0 := by
  have hh := map_neg (exteriorDerivativeValue S 1) y
  exact (map_add (exteriorDerivativeValue S 1) x (-y)).trans
    ((congrArg (exteriorDerivativeValue S 1 x + ·) hh).trans (by rw [he,add_neg_cancel]))

open private scale from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_1
set_option backward.isDefEq.respectTransparency false in
/-- Subtraction of a basic primitive for a structure group with trivial adjoint
action and zero Lie bracket. All equalities are on the principal bundle. -/
theorem flattenExact {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G]
    [Group G] [TopologicalSpace P] {S : Manifold n .euclidean M}
    {L : Manifold d .euclidean G} {H : LieStructure L}
    (B : SmoothPrincipalBundle S L H P) (ω : PrincipalConnection B)
    (ad : ∀ g v, principalAdjoint H g v = v)
    (br : ∀ v w, principalLieBracket H v w = 0)
    (a : LieForm S L 1)
    (ha : ∀ i, exteriorDerivativeValue B.totalManifold 1
      (pullbackValue B.proj B.smooth_proj 1 (a i)) = principalCurvature B ω i) :
    ∃ η, GaugeData.IsFlat B η := by
  let α := vectorPullback B.proj B.smooth_proj a
  have law : Laws B 0 α := by
    constructor
    · intro p ξ
      rw [zero_smul]
      refine (test_cast (ev (L := L) α) (B.action.act_one p) _).trans ?_
      refine (ev_pull (L := L) B.smooth_proj a _ _).trans ?_
      refine (test_comp (ev (L := L) a) B.smooth_proj (smooth_orbit B p) 1 ξ).symm.trans ?_
      exact (test_eq (ev (L := L) a) _ (LieBrackets.constant_smooth L (B.proj p))
        (fun g => B.proj_act p g) 1 ξ).trans (test_const _ _ _ _)
    · intro p g v
      rw [ad]
      change ev (L := L) (vectorPullback B.proj B.smooth_proj a) _ _ =
        ev (L := L) (vectorPullback B.proj B.smooth_proj a) _ _
      refine (ev_pull (L := L) B.smooth_proj a _ (principalRightDifferential B g p v)).trans ?_
      refine Eq.trans ?_ (ev_pull (L := L) B.smooth_proj a p v).symm
      refine (test_comp (ev (L := L) a) B.smooth_proj (smooth_rightAction B g) p v).symm.trans ?_
      exact test_eq (ev (L := L) a) _ B.smooth_proj (fun q => B.proj_act q g) p v
  obtain ⟨V,hV,_,aff,_⟩ := (Connections.result.{u,u}.2 B).2.1
  have hn : -α ∈ V := by
    apply (hV _).mpr
    have hneg := scale B (-1) law
    rw [mul_zero, neg_one_smul ℝ α] at hneg
    exact hneg
  obtain ⟨η,hη,_⟩ := aff ω ⟨-α,hn⟩
  change η.form = ω.form + -α at hη
  have curv (δ : PrincipalConnection B) (i : Fin d) :
      principalCurvature B δ i = exteriorDerivativeValue B.totalManifold 1 (δ.form i) := by
    simp only [principalCurvature,connectionFormBracket,br,map_zero,Pi.zero_apply,zero_smul,
      Finset.sum_const_zero,smul_zero,add_zero]
  refine ⟨η,funext fun i => ?_⟩
  change principalCurvature B η i = 0
  rw [curv η i,hη]
  change exteriorDerivativeValue B.totalManifold 1 (ω.form i + -(α i)) = 0
  exact differential_cancel B.totalManifold (ω.form i) (α i) ((ha i).trans (curv ω i))

/-- Start with the given smooth lift, without assuming a choice of Hermitian
metric, frame bundle or connection. -/
theorem lineStart (fr : SmoothFrames.framesType) (cmp : NormalizedForms.comparisonType.{0,0})
    {n : ℕ} {X : Type} [TopologicalSpace X] {S : Manifold n .euclidean X}
    {V : VBundle ℂ X} (A : Lift S V)
    (μ : NaturalCohomologyRing.{0,0} ℤ)
    (F : CoefficientMaps.{0,0} (Int.castRingHom ℝ).toAddMonoidHom)
    (hz : absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom F (TopCat.of X)
      2 (Characteristic.chern μ V 1) = 0) :
    ∃ (C : ChernForm.Model V.rank) (m : V.Metric)
      (B : Principal C S (OrthoFrame V m))
      (J : Link (ChernForm.U V.rank).subtype B.toPrincipalBundle V (some m)),
      Evaluates (B := B) A J ∧
      ∃ (ω : PrincipalConnection B) (Q : homogeneous C.H 1),
        ChernForm.Normalized C 1 Q ∧ ∃ a : smoothFormValue S 1,
          exteriorDerivativeValue B.totalManifold 1
            (pullbackValue B.proj B.smooth_proj 1 a) = characteristicForm Q ω.form := by
  let C := (fr ℂ V.rank).2.choose
  let m := (SmoothFrames.metrics ℂ A).choose
  have hm := (SmoothFrames.metrics ℂ A).choose_spec
  have hB := (SmoothFrames.tautological ℂ A).2 m hm C
  let B := hB.choose
  let J := hB.choose_spec.2.2.choose
  have hJ := hB.choose_spec.2.2.choose_spec.1
  let ω := (Connections.result.{0,0}.2 B).1.some
  let Q := (cmp.1 V.rank C 1).1.choose
  have hQ := (cmp.1 V.rank C 1).1.choose_spec
  exact ⟨C,m,B,J,hJ,ω,Q,hQ,firstPrimitive ChernWeil.result cmp A μ F hz C m B J hJ ω Q hQ⟩

open Geo0702.Euler.PfaffianLocalAlgebra
open private eval_degree_cast eval_wedgeProduct from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianLocalAlgebra

theorem degreeOne {n d : ℕ} {M G : Type u} [TopologicalSpace M] [TopologicalSpace G]
    [Group G] {S : Manifold n .euclidean M} {L : Manifold d .euclidean G}
    {H : LieStructure L} (Q : homogeneous H 1) (A : LieForm S L 1)
    (i : Fin d) (hi : ∀ j, j = i) :
    characteristicForm Q A =
      polarization Q (fun _ => lieBasisVector L i) • localCurvature H A i := by
  let : Unique (Fin d) := ⟨⟨i⟩,hi⟩
  apply eval_injective
  intro p
  unfold characteristicForm polarizedForm multilinearWedge
  rw [eval_degree_cast p (show (∑ _ : Fin 1, (2:ℕ)) = 2*1 by simp)]
  simp only [map_sum,map_smul,eval_wedgeProduct]
  rw [Fintype.sum_unique]
  simp only [List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one]
  rfl

theorem singleIndex {d : ℕ} {G : Type u} [TopologicalSpace G] [Group G]
    {L : Manifold d .euclidean G} {H : LieStructure L} (Q : homogeneous H 1)
    (inj : Function.Injective Q.val) (i : Fin d) :
    polarization Q (fun _ => lieBasisVector L i) ≠ 0 ∧ ∀ j, j = i := by
  let f := (MultilinearMap.ofSubsingleton ℝ (PrincipalLieAlgebra L) ℝ (0 : Fin 1)).symm
    Q.property.1.choose
  have hf : Function.Injective f := by
    intro x y h
    apply inj
    rw [← Q.property.1.choose_spec x, ← Q.property.1.choose_spec y]
    exact h
  let b := lieBasisVector L
  have hi : f (b i) ≠ 0 := by
    intro h
    have e := hf (h.trans (map_zero f).symm)
    have h' := congrArg (fun v => principalLieCoordinates L v i) e
    simp [b,lieBasisVector] at h'
  constructor
  · rw [BInvariant.polarization_diagonal, ← Q.property.1.choose_spec]
    exact hi
  intro j
  by_contra h
  have e : f (b j) • b i = f (b i) • b j := hf (by rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm])
  have h' := congrArg (fun v => principalLieCoordinates L v j) e
  simp [b,lieBasisVector,h] at h'
  exact hi h'.symm

open private adComparison from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BInvariantRules

theorem flattenFirst {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G]
    [Group G] [TopologicalSpace P] {S : Manifold n .euclidean M}
    {L : Manifold d .euclidean G} {H : LieStructure L}
    (B : SmoothPrincipalBundle S L H P) (ω : PrincipalConnection B)
    (Q : homogeneous H 1) (inj : Function.Injective Q.val)
    (a : smoothFormValue S 1)
    (ha : exteriorDerivativeValue B.totalManifold 1
      (pullbackValue B.proj B.smooth_proj 1 a) = characteristicForm Q ω.form) :
    ∃ η, GaugeData.IsFlat B η := by
  cases isEmpty_or_nonempty (Fin d) with
  | inl h => exact ⟨ω,funext fun i => (h.false i).elim⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨hc,hi⟩ := singleIndex Q inj i
    let c := polarization Q (fun _ => lieBasisVector L i)
    refine flattenExact B ω ?_ ?_ (fun _ => c⁻¹ • a) ?_
    · intro g v
      apply inj
      rw [← adComparison H g]
      exact Q.property.2 g v
    · intro v w
      have h := InvariantRules.infinitesimalRule Q v (fun _ => w)
      rw [Fintype.sum_unique,Function.update_eq_const_of_subsingleton] at h
      change InvariantData.polarization Q (fun _ => principalLieBracket H v w) = 0 at h
      rw [BInvariant.polarization_diagonal] at h
      apply inj
      rw [h,← Q.property.1.choose_spec (0 : PrincipalLieAlgebra L)]
      exact (map_zero ((MultilinearMap.ofSubsingleton ℝ (PrincipalLieAlgebra L) ℝ
        (0 : Fin 1)).symm Q.property.1.choose)).symm
    · intro j
      rw [hi j,map_smul,map_smul,ha,degreeOne Q ω.form i hi]
      exact inv_smul_smul₀ hc _

open private coordBij from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BChernDiagonalLie

private theorem standardInjective (C : ChernForm.Model 1)
    (ρ : PrincipalLieAlgebra C.L →ₗ[ℝ] Chern.Mat 1) (h : ChernForm.Standard C ρ) :
    Function.Injective ρ := by
  obtain ⟨a,b,_,hb,e⟩ := h 0 0
  have one : (Pi.single (0 : Fin 1) 1 : Std ℂ 1) = fun _ => 1 := by
    funext i
    rw [Subsingleton.elim i 0, Pi.single_eq_same]
  unfold ChernForm.entry at hb
  rw [one] at hb
  intro x y he
  apply (coordBij C b hb).1
  have hxy := congrArg (fun A : Chern.Mat 1 => (A 0 0).im) he
  simpa only [e, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add] using hxy

private theorem normalizedInjective (C : ChernForm.Model 1)
    (Q : homogeneous C.H 1) (h : ChernForm.Normalized C 1 Q) : Function.Injective Q.val := by
  obtain ⟨ρ,hρ,e⟩ := h
  have coeff (v) : (Q.val v : ℂ) = Chern.factor * ρ v 0 0 := by
    rw [e,Chern.total,Matrix.det_fin_one]
    simp [Matrix.smul_apply,Polynomial.coeff_X_mul,Polynomial.coeff_one]
  intro x y hxy
  have h' := (coeff x).symm.trans ((congrArg Complex.ofReal hxy).trans (coeff y))
  have hn : Chern.factor ≠ 0 := div_ne_zero Complex.I_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  apply standardInjective C ρ hρ
  ext a b : 1
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  exact mul_left_cancel₀ hn h'

theorem line_conditional (cmp : NormalizedForms.comparisonType.{0,0}) : lineType := by
  intro n X _ S V A hr μ F
  refine ⟨fun ha => lineForward cmp A ha μ F,fun hz => ?_⟩
  have gen : ∀ r, r = 1 → ∀ (Z : ChernForm.Model r) (R : homogeneous Z.H 1),
      ChernForm.Normalized Z 1 R → Function.Injective R.val := by
    rintro _ rfl
    exact normalizedInjective
  refine (lineStart SmoothFrames.frames cmp A μ F hz).elim fun C hC => ?_
  refine hC.elim fun m hm => ?_
  refine hm.elim fun B hB => ?_
  refine hB.elim fun J hJ => ?_
  refine hJ.2.elim fun ω hω => ?_
  refine hω.elim fun Q hQ => ?_
  refine hQ.2.elim fun a ha => ?_
  have hm := flattenFirst B ω Q (gen _ hr C Q hQ.1) a ha
  exact ⟨V.rank,C,m,OrthoFrame V m,inferInstance,B,J,hJ.1,hm⟩

theorem chern : chernType := chern_conditional NormalizedForms.comparison.{0,0}

theorem euler : eulerType.{u,v} := euler_conditional NormalizedForms.comparison.{u,v}

theorem line : lineType := line_conditional NormalizedForms.comparison.{0,0}
end JointTopology.Bundles.FlatObstructions

namespace JointTopology.Bundles.FlatExtension
open SmoothManifolds ModelData BundleData
open Frames FrameEquivalence SmoothFrames FormData
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.PrincipalGluing
open Geo0702.PrincipalGluing
open private coords point_act point_transition smooth_coords smooth_pair smooth_comp from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open FlatObstructions
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
variable {r n : ℕ} {X P Z : Type} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Z]
  {S : Manifold n .euclidean X} {V : VBundle ℝ X}
abbrev re (v : Std ℂ r) : Std ℝ r := fun i => (v i).re
abbrev im (v : Std ℂ r) : Std ℝ r := fun i => (v i).im

def extend {W : Type} [AddCommGroup W] [Module ℂ W] {E : Type} [AddCommGroup E] [Module ℝ E]
    (p : W ≃+ E × E)
    (h : ∀ (c : ℂ) (w : W), p (c • w) =
      (c.re • (p w).1 - c.im • (p w).2, c.im • (p w).1 + c.re • (p w).2))
    (e : Std ℝ r ≃ₗ[ℝ] E) : Std ℂ r ≃ₗ[ℂ] W where
  toAddEquiv := ((Characteristic.complexPartsEquiv r).trans (e.prodCongr e)).toAddEquiv.trans p.symm
  map_smul' := by
    intro c v
    apply p.injective
    change p (p.symm (e (re (c • v)),e (im (c • v)))) = p (c • p.symm (e (re v),e (im v)))
    rw [AddEquiv.apply_symm_apply,h,AddEquiv.apply_symm_apply]
    have a : re (c • v) = c.re • re v - c.im • im v := by ext; simp [re,im,Complex.mul_re]
    have b : im (c • v) = c.im • re v + c.re • im v := by ext; simp [re,im,Complex.mul_im,add_comm]
    rw [a,b,map_sub,map_add,map_smul,map_smul,map_smul,map_smul]

def unitary (g : isometryGroup ℝ r) : isometryGroup ℂ r := by
  let p := (Characteristic.complexPartsEquiv r).toAddEquiv
  have hp (c : ℂ) (v : Std ℂ r) : p (c • v) =
      (c.re • (p v).1 - c.im • (p v).2, c.im • (p v).1 + c.re • (p v).2) := by
    apply Prod.ext <;> funext i
    · change (c * v i).re = _
      rfl
    · change (c * v i).im = c.im * (v i).re + c.re * (v i).im
      rw [Complex.mul_im,add_comm]
  refine ⟨extend p hp g.val,?_⟩
  intro v w
  have real (a b : Std ℂ r) : (pairing a b).re =
      pairing (re a) (re b) + pairing (im a) (im b) := by
    simp [pairing,re,im,Complex.re_sum,Complex.mul_re,Finset.sum_add_distrib]
  have imag (a b : Std ℂ r) : (pairing a b).im =
      pairing (re a) (im b) - pairing (im a) (re b) := by
    simp [pairing,re,im,Complex.im_sum,Complex.mul_im,sub_eq_add_neg,Finset.sum_add_distrib]
  apply Complex.ext
  · rw [real,real]
    exact congrArg₂ (· + ·) (g.property (re v) (re w)) (g.property (im v) (im w))
  · rw [imag,imag]
    exact congrArg₂ (· - ·) (g.property (re v) (im w)) (g.property (im v) (re w))

def frame (T : Characteristic.Complexification V) (x : X) (e : Std ℝ r ≃ₗ[ℝ] V.E x) :
    Std ℂ r ≃ₗ[ℂ] T.W.E x :=
  extend (W := T.W.E x) (E := V.E x) (T.parts.equiv x).toAddEquiv (T.action x) e

lemma frame_cont (T : Characteristic.Complexification V) (f : Z → X)
    (e : ∀ z, Std ℝ r ≃ₗ[ℝ] V.E (f z))
    (he : ∀ v, Continuous fun z => (⟨f z,e z v⟩ : V.Total)) (w : Std ℂ r) :
    Continuous fun z => (⟨f z,frame T (f z) (e z) w⟩ : T.W.Total) := by
  have h : Continuous fun z => (⟨f z,e z (re w),e z (im w)⟩ : (V.sum V).Total) :=
    (FiberBundle.Prod.isInducing_diag V.F V.E V.F V.E).continuous_iff.mpr
      ((he (re w)).prodMk (he (im w)))
  exact T.parts.continuous_inv.comp h

variable {Y : VBundle ℂ X} {W : VBundle ℂ X} {I : Type} {D : I → Set X}

lemma inverseOn {U : VBundle ℂ X} (h : U.rank = r) (x : Z → X) (hx : Continuous x)
    (a : ∀ z, Std ℂ r ≃ₗ[ℂ] U.E (x z))
    (ha : ∀ v, Continuous fun z => (⟨x z,a z v⟩ : U.Total))
    (v : ∀ z, U.E (x z)) (hv : Continuous fun z => (⟨x z,v z⟩ : U.Total)) :
    Continuous fun z => (a z).symm (v z) := by
  subst r
  exact inverse_cont (V := U) x hx a ha v hv

lemma forwardOn {U : VBundle ℂ X} (h : U.rank = r) (x : Z → X) (hx : Continuous x)
    (a : ∀ z, Std ℂ r ≃ₗ[ℂ] U.E (x z))
    (ha : ∀ v, Continuous fun z => (⟨x z,a z v⟩ : U.Total))
    (v : Z → Std ℂ r) (hv : Continuous v) :
    Continuous fun z => (⟨x z,a z (v z)⟩ : U.Total) := by
  subst r
  have hs : Continuous (fun z => (⟨x z,a z⟩ : Frame U)) :=
    intoFrame _ hx ha
  exact (eval_cont U).comp (hs.prodMk hv)

lemma byCharts (hY : Y.rank = r) (hW : W.rank = r)
    (ho : ∀ i, IsOpen (D i)) (hc : ∀ x, ∃ i, x ∈ D i)
    (a : ∀ i (x : D i), Std ℂ r ≃ₗ[ℂ] Y.E x.val)
    (b : ∀ i (x : D i), Std ℂ r ≃ₗ[ℂ] W.E x.val)
    (ha : ∀ i v, Continuous fun x : D i => (⟨x.val,a i x v⟩ : Y.Total))
    (hb : ∀ i v, Continuous fun x : D i => (⟨x.val,b i x v⟩ : W.Total))
    (e : ∀ x, Y.E x ≃ₗ[ℂ] W.E x)
    (he : ∀ i (x : D i) v, e x.val (a i x v) = b i x v) :
    Continuous fun z : Y.Total => (⟨z.1,e z.1 z.2⟩ : W.Total) := by
  apply localCont
  intro z
  obtain ⟨i,hi⟩ := hc z.1
  have hbase : Continuous Y.proj := FiberBundle.continuous_proj Y.F Y.E
  let U := Y.proj ⁻¹' D i
  refine ⟨U,(ho i).preimage hbase,hi,?_⟩
  let p : U → D i := fun t => ⟨t.val.1,t.property⟩
  have hp : Continuous p := (hbase.comp continuous_subtype_val).subtype_mk _
  have hx := continuous_subtype_val.comp hp
  have hv := inverseOn hY _ hx (fun t => a i (p t)) (fun v => (ha i v).comp hp)
    (fun t => t.val.2) continuous_subtype_val
  refine (forwardOn hW _ hx (fun t => b i (p t)) (fun v => (hb i v).comp hp) _ hv).congr ?_
  intro t
  have h := he i (p t) ((a i (p t)).symm t.val.2)
  rw [LinearEquiv.apply_symm_apply] at h
  exact congrArg (fun w => (⟨t.val.1,w⟩ : W.Total)) h.symm

lemma isoOn (hY : Y.rank = r) (hW : W.rank = r)
    (ho : ∀ i, IsOpen (D i)) (hc : ∀ x, ∃ i, x ∈ D i)
    (a : ∀ i (x : D i), Std ℂ r ≃ₗ[ℂ] Y.E x.val)
    (b : ∀ i (x : D i), Std ℂ r ≃ₗ[ℂ] W.E x.val)
    (ha : ∀ i v, Continuous fun x : D i => (⟨x.val,a i x v⟩ : Y.Total))
    (hb : ∀ i v, Continuous fun x : D i => (⟨x.val,b i x v⟩ : W.Total))
    (changes : ∀ i j (x : X) (hi : x ∈ D i) (hj : x ∈ D j), ∃ g : Std ℂ r → Std ℂ r,
      ∀ v, a j ⟨x,hj⟩ v = a i ⟨x,hi⟩ (g v) ∧ b j ⟨x,hj⟩ v = b i ⟨x,hi⟩ (g v)) :
    Nonempty (Y.Iso W) := by
  have hh := hc
  choose c h using hh
  let e (x : X) := (a (c x) ⟨x,h x⟩).symm.trans (b (c x) ⟨x,h x⟩)
  have he (i) (x : D i) (v) : e x.val (a i x v) = b i x v := by
    obtain ⟨g,hg⟩ := changes (c x.val) i x.val (h x.val) x.property
    rw [(hg v).1,(hg v).2]
    exact congrArg (b (c x.val) ⟨x.val,h x.val⟩) ((a _ _).symm_apply_apply _)
  exact ⟨⟨e,byCharts hY hW ho hc a b ha hb e he,
    byCharts hW hY ho hc b a hb ha (fun x => (e x).symm)
      (fun i x v => (e x.val).symm_apply_eq.mpr (he i x v).symm)⟩⟩

abbrev RealModel (r : ℕ) := MatrixModel (isometryGroup ℝ r).subtype
variable {C : RealModel r} {B : Principal C S P}

def domain (D : ConnectionCharts.Cover B I) : Cover I X :=
  ⟨D.U,D.op,D.covers⟩
abbrev Ovl (D : ConnectionCharts.Cover B I) (i j : I) := ↥(D.U i ∩ D.U j)

structure Transitions (D : ConnectionCharts.Cover B I) where
  g : ∀ i j, Ovl D i j → isometryGroup ℝ r
  lc : ∀ i j, IsLocallyConstant (g i j)
  change : ∀ i j (z : Ovl D i j), (D.s j).toFun ⟨z.val,z.property.2⟩ =
    B.action.act ((D.s i).toFun ⟨z.val,z.property.1⟩) (g i j z)

variable {D₀ : ConnectionCharts.Cover B I} (F : Transitions D₀)

lemma unique (i j : I) (z : Ovl D₀ i j) (g : isometryGroup ℝ r)
    (he : B.action.act ((D₀.s i).toFun ⟨z.val,z.property.1⟩) g =
      (D₀.s j).toFun ⟨z.val,z.property.2⟩) :
    g = F.g i j z :=
  (API.uniqueAction B.toPrincipalBundle _ _ (by rw [← he,B.proj_act])).unique he
    (F.change i j z).symm

def cocycle (F : Transitions D₀) : Cocycle (domain D₀) (isometryGroup ℂ r) where
  g i j z := unitary (F.g i j z)
  one := by
    intro i x hi
    have e := unique F i i ⟨x,hi,hi⟩ 1 (B.action.act_one _)
    rw [← e]
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    rfl
  mul := by
    intro i j k x hi hj hk
    let z : Ovl D₀ i j := ⟨x,hi,hj⟩
    let w : Ovl D₀ j k := ⟨x,hj,hk⟩
    have e := unique F i k ⟨x,hi,hk⟩ (F.g i j z * F.g j k w) (by
      rw [← B.action.act_mul,← F.change i j z,← F.change j k w])
    rw [← e]
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    rfl
  continuous_g i j := ((F.lc i j).comp unitary).continuous

lemma induced_smooth (M : ChernForm.Model r) : (cocycle F).IsSmooth S M.L := by
  intro i j x
  have h : IsLocallyConstant ((cocycle F).g i j) := (F.lc i j).comp unitary
  exact manifoldContDiffAt_congr (LieBrackets.constant_smooth
    (openManifold S _ ((D₀.op i).inter (D₀.op j)))
    ((cocycle F).g i j x) x) (Filter.EventuallyEq.symm
      ((IsLocallyConstant.iff_eventually_eq _).mp h x))

variable {M : ChernForm.Model r} {E : Principal M S Z}

def section' (A : Charts (domain D₀) E.toPrincipalBundle) (i : I) :
    LocalSection E (D₀.U i) (D₀.op i) := by
  refine ⟨fun x => A.point i x 1,fun x => A.proj_point i x 1,?_⟩
  obtain ⟨N,_,hN⟩ := smooth_coords E A i
  let R := openManifold S _ (D₀.op i)
  have hp : IsSmooth R N.manifold (fun x => (x,1)) :=
    smooth_pair N id (fun _ => 1) (manifoldContDiff_id _ _ R.smoothStructure.property.1)
      (LieBrackets.constant_smooth R 1)
  have hi : IsSmooth (openManifold E.totalManifold _ ((D₀.op i).preimage E.continuous_proj))
      E.totalManifold Subtype.val :=
    (exists_openSubset_smoothManifold _ _ _).choose_spec.2.2
  exact smooth_comp (g := fun z : D₀.U i × isometryGroup ℂ r => ((coords A i).symm z).val) hp
    (smooth_comp (f := (coords A i).symm) (g := Subtype.val) hN hi)

lemma change (A : Charts (domain D₀) E.toPrincipalBundle)
    (hA : A.Realizes (cocycle F)) (i j) (z : Ovl D₀ i j) :
    (section' A j).toFun ⟨z.val,z.property.2⟩ =
    E.action.act ((section' A i).toFun ⟨z.val,z.property.1⟩) (unitary (F.g i j z)) := by
  change A.point j ⟨z.val,z.property.2⟩ 1 =
      E.action.act (A.point i ⟨z.val,z.property.1⟩ 1) ((cocycle F).g i j z)
  rw [point_act,one_mul,point_transition A (cocycle F) hA i j z.val z.property.1 z.property.2,mul_one]
  rfl

lemma related (T : Characteristic.Complexification V) {m : V.Metric}
    (J : Link (isometryGroup ℝ r).subtype B.toPrincipalBundle V (some m))
    (A : Charts (domain D₀) E.toPrincipalBundle) (hA : A.Realizes (cocycle F))
    {W : VBundle ℂ X} {l : W.Metric}
    (K : Link (isometryGroup ℂ r).subtype E.toPrincipalBundle W (some l)) :
    Nonempty (T.W.Iso W) := by
  choose a ha _ using fun i (x : D₀.U i) =>
    J.linear x.val _ ((D₀.s i).projects x)
  choose b hb _ using fun i (x : D₀.U i) =>
    K.linear x.val _ ((section' A i).projects x)
  refine isoOn (T.rank.trans J.rank) K.rank D₀.op D₀.covers
    (fun i x => frame T x.val (a i x)) b ?_ ?_ ?_
  · intro i v
    apply frame_cont T Subtype.val (a i) _ v
    intro w
    have hi : Continuous (D₀.s i).toFun := continuous_iff_continuousAt.mpr
      fun x => ((D₀.s i).smooth x).1
    exact (J.cont.comp (hi.prodMk (continuous_const (y := w)))).congr fun x => ha i x w
  · intro i v
    have hi : Continuous (section' A i).toFun := continuous_iff_continuousAt.mpr
      fun x => ((section' A i).smooth x).1
    exact (K.cont.comp (hi.prodMk (continuous_const (y := v)))).congr fun x => hb i x v
  · intro i j x hi hj
    let z : Ovl D₀ i j := ⟨x,hi,hj⟩
    have h (w : Std ℝ r) : a j ⟨x,hj⟩ w = a i ⟨x,hi⟩ ((F.g i j z).val w) := by
      have eq := J.act ((D₀.s i).toFun ⟨x,hi⟩) (F.g i j z) w
      rw [← F.change i j z,ha,ha] at eq
      exact Bundle.TotalSpace.mk_inj.mp eq
    refine ⟨(unitary (F.g i j z)).val,fun v => ⟨?_,?_⟩⟩
    · exact congrArg (T.parts.equiv x).symm (congrArg₂ Prod.mk (h (re v)) (h (im v)))
    · have eq := K.act ((section' A i).toFun ⟨x,hi⟩) (unitary (F.g i j z)) v
      rw [← change F A hA i j z,hb,hb] at eq
      exact Bundle.TotalSpace.mk_inj.mp eq

theorem build (T : Characteristic.Complexification V) (A : Lift S V) (h : HasFlat A) :
    ∃ (W : VBundle ℂ X) (D : Lift S W), HasFlat D ∧ Nonempty (T.W.Iso W) ∧ W.rank = T.W.rank := by
  obtain ⟨k,C,m,P,top,B,J,_,ω,hω⟩ := h
  obtain ⟨hf,hc,_,ht⟩ := (FlatLocal.result.{0,0} B).1 ω
  obtain ⟨I,D,hD⟩ := hc.mp (hf.mp hω)
  choose g hg hact using fun i j => ht (D.s i) (D.s j) (hD i) (hD j)
  let R : Transitions D := ⟨g,hg,hact⟩
  obtain ⟨M,hM⟩ := (SmoothFrames.frames ℂ k).2
  obtain ⟨Q,t,E,H,hH⟩ := smoothGluing M.H (cocycle R) (induced_smooth R M)
  let := t
  let U : ConnectionCharts.Cover E I := ⟨D.U,D.op,D.covers,section' H⟩
  obtain ⟨η,hη,_⟩ := (FlatLocal.result.{0,0} E).2 U
    (fun i j => ⟨(cocycle R).g i j,(R.lc i j).comp unitary,change R H hH i j⟩)
  obtain ⟨W,L,l,hl,K,hK⟩ := (hM E).1
  cases l with
  | none => contradiction
  | some l =>
    exact ⟨W,L,⟨k,M,l,Q,t,E,K,hK,η,hη.1⟩,related R T J H hH K,
      K.rank.trans (T.rank.trans J.rank).symm⟩

open P202Specs.CupProduct P202Specs.CohomologyPairs Geo0702.Cohomology.Spec
open Characteristic JointTopology.ProjectiveFormula

theorem obstruction (hc : chernType) : FlatObstructions.pontryaginType := by
  intro n X _ S V A h T μ F j hj
  obtain ⟨W,L,hL,⟨e⟩,hr⟩ := build T A h
  have eq : chern μ T.W (2*j) = chern μ W (2*j) :=
    ProjectiveIso.classes_eq e hr.symm μ (by decide : 0 < 2) complex_scalarSign
      (Characteristic.complex μ T.W) (Characteristic.complex μ W) (2*j)
  have hh := hc L hL μ F (2*j) (by omega)
  unfold Characteristic.pontryaginValue
  rw [eq,map_zsmul]
  suffices absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom F (TopCat.of X)
      ((4*j : ℕ) : ℤ) ((show 2*(2*j) = 4*j by omega) ▸ chern μ W (2*j)) = 0 by
    rw [this,smul_zero]
  exact (show ∀ (m k : ℕ) (he : m = k) (a : H ℤ (TopCat.of X) m),
    absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom F (TopCat.of X) m a = 0 →
    absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom F (TopCat.of X) k
      (he ▸ a) = 0 from by rintro _ _ rfl a h; exact h) (2*(2*j)) _ (by omega) _ hh

end JointTopology.Bundles.FlatExtension


namespace JointTopology.Bundles.FlatObstructions
theorem pontryagin : pontryaginType := FlatExtension.obstruction chern
end JointTopology.Bundles.FlatObstructions
