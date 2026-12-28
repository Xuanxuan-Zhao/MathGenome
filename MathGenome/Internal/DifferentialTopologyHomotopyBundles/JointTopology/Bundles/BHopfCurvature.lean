import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BHopfCurvature
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSmoothGrass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLineIntegral
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.HopfCurvature
open SmoothManifolds Frames Grass SmoothFrames ChernLine InvariantData FormData InvariantRules
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
open Geo0702.Euler.PfaffianLocalAlgebra
open private eval_degree_cast eval_wedgeProduct from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianLocalAlgebra
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

section Linear
variable {n d r : ℕ} {G M : Type} [TopologicalSpace G] [Group G] [TopologicalSpace M]
  {L : Manifold d .euclidean G} {H : LieStructure L} {S : Manifold n .euclidean M}

def scalar (Q : homogeneous H 1) (A : LieForm S L r) : smoothFormValue S r :=
  ∑ i, Q.val (lieBasisVector L i) • A i

theorem charOne (Q : homogeneous H 1) (A : LieForm S L 1) :
    characteristicForm Q A = scalar Q (localCurvature H A) := by
  apply eval_injective
  intro x
  unfold characteristicForm scalar polarizedForm multilinearWedge
  rw [eval_degree_cast x (by simp : (∑ _ : Fin 1, (2 : ℕ)) = 2 * 1)]
  simp only [map_sum, map_smul, eval_wedgeProduct]
  rw [← (Equiv.funUnique (Fin 1) (Fin d)).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  change polarization Q (fun _ => lieBasisVector L i) •
    (List.ofFn (fun _ : Fin 1 => evalForm x 2 (localCurvature H A i))).prod = _
  rw [(polarizationRule Q).1]
  simp [List.ofFn_succ]

theorem killsBracket (Q : homogeneous H 1) (v w : PrincipalLieAlgebra L) :
    Q.val (principalLieBracket H v w) = 0 := by
  have h := infinitesimalRule Q v (fun _ => w)
  rw [Fin.sum_univ_one] at h
  rw [← (polarizationRule Q).1]
  convert h using 2
  funext i
  rw [Subsingleton.elim i (0 : Fin 1), Function.update_self]

def functional (Q : homogeneous H 1) : PrincipalLieAlgebra L →ₗ[ℝ] ℝ :=
  (polarization Q).toLinearMap (fun _ => 0) 0

theorem functional_apply (Q : homogeneous H 1) (v : PrincipalLieAlgebra L) :
    functional Q v = Q.val v := by
  rw [← (polarizationRule Q).1]
  change polarization Q (Function.update (fun _ : Fin 1 => (0 : PrincipalLieAlgebra L)) 0 v) = _
  congr 1
  funext i
  rw [Subsingleton.elim i (0 : Fin 1), Function.update_self]

theorem expansion (Q : homogeneous H 1) (v : PrincipalLieAlgebra L) :
    ∑ i, Q.val (lieBasisVector L i) * principalLieCoordinates L v i = Q.val v := by
  have he : (∑ i, principalLieCoordinates L v i • lieBasisVector L i) = v := by
    apply (principalLieCoordinates L).injective
    simp only [map_sum, map_smul, lieBasisVector, LinearEquiv.apply_symm_apply]
    funext t
    simp [Finset.sum_apply, Pi.single_apply]
  have e := congrArg (functional Q) he
  simpa only [map_sum, map_smul, functional_apply, smul_eq_mul, mul_comm] using e

/-- Degree-one invariance kills the bracket term, even for a nonabelian group. -/
theorem charExact (Q : homogeneous H 1) (A : LieForm S L 1) :
    characteristicForm Q A = exteriorDerivativeValue S 1 (scalar Q A) := by
  rw [charOne]
  simp only [scalar, localCurvature, smul_add, Finset.sum_add_distrib, map_sum, map_smul]
  apply add_eq_left.mpr
  simp only [formBracket, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  simp only [smul_smul, ← Finset.sum_smul]
  simp_rw [mul_left_comm (Q.val _) (1 / 2 : ℝ)]
  rw [← Finset.mul_sum, expansion, killsBracket, mul_zero, zero_smul]
end Linear
section Descent
open ConnectionCharts ChernWeil
open Specs.Geo0702.Holonomy.PrincipalDifferential
open private smooth_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private adComparison from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BInvariantRules
open private Basic descend classEq pullD compEq from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_4
local notation "TS" => TangentData.TangentSpace
variable {n m d : ℕ} {G M N P : Type} [TopologicalSpace G] [Group G] [TopologicalSpace M]
  [TopologicalSpace N] [TopologicalSpace P] {T : Manifold m .euclidean N}
  {L : Manifold d .euclidean G} {H : LieStructure L} {S : Manifold n .euclidean M}
  {B : SmoothPrincipalBundle S L H P}

def atVector (x : M) (v : TS S x) : smoothFormValue S 1 →ₗ[ℝ] ℝ where
  toFun a := ExteriorData.evaluate (TS S x) 1 (a.val x) (fun _ => v)
  map_add' a b := congrArg (fun e : AlternatingMap ℝ (TS S x) ℝ (Fin 1) => e (fun _ => v))
    (map_add (ExteriorData.evaluate (TS S x) 1) (a.val x) (b.val x))
  map_smul' c a := congrArg (fun e : AlternatingMap ℝ (TS S x) ℝ (Fin 1) => e (fun _ => v))
    (map_smul (ExteriorData.evaluate (TS S x) 1) c (a.val x))

theorem atPull {f : N → M} (hf : IsSmooth T S f) (x : N) (v : TS T x)
    (a : smoothFormValue S 1) :
    atVector x v (pullbackValue f hf 1 a) = atVector (f x) (differential T S f hf x v) a :=
  FormPullbackResults.pullback_apply T S f (differential T S f hf) 1 a.val x (fun _ => v)

theorem one_ext {a b : smoothFormValue S 1}
    (e : ∀ x v, atVector x v a = atVector x v b) : a = b := by
  apply Subtype.ext
  funext x
  apply (exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TS S x))).injective
  apply LinearMap.ext
  intro v
  have h := e x v
  change ExteriorData.evaluate (TS S x) 1 (a.val x) (fun _ => v) =
    ExteriorData.evaluate (TS S x) 1 (b.val x) (fun _ => v) at h
  rw [CartanResults.evaluate_degree_one, CartanResults.evaluate_degree_one] at h
  exact h

theorem atScalar (Q : homogeneous H 1) (A : LieForm S L 1) (x : M) (v : TS S x) :
    atVector x v (scalar Q A) = Q.val (ev A x v) := by
  rw [← expansion]
  simp only [scalar, map_sum, map_smul, smul_eq_mul, ev, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

/-- Change of the scalar potential on an arbitrary plot under a variable gauge. -/
def Potential (B : SmoothPrincipalBundle S L H P) (Q : homogeneous H 1)
    (a : smoothFormValue B.totalManifold 1) : Prop :=
  ∀ {m : ℕ} {N : Type} [TopologicalSpace N] {T : Manifold m .euclidean N}
    {s : N → P} {g : N → G} (hs : IsSmooth T B.totalManifold s) (hg : IsSmooth T L g)
    (x : N) (v : TS T x),
    atVector x v (pullbackValue _ (smoothChangeOfSection B s hs g hg) 1 a) =
      atVector x v (pullbackValue s hs 1 a) +
        Q.val (theta H (g x) (differential T L g hg x v))

theorem scalarPotential (Q : homogeneous H 1) (η : PrincipalConnection B) :
    Potential B Q (scalar Q η.form) := by
  intro m N _ T s g hs hg x v
  have law : Laws B 1 η.form :=
    ⟨fun p ξ => (η.reproduces p ξ).trans (one_smul ℝ ξ).symm, η.equivariant⟩
  have h := chart B 1 η.form law T s hs g hg x v
  rw [one_smul, ← adComparison] at h
  rw [atPull, atPull, atScalar, atScalar]
  refine (congrArg Q.val h).trans ?_
  rw [← functional_apply, map_add, functional_apply, functional_apply, Q.property.2]
  rfl

theorem differenceBasic (Q : homogeneous H 1) {a b : smoothFormValue B.totalManifold 1}
    (ha : Potential B Q a) (hb : Potential B Q b) : Basic B (a - b) := by
  intro m N _ T s t g hs ht hg he
  have e : t = fun x => B.action.act (s x) (g x) := funext he
  subst t
  apply one_ext
  intro x v
  rw [map_sub (pullbackValue s hs 1), map_sub (pullbackValue _ ht 1),
    map_sub (atVector (S := T) x v), map_sub (atVector (S := T) x v),
    ha hs hg x v, hb hs hg x v, add_sub_add_right_eq_sub]

/-- Descend the difference from an arbitrary principal connection. Its exterior derivative corrects the representative without changing the class. -/
theorem realizePotential (F : Assignment B) (Q : homogeneous H 1)
    (a : smoothFormValue B.totalManifold 1) (ha : Potential B Q a) :
    ∃ ω : ClosedForm S 2, F.hom 1 Q = deRhamClassValue S 2 ω ∧
      pullbackValue B.proj B.smooth_proj 2 ω.val = exteriorDerivativeValue B.totalManifold 1 a := by
  obtain ⟨η⟩ := (Connections.result.{0,0}.2 B).1
  obtain ⟨β,hβ⟩ := descend B (differenceBasic Q ha (scalarPotential Q η))
  let α : ClosedForm S 2 := F.form 1 Q η
  have hc : exteriorDerivativeValue S 2 α.val = 0 := α.property
  have hd : exteriorDerivativeValue S 2 (exteriorDerivativeValue S 1 β) = 0 :=
    Specs.Geo06.DeRhamComplex.square (canonicalCalculusValue S).val 1 β
  let ω : ClosedForm S 2 := ⟨α.val + exteriorDerivativeValue S 1 β, by
    change exteriorDerivativeValue S 2 _ = 0
    rw [map_add (exteriorDerivativeValue S 2),hc,hd,add_zero]⟩
  refine ⟨ω,?_,?_⟩
  · rw [F.represents 1 Q η]
    exact classEq (r := 1) (s := 2) rfl α ω β (add_sub_cancel_left α.val (exteriorDerivativeValue S 1 β))
  · change pullbackValue B.proj B.smooth_proj 2
      ((F.form 1 Q η).val + exteriorDerivativeValue S 1 β) = _
    have e : pullbackValue B.proj B.smooth_proj 2 (F.form 1 Q η).val =
        exteriorDerivativeValue B.totalManifold 1 (scalar Q η.form) :=
      (F.projects 1 Q η).trans (charExact Q η.form)
    have e' : pullbackValue B.proj B.smooth_proj 2 (exteriorDerivativeValue S 1 β) =
        exteriorDerivativeValue B.totalManifold 1 (a - scalar Q η.form) :=
      (pullD B.smooth_proj β).trans (congrArg (exteriorDerivativeValue B.totalManifold 1) hβ)
    have aux {V : Type} [AddCommGroup V] (a b : V) : a + (b - a) = b := by
      rw [add_comm, sub_add_cancel]
    rw [map_add (pullbackValue B.proj B.smooth_proj 2), e, e',
      map_sub (exteriorDerivativeValue B.totalManifold 1)]
    exact aux (V := smoothFormValue B.totalManifold 2)
      (exteriorDerivativeValue B.totalManifold 1 (scalar Q η.form))
      (exteriorDerivativeValue B.totalManifold 1 a)

theorem realizeOnPlot (F : Assignment B) (Q : homogeneous H 1)
    (a : smoothFormValue B.totalManifold 1) (ha : Potential B Q a)
    {f : N → M} (hf : IsSmooth T S f) :
    ∃ ω : ClosedForm T 2,
      deRhamPullbackValue f hf 2 (F.hom 1 Q) = deRhamClassValue T 2 ω ∧
      ∀ {k : ℕ} {X : Type} [TopologicalSpace X] {R : Manifold k .euclidean X}
        {j : X → N} {s : X → P} (hj : IsSmooth R T j) (hs : IsSmooth R B.totalManifold s),
        (∀ x, B.proj (s x) = f (j x)) →
        pullbackValue j hj 2 ω.val = pullbackValue s hs 2 (exteriorDerivativeValue B.totalManifold 1 a) := by
  obtain ⟨α,hα,e⟩ := realizePotential F Q a ha
  let p := Geo06.DeRhamComplex.pullback (canonicalCalculusValue T)
    (canonicalCalculusValue S) f hf
  refine ⟨p.closed 2 α,?_,?_⟩
  · rw [hα]
    exact Geo06.DeRhamComplex.pullback_class p 2 α
  intro k X _ R j s hj hs h
  have hcomp := smooth_comp hj hf
  change pullbackValue j hj 2 (pullbackValue f hf 2 α.val) = _
  rw [compEq hj hf hcomp (fun _ => rfl), ← compEq hs B.smooth_proj hcomp h,
    e]
end Descent

section Contact
open TangentData BundleData CovectorData PartitionData ExteriorDerivativeResults
open scoped ComplexConjugate
variable {m n : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold n .euclidean M} {T : Manifold m .euclidean N}

abbrev CS (S : Manifold n .euclidean M) (f : M → ℂ) := SmoothOnBase S f Set.univ

theorem component {f : M → ℂ} (hf : CS S f) (l : ℂ →L[ℝ] ℝ) :
    PartitionData.ScalarSmooth S.smoothStructure.val (fun x => l (f x)) := by
  intro x
  let p : ℂ →L[ℝ] ModelData.Euclidean 1 := ContinuousLinearMap.pi fun _ => l
  have h := hf x (Set.mem_univ _)
  refine ⟨p.continuous.continuousAt.comp h.1, ?_⟩
  intro c hc hx
  obtain ⟨W,ho,hw,F,hF,he⟩ := h.2 c hc hx
  refine ⟨W,ho,hw,p ∘ F,p.contDiff.comp_contDiffOn hF,?_⟩
  filter_upwards [he] with y e
  exact congrArg p e

def dz {f : M → ℂ} (hf : CS S f) (x : M) (v : TangentData.TangentSpace S x) : ℂ :=
  ⟨v.val (functionGerm S _ (component hf Complex.reCLM) x),
   v.val (functionGerm S _ (component hf Complex.imCLM) x)⟩

theorem dz_comp {f : M → ℂ} (hf : CS S f) {s : N → M} (hs : IsSmooth T S s)
    (h : CS T (f ∘ s)) (x : N) (v : TangentData.TangentSpace T x) :
    dz h x v = dz hf (s x) (differential T S s hs x v) := by
  have e (l : ℂ →L[ℝ] ℝ) := differential_spec T S s hs x v
    (functionGerm S _ (component hf l) (s x)) (functionGerm T _ (component h l) x)
    (fun y => l (f y)) rfl rfl
  exact Complex.ext (e Complex.reCLM).symm (e Complex.imCLM).symm

theorem dz_mul {f g k : M → ℂ} (hf : CS S f) (hg : CS S g) (hk : CS S k)
    (he : ∀ x, k x = f x * g x) (x : M) (v : TangentData.TangentSpace S x) :
    dz hk x v = dz hf x v * g x + f x * dz hg x v := by
  let R := Complex.reCLM
  let I := Complex.imCLM
  let F := fun l => functionGerm S _ (component hf l) x
  let G := fun l => functionGerm S _ (component hg l) x
  let K := fun l => functionGerm S _ (component hk l) x
  have er : K R = F R * G R - F I * G I := by
    apply Subtype.ext
    exact congrArg (Filter.Germ.ofFun (l := nhds x))
      (show (fun y => (k y).re) = fun y => (f y).re * (g y).re - (f y).im * (g y).im by
        funext y; rw [he, Complex.mul_re])
  have ei : K I = F R * G I + F I * G R := by
    apply Subtype.ext
    exact congrArg (Filter.Germ.ofFun (l := nhds x))
      (show (fun y => (k y).im) = fun y => (f y).re * (g y).im + (f y).im * (g y).re by
        funext y; rw [he, Complex.mul_im])
  have d (l t) : v.val (F l * G t) = l (f x) * v.val (G t) + t (g x) * v.val (F l) :=
    v.property _ _
  apply Complex.ext
  · change v.val (K R) = _
    rw [er, map_sub, d, d]
    simp only [R,I,dz,F,G,Complex.add_re,Complex.mul_re,Complex.reCLM_apply,Complex.imCLM_apply]
    ring
  · change v.val (K I) = _
    rw [ei, map_add, d, d]
    simp only [R,I,dz,F,G,Complex.add_im,Complex.mul_im,Complex.reCLM_apply,Complex.imCLM_apply]
    ring

def zeroForm {f : M → ℝ} (hf : PartitionData.ScalarSmooth S.smoothStructure.val f) : smoothFormValue S 0 :=
  ⟨FormPullbackData.scalarField S f, scalarField_form (cotangentValue S) (formBundleValue S 0) f hf⟩

def term {f g : M → ℝ} (hf : PartitionData.ScalarSmooth S.smoothStructure.val f)
    (hg : PartitionData.ScalarSmooth S.smoothStructure.val g) : smoothFormValue S 1 :=
  wedgeValue (exteriorDerivativeValue S 0 (zeroForm hg)) (zeroForm hf)

theorem term_apply {f g : M → ℝ} (hf : PartitionData.ScalarSmooth S.smoothStructure.val f)
    (hg : PartitionData.ScalarSmooth S.smoothStructure.val g) (x : M) (v : TangentData.TangentSpace S x) :
    atVector x v (term hf hg) = f x * v.val (functionGerm S g hg x) := by
  change ExteriorData.evaluate _ 1 (ExteriorData.fieldWedge
    ((canonicalCalculusValue S).val.D 0 (FormPullbackData.scalarField S g))
    (FormPullbackData.scalarField S f) x) (fun _ => v) = _
  rw [fieldWedge_scalar, CartanResults.evaluate_degree_one]
  simp only [(canonicalCalculusValue S).val.axioms.function_rule g hg, map_smul,
    LinearEquiv.apply_symm_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

/-- The real one-form x dy − y dx for the complex-valued function x + i y. -/
def contact {f : M → ℂ} (hf : CS S f) : smoothFormValue S 1 :=
  term (component hf Complex.reCLM) (component hf Complex.imCLM) -
  term (component hf Complex.imCLM) (component hf Complex.reCLM)

theorem contact_apply {f : M → ℂ} (hf : CS S f) (x : M) (v : TangentData.TangentSpace S x) :
    atVector x v (contact hf) = (conj (f x) * dz hf x v).im := by
  rw [contact, map_sub (atVector x v), term_apply, term_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    neg_mul, ← sub_eq_add_neg]
  rfl
end Contact

section Phase
open TangentData CovectorData ConnectionCharts
open scoped ComplexConjugate
variable {n : ℕ} {M : Type} [TopologicalSpace M] {S : Manifold n .euclidean M}

def phase (g : U) := g.val (fun _ => 1) 0

lemma phase_scale (g : U) (v : Std ℂ 1) : g.val v = v 0 • g.val (fun _ => 1) := by
  rw [← map_smul]
  congr 1
  funext i
  rw [Subsingleton.elim i (0 : Fin 1)]
  simp

lemma phase_mul (g h : U) : phase (g * h) = phase g * phase h := by
  change g.val (h.val (fun _ => 1)) 0 = _
  rw [phase_scale, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

lemma phase_unit (g : U) : conj (phase g) * phase g = 1 := by
  simpa [pairing, Fin.sum_univ_one, phase] using g.property (fun _ => 1) (fun _ => 1)

lemma phase_inv (g : U) : phase g⁻¹ = conj (phase g) := by
  have h : phase g⁻¹ * phase g = 1 := by rw [← phase_mul, inv_mul_cancel]; rfl
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h) (h.trans (phase_unit g).symm)

lemma phaseSmooth (C : Model) {g : M → U} (hg : IsSmooth S C.L g) :
    CS S (phase ∘ g) := by
  intro x hx
  have h := (C.test S g).mp hg (fun _ => 1) x hx
  let p : Std ℂ 1 →L[ℝ] ℂ := ContinuousLinearMap.proj 0
  refine ⟨p.continuous.continuousAt.comp h.1, ?_⟩
  intro c hc hy
  obtain ⟨W,ho,hw,F,hF,he⟩ := h.2 c hc hy
  refine ⟨W,ho,hw,p ∘ F,p.contDiff.comp_contDiffOn hF,?_⟩
  filter_upwards [he] with y e
  exact congrArg p e

theorem translatedEval {C : Model} {y z : U} (e : y = z)
    (a : TangentData.SmoothGerm C.L z) (ha : a.val = Filter.Germ.ofFun coord)
    (v : TangentData.TangentSpace C.L y) (b : TangentData.SmoothGerm C.L y)
    (hb : Filter.Germ.ofFun coord = b.val) :
    ((Eq.rec (motive := fun t _ => TangentData.TangentSpace C.L y →ₗ[ℝ]
        TangentData.TangentSpace C.L t) LinearMap.id e) v).val a = v.val b := by
  subst z
  have h : a = b := Subtype.ext (ha.trans hb)
  subst b
  rfl

/-- Differentiate the phase after left translation to the identity, then apply the prescribed normalization of Q. -/
theorem thetaEval (C : Model) (Q : homogeneous C.H 1) (hQ : Normalized C Q)
    (g : U) (v : TangentData.TangentSpace C.L g) (h : CS C.L phase) :
    Q.val (theta C.H g v) = -(conj (phase g) * dz h g v).im / (2 * Real.pi) := by
  obtain ⟨a,ha,eq⟩ := hQ
  let b := functionGerm C.L _ (component h Complex.imCLM) (g⁻¹ * g)
  let r := functionGerm C.L _ (component h Complex.reCLM) g
  let t := functionGerm C.L _ (component h Complex.imCLM) g
  let c := conj (phase g)
  let k := c.re • t + c.im • r
  have he : Filter.Germ.ofFun (coord ∘ fun y => g⁻¹ * y) = k.val := by
    exact congrArg (Filter.Germ.ofFun (l := nhds g))
      (show (coord ∘ fun y => g⁻¹ * y) = fun y => c.re * (phase y).im + c.im * (phase y).re by
        funext y
        change (phase (g⁻¹ * y)).im = _
        rw [phase_mul, phase_inv, Complex.mul_im])
  have hd := differential_spec C.L C.L _ (LieBrackets.left_translation_smooth C.H g⁻¹)
    g v b k coord rfl he
  rw [eq]
  unfold theta
  rw [LinearMap.comp_apply, translatedEval (C := C) (inv_mul_cancel g) a ha _ b rfl,
    hd, Complex.mul_im]
  simp only [k, map_add, map_smul, smul_eq_mul]
  rfl
end Phase

section Bundle
open scoped ComplexConjugate
open Specs.Geo0702.Holonomy.PrincipalDifferential
abbrev Sphere := Stiefel ℂ 1 ↑(2:ℕ)
def entry (i : Fin 2) (p : Sphere) := SmoothGrass.entries p i 0

lemma entry_right (i : Fin 2) (p : Sphere) (g : U) :
    entry i (Grass.right p g) = entry i p * phase g := by
  have e : (Pi.single (0 : Fin 1) 1 : Std ℂ 1) = fun _ => 1 := by
    funext j; rw [Subsingleton.elim j 0]; simp
  change p.eval (g.val (Pi.single 0 1)) i.val = p.eval (Pi.single 0 1) i.val * _
  have h : g.val (Pi.single 0 1) = phase g • Pi.single 0 1 := by
    rw [e]
    funext j
    rw [Subsingleton.elim j (0 : Fin 1)]
    simp [phase]
  rw [h,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

lemma gaugeAlgebra (a b c da db dc : ℂ)
    (h : conj a * a + conj b * b = 1) (u : conj c * c = 1) :
    conj (a*c) * (da*c+a*dc) + conj (b*c) * (db*c+b*dc) =
      conj a * da + conj b * db + conj c * dc := by
  rw [map_mul,map_mul]
  linear_combination (conj a * da + conj b * db) * u + conj c * dc * h

variable {n : ℕ} {M : Type} [TopologicalSpace M] {S : Manifold n .euclidean M}
  {C : Model} {B : Principal C S Sphere}

def Plots (B : Principal C S Sphere) : Prop :=
  ∀ {t : ℕ} {Y : Type} [TopologicalSpace Y] (T : Manifold t .euclidean Y)
    (f : Y → Sphere), IsSmooth T B.totalManifold f ↔
      ∀ i j, BundleData.SmoothOnBase T (fun y => SmoothGrass.entries (f y) i j) Set.univ

theorem entrySmooth (test : Plots B) (i : Fin 2) : CS B.totalManifold (entry i) :=
  (test B.totalManifold id).mp
    (manifoldContDiff_id _ _ B.totalManifold.smoothStructure.property.1) i 0

def projectionPotential (test : Plots B) : smoothFormValue B.totalManifold 1 :=
  (-(2 * Real.pi)⁻¹) • (contact (entrySmooth test 0) + contact (entrySmooth test 1))

lemma scaledSum {V : Type} [AddCommGroup V] [Module ℝ V] (l : V →ₗ[ℝ] ℝ)
    (a b : V) (c : ℝ) : l (c • (a + b)) = c * (l a + l b) := by
  rw [map_smul, map_add, smul_eq_mul]

theorem pairApply {k : ℕ} {X : Type} [TopologicalSpace X] {R : Manifold k .euclidean X}
    {s : X → M} (hs : IsSmooth R S s) {a b : M → ℂ} (ha : CS S a) (hb : CS S b)
    (ha' : CS R (a ∘ s)) (hb' : CS R (b ∘ s)) (x : X) (v : TangentData.TangentSpace R x) :
    atVector x v (pullbackValue s hs 1 ((-(2 * Real.pi)⁻¹) • (contact ha + contact hb))) =
      -(2 * Real.pi)⁻¹ * (conj (a (s x)) * dz ha' x v + conj (b (s x)) * dz hb' x v).im := by
  refine (atPull hs x v _).trans ?_
  refine (scaledSum (V := smoothFormValue S 1) (atVector (S := S) (s x) (differential R S s hs x v)) (contact ha) (contact hb) (-(2 * Real.pi)⁻¹)).trans ?_
  rw [contact_apply,contact_apply,Complex.add_im, dz_comp ha hs ha', dz_comp hb hs hb']

lemma sumGauge (x y z : ℂ) (e : x = y + z) :
    -(2 * Real.pi)⁻¹ * x.im = -(2 * Real.pi)⁻¹ * y.im + -z.im / (2 * Real.pi) := by
  rw [e,Complex.add_im]; ring

lemma phaseTerm {k : ℕ} {X : Type} [TopologicalSpace X] {R : Manifold k .euclidean X}
    (C : Model) (Q : homogeneous C.H 1) (hQ : Normalized C Q)
    {g : X → U} (hg : IsSmooth R C.L g) (x : X) (v : TangentData.TangentSpace R x) :
    Q.val (ConnectionCharts.theta C.H (g x) (differential R C.L g hg x v)) =
      -(conj (phase (g x)) * dz (phaseSmooth C hg) x v).im / (2 * Real.pi) := by
  have hp : CS C.L phase := phaseSmooth C (g := id)
    (manifoldContDiff_id _ _ C.L.smoothStructure.property.1)
  exact (thetaEval C Q hQ _ _ hp).trans (congrArg
    (fun w => -(conj (phase (g x)) * w).im / (2 * Real.pi))
    (dz_comp hp hg (phaseSmooth C hg) x v).symm)

/-- The two terms involving the phase derivative add with coefficient one by the unit-frame identity. -/
theorem gaugeLaw (test : Plots B) (act : ∀ p g, B.action.act p g = Grass.right p g)
    (unit : ∀ p, conj (entry 0 p) * entry 0 p + conj (entry 1 p) * entry 1 p = 1)
    (Q : homogeneous C.H 1) (hQ : Normalized C Q) :
    Potential B Q (projectionPotential test) := by
  intro m N _ T s g hs hg x v
  let t := fun y => B.action.act (s y) (g y)
  have ht : IsSmooth T B.totalManifold t := smoothChangeOfSection B s hs g hg
  have hc := phaseSmooth C hg
  have ha (i) : CS T (entry i ∘ s) := (test T s).mp hs i 0
  have hb (i) : CS T (entry i ∘ t) := (test T t).mp ht i 0
  have e (i) (y) : (entry i ∘ t) y = (entry i ∘ s) y * (phase ∘ g) y := by
    exact (congrArg (entry i) (act (s y) (g y))).trans (entry_right i _ _)
  have E (i) : entry i (t x) = entry i (s x) * phase (g x) := e i x
  have d (i) := dz_mul (ha i) hc (hb i) (e i) x v
  have left := pairApply ht (entrySmooth test 0) (entrySmooth test 1) (hb 0) (hb 1) x v
  have right := pairApply hs (entrySmooth test 0) (entrySmooth test 1) (ha 0) (ha 1) x v
  refine left.trans (Eq.trans ?_ (congrArg₂ (· + ·) right (phaseTerm C Q hQ hg x v)).symm)
  refine sumGauge _ _ _ ?_
  rw [d 0, d 1, E 0, E 1]
  exact gaugeAlgebra _ _ _ _ _ _ (unit (s x)) (phase_unit (g x))
end Bundle
local notation "TS" => TangentData.TangentSpace
section Differential
open ExteriorData CovectorData
open scoped ComplexConjugate
variable {n : ℕ} {M : Type} [TopologicalSpace M] {S : Manifold n .euclidean M}

theorem wedge_eval {V : Type} [AddCommGroup V] [Module ℝ V]
    (a b : Module.Dual ℝ V) (v : Fin 2 → V) :
    ExteriorData.evaluate V 2 (wedge ((exteriorPower.oneEquiv ℝ _).symm a)
      ((exteriorPower.oneEquiv ℝ _).symm b)) v = a (v 0) * b (v 1) - a (v 1) * b (v 0) := by
  rw [exteriorPower.oneEquiv_symm_apply, exteriorPower.oneEquiv_symm_apply,
    ExteriorAlgebraResults.wedge_decomposable, ExteriorAlgebraResults.determinant_normalization,
    Matrix.det_fin_two]
  rfl

def atPair (x : M) (v : Fin 2 → TS S x) : smoothFormValue S 2 →ₗ[ℝ] ℝ where
  toFun a := ExteriorData.evaluate (TS S x) 2 (a.val x) v
  map_add' a b := congrArg (fun e : AlternatingMap ℝ (TS S x) ℝ (Fin 2) => e v)
    (map_add (ExteriorData.evaluate (TS S x) 2) (a.val x) (b.val x))
  map_smul' c a := congrArg (fun e : AlternatingMap ℝ (TS S x) ℝ (Fin 2) => e v)
    (map_smul (ExteriorData.evaluate (TS S x) 2) c (a.val x))

theorem dterm {f g : M → ℝ} (hf : PartitionData.ScalarSmooth S.smoothStructure.val f)
    (hg : PartitionData.ScalarSmooth S.smoothStructure.val g) (x : M) (v : Fin 2 → TS S x) :
    atPair x v (exteriorDerivativeValue S 1 (term hf hg)) =
      -(dFunction S g hg x (v 0) * dFunction S f hf x (v 1) -
        dFunction S g hg x (v 1) * dFunction S f hf x (v 0)) := by
  let D := (canonicalCalculusValue S).val
  let A := exteriorDerivativeValue S 0 (zeroForm hg)
  let B := zeroForm hf
  have sq : D.D 1 A.val = 0 := D.axioms.square 0 _ ((D.mem_forms _ _).mp (zeroForm hg).property)
  have e : D.D 1 (fieldWedge A.val B.val) x = -wedge (V := TS S x) (k := 1) (l := 1) (A.val x) (D.D 0 B.val x) := by
    apply Subtype.ext
    have h := D.axioms.leibniz 1 0 _ _ ((D.mem_forms _ _).mp A.property)
      ((D.mem_forms _ _).mp B.property) x
    simp only [sq,Pi.zero_apply,map_zero,LinearMap.zero_apply,pow_one,neg_one_smul] at h
    exact h.trans (zero_add _)
  change ExteriorData.evaluate _ 2 (D.D 1 (fieldWedge A.val B.val) x) v = _
  rw [e, map_neg (ExteriorData.evaluate (TS S x) 2), neg_apply]
  change -(ExteriorData.evaluate _ 2 (wedge (V := TS S x) (k := 1) (l := 1) (D.D 0 (FormPullbackData.scalarField S g) x)
    (D.D 0 (FormPullbackData.scalarField S f) x)) v) = _
  rw [D.axioms.function_rule g hg, D.axioms.function_rule f hf, wedge_eval]

theorem dcontact {f : M → ℂ} (hf : CS S f) (x : M) (v : Fin 2 → TS S x) :
    atPair x v (exteriorDerivativeValue S 1 (contact hf)) =
      2 * (conj (dz hf x (v 0)) * dz hf x (v 1)).im := by
  rw [contact, map_sub (exteriorDerivativeValue S 1), map_sub (atPair x v), dterm, dterm]
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
  change -((dz hf x (v 0)).im * (dz hf x (v 1)).re -
    (dz hf x (v 1)).im * (dz hf x (v 0)).re) -
    -((dz hf x (v 0)).re * (dz hf x (v 1)).im -
    (dz hf x (v 1)).re * (dz hf x (v 0)).im) = _
  ring
end Differential
section Chart
open TangentData CovectorData TangentBundleData
open scoped Topology ComplexConjugate
variable {n : ℕ} {M : Type} [TopologicalSpace M] {S : Manifold n .euclidean M}

theorem cs_post {f : M → ℂ} (hf : CS S f) {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    CS S (g ∘ f) := by
  intro x hx
  obtain ⟨hc,h⟩ := hf x hx
  refine ⟨hg.continuous.continuousAt.comp hc,?_⟩
  intro c he hy
  obtain ⟨W,ho,hw,F,hF,eq⟩ := h c he hy
  refine ⟨W,ho,hw,g ∘ F,hg.comp_contDiffOn hF,?_⟩
  filter_upwards [eq] with y e
  exact congrArg g e

def chartZ (G : LineIntegral.Atlas) (p : Projective.Lines ℂ 1) : ℂ :=
  G.coords.symm (G.chart 0 p).val 0

lemma smoothZ (G : LineIntegral.Atlas) {j : M → Projective.Lines ℂ 1}
    (hj : IsSmooth S G.model j) (hr : ∀ y, j y ∈ (G.chart 0).source) :
    CS S (chartZ G ∘ j) := by
  let l : ModelData.Euclidean 2 →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj 0).comp G.coords.symm.toContinuousLinearMap
  intro x _
  refine ⟨l.continuous.continuousAt.comp
    (continuous_subtype_val.continuousAt.comp
      (((G.chart 0).continuousAt (hr x)).comp (hj x).1)),?_⟩
  intro c he hy
  obtain ⟨W,ho,hw,F,hF,eq⟩ := (hj x).2 c he (G.chart 0) (G.smooth 0) hy (hr x)
  refine ⟨W,ho,hw,l ∘ F,l.contDiff.comp_contDiffOn hF,?_⟩
  filter_upwards [eq] with y e
  exact congrArg l e

lemma coordZ (G : LineIntegral.Atlas)
    (hc : ∀ v, G.coords v 0 = (v 0).re ∧ G.coords v 1 = (v 0).im)
    (y : Projective.Lines ℂ 1) :
    (chartZ G y).re = (G.chart 0 y).val 0 ∧ (chartZ G y).im = (G.chart 0 y).val 1 := by
  simpa only [chartZ, ContinuousLinearEquiv.apply_symm_apply] using
    And.intro (hc (G.coords.symm (G.chart 0 y).val)).1.symm
      (hc (G.coords.symm (G.chart 0 y).val)).2.symm

lemma chartVelocity (G : LineIntegral.Atlas)
    (hc : ∀ v, G.coords v 0 = (v 0).re ∧ G.coords v 1 = (v 0).im)
    (K : FiberCoordinates G.model) (p : Projective.Lines ℂ 1) (hp : p ∈ (G.chart 0).source)
    (j : Projective.Lines ℂ 1 → Projective.Lines ℂ 1) (hj : j =ᶠ[𝓝 p] id)
    (h : CS G.model (chartZ G ∘ j)) :
    let v := coordinateVector K (G.chart 0) (G.smooth 0) p hp
    dz h p (v 0) = 1 ∧ dz h p (v 1) = Complex.I := by
  let v := coordinateVector K (G.chart 0) (G.smooth 0) p hp
  obtain ⟨a,ha,e⟩ := K.isCoordinates (G.chart 0) (G.smooth 0) p hp
  have r : functionGerm G.model _ (component h Complex.reCLM) p = a 0 := by
    apply Subtype.ext
    rw [ha]
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [hj] with y hy
    exact (congrArg (fun q => (chartZ G q).re) hy).trans (coordZ G hc y).1
  have t : functionGerm G.model _ (component h Complex.imCLM) p = a 1 := by
    apply Subtype.ext
    rw [ha]
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [hj] with y hy
    exact (congrArg (fun q => (chartZ G q).im) hy).trans (coordZ G hc y).2
  dsimp only [dz]
  rw [r,t]
  constructor <;> apply Complex.ext <;>
    simp [← e,coordinateVector]
end Chart
section Transport
open scoped Topology ComplexConjugate
open Geo0702SpinConnection
open private differential_congr_germ transportTangent from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.LiftConnection
local notation "Tan" => TangentData.TangentSpace
variable {n m : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold n .euclidean M} {T : Manifold m .euclidean N}

lemma atPairPull {f : N → M} (hf : IsSmooth T S f) (x : N) (v : Fin 2 → Tan T x)
    (a : smoothFormValue S 2) :
    atPair x v (pullbackValue f hf 2 a) =
      atPair (f x) (fun i => differential T S f hf x (v i)) a :=
  FormPullbackResults.pullback_apply T S f (differential T S f hf) 2 a.val x v

lemma atPairLocal {j : M → M} (hj : IsSmooth S S j) (x : M) (v : Fin 2 → Tan S x)
    (e : j =ᶠ[𝓝 x] id) (a : smoothFormValue S 2) :
    atPair x v (pullbackValue j hj 2 a) = atPair x v a := by
  have E := (differential_exists S S id
    (manifoldContDiff_id _ _ S.smoothStructure.property.1) x).unique
    (differential_congr_germ e (differential_spec S S j hj x)) (differential_id S x)
  have tr {p q : M} (h : p = q) (u : Fin 2 → Tan S p) :
      atPair p u a = atPair q (fun i => transportTangent (T := S) h (u i)) a := by
    cases h; rfl
  rw [atPairPull, tr e.eq_of_nhds]
  exact congrArg (fun w => atPair x w a) (funext fun i => LinearMap.congr_fun E (v i))

lemma scaledSumComp {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (d : V →ₗ[ℝ] W) (l : W →ₗ[ℝ] ℝ) (a b : V) (c x y : ℝ)
    (ha : l (d a) = x) (hb : l (d b) = y) : l (d (c • (a + b))) = c * (x + y) := by
  rw [map_smul, map_add, map_smul, map_add, ha, hb, smul_eq_mul]

lemma dsumAt {a b : M → ℂ} (ha : CS S a) (hb : CS S b) (x : M) (v : Fin 2 → Tan S x) :
    atPair x v (exteriorDerivativeValue S 1
      ((-(2 * Real.pi)⁻¹) • (contact ha + contact hb))) =
      -(2 * Real.pi)⁻¹ * (2 * (conj (dz ha x (v 0)) * dz ha x (v 1)).im +
        2 * (conj (dz hb x (v 0)) * dz hb x (v 1)).im) :=
  scaledSumComp (V := smoothFormValue S 1) (W := smoothFormValue S 2)
    (exteriorDerivativeValue S 1) (atPair (S := S) x v)
    (contact ha) (contact hb) (-(2 * Real.pi)⁻¹) _ _ (dcontact ha x v) (dcontact hb x v)

lemma composedDz {s : N → M} (hs : IsSmooth T S s) {a : M → ℂ}
    (ha : CS S a) {f : N → ℂ} (hf : CS T f) (ea : a ∘ s = f)
    (x : N) (v : Tan T x) :
    dz ha (s x) (differential T S s hs x v) = dz hf x v := by
  subst f
  exact (dz_comp ha hs hf x v).symm

lemma pairDerivative {s : N → M} (hs : IsSmooth T S s) {a b : M → ℂ}
    (ha : CS S a) (hb : CS S b) {f g : N → ℂ} (hf : CS T f) (hg : CS T g)
    (ea : a ∘ s = f) (eb : b ∘ s = g) (x : N) (v : Fin 2 → Tan T x) :
    atPair x v (pullbackValue s hs 2 (exteriorDerivativeValue S 1
      ((-(2 * Real.pi)⁻¹) • (contact ha + contact hb)))) =
      -(2 * Real.pi)⁻¹ * (2 * (conj (dz hf x (v 0)) * dz hf x (v 1)).im +
        2 * (conj (dz hg x (v 0)) * dz hg x (v 1)).im) := by
  have E := atPairPull hs x v (exteriorDerivativeValue S 1
    ((-(2 * Real.pi)⁻¹) • (contact ha + contact hb)))
  have F := dsumAt ha hb (s x) (fun i => differential T S s hs x (v i))
  exact E.trans (F.trans (congrArg₂ (fun u w : ℂ => -(2 * Real.pi)⁻¹ * (2 * u.im + 2 * w.im))
    (congrArg₂ (fun a b : ℂ => conj a * b) (composedDz hs ha hf ea x (v 0))
      (composedDz hs ha hf ea x (v 1)))
    (congrArg₂ (fun a b : ℂ => conj a * b) (composedDz hs hb hg eb x (v 0))
      (composedDz hs hb hg eb x (v 1)))))
end Transport
section Norm
open CovectorData
open scoped ComplexConjugate
variable {n : ℕ} {M : Type} [TopologicalSpace M] {S : Manifold n .euclidean M}

lemma normDifferential {a b c : M → ℝ} (ha : PartitionData.ScalarSmooth S.smoothStructure.val a)
    (hb : PartitionData.ScalarSmooth S.smoothStructure.val b)
    (hc : PartitionData.ScalarSmooth S.smoothStructure.val c)
    (h : ∀ y, a y * a y + b y * b y + c y * c y = 1)
    (x : M) (v : TangentData.TangentSpace S x) :
    a x * v.val (functionGerm S a ha x) + b x * v.val (functionGerm S b hb x) +
      c x * v.val (functionGerm S c hc x) = 0 := by
  let A := functionGerm S a ha x
  let B := functionGerm S b hb x
  let C := functionGerm S c hc x
  have e : A * A + B * B + C * C = 1 := by
    apply Subtype.ext
    exact congrArg (Filter.Germ.ofFun (l := nhds x)) (funext h)
  have he := congrArg v.val e
  rw [map_add,map_add,v.property A A,v.property B B,v.property C C] at he
  have hone : v.val 1 = 0 := by
    have h1 := v.property 1 1
    simp only [one_mul,map_one] at h1
    linarith
  rw [hone] at he
  change a x * v.val A + a x * v.val A + (b x * v.val B + b x * v.val B) +
    (c x * v.val C + c x * v.val C) = 0 at he
  change a x * v.val A + b x * v.val B + c x * v.val C = 0
  linarith

/-- Differentiate the unit-frame constraint along the two axes. The weighted sum of those constraints eliminates the unknown radial derivatives. -/
lemma normalizedArea (z a b r s : ℂ) (ha : a.im = 0) (hr : r.im = 0) (hs : s.im = 0)
    (hb : b = z * a)
    (h0 : a.re * r.re + b.re * (1 * a + z * r).re + b.im * (1 * a + z * r).im = 0)
    (h1 : a.re * s.re + b.re * (Complex.I * a + z * s).re +
      b.im * (Complex.I * a + z * s).im = 0) :
    (1 + z.re ^ 2 + z.im ^ 2) * ((conj r * s).im +
      (conj (1 * a + z * r) * (Complex.I * a + z * s)).im) = a.re ^ 2 := by
  subst b
  simp only [Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.add_re,Complex.conj_im,
    Complex.conj_re,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,ha,hr,hs] at *
  linear_combination z.re * h0 + z.im * h1

open LineIntegral
lemma frameArea {f : M → ℂ} (hf : CS S f) (hu : CS S (u ∘ f)) (hw : CS S (w ∘ f))
    (x : M) (v : Fin 2 → TangentData.TangentSpace S x)
    (h0 : dz hf x (v 0) = 1) (h1 : dz hf x (v 1) = Complex.I)
    (unit : ∀ z, (u z).re * (u z).re + (w z).re * (w z).re + (w z).im * (w z).im = 1) :
    den (f x) * ((conj (dz hu x (v 0)) * dz hu x (v 1)).im +
      (conj (dz hw x (v 0)) * dz hw x (v 1)).im) = (u (f x)).re ^ 2 := by
  have dr (i) : (dz hu x (v i)).im = 0 := by
    have e : functionGerm S _ (component hu Complex.imCLM) x = 0 := by
      apply Subtype.ext
      exact congrArg (Filter.Germ.ofFun (l := nhds x))
        (show (fun y => (u (f y)).im) = fun _ => (0:ℝ) by funext y; simp [u])
    exact (congrArg (v i).val e).trans (map_zero _)
  have d (i) := dz_mul hf hu hw (fun _ => rfl) x (v i)
  have h (i) : (u (f x)).re * (dz hu x (v i)).re + (w (f x)).re * (dz hw x (v i)).re +
      (w (f x)).im * (dz hw x (v i)).im = 0 :=
    normDifferential (component hu Complex.reCLM) (component hw Complex.reCLM)
      (component hw Complex.imCLM) (fun y => unit (f y)) x (v i)
  rw [d 0, d 1, h0, h1]
  apply normalizedArea (f x) (u (f x)) (w (f x)) _ _ (by simp [u]) (dr 0) (dr 1) rfl
  · simpa only [d 0,h0,Function.comp_apply] using h 0
  · simpa only [d 1,h1,Function.comp_apply] using h 1
end Norm
section Frame
open LineIntegral
open scoped ComplexConjugate ContDiff

theorem unitEntries (p : Sphere) :
    conj (entry 0 p) * entry 0 p + conj (entry 1 p) * entry 1 p = 1 := by
  have h := SmoothGrass.entries_pair p (Pi.single 0 1) (Pi.single 0 1)
  rw [Matrix.mulVec_single_one] at h
  simpa [pairing, Fin.sum_univ_two, Fin.sum_univ_one, entry, Matrix.col] using h

lemma realUnit (z : ℂ) :
    (u z).re * (u z).re + (w z).re * (w z).re + (w z).im * (w z).im = 1 := by
  have e := congrArg Complex.re (norm_frame z)
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re,
    u,Complex.ofReal_im] at e
  simpa [u,add_assoc] using e

theorem areaDensity (z : ℂ) (a b : ℝ) (e : den z * (a + b) = (u z).re ^ 2) :
    -(2 * Real.pi)⁻¹ * (2 * a + 2 * b) = density A z := by
  rw [rho, ← den_norm]
  have hd := den_pos z
  have hp := Real.pi_pos
  have he : (u z).re ^ 2 = (den z)⁻¹ := by
    simp [u,inv_pow,Real.sq_sqrt hd.le]
  rw [he] at e
  have h : den z ^ 2 * (a + b) = 1 := by
    rw [sq,mul_assoc,e,mul_inv_cancel₀ hd.ne']
  field_simp
  linear_combination -h

def unitVector (z : ℂ) : Projective.Sphere ℂ 1 :=
  ⟨WithLp.toLp 2 (frame 0 z), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have e := realUnit z
    have h : ‖u z‖ ^ 2 + ‖w z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply,Complex.normSq_apply]
      simpa [u,add_assoc] using e
    change Real.sqrt (‖u z‖ ^ 2 + ‖w z‖ ^ 2) = 1
    rw [h,Real.sqrt_one]⟩

def lift (z : ℂ) : Sphere := Projective.frame (unitVector z)

lemma lift_entries (z : ℂ) (i : Fin 2) : entry i (lift z) = frame 0 z i := by
  change columns (Projective.frame (unitVector z)) 0 i.val = _
  rw [Projective.column_frame, Projective.pad_apply]
  rfl

lemma lift_projects (G : Atlas) (y : Projective.Lines ℂ 1) (hy : y ∈ (G.chart 0).source) :
    spanMap (lift (chartZ G y)) = y := by
  have h : point G 0 (chartZ G y) = y := by
    have h₁ : (fun _ : Fin 1 => chartZ G y) = G.coords.symm (G.chart 0 y).val := by
      funext i
      rw [Subsingleton.elim i (0 : Fin 1)]
      rfl
    unfold point
    simp only [h₁,ContinuousLinearEquiv.apply_symm_apply]
    exact (G.chart 0).left_inv hy
  apply Projective.line_ext
  exact (Projective.unitLine_span (unitVector (chartZ G y))).trans
    ((spans G 0 (chartZ G y)).symm.trans (congrArg Grass.Plane.space h))

lemma lift_smooth {n : ℕ} {M : Type} [TopologicalSpace M] {S : Manifold n .euclidean M}
    {C : Model} {B : Principal C S Sphere} (test : Plots B)
    {m : ℕ} {N : Type} [TopologicalSpace N] {T : Manifold m .euclidean N}
    {f : N → ℂ} (hf : CS T f) : IsSmooth T B.totalManifold (lift ∘ f) := by
  apply (test T _).mpr
  intro i j
  rw [Subsingleton.elim j (0 : Fin 1)]
  change CS T (fun y => entry i (lift (f y)))
  simp_rw [lift_entries]
  fin_cases i
  · exact cs_post hf smoothU
  · exact cs_post hf computeIntegral.2.1
end Frame
section Affine
open LineIntegral TangentBundleData CovectorData LocalIntegrationData
open scoped Topology
variable {n : ℕ} {M : Type} [TopologicalSpace M] {S : Manifold n .euclidean M}
  {C : Model} {B : Principal C S Sphere}

lemma pulledDensity (test : Plots B) (G : Atlas) (p : Projective.Lines ℂ 1)
    (f : Projective.Lines ℂ 1 → ℂ) (hf : CS G.model f)
    (v : Fin 2 → TangentData.TangentSpace G.model p)
    (h0 : dz hf p (v 0) = 1) (h1 : dz hf p (v 1) = Complex.I) :
    atPair p v (pullbackValue _ (lift_smooth test hf) 2
      (exteriorDerivativeValue B.totalManifold 1 (projectionPotential test))) =
      density A (f p) := by
  have e0 : entry 0 ∘ (lift ∘ f) = u ∘ f := by
    funext y
    exact lift_entries (f y) 0
  have e1 : entry 1 ∘ (lift ∘ f) = w ∘ f := by
    funext y
    exact lift_entries (f y) 1
  have hu := cs_post hf smoothU
  have hw := cs_post hf computeIntegral.2.1
  exact (pairDerivative (lift_smooth test hf) (entrySmooth test 0) (entrySmooth test 1)
    hu hw e0 e1 p v).trans (areaDensity _ _ _ (frameArea hf hu hw p v h0 h1 realUnit))

/-- Compress the whole source into the affine chart by a map equal to the identity near the evaluation point. This allows a global smooth lift without changing the tangent vectors at that point. -/
lemma affineCoefficient (G : Atlas)
    (hc : ∀ v, G.coords v 0 = (v 0).re ∧ G.coords v 1 = (v 0).im)
    (K : FiberCoordinates G.model) (ω : smoothFormValue G.model 2)
    (test : Plots B) (law : ∀ (j : Projective.Lines ℂ 1 → Projective.Lines ℂ 1)
      (hj : IsSmooth G.model G.model j) (hr : ∀ y, j y ∈ (G.chart 0).source),
      pullbackValue j hj 2 ω = pullbackValue _ (lift_smooth test (smoothZ G hj hr)) 2
        (exteriorDerivativeValue B.totalManifold 1 (projectionPotential test))) (z : ℂ) :
    coordinateCoefficient K (G.chart 0) (G.smooth 0) ω.val
      (G.coords (fun _ => z)) = density A z := by
  let q : ModelData.ModelSpace 2 .euclidean := ⟨G.coords (fun _ => z), Set.mem_univ _⟩
  have hq : q ∈ (G.chart 0).target := by rw [G.target]; exact Set.mem_univ _
  let p := (G.chart 0).symm q
  have hp : p ∈ (G.chart 0).source := (G.chart 0).map_target hq
  let v := coordinateVector K (G.chart 0) (G.smooth 0) p hp
  obtain ⟨j,hj,hr,he⟩ := ConnectionCharts.compress G.model p _
    ((G.chart 0).open_source.mem_nhds hp)
  have hf := smoothZ G hj hr
  obtain ⟨h0,h1⟩ := chartVelocity G hc K p hp j he hf
  have ez : (chartZ G ∘ j) p = z := by
    rw [Function.comp_apply, he.eq_of_nhds, id_eq, chartZ]
    rw [show G.chart 0 p = q from (G.chart 0).right_inv hq]
    exact congrFun (G.coords.symm_apply_apply (fun _ => z)) 0
  unfold coordinateCoefficient extendModel
  rw [dite_eq_left (show G.coords (fun _ => z) ∈ ModelData.modelSet 2 .euclidean from Set.mem_univ _)]
  change modelCoefficient K _ _ ω.val q = _
  rw [modelCoefficient, dite_eq_left hq]
  change atPair p v ω = _
  rw [← atPairLocal hj p v he, law j hj hr]
  exact (pulledDensity test G p _ hf v h0 h1).trans (congrArg (density A) ez)
end Affine

theorem onProjectiveLine (G : LineIntegral.Atlas)
    (hc : ∀ v, G.coords v 0 = (v 0).re ∧ G.coords v 1 = (v 0).im)
    {n : ℕ} {S : Manifold n .euclidean (Projective.Lines ℂ 1)}
    (C : Model) (Q : homogeneous C.H 1) (hQ : Normalized C Q)
    (B : Principal C S Sphere) (proj : B.proj = spanMap)
    (act : ∀ p g, B.action.act p g = Grass.right p g) (ht : Plots B)
    (F : ChernWeil.Assignment B) (hf : IsSmooth G.model S id) :
    ∃ (ω : ChernWeil.ClosedForm G.model 2) (K : TangentBundleData.FiberCoordinates G.model),
      deRhamPullbackValue id hf 2 (F.hom 1 Q) = deRhamClassValue G.model 2 ω ∧
      ∀ z : ℂ, LocalIntegrationData.coordinateCoefficient K (G.chart 0) (G.smooth 0)
        ω.val.val (G.coords (fun _ => z)) = LineIntegral.density LineIntegral.A z := by
  have pot : Potential B Q (projectionPotential ht) := gaugeLaw (C := C) (S := S) (B := B) ht act unitEntries Q hQ
  have res := realizeOnPlot (M := Projective.Lines ℂ 1) (N := Projective.Lines ℂ 1)
    (G := ↥U) (L := C.L) (H := C.H) (S := S) (B := B) (T := G.model) (f := id)
    F Q (projectionPotential ht) pot hf
  let ω : ChernWeil.ClosedForm G.model 2 := res.choose
  have hx := res.choose_spec
  let K := (cotangentValue G.model).tangent.fiberCoordinates
  refine ⟨ω,K,hx.1,affineCoefficient (C := C) (S := S) (B := B) G hc K ω.val ht ?_⟩
  intro j hj hr
  refine hx.2 (R := G.model) (j := j) (s := lift ∘ (chartZ G ∘ j)) hj
    (lift_smooth ht (smoothZ G hj hr)) ?_
  intro y
  exact (congrFun proj _).trans (lift_projects G (j y) (hr y))

theorem result : resultType := by
  intro G hc C Q hQ D B proj act test F
  have hf := (SmoothGrass.projectiveCompatible G D).1
  exact ⟨hf,onProjectiveLine G hc (S := D.model) C Q hQ B proj act test F hf⟩

end JointTopology.Bundles.HopfCurvature
