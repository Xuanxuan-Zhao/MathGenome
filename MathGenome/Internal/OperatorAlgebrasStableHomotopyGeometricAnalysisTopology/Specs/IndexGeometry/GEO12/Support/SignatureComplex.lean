import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignatureTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Operators
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
noncomputable section
namespace IndexGeometry.GEO12.SignatureTrace.DeRhamBundle
open scoped _root_.Manifold ContDiff
open Geometry Forms TensorCalculus Module Filter Topology
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {M : Manifold} {p : ℕ} {U : Set M}

abbrev Space (M : Manifold) (p : ℕ) :=
  AlternatingMap ℝ (Geometry.Model M) ℂ (Fin p)

def evaluate (M : Manifold) (p : ℕ) :
    Space M p →ₗ[ℂ] ((Fin p → Fin M.dim) → ℂ) where
  toFun u t := u (Pi.basisFun ℝ (Fin M.dim) ∘ t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma evaluate_inj : Function.Injective (evaluate M p) := by
  intro u v h
  apply (Pi.basisFun ℝ (Fin M.dim)).ext_alternating
  intro t _
  exact congrFun h t

local instance spaceFinite : FiniteDimensional ℂ (Space M p) :=
  FiniteDimensional.of_injective (evaluate M p) evaluate_inj

def columns (M : Manifold) (p : ℕ) := (finBasis ℂ (Space M p)).equivFun

open scoped Classical in
def trivial (a x : M) : Tangent M x ≃ₗ[ℝ] Geometry.Model M :=
  if h : x ∈ chartDomain a then
    (isInvertible_mfderiv_extChartAt (I := M.model) h).choose.toLinearEquiv
  else (tangentSpaceCastModel M.model x).toLinearEquiv

lemma trivial_apply {a x : M} (hx : x ∈ chartDomain a) (v : Tangent M x) :
    trivial a x v = components a x v := by
  unfold trivial
  rw [dite_eq_left hx]
  exact DFunLike.congr_fun (isInvertible_mfderiv_extChartAt (I := M.model) hx).choose_spec v

lemma trivial_symm {a x : M} (hx : x ∈ chartDomain a) (i : Fin M.dim) :
    (trivial a x).symm (Pi.basisFun ℝ (Fin M.dim) i) = coordField a i x := by
  apply (trivial a x).injective
  rw [LinearEquiv.apply_symm_apply,trivial_apply hx]
  unfold coordField Geometry.extend
  unfold components
  erw [mfderiv_extChartAt_self]
  exact (isInvertible_mfderiv_extChartAt (I := M.model) hx).inverse_apply_eq.mp rfl

def localForm (p : ℕ) (a x : M) : FormAt x ℂ p ≃ₗ[ℂ] Space M p where
  toFun u := u.compLinearMap (trivial a x).symm.toLinearMap
  invFun u := u.compLinearMap (trivial a x).toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := by
    apply AlternatingMap.ext
    intro v
    simp
  right_inv u := by
    apply AlternatingMap.ext
    intro v
    simp

def coords (p : ℕ) (a x : M) := (localForm p a x).trans (columns M p)

lemma linear_smooth {ι : Type} [Fintype ι] (hU : IsOpen U)
    (L : (ι → ℂ) →ₗ[ℂ] ℂ) (f : M → ι → ℂ)
    (hf : ∀ i, ScalarOn M U (fun x => f x i)) :
    ScalarOn M U (fun x => L (f x)) := by
  classical
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  have h : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞
      (fun y => ∑ i, f y i • L (Pi.basisFun ℂ ι i)) x := by
    apply ContMDiffAt.sum
    intro i _
    exact ContMDiffAt.clm_apply (contMDiffAt_const
      (c := ContinuousLinearMap.mul ℝ ℂ (L (Pi.basisFun ℂ ι i))))
      ((hf i).contMDiffAt (hU.mem_nhds hx)) |>.congr_of_eventuallyEq
        (Eventually.of_forall fun y => mul_comm _ _)
  apply h.congr_of_eventuallyEq
  filter_upwards with y
  have he := congrArg L ((Pi.basisFun ℂ ι).sum_repr (f y))
  simpa only [Pi.basisFun_repr,map_sum,map_smul] using he.symm

lemma smooth_coords {a : M} (ho : IsOpen U) (hs : U ⊆ chartDomain a)
    (u : ScalarForm M ℂ p)
    (hu : ∀ t : Fin p → Fin M.dim, ScalarOn M U
      (fun x => u x (fun j => coordField a (t j) x))) :
    ∀ i, ScalarOn M U (fun x => coords p a x (u x) i) := by
  obtain ⟨L,hL⟩ := (evaluate M p).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr evaluate_inj)
  intro i
  let f := fun x => evaluate M p (localForm p a x (u x))
  have hf (t) : ScalarOn M U (fun x => f x t) := by
    apply (hu t).congr
    intro x hx
    change u x (fun j => (trivial a x).symm (Pi.basisFun ℝ (Fin M.dim) (t j))) = _
    simp only [trivial_symm (hs hx)]
  apply (linear_smooth ho (((LinearMap.proj i).comp
    (columns M p).toLinearMap).comp L) f hf).congr
  intro x _
  have he : L (f x) = localForm p a x (u x) :=
    DFunLike.congr_fun hL (localForm p a x (u x))
  change _ = columns M p (L (f x)) i
  rw [he]
  rfl

lemma field_smooth {a : M} (_ho : IsOpen U) (hs : U ⊆ chartDomain a)
    (i : Fin M.dim) : VectorFieldOn M U (coordField a i) := by
  intro y hy
  let t := trivializationAt (Geometry.Model M) (TangentSpace M.model) a
  have ht (z : M) (hz : z ∈ chartDomain a) : z ∈ t.baseSet := by
    simpa [t,TangentBundle.trivializationAt_baseSet,chartDomain] using hz
  apply ContMDiffAt.contMDiffWithinAt
  apply (t.contMDiffAt_section_iff (s := coordField a i) (ht y (hs hy))).mpr
  apply (contMDiffAt_const (c := components a a (basis a i))).congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source a).mem_nhds (hs hy)] with z hz
  rw [← t.continuousLinearMapAt_apply_of_mem ℝ (ht z hz),
    TangentBundle.continuousLinearMapAt_trivializationAt (by simpa using hz)]
  exact ((isInvertible_mfderiv_extChartAt hz).inverse_apply_eq.mp rfl).symm

lemma smooth_component {a : M} (ho : IsOpen U) (hs : U ⊆ chartDomain a)
    {X : TangentField M} (hX : VectorFieldOn M U X) {x : M} (hx : x ∈ U)
    (i : Fin M.dim) : ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ (fun y => coframe a i y (X y)) x := by
  let t := trivializationAt (Geometry.Model M) (TangentSpace M.model) a
  have ht (z : M) (hz : z ∈ U) : z ∈ t.baseSet := by
    simpa [t,TangentBundle.trivializationAt_baseSet,chartDomain] using hs hz
  have h := (t.contMDiffAt_section_iff (s := X) (ht x hx)).mp (hX.contMDiffAt (ho.mem_nhds hx))
  apply ((ContinuousLinearMap.proj i : Geometry.Model M →L[ℝ] ℝ).contMDiff.contMDiffAt.comp x h).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hx] with z hz
  simp only [Function.comp_apply]
  rw [← t.continuousLinearMapAt_apply_of_mem ℝ (ht z hz),
    TangentBundle.continuousLinearMapAt_trivializationAt (by simpa [chartDomain] using hs hz)]
  rfl

lemma smooth_eval {a : M} (ho : IsOpen U) (hs : U ⊆ chartDomain a)
    (u : ScalarForm M ℂ p)
    (hu : ∀ i, ScalarOn M U (fun x => coords p a x (u x) i))
    (X : Fin p → TangentField M) (hX : ∀ j, VectorFieldOn M U (X j)) :
    ScalarOn M U (fun x => u x (fun j => X j x)) := by
  let f := fun x => coords p a x (u x)
  let F := fun t x => evaluate M p ((columns M p).symm (f x)) t
  have hf (t) : ScalarOn M U (F t) :=
    linear_smooth ho (((LinearMap.proj t).comp (evaluate M p)).comp
      (columns M p).symm.toLinearMap) f hu
  intro x hx
  have hn := ho.mem_nhds hx
  let w := fun (t : Fin p → Fin M.dim) y => ∏ j, coframe a (t j) y (X j y)
  have hw (t) : ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ (w t) x := by
    apply ContMDiffAt.prod
    intro j _
    exact smooth_component ho hs (hX j) hx (t j)
  have H : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (fun y => ∑ t, w t y • F t y) x :=
    ContMDiffAt.sum fun t _ => (hw t).smul ((hf t).contMDiffAt hn)
  apply ContMDiffAt.contMDiffWithinAt
  apply H.congr_of_eventuallyEq
  filter_upwards [hn] with y hy
  let v := fun j => trivial a y (X j y)
  let b := Pi.basisFun ℝ (Fin M.dim)
  have he := (localForm p a y (u y)).toMultilinearMap.map_sum (α := fun _ => Fin M.dim)
    (fun j i => b.repr (v j) i • b i)
  simp only [Basis.sum_repr, MultilinearMap.map_smul_univ] at he
  have hleft : u y (fun j => X j y) = localForm p a y (u y) v := by
    change _ = u y (fun j => (trivial a y).symm (trivial a y (X j y)))
    simp only [LinearEquiv.symm_apply_apply]
  refine hleft.trans (he.trans ?_)
  refine Finset.sum_congr rfl fun t _ => ?_
  have ht : (columns M p).symm (f y) = localForm p a y (u y) :=
    (columns M p).symm_apply_apply _
  unfold F w
  rw [ht]
  simp only [b,Pi.basisFun_repr,v,trivial_apply (hs hy)]
  rfl

def bundle (M : Manifold) (p : ℕ) : SmoothBundle M ℂ where
  rank := finrank ℂ (Space M p)
  fiber x := FormAt x ℂ p
  patch := chartDomain
  opened := isOpen_extChartAt_source
  covers := mem_extChartAt_source
  coord := coords p
  transition := by
    intro a b v i
    have ho := (isOpen_extChartAt_source (I := M.model) a).inter
      (isOpen_extChartAt_source (I := M.model) b)
    apply smooth_coords ho Set.inter_subset_left (fun x => (coords p b x).symm v) _ i
    intro t
    apply smooth_eval ho Set.inter_subset_right _ _ _
      (fun j => field_smooth ho Set.inter_subset_left (t j))
    intro k
    simp only [LinearEquiv.apply_symm_apply]
    exact contMDiffOn_const

open Operators
abbrev Family (M : Manifold) := fun j : Fin (M.dim+1) => bundle M j.val
abbrev Differentials (M : Manifold) :=
  ∀ p, DifferentialOperator (bundle M p) (bundle M (p+1)) 1

def arrows (D : Differentials M) : Arrows (Family M) :=
  fun i j h => Eq.rec (motive := fun q _ => DifferentialOperator (bundle M i.val) (bundle M q) 1) (D i.val) h

def assemble (D : Differentials M)
    (sq : ∀ j, (block (arrows D) j (nextDeg j)).comp (block (arrows D) (prev j) j) = 0) :
    FirstOrderComplex M ℂ (M.dim+1) := ⟨Family M, arrows D, sq⟩

structure Realization (M : Manifold) where
  D : Differentials M
  graph : ∀ p s, DeRham s.val ((D p).act s).val
  square : ∀ j, (block (arrows D) j (nextDeg j)).comp (block (arrows D) (prev j) j) = 0
  elliptic : (assemble D square).Elliptic

abbrev Realization.complex (R : Realization M) := assemble R.D R.square

def J (M : Manifold) (p : ℕ) : (bundle M p).sections →ₗ[ℂ] ScalarForm M ℂ p :=
  (bundle M p).sections.subtype

def SmoothOnOpen (U : Set M) (u : ScalarForm M ℂ p) : Prop :=
  ∀ V, IsOpen V → V ⊆ U → ∀ X : Fin p → TangentField M, (∀ i, VectorFieldOn M V (X i)) →
    ScalarOn M V (fun x => u x (fun i => X i x))

namespace Expected
def sectionOn_iff : Prop := ∀ {M : Manifold} {p : ℕ} {U : Set M}, IsOpen U →
  ∀ u : ScalarForm M ℂ p, (bundle M p).SectionOn U u ↔ SmoothOnOpen U u
def section_iff : Prop := ∀ {M : Manifold} {p : ℕ} (u : ScalarForm M ℂ p),
  u ∈ (bundle M p).sections ↔ SmoothScalar u
def realization : Prop := ∀ {M : Manifold}, Closed M → Nonempty (Realization M)
def onto : Prop := ∀ {M : Manifold} {p : ℕ} (u : ScalarForm M ℂ p), SmoothScalar u →
  ∃ s, J M p s = u
def cycles : Prop := ∀ {M : Manifold} (R : Realization M) (i : Fin (M.dim+1))
  (s : (bundle M i.val).sections), s ∈ R.complex.cycles i ↔ DeRham (J M i.val s) 0
def boundary : Prop := ∀ {M : Manifold} (R : Realization M) (i : Fin (M.dim+1))
  (s : (bundle M (prev i).val).sections),
  DeRhamCompare.Exact i.val (J M i.val (block R.complex.d (prev i) i s))
end Expected
end IndexGeometry.GEO12.SignatureTrace.DeRhamBundle
