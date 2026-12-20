import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LoopSets
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.HolonomyGroups
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702

open Set
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleData
open Specs.Geo0702.Holonomy.HolonomyGroups

open private fiberEquiv fiberEquiv_apply fiberEquiv_symm_apply markedTransport markedTransport_eq
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws

universe u v w

section

variable {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

/-- The full holonomy subgroup of the orthogonal group of the fibre at `p`. -/
def fullHolonomyGroup (C : BundleConnection B) (g : EuclideanMetric B)
    (hC : IsMetricCompatible C g.form) (p : M) :
    Subgroup (fiberOrthogonalGroup (g.form p)) :=
  Subgroup.closure (fullHolonomy C g hC p)

/-- The restricted holonomy subgroup of the orthogonal group of the fibre at `p`. -/
def restrictedHolonomyGroup (C : BundleConnection B) (g : EuclideanMetric B)
    (hC : IsMetricCompatible C g.form) (p : M) :
    Subgroup (fiberOrthogonalGroup (g.form p)) :=
  Subgroup.closure (restrictedHolonomy C g hC p)

end

variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

variable {a b c d : ℝ} {p q : M}
variable {C : BundleConnection B} {g : EuclideanMetric B}

private theorem reverse_transport_eq (γ : BasedPath S a b p q) (e : E p ≃ₗ[ℝ] E q)
    (he : ∀ x, e x = γ.parallelTransport C x) (y : E q) :
    e.symm y = γ.reverse.parallelTransport C y := by
  calc
    e.symm y = γ.reverse.parallelTransport C (γ.parallelTransport C (e.symm y)) :=
      ((γ.parallelTransport_reverse C).1 _).symm
    _ = _ := by rw [← he, e.apply_symm_apply]

private theorem basedTransport_linearEquiv (C : BundleConnection B) (γ : BasedPath S a b p q) :
    ∃ e : E p ≃ₗ[ℝ] E q, ∀ x, e x = γ.parallelTransport C x := by
  let s : Icc a b := ⟨a, left_mem_Icc.mpr γ.val.ordered⟩
  let t : Icc a b := ⟨b, right_mem_Icc.mpr γ.val.ordered⟩
  obtain ⟨L, hL, _⟩ := parallelTransportAt_linearEquiv C γ.val s t
  refine ⟨((fiberEquiv γ.property.1).symm.trans L).trans (fiberEquiv γ.property.2), ?_⟩
  intro x
  rw [← markedTransport_eq C γ x]
  change (∀ x, L x = parallelTransportAt C γ.val s t x) at hL
  change fiberEquiv γ.property.2 (L ((fiberEquiv γ.property.1).symm x)) =
    fiberCast γ.property.2 (parallelTransportAt C γ.val s t (fiberCast γ.property.1.symm x))
  exact (fiberEquiv_apply γ.property.2 _).trans
    (congrArg (fiberCast γ.property.2) ((hL _).trans
      (congrArg (parallelTransportAt C γ.val s t) (fiberEquiv_symm_apply γ.property.1 x))))

private theorem basedTransport_preserves (hC : IsMetricCompatible C g.form)
    (γ : BasedPath S a b p q) (x y : E p) :
    g.form q (γ.parallelTransport C x) (γ.parallelTransport C y) = g.form p x y := by
  have hcast {i j : M} (h : i = j) (v w : E i) :
      g.form j (fiberCast h v) (fiberCast h w) = g.form i v w := by
    cases h
    rfl
  rw [← markedTransport_eq C γ x, ← markedTransport_eq C γ y]
  let s : Icc a b := ⟨a, left_mem_Icc.mpr γ.val.ordered⟩
  let t : Icc a b := ⟨b, right_mem_Icc.mpr γ.val.ordered⟩
  let xs := fiberCast γ.property.1.symm x
  let ys := fiberCast γ.property.1.symm y
  change g.form q (fiberCast γ.property.2 (parallelTransportAt C γ.val s t xs))
    (fiberCast γ.property.2 (parallelTransportAt C γ.val s t ys)) = g.form p x y
  exact (hcast γ.property.2 _ _).trans
    ((parallelTransportAt_pairing C g.form g.smooth hC γ.val s t xs ys).trans
      (hcast γ.property.1.symm x y))

private theorem concat_null {γ : BasedLoop S a b p} {δ : BasedLoop S c d p}
    (hγ : γ.NullHomotopic) (hδ : δ.NullHomotopic) : (γ.concat δ).NullHomotopic := by
  change Path.Homotopic γ.toPath (Path.refl p) at hγ
  change Path.Homotopic δ.toPath (Path.refl p) at hδ
  change Path.Homotopic (γ.concat δ).toPath (Path.refl p)
  rw [BasedPath.toPath_concat]
  exact (hγ.hcomp hδ).trans (Path.Homotopic.refl_trans (Path.refl p))

private theorem reverse_null {γ : BasedLoop S a b p} (hγ : γ.NullHomotopic) :
    γ.reverse.NullHomotopic := by
  change Path.Homotopic γ.toPath (Path.refl p) at hγ
  change Path.Homotopic γ.reverse.toPath (Path.refl p)
  simpa only [BasedPath.toPath_reverse, Path.refl_symm] using hγ.symm₂

private noncomputable def conjugateLoop (γ : BasedPath S a b p q) (δ : BasedLoop S c d p) :
    BasedLoop S 0 1 q :=
  (γ.reverse.concat δ).concat γ

private theorem conjugateLoop_null (γ : BasedPath S a b p q) {δ : BasedLoop S c d p}
    (hδ : δ.NullHomotopic) : (conjugateLoop γ δ).NullHomotopic := by
  change Path.Homotopic δ.toPath (Path.refl p) at hδ
  change Path.Homotopic ((γ.reverse.concat δ).concat γ).toPath (Path.refl q)
  simp only [BasedPath.toPath_concat, BasedPath.toPath_reverse]
  have h := (Path.Homotopic.refl γ.toPath.symm).hcomp hδ
  exact ((h.trans (Path.Homotopic.trans_refl _)).hcomp
    (Path.Homotopic.refl γ.toPath)).trans (Path.Homotopic.symm_trans _)

private theorem conjugateLoop_transport (γ : BasedPath S a b p q) (δ : BasedLoop S c d p)
    (e : E p ≃ₗ[ℝ] E q) (D : E p ≃ₗ[ℝ] E p)
    (he : ∀ x, e x = γ.parallelTransport C x)
    (hD : ∀ x, D x = δ.parallelTransport C x) (y : E q) :
    ((e.symm.trans D).trans e) y = (conjugateLoop γ δ).parallelTransport C y := by
  simp only [conjugateLoop, BasedPath.parallelTransport_concat, LinearEquiv.trans_apply,
    he, hD, reverse_transport_eq γ e he]

/-- Take transports of all loops, or of just the null-homotopic loops when
the restriction is imposed. Both carriers have the same closure proof. -/
private def loopTransportGroup (C : BundleConnection B) (g : EuclideanMetric B)
    (p : M) (restricted : Prop) : Subgroup (fiberOrthogonalGroup (g.form p)) where
  carrier := {D | ∃ (a b : ℝ) (γ : BasedLoop S a b p), (restricted → γ.NullHomotopic) ∧
    ∀ x : E p, (D : E p ≃ₗ[ℝ] E p) x = γ.parallelTransport C x}
  one_mem' := by
    refine ⟨0, 0, BasedPath.constant S p le_rfl, ?_, ?_⟩
    · intro _
      change Path.Homotopic (BasedPath.constant S p (le_rfl : (0 : ℝ) ≤ 0)).toPath (Path.refl p)
      rw [BasedPath.toPath_constant]
    · intro x
      exact (BasedPath.parallelTransport_constant C _ (fun _ => rfl) x).symm
  mul_mem' := by
    rintro A D ⟨a, b, γ, hγ, hA⟩ ⟨c, d, δ, hδ, hD⟩
    refine ⟨0, 1, δ.concat γ, fun hr => concat_null (hδ hr) (hγ hr), ?_⟩
    intro x
    change (A : E p ≃ₗ[ℝ] E p) ((D : E p ≃ₗ[ℝ] E p) x) = _
    rw [BasedPath.parallelTransport_concat, hD, hA]
  inv_mem' := by
    rintro D ⟨a, b, γ, hγ, hD⟩
    exact ⟨a, b, γ.reverse, fun hr => reverse_null (hγ hr),
      reverse_transport_eq γ (D : E p ≃ₗ[ℝ] E p) hD⟩


variable [ConnectedSpace M]

private theorem fullHolonomy_eq_loopTransportGroup (hC : IsMetricCompatible C g.form) (p : M) :
    fullHolonomy C g hC p = (loopTransportGroup C g p False : Set _) := by
  ext D
  change (∃ (a b : ℝ) (γ : BasedLoop S a b p), ∀ x, (D : E p ≃ₗ[ℝ] E p) x =
      γ.parallelTransport C x) ↔
    ∃ (a b : ℝ) (γ : BasedLoop S a b p), (False → γ.NullHomotopic) ∧
      ∀ x, (D : E p ≃ₗ[ℝ] E p) x = γ.parallelTransport C x
  simp only [false_implies, true_and]

private theorem restrictedHolonomy_eq_loopTransportGroup (hC : IsMetricCompatible C g.form)
    (p : M) : restrictedHolonomy C g hC p = (loopTransportGroup C g p True : Set _) := by
  ext D
  change (∃ (a b : ℝ) (γ : BasedLoop S a b p), γ.NullHomotopic ∧
      ∀ x, (D : E p ≃ₗ[ℝ] E p) x = γ.parallelTransport C x) ↔
    ∃ (a b : ℝ) (γ : BasedLoop S a b p), (True → γ.NullHomotopic) ∧
      ∀ x, (D : E p ≃ₗ[ℝ] E p) x = γ.parallelTransport C x
  simp only [true_implies]

private theorem fullHolonomyGroup_eq (hC : IsMetricCompatible C g.form) (p : M) :
    fullHolonomyGroup C g hC p = loopTransportGroup C g p False :=
  (congrArg Subgroup.closure (fullHolonomy_eq_loopTransportGroup hC p)).trans (Subgroup.closure_eq _)

private theorem restrictedHolonomyGroup_eq (hC : IsMetricCompatible C g.form) (p : M) :
    restrictedHolonomyGroup C g hC p = loopTransportGroup C g p True :=
  (congrArg Subgroup.closure (restrictedHolonomy_eq_loopTransportGroup hC p)).trans
    (Subgroup.closure_eq _)

theorem fullHolonomyGroup_carrier : FullHolonomyCarrier.{u,v,w} := by
  intro n r M _ _ S ι E _ _ _ B C g hC p
  change ((fullHolonomyGroup C g hC p : Set _) = fullHolonomy C g hC p)
  rw [fullHolonomyGroup_eq hC p, fullHolonomy_eq_loopTransportGroup hC p]

theorem restrictedHolonomyGroup_carrier : RestrictedHolonomyCarrier.{u,v,w} := by
  intro n r M _ _ S ι E _ _ _ B C g hC p
  change ((restrictedHolonomyGroup C g hC p : Set _) = restrictedHolonomy C g hC p)
  rw [restrictedHolonomyGroup_eq hC p, restrictedHolonomy_eq_loopTransportGroup hC p]

theorem restrictedHolonomyGroup_normal : RestrictedHolonomyNormal.{u,v,w} := by
  intro n r M _ _ S ι E _ _ _ B C g hC p
  change restrictedHolonomyGroup C g hC p ≤ fullHolonomyGroup C g hC p ∧
    ((restrictedHolonomyGroup C g hC p).subgroupOf (fullHolonomyGroup C g hC p)).Normal
  rw [fullHolonomyGroup_eq hC p, restrictedHolonomyGroup_eq hC p]
  constructor
  · rintro D ⟨a, b, δ, _, hD⟩
    exact ⟨a, b, δ, fun hr => hr.elim, hD⟩
  · constructor
    intro D hD A
    obtain ⟨c, d, δ, hδ, hD⟩ := Subgroup.mem_subgroupOf.mp hD
    obtain ⟨a, b, γ, _, hA⟩ := A.property
    apply Subgroup.mem_subgroupOf.mpr
    exact ⟨0, 1, conjugateLoop γ δ, fun hr => conjugateLoop_null γ (hδ hr),
      conjugateLoop_transport γ δ (A.val : E p ≃ₗ[ℝ] E p) (D.val : E p ≃ₗ[ℝ] E p) hA hD⟩

omit [ConnectedSpace M] in
private theorem conjugateLoop_mem (hC : IsMetricCompatible C g.form)
    (γ : BasedPath S a b p q) (e : E p ≃ₗ[ℝ] E q)
    (he : ∀ x, e x = γ.parallelTransport C x) {restricted : Prop}
    {D : fiberOrthogonalGroup (g.form p)} (hD : D ∈ loopTransportGroup C g p restricted) :
    ∃ A : fiberOrthogonalGroup (g.form q), A ∈ loopTransportGroup C g q restricted ∧
      (A : E q ≃ₗ[ℝ] E q) = (e.symm.trans (D : E p ≃ₗ[ℝ] E p)).trans e := by
  obtain ⟨c, d, δ, hδ, hD⟩ := hD
  have h := conjugateLoop_transport γ δ e (D : E p ≃ₗ[ℝ] E p) he hD
  refine ⟨⟨_, ?_⟩, ⟨0, 1, conjugateLoop γ δ, fun hr => conjugateLoop_null γ (hδ hr), h⟩, rfl⟩
  change ∀ x y, g.form q (((e.symm.trans (D : E p ≃ₗ[ℝ] E p)).trans e) x)
      (((e.symm.trans (D : E p ≃ₗ[ℝ] E p)).trans e) y) = g.form q x y
  intro x y
  rw [h, h]
  exact basedTransport_preserves hC (conjugateLoop γ δ) x y

omit [ConnectedSpace M] in
private theorem conjugate_loopTransportGroup (hC : IsMetricCompatible C g.form)
    (γ : BasedPath S a b p q) (e : E p ≃ₗ[ℝ] E q)
    (he : ∀ x, e x = γ.parallelTransport C x) (restricted : Prop) :
    ((fun D : fiberOrthogonalGroup (g.form p) => (e.symm.trans (D : E p ≃ₗ[ℝ] E p)).trans e) ''
      (loopTransportGroup C g p restricted : Set _)) =
    ((fun A : fiberOrthogonalGroup (g.form q) => (A : E q ≃ₗ[ℝ] E q)) ''
      (loopTransportGroup C g q restricted : Set _)) := by
  ext L
  constructor
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨A, hA, hEq⟩ := conjugateLoop_mem hC γ e he hD
    exact ⟨A, hA, hEq⟩
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨D, hD, hEq⟩ := conjugateLoop_mem hC γ.reverse e.symm
      (reverse_transport_eq γ e he) hA
    refine ⟨D, hD, ?_⟩
    simp only [hEq, LinearEquiv.symm_symm]
    apply LinearEquiv.ext
    intro x
    simp

theorem holonomyGroups_conjugate : HolonomyConjugate.{u,v,w} := by
  intro n r M _ _ S ι E _ _ _ B C g hC a b p q γ
  obtain ⟨e, he⟩ := basedTransport_linearEquiv C γ
  have hisom (x y : E p) : g.form q (e x) (e y) = g.form p x y := by
    rw [he, he]
    exact basedTransport_preserves hC γ x y
  refine ⟨e, he, hisom, ?_, ?_⟩
  · change ((fun D : fiberOrthogonalGroup (g.form p) =>
        (e.symm.trans (D : E p ≃ₗ[ℝ] E p)).trans e) '' (fullHolonomyGroup C g hC p : Set _)) =
      ((fun A : fiberOrthogonalGroup (g.form q) => (A : E q ≃ₗ[ℝ] E q)) ''
        (fullHolonomyGroup C g hC q : Set _))
    rw [fullHolonomyGroup_eq hC p, fullHolonomyGroup_eq hC q]
    exact conjugate_loopTransportGroup hC γ e he False
  · change ((fun D : fiberOrthogonalGroup (g.form p) =>
        (e.symm.trans (D : E p ≃ₗ[ℝ] E p)).trans e) '' (restrictedHolonomyGroup C g hC p : Set _)) =
      ((fun A : fiberOrthogonalGroup (g.form q) => (A : E q ≃ₗ[ℝ] E q)) ''
        (restrictedHolonomyGroup C g hC q : Set _))
    rw [restrictedHolonomyGroup_eq hC p, restrictedHolonomyGroup_eq hC q]
    exact conjugate_loopTransportGroup hC γ e he True

end Geo0702
