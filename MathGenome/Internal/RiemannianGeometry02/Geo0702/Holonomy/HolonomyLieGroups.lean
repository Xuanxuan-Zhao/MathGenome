import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.HolonomyLieGroups
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LiftPlaques
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ConnectedFibre
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.UniversalCover
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Group.Neighborhood

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LeafBundle
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LiftPlaques
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
noncomputable section

namespace Geo0702.Holonomy.HolonomyLieGroups

open Set Bundle
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.BundleData SmoothManifolds.BundleMetricData SmoothManifolds.LieBracketData
open P202.ConnectionData Geo0702.FrameData Specs.Geo0702.Core.Frames
open Specs.Geo0702.Core.OrthogonalGroup (Mat O dim)
open Specs.Geo0702.Holonomy.Accessible Specs.Geo0702.Holonomy.Horizontal
  Specs.Geo0702.Holonomy.ImmersedGroup Specs.Geo0702.Holonomy.LeafBundle
  Specs.Geo0702.Holonomy.LoopSets Specs.Geo0702.Holonomy.HolonomyLieGroups
open scoped Matrix

universe u v

private def orthogonalLinearEquiv {r : ℕ} (k : O r) : Euclidean r ≃ₗ[ℝ] Euclidean r :=
  LinearEquiv.ofLinearMap (Matrix.toLin' (k : Mat r)) (Matrix.toLin' ((k⁻¹ : O r) : Mat r))
    (by
      apply LinearMap.ext
      intro z
      funext i
      change (((k : Mat r) *ᵥ (((k⁻¹ : O r) : Mat r) *ᵥ z)) i) = z i
      rw [Matrix.mulVec_mulVec]
      have h : (k : Mat r) * ((k⁻¹ : O r) : Mat r) = 1 :=
        congrArg (fun a : O r => (a : Mat r)) (mul_inv_cancel k)
      rw [h, Matrix.one_mulVec])
    (by
      apply LinearMap.ext
      intro z
      funext i
      change ((((k⁻¹ : O r) : Mat r) *ᵥ ((k : Mat r) *ᵥ z)) i) = z i
      rw [Matrix.mulVec_mulVec]
      have h : ((k⁻¹ : O r) : Mat r) * (k : Mat r) = 1 :=
        congrArg (fun a : O r => (a : Mat r)) (inv_mul_cancel k)
      rw [h, Matrix.one_mulVec])

private def frameCoordinates {r : ℕ} (K : Subgroup (ULift.{u} (O r)))
    (A : Euclidean r ≃ₗ[ℝ] Euclidean r) : K →* (Euclidean r ≃ₗ[ℝ] Euclidean r) where
  toFun k := inFrame A (orthogonalLinearEquiv k.val.down)
  map_one' := by
    ext x i
    change A.symm ((1 : Mat r) *ᵥ A x) i = x i
    rw [Matrix.one_mulVec, LinearEquiv.symm_apply_apply]
  map_mul' := by
    intro k l
    ext x i
    change A.symm (((k.val.down : Mat r) * (l.val.down : Mat r)) *ᵥ A x) i =
      A.symm ((k.val.down : Mat r) *ᵥ A (A.symm ((l.val.down : Mat r) *ᵥ A x))) i
    rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec]

private theorem frameCoordinates_apply {r : ℕ} {K : Subgroup (ULift.{u} (O r))}
    (A : Euclidean r ≃ₗ[ℝ] Euclidean r) (k : K) (x : Euclidean r) :
    A (frameCoordinates K A k x) = (k.val.down : Mat r) *ᵥ A x :=
  A.apply_symm_apply _

private theorem frameCoordinates_injective {r : ℕ} (K : Subgroup (ULift.{u} (O r)))
    (A : Euclidean r ≃ₗ[ℝ] Euclidean r) : Function.Injective (frameCoordinates K A) := by
  intro k l h
  apply Subtype.ext
  apply ULift.ext
  apply Subtype.ext
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨y, rfl⟩ := A.surjective x
  rw [← frameCoordinates_apply A k, ← frameCoordinates_apply A l, h]

private theorem changeFrame_injective {r : ℕ} {M : Type u} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    {g : ∀ p, LinearMap.BilinForm ℝ (E p)}
    (A : Euclidean r ≃ₗ[ℝ] Euclidean r) :
    Function.Injective (changeFrame (g := g) A) := by
  rintro ⟨⟨p, f⟩, _⟩ ⟨⟨q, h⟩, _⟩ he
  have hb : p = q := congrArg Sigma.fst he
  subst q
  apply Subtype.ext
  change (⟨p, f⟩ : (p : M) × MetricFrame (r := r) (g p)) = ⟨p, h⟩
  refine Sigma.ext (β := fun p => MetricFrame (r := r) (g p))
    (x := ⟨p, f⟩) (y := ⟨p, h⟩) rfl ?_
  apply heq_of_eq
  apply Subtype.ext
  have he' : A.trans f.val = A.trans h.val := eq_of_heq (Sigma.mk.inj he).2
  ext z
  obtain ⟨y, rfl⟩ := A.surjective z
  exact LinearEquiv.congr_fun he' y

private theorem changeFrame_range {r : ℕ} {M : Type u} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    {g : ∀ p, LinearMap.BilinForm ℝ (E p)}
    (A : Euclidean r ≃ₗ[ℝ] Euclidean r) :
    range (changeFrame (g := g) A) =
      {w | ∀ x y, g w.1 (w.2 x) (w.2 y) = dotProduct (A x) (A y)} := by
  ext w
  constructor
  · rintro ⟨q, rfl⟩ x y
    exact q.val.2.property (A x) (A y)
  · rintro (h : ∀ x y, g w.1 (w.2 x) (w.2 y) = dotProduct (A x) (A y))
    obtain ⟨p, e⟩ := w
    let b : MetricFrame (r := r) (g p) :=
      ⟨A.symm.trans e, fun x y => by
        change g p (e (A.symm x)) (e (A.symm y)) = dotProduct x y
        simpa only [LinearEquiv.apply_symm_apply] using h (A.symm x) (A.symm y)⟩
    refine ⟨⟨⟨p, b⟩, trivial⟩, ?_⟩
    apply congrArg (Sigma.mk p)
    apply LinearEquiv.ext
    intro x
    change e (A.symm (A x)) = e x
    rw [LinearEquiv.symm_apply_apply]

private theorem frameChange_agrees {r : ℕ} {V : Type u} [AddCommGroup V] [Module ℝ V]
    (b e : Euclidean r ≃ₗ[ℝ] V) (K : Subgroup (ULift.{u} (O r))) (k : K)
    (J : V ≃ₗ[ℝ] V)
    (hJ : ∀ z, J (b z) = b ((k.val.down : Mat r) *ᵥ z)) :
    frameCoordinates K (e.trans b.symm) k = inFrame e J := by
  apply LinearEquiv.ext
  intro z
  apply e.injective
  change e (frameCoordinates K (e.trans b.symm) k z) = e (e.symm (J (e z)))
  rw [LinearEquiv.apply_symm_apply]
  have he (y : Euclidean r) : b ((e.trans b.symm) y) = e y :=
    b.apply_symm_apply _
  rw [← he (frameCoordinates K (e.trans b.symm) k z), frameCoordinates_apply, ← hJ, he]

private theorem frameChange_heq {r : ℕ} {M : Type u} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    {p q : M} (h : p = q) (b : Euclidean r ≃ₗ[ℝ] E p)
    (c : Euclidean r ≃ₗ[ℝ] E q) (K : Subgroup (ULift.{u} (O r))) (k : K)
    (A : Euclidean r ≃ₗ[ℝ] Euclidean r)
    (he : ∀ z, cast (congrArg E h) (b z) = c ((k.val.down : Mat r) *ᵥ z)) :
    HEq (A.trans b) ((frameCoordinates K A k).trans (A.trans c)) := by
  subst q
  apply heq_of_eq
  ext z
  change b (A z) = c (A (frameCoordinates K A k z))
  rw [frameCoordinates_apply]
  exact he (A z)

/-- Right change of basis transports the orthonormal leaf presentation to any
initial frame and identifies its full and restricted matrix groups. -/
private theorem arbitraryFrame
    (hOrtho : OrthonormalHolonomyLieGroups.{u, v}) : HolonomyLieGroupsType.{u, v} := by
  intro n r M _ _ S ι E _ _ _ B g C hC p e
  obtain ⟨L, H, F, ω, X, hLeaf⟩ := hOrtho g C hC
  letI := F.topology
  obtain ⟨e₀⟩ := Geo0702.Core.Frames.metricFrameExists (g.form p) (frameBasis e)
    (g.symmetric p) (g.positive p)
  let q₀ : {q : FrameTotal g // True} := ⟨⟨p, e₀⟩, trivial⟩
  obtain ⟨D, hLifts, hEndpoints, hProj, _, K, ⟨Q⟩, hComponent⟩ := hLeaf q₀
  letI := D.topology
  letI := K.topology
  let A := e.trans e₀.val.symm
  let f := changeFrame (g := g.form) A
  have hStart : f q₀ = ⟨p, e⟩ := by
    apply congrArg (Sigma.mk p)
    ext z
    exact e₀.val.apply_symm_apply (e z)
  have hf : Function.Injective f := changeFrame_injective A
  refine ⟨L, H, F, ω, X, e₀, D, K, Q, frameCoordinates K.subgroup A, hStart, hf,
    ?_, ?_, hLifts, hProj, ?_, ?_, frameCoordinates_injective _ _, ?_, ?_⟩
  · change range (changeFrame A) = _
    rw [changeFrame_range]
    have hGram (x y : Euclidean r) : dotProduct (A x) (A y) = g.form p (e x) (e y) := by
      have he (z : Euclidean r) : e₀.val (A z) = e z := e₀.val.apply_symm_apply _
      rw [← e₀.property, he, he]
    simp only [hGram]
  · intro q
    exact (Q.projection q).trans (F.projection q.val)
  · ext q
    constructor
    · rintro ⟨q', rfl⟩
      obtain ⟨a, b, hab, d, c, hh, h₀, h₁⟩ := (hEndpoints q'.val).mp q'.property
      exact ⟨a, b, hab, d, c, hh, (congrArg f h₀).trans hStart, congrArg f h₁⟩
    · rintro ⟨a, b, hab, d, c, hh, h₀, h₁⟩
      have hbase := hf (h₀.trans hStart.symm)
      let q' : OrbitPoints X q₀ := ⟨c ⟨b, right_mem_Icc.mpr hab⟩,
        (hEndpoints _).mpr ⟨a, b, hab, d, c, hh, hbase, rfl⟩⟩
      exact ⟨q', h₁⟩
  · intro q k
    change HEq (f (Q.bundle.action.act q k).val).2
      ((frameCoordinates K.subgroup A k).trans (f q.val).2)
    rw [Q.action]
    have hb := (F.projection (F.bundle.action.act q.val k.val)).symm.trans
      ((F.bundle.proj_act q.val k.val).trans (F.projection q.val))
    exact frameChange_heq hb _ _ K.subgroup k A (F.action q.val k.val)
  · ext a
    constructor
    · rintro ⟨k, rfl⟩
      have hk : k.val ∈ (K.subgroup : Set _) := k.property
      rw [K.carrier_eq] at hk
      obtain ⟨J, hJ, hval⟩ := hk
      exact ⟨J, hJ, (frameChange_agrees e₀.val e K.subgroup k J.val hval).symm⟩
    · rintro ⟨J, hJ, rfl⟩
      let b : MetricFrame (r := r) (g.form p) :=
        ⟨e₀.val.trans J.val, fun x y => (J.property (e₀.val x) (e₀.val y)).trans (e₀.property x y)⟩
      obtain ⟨k, hval, _⟩ := Geo0702.Core.Frames.orthogonalChange e₀ b
      have hk : (⟨k⟩ : ULift.{u} (O r)) ∈ (K.subgroup : Set _) := by
        rw [K.carrier_eq]
        exact ⟨J, hJ, hval⟩
      exact ⟨⟨⟨k⟩, hk⟩, frameChange_agrees e₀.val e K.subgroup ⟨⟨k⟩, hk⟩ J.val hval⟩
  · ext a
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨J, hJ, hval⟩ := (hComponent k).mp hk
      exact ⟨J, hJ, (frameChange_agrees e₀.val e K.subgroup k J.val hval).symm⟩
    · rintro ⟨J, hJ, rfl⟩
      let b : MetricFrame (r := r) (g.form p) :=
        ⟨e₀.val.trans J.val, fun x y => (J.property (e₀.val x) (e₀.val y)).trans (e₀.property x y)⟩
      obtain ⟨k, hval, _⟩ := Geo0702.Core.Frames.orthogonalChange e₀ b
      have hk : (⟨k⟩ : ULift.{u} (O r)) ∈ (K.subgroup : Set _) := by
        rw [K.carrier_eq]
        obtain ⟨a, b, γ, _, htransport⟩ := hJ
        exact ⟨J, ⟨a, b, γ, htransport⟩, hval⟩
      let k' : K.subgroup := ⟨⟨k⟩, hk⟩
      exact ⟨k', (hComponent k').mpr ⟨J, hJ, hval⟩,
        frameChange_agrees e₀.val e K.subgroup k' J.val hval⟩

open Topology Filter

private theorem some_interior_nonempty {G : Type*} [TopologicalSpace G] [BaireSpace G]
    [Nonempty G] {s : ℕ → Set G} (hc : ∀ n, IsClosed (s n))
    (hcover : ⋃ n, s n = univ) : ∃ n, (interior (s n)).Nonempty := by
  by_contra! h
  have hd : ∀ n, IsNowhereDense (s n) := fun n => by
    rw [IsNowhereDense, (hc n).closure_eq]
    simpa [Set.not_nonempty_iff_eq_empty] using h n
  have he := interior_iUnion_eq_empty_of_isClosed_nat hc hd
  rw [hcover, interior_univ] at he
  exact univ_nonempty.ne_empty he

/-- A homomorphism between the intrinsic group topologies is continuous
when its two realizations in a common Hausdorff space are continuous and
the target group admits a compact exhaustion. -/
private theorem continuous_of_common_realization {G H Y : Type*}
    [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [BaireSpace G]
    [SigmaCompactSpace H] [T2Space Y] (f : G →* H) {j : H → Y}
    (hj : Continuous j) (hinj : Function.Injective j) (hf : Continuous (j ∘ f)) :
    Continuous f := by
  let s (n : ℕ) := (j ∘ f) ⁻¹' (j '' compactCovering H n)
  have hc (n : ℕ) : IsClosed (s n) :=
    ((isCompact_compactCovering H n).image hj).isClosed.preimage hf
  have hcover : ⋃ n, s n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_mem_compactCovering (f x)
    exact mem_iUnion.mpr ⟨n, ⟨f x, hn, rfl⟩⟩
  obtain ⟨n, x, hx⟩ := some_interior_nonempty hc hcover
  have hm (g : interior (s n)) : f g.val ∈ compactCovering H n := by
    obtain ⟨y, hy, he⟩ := (interior_subset g.property : g.val ∈ s n)
    exact hinj he ▸ hy
  letI := isCompact_iff_compactSpace.mp (isCompact_compactCovering H n)
  have he : IsEmbedding (fun y : compactCovering H n => j y.val) :=
    (hj.comp continuous_subtype_val).isClosedEmbedding (hinj.comp Subtype.val_injective)
      |>.isEmbedding
  have hc' : Continuous (fun g : interior (s n) => (⟨f g.val, hm g⟩ : compactCovering H n)) :=
    he.continuous_iff.mpr (hf.comp continuous_subtype_val)
  have hlocal : ContinuousOn f (interior (s n)) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_subtype_val (p := (· ∈ compactCovering H n))).comp hc')
  have hx' : ContinuousAt f x := hlocal.continuousAt (isOpen_interior.mem_nhds hx)
  apply continuous_of_continuousAt_one
  have hmul : ContinuousAt (fun y : G => x * y) 1 := (continuous_const_mul x).continuousAt
  have hcomp : ContinuousAt (fun y : G => f (x * y)) 1 :=
    (by simpa only [mul_one] using hx' : ContinuousAt f (x * 1)).comp hmul
  have htrans : ContinuousAt (fun y : G => (f x)⁻¹ * f (x * y)) 1 :=
    continuousAt_const.mul hcomp
  simpa only [map_mul, inv_mul_cancel_left] using htrans

/-- A connected, locally compact subgroup with countably many cosets
is the identity component. Its compact pieces need only be compact for
the continuous realization in the ambient group. -/
private theorem component_eq_range {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup H]
    [ConnectedSpace G] [SigmaCompactSpace G] [T2Space H] [BaireSpace H]
    (f : G →* H) (hf : Continuous f)
    (b : ℕ → H) (hb : ∀ h, ∃ i g, h = b i * f g) :
    connectedComponent (1 : H) = range f := by
  let t (i : ℕ × ℕ) := (fun z : G => b i.1 * f z) '' compactCovering G i.2
  have hcompact (i : ℕ × ℕ) : IsCompact (t i) :=
    (isCompact_compactCovering G i.2).image (continuous_const.mul hf)
  let e : ℕ × ℕ ≃ ℕ := Equiv.prodEquivOfEquivNat (Equiv.refl ℕ)
  have hc (n : ℕ) : IsClosed (t (e.symm n)) := (hcompact _).isClosed
  have hcover : ⋃ n, t (e.symm n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, g, rfl⟩ := hb x
    obtain ⟨n, hn⟩ := exists_mem_compactCovering g
    exact mem_iUnion.mpr ⟨e (i, n), by
      rw [e.symm_apply_apply]
      exact ⟨g, hn, rfl⟩⟩
  obtain ⟨n, x, hx⟩ := some_interior_nonempty hc hcover
  let i := (e.symm n).1
  have hnbhd : (f.range : Set H) ∈ 𝓝 ((b i)⁻¹ * x) := by
    apply mem_of_superset
      ((continuous_const_mul (b i)).continuousAt.preimage_mem_nhds
        (show interior (t (e.symm n)) ∈ 𝓝 (b i * ((b i)⁻¹ * x)) by
          rw [mul_inv_cancel_left]
          exact isOpen_interior.mem_nhds hx))
    intro y hy
    obtain ⟨z, _, hz⟩ := interior_subset hy
    exact ⟨z, mul_left_cancel hz⟩
  have ho := f.range.isOpen_of_mem_nhds hnbhd
  have hclosed := f.range.isClosed_of_isOpen ho
  have h1 : (1 : H) ∈ (f.range : Set H) := f.range.one_mem
  apply Subset.antisymm
  · exact (show IsClopen (f.range : Set H) from ⟨hclosed, ho⟩).connectedComponent_subset h1
  · rw [← image_univ]
    exact ((isConnected_univ : IsConnected (univ : Set G)).image f hf.continuousOn).subset_connectedComponent
      ⟨1, mem_univ _, f.map_one⟩

open Geo0701.Specs.UniversalDeck (Total projection distinguished)
open P202Specs.Topology (SubgroupCover Pi1 loopClass)
open Geo0702.BundleData (BundleConnection)
open Specs.Geo0702.Core.TransportData (basedTransportValue)

section Countability

variable {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {C : Connection B}
  (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)

private theorem transport_of_reverse_concat {p : M} {a b c d : ℝ}
    (γ : BasedLoop S a b p) (η : BasedLoop S c d p)
    (J D : fiberOrthogonalGroupValue (g.form p))
    (hJ : ∀ x, J.val x = basedTransportValue C γ x)
    (hD : ∀ x, D.val x = basedTransportValue C η x) :
    ∀ x, (D⁻¹ * J).val x = basedTransportValue C (γ.concat η.reverse) x := by
  intro x
  have hrew (y : E p) : D.val.symm y = basedTransportValue C η.reverse y := by
    have he : Function.LeftInverse (basedTransportValue C η.reverse) (basedTransportValue C η) := by
      exact (η.parallelTransport_reverse C).1
    simpa only [← hD, LinearEquiv.apply_symm_apply] using (he (D.val.symm y)).symm
  change D.val.symm (J.val x) = _
  rw [hrew, hJ]
  exact (γ.parallelTransport_concat C η.reverse x).symm

private theorem countable_holonomy_cosets
    (q : {q : FrameTotal g // True}) (K : Subgroup (ULift.{u} (O r)))
    (hK : (K : Set _) = matrixHolonomy hC q)
    {G : Type u} [Group G] (f : G →* K)
    (hf : ∀ k : K, k ∈ f.range ↔ k.val ∈ restrictedMatrices hC q) :
    ∃ b : ℕ → K, ∀ k, ∃ i z, k = b i * f z := by
  classical
  let p := q.val.1
  have hw (k : K) : ∃ (J : fiberOrthogonalGroupValue (g.form p)) (a b : ℝ)
      (γ : BasedLoop S a b p), (∀ x, J.val x = basedTransportValue C γ x) ∧
        ∀ z : Euclidean r, J.val (q.val.2.val z) = q.val.2.val ((k.val.down : Mat r) *ᵥ z) := by
    have hk : k.val ∈ (K : Set _) := k.property
    rw [hK] at hk
    obtain ⟨J, ⟨a, b, γ, hγ⟩, hJ⟩ := hk
    exact ⟨J, a, b, γ, hγ, hJ⟩
  choose J a b γ ht hmat using hw
  let pathClass (k : K) : Total p := SubgroupCover.mk (⊥ : Subgroup (Pi1 M p)) (γ k).toPath
  have hcount : (range pathClass).Countable :=
    ((Geo0702.Holonomy.UniversalCover.smoothCover S p).2.2.1 p).mono
      (by rintro _ ⟨k, rfl⟩; rfl)
  letI : Countable (range pathClass) := hcount.to_subtype
  letI : Nonempty (range pathClass) := ⟨⟨pathClass 1, 1, rfl⟩⟩
  obtain ⟨seq, hseq⟩ := exists_surjective_nat (range pathClass)
  let rep (i : ℕ) : K := (seq i).property.choose
  refine ⟨rep, fun k => ?_⟩
  obtain ⟨i, hi⟩ := hseq ⟨pathClass k, ⟨k, rfl⟩⟩
  have hEq : pathClass k = pathClass (rep i) :=
    ((seq i).property.choose_spec.trans (congrArg Subtype.val hi)).symm
  have htr : ((γ k).concat (γ (rep i)).reverse).NullHomotopic := by
    have he := (P202.Topology.SubgroupCoverConstruction.quotientEquality M p p
      (⊥ : Subgroup (Pi1 M p)) _ _).mp hEq
    change loopClass ((γ k).toPath.trans (γ (rep i)).toPath.symm) = 1 at he
    unfold BasedPath.NullHomotopic
    rw [BasedPath.toPath_concat, BasedPath.toPath_reverse,
      ← Path.Homotopic.Quotient.eq, ← P202.Topology.pathClass_loopClass,
      he]
    exact P202.Topology.pathClass_one
  let z := (rep i)⁻¹ * k
  have hz : z.val ∈ restrictedMatrices hC q := by
    refine ⟨(J (rep i))⁻¹ * J k, ⟨0, 1, _, htr,
      transport_of_reverse_concat (γ k) (γ (rep i)) (J k) (J (rep i))
        (ht k) (ht (rep i))⟩, ?_⟩
    intro x
    apply (J (rep i)).val.injective
    change (J (rep i)).val ((J (rep i)).val.symm ((J k).val (q.val.2.val x))) = _
    rw [LinearEquiv.apply_symm_apply, hmat, hmat]
    congr 1
    change (k.val.down : Mat r) *ᵥ x =
      ( (rep i).val.down : Mat r) *ᵥ
        (((((rep i).val.down)⁻¹ : O r) : Mat r) * (k.val.down : Mat r)) *ᵥ x
    rw [Matrix.mulVec_mulVec, ← mul_assoc]
    have hunit : ((rep i).val.down : Mat r) *
        ((((rep i).val.down)⁻¹ : O r) : Mat r) = 1 :=
      congrArg (fun a : O r => (a : Mat r)) (mul_inv_cancel (rep i).val.down)
    rw [hunit, one_mul]
  obtain ⟨w, hw⟩ := MonoidHom.mem_range.mp ((hf z).mpr hz)
  refine ⟨i, w, ?_⟩
  rw [hw]
  exact (mul_inv_cancel_left (rep i) k).symm

end Countability

open Specs.Geo0702.Holonomy.LiftPlaques
open Specs.Geo0702.Holonomy.OrbitData
open SmoothManifolds.CoveringData

section FrameProjection

variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {C : Connection B}

local notation "P" => {q : FrameTotal g // True}

private theorem frame_ext_cast {q s : P} (h : q.val.1 = s.val.1)
    (hv : ∀ z : Euclidean r, cast (congrArg E h) (q.val.2.val z) = s.val.2.val z) : q = s := by
  obtain ⟨⟨p, e⟩, _⟩ := q
  obtain ⟨⟨q, f⟩, _⟩ := s
  dsimp only at h
  subst q
  apply Subtype.ext
  refine Sigma.ext (β := fun p => MetricFrame (r := r) (g.form p))
    (x := ⟨p, e⟩) (y := ⟨p, f⟩) rfl ?_
  apply heq_of_eq
  apply Subtype.ext
  exact LinearEquiv.ext hv

variable {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
  {H : LieGroupStructure L}
  (F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r)) g (fun _ => True) L H)

private theorem act_base (q : P) (k : ULift.{u} (O r)) :
    letI := F.topology
    (F.bundle.action.act q k).val.1 = q.val.1 :=
  letI := F.topology
  (F.projection _).symm.trans ((F.bundle.proj_act q k).trans (F.projection q))

private theorem act_eq_of_frame_values (q s : P) (k : ULift.{u} (O r))
    (h : s.val.1 = q.val.1)
    (hv : ∀ z : Euclidean r, cast (congrArg E h) (s.val.2.val z) =
      q.val.2.val ((k.down : Mat r) *ᵥ z)) :
    letI := F.topology
    F.bundle.action.act q k = s := by
  letI := F.topology
  apply frame_ext_cast ((act_base F q k).trans h.symm)
  intro z
  have hinj : Function.Injective (cast (congrArg E h)) := (Equiv.cast (congrArg E h)).injective
  apply hinj
  have hcomp {x y z : M} (h₁ : x = y) (h₂ : y = z) (v : E x) :
      cast (congrArg E h₂) (cast (congrArg E h₁) v) = cast (congrArg E (h₁.trans h₂)) v := by
    cases h₁
    cases h₂
    rfl
  exact (hcomp ((act_base F q k).trans h.symm) h _).trans ((F.action q k z).trans (hv z).symm)

private theorem actions_injective (q : P) :
    letI := F.topology
    Function.Injective (F.bundle.action.act q) := by
  letI := F.topology
  intro a b hab
  apply ULift.ext
  apply Subtype.ext
  apply Matrix.mulVec_injective
  funext z
  apply q.val.2.val.injective
  rw [← F.action q a, ← F.action q b]
  have congrFrame {x y : P} (he : x = y) (hx : x.val.1 = q.val.1) (hy : y.val.1 = q.val.1) :
      cast (congrArg E hx) (x.val.2.val z) = cast (congrArg E hy) (y.val.2.val z) := by
    subst y
    rfl
  exact congrFrame hab (act_base F q a) (act_base F q b)

private theorem full_matrix_iff_orbit [ConnectedSpace M]
    {ω : FrameConnection F C} (X : CoordinateLiftFamily F ω)
    (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (q : P) (hF : HolonomyFiber X q hC) (k : ULift.{u} (O r)) :
    letI := F.topology
    F.bundle.action.act q k ∈ orbit X.field q ↔ k ∈ matrixHolonomy hC q := by
  letI := F.topology
  have hp : F.bundle.proj (F.bundle.action.act q k) = q.val.1 :=
    (F.bundle.proj_act q k).trans (F.projection q)
  constructor
  · intro h
    have hx : F.bundle.action.act q k ∈ {x | x ∈ orbit X.field q ∧ F.bundle.proj x = q.val.1} :=
      ⟨h, hp⟩
    rw [hF] at hx
    obtain ⟨a, ha, hh⟩ := hx
    exact actions_injective F q ha ▸ hh
  · intro h
    have hx : F.bundle.action.act q k ∈ {x | x ∈ orbit X.field q ∧ F.bundle.proj x = q.val.1} := by
      rw [hF]
      exact ⟨k, rfl, h⟩
    exact hx.1

private theorem projection_act {p : M} {T : SmoothManifold n .euclidean (Total p)}
    {hp : IsSmoothMap T S (projection p)} :
    let P' := P202.PullbackData.bundle B T (projection p) hp
    letI := P'.space.topology
    ∀ {g' : SmoothFiberMetric P'.space.bundle} (hg : ∀ q, g'.form q = g.form (projection p q))
      {L' : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
      {H' : LieGroupStructure L'}
      (F' : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r))
        g' (fun _ => True) L' H'),
      letI := F.topology
      letI := F'.topology
      ∀ (x : {q : FrameTotal g' // True}) k,
        frameProjection (hp := hp) hg (F'.bundle.action.act x k) =
          F.bundle.action.act (frameProjection (hp := hp) hg x) k := by
  dsimp only
  intro g' hg L' H' F' x k
  letI : TopologicalSpace (TotalSpace (Euclidean r) (fun q : Total p => E (projection p q))) :=
    (P202.PullbackData.bundle B T (projection p) hp).space.topology
  letI := F.topology
  letI := F'.topology
  have hb := act_base F' x k
  symm
  apply act_eq_of_frame_values F _ _ k (congrArg (projection p) hb)
  intro z
  exact F'.action x k z

private theorem projection_inj_on_fibre {p : M} {T : SmoothManifold n .euclidean (Total p)}
    {hp : IsSmoothMap T S (projection p)} :
    let P' := P202.PullbackData.bundle B T (projection p) hp
    letI := P'.space.topology
    ∀ {g' : SmoothFiberMetric P'.space.bundle} (hg : ∀ q, g'.form q = g.form (projection p q)),
      ∀ {x y : {q : FrameTotal g' // True}}, x.val.1 = y.val.1 →
        frameProjection (hp := hp) hg x = frameProjection (hp := hp) hg y → x = y := by
  dsimp only
  intro g' hg x y hb he
  letI : TopologicalSpace (TotalSpace (Euclidean r) (fun q : Total p => E (projection p q))) :=
    (P202.PullbackData.bundle B T (projection p) hp).space.topology
  obtain ⟨⟨a, e⟩, _⟩ := x
  obtain ⟨⟨b, f⟩, _⟩ := y
  dsimp only at hb
  subst b
  apply congrArg (fun e : MetricFrame (r := r) (g'.form a) =>
    (⟨⟨a, e⟩, trivial⟩ : {q : FrameTotal g' // True}))
  apply Subtype.ext
  have hh := eq_of_heq (Sigma.mk.inj (congrArg Subtype.val he)).2
  exact congrArg (fun z : MetricFrame (r := r) (g.form (projection p a)) => z.val) hh

end FrameProjection

private theorem restricted_at_base {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    {g : SmoothFiberMetric B} {C : Connection B}
    (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (q : {q : FrameTotal g // True}) (p : M) (h : q.val.1 = p)
    (k : ULift.{u} (O r)) :
    k ∈ restrictedMatrices hC q ↔
      ∃ J : fiberOrthogonalGroupValue (g.form p), J ∈ restrictedHolonomyValue C g hC p ∧
        ∀ z : Euclidean r, J.val (cast (congrArg E h) (q.val.2.val z)) =
          cast (congrArg E h) (q.val.2.val ((k.down : Mat r) *ᵥ z)) := by
  subst p
  rfl

private theorem matrixHolonomy_restricted_subset {n r : ℕ} {M : Type u}
    [TopologicalSpace M] [ConnectedSpace M] {S : SmoothManifold n .euclidean M}
    {ι : Type v} {E : M → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    {g : SmoothFiberMetric B} {C : Connection B}
    (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (q : {q : FrameTotal g // True}) :
    restrictedMatrices hC q ⊆ matrixHolonomy hC q := by
  rintro k ⟨J, ⟨a, b, γ, _, hγ⟩, hJ⟩
  exact ⟨J, ⟨a, b, γ, hγ⟩, hJ⟩

/-- The simply connected pullback provides a connected group whose image has
countable index in the intrinsic downstairs Lie group. -/
theorem orthonormalHolonomyLieGroups_conditional
    (hLeaf : LeafBundleExists.{u, v}) (hCompare : CompareAccessibleOrbits.{u, v}) :
    OrthonormalHolonomyLieGroups.{u, v} := by
  intro n r M _ _ S ι E _ _ _ B g C hC
  obtain ⟨L, H, F, ω, X, hDown⟩ := hLeaf g C hC
  letI := F.topology
  refine ⟨L, H, F, ω, X, fun q => ?_⟩
  obtain ⟨D, hpaths, hend, hproj, hfib, K, ⟨Q⟩⟩ := hDown q
  refine ⟨D, hpaths, hend, hproj, hfib, K, ⟨Q⟩, ?_⟩
  let p := q.val.1
  obtain ⟨T, hπ, hsc, _, g', C', hg, hC', _, B₀, B₁, hcompare⟩ :=
    hCompare S p g C hC
  let P' := P202.PullbackData.bundle B T (projection p) hπ.2.1
  letI := hsc
  letI := P'.space.topology
  let x := (distinguished p).val
  have hx : projection p x = p := (distinguished p).property
  let change (p' : M) (h : p' = p) : MetricFrame (r := r) (g.form p') :=
    h.symm ▸ q.val.2
  let lift : {x : FrameTotal g' // True} :=
    ⟨⟨x, ⟨(change _ hx).val, by rw [hg]; exact (change _ hx).property⟩⟩, trivial⟩
  let πF := frameProjection (hp := hπ.2.1) hg
  have hlift : πF lift = q := by
    apply frame_ext_cast (q := πF lift) (s := q) hx
    intro z
    change cast (congrArg E hx) ((change _ hx).val z) = q.val.2.val z
    have he (p' : M) (h : p' = p) :
        cast (congrArg E h) ((change p' h).val z) = q.val.2.val z := by
      subst p'
      rfl
    exact he _ hx
  obtain ⟨L', H', F', ω', X', hUp⟩ := hLeaf g' C' hC'
  letI := F'.topology
  obtain ⟨D', _, _, _, _, K', ⟨Q'⟩⟩ := hUp lift
  have hsets : matrixHolonomy hC' lift = restrictedMatrices hC q := by
    have he := hcompare lift rfl
    letI := B₀.frameBundle.topology
    letI := B₁.frameBundle.topology
    obtain ⟨hmaps, _, hV, R, R', _, _, _, _, _, himage⟩ := he
    have hrest (k : ULift.{u} (O r)) :
        k ∈ restrictedMatrices hC (πF lift) ↔
          ∃ J : fiberOrthogonalGroupValue (g.form p), J ∈ restrictedHolonomyValue C g hC p ∧
            ∀ z : Euclidean r,
              J.val (cast (congrArg E hx) ((πF lift).val.2.val z)) =
                cast (congrArg E hx) ((πF lift).val.2.val ((k.down : Mat r) *ᵥ z)) :=
      restricted_at_base hC (πF lift) p hx k
    ext k
    rw [← hlift]
    constructor
    · intro hk
      let s := B₁.frameBundle.bundle.action.act lift k
      have hs : s ∈ orbit B₁.generators.field lift :=
        (full_matrix_iff_orbit B₁.frameBundle B₁.generators hC' lift (B₁.holonomyFibre lift) k).mpr hk
      have hbase : s.val.1 = x := act_base B₁.frameBundle lift k
      have hmem := (Set.ext_iff.mp himage (πF s)).mp ⟨⟨⟨s, hs⟩, hbase⟩, mem_univ _, rfl⟩
      obtain ⟨l, hl, hJ⟩ := hmem
      have hact := projection_act B₀.frameBundle hg B₁.frameBundle lift k
      have hkl := actions_injective B₀.frameBundle (πF lift) (hl.trans hact)
      exact (hrest k).mpr (hkl ▸ hJ)
    · intro hk
      have hmem := (Set.ext_iff.mp himage (B₀.frameBundle.bundle.action.act (πF lift) k)).mpr
        ⟨k, rfl, (hrest k).mp hk⟩
      obtain ⟨s, _, hs⟩ := hmem
      have hbase : s.val.val.val.1 =
          (B₁.frameBundle.bundle.action.act lift k).val.1 :=
        s.property.trans (act_base B₁.frameBundle lift k).symm
      have hEq := projection_inj_on_fibre (hp := hπ.2.1) hg hbase
        (hs.trans (projection_act B₀.frameBundle hg B₁.frameBundle lift k).symm)
      exact (full_matrix_iff_orbit B₁.frameBundle B₁.generators hC' lift
        (B₁.holonomyFibre lift) k).mp (hEq ▸ s.val.property)
  have hincl : K'.subgroup ≤ K.subgroup := by
    intro k hk
    change k ∈ (K'.subgroup : Set _) at hk
    change k ∈ (K.subgroup : Set _)
    rw [K'.carrier_eq, hsets] at hk
    rw [K.carrier_eq]
    exact matrixHolonomy_restricted_subset hC q hk
  let i : K'.subgroup →* K.subgroup := Subgroup.inclusion hincl
  have hRange (k : K.subgroup) : k ∈ i.range ↔ k.val ∈ restrictedMatrices hC q := by
    constructor
    · rintro ⟨j, rfl⟩
      have hj : j.val ∈ (K'.subgroup : Set _) := j.property
      rwa [K'.carrier_eq, hsets] at hj
    · intro hk
      have hj : k.val ∈ (K'.subgroup : Set _) := by
        rwa [K'.carrier_eq, hsets]
      exact ⟨⟨k.val, hj⟩, Subtype.ext rfl⟩
  letI : TopologicalSpace (OrbitPoints X q) := D.topology
  letI : TopologicalSpace (OrbitPoints X' lift) := D'.topology
  letI := K'.topology
  letI := K.topology
  letI := D'.connected
  letI := connectedFibre Q'.bundle
  letI := Q'.bundle.group_topology
  letI := Q.bundle.group_topology
  letI := K'.manifold.topologicalManifold.hausdorff
  letI := K.manifold.topologicalManifold.hausdorff
  letI := K'.manifold.topologicalManifold.secondCountable
  letI := K.manifold.topologicalManifold.secondCountable
  letI := SmoothManifolds.TopologicalManifold.locallyCompactSpace K'.manifold.topologicalManifold
  letI := SmoothManifolds.TopologicalManifold.locallyCompactSpace K.manifold.topologicalManifold
  have hcont : Continuous i := continuous_of_common_realization i
    (continuous_iff_continuousAt.mpr fun k => (K.immersion.1 k).1)
    Subtype.val_injective
    (continuous_iff_continuousAt.mpr fun k => (K'.immersion.1 k).1)
  obtain ⟨b, hb⟩ := countable_holonomy_cosets hC q K.subgroup K.carrier_eq i hRange
  have hcomp := component_eq_range i hcont b hb
  intro k
  rw [hcomp]
  exact hRange k

theorem holonomyLieGroups_conditional
    (hLeaf : LeafBundleExists.{u, v}) (hCompare : CompareAccessibleOrbits.{u, v}) :
    HolonomyLieGroupsType.{u, v} :=
  arbitraryFrame (orthonormalHolonomyLieGroups_conditional hLeaf hCompare)

end Geo0702.Holonomy.HolonomyLieGroups

universe v8_closure_394d39fac2e62cb6_u0 v8_closure_394d39fac2e62cb6_u1
theorem _root_.«Geo0702».«Holonomy».«HolonomyLieGroups».«holonomyLieGroups» : _root_.«Specs».«Geo0702».«Holonomy».«HolonomyLieGroups».«HolonomyLieGroupsType».{v8_closure_394d39fac2e62cb6_u0, v8_closure_394d39fac2e62cb6_u1} :=
  @_root_.«Geo0702».«Holonomy».«HolonomyLieGroups».«holonomyLieGroups_conditional».{v8_closure_394d39fac2e62cb6_u0, v8_closure_394d39fac2e62cb6_u1} (@_root_.«Geo0702».«Holonomy».«LeafBundle».«leafBundleExists».{v8_closure_394d39fac2e62cb6_u0, v8_closure_394d39fac2e62cb6_u1}) (@_root_.«Geo0702».«Holonomy».«LiftPlaques».«compareAccessibleOrbits».{v8_closure_394d39fac2e62cb6_u0, v8_closure_394d39fac2e62cb6_u1})
theorem _root_.«Geo0702».«Holonomy».«HolonomyLieGroups».«orthonormalHolonomyLieGroups» : _root_.«Specs».«Geo0702».«Holonomy».«HolonomyLieGroups».«OrthonormalHolonomyLieGroups».{v8_closure_394d39fac2e62cb6_u0, v8_closure_394d39fac2e62cb6_u1} :=
  @_root_.«Geo0702».«Holonomy».«HolonomyLieGroups».«orthonormalHolonomyLieGroups_conditional».{v8_closure_394d39fac2e62cb6_u0, v8_closure_394d39fac2e62cb6_u1} (@_root_.«Geo0702».«Holonomy».«LeafBundle».«leafBundleExists».{v8_closure_394d39fac2e62cb6_u0, v8_closure_394d39fac2e62cb6_u1}) (@_root_.«Geo0702».«Holonomy».«LiftPlaques».«compareAccessibleOrbits».{v8_closure_394d39fac2e62cb6_u0, v8_closure_394d39fac2e62cb6_u1})
