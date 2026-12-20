import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.Induced
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PrincipalDifferential
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.AssociatedBundle
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.ConnectionGluing
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.BundleCalculus
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.DeRham.OrientedTopDegree
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.InvariantExteriorFormula
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.MetricSplittings

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

namespace Geo0702.Holonomy.Induced

open SmoothManifolds (ModelKind differential)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.LieBracketData SmoothManifolds.BundleData
  SmoothManifolds.BundleOperationsData SmoothManifolds.FrameData
  SmoothManifolds.SectionExtensionData
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.AssociatedBundle
open Specs.Geo0702.Holonomy.PrincipalDifferential Specs.Geo0702.Holonomy.Induced
open P202.ConnectionData P202.Geometry
open Geo0702.BundleData
open Set

universe u

open private mk_eq_chartPoint from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.AssociatedBundle

section Representatives

variable {n d r : ℕ} {a : ModelKind} {M P G F : Type u}
  [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G] [Group G]
  {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
  {𝕜 : Type} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  {D : SmoothPrincipalBundle S L H P} {R : Representation 𝕜 G F}
  {e : F ≃L[ℝ] Euclidean r}

private theorem totalSpace_cast {M W : Type*} {E : M → Type*}
    {x y : M} (h : x = y) (v : E x) :
    (⟨y, h ▸ v⟩ : Bundle.TotalSpace W E) = ⟨x, v⟩ := by
  cases h
  rfl

theorem toQuotient_representative (A : SmoothRealization D.toPrincipalBundle R S e)
    (p : P) (v : F) :
    letI := A.topology
    A.toQuotient ⟨D.proj p, representative A p v⟩ = mk D.toPrincipalBundle R p v := by
  letI := A.topology
  let z := A.toQuotient.symm (mk D.toPrincipalBundle R p v)
  have hz : z.proj = D.proj p := by
    have h := A.over_base z
    dsimp only [z] at h
    rw [Homeomorph.apply_symm_apply] at h
    exact h.symm
  have he : (⟨D.proj p, representative A p v⟩ : Bundle.TotalSpace (Euclidean r) A.Fiber) = z :=
    totalSpace_cast hz z.snd
  rw [he]
  exact A.toQuotient.apply_symm_apply _

theorem representative_coordinates (A : SmoothRealization D.toPrincipalBundle R S e)
    (i : ChartIndex D.toPrincipalBundle) (p : P) (hp : D.proj p ∈ i.val.baseSet) (v : F) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    representative A p v =
      (A.bundle.trivialization i).symm (D.proj p)
        (e (R.linear (i.val.trivialization ⟨p, hp⟩).2 v)) := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  apply Bundle.TotalSpace.mk_injective (D.proj p)
  apply A.toQuotient.injective
  rw [toQuotient_representative, mk_eq_chartPoint D.toPrincipalBundle R i p hp v]
  exact (A.chart_rep i ⟨D.proj p, hp⟩ _).symm

theorem representative_chart (A : SmoothRealization D.toPrincipalBundle R S e)
    (i : ChartIndex D.toPrincipalBundle) (x : i.val.baseSet) (v : F) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    (i.val.section_proj x ▸ representative A (i.val.section x) v) =
      (A.bundle.trivialization i).symm x.val (e v) := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  apply Bundle.TotalSpace.mk_injective x.val
  apply A.toQuotient.injective
  rw [totalSpace_cast (i.val.section_proj x), toQuotient_representative]
  exact (A.chart_rep i x v).symm

theorem representative_zero (A : SmoothRealization D.toPrincipalBundle R S e) (p : P) :
    letI := A.addCommGroup
    representative A p (0 : F) = 0 := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  obtain ⟨i, hi⟩ := A.bundle.covers (D.proj p)
  rw [representative_coordinates A i p (A.chart_domain i ▸ hi), map_zero, map_zero]
  have hs := A.bundle.fiberCoordinates_symm_apply i (D.proj p) hi (0 : Euclidean r)
  rw [map_zero] at hs
  exact hs.symm

open private smooth_coords_for_chart smooth_pair smooth_comp smooth_to_open
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

/-- The group coordinate of a smooth lift in a prescribed principal chart. -/
theorem smooth_group_coordinate {m : ℕ} {b : ModelKind} {N : Type u}
    [TopologicalSpace N] {T : SmoothManifold m b N}
    (D : SmoothPrincipalBundle S L H P) (i : ChartIndex D.toPrincipalBundle)
    (σ : N → P) (hσ : IsSmoothMap T D.totalManifold σ)
    (hm : ∀ x, D.proj (σ x) ∈ i.val.baseSet) :
    IsSmoothMap T L (fun x => (i.val.trivialization ⟨σ x, hm x⟩).2) := by
  obtain ⟨Z, hZ, _⟩ := D.smooth_charts i.val i.property
  exact smooth_comp (g := fun p => (i.val.trivialization p).2)
    (smooth_to_open (i.val.isOpen_baseSet.preimage D.continuous_proj) σ hσ hm)
    (smooth_comp (f := i.val.trivialization) (g := Prod.snd) hZ
      (SmoothManifolds.differential_product _ _ Z.coordinates Z.manifold Z.atlas_eq).2.1)

/-- The preferred section remains smooth for the open-subset atlas, including
when its domain meets the boundary of the base. -/
theorem smooth_chart_section (D : SmoothPrincipalBundle S L H P)
    (i : ChartIndex D.toPrincipalBundle) (V : Set M) (hV : IsOpen V)
    (he : i.val.baseSet = V) :
    IsSmoothMap (openManifold S V hV) D.totalManifold
      (fun x : V => i.val.section ⟨x.val, he.symm ▸ x.property⟩) := by
  subst V
  obtain ⟨Z, _, hZ⟩ := D.smooth_charts i.val i.property
  have hp := smooth_pair Z id (fun _ => (1 : G))
    (SmoothManifolds.manifoldContDiff_id _ _ (openManifold S i.val.baseSet
      i.val.isOpen_baseSet).smoothStructure.property.1)
    (SmoothManifolds.LieBrackets.constant_smooth _ (1 : G))
  have hi := (SmoothManifolds.exists_openSubset_smoothManifold D.totalManifold _
    (i.val.isOpen_baseSet.preimage D.continuous_proj)).choose_spec.2.2
  exact smooth_comp (f := fun x => (id x, (1 : G)))
    (g := fun z => (i.val.trivialization.symm z).val) hp
    (smooth_comp (f := i.val.trivialization.symm) (g := Subtype.val) hZ hi)

end Representatives

theorem horizontal : horizontalType.{u} := by
  intro n d r m a b M P G F N _ _ _ _ _ S L H T 𝕜 _ _ _ _ _ D R e A ω ρ
  try dsimp only
  intro C hC σ hσ hπσ hhor Q
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  letI := Q.space.topology
  intro C' hC' v
  obtain ⟨hs, hd⟩ := hC σ hσ hπσ Q C' hC' v
  let s : Section Q.space.bundle := ⟨_, hs⟩
  refine ⟨s, fun _ => rfl, ?_⟩
  intro X
  apply Subtype.ext
  funext x
  change (C'.cov X s).val x = 0
  rw [← ConnectionForms.pointDerivative_global _ C' s x X]
  change pointDerivative C' (fun y => representative A (σ y) v) x (X.val x) = 0
  rw [hd]
  have hz := LinearMap.mem_ker.mp (hhor x (X.val x))
  unfold coefficient
  rw [hz, map_zero, LinearMap.zero_apply, representative_zero]

section Gauge

variable {n m d : ℕ} {a b : ModelKind} {M N P G F : Type u}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] [TopologicalSpace G] [Group G]
  {S : SmoothManifold n a M} {T : SmoothManifold m b N} {L : SmoothManifold d .euclidean G}
  {H : LieGroupStructure L} {D : SmoothPrincipalBundle S L H P}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Removing the inverse from the gauge formula gives the differential of
a column of moving coefficients. -/
theorem coefficient_action (ω : PrincipalConnection D)
    (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F))
    (σ : N → P) (hσ : IsSmoothMap T D.totalManifold σ)
    (g : N → G) (hg : IsSmoothMap T L g) (x : N) (w : TangentSpace T x) (v : F) :
    let τ := fun y => D.action.act (σ y) (g y)
    let hτ := smoothChangeOfSection D σ hσ g hg
    let U := (ρ.hom (g x) : Module.End ℝ F)
    U (coefficient ω ρ τ hτ x w v) =
      coefficient ω ρ σ hσ x w (U v) +
        algebraDifferential (fun y => (ρ.hom (g y) : Module.End ℝ F))
          (smoothRepresentationComp ρ g hg) x w v := by
  try dsimp only
  have hgauge := Geo0702.PrincipalDifferential.associatedConnection_gauge
    D ω ρ σ hσ g hg x w
  dsimp only at hgauge
  unfold coefficient
  rw [hgauge]
  let A := (ρ.hom (g x) : Module.End ℝ F)
  let B := (ρ.hom (g x)⁻¹ : Module.End ℝ F)
  have hAB : A * B = 1 := by
    change ((ρ.hom (g x) * ρ.hom (g x)⁻¹ : (Module.End ℝ F)ˣ) : Module.End ℝ F) = 1
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  change (A * (B * _ * A + B * _)) v = _
  simp only [mul_add, ← mul_assoc, hAB, one_mul]
  rfl


open private algebraDifferential_bilinear algebraDifferential_congr algebraDifferential_const
  algebraSmooth_linear algebraDifferential_linear repFun_one
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PrincipalDifferential

/-- A bilinear form preserved by the group action is skew for the
infinitesimal action. This does not require a choice of orthonormal coordinates. -/
theorem differential_preserves_pairing (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F))
    (b : LinearMap.BilinForm ℝ F)
    (hb : ∀ g v w, b ((ρ.hom g : Module.End ℝ F) v) ((ρ.hom g : Module.End ℝ F) w) = b v w)
    (ξ : PrincipalLieAlgebra L) (v w : F) :
    b (representationDifferential ρ ξ v) w + b v (representationDifferential ρ ξ w) = 0 := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · simp only [Subsingleton.elim v (0 : F), Subsingleton.elim w (0 : F), map_zero,
      add_zero]
  let A := Module.End ℝ F
  let f : G → A := fun g => ρ.hom g
  let B : A →ₗ[ℝ] A →ₗ[ℝ] A :=
    LinearMap.mk₂ ℝ (fun X Y => b (X v) (Y w) • (1 : A))
      (fun X Y Z => by
        change b (X v + Y v) (Z w) • (1 : A) = _
        rw [map_add, LinearMap.add_apply, add_smul])
      (fun c X Y => by
        change b (c • X v) (Y w) • (1 : A) = _
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul])
      (fun X Y Z => by
        change b (X v) (Y w + Z w) • (1 : A) = _
        rw [map_add, add_smul])
      (fun c X Y => by
        change b (X v) (c • Y w) • (1 : A) = _
        rw [map_smul, smul_eq_mul, mul_smul])
  have hc : (fun g => B (f g) (f g)) = fun _ => b v w • (1 : A) := by
    funext g
    exact congrArg (· • (1 : A)) (hb g v w)
  have hconst : AlgebraSmooth L (fun _ : G => b v w • (1 : A)) :=
    fun l => (algebraMap ℝ (GlobalSmooth L) (l (b v w • (1 : A)))).property
  have h := algebraDifferential_bilinear B f f ρ.smooth ρ.smooth ξ
  rw [algebraDifferential_congr hc _ hconst, algebraDifferential_const _ hconst ξ] at h
  change 0 = (b (representationDifferential ρ ξ v) (f 1 w)) • (1 : A) +
    (b (f 1 v) (representationDifferential ρ ξ w)) • (1 : A) at h
  have h1 : f 1 = 1 := repFun_one ρ
  rw [h1] at h
  change 0 = b (representationDifferential ρ ξ v) w • (1 : A) +
    b v (representationDifferential ρ ξ w) • (1 : A) at h
  rw [← add_smul] at h
  obtain ⟨z, hz⟩ := exists_ne (0 : F)
  have hz' := LinearMap.congr_fun h.symm z
  change (b (representationDifferential ρ ξ v) w + b v (representationDifferential ρ ξ w)) • z =
    0 at hz'
  exact (smul_eq_zero.mp hz').resolve_right hz

/-- Commutation with any fixed endomorphism differentiates to commutation. -/
theorem differential_commutes (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F))
    (J : Module.End ℝ F) (hJ : ∀ g v, (ρ.hom g : Module.End ℝ F) (J v) = J ((ρ.hom g : Module.End ℝ F) v))
    (ξ : PrincipalLieAlgebra L) (v : F) :
    representationDifferential ρ ξ (J v) = J (representationDifferential ρ ξ v) := by
  let A := Module.End ℝ F
  let f : G → A := fun g => ρ.hom g
  let K : A →ₗ[ℝ] A := LinearMap.mulRight ℝ J - LinearMap.mulLeft ℝ J
  have hK : (fun g => K (f g)) = fun _ => 0 := by
    funext g
    apply LinearMap.ext
    intro w
    change f g (J w) - J (f g w) = 0
    exact sub_eq_zero.mpr (hJ g w)
  have hconst : AlgebraSmooth L (fun _ : G => (0 : A)) :=
    fun l => (algebraMap ℝ (GlobalSmooth L) (l 0)).property
  have h := algebraDifferential_linear f ρ.smooth K ξ
  rw [algebraDifferential_congr hK _ hconst, algebraDifferential_const _ hconst ξ] at h
  have hw := LinearMap.congr_fun h.symm v
  change representationDifferential ρ ξ (J v) - J (representationDifferential ρ ξ v) = 0 at hw
  exact sub_eq_zero.mp hw

end Gauge



section MovingSections

open private smooth_of_restrictions smooth_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

variable {n d r m : ℕ} {a b : ModelKind} {M P G F N : Type u}
  [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G] [Group G] [TopologicalSpace N]
  {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
  {T : SmoothManifold m b N} {𝕜 : Type} [RCLike 𝕜] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {D : SmoothPrincipalBundle S L H P} {R : Representation 𝕜 G F}
  {e : F ≃L[ℝ] Euclidean r}

private theorem smooth_representation_coordinates {m' : ℕ} {b' : ModelKind} {N' : Type u}
    [TopologicalSpace N'] {T' : SmoothManifold m' b' N'}
    (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F)) (hρ : Represents R ρ)
    (g : N' → G) (hg : IsSmoothMap T' L g) (v : F) (x : N') :
    VectorSmoothAt T'.smoothStructure.val (fun y => e (R.linear (g y) v)) x := by
  apply VectorSmoothAt.pi
  intro j
  let l : Module.End ℝ F →ₗ[ℝ] ℝ :=
    (LinearMap.proj j).comp (e.toLinearMap.comp (LinearMap.applyₗ v))
  have hs := smoothRepresentationComp ρ g hg l
  have h := (SmoothManifolds.mem_globalSmoothAlgebra_iff T' _).mp hs x
  apply (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
  have he : (fun y => l ((ρ.hom (g y) : Module.End ℝ F))) =
      fun y => e (R.linear (g y) v) j := by
    funext y
    change e ((ρ.hom (g y) : Module.End ℝ F) v) j = _
    rw [hρ (g y) v]
  rw [he] at h
  exact h

/-- A constant vector carried by a smooth principal lift gives a smooth field
along the base map, with the specified quotient representatives. -/
theorem smooth_representative_along (A : SmoothRealization D.toPrincipalBundle R S e)
    (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F)) (hρ : Represents R ρ)
    (σ : N → P) (hσ : IsSmoothMap T D.totalManifold σ)
    (hπσ : IsSmoothMap T S (D.proj ∘ σ)) (v : F) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    IsSmoothMap T A.bundle.totalManifold
      (fun x => (⟨D.proj (σ x), representative A (σ x) v⟩ :
        Bundle.TotalSpace (Euclidean r) A.Fiber)) := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  let U (i : ChartIndex D.toPrincipalBundle) := (D.proj ∘ σ) ⁻¹' i.val.baseSet
  have hU (i : ChartIndex D.toPrincipalBundle) : IsOpen (U i) :=
    i.val.isOpen_baseSet.preimage (continuous_iff_continuousAt.mpr (fun x => (hπσ x).1))
  have hcover (x : N) : ∃ i, x ∈ U i := by
    obtain ⟨c, hc, hm⟩ := D.covers (D.proj (σ x))
    exact ⟨⟨c, hc⟩, hm⟩
  apply smooth_of_restrictions U hU hcover
  intro i
  let V := openManifold T (U i) (hU i)
  have hι : IsSmoothMap V T Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold T (U i) (hU i)).choose_spec.2.2
  let σ' : U i → P := fun x => σ x.val
  have hσ' : IsSmoothMap V D.totalManifold σ' :=
    smooth_comp (f := Subtype.val) (g := σ) hι hσ
  let g (x : U i) := (i.val.trivialization ⟨σ' x, x.property⟩).2
  have hg : IsSmoothMap V L g := smooth_group_coordinate D i σ' hσ' Subtype.property
  have hπσ' : IsSmoothMap V S (D.proj ∘ σ') :=
    smooth_comp (f := Subtype.val) (g := D.proj ∘ σ) hι hπσ
  intro x
  have hx : D.proj (σ' x) ∈ A.bundle.baseSet i := (A.chart_domain i).symm ▸ x.property
  apply SmoothManifolds.Frames.smoothAt_from_trivialization A.bundle V.smoothStructure.property.1
    i hx (hπσ' x) (smooth_representation_coordinates ρ hρ g hg v x (e := e)) (fun _ => rfl)
  apply Filter.Eventually.of_forall
  intro y
  let t := A.bundle.trivialization i
  change (t ⟨D.proj (σ' y), representative A (σ' y) v⟩).2 = e (R.linear (g y) v)
  rw [representative_coordinates A i (σ' y) y.property]
  have hy : D.proj (σ' y) ∈ t.baseSet :=
    (A.bundle.trivialization_baseSet i).symm ▸ ((A.chart_domain i).symm ▸ y.property)
  change (t ⟨D.proj (σ' y), t.symm (D.proj (σ' y)) (e (R.linear (g y) v))⟩).2 = _
  rw [t.mk_symm hy, t.apply_symm_apply' hy]

theorem smooth_representative_pullback (A : SmoothRealization D.toPrincipalBundle R S e)
    (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F)) (hρ : Represents R ρ)
    (σ : N → P) (hσ : IsSmoothMap T D.totalManifold σ)
    (hπσ : IsSmoothMap T S (D.proj ∘ σ)) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∀ (Q : PullbackBundle A.bundle T (D.proj ∘ σ)) (v : F),
    letI := Q.space.topology
    SmoothSection Q.space.bundle (fun x => representative A (σ x) v) := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  intro Q v
  letI := Q.space.topology
  exact SmoothManifolds.BundleOperations.pullback_smooth_lift A.bundle Q T id
    (fun x => representative A (σ x) v)
    (SmoothManifolds.manifoldContDiff_id _ _ T.smoothStructure.property.1)
    (smooth_representative_along A ρ hρ σ hσ hπσ v)

end MovingSections

section LocalUniqueness

open SmoothManifolds (differential_exists differential_spec exists_openSubset_smoothManifold)
open SmoothManifolds.ConstantRankBundles (trivializationFrame)
open SmoothManifolds.OrientedTopDegreeResults.LocalTransport (open_inclusion_differential_equiv)

variable {n d r : ℕ} {a : ModelKind} {M P G F : Type u}
  [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G] [Group G]
  {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
  {𝕜 : Type} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {D : SmoothPrincipalBundle S L H P} {R : Representation 𝕜 G F}
  {e : F ≃L[ℝ] Euclidean r}


open SmoothManifolds (globalToGerm)
open private algebraDifferential_eval tangentEval
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PrincipalDifferential

private def openTangentEquiv (U : Set M) (hU : IsOpen U)
    (hι : IsSmoothMap (openManifold S U hU) S (Subtype.val : U → M)) (p : U) :
    TangentSpace (openManifold S U hU) p ≃ₗ[ℝ] TangentSpace S p.val :=
  (open_inclusion_differential_equiv S U hU _
    (exists_openSubset_smoothManifold S U hU).choose_spec.2.1 hι p).choose

private theorem openTangentEquiv_differential (U : Set M) (hU : IsOpen U)
    (hι : IsSmoothMap (openManifold S U hU) S (Subtype.val : U → M)) (p : U) :
    differential (openManifold S U hU) S Subtype.val hι p =
      (openTangentEquiv U hU hι p).toLinearMap :=
  (differential_exists _ S Subtype.val hι p).unique (differential_spec _ S _ hι p)
    (open_inclusion_differential_equiv S U hU _
      (exists_openSubset_smoothManifold S U hU).choose_spec.2.1 hι p).choose_spec

/-- The scalar germ calculation for a function given on a genuine open set. -/
theorem derivative_totalize (U : Set M) (hU : IsOpen U)
    (hι : IsSmoothMap (openManifold S U hU) S (Subtype.val : U → M))
    (f : GlobalSmooth (openManifold S U hU)) (p : U)
    (w : TangentSpace (openManifold S U hU) p) :
    scalarDerivative S (totalize f.val) p.val (differential _ S Subtype.val hι p w) =
      w.val (globalToGerm _ p f) := by
  have hf := (SmoothManifolds.mem_globalSmoothAlgebra_iff _ _).mp f.property p
  have hv := (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hf
  have ho := (exists_openSubset_smoothManifold S U hU).choose_spec.2.1
  have hv' : VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU) f.val p := by
    change (openManifold S U hU).smoothStructure.val = _ at ho
    rw [ho] at hv
    exact ⟨hv.1, fun c hc hp => hv.2 c
      (SmoothManifolds.subset_maximalExtension
        (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 _ hU) hc) hp⟩
  have ht := (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr (hv'.totalize hU)
  rw [← PullbackConnections.scalar_chain_local Subtype.val hι _ p ht w]
  exact ConnectionForms.scalarDerivative_representative _ f p
    (Filter.Eventually.of_forall fun x => (totalize_of_mem f.val x.val x.property).symm) w

private abbrev associatedChartDomain (A : SmoothRealization D.toPrincipalBundle R S e)
    (i : ChartIndex D.toPrincipalBundle) : Set M :=
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  A.bundle.baseSet i

private theorem associatedChartOpen (A : SmoothRealization D.toPrincipalBundle R S e)
    (i : ChartIndex D.toPrincipalBundle) :
    IsOpen (associatedChartDomain A i) := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  change IsOpen (A.bundle.baseSet i)
  rw [A.chart_domain i]
  exact i.val.isOpen_baseSet

private abbrev associatedChartSection (A : SmoothRealization D.toPrincipalBundle R S e)
    (i : ChartIndex D.toPrincipalBundle) (x : associatedChartDomain A i) : P :=
  i.val.section ⟨x.val, A.chart_domain i ▸ x.property⟩

private theorem associatedChartProjection (A : SmoothRealization D.toPrincipalBundle R S e)
    (i : ChartIndex D.toPrincipalBundle) (x : associatedChartDomain A i) :
    D.proj (associatedChartSection A i x) = x.val :=
  i.val.section_proj _

private theorem associatedChartSection_smooth (A : SmoothRealization D.toPrincipalBundle R S e)
    (i : ChartIndex D.toPrincipalBundle) :
    IsSmoothMap (openManifold S (associatedChartDomain A i) (associatedChartOpen A i))
      D.totalManifold (associatedChartSection A i) :=
  smooth_chart_section D i _ _ (A.chart_domain i).symm

/-- The coefficient on each original associated chart, applied to a base
tangent vector and expressed as an endomorphism of the representation space. -/
def chartCoefficient (A : SmoothRealization D.toPrincipalBundle R S e)
    (ω : PrincipalConnection D) (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F))
    (i : ChartIndex D.toPrincipalBundle) (p : associatedChartDomain A i) :
    TangentSpace S p.val →ₗ[ℝ] Module.End ℝ F :=
  let U := associatedChartDomain A i
  let hU := associatedChartOpen A i
  let T := openManifold S U hU
  let hι : IsSmoothMap T S Subtype.val :=
    (exists_openSubset_smoothManifold S U hU).choose_spec.2.2
  (representationDifferential ρ).comp
    ((principalOneForm D ω.form (associatedChartSection A i p)).comp
      ((differential T D.totalManifold (associatedChartSection A i)
        (associatedChartSection_smooth A i) p).comp
        (openTangentEquiv U hU hι p).symm.toLinearMap))

private theorem chart_frame_representative (A : SmoothRealization D.toPrincipalBundle R S e) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∀ i (p : A.bundle.baseSet i) (j : Fin r),
      (trivializationFrame A.bundle i).section_ j p =
        (associatedChartProjection A i p ▸ representative A (associatedChartSection A i p)
          (e.symm ((Pi.basisFun ℝ (Fin r)) j))) := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  intro i p j
  rw [representative_chart A i ⟨p.val, A.chart_domain i ▸ p.property⟩]
  change (A.bundle.fiberCoordinates i p.val p.property).symm ((Pi.basisFun ℝ (Fin r)) j) = _
  rw [A.bundle.fiberCoordinates_symm_apply, e.apply_symm_apply]

theorem chart_connection_formula (A : SmoothRealization D.toPrincipalBundle R S e)
    (ω : PrincipalConnection D) (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F)) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∀ (C : Connection A.bundle), LocalExpression A ω ρ C →
      ∀ i p w v, (connectionMatrix C (trivializationFrame A.bundle i) p w).mulVec v =
        e (chartCoefficient A ω ρ i p w (e.symm v)) := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  intro C hC i p w v
  let U := A.bundle.baseSet i
  let hU := associatedChartOpen A i
  let hι := (exists_openSubset_smoothManifold S U hU).choose_spec.2.2
  let w' := (openTangentEquiv U hU hι p).symm w
  have hw' : differential (openManifold S U hU) S Subtype.val hι p w' = w := by
    rw [openTangentEquiv_differential U hU hι p]
    exact (openTangentEquiv U hU hι p).apply_symm_apply w
  have h := hC U hU (associatedChartSection A i) (associatedChartSection_smooth A i)
    (associatedChartProjection A i) hι (trivializationFrame A.bundle i)
    (chart_frame_representative A i) p w' v
  rw [hw'] at h
  exact h

private theorem chart_matrix_action (A : SmoothRealization D.toPrincipalBundle R S e)
    (ω : PrincipalConnection D) (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F)) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∀ (C C' : Connection A.bundle), LocalExpression A ω ρ C → LocalExpression A ω ρ C' →
      ∀ i p w, connectionMatrix C (trivializationFrame A.bundle i) p w =
        connectionMatrix C' (trivializationFrame A.bundle i) p w := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  intro C C' hC hC' i p w
  ext j l
  have h := (chart_connection_formula A ω ρ C hC i p w (Pi.single l 1)).trans
    (chart_connection_formula A ω ρ C' hC' i p w (Pi.single l 1)).symm
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun h j

/-- The expression on principal chart sections already determines the connection. -/
theorem unique_of_localExpression (A : SmoothRealization D.toPrincipalBundle R S e)
    (ω : PrincipalConnection D) (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F)) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∀ (C C' : Connection A.bundle), LocalExpression A ω ρ C → LocalExpression A ω ρ C' →
      C = C' := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  intro C C' hC hC'
  have hcov : C.cov = C'.cov := by
    apply LinearMap.ext
    intro X
    apply LinearMap.ext
    intro s
    apply ConnectionForms.section_ext
    intro x
    obtain ⟨i, hi⟩ := A.bundle.covers x
    let p : A.bundle.baseSet i := ⟨x, hi⟩
    let b := trivializationFrame A.bundle i
    let hU : IsOpen (A.bundle.baseSet i) :=
      A.bundle.trivialization_baseSet i ▸ (A.bundle.trivialization i).open_baseSet
    let t := restrictGlobalSection s (A.bundle.baseSet i) hU
    let t₀ := SmoothManifolds.SectionExtension.totalSection (E := A.Fiber) t.val
    have he : ∀ᶠ q in nhds x, s.val q = t₀ q := by
      filter_upwards [hU.mem_nhds hi] with q hq
      change s.val q = SmoothManifolds.SectionExtension.totalSection t.val q
      rw [SmoothManifolds.SectionExtension.totalSection_of_mem _ _ hq]
      rfl
    have hloc (D' : Connection A.bundle) :
        (D'.cov X s).val x = pointDerivative D' t₀ x (X.val x) := by
      rw [← ConnectionForms.pointDerivative_global]
      rw [ConnectionForms.pointDerivative_congr A.bundle D' s.val t₀ x
        ⟨s, Filter.Eventually.of_forall (fun _ => rfl)⟩ he]
    rw [hloc C, hloc C']
    have h₁ := Geo0702.BundleCalculus.local_frame_synthesis A.bundle C b t p (X.val x)
    have h₂ := Geo0702.BundleCalculus.local_frame_synthesis A.bundle C' b t p (X.val x)
    rw [chart_matrix_action A ω ρ C C' hC hC' i p (X.val x)] at h₁
    exact h₁.trans h₂.symm
  cases C
  cases C'
  cases hcov
  rfl

end LocalUniqueness




section FrameGauges

open SmoothManifolds (globalToGerm)
open SmoothManifolds.ConstantRankBundles (trivializationFrame)
open private algebraDifferential_eval tangentEval from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PrincipalDifferential

variable {n d r : ℕ} {a : ModelKind} {M P G F : Type u}
  [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G] [Group G]
  {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
  {𝕜 : Type} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {D : SmoothPrincipalBundle S L H P}
  {R : Representation 𝕜 G F} {e : F ≃L[ℝ] Euclidean r}

private def modelBasis (e : F ≃L[ℝ] Euclidean r) : Module.Basis (Fin r) ℝ F :=
  (Pi.basisFun ℝ (Fin r)).map e.toLinearEquiv.symm

private abbrev modelMatrix (e : F ≃L[ℝ] Euclidean r) :
    Module.End ℝ F ≃ₐ[ℝ] Matrix (Fin r) (Fin r) ℝ :=
  LinearMap.toMatrixAlgEquiv (modelBasis e)

private theorem modelBasis_coordinates (e : F ≃L[ℝ] Euclidean r) :
    (modelBasis e).equivFun = e.toLinearEquiv := by
  rw [modelBasis, Module.Basis.map_equivFun, Pi.basisFun_equivFun]
  rfl

private theorem modelMatrix_entry (e : F ≃L[ℝ] Euclidean r)
    (K : Module.End ℝ F) (j l : Fin r) : modelMatrix e K j l =
      e (K (e.symm ((Pi.basisFun ℝ (Fin r)) l))) j := by
  change LinearMap.toMatrix (modelBasis e) (modelBasis e) K j l = _
  rw [LinearMap.toMatrix_apply, ← Module.Basis.equivFun_apply, modelBasis_coordinates]
  rfl

private theorem modelMatrix_action (e : F ≃L[ℝ] Euclidean r)
    (K : Module.End ℝ F) (v : Euclidean r) :
    (modelMatrix e K).mulVec v = e (K (e.symm v)) := by
  have h := LinearMap.toMatrix_mulVec_repr (modelBasis e) (modelBasis e) K (e.symm v)
  simp only [← Module.Basis.equivFun_apply, modelBasis_coordinates] at h
  change ((modelMatrix e) K).mulVec (e (e.symm v)) = e (K (e.symm v)) at h
  rwa [e.apply_symm_apply] at h

private theorem representative_action_cast (A : SmoothRealization D.toPrincipalBundle R S e)
    (p : P) (g : G) (v : F) {x : M}
    (h₁ : D.proj p = x) (h₂ : D.proj (D.action.act p g) = x) :
    (h₂ ▸ representative A (D.action.act p g) v) =
      (h₁ ▸ representative A p (R.linear g v)) := by
  letI := A.topology
  apply Bundle.TotalSpace.mk_injective x
  apply A.toQuotient.injective
  rw [totalSpace_cast h₂, totalSpace_cast h₁, toQuotient_representative, toQuotient_representative]
  exact Geo0702.associatedRelation D.toPrincipalBundle R.action.rep p g v

private theorem chart_frame_coordinates (A : SmoothRealization D.toPrincipalBundle R S e) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∀ i (p : associatedChartDomain A i) v,
      ((trivializationFrame A.bundle i).basis p).equivFun
        (associatedChartProjection A i p ▸ representative A (associatedChartSection A i p) v) =
          e v := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  intro i p v
  rw [representative_chart A i ⟨p.val, A.chart_domain i ▸ p.property⟩]
  let f := A.bundle.fiberCoordinates i p.val p.property
  change (((Pi.basisFun ℝ (Fin r)).map f.symm).equivFun)
    ((A.bundle.trivialization i).symm p.val (e v)) = _
  rw [← A.bundle.fiberCoordinates_symm_apply i p.val p.property,
    Module.Basis.map_equivFun, Pi.basisFun_equivFun]
  exact f.apply_symm_apply (e v)

private theorem chart_frame_transition (A : SmoothRealization D.toPrincipalBundle R S e)
    (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F)) (hρ : Represents R ρ)
    (i : ChartIndex D.toPrincipalBundle) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∀ {U : Set M} {hU : IsOpen U} (hUi : U ⊆ associatedChartDomain A i)
      (σ : U → P) (hπ : ∀ p : U, D.proj (σ p) = p.val)
      (g : U → G) (_ : ∀ p : U, σ p =
          D.action.act (associatedChartSection A i ⟨p.val, hUi p.property⟩) (g p))
      (f : LocalFrame A.bundle U hU)
      (_ : ∀ p l, f.section_ l p =
        (hπ p ▸ representative A (σ p) (e.symm ((Pi.basisFun ℝ (Fin r)) l)))),
    ∀ p, localTransition (restrictFrame (hU := hU) (trivializationFrame A.bundle i) hUi) f p =
      modelMatrix e (ρ.hom (g p) : Module.End ℝ F) := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  intro U hU hUi σ hπ g hg f hf p
  ext j l
  let x : associatedChartDomain A i := ⟨p.val, hUi p.property⟩
  let v := e.symm ((Pi.basisFun ℝ (Fin r)) l)
  have he : (hπ p ▸ representative A (σ p) v) =
      (associatedChartProjection A i x ▸ representative A (associatedChartSection A i x)
        (R.linear (g p) v)) := by
    have h := representative_action_cast A (associatedChartSection A i x) (g p) v
      (associatedChartProjection A i x) ((congrArg D.proj (hg p).symm).trans (hπ p))
    have hEq : ∀ (q : P) (hq : D.proj q = p.val), q = σ p →
        (hq ▸ representative A q v) = (hπ p ▸ representative A (σ p) v) := by
      intro q hq heq
      subst q
      rfl
    exact (hEq _ _ (hg p).symm).symm.trans h
  change ((trivializationFrame A.bundle i).basis x).equivFun (f.section_ l p) j = _
  rw [hf p l, he, chart_frame_coordinates A i x, modelMatrix_entry, hρ]

/-- The differential of the actual local transition matrix is the entrywise
differential of the representation of the change of section. -/
private theorem frame_transition_derivative (A : SmoothRealization D.toPrincipalBundle R S e)
    (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F)) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∀ {U : Set M} {hU : IsOpen U}
      (g : U → G) (hg : IsSmoothMap (openManifold S U hU) L g)
      (hι : IsSmoothMap (openManifold S U hU) S Subtype.val)
      (b c : LocalFrame A.bundle U hU)
      (_ : ∀ q, localTransition b c q = modelMatrix e (ρ.hom (g q) : Module.End ℝ F)),
    ∀ p w, localTransitionDerivative b c p (differential _ S Subtype.val hι p w) =
      modelMatrix e (algebraDifferential (fun q => (ρ.hom (g q) : Module.End ℝ F))
        (smoothRepresentationComp ρ g hg) p w) := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  intro U hU g hg hι b c hbc p w
  ext j l
  let K : Module.End ℝ F →ₗ[ℝ] ℝ :=
    (LinearMap.proj l).comp ((LinearMap.proj j).comp (modelMatrix e).toLinearMap)
  let γ := scalarCoordinate (fun q => (ρ.hom (g q) : Module.End ℝ F))
    (smoothRepresentationComp ρ g hg) K
  have he : (fun q => localTransition b c q j l) = γ.val := by
    funext q
    exact congrFun (congrFun (hbc q) j) l
  change scalarDerivative S (totalize (fun q => localTransition b c q j l)) _ _ = _
  rw [he, derivative_totalize U hU hι γ p w]
  exact (algebraDifferential_eval _ _ w K).symm


open private intrinsicChain from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PrincipalDifferential
open private smooth_to_open smooth_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

private theorem coefficient_congr {m : ℕ} {b : ModelKind} {N : Type u}
    [TopologicalSpace N] {T : SmoothManifold m b N}
    (ω : PrincipalConnection D) (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F))
    {σ τ : N → P} (h : σ = τ) (hσ : IsSmoothMap T D.totalManifold σ)
    (hτ : IsSmoothMap T D.totalManifold τ) (p : N) (w : TangentSpace T p) :
    coefficient ω ρ σ hσ p w = coefficient ω ρ τ hτ p w := by
  subst τ
  rfl

private theorem chartCoefficient_on_map {m : ℕ} {b : ModelKind} {N : Type u}
    [TopologicalSpace N] {T : SmoothManifold m b N}
    (A : SmoothRealization D.toPrincipalBundle R S e)
    (ω : PrincipalConnection D) (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F))
    (i : ChartIndex D.toPrincipalBundle)
    (f : N → associatedChartDomain A i)
    (hf : IsSmoothMap T (openManifold S _ (associatedChartOpen A i)) f)
    (hf₀ : IsSmoothMap T S (fun x => (f x).val))
    (hσf : IsSmoothMap T D.totalManifold (fun x => associatedChartSection A i (f x)))
    (p : N) (w : TangentSpace T p) :
    coefficient ω ρ (fun x => associatedChartSection A i (f x)) hσf p w =
      chartCoefficient A ω ρ i (f p) (differential T S _ hf₀ p w) := by
  let V := openManifold S _ (associatedChartOpen A i)
  let hι : IsSmoothMap V S Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold S _ (associatedChartOpen A i)).choose_spec.2.2
  have hchain := intrinsicChain f Subtype.val hf hι hf₀ p w
  have hσ := intrinsicChain f (associatedChartSection A i) hf (associatedChartSection_smooth A i)
    hσf p w
  unfold coefficient
  change (differential T D.totalManifold (fun x => associatedChartSection A i (f x)) hσf p) w = _ at hσ
  rw [hσ]
  have he : (openTangentEquiv _ (associatedChartOpen A i) hι (f p)).symm
      (differential T S _ hf₀ p w) = differential T V f hf p w := by
    change differential T S (fun x => (f x).val) hf₀ p w = _ at hchain
    rw [hchain]
    change (openTangentEquiv _ (associatedChartOpen A i) hι (f p)).symm
      (differential (openManifold S _ (associatedChartOpen A i)) S Subtype.val hι (f p)
        (differential T V f hf p w)) = _
    rw [openTangentEquiv_differential _ (associatedChartOpen A i) hι (f p)]
    exact (openTangentEquiv _ (associatedChartOpen A i) hι (f p)).symm_apply_apply _
  change _ = representationDifferential ρ
    (principalOneForm D ω.form _ (differential V D.totalManifold _ (associatedChartSection_smooth A i)
      (f p) ((openTangentEquiv _ (associatedChartOpen A i) hι (f p)).symm
        (differential T S _ hf₀ p w))))
  rw [he]

private theorem section_gauge (A : SmoothRealization D.toPrincipalBundle R S e)
    (ω : PrincipalConnection D) (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F))
    (hρ : Represents R ρ) (i : ChartIndex D.toPrincipalBundle) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∀ {U : Set M} {hU : IsOpen U} (hUi : U ⊆ associatedChartDomain A i)
      (σ : U → P) (hσ : IsSmoothMap (openManifold S U hU) D.totalManifold σ)
      (hπ : ∀ p : U, D.proj (σ p) = p.val)
      (b : LocalFrame A.bundle U hU)
      (_ : ∀ p l, b.section_ l p =
        (hπ p ▸ representative A (σ p) (e.symm ((Pi.basisFun ℝ (Fin r)) l))))
      (p : U) (w : TangentSpace (openManifold S U hU) p),
      let hι := (SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.2
      let v := differential (openManifold S U hU) S Subtype.val hι p w
      let f := restrictFrame (hU := hU) (trivializationFrame A.bundle i) hUi
      modelMatrix e (coefficient ω ρ σ hσ p w) =
        localTransition b f p * modelMatrix e (chartCoefficient A ω ρ i
          ⟨p.val, hUi p.property⟩ v) * localTransition f b p +
        localTransition b f p * localTransitionDerivative f b p v := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  intro U hU hUi σ hσ hπ b hb p w
  let T := openManifold S U hU
  let hι : IsSmoothMap T S Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.2
  let v := differential T S Subtype.val hι p w
  let f₀ : U → associatedChartDomain A i := Set.inclusion hUi
  have hf₀ : IsSmoothMap T (openManifold S _ (associatedChartOpen A i)) f₀ :=
    smooth_to_open (associatedChartOpen A i) Subtype.val hι (fun q => hUi q.property)
  let τ := fun q => associatedChartSection A i (f₀ q)
  have hτ : IsSmoothMap T D.totalManifold τ :=
    smooth_comp (f := f₀) (g := associatedChartSection A i) hf₀ (associatedChartSection_smooth A i)
  have hm (q : U) : D.proj (σ q) ∈ i.val.baseSet := by
    rw [hπ]
    exact A.chart_domain i ▸ hUi q.property
  let g (q : U) := (i.val.trivialization ⟨σ q, hm q⟩).2
  have hg : IsSmoothMap T L g := smooth_group_coordinate D i σ hσ hm
  have hact (q : U) : σ q = D.action.act (τ q) (g q) := by
    let z := i.val.trivialization.symm (⟨q.val, A.chart_domain i ▸ hUi q.property⟩, 1)
    have hz := i.val.trivialization.apply_symm_apply (⟨q.val, A.chart_domain i ▸ hUi q.property⟩, 1)
    have hmem : D.proj (D.action.act z.val (g q)) ∈ i.val.baseSet := by
      rw [D.proj_act]
      exact z.property
    apply congrArg Subtype.val
      (i.val.trivialization.injective (a₁ := ⟨σ q, hm q⟩) (a₂ := ⟨D.action.act z.val (g q), hmem⟩) ?_)
    apply Prod.ext
    · apply Subtype.ext
      rw [i.val.over_base, i.val.over_base, D.proj_act, hπ]
      exact (associatedChartProjection A i (f₀ q)).symm
    · rw [i.val.equivariant z (g q) hmem, hz, one_mul]
  let f := restrictFrame (hU := hU) (trivializationFrame A.bundle i) hUi
  have hG := chart_frame_transition A ρ hρ i hUi σ hπ g hact b hb
  have hdG := frame_transition_derivative A ρ g hg hι f b hG p w
  have he := funext hact
  have hGauge := Geo0702.PrincipalDifferential.associatedConnection_gauge D ω ρ τ hτ g hg p w
  dsimp only at hGauge
  have hω : coefficient ω ρ σ hσ p w =
      (ρ.hom (g p)⁻¹ : Module.End ℝ F) * coefficient ω ρ τ hτ p w *
        (ρ.hom (g p) : Module.End ℝ F) +
      (ρ.hom (g p)⁻¹ : Module.End ℝ F) * algebraDifferential
        (fun q => (ρ.hom (g q) : Module.End ℝ F)) (smoothRepresentationComp ρ g hg) p w := by
    have hτσ : coefficient ω ρ σ hσ p w =
        coefficient ω ρ (fun q => D.action.act (τ q) (g q))
          (smoothChangeOfSection D τ hτ g hg) p w := by
      exact coefficient_congr ω ρ he hσ (smoothChangeOfSection D τ hτ g hg) p w
    rw [hτσ]
    exact hGauge
  have hInv : modelMatrix e (ρ.hom (g p)⁻¹ : Module.End ℝ F) = localTransition b f p := by
    have hi₁ := (ConnectionForms.local_transition_inverse A.bundle f b p).1
    have hi₂ : modelMatrix e (ρ.hom (g p)⁻¹ : Module.End ℝ F) *
        localTransition f b p = 1 := by
      rw [hG p, ← map_mul]
      exact (congrArg (modelMatrix e) (show ((ρ.hom (g p)⁻¹ : Module.End ℝ F) *
        (ρ.hom (g p) : Module.End ℝ F)) = 1 from by
          change ((ρ.hom (g p)⁻¹ * ρ.hom (g p) : (Module.End ℝ F)ˣ) : Module.End ℝ F) = 1
          rw [← map_mul, inv_mul_cancel, map_one]
          rfl)).trans (map_one _)
    calc
      _ = _ * (localTransition f b p * localTransition b f p) := by rw [hi₁, mul_one]
      _ = localTransition b f p := by rw [← mul_assoc, hi₂, one_mul]
  have hC := chartCoefficient_on_map A ω ρ i f₀ hf₀ hι hτ p w
  dsimp only
  rw [hω, map_add, map_mul, map_mul, map_mul, hC, hInv, ← hG p, ← hdG]

end FrameGauges

section ChartSmoothness

open private smooth_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

open SmoothManifolds (differential_id)
open SmoothManifolds.VectorFieldData (SmoothField)
open Specs.Geo0702.Euler.ExteriorCalculus
open SmoothManifolds.ExteriorData (evaluate)

variable {n d r : ℕ} {a : ModelKind} {M P G F : Type u}
  [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G] [Group G]
  {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
  {𝕜 : Type} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {D : SmoothPrincipalBundle S L H P}
  {R : Representation 𝕜 G F} {e : F ≃L[ℝ] Euclidean r}

private def restrict_tangent_field (U : Set M) (hU : IsOpen U) (X : Field S) :
    Field (openManifold S U hU) := by
  let T := openManifold S U hU
  let hι : IsSmoothMap T S Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.2
  let E := openTangentEquiv U hU hι
  let SB := P202.MetricData.tangentStructure S
  let SR := P202.MetricData.tangentRealization S
  let TB := P202.MetricData.tangentStructure T
  let TR := P202.MetricData.tangentRealization T
  letI := SB.topology
  letI := TB.topology
  let Q := P202.PullbackData.bundle SR.space.bundle T Subtype.val hι
  letI := Q.space.topology
  have hm := SmoothManifolds.TangentBundle.map_smooth T S TB SB Subtype.val hι
    (differential T S Subtype.val hι) (SmoothManifolds.differential_spec T S _ hι)
  have hmap : IsSmoothMap TR.space.bundle.totalManifold SR.space.bundle.totalManifold
      (fun q : Bundle.TotalSpace (Euclidean n) (TangentSpace T) =>
        (⟨q.proj.val, E q.proj q.snd⟩ : Bundle.TotalSpace (Euclidean n) (TangentSpace S))) := by
    have hh := smooth_comp TR.smooth_to_original hm
    intro q
    convert (smooth_comp hh SR.smooth_from_original q) using 1
    funext z
    change Bundle.TotalSpace.mk z.proj.val (E z.proj z.snd) =
      Bundle.TotalSpace.mk z.proj.val (differential (openManifold S U hU) S Subtype.val hι z.proj z.snd)
    rw [openTangentEquiv_differential U hU hι z.proj]
    rfl
  have hl := SmoothManifolds.BundleOperations.pullback_smooth_lift SR.space.bundle Q
    TR.space.bundle.totalManifold Bundle.TotalSpace.proj (fun q => E q.proj q.snd)
    TR.space.bundle.projection_smooth hmap
  have hinv := SmoothManifolds.MetricSplittings.inverse_smooth TR.space.bundle Q.space.bundle E hl
  have hx := SmoothManifolds.BundleOperations.pullback_smooth_lift SR.space.bundle Q
    T id (fun q => X.val q.val)
    (SmoothManifolds.manifoldContDiff_id _ _ T.smoothStructure.property.1)
    (smooth_comp hι X.property)
  exact ⟨fun p => (E p).symm (X.val p.val), smooth_comp hx hinv⟩

private def evaluated_form_smooth {m m' : ℕ} {b b' : ModelKind} {N N' : Type u}
    [TopologicalSpace N] [TopologicalSpace N']
    {T : SmoothManifold m b N} {T' : SmoothManifold m' b' N'}
    (f : N → N') (hf : IsSmoothMap T T' f) (α : smoothFormValue T' 1) (X : Field T) :
    GlobalSmooth T := by
  let C := cotangentValue T
  let TB := P202.MetricData.tangentStructure T
  let Z := originalField T X
  letI := TB.topology
  letI := C.tangent.topology
  have hi := SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) _ T.smoothStructure.property.1
  have hmap := SmoothManifolds.TangentBundle.map_smooth T T TB C.tangent id hi
    (fun _ => LinearMap.id) (SmoothManifolds.differential_id T)
  let Y : SmoothField C.tangent := {
    val := X.val
    smooth := by
      letI := (P202.MetricData.tangentStructure T).topology
      letI := C.tangent.topology
      exact @smooth_comp _ _ _ _ TB.topology C.tangent.topology
        _ _ _ _ _ _ T TB.manifold C.tangent.manifold _ _ Z.smooth hmap }
  let β := pullbackValue f hf 1 α
  have hβ := ((canonicalCalculusValue T).val.mem_forms 1 _).mp β.property
  refine ⟨fun p => evaluate (TangentSpace T' (f p)) 1 (α.val (f p))
    (fun _ => differential T T' f hf p (X.val p)), (SmoothManifolds.mem_globalSmoothAlgebra_iff T _).mpr ?_⟩
  have hs := SmoothManifolds.InvariantExteriorFormulaResults.evaluation_smooth C
    (formBundleValue T 1) β.val hβ (fun _ => Y)
  convert hs using 1
  funext p
  exact (SmoothManifolds.FormPullbackResults.pullback_apply T T' f
    (differential T T' f hf) 1 α.val p (fun _ => X.val p)).symm

set_option maxHeartbeats 650000 in
/-- Each column entry of a chart connection form is a smooth covector on the
actual chart domain. -/
theorem chart_coefficient_smooth (A : SmoothRealization D.toPrincipalBundle R S e)
    (ω : PrincipalConnection D) (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F))
    (i : ChartIndex D.toPrincipalBundle) (j l : Fin r) :
    ManifoldSmoothOn S.smoothStructure.val (cotangentBundle S).totalManifold.smoothStructure.val
      (fun q => (⟨q, SmoothManifolds.SectionExtension.totalSection
        (E := fun p => Module.Dual ℝ (TangentSpace S p))
        (fun p : associatedChartDomain A i =>
          ((LinearMap.proj j).comp (e.toLinearMap.comp
            (LinearMap.applyₗ (e.symm ((Pi.basisFun ℝ (Fin r)) l))))).comp
              (chartCoefficient A ω ρ i p)) q⟩ :
        Bundle.TotalSpace (Euclidean n) (fun p => Module.Dual ℝ (TangentSpace S p))))
      (associatedChartDomain A i) := by
  let U := associatedChartDomain A i
  let hU := associatedChartOpen A i
  let T := openManifold S U hU
  let k : Module.End ℝ F →ₗ[ℝ] ℝ :=
    (LinearMap.proj j).comp (e.toLinearMap.comp
      (LinearMap.applyₗ (e.symm ((Pi.basisFun ℝ (Fin r)) l))))
  let form (p : U) := k.comp (chartCoefficient A ω ρ i p)
  apply ConnectionForms.covector_smoothOn_of_evaluations
  intro X p hp
  let Y := restrict_tangent_field U hU X
  let σ := associatedChartSection A i
  let hσ := associatedChartSection_smooth A i
  let φ (z : Fin d) := evaluated_form_smooth σ hσ (ω.form z) Y
  let K := k.comp ((representationDifferential ρ).comp (principalLieCoordinates L).symm.toLinearMap)
  let β : GlobalSmooth T := ∑ z : Fin d, K ((Pi.basisFun ℝ (Fin d)) z) • φ z
  have hβ : ∀ q : U, β.val q = form q (X.val q.val) := by
    intro q
    change β.val q = K (fun z => evaluate _ 1 ((ω.form z).val (σ q))
      (fun _ => differential T D.totalManifold σ hσ q (Y.val q)))
    let Z : Euclidean d := fun z => evaluate _ 1 ((ω.form z).val (σ q))
      (fun _ => differential T D.totalManifold σ hσ q (Y.val q))
    have hh := congrArg K ((Pi.basisFun ℝ (Fin d)).sum_equivFun Z)
    rw [map_sum] at hh
    rw [← hh]
    simp only [β, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Subalgebra.coe_smul,
      Pi.smul_apply, smul_eq_mul, map_smul, Pi.basisFun_equivFun,
      LinearEquiv.refl_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  have hv := (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
    ((SmoothManifolds.mem_globalSmoothAlgebra_iff T _).mp β.property ⟨p, hp⟩)
  have hT : T.smoothStructure.val = _ :=
    (SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.1
  have hv' : VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU) β.val ⟨p, hp⟩ :=
    ⟨hv.1, fun c hc hcp => hv.2 c (hT.symm ▸ SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 _ hU) hc) hcp⟩
  apply (hv'.totalize hU).congr
  filter_upwards [hU.mem_nhds hp] with q hq
  rw [totalize_of_mem _ _ hq, hβ, SmoothManifolds.SectionExtension.totalSection_of_mem _ _ hq]

end ChartSmoothness


section Gluing

open SmoothManifolds.ConstantRankBundles (trivializationFrame)
open Geo0702.ConnectionGluing (LocalConnectionData)
open private intrinsicChain from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PrincipalDifferential
open private smooth_comp smooth_open_inclusion from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

variable {n d r : ℕ} {a : ModelKind} {M P G F : Type u}
  [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G] [Group G]
  {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
  {𝕜 : Type} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {D : SmoothPrincipalBundle S L H P}
  {R : Representation 𝕜 G F} {e : F ≃L[ℝ] Euclidean r}

private theorem restriction_matrix {ι : Type u} {E : M → Type}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : Connection B)
    {U V : Set M} {hU : IsOpen U} {hV : IsOpen V} (hUV : U ⊆ V)
    (b : LocalFrame B V hV) (p : U) (v : TangentSpace S p.val) :
    connectionMatrix C (restrictFrame (hU := hU) b hUV) p v =
      connectionMatrix C b ⟨p.val, hUV p.property⟩ v := by
  ext j l
  exact LinearMap.congr_fun (ConnectionForms.connectionForm_restriction B C hUV b p j l) v

/-- The principal sections of the original atlas give the gluing data for the
associated connection, using the derived representation on every chart. -/
private def local_connection_data (A : SmoothRealization D.toPrincipalBundle R S e)
    (ω : PrincipalConnection D) (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F))
    (hρ : Represents R ρ) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    LocalConnectionData A.bundle (ChartIndex D.toPrincipalBundle) := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  refine {
    domain := associatedChartDomain A
    isOpen := associatedChartOpen A
    covers := A.bundle.covers
    frame := trivializationFrame A.bundle
    form := fun i p j l => ((LinearMap.proj l).comp
      ((LinearMap.proj j).comp (modelMatrix e).toLinearMap)).comp (chartCoefficient A ω ρ i p)
    smooth := ?_
    gauge := ?_ }
  · intro i j l
    convert chart_coefficient_smooth A ω ρ i j l using 1
    funext q
    congr 1
    congr 1
    funext p
    ext v
    exact modelMatrix_entry e _ j l
  · intro i j p v
    let Ui := associatedChartDomain A i
    let Uj := associatedChartDomain A j
    let U := Ui ∩ Uj
    let hU : IsOpen U := (associatedChartOpen A i).inter (associatedChartOpen A j)
    let T := openManifold S U hU
    let hι : IsSmoothMap T S Subtype.val :=
      (SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.2
    let w := (openTangentEquiv U hU hι p).symm v
    have hw : differential T S Subtype.val hι p w = v := by
      change differential (openManifold S U hU) S Subtype.val hι p w = v
      rw [openTangentEquiv_differential]
      exact (openTangentEquiv U hU hι p).apply_symm_apply v
    let fj : U → Uj := Set.inclusion inter_subset_right
    have hfj := smooth_open_inclusion (SX := S) hU (associatedChartOpen A j) inter_subset_right
    let τ := fun q => associatedChartSection A j (fj q)
    have hτ : IsSmoothMap T D.totalManifold τ :=
      smooth_comp (f := fj) (g := associatedChartSection A j) hfj (associatedChartSection_smooth A j)
    let b := restrictFrame (hU := hU) (trivializationFrame A.bundle j) inter_subset_right
    have hb (q : U) (l : Fin r) : b.section_ l q =
        (associatedChartProjection A j (fj q) ▸ representative A (τ q)
          (e.symm ((Pi.basisFun ℝ (Fin r)) l))) :=
      chart_frame_representative A j (fj q) l
    have h := section_gauge A ω ρ hρ i inter_subset_left τ hτ
      (fun q => associatedChartProjection A j (fj q)) b hb p w
    dsimp only at h
    rw [chartCoefficient_on_map A ω ρ j fj hfj hι hτ, hw] at h
    exact h

set_option maxHeartbeats 600000 in
/-- Starting with the chart formula suffices to recover the formula for all
smooth local sections of the principal bundle. -/
private theorem local_expression_of_chartFormula (A : SmoothRealization D.toPrincipalBundle R S e)
    (ω : PrincipalConnection D) (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F))
    (hρ : Represents R ρ) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∀ (C : Connection A.bundle),
      (∀ i p v, connectionMatrix C (trivializationFrame A.bundle i) p v =
        modelMatrix e (chartCoefficient A ω ρ i p v)) →
      LocalExpression A ω ρ C := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  intro C hC U hU σ hσ hπ hι b hb p w y
  obtain ⟨i, hi⟩ := A.bundle.covers p.val
  let V := associatedChartDomain A i ∩ U
  let hV : IsOpen V := (associatedChartOpen A i).inter hU
  let q : V := ⟨p.val, hi, p.property⟩
  let fi : V → U := Set.inclusion inter_subset_right
  let T := openManifold S U hU
  let T' := openManifold S V hV
  have hfi : IsSmoothMap T' T fi := smooth_open_inclusion hV hU inter_subset_right
  let hι' : IsSmoothMap T' S Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold S V hV).choose_spec.2.2
  let v := differential T S Subtype.val hι p w
  let w' := (openTangentEquiv V hV hι' q).symm v
  have hv' : differential T' S Subtype.val hι' q w' = v := by
    change differential (openManifold S V hV) S Subtype.val hι' q w' = v
    rw [openTangentEquiv_differential]
    exact (openTangentEquiv V hV hι' q).apply_symm_apply v
  have hw' : differential T' T fi hfi q w' = w := by
    apply (openTangentEquiv U hU hι p).injective
    change (openTangentEquiv U hU hι p).toLinearMap
      (differential T' T fi hfi q w') = (openTangentEquiv U hU hι p).toLinearMap w
    rw [← openTangentEquiv_differential U hU hι p]
    exact (intrinsicChain fi Subtype.val hfi hι hι' q w').symm.trans hv'
  let σ' := fun x => σ (fi x)
  have hσ' : IsSmoothMap T' D.totalManifold σ' := smooth_comp (f := fi) (g := σ) hfi hσ
  let b' := restrictFrame (hU := hV) b inter_subset_right
  let c' := restrictFrame (hU := hV) (trivializationFrame A.bundle i) inter_subset_left
  have hg := section_gauge A ω ρ hρ i inter_subset_left σ' hσ'
    (fun z => hπ (fi z)) b' (fun z l => hb (fi z) l) q w'
  dsimp only at hg
  rw [hv'] at hg
  have hσw : coefficient ω ρ σ' hσ' q w' = coefficient ω ρ σ hσ p w := by
    unfold coefficient
    have hc := intrinsicChain fi σ hfi hσ hσ' q w'
    change differential T' D.totalManifold σ' hσ' q w' = _ at hc
    rw [hc, hw']
  rw [hσw] at hg
  have htrans := ConnectionForms.local_frame_transformation A.bundle C c' b' q v
  change connectionMatrix C b' q v =
    localTransition b' c' q * connectionMatrix C c' q v * localTransition c' b' q +
    localTransition b' c' q * localTransitionDerivative c' b' q v at htrans
  let G := localTransition c' b' q
  let Ginv := localTransition b' c' q
  let Gder := localTransitionDerivative c' b' q v
  let pᵢ : A.bundle.baseSet i := ⟨q.val, q.property.1⟩
  have hbmat : connectionMatrix C b' q v = connectionMatrix C b p v :=
    restriction_matrix C inter_subset_right b q v
  have himat : connectionMatrix C c' q v = connectionMatrix C (trivializationFrame A.bundle i) pᵢ v :=
    restriction_matrix C inter_subset_left (trivializationFrame A.bundle i) q v
  have hm : connectionMatrix C c' q v = modelMatrix e (chartCoefficient A ω ρ i pᵢ v) :=
    himat.trans (hC i pᵢ v)
  have heq : connectionMatrix C b p v = modelMatrix e (coefficient ω ρ σ hσ p w) := calc
    _ = connectionMatrix C b' q v := hbmat.symm
    _ = Ginv * connectionMatrix C c' q v * G + Ginv * Gder := htrans
    _ = Ginv * modelMatrix e (chartCoefficient A ω ρ i pᵢ v) * G +
        Ginv * Gder := congrArg (fun K => Ginv * K * G + Ginv * Gder) hm
    _ = _ := hg.symm
  change (connectionMatrix C b p v).mulVec y = _
  rw [heq, modelMatrix_action]

/-- A connection with the required local formula exists, including at
boundary charts of the base. -/
theorem exists_localExpression (A : SmoothRealization D.toPrincipalBundle R S e)
    (ω : PrincipalConnection D) (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F))
    (hρ : Represents R ρ) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∃ C : Connection A.bundle, LocalExpression A ω ρ C := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  obtain ⟨C, hC, _⟩ := Geo0702.ConnectionGluing.exists_unique (local_connection_data A ω ρ hρ)
  exact ⟨C, local_expression_of_chartFormula A ω ρ hρ C hC⟩

end Gluing


section MovingDerivative

open SmoothManifolds (globalToGerm)
open SmoothManifolds.ConstantRankBundles (trivializationFrame)
open private intrinsicChain algebraDifferential_eval tangentEval from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PrincipalDifferential
open private smooth_comp smooth_to_open from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

variable {n d r : ℕ} {a : ModelKind} {M P G F : Type u}
  [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G] [Group G]
  {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
  {𝕜 : Type} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {D : SmoothPrincipalBundle S L H P}
  {R : Representation 𝕜 G F} {e : F ≃L[ℝ] Euclidean r}

private theorem chart_action (i : ChartIndex D.toPrincipalBundle) (p : P)
    (hp : D.proj p ∈ i.val.baseSet) :
    p = D.action.act (i.val.section ⟨D.proj p, hp⟩) (i.val.trivialization ⟨p, hp⟩).2 := by
  let x : i.val.baseSet := ⟨D.proj p, hp⟩
  let z := i.val.trivialization.symm (x, 1)
  let g := (i.val.trivialization ⟨p, hp⟩).2
  have hz := i.val.trivialization.apply_symm_apply (x, 1)
  have hm : D.proj (D.action.act z.val g) ∈ i.val.baseSet := by
    rw [D.proj_act]
    exact z.property
  apply congrArg Subtype.val
    (i.val.trivialization.injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨D.action.act z.val g, hm⟩) ?_)
  apply Prod.ext
  · apply Subtype.ext
    rw [i.val.over_base, i.val.over_base, D.proj_act]
    exact (i.val.section_proj x).symm
  · rw [i.val.equivariant z g hm, hz, one_mul]

private theorem moving_of_localExpression (A : SmoothRealization D.toPrincipalBundle R S e)
    (ω : PrincipalConnection D) (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F))
    (hρ : Represents R ρ) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∀ (C : Connection A.bundle), LocalExpression A ω ρ C → MovingFrameExpression A ω ρ C := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  intro C hC m b N _ T σ hσ hF Q C' hQ v
  letI := Q.space.topology
  let f := D.proj ∘ σ
  have hs := smooth_representative_pullback A ρ hρ σ hσ hF Q v
  refine ⟨hs, ?_⟩
  intro x w
  obtain ⟨i, hi⟩ := A.bundle.covers (f x)
  let U := associatedChartDomain A i
  let hU := associatedChartOpen A i
  let V := f ⁻¹' U
  let hV := hU.preimage (continuous_iff_continuousAt.mpr (fun y => (hF y).1))
  let p : V := ⟨x, hi⟩
  let T' := openManifold T V hV
  let hι : IsSmoothMap T' T Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold T V hV).choose_spec.2.2
  let w' := (openTangentEquiv V hV hι p).symm w
  have hw : differential T' T Subtype.val hι p w' = w := by
    change differential (openManifold T V hV) T Subtype.val hι p w' = w
    rw [openTangentEquiv_differential]
    exact (openTangentEquiv V hV hι p).apply_symm_apply w
  let σ' : V → P := fun y => σ y.val
  have hσ' : IsSmoothMap T' D.totalManifold σ' := smooth_comp (f := Subtype.val) (g := σ) hι hσ
  let f₀ : V → U := fun y => ⟨f y.val, y.property⟩
  have hf₀' : IsSmoothMap T' S (fun y => (f₀ y).val) :=
    smooth_comp (f := Subtype.val) (g := f) hι hF
  have hf₀ : IsSmoothMap T' (openManifold S U hU) f₀ :=
    smooth_to_open hU _ hf₀' Subtype.property
  let τ := fun y => associatedChartSection A i (f₀ y)
  have hτ : IsSmoothMap T' D.totalManifold τ :=
    smooth_comp (f := f₀) (g := associatedChartSection A i) hf₀ (associatedChartSection_smooth A i)
  let hp' (q : V) : D.proj (σ' q) ∈ i.val.baseSet := A.chart_domain i ▸ q.property
  let g (y : V) := (i.val.trivialization ⟨σ' y, hp' y⟩).2
  have hg := smooth_group_coordinate D i σ' hσ' hp'
  have hστ : σ' = fun q => D.action.act (τ q) (g q) :=
    funext (fun q => chart_action i (σ' q) (hp' q))
  have hcoef : coefficient ω ρ σ' hσ' p w' = coefficient ω ρ σ hσ x w := by
    unfold coefficient
    have hh := intrinsicChain (Subtype.val : V → N) σ hι hσ hσ' p w'
    change differential T' D.totalManifold σ' hσ' p w' = _ at hh
    rw [hh, hw]
  have hbase : differential T' S (fun y => (f₀ y).val) hf₀' p w' =
      differential T S f hF x w := by
    have hh := intrinsicChain (Subtype.val : V → N) f hι hF hf₀' p w'
    rw [hw] at hh
    exact hh
  have hτcoef := chartCoefficient_on_map A ω ρ i f₀ hf₀ hf₀' hτ p w'
  rw [hbase] at hτcoef
  have hGauge := coefficient_action ω ρ τ hτ g hg p w' v
  dsimp only at hGauge
  rw [← coefficient_congr ω ρ hστ hσ' (smoothChangeOfSection D τ hτ g hg) p w',
    hcoef, hτcoef] at hGauge
  let b₀ := trivializationFrame A.bundle i
  obtain ⟨c, hc⟩ := Geo0702.BundleCalculus.pullback_frame_exists A.bundle f hF Q U hU b₀
  let s : Section Q.space.bundle := ⟨fun y => representative A (σ y) v, hs⟩
  let s' := restrictGlobalSection s V hV
  have hlocal := Geo0702.BundleCalculus.pullback_local_formula A.bundle C f hF Q C' hQ
    hU hV b₀ c hc s' p w
  let s₀ := SmoothManifolds.SectionExtension.totalSection (E := fun y : N => A.Fiber (f y)) s'.val
  have he : ∀ᶠ y in nhds x, s.val y = s₀ y := by
    filter_upwards [hV.mem_nhds p.property] with y hy
    change s.val y = SmoothManifolds.SectionExtension.totalSection
      (E := fun y : N => A.Fiber (f y)) s'.val y
    rw [SmoothManifolds.SectionExtension.totalSection_of_mem _ _ hy]
    rfl
  have hder := ConnectionForms.pointDerivative_congr Q.space.bundle C' s.val _ x
    ⟨s, Filter.Eventually.of_forall (fun _ => rfl)⟩ he
  change pointDerivative C' s.val x = pointDerivative C' s₀ x at hder
  change pointDerivative C' s₀ x w = _ at hlocal
  rw [← hder] at hlocal
  have hcoord (q : V) (z : F) :
      (c.basis q).equivFun (representative A (σ q.val) z) =
        e ((ρ.hom (g q) : Module.End ℝ F) z) := by
    have hb : c.basis q = b₀.basis (f₀ q) := by
      ext j
      rw [c.basis_eq, b₀.basis_eq, hc]
    rw [hb, representative_coordinates A i (σ' q) (hp' q), hρ]
    let E := A.bundle.fiberCoordinates i (f q.val) q.property
    change ((Pi.basisFun ℝ (Fin r)).map E.symm).equivFun
      ((A.bundle.trivialization i).symm (f q.val) (e (R.linear (g q) z))) = _
    rw [← A.bundle.fiberCoordinates_symm_apply i (f q.val) q.property,
      Module.Basis.map_equivFun, Pi.basisFun_equivFun]
    exact E.apply_symm_apply _
  change pointDerivative C' s.val x w = _
  rw [hlocal]
  apply (c.basis p).equivFun.injective
  rw [P202.PullbackData.localFormula, LinearEquiv.apply_symm_apply, hcoord]
  funext j
  have hc' (l : Fin r) : (fun q => SmoothManifolds.FrameData.coefficients c s'.val q l) =
      fun q => e ((ρ.hom (g q) : Module.End ℝ F) v) l :=
    funext (fun q => congrFun (hcoord q v) l)
  let L' : Module.End ℝ F →ₗ[ℝ] ℝ :=
    (LinearMap.proj j).comp (e.toLinearMap.comp (LinearMap.applyₗ v))
  let γ := scalarCoordinate (fun q => (ρ.hom (g q) : Module.End ℝ F))
    (smoothRepresentationComp ρ g hg) L'
  have hd : scalarDerivative T (totalize (fun q => SmoothManifolds.FrameData.coefficients c s'.val q j))
      x w = e (algebraDifferential (fun q => (ρ.hom (g q) : Module.End ℝ F))
        (smoothRepresentationComp ρ g hg) p w' v) j := by
    rw [hc' j, ← hw]
    change scalarDerivative T (totalize γ.val) p.val (differential T' T Subtype.val hι p w') = _
    rw [derivative_totalize V hV hι γ p w']
    exact (algebraDifferential_eval _ _ w' L').symm
  change _ + (connectionMatrix C b₀ (f₀ p) (differential T S f hF x w)).mulVec
      (SmoothManifolds.FrameData.coefficients c s'.val p) j = _
  have hc'' : SmoothManifolds.FrameData.coefficients c s'.val p =
      e ((ρ.hom (g p) : Module.End ℝ F) v) := hcoord p v
  rw [hd, hc'', chart_connection_formula A ω ρ C hC, e.symm_apply_apply]
  have hh := congrArg (fun z => e z j) hGauge.symm
  change e (_ + _) j = _ at hh
  rw [map_add, Pi.add_apply] at hh
  exact (add_comm _ _).trans hh

theorem exists_unique : existsUniqueType.{u} := by
  intro n d r a M P G F _ _ _ _ S L H 𝕜 _ _ _ _ _ D R e A ω ρ hρ
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  obtain ⟨C, hC⟩ := exists_localExpression A ω ρ hρ
  exact ⟨C, ⟨hC, moving_of_localExpression A ω ρ hρ C hC⟩,
    fun C' hC' => unique_of_localExpression A ω ρ C' C hC'.1 hC⟩

end MovingDerivative

open private d d_mul d_sum d_const const_smooth mul_smooth coef coef_smooth diffColumn
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.ConnectionGluing

section PairingCalculus

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {U : Set M} (hU : IsOpen U)

private theorem bilinear_expand (b : LinearMap.BilinForm ℝ (Euclidean r)) (x y : Euclidean r) :
    b x y = ∑ i : Fin r, ∑ j : Fin r, b (Pi.single i 1) (Pi.single j 1) * (x i * y j) := by
  let e := Pi.basisFun ℝ (Fin r)
  conv_lhs => rw [← e.sum_equivFun x, ← e.sum_equivFun y]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, e, Pi.basisFun_equivFun, Pi.basisFun_apply, LinearEquiv.refl_apply]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

include hU in
private theorem bilinear_derivative (b : LinearMap.BilinForm ℝ (Euclidean r))
    (f g : U → Euclidean r) (p : U) (v : TangentSpace S p.val)
    (hf : ∀ i, VectorSmoothAt S.smoothStructure.val (totalize (fun q => f q i)) p.val)
    (hg : ∀ j, VectorSmoothAt S.smoothStructure.val (totalize (fun q => g q j)) p.val) :
    let df := fun i => d (fun q => f q i) p v
    let dg := fun j => d (fun q => g q j) p v
    VectorSmoothAt S.smoothStructure.val (totalize (fun q => b (f q) (g q))) p.val ∧
      d (fun q => b (f q) (g q)) p v = b df (g p) + b (f p) dg := by
  let b' (i j : Fin r) := b (Pi.single i 1) (Pi.single j 1)
  let a (i j : Fin r) (q : U) := b' i j * (f q i * g q j)
  have ha i j := mul_smooth (hU := hU) _ _ p (const_smooth (S := S) (hU := hU) p (b' i j))
    (mul_smooth (hU := hU) _ _ p (hf i) (hg j))
  have hrow (i : Fin r) : VectorSmoothAt S.smoothStructure.val
      (totalize (fun q => ∑ j, a i j q)) p.val := by
    apply (VectorSmoothAt.sum (ha i)).congr
    filter_upwards [hU.mem_nhds p.property] with q hq
    simp only [totalize_of_mem _ q hq, a]
  dsimp only
  have he : (fun q => b (f q) (g q)) = fun q => ∑ i, ∑ j, a i j q :=
    funext (fun q => bilinear_expand b (f q) (g q))
  rw [he]
  constructor
  · apply (VectorSmoothAt.sum hrow).congr
    filter_upwards [hU.mem_nhds p.property] with q hq
    simp only [totalize_of_mem _ q hq, a]
  rw [bilinear_expand b (fun i => d (fun q => f q i) p v) (g p),
    bilinear_expand b (f p) (fun j => d (fun q => g q j) p v)]
  rw [d_sum (hU := hU) _ p v hrow]
  simp_rw [d_sum (hU := hU) (a _) p v (ha _)]
  have hder (i j : Fin r) :
      d (a i j) p v = b' i j * (d (fun q => f q i) p v * g p j + f p i * d (fun q => g q j) p v) := by
    change d (fun q => b' i j * (f q i * g q j)) p v = _
    rw [d_mul (hU := hU) _ _ p v (const_smooth (S := S) (hU := hU) p (b' i j))
      (mul_smooth (hU := hU) _ _ p (hf i) (hg j)),
      d_mul (hU := hU) _ _ p v (hf i) (hg j)]
    rw [d_const (hU := hU)]
    ring
  simp only [hder, mul_add, Finset.sum_add_distrib, b']

end PairingCalculus


section Compatibility

variable {n d r : ℕ} {a : ModelKind} {M P G F : Type u}
  [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G] [Group G]
  {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
  {𝕜 : Type} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {D : SmoothPrincipalBundle S L H P}
  {R : Representation 𝕜 G F} {e : F ≃L[ℝ] Euclidean r}

open SmoothManifolds.ConstantRankBundles (trivializationFrame)

private theorem in_chart_pairing {M' : Type*} {E : M' → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    (g : (x : M') → LinearMap.BilinForm ℝ (E x))
    {x y : M'} (h : x = y) (v w : E x) :
    g y (h ▸ v) (h ▸ w) = g x v w := by
  cases h
  rfl

private theorem cov_frame_formula
    {ι : Type u} {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : Connection B)
    {U : Set M} {hU : IsOpen U} (f : LocalFrame B U hU) (s : Section B) (X : Field S) (p : U) :
    coef f (C.cov X s) p = diffColumn f s p (X.val p.val) +
      (connectionMatrix C f p (X.val p.val)).mulVec (coef f s p) := by
  let t := restrictGlobalSection s U hU
  have he : ∀ᶠ q in nhds p.val, s.val q = SmoothManifolds.SectionExtension.totalSection t.val q := by
    filter_upwards [hU.mem_nhds p.property] with q hq
    rw [SmoothManifolds.SectionExtension.totalSection_of_mem _ _ hq]
    rfl
  have hg := ConnectionForms.pointDerivative_congr B C s.val _ p.val
    ⟨s, Filter.Eventually.of_forall (fun _ => rfl)⟩ he
  have hf := Geo0702.BundleCalculus.local_frame_synthesis B C f t p (X.val p.val)
  change pointDerivative C s.val p.val =
    pointDerivative C (SmoothManifolds.SectionExtension.totalSection t.val) p.val at hg
  rw [← hg, ConnectionForms.pointDerivative_global] at hf
  change (C.cov X s).val p.val = (f.basis p).equivFun.symm
    (diffColumn f s p (X.val p.val) +
      (connectionMatrix C f p (X.val p.val)).mulVec (coef f s p)) at hf
  rw [coef, hf, LinearEquiv.apply_symm_apply]

private theorem chart_pairing (A : SmoothRealization D.toPrincipalBundle R S e)
    (b : LinearMap.BilinForm ℝ F) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∀ (g : (p : M) → LinearMap.BilinForm ℝ (A.Fiber p)),
    (∀ p v w, g (D.proj p) (representative A p v) (representative A p w) = b v w) →
    ∀ i (p : A.bundle.baseSet i) (v w : A.Fiber p.val),
      g p.val v w =
        b (e.symm (((trivializationFrame A.bundle i).basis p).equivFun v))
          (e.symm (((trivializationFrame A.bundle i).basis p).equivFun w)) := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  intro g hg i p v w
  let y : i.val.baseSet := ⟨p.val, A.chart_domain i ▸ p.property⟩
  let f := A.bundle.fiberCoordinates i p.val p.property
  have hf : ((trivializationFrame A.bundle i).basis p).equivFun = f := by
    change ((Pi.basisFun ℝ (Fin r)).map f.symm).equivFun = f
    rw [Module.Basis.map_equivFun, Pi.basisFun_equivFun]
    ext z j
    rfl
  rw [hf, ← hg (i.val.section y), ← in_chart_pairing g (i.val.section_proj y)]
  rw [representative_chart A i y, representative_chart A i y, e.apply_symm_apply, e.apply_symm_apply]
  change g p.val v w =
    g p.val ((A.bundle.trivialization i).symm p.val (f v))
      ((A.bundle.trivialization i).symm p.val (f w))
  rw [← A.bundle.fiberCoordinates_symm_apply i p.val p.property,
    ← A.bundle.fiberCoordinates_symm_apply i p.val p.property,
    f.symm_apply_apply, f.symm_apply_apply]

/-- Pairing compatibility holds for any invariant real bilinear form,
including either scalar component of a Hermitian form. -/
theorem compatible_bilinear (A : SmoothRealization D.toPrincipalBundle R S e)
    (ω : PrincipalConnection D) (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F))
    (hρ : Represents R ρ) (b : LinearMap.BilinForm ℝ F) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∀ (C : Connection A.bundle) (g : (p : M) → LinearMap.BilinForm ℝ (A.Fiber p)),
    LocalExpression A ω ρ C →
    (∀ z v w, b (R.linear z v) (R.linear z w) = b v w) →
    (∀ p v w, g (D.proj p) (representative A p v) (representative A p w) = b v w) →
    IsMetricCompatible C g := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  intro C g hC hb hg X s t x
  obtain ⟨i, hi⟩ := A.bundle.covers x
  let U := A.bundle.baseSet i
  let hU : IsOpen U := associatedChartOpen A i
  let p : U := ⟨x, hi⟩
  let f := trivializationFrame A.bundle i
  let v := X.val x
  let b' : LinearMap.BilinForm ℝ (Euclidean r) :=
    LinearMap.mk₂ ℝ (fun y z => b (e.symm y) (e.symm z))
      (fun _ _ _ => by simp [map_add, LinearMap.add_apply])
      (fun _ _ _ => by simp [map_smul, LinearMap.smul_apply])
      (fun _ _ _ => by simp [map_add])
      (fun _ _ _ => by simp [map_smul])
  have hpair (q : U) (y z : A.Fiber q.val) :
      g q.val y z = b' ((f.basis q).equivFun y) ((f.basis q).equivFun z) :=
    chart_pairing A b g hg i q y z
  obtain ⟨hs, hd⟩ := bilinear_derivative hU b' (coef f s) (coef f t) p v
    (coef_smooth f s p) (coef_smooth f t p)
  have he : scalarDerivative S (totalize (fun q => b' (coef f s q) (coef f t q))) x v =
      scalarDerivative S (fun q => g q (s.val q) (t.val q)) x v := by
    apply ScalarCalculus.scalarDerivative_congr hs
    filter_upwards [hU.mem_nhds hi] with q hq
    rw [totalize_of_mem _ _ hq, hpair ⟨q, hq⟩]
    rfl
  have hd' : scalarDerivative S (fun q => g q (s.val q) (t.val q)) x v =
      b' (diffColumn f s p v) (coef f t p) + b' (coef f s p) (diffColumn f t p v) :=
    he.symm.trans hd
  rw [hd', hpair p, hpair p]
  change _ = b' (coef f (C.cov X s) p) (coef f t p) +
    b' (coef f s p) (coef f (C.cov X t) p)
  rw [cov_frame_formula, cov_frame_formula, chart_connection_formula A ω ρ C hC,
    chart_connection_formula A ω ρ C hC, map_add, LinearMap.add_apply, map_add]
  have hk := differential_preserves_pairing ρ b
    (fun z y w => by simpa only [hρ z y, hρ z w] using hb z y w)
    (principalOneForm D ω.form _ (differential _ D.totalManifold _
      (associatedChartSection_smooth A i) p
      ((openTangentEquiv U hU (SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.2 p).symm v)))
    (e.symm (coef f s p)) (e.symm (coef f t p))
  have hz : b' (e (chartCoefficient A ω ρ i p v (e.symm (coef f s p)))) (coef f t p) +
      b' (coef f s p) (e (chartCoefficient A ω ρ i p v (e.symm (coef f t p)))) = 0 := by
    simp only [b', LinearMap.mk₂_apply, e.symm_apply_apply]
    exact hk
  linarith

theorem metric_compatible : metricType.{u} := by
  intro n d r a M P G F _ _ _ _ S L H _ _ _ D R e A ω ρ C b g hρ hC hb hg
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  exact compatible_bilinear A ω ρ hρ b C g.form hC hb hg

end Compatibility


section Hermitian

open SmoothManifolds.ConstantRankBundles (trivializationFrame)

private def scalar_part {W : Type*} [AddCommGroup W] [Module ℝ W]
    (l : W →ₗ[ℝ] ℝ) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : V →ₗ[ℝ] V →ₗ[ℝ] W) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun v w => l (b v w))
    (fun _ _ _ => by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ => by simp only [map_smul, LinearMap.smul_apply])
    (fun _ _ _ => by simp only [map_add])
    (fun _ _ _ => by simp only [map_smul])

private theorem cast_linear_apply {X : Type*} {E : X → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    (J : ∀ x, Module.End ℝ (E x)) {x y : X} (h : x = y) (v : E x) :
    J y (h ▸ v) = (h ▸ J x v) := by
  cases h
  rfl

theorem hermitian_compatible : hermitianType.{u} := by
  intro n d k a M P G F _ _ _ _ S L H _ _ _ _ D R e A ω ρ C b J g hρ hC hb hJ hg
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  let data := local_connection_data A ω ρ hρ
  have hdata : data.Realizes C := by
    intro i p w
    change connectionMatrix C (trivializationFrame A.bundle i) p w =
      modelMatrix e (chartCoefficient A ω ρ i p w)
    ext j l
    have h := chart_connection_formula A ω ρ C hC i p w (Pi.single l 1)
    rw [← modelMatrix_action] at h
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun h j
  have hJchart (i : ChartIndex D.toPrincipalBundle) (p : associatedChartDomain A i)
      (z : A.Fiber p.val) :
      ((trivializationFrame A.bundle i).basis p).equivFun (J.mulI p.val z) =
        modelI k (((trivializationFrame A.bundle i).basis p).equivFun z) := by
    let E := A.bundle.fiberCoordinates i p.val p.property
    change (((Pi.basisFun ℝ (Fin (k+k))).map E.symm).equivFun) (J.mulI p.val z) =
      modelI k ((((Pi.basisFun ℝ (Fin (k+k))).map E.symm).equivFun) z)
    rw [Module.Basis.map_equivFun, Pi.basisFun_equivFun]
    change E (J.mulI p.val z) = modelI k (E z)
    have he := J.in_chart i p.val p.property (E z)
    rw [← A.bundle.fiberCoordinates_symm_apply i p.val p.property,
      E.symm_apply_apply] at he
    rw [he, ← A.bundle.fiberCoordinates_symm_apply i p.val p.property, E.apply_symm_apply]
    rfl
  have hmodel (i : ChartIndex D.toPrincipalBundle) (p : associatedChartDomain A i)
      (z : F) : modelI k (e z) = e (Complex.I • z) := by
    let σ := associatedChartSection A i p
    let hπ := associatedChartProjection A i p
    have h := hJchart i p (hπ ▸ representative A σ z)
    rw [cast_linear_apply J.mulI hπ, hJ, chart_frame_coordinates A i p,
      chart_frame_coordinates A i p] at h
    exact h.symm
  have hcomm : ∀ i p w (v : Euclidean (k+k)),
      (data.matrix i p w).mulVec (modelI k v) = modelI k ((data.matrix i p w).mulVec v) := by
    intro i p w v
    let I : Module.End ℝ F :=
      { toFun := fun z => Complex.I • z
        map_add' := smul_add _
        map_smul' := fun x z => smul_comm Complex.I x z }
    have hI (z : G) (v : F) : (ρ.hom z : Module.End ℝ F) (I v) =
        I ((ρ.hom z : Module.End ℝ F) v) := by
      rw [hρ z (I v), hρ z v]
      exact (R.linear z).map_smul Complex.I v
    obtain ⟨ξ, hξ⟩ : ∃ ξ, chartCoefficient A ω ρ i p w = representationDifferential ρ ξ :=
      ⟨_, by rfl⟩
    change (modelMatrix e (chartCoefficient A ω ρ i p w)).mulVec (modelI k v) =
      modelI k ((modelMatrix e (chartCoefficient A ω ρ i p w)).mulVec v)
    rw [modelMatrix_action, modelMatrix_action, hξ]
    conv_lhs =>
      rw [← e.apply_symm_apply v, hmodel i p, e.symm_apply_apply]
    rw [hmodel i p]
    exact congrArg e (differential_commutes ρ I hI ξ (e.symm v))
  refine ⟨Geo0702.ConnectionGluing.complex_compatible data C J hdata hJchart hcomm, ?_⟩
  intro X s t p
  have compat (l : ℂ →ₗ[ℝ] ℝ) := compatible_bilinear A ω ρ hρ (scalar_part l b) C
    (fun x => scalar_part l (g.form x)) hC
    (fun z v w => congrArg l (hb z v w))
    (fun x v w => congrArg l (hg x v w)) X s t p
  refine ⟨?_, ?_⟩
  · have h := compat Complex.reCLM.toLinearMap
    rw [Complex.add_re]
    exact h
  · have h := compat Complex.imCLM.toLinearMap
    rw [Complex.add_im]
    exact h

end Hermitian


section AdaptedFrames

variable {n d r : ℕ} {a : ModelKind} {M P G F : Type u}
  [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G] [Group G]
  {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
  {𝕜 : Type} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {D : SmoothPrincipalBundle S L H P}
  {R : Representation 𝕜 G F} {e : F ≃L[ℝ] Euclidean r}

private theorem exists_representative_equiv (A : SmoothRealization D.toPrincipalBundle R S e)
    (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F)) (hρ : Represents R ρ)
    (p : P) :
    letI := A.addCommGroup
    letI := A.module
    ∃ f : F ≃ₗ[ℝ] A.Fiber (D.proj p), ∀ v, f v = representative A p v := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  obtain ⟨i, hi⟩ := A.bundle.covers (D.proj p)
  let hp := A.chart_domain i ▸ hi
  let g := (i.val.trivialization ⟨p, hp⟩).2
  let f : F ≃ₗ[ℝ] F := (LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.hom g))
  refine ⟨(f.trans e.toLinearEquiv).trans (A.bundle.fiberCoordinates i (D.proj p) hi).symm, ?_⟩
  intro v
  change (A.bundle.fiberCoordinates i (D.proj p) hi).symm
    (e ((ρ.hom g : Module.End ℝ F) v)) = representative A p v
  rw [hρ, A.bundle.fiberCoordinates_symm_apply, representative_coordinates A i p hp]

private def cast_fiber_equiv {X : Type*} {E : X → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {x y : X} (h : x = y) :
    E x ≃ₗ[ℝ] E y := by
  subst y
  exact LinearEquiv.refl ℝ (E x)

private theorem cast_fiber_equiv_apply {X : Type*} {E : X → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {x y : X} (h : x = y) (v : E x) :
    cast_fiber_equiv h v = h ▸ v := by
  subst y
  rfl

/-- Every smooth local principal section supplies the adapted frame used in
the local expression. -/
theorem exists_adapted_frame (A : SmoothRealization D.toPrincipalBundle R S e)
    (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F)) (hρ : Represents R ρ)
    (U : Set M) (hU : IsOpen U) (σ : U → P)
    (hσ : IsSmoothMap (openManifold S U hU) D.totalManifold σ)
    (hπ : ∀ p : U, D.proj (σ p) = p.val) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∃ b : LocalFrame A.bundle U hU,
      ∀ p j, b.section_ j p =
        (hπ p ▸ representative A (σ p) (e.symm ((Pi.basisFun ℝ (Fin r)) j))) := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  let f (p : U) := (exists_representative_equiv A ρ hρ (σ p)).choose
  let b (p : U) := (modelBasis e).map ((f p).trans (cast_fiber_equiv (hπ p)))
  have hb (p : U) (j : Fin r) : b p j =
      (hπ p ▸ representative A (σ p) (e.symm ((Pi.basisFun ℝ (Fin r)) j))) := by
    change cast_fiber_equiv (hπ p) (f p (e.symm ((Pi.basisFun ℝ (Fin r)) j))) = _
    rw [cast_fiber_equiv_apply, (exists_representative_equiv A ρ hρ (σ p)).choose_spec]
  refine ⟨⟨fun j p => b p j, b, fun _ _ => rfl, ?_⟩, hb⟩
  intro j
  have hπσ := SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
    D.totalManifold.smoothStructure.property.1.1 _ _ hσ D.smooth_proj
  have h := smooth_representative_along A ρ hρ σ hσ hπσ
    (e.symm ((Pi.basisFun ℝ (Fin r)) j))
  have he : (fun p : U => (⟨p.val, b p j⟩ : Bundle.TotalSpace (Euclidean r) A.Fiber)) =
      fun p : U => ⟨D.proj (σ p), representative A (σ p) (e.symm ((Pi.basisFun ℝ (Fin r)) j))⟩ := by
    funext p
    rw [hb, totalSpace_cast (hπ p)]
  rw [he]
  intro p
  obtain ⟨hc, hd⟩ := h p
  refine ⟨hc, fun c hm z hz hcp hzp => hd c ?_ z hz hcp hzp⟩
  have hh := (SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.1
  change (openManifold S U hU).smoothStructure.val = _ at hh
  rw [hh]
  exact SmoothManifolds.subset_maximalExtension
    (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 _ hU) hm

end AdaptedFrames


section SmoothRepresentationBridge

open private smooth_pair_const from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.AssociatedBundle

variable {d r : ℕ} {G F : Type u} [TopologicalSpace G] [Group G]
  {L : SmoothManifold d .euclidean G} {𝕜 : Type} [RCLike 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Joint smoothness of the representation in the associated-bundle
interface implies smoothness of its real endomorphism coordinates. -/
theorem algebraRepresentation_of_smoothAction (R : Representation 𝕜 G F)
    (lin : G →* (F ≃ₗ[ℝ] F)) (hlin : ∀ g v, lin g v = R.linear g v)
    (e : F ≃L[ℝ] Euclidean r) (T : SmoothManifold r .euclidean (Euclidean r))
    (hT : StandardModel T) (hR : SmoothAction L T e R) :
    ∃ ρ : SmoothAlgebraRepresentation L (Module.End ℝ F), Represents R ρ := by
  let h := (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ F).symm.toMonoidHom.comp lin
  have hr (g : G) (v : F) : (h g : Module.End ℝ F) v = R.linear g v := hlin g v
  refine ⟨⟨h, ?_⟩, hr⟩
  intro l
  obtain ⟨_, Z, hZ, hsm⟩ := hR
  have hcol (j : Fin r) :
      IsSmoothMap L T (fun g => e (R.linear g (e.symm ((Pi.basisFun ℝ (Fin r)) j)))) := by
    have hi := SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) _ L.smoothStructure.property.1
    have hpair := smooth_pair_const hZ hi hT ((Pi.basisFun ℝ (Fin r)) j)
    exact SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
      Z.smoothStructure.property.1.1 _ _ hpair hsm
  have hv (j : Fin r) :
      VectorSmooth L.smoothStructure.val (fun g => e (R.linear g (e.symm ((Pi.basisFun ℝ (Fin r)) j)))) := by
    intro g
    have hc := hcol j g
    refine ⟨hc.1, fun c hc' hp => ?_⟩
    exact hc.2 c hc' (fiberChart r) hT hp (Set.mem_univ _)
  let coord (i j : Fin r) : GlobalSmooth L :=
    ⟨fun g => e (R.linear g (e.symm ((Pi.basisFun ℝ (Fin r)) j))) i,
      (SmoothManifolds.mem_globalSmoothAlgebra_iff L _).mpr (fun g =>
        (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
          ((hv j g).postcomp ((ContinuousLinearMap.proj i : Euclidean r →L[ℝ] ℝ).contDiff)))⟩
  let q := l.comp (modelMatrix e).symm.toLinearMap
  let s : GlobalSmooth L := ∑ i : Fin r, ∑ j : Fin r, q (Matrix.single i j 1) • coord i j
  have he : s.val = fun g => l (h g : Module.End ℝ F) := by
    funext g
    let K := (modelMatrix e) (h g : Module.End ℝ F)
    have hK := congrArg q (Matrix.matrix_eq_sum_single K)
    have hentry (i j : Fin r) : K i j = (coord i j).val g := by
      change modelMatrix e (h g : Module.End ℝ F) i j = _
      rw [modelMatrix_entry, hr]
    change globalEvaluation L g s = _
    have hq : q K = l (h g : Module.End ℝ F) :=
      congrArg l ((modelMatrix e).symm_apply_apply (h g : Module.End ℝ F))
    rw [hq] at hK
    rw [hK]
    simp only [s, map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hh : Matrix.single i j (K i j) = K i j • Matrix.single i j (1 : ℝ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hh, map_smul, smul_eq_mul, hentry, mul_comm]
    rfl
  rw [← he]
  exact s.property

end SmoothRepresentationBridge

end Geo0702.Holonomy.Induced
