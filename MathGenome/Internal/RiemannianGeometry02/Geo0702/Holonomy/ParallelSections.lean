import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FixedVectors
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.InvariantSubbundles
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Induced
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.HorizontalPaths
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.ParallelSections
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Geo0702.Holonomy.ParallelSections

open Set Filter Bundle
open scoped Topology
open SmoothManifolds (differential)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.BundleData SmoothManifolds.BundleMetricData SmoothManifolds.LieBracketData
  SmoothManifolds.FrameData SmoothManifolds.PathIntegration SmoothManifolds.SectionExtensionData
  SmoothManifolds.TangentData
open P202.ConnectionData P202.CurveConnectionData P202.CurveData P202.ParallelData
open Geo0702.BundleData Geo0702.FrameData
open Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal Specs.Geo0702.Core.AssociatedBundle
open Specs.Geo0702.Core.OrthogonalGroup (O Mat dim CayleyGroupAtlas)
open Specs.Geo0702.Core.TransportData (basedTransportValue fiberCastValue transportAtValue)
open Specs.Geo0702.Holonomy.Horizontal Specs.Geo0702.Holonomy.HorizontalPaths
  Specs.Geo0702.Holonomy.PrincipalDifferential
  Specs.Geo0702.Holonomy.Induced Specs.Geo0702.Holonomy.FixedVectors
  Specs.Geo0702.Holonomy.LoopSets Specs.Geo0702.Holonomy.ParallelSections
open P202.Geometry.PullbackConnections (pullFrame pullback_isPullback frame_rule_of_isPullback)
open P202.Geometry.CurveCovariantDerivative (coefficientsAlong_of_mem scalar_chain)
open private intrinsicId from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PrincipalDifferential
open private exists_representative_equiv from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Induced
open private curveOnSubdivision projectedPath_eq subdivision_piece_subset
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.HorizontalPaths

universe u v w

theorem invariantSubbundle_extension :
    Specs.Geo0702.Holonomy.InvariantSubbundles.InvariantSubbundleExtension.{u,v,w} :=
  InvariantSubbundles.invariantSubbundle_extension

section

variable {n d k : ℕ} {M P G V : Type u}
  [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G] [Group G]
  {S : SmoothManifold n .euclidean M}
  {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
  {Q : SmoothPrincipalBundle S L H P}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {R : Representation ℝ G V} {e : V ≃L[ℝ] Euclidean k}
  (A : SmoothRealization Q.toPrincipalBundle R S e)

private theorem descendedMetric
    (ρ : SmoothAlgebraRepresentation L (Module.End ℝ V)) (hρ : Represents R ρ)
    (b : LinearMap.BilinForm ℝ V) (hsymm : ∀ v w, b v w = b w v)
    (hpos : ∀ v ≠ 0, 0 < b v v) (hb : ∀ h v w, b (R.linear h v) (R.linear h w) = b v w) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∃ g : SmoothFiberMetric A.bundle, ∀ q v w,
      g.form (Q.proj q) (representative A q v) (representative A q w) = b v w := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  have bc : Continuous (fun z : V × V => b z.1 z.2) := by
    let bc := LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp b)
    exact bc.continuous₂
  obtain ⟨β, hβ, hs⟩ := Geo0702.AssociatedBundle.smoothBilinearPairing
    Q.toPrincipalBundle R A b bc hb
  have hrep (q : P) (v w : V) :
      β (Q.proj q) (representative A q v) (representative A q w) = b v w := by
    obtain ⟨i, hi⟩ := A.bundle.covers (Q.proj q)
    let hq := A.chart_domain i ▸ hi
    rw [Induced.representative_coordinates A i q hq, Induced.representative_coordinates A i q hq,
      hβ i ⟨Q.proj q, hq⟩, hb]
  have hsurj : Function.Surjective Q.proj := by
    intro p
    obtain ⟨i, _, hi⟩ := Q.covers p
    exact ⟨i.section ⟨p, hi⟩, i.section_proj ⟨p, hi⟩⟩
  refine ⟨⟨β, ?_, ?_, ?_⟩, hrep⟩
  · intro p x y
    obtain ⟨q, rfl⟩ := hsurj p
    obtain ⟨f, hf⟩ := exists_representative_equiv A ρ hρ q
    obtain ⟨v, rfl⟩ := f.surjective x
    obtain ⟨w, rfl⟩ := f.surjective y
    rw [hf, hf, hrep, hrep, hsymm]
  · intro p x hx
    obtain ⟨q, rfl⟩ := hsurj p
    obtain ⟨f, hf⟩ := exists_representative_equiv A ρ hρ q
    obtain ⟨v, rfl⟩ := f.surjective x
    rw [hf, hrep]
    exact hpos v (fun hv => hx (hv ▸ map_zero f))
  · intro i j l
    exact hs i (Pi.single j 1) (Pi.single l 1)

/-- The constant representative section of the pullback has zero derivative
in a horizontal direction. -/
private theorem representative_pullback
    (ω : PrincipalConnection Q) (ρ : SmoothAlgebraRepresentation L (Module.End ℝ V)) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∀ (D : Connection A.bundle), MovingFrameExpression A ω ρ D →
      ∀ v : V,
        let T := Q.totalManifold
        let Z := P202.PullbackData.bundle A.bundle T Q.proj Q.smooth_proj
        letI := Z.space.topology
        let D' := P202.Geometry.PullbackConnections.pullback A.bundle Q.proj Q.smooth_proj Z D
        ∃ s : Section Z.space.bundle, (∀ q, s.val q = representative A q v) ∧
          ∀ q (w : TangentSpace T q), w ∈ horizontalSpace Q ω q →
            pointDerivative D' s.val q w = 0 := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  intro D hD v
  let T := Q.totalManifold
  let Z := P202.PullbackData.bundle A.bundle T Q.proj Q.smooth_proj
  letI := Z.space.topology
  let D' := P202.Geometry.PullbackConnections.pullback A.bundle Q.proj Q.smooth_proj Z D
  have hi : IsSmoothMap T T (id : P → P) := by
    intro p
    exact SmoothManifolds.manifoldContDiff_id _ _ T.smoothStructure.property.1 p
  have hproj : IsSmoothMap T S (Q.proj ∘ id) := Q.smooth_proj
  have hpb : P202.PullbackData.IsPullback A.bundle D (Q.proj ∘ id) hproj Z D' :=
    pullback_isPullback A.bundle Q.proj Q.smooth_proj Z D
  obtain ⟨hs, hd⟩ := hD id hi hproj Z D' hpb v
  refine ⟨⟨_, hs⟩, fun q => rfl, ?_⟩
  intro q w hw
  change pointDerivative D' (fun y => representative A y v) q w = 0
  rw [show (pointDerivative D' (fun y => representative A y v) q) w =
    representative A q (Specs.Geo0702.Holonomy.Induced.coefficient ω ρ id hi q w v) from hd q w]
  have hz := LinearMap.mem_ker.mp hw
  unfold Specs.Geo0702.Holonomy.Induced.coefficient
  rw [intrinsicId q w hi]
  simp only [id_eq, hz, map_zero, LinearMap.zero_apply, Induced.representative_zero]

/-- Transfer the pullback derivative to the derivative along the base curve
using the same local frame coefficients and the within-set scalar chain rule. -/
private theorem representative_curve_derivative
    (ω : PrincipalConnection Q) (ρ : SmoothAlgebraRepresentation L (Module.End ℝ V)) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∀ (D : Connection A.bundle), MovingFrameExpression A ω ρ D →
    ∀ (v : V) (c : ℝ → P) (J : Set ℝ) (t : ℝ), t ∈ J →
    ∀ (w : TangentSpace Q.totalManifold (c t)),
      HasVelocityWithinAt Q.totalManifold c J t w → w ∈ horizontalSpace Q ω (c t) →
      HasVelocityWithinAt S (Q.proj ∘ c) J t
        (differential Q.totalManifold S Q.proj Q.smooth_proj (c t) w) →
      HasCovariantDerivativeWithinAt D (Q.proj ∘ c)
        (fun s => representative A (c s) v) J t 0 := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  intro D hD v c J t ht w hw hhor hvel
  let Z := P202.PullbackData.bundle A.bundle Q.totalManifold Q.proj Q.smooth_proj
  letI := Z.space.topology
  let D' := P202.Geometry.PullbackConnections.pullback A.bundle Q.proj Q.smooth_proj Z D
  obtain ⟨s, hs, hzero⟩ := representative_pullback A ω ρ D hD v
  obtain ⟨U, hU, hp, ⟨b⟩⟩ :=
    SmoothManifolds.ConstantRankBundles.exists_localFrame A.bundle (Q.proj (c t))
  let b' := pullFrame A.bundle Q.proj Q.smooth_proj Z hU b
  let hU' := hU.preimage Q.continuous_proj
  let s' := restrictGlobalSection s (Q.proj ⁻¹' U) hU'
  let coeff (i : Fin k) := totalize (fun q : Q.proj ⁻¹' U =>
    SmoothManifolds.FrameData.coefficients b' s'.val q i)
  let dv : Euclidean k := fun i => scalarDerivative Q.totalManifold (coeff i) (c t) w
  have hder : HasDerivWithinAt
      (coefficientsAlong b (Q.proj ∘ c) (fun t => representative A (c t) v)) dv J t := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    have hsm : VectorSmoothAt Q.totalManifold.smoothStructure.val (coeff i) (c t) :=
      VectorSmoothAt.totalize hU'
        ((SmoothManifolds.Frames.smooth_section_iff_coefficients Z.space.bundle
          (Q.proj ⁻¹' U) hU' b' s'.val).mp s'.property i ⟨c t, hp⟩)
    apply (scalar_chain hw (coeff i) hsm).congr_of_eventuallyEq_of_mem _ ht
    filter_upwards [hw.1.eventually (hU'.mem_nhds hp)] with y hy
    rw [Function.comp_apply, coefficientsAlong_of_mem b _ _ y hy]
    change _ = totalize _ (c y)
    rw [totalize_of_mem _ (c y) hy]
    change (b.basis ⟨Q.proj (c y), hy⟩).equivFun _ i =
      (b.basis ⟨Q.proj (c y), hy⟩).equivFun (s.val (c y)) i
    rw [hs]
  let vel := differential Q.totalManifold S Q.proj Q.smooth_proj (c t) w
  refine ⟨vel, hvel, U, hU, b, hp, dv, hder, ?_⟩
  have hmatrix : connectionMatrix D' b' ⟨c t, hp⟩ w =
      connectionMatrix D b ⟨Q.proj (c t), hp⟩ vel := by
    ext i j
    exact frame_rule_of_isPullback A.bundle Q.proj Q.smooth_proj Z D D'
      (pullback_isPullback A.bundle Q.proj Q.smooth_proj Z D) U hU hU' b b'
      (fun _ _ => rfl) ⟨c t, hp⟩ w i j
  have hz := hzero (c t) w hhor
  let f := SmoothManifolds.SectionExtension.totalSection (E := fun q => A.Fiber (Q.proj q)) s'.val
  have hfg : ∀ᶠ y in 𝓝 (c t), s.val y = f y := by
    filter_upwards [hU'.mem_nhds hp] with y hy
    symm
    exact SmoothManifolds.SectionExtension.totalSection_of_mem
      (E := fun q => A.Fiber (Q.proj q)) s'.val y hy
  have hpd := P202.Geometry.ConnectionForms.pointDerivative_congr Z.space.bundle D'
    s.val f (c t) ⟨s, Eventually.of_forall (fun _ => rfl)⟩ hfg
  have hz' : pointDerivative D' f (c t) w = 0 := by
    exact (LinearMap.congr_fun hpd w).symm.trans hz
  apply (b.basis ⟨Q.proj (c t), hp⟩).equivFun.injective
  simp only [map_zero, frameDerivative, Function.comp_apply, LinearEquiv.apply_symm_apply]
  ext i
  have hf := P202.Geometry.ConnectionForms.local_frame_formula Z.space.bundle D'
    b' s' ⟨c t, hp⟩ w i
  change (b'.basis ⟨c t, hp⟩).equivFun (pointDerivative D' f (c t) w) i = _ at hf
  rw [hz', map_zero] at hf
  rw [← hmatrix, coefficientsAlong_of_mem b _ _ t hp]
  simp only [dv, Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [← hs (c t)]
  exact hf

end

section FramePaths

open P202.Geometry.ParallelTransport
open Specs.Geo0702.Core.TransportData (representative_apply)

variable {n r k : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B}
  {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))} {H : LieGroupStructure L}
  (Q : FramePrincipal (fun h : ULift.{u} (O r) => (h.down : Mat r)) g (fun _ => True) L H)
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {R : Representation ℝ (ULift.{u} (O r)) V} {e : V ≃L[ℝ] Euclidean k}
  (A : letI := Q.topology; SmoothRealization Q.bundle.toPrincipalBundle R S e)

local notation "P" => {q : FrameTotal g // True}

private theorem cast_comp {N : Type*} {F : N → Type*} {x y z : N}
    (h : x = y) (j : y = z) (v : F x) :
    fiberCastValue j (fiberCastValue h v) = fiberCastValue (h.trans j) v := by
  cases h
  cases j
  rfl

private theorem cast_back {N : Type*} {F : N → Type*} {x y : N} (h : x = y) (v : F x) :
    fiberCastValue h.symm (fiberCastValue h v) = v := by
  cases h
  rfl

private theorem cast_atFrame {p p' : M} (h : p = p') (q q' : P) (he : q = q')
    (hq : q.val.1 = p) (hq' : q'.val.1 = p') (v : V) :
    fiberCastValue h (atFrame Q A q hq v) = atFrame Q A q' hq' v := by
  subst q'
  subst p'
  rfl

private theorem representatives_along_horizontal {C : Connection B}
    (ω : FrameConnection Q C) (ρ : letI := Q.topology;
      SmoothAlgebraRepresentation L (Module.End ℝ V)) :
    letI := Q.topology
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∀ (D : Connection A.bundle), MovingFrameExpression A ω.connection ρ D →
    ∀ {a b : ℝ} (γ : PiecewiseSmoothPath S a b) (d : Subdivision a b)
      (_hd : ∀ i < d.count, SmoothOnInterval S (IccExtend γ.ordered γ.toFun)
        (d.point i) (d.point (i + 1)))
      (c : Icc a b → P) (hc : ∀ t, (c t).val.1 = γ t),
      HorizontalOn Q ω γ.ordered d c →
      ∀ (s t : Icc a b) (v : V),
        transportAtValue D γ s t (atFrame Q A (c s) (hc s) v) =
          atFrame Q A (c t) (hc t) v := by
  letI := Q.topology
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  intro D hD a b γ d hd c hc hhor s t v
  let f := IccExtend γ.ordered c
  let ζ := Q.bundle.proj ∘ f
  let z := fun y => representative A (f y) v
  have hbase := projectedPath_eq Q γ c hc
  let β := curveOnSubdivision γ d hd ζ hbase
  let Z := P202.PullbackData.bundle A.bundle Q.bundle.totalManifold Q.bundle.proj Q.bundle.smooth_proj
  obtain ⟨σ, hσ, _⟩ := representative_pullback A ω.connection ρ D hD v
  have hcσ : Continuous (fun q => (⟨Q.bundle.proj q, representative A q v⟩ :
      TotalSpace (Euclidean k) A.Fiber)) := by
    letI := Z.space.topology
    have hσc : Continuous (fun q => (⟨q, σ.val q⟩ :
        TotalSpace (Euclidean k) (fun q => A.Fiber (Q.bundle.proj q)))) :=
      continuous_iff_continuousAt.mpr (fun q => (σ.property q).1)
    have hZ := continuous_iff_continuousAt.mpr (fun p => (Z.canonical_smooth p).1)
    exact (hZ.comp hσc).congr (fun q =>
      congrArg (fun x => (⟨Q.bundle.proj q, x⟩ : TotalSpace (Euclidean k) A.Fiber)) (hσ q))
  have hcont : ContinuousOn (fun y => (⟨β y, z y⟩ :
      TotalSpace (Euclidean k) A.Fiber)) (Icc a b) :=
    (hcσ.comp (hhor.1.comp continuous_projIcc)).continuousOn
  have hder (i : Fin d.count) :
      ∀ y ∈ Icc (β.node i.castSucc) (β.node i.succ),
        HasCovariantDerivativeWithinAt D β z
          (Icc (β.node i.castSucc) (β.node i.succ)) y 0 := by
    intro y hy
    obtain ⟨w, hw, hhorizontal⟩ := (hhor.2 i.val i.isLt).2 y hy
    exact representative_curve_derivative A ω.connection ρ D hD v f _ y hy w hw hhorizontal
      (FrameConnectionForm.withinVelocity_comp Q.bundle.smooth_proj hy hw)
  have hpar : ParallelField D β z :=
    ⟨hcont, fun i => c1FieldOn_of_parallel_equation D (Subdivision.start_lt_end d i.isLt)
      (β.regular i) (β.continuousOn.mono (subdivision_piece_subset d i))
      (hcont.mono (subdivision_piece_subset d i)) (hder i), fun i _ => hder i⟩
  have hz : transport D β s t (z s) = z t :=
    (parallel_ext D β hpar (Geo0701.C0104.selectedField_parallel D β s (z s)).1 s
      (selectedField_initial D β s (z s)).symm t t.property).symm
  have htrans := transport_subdivision_independent D β
    (Specs.Geo0702.Core.TransportData.representative γ) hbase s t (z s)
  change transport D (Specs.Geo0702.Core.TransportData.representative γ) s t
    (fiberCastValue (hbase s.property) (z s)) =
      fiberCastValue (hbase t.property) (transport D β s t (z s)) at htrans
  have hre (y : Icc a b) :
      atFrame Q A (c y) (hc y) v =
        fiberCastValue (representative_apply γ y)
          (fiberCastValue (hbase y.property) (z y)) := by
    have hcast (q q' : P) (eq : q = q') (hq : Q.bundle.proj q = γ y)
        (hq' : (q').val.1 = γ y) :
        atFrame Q A q' hq' v = fiberCastValue hq (representative A q v) := by
      subst q'
      rfl
    exact (hcast (f y) (c y) (IccExtend_val γ.ordered c y) _ _).trans
      (cast_comp (hbase y.property) (representative_apply γ y) (z y)).symm
  change fiberCastValue (representative_apply γ t)
    (transport D (Specs.Geo0702.Core.TransportData.representative γ) s t
      (fiberCastValue (representative_apply γ s).symm (atFrame Q A (c s) (hc s) v))) = _
  rw [hre s, cast_back, htrans, hz, hre t]

private theorem frame_eq_of_columns {q₁ q₂ : P} {p : M}
    (h₁ : q₁.val.1 = p) (h₂ : q₂.val.1 = p)
    (h : ∀ x : Euclidean r, fiberCastValue h₁ (q₁.val.2.val x) =
      fiberCastValue h₂ (q₂.val.2.val x)) : q₁ = q₂ := by
  obtain ⟨⟨p₁, f₁⟩, _⟩ := q₁
  obtain ⟨⟨p₂, f₂⟩, _⟩ := q₂
  change p₁ = p at h₁
  change p₂ = p at h₂
  subst p₁
  subst p₂
  have hf : f₁ = f₂ := Subtype.ext (LinearEquiv.ext h)
  subst f₂
  rfl

private theorem frameImage_columns {p : M} (a : fiberOrthogonalGroupValue (g.form p))
    (q : P) (hq : q.val.1 = p) (x : Euclidean r) :
    (frameImage a q hq).val.2.val x = a.val (fiberCastValue hq (q.val.2.val x)) := by
  subst p
  rfl

private theorem basedLoop_representative {C : Connection B}
    (atlas : CayleyGroupAtlas r (Matrix.orthogonalGroup (Fin r) ℝ))
    (hdn : IsSmoothMap L atlas.manifold ULift.down)
    (hup : IsSmoothMap atlas.manifold L ULift.up)
    (hC : IsMetricCompatible C g.form) (ω : FrameConnection Q C)
    (ρ : SmoothAlgebraRepresentation L (Module.End ℝ V)) :
    letI := Q.topology
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∀ (D : Connection A.bundle), MovingFrameExpression A ω.connection ρ D →
    ∀ {p : M} {l h : ℝ} (γ : BasedLoop S l h p)
      (a : fiberOrthogonalGroupValue (g.form p))
      (_ : ∀ x, a.val x = basedTransportValue C γ x)
      (q : P) (hq : q.val.1 = p) (v : V),
      basedTransportValue D γ (atFrame Q A q hq v) =
        atFrame Q A (frameImage a q hq) rfl v := by
  letI := Q.topology
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  intro D hD p l h γ a ha q hq v
  let s : Icc l h := ⟨l, le_rfl, γ.val.ordered⟩
  let t : Icc l h := ⟨h, γ.val.ordered, le_rfl⟩
  have hbeg : γ.val s = p := γ.property.1
  have hend : γ.val t = p := γ.property.2
  let initial : MetricFrame (r := r) (g.form (γ.val s)) := (hq.trans hbeg.symm) ▸ q.val.2
  have castFrame {x y : M} (hxy : x = y) (f : MetricFrame (r := r) (g.form x))
      (z : Euclidean r) : (hxy ▸ f : MetricFrame (r := r) (g.form y)).val z =
        fiberCastValue hxy (f.val z) := by
    cases hxy
    rfl
  have hinit (x : Euclidean r) : initial.val x =
      fiberCastValue γ.property.1.symm (fiberCastValue hq (q.val.2.val x)) := by
    rw [cast_comp]
    exact castFrame (hq.trans hbeg.symm) q.val.2 x
  obtain ⟨d, hd⟩ := γ.val.piecewiseSmooth.2.2
  obtain ⟨c, hhor, hc, hcval, _⟩ :=
    HorizontalPaths.horizontalPathLift g C atlas Q ω hdn hup hC γ.val d hd s initial
  have hs : c s = q := by
    apply frame_eq_of_columns (hc s) (hq.trans hbeg.symm)
    intro x
    change evalOver γ.val c hc s x = _
    calc
      _ = transportAtValue C γ.val s s (initial.val x) := hcval s x
      _ = initial.val x := Geo0702.parallelTransportAt_self C γ.val s (initial.val x)
      _ = _ := (hinit x).trans (cast_comp hq hbeg.symm (q.val.2.val x))
  have ht : c t = frameImage a q hq := by
    apply frame_eq_of_columns ((hc t).trans hend) rfl
    intro x
    rw [← cast_comp (hc t) hend, frameImage_columns, ha]
    change fiberCastValue hend (evalOver γ.val c hc t x) = _
    rw [hcval, hinit]
    rfl
  have hf := representatives_along_horizontal Q A ω ρ D hD γ.val d hd c hc hhor s t v
  have hstart := cast_atFrame Q A hbeg.symm q (c s) hs.symm hq (hc s) v
  calc
    _ = fiberCastValue hend
        (transportAtValue D γ.val s t (fiberCastValue hbeg.symm (atFrame Q A q hq v))) := rfl
    _ = fiberCastValue hend (atFrame Q A (c t) (hc t) v) :=
      congrArg (fiberCastValue hend)
        ((congrArg (transportAtValue D γ.val s t) hstart).trans hf)
    _ = _ := cast_atFrame Q A hend (c t) (frameImage a q hq) ht (hc t) rfl v

end FramePaths

open private loop_mem_holonomy from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FixedVectors

theorem holonomy_principle : HolonomyPrinciple.{u,v} := by
  intro n r k M _ S ι E _ _ _ B g L H Q V _ _ _ R e
  letI := Q.topology
  intro A
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  intro inst C hC atlas hdn hup ω ρ hρ D hlocal hD b hsymm hpos hb p
  letI := inst
  obtain ⟨gA, hpair⟩ := descendedMetric A ρ hρ b hsymm hpos hb
  have hcompat : IsMetricCompatible D gA.form :=
    Induced.metric_compatible A ω.connection ρ D b gA hρ hlocal hb hpair
  have hloop {l h : ℝ} (γ : BasedLoop S l h p) :=
    basedLoop_representative Q A atlas hdn hup hC ω ρ D hD γ
  refine ⟨gA, hcompat, hpair, fun γ a ha q hq v => hloop γ a ha q hq v, ?_, ?_⟩
  · intro x
    constructor
    · intro hx a ha q hq v hv
      obtain ⟨l, h, γ, hγ⟩ := ha
      obtain ⟨a', ha', hγ'⟩ := loop_mem_holonomy D gA hcompat γ
      calc
        _ = basedTransportValue D γ (atFrame Q A q hq v) := (hloop γ a hγ q hq v).symm
        _ = basedTransportValue D γ x := congrArg (basedTransportValue D γ) hv
        _ = a'.val x := (hγ' x).symm
        _ = x := hx a' ha'
    · intro hx a ha
      obtain ⟨l, h, γ, hγ⟩ := ha
      obtain ⟨a', ha', hγ'⟩ := loop_mem_holonomy C g hC γ
      obtain ⟨i, hi, hp⟩ := Q.bundle.covers p
      let q := i.section ⟨p, hp⟩
      have hq : Q.bundle.proj q = p := i.section_proj ⟨p, hp⟩
      let hpq := (Q.projection q).symm.trans hq
      obtain ⟨f, hf⟩ := exists_representative_equiv A ρ hρ q
      obtain ⟨v, hv⟩ := f.surjective (fiberCastValue hq.symm x)
      have hv' : atFrame Q A q hpq v = x := by
        unfold atFrame
        rw [← hf, hv, cast_comp]
        rfl
      rw [hγ, ← hv', hloop γ a' hγ' q hpq v]
      exact (hx a' ha' q hpq v hv').trans hv'.symm
  · exact FixedVectors.evaluation_iso D gA hcompat p

end Geo0702.Holonomy.ParallelSections
