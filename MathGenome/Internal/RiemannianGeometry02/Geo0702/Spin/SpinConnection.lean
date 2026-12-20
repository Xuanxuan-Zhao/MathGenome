import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinConnection
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Spinors
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Infinitesimal
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.LiftConnection
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Induced
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace Geo0702.Spin.SpinConnection

open Set Filter
open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.FrameData
  _root_.SmoothManifolds.SectionExtensionData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData
open Geo0702.BundleData Geo0702.FrameData Geo0702.CliffordSpec Geo0702.SpinStructureData
open Geo0702.Spin.SpinorBundleSpec Geo0702.Spin.UnitaryActionSpec
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.AssociatedBundle
open Specs.Geo0702.Holonomy.Induced Specs.Geo0702.Holonomy.PrincipalDifferential
open Specs.Geo0702.Spin.LiftConnection Specs.Geo0702.Spin.SpinConnection
open Specs.Geo0702.Holonomy.Horizontal
open Geo0702.SpinCoverSpec
open scoped InnerProductSpace ContDiff Matrix Matrix.Norms.Elementwise Topology

open private liftedOperatorSmooth liftedRepresentation liftedActionSmooth modelPairing
    vectorCoords markedFrame_heq markedFrame_isometry smoothComp smooth_frameEval
  smooth_on_openAtlas basisFromFrame realAction smooth_chartSection
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Spinors
open Geo0702.Holonomy.Induced (toQuotient_representative)
open private openTangentEquiv openTangentEquiv_differential from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Induced

open private atlasCompatible from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinStructure
open private ulift_chart_mem transportLinearMap transportTangent_eval germ_transport_val
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.LiftConnection
open private scalarGerm_value from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameConnectionForm
open private actionChart_derivative from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Infinitesimal
open private algebraDifferential_eval from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PrincipalDifferential
open private d d_mul d_sum d_const const_smooth mul_smooth from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.ConnectionGluing
open private chartCover from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.AssociatedBundle
open private smooth_to_open from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

universe u v

/-- Evaluate a scalar derivation by differentiating a chart representative. -/
private theorem scalarDerivative_in_chart {d : ℕ} {X : Type u} [TopologicalSpace X]
    {L : SmoothManifold d .euclidean X} {p : X}
    {c : ModelChart d .euclidean X} (hc : c ∈ L.smoothStructure.val) (hp : p ∈ c.source)
    (ξ : TangentSpace L p) :
    ∃ x : Euclidean d,
      ∀ (g : SmoothGerm L p) (f : Euclidean d → ℝ),
      GermChartExtension L p c g f →
      ξ.val g = fderiv ℝ f (c p).val x := by
  obtain ⟨coord, _, E, _, hE, _, hf⟩ :=
    _root_.SmoothManifolds.coordinate_tangent_model L p c hc hp
  refine ⟨E ξ, ?_⟩
  intro g f h
  have hx : E ξ = ∑ i : Fin d, (ξ.val (coord i)) • Pi.single i (1 : ℝ) := by
    ext j
    simp [hE, Pi.single_apply]
  rw [hf ξ g f h, hx, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- A smooth local section of the spin principal bundle supplies a tangent frame. -/
private theorem exists_marked_frame {n : ℕ} {M Q : Type u}
    [TopologicalSpace M] [TopologicalSpace Q]
    {S : SmoothManifold n .euclidean M} {C : SpinCover n} {D : SmoothSpinCover.{u} C}
    {g : RiemannianMetric S} {o : BundleOrientation (tangentRealization S).space.bundle}
    (F : OrientedFrames D g o) (P : SpinStructure F Q) (U : Set M) (hU : IsOpen U) :
    letI := F.frames.topology
    ∀ (σ : U → Q)
      (hσ : IsSmoothMap (openManifold S U hU) P.val.bundle.totalManifold σ)
      (hπ : ∀ x : U, P.val.bundle.proj (σ x) = x.val),
    ∃ b : LocalFrame (tangentBundle S) U hU,
      ∀ (x : U) (j : Fin n), b.basis x j = markedFrame F P (σ x) (hπ x) (axis n j) := by
  letI := F.frames.topology
  intro σ hσ hπ
  let fr (x : U) := (vectorCoords n).symm.trans (markedFrame F P (σ x) (hπ x))
  let data (x : U) := basisFromFrame (n := n) (E := TangentSpace S x.val) (fr x)
  let b (x : U) := (data x).val
  have hb (x : U) (j : Fin n) :
      b x j = markedFrame F P (σ x) (hπ x) (axis n j) := by
    rw [(data x).property.2 j]
    rfl
  refine ⟨⟨fun j x => b x j, b, fun _ _ => rfl, ?_⟩, hb⟩
  intro j
  let z : Euclidean n := Pi.single j 1
  have hs := smoothComp hσ (smoothComp P.val.smooth_mark (smooth_frameEval F z))
  have heq : (fun x : U => (⟨x.val, b x j⟩ : Bundle.TotalSpace (Euclidean n) (TangentSpace S))) =
      (fun x => (⟨(P.val.mark (σ x)).val.1, (P.val.mark (σ x)).val.2.val z⟩ :
        Bundle.TotalSpace (Euclidean n) (TangentSpace S))) := by
    funext x
    apply Bundle.TotalSpace.ext
    · exact ((F.frames.projection _).symm.trans ((P.val.over_base _).trans (hπ x))).symm
    · rw [hb]
      exact markedFrame_heq F P (σ x) (hπ x) (axis n j)
  exact heq.symm ▸ smooth_on_openAtlas hU hs

/-- The two coefficient derivatives and the spin bivector give the
Leibniz expression for the tangent and spinor connections. -/
private theorem cliffordLeibnizInFrame {n m : ℕ} (hn : 2 ≤ n)
    (hdim : n = 2 * m ∨ n = 2 * m + 1)
    (K : SpinCoverSpec.MatrixGroup.Mat n) (hK : Kᵀ = -K)
    (v dv : V n) (ψ dψ : SpinModuleSpec.Spinors m) :
    let c := InfinitesimalSpec.cOp n m
    let B := InfinitesimalSpec.bivector n m K
    c dv ψ + c v dψ + B (c v ψ) =
      c (dv + InfinitesimalSpec.matrixEnd n K v) ψ + c v (dψ + B ψ) := by
  dsimp only
  have h := congrArg (fun a : Operator m => a ψ)
    (Geo0702.Spin.Infinitesimal.cliffordCompatibility hn hdim K hK v)
  change InfinitesimalSpec.bivector n m K (InfinitesimalSpec.cOp n m v ψ) -
    InfinitesimalSpec.cOp n m v (InfinitesimalSpec.bivector n m K ψ) = _ at h
  have ha (v₁ v₂ : V n) :
      InfinitesimalSpec.cOp n m (v₁ + v₂) ψ =
        InfinitesimalSpec.cOp n m v₁ ψ + InfinitesimalSpec.cOp n m v₂ ψ := by
    change SpinModuleSpec.action n m (v₁ + v₂) ψ = _
    rw [map_add, LinearMap.add_apply]
    rfl
  rw [ha, map_add, ← h]
  abel

/-- Scalar coordinates of a constant bilinear map satisfy the ordinary
product rule in any open localization, including unequal model ranks. -/
private theorem bilinearCoordinateDerivative {dimension r s : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold dimension .euclidean M} {U : Set M} (hU : IsOpen U)
    (b : Euclidean r →ₗ[ℝ] Euclidean s →ₗ[ℝ] ℝ)
    (f : U → Euclidean r) (g : U → Euclidean s) (p : U) (v : TangentSpace S p.val)
    (hf : ∀ i, VectorSmoothAt S.smoothStructure.val (totalize (fun q => f q i)) p.val)
    (hg : ∀ j, VectorSmoothAt S.smoothStructure.val (totalize (fun q => g q j)) p.val) :
    let df := fun i => scalarDerivative S (totalize (fun q => f q i)) p.val v
    let dg := fun j => scalarDerivative S (totalize (fun q => g q j)) p.val v
    VectorSmoothAt S.smoothStructure.val (totalize (fun q => b (f q) (g q))) p.val ∧
      scalarDerivative S (totalize (fun q => b (f q) (g q))) p.val v =
        b df (g p) + b (f p) dg := by
  have hexpand (x : Euclidean r) (y : Euclidean s) :
      b x y = ∑ i : Fin r, ∑ j : Fin s, b (Pi.single i 1) (Pi.single j 1) * (x i * y j) := by
    let e₁ := Pi.basisFun ℝ (Fin r)
    let e₂ := Pi.basisFun ℝ (Fin s)
    conv_lhs => rw [← e₁.sum_equivFun x, ← e₂.sum_equivFun y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, e₁, e₂, Pi.basisFun_equivFun, Pi.basisFun_apply, LinearEquiv.refl_apply]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  let b' (i : Fin r) (j : Fin s) := b (Pi.single i 1) (Pi.single j 1)
  let a (i : Fin r) (j : Fin s) (q : U) := b' i j * (f q i * g q j)
  have ha i j := mul_smooth (hU := hU) _ _ p (const_smooth (S := S) (hU := hU) p (b' i j))
    (mul_smooth (hU := hU) _ _ p (hf i) (hg j))
  have hrow (i : Fin r) : VectorSmoothAt S.smoothStructure.val
      (totalize (fun q => ∑ j, a i j q)) p.val := by
    apply (VectorSmoothAt.sum (ha i)).congr
    filter_upwards [hU.mem_nhds p.property] with q hq
    simp only [totalize_of_mem _ q hq, a]
  dsimp only
  have he : (fun q => b (f q) (g q)) = fun q => ∑ i, ∑ j, a i j q :=
    funext (fun q => hexpand (f q) (g q))
  rw [he]
  constructor
  · apply (VectorSmoothAt.sum hrow).congr
    filter_upwards [hU.mem_nhds p.property] with q hq
    simp only [totalize_of_mem _ q hq, a]
  change d (fun q => ∑ i, ∑ j, a i j q) p v =
    b (fun i => d (fun q => f q i) p v) (g p) + b (f p) (fun j => d (fun q => g q j) p v)
  rw [hexpand, hexpand, d_sum (hU := hU) _ p v hrow]
  simp_rw [d_sum (hU := hU) (a _) p v (ha _)]
  have hder (i : Fin r) (j : Fin s) :
      d (a i j) p v = b' i j * (d (fun q => f q i) p v * g p j + f p i * d (fun q => g q j) p v) := by
    change d (fun q => b' i j * (f q i * g q j)) p v = _
    rw [d_mul (hU := hU) _ _ p v (const_smooth (S := S) (hU := hU) p (b' i j))
      (mul_smooth (hU := hU) _ _ p (hf i) (hg j)),
      d_mul (hU := hU) _ _ p v (hf i) (hg j), d_const (hU := hU)]
    ring
  simp only [hder, mul_add, Finset.sum_add_distrib, b']
private theorem vectorSmoothAt_of_totalize {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {U : Set M} (hU : IsOpen U)
    {f : U → ℝ} {p : U}
    (hf : VectorSmoothAt S.smoothStructure.val (totalize f) p.val) :
    VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU) f p := by
  refine ⟨?_, ?_⟩
  · have h := hf.1.comp continuous_subtype_val.continuousAt
    simpa only [Function.comp_def, totalize_of_mem _ _ (Subtype.property _)] using h
  · rintro _ ⟨hne, c, hc, rfl⟩ hp
    obtain ⟨V, hV, hpV, a, ha, he⟩ := hf.2 c hc (by simpa only [OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hp)
    refine ⟨V, hV, hpV, a, ha, ?_⟩
    filter_upwards [he.comp_tendsto continuous_subtype_val.continuousAt] with x hx
    change a (c x.val).val = f x
    simpa only [Function.comp_def, totalize_of_mem _ _ x.property] using hx

private theorem pointDerivative_restrictLocalSection {n r : ℕ} {M I : Type u}
    [TopologicalSpace M] {S : SmoothManifold n .euclidean M} {E : M → Type v}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r I E) (C : Connection B) {U W : Set M}
    {hU : IsOpen U} {hW : IsOpen W} (hWU : W ⊆ U) (s : LocalSection B U hU) (p : W) :
    pointDerivative C (_root_.SmoothManifolds.SectionExtension.totalSection
      (restrictLocalSection (hU := hW) s hWU).val) p.val =
    pointDerivative C (_root_.SmoothManifolds.SectionExtension.totalSection s.val) p.val := by
  let sW := restrictLocalSection (hU := hW) s hWU
  let t := _root_.SmoothManifolds.SectionExtension.totalSection sW.val
  have ht := P202.Geometry.ConnectionForms.exists_section_representative B W hW t
    (_root_.SmoothManifolds.SectionExtension.totalSection_smooth B hW _ sW.property) p.val p.property
  apply P202.Geometry.ConnectionForms.pointDerivative_congr B C _ _ _ ht
  filter_upwards [hW.mem_nhds p.property] with q hq
  exact (_root_.SmoothManifolds.SectionExtension.totalSection_of_mem sW.val q hq).trans
    (_root_.SmoothManifolds.SectionExtension.totalSection_of_mem s.val q (hWU hq)).symm

set_option maxHeartbeats 4000000 in
theorem metricSpinConnection : MetricSpinConnection.{u} := by
  intro n m M Q _ _ S C D g o F P hdim nabla hnabla
  letI := F.frames.topology
  let B := P.val.bundle.toPrincipalBundle
  obtain ⟨π, hπ, R, hR, e, he, A, J, H, rep, cl, _, _, hrep, hH, hI, hcl, _, _, _, _, _⟩ :=
    Geo0702.Spin.spinorBundleConstruction F P hdim
  letI := A.addCommGroup
  letI := A.module
  letI := A.topology
  obtain ⟨π', hπ', ρ₀, hρ₀, hsmooth, _⟩ := Geo0702.Spin.unitaryAction n m C.rank hdim
  have hπeq : π' = π := CliffordAlgebra.hom_ext (by
    apply LinearMap.ext
    intro v
    exact (hπ' v).trans (hπ v).symm)
  have hsm := liftedOperatorSmooth D (hsmooth C.identification D.specialOrthogonal D.spin)
  have hc := continuous_iff_continuousAt.mpr (fun s => (hsm s).1)
  let R₀ := liftedRepresentation ρ₀ hc
  have hR₀ (s : ULift.{u} (SpinGroup n)) (v : SpinFiberModel.{u} m) :
      (R₀.linear s v).down = (ρ₀ s.down : Operator m) v.down := rfl
  have hRe : R = R₀ := by
    cases R with
    | mk lin hcont =>
      congr 1
      apply MonoidHom.ext
      intro s
      apply LinearEquiv.ext
      intro v
      apply ULift.ext
      exact (hR s v).trans ((LinearMap.congr_fun
        ((hρ₀ s.down).trans (congrArg (fun f => f (spinVal s.down)) hπeq)) v.down).symm.trans
        (hR₀ s v).symm)
  obtain ⟨T, hT⟩ := Geo0702.AssociatedBundle.standardModel (2 ^ m + 2 ^ m)
  have hAct : SmoothAction D.manifold T e R := hRe ▸ liftedActionSmooth D hsm hc e T hT
  let toReal : (SpinFiberModel.{u} m ≃ₗ[ℂ] SpinFiberModel.{u} m) →*
      (SpinFiberModel.{u} m ≃ₗ[ℝ] SpinFiberModel.{u} m) :=
    { toFun := fun l => l.restrictScalars ℝ
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  obtain ⟨ρ, hρ⟩ := Geo0702.Holonomy.Induced.algebraRepresentation_of_smoothAction
    R (toReal.comp R.linear) (fun _ _ => rfl) e T hT hAct
  obtain ⟨α, lifted, dq, hdq, _, hproj, _, _, _, hlocal⟩ :=
    Geo0702.Spin.LiftConnection.leviCivitaLift F P nabla hnabla
  obtain ⟨nablaS, ⟨hExpr, hMove⟩, _⟩ := Geo0702.Holonomy.Induced.exists_unique A lifted ρ hρ
  have hrep₀ (p : Q) (v : SpinFiberModel.{u} m) :
      rep (B.proj p) p rfl v = representative A p v := by
    apply (Bundle.TotalSpace.mk_injective (F := Euclidean (2 ^ m + 2 ^ m)) (B.proj p))
    apply A.toQuotient.injective
    exact (hrep (B.proj p) p rfl v).trans (toQuotient_representative A p v).symm
  have hInvariant (s : ULift.{u} (SpinGroup n)) (v w : SpinFiberModel.{u} m) :
      modelPairing m (R.linear s v) (R.linear s w) = modelPairing m v w := by
    change hermitianPairing (R.linear s v).down (R.linear s w).down = _
    rw [hRe, hR₀, hR₀]
    exact Unitary.inner_map_map (ρ₀ s.down) w.down v.down
  have hHerm := Geo0702.Holonomy.Induced.hermitian_compatible A lifted ρ nablaS
    (modelPairing m) J H hρ hExpr hInvariant
    (fun p v => by simpa only [hrep₀] using hI (B.proj p) p rfl v)
    (fun p v w => by
      change H.form (B.proj p) (representative A p v) (representative A p w) =
        hermitianPairing v.down w.down
      simpa only [hrep₀] using hH (B.proj p) p rfl v w)
  have hDifferential (ξ : PrincipalLieAlgebra D.manifold) (ψ : SpinFiberModel.{u} m) :
      (representationDifferential ρ ξ ψ).down =
        Geo0702.Spin.InfinitesimalSpec.bivector n m (α.lieMatrix (dq ξ)).val ψ.down := by
    let c := (Homeomorph.ulift : ULift.{u} (SpinGroup n) ≃ₜ SpinGroup n).toOpenPartialHomeomorph.trans (D.spin.chart 1)
    have hc₀ : D.spin.chart 1 ∈ D.spin.manifold.smoothStructure.val := by
      rw [D.spin.maximal_eq]
      exact _root_.SmoothManifolds.subset_maximalExtension
        (atlasCompatible _ _ D.spin.center D.spin.maximal_eq) (mem_range_self _)
    have hc' : c ∈ D.manifold.smoothStructure.val := ulift_chart_mem D.down_smooth D.up_smooth hc₀
    have h1 : (1 : ULift.{u} (SpinGroup n)) ∈ c.source := ⟨mem_univ _, D.spin.center 1⟩
    obtain ⟨x, hx⟩ := scalarDerivative_in_chart hc' h1 ξ
    let U := (fun z : Geo0702.Spin.InfinitesimalSpec.Coord n =>
      (⟨z, mem_univ z⟩ : ModelSpace _ .euclidean)) ⁻¹' (D.spin.chart 1).target
    have hU : IsOpen U := (D.spin.chart 1).open_target.preimage (continuous_id.subtype_mk _)
    have hxU : (c 1).val ∈ U := (D.spin.chart 1).map_source (D.spin.center 1)
    let act := fun z => (ρ₀ (Geo0702.Spin.InfinitesimalSpec.inIdentityChart D.spin z) : Operator m)
    let mat := fun z => (SpinCoverSpec.frameCover C.rank C.identification
      (Geo0702.Spin.InfinitesimalSpec.inIdentityChart D.spin z)).val
    have hact : ContDiffOn ℝ ∞ act U := by
      intro z hz
      exact (hsmooth C.identification D.specialOrthogonal D.spin 1 _ hz).contDiffWithinAt
    let center (z : Geo0702.Spin.InfinitesimalSpec.Coord n) :
        ModelSpace (SpinCoverSpec.MatrixGroup.dim n) .euclidean := ⟨z, mem_univ z⟩
    have hcoord (z : Geo0702.Spin.InfinitesimalSpec.Coord n) (hz : z ∈ U) :
        center z ∈ (D.specialOrthogonal.chart 1).target ∧
          mat z = ((D.specialOrthogonal.chart 1).symm (center z)).val := by
      let y := Geo0702.Spin.InfinitesimalSpec.inIdentityChart D.spin z
      have hy : y ∈ (D.spin.chart 1).source := (D.spin.chart 1).map_target hz
      have hf := D.spin.cover_source 1 y hy
      have ht := D.spin.cover_coord 1 y hy
      simp only [map_one] at hf ht
      have he : (D.specialOrthogonal.chart 1) (frameCover C.rank C.identification y) = center z :=
        ht.symm.trans ((D.spin.chart 1).right_inv hz)
      exact ⟨he ▸ (D.specialOrthogonal.chart 1).map_source hf,
        (congrArg Subtype.val ((D.specialOrthogonal.chart 1).left_inv hf)).symm.trans
          (congrArg (fun v => ((D.specialOrthogonal.chart 1).symm v).val) he)⟩
    have hmat : ContDiffOn ℝ ∞ mat U := by
      intro z hz
      have hd := D.specialOrthogonal.inclusion_smooth 1 (center z) (hcoord z hz).1
      exact hd.contDiffWithinAt.congr (fun z' hz' => (hcoord z' hz').2) (hcoord z hz).2
    have hchart (s : ULift.{u} (SpinGroup n)) (hs : s ∈ c.source) :
        Geo0702.Spin.InfinitesimalSpec.inIdentityChart D.spin (c s).val = s.down :=
      (D.spin.chart 1).left_inv hs.2
    have hmatDeriv : (α.lieMatrix (dq ξ)).val =
        Geo0702.Spin.InfinitesimalSpec.coverDerivative D.spin x := by
      ext i j
      let f := fun s : ULift.{u} (SpinCoverSpec.MatrixGroup.SO n) => s.down.val i j
      have hf := Geo0702.Holonomy.FrameConnectionForm.cayleyLiftedMatrix_smoothAt
        D.specialOrthogonal F.down_smooth 1 i j
      have hfg := scalarGerm_value f hf
      have hg : VectorSmoothAt D.manifold.smoothStructure.val
          (fun s => f (SpinCover.hom C s)) 1 :=
        VectorSmoothAt.comp (g := SpinCover.hom C) F.manifold.smoothStructure.property.1.1
          (by simpa only [map_one] using hf) (P.val.smooth_hom 1)
      let k := scalarGerm D.manifold (fun s => f (SpinCover.hom C s)) 1
      have hk : k.val = Filter.Germ.ofFun (fun s => f (SpinCover.hom C s)) :=
        scalarGerm_value _ hg
      have hpush := _root_.SmoothManifolds.differential_spec D.manifold F.manifold (SpinCover.hom C)
        P.val.smooth_hom 1
      have hpush' : (dq ξ).val (scalarGerm F.manifold f 1) = ξ.val k := by
        change (dq.toLinearMap ξ).val _ = _
        rw [hdq]
        unfold lieDifferentialValue
        rw [transportLinearMap (map_one (SpinCover.hom C)), LinearMap.comp_apply,
          transportTangent_eval (map_one (SpinCover.hom C))]
        exact hpush ξ _ k f (germ_transport_val (map_one (SpinCover.hom C)) _ f hfg.symm)
          hk.symm
      have hscalar : ξ.val k = fderiv ℝ (fun z => mat z i j) (c 1).val x := by
        apply hx k
        refine ⟨⟨U, hU, hxU, (contDiffOn_pi.mp ((contDiffOn_pi.mp hmat) i)) j⟩, ?_⟩
        rw [hk]
        apply Filter.Germ.coe_eq.mpr
        filter_upwards [c.open_source.mem_nhds h1] with s hs
        change (SpinCoverSpec.frameCover C.rank C.identification
          (Geo0702.Spin.InfinitesimalSpec.inIdentityChart D.spin (c s).val)).val i j =
          (SpinCoverSpec.frameCover C.rank C.identification s.down).val i j
        rw [hchart s hs]
      rw [α.lieMatrix_apply]
      change (dq ξ).val (scalarGerm F.manifold f 1) = _
      rw [hpush', hscalar]
      have hm := ((hmat.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
      rw [fderiv_apply ((contDiffOn_pi.mp hmat i).contDiffAt (hU.mem_nhds hxU) |>.differentiableAt (by simp)),
        fderiv_apply hm]
      rfl
    have hactDeriv : (representationDifferential ρ ξ ψ).down =
        Geo0702.Spin.InfinitesimalSpec.actionDerivative D.spin ρ₀ x ψ.down := by
      let b := Module.finBasis ℝ (Geo0702.Spin.SpinModuleSpec.Spinors m)
      apply b.repr.injective
      ext i
      let l := b.coord i
      let K : Module.End ℝ (SpinFiberModel.{u} m) →ₗ[ℝ] ℝ :=
        { toFun := fun T => l ((T ψ).down)
          map_add' := fun T U => l.map_add (T ψ).down (U ψ).down
          map_smul' := fun r T => l.map_smul r (T ψ).down }
      let F₀ := fun s => (ρ.hom s : Module.End ℝ (SpinFiberModel.{u} m))
      let g := _root_.SmoothManifolds.globalToGerm D.manifold 1 (scalarCoordinate F₀ ρ.smooth K)
      let restrict := (ContinuousLinearMap.restrictScalarsIsometry ℂ
        (Geo0702.Spin.SpinModuleSpec.Spinors m) (Geo0702.Spin.SpinModuleSpec.Spinors m) ℝ ℝ).toContinuousLinearMap
      let f := fun z => l (restrict (act z) ψ.down)
      have hReal : ContDiffOn ℝ ∞ (fun z => restrict (act z)) U :=
        restrict.contDiff.comp_contDiffOn hact
      change K (representationDifferential ρ ξ) = l
        (Geo0702.Spin.InfinitesimalSpec.actionDerivative D.spin ρ₀ x ψ.down)
      rw [representationDifferential, algebraDifferential_eval]
      change ξ.val g = _
      have hg : GermChartExtension D.manifold 1 c g f := by
        refine ⟨⟨U, hU, hxU, l.toContinuousLinearMap.contDiff.contDiffOn.comp
          (hReal.clm_apply contDiffOn_const) (mapsTo_univ _ _)⟩, ?_⟩
        apply Filter.Germ.coe_eq.mpr
        filter_upwards [c.open_source.mem_nhds h1] with s hs
        change l ((act (c s).val) ψ.down) = l (((ρ.hom s : Module.End ℝ _) ψ).down)
        rw [hρ, hRe, hR₀]
        exact congrArg (fun a => l ((ρ₀ a : Operator m) ψ.down)) (hchart s hs)
      rw [hx g f hg]
      let L := l.toContinuousLinearMap
      have hderiv := actionChart_derivative D.spin ρ₀ (hsmooth C.identification D.specialOrthogonal D.spin)
      change HasFDerivAt act _ (c 1).val at hderiv
      have hderiv' := restrict.hasFDerivAt.comp (c 1).val hderiv
      have ht := L.hasFDerivAt.comp (c 1).val (hderiv'.clm_apply (hasFDerivAt_const ψ.down _))
      simpa [f, L, restrict, Function.comp_def] using
        congrArg (fun T : Geo0702.Spin.InfinitesimalSpec.Coord n →L[ℝ] ℝ => T x) ht.fderiv
    rw [hactDeriv, hmatDeriv, Geo0702.Spin.Infinitesimal.differential D.spin ρ₀ C.standardFrame
      ⟨π', hπ', hρ₀⟩ (hsmooth C.identification D.specialOrthogonal D.spin)]

  have hCoefficient (U : Set M) (hU : IsOpen U) (σ : U → Q)
      (hσ : IsSmoothMap (openManifold S U hU) P.val.bundle.totalManifold σ)
      (hσp : ∀ x : U, B.proj (σ x) = x.val) (x : U)
      (w : TangentSpace (openManifold S U hU) x) (ψ : SpinFiberModel.{u} m) :
      let hι := (_root_.SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.2
      (coefficient lifted ρ σ hσ x w ψ).down =
        Geo0702.Spin.InfinitesimalSpec.bivector n m
          (tangentCoefficient F P nabla σ hσp x (differential _ S Subtype.val hι x w)) ψ.down := by
    obtain ⟨b, hb⟩ := exists_marked_frame F P U hU σ hσ hσp
    have hbOrtho (y : U) (i j : Fin n) :
        g.form y.val (b.basis y i) (b.basis y j) = if i = j then 1 else 0 := by
      rw [hb, hb, markedFrame_isometry F P]
      simp [axis, EuclideanSpace.inner_single_left, PiLp.single_apply]
    have hp (y : U) : F.frames.bundle.proj (P.val.mark (σ y)) = y.val :=
      (P.val.over_base (σ y)).trans (hσp y)
    have hbMark (y : U) : frameCoordinates F.frames b
        ⟨P.val.mark (σ y), by
          change F.frames.bundle.proj (P.val.mark (σ y)) ∈ U
          rw [hp y]
          exact y.property⟩ = 1 := by
      ext i j
      let p := P.val.mark (σ y)
      let z : U := ⟨F.frames.bundle.proj p, by rw [hp y]; exact y.property⟩
      have hz : z = y := Subtype.ext (hp y)
      have hcol : HEq (frameColumn F.frames p j) (b.basis y j) := by
        have h₁ : HEq (frameColumn F.frames p j) (p.val.2.val (Pi.single j 1)) := by
          unfold frameColumn evaluateFrame
          exact cast_heq _ _
        rw [hb]
        exact h₁.trans (markedFrame_heq F P (σ y) (hσp y) (axis n j)).symm
      change (b.basis z).equivFun (frameColumn F.frames p j) i = (1 : Matrix (Fin n) (Fin n) ℝ) i j
      have hzcol {z₁ z₂ : U} (h : z₁ = z₂) : HEq (b.basis z₁ j) (b.basis z₂ j) := by
        cases h
        rfl
      have hcol' : frameColumn F.frames p j = b.basis z j :=
        eq_of_heq (hcol.trans (hzcol hz.symm))
      rw [hcol', Module.Basis.equivFun_self]
      simp [Matrix.one_apply, eq_comm]
    let ξ := principalOneForm P.val.bundle lifted.form (σ x)
      (differential (openManifold S U hU) P.val.bundle.totalManifold σ hσ x w)
    have hk : (α.lieMatrix (dq ξ)).val = tangentCoefficient F P nabla σ hσp x
        (differential (openManifold S U hU) S Subtype.val
          (_root_.SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.2 x w) := by
      ext i j
      have h := hlocal b hbOrtho σ hσ hp hbMark x w i j
      have hj : b.section_ j = fun y : U => markedFrame F P (σ y) (hσp y) (axis n j) :=
        funext (fun y => (b.basis_eq y j).symm.trans (hb y j))
      simpa only [ξ, tangentCoefficient, hj, hb] using h
    exact (hDifferential ξ ψ).trans (congrArg (fun K =>
      Geo0702.Spin.InfinitesimalSpec.bivector n m K ψ.down) hk)
  have hSpinFrame (U : Set M) (hU : IsOpen U) (σ : U → Q)
      (hσ : IsSmoothMap (openManifold S U hU) P.val.bundle.totalManifold σ)
      (hσp : ∀ x : U, B.proj (σ x) = x.val) :
      ∃ b : LocalFrame A.bundle U hU,
        (∀ p j, b.section_ j p =
          (hσp p ▸ representative A (σ p) (e.symm ((Pi.basisFun ℝ (Fin (2 ^ m + 2 ^ m))) j)))) ∧
        ∀ (p : U) (z : A.Fiber p.val),
          (b.basis p).equivFun z = e ((rep p.val (σ p) (hσp p)).symm z) := by
    obtain ⟨b, hb⟩ := Geo0702.Holonomy.Induced.exists_adapted_frame A ρ hρ U hU σ hσ hσp
    have hrepCast (y : M) (p : Q) (hp : B.proj p = y) (v : SpinFiberModel.{u} m) :
        (hp ▸ representative A p v) = rep y p hp v := by
      subst y
      exact (hrep₀ p v).symm
    have hcoord (y : U) (z : A.Fiber y.val) :
        (b.basis y).equivFun z = e ((rep y.val (σ y) (hσp y)).symm z) := by
      let f := (b.basis y).equivFun
      let k := (rep y.val (σ y) (hσp y)).symm.trans e.toLinearEquiv
      have hfk : f.toLinearMap = k.toLinearMap := by
        apply (b.basis y).ext
        intro j
        change f (b.basis y j) = k (b.basis y j)
        have hj := (b.basis_eq y j).trans (hb y j)
        rw [hrepCast] at hj
        calc
          f (b.basis y j) = (Pi.basisFun ℝ _) j := by
            simp [f, Finsupp.single_eq_pi_single]
          _ = k (b.basis y j) := by
            rw [hj]
            simp [k]
      exact LinearMap.congr_fun hfk z
    exact ⟨b, hb, hcoord⟩
  have hLocalFormula (U : Set M) (hU : IsOpen U) (σ : U → Q)
      (hσ : IsSmoothMap (openManifold S U hU) P.val.bundle.totalManifold σ)
      (hσp : ∀ x : U, B.proj (σ x) = x.val)
      (ψ : LocalSection A.bundle U hU) (x : U) (w : TangentSpace S x.val) :
      let coord := fun y : U => e ((rep y.val (σ y) (hσp y)).symm (ψ.val y))
      e ((rep x.val (σ x) (hσp x)).symm (pointDerivative nablaS
        (_root_.SmoothManifolds.SectionExtension.totalSection ψ.val) x.val w)) =
        (fun i => scalarDerivative S (totalize (fun y : U => coord y i)) x.val w) +
        e ⟨InfinitesimalSpec.bivector n m (tangentCoefficient F P nabla σ hσp x w)
          ((rep x.val (σ x) (hσp x)).symm (ψ.val x)).down⟩ := by
    let hι := (_root_.SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.2
    obtain ⟨b, hb, hcoord⟩ := hSpinFrame U hU σ hσ hσp
    let v := (openTangentEquiv U hU hι x).symm w
    have hv : differential (openManifold S U hU) S Subtype.val hι x v = w := by
      exact (LinearMap.congr_fun (openTangentEquiv_differential U hU hι x) v).trans
        ((openTangentEquiv U hU hι x).apply_symm_apply w)
    let f := fun y : U => e ((rep y.val (σ y) (hσp y)).symm (ψ.val y))
    have hmatrix :
        (connectionMatrix nablaS b x w).mulVec (f x) =
          e ⟨Geo0702.Spin.InfinitesimalSpec.bivector n m
            (tangentCoefficient F P nabla σ hσp x w)
            ((rep x.val (σ x) (hσp x)).symm (ψ.val x)).down⟩ := by
      have h := hExpr U hU σ hσ hσp hι b hb x v (f x)
      rw [hv] at h
      rw [h]
      apply congrArg e
      apply ULift.ext
      change (coefficient lifted ρ σ hσ x v
        (e.symm (e ((rep x.val (σ x) (hσp x)).symm (ψ.val x))))).down = _
      rw [e.symm_apply_apply]
      have heq := hCoefficient U hU σ hσ hσp x v ((rep x.val (σ x) (hσp x)).symm (ψ.val x))
      exact heq.trans (congrArg (fun z =>
        InfinitesimalSpec.bivector n m (tangentCoefficient F P nabla σ hσp x z)
          ((rep x.val (σ x) (hσp x)).symm (ψ.val x)).down) hv)
    have h := Geo0702.BundleCalculus.local_frame_synthesis A.bundle nablaS b ψ x w
    have hc (y : U) : coefficients b ψ.val y = f y := hcoord y (ψ.val y)
    simp_rw [hc] at h
    rw [← hcoord, h, LinearEquiv.apply_symm_apply]
    change (fun i => scalarDerivative S (totalize (fun y : U => f y i)) x.val w +
      (connectionMatrix nablaS b x w).mulVec (f x) i) = _
    rw [hmatrix]
    rfl
  have hProductLocal (U : Set M) (hU : IsOpen U) (σ : U → Q)
      (hσ : IsSmoothMap (openManifold S U hU) P.val.bundle.totalManifold σ)
      (hσp : ∀ x : U, B.proj (σ x) = x.val)
      (v : LocalSection (tangentBundle S) U hU) (ψ : LocalSection A.bundle U hU) :
      ∃ ζ : LocalSection A.bundle U hU,
        (∀ x : U, ζ.val x = cl x.val (v.val x) (ψ.val x)) ∧
        ∀ (x : U) (w : TangentSpace S x.val),
          pointDerivative nablaS (_root_.SmoothManifolds.SectionExtension.totalSection ζ.val) x.val w =
            cl x.val (pointDerivative nabla (_root_.SmoothManifolds.SectionExtension.totalSection v.val) x.val w)
              (ψ.val x) +
            cl x.val (v.val x) (pointDerivative nablaS
              (_root_.SmoothManifolds.SectionExtension.totalSection ψ.val) x.val w) := by
    obtain ⟨a, ha⟩ := exists_marked_frame F P U hU σ hσ hσp
    obtain ⟨b, _, hb⟩ := hSpinFrame U hU σ hσ hσp
    let ev (q : U) := markedFrame F P (σ q) (hσp q)
    let er (q : U) := rep q.val (σ q) (hσp q)
    have hac (q : U) (z : TangentSpace S q.val) :
        (a.basis q).equivFun z = vectorCoords n ((ev q).symm z) := by
      have hMaps : (a.basis q).equivFun.toLinearMap =
          ((ev q).symm.trans (vectorCoords n)).toLinearMap := by
        apply (a.basis q).ext
        intro j
        change (a.basis q).equivFun (a.basis q j) =
          vectorCoords n ((ev q).symm (a.basis q j))
        have hstd : (a.basis q).equivFun (a.basis q j) = Pi.single j 1 := by
          simp [Finsupp.single_eq_pi_single]
        rw [hstd, ha]
        change Pi.single j 1 = vectorCoords n ((ev q).symm (ev q (axis n j)))
        rw [LinearEquiv.symm_apply_apply]
        rfl
      exact LinearMap.congr_fun hMaps z
    let f := fun q : U => (a.basis q).equivFun (v.val q)
    let j := fun q : U => (b.basis q).equivFun (ψ.val q)
    let prod : Euclidean n →ₗ[ℝ] Euclidean (2 ^ m + 2 ^ m) →ₗ[ℝ] Euclidean (2 ^ m + 2 ^ m) :=
      LinearMap.mk₂ ℝ (fun x y =>
        e (realAction n m ((vectorCoords n).symm x) (e.symm y)))
        (by intros; simp only [map_add, LinearMap.add_apply])
        (by intros; simp only [map_smul, LinearMap.smul_apply])
        (by intros; simp only [map_add])
        (by intros; simp only [map_smul])
    let ζ₀ := fun q : U => cl q.val (v.val q) (ψ.val q)
    have hz (q : U) : (b.basis q).equivFun (ζ₀ q) = prod (f q) (j q) := by
      rw [hb]
      change e ((er q).symm (cl q.val (v.val q) (ψ.val q))) = _
      have h := hcl q.val (σ q) (hσp q) (v.val q) ((er q).symm (ψ.val q))
      change cl q.val (v.val q) (er q ((er q).symm (ψ.val q))) =
        er q (realAction n m ((ev q).symm (v.val q)) ((er q).symm (ψ.val q))) at h
      rw [LinearEquiv.apply_symm_apply] at h
      rw [h, LinearEquiv.symm_apply_apply]
      change _ = e (realAction n m ((vectorCoords n).symm (f q)) (e.symm (j q)))
      simp only [f, j, hac, hb, LinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply, er]
    have hf := (_root_.SmoothManifolds.Frames.smooth_section_iff_coefficients _ U hU a v.val).mp v.property
    have hj := (_root_.SmoothManifolds.Frames.smooth_section_iff_coefficients _ U hU b ψ.val).mp ψ.property
    let entry (i : Fin (2 ^ m + 2 ^ m)) :
        Euclidean n →ₗ[ℝ] Euclidean (2 ^ m + 2 ^ m) →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (fun x y => prod x y i)
        (by intros; simp only [map_add, LinearMap.add_apply, Pi.add_apply])
        (by intros; simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply])
        (by intros; simp only [map_add, Pi.add_apply])
        (by intros; simp only [map_smul, Pi.smul_apply])
    have hBilinear (q : U) (w : TangentSpace S q.val) (i : Fin (2 ^ m + 2 ^ m)) :=
      bilinearCoordinateDerivative hU (entry i) f j q w
        (fun k => VectorSmoothAt.totalize hU (hf k q))
        (fun k => VectorSmoothAt.totalize hU (hj k q))
    have hzSmooth : SmoothManifolds.ManifoldSmooth (openSubsetAtlas S.smoothStructure.val U hU)
        A.bundle.totalManifold.smoothStructure.val
        (fun q : U => (⟨q.val, ζ₀ q⟩ : Bundle.TotalSpace (Euclidean (2 ^ m + 2 ^ m)) A.Fiber)) := by
      apply (_root_.SmoothManifolds.Frames.smooth_section_iff_coefficients _ U hU b ζ₀).mpr
      intro i q
      have h0 : (fun q : U => coefficients b ζ₀ q i) = fun q => entry i (f q) (j q) :=
        funext (fun q => congrFun (hz q) i)
      rw [h0]
      exact vectorSmoothAt_of_totalize hU (hBilinear q 0 i).1
    let ζ : LocalSection A.bundle U hU := ⟨ζ₀, hzSmooth⟩
    refine ⟨ζ, fun _ => rfl, ?_⟩
    intro x w
    let K := tangentCoefficient F P nabla σ hσp x w
    have haOrtho (q : U) (i k : Fin n) :
        g.form q.val (a.basis q i) (a.basis q k) = if i = k then 1 else 0 := by
      rw [ha, ha, markedFrame_isometry F P]
      simp [axis, EuclideanSpace.inner_single_left, PiLp.single_apply]
    have hK : connectionMatrix nabla a x w = K := by
      ext i k
      rw [Geo0702.Holonomy.FrameConnectionForm.connectionMatrixPairing g nabla a haOrtho x w i k]
      have hk : a.section_ k = fun q : U => markedFrame F P (σ q) (hσp q) (axis n k) :=
        funext (fun q => (a.basis_eq q k).symm.trans (ha q k))
      simp only [K, tangentCoefficient, hk, ha]
    have hSkew : Kᵀ = -K := by
      rw [← hK]
      exact Geo0702.Holonomy.FrameConnectionForm.connectionMatrix_skew g nabla hnabla.2 a haOrtho x w
    let v₀ := (ev x).symm (v.val x)
    let ψ₀ := (er x).symm (ψ.val x)
    let df : Euclidean n := fun i => scalarDerivative S (totalize (fun q : U => f q i)) x.val w
    let dj : Euclidean (2 ^ m + 2 ^ m) :=
      fun i => scalarDerivative S (totalize (fun q : U => j q i)) x.val w
    let v' := (vectorCoords n).symm df
    let ψ' := e.symm dj
    let B₀ := InfinitesimalSpec.bivector n m K
    let C₀ := InfinitesimalSpec.cOp n m
    let hAct := fun s => InfinitesimalSpec.matrixEnd n K s
    have hf0 : f x = vectorCoords n v₀ := hac x (v.val x)
    have hj0 : j x = e ψ₀ := hb x (ψ.val x)
    have hmul : K.mulVec (f x) = vectorCoords n (hAct v₀) := by
      rw [hf0]
      let basis := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      have h := LinearMap.toMatrix_mulVec_repr basis basis (InfinitesimalSpec.matrixEnd n K) v₀
      have hMatrix : LinearMap.toMatrix basis basis (InfinitesimalSpec.matrixEnd n K) = K :=
        ((LinearMap.toMatrixAlgEquiv basis).apply_symm_apply K)
      rwa [hMatrix] at h
    have hv' : pointDerivative nabla (_root_.SmoothManifolds.SectionExtension.totalSection v.val) x.val w =
        ev x (v' + hAct v₀) := by
      apply (a.basis x).equivFun.injective
      have h := Geo0702.BundleCalculus.local_frame_synthesis (tangentBundle S) nabla a v x w
      rw [h, LinearEquiv.apply_symm_apply, hac, LinearEquiv.symm_apply_apply, map_add,
        LinearEquiv.apply_symm_apply]
      change (fun i => df i + (connectionMatrix nabla a x w).mulVec (f x) i) = _
      rw [hK, hmul]
      rfl
    have hψ' : pointDerivative nablaS (_root_.SmoothManifolds.SectionExtension.totalSection ψ.val) x.val w =
        er x ⟨ψ'.down + B₀ ψ₀.down⟩ := by
      apply (b.basis x).equivFun.injective
      rw [hb, hb, LinearEquiv.symm_apply_apply]
      have h := hLocalFormula U hU σ hσ hσp ψ x w
      have hcoords : (fun q : U => e ((er q).symm (ψ.val q))) = j :=
        funext (fun q => (hb q (ψ.val q)).symm)
      change _ = (fun i => scalarDerivative S
        (totalize (fun q : U => e ((er q).symm (ψ.val q)) i)) x.val w) + e ⟨B₀ ψ₀.down⟩ at h
      rw [congrArg (fun f : U → Euclidean (2 ^ m + 2 ^ m) =>
        fun i => scalarDerivative S (totalize (fun q : U => f q i)) x.val w) hcoords] at h
      change _ = dj + e ⟨B₀ ψ₀.down⟩ at h
      rw [h, ← e.apply_symm_apply dj, ← map_add]
      rfl
    have hζ' : pointDerivative nablaS (_root_.SmoothManifolds.SectionExtension.totalSection ζ.val) x.val w =
        er x ⟨C₀ v' ψ₀.down + C₀ v₀ ψ'.down + B₀ (C₀ v₀ ψ₀.down)⟩ := by
      apply (b.basis x).equivFun.injective
      rw [hb, hb, LinearEquiv.symm_apply_apply]
      have h := hLocalFormula U hU σ hσ hσp ζ x w
      have hprod0 : (er x).symm (ζ.val x) = ⟨C₀ v₀ ψ₀.down⟩ := by
        change (er x).symm (cl x.val (v.val x) (ψ.val x)) = _
        have he := hcl x.val (σ x) (hσp x) (v.val x) ψ₀
        change cl x.val (v.val x) (er x ((er x).symm (ψ.val x))) =
          er x ⟨C₀ v₀ ψ₀.down⟩ at he
        rw [LinearEquiv.apply_symm_apply] at he
        rw [he, LinearEquiv.symm_apply_apply]
      have hcoord : (fun q : U => e ((er q).symm (ζ.val q))) = fun q => prod (f q) (j q) := by
        funext q
        rw [← hb]
        exact hz q
      have hder : (fun i => scalarDerivative S
          (totalize (fun q : U => prod (f q) (j q) i)) x.val w) =
          prod df (j x) + prod (f x) dj := by
        funext i
        exact (hBilinear x w i).2
      change _ = (fun i => scalarDerivative S
        (totalize (fun q : U => e ((er q).symm (ζ.val q)) i)) x.val w) +
        e ⟨B₀ ((er x).symm (ζ.val x)).down⟩ at h
      rw [congrArg (fun f : U → Euclidean (2 ^ m + 2 ^ m) =>
        fun i => scalarDerivative S (totalize (fun q : U => f q i)) x.val w) hcoord,
        hprod0, hder, hf0, hj0] at h
      rw [h]
      change e (realAction n m ((vectorCoords n).symm df) (e.symm (e ψ₀))) +
        e (realAction n m ((vectorCoords n).symm (vectorCoords n v₀)) (e.symm dj)) +
        e ⟨B₀ (C₀ v₀ ψ₀.down)⟩ = _
      simp only [ContinuousLinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, ← map_add]
      rfl
    have hv0 : v.val x = ev x v₀ := ((ev x).apply_symm_apply _).symm
    have hψ0 : ψ.val x = er x ψ₀ := ((er x).apply_symm_apply _).symm
    rw [hζ', hv', hψ', hv0, hψ0]
    rw [hcl, hcl, ← map_add]
    change er x _ = er x (⟨C₀ ((ev x).symm (ev x (v' + hAct v₀))) ψ₀.down⟩ +
      ⟨C₀ ((ev x).symm (ev x v₀)) (ψ'.down + B₀ ψ₀.down)⟩)
    simp only [LinearEquiv.symm_apply_apply]
    apply congrArg (er x)
    apply ULift.ext
    exact cliffordLeibnizInFrame C.rank hdim K hSkew v₀ v' ψ₀.down ψ'.down
  refine ⟨π, hπ, R, hR, e, A, ρ, hρ, α, lifted, hproj, J, H, rep, cl, nablaS,
    hrep, hI, hH, hcl, hExpr, hMove, hHerm, ?_, ?_⟩
  · intro U hU σ hσ hσp
    refine ⟨?_, ?_, ?_⟩
    · intro s hs x w
      exact Geo0702.PrincipalDifferential.associatedConnection_gauge P.val.bundle lifted ρ σ hσ s hs x w
    · exact hCoefficient U hU σ hσ hσp
    · exact hLocalFormula U hU σ hσ hσp
  · intro U hU v ψ
    let prod := fun q : U => cl q.val (v.val q) (ψ.val q)
    let total := _root_.SmoothManifolds.SectionExtension.totalSection prod
    have hNear (x : U) :
        ∃ (W : Set M) (hW : IsOpen W) (hx : x.val ∈ W) (hWU : W ⊆ U)
          (ζ : LocalSection A.bundle W hW),
          (∀ y : W, ζ.val y = prod ⟨y.val, hWU y.property⟩) ∧
          ∀ w : TangentSpace S x.val,
            pointDerivative nablaS (_root_.SmoothManifolds.SectionExtension.totalSection ζ.val)
              x.val w =
              cl x.val (pointDerivative nabla (_root_.SmoothManifolds.SectionExtension.totalSection v.val)
                x.val w) (ψ.val x) +
              cl x.val (v.val x) (pointDerivative nablaS
                (_root_.SmoothManifolds.SectionExtension.totalSection ψ.val) x.val w) := by
      obtain ⟨i, hi⟩ := chartCover B x.val
      let W := U ∩ i.val.baseSet
      have hW : IsOpen W := hU.inter i.val.isOpen_baseSet
      have hincl : W ⊆ U := inter_subset_left
      let f : W → i.val.baseSet := inclusion inter_subset_right
      have hf : IsSmoothMap (openManifold S W hW)
          (openManifold S i.val.baseSet i.val.isOpen_baseSet) f :=
        smooth_to_open i.val.isOpen_baseSet Subtype.val
          (_root_.SmoothManifolds.exists_openSubset_smoothManifold S W hW).choose_spec.2.2
          (fun y => y.property.2)
      let σ := fun y => i.val.section (f y)
      have hσ : IsSmoothMap (openManifold S W hW) P.val.bundle.totalManifold σ :=
        smoothComp hf (smooth_chartSection P.val.bundle i)
      have hσp (y : W) : B.proj (σ y) = y.val := i.val.section_proj (f y)
      let vW := restrictLocalSection (hU := hW) v hincl
      let ψW := restrictLocalSection (hU := hW) ψ hincl
      obtain ⟨ζ, hζ, hD⟩ := hProductLocal W hW σ hσ hσp vW ψW
      let y : W := ⟨x.val, x.property, hi⟩
      refine ⟨W, hW, y.property, hincl, ζ, hζ, ?_⟩
      intro w
      have h := hD y w
      rw [pointDerivative_restrictLocalSection (tangentBundle S) nabla hincl v y,
        pointDerivative_restrictLocalSection A.bundle nablaS hincl ψ y] at h
      exact h
    have hSm : SmoothManifolds.ManifoldSmoothOn S.smoothStructure.val
        A.bundle.totalManifold.smoothStructure.val
        (fun q => (⟨q, total q⟩ : Bundle.TotalSpace (Euclidean (2 ^ m + 2 ^ m)) A.Fiber)) U := by
      intro p hp
      obtain ⟨W, hW, hw, hWU, ζ, hζ, _⟩ := hNear ⟨p, hp⟩
      have hLoc := _root_.SmoothManifolds.SectionExtension.totalSection_smooth A.bundle hW _ ζ.property p hw
      apply _root_.SmoothManifolds.manifoldContDiffAt_congr hLoc
      filter_upwards [hW.mem_nhds hw] with q hq
      have he : _root_.SmoothManifolds.SectionExtension.totalSection ζ.val q = total q := by
        simp only [total, _root_.SmoothManifolds.SectionExtension.totalSection_of_mem _ _ hq,
          _root_.SmoothManifolds.SectionExtension.totalSection_of_mem _ _ (hWU hq), hζ]
      exact congrArg (Bundle.TotalSpace.mk q) he
    have hProdSm := (_root_.SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞) _ _ _ U hU).mp hSm
    have hProdEq :
        (fun q : U => (⟨q.val, prod q⟩ : Bundle.TotalSpace (Euclidean (2 ^ m + 2 ^ m)) A.Fiber)) =
        (fun q : U => ⟨q.val, total q.val⟩) := by
      funext q
      exact congrArg (Bundle.TotalSpace.mk q.val)
        (_root_.SmoothManifolds.SectionExtension.totalSection_of_mem prod q.val q.property).symm
    let ζ : LocalSection A.bundle U hU := ⟨prod, by
      rw [hProdEq]
      exact hProdSm⟩
    refine ⟨ζ, fun _ => rfl, ?_⟩
    intro x w
    obtain ⟨W, hW, hw, hWU, ζW, hζW, hD⟩ := hNear x
    let t := _root_.SmoothManifolds.SectionExtension.totalSection ζW.val
    have ht := P202.Geometry.ConnectionForms.exists_section_representative A.bundle W hW t
      (_root_.SmoothManifolds.SectionExtension.totalSection_smooth A.bundle hW _ ζW.property) x.val hw
    have hEq : ∀ᶠ q in 𝓝 x.val, t q = total q := by
      filter_upwards [hW.mem_nhds hw] with q hq
      simp only [t, total, _root_.SmoothManifolds.SectionExtension.totalSection_of_mem _ _ hq,
        _root_.SmoothManifolds.SectionExtension.totalSection_of_mem _ _ (hWU hq), hζW]
    have h := P202.Geometry.ConnectionForms.pointDerivative_congr A.bundle nablaS _ _ _ ht hEq
    exact (LinearMap.congr_fun h w).symm.trans (hD w)

end Geo0702.Spin.SpinConnection
