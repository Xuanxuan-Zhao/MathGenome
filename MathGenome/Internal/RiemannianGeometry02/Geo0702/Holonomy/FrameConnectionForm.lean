import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.FrameConnectionForm
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PrincipalHorizontalLift
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.BundleCalculus
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PullbackConnections
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ScalarCalculus
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.Cartan
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.style.haveILetI false

attribute [local instance] LieRing.ofAssociativeRing
noncomputable section

namespace Geo0702.Holonomy.FrameConnectionForm

open Set Bundle Matrix Filter
open _root_.SmoothManifolds (ModelKind differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
open P202.ConnectionData
open Specs.Geo0702.Holonomy.Horizontal
open Geo0702.Holonomy.PrincipalHorizontalLift
open scoped Matrix Topology

universe u v

private theorem pairing_basis_eq_coordinate
    {r : ℕ} {V : Type u} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin r) ℝ V) (g : LinearMap.BilinForm ℝ V)
    (hg : ∀ j i, g (b j) (b i) = if j = i then 1 else 0)
    (w : V) (i : Fin r) :
    g w (b i) = b.equivFun w i := by
  classical
  calc
    g w (b i) = g (∑ j, b.equivFun w j • b j) (b i) := by rw [b.sum_equivFun]
    _ = ∑ j, b.equivFun w j * (if j = i then 1 else 0) := by
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hg, smul_eq_mul]
    _ = b.equivFun w i := by simp [mul_ite]

theorem connectionMatrixPairing : ConnectionMatrixPairing.{u,v} := by
  intro n r a M _ S ι E _ _ _ B g C U hU e he x v i j
  exact (pairing_basis_eq_coordinate (e.basis x) (g.form x.val) (he x) _ i).symm

section LocalConnectionMatrix

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}

private theorem scalarDerivative_eq_zero_of_eventually_const
    (f : M → ℝ) (p : M) (c : ℝ) (hf : (fun _ => c) =ᶠ[𝓝 p] f)
    (v : TangentSpace S p) : scalarDerivative S f p v = 0 := by
  let g : GlobalSmooth S := algebraMap ℝ (GlobalSmooth S) c
  rw [P202.Geometry.ConnectionForms.scalarDerivative_representative f g p hf v,
    AlgHom.commutes]
  exact SmoothManifolds.derivation_kills_constants (germEvaluation S p) v c

theorem connectionMatrix_skew (g : SmoothFiberMetric B) (C : Connection B)
    (hC : _root_.Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    {U : Set M} {hU : IsOpen U} (e : LocalFrame B U hU)
    (he : ∀ x : U, ∀ i j, g.form x.val (e.basis x i) (e.basis x j) =
      if i = j then 1 else 0)
    (x : U) (v : TangentSpace S x.val) :
    (connectionMatrix C e x v)ᵀ = -connectionMatrix C e x v := by
  classical
  obtain ⟨X, hX⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective (tangentBundle S) x.val v
  obtain ⟨s, hs⟩ := P202.Geometry.ConnectionForms.local_frame_representative B e x
  have hsx (j : Fin r) : (s j).val x.val = e.basis x j := by
    rw [(hs j).self_of_nhds,
      SmoothManifolds.SectionExtension.totalSection_of_mem _ _ x.property, ← e.basis_eq]
  have hder (j : Fin r) :
      pointDerivative C (SmoothManifolds.SectionExtension.totalSection (e.section_ j))
        x.val v = (C.cov X (s j)).val x.val := by
    rw [← hX, ← P202.Geometry.ConnectionForms.pointDerivative_global B C]
    rw [P202.Geometry.ConnectionForms.pointDerivative_congr B C
      (s j).val (SmoothManifolds.SectionExtension.totalSection (e.section_ j)) x.val
      ⟨s j, Filter.Eventually.of_forall (fun _ => rfl)⟩ (hs j)]
  ext i j
  have hconst : (fun _ : M => if i = j then (1 : ℝ) else 0) =ᶠ[𝓝 x.val]
      (fun q => g.form q ((s i).val q) ((s j).val q)) := by
    filter_upwards [hU.mem_nhds x.property, hs i, hs j] with q hq hi hj
    rw [hi, hj, SmoothManifolds.SectionExtension.totalSection_of_mem _ _ hq,
      SmoothManifolds.SectionExtension.totalSection_of_mem _ _ hq, ← e.basis_eq,
      ← e.basis_eq]
    exact (he ⟨q, hq⟩ i j).symm
  have hm := hC X (s i) (s j) x.val
  rw [hX, scalarDerivative_eq_zero_of_eventually_const _ _ _ hconst, hsx j, hsx i,
    ← hder i, ← hder j, g.symmetric x.val (e.basis x i)] at hm
  change connectionMatrix C e x v j i = -connectionMatrix C e x v i j
  rw [connectionMatrixPairing g C e he x v j i, connectionMatrixPairing g C e he x v i j]
  linarith

end LocalConnectionMatrix

section MatrixDifferential

open _root_.SmoothManifolds.FrameData (VectorSmoothAt)
open scoped ContDiff

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {p : M}

private theorem scalarGerm_value (f : M → ℝ)
    (hf : VectorSmoothAt S.smoothStructure.val f p) :
    (scalarGerm S f p).val = Germ.ofFun f := by
  classical
  simp only [scalarGerm, dite_eq_left ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr hf)]

private theorem germ_derivative_matrix_mul {r : ℕ}
    (A B : Matrix (Fin r) (Fin r) (SmoothGerm S p)) (v : TangentSpace S p) :
    (A * B).map v.val =
      A.map (germEvaluation S p) * B.map v.val + A.map v.val * B.map (germEvaluation S p) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [v.property, mul_comm (germEvaluation S p (B k j))]

private theorem germ_derivative_orthogonal {r : ℕ}
    (A : Matrix (Fin r) (Fin r) (SmoothGerm S p))
    (hA : Aᵀ * A = 1) (v : TangentSpace S p) :
    (A.map (germEvaluation S p))ᵀ * A.map v.val +
        (A.map v.val)ᵀ * A.map (germEvaluation S p) = 0 := by
  have h := germ_derivative_matrix_mul Aᵀ A v
  rw [hA] at h
  have hz : (1 : Matrix (Fin r) (Fin r) (SmoothGerm S p)).map v.val = 0 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [show v.val 1 = 0 from SmoothManifolds.derivation_kills_constants
        (germEvaluation S p) v 1]
    · simp [Matrix.one_apply_ne hij]
  rw [hz] at h
  exact h.symm

open P202.Geometry.ScalarCalculus (scalarDerivative_mul scalarDerivative_sum vectorSmooth_mul)

theorem scalarDerivative_matrix_mul {r : ℕ} (B C : M → Matrix (Fin r) (Fin r) ℝ)
    (hB : ∀ i j, VectorSmoothAt S.smoothStructure.val (fun q => B q i j) p)
    (hC : ∀ i j, VectorSmoothAt S.smoothStructure.val (fun q => C q i j) p)
    (v : TangentSpace S p) (i j : Fin r) :
    scalarDerivative S (fun q => (B q * C q) i j) p v =
      (B p * Matrix.of (fun k l : Fin r => scalarDerivative S (fun q => C q k l) p v) +
        Matrix.of (fun k l : Fin r => scalarDerivative S (fun q => B q k l) p v) * C p) i j := by
  change scalarDerivative S (fun q => ∑ k, B q i k * C q k j) p v = _
  rw [scalarDerivative_sum _ (fun k => vectorSmooth_mul (hB i k) (hC k j))]
  simp only [scalarDerivative_mul (hB _ _) (hC _ _), Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => congrArg (_ + ·) (mul_comm _ _))

end MatrixDifferential

private theorem scalarDerivative_field_smoothAt
    {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (f : M → ℝ) (p : M)
    (hf : SmoothManifolds.FrameData.VectorSmoothAt S.smoothStructure.val f p)
    (X : Field S) :
    SmoothManifolds.FrameData.VectorSmoothAt S.smoothStructure.val
      (fun q => scalarDerivative S f q (X.val q)) p := by
  obtain ⟨g, hg, he⟩ := SmoothManifolds.exists_global_representative S p f
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr hf)
  let g' : GlobalSmooth S := ⟨g, (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mpr hg⟩
  let h := act S X g'
  have hs := (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp h.property p
  apply SmoothManifolds.FrameData.VectorSmoothAt.congr
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hs)
  filter_upwards [he.eventuallyEq_nhds] with q hq
  rw [P202.Geometry.ConnectionForms.scalarDerivative_representative f g' q hq,
    P202.Geometry.ConnectionForms.act_apply]

section Cotangent

open _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.CovectorData
open _root_.SmoothManifolds.TangentBundleData (FiberCoordinates)
open _root_.SmoothManifolds.FrameData (VectorSmoothAt)

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

private theorem fiberCoordinates_unique (K L : FiberCoordinates S)
    (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val) (p : M) (hp : p ∈ c.source) :
    K.equiv c hc p hp = L.equiv c hc p hp := by
  obtain ⟨f, hf, hK⟩ := K.isCoordinates c hc p hp
  obtain ⟨g, hg, hL⟩ := L.isCoordinates c hc p hp
  ext v j
  rw [hK v j, hL v j]
  exact congrArg v.val (Subtype.ext ((hf j).trans (hg j).symm))

theorem oneForm_of_smoothEvaluations (K : CotangentBundle S) (α : CovectorField S)
    (hα : ∀ (X : Field S) p, VectorSmoothAt S.smoothStructure.val
      (fun q => α q (X.val q)) p) : IsOneForm K α := by
  letI := (cotangentSpace K).topology
  intro p
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  let T := tangentBundle S
  let R := P202.MetricData.tangentRealization S
  have hbase : T.baseSet ⟨c, hc⟩ = c.source := R.baseSet _
  let b := SmoothManifolds.ConstantRankBundles.trivializationFrame T ⟨c, hc⟩
  obtain ⟨X, hX⟩ := P202.Geometry.ConnectionForms.local_frame_representative T b
    ⟨p, hbase.symm ▸ hp⟩
  apply SmoothManifolds.SectionExtension.smoothAt_of_coordinates (cotangentSpace K).bundle
    ⟨c, hc⟩ (by rw [SmoothManifolds.Covectors.cotangent_baseSet]; exact hp)
  apply VectorSmoothAt.pi
  intro j
  apply (hα (X j) p).congr
  filter_upwards [c.open_source.mem_nhds hp, hX j] with q hq hXq
  have hq' : q ∈ T.baseSet ⟨c, hc⟩ := hbase.symm ▸ hq
  rw [SmoothManifolds.Covectors.cotangent_coordinates K c hc q hq, hXq,
    SmoothManifolds.SectionExtension.totalSection_of_mem _ _ hq']
  apply congrArg (α q)
  have hEq : T.fiberCoordinates ⟨c, hc⟩ q hq' = K.tangent.fiberCoordinates.equiv c hc q hq := by
    rw [← fiberCoordinates_unique (P202.MetricData.tangentStructure S).fiberCoordinates
      K.tangent.fiberCoordinates c hc q hq]
    exact LinearEquiv.ext (R.coordinates ⟨c, hc⟩ q hq)
  rw [← b.basis_eq]
  change ((Pi.basisFun ℝ (Fin n)).map (T.fiberCoordinates ⟨c, hc⟩ q hq').symm) j =
    (K.tangent.fiberCoordinates.equiv c hc q hq).symm (Pi.single j 1)
  rw [Module.Basis.map_apply, Pi.basisFun_apply, hEq]

end Cotangent

section Curves

open P202.CurveConnectionData
open _root_.SmoothManifolds.FrameData (VectorSmoothAt totalize totalize_of_mem)
open _root_.SmoothManifolds.LieBracketData
open Specs.Geo0702.Core.Frames (FramePrincipal)
open Specs.Geo0702.Core.OrthogonalGroup (Mat dim CayleyGroupAtlas)
open Specs.Geo0702.Core.Principal (PrincipalLieAlgebra)
open Geo0702.FrameData
open scoped ContDiff

theorem withinVelocity_comp
    {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {f : M → N} (hf : IsSmoothMap S T f) {c : ℝ → M} {J : Set ℝ} {t : ℝ}
    (ht : t ∈ J) {v : TangentSpace S (c t)} (hv : HasVelocityWithinAt S c J t v) :
    HasVelocityWithinAt T (f ∘ c) J t (differential S T f hf (c t) v) := by
  let K := P202.MetricData.tangentStructure S
  let L := P202.MetricData.tangentStructure T
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 (c t)
  obtain ⟨d, hd, hpd⟩ := T.smoothStructure.property.1.1 (f (c t))
  obtain ⟨U, hU, hpU, F, hF, hrep⟩ := (hf (c t)).2 e he d hd hp hpd
  have hj := SmoothManifolds.differential_jacobian S T f hf (c t) _
    (SmoothManifolds.differential_spec S T f hf (c t)) e d he hd hp hpd
    (K.fiberCoordinates.equiv e he (c t) hp)
    (L.fiberCoordinates.equiv d hd (f (c t)) hpd)
    (K.fiberCoordinates.isCoordinates e he (c t) hp)
    (L.fiberCoordinates.isCoordinates d hd (f (c t)) hpd) U F hU hpU hF hrep v
  refine ⟨(hf (c t)).1.comp_continuousWithinAt hv.1, d, hd, hpd, ?_⟩
  change HasDerivWithinAt (fun s => (d (f (c s))).val)
    (L.fiberCoordinates.equiv d hd (f (c t)) hpd (differential S T f hf (c t) v)) J t
  rw [hj]
  refine (((hF.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivWithinAt t
      (P202.Geometry.CurveCovariantDerivative.velocity_coordinates hv ht e he hp)
    |>.congr_of_eventuallyEq (hrep.comp_tendsto hv.1).symm hrep.eq_of_nhds.symm)

theorem withinVelocity_exists
    {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (p : M) (v : TangentSpace S p) :
    ∃ (c : ℝ → M) (J : Set ℝ) (h : c 0 = p),
      0 ∈ J ∧ UniqueDiffWithinAt ℝ J 0 ∧
        HasVelocityWithinAt S c J 0 (h.symm ▸ v : TangentSpace S (c 0)) := by
  obtain ⟨side, c, h⟩ := SmoothManifolds.every_derivation_is_curve_velocity S p v
  refine ⟨c, curveParameterSet side, h.1.1, ?_, ?_, ?_⟩
  · cases side <;> simp [curveParameterSet]
  · cases side
    · exact uniqueDiffWithinAt_univ
    · exact uniqueDiffWithinAt_Ici 0
    · exact uniqueDiffWithinAt_Iic 0
  · let w : TangentSpace S (c 0) := h.1.1.symm ▸ v
    have h' : CurveRepresentsDerivation S (c 0) side c w :=
      Eq.rec (motive := fun y eq => CurveRepresentsDerivation S y side c (eq ▸ v))
        h h.1.1.symm
    obtain ⟨d, hd, hpd⟩ := S.smoothStructure.property.1.1 (c 0)
    refine ⟨h'.1.2.1, d, hd, hpd, hasDerivWithinAt_pi.mpr ?_⟩
    obtain ⟨f, hf, heq⟩ :=
      (P202.MetricData.tangentStructure S).fiberCoordinates.isCoordinates d hd (c 0) hpd
    intro i
    rw [heq w i]
    exact h'.2 (f i) (fun x => (d x).val i) (hf i).symm

open private smooth_entry from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.OrthogonalGroup
open private cayleyAtlas_compatible from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
open scoped Matrix.Norms.Elementwise

theorem cayleyMatrix_smoothAt {r : ℕ} {J : Submonoid (Mat r)} [Group ↥J]
    (C : CayleyGroupAtlas r J) (p : J) (i j : Fin r) :
    VectorSmoothAt C.manifold.smoothStructure.val (fun q : J => q.val i j) p := by
  let e := C.chart p
  let embed (x : Euclidean (dim r)) : ModelSpace (dim r) .euclidean := ⟨x, mem_univ x⟩
  have hEmb : Continuous embed := continuous_id.subtype_mk _
  let U := embed ⁻¹' e.target
  have he : e ∈ C.manifold.smoothStructure.val := by
    rw [C.maximal_eq]
    exact SmoothManifolds.subset_maximalExtension (cayleyAtlas_compatible C) (mem_range_self p)
  apply (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
  refine SmoothManifolds.scalarContDiffAt_of_chart C.manifold.smoothStructure.property.1
    he (C.center p) ⟨U, e.open_target.preimage hEmb, e.map_source (C.center p),
      fun x => (e.symm (embed x)).val i j, ?_, ?_⟩
  · intro x hx
    exact (smooth_entry (C.inclusion_smooth p (embed x) hx) i j).contDiffWithinAt
  · filter_upwards [e.open_source.mem_nhds (C.center p)] with q hq
    change ((e.symm (e q)).val : Mat r) i j = q.val i j
    rw [e.left_inv hq]

section LiftedGroups

universe w

private def pullGerm {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (p : X) (hf : ContinuousAt f p) :
    Germ (𝓝 (f p)) ℝ →ₐ[ℝ] Germ (𝓝 p) ℝ where
  toFun g := g.compTendsto f hf
  map_zero' := rfl
  map_one' := rfl
  map_add' g h := by
    induction g using Germ.inductionOn with | _ g =>
      induction h using Germ.inductionOn with | _ h => rfl
  map_mul' g h := by
    induction g using Germ.inductionOn with | _ g =>
      induction h using Germ.inductionOn with | _ h => rfl
  commutes' _ := rfl

private def pullSmoothGerm
    {n m : ℕ} {a b : ModelKind} {X : Type u} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold n a X} {T : SmoothManifold m b Y}
    (f : X → Y) (hf : IsSmoothMap S T f) (p : X) :
    SmoothGerm T (f p) →ₐ[ℝ] SmoothGerm S p where
  toFun h := ⟨pullGerm f p (hf p).1 h.val, by
    obtain ⟨g, hg, he⟩ := (SmoothManifolds.mem_smoothGermAlgebra_iff T (f p) h.val).mp h.property
    rw [he]
    change Germ.ofFun (g ∘ f) ∈ smoothGermAlgebra S p
    have hv : VectorSmoothAt T.smoothStructure.val g (f p) :=
      (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hg
    exact Algebra.subset_adjoin ⟨g ∘ f, (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
      (VectorSmoothAt.comp (g := f) (f := g) T.smoothStructure.property.1.1 hv (hf p)), rfl⟩⟩
  map_zero' := Subtype.ext (map_zero (pullGerm f p (hf p).1))
  map_one' := Subtype.ext (map_one (pullGerm f p (hf p).1))
  map_add' h k := Subtype.ext (map_add (pullGerm f p (hf p).1) h.val k.val)
  map_mul' h k := Subtype.ext (map_mul (pullGerm f p (hf p).1) h.val k.val)
  commutes' t := Subtype.ext ((pullGerm f p (hf p).1).commutes t)

private theorem pullSmoothGerm_value
    {n m : ℕ} {a b : ModelKind} {X : Type u} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold n a X} {T : SmoothManifold m b Y}
    (f : X → Y) (hf : IsSmoothMap S T f) (p : X) (h : SmoothGerm T (f p)) :
    germEvaluation S p (pullSmoothGerm f hf p h) = germEvaluation T (f p) h := by
  change (h.val.compTendsto f (hf p).1).value = h.val.value
  induction h.val using Germ.inductionOn with | _ g => rfl

private def tangentMapAcrossUniverses
    {n m : ℕ} {a b : ModelKind} {X : Type u} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold n a X} {T : SmoothManifold m b Y}
    (f : X → Y) (hf : IsSmoothMap S T f) (p : X) :
    TangentSpace S p →ₗ[ℝ] TangentSpace T (f p) where
  toFun v := ⟨v.val.comp (pullSmoothGerm f hf p).toLinearMap, by
    intro g h
    change v.val (pullSmoothGerm f hf p (g * h)) =
      germEvaluation T (f p) g * v.val (pullSmoothGerm f hf p h) +
        germEvaluation T (f p) h * v.val (pullSmoothGerm f hf p g)
    rw [map_mul, v.property, pullSmoothGerm_value, pullSmoothGerm_value]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def linearEquivOfFinrankEq {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (d : V →ₗ[ℝ] W) (hD : Function.Injective d)
    (hDim : Module.finrank ℝ V = Module.finrank ℝ W) : V ≃ₗ[ℝ] W :=
  LinearEquiv.ofBijective d ⟨hD,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := d) hDim).mp hD⟩

theorem cayleyLiftedLieMatrix {r : ℕ} {J : Submonoid (Mat r)} [Group ↥J]
    (C : CayleyGroupAtlas r J)
    (L : SmoothManifold (dim r) .euclidean (ULift.{u} ↥J))
    (hd : IsSmoothMap L C.manifold ULift.down) (hu : IsSmoothMap C.manifold L ULift.up) :
    ∃ e : TangentSpace L (ULift.up (1 : ↥J)) ≃ₗ[ℝ] Specs.Geo0702.Core.OrthogonalGroup.Skew r,
      ∀ v i j, (e v : Mat r) i j =
        scalarDerivative L (fun h : ULift.{u} ↥J => h.down.val i j) (ULift.up 1) v := by
  let d : TangentSpace L (ULift.up (1 : ↥J)) →ₗ[ℝ] TangentSpace C.manifold 1 :=
    tangentMapAcrossUniverses ULift.down hd (ULift.up (1 : ↥J))
  have hG : Function.Surjective (pullSmoothGerm ULift.down hd (ULift.up (1 : ↥J))) := by
    intro h
    refine ⟨pullSmoothGerm ULift.up hu (1 : ↥J) h, ?_⟩
    apply Subtype.ext
    change (h.val.compTendsto ULift.up (hu 1).1).compTendsto ULift.down (hd 1).1 = h.val
    induction h.val using Germ.inductionOn with | _ g => rfl
  have hD : Function.Injective d := by
    intro v w hv
    apply Subtype.ext
    apply LinearMap.ext
    intro g
    obtain ⟨h, rfl⟩ := hG g
    exact congrArg (fun z : TangentSpace C.manifold 1 => z.val h) hv
  have h1 := SmoothManifolds.tangent_dimension L (ULift.up (1 : ↥J))
  have h2 := SmoothManifolds.tangent_dimension C.manifold (1 : ↥J)
  letI : FiniteDimensional ℝ (TangentSpace L (ULift.up (1 : ↥J))) := h1.1
  letI : FiniteDimensional ℝ (TangentSpace C.manifold 1) := h2.1
  let e := (linearEquivOfFinrankEq (V := TangentSpace L (ULift.up (1 : ↥J)))
    (W := TangentSpace C.manifold 1) d hD (h1.2.trans h2.2.symm)).trans C.tangent
  refine ⟨e, ?_⟩
  intro v i j
  obtain ⟨g, hg, he⟩ := C.tangent_entries i j
  change (C.tangent (d v) : Mat r) i j = _
  rw [he]
  change v.val (pullSmoothGerm ULift.down hd (ULift.up (1 : ↥J)) g) =
    v.val (scalarGerm L (fun h : ULift.{u} ↥J => h.down.val i j) (ULift.up 1))
  congr 1
  apply Subtype.ext
  change g.val.compTendsto ULift.down (hd 1).1 = _
  rw [hg]
  change Germ.ofFun (fun h : ULift.{u} ↥J => h.down.val i j) = _
  exact (scalarGerm_value _ (VectorSmoothAt.comp
    (g := ULift.down) C.manifold.smoothStructure.property.1.1
    (cayleyMatrix_smoothAt C 1 i j) (hd (ULift.up 1)))).symm

end LiftedGroups

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {G : Type u} [Group G] [TopologicalSpace G]
  {L : SmoothManifold (dim r) .euclidean G} {H : LieGroupStructure L}
  {A : G → Mat r} {carrier : FrameTotal g → Prop}
  (F : FramePrincipal A g carrier L H)

local notation "P" => {p : FrameTotal g // carrier p}

open private frameOfBasis transitionMatrix transitionMatrix_mem
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames

private def evaluatedMetricFrame (p : P) :
    letI := F.topology
    MetricFrame (r := r) (g.form (F.bundle.proj p)) := by
  letI := F.topology
  exact (F.projection p).symm ▸ p.val.2

private theorem evaluatedMetricFrame_apply (p : P) (z : Euclidean r) :
    (evaluatedMetricFrame F p).val z = evaluateFrame F p z := by
  letI := F.topology
  have evalTransport {x y : M} (h : x = y) (e : MetricFrame (r := r) (g.form x)) :
      (h ▸ e : MetricFrame (g.form y)).val z =
        cast (congrArg E h) (e.val z) := by
    cases h
    rfl
  exact evalTransport (F.projection p).symm p.val.2

theorem frameCoordinates_orthogonal {U : Set M} {hU : IsOpen U}
    (e : LocalFrame B U hU)
    (he : ∀ x : U, ∀ i j, g.form x.val (e.basis x i) (e.basis x j) =
      if i = j then 1 else 0) :
    letI := F.topology
    ∀ p : ↥(F.bundle.proj ⁻¹' U), frameCoordinates F e p ∈ orthogonalGroup (Fin r) ℝ := by
  letI := F.topology
  intro p
  let x : U := ⟨F.bundle.proj p.val, p.property⟩
  let b := frameOfBasis (g.form x.val) (e.basis x) (g.symmetric x.val)
    (g.positive x.val) (he x)
  have hb : b.val = (e.basis x).equivFun.symm := rfl
  have h : frameCoordinates F e p = transitionMatrix b (evaluatedMetricFrame F p.val) := by
    ext i j
    change (e.basis x).equivFun (evaluateFrame F p.val (Pi.single j 1)) i = _
    rw [← evaluatedMetricFrame_apply, transitionMatrix, LinearMap.toMatrix'_apply, hb,
      LinearEquiv.symm_symm]
    rfl
  rw [h]
  exact transitionMatrix_mem _ _

theorem frameCoordinateDerivative_skew {U : Set M} {hU : IsOpen U}
    (e : LocalFrame B U hU)
    (he : ∀ x : U, ∀ i j, g.form x.val (e.basis x i) (e.basis x j) =
      if i = j then 1 else 0) :
    letI := F.topology
    ∀ (p : ↥(F.bundle.proj ⁻¹' U)) (v : TangentSpace F.bundle.totalManifold p.val),
      (∀ i j, VectorSmoothAt F.bundle.totalManifold.smoothStructure.val
        (totalize (fun q => frameCoordinates F e q i j)) p.val) →
      (frameCoordinates F e p)ᵀ * frameCoordinateDerivative F e p v +
        (frameCoordinateDerivative F e p v)ᵀ * frameCoordinates F e p = 0 := by
  classical
  letI := F.topology
  intro p v hs
  let f (q : P) : Mat r := fun i j => totalize (fun y => frameCoordinates F e y i j) q
  let K : Matrix (Fin r) (Fin r) (SmoothGerm F.bundle.totalManifold p.val) :=
    fun i j => scalarGerm F.bundle.totalManifold (fun q => f q i j) p.val
  have hK (i j : Fin r) : (K i j).val = Germ.ofFun (fun q => f q i j) :=
    scalarGerm_value _ (hs i j)
  have hf (q : P) (hq : F.bundle.proj q ∈ U) : f q = frameCoordinates F e ⟨q, hq⟩ := by
    ext i j
    exact totalize_of_mem _ q (show q ∈ F.bundle.proj ⁻¹' U from hq)
  have hO (q : P) (hq : F.bundle.proj q ∈ U) : (f q)ᵀ * f q = 1 := by
    rw [hf q hq]
    exact (mem_orthogonalGroup_iff' (Fin r) ℝ).mp (frameCoordinates_orthogonal F e he ⟨q, hq⟩)
  have hg : Kᵀ * K = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, AddSubmonoidClass.coe_finsetSum,
      Subalgebra.coe_mul, hK]
    change (∑ k, (Germ.coeRingHom (𝓝 p.val)) (fun q => f q k i) *
      (Germ.coeRingHom (𝓝 p.val)) (fun q => f q k j)) = _
    simp only [← map_mul, ← map_sum]
    by_cases hij : i = j
    · subst j
      rw [Matrix.one_apply_eq]
      change Germ.ofFun (∑ k, (fun q => f q k i) * (fun q => f q k i)) =
        Germ.ofFun (fun _ => 1)
      apply Germ.coe_eq.mpr
      filter_upwards [(hU.preimage F.bundle.continuous_proj).mem_nhds p.property] with q hq
      simp only [Finset.sum_apply, Pi.mul_apply]
      exact (congrFun (congrFun (hO q hq) i) i).trans (Matrix.one_apply_eq i)
    · rw [Matrix.one_apply_ne hij]
      change Germ.ofFun (∑ k, (fun q => f q k i) * (fun q => f q k j)) =
        Germ.ofFun (fun _ => 0)
      apply Germ.coe_eq.mpr
      filter_upwards [(hU.preimage F.bundle.continuous_proj).mem_nhds p.property] with q hq
      simp only [Finset.sum_apply, Pi.mul_apply]
      exact (congrFun (congrFun (hO q hq) i) j).trans (Matrix.one_apply_ne hij)
  have hEval : K.map (germEvaluation F.bundle.totalManifold p.val) = frameCoordinates F e p := by
    ext i j
    change (K i j).val.value = _
    rw [hK]
    exact congrFun (congrFun (hf p.val p.property) i) j
  have hDer : K.map v.val = frameCoordinateDerivative F e p v := rfl
  simpa only [hEval, hDer] using germ_derivative_orthogonal K hg v

theorem evaluateFrame_eq_mulVec {U : Set M} {hU : IsOpen U}
    (e : LocalFrame B U hU) :
    letI := F.topology
    ∀ (p : ↥(F.bundle.proj ⁻¹' U)) (z : Euclidean r),
      evaluateFrame F p.val z =
        (e.basis ⟨F.bundle.proj p.val, p.property⟩).equivFun.symm
          (frameCoordinates F e p *ᵥ z) := by
  letI := F.topology
  intro p z
  let x : U := ⟨F.bundle.proj p.val, p.property⟩
  let M := frameCoordinates F e p
  let e₀ := (e.basis x).equivFun
  have hd : e₀.toLinearMap.comp (evaluatedMetricFrame F p.val).val.toLinearMap = M.toLin' := by
    apply (Pi.basisFun ℝ (Fin r)).ext
    intro j
    rw [Pi.basisFun_apply, LinearMap.comp_apply]
    change e₀ ((evaluatedMetricFrame F p.val).val (Pi.single j 1)) = _
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one, evaluatedMetricFrame_apply]
    rfl
  apply e₀.injective
  rw [LinearEquiv.apply_symm_apply, ← Matrix.toLin'_apply, ← hd]
  exact congrArg e₀ (evaluatedMetricFrame_apply F p.val z).symm

/-- The ordinary matrix expression at a frame, in an orthonormal chart.
Linearity in the tangent vector follows from the intrinsic linear derivatives. -/
abbrev localConnectionMatrix := @Specs.Geo0702.Holonomy.FrameConnectionForm.localConnectionMatrix
theorem localConnectionMatrix_apply (C : Connection B) {U : Set M} {hU : IsOpen U}
    (e : LocalFrame B U hU) :
    letI := F.topology
    ∀ (p : ↥(F.bundle.proj ⁻¹' U)) (v : TangentSpace F.bundle.totalManifold p.val),
      let a := frameCoordinates F e p
      localConnectionMatrix F C e p v =
        aᵀ * connectionMatrix C e ⟨F.bundle.proj p.val, p.property⟩
          (projectionDifferential F p.val v) * a + aᵀ * frameCoordinateDerivative F e p v := by
  letI := F.topology
  intro p v
  unfold localConnectionMatrix
  simp only [Matrix.mul_assoc]
  rfl

theorem localConnectionMatrix_skew (C : Connection B)
    (hC : _root_.Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    {U : Set M} {hU : IsOpen U} (e : LocalFrame B U hU)
    (he : ∀ x : U, ∀ i j, g.form x.val (e.basis x i) (e.basis x j) =
      if i = j then 1 else 0) :
    letI := F.topology
    ∀ (p : ↥(F.bundle.proj ⁻¹' U)) (v : TangentSpace F.bundle.totalManifold p.val),
      (∀ i j, VectorSmoothAt F.bundle.totalManifold.smoothStructure.val
        (totalize (fun q => frameCoordinates F e q i j)) p.val) →
      (localConnectionMatrix F C e p v)ᵀ = -localConnectionMatrix F C e p v := by
  letI := F.topology
  intro p v hs
  have hA := connectionMatrix_skew g C hC e he
    ⟨F.bundle.proj p.val, p.property⟩ (projectionDifferential F p.val v)
  have hD := frameCoordinateDerivative_skew F e he p v hs
  rw [localConnectionMatrix_apply]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    hA, Matrix.mul_neg, Matrix.neg_mul, neg_add_rev, Matrix.mul_assoc]
  rw [add_comm]
  exact congrArg (fun x => x + _) (eq_neg_of_add_eq_zero_left (by
    simpa only [add_comm] using hD))

theorem evaluateFrame_rightAction :
    letI := F.topology
    ∀ (p : P) (h : G) (z : Euclidean r),
      cast (congrArg E (F.bundle.proj_act p h))
        (evaluateFrame F (F.bundle.action.act p h) z) =
      evaluateFrame F p (A h *ᵥ z) := by
  letI := F.topology
  intro p h z
  simp only [evaluateFrame, cast_cast]
  rw [← F.action p h z]
  simp only [cast_cast]

theorem frameCoordinates_rightAction {U : Set M} {hU : IsOpen U}
    (e : LocalFrame B U hU) :
    letI := F.topology
    ∀ (p : ↥(F.bundle.proj ⁻¹' U)) (h : G),
      frameCoordinates F e ⟨F.bundle.action.act p.val h,
        (show F.bundle.proj (F.bundle.action.act p.val h) ∈ U from (F.bundle.proj_act p.val h).symm ▸ p.property)⟩ =
      frameCoordinates F e p * A h := by
  letI := F.topology
  intro p h
  let q : ↥(F.bundle.proj ⁻¹' U) :=
    ⟨F.bundle.action.act p.val h, (show F.bundle.proj (F.bundle.action.act p.val h) ∈ U from (F.bundle.proj_act p.val h).symm ▸ p.property)⟩
  let x : U := ⟨F.bundle.proj p.val, p.property⟩
  let y : U := ⟨F.bundle.proj q.val, q.property⟩
  have hxy : y = x := Subtype.ext (F.bundle.proj_act p.val h)
  have transport {x y : U} (h : y = x) (z : E y.val) :
      (e.basis y).equivFun z =
        (e.basis x).equivFun (cast (congrArg (fun (t : U) => E t.val) h) z) := by
    cases h
    rfl
  ext i j
  change (e.basis y).equivFun (evaluateFrame F q.val (Pi.single j 1)) i =
    (frameCoordinates F e p * A h) i j
  rw [congrFun (transport hxy _) i]
  change (e.basis x).equivFun
      (cast (congrArg E (F.bundle.proj_act p.val h)) (evaluateFrame F q.val (Pi.single j 1))) i = _
  rw [evaluateFrame_rightAction, evaluateFrame_eq_mulVec F e p,
    LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
  rfl

open Specs.Geo0702.Core.Principal (PrincipalChart openManifold)
open private localFrameCoordinates sectionFrame_eval sectionFrame from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
open private openChart_mem from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

/-- The frame matrix on a principal chart uses the actual second coordinate
of that chart's trivialization. -/
theorem frameCoordinates_eq_chartMatrix :
    letI := F.topology
    ∀ (c : PrincipalChart F.bundle.proj F.bundle.action)
      (e : LocalFrame B c.baseSet c.isOpen_baseSet),
    (∀ x z, HEq ((PrincipalChart.section c x).val.2.val z) ((e.basis x).equivFun.symm z)) →
    ∀ p : ↥(F.bundle.proj ⁻¹' c.baseSet),
      frameCoordinates F e p = A (c.trivialization p).2 := by
  letI := F.topology
  intro c e he p
  ext i j
  let z : Euclidean r := Pi.single j 1
  let q := c.trivialization p
  have hx : q.1 = ⟨F.bundle.proj p.val, p.property⟩ :=
    Subtype.ext (c.over_base p)
  have h := localFrameCoordinates F c p z
  rw [sectionFrame_eval F c e he] at h
  change HEq (p.val.val.2.val z) ((e.basis q.1).equivFun.symm (A q.2 *ᵥ z)) at h
  have hv : HEq (evaluateFrame F p.val z) (p.val.val.2.val z) := cast_heq _ _
  have hgood := hv.trans h
  rw [hx] at hgood
  change (e.basis ⟨F.bundle.proj p.val, p.property⟩).equivFun
      (evaluateFrame F p.val z) i = A q.2 i j
  rw [eq_of_heq hgood, LinearEquiv.apply_symm_apply]
  exact congrFun (Matrix.mulVec_single_one (A q.2) j) i

theorem frameCoordinates_smoothAt_of_chart :
    letI := F.topology
    (∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h) →
    ∀ (c : PrincipalChart F.bundle.proj F.bundle.action) (_ : c ∈ F.bundle.charts)
      (e : LocalFrame B c.baseSet c.isOpen_baseSet),
    (∀ x z, HEq ((PrincipalChart.section c x).val.2.val z) ((e.basis x).equivFun.symm z)) →
    ∀ (p : ↥(F.bundle.proj ⁻¹' c.baseSet)) i j,
      VectorSmoothAt F.bundle.totalManifold.smoothStructure.val
        (totalize (fun q => frameCoordinates F e q i j)) p.val := by
  letI := F.topology
  intro hA c hc e he p i j
  let V := F.bundle.proj ⁻¹' c.baseSet
  have hV : IsOpen V := c.isOpen_baseSet.preimage F.bundle.continuous_proj
  let X := openManifold F.bundle.totalManifold V hV
  let Y := openManifold S c.baseSet c.isOpen_baseSet
  obtain ⟨R, htriv, _⟩ := F.bundle.smooth_charts c hc
  have hsnd := (SmoothManifolds.differential_product Y L R.coordinates R.manifold R.atlas_eq).2.1
  have hf := (hA (c.trivialization p).2 i j).comp
    L.smoothStructure.property.1.1 (hsnd (c.trivialization p))
  have h := hf.comp R.manifold.smoothStructure.property.1.1 (htriv p)
  have hlocal : VectorSmoothAt X.smoothStructure.val
      (fun q : V => frameCoordinates F e q i j) p := by
    simpa only [frameCoordinates_eq_chartMatrix F c e he, Function.comp_def] using h
  have hsub : VectorSmoothAt
      (openSubsetAtlas F.bundle.totalManifold.smoothStructure.val V hV)
      (fun q : V => frameCoordinates F e q i j) p := by
    refine ⟨hlocal.1, ?_⟩
    intro d hd hp
    change d ∈ openSubsetAtlas _ _ _ at hd
    obtain ⟨w, d', hd', rfl⟩ := hd
    exact hlocal.2 _ (openChart_mem hV (Classical.choice w) d' hd') hp
  exact VectorSmoothAt.totalize hV hsub

private theorem chartFrame_orthonormal :
    letI := F.topology
    ∀ (c : PrincipalChart F.bundle.proj F.bundle.action)
      (e : LocalFrame B c.baseSet c.isOpen_baseSet),
    (∀ x z, HEq ((PrincipalChart.section c x).val.2.val z) ((e.basis x).equivFun.symm z)) →
    ∀ x : c.baseSet, ∀ i j, g.form x.val (e.basis x i) (e.basis x j) =
      if i = j then 1 else 0 := by
  letI := F.topology
  intro c e he x i j
  have hb (k : Fin r) : e.basis x k = (e.basis x).equivFun.symm (Pi.single k 1) := by
    apply (e.basis x).equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    ext l
    simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  rw [hb i, hb j, ← sectionFrame_eval F c e he, ← sectionFrame_eval F c e he]
  rw [(sectionFrame F c x).property]
  simp [Pi.single_apply, eq_comm]

theorem curveDerivativeFrameColumn {U : Set M} {hU : IsOpen U}
    (C : Connection B) (e : LocalFrame B U hU) :
    letI := F.topology
    ∀ {c : ℝ → P} {J : Set ℝ} {t : ℝ} (_ht : t ∈ J) (_hJ : UniqueDiffWithinAt ℝ J t)
      (hp : F.bundle.proj (c t) ∈ U)
      {v : TangentSpace F.bundle.totalManifold (c t)}
      (_hv : HasVelocityWithinAt F.bundle.totalManifold c J t v)
      (j : Fin r),
    (∀ i, VectorSmoothAt F.bundle.totalManifold.smoothStructure.val
      (totalize (fun q => frameCoordinates F e q i j)) (c t)) →
    covariantDerivativeWithin C (F.bundle.proj ∘ c) (fun s => frameColumn F (c s) j) J t =
      (e.basis ⟨F.bundle.proj (c t), hp⟩).equivFun.symm (fun i =>
        frameCoordinateDerivative F e ⟨c t, hp⟩ v i j +
        (connectionMatrix C e ⟨F.bundle.proj (c t), hp⟩
          (projectionDifferential F (c t) v) * frameCoordinates F e ⟨c t, hp⟩) i j) := by
  letI := F.topology
  intro c J t ht hJ hp v hv j hs
  let γ := F.bundle.proj ∘ c
  let σ : (s : ℝ) → E (γ s) := fun s => frameColumn F (c s) j
  have hγ := withinVelocity_comp F.bundle.smooth_proj ht hv
  have hcoef : HasDerivWithinAt (coefficientsAlong e γ σ)
      (fun i => frameCoordinateDerivative F e ⟨c t, hp⟩ v i j) J t := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    have hd := P202.Geometry.CurveCovariantDerivative.scalar_chain hv _ (hs i)
    have hEq (s : ℝ) (hq : γ s ∈ U) :
        coefficientsAlong e γ σ s i =
        (totalize (fun q => frameCoordinates F e q i j) ∘ c) s := by
      rw [P202.Geometry.CurveCovariantDerivative.coefficientsAlong_of_mem e γ σ s hq]
      exact (totalize_of_mem (U := F.bundle.proj ⁻¹' U)
        (fun q => frameCoordinates F e q i j) (c s) hq).symm
    have hmem : ∀ᶠ s in 𝓝[J] t, γ s ∈ U := hγ.1 (hU.mem_nhds hp)
    exact hd.congr_of_eventuallyEq (hmem.mono hEq) (hEq t hp)
  apply P202.Geometry.CurveCovariantDerivative.covariantDerivativeWithin_eq C ht hJ
  refine ⟨_, hγ, U, hU, e, hp, _, hcoef, ?_⟩
  rw [frameDerivative, P202.Geometry.CurveCovariantDerivative.coefficientsAlong_of_mem e γ σ t hp]
  rfl

/-- The local form computes the covariant derivative along any curve germ
for which its coordinate entries are smooth, including one-sided germs. -/
theorem curveDerivative_eq_localConnectionMatrix {U : Set M} {hU : IsOpen U}
    (C : Connection B) (e : LocalFrame B U hU)
    (he : ∀ x : U, ∀ i j, g.form x.val (e.basis x i) (e.basis x j) =
      if i = j then 1 else 0) :
    letI := F.topology
    ∀ {c : ℝ → P} {J : Set ℝ} {t : ℝ} (_ht : t ∈ J) (_hJ : UniqueDiffWithinAt ℝ J t)
      (hp : F.bundle.proj (c t) ∈ U)
      {v : TangentSpace F.bundle.totalManifold (c t)}
      (_hv : HasVelocityWithinAt F.bundle.totalManifold c J t v)
      (j : Fin r),
    (∀ i, VectorSmoothAt F.bundle.totalManifold.smoothStructure.val
      (totalize (fun q => frameCoordinates F e q i j)) (c t)) →
    covariantDerivativeWithin C (F.bundle.proj ∘ c) (fun s => frameColumn F (c s) j) J t =
      evaluateFrame F (c t) (fun i => localConnectionMatrix F C e ⟨c t, hp⟩ v i j) := by
  letI := F.topology
  intro c J t ht hJ hp v hv j hs
  rw [curveDerivativeFrameColumn F C e ht hJ hp hv j hs]
  let p : ↥(F.bundle.proj ⁻¹' U) := ⟨c t, hp⟩
  let a := frameCoordinates F e p
  rw [evaluateFrame_eq_mulVec F e p]
  apply congrArg ((e.basis ⟨F.bundle.proj (c t), hp⟩).equivFun.symm : Euclidean r → _)
  have ha : a * aᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp (frameCoordinates_orthogonal F e he p)
  have hM : localConnectionMatrix F C e p v =
      aᵀ * connectionMatrix C e ⟨F.bundle.proj (c t), hp⟩
        (projectionDifferential F (c t) v) * a + aᵀ * frameCoordinateDerivative F e p v :=
    localConnectionMatrix_apply F C e p v
  have hmul : a * localConnectionMatrix F C e p v =
      connectionMatrix C e ⟨F.bundle.proj (c t), hp⟩ (projectionDifferential F (c t) v) * a +
        frameCoordinateDerivative F e p v := by
    rw [hM, mul_add]
    simp only [← Matrix.mul_assoc, ha, one_mul]
  funext i
  rw [show (a *ᵥ fun k => localConnectionMatrix F C e p v k j) i =
      (a * localConnectionMatrix F C e p v) i j by rfl, hmul]
  simp only [Matrix.add_apply]
  exact add_comm _ _

/-- Agreement of the local expressions follows from the intrinsic curve
derivative and holds even for a tangent direction at a boundary point. -/
theorem localConnectionMatrix_eq_of_overlap (C : Connection B)
    {U W : Set M} {hU : IsOpen U} {hW : IsOpen W}
    (e : LocalFrame B U hU) (f : LocalFrame B W hW)
    (he : ∀ x : U, ∀ i j, g.form x.val (e.basis x i) (e.basis x j) =
      if i = j then 1 else 0)
    (hf : ∀ x : W, ∀ i j, g.form x.val (f.basis x i) (f.basis x j) =
      if i = j then 1 else 0) :
    letI := F.topology
    ∀ (p : P) (hp : F.bundle.proj p ∈ U) (hq : F.bundle.proj p ∈ W)
      (v : TangentSpace F.bundle.totalManifold p),
        (∀ i j, VectorSmoothAt F.bundle.totalManifold.smoothStructure.val
          (totalize (fun q => frameCoordinates F e q i j)) p) →
        (∀ i j, VectorSmoothAt F.bundle.totalManifold.smoothStructure.val
          (totalize (fun q => frameCoordinates F f q i j)) p) →
        localConnectionMatrix F C e ⟨p, hp⟩ v = localConnectionMatrix F C f ⟨p, hq⟩ v := by
  letI := F.topology
  intro p hp hq v hse hsf
  obtain ⟨c, J, h, ht, hJ, hv⟩ := withinVelocity_exists F.bundle.totalManifold p v
  subst p
  ext i j
  have heq := (curveDerivative_eq_localConnectionMatrix F C e he ht hJ hp hv j
    (fun i => hse i j)).symm.trans
      (curveDerivative_eq_localConnectionMatrix F C f hf ht hJ hq hv j (fun i => hsf i j))
  simp only [← evaluatedMetricFrame_apply] at heq
  exact congrFun ((evaluatedMetricFrame F (c 0)).val.injective heq) i

open Specs.Geo0702.Holonomy.FrameConnectionForm (exists_chartFrame chartAt chartAt_frame)

abbrev matrixConnectionForm := @Specs.Geo0702.Holonomy.FrameConnectionForm.matrixConnectionFormValue
open private restrictLocalFrame from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames

theorem frameCoordinates_smoothAt (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val
    (fun k => A k i j) h) {U : Set M} {hU : IsOpen U} (e : LocalFrame B U hU) :
    letI := F.topology
    ∀ (p : ↥(F.bundle.proj ⁻¹' U)) i j, VectorSmoothAt F.bundle.totalManifold.smoothStructure.val
      (totalize (fun q => frameCoordinates F e q i j)) p.val := by
  letI := F.topology
  intro p i j
  have hp := (exists_chartFrame F p.val).choose_spec
  let c := chartAt F p.val
  let b := chartAt_frame F p.val
  let W := U ∩ c.baseSet
  have hW : IsOpen W := hU.inter c.isOpen_baseSet
  let e' : LocalFrame B W hW := restrictLocalFrame e inter_subset_left
  let b' : LocalFrame B W hW := restrictLocalFrame b inter_subset_right
  have hpx : F.bundle.proj p.val ∈ W := ⟨p.property, hp.2.1⟩
  let T (k : Fin r) : M → ℝ := totalize (fun x : W => localTransition e' b' x i k)
  let a (k : Fin r) : P → ℝ := totalize (fun q => frameCoordinates F b q k j)
  have hT (k : Fin r) : VectorSmoothAt S.smoothStructure.val (T k) (F.bundle.proj p.val) :=
    VectorSmoothAt.totalize hW
      (P202.Geometry.ConnectionForms.localTransition_smooth B e' b' i k ⟨_, hpx⟩)
  have ha (k : Fin r) : VectorSmoothAt F.bundle.totalManifold.smoothStructure.val
      (a k) p.val :=
    frameCoordinates_smoothAt_of_chart F hA c hp.1 b hp.2.2.choose_spec ⟨p.val, hp.2.1⟩ k j
  have hProd (k : Fin r) : VectorSmoothAt F.bundle.totalManifold.smoothStructure.val
      (fun q => T k (F.bundle.proj q) * a k q) p.val :=
    (((hT k).comp S.smoothStructure.property.1.1 (F.bundle.smooth_proj p.val)).prod
      (ha k)).postcomp (contDiff_fst.mul contDiff_snd)
  apply (VectorSmoothAt.sum hProd).congr
  filter_upwards [(hW.preimage F.bundle.continuous_proj).mem_nhds hpx] with q hq
  have hx : F.bundle.proj q ∈ W := hq
  have hc (k : Fin r) : T k (F.bundle.proj q) = localTransition e' b' ⟨_, hx⟩ i k :=
    totalize_of_mem _ _ hx
  have hb (k : Fin r) : a k q = frameCoordinates F b ⟨q, hx.2⟩ k j := totalize_of_mem (U := F.bundle.proj ⁻¹' c.baseSet)
    (fun y => frameCoordinates F b y k j) q hx.2
  rw [totalize_of_mem (U := F.bundle.proj ⁻¹' U) _ q hx.1]
  simp only [hc, hb]
  exact (P202.Geometry.ConnectionForms.local_coefficient_change B e' b'
    ⟨_, hx⟩ (frameColumn F q j) i).symm

theorem matrixConnectionForm_skew (C : Connection B)
    (hC : _root_.Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h) :
    letI := F.topology
    ∀ (p : P) (v : TangentSpace F.bundle.totalManifold p),
      (matrixConnectionForm F C p v)ᵀ = -matrixConnectionForm F C p v := by
  letI := F.topology
  intro p v
  have h := (exists_chartFrame F p).choose_spec
  exact localConnectionMatrix_skew F C hC (chartAt_frame F p)
    (chartFrame_orthonormal F (chartAt F p) _ h.2.2.choose_spec)
    ⟨p, h.2.1⟩ v
    (frameCoordinates_smoothAt_of_chart F hA (chartAt F p) h.1 (chartAt_frame F p)
      h.2.2.choose_spec ⟨p, h.2.1⟩)

private theorem matrixConnectionForm_eq_local_of_smooth (C : Connection B)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h)
    {U : Set M} {hU : IsOpen U} (e : LocalFrame B U hU)
    (he : ∀ x : U, ∀ i j, g.form x.val (e.basis x i) (e.basis x j) =
      if i = j then 1 else 0) :
    letI := F.topology
    ∀ (p : ↥(F.bundle.proj ⁻¹' U)) (v : TangentSpace F.bundle.totalManifold p.val),
      (∀ i j, VectorSmoothAt F.bundle.totalManifold.smoothStructure.val
        (totalize (fun q => frameCoordinates F e q i j)) p.val) →
      matrixConnectionForm F C p.val v = localConnectionMatrix F C e p v := by
  letI := F.topology
  intro p v hs
  have h := (exists_chartFrame F p.val).choose_spec
  exact localConnectionMatrix_eq_of_overlap F C (chartAt_frame F p.val) e
    (chartFrame_orthonormal F (chartAt F p.val) _ h.2.2.choose_spec) he
    p.val h.2.1 p.property v
    (frameCoordinates_smoothAt_of_chart F hA (chartAt F p.val) h.1 (chartAt_frame F p.val)
      h.2.2.choose_spec ⟨p.val, h.2.1⟩) hs

theorem matrixConnectionForm_eq_local (C : Connection B)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h)
    {U : Set M} {hU : IsOpen U} (e : LocalFrame B U hU)
    (he : ∀ x : U, ∀ i j, g.form x.val (e.basis x i) (e.basis x j) =
      if i = j then 1 else 0) :
    letI := F.topology
    ∀ (p : ↥(F.bundle.proj ⁻¹' U)) (v : TangentSpace F.bundle.totalManifold p.val),
      matrixConnectionForm F C p.val v =
        (frameCoordinates F e p)ᵀ * connectionMatrix C e
          ⟨F.bundle.proj p.val, p.property⟩ (projectionDifferential F p.val v) *
          frameCoordinates F e p + (frameCoordinates F e p)ᵀ * frameCoordinateDerivative F e p v := by
  letI := F.topology
  intro p v
  exact (matrixConnectionForm_eq_local_of_smooth F C hA e he p v
    (frameCoordinates_smoothAt F hA e p)).trans (localConnectionMatrix_apply F C e p v)

theorem matrixConnectionForm_curve (C : Connection B)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h) :
    letI := F.topology
    ∀ {c : ℝ → P} {J : Set ℝ} {t : ℝ}, t ∈ J → UniqueDiffWithinAt ℝ J t →
      ∀ {v : TangentSpace F.bundle.totalManifold (c t)},
        HasVelocityWithinAt F.bundle.totalManifold c J t v →
        ∀ j : Fin r,
          covariantDerivativeWithin C (fun s => F.bundle.proj (c s))
            (fun s => frameColumn F (c s) j) J t =
          evaluateFrame F (c t) (fun i => matrixConnectionForm F C (c t) v i j) := by
  letI := F.topology
  intro c J t ht hJ v hv j
  let p := c t
  have h := (exists_chartFrame F p).choose_spec
  exact curveDerivative_eq_localConnectionMatrix F C (chartAt_frame F p)
    (chartFrame_orthonormal F (chartAt F p) _ h.2.2.choose_spec)
    ht hJ h.2.1 hv j (fun i =>
      frameCoordinates_smoothAt_of_chart F hA (chartAt F p) h.1 (chartAt_frame F p)
        h.2.2.choose_spec ⟨p, h.2.1⟩ i j)

theorem matrixConnectionForm_smoothEval (C : Connection B)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h) :
    letI := F.topology
    ∀ (X : Field F.bundle.totalManifold) (p : P) (i j : Fin r),
      VectorSmoothAt F.bundle.totalManifold.smoothStructure.val
        (fun q => matrixConnectionForm F C q (X.val q) i j) p := by
  letI := F.topology
  intro X p i j
  let c := chartAt F p
  let e := chartAt_frame F p
  let V := F.bundle.proj ⁻¹' c.baseSet
  have h := (exists_chartFrame F p).choose_spec
  have he := chartFrame_orthonormal F c e h.2.2.choose_spec
  let a (i j : Fin r) : P → ℝ := totalize (fun q : V => frameCoordinates F e q i j)
  let da (i j : Fin r) : P → ℝ := fun q => scalarDerivative F.bundle.totalManifold
    (a i j) q (X.val q)
  let α (i j : Fin r) : (p : M) → Module.Dual ℝ (TangentSpace S p) :=
    SmoothManifolds.SectionExtension.totalSection
      (E := fun p => Module.Dual ℝ (TangentSpace S p))
      (fun q : c.baseSet => connectionForm C e q i j)
  let γ (i j : Fin r) : P → ℝ := fun q => α i j (F.bundle.proj q)
    (projectionDifferential F q (X.val q))
  let T := F.bundle.totalManifold
  have ha (i j : Fin r) : VectorSmoothAt T.smoothStructure.val (a i j) p :=
    frameCoordinates_smoothAt F hA e ⟨p, h.2.1⟩ i j
  have hda (i j : Fin r) : VectorSmoothAt T.smoothStructure.val (da i j) p :=
    scalarDerivative_field_smoothAt _ p (ha i j) X
  let K : SmoothManifolds.BundleOperationsData.CotangentBundle S := {
    tangent := P202.MetricData.tangentStructure S
    realization := P202.MetricData.tangentRealization S
    dual := cotangentDual S }
  have hγ (i j : Fin r) : VectorSmoothAt T.smoothStructure.val (γ i j) p := by
    apply SmoothManifolds.Covectors.evaluation_smoothAt T K F.bundle.proj
      (fun q => α i j (F.bundle.proj q))
      (fun q => projectionDifferential F q (X.val q)) p F.bundle.smooth_proj
    · exact SmoothManifolds.manifoldContDiffAt_comp S.smoothStructure.property.1.1
        (F.bundle.smooth_proj p)
        (P202.Geometry.ConnectionForms.connectionForm_smooth B C c.isOpen_baseSet e i j
          (F.bundle.proj p) h.2.1)
    · exact P202.Geometry.PullbackConnections.differential_field_smooth F.bundle.proj
        F.bundle.smooth_proj X p
  have mulSmooth {f g : P → ℝ} (hf : VectorSmoothAt T.smoothStructure.val f p)
      (hg : VectorSmoothAt T.smoothStructure.val g p) :
      VectorSmoothAt T.smoothStructure.val (fun q => f q * g q) p :=
    (hf.prod hg).postcomp (contDiff_fst.mul contDiff_snd)
  have hprod : VectorSmoothAt T.smoothStructure.val
      (fun q => (∑ k, (∑ l, a l i q * γ l k q) * a k j q) +
        ∑ k, a k i q * da k j q) p :=
    ((VectorSmoothAt.sum (fun k => mulSmooth (VectorSmoothAt.sum
      (fun l => mulSmooth (ha l i) (hγ l k))) (ha k j))).prod
      (VectorSmoothAt.sum (fun k => mulSmooth (ha k i) (hda k j)))).postcomp
      (contDiff_fst.add contDiff_snd)
  apply hprod.congr
  filter_upwards [(c.isOpen_baseSet.preimage F.bundle.continuous_proj).mem_nhds h.2.1]
    with q hq
  have hq' : F.bundle.proj q ∈ c.baseSet := hq
  rw [matrixConnectionForm_eq_local_of_smooth F C hA e he ⟨q, hq'⟩ (X.val q)
    (frameCoordinates_smoothAt F hA e ⟨q, hq'⟩), localConnectionMatrix_apply]
  have hqa (i j : Fin r) : a i j q = frameCoordinates F e ⟨q, hq'⟩ i j :=
    totalize_of_mem (U := V) _ q hq
  have hqγ (i j : Fin r) : γ i j q =
      connectionMatrix C e ⟨F.bundle.proj q, hq'⟩ (projectionDifferential F q (X.val q)) i j := by
    unfold γ α connectionMatrix
    rw [SmoothManifolds.SectionExtension.totalSection_of_mem _ _ hq']
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, hqa, hqγ]
  rfl

open _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.CovectorData
open Specs.Geo0702.Core.Principal (PrincipalForm PrincipalLieAlgebra principalLieCoordinates
  principalFormEval)
open Specs.Geo0702.Core.OrthogonalGroup (Skew)
open Specs.Geo0702.Euler.ExteriorCalculus (cotangentValue formBundleValue canonicalCalculusValue)

private def skewMatrixConnectionForm (C : Connection B)
    (hC : _root_.Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h)
    (p : P) :
    letI := F.topology
    TangentSpace F.bundle.totalManifold p →ₗ[ℝ] Skew r :=
  (matrixConnectionForm F C p).codRestrict (LieAlgebra.Orthogonal.so (Fin r) ℝ).toSubmodule
    (fun v => (LieAlgebra.Orthogonal.mem_so (Fin r) ℝ _).mpr
      (matrixConnectionForm_skew F C hC hA p v))

set_option maxHeartbeats 1000000 in
/-- The smooth Lie-algebra valued one-form, given the identification of the
group tangent space with the skew matrices. -/
def framePrincipalForm (C : Connection B)
    (hC : _root_.Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h)
    (J : PrincipalLieAlgebra L ≃ₗ[ℝ] Skew r) :
    letI := F.topology
    PrincipalForm F.bundle 1 := by
  letI := F.topology
  let T := F.bundle.totalManifold
  intro k
  let ℓ : Skew r →ₗ[ℝ] ℝ := (LinearMap.proj k).comp
    ((principalLieCoordinates L).toLinearMap.comp J.symm.toLinearMap)
  let W := skewMatrixConnectionForm F C hC hA
  let α (p : P) := ℓ.comp (W p)
  have hα : IsOneForm (cotangentValue T) α := by
    apply oneForm_of_smoothEvaluations
    intro X p
    obtain ⟨ℓ', hℓ'⟩ := LinearMap.exists_extend ℓ
    have hs : VectorSmoothAt T.smoothStructure.val
        (fun q => matrixConnectionForm F C q (X.val q)) p :=
      VectorSmoothAt.pi (fun i => VectorSmoothAt.pi
        (matrixConnectionForm_smoothEval F C hA X p i))
    apply (hs.postcomp ℓ'.toContinuousLinearMap.contDiff).congr
    exact Eventually.of_forall (fun q => LinearMap.congr_fun hℓ' (W q (X.val q)))
  refine ⟨fun p => (exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TangentSpace T p))).symm
    (α p), ?_⟩
  exact ((canonicalCalculusValue T).val.mem_forms 1 _).mpr
    (SmoothManifolds.ExteriorDerivativeResults.oneForm_isForm
      (cotangentValue T) (formBundleValue T 1) α hα)

set_option maxHeartbeats 1000000 in
theorem framePrincipalForm_eval (C : Connection B)
    (hC : _root_.Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h)
    (J : PrincipalLieAlgebra L ≃ₗ[ℝ] Skew r) :
    letI := F.topology
    ∀ (p : P) (v : TangentSpace F.bundle.totalManifold p),
      (J (principalFormEval F.bundle (framePrincipalForm F C hC hA J) p (fun _ => v)) : Mat r) =
        matrixConnectionForm F C p v := by
  letI := F.topology
  intro p v
  have h : (fun i => _root_.SmoothManifolds.ExteriorData.evaluate
      (TangentSpace F.bundle.totalManifold p) 1
        ((framePrincipalForm F C hC hA J i).val p) (fun _ => v)) =
      principalLieCoordinates L (J.symm (skewMatrixConnectionForm F C hC hA p v)) := by
    funext i
    rw [SmoothManifolds.CartanResults.evaluate_degree_one]
    change exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TangentSpace F.bundle.totalManifold p))
      ((exteriorPower.oneEquiv ℝ (Module.Dual ℝ
        (TangentSpace F.bundle.totalManifold p))).symm _) v = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  change (J ((principalLieCoordinates L).symm (fun i =>
      _root_.SmoothManifolds.ExteriorData.evaluate (TangentSpace F.bundle.totalManifold p) 1
        ((framePrincipalForm F C hC hA J i).val p) (fun _ => v))) : Mat r) = _
  rw [h, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  rfl

theorem matrixConnectionForm_natural (C : Connection B)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h)
    {G' : Type u} [Group G'] [TopologicalSpace G']
    {L' : SmoothManifold (dim r) .euclidean G'} {H' : LieGroupStructure L'}
    {A' : G' → Mat r} {carrier' : FrameTotal g → Prop}
    (F' : FramePrincipal A' g carrier' L' H')
    (hA' : ∀ h i j, VectorSmoothAt L'.smoothStructure.val (fun k => A' k i j) h)
    (f : {p : FrameTotal g // carrier' p} → P) (hframe : ∀ p, (f p).val = p.val) :
    letI := F.topology
    letI := F'.topology
    ∀ (hf : IsSmoothMap F'.bundle.totalManifold F.bundle.totalManifold f) (p)
      (v : TangentSpace F'.bundle.totalManifold p),
    matrixConnectionForm F C (f p) (differential F'.bundle.totalManifold
      F.bundle.totalManifold f hf p v) = matrixConnectionForm F' C p v := by
  letI := F.topology
  letI := F'.topology
  intro hf p v
  obtain ⟨c, J, hp, ht, hJ, hv⟩ := withinVelocity_exists F'.bundle.totalManifold p v
  subst p
  let c' := f ∘ c
  have hπ (s : ℝ) : F.bundle.proj (c' s) = F'.bundle.proj (c s) :=
    (F.projection (c' s)).trans ((congrArg Sigma.fst (hframe (c s))).trans
      (F'.projection (c s)).symm)
  have hev (s : ℝ) (z : Euclidean r) :
      cast (congrArg E (hπ s)) (evaluateFrame F (c' s) z) = evaluateFrame F' (c s) z := by
    have hval {q q' : FrameTotal g} (h : q = q') : HEq (q.2.val z) (q'.2.val z) := by
      cases h
      rfl
    unfold evaluateFrame
    apply eq_of_heq
    exact (cast_heq _ _).trans ((cast_heq _ _).trans
      ((hval (hframe (c s))).trans (cast_heq _ _).symm))
  have rebase {γ η : ℝ → M} (h : γ = η)
      (s : (t : ℝ) → E (γ t)) (s' : (t : ℝ) → E (η t))
      (hs : ∀ t, cast (congrArg E (congrFun h t)) (s t) = s' t) :
      cast (congrArg E (congrFun h 0)) (covariantDerivativeWithin C γ s J 0) =
        covariantDerivativeWithin C η s' J 0 := by
    cases h
    have he : s = s' := funext hs
    cases he
    rfl
  ext i j
  have hD := matrixConnectionForm_curve F C hA ht hJ (withinVelocity_comp hf ht hv) j
  have hD' := matrixConnectionForm_curve F' C hA' ht hJ hv j
  have hconn := rebase (funext hπ) (fun s => frameColumn F (c' s) j)
    (fun s => frameColumn F' (c s) j) (fun s => hev s (Pi.single j 1))
  rw [hD, hD', hev] at hconn
  simp only [← evaluatedMetricFrame_apply] at hconn
  exact congrFun ((evaluatedMetricFrame F' (c 0)).val.injective hconn) i

end Curves


section Reproduction

open Specs.Geo0702.Holonomy.FrameConnectionForm (exists_chartFrame chartAt chartAt_frame)

open _root_.SmoothManifolds.LieBracketData
open _root_.SmoothManifolds.FrameData (VectorSmoothAt totalize totalize_of_mem)
open Geo0702.FrameData
open Specs.Geo0702.Core.Frames (FramePrincipal)
open Specs.Geo0702.Core.OrthogonalGroup (Mat dim Skew)
open Specs.Geo0702.Core.Principal
open private smooth_orbit smooth_rightAction castTangent from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal
open P202.Geometry.ScalarCalculus (scalarDerivative_congr vectorSmooth_mul)
open scoped ContDiff Matrix.Norms.Elementwise

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {G : Type u} [Group G] [TopologicalSpace G]
  {L : SmoothManifold (dim r) .euclidean G} {H : LieGroupStructure L}
  {A : G → Mat r} {carrier : FrameTotal g → Prop}
  (F : FramePrincipal A g carrier L H)

local notation "P" => {p : FrameTotal g // carrier p}

theorem matrixConnectionForm_reproduces (C : Connection B)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h) :
    letI := F.topology
    ∀ (p : P) (ξ : PrincipalLieAlgebra L),
      matrixConnectionForm F C p (principalFundamental F.bundle p ξ) =
        fun i j => scalarDerivative L (fun h => A h i j) 1 ξ := by
  letI := F.topology
  intro p ξ
  let T := F.bundle.totalManifold
  let e := chartAt_frame F p
  let c := chartAt F p
  let U := c.baseSet
  let V := F.bundle.proj ⁻¹' U
  have hp : F.bundle.proj p ∈ U := (exists_chartFrame F p).choose_spec.2.1
  let p' : V := ⟨p, hp⟩
  let a := frameCoordinates F e p'
  let v := principalFundamental F.bundle p ξ
  let f : G → P := fun h => F.bundle.action.act p h
  let b (q : P) : Mat r := fun i j => totalize (fun x : V => frameCoordinates F e x i j) q
  have hπ : projectionDifferential F p v = 0 :=
    principalFundamental_differential_zero F.bundle p ξ
  have hok : ∀ h, f h ∈ V := fun h => by
    change F.bundle.proj (F.bundle.action.act p h) ∈ U
    rwa [F.bundle.proj_act]
  have hmul (h : G) : b (f h) = a * A h := by
    ext i j
    change totalize (fun q : V => frameCoordinates F e q i j) (f h) = _
    rw [totalize_of_mem _ _ (hok h)]
    exact congrFun (congrFun (frameCoordinates_rightAction F e p' h) i) j
  have hDer (i j : Fin r) : frameCoordinateDerivative F e p' v i j =
      scalarDerivative L (fun h => (a * A h) i j) 1 ξ := by
    have eq0 : f 1 = p := F.bundle.action.act_one p
    let f₀ (x : P) := b x i j
    have hs (q : P) (hq : q ∈ V) :
        VectorSmoothAt T.smoothStructure.val f₀ q :=
      frameCoordinates_smoothAt F hA e ⟨q, hq⟩ i j
    have chain {q : P} (hq : f 1 = q) (hv : q ∈ V) :
        scalarDerivative T f₀ q
          (castTangent (T := T) hq (differential L T f (smooth_orbit F.bundle p) 1 ξ)) =
        scalarDerivative L (fun h => f₀ (f h)) 1 ξ := by
      subst q
      exact (P202.Geometry.PullbackConnections.scalar_chain_local f (smooth_orbit F.bundle p)
        f₀ 1 ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr (hs _ hv)) ξ).symm
    have hd := chain eq0 hp
    rw [show (fun h => f₀ (f h)) = (fun h => (a * A h) i j) from
      funext (fun h => congrFun (congrFun (hmul h) i) j)] at hd
    exact hd
  have hh : frameCoordinateDerivative F e p' v =
      a * Matrix.of (fun i j : Fin r => scalarDerivative L (fun h => A h i j) 1 ξ) := by
    ext i j
    rw [hDer, scalarDerivative_matrix_mul (fun _ => a) A
      (fun i j => VectorSmoothAt.const _ _ _) (hA 1)]
    have hz : Matrix.of (fun k l : Fin r => scalarDerivative L (fun _ => a k l) 1 ξ) = 0 := by
      funext k l
      exact scalarDerivative_eq_zero_of_eventually_const _ _ _ Filter.EventuallyEq.rfl ξ
    rw [hz, zero_mul, add_zero]
  rw [matrixConnectionForm_eq_local_of_smooth F C hA e
    (chartFrame_orthonormal F c e (exists_chartFrame F p).choose_spec.2.2.choose_spec)
    p' v (frameCoordinates_smoothAt F hA e p'), localConnectionMatrix_apply]
  change aᵀ * connectionMatrix C e ⟨F.bundle.proj p, hp⟩
    (projectionDifferential F p v) * a + aᵀ * frameCoordinateDerivative F e p' v = _
  have hzero : connectionMatrix C e ⟨F.bundle.proj p, hp⟩ 0 = 0 := by
    ext i j
    exact (connectionForm C e ⟨F.bundle.proj p, hp⟩ i j).map_zero
  have ha : aᵀ * a = 1 :=
    (mem_orthogonalGroup_iff' (Fin r) ℝ).mp
      (frameCoordinates_orthogonal F e (chartFrame_orthonormal F c e
        (exists_chartFrame F p).choose_spec.2.2.choose_spec) p')
  rw [hπ, hzero, hh, mul_zero, zero_mul, zero_add, ← Matrix.mul_assoc, ha, one_mul]
  rfl

theorem framePrincipalForm_reproduces (C : Connection B)
    (hC : _root_.Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h)
    (J : PrincipalLieAlgebra L ≃ₗ[ℝ] Skew r)
    (hJ : ∀ ξ i j, (J ξ : Mat r) i j = scalarDerivative L (fun h => A h i j) 1 ξ) :
    letI := F.topology
    ∀ (p : P) (ξ : PrincipalLieAlgebra L),
      principalFormEval F.bundle (framePrincipalForm F C hC hA J) p
        (fun _ => principalFundamental F.bundle p ξ) = ξ := by
  letI := F.topology
  intro p ξ
  apply J.injective
  apply Subtype.ext
  rw [framePrincipalForm_eval, matrixConnectionForm_reproduces F C hA]
  exact Matrix.ext (fun i j => (hJ ξ i j).symm)

theorem matrixConnectionForm_rightAction (C : Connection B)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h) :
    letI := F.topology
    ∀ (p : P) (h : G) (v : TangentSpace F.bundle.totalManifold p),
      matrixConnectionForm F C (F.bundle.action.act p h)
        (principalRightDifferential F.bundle h p v) =
      (A h)ᵀ * matrixConnectionForm F C p v * A h := by
  letI := F.topology
  intro p h v
  let T := F.bundle.totalManifold
  let e := chartAt_frame F p
  let c := chartAt F p
  let U := c.baseSet
  let V := F.bundle.proj ⁻¹' U
  have hp : F.bundle.proj p ∈ U := (exists_chartFrame F p).choose_spec.2.1
  let f : P → P := fun q => F.bundle.action.act q h
  have hbase (q : P) : F.bundle.proj (f q) = F.bundle.proj q := F.bundle.proj_act q h
  have hv (q : P) (hq : q ∈ V) : f q ∈ V := by
    change F.bundle.proj (f q) ∈ U
    rw [hbase]
    exact hq
  let p' : V := ⟨p, hp⟩
  let p'' : V := ⟨f p, hv p hp⟩
  let a := frameCoordinates F e p'
  let w := principalRightDifferential F.bundle h p v
  let b (q : P) : Mat r := fun i j => totalize (fun x : V => frameCoordinates F e x i j) q
  have ha : frameCoordinates F e p'' = a * A h :=
    frameCoordinates_rightAction F e p' h
  have hD : frameCoordinateDerivative F e p'' w = frameCoordinateDerivative F e p' v * A h := by
    ext i j
    have hs (k l : Fin r) : VectorSmoothAt T.smoothStructure.val (fun q => b q k l) p :=
      frameCoordinates_smoothAt F hA e p' k l
    have hs' : VectorSmoothAt T.smoothStructure.val (fun q => b q i j) (f p) :=
      frameCoordinates_smoothAt F hA e p'' i j
    have hcomp := P202.Geometry.PullbackConnections.scalar_chain_local f
      (smooth_rightAction F.bundle h) (fun q => b q i j) p
      ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr hs') v
    change scalarDerivative T (fun q => b (f q) i j) p v =
      frameCoordinateDerivative F e p'' w i j at hcomp
    rw [← hcomp]
    have hf : (fun q => (b q * A h) i j) =ᶠ[𝓝 p] fun q => b (f q) i j := by
      filter_upwards [(c.isOpen_baseSet.preimage F.bundle.continuous_proj).mem_nhds hp] with q hq
      have h₁ : b q = frameCoordinates F e ⟨q, hq⟩ := by
        ext k l
        exact totalize_of_mem (fun x : V => frameCoordinates F e x k l) q hq
      have h₂ : b (f q) = frameCoordinates F e ⟨f q, hv q hq⟩ := by
        ext k l
        exact totalize_of_mem (fun x : V => frameCoordinates F e x k l) (f q) (hv q hq)
      rw [h₁, h₂, frameCoordinates_rightAction F e ⟨q, hq⟩ h]
    have hm : VectorSmoothAt T.smoothStructure.val (fun q => (b q * A h) i j) p :=
      VectorSmoothAt.sum (fun k => vectorSmooth_mul (hs i k)
        (VectorSmoothAt.const _ (A h k j) _))
    rw [← scalarDerivative_congr hm hf v, scalarDerivative_matrix_mul b (fun _ => A h)
      hs (fun k l => VectorSmoothAt.const _ _ _)]
    have hz : Matrix.of (fun k l : Fin r => scalarDerivative T (fun _ => A h k l) p v) = 0 := by
      ext k l
      exact scalarDerivative_eq_zero_of_eventually_const _ _ _ Filter.EventuallyEq.rfl v
    rw [hz, mul_zero, zero_add]
    rfl
  have hproj : hbase p ▸ projectionDifferential F (f p) w = projectionDifferential F p v :=
    principalRightDifferential_projects F.bundle p h v
  have hCproj : connectionMatrix C e ⟨F.bundle.proj (f p), p''.property⟩
      (projectionDifferential F (f p) w) =
    connectionMatrix C e ⟨F.bundle.proj p, hp⟩ (projectionDifferential F p v) := by
    have transport {x y : M} (h : x = y) (hx : x ∈ U) (hy : y ∈ U)
        (z : TangentSpace S x) : connectionMatrix C e ⟨x, hx⟩ z =
          connectionMatrix C e ⟨y, hy⟩ (h ▸ z : TangentSpace S y) := by
      cases h
      rfl
    exact (transport (hbase p) p''.property hp _).trans (congrArg _ hproj)
  have he := chartFrame_orthonormal F c e (exists_chartFrame F p).choose_spec.2.2.choose_spec
  rw [matrixConnectionForm_eq_local_of_smooth F C hA e he p'' w (frameCoordinates_smoothAt F hA e p''),
    matrixConnectionForm_eq_local_of_smooth F C hA e he p' v (frameCoordinates_smoothAt F hA e p'),
    localConnectionMatrix_apply, localConnectionMatrix_apply]
  change (frameCoordinates F e p'')ᵀ * _ * frameCoordinates F e p'' +
    (frameCoordinates F e p'')ᵀ * frameCoordinateDerivative F e p'' w =
    (A h)ᵀ * (aᵀ * _ * a + aᵀ * frameCoordinateDerivative F e p' v) * A h
  rw [hCproj, ha, hD, Matrix.transpose_mul, mul_add, add_mul]
  simp only [Matrix.mul_assoc]
  rfl

open private smooth_conjugation from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal

theorem lieMatrix_adjoint
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h)
    (hMul : ∀ x y, A (x * y) = A x * A y)
    (J : PrincipalLieAlgebra L ≃ₗ[ℝ] Skew r)
    (hJ : ∀ ξ i j, (J ξ : Mat r) i j = scalarDerivative L (fun h => A h i j) 1 ξ)
    (k : G) (ξ : PrincipalLieAlgebra L) :
    (J (principalAdjoint H k ξ) : Mat r) = A k * (J ξ : Mat r) * A k⁻¹ := by
  let f : G → G := fun x => k * x * k⁻¹
  let Lf := differential L L f (smooth_conjugation H k) 1
  have eq0 : f 1 = 1 := by simp [f]
  ext i j
  rw [hJ]
  have hchain {z : G} (hz : f 1 = z) :
      scalarDerivative L (fun x => A x i j) z (castTangent (T := L) hz (Lf ξ)) =
        scalarDerivative L (fun x => A (f x) i j) 1 ξ := by
    subst z
    exact (P202.Geometry.PullbackConnections.scalar_chain_local f (smooth_conjugation H k)
      (fun x => A x i j) 1 ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
        (hA _ i j)) ξ).symm
  change scalarDerivative L (fun x => A x i j) 1 (castTangent (T := L) eq0 (Lf ξ)) = _
  rw [hchain eq0]
  have hfun : (fun x => A (f x) i j) = fun x => ((A k * A x) * A k⁻¹) i j := by
    funext x
    simp only [f, hMul]
  rw [hfun]
  have hSmooth (i j : Fin r) :
      VectorSmoothAt L.smoothStructure.val (fun x => (A k * A x) i j) 1 :=
    VectorSmoothAt.sum (fun l => vectorSmooth_mul (VectorSmoothAt.const _ _ _) (hA 1 l j))
  have hzero (q : Mat r) :
      Matrix.of (fun i j : Fin r => scalarDerivative L (fun _ => q i j) 1 ξ) = 0 := by
    ext i j
    exact scalarDerivative_eq_zero_of_eventually_const _ _ _ Filter.EventuallyEq.rfl ξ
  have hInner : Matrix.of (fun i j : Fin r =>
      scalarDerivative L (fun x => (A k * A x) i j) 1 ξ) = A k * (J ξ : Mat r) := by
    ext i j
    simp only [Matrix.of_apply]
    rw [scalarDerivative_matrix_mul (fun _ => A k) A
      (fun _ _ => VectorSmoothAt.const _ _ _) (hA 1), hzero, zero_mul, add_zero]
    have hEq : Matrix.of (fun i j : Fin r =>
        scalarDerivative L (fun x => A x i j) 1 ξ) = (J ξ : Mat r) :=
      Matrix.ext (fun i j => (hJ ξ i j).symm)
    rw [hEq]
  rw [scalarDerivative_matrix_mul (fun x => A k * A x) (fun _ => A k⁻¹)
    hSmooth (fun _ _ => VectorSmoothAt.const _ _ _), hzero, mul_zero, zero_add, hInner]

theorem framePrincipalForm_equivariant (C : Connection B)
    (hC : _root_.Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h)
    (hMul : ∀ x y, A (x * y) = A x * A y)
    (hInv : ∀ h, A h⁻¹ = (A h)ᵀ)
    (J : PrincipalLieAlgebra L ≃ₗ[ℝ] Skew r)
    (hJ : ∀ ξ i j, (J ξ : Mat r) i j = scalarDerivative L (fun h => A h i j) 1 ξ) :
    letI := F.topology
    ∀ (p : P) (h : G) (v : TangentSpace F.bundle.totalManifold p),
      principalFormEval F.bundle (framePrincipalForm F C hC hA J) (F.bundle.action.act p h)
        (fun _ => principalRightDifferential F.bundle h p v) =
      principalAdjoint H h⁻¹
        (principalFormEval F.bundle (framePrincipalForm F C hC hA J) p (fun _ => v)) := by
  letI := F.topology
  intro p h v
  apply J.injective
  apply Subtype.ext
  rw [framePrincipalForm_eval, lieMatrix_adjoint hA hMul J hJ, framePrincipalForm_eval,
    inv_inv, hInv, matrixConnectionForm_rightAction F C hA]

/-- The metric connection on the frame principal bundle for a faithful
orthogonal matrix realization of its group tangent space. -/
def framePrincipalConnection (C : Connection B)
    (hC : _root_.Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h)
    (hMul : ∀ x y, A (x * y) = A x * A y) (hInv : ∀ h, A h⁻¹ = (A h)ᵀ)
    (J : PrincipalLieAlgebra L ≃ₗ[ℝ] Skew r)
    (hJ : ∀ ξ i j, (J ξ : Mat r) i j = scalarDerivative L (fun h => A h i j) 1 ξ) :
    letI := F.topology
    PrincipalConnection F.bundle :=
  letI := F.topology
  ⟨framePrincipalForm F C hC hA J, framePrincipalForm_reproduces F C hC hA J hJ,
    framePrincipalForm_equivariant F C hC hA hMul hInv J hJ⟩



theorem framePrincipalConnection_smoothEval (C : Connection B)
    (hC : _root_.Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h)
    (hMul : ∀ x y, A (x * y) = A x * A y) (hInv : ∀ h, A h⁻¹ = (A h)ᵀ)
    (J : PrincipalLieAlgebra L ≃ₗ[ℝ] Skew r)
    (hJ : ∀ ξ i j, (J ξ : Mat r) i j = scalarDerivative L (fun h => A h i j) 1 ξ) :
    letI := F.topology
    ∀ (Y : Field F.bundle.totalManifold) p,
      VectorSmoothAt F.bundle.totalManifold.smoothStructure.val (fun q =>
        principalLieCoordinates L
          (principalOneForm F.bundle (framePrincipalConnection F C hC hA hMul hInv J hJ).form
            q (Y.val q))) p := by
  letI := F.topology
  intro Y p
  apply VectorSmoothAt.pi
  intro i
  let ℓ : Skew r →ₗ[ℝ] ℝ := (LinearMap.proj i).comp
    ((principalLieCoordinates L).toLinearMap.comp J.symm.toLinearMap)
  obtain ⟨ℓ', hℓ'⟩ := LinearMap.exists_extend ℓ
  have hs : VectorSmoothAt F.bundle.totalManifold.smoothStructure.val
      (fun q => matrixConnectionForm F C q (Y.val q)) p :=
    VectorSmoothAt.pi (fun i => VectorSmoothAt.pi (matrixConnectionForm_smoothEval F C hA Y p i))
  apply (hs.postcomp ℓ'.toContinuousLinearMap.contDiff).congr
  apply Eventually.of_forall
  intro q
  change ℓ' (matrixConnectionForm F C q (Y.val q)) =
    principalLieCoordinates L
      (Specs.Geo0702.Core.Principal.principalOneForm F.bundle
        (framePrincipalForm F C hC hA J) q (Y.val q)) i
  rw [Geo0702.principalOneForm_apply]
  rw [← framePrincipalForm_eval F C hC hA J q (Y.val q)]
  let ξ := principalFormEval F.bundle (framePrincipalForm F C hC hA J) q (fun _ => Y.val q)
  have h := LinearMap.congr_fun hℓ' (J ξ)
  change ℓ' (J ξ : Mat r) = principalLieCoordinates L (J.symm (J ξ)) i at h
  rw [LinearEquiv.symm_apply_apply] at h
  exact h

theorem framePrincipalConnection_exists :
    Specs.Geo0702.Holonomy.FrameConnectionForm.FramePrincipalConnectionExists.{u,v} := by
  intro n r a M _ S ι E _ _ _ B g G _ _ L H A carrier F C hC hA hMul hInv J hJ
  letI := F.topology
  refine ⟨framePrincipalConnection F C hC hA hMul hInv J hJ, ?_, ?_⟩
  · intro p v
    rw [Geo0702.principalOneForm_apply]
    exact framePrincipalForm_eval F C hC hA J p v
  · exact framePrincipalConnection_smoothEval F C hC hA hMul hInv J hJ

end Reproduction

section PositiveFrames

open _root_.SmoothManifolds.FrameData (VectorSmoothAt)
open _root_.SmoothManifolds.LieBracketData
open Geo0702.FrameData Specs.Geo0702.Core.Frames
open Specs.Geo0702.Core.OrthogonalGroup (Mat dim O SO Skew CayleyGroupAtlas)

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B}

/-- The ambient matrix entries are smooth on a lifted Cayley realization. -/
theorem cayleyLiftedMatrix_smoothAt {K : Submonoid (Mat r)} [Group ↥K]
    (D : CayleyGroupAtlas r K) {L : SmoothManifold (dim r) .euclidean (ULift.{u} ↥K)}
    (hd : IsSmoothMap L D.manifold ULift.down) (h : ULift.{u} ↥K) (i j : Fin r) :
    VectorSmoothAt L.smoothStructure.val (fun k : ULift.{u} ↥K => k.down.val i j) h :=
  VectorSmoothAt.comp (g := ULift.down) D.manifold.smoothStructure.property.1.1
    (cayleyMatrix_smoothAt D h.down i j) (hd h)

theorem orthogonalLiftedLieMatrix
    (L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r)))
    (hd : IsSmoothMap L (Geo0702.OrthogonalGroup.orthogonalAtlas r).manifold ULift.down)
    (hu : IsSmoothMap (Geo0702.OrthogonalGroup.orthogonalAtlas r).manifold L ULift.up) :
    ∃ e : TangentSpace L (1 : ULift.{u} (O r)) ≃ₗ[ℝ] Skew r,
      ∀ v i j, (e v : Mat r) i j =
        scalarDerivative L (fun h : ULift.{u} (O r) => (h.down : Mat r) i j) 1 v :=
  cayleyLiftedLieMatrix (Geo0702.OrthogonalGroup.orthogonalAtlas r) L hd hu

theorem specialOrthogonalLiftedLieMatrix
    (L : SmoothManifold (dim r) .euclidean (ULift.{u} (SO r)))
    (hd : IsSmoothMap L (Geo0702.OrthogonalGroup.specialOrthogonalAtlas r).manifold ULift.down)
    (hu : IsSmoothMap (Geo0702.OrthogonalGroup.specialOrthogonalAtlas r).manifold L ULift.up) :
    ∃ e : TangentSpace L (1 : ULift.{u} (SO r)) ≃ₗ[ℝ] Skew r,
      ∀ v i j, (e v : Mat r) i j =
        scalarDerivative L (fun h : ULift.{u} (SO r) => (h.down : Mat r) i j) 1 v :=
  cayleyLiftedLieMatrix (Geo0702.OrthogonalGroup.specialOrthogonalAtlas r) L hd hu

/-- Restriction to the positive-frame principal bundle along its actual
smooth inclusion into the orthonormal frame bundle. -/
theorem matrixConnectionForm_positiveFrames (C : Connection B) (o : BundleOrientation B)
    {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
    {L₀ : SmoothManifold (dim r) .euclidean (ULift.{u} (SO r))}
    {H : LieGroupStructure L} {H₀ : LieGroupStructure L₀}
    (F : FramePrincipal (fun h : ULift.{u} (O r) => (h.down : Mat r)) g (fun _ => True) L H)
    (F₀ : FramePrincipal (fun h : ULift.{u} (SO r) => (h.down : Mat r))
      g (IsPositiveFrame o) L₀ H₀)
    (hd : IsSmoothMap L (Geo0702.OrthogonalGroup.orthogonalAtlas r).manifold ULift.down)
    (hd₀ : IsSmoothMap L₀ (Geo0702.OrthogonalGroup.specialOrthogonalAtlas r).manifold ULift.down) :
    letI := F.topology
    letI := F₀.topology
    ∀ (hi : IsSmoothMap F₀.bundle.totalManifold F.bundle.totalManifold
      (fun p => ⟨p.val, trivial⟩)) p (v : TangentSpace F₀.bundle.totalManifold p),
      matrixConnectionForm F C ⟨p.val, trivial⟩
        (differential F₀.bundle.totalManifold F.bundle.totalManifold
          (fun q => ⟨q.val, trivial⟩) hi p v) = matrixConnectionForm F₀ C p v :=
  matrixConnectionForm_natural F C
    (cayleyLiftedMatrix_smoothAt (Geo0702.OrthogonalGroup.orthogonalAtlas r) hd) F₀
    (cayleyLiftedMatrix_smoothAt (Geo0702.OrthogonalGroup.specialOrthogonalAtlas r) hd₀)
    (fun p => ⟨p.val, trivial⟩) (fun _ => rfl)

end PositiveFrames

end Geo0702.Holonomy.FrameConnectionForm
