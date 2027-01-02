import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceReduction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderGerms
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SReorderUpper
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RoundingOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BeltSignComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.PairedCrossSigns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LayerRemoval
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_9
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.BeltSignComparison
open IndexGeometry.TOP08.Geometry JointTopology CategoryTheory HomologicalComplex Set Filter
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation P202Specs.Topology
open JointTopology.LocalDegree JointTopology.ChartSignSpec JointTopology.Surgery.Whitehead
open scoped Manifold ContDiff Topology
open PairedCrossSigns PairedSignSpec BeltSignSpec

variable {k : ℕ}

/-- The normal readout is itself a local coordinate. This makes the
transition smooth to order one even for initially topological charts. -/
theorem transition {X : Type} [TopologicalSpace X] {x : X} (p q : Chart k x)
    {f g : X → E k} (eq : f =ᶠ[𝓝 x] g) {R S : E k ≃L[ℝ] E k}
    (hr : Germ (f ∘ p.e) R) (hs : Germ (g ∘ q.e) S) :
    Germ (q.e.symm ∘ p.e) (R.trans S.symm) := by
  let h := q.e.symm ∘ p.e
  have mem : p.e 0 ∈ q.e.target := by rw [p.center.trans q.center.symm]; exact q.e.map_source q.mem
  have ch : ContinuousAt h 0 := (q.e.continuousAt_symm mem).comp (p.e.continuousAt p.mem)
  have hz : h 0 = 0 := by unfold h; rw [Function.comp_apply,p.center.trans q.center.symm,q.e.left_inv q.mem]
  have a : (g ∘ q.e) ∘ h =ᶠ[𝓝 0] f ∘ p.e := by
    have cp := p.e.continuousAt p.mem
    filter_upwards [cp.eventually (q.e.open_target.mem_nhds mem),
      cp.eventually (show ∀ᶠ y in 𝓝 (p.e 0), f y = g y by rw [p.center]; exact eq)] with u hu he
    simp only [h,Function.comp_apply,q.e.right_inv hu,he]
  have d : ContDiffAt ℝ 1 (g ∘ q.e) (h 0) := hz.symm ▸ hs.2.1
  have s : HasFDerivAt (g ∘ q.e) S.toContinuousLinearMap (h 0) := hz.symm ▸ hs.2.2
  have dh : ContDiffAt ℝ 1 h 0 := by
    apply ((d.to_localInverse s one_ne_zero).comp 0 (hr.2.1.congr_of_eventuallyEq a)).congr_of_eventuallyEq
    exact (ch.eventually (d.hasStrictFDerivAt' s one_ne_zero).eventually_left_inverse).mono fun _ e => e.symm
  refine ⟨hz,dh,?_⟩
  have b := (dh.differentiableAt one_ne_zero).hasFDerivAt
  have e := (s.comp 0 b).unique (hr.2.2.congr_of_eventuallyEq a)
  convert b using 1
  ext u : 1
  exact S.injective ((S.apply_symm_apply (R u)).trans (DFunLike.congr_fun e u).symm)

theorem detQuotient (R S : E k ≃L[ℝ] E k) :
    detUnit (R.trans S.symm) = detUnit R * detUnit S := by
  unfold detUnit
  rw [show (R.trans S.symm).toLinearEquiv = R.toLinearEquiv.trans S.toLinearEquiv.symm from rfl,
    LinearEquiv.det_trans,LinearEquiv.det_symm,map_inv,Units.val_mul,Units.val_inv_eq_inv_val]
  generalize LinearEquiv.det R.toLinearEquiv = r
  generalize LinearEquiv.det S.toLinearEquiv = s
  rcases lt_or_gt_of_ne r.ne_zero with a|a <;>
    rcases lt_or_gt_of_ne s.ne_zero with b|b
  · simp [a.not_gt,b.not_gt,mul_pos_of_neg_of_neg (inv_lt_zero'.mpr b) a]
  · simp [a.not_gt,b,(mul_neg_of_pos_of_neg (inv_pos.mpr b) a).not_gt]
  · simp [a,b.not_gt,(mul_neg_of_neg_of_pos (inv_lt_zero'.mpr b) a).not_gt]
  · simp [a,b,mul_pos (inv_pos.mpr b) a]

theorem localSign {X : Type} [TopologicalSpace X] {x : X} (p q : Chart k x)
    {f g : X → E k} (eq : f =ᶠ[𝓝 x] g) {R S : E k ≃L[ℝ] E k}
    (hr : Germ (f ∘ p.e) R) (hs : Germ (g ∘ q.e) S)
    {v : LocalGroup ℤ X x k} (hv : IsGenerator ℤ v) {s t : ℤˣ}
    (hp : Signed ℤ p s v) (hq : Signed ℤ q t v) :
    s.val * LinearSignSpec.sign R = t.val * LinearSignSpec.sign S := by
  have a := signTransition p q hv hp hq _ (transition p q eq hr hs)
  rw [detQuotient,mul_mul_mul_comm] at a
  have b : t * detUnit S * (t * detUnit S) = 1 := by
    rcases Int.units_eq_one_or (t * detUnit S) with h|h <;> simp [h]
  simpa only [Units.val_mul,detUnit_val] using congrArg Units.val (mul_right_cancel (a.trans b.symm))

open TestSphere.Longitude.Atlas
open SmoothManifolds.ModelData
variable {M : GEO12.Manifold}

lemma interiorPoint (bd : M.model.boundary M = ∅) (x : M) : M.model.IsInteriorPoint x := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  change x ∉ M.model.boundary M
  simp [bd]

/-- In the interior, the inverse on an embedded sheet detects smooth plots.
Only the manifold itself needs to have empty boundary. -/
lemma reflectPlot (A : Belt.Sphere M k) {n : ℕ} {s : Set (Euclidean n)}
    (p : s → A.domain) (t : s) (cp : ContinuousAt p t)
    (h : charts M.presentation s (A.incl ∘ p) t) :
    charts A.domain.presentation s p t := by
  let P := A.domain
  let x := p t
  let c := extChartAt P.model x
  let d := extChartAt M.model (A.incl x)
  let F := writtenInExtChartAt P.model M.model x A.incl
  have hi := interiorPoint A.closedFace x
  have rng := range_mem_nhds_isInteriorPoint hi
  have sm := A.embedded.1.1
  have inj := A.embedded.1.2 x
  have df : Function.Injective (fderiv ℝ F (c x)) := by
    rw [mfderiv,ite_eq_left ((sm x).mdifferentiableAt (by simp)),fderivWithin_of_mem_nhds rng] at inj
    exact inj
  let U := c.source ∩ A.incl ⁻¹' d.source
  have nh : c '' U ∈ 𝓝 (c x) := by
    rw [← nhdsWithin_eq_nhds.mpr rng,← map_extChartAt_nhds]
    exact image_mem_map (inter_mem (extChartAt_source_mem_nhds x)
      (sm.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _)))
  have ds : ContDiffOn ℝ ∞ F (c '' U) :=
    (contMDiffOn_iff_of_subset_source' (I := P.model) (I' := M.model)
      (x := x) (y := A.incl x) (f := A.incl) (s := U) inter_subset_left
      (fun _ h => h.2)).mp sm.contMDiffOn
  have test : TestsAt F (c x) := writeTests (F := F) (a := c x)
    ((eventually_mem_set.mpr (interior_mem_nhds.mpr nh)).mono fun _ hu =>
      ds.contDiffAt (mem_interior_iff_mem_nhds.mp hu)) df
  apply (atCenter P rfl cp).mpr
  apply (test s (c ∘ p) t rfl ((continuousAt_extChartAt x).comp cp)).mpr
  refine (ambientEq (q := d ∘ A.incl ∘ p) ?_).mpr (Atlas.plotChart h)
  filter_upwards [cp.eventually (extChartAt_source_mem_nhds x (I := P.model))] with u hu
  change d (A.incl (c.symm (c (p u)))) = d (A.incl (p u))
  rw [c.left_inv hu]

lemma smoothPlot {n : ℕ} (p : E n → M) (cp : Continuous p)
    (test : ∀ (s : Set (Euclidean n)) (t : s),
      charts M.presentation s (fun y => p ((EuclideanSpace.equiv (Fin n) ℝ).symm y.val)) t) :
    ContMDiff 𝓘(ℝ,E n) M.model ∞ p := by
  intro x
  let L := EuclideanSpace.equiv (Fin n) ℝ
  let s := (univ : Set (Euclidean n))
  let t : s := ⟨L x,trivial⟩
  let j : E n → s := fun y => ⟨L y,trivial⟩
  let a : s → M := fun y => p (L.symm y.val)
  have e : a t = p x := congrArg p (L.symm_apply_apply x)
  obtain ⟨U,o,m,g,dg,eg⟩ := (atCenter M e
    (cp.comp (L.symm.continuous.comp continuous_subtype_val)).continuousAt).mp (test s t)
  have ct : Tendsto j (𝓝 x) (𝓝 t) := (L.continuous.subtype_mk _).continuousAt
  refine contMDiffAt_iff.mpr ⟨cp.continuousAt,ContDiffAt.contDiffWithinAt ?_⟩
  apply ((dg.contDiffAt (o.mem_nhds m)).comp x L.contDiff.contDiffAt).congr_of_eventuallyEq
  filter_upwards [ct.eventually eg] with y hy
  change g (L y) = extChartAt M.model (p x) (p (L.symm (L y))) at hy
  rw [L.symm_apply_apply] at hy
  exact hy.symm

variable {d : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}

def Identifies (L : HandleData.Closed.{0} d) (e : L.X ≃ₜ M) : Prop :=
  ∀ {n : ℕ} {s : Set (Euclidean n)} (p : s → L.X) (x : s),
    charts L.smooth s p x ↔ charts M.presentation s (e ∘ p) x

open Handles.Position

lemma readSmoothAt {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : M → Y) (z : M) (hz : M.model.IsInteriorPoint z) (cp : ContinuousAt P z)
    (test : ∀ {n : ℕ} {s : Set (Euclidean n)} (a : s → M) (t : s),
      a t = z → charts M.presentation s a t → ambient P s a t) :
    ContMDiffAt M.model 𝓘(ℝ,Y) ∞ P z := by
  let c := extChartAt M.model z
  let s := (univ : Set (Euclidean M.dim))
  let t : s := ⟨c z,trivial⟩
  let p : s → M := c.symm ∘ Subtype.val
  have ct : c.target ∈ 𝓝 (c z) :=
    mem_interior_iff_mem_nhds.mp (ModelWithCorners.isInteriorPoint_iff.mp hz)
  have cs : ContinuousAt p t :=
    ((continuousOn_extChartAt_symm z).continuousAt ct).comp_of_eq
      (continuous_subtype_val.continuousAt (x := t)) rfl
  have pt : p t = z := extChartAt_to_inv z
  have ch : charts M.presentation s p t := by
    apply (atCenter M pt cs).mpr
    refine ⟨univ,isOpen_univ,trivial,id,contDiffOn_id,?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (show c.target ∈ 𝓝 t.val from ct)] with y hy using (c.right_inv hy).symm
  obtain ⟨U,o,m,g,dg,eg⟩ := test p t pt ch
  have tj : Tendsto (fun y => (⟨y,trivial⟩ : s)) (𝓝 (c z)) (𝓝 t) :=
    (continuous_id.subtype_mk _).continuousAt
  exact contMDiffAt_iff.mpr ⟨cp,((dg.contDiffAt (o.mem_nhds m)).congr_of_eventuallyEq
    (eg.symm.comp_tendsto tj)).contDiffWithinAt⟩

lemma projectionSmooth {r : ℕ} (H : Tube L r 2) (e : L.X ≃ₜ M) (he : Identifies L e)
    (z : M) (hz : M.model.IsInteriorPoint z) (hm : e.symm z ∈ H.region) :
    ContMDiffAt M.model 𝓘(ℝ,E 2) ∞ (H.proj ∘ e.symm) z := by
  obtain ⟨w,hw,ew⟩ := hm
  have cp : ContinuousAt H.proj (e.symm z) := ew ▸ H.projCont hw
  apply readSmoothAt _ z hz (cp.comp e.symm.continuous.continuousAt)
  intro n s p t pt ch
  let a := e.symm ∘ p
  have ca : charts L.smooth s a t := by
    apply (he a t).mpr
    rwa [show e ∘ a = p from funext fun _ => e.apply_symm_apply _]
  let _ : Nonempty (Wall r 2) := ⟨w⟩
  let b := Function.invFun H.i ∘ a
  have eq : H.i ∘ b =ᶠ[𝓝 t] a := by
    have m : a t ∈ H.region := by rw [show a t = e.symm z by rw [← pt]; rfl]; exact ⟨w,hw,ew⟩
    filter_upwards [ca.1.preimage_mem_nhds (H.op.mem_nhds m)] with y hy
    exact Function.invFun_eq (image_subset_range _ _ hy)
  have cb := (DGlue.chartsCongr L.smooth eq).mpr ca
  obtain ⟨U,o,m,g,dg,eg⟩ := (H.plots _ _ s b t rfl).mpr cb
  refine ⟨U,o,m,Prod.snd ∘ g,dg.snd,?_⟩
  filter_upwards [eq,eg] with v hy hg
  change (g v.val).2 = H.proj (a v)
  rw [← show H.i (b v) = a v from hy,H.proj_i,show g v.val = _ from hg]
  rfl

lemma onBelt (T : TwoLayer C 2) (j : Low T)
    (H : Tube T.middle (d+1-2) 2)
    (hH : ∀ w, T.lower.outgoing.map (H.i w) = j.val.2 (free w))
    (y : T.middle.X) (hy : T.lower.outgoing.map y ∈ j.val.2 '' belt 2 (d+1-2)) :
    y ∈ H.region ∧ H.proj y = 0 := by
  obtain ⟨w,⟨h0,h1⟩,hw⟩ := hy
  let v : Wall (d+1-2) 2 := (⟨w.2.val,h1⟩,w.1)
  have eq : H.i v = y := by
    apply Subtype.val_injective.comp T.lower.outgoing.embedding.2.1
    exact (hH v).trans hw
  rw [← eq,H.proj_i]
  exact ⟨⟨v,by change ‖w.1.val‖ < 1; rw [show w.1.val = 0 from h0]; simp,rfl⟩,h0⟩

lemma nearBelt (T : TwoLayer C 2) (j : Low T)
    (H : Tube T.middle (d+1-2) 2)
    (hH : ∀ w, T.lower.outgoing.map (H.i w) = j.val.2 (free w))
    (c : Surface 2 → T.middle.X) (cc : Continuous c)
    {x : Surface 2} (hx : contact T c j x) {g : Surface 2 → E 2} (hg : reads T c j g) :
    g =ᶠ[𝓝 x] H.proj ∘ c := by
  filter_upwards [cc.continuousAt.preimage_mem_nhds
    (H.op.mem_nhds (onBelt T j H hH _ hx).1)] with z hz
  obtain ⟨w,_,hw⟩ := hz
  change H.i w = c z at hw
  rw [hg z (free w) (by rw [← hw,hH]),Function.comp_apply,← hw,H.proj_i]
  rfl

lemma kernel_eq {r : ℕ} (F : Belt.Sphere M r) (dim : 2 + r = M.dim)
    (P : M → E 2) (zero : ∀ y, P (F.incl y) = 0) (y : F.domain)
    (hp : ContMDiffAt M.model 𝓘(ℝ,E 2) ∞ P (F.incl y))
    (sur : Function.Surjective (mfderiv M.model 𝓘(ℝ,E 2) P (F.incl y))) :
    LinearMap.ker (mfderiv M.model 𝓘(ℝ,E 2) P (F.incl y)).toLinearMap =
    LinearMap.range (mfderiv F.domain.model M.model F.incl y).toLinearMap := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨a,rfl⟩
    have h := mfderiv_comp y (hp.mdifferentiableAt (by simp))
      ((F.embedded.1.1 y).mdifferentiableAt (by simp))
    rw [show P ∘ F.incl = fun _ => 0 from funext zero,mfderiv_const] at h
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun h.symm a)
  · let Q := (mfderiv M.model 𝓘(ℝ,E 2) P (F.incl y)).toLinearMap
    have h := Q.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top] at h
    rw [LinearMap.finrank_range_of_inj (F.embedded.1.2 y)]
    change Module.finrank ℝ Q.ker ≤ Module.finrank ℝ (Fin F.domain.dim → ℝ)
    change Module.finrank ℝ (E 2) + _ = Module.finrank ℝ (Fin M.dim → ℝ) at h
    simp only [E,finrank_euclideanSpace,Module.finrank_pi,Fintype.card_fin,F.dim] at h ⊢
    omega

lemma regularParam (q : SphereParam 2) (t : E 2) {g : Surface 2 → E 2}
    (hg : regular g (q.p t)) :
    Function.Surjective (fderiv ℝ (g ∘ q.p) t) := by
  let a := round 2 ∘ q.p
  let b := g ∘ (PairedSignSpec.round 2).symm
  have eq : b ∘ a = g ∘ q.p := funext fun y => congrArg g ((PairedSignSpec.round 2).symm_apply_apply _)
  have da := (q.sm t).mdifferentiableAt (by simp)
  have db : MDifferentiableAt 𝓘(ℝ,E 2) 𝓘(ℝ,E 2) b (a t) := hg.1.mdifferentiableAt one_ne_zero
  have h := mfderiv_comp t db da
  rw [mfderiv_eq_fderiv,eq] at h
  change fderiv ℝ (g ∘ q.p) t = _ at h
  rw [h]
  exact hg.2.comp (q.onto t)

lemma spanOfProjection {r : ℕ} (A : Belt.Sphere M 2) (F : Belt.Sphere M r)
    (dim : 2 + r = M.dim) (P : M → E 2) (zero : ∀ y, P (F.incl y) = 0)
    (a : E 2 → A.domain) (ha : ContMDiff 𝓘(ℝ,E 2) A.domain.model ∞ a)
    (t : E 2) (y : F.domain) (eq : A.incl (a t) = F.incl y)
    (hp : ContMDiffAt M.model 𝓘(ℝ,E 2) ∞ P (F.incl y))
    (sur : Function.Surjective (fderiv ℝ (P ∘ A.incl ∘ a) t)) :
    LinearMap.range (mfderiv A.domain.model M.model A.incl (a t)).toLinearMap ⊔
      LinearMap.range (mfderiv F.domain.model M.model F.incl y).toLinearMap = ⊤ := by
  let Q : Model M →L[ℝ] E 2 := mfderiv M.model 𝓘(ℝ,E 2) P (F.incl y)
  have dp : MDifferentiableAt M.model 𝓘(ℝ,E 2) P ((A.incl ∘ a) t) :=
    (show (A.incl ∘ a) t = F.incl y from eq).symm ▸ hp.mdifferentiableAt (by simp)
  have di := (A.embedded.1.1 (a t)).mdifferentiableAt (by simp)
  have da := (ha t).mdifferentiableAt (by simp)
  have chain := mfderiv_comp t dp (di.comp t da)
  have ee : (mfderiv M.model 𝓘(ℝ,E 2) P ((A.incl ∘ a) t) : Model M →L[ℝ] E 2) = Q := by
    unfold Q
    rw [Function.comp_apply,eq]
  rw [mfderiv_eq_fderiv,mfderiv_comp t di da,ee] at chain
  change fderiv ℝ (P ∘ A.incl ∘ a) t = _ at chain
  rw [chain] at sur
  have sq : Function.Surjective Q := fun v => by
    obtain ⟨w,hw⟩ := sur v
    exact ⟨_,hw⟩
  rw [← kernel_eq F dim P zero y hp sq,eq_top_iff]
  intro v _
  obtain ⟨w,hw⟩ := sur (Q v)
  let b := mfderiv 𝓘(ℝ,E 2) A.domain.model a t w
  let c := mfderiv A.domain.model M.model A.incl (a t) b
  refine Submodule.mem_sup.mpr ⟨c,⟨b,rfl⟩,v-c,LinearMap.mem_ker.mpr ?_,add_sub_cancel _ _⟩
  change Q (v-c) = 0
  rw [map_sub,show Q c = Q v from hw,sub_self]

lemma bothInChart (D : OpenPartialHomeomorph (Surgery.S k) (E k))
    (hD : D ∈ IsManifold.maximalAtlas 𝓘(ℝ,E k) ∞ (Surgery.S k))
    (hd : D.MDifferentiable 𝓘(ℝ,E k) 𝓘(ℝ,E k))
    (all : D.target = univ) (x z : Surface k)
    (dx : PairedSignSpec.round k x ∈ D.source) (dz : PairedSignSpec.round k z ∈ D.source) :
    ∃ (q : SphereParam k) (a b : E k), q.p a = x ∧ q.p b = z := by
  let R := PairedSignSpec.round k
  let Q := D.symm.trans R.symm.toOpenPartialHomeomorph
  have mem (u : E k) : u ∈ D.target := all.symm ▸ mem_univ u
  have eq : PairedSignSpec.round k ∘ Q = D.symm := funext fun u => R.apply_symm_apply _
  have eq' : Q.symm ∘ (PairedSignSpec.round k).symm = D := funext fun y => congrArg D (R.apply_symm_apply y)
  have hx : x ∈ Q.target := ⟨mem_univ _,dx⟩
  have hz : z ∈ Q.target := ⟨mem_univ _,dz⟩
  refine ⟨⟨Q,eq_univ_of_forall (fun u => ⟨mem u,mem_univ _⟩),?_,?_,?_⟩,
    Q.symm x,Q.symm z,Q.right_inv hx,Q.right_inv hz⟩
  · rw [eq]
    exact fun u => contMDiffAt_symm_of_mem_maximalAtlas hD (mem u)
  · intro u
    rw [eq',show PairedSignSpec.round k (Q u) = _ from congrFun eq u]
    exact contMDiffAt_of_mem_maximalAtlas hD (D.map_target (mem u))
  · intro u
    rw [eq]
    have h := hd.symm_comp_deriv (D.map_target (mem u))
    change (mfderiv 𝓘(ℝ,E k) 𝓘(ℝ,E k) D.symm (D (D.symm u))).comp _ = _ at h
    rw [D.right_inv (mem u)] at h
    exact fun v => ⟨_,DFunLike.congr_fun h v⟩

/-- Avoid both contact parameters when choosing the stereographic pole. -/
lemma commonParam (hk : 1 ≤ k) (x z : Surface k) :
    ∃ (q : SphereParam k) (a b : E k), q.p a = x ∧ q.p b = z := by
  let R := PairedSignSpec.round k
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨q,_⟩ := sphereParamAt x
  have inf : Infinite (Surface k) := Infinite.of_injective q.p
    (fun _ _ h => q.p.injOn (by rw [q.full]; trivial) (by rw [q.full]; trivial) h)
  obtain ⟨p,hp⟩ := ((finite_singleton z).insert x).exists_notMem
  let : Fact (Module.finrank ℝ (V (k+1)) = k + 1) := ⟨by simp [V]⟩
  let y := -(R p)
  have src : (chartAt (E k) y).source = {R p}ᶜ := by
    rw [show (chartAt (E k) y).source = _ from stereographic'_source (-y)]
    rw [show -y = R p from neg_neg _]
  apply bothInChart (chartAt (E k) y) (IsManifold.chart_mem_maximalAtlas y)
    (mdifferentiable_chart y) (stereographic'_target (-y))
  · rw [src]
    exact fun h => hp (Or.inl (R.injective h).symm)
  · rw [src]
    exact fun h => hp (Or.inr (R.injective h).symm)
def ParamPlots (A : Belt.Sphere M k) (u : A.domain ≃ₜ Surface k) : Prop :=
  ∀ {n : ℕ} {s : Set (Euclidean n)} (p : s → Surface k) (t : s),
    ambient (fun x : Surface k => x.val.val) s p t ↔
    charts M.presentation s (A.incl ∘ u.symm ∘ p) t

lemma regularLift (A : Belt.Sphere M k) (u : A.domain ≃ₜ Surface k)
    (hu : ParamPlots A u) (q : SphereParam k) :
    ContMDiff 𝓘(ℝ,E k) A.domain.model ∞ (u.symm ∘ q.p) ∧
    ∀ t, Function.Bijective (mfderiv 𝓘(ℝ,E k) A.domain.model (u.symm ∘ q.p) t) := by
  let : Fact (Module.finrank ℝ (V (k+1)) = k + 1) := ⟨by simp [V]⟩
  let R := PairedSignSpec.round k
  let a := u.symm ∘ q.p
  have cp : Continuous q.p := continuous_iff_continuousAt.mpr fun x =>
    q.p.continuousAt (by rw [q.full]; trivial)
  have ca : Continuous a := u.symm.continuous.comp cp
  have da : ContMDiff 𝓘(ℝ,E k) A.domain.model ∞ a := by
    apply smoothPlot _ ca
    intro s t
    let J := EuclideanSpace.equiv (Fin k) ℝ
    apply reflectPlot A _ _ (ca.comp (J.symm.continuous.comp continuous_subtype_val)).continuousAt
    apply (hu (fun y : s => q.p (J.symm y.val)) t).mp
    have ds : ContDiff ℝ ∞ (fun y => (q.p y).val.val) :=
      contMDiff_iff_contDiff.mp ((contMDiff_coe_sphere (E := V (k+1)) (n := k)).comp q.sm)
    exact ⟨univ,isOpen_univ,trivial,_,(ds.comp J.symm.contDiff).contDiffOn,EventuallyEq.rfl⟩
  have du : ContMDiff A.domain.model 𝓘(ℝ,E k) ∞ (R ∘ u) := by
    have h : ContMDiff A.domain.model 𝓘(ℝ,V (k+1)) ∞ (fun y => (u y).val.val) := by
      intro z
      apply readSmoothAt _ z (interiorPoint A.closedFace z)
        ((continuous_subtype_val.comp (continuous_subtype_val.comp u.continuous)).continuousAt)
      intro n s p t _ hp
      apply (hu (u ∘ p) t).mpr
      rw [show u.symm ∘ u ∘ p = p from funext fun _ => u.symm_apply_apply _]
      have hi := (GEO12.Support.AtlasComparison.maps A.domain M A.incl).mp A.embedded.1.1
      exact DGlue.smoothPlots hi hp
    exact h.codRestrict_sphere (fun x => (R (u x)).property)
  refine ⟨da,fun t => ?_⟩
  have h := mfderiv_comp t ((du (a t)).mdifferentiableAt (by simp))
    ((da t).mdifferentiableAt (by simp))
  rw [show (R ∘ u) ∘ a = R ∘ q.p from funext fun y => congrArg R (u.apply_symm_apply _)] at h
  have sur := q.onto t
  rw [h] at sur
  have inj : Function.Injective (mfderiv 𝓘(ℝ,E k) A.domain.model a t) := by
    intro x y he
    exact (LinearMap.injective_iff_surjective (f := _)).mpr sur
      (congrArg (mfderiv A.domain.model 𝓘(ℝ,E k) (R ∘ u) (a t)) he)
  refine ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv 𝓘(ℝ,E k) A.domain.model a t).toLinearMap) ?_).mp inj⟩
  change Module.finrank ℝ (E k) = Module.finrank ℝ (Fin A.domain.dim → ℝ)
  simp [E,A.dim]

open IndexGeometry.TOP08.Atlas

lemma framesAlong {a : E k → M} (ha : ContMDiff 𝓘(ℝ,E k) M.model ∞ a)
    (bij : ∀ t, Function.Bijective (mfderiv 𝓘(ℝ,E k) M.model a t))
    (h : M.dim = k) (o : GEO12.Orientation M) :
    ∃ b : E k → BasisM M,
      (∀ t i, b t (Fin.cast h.symm i) =
        mfderiv 𝓘(ℝ,E k) M.model a t (EuclideanSpace.single i 1)) ∧
      ∀ t, o.sign (a t) (b t) = o.sign (a 0) (b 0) := by
  let f (t) : E k ≃ₗ[ℝ] Model M := LinearEquiv.ofBijective (mfderiv 𝓘(ℝ,E k) M.model a t).toLinearMap (bij t)
  let b : E k → BasisM M := fun t =>
    ((EuclideanSpace.basisFun (Fin k) ℝ).toBasis.map (f t)).reindex (finCongr h.symm)
  have eb (t i) : b t (Fin.cast h.symm i) =
      mfderiv 𝓘(ℝ,E k) M.model a t (EuclideanSpace.single i 1) := by
    change b t (finCongr h.symm i) = _
    unfold b
    rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply,Module.Basis.map_apply]
    simp [f]
    rfl
  refine ⟨b,eb,fun t => (alongSign ha o b ?_).apply_eq_of_preconnectedSpace t 0⟩
  intro x
  apply detContinuous
  intro i j
  obtain ⟨l,rfl⟩ := (finCongr h.symm).surjective j
  simp only [finCongr_apply,Module.Basis.toMatrix_apply,eb]
  exact (continuous_apply i).continuousAt.comp (tangentCoords ha x (EuclideanSpace.single l 1))


lemma wallAxis {r : ℕ} {n : ℕ} {s : Set (Euclidean n)}
    (p : s → Surface k) (t : s) :
    ambient (fun x : Surface k => x.val.val) s p t ↔
    wallPlots (k+1) r s (fun y => (⟨(p y).val.val,(p y).property⟩,⟨0,by simp⟩)) t := by
  constructor
  · rintro ⟨U,o,m,g,dg,eg⟩
    exact ⟨U,o,m,fun y => (g y,(0 : V r)),dg.prodMk contDiffOn_const,
      eg.mono fun _ h => Prod.ext h rfl⟩
  rintro ⟨U,o,m,g,dg,eg⟩
  exact ⟨U,o,m,Prod.fst ∘ g,dg.fst,eg.mono fun _ h => congrArg Prod.fst h⟩

lemma upperPlots (T : TwoLayer C 2) (e : T.middle.X ≃ₜ M) (he : Identifies T.middle e)
    (φ : ReorderData.Lower.LevelPath T.middle) (i : High T)
    (A : Belt.Sphere M 2) (u : A.domain ≃ₜ Surface 2)
    (ha : ∀ y, A.incl y = e (BeltSignSpec.core T φ i (u y))) : ParamPlots A u := by
  intro n s p t
  let w : s → Wall 3 (d-2) := fun y => (⟨(p y).val.val,(p y).property⟩,⟨0,by simp⟩)
  let a := i.val.1
  let g : s → ℝ × T.middle.X := fun y => (1,a.a (w y))
  have h := φ.product.2 _ n s g t rfl
  have const : ambient (id : ℝ → ℝ) s (Prod.fst ∘ g) t :=
    ⟨univ,isOpen_univ,trivial,fun _ => 1,contDiffOn_const,EventuallyEq.rfl⟩
  have const' : ambient (id : ℝ → ℝ) s (Prod.fst ∘ φ.track ∘ g) t := by
    rw [show Prod.fst ∘ φ.track ∘ g = Prod.fst ∘ g from funext fun y => by simp [φ.eval]]
    exact const
  simp only [pair] at h
  rw [and_iff_right const,and_iff_right const'] at h
  refine (wallAxis (r := d-2) p t).trans ((a.smooth _ n s w t rfl).trans (h.trans ?_))
  refine (he _ t).trans ?_
  apply DGlue.chartsCongr
  apply EventuallyEq.of_eq
  funext y
  simp only [Function.comp_apply,ha,Homeomorph.apply_symm_apply,φ.eval]
  rfl

theorem transverse (T : TwoLayer C 2) (hd : 5 ≤ d)
    (e : T.middle.X ≃ₜ M) (dm : M.dim = d) (he : Identifies T.middle e)
    (φ : ReorderData.Lower.LevelPath T.middle) (i : High T) (j : Low T)
    (A : Belt.Sphere M 2) (F : Belt.Sphere M (d-2))
    (u : A.domain ≃ₜ Surface 2) (v : F.domain ≃ₜ ↥(belt 2 (d+1-2)))
    (ha : ∀ y, A.incl y = e (BeltSignSpec.core T φ i (u y)))
    (hb : ∀ y, T.lower.outgoing.map (e.symm (F.incl y)) = j.val.2 (v y).val)
    (reg : ∀ x, contact T (BeltSignSpec.core T φ i) j x →
      ∃ g, reads T (BeltSignSpec.core T φ i) j g ∧ regular g x) :
    ∀ y, PositionSpec.transverse A.domain M A.incl F.toStratum y := by
  let c := BeltSignSpec.core T φ i
  have ec (x) : e.symm (A.incl (u.symm x)) = c x := by
    rw [ha,u.apply_symm_apply,e.symm_apply_apply]
  have cc : Continuous c := by
    rw [show c = e.symm ∘ A.incl ∘ u.symm from (funext ec).symm]
    exact e.symm.continuous.comp (A.embedded.2.continuous.comp u.symm.continuous)
  obtain ⟨H,hH⟩ := tubeExists T.lower.handles j
  have beltData (y : F.domain) := onBelt T j H hH (e.symm (F.incl y))
    ⟨_,(v y).property,(hb y).symm⟩
  intro x y hxy
  obtain ⟨q,hq⟩ := sphereParamAt (u x)
  let t := q.p.symm (u x)
  have et : q.p t = u x := q.p.right_inv hq
  have ex : (u.symm ∘ q.p) t = x := by rw [Function.comp_apply,et,u.symm_apply_apply]
  have eq : A.incl ((u.symm ∘ q.p) t) = F.incl y := by rw [ex]; exact hxy
  have hx : contact T c j (q.p t) := by
    unfold contact
    rw [← ec,show A.incl (u.symm (q.p t)) = F.incl y from eq,hb]
    exact ⟨_,(v y).property,rfl⟩
  obtain ⟨g,hg,rg⟩ := reg _ hx
  have nh := nearBelt T j H hH c cc hx hg
  have ct := (q.p.continuousAt (show t ∈ q.p.source by rw [q.full]; trivial)).tendsto
  have eg : g ∘ q.p =ᶠ[𝓝 t] (H.proj ∘ e.symm) ∘ A.incl ∘ (u.symm ∘ q.p) := by
    filter_upwards [ct.eventually nh] with w hw
    simp only [Function.comp_apply,ec]
    exact hw
  have sur := regularParam q t rg
  rw [eg.fderiv_eq] at sur
  have h := spanOfProjection A F (by omega) (H.proj ∘ e.symm) (fun z => (beltData z).2)
    _ (regularLift A u (upperPlots T e he φ i A u ha) q).1 t y eq
    (projectionSmooth H e he _ (F.inside (mem_range_self y)) (beltData y).1) sur
  rw [ex] at h
  exact h

def beltCoordinates (k : ℕ) : Surface k ≃ₜ ↥(belt 2 (k+1)) where
  toFun x := ⟨(⟨0,by simp⟩,⟨x.val.val,x.property.le⟩),rfl,x.property⟩
  invFun w := ⟨⟨w.val.2.val,mem_closedBall_zero_iff.mpr w.val.2.property⟩,w.property.2⟩
  left_inv _ := rfl
  right_inv w := Subtype.ext (Prod.ext (Subtype.ext w.property.1.symm) rfl)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma lowerPlots {r : ℕ} (H : Tube L r 2) (e : L.X ≃ₜ M) (he : Identifies L e)
    (F : Belt.Sphere M k) (v : F.domain ≃ₜ ↥(belt 2 r)) (hr : k+1 = r)
    (hv : ∀ y, ∀ w : Wall r 2, free w = (v y).val → F.incl y = e (H.i w)) :
    ∃ u, ParamPlots F u := by
  subst r
  let u := v.trans (beltCoordinates k).symm
  refine ⟨u,?_⟩
  intro n s p t
  let w : s → Wall (k+1) 2 := fun y => (⟨(p y).val.val,(p y).property⟩,⟨0,by simp⟩)
  have eq : F.incl ∘ u.symm ∘ p = e ∘ H.i ∘ w := by
    funext y
    apply hv
    change free (w y) = (v (v.symm (beltCoordinates k (p y)))).val
    rw [v.apply_symm_apply]
    rfl
  rw [eq]
  exact (wallAxis (r := 2) p t).trans ((H.plots _ n s w t rfl).trans (he _ t))

open JointTopology.Surgery.CrossingProof (disk_near disk_zero fromTests)

lemma projectionOnto {r : ℕ} (H : Tube L r 2) (e : L.X ≃ₜ M) (he : Identifies L e)
    (z : M) (hz : M.model.IsInteriorPoint z) (hm : e.symm z ∈ H.region)
    (h0 : H.proj (e.symm z) = 0) :
    Function.Surjective (mfderiv M.model 𝓘(ℝ,E 2) (H.proj ∘ e.symm) z) := by
  let P := H.proj ∘ e.symm
  have dp := projectionSmooth H e he z hz hm
  obtain ⟨w,_,ew⟩ := hm
  let g : E 2 → M := fun x => e (H.i (w.1,Crossing.disk x))
  have gz : g 0 = z := by
    rw [← ew,H.proj_i] at h0
    change e (H.i (w.1,Crossing.disk 0)) = z
    rw [show Crossing.disk 0 = w.2 from Subtype.ext (disk_zero.trans h0.symm),Prod.mk.eta,
      ew,e.apply_symm_apply]
  have cg : ContinuousAt g 0 := by
    have cd : ContinuousAt (@Crossing.disk 2) 0 :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
        (continuousAt_id.congr (show (fun x : E 2 => (Crossing.disk x).val) =ᶠ[𝓝 0] id from disk_near).symm)
    exact (e.continuous.comp H.emb.continuous).continuousAt.comp (continuousAt_const.prodMk_nhds cd)
  let c := extChartAt M.model (g 0)
  obtain ⟨f,⟨U,o,m,df⟩,ef⟩ := fromTests univ (mem_univ (0 : E 2)) (c ∘ g) (by
    intro n s p t pt _ hp
    have a : charts M.presentation s (g ∘ p) t := by
      let b := fun x : s => (w.1,Crossing.disk (p x))
      apply (he (H.i ∘ b) t).mp
      apply (H.plots _ _ _ b t rfl).mp
      have h : (fun y : s => (Crossing.disk (p y)).val) =ᶠ[𝓝 t] p :=
        (show Tendsto p (𝓝 t) (𝓝 0) by simpa [pt] using hp.cont.tendsto).eventually disk_near
      exact (show JointTopology.Surgery.CrossingProof.Germ t (fun _ => w.1.val) from
        ⟨univ,isOpen_univ,trivial,fun _ => w.1.val,contDiffOn_const,EventuallyEq.rfl⟩).pair
          (hp.replace h.symm)
    exact (atCenter M (congrArg g pt) a.1).mp a)
  have dg : ContMDiffAt 𝓘(ℝ,E 2) M.model ∞ g 0 := by
    refine contMDiffAt_iff.mpr ⟨cg,ContDiffAt.contDiffWithinAt ?_⟩
    exact (df.contDiffAt (o.mem_nhds m)).congr_of_eventuallyEq
      (ef.mono fun _ h => (h trivial).symm)
  have eq : P ∘ g =ᶠ[𝓝 0] id := by
    filter_upwards [disk_near (q := 2)] with x hx
    simp only [P,g,Function.comp_apply,Homeomorph.symm_apply_apply,H.proj_i,id_eq,hx]
  have dp' : ContMDiffAt M.model 𝓘(ℝ,E 2) ∞ P (g 0) := gz.symm ▸ dp
  have a := mfderiv_comp 0 (dp'.mdifferentiableAt (by simp)) (dg.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at a
  change fderiv ℝ (P ∘ g) 0 = _ at a
  have b := a
  rw [eq.fderiv_eq,fderiv_id] at b
  rw [← gz]
  exact fun v => ⟨_,DFunLike.congr_fun b.symm v⟩
abbrev diff (a : E k → M) (x : E k) : E k →ₗ[ℝ] Model M :=
  (mfderiv 𝓘(ℝ,E k) M.model a x).toLinearMap

abbrev normalMap (P : M → E 2) (z : M) : Model M →ₗ[ℝ] E 2 :=
  (mfderiv M.model 𝓘(ℝ,E 2) P z).toLinearMap

lemma liftRange (A : Belt.Sphere M k) {a : E k → A.domain}
    (ha : ContMDiff 𝓘(ℝ,E k) A.domain.model ∞ a)
    (bij : ∀ t, Function.Bijective (mfderiv 𝓘(ℝ,E k) A.domain.model a t))
    (x : E k) :
    LinearMap.range (diff (M := M) (A.incl ∘ a) x) =
      LinearMap.range (mfderiv A.domain.model M.model A.incl (a x)).toLinearMap := by
  unfold diff
  rw [mfderiv_comp x ((A.embedded.1.1 _).mdifferentiableAt (by simp))
    ((ha x).mdifferentiableAt (by simp))]
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨w,rfl⟩
  obtain ⟨u,rfl⟩ := (bij x).2 w
  exact ⟨u,rfl⟩

/-- Along a connected belt patch, complete the moving belt frame by lifts of
the standard normal basis. Its orientation sign is constant. -/
lemma beltFrames (F : Belt.Sphere M k) (dim : 2 + k = M.dim)
    (P : M → E 2) (zero : ∀ y, P (F.incl y) = 0)
    (hp : ∀ y, ContMDiffAt M.model 𝓘(ℝ,E 2) ∞ P (F.incl y))
    (sur : ∀ y, Function.Surjective (normalMap P (F.incl y)))
    {b : E k → F.domain} (hb : ContMDiff 𝓘(ℝ,E k) F.domain.model ∞ b)
    (bij : ∀ t, Function.Bijective (mfderiv 𝓘(ℝ,E k) F.domain.model b t))
    (slots : Fin 2 ⊕ Fin k ≃ Fin M.dim) (o : GEO12.Orientation M) :
    ∃ r : E k → BasisM M, ∀ t,
      Normalized (M := M) slots (normalMap P (F.incl (b t))) (diff (M := M) (F.incl ∘ b) t) (r t) ∧
      (∀ v, normalMap P (F.incl (b t)) (diff (M := M) (F.incl ∘ b) t v) = 0) ∧
      o.sign (F.incl (b t)) (r t) = o.sign (F.incl (b 0)) (r 0) := by
  let Q := fun t => normalMap P (F.incl (b t))
  let L := diff (M := M) (F.incl ∘ b)
  have ker (t) : LinearMap.ker (Q t) = LinearMap.range (L t) :=
    (kernel_eq F dim P zero _ (hp _) (sur _)).trans (liftRange F hb bij t).symm
  have kill (t v) : Q t (L t v) = 0 :=
    LinearMap.mem_ker.mp ((ker t).symm ▸ (show L t v ∈ LinearMap.range (L t) from ⟨v,rfl⟩))
  choose r hr using fun t => normalizedExists (F.incl (b t)) slots (Q t) (L t) (sur _) (ker t)
  have sm := F.embedded.1.1.comp hb
  have loc := alongSign sm o r (alongDet sm P (fun t => hp (b t)) slots r Q L
    (fun _ => rfl) (fun _ => rfl) (fun _ => sur _) kill hr)
  exact ⟨r,fun t => ⟨hr t,kill t,loc.apply_eq_of_preconnectedSpace t 0⟩⟩

def order (dim : 2 + k = M.dim) :=
  (finSumFinEquiv (m := 2) (n := k)).trans (finCongr dim)

lemma crossingFormula (A : Belt.Sphere M 2) (F : Belt.Sphere M k)
    (dim : 2 + k = M.dim) (o : GEO12.Orientation M)
    {a : E 2 → A.domain} {b : E k → F.domain}
    (ha : ContMDiff 𝓘(ℝ,E 2) A.domain.model ∞ a)
    (hb : ContMDiff 𝓘(ℝ,E k) F.domain.model ∞ b)
    (ia : ∀ t, Function.Bijective (mfderiv 𝓘(ℝ,E 2) A.domain.model a t))
    (ib : ∀ t, Function.Bijective (mfderiv 𝓘(ℝ,E k) F.domain.model b t))
    (t : E 2) (y : E k) (hit : A.incl (a t) = F.incl (b y))
    (tr : PositionSpec.transverse A.domain M A.incl F.toStratum (a t))
    (p : BasisM A.domain) (q : BasisM F.domain) (r : BasisM M)
    (ep : ∀ i, p (Fin.cast A.dim.symm i) =
      mfderiv 𝓘(ℝ,E 2) A.domain.model a t (EuclideanSpace.single i 1))
    (eq : ∀ i, q (Fin.cast F.dim.symm i) =
      mfderiv 𝓘(ℝ,E k) F.domain.model b y (EuclideanSpace.single i 1))
    (P : Model M →ₗ[ℝ] E 2)
    (hr : Normalized (M := M) (order (M := M) dim) P (diff (M := M) (F.incl ∘ b) y) r)
    (kill : ∀ v, P (diff (M := M) (F.incl ∘ b) y v) = 0)
    (R : E 2 ≃L[ℝ] E 2) (hR : ∀ v, P (diff (M := M) (A.incl ∘ a) t v) = R v) :
    Belt.Crossing o A F (A.incl (a t))
      (((LinearSignSpec.sign R : ℤ) : ℝ) * o.sign (F.incl (b y)) r *
        A.orient.sign (a t) p * F.orient.sign (b y) q) := by
  let slots := order (M := M) dim
  let U := diff (M := M) (A.incl ∘ a) t
  let V' := diff (M := M) (F.incl ∘ b) y
  have span : LinearMap.range U ⊔ LinearMap.range V' = ⊤ := by
    unfold U V'
    rw [liftRange A ha ia,liftRange F hb ib]
    exact tr (b y) hit
  obtain ⟨c,lc,rc⟩ := joinedFrame (x := A.incl (a t)) slots U V' span
  let ij := (Equiv.sumCongr (finCongr A.dim) (finCongr F.dim)).trans slots
  refine ⟨a t,b y,p,q,c,ij,rfl,hit.symm,?_,?_,?_,?_,?_⟩
  · intro i
    simp [ij,slots,order]
  · intro i
    simp [ij,slots,order,A.dim]
  · intro i
    obtain ⟨l,rfl⟩ := (finCongr A.dim.symm).surjective i
    have h := mfderiv_comp t ((A.embedded.1.1 _).mdifferentiableAt (by simp))
      ((ha t).mdifferentiableAt (by simp))
    apply heq_of_eq
    simp only [ij,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,finCongr_apply,
      Fin.cast_cast,Fin.cast_refl,lc,U,diff,h]
    exact congrArg (mfderiv A.domain.model M.model A.incl (a t)) (ep l).symm
  · intro i
    obtain ⟨l,rfl⟩ := (finCongr F.dim.symm).surjective i
    have h := mfderiv_comp y ((F.embedded.1.1 _).mdifferentiableAt (by simp))
      ((hb y).mdifferentiableAt (by simp))
    change HEq (c _) ((mfderiv F.domain.model M.model F.incl (b y) : Model F.domain →L[ℝ] Model M) _)
    apply heq_of_eq
    simp only [ij,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,finCongr_apply,
      Fin.cast_cast,Fin.cast_refl,rc,V',diff,h]
    exact congrArg (mfderiv F.domain.model M.model F.incl (b y)) (eq l).symm
  · have law := normalBlockSign (x := A.incl (a t)) o slots r c P V' R
      (ContinuousLinearEquiv.refl ℝ (E k)) hr.1 kill hr.2
      (fun i => (congrArg P (lc i)).trans (hR _)) rc
    have er : o.sign (A.incl (a t)) r = o.sign (F.incl (b y)) r := by
      change (fun z => o.sign z r) (A.incl (a t)) = _
      exact congrArg (fun z => o.sign z r) hit
    rw [law,er,detUnit_val]
    have ee : detUnit (ContinuousLinearEquiv.refl ℝ (E k)) = 1 := by
      unfold detUnit
      rw [show (ContinuousLinearEquiv.refl ℝ (E k)).toLinearEquiv = LinearEquiv.refl ℝ (E k) from rfl, LinearEquiv.det_refl]
      norm_num
    rw [ee]; simp

lemma paramGerm (A : Belt.Sphere M 2) (F : Belt.Sphere M k)
    (dim : 2 + k = M.dim) (u : A.domain ≃ₜ Surface 2)
    (q : SphereParam 2) (t : E 2)
    (ha : ContMDiff 𝓘(ℝ,E 2) A.domain.model ∞ (u.symm ∘ q.p))
    (ia : ∀ w, Function.Bijective (mfderiv 𝓘(ℝ,E 2) A.domain.model (u.symm ∘ q.p) w))
    (tr : ∀ x, PositionSpec.transverse A.domain M A.incl F.toStratum x)
    (P : M → E 2) (zero : ∀ y, P (F.incl y) = 0)
    (hp : ∀ y, ContMDiffAt M.model 𝓘(ℝ,E 2) ∞ P (F.incl y))
    (sur : ∀ y, Function.Surjective (normalMap P (F.incl y)))
    (y : F.domain) (hit : A.incl (u.symm (q.p t)) = F.incl y) :
    ∃ R : E 2 ≃L[ℝ] E 2,
      Germ ((P ∘ A.incl ∘ u.symm) ∘ (q.atPoint t).e) R ∧
      ∀ v, normalMap P (F.incl y) (diff (M := M) (A.incl ∘ u.symm ∘ q.p) t v) = R v := by
  let a := A.incl ∘ u.symm ∘ q.p
  let Q := normalMap P (F.incl y)
  let U := diff (M := M) a t
  have span : LinearMap.range U ⊔ LinearMap.ker Q = ⊤ := by
    unfold U a Q normalMap
    rw [liftRange A ha ia,kernel_eq F dim P zero y (hp y) (sur y)]
    exact tr _ y hit
  have ont : Function.Surjective (Q.comp U) := by
    intro z
    obtain ⟨v,rfl⟩ := sur y z
    obtain ⟨_,⟨w,rfl⟩,c,hc,he⟩ := Submodule.mem_sup.mp
      (show v ∈ LinearMap.range U ⊔ LinearMap.ker Q by rw [span]; trivial)
    exact ⟨w,by change Q (U w) = Q v; rw [← he,map_add,LinearMap.mem_ker.mp hc,add_zero]⟩
  let R := (LinearEquiv.ofBijective (Q.comp U)
    ⟨LinearMap.injective_iff_surjective.mpr ont,ont⟩).toContinuousLinearEquiv
  have ht : a t = F.incl y := hit
  have dp : ContMDiffAt M.model 𝓘(ℝ,E 2) ∞ P (a t) := ht.symm ▸ hp y
  have da : ContMDiff 𝓘(ℝ,E 2) M.model ∞ a := A.embedded.1.1.comp ha
  have dh : ContDiffAt ℝ 1 (P ∘ a) t :=
    (contMDiffAt_iff_contDiffAt.mp (dp.comp t (da t))).of_le (by simp)
  have dr : HasFDerivAt (P ∘ a) R.toContinuousLinearMap t := by
    have h := mfderiv_comp t (dp.mdifferentiableAt (by simp)) ((da t).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    have ee : (mfderiv M.model 𝓘(ℝ,E 2) P (a t) : Model M →L[ℝ] E 2) =
        mfderiv M.model 𝓘(ℝ,E 2) P (F.incl y) := by rw [ht]
    rw [ee] at h
    change fderiv ℝ (P ∘ a) t = R.toContinuousLinearMap at h
    rw [← h]
    exact (dh.differentiableAt one_ne_zero).hasFDerivAt
  let f : E 2 → E 2 := fun x => x + t
  have fe : f 0 = t := zero_add _
  have df : HasFDerivAt f (ContinuousLinearMap.id ℝ (E 2)) 0 := (hasFDerivAt_id 0).add_const t
  refine ⟨R,?_,fun v => rfl⟩
  change Germ ((P ∘ a) ∘ f) R
  refine ⟨by simp only [Function.comp_apply,fe,ht,zero],?_,?_⟩
  · exact (show ContDiffAt ℝ 1 (P ∘ a) (f 0) from fe.symm ▸ dh).comp 0
      (contDiffAt_id.add contDiffAt_const)
  · exact (show HasFDerivAt (P ∘ a) R.toContinuousLinearMap (f 0) from fe.symm ▸ dr).comp 0 df

lemma oppositeParam (q : SphereParam 2) (t t' : E 2) {g h : Surface 2 → E 2}
    (hg : opposite g (q.p t) (q.p t'))
    (e : g =ᶠ[𝓝 (q.p t)] h) (e' : g =ᶠ[𝓝 (q.p t')] h)
    {R S : E 2 ≃L[ℝ] E 2}
    (r : Germ (h ∘ (q.atPoint t).e) R) (s : Germ (h ∘ (q.atPoint t').e) S) :
    (LinearSignSpec.sign R : ℝ) = -(LinearSignSpec.sign S : ℝ) := by
  obtain ⟨w,d,hw,p,p',u,v,U,V,hp,hp',hu,hv,neg⟩ := hg
  obtain ⟨m,hm,_⟩ := signAt (q.atPoint t) (by decide) w hw d
  let : T2Space (Surface 2) := (PairedSignSpec.round 2).symm.t2Space
  have hm' : Signed ℤ (q.atPoint t') m (boundaryAt d w (q.p t')) :=
    shiftedConst q.p q.full t t' _ m hm
  have a := localSign p (q.atPoint t) e hu r (boundaryGenerator (by decide) d w hw _) hp hm
  have b := localSign p' (q.atPoint t') e' hv s (boundaryGenerator (by decide) d w hw _) hp' hm'
  rw [a,b,← mul_neg] at neg
  exact_mod_cast mul_left_cancel₀ m.ne_zero neg

/-- Use one patch on each sphere. The two crossing signs differ only by
the normal determinants since the three frame signs are constant. -/
theorem compareWithOrientation (A : Belt.Sphere M 2) (F : Belt.Sphere M k)
    (dim : 2 + k = M.dim) (hk : 1 ≤ k) (o : GEO12.Orientation M)
    (u : A.domain ≃ₜ Surface 2) (hu : ParamPlots A u)
    (v : F.domain ≃ₜ Surface k) (hv : ParamPlots F v)
    (tr : ∀ x, PositionSpec.transverse A.domain M A.incl F.toStratum x)
    (P : M → E 2) (zero : ∀ y, P (F.incl y) = 0)
    (hp : ∀ y, ContMDiffAt M.model 𝓘(ℝ,E 2) ∞ P (F.incl y))
    (sur : ∀ y, Function.Surjective (normalMap P (F.incl y)))
    (x z : Surface 2) (hx : A.incl (u.symm x) ∈ range F.incl)
    (hz : A.incl (u.symm z) ∈ range F.incl)
    (g : Surface 2 → E 2) (hg : opposite g x z)
    (ex : g =ᶠ[𝓝 x] P ∘ A.incl ∘ u.symm) (ez : g =ᶠ[𝓝 z] P ∘ A.incl ∘ u.symm) :
    ∃ s, Belt.Crossing o A F (A.incl (u.symm x)) s ∧
      Belt.Crossing o A F (A.incl (u.symm z)) (-s) := by
  obtain ⟨q,t,t',rfl,rfl⟩ := commonParam (by decide) x z
  obtain ⟨y,hy⟩ := hx
  obtain ⟨y',hy'⟩ := hz
  obtain ⟨w,j,j',ej,ej'⟩ := commonParam hk (v y) (v y')
  let a := u.symm ∘ q.p
  let b := v.symm ∘ w.p
  have hit : A.incl (a t) = F.incl (b j) := by
    rw [show b j = y by simp [b,ej]]; exact hy.symm
  have hit' : A.incl (a t') = F.incl (b j') := by
    rw [show b j' = y' by simp [b,ej']]; exact hy'.symm
  obtain ⟨da,ia⟩ := regularLift A u hu q
  obtain ⟨db,ib⟩ := regularLift F v hv w
  obtain ⟨p,ep,sp⟩ := framesAlong da ia A.dim A.orient
  obtain ⟨l,el,sl⟩ := framesAlong db ib F.dim F.orient
  obtain ⟨c,hc⟩ := beltFrames F dim P zero hp sur db ib (order (M := M) dim) o
  obtain ⟨R,hr,er⟩ := paramGerm A F dim u q t da ia tr P zero hp sur _ hit
  obtain ⟨S,hs,es⟩ := paramGerm A F dim u q t' da ia tr P zero hp sur _ hit'
  have neg := oppositeParam q t t' hg ex ez hr hs
  have r := crossingFormula A F dim o da db ia ib t j hit (tr _) (p t) (l j) (c j)
    (ep t) (el j) _ (hc j).1 (hc j).2.1 R er
  have s := crossingFormula A F dim o da db ia ib t' j' hit' (tr _) (p t') (l j') (c j')
    (ep t') (el j') _ (hc j').1 (hc j').2.1 S es
  rw [sp,sl,(hc j).2.2,neg,neg_mul,neg_mul,neg_mul] at r
  rw [sp,sl,(hc j').2.2] at s
  exact ⟨_,r,by rw [neg_neg]; exact s⟩

namespace Seam
open TraceCompare TraceCompare.Graph Topology
open private signPull from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceOrient

structure Push (s r : ℝ) where
  b : ℝ
  sb : s < b
  br : b < r
  f : Plane → Plane
  g : Plane → Plane
  smooth : ContDiff ℝ ∞ f
  back : ContDiff ℝ ∞ g
  inv : Function.LeftInverse g f
  maps : MapsTo f (leftHalf r) (leftHalf r)
  off : ∀ p ∈ leftHalf r, f p ∉ square s
  fix : ∀ p, p ∉ square b → f p = p

/-- Move the old half of the seam out of the rounding support. The transverse
coordinate selects an increasing diffeomorphism of the inward coordinate. -/
lemma pushExists {s r : ℝ} (hs : 0 < s) (hr : s < r) : Nonempty (Push s r) := by
  obtain ⟨b,sb,br⟩ := exists_between hr
  obtain ⟨a,sa,ab⟩ := exists_between sb
  let δ := (a-s)/2
  have hd : 0 < δ := by unfold δ; linarith
  let η : ContDiffBump (0:ℝ) := ⟨δ/2,δ,by linarith,by linarith⟩
  let χ : ContDiffBump (0:ℝ) := ⟨s,b,hs,sb⟩
  let h := fun w : ℝ => s * η w
  have fit : Fits (a/2) h := by
    refine ⟨contDiff_const.mul η.contDiff,fun w hw => ?_⟩
    rcases le_total δ |w| with e|e
    · rw [show h w = 0 by unfold h; rw [η.zero_of_le_dist (by simpa [Real.dist_eq,η]),mul_zero],
        abs_zero]
      linarith [abs_nonneg w]
    · have mn := mul_nonneg hs.le (η.nonneg (x := w))
      have mx := mul_le_mul_of_nonneg_left (η.le_one (x := w)) hs.le
      rw [show |h w| = s * η w from abs_of_nonneg mn]
      unfold δ at e
      linarith
  have fit0 : Fits (a/2) (fun _ => 0) :=
    ⟨contDiff_const,fun w hw => by rw [abs_zero]; linarith [abs_nonneg w]⟩
  obtain ⟨F,G,dF,dG,H⟩ := move_of_fits (b := b/2) (by linarith) fit0 fit (by
    intro w hw
    have hh : δ ≤ |w| := by unfold δ; linarith
    unfold h
    rw [η.zero_of_le_dist (by simpa [Real.dist_eq,η]),mul_zero])
  let W := fun v : ℝ => b * (1-χ v)
  have dw : ContDiff ℝ ∞ W := contDiff_const.mul (contDiff_const.sub χ.contDiff)
  have fix (p : Plane) (hp : p ∉ square b) : F (W p.2,p.1) = p.1 := by
    apply (H _).2.2.2.1
    by_cases hv : |p.2| < b
    · linarith [le_of_not_gt (fun hu => hp ⟨hu,hv⟩),abs_nonneg (W p.2)]
    · have ez : χ p.2 = 0 := χ.zero_of_le_dist (by simpa [Real.dist_eq,χ] using le_of_not_gt hv)
      simp only [W,ez,sub_zero,mul_one]
      linarith [le_abs_self b,abs_nonneg p.1]
  refine ⟨⟨b,sb,br,fun p => (F (W p.2,p.1),p.2),fun p => (G (W p.2,p.1),p.2),
    (dF.comp ((dw.comp contDiff_snd).prodMk contDiff_fst)).prodMk contDiff_snd,
    (dG.comp ((dw.comp contDiff_snd).prodMk contDiff_fst)).prodMk contDiff_snd,
    fun p => Prod.ext ((H _).2.1 _) rfl,?_,?_,fun p hp => Prod.ext (fix p hp) rfl⟩⟩
  · intro p hp
    have pos : 0 ≤ F (W p.2,p.1) := by
      apply le_trans _ ((H (W p.2)).1.monotone hp.2)
      change 0 ≤ F (W p.2,0)
      rw [(H _).2.2.2.2]
      exact mul_nonneg hs.le η.nonneg
    refine ⟨⟨?_,hp.1.2⟩,pos⟩
    change |F (W p.2,p.1)| < r
    rw [abs_of_nonneg pos]
    calc
      _ < F (W p.2,r) := (H _).1 ((abs_lt.mp hp.1.1).2)
      _ = r := fix (r,p.2) (fun h => (not_lt.mpr (br.le.trans (le_abs_self r))) h.1)
  · intro p hp bad
    have eq : W p.2 = 0 := by
      have m : |p.2| < s := bad.2
      unfold W
      rw [χ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall,Real.dist_eq,χ] using m.le)]
      ring
    have m : |F (W p.2,p.1)| < s := bad.1
    rw [eq] at m
    have e : F (0,0) = s := by
      rw [(H 0).2.2.2.2]
      unfold h
      rw [η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le),mul_one]
    exact (not_lt.mpr (e.symm.le.trans ((H 0).1.monotone hp.2))) (abs_lt.mp m).2

variable {q : ℕ} {W Y : Body.{0} (d+1)} {a : Wall k q → W.X}

lemma away (S : Attachment W Y a) (x : W.X) (hx : x ∉ range S.rounding.left) :
    matchesAt (charts W.smooth) (charts Y.smooth) S.old x := by
  let R := S.rounding
  have hz : S.old x ∉ R.zone := by
    rintro ⟨⟨z,y⟩,_,hy⟩
    let p := R.change.symm y
    have eq : R.chart (z,R.change p) = S.old x := by
      unfold p; rw [R.change.apply_symm_apply]; exact hy
    by_cases hu : 0 ≤ p.val.1
    · let l : Rim k q × leftHalf R.radius := (z,⟨p.val,p.property.1,hu⟩)
      exact hx ⟨l,S.oldEmb.injective ((R.oldChart l).trans eq)⟩
    let l : Rim k q × quadrant R.radius :=
      (z,⟨p.val,p.property.1,le_of_not_ge hu,p.property.2.resolve_left hu⟩)
    obtain ⟨w,_,hw⟩ := (S.meet x (R.right l)).mp ((R.blockChart l).trans eq).symm
    exact hu ((R.rightWall l).mp ⟨w,hw⟩).ge
  by_cases h : x ∈ range a
  · obtain ⟨z,rfl⟩ := h
    exact (Reorder.Germs.Extension.signedMatches (S.glue z hz)).1
  exact S.original x hz h

lemma compactHalf {b r : ℝ} (h : b < r) :
    IsCompact {p : leftHalf r | |p.val.1| ≤ b ∧ |p.val.2| ≤ b} := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  let I := Icc (-b) b
  have eq : Subtype.val '' {p : leftHalf r | |p.val.1| ≤ b ∧ |p.val.2| ≤ b} =
      (I ×ˢ I) ∩ {p : Plane | 0 ≤ p.1} := by
    ext p
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨abs_le.mp ht.1,abs_le.mp ht.2⟩,t.property.2⟩
    rintro ⟨⟨hu,hv⟩,hh⟩
    have u := abs_le.mpr hu
    have v := abs_le.mpr hv
    exact ⟨⟨p,⟨u.trans_lt h,v.trans_lt h⟩,hh⟩,⟨u,v⟩,rfl⟩
  rw [eq]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const continuous_fst)

lemma patch {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [T2Space X]
    (i : Z → X) (hi : IsOpenEmbedding i) {K : Set Z} (hk : IsCompact K)
    (e : Z → Z) (ce : Continuous e) (ie : Function.Injective e) (fix : ∀ z ∉ K, e z = z) :
    ∃ f : X → X, Continuous f ∧ Function.Injective f ∧ f ∘ i = i ∘ e ∧
      ∀ x ∉ range i, f =ᶠ[𝓝 x] id := by
  classical
  let f := fun x => if h : x ∈ range i then i (e h.choose) else x
  have eq (z) : f (i z) = i (e z) := by
    have m : i z ∈ range i := mem_range_self _
    unfold f; rw [dite_eq_left m,hi.injective m.choose_spec]
  have outside (x) (hx : x ∉ range i) : f =ᶠ[𝓝 x] id := by
    filter_upwards [(hk.image hi.continuous).isClosed.isOpen_compl.mem_nhds
      (show x ∉ i '' K from fun h => hx (image_subset_range _ _ h))] with y hy
    by_cases h : y ∈ range i
    · obtain ⟨z,rfl⟩ := h
      rw [eq,fix z (fun h => hy ⟨z,h,rfl⟩)]; rfl
    exact dite_eq_right h
  refine ⟨f,continuous_iff_continuousAt.mpr ?_,?_,funext eq,outside⟩
  · intro x
    by_cases h : x ∈ range i
    · obtain ⟨z,rfl⟩ := h
      rw [← hi.continuousAt_iff,show f ∘ i = i ∘ e from funext eq]
      exact (hi.continuous.comp ce).continuousAt
    exact continuousAt_id.congr (outside x h).symm
  intro x y h
  by_cases hx : x ∈ range i
  · obtain ⟨z,rfl⟩ := hx
    rw [eq] at h
    by_cases hy : y ∈ range i
    · obtain ⟨w,rfl⟩ := hy
      rw [eq] at h
      exact congrArg i (ie (hi.injective h))
    exact (hy ⟨_,h.trans (outside _ hy).eq_of_nhds⟩).elim
  by_cases hy : y ∈ range i
  · obtain ⟨w,rfl⟩ := hy
    rw [eq] at h
    exact (hx ⟨_,h.symm.trans (outside _ hx).eq_of_nhds⟩).elim
  exact (outside _ hx).eq_of_nhds.symm.trans (h.trans (outside _ hy).eq_of_nhds)

/-- The original inclusion may be merely topological in the rounding zone.
Compress the old body there and test both directions in the seam plots. -/
lemma roundedEmbedding [CompactSpace W.X] (S : Attachment W Y a) :
    ∃ f, IsSmoothEmbedding W.smooth Y.smooth f := by
  let R := S.rounding
  obtain ⟨B⟩ := pushExists R.pos R.small
  let X := Rim k q × leftHalf R.radius
  let e : X → X := fun p => (p.1,⟨B.f p.2.val,B.maps p.2.property⟩)
  have ce : Continuous e := continuous_fst.prodMk
    ((B.smooth.continuous.comp continuous_snd.subtype_val).subtype_mk _)
  have ie : Function.Injective e := fun x y h => Prod.ext (show x.1 = y.1 from (congrArg Prod.fst h : (e x).1 = (e y).1))
    (Subtype.ext (B.inv.injective (show B.f x.2.val = B.f y.2.val from congrArg (fun p : X => p.2.val) h)))
  let : T2Space W.X := W.smooth.topologicalManifold.hausdorff
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  let cs (n : ℕ) : CompactSpace (HandleData.Sphere n) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere,dist_zero_right] using! isCompact_sphere (0 : V n) 1
  have hk := (isCompact_univ (X := Rim k q)).prod (compactHalf B.br)
  obtain ⟨f,cf,inj,eq,out⟩ := patch R.left R.leftProduct.1 hk e ce ie (by
    intro z hz
    exact Prod.ext rfl (Subtype.ext (B.fix _ (fun m => hz ⟨trivial,m.1.le,m.2.le⟩))))
  let j := S.old ∘ f
  have emb : IsEmbedding j := S.oldEmb.comp (cf.isClosedEmbedding inj).isEmbedding
  suffices h : ∀ x, matchesAt (charts W.smooth) (charts Y.smooth) j x from
    ⟨j,DGlue.embeddingOfMatches emb (DGlue.smoothOfMatches emb.continuous h) h⟩
  intro x n s p t pt
  by_cases hx : x ∈ range R.left
  · obtain ⟨l,hl⟩ := hx
    let u : X → Rim k q × R.domain := fun z =>
      (z.1,R.change ⟨(e z).2.val,(e z).2.property.1,Or.inl (e z).2.property.2⟩)
    have ju : j ∘ R.left = R.chart ∘ u := by
      change S.old ∘ (f ∘ R.left) = _
      rw [eq]
      exact funext fun z => R.oldChart (e z)
    have test (cp : ContinuousAt p t) : charts W.smooth s p t ↔ charts Y.smooth s (j ∘ p) t := by
      obtain ⟨g,_,eg⟩ := Resolution.lift_germ R.leftProduct.1 cp ⟨l,hl.trans pt.symm⟩
      have ej : R.chart ∘ u ∘ g =ᶠ[𝓝 t] j ∘ p := by
        change (R.chart ∘ u) ∘ g =ᶠ[𝓝 t] _
        rw [← ju]; exact eg.fun_comp j
      refine (DGlue.chartsCongr W.smooth eg).symm.trans
        ((R.leftProduct.2 _ n s g t rfl).symm.trans (Iff.trans ?_
          ((R.product.2 _ n s (u ∘ g) t rfl).trans (DGlue.chartsCongr Y.smooth ej))))
      have eu (z : X) : (u z).2.val = B.f z.2.val :=
        R.fixed _ (B.off _ z.2.property)
      let I := fun z : X => (z.1.1.val,z.1.2.val,z.2.val)
      let J := fun z : X => (z.1.1.val,z.1.2.val,(u z).2.val)
      change ambient I s g t ↔ ambient J s g t
      constructor
      · exact Resolution.plane_plot (i := I) (j := J) B.smooth (fun z => Prod.ext rfl (Prod.ext rfl (eu z)))
      exact Resolution.plane_plot (i := J) (j := I) B.back (fun z => Prod.ext rfl
        (Prod.ext rfl (show z.2.val = B.g (u z).2.val by rw [eu,B.inv _])))
    exact ⟨fun h => (test h.1).mp h,fun h =>
      (test (emb.isInducing.continuousAt_iff.mpr h.1)).mpr h⟩
  have test (cp : ContinuousAt p t) : charts W.smooth s p t ↔ charts Y.smooth s (j ∘ p) t := by
    have h : j ∘ p =ᶠ[𝓝 t] S.old ∘ p :=
      ((out _ (pt.symm ▸ hx)).comp_tendsto cp.tendsto).fun_comp S.old
    exact (away S x hx n s p t pt).trans (DGlue.chartsCongr Y.smooth h.symm)
  exact ⟨fun h => (test h.1).mp h,fun h =>
    (test (emb.isInducing.continuousAt_iff.mpr h.1)).mpr h⟩

open SmoothManifolds.OrientationData

lemma pull {n m : ℕ} {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {i j : SmoothManifolds.ModelKind} {S : JointTopology.Manifold n i X}
    {T : JointTopology.Manifold m j Z} {f : X → Z} (dim : n = m)
    (hf : IsSmoothEmbedding S T f) (v : Nonempty (Orientation T)) :
    Nonempty (Orientation S) := by
  subst m
  obtain ⟨o⟩ := v
  choose E hE using DGlue.embeddingEquiv S T f hf
  obtain ⟨w,_⟩ := signPull f hf.1 o E hE
  exact ⟨w⟩

lemma pullMatches {n m : ℕ} {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {i j : SmoothManifolds.ModelKind} {S : JointTopology.Manifold n i X}
    {T : JointTopology.Manifold m j Z} {f : X → Z} (dim : n = m)
    (emb : Topology.IsEmbedding f) (h : ∀ x, matchesAt (charts S) (charts T) f x)
    (v : Nonempty (Orientation T)) : Nonempty (Orientation S) := by
  subst m
  exact pull rfl (DGlue.embeddingOfMatches emb (DGlue.smoothOfMatches emb.continuous h) h) v

lemma diffeo {n m : ℕ} {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {i j : SmoothManifolds.ModelKind} {S : JointTopology.Manifold n i X}
    {T : JointTopology.Manifold m j Z} {f : X → Z} (dim : n = m)
    (hf : IsDiffeomorphism S T f) (v : Nonempty (Orientation T)) :
    Nonempty (Orientation S) := by
  subst m
  obtain ⟨hs,g,hg,hl,hr⟩ := hf
  let e : X ≃ₜ Z := ⟨⟨f,g,hl,hr⟩,continuous_iff_continuousAt.mpr (fun x => (hs x).1),
    continuous_iff_continuousAt.mpr (fun y => (hg y).1)⟩
  exact pull rfl (DGlue.embeddingOfMatches (S := S) (T := T) e.isEmbedding hs
    (fun _ _ _ p t _ => DGlue.diffeoPlots ⟨hs,g,hg,hl,hr⟩ p t)) v

lemma throughBatch [CompactSpace W.X] {F : Face W L} {G : Face Y N} {f ms}
    (b : Batch F k q G f ms) (v : Nonempty (Orientation Y.smooth)) :
    Nonempty (Orientation W.smooth) := by
  induction b with
  | start G f hf _ => exact diffeo rfl hf v
  | add prev _ _ step _ _ _ ih =>
    let := ReorderData.Upper.batchCompact prev
    obtain ⟨j,hj⟩ := roundedEmbedding step.glue
    exact ih (pull rfl hj v)

lemma throughStrip {F : Face W L} {G : Face Y L} {f}
    (b : Extension F G f) (v : Nonempty (Orientation Y.smooth)) :
    Nonempty (Orientation W.smooth) := by
  cases b with
  | skip => exact v
  | strip G s _ _ => exact pull rfl s.oldEmb v

/-- Pull the marked orientation back through the upper strip and each
attachment, then induce an orientation on the outgoing face of the cut. -/
lemma middleOrientation (B : IncomingManifold) (D : HCobordism B)
    {L N : HandleData.Closed.{0} B.M.dim} {C : Cobordism L N} (T : TwoLayer C 2)
    {f : D.val.W → C.W.X} (hf : IsDiffeomorphism D.val.W.presentation C.W.smooth f)
    (e : T.middle.X ≃ₜ M) (dm : M.dim = B.M.dim) (he : Identifies T.middle e) :
    Nonempty (GEO12.Orientation M) := by
  obtain ⟨w,_⟩ := Atlas.orientations D.val.W D.val.orientation
  obtain ⟨hs,g,hg,hl,hr⟩ := hf
  have c : Nonempty (Orientation C.W.smooth) :=
    diffeo D.val.incoming.dim.symm (f := g) ⟨hg,f,hs,hr,hl⟩ ⟨w⟩
  let := T.intermediate.compact
  obtain ⟨z⟩ := throughBatch T.upper.handles (throughStrip T.upper.extension c)
  obtain ⟨v,_⟩ := JointTopology.Surgery.TraceCharts.outgoingOrientation T.intermediate.outgoing z
  have h : ∀ x, matchesAt (charts M.presentation) (charts T.middle.smooth) e.symm x := by
    intro x n s p t _
    refine Iff.trans ?_ (he (e.symm ∘ p) t).symm
    rw [show e ∘ e.symm ∘ p = p from funext fun _ => e.apply_symm_apply _]
  obtain ⟨o⟩ := pullMatches dm e.symm.isEmbedding h ⟨v⟩
  exact ⟨Surgery.Rounding.fromIntrinsic o⟩

end Seam

theorem compare : BeltSignSpec.compare := by
  intro B D hd L N C T a b f _ _ hf _ _ M dm _ e he φ i j A F u v c ha hb reg
  have tr := transverse T hd e dm he φ i j A F u v ha hb reg
  refine ⟨tr,?_⟩
  intro x z _ hx hz g hg opp
  obtain ⟨o⟩ := Seam.middleOrientation B D T hf e dm he
  obtain ⟨H,hH⟩ := tubeExists T.lower.handles j
  have inj := Subtype.val_injective.comp T.lower.outgoing.embedding.2.1
  obtain ⟨w,hw⟩ := lowerPlots H e he F v (by omega) (by
    intro y p hp
    apply e.symm.injective
    rw [e.symm_apply_apply]
    apply inj
    change T.lower.outgoing.map _ = T.lower.outgoing.map _
    rw [hb,hH,hp])
  let P := H.proj ∘ e.symm
  have data (y : F.domain) := onBelt T j H hH (e.symm (F.incl y))
    ⟨_,(v y).property,(hb y).symm⟩
  have ec (t) : e.symm (A.incl (u.symm t)) = c t := by
    rw [ha,u.apply_symm_apply,e.symm_apply_apply]
  have cc : Continuous c := by
    rw [show c = e.symm ∘ A.incl ∘ u.symm from (funext ec).symm]
    exact e.symm.continuous.comp (A.embedded.2.continuous.comp u.symm.continuous)
  have meet (t) (ht : contact T c j t) : A.incl (u.symm t) ∈ range F.incl := by
    obtain ⟨r,hr,er⟩ := ht
    obtain ⟨y,hy⟩ := v.surjective ⟨r,hr⟩
    refine ⟨y,e.symm.injective (inj ?_)⟩
    change T.lower.outgoing.map _ = T.lower.outgoing.map _
    rw [hb,hy,ec]
    exact er
  have near (t) (ht : contact T c j t) : g =ᶠ[𝓝 t] P ∘ A.incl ∘ u.symm := by
    filter_upwards [nearBelt T j H hH c cc ht hg] with l hl
    simp only [P,Function.comp_apply,ec]
    exact hl
  obtain ⟨s,hs,hs'⟩ := compareWithOrientation A F (by omega) (by omega) o u
    (upperPlots T e he φ i A u ha) w hw tr P (fun y => (data y).2)
    (fun y => projectionSmooth H e he _ (F.inside (mem_range_self y)) (data y).1)
    (fun y => projectionOnto H e he _ (F.inside (mem_range_self y)) (data y).1 (data y).2)
    x z (meet x hx) (meet z hz) g opp (near x hx) (near z hz)
  rw [ha,u.apply_symm_apply] at hs hs'
  exact ⟨o,s,hs,hs'⟩

end IndexGeometry.TOP08.BeltSignComparison
