import Mathlib.Geometry.Manifold.Instances.Sphere
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.KinkLocalization
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CompactOrientation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_5
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.EvenKinkDegree
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.Degree

noncomputable section
open scoped unitInterval ContDiff Topology
open Set CategoryTheory
namespace IndexGeometry.TOP08.EvenKinkDegree
open GEO12 NormalMapSpec MiddleSpec EvenNormalTransition EvenIsolatedKink
open Columns P202Specs.SpheresDisks
set_option maxHeartbeats 1600000

variable {m : ℕ} {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
  {R : Representative (2*(m+1)) A} {S : Sphere (m+1)} {c : Core S.P R.M Z R.f}
  {hk : 3 ≤ m+1} (P Q : Presentation R S c hk)

private def transfer (z : Cone m) (v : E (m+1)) : E (m+1) :=
  ContinuousLinearMap.adjoint (Q.N z).toContinuousLinearMap (P.N z v)

private lemma transfer_eq (z : Cone m) (v : E (m+1)) :
    Q.N z (transfer P Q z v) = P.N z v := by
  have eq : Q.charts.point z = P.charts.point z := by
    apply S.smooth.2.1.injective
    obtain ⟨b,t,x⟩ := z
    rw [Q.charts.coord,P.charts.coord]
  have h : (P.N z v).ofLp ∈ range (fun w => (Q.N z w).ofLp) := by
    rw [Q.image,eq,← P.image]
    exact ⟨v,rfl⟩
  obtain ⟨w,hw⟩ := h
  have e : Q.N z w = P.N z v := congrArg (WithLp.toLp 2) hw
  unfold transfer
  rw [← e]
  exact congrArg (Q.N z) (DFunLike.congr_fun (Q.N z).adjoint_comp_self w)

private def move (z : Cone m) (p : sphere m) : sphere m :=
  ⟨transfer P Q z p.val, by
    rw [Metric.mem_sphere,dist_zero_right,← (Q.N z).norm_map, transfer_eq,(P.N z).norm_map]
    simpa only [Metric.mem_sphere,dist_zero_right] using p.property⟩

private lemma move_cont {X : Type} [TopologicalSpace X] {z : X → Cone m} {p : X → sphere m}
    (hz : Continuous z) (hp : Continuous p) : Continuous fun x => move P Q (z x) (p x) := by
  have h : Continuous fun x => (Q.N (z x)).toContinuousLinearMap :=
    continuous_clm_apply.mpr fun v => Q.cont.comp (hz.prodMk continuous_const)
  exact ((ContinuousLinearMap.adjoint.continuous.comp h).clm_apply
    (P.cont.comp (hz.prodMk (continuous_subtype_val.comp hp)))).subtype_mk _

private def poleMap (b : Bool) (p : sphere m) : C(sphere m,sphere m) :=
  ⟨move P Q (b,0,p), move_cont P Q continuous_const continuous_id⟩

private lemma pole_degree (b : Bool) (p : sphere m) :
    |P202Specs.Degree.degree m (TopCat.ofHom (poleMap P Q b p))| = 1 := by
  let f : sphere m ⟶ sphere m := TopCat.ofHom (poleMap P Q b p)
  let g : sphere m ⟶ sphere m := TopCat.ofHom (poleMap Q P b p)
  have h : f ≫ g = 𝟙 (sphere m) := by
    ext x : 1
    apply Subtype.ext
    apply (P.N (b,0,p)).injective
    change P.N _ (transfer Q P _ (transfer P Q _ x.val)) = P.N _ x.val
    rw [transfer_eq,transfer_eq]
  have e := P202.Degree.composition m f g
  rw [h,P202.Degree.identity] at e
  have d : P202Specs.Degree.degree m f ∣ 1 := ⟨_, e.trans (mul_comm _ _)⟩
  change |P202Specs.Degree.degree m f| = 1
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one d) with e | e <;> simp [e]

private lemma move_pole (b : Bool) (x p q : sphere m) :
    move P Q (b,0,x) q = poleMap P Q b p q := by
  apply Subtype.ext
  change transfer P Q (b,0,x) _ = transfer P Q (b,0,p) _
  unfold transfer
  rw [P.pole b x p,Q.pole b x p]

private lemma eval_cont {X : Type} [TopologicalSpace X] {x p : X → sphere m}
    (hx : Continuous x) (hp : Continuous p) :
    Continuous fun z => P.sectionMap (p z) (x z) := by
  have h : Continuous (fun z => op (P.a (x z)).val) :=
    (continuous_induced_rng (f := op) (g := fun z => (P.a (x z)).val)).mp
      (continuous_subtype_val.comp (P.a.continuous.comp hx))
  exact (h.clm_apply (continuous_subtype_val.comp hp)).subtype_mk _

theorem euler_point (p q : sphere m) : P.euler p = P.euler q := by
  have hn : 0 < m := by omega
  let : PathConnectedSpace (sphere m) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere
      (Module.lt_rank_of_lt_finrank (by simp [E,hn] : 1 < Module.finrank ℝ (E (m+1)))) 0 zero_le_one)
  obtain ⟨r⟩ := PathConnectedSpace.joined p q
  apply P202.Degree.homotopyInvariant m (TopCat.ofHom (P.sectionMap p)) (TopCat.ofHom (P.sectionMap q))
  exact { toFun := fun z => P.sectionMap (r z.1) z.2
          continuous_toFun := eval_cont P continuous_snd (r.continuous.comp continuous_fst)
          map_zero_left := fun x => by rw [r.source]; rfl
          map_one_left := fun x => by rw [r.target]; rfl }

theorem abs_euler_invariant (p q : sphere m) : |P.euler p| = |Q.euler q| := by
  let f := TopCat.ofHom (P.sectionMap p)
  let g := TopCat.ofHom (poleMap P Q true p)
  let h : sphere m ⟶ sphere m := TopCat.ofHom
    (⟨fun x => move P Q (true,1,x) (P.sectionMap p x),
      move_cont P Q (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        (P.sectionMap p).continuous⟩ : C(sphere m,sphere m))
  have hN : TopCat.Homotopy (f ≫ g) h :=
    { toFun := fun z => move P Q (true,z.1,z.2) (P.sectionMap p z.2)
      continuous_toFun := move_cont P Q (continuous_const.prodMk continuous_id)
        ((P.sectionMap p).continuous.comp continuous_snd)
      map_zero_left := fun x => move_pole P Q true x p _
      map_one_left := fun _ => rfl }
  let w := poleMap P Q false p p
  have hS : TopCat.Homotopy (TopCat.ofHom (Q.sectionMap w)) h :=
    { toFun := fun z => Q.sectionMap (move P Q (false,z.1,z.2) p) z.2
      continuous_toFun := eval_cont Q continuous_snd
        (move_cont P Q (continuous_const.prodMk continuous_id) continuous_const)
      map_zero_left := fun x => by rw [move_pole P Q false x p]; rfl
      map_one_left := fun x => by
        apply Subtype.ext
        apply (Q.N (true,1,x)).injective
        change Q.N _ (iso (Q.a x).val (transfer P Q (false,1,x) p.val)) =
          Q.N _ (transfer P Q (true,1,x) (iso (P.a x).val p.val))
        rw [Q.change,transfer_eq,transfer_eq,P.change] }
  have e := (P202.Degree.homotopyInvariant m _ _ hN).trans
    (P202.Degree.homotopyInvariant m _ _ hS).symm
  rw [P202.Degree.composition] at e
  change P202Specs.Degree.degree m g * P.euler p = Q.euler w at e
  rw [← euler_point Q w q,← e,abs_mul,pole_degree,one_mul]

section Local
open JointTopology.Kink Filter
variable {k : ℕ} [NeZero k] {H G : X k → Y k}

theorem old_nonzero (x : X k) (h : H =ᶠ[𝓝 x] fun y => (y,0)) :
    (tangentRange H x).mkQ (normalE k) ≠ 0 := by
  let L := (ContinuousLinearMap.id ℝ (X k)).prod (0 : X k →L[ℝ] X k)
  have he : H =ᶠ[𝓝 x] L := h
  intro hz
  obtain ⟨v,hv⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
  change fderiv ℝ H x v = normalE k at hv
  rw [he.fderiv_eq,L.fderiv] at hv
  have e : (0 : ℝ) = axis k 1 0 := congrFun (congrArg Prod.snd hv) 0
  simp [axis] at e

lemma root_bounds : 0 < rootSq ∧ rootSq < 1 := by
  unfold rootSq
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h' := Real.sqrt_nonneg 5
  constructor <;> nlinarith

lemma zero_card : (zeroSet k).card = 2 := by
  have h : axis k (Real.sqrt rootSq) ≠ axis k (-Real.sqrt rootSq) := by
    intro h
    have e := congrFun h 0
    simp [axis] at e
    linarith [Real.sqrt_pos.2 root_bounds.1]
  simp [zeroSet,h]

lemma zeros_inside {x : X k} (h : x ∈ zeroSet k) : radiusSq x < 1 := by
  have e (t : ℝ) : radiusSq (axis k t) = t^2 := by
    simp [radiusSq,axis,ite_pow]
  simp only [zeroSet,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl <;>
    simpa only [e,neg_sq,Real.sq_sqrt root_bounds.1.le] using root_bounds.2

theorem local_section (he : Even k) {s : ℝ}
    (flat : ∀ x ∈ JointTopology.Kink.disk k, H =ᶠ[𝓝 x] fun y => (y,0))
    (hc : normalChange H G s) :
    ∃ u : X k → Y k,
      (∀ x ∈ JointTopology.Kink.disk k, ContDiffAt ℝ ∞ u x ∧
        (2500 < radiusSq x → H =ᶠ[𝓝 x] G ∧
          (tangentRange G x).mkQ (u x) = (tangentRange G x).mkQ (normalE k)) ∧
        ((tangentRange G x).mkQ (u x) = 0 ↔ x ∈ zeroSet k)) ∧
      ∀ x ∈ zeroSet k, signedZero G u x s := by
  obtain ⟨u,hu,hs⟩ := hc (fun _ => normalE k)
    (fun x hx => ⟨contDiffAt_const,old_nonzero x (flat x hx)⟩)
  refine ⟨u,fun x hx => ?_,fun x hx => ?_⟩
  · simpa only [zeroSet,Finset.mem_insert,Finset.mem_singleton] using hu x hx
  · have hz (t : ℝ) (ht : t^2 = rootSq) : signedZero G u (axis k t) s := by
      obtain ⟨z,h,e⟩ := hs t ht
      rwa [← e he]
    simp only [zeroSet,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> apply hz <;> simp [Real.sq_sqrt root_bounds.1.le]

lemma sum_indices (s ε : ℤ) : (∑ _x ∈ zeroSet k, ε * s) = ε * 2 * s := by
  rw [Finset.sum_const,zero_card,nsmul_eq_mul]
  push_cast
  ring

end Local

open Filter JointTopology.Kink
section Patch
variable {n : ℕ} {i : Fin n} {a : Fin n → Core S.P R.M Z R.f}
  {L : Patch (m+1) S.P R.M (fun j => (a j).u) i} {s : ℝ} (D : Patch.Result a L s)

theorem patch_section (he : Even (m+1)) :
    let G := written L.e L.c D.d D.b.u
    ∃ u : X (m+1) → Y (m+1),
      (∀ x ∈ JointTopology.Kink.disk (m+1), ContDiffAt ℝ ∞ u x ∧
        (2500 < radiusSq x →
          (tangentRange G x).mkQ (u x) = (tangentRange G x).mkQ (normalE (m+1))) ∧
        ((tangentRange G x).mkQ (u x) = 0 ↔ x ∈ zeroSet (m+1))) ∧
      ∀ x ∈ zeroSet (m+1), signedZero G u x s := by
  obtain ⟨u,hu,hz⟩ := local_section he (fun x hx => (D.chart x hx).2.2.2.1) D.change
  exact ⟨u,fun x hx => ⟨(hu x hx).1,fun h => ((hu x hx).2.1 h).2,(hu x hx).2.2⟩,hz⟩

end Patch

section Degree
open JointTopology Asymptotics
open private appendDet from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_5

theorem linear_degree (hm : 2 ≤ m+1) (B : E (m+1) ≃L[ℝ] E (m+1)) :
    P202Specs.Degree.degree m (TopCat.ofHom
      (EulerOb.boundary (DiskSpec.intoLocal (m+1) ≫ LinearSignSpec.induced B))) =
      LinearSignSpec.sign B := by
  apply Eq.symm
  apply (P202.Degree.degreeAction m _).2
  have h := EulerOb.linear (m+1) hm B
  unfold EulerOb.Degree DiskDegree.B at h
  rw [show ((m+1 : ℕ) : ℤ)-1 = m by omega] at h
  exact h

private def interpolate {k : ℕ} (B : E k ≃L[ℝ] E k) (f : E k → E k)
    (t : I) (v : E k) := B v + t.val • (f v - B v)

private lemma avoids_zero {k : ℕ} (B : E k ≃L[ℝ] E k) {f : E k → E k}
    (h : HasFDerivAt f B.toContinuousLinearMap 0) (h0 : f 0 = 0) :
    ∀ᶠ v in 𝓝 (0 : E k), v ≠ 0 → ∀ t, interpolate B f t v ≠ 0 := by
  have e := (hasFDerivAt_iff_isLittleO_nhds_zero.mp h).trans_isBigO
    (B.isBigO_comp_rev (fun x => x) (𝓝 0))
  filter_upwards [e.def (by norm_num : (0 : ℝ) < 1/2)] with v hv
  simp only [zero_add,h0,sub_zero,ContinuousLinearEquiv.coe_coe] at hv
  intro hn t ht
  have hp : 0 < ‖B v‖ := norm_pos_iff.mpr (by simpa using hn)
  have he : t.val • (f v - B v) = -(B v) := eq_neg_of_add_eq_zero_right ht
  have he' := congrArg norm he
  rw [norm_smul,norm_neg,Real.norm_eq_abs,abs_of_nonneg t.property.1] at he'
  nlinarith [mul_le_of_le_one_left (norm_nonneg (f v - B v)) t.property.2]

private def unitVec {k : ℕ} (v : E (k+1)) (h : v ≠ 0) : sphere k :=
  ⟨‖v‖⁻¹ • v, by simp [norm_smul,h]⟩

private lemma unitVec_cont {X : Type} [TopologicalSpace X] {f : X → E (m+1)}
    (hf : Continuous f) (hn : ∀ x, f x ≠ 0) : Continuous fun x => unitVec (f x) (hn x) :=
  ((hf.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hn x)).smul hf).subtype_mk _

/-- On all sufficiently small spheres, normalization has the degree of the derivative. -/
theorem local_degree (hm : 2 ≤ m+1) (B : E (m+1) ≃L[ℝ] E (m+1))
    {f : E (m+1) → E (m+1)} (h : HasFDerivAt f B.toContinuousLinearMap 0)
    (h0 : f 0 = 0) (hc : ∀ᶠ x in 𝓝 0, ContinuousAt f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      ∃ g : C(sphere m,sphere m),
        (∀ x, (g x).val = ‖f (r • x.val)‖⁻¹ • f (r • x.val)) ∧
        P202Specs.Degree.degree m (TopCat.ofHom g) = LinearSignSpec.sign B := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp ((avoids_zero B h h0).and hc)
  refine ⟨δ,hδ,fun r hr hd => ?_⟩
  let v (x : sphere m) := r • x.val
  have cv : Continuous v := by unfold v; fun_prop
  have nv (x : sphere m) : ‖v x‖ = r := by
    rw [show v x = r • x.val from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
      mem_sphere_zero_iff_norm.mp x.property,mul_one]
  have hv (x) : v x ∈ Metric.ball (0 : E (m+1)) δ := by
    rwa [Metric.mem_ball,dist_zero_right,nv]
  have cf : Continuous (fun x => f (v x)) :=
    continuous_iff_continuousAt.mpr fun x => (hball (hv x)).2.comp cv.continuousAt
  let F (z : I × sphere m) := interpolate B f z.1 (v z.2)
  have ne (z) : F z ≠ 0 :=
    (hball (hv z.2)).1 (norm_pos_iff.mp ((nv z.2).symm ▸ hr)) z.1
  have cF : Continuous F := by
    have cb := (B.continuous.comp cv).comp (continuous_snd (X := I))
    exact cb.add ((continuous_subtype_val.comp continuous_fst).smul
      ((cf.comp continuous_snd).sub cb))
  let H : C(I × sphere m,sphere m) := ⟨_,unitVec_cont cF ne⟩
  let g : C(sphere m,sphere m) := ⟨fun x => H (1,x),H.continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  refine ⟨g,fun x => ?_,?_⟩
  · change ‖interpolate B f 1 (v x)‖⁻¹ • interpolate B f 1 (v x) = _
    simp [interpolate,v]
  rw [← linear_degree hm B]
  symm
  apply P202.Degree.homotopyInvariant
  refine { toFun := H
           continuous_toFun := H.continuous
           map_one_left := fun _ => rfl
           map_zero_left := fun x => ?_ }
  apply Subtype.ext
  change ‖interpolate B f 0 (v x)‖⁻¹ • interpolate B f 0 (v x) = ‖B x.val‖⁻¹ • B x.val
  simp only [interpolate,show (0 : I).val = 0 from rfl,zero_smul,add_zero,v,map_smul,norm_smul,
    Real.norm_eq_abs,abs_of_pos hr,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]

def centered {k : ℕ} (h : X k → X k) (x : X k) (v : E k) :=
  (cartesian k).symm (h (x + cartesian k v))

private lemma sign_prod {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.sign (a*b) = Real.sign a * ((if 0 < b then (1 : ℤ) else -1) : ℤ) := by
  rcases ha.lt_or_gt with ha|ha <;> rcases hb.lt_or_gt with hb|hb
  · simp [Real.sign_of_neg ha,Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb),hb.not_gt]
  · simp [Real.sign_of_neg ha,Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb),hb]
  · simp [Real.sign_of_pos ha,Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb),hb.not_gt]
  · simp [Real.sign_of_pos ha,Real.sign_of_pos (mul_pos ha hb),hb]

theorem signed_local_degree (hm : 2 ≤ m+1) {G u : X (m+1) → Y (m+1)}
    {x : X (m+1)} {s : ℝ} (hs : signedZero G u x s) :
    ∃ h : X (m+1) → X (m+1), ContDiffAt ℝ ∞ h x ∧
      (∀ᶠ y in 𝓝 x, basisDet G y ≠ 0 ∧
        (tangentRange G y).mkQ (u y) = (tangentRange G y).mkQ (liftQ (h y))) ∧
      h x = 0 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      ∃ g : C(sphere m,sphere m),
        (∀ z, (g z).val = ‖centered h x (r • z.val)‖⁻¹ • centered h x (r • z.val)) ∧
        Real.sign (basisDet G x) * (P202Specs.Degree.degree m (TopCat.ofHom g) : ℝ) = s := by
  obtain ⟨h,ch,hx,he,hJ,hS⟩ := hs
  refine ⟨h,ch,he,hx,?_⟩
  let D := fderiv ℝ h x
  let J := LinearMap.toMatrix' D.toLinearMap
  have hdet : J.det = D.toLinearMap.det := LinearMap.det_toMatrix' _
  change J.det ≠ 0 at hJ
  change JointTopology.DoubleData.orderedSign _ (qFrame (m+1) * J) = s at hS
  unfold JointTopology.DoubleData.orderedSign at hS
  rw [appendDet,hdet] at hS
  rw [hdet] at hJ
  let U := LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hJ)
  let e := cartesian (m+1)
  let B := (e.trans U.toContinuousLinearEquiv).trans e.symm
  have detB : (LinearEquiv.det B.toLinearEquiv).val = D.toLinearMap.det := by
    change (LinearEquiv.det ((e.symm.toLinearEquiv.symm.trans U).trans e.symm.toLinearEquiv)).val = _
    rw [LinearEquiv.det_conj,LinearEquiv.coe_det]
    exact congrArg LinearMap.det (LinearMap.coe_equivOfIsUnitDet _)
  have hB : HasFDerivAt (centered h x) B.toContinuousLinearMap 0 := by
    have hd : HasFDerivAt h D (x + e 0) := by
      rw [map_zero,add_zero]
      exact (ch.differentiableAt (by simp)).hasFDerivAt
    have h' := e.symm.hasFDerivAt.comp (0 : E (m+1)) (hd.comp (f := fun v => x + e v) (0 : E (m+1)) (e.hasFDerivAt.const_add x))
    convert h' using 1
    · rfl
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg e.symm (LinearMap.equivOfIsUnitDet_apply (isUnit_iff_ne_zero.mpr hJ) (e v))
  have hz : centered h x 0 = 0 := by simp [centered,hx]
  have hc : ∀ᶠ v in 𝓝 0, ContinuousAt (centered h x) v := by
    have t : Tendsto (fun v => x + e v) (𝓝 0) (𝓝 x) := by
      simpa using! (continuous_const.add e.continuous : Continuous fun v => x + e v).continuousAt
        (x := 0) |>.tendsto
    filter_upwards [t.eventually ((ch.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually
      (by simp))] with v hv
    have ha : ContinuousAt (fun w => x + e w) v := continuousAt_const.add e.continuousAt
    have hb : ContinuousAt (fun w => h (x + e w)) v := hv.continuousAt.comp (f := fun w => x + e w) ha
    exact e.symm.continuousAt.comp hb
  obtain ⟨δ,hδ,hh⟩ := local_degree hm B hB hz hc
  refine ⟨δ,hδ,fun r hr hr' => ?_⟩
  obtain ⟨g,hg,hd⟩ := hh r hr hr'
  refine ⟨g,hg,?_⟩
  rw [hd,LinearSignSpec.sign,detB,← sign_prod he.self_of_nhds.1 hJ]
  exact hS

end Degree

/-- The normalized quotient germs, with tangent-first orientation corrections,
contribute twice the prescribed sign in the patch coordinates. -/
theorem patch_degrees {n : ℕ} {i : Fin n} {a : Fin n → Core S.P R.M Z R.f}
    {L : Patch (m+1) S.P R.M (fun j => (a j).u) i} {s : ℤ}
    (D : Patch.Result a L (s : ℝ)) (hm : 4 ≤ m+1) (he : Even (m+1)) :
    let G := written L.e L.c D.d D.b.u
    ∃ (u : X (m+1) → Y (m+1))
      (g : X (m+1) → C(sphere m,sphere m)),
      (∀ x ∈ JointTopology.Kink.disk (m+1), ContDiffAt ℝ ∞ u x ∧
        (2500 < radiusSq x →
          (tangentRange G x).mkQ (u x) = (tangentRange G x).mkQ (normalE (m+1))) ∧
        ((tangentRange G x).mkQ (u x) = 0 ↔ x ∈ zeroSet (m+1))) ∧
      (∀ x ∈ zeroSet (m+1), ∃ (h : X (m+1) → X (m+1)) (r : ℝ), 0 < r ∧ h x = 0 ∧
        (∀ y, radiusSq (y-x) ≤ r^2 → basisDet G y ≠ 0 ∧
          (tangentRange G y).mkQ (u y) = (tangentRange G y).mkQ (liftQ (h y))) ∧
        (∀ z, (g x z).val = ‖centered h x (r • z.val)‖⁻¹ • centered h x (r • z.val))) ∧
      (∑ x ∈ zeroSet (m+1), Real.sign (basisDet G x) *
        (P202Specs.Degree.degree m (TopCat.ofHom (g x)) : ℝ)) = 2 * (s : ℝ) := by
  classical
  intro G
  obtain ⟨u,hu,hz⟩ := patch_section D he
  have aux (x) (hx : x ∈ zeroSet (m+1)) :
      ∃ g : C(sphere m,sphere m),
        (∃ (h : X (m+1) → X (m+1)) (r : ℝ), 0 < r ∧ h x = 0 ∧
          (∀ y, radiusSq (y-x) ≤ r^2 → basisDet G y ≠ 0 ∧
            (tangentRange G y).mkQ (u y) = (tangentRange G y).mkQ (liftQ (h y))) ∧
          (∀ z, (g z).val = ‖centered h x (r • z.val)‖⁻¹ • centered h x (r • z.val))) ∧
        Real.sign (basisDet G x) * (P202Specs.Degree.degree m (TopCat.ofHom g) : ℝ) = s := by
    obtain ⟨h,_,hh,h0,δ,hδ,hd⟩ := signed_local_degree (by omega) (hz x hx)
    obtain ⟨b,hb,hball⟩ := Metric.mem_nhds_iff.mp hh
    obtain ⟨r,hr,hmin⟩ := exists_between (lt_min hδ hb)
    obtain ⟨g,hg,hs⟩ := hd r hr (lt_min_iff.mp hmin).1
    refine ⟨g,⟨h,r,hr,h0,fun y hy => hball ?_,hg⟩,hs⟩
    rw [Metric.mem_ball,dist_eq_norm]
    apply lt_of_le_of_lt _ (lt_min_iff.mp hmin).2
    apply (pi_norm_le_iff_of_nonneg hr.le).mpr
    intro j
    have hj := Finset.single_le_sum (f := fun i => (y-x) i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    rw [Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq (hj.trans hy) hr.le
  let : Nonempty C(sphere m,sphere m) := ⟨ContinuousMap.id _⟩
  choose! g hg hs using aux
  refine ⟨u,g,hu,hg,?_⟩
  rw [Finset.sum_congr rfl hs,Finset.sum_const,zero_card,nsmul_eq_mul]
  norm_num


namespace Localization
open P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open P202.LocalOrientation P202.CompactOrientation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {T : Type} [TopologicalSpace T] {K L U : Set T} {k : ℕ}

lemma map_avoids {D : Pair.{0}} (f : D ⟶ supportedPair T K)
    (hf : ∀ x, f.map x ∉ K) (a : (H k).obj D) : (H k).map f a = 0 := by
  let g : D ⟶ supportedPair D.space ∅ := ⟨𝟙 _,fun _ _ h => h⟩
  let h : supportedPair D.space ∅ ⟶ supportedPair T K := ⟨f.map,fun x _ => hf x⟩
  have e : f = g ≫ h := PairMap.ext _ _ rfl
  have hz : (H k).map g a = 0 :=
    (ModuleCat.isZero_iff_subsingleton.mp (emptySupport_isZero ℤ k)).elim _ _
  rw [e,Functor.map_comp,ModuleCat.comp_apply,hz,map_zero]

lemma union_ext (hK : IsClosed K) (hL : IsClosed L) (hd : Disjoint K L)
    {x y : SupportedGroup ℤ T (K ∪ L) k}
    (hl : (H k).map (supportMap (subset_union_left : K ⊆ K ∪ L)) x =
      (H k).map (supportMap subset_union_left) y)
    (hr : (H k).map (supportMap (subset_union_right : L ⊆ K ∪ L)) x =
      (H k).map (supportMap subset_union_right) y) : x = y := by
  apply (CompactGluing.closed_support_gluing ℤ hK hL).1 k _ x y hl hr
  rw [Set.disjoint_iff_inter_eq_empty.mp hd]
  exact emptySupport_isZero ℤ _

lemma two_ext [T1Space T] {p q : T} (hne : p ≠ q) (e : L = {p} ∪ {q})
    {a b : SupportedGroup ℤ T L k}
    (h : ∀ t, ∀ ht : t ∈ L, (H k).map (pointMap ht) a = (H k).map (pointMap ht) b) :
    a = b := by
  subst L
  apply union_ext isClosed_singleton isClosed_singleton (by simpa using hne)
  · exact h p (by simp)
  · exact h q (by simp)

theorem three [T1Space T] (hK : IsClosed K) (hL : IsClosed L) (hd : Disjoint K L)
    {p q : T} (hne : p ≠ q) (e : L = {p} ∪ {q})
    (hp : p ∈ K ∪ L) (hq : q ∈ K ∪ L)
    (z : SupportedGroup ℤ T univ k)
    {A B C : Pair.{0}} (f : A ⟶ supportedPair T (K ∪ L))
    (g : B ⟶ supportedPair T (K ∪ L)) (j : C ⟶ supportedPair T (K ∪ L))
    (hf : ∀ x, f.map x ∉ L) (hg : ∀ x, g.map x ∉ K ∧ g.map x ≠ q)
    (hj : ∀ x, j.map x ∉ K ∧ j.map x ≠ p)
    (a : (H k).obj A) (b : (H k).obj B) (c : (H k).obj C)
    (ha : (H k).map (f ≫ supportMap subset_union_left) a =
      (H k).map (supportMap (subset_univ K)) z)
    (hb : (H k).map (g ≫ pointMap hp) b = (H k).map (pointMap (mem_univ p)) z)
    (hc : (H k).map (j ≫ pointMap hq) c = (H k).map (pointMap (mem_univ q)) z) :
    (H k).map (supportMap (subset_univ (K ∪ L))) z =
      (H k).map f a + ((H k).map g b + (H k).map j c) := by
  apply union_ext hK hL hd
  · simp only [map_add,← ModuleCat.comp_apply,← Functor.map_comp]
    rw [map_avoids (g ≫ supportMap subset_union_left) (fun x => (hg x).1),
      map_avoids (j ≫ supportMap subset_union_left) (fun x => (hj x).1),zero_add,add_zero,ha]
    rfl
  apply two_ext hne e
  intro t ht'
  have ht0 : t = p ∨ t = q := by rw [e] at ht'; exact ht'
  simp only [map_add,← ModuleCat.comp_apply,← Functor.map_comp,Category.assoc]
  rw [show (H k).map (f ≫ supportMap subset_union_right ≫ pointMap ht') a = 0 from
    map_avoids (K := {t}) (f ≫ supportMap subset_union_right ≫ pointMap ht') (fun x h => hf x ((show f.map x = t from h).symm ▸ ht')) a,zero_add]
  rcases ht0 with he | he <;> subst t
  · rw [show (H k).map (j ≫ supportMap subset_union_right ≫ pointMap ht') c = 0 from
      map_avoids (K := {p}) (j ≫ supportMap subset_union_right ≫ pointMap ht') (fun x => (hj x).2) c,add_zero]
    exact hb.symm
  · rw [show (H k).map (g ≫ supportMap subset_union_right ≫ pointMap ht') b = 0 from
      map_avoids (K := {q}) (g ≫ supportMap subset_union_right ≫ pointMap ht') (fun x => (hg x).2) b,zero_add]
    exact hc.symm

/-- A class over a closed support can be represented inside any open
neighborhood of it. Retain the neighborhood class to compare two sections. -/
theorem excise (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (z : SupportedGroup ℤ T K k) :
    ∃ w : SupportedGroup ℤ U (Subtype.val ⁻¹' K) k,
      (H k).map (openSupportInclusion U K) w = z := by
  let : IsIso ((H k).map (openSupportInclusion U K)) :=
    openSupportInclusion_isIso ℤ U hU K hK hKU k
  exact ⟨inv ((H k).map (openSupportInclusion U K)) z, by
    rw [← ModuleCat.comp_apply,IsIso.inv_hom_id]; rfl⟩

/-- Restrict a cycle to a larger support by a map which misses the
additional part of the support. -/
def extend {D : Pair.{0}} (f : D ⟶ supportedPair T K) (hf : ∀ x, f.map x ∉ L) :
    D ⟶ supportedPair T (K ∪ L) :=
  ⟨f.map,fun x hx h => h.elim (f.mapsTo hx) (hf x)⟩

def extendRight {D : Pair.{0}} (f : D ⟶ supportedPair T L) (hf : ∀ x, f.map x ∉ K) :
    D ⟶ supportedPair T (K ∪ L) :=
  ⟨f.map,fun x hx h => h.elim (hf x) (f.mapsTo hx)⟩

theorem split (hK : IsClosed K) (hL : IsClosed L) (hd : Disjoint K L)
    (z : SupportedGroup ℤ T (K ∪ L) k)
    {D B : Pair.{0}} (f : D ⟶ supportedPair T K) (g : B ⟶ supportedPair T L)
    (hf : ∀ x, f.map x ∉ L) (hg : ∀ x, g.map x ∉ K)
    (a : (H k).obj D) (b : (H k).obj B)
    (ha : (H k).map f a = (H k).map (supportMap subset_union_left) z)
    (hb : (H k).map g b = (H k).map (supportMap subset_union_right) z) :
    z = (H k).map (extend f hf) a + (H k).map (extendRight g hg) b := by
  apply union_ext hK hL hd
  · have e : extend f hf ≫ supportMap subset_union_left = f := PairMap.ext _ _ rfl
    rw [map_add,← ModuleCat.comp_apply,← Functor.map_comp,e,
      ← ModuleCat.comp_apply,← Functor.map_comp,map_avoids (extendRight g hg ≫ supportMap subset_union_left) hg,add_zero,ha]
  · have e : extendRight g hg ≫ supportMap subset_union_right = g := PairMap.ext _ _ rfl
    rw [map_add,← ModuleCat.comp_apply,← Functor.map_comp,map_avoids (extend f hf ≫ supportMap subset_union_right) hf,zero_add,
      ← ModuleCat.comp_apply,← Functor.map_comp,e,hb]

open JointTopology
open private outwardIso boundaryEq localIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDiskDegree
open private degreeOfDisk positiveOf from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb

/-- The same disk generator works for every section, so orientation
cannot change when the section or the insertion radius changes. -/
theorem disk_action (m : ℕ) (a : EulerOb.diskH (m+1)) (ha : DiskDegree.Gen a)
    (f : DiskDegree.SectionMap (m+1)) :
    (H (m+1)).map f a =
      P202Specs.Degree.degree m (TopCat.ofHom (EulerOb.boundary f)) •
        (H (m+1)).map (DiskSpec.intoLocal (m+1)) a := by
  let := localIso (m+1)
  obtain ⟨v,hv⟩ := (asIso ((H (m+1)).map (DiskSpec.intoLocal (m+1)))).toLinearEquiv.surjective
    ((H (m+1)).map f a)
  obtain ⟨d,hd⟩ := ha.surjective v
  have he : (H (m+1)).map f a = d • (H (m+1)).map (DiskSpec.intoLocal (m+1)) a := by
    change (H (m+1)).map (DiskSpec.intoLocal (m+1)) v = _ at hv
    change d • a = v at hd
    rw [← hv,← hd,map_zsmul]
  have e := degreeOfDisk ha (outwardIso (m+1)) f d (boundaryEq f a a d he)
  unfold EulerOb.Degree DiskDegree.B at e
  rw [show ((m+1 : ℕ) : ℤ)-1 = m by omega] at e
  rw [← (P202.Degree.degreeAction m _).2 d e]
  exact he

/-- Evaluate sections in two different target pairs. If they agree over U
through a common pair and the two evaluations agree there, the entire
exterior contribution cancels. The local term uses any representative
of the restriction of the source class to L. -/
theorem difference (hK : IsClosed K) (hL : IsClosed L)
    (hU : IsOpen U) (hKU : K ⊆ U) (hd : Disjoint U L)
    (z : SupportedGroup ℤ T (K ∪ L) k)
    {B D₀ D₁ C : Pair.{0}} (g : B ⟶ supportedPair T L) (hg : ∀ x, g.map x ∉ K)
    (b : (H k).obj B)
    (hb : (H k).map g b = (H k).map (supportMap subset_union_right) z)
    (f₀ : supportedPair T K ⟶ D₀) (f₁ : supportedPair T (K ∪ L) ⟶ D₁)
    (c : supportedPair U (Subtype.val ⁻¹' K) ⟶ C)
    (i₀ : C ⟶ D₀) (i₁ : C ⟶ D₁)
    (e₀ : openSupportInclusion U K ≫ f₀ = c ≫ i₀)
    (e₁ : extend (openSupportInclusion U K)
      (fun x => Set.disjoint_left.mp hd x.property) ≫ f₁ = c ≫ i₁)
    (t₀ : (H k).obj D₀ →ₗ[ℤ] ℤ) (t₁ : (H k).obj D₁ →ₗ[ℤ] ℤ)
    (ht : ∀ y, t₁ ((H k).map i₁ y) = t₀ ((H k).map i₀ y)) :
    t₁ ((H k).map f₁ z) =
      t₀ ((H k).map (supportMap subset_union_left ≫ f₀) z) +
      t₁ ((H k).map (extendRight g hg ≫ f₁) b) := by
  obtain ⟨a,ha⟩ := excise hK hU hKU ((H k).map (supportMap subset_union_left) z)
  have hs := split hK hL (hd.mono_left hKU) z (openSupportInclusion U K) g
    (fun x => Set.disjoint_left.mp hd x.property) hg a b ha hb
  rw [Functor.map_comp,ModuleCat.comp_apply,← ha,← ModuleCat.comp_apply,
    ← Functor.map_comp,e₀,hs,map_add,map_add,← ModuleCat.comp_apply,← Functor.map_comp,e₁]
  simp only [Functor.map_comp,ModuleCat.comp_apply,ht]

end Localization

namespace Obstruction
open P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open JointTopology IndexGeometry.TOP08.EvenKinkDegree.Localization

abbrev Ball (m : ℕ) := P202.Cellular.Disk (m+1)
abbrev Rays (m : ℕ) := I × sphere m

def polar (z : Rays m) : Ball m :=
  ⟨z.1.val • z.2.val, by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg z.1.property.1,mem_sphere_zero_iff_norm.mp z.2.property,mul_one]
    exact z.1.property.2⟩

lemma polar_norm (z : Rays m) : ‖(polar z).val‖ = z.1.val := by
  change ‖z.1.val • z.2.val‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg z.1.property.1,
    mem_sphere_zero_iff_norm.mp z.2.property,mul_one]

lemma polar_cont : Continuous (polar (m := m)) := by
  unfold polar
  fun_prop

lemma polar_onto : Function.Surjective (polar (m := m)) := by
  intro y
  by_cases h : y.val = 0
  · let p : sphere m := ⟨EuclideanSpace.single 0 1,by simp⟩
    exact ⟨(0,p),Subtype.ext (by change (0 : ℝ) • p.val = y.val; rw [zero_smul,h])⟩
  let r : I := ⟨‖y.val‖,norm_nonneg _,by simpa only [Metric.mem_closedBall,dist_zero_right] using y.property⟩
  refine ⟨(r,unitVec y.val h),Subtype.ext ?_⟩
  change ‖y.val‖ • ‖y.val‖⁻¹ • y.val = y.val
  rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]

lemma polar_fibers {t u : I} {x y : sphere m} (h : polar (t,x) = polar (u,y)) :
    t = u ∧ (t = 0 ∨ x = y) := by
  have e : t = u := Subtype.ext ((polar_norm (t,x)).symm.trans
    ((congrArg (fun v : Ball m => ‖v.val‖) h).trans (polar_norm (u,y))))
  subst u
  refine ⟨rfl,or_iff_not_imp_left.mpr fun ht => Subtype.ext ?_⟩
  exact smul_right_injective (E (m+1)) (show t.val ≠ 0 from fun e => ht (Subtype.ext e))
    (congrArg Subtype.val h)

lemma descend {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    [CompactSpace X] [T2Space Y] (q : X → Y) (cq : Continuous q) (sq : Function.Surjective q)
    (f : X → W) (cf : Continuous f) (hf : Function.FactorsThrough f q) :
    ∃ g : C(Y,W), ∀ x, g (q x) = f x := by
  have surj := sq
  choose s hs using sq
  have e (x) : f (s (q x)) = f x := hf (hs _)
  have hq : Topology.IsQuotientMap q := .of_surjective_continuous surj cq
  exact ⟨⟨fun y => f (s y),hq.continuous_iff.mpr (cf.congr fun x => (e x).symm)⟩,e⟩

lemma onBall {W : Type} [TopologicalSpace W] (f : Rays m → W) (cf : Continuous f)
    (hf : ∀ x y, f (0,x) = f (0,y)) : ∃ g : C(Ball m,W), ∀ z, g (polar z) = f z := by
  let : CompactSpace (sphere m) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  apply descend polar polar_cont polar_onto f cf
  rintro ⟨t,x⟩ ⟨u,y⟩ h
  obtain ⟨rfl,hxy⟩ := polar_fibers h
  rcases hxy with rfl|rfl
  · exact hf x y
  · rfl

/-- Relative class of the cone on any map of the equator. -/
theorem cone_action (f : C(sphere m,sphere m)) :
    ∃ F : DiskDegree.SectionMap (m+1),
      (∀ z : Rays m, F.map (polar z) = z.1.val • (f z.2).val) ∧
      ∀ a : EulerOb.diskH (m+1), DiskDegree.Gen a →
        (H (m+1)).map F a = P202Specs.Degree.degree m (TopCat.ofHom f) •
          (H (m+1)).map (DiskSpec.intoLocal (m+1)) a := by
  obtain ⟨g,hg⟩ := onBall (fun z : Rays m => z.1.val • (f z.2).val)
    (by fun_prop) (by intro x y; change (0 : ℝ) • _ = (0 : ℝ) • _; simp)
  have ne (y : Ball m) (hy : ‖y.val‖ = 1) : g y ≠ 0 := by
    obtain ⟨z,rfl⟩ := polar_onto y
    rw [polar_norm] at hy
    rw [hg,hy,one_smul]
    exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp (f z.2).property]; norm_num)
  let F : DiskDegree.SectionMap (m+1) := ⟨TopCat.ofHom g,fun y hy => ne y hy⟩
  have e : EulerOb.boundary F = f := by
    ext x : 1
    apply Subtype.ext
    have hx : P202.Cellular.boundaryInclusion (m+1) x = polar (1,x) :=
      Subtype.ext (by change x.val = (1 : ℝ) • x.val; rw [one_smul])
    change ‖g (P202.Cellular.boundaryInclusion _ x)‖⁻¹ • g (P202.Cellular.boundaryInclusion _ x) = _
    rw [hx,hg]
    change ‖(1 : ℝ) • (f x).val‖⁻¹ • (1 : ℝ) • (f x).val = _
    rw [one_smul,mem_sphere_zero_iff_norm.mp (f x).property,inv_one,one_smul]
  refine ⟨F,hg,fun a ha => ?_⟩
  rw [disk_action m a ha F,e]

def northPole (p : sphere m) := P.charts.point (true,0,p)

lemma frame_pole (x p : sphere m) (v : E (m+1)) :
    inFrame P (true,0,x) v = inFrame P (true,0,p) v := by
  apply Subtype.ext
  exact Prod.ext ((P.charts.fibers _ _ _ _ _ _).mpr ⟨rfl,Or.inl rfl,Or.inr rfl⟩)
    (congrArg (fun N : Frame (m+1) R.b.ambient => N v) (P.pole true x p))

lemma northDisk (p : sphere m) :
    ∃ j : diskPair (m+1) ⟶ localPair S.P (northPole P p),
      ∀ z : Rays m, j.map (polar z) = P.charts.point (true,z) := by
  obtain ⟨j,hj⟩ := onBall (fun z : Rays m => P.charts.point (true,z))
    (P.charts.point.continuous.comp (continuous_const.prodMk continuous_id))
    (fun x y => (P.charts.fibers _ _ _ _ _ _).mpr ⟨rfl,Or.inl rfl,Or.inr rfl⟩)
  refine ⟨⟨TopCat.ofHom j,?_⟩,hj⟩
  intro y hy
  change ‖(y : Ball m).val‖ = 1 at hy
  change j y ≠ northPole P p
  obtain ⟨⟨t,x⟩,rfl⟩ := polar_onto y
  rw [polar_norm] at hy
  rw [hj]
  intro e
  have ht : t = 0 := ((P.charts.fibers _ _ _ _ _ _).mp e).1
  subst t
  exact zero_ne_one (α := ℝ) hy

lemma coneSection (p : sphere m) (F : DiskDegree.SectionMap (m+1))
    (hF : ∀ z : Rays m, F.map (polar z) = z.1.val • (P.sectionMap p z.2).val) :
    ∃ s : localPair S.P (northPole P p) ⟶ normalPair R S c,
      (∀ x, (s.map x).val.1 = x) ∧
      ∀ z : Rays m, s.map (P.charts.point (true,z)) = inFrame P (true,z) (F.map (polar z)) := by
  let v (z : Cone m) : E (m+1) := if z.1 then F.map (polar z.2) else p.val
  have cv : Continuous v := by
    apply continuous_prod_of_discrete_left.mpr
    intro b
    cases b
    · exact continuous_const
    · exact F.map.hom.continuous.comp polar_cont
  let w (z : Cone m) := inFrame P z (v z)
  have pole (b : Bool) (x y : sphere m) : w (b,0,x) = w (b,0,y) := by
    have e : v (b,0,x) = v (b,0,y) := by
      cases b
      · rfl
      · change F.map (polar (0,x)) = F.map (polar (0,y))
        exact congrArg F.map (Subtype.ext (by change (0 : ℝ) • x.val = (0 : ℝ) • y.val; simp))
    apply Subtype.ext
    refine Prod.ext ((P.charts.fibers _ _ _ _ _ _).mpr ⟨rfl,Or.inl rfl,Or.inr rfl⟩) ?_
    change P.N (b,0,x) (v (b,0,x)) = P.N (b,0,y) (v (b,0,y))
    rw [e,P.pole b x y]
  have rim (b : Bool) (x : sphere m) : w (b,1,x) = w (false,1,x) := by
    cases b
    · rfl
    apply Subtype.ext
    refine Prod.ext ((P.charts.fibers _ _ _ _ _ _).mpr ⟨rfl,Or.inr rfl,Or.inl rfl⟩) ?_
    change P.N (true,1,x) (F.map (polar (1,x))) = P.N (false,1,x) p.val
    rw [hF]
    change P.N _ ((1 : ℝ) • _) = _
    rw [one_smul]
    exact P.change x _
  have compat : Function.FactorsThrough w P.charts.point := by
    rintro ⟨b,t,x⟩ ⟨d,u,y⟩ h
    obtain ⟨rfl,hx,hb⟩ := (P.charts.fibers _ _ _ _ _ _).mp h
    rcases hx with rfl|rfl
    · obtain rfl := hb.resolve_left zero_ne_one
      exact pole _ _ _
    · rcases hb with rfl|rfl
      · exact (rim _ _).trans (rim _ _).symm
      · rfl
  let : CompactSpace (sphere m) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨s,hs⟩ := descend P.charts.point P.charts.point.continuous P.charts.onto w
    (inFrame_cont P continuous_id cv) compat
  have nz (y : S.P) (hy : y ≠ northPole P p) : s y ∈ (normalPair R S c).subspace := by
    obtain ⟨⟨b,t,x⟩,rfl⟩ := P.charts.onto y
    rw [hs]
    apply inFrame_ne
    cases b
    · change p.val ≠ 0
      exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp p.property]; norm_num)
    · have ht : t.val ≠ 0 := by
        intro h
        have ht : t = 0 := Subtype.ext h
        subst t
        exact hy ((P.charts.fibers _ _ _ _ _ _).mpr ⟨rfl,Or.inl rfl,Or.inr rfl⟩)
      change @Ne (E (m+1)) (F.map (polar (t,x))) 0
      refine ne_of_eq_of_ne (hF (t,x)) ?_
      exact smul_ne_zero ht (norm_ne_zero_iff.mp (by
        rw [mem_sphere_zero_iff_norm.mp (P.sectionMap p x).property]; norm_num))
  refine ⟨⟨TopCat.ofHom s,nz⟩,?_,fun z => hs (true,z)⟩
  intro x
  change (s x).val.1 = x
  obtain ⟨z,rfl⟩ := P.charts.onto x
  rw [hs]
  rfl

/-- Contract the base point of the framed disk, keeping the fiber coordinates
fixed. This preserves the punctured target on the entire boundary. -/
lemma contract_graph (p : sphere m) (F : DiskDegree.SectionMap (m+1))
    (G : diskPair (m+1) ⟶ normalPair R S c)
    (hG : ∀ z : Rays m, G.map (polar z) = inFrame P (true,z) (F.map (polar z))) :
    (H (m+1)).map G = (H (m+1)).map (F ≫ fiber P (true,0,p)) := by
  let : CompactSpace (sphere m) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let q (z : I × Rays m) := (z.1,polar z.2)
  have cq : Continuous q := continuous_fst.prodMk (polar_cont.comp continuous_snd)
  have sur : Function.Surjective q := by
    rintro ⟨t,y⟩
    obtain ⟨z,rfl⟩ := polar_onto y
    exact ⟨(t,z),rfl⟩
  let W (z : I × Rays m) :=
    inFrame P (true,z.1 * z.2.1,z.2.2) (F.map (polar z.2))
  have cw : Continuous W := inFrame_cont P
    (continuous_const.prodMk ((continuous_fst.mul continuous_snd.fst).prodMk continuous_snd.snd))
    (F.map.hom.continuous.comp (polar_cont.comp continuous_snd))
  have fac : Function.FactorsThrough W q := by
    rintro ⟨t,u,x⟩ ⟨r,v,y⟩ h
    obtain ⟨rfl,he⟩ := Prod.mk.inj h
    obtain ⟨rfl,hu⟩ := polar_fibers he
    rcases hu with rfl|rfl
    · change inFrame P (true,t * 0,x) (F.map (polar (0,x))) =
        inFrame P (true,t * 0,y) (F.map (polar (0,y)))
      rw [mul_zero,he]
      exact frame_pole P x y _
    · rfl
  obtain ⟨w,hw⟩ := descend q cq sur W cw fac
  have e (t : I) (u : I) (x : sphere m) : w (t,polar (u,x)) =
      inFrame P (true,t*u,x) (F.map (polar (u,x))) := hw (t,u,x)
  have h : P202Specs.PrismHomotopy.PairHomotopy (F ≫ fiber P (true,0,p)) G := by
    refine ⟨{ toFun := w
              continuous_toFun := w.continuous
              map_zero_left := ?_
              map_one_left := ?_ },?_⟩
    · intro y
      obtain ⟨⟨u,x⟩,rfl⟩ := polar_onto y
      have h0 := e 0 u x
      rw [zero_mul] at h0
      exact h0.trans (frame_pole P x p _)
    · intro y
      obtain ⟨⟨u,x⟩,rfl⟩ := polar_onto y
      have h1 := e 1 u x
      rw [one_mul] at h1
      exact h1.trans (hG (u,x)).symm
    · rintro t ⟨y,hy⟩
      change w (t,y) ∈ (normalPair R S c).subspace
      obtain ⟨⟨u,x⟩,rfl⟩ := polar_onto y
      rw [e]
      exact inFrame_ne P _ (F.mapsTo hy)
  exact (P202.PrismHomotopy.relativeHomology ℤ ℤ h (m+1 : ℕ)).1.symm

abbrev whole (T : Type) [TopologicalSpace T] := supportedPair T univ

def atPole (p : sphere m) : whole S.P ⟶ localPair S.P (northPole P p) :=
  pointMap (mem_univ _)

include P in
lemma closed_smul (x : S.P) (v : E R.b.ambient) (hv : v.ofLp ∈ normalSpace R S c x)
    (r : ℝ) : (r • v).ofLp ∈ normalSpace R S c x := by
  obtain ⟨z,rfl⟩ := P.charts.onto x
  rw [← P.image] at hv ⊢
  obtain ⟨w,hw⟩ := hv
  have e : P.N z w = v := congrArg (WithLp.toLp 2) hw
  exact ⟨r • w,by dsimp only; rw [map_smul,e]⟩

def zeroGraph (P : Presentation R S c hk) : whole S.P ⟶ normalPair R S c := by
  have hz (x : S.P) : (0 : E R.b.ambient).ofLp ∈ normalSpace R S c x := by
    obtain ⟨z,rfl⟩ := P.charts.onto x
    rw [← P.image]
    exact ⟨0,by dsimp only; rw [map_zero]⟩
  exact ⟨TopCat.ofHom ⟨fun x => ⟨(x,0),hz x⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩,fun _ h => (h trivial).elim⟩

lemma graph_class (s : whole S.P ⟶ normalPair R S c) (hs : ∀ x, (s.map x).val.1 = x) :
    (H (m+1)).map s = (H (m+1)).map (zeroGraph P) := by
  let v (x : S.P) : E R.b.ambient := (s.map x).val.2
  have cv : Continuous v := (continuous_subtype_val.comp s.map.hom.continuous).snd
  have hv (x) : (v x).ofLp ∈ normalSpace R S c x := by
    have h := (s.map x).property
    change (v x).ofLp ∈ normalSpace R S c (s.map x).val.1 at h
    exact (congrArg (fun y => (v x).ofLp ∈ normalSpace R S c y) (hs x)).mp h
  have h : P202Specs.PrismHomotopy.PairHomotopy (zeroGraph P) s := by
    refine ⟨{ toFun := fun z => ⟨(z.2,z.1.val • v z.2),closed_smul P _ _ (hv _) _⟩
              continuous_toFun := ?_
              map_zero_left := ?_
              map_one_left := ?_ },fun _ x => (x.property trivial).elim⟩
    · exact (continuous_snd.prodMk ((continuous_subtype_val.comp continuous_fst).smul
        (cv.comp continuous_snd))).subtype_mk _
    · intro x
      exact Subtype.ext (Prod.ext rfl (zero_smul ℝ (v x)))
    · intro x
      exact Subtype.ext (Prod.ext (hs x).symm (one_smul ℝ (v x)))
  exact (P202.PrismHomotopy.relativeHomology ℤ ℤ h (m+1 : ℕ)).1.symm

/-- Read the zero section on a class whose local orientation at the pole
is given by the north disk. No choice of a Thom cocycle is needed. -/
theorem equator_action (p : sphere m)
    (j : diskPair (m+1) ⟶ localPair S.P (northPole P p))
    (hj : ∀ z : Rays m, j.map (polar z) = P.charts.point (true,z))
    (a : EulerOb.diskH (m+1)) (ha : DiskDegree.Gen a)
    (z : (H (m+1)).obj (whole S.P))
    (hz : (H (m+1)).map (atPole P p) z = (H (m+1)).map j a) :
    (H (m+1)).map (zeroGraph P) z = P.euler p •
      (H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ fiber P (true,0,p)) a := by
  obtain ⟨F,hF,hdeg⟩ := cone_action (P.sectionMap p)
  obtain ⟨s,hs,hsF⟩ := coneSection P p F hF
  have e := contract_graph P p F (j ≫ s) (fun u =>
    (congrArg s.map (hj u)).trans (hsF u))
  rw [← graph_class P (atPole P p ≫ s) hs,Functor.map_comp,ModuleCat.comp_apply,hz,
    ← ModuleCat.comp_apply,← Functor.map_comp,e,Functor.map_comp,ModuleCat.comp_apply,
    hdeg a ha,map_zsmul,Functor.map_comp,ModuleCat.comp_apply]
  rfl

section Lift
open P202Specs.SingularChains HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private abbrev row (D : Pair.{0}) :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ D)

private abbrev delta (D : Pair.{0}) (m : ℕ) :=
  (row D).δ ((m+1 : ℕ) : ℤ) (m : ℤ) (by simp)

/-- If the boundary of a relative disk bounds a second disk in the
subspace, its class lifts to absolute homology. -/
theorem lift_disk {D B : Pair.{0}} (j : D ⟶ B)
    (south : D.space ⟶ B.sub) (h : j.restrict = D.inclusion ≫ south)
    (a : (H (m+1)).obj D) :
    ∃ w : homology ℤ ℤ B.space ((m+1 : ℕ) : ℤ),
      homologyMap (projection (ordinaryFunctor ℤ ℤ) B) ((m+1 : ℕ) : ℤ) w =
        (H (m+1)).map j a := by
  have nat : delta D m ≫ (P202Specs.SingularChains.homologyFunctor ℤ ℤ m).map j.restrict =
      (H (m+1)).map j ≫ delta B m :=
    HomologicalComplex.HomologySequence.δ_naturality
      (sequenceMap (ordinaryFunctor ℤ ℤ) j) (row D) (row B) _ _ _
  have eq : delta D m ≫ (P202Specs.SingularChains.homologyFunctor ℤ ℤ m).map D.inclusion = 0 :=
    (row D).δ_comp _ _ _
  rw [h,Functor.map_comp,← Category.assoc,eq,Limits.zero_comp] at nat
  have hz : delta B m ((H (m+1)).map j a) = 0 := by
    exact congrArg (fun g : (H (m+1)).obj D ⟶ _ => g a) nat.symm
  exact (ShortComplex.moduleCat_exact_iff _).mp
    ((row B).homology_exact₃ ((m+1 : ℕ) : ℤ) m (by simp)) _ hz

theorem lift_pole (p : sphere m)
    (j : diskPair (m+1) ⟶ localPair S.P (northPole P p))
    (hj : ∀ z : Rays m, j.map (polar z) = P.charts.point (true,z))
    (a : EulerOb.diskH (m+1)) :
    ∃ z : (H (m+1)).obj (whole S.P),
      (H (m+1)).map (atPole P p) z = (H (m+1)).map j a := by
  obtain ⟨g,hg⟩ := onBall (fun z : Rays m => P.charts.point (false,z))
    (P.charts.point.continuous.comp (continuous_const.prodMk continuous_id))
    (fun x y => (P.charts.fibers _ _ _ _ _ _).mpr ⟨rfl,Or.inl rfl,Or.inr rfl⟩)
  have ne (x : Ball m) : g x ≠ northPole P p := by
    obtain ⟨⟨t,y⟩,rfl⟩ := polar_onto x
    rw [hg]
    intro e
    obtain ⟨rfl,_,h⟩ := (P.charts.fibers _ _ _ _ _ _).mp e
    simp at h
  let south : (diskPair (m+1)).space ⟶ (localPair S.P (northPole P p)).sub :=
    TopCat.ofHom ⟨fun x => ⟨g x,ne x⟩,g.continuous.subtype_mk _⟩
  have e : j.restrict = (diskPair (m+1)).inclusion ≫ south := by
    apply ConcreteCategory.hom_ext
    rintro ⟨y,hy⟩
    apply Subtype.ext
    change j.map y = g y
    obtain ⟨⟨t,x⟩,rfl⟩ := polar_onto y
    change ‖(polar (t,x)).val‖ = 1 at hy
    rw [polar_norm] at hy
    exact (hj (t,x)).trans (((P.charts.fibers _ _ _ _ _ _).mpr
      ⟨rfl,Or.inr rfl,Or.inl (Subtype.ext hy)⟩).trans (hg (t,x)).symm)
  obtain ⟨w,hw⟩ := lift_disk (m := m) j south e a
  let n : ℤ := ((m+1 : ℕ) : ℤ)
  refine ⟨homologyMap (projection (ordinaryFunctor ℤ ℤ) (whole S.P)) n w,?_⟩
  change homologyMap (relativeMap (ordinaryFunctor ℤ ℤ) (atPole P p)) n
    (homologyMap (projection (ordinaryFunctor ℤ ℤ) (whole S.P)) n w) = _
  rw [← ModuleCat.comp_apply,← homologyMap_comp,projection_map]
  have hi : (ordinaryFunctor ℤ ℤ).map (atPole P p).map = 𝟙 _ :=
    (ordinaryFunctor ℤ ℤ).map_id _
  rw [hi,Category.id_comp]
  exact hw
end Lift

lemma charts_unique (C D : Charts S) : C = D := by
  have h : C.point = D.point := by
    apply ContinuousMap.ext
    rintro ⟨b,t,x⟩
    apply S.smooth.2.1.injective
    rw [C.coord,D.coord]
  cases C
  cases D
  cases h
  rfl

open private positiveOf from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb
include P in
/-- The source class and the positive model generator are fixed before
choosing a new immersion. The comparison applies to every presentation
over this same sphere. -/
theorem common_class (p : sphere m) :
    ∃ (a : EulerOb.diskH (m+1)) (z : (H (m+1)).obj (whole S.P)),
      EulerOb.Positive a ∧
      (∃ j : diskPair (m+1) ⟶ localPair S.P (northPole P p),
        (∀ t : Rays m, j.map (polar t) = P.charts.point (true,t)) ∧
        (H (m+1)).map (atPole P p) z = (H (m+1)).map j a) ∧
      ∀ (b : Core S.P R.M Z R.f) (B : Presentation R S b hk),
        (H (m+1)).map (zeroGraph B) z = B.euler p •
          (H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ fiber B (true,0,p)) a := by
  obtain ⟨a,ha⟩ := positiveOf (m+1)
  obtain ⟨j,hj⟩ := northDisk P p
  obtain ⟨z,hz⟩ := lift_pole P p j hj a
  refine ⟨a,z,ha,⟨j,hj,hz⟩,fun b B => ?_⟩
  have e : northPole P p = northPole B p := by
    unfold northPole
    rw [charts_unique P.charts B.charts]
  obtain ⟨l,hl⟩ := northDisk B p
  apply equator_action B p l hl a ha.1
  have aux (x : S.P) (f : diskPair (m+1) ⟶ localPair S.P x)
      (hf : ∀ u : Rays m, f.map (polar u) = P.charts.point (true,u))
      (ex : northPole P p = x) :
      (H (m+1)).map (pointMap (mem_univ x)) z = (H (m+1)).map f a := by
    subst x
    have eq : f = j := by
      apply PairMap.ext
      apply ConcreteCategory.hom_ext
      intro y
      obtain ⟨u,rfl⟩ := polar_onto y
      exact (hf u).trans (hj u).symm
    rw [eq]
    exact hz
  apply aux _ l _ e
  intro u
  exact (hl u).trans (by rw [charts_unique B.charts P.charts])

/-- A signed zero in quotient coordinates determines an actual map of
relative disks with a computed homology action at every sufficiently small scale. -/
theorem signed_disk (hm : 2 ≤ m+1) {G u : X (m+1) → Y (m+1)}
    {x : X (m+1)} {s : ℤ} (hs : signedZero G u x (s : ℝ)) :
    ∃ (h : X (m+1) → X (m+1)) (δ : ℝ), 0 < δ ∧ h x = 0 ∧
      ∀ r : ℝ, 0 < r → r < δ →
      ∃ (F : DiskDegree.SectionMap (m+1)) (d : ℤ),
        (∀ y : Ball m, F.map y = centered h x (r • y.val)) ∧
        (∀ y : Ball m, let z := x + cartesian _ (r • y.val)
                       basisDet G z ≠ 0 ∧
                       (tangentRange G z).mkQ (u z) = (tangentRange G z).mkQ (liftQ (h z))) ∧
        Real.sign (basisDet G x) * d = (s : ℝ) ∧
        P202Specs.Degree.degree m (TopCat.ofHom (EulerOb.boundary F)) = d ∧
        ∀ a : EulerOb.diskH (m+1), DiskDegree.Gen a →
          (H (m+1)).map F a = d • (H (m+1)).map (DiskSpec.intoLocal (m+1)) a := by
  obtain ⟨h,ch,hh,h0,δ,hδ,hd⟩ := signed_local_degree hm hs
  let e := cartesian (m+1)
  let y (v : E (m+1)) := x + e v
  have cy : Continuous y := continuous_const.add e.continuous
  have ty : Tendsto y (𝓝 0) (𝓝 x) := by
    simpa [y] using (cy.continuousAt (x := 0)).tendsto
  have hcon := (ch.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp (ty.eventually (hh.and hcon))
  refine ⟨h,min δ b,lt_min hδ hb,h0,fun r hr hrb => ?_⟩
  obtain ⟨g,hg,hdeg⟩ := hd r hr (lt_min_iff.mp hrb).1
  have mem (v : Ball m) : r • v.val ∈ Metric.ball (0 : E (m+1)) b := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    have hv : ‖v.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using v.property
    exact (mul_le_of_le_one_right hr.le hv).trans_lt (lt_min_iff.mp hrb).2
  let f (v : Ball m) := centered h x (r • v.val)
  have cf : Continuous f := by
    have cr : Continuous (fun v : Ball m => r • v.val) := by fun_prop
    apply e.symm.continuous.comp (f := fun v : Ball m => h (y (r • v.val)))
    apply continuous_iff_continuousAt.mpr
    intro v
    exact (hb' (mem v)).2.continuousAt.comp (f := fun w : Ball m => y (r • w.val))
      (cy.comp cr).continuousAt
  have nz (v : Ball m) (hv : ‖v.val‖ = 1) : f v ≠ 0 := by
    let z : sphere m := ⟨v.val,mem_sphere_zero_iff_norm.mpr hv⟩
    intro hzero
    have eq : (g z).val = ‖f v‖⁻¹ • f v := hg z
    rw [hzero,smul_zero] at eq
    have hn := mem_sphere_zero_iff_norm.mp (g z).property
    simp [eq] at hn
  let F : DiskDegree.SectionMap (m+1) := ⟨TopCat.ofHom ⟨f,cf⟩,fun v hv => nz v hv⟩
  have eg : EulerOb.boundary F = g := by
    apply ContinuousMap.ext
    intro z
    exact Subtype.ext (hg z).symm
  refine ⟨F,_,fun _ => rfl,fun v => (hb' (mem v)).1,hdeg,by rw [eg],fun a ha => ?_⟩
  rw [disk_action m a ha F,eg]


def center (m : ℕ) : Ball m := ⟨0,by simp⟩
def shrink (t : I) (y : Ball m) : Ball m :=
  ⟨t.val • y.val, by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    have h : ‖y.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using y.property
    exact (mul_le_of_le_one_right t.property.1 h).trans t.property.2⟩

/-- A continuously varying family of quotient charts on a disk may be
frozen at its center when reading the local relative class. -/
theorem family_action {D : Pair.{0}} (F : DiskDegree.SectionMap (m+1))
    (A : Ball m → (DiskSpec.punctured (m+1) ⟶ D))
    (hA : Continuous fun z : Ball m × E (m+1) => (A z.1).map z.2)
    (G : diskPair (m+1) ⟶ D) (hG : ∀ y, G.map y = (A y).map (F.map y))
    (a : EulerOb.diskH (m+1)) (ha : DiskDegree.Gen a) :
    (H (m+1)).map G a = P202Specs.Degree.degree m (TopCat.ofHom (EulerOb.boundary F)) •
      (H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ A (center m)) a := by
  have h : P202Specs.PrismHomotopy.PairHomotopy (F ≫ A (center m)) G := by
    have cs : Continuous fun z : I × Ball m => shrink z.1 z.2 := by
      unfold shrink
      fun_prop
    refine ⟨{ toFun := fun z => (A (shrink z.1 z.2)).map (F.map z.2)
              continuous_toFun := hA.comp (cs.prodMk (F.map.hom.continuous.comp continuous_snd))
              map_zero_left := ?_
              map_one_left := ?_ },fun t x => (A _).mapsTo (F.mapsTo x.property)⟩
    · intro y
      have e : shrink 0 y = center m := Subtype.ext (zero_smul ℝ y.val)
      exact congrArg (fun v => (A v).map (F.map y)) e
    · intro y
      have e : shrink 1 y = y := Subtype.ext (one_smul ℝ y.val)
      exact (congrArg (fun v => (A v).map (F.map y)) e).trans (hG y).symm
  have e := (P202.PrismHomotopy.relativeHomology ℤ ℤ h (m+1 : ℕ)).1
  change (H (m+1)).map (F ≫ A (center m)) = (H (m+1)).map G at e
  rw [← e,Functor.map_comp,ModuleCat.comp_apply,disk_action m a ha F,map_zsmul,
    Functor.map_comp,ModuleCat.comp_apply]


theorem fiber_change (hm : 2 ≤ m+1) {D : Pair.{0}}
    (f g : DiskSpec.punctured (m+1) ⟶ D) (B : E (m+1) ≃L[ℝ] E (m+1))
    (h : ∀ v : E (m+1), g.map v = f.map (B v))
    (a : EulerOb.diskH (m+1)) (ha : DiskDegree.Gen a) :
    (H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ g) a = LinearSignSpec.sign B •
      (H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ f) a := by
  have e : g = LinearSignSpec.induced B ≫ f := PairMap.ext _ _
    (ConcreteCategory.hom_ext _ _ h)
  have he : DiskSpec.intoLocal (m+1) ≫ g = (DiskSpec.intoLocal (m+1) ≫ LinearSignSpec.induced B) ≫ f := by
    rw [e]; rfl
  let J : DiskDegree.SectionMap (m+1) := DiskSpec.intoLocal (m+1) ≫ LinearSignSpec.induced B
  have hd := disk_action m a ha J
  have hdg : P202Specs.Degree.degree m (TopCat.ofHom (EulerOb.boundary J)) = LinearSignSpec.sign B := linear_degree hm B
  rw [hdg] at hd
  rw [he]
  change (H (m+1)).map (J ≫ f) a = _
  rw [Functor.map_comp,ModuleCat.comp_apply,hd,map_zsmul,Functor.map_comp,ModuleCat.comp_apply]

/-- Excision reads a zero-section class as the sum of contributions on
two disjoint closed supports. The first term can use a fixed exterior
neighborhood, independently of the local modification. -/
theorem localized_graph {K L U V : Set S.P}
    (hK : IsClosed K) (hL : IsClosed L)
    (ku : K ⊆ U) (ud : Disjoint U L) (vd : Disjoint V K)
    (z : (H (m+1)).obj (whole S.P))
    (s : supportedPair S.P (K ∪ L) ⟶ normalPair R S c)
    (hs : ∀ x, (s.map x).val.1 = x)
    (a : SupportedGroup ℤ U (Subtype.val ⁻¹' K) (m+1))
    (b : SupportedGroup ℤ V (Subtype.val ⁻¹' L) (m+1))
    (ha : (H (m+1)).map (P202.LocalOrientation.openSupportInclusion U K) a =
      (H (m+1)).map (supportMap (subset_univ K)) z)
    (hb : (H (m+1)).map (P202.LocalOrientation.openSupportInclusion V L) b =
      (H (m+1)).map (supportMap (subset_univ L)) z) :
    (H (m+1)).map (zeroGraph P) z =
      (H (m+1)).map (Localization.extend (P202.LocalOrientation.openSupportInclusion U K)
        (fun x => disjoint_left.mp ud x.property) ≫ s) a +
      (H (m+1)).map (Localization.extendRight (P202.LocalOrientation.openSupportInclusion V L)
        (fun x => disjoint_left.mp vd x.property) ≫ s) b := by
  let r := supportMap (subset_univ (K ∪ L))
  have e := Localization.split hK hL (ud.mono_left ku) ((H (m+1)).map r z)
    (P202.LocalOrientation.openSupportInclusion U K) (P202.LocalOrientation.openSupportInclusion V L)
    (fun x => disjoint_left.mp ud x.property) (fun x => disjoint_left.mp vd x.property) a b
    (by erw [← ModuleCat.comp_apply,← Functor.map_comp]; exact ha)
    (by erw [← ModuleCat.comp_apply,← Functor.map_comp]; exact hb)
  erw [← graph_class P (r ≫ s) hs,Functor.map_comp,ModuleCat.comp_apply,e,map_add]
  simp only [Functor.map_comp]
  rfl

end Obstruction

namespace Transport
open scoped Manifold InnerProductSpace
open NormalSpec
open EvenNormalTransition (differential)

lemma project_congr {b : Core S.P R.M Z R.f} {x : S.P} (h : b.u =ᶠ[𝓝 x] c.u) :
    project R S b x = project R S c x := by
  have e : plane R S b x = plane R S c x := by
    ext z
    rw [plane_iff,plane_iff,normalSpace_congr R S h]
  unfold project
  exact congrArg (fun W : Submodule ℝ (E R.b.ambient) => W.starProjection) e

lemma plane_eq (z : Cone m) :
    plane R S c (P.charts.point z) = LinearMap.range (P.N z).toLinearMap := by
  ext v
  rw [plane_iff,← P.image]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w,congrArg (WithLp.toLp 2) hw⟩
  · rintro ⟨w,rfl⟩
    exact ⟨w,rfl⟩

lemma project_frame (z : Cone m) :
    project R S c (P.charts.point z) =
      (P.N z).toContinuousLinearMap.comp (ContinuousLinearMap.adjoint (P.N z).toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro v
  unfold project
  simp only [plane_eq P z]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨_,rfl⟩
  rintro _ ⟨w,rfl⟩
  change inner ℝ (v - P.N z (ContinuousLinearMap.adjoint (P.N z).toContinuousLinearMap v))
    (P.N z w) = 0
  rw [inner_sub_left,LinearIsometry.inner_map_map,ContinuousLinearMap.adjoint_inner_left]
  exact sub_self _

include P in
theorem project_cont : Continuous (project R S c) := by
  let : CompactSpace (sphere m) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have q : Topology.IsQuotientMap P.charts.point :=
    .of_surjective_continuous P.charts.onto P.charts.point.continuous
  have h : Continuous fun z => (P.N z).toContinuousLinearMap :=
    continuous_clm_apply.mpr fun v => P.cont.comp (continuous_id.prodMk continuous_const)
  exact q.continuous_iff.mpr ((h.clm_comp (ContinuousLinearMap.adjoint.continuous.comp h)).congr
    fun z => (project_frame P z).symm)


section Coordinates
variable {n : ℕ} {i : Fin n} {u : Fin n → S.P → R.M}
  (L : Patch (m+1) S.P R.M u i)

lemma push_cont {p : R.M} (hp : p ∈ L.c.target) :
    ContinuousAt (push L) p := by
  have smooth : ContDiffAt ℝ ∞ (R.b.emb ∘ L.c) (L.c.symm p) :=
    contMDiffAt_iff_contDiffAt.mp ((R.b.regular.1 _).comp _
      (L.cs _ (L.c.map_target hp)))
  exact continuousAt_const.clm_comp ((smooth.continuousAt_fderiv (by simp)).comp
    (L.c.continuousAt_symm hp))

lemma quotient_cont {d : ℝ} {x : X (m+1)} (hx : d • x ∈ L.e.source)
    (hp : c.u (source L d x) ∈ L.c.target) : ContinuousAt (quotient L P d) x := by
  have cs : ContinuousAt (source L d) x :=
    (L.e.continuousAt hx).comp (f := fun v => d • v) (by fun_prop)
  exact ((project_cont P).continuousAt.comp cs).clm_comp
    ((push_cont L hp).comp (f := c.u ∘ source L d) (c.u.continuous.continuousAt.comp cs))


lemma quotient_congr {b : Core S.P R.M Z R.f} (B : Presentation R S b hk)
    {d : ℝ} {x : X (m+1)} (h : b.u =ᶠ[𝓝 (source L d x)] c.u) :
    quotient L B d x = quotient L P d x := by
  unfold quotient
  rw [project_congr h,h.eq_of_nhds]

end Coordinates

section Extension
open private compactDisk from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_5
open P202Specs.RelativeSingularChains P202Specs.LocalOrientation Obstruction
variable {n : ℕ} {i : Fin n} {a : Fin n → Core S.P R.M Z R.f}
  {L : Patch (m+1) S.P R.M (fun j => (a j).u) i} {s : ℝ} (D : Patch.Result a L s)

def innerRegion (r : ℝ) : Set S.P := insertPoint D '' {x | radiusSq x < r}

lemma insert_cont {x} (hx : x ∈ JointTopology.Kink.disk (m+1)) : ContinuousAt (insertPoint D) x :=
  (L.e.continuousAt (D.chart x hx).1).comp (f := fun v => D.d • v) (by fun_prop)

lemma insert_inj : InjOn (insertPoint D) (JointTopology.Kink.disk (m+1)) := by
  intro x hx y hy e
  exact smul_right_injective _ D.pos.ne' (L.e.injOn (D.chart x hx).1 (D.chart y hy).1 e)

lemma inner_open {r : ℝ} (hr : r ≤ 3600) : IsOpen (innerRegion D r) := by
  change IsOpen ((L.e ∘ (fun x : X (m+1) => D.d • x)) '' {x | radiusSq x < r})
  rw [image_comp]
  apply L.e.isOpen_image_of_subset_source
  · exact isOpenMap_smul₀ D.pos.ne' _ (isOpen_lt smoothRadius.continuous continuous_const)
  · rintro _ ⟨x,hx,rfl⟩
    exact (D.chart x (le_trans (le_of_lt hx) hr)).1

lemma region_closed {r : ℝ} (hr : r ≤ 3600) : IsClosed (closedRegion D r) := by
  have sub : {x : X (m+1) | radiusSq x ≤ r} ⊆ JointTopology.Kink.disk (m+1) := fun _ h => le_trans h hr
  have h := (compactDisk (m+1)).of_isClosed_subset
    (isClosed_le smoothRadius.continuous continuous_const) sub
  exact (h.image_of_continuousOn fun _ hx => (insert_cont D (sub hx)).continuousWithinAt).isClosed

def cutoff (x : X (m+1)) := max 0 (min 1 (3025 - radiusSq x))

lemma cutoff_pos {x : X (m+1)} (hx : radiusSq x < 3025) : 0 < cutoff x :=
  lt_of_lt_of_le (lt_min zero_lt_one (sub_pos.mpr hx)) (le_max_right _ _)

lemma cutoff_one {x : X (m+1)} (hx : radiusSq x ≤ 2500) : cutoff x = 1 := by
  rw [cutoff,min_eq_left (by linarith),max_eq_right zero_le_one]

def coordinates (p : S.P) : X (m+1) := D.d⁻¹ • L.e.symm p

lemma coordinates_insert {x} (hx : x ∈ JointTopology.Kink.disk (m+1)) :
    coordinates D (insertPoint D x) = x := by
  unfold coordinates insertPoint source
  rw [L.e.left_inv (D.chart _ hx).1,inv_smul_smul₀ D.pos.ne']

def extend (v : X (m+1) → E R.b.ambient) (p : S.P) : E R.b.ambient := by
  classical
  exact if p ∈ innerRegion D 3025 then
    cutoff (coordinates D p) • v (coordinates D p) else 0

theorem extend_insert (v : X (m+1) → E R.b.ambient) {x} (hx : x ∈ JointTopology.Kink.disk (m+1)) :
    extend D v (insertPoint D x) = cutoff x • v x := by
  unfold extend
  rw [coordinates_insert D hx]
  split
  · rfl
  · rename_i h
    have hr : 3025 ≤ radiusSq x := le_of_not_gt fun e => h ⟨x,e,rfl⟩
    have hz : cutoff x = 0 := max_eq_left (le_trans (min_le_right _ _) (sub_nonpos.mpr hr))
    rw [hz,zero_smul]

theorem extend_cont {v : X (m+1) → E R.b.ambient}
    (hv : ∀ x ∈ JointTopology.Kink.disk (m+1), ContinuousAt v x) : Continuous (extend D v) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases h : p ∈ innerRegion D 3600
  · obtain ⟨x,hx,rfl⟩ := h
    have hx' : x ∈ JointTopology.Kink.disk (m+1) := le_of_lt (show radiusSq x < 3600 from hx)
    have hc : ContinuousAt (coordinates D) (insertPoint D x) :=
      (continuousAt_const (y := D.d⁻¹)).smul (L.e.continuousAt_symm (L.e.map_source (D.chart _ hx').1))
    have cv : ContinuousAt v (coordinates D (insertPoint D x)) := by
      rw [coordinates_insert D hx']
      exact hv _ hx'
    have cc : Continuous (cutoff (m := m)) :=
      continuous_const.max (continuous_const.min (continuous_const.sub smoothRadius.continuous))
    apply ((cc.continuousAt.comp hc).smul (cv.comp hc)).congr
    filter_upwards [(inner_open D le_rfl).mem_nhds
      (show insertPoint D x ∈ innerRegion D 3600 from ⟨x,hx,rfl⟩)]
    rintro _ ⟨y,hy,rfl⟩
    symm
    change extend D v _ = cutoff (coordinates D _) • v (coordinates D _)
    rw [extend_insert D v (le_of_lt (show radiusSq y < 3600 from hy)),coordinates_insert D (le_of_lt (show radiusSq y < 3600 from hy))]
  · have hn : p ∉ closedRegion D 3025 := by
      rintro ⟨x,hx,rfl⟩
      exact h ⟨x,lt_of_le_of_lt hx (by norm_num : (3025:ℝ) < 3600),rfl⟩
    apply (continuousAt_const (y := (0 : E R.b.ambient))).congr
    filter_upwards [(region_closed D (by norm_num : (3025:ℝ) ≤ 3600)).isOpen_compl.mem_nhds hn]
      with y hy
    have h' : y ∉ innerRegion D 3025 := by
      rintro ⟨x,hx,rfl⟩
      exact hy ⟨x,le_of_lt (show radiusSq x < 3025 from hx),rfl⟩
    symm
    exact ite_eq_right h'


def outer : Set S.P := (innerRegion D 3025)ᶜ
def newZeros : Set S.P := insertPoint D '' (zeroSet (m+1) : Set (X (m+1)))

lemma outer_closed : IsClosed (outer D) := (inner_open D (by norm_num)).isClosed_compl
lemma collar_open : IsOpen (collar D) := (region_closed D (by norm_num)).isOpen_compl
lemma outer_sub : outer D ⊆ collar D := by
  rintro p hp ⟨x,hx,rfl⟩
  exact hp ⟨x,lt_of_le_of_lt hx (by norm_num : (2601:ℝ) < 3025),rfl⟩

lemma zeros_closed : IsClosed (newZeros D) :=
  ((zeroSet (m+1)).finite_toSet.image _).isClosed

lemma collar_disjoint : Disjoint (collar D) (newZeros D) := by
  apply disjoint_left.mpr
  rintro p hp ⟨x,hx,rfl⟩
  exact hp ⟨x,(zeros_inside hx).le.trans (by norm_num : (1:ℝ) ≤ 2601),rfl⟩

lemma old_target {x} (hx : x ∈ JointTopology.Kink.disk (m+1)) : (a i).u (insertPoint D x) ∈ L.c.target := by
  have h := (D.chart x hx).2.2.1
  have e := (L.sheet _ h (insertPoint D x)).mpr ⟨rfl,rfl⟩
  exact e.symm ▸ L.c.map_source (L.domain h)

structure Field (R : Representative (2*(m+1)) A) (S : Sphere (m+1))
    (c : Core S.P R.M Z R.f) (K : Set S.P) where
  val : S.P → E R.b.ambient
  cont : Continuous val
  mem : ∀ p, (val p).ofLp ∈ normalSpace R S c p
  nz : ∀ p, p ∉ K → val p ≠ 0

def Field.graph {K : Set S.P} (f : Field R S c K) :
    supportedPair S.P K ⟶ normalPair R S c :=
  ⟨TopCat.ofHom ⟨fun p => ⟨(p,f.val p),f.mem p⟩,
    (continuous_id.prodMk f.cont).subtype_mk _⟩, f.nz⟩

lemma makeField (P : Presentation R S c hk) (hi : Immersion S.P R.M c.u)
    (ht : ∀ x ∈ JointTopology.Kink.disk (m+1), c.u (insertPoint D x) ∈ L.c.target)
    (K : Set S.P) (ho : outer D ⊆ K) (v : X (m+1) → Y (m+1))
    (cv : ∀ x ∈ JointTopology.Kink.disk (m+1), ContinuousAt v x)
    (hv : ∀ x ∈ JointTopology.Kink.disk (m+1),
      (tangentRange (written L.e L.c D.d c.u) x).mkQ (v x) = 0 → insertPoint D x ∈ K) :
    ∃ f : Field R S c K, f.val = extend D (fun x => quotient L P D.d x (v x)) := by
  let w (x) := quotient L P D.d x (v x)
  have cw : Continuous (extend D w) := extend_cont D (fun x hx =>
    (quotient_cont P L (D.chart _ hx).1 (ht x hx)).clm_apply (cv x hx))
  refine ⟨⟨extend D w,cw,?_,?_⟩,rfl⟩
  · intro p
    by_cases h : p ∈ innerRegion D 3025
    · obtain ⟨x,hx,rfl⟩ := h
      have hd : x ∈ JointTopology.Kink.disk (m+1) :=
        le_trans (le_of_lt (show radiusSq x < 3025 from hx)) (by norm_num : (3025:ℝ) ≤ 3600)
      rw [extend_insert D w hd]
      exact closed_smul P _ _ (quotient_mem P L _ x _) _
    · have hz : extend D w p = 0 := ite_eq_right h
      rw [hz,← plane_iff]
      exact Submodule.zero_mem _
  · intro p hp
    have h : p ∈ innerRegion D 3025 := by
      by_contra hn
      exact hp (ho hn)
    obtain ⟨x,hx,rfl⟩ := h
    have hd : x ∈ JointTopology.Kink.disk (m+1) :=
      le_trans (le_of_lt (show radiusSq x < 3025 from hx)) (by norm_num : (3025:ℝ) ≤ 3600)
    rw [extend_insert D w hd]
    exact smul_ne_zero (cutoff_pos hx).ne' fun hzero =>
      hp (hv x hd ((quotient_zero P L hi D.pos (D.chart x hd).1 (ht x hd) _).mp hzero))

/-- The two normal fields agree over the unchanged collar, including outside
the chart. Their only possible zeros in the open insertion are the two
specified points of the new field. -/
theorem fields (P : Presentation R S (a i) hk) (B : Presentation R S D.b hk)
    (hi : Immersion S.P R.M (a i).u) (he : Even (m+1)) :
    let G := written L.e L.c D.d D.b.u
    ∃ (u : X (m+1) → Y (m+1)) (f : Field R S (a i) (outer D))
      (g : Field R S D.b (outer D ∪ newZeros D)),
      (∀ p ∈ collar D, f.val p = g.val p) ∧
      (∀ x, radiusSq x ≤ 2500 → g.val (insertPoint D x) = quotient L B D.d x (u x)) ∧
      (∀ x ∈ zeroSet (m+1), signedZero G u x s) ∧
      (∀ x, radiusSq x < 3025 → (g.val (insertPoint D x) = 0 ↔ x ∈ zeroSet (m+1))) := by
  intro G
  obtain ⟨u,hu,hz⟩ := patch_section D he
  obtain ⟨f,hf⟩ := makeField D P hi (fun _ => old_target D) (outer D) subset_rfl
    (fun _ => normalE (m+1)) (fun _ _ => continuousAt_const)
    (fun x hx h => (old_nonzero x (D.chart x hx).2.2.2.1 h).elim)
  obtain ⟨g,hg⟩ := makeField D B (new_immersion D) (fun _ => new_target D)
    (outer D ∪ newZeros D) subset_union_left u (fun x hx => (hu x hx).1.continuousAt)
    (fun x hx h => Or.inr ⟨x,(hu x hx).2.2.mp h,rfl⟩)
  refine ⟨u,f,g,?_,?_,hz,?_⟩
  · intro p hp
    rw [hf,hg]
    by_cases h : p ∈ innerRegion D 3025
    · obtain ⟨x,hx,rfl⟩ := h
      have hd : x ∈ JointTopology.Kink.disk (m+1) :=
        le_trans (le_of_lt (show radiusSq x < 3025 from hx)) (by norm_num : (3025:ℝ) ≤ 3600)
      have hr : 2601 < radiusSq x := lt_of_not_ge fun e => hp ⟨x,e,rfl⟩
      have eq := (D.chart x hd).2.2.2.2 (by linarith)
      have hv : quotient L B D.d x (u x) = quotient L B D.d x (normalE (m+1)) := by
        rw [← sub_eq_zero,← map_sub,quotient_zero B L (new_immersion D) D.pos
          (D.chart x hd).1 (new_target D hd),map_sub,sub_eq_zero]
        exact (hu x hd).2.1 (by linarith)
      rw [extend_insert D _ hd,extend_insert D _ hd,hv,quotient_congr P L B eq]
    · simp [extend,h]
  · intro x hx
    have hd : x ∈ JointTopology.Kink.disk (m+1) :=
      hx.trans (by norm_num : (2500:ℝ) ≤ 3600)
    rw [hg,extend_insert D _ hd,cutoff_one hx,one_smul]
  · intro x hx
    have hd : x ∈ JointTopology.Kink.disk (m+1) :=
      hx.le.trans (by norm_num : (3025:ℝ) ≤ 3600)
    rw [hg,extend_insert D _ hd,smul_eq_zero,or_iff_right (cutoff_pos hx).ne',
      quotient_zero B L (new_immersion D) D.pos (D.chart x hd).1 (new_target D hd)]
    exact (hu x hd).2.2


open IndexGeometry.TOP08.EvenKinkDegree.Localization
open P202.LocalOrientation

def commonSection (f : Field R S (a i) (outer D)) :
    supportedPair (collar D) (Subtype.val ⁻¹' outer D) ⟶ commonPair D :=
  ⟨TopCat.ofHom ⟨fun p => ⟨f.graph.map p.val,p.property⟩,
    (f.graph.map.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun p h => f.nz p.val h⟩

lemma first_restriction (f : Field R S (a i) (outer D)) :
    openSupportInclusion (collar D) (outer D) ≫ f.graph =
      commonSection D f ≫ oldInclusion D := PairMap.ext _ _ rfl

lemma second_restriction (f : Field R S (a i) (outer D))
    (g : Field R S D.b (outer D ∪ newZeros D)) (e : ∀ p ∈ collar D, f.val p = g.val p) :
    Localization.extend (openSupportInclusion (collar D) (outer D))
      (fun x => disjoint_left.mp (collar_disjoint D) x.property) ≫ g.graph =
        commonSection D f ≫ newInclusion D := by
  apply PairMap.ext
  apply ConcreteCategory.hom_ext
  intro x
  exact Subtype.ext (Prod.ext rfl (e x.val x.property).symm)


/-- The exterior term comes from one class in the relative homology
of the common bundle over the collar and exterior. -/
theorem separate (P : Presentation R S (a i) hk) (B : Presentation R S D.b hk)
    (f : Field R S (a i) (outer D)) (g : Field R S D.b (outer D ∪ newZeros D))
    (e : ∀ p ∈ collar D, f.val p = g.val p) (z : (H (m+1)).obj (whole S.P)) :
    ∃ (w : (H (m+1)).obj (commonPair D)),
      (H (m+1)).map (zeroGraph P) z = (H (m+1)).map (oldInclusion D) w ∧
      ∀ (T : Pair.{0}) (j : T ⟶ supportedPair S.P (newZeros D))
        (hj : ∀ x, j.map x ∉ outer D) (b : (H (m+1)).obj T),
        (H (m+1)).map j b = (H (m+1)).map (supportMap (subset_univ (newZeros D))) z →
        (H (m+1)).map (zeroGraph B) z = (H (m+1)).map (newInclusion D) w +
          (H (m+1)).map (extendRight j hj ≫ g.graph) b := by
  obtain ⟨v,hv⟩ := excise (outer_closed D) (collar_open D) (outer_sub D)
    ((H (m+1)).map (supportMap (subset_univ (outer D))) z)
  refine ⟨(H (m+1)).map (commonSection D f) v,?_,?_⟩
  · have he := graph_class P (supportMap (subset_univ (outer D)) ≫ f.graph) (fun _ => rfl)
    erw [← he,Functor.map_comp,ModuleCat.comp_apply,← hv,← ModuleCat.comp_apply,
      ← Functor.map_comp,first_restriction,Functor.map_comp]
    rfl
  intro T j hj b hb
  let r := supportMap (subset_univ (outer D ∪ newZeros D))
  have h := Localization.split (outer_closed D) (zeros_closed D)
    ((collar_disjoint D).mono_left (outer_sub D)) ((H (m+1)).map r z)
    (openSupportInclusion (collar D) (outer D)) j
    (fun x => disjoint_left.mp (collar_disjoint D) x.property) hj v b
    (by erw [← ModuleCat.comp_apply,← Functor.map_comp]; exact hv)
    (by erw [← ModuleCat.comp_apply,← Functor.map_comp]; exact hb)
  erw [← graph_class B (r ≫ g.graph) (fun _ => rfl),Functor.map_comp,ModuleCat.comp_apply,
    h,map_add,← ModuleCat.comp_apply,← Functor.map_comp,second_restriction D f g e]
  simp only [Functor.map_comp]
  rfl


open JointTopology
lemma chartFiber_cont (B : Presentation R S D.b hk) (y : Ball m → X (m+1))
    (cy : Continuous y) (hy : ∀ t, y t ∈ JointTopology.Kink.disk (m+1))
    (hb : ∀ t, basisDet (patchMap D) (y t) ≠ 0) :
    Continuous fun z : Ball m × E (m+1) =>
      (chartFiber D B (y z.1) (hy z.1) (hb z.1)).map z.2 := by
  let l := (liftLinear (k := m+1)).toContinuousLinearMap
  have cq : Continuous (quotient L B D.d ∘ y) := continuous_iff_continuousAt.mpr
    fun t => (quotient_cont B L (D.chart _ (hy t)).1 (new_target D (hy t))).comp cy.continuousAt
  have ci : Continuous (insertPoint D ∘ y) := continuous_iff_continuousAt.mpr
    fun t => (insert_cont D (hy t)).comp cy.continuousAt
  exact ((ci.comp continuous_fst).prodMk ((cq.comp continuous_fst).clm_apply
    (l.continuous.comp ((cartesian _).continuous.comp continuous_snd)))).subtype_mk _

def small (x : X (m+1)) (r : ℝ) (v : Ball m) := x + cartesian _ (r • v.val)

lemma small_center (x : X (m+1)) (r : ℝ) : small x r (center m) = x := by
  simp [small,Obstruction.center]

theorem evaluate_disk (B : Presentation R S D.b hk) (x : X (m+1)) (r : ℝ)
    (hy : ∀ t, radiusSq (small x r t) ≤ 2500)
    (u : X (m+1) → X (m+1) × X (m+1))
    (F : DiskDegree.SectionMap (m+1))
    (hb : ∀ t, basisDet (patchMap D) (small x r t) ≠ 0)
    (he : ∀ t, let z := small x r t
               (tangentRange (patchMap D) z).mkQ (u z) =
                 (tangentRange (patchMap D) z).mkQ (liftQ (cartesian _ (F.map t))))
    (G : diskPair (m+1) ⟶ normalPair R S D.b)
    (hG : ∀ t, (G.map t).val =
      (insertPoint D (small x r t),quotient L B D.d (small x r t) (u (small x r t))))
    (a₀ : EulerOb.diskH (m+1)) (ha : DiskDegree.Gen a₀) :
    ∃ (hx : x ∈ JointTopology.Kink.disk (m+1)) (hd : basisDet (patchMap D) x ≠ 0),
      (H (m+1)).map G a₀ = P202Specs.Degree.degree m (TopCat.ofHom (EulerOb.boundary F)) •
        (H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ chartFiber D B x hx hd) a₀ := by
  have ht (t) : small x r t ∈ JointTopology.Kink.disk (m+1) :=
    (hy t).trans (by norm_num : (2500:ℝ) ≤ 3600)
  have cy : Continuous (small x r) := continuous_const.add
    ((cartesian _).continuous.comp (show Continuous (fun v : Ball m => r • v.val) by fun_prop))
  have eq (t : Ball m) : G.map t = (chartFiber D B _ (ht t) (hb t)).map (F.map t) := by
    apply Subtype.ext
    refine (hG t).trans (Prod.ext rfl ?_)
    change quotient L B D.d _ _ = quotient L B D.d (small x r t) (liftQ (cartesian _ (F.map t)))
    rw [← sub_eq_zero,← map_sub,quotient_zero B L (new_immersion D) D.pos (D.chart _ (ht t)).1
      (new_target D (ht t)),map_sub,sub_eq_zero]
    exact he t
  have hact := family_action F (fun t => chartFiber D B _ (ht t) (hb t))
    (chartFiber_cont D B _ cy ht hb) G eq a₀ ha
  exact (show ∃ (hx : small x r (center m) ∈ JointTopology.Kink.disk (m+1))
      (hd : basisDet (patchMap D) (small x r (center m)) ≠ 0),
      (H (m+1)).map G a₀ = P202Specs.Degree.degree m (TopCat.ofHom (EulerOb.boundary F)) •
        (H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ chartFiber D B _ hx hd) a₀ from
    ⟨_,_,hact⟩) |> fun e => by rwa [small_center] at e


/-- The local action in the actual normal pair, with the determinant of
the tangent-first frame still recorded for orientation comparison. -/
theorem local_action (B : Presentation R S D.b hk) (hm : 2 ≤ m+1)
    {x : X (m+1)} {u : X (m+1) → Y (m+1)} {signIndex : ℤ}
    (hs : signedZero (patchMap D) u x (signIndex : ℝ))
    (a₀ : EulerOb.diskH (m+1)) (ha : DiskDegree.Gen a₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      (∀ t, radiusSq (small x r t) ≤ 2500) →
      ∀ G : diskPair (m+1) ⟶ normalPair R S D.b,
      (∀ t, (G.map t).val =
        (insertPoint D (small x r t),quotient L B D.d (small x r t) (u (small x r t)))) →
      ∃ (hx : x ∈ JointTopology.Kink.disk (m+1)) (hd : basisDet (patchMap D) x ≠ 0) (d : ℤ),
        Real.sign (basisDet (patchMap D) x) * d = (signIndex : ℝ) ∧
        (H (m+1)).map G a₀ = d •
          (H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ chartFiber D B x hx hd) a₀ := by
  obtain ⟨h,δ,hδ,_,hsmall⟩ := signed_disk hm hs
  refine ⟨δ,hδ,fun r hr hrd hy G hG => ?_⟩
  obtain ⟨F,d,hF,hb,hsignIndex,hd,_⟩ := hsmall r hr hrd
  have he (t : Ball m) :
      (tangentRange (patchMap D) (small x r t)).mkQ (u (small x r t)) =
      (tangentRange (patchMap D) (small x r t)).mkQ (liftQ (cartesian _ (F.map t))) := by
    erw [hF t,centered,ContinuousLinearEquiv.apply_symm_apply]
    exact (hb t).2
  obtain ⟨hx,hdet,eq⟩ := evaluate_disk D B x r hy u F (fun t => (hb t).1) he G hG a₀ ha
  exact ⟨hx,hdet,d,hsignIndex,by rwa [hd] at eq⟩

end Extension
end Transport
namespace Transport
section Disks
open Filter JointTopology.Kink JointTopology Obstruction IndexGeometry.TOP08.EvenKinkDegree.Localization
open P202Specs.RelativeSingularChains P202Specs.LocalOrientation P202.LocalOrientation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {n : ℕ} {i : Fin n} {a : Fin n → Core S.P R.M Z R.f}
  {L : Patch (m+1) S.P R.M (fun j => (a j).u) i} {s : ℝ} (D : Patch.Result a L s)

/-- A chart orientation, expressed using disks rather than a choice of atlas. -/
def SourceSign (z : (H (m+1)).obj (whole S.P)) (b : EulerOb.diskH (m+1)) (ε : ℤ) : Prop :=
  ∀ x ∈ zeroSet (m+1), ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
    ∀ j : diskPair (m+1) ⟶ localPair S.P (insertPoint D x),
    (∀ t : Ball m, j.map t = insertPoint D (small x r t)) →
    (H (m+1)).map j (ε • b) = (H (m+1)).map (pointMap (mem_univ (insertPoint D x))) z

lemma zeros_disk {x : X (m+1)} (hx : x ∈ zeroSet (m+1)) : x ∈ Kink.disk (m+1) :=
  (zeros_inside hx).le.trans (by norm_num : (1:ℝ) ≤ 3600)

lemma small_choice {x : X (m+1)} (hx : x ∈ zeroSet (m+1)) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ ∀ t : Ball m, radiusSq (small x r t) ≤ 2500 ∧
      (small x r t ∈ zeroSet (m+1) → small x r t = x) := by
  let y (v : E (m+1)) := x + cartesian _ v
  have cy : Continuous y := continuous_const.add (cartesian _).continuous
  let U := (zeroSet (m+1) : Set (X (m+1))) \ {x}
  have hu : IsClosed U := ((zeroSet (m+1)).finite_toSet.sdiff).isClosed
  have ho : IsOpen {v | radiusSq (y v) < 2500 ∧ y v ∉ U} :=
    (isOpen_lt (smoothRadius.continuous.comp cy) continuous_const).inter
      (hu.isOpen_compl.preimage cy)
  have hz : y 0 = x := by simp [y]
  obtain ⟨ρ,hρ,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (x := 0) (by
    simp only [mem_ofPred_eq,hz]
    exact ⟨(zeros_inside hx).trans (by norm_num),by simp [U]⟩))
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hd hρ)
  refine ⟨r,hr,(lt_min_iff.mp hr').1,fun t => ?_⟩
  have hm : r • t.val ∈ Metric.ball (0 : E (m+1)) ρ := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    have ht : ‖t.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using t.property
    exact (mul_le_of_le_one_right hr.le ht).trans_lt (lt_min_iff.mp hr').2
  exact ⟨(hsub hm).1.le,fun e => Classical.byContradiction fun h => (hsub hm).2 ⟨e,h⟩⟩

abbrev patchSupport := outer D ∪ newZeros D

lemma in_support {x : X (m+1)} (hx : x ∈ zeroSet (m+1)) :
    insertPoint D x ∈ patchSupport D := Or.inr ⟨x,hx,rfl⟩

lemma disk_map {x : X (m+1)} (hx : x ∈ zeroSet (m+1)) {δ : ℝ} (hd : 0 < δ) :
    ∃ (r : ℝ) (j : diskPair (m+1) ⟶ supportedPair S.P (patchSupport D)),
      0 < r ∧ r < δ ∧ (∀ t, radiusSq (small x r t) ≤ 2500) ∧
      (∀ t : Ball m, j.map t = insertPoint D (small x r t)) ∧
      ∀ t, j.map t ∉ outer D ∧ (j.map t ∈ newZeros D → j.map t = insertPoint D x) := by
  obtain ⟨r,hr,hr',hy⟩ := small_choice hx hd
  have hdisk (t) : small x r t ∈ Kink.disk (m+1) :=
    (hy t).1.trans (by norm_num : (2500:ℝ) ≤ 3600)
  have cy : Continuous (small x r) := continuous_const.add
    ((cartesian _).continuous.comp (show Continuous (fun v : Ball m => r • v.val) by fun_prop))
  have ci : Continuous (insertPoint D ∘ small x r) := continuous_iff_continuousAt.mpr
    fun t => (insert_cont D (hdisk t)).comp cy.continuousAt
  have ho (t) : insertPoint D (small x r t) ∉ outer D :=
    fun e => e ⟨_,lt_of_le_of_lt (hy t).1 (by norm_num : (2500:ℝ) < 3025),rfl⟩
  have he (t) (h : insertPoint D (small x r t) ∈ newZeros D) : small x r t = x := by
    obtain ⟨u,hu,eq⟩ := h
    exact (hy t).2 ((insert_inj D (zeros_disk hu) (hdisk t) eq) ▸ hu)
  refine ⟨r,⟨TopCat.ofHom ⟨_,ci⟩,?_⟩,hr,hr',fun t => (hy t).1,fun t => rfl,
    fun t => ⟨ho t,fun h => congrArg (insertPoint D) (he t h)⟩⟩
  intro t ht h
  have ez := he t (h.resolve_left (ho t))
  have ev : r • (t : Ball m).val = 0 := (cartesian _).injective (by
    rw [map_zero]
    exact add_left_cancel (ez.trans (add_zero x).symm))
  have et := (smul_eq_zero.mp ev).resolve_left hr.ne'
  change ‖(t : Ball m).val‖ = 1 at ht
  simp [et] at ht

lemma contribution (B : Presentation R S D.b hk) (hm : 2 ≤ m+1)
    (g : Field R S D.b (patchSupport D)) (u : X (m+1) → Y (m+1))
    (hg : ∀ y, radiusSq y ≤ 2500 → g.val (insertPoint D y) = quotient L B D.d y (u y))
    {z : (H (m+1)).obj (whole S.P)} {b : EulerOb.diskH (m+1)} {ε signIndex : ℤ}
    (hgen : DiskDegree.Gen b) (hz : SourceSign D z b ε)
    {x : X (m+1)} (hx : x ∈ zeroSet (m+1)) (hs : signedZero (patchMap D) u x (signIndex : ℝ)) :
    ∃ j : diskPair (m+1) ⟶ supportedPair S.P (patchSupport D),
      (∀ t, j.map t ∉ outer D ∧ (j.map t ∈ newZeros D → j.map t = insertPoint D x)) ∧
      (H (m+1)).map (j ≫ pointMap (in_support D hx)) (ε • b) =
        (H (m+1)).map (pointMap (mem_univ (insertPoint D x))) z ∧
      Contribution D B b ε signIndex x ((H (m+1)).map (j ≫ g.graph) (ε • b)) := by
  obtain ⟨δ,hδ,act⟩ := local_action D B hm hs b hgen
  obtain ⟨ρ,hρ,src⟩ := hz x hx
  obtain ⟨r,j,hr,hr',hy,he,ho⟩ := disk_map D hx (lt_min hδ hρ)
  refine ⟨j,ho,src r hr (lt_min_iff.mp hr').2 _ he,?_⟩
  have eq (t : Ball m) : ((j ≫ g.graph).map t).val =
      (insertPoint D (small x r t),quotient L B D.d (small x r t) (u (small x r t))) := by
    change (j.map t,g.val (j.map t)) = _
    rw [he,hg _ (hy t)]
  obtain ⟨hd,hdet,d,hsg,hact⟩ := act r hr (lt_min_iff.mp hr').1 hy (j ≫ g.graph) eq
  exact ⟨hd,hdet,d,hsg,by rw [map_zsmul,hact]⟩

/-- The contributions of the two actual zeros, separated from one common
exterior class. The source orientation is kept explicit. -/
theorem decompose (P : Presentation R S (a i) hk) (B : Presentation R S D.b hk)
    (hm : 2 ≤ m+1) (he : Even (m+1)) (hi : Immersion S.P R.M (a i).u)
    {z : (H (m+1)).obj (whole S.P)} {b : EulerOb.diskH (m+1)} {ε signIndex : ℤ}
    (hgen : DiskDegree.Gen b) (hz : SourceSign D z b ε) (hs : s = (signIndex : ℝ)) :
    ∃ (w : (H (m+1)).obj (commonPair D)) (x y : X (m+1))
      (v u : (H (m+1)).obj (normalPair R S D.b)),
      x ∈ zeroSet (m+1) ∧ y ∈ zeroSet (m+1) ∧ x ≠ y ∧
      Contribution D B b ε signIndex x v ∧ Contribution D B b ε signIndex y u ∧
      (H (m+1)).map (zeroGraph P) z = (H (m+1)).map (oldInclusion D) w ∧
      (H (m+1)).map (zeroGraph B) z = (H (m+1)).map (newInclusion D) w + (v + u) := by
  subst s
  obtain ⟨l,f,g,ef,hg,hsg,_⟩ := fields D P B hi he
  obtain ⟨x,y,hne,hxy⟩ := Finset.card_eq_two.mp (zero_card (k := m+1))
  have hx : x ∈ zeroSet (m+1) := by simp [hxy]
  have hy : y ∈ zeroSet (m+1) := by simp [hxy]
  have hn : insertPoint D x ≠ insertPoint D y :=
    fun e => hne (insert_inj D (zeros_disk hx) (zeros_disk hy) e)
  have ez : newZeros D = {insertPoint D x} ∪ {insertPoint D y} := by
    simp [newZeros,hxy,Set.pair_comm]
  obtain ⟨j,hj,ej,vj⟩ := contribution D B hm g l hg hgen hz hx (hsg x hx)
  obtain ⟨k,hk',ek,vk⟩ := contribution D B hm g l hg hgen hz hy (hsg y hy)
  obtain ⟨c,hc⟩ := excise (outer_closed D) (collar_open D) (outer_sub D)
    ((H (m+1)).map (supportMap (subset_univ (outer D))) z)
  refine ⟨(H (m+1)).map (commonSection D f) c,x,y,_,_,hx,hy,hne,vj,vk,?_,?_⟩
  · have e := graph_class P (supportMap (subset_univ (outer D)) ≫ f.graph) (fun _ => rfl)
    erw [← e,Functor.map_comp,ModuleCat.comp_apply,← hc,← ModuleCat.comp_apply,
      ← Functor.map_comp,first_restriction,Functor.map_comp]
    rfl
  let r := supportMap (subset_univ (patchSupport D))
  let i₀ := Localization.extend (openSupportInclusion (collar D) (outer D))
    (fun x => disjoint_left.mp (collar_disjoint D) x.property)
  have h := Localization.three (outer_closed D) (zeros_closed D)
    ((collar_disjoint D).mono_left (outer_sub D)) hn ez (in_support D hx) (in_support D hy)
    z i₀ j k (fun x => disjoint_left.mp (collar_disjoint D) x.property)
    (fun t => ⟨(hj t).1,fun e => hn (((hj t).2 (e.symm ▸ (show insertPoint D y ∈ newZeros D
      from ⟨y,hy,rfl⟩))).symm.trans e)⟩)
    (fun t => ⟨(hk' t).1,fun e => hn.symm (((hk' t).2 (e.symm ▸ (show insertPoint D x ∈ newZeros D
      from ⟨x,hx,rfl⟩))).symm.trans e)⟩)
    c (ε • b) (ε • b) hc ej ek
  have ee : i₀ ≫ g.graph = commonSection D f ≫ newInclusion D := second_restriction D f g ef
  erw [← graph_class B (r ≫ g.graph) (fun _ => rfl),Functor.map_comp,ModuleCat.comp_apply,
    h,map_add,map_add,← ModuleCat.comp_apply,← Functor.map_comp,ee]
  simp only [Functor.map_comp]
  rfl
set_option synthInstance.maxHeartbeats 100000

section Source
variable {T : Type} [TopologicalSpace T] [T2Space T]
  (e : OpenPartialHomeomorph (E (m+1)) T)
  (dom : Metric.closedBall 0 4 ⊆ e.source)

def coreBall := e '' Metric.closedBall 0 1

include dom in
lemma coreIso (x : E (m+1)) (hx : ‖x‖ ≤ 1) (h : e x ∈ coreBall e) :
    IsIso ((H (m+1)).map (pointMap h)) := by
  have sub : Metric.closedBall (0 : E (m+1)) 1 ⊆ e.source :=
    (Metric.closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 4)).trans dom
  have hc : IsClosed (coreBall e) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn.mono sub)).isClosed
  exact (partialHomeomorph_pointMap_isIso_iff ℤ e _ Metric.isClosed_closedBall sub _ hc
    (image_subset_iff.mpr fun _ hv => e.map_source (sub hv))
    (fun v hv => ⟨fun h => ⟨_,h,rfl⟩,by
      rintro ⟨y,hy,eq⟩
      exact e.injOn (sub hy) hv eq ▸ hy⟩)
    (show x ∈ Metric.closedBall 0 1 by simpa using hx) (m+1)).mp
    (closedBall_pointMap_isIso ℤ ℤ _ _)

def slide (x : E (m+1)) (r : ℝ) (t : I) (v : Ball m) :=
  t.val • x + ((1-t.val)*2 + t.val*r) • v.val

lemma slide_bound {x : E (m+1)} (hx : ‖x‖ ≤ 1) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2)
    (t : I) (v : Ball m) : slide x r t v ∈ Metric.closedBall 0 4 := by
  have h0 := t.property.1
  have h1 := t.property.2
  have h2 : 0 ≤ (1-t.val)*2 + t.val*r := by nlinarith
  have hv : ‖v.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using v.property
  rw [Metric.mem_closedBall,dist_zero_right,slide]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h0,abs_of_nonneg h2]
  nlinarith [mul_le_of_le_one_right h2 hv]

lemma slide_ne {x : E (m+1)} (hx : ‖x‖ ≤ 1) {r : ℝ} (hr : 0 < r)
    (t : I) (v : Ball m) (hv : ‖v.val‖ = 1) : slide x r t v ≠ x := by
  intro h
  have he : ((1-t.val)*2 + t.val*r) • v.val = (1-t.val) • x := by
    rw [sub_smul,one_smul,eq_sub_iff_add_eq,add_comm _ (t.val • x)]
    exact h
  have hh := congrArg norm he
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hv,mul_one,
    abs_of_nonneg (sub_nonneg.mpr t.property.2)] at hh
  have h0 := t.property.1
  have h1 := t.property.2
  rcases h0.eq_or_lt with ht|ht
  · rw [← ht] at hh; simp at hh; linarith
  linarith [mul_pos ht hr,le_abs_self ((1-t.val)*2 + t.val*r),mul_le_of_le_one_right
    (sub_nonneg.mpr t.property.2) hx]

def largeDisk (dom : Metric.closedBall 0 4 ⊆ e.source) : diskPair (m+1) ⟶ supportedPair T (coreBall e) := by
  have hs (v : Ball m) : (2:ℝ) • v.val ∈ e.source := by
    apply dom
    have hv : ‖v.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using v.property
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul]
    norm_num
    linarith
  have hc : Continuous (fun v : Ball m => e ((2:ℝ) • v.val)) :=
    continuous_iff_continuousAt.mpr fun v =>
      (e.continuousAt (hs v)).comp (f := fun w : Ball m => (2:ℝ) • w.val) (by fun_prop)
  refine ⟨TopCat.ofHom ⟨_,hc⟩,?_⟩
  intro v hv
  rintro ⟨x,hx,eq⟩
  change ‖(v : Ball m).val‖ = 1 at hv
  have he := e.injOn (dom (Metric.closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 4) hx))
    (hs v) eq
  rw [he,Metric.mem_closedBall,dist_zero_right,norm_smul,hv] at hx
  norm_num at hx

omit [T2Space T] in
lemma origin_mem : e 0 ∈ coreBall e := ⟨0,by simp,rfl⟩

include dom in
omit [T2Space T] in
theorem slide_eq
    {x : E (m+1)} (hx : ‖x‖ ≤ 1) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2)
    (j : diskPair (m+1) ⟶ localPair T (e x)) (hj : ∀ t : Ball m, j.map t = e (x + r • t.val)) :
    ∀ hm : e x ∈ coreBall e,
    (H (m+1)).map (largeDisk e dom ≫ pointMap hm) = (H (m+1)).map j := by
  intro hm
  have cs : Continuous fun p : I × Ball m => slide x r p.1 p.2 := by unfold slide; fun_prop
  have hc : Continuous fun p : I × Ball m => e (slide x r p.1 p.2) :=
    continuous_iff_continuousAt.mpr fun p =>
      (e.continuousAt (dom (slide_bound hx hr hr' p.1 p.2))).comp (f := fun w : I × Ball m => slide x r w.1 w.2) cs.continuousAt
  have h : P202Specs.PrismHomotopy.PairHomotopy (largeDisk e dom ≫ pointMap hm) j := by
    refine ⟨{ toFun := fun p => e (slide x r p.1 p.2)
              continuous_toFun := hc
              map_zero_left := ?_
              map_one_left := ?_ },?_⟩
    · intro v
      change e (slide x r 0 v) = e ((2:ℝ) • (v : Ball m).val)
      simp [slide]
    · intro v
      rw [hj]
      simp [slide]
    · intro t v he
      exact slide_ne hx hr t v.val v.property (e.injOn (dom (slide_bound hx hr hr' t v.val))
        (dom (by simpa using hx.trans (by norm_num : (1:ℝ) ≤ 4))) he)
  have eq := (P202.PrismHomotopy.relativeHomology ℤ ℤ h (m+1 : ℕ)).1
  change (H (m+1)).map (largeDisk e dom ≫ pointMap hm) = (H (m+1)).map j at eq
  exact eq

include dom in
theorem slide_action (z : (H (m+1)).obj (whole T)) (b : EulerOb.diskH (m+1))
    (h0 : (H (m+1)).map (largeDisk e dom ≫ pointMap (origin_mem e)) b =
      (H (m+1)).map (pointMap (mem_univ (e 0))) z)
    {x : E (m+1)} (hx : ‖x‖ ≤ 1) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2)
    (j : diskPair (m+1) ⟶ localPair T (e x)) (hj : ∀ t : Ball m, j.map t = e (x + r • t.val)) :
    (H (m+1)).map j b = (H (m+1)).map (pointMap (mem_univ (e x))) z := by
  have hz : (H (m+1)).map (largeDisk e dom) b =
      (H (m+1)).map (supportMap (subset_univ (coreBall e))) z := by
    let := coreIso e dom 0 (by simp) (origin_mem e)
    apply (asIso ((H (m+1)).map (pointMap (origin_mem e)))).toLinearEquiv.injective
    rw [Functor.map_comp,ModuleCat.comp_apply] at h0
    refine h0.trans ?_
    exact (congrArg (fun f : whole T ⟶ localPair T (e 0) => (H (m+1)).map f z)
      (show pointMap (mem_univ (e 0)) =
        supportMap (subset_univ (coreBall e)) ≫ pointMap (origin_mem e) from PairMap.ext _ _ rfl)).trans
        (by rw [Functor.map_comp]; rfl)
  have hm : e x ∈ coreBall e := ⟨x,by simpa using hx,rfl⟩
  have eq := slide_eq e dom hx hr hr' j hj hm
  rw [← eq,Functor.map_comp,ModuleCat.comp_apply,hz,← ModuleCat.comp_apply,← Functor.map_comp]
  rfl

end Source

def scaledChart : OpenPartialHomeomorph (E (m+1)) S.P :=
  ((cartesian _).toHomeomorph.trans (Homeomorph.smulOfNeZero D.d D.pos.ne')).transOpenPartialHomeomorph L.e

lemma radius_norm (v : E (m+1)) : radiusSq (cartesian _ v) = ‖v‖^2 :=
  (EuclideanSpace.real_norm_sq_eq v).symm

lemma scaled_dom : Metric.closedBall 0 4 ⊆ (scaledChart D).source := by
  intro v hv
  apply (D.chart (cartesian _ v) _).1
  change radiusSq (cartesian _ v) ≤ 3600
  rw [radius_norm]
  rw [Metric.mem_closedBall,dist_zero_right] at hv
  nlinarith [norm_nonneg v]

def centerDisk : diskPair (m+1) ⟶ localPair S.P (scaledChart D 0) :=
  largeDisk (scaledChart D) (scaled_dom D) ≫ pointMap (origin_mem (scaledChart D))

theorem source_from_center {z : (H (m+1)).obj (whole S.P)} {b : EulerOb.diskH (m+1)} {ε : ℤ}
    (h : (H (m+1)).map (centerDisk D) (ε • b) =
      (H (m+1)).map (pointMap (mem_univ (scaledChart D 0))) z) :
    SourceSign D z b ε := by
  intro x hx
  let v := (cartesian _).symm x
  have hv : cartesian _ v = x := (cartesian _).apply_symm_apply _
  have hn : ‖v‖ ≤ 1 := by
    have h' := zeros_inside hx
    rw [← hv,radius_norm] at h'
    nlinarith
  refine ⟨2,by norm_num,fun r hr hr' j hj => ?_⟩
  have aux (w : X (m+1)) (hw : cartesian _ v = w)
      (l : diskPair (m+1) ⟶ localPair S.P (insertPoint D w))
      (hl : ∀ t : Ball m, l.map t = insertPoint D (small w r t)) :
      (H (m+1)).map l (ε • b) = (H (m+1)).map (pointMap (mem_univ (insertPoint D w))) z := by
    subst w
    apply slide_action (scaledChart D) (scaled_dom D) z _ h hn hr hr'.le l
    intro t
    refine (hl t).trans ?_
    change insertPoint D _ = insertPoint D (cartesian _ (v + r • t.val))
    rw [map_add]
    rfl
  exact aux x hv j hj

lemma scaled_zero : scaledChart D 0 = L.e 0 := by
  change L.e (D.d • cartesian _ 0) = _
  rw [map_zero,smul_zero]

def fixedCenter : diskPair (m+1) ⟶ localPair S.P (L.e 0) :=
  ⟨(centerDisk D).map,fun v hv he =>
    (centerDisk D).mapsTo hv ((show (centerDisk D).map v = L.e 0 from he).trans (scaled_zero D).symm)⟩

lemma center_eq {p : S.P} (hp : p = scaledChart D 0)
    (j : diskPair (m+1) ⟶ localPair S.P p) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2)
    (hj : ∀ t : Ball m, j.map t = scaledChart D (r • t.val))
    (k : diskPair (m+1) ⟶ localPair S.P p) (hk : ∀ t : Ball m, k.map t = (centerDisk D).map t) :
    (H (m+1)).map k = (H (m+1)).map j := by
  subst p
  have eq : k = centerDisk D := PairMap.ext _ _ (ConcreteCategory.hom_ext _ _ hk)
  rw [eq]
  exact slide_eq (scaledChart D) (scaled_dom D) (x := 0) (by simp) hr hr' j
    (fun t => (hj t).trans (by rw [zero_add])) (origin_mem _)

lemma fixedCenter_eq_of_le {s' : ℝ} (D' : Patch.Result a L s') (h : D'.d ≤ D.d) :
    (H (m+1)).map (fixedCenter D) = (H (m+1)).map (fixedCenter D') := by
  refine center_eq D (scaled_zero D).symm _ (r := D'.d * 2 / D.d)
    (div_pos (mul_pos D'.pos (by norm_num)) D.pos)
    ((div_le_iff₀ D.pos).mpr (by linarith)) ?_ _ (fun _ => rfl)
  intro t
  change L.e (D'.d • cartesian _ ((2:ℝ) • t.val)) =
    L.e (D.d • cartesian _ ((D'.d * 2 / D.d) • t.val))
  rw [map_smul,map_smul,smul_smul,smul_smul,mul_div_cancel₀ _ D.pos.ne']

lemma fixedCenter_eq {s' : ℝ} (D' : Patch.Result a L s') :
    (H (m+1)).map (fixedCenter D) = (H (m+1)).map (fixedCenter D') := by
  rcases le_total D'.d D.d with h|h
  · exact fixedCenter_eq_of_le D D' h
  · exact (fixedCenter_eq_of_le D' D h).symm

open private localIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDiskDegree

lemma chart_disk_iso {T : Type} [TopologicalSpace T] [T2Space T]
    (e : OpenPartialHomeomorph (E (m+1)) T) (hd : Metric.closedBall 0 1 ⊆ e.source)
    {p : T} (hp : e 0 = p) (j : diskPair (m+1) ⟶ localPair T p)
    (hj : ∀ v : Ball m, j.map v = e v.val) :
    IsIso ((H (m+1)).map j) := by
  subst p
  let o : e.source := ⟨0,hd (by simp)⟩
  let l : diskPair (m+1) ⟶ localPair e.source o := by
    refine ⟨TopCat.ofHom ⟨fun v => ⟨v.val,hd v.property⟩,continuous_subtype_val.subtype_mk _⟩,?_⟩
    intro v hv he
    exact (DiskSpec.intoLocal (m+1)).mapsTo hv (congrArg Subtype.val
      (show (⟨v.val,hd v.property⟩ : e.source) = o from he))
  let u := P202.LocalOrientation.openLocalInclusion e.source o
  let w := localPairIsoOfHomeomorph e.toHomeomorphSourceTarget o
  let v := P202.LocalOrientation.openLocalInclusion e.target (e.toHomeomorphSourceTarget o)
  let F := H (m+1)
  have hu : IsIso (F.map u) := openLocalInclusion_isIso ℤ _ e.open_source o _
  have hv : IsIso (F.map v) := openLocalInclusion_isIso ℤ _ e.open_target _ _
  have hcomp : IsIso (F.map l ≫ F.map u) := by
    rw [← Functor.map_comp,show l ≫ u = DiskSpec.intoLocal (m+1) from PairMap.ext _ _ rfl]
    exact localIso _
  have hl := IsIso.of_isIso_comp_right (F.map l) (F.map u)
  have eq : j = l ≫ w.hom ≫ v := PairMap.ext _ _ (ConcreteCategory.hom_ext _ _ hj)
  change IsIso (F.map j)
  rw [eq,Functor.map_comp,Functor.map_comp]
  infer_instance

lemma fixedCenter_iso : IsIso ((H (m+1)).map (fixedCenter D)) := by
  let e := (Homeomorph.smulOfNeZero (2:ℝ) (by norm_num)).transOpenPartialHomeomorph (scaledChart D)
  apply chart_disk_iso e _ _ _ (fun _ => rfl)
  · intro v hv
    apply scaled_dom D
    change (2:ℝ) • v ∈ Metric.closedBall 0 4
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul]
    rw [Metric.mem_closedBall,dist_zero_right] at hv
    norm_num
    linarith
  · change scaledChart D ((2:ℝ) • 0) = _
    rw [smul_zero,scaled_zero]

lemma source_of_fixed {z : (H (m+1)).obj (whole S.P)} {b : EulerOb.diskH (m+1)} {ε : ℤ}
    (h : (H (m+1)).map (fixedCenter D) (ε • b) =
      (H (m+1)).map (pointMap (mem_univ (L.e 0))) z) :
    SourceSign D z b ε := by
  have aux (p : S.P) (hp : p = scaledChart D 0) (j : diskPair (m+1) ⟶ localPair S.P p)
      (hj : ∀ t : Ball m, j.map t = (centerDisk D).map t)
      (h' : (H (m+1)).map j (ε • b) = (H (m+1)).map (pointMap (mem_univ p)) z) :
      SourceSign D z b ε := by
    subst p
    rw [show j = centerDisk D from PairMap.ext _ _ (ConcreteCategory.hom_ext _ _ hj)] at h'
    exact source_from_center D h'
  exact aux _ (scaled_zero D).symm _ (fun _ => rfl) h

lemma compare_generators {V : Type} [AddCommGroup V] {v w : V}
    (hv : DiskDegree.Gen v) (hw : DiskDegree.Gen w) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ε • v = w := by
  obtain ⟨ε,hε⟩ := hv.2 w
  obtain ⟨d,hd⟩ := hw.2 v
  change ε • v = w at hε
  change d • w = v at hd
  refine ⟨ε,Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨d,?_⟩),hε⟩
  apply hv.1
  change (1:ℤ) • v = (ε*d) • v
  rw [one_smul,mul_comm,mul_smul,hε,hd]

theorem uniform_source (L : Patch (m+1) S.P R.M (fun j => (a j).u) i)
    (z : (H (m+1)).obj (whole S.P)) (b : EulerOb.diskH (m+1)) (hb : DiskDegree.Gen b)
    (hz : DiskDegree.Gen ((H (m+1)).map (pointMap (mem_univ (L.e 0))) z)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ s : ℝ, ∀ D : Patch.Result a L s, SourceSign D z b ε := by
  by_cases h : ∃ s : ℝ, Nonempty (Patch.Result a L s)
  · obtain ⟨s,⟨D⟩⟩ := h
    let := fixedCenter_iso D
    have gen : DiskDegree.Gen ((H (m+1)).map (fixedCenter D) b) := by
      let e := (asIso ((H (m+1)).map (fixedCenter D))).toLinearEquiv
      have he := e.bijective.comp hb
      simp only [Function.comp_def,map_zsmul] at he
      exact he
    obtain ⟨ε,hε,eq⟩ := compare_generators gen hz
    refine ⟨ε,hε,fun t D' => source_of_fixed D' ?_⟩
    rw [fixedCenter_eq D' D,map_zsmul]
    exact eq
  exact ⟨1,Or.inl rfl,fun s D => (h ⟨s,⟨D⟩⟩).elim⟩
end Disks
end Transport

open JointTopology Obstruction IndexGeometry.TOP08.EvenKinkDegree.Localization
open P202Specs.RelativeSingularChains P202Specs.LocalOrientation P202.LocalOrientation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxHeartbeats 100000
namespace Obstruction
section
variable {T W : Type} [TopologicalSpace T] [TopologicalSpace W] [T2Space T] [T2Space W]
  {k : ℕ}

/-- An embedding inducing a neighborhood of the marked point preserves local homology. -/
lemma embedding_local_iso (x : T) (f : T → W) (hf : Topology.IsEmbedding f)
    (h : f x ∈ interior (range f)) (j : localPair T x ⟶ localPair W (f x))
    (hj : ∀ t : T, j.map t = f t) (k : ℕ) : IsIso ((H k).map j) := by
  let U := f ⁻¹' interior (range f)
  let g := f ∘ (Subtype.val : U → T)
  have hg : Topology.IsEmbedding g := hf.comp .subtypeVal
  have ho : IsOpen (range g) := by
    rw [show range g = interior (range f) by
      unfold g U
      rw [range_comp,Subtype.range_val,image_preimage_eq_of_subset interior_subset]]
    exact isOpen_interior
  let a : U := ⟨x,h⟩
  let i := P202.LocalOrientation.openLocalInclusion U a
  let w := localPairIsoOfHomeomorph hg.toHomeomorph a
  let v := P202.LocalOrientation.openLocalInclusion (range g) (hg.toHomeomorph a)
  have hi : IsIso ((H k).map i) :=
    openLocalInclusion_isIso ℤ U (isOpen_interior.preimage hf.continuous) a k
  have hv : IsIso ((H k).map v) := openLocalInclusion_isIso ℤ _ ho _ k
  have eq : i ≫ j = w.hom ≫ v :=
    PairMap.ext _ _ (ConcreteCategory.hom_ext _ _ fun t => hj t.val)
  have hc : IsIso ((H k).map i ≫ (H k).map j) := by
    rw [← Functor.map_comp,eq,Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left ((H k).map i) ((H k).map j)

omit [T2Space T] in
lemma generator_at_support (z : (H k).obj (whole T)) {K : Set T} {x : T} (hx : x ∈ K)
    (h : IsIso ((H k).map (pointMap hx))) :
    DiskDegree.Gen ((H k).map (pointMap (mem_univ x)) z) ↔
      DiskDegree.Gen ((H k).map (supportMap (subset_univ K)) z) := by
  rw [show pointMap (mem_univ x) = supportMap (subset_univ K) ≫ pointMap hx from
    PairMap.ext _ _ rfl,Functor.map_comp,ModuleCat.comp_apply]
  have e := (asIso ((H k).map (pointMap hx))).toLinearEquiv.bijective.of_comp_iff'
    (fun n : ℤ => n • (H k).map (supportMap (subset_univ K)) z)
  simp only [Function.comp_def,map_zsmul] at e
  exact e

lemma generator_in_chart {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (e : OpenPartialHomeomorph V T) (he : e.source = univ)
    (z : (H k).obj (whole T)) {p q : T} (hp : p ∈ e.target) (hq : q ∈ e.target)
    (hz : DiskDegree.Gen ((H k).map (pointMap (mem_univ p)) z)) :
    DiskDegree.Gen ((H k).map (pointMap (mem_univ q)) z) := by
  let r := max ‖e.symm p‖ ‖e.symm q‖
  let K := Metric.closedBall (0 : V) r
  have sub : K ⊆ e.source := he.symm ▸ subset_univ K
  have hc : IsClosed (e '' K) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn.mono sub)).isClosed
  have aux (x : T) (hx : x ∈ e.target) (hr : ‖e.symm x‖ ≤ r) :
      DiskDegree.Gen ((H k).map (pointMap (mem_univ x)) z) ↔
      DiskDegree.Gen ((H k).map (supportMap (subset_univ (e '' K))) z) := by
    obtain ⟨v,hv,rfl⟩ : x ∈ e '' K := ⟨e.symm x,by simpa [K] using hr,e.right_inv hx⟩
    apply generator_at_support z (show e v ∈ e '' K from ⟨_,hv,rfl⟩)
    exact (partialHomeomorph_pointMap_isIso_iff ℤ e _ Metric.isClosed_closedBall sub _ hc
      (image_subset_iff.mpr fun _ hy => e.map_source (sub hy))
      (fun u hu => ⟨fun h => ⟨_,h,rfl⟩,by
        rintro ⟨y,hy,eq⟩
        exact e.injOn (sub hy) hu eq ▸ hy⟩) hv k).mp (closedBall_pointMap_isIso ℤ ℤ _ _)
  exact (aux q hq (le_max_right _ _)).mpr ((aux p hp (le_max_left _ _)).mp hz)
end

open private localIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDiskDegree

lemma disk_center_iso (m : ℕ) :
    ∃ i : diskPair (m+1) ⟶ localPair (Ball m) (center m),
      (∀ t : Ball m, i.map t = t) ∧ IsIso ((H (m+1)).map i) := by
  let i : diskPair (m+1) ⟶ localPair (Ball m) (center m) :=
    ⟨TopCat.ofHom (ContinuousMap.id _),by
      intro t ht e
      exact (DiskSpec.intoLocal (m+1)).mapsTo ht
        (congrArg Subtype.val (show (t : Ball m) = center m from e))⟩
  let f : Ball m → E (m+1) := Subtype.val
  let j : localPair (Ball m) (center m) ⟶ localPair (E (m+1)) (f (center m)) :=
    ⟨TopCat.ofHom ⟨f,continuous_subtype_val⟩,fun _ h e => h (Subtype.ext e)⟩
  have hi : f (center m) ∈ interior (range f) := by
    change (0 : E (m+1)) ∈ interior (range (Subtype.val : Ball m → _))
    rw [Subtype.range_val]
    exact mem_interior.mpr ⟨Metric.ball 0 1,Metric.ball_subset_closedBall,
      Metric.isOpen_ball,Metric.mem_ball_self one_pos⟩
  have hj := embedding_local_iso (center m) f .subtypeVal hi j (fun _ => rfl) (m+1)
  have hc : IsIso ((H (m+1)).map i ≫ (H (m+1)).map j) := by
    rw [← Functor.map_comp]
    exact localIso (m+1)
  exact ⟨i,fun _ => rfl,IsIso.of_isIso_comp_right _ ((H (m+1)).map j)⟩

lemma north_iso (p : sphere m)
    (j : diskPair (m+1) ⟶ localPair S.P (northPole P p))
    (hj : ∀ z : Rays m, j.map (polar z) = P.charts.point (true,z)) :
    IsIso ((H (m+1)).map j) := by
  let f : Ball m → S.P := j.map
  have inj : Function.Injective f := by
    intro v w h
    obtain ⟨⟨t,x⟩,rfl⟩ := polar_onto v
    obtain ⟨⟨u,y⟩,rfl⟩ := polar_onto w
    unfold f at h
    rw [hj,hj] at h
    obtain ⟨rfl,hxy,_⟩ := (P.charts.fibers _ _ _ _ _ _).mp h
    rcases hxy with rfl|rfl
    · apply Subtype.ext
      change (0 : ℝ) • x.val = (0 : ℝ) • y.val
      simp
    rfl
  have c : Continuous f := j.map.hom.continuous
  let : CompactSpace (Ball m) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have emb := (c.isClosedEmbedding inj).isEmbedding
  have eq : f (center m) = northPole P p := by
    rw [show center m = polar (0,p) by
      apply Subtype.ext
      exact (zero_smul ℝ p.val).symm]
    exact hj _
  let g : Rays m → S.P := fun z => P.charts.point (false,z)
  let : CompactSpace (sphere m) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have cg : Continuous g := P.charts.point.continuous.comp (continuous_const.prodMk continuous_id)
  have hi : f (center m) ∈ interior (range f) := by
    refine mem_interior.mpr ⟨(range g)ᶜ,?_,(isCompact_range cg).isClosed.isOpen_compl,?_⟩
    · intro y hy
      obtain ⟨⟨b,t,x⟩,rfl⟩ := P.charts.onto y
      cases b
      · exact (hy ⟨(t,x),rfl⟩).elim
      exact ⟨polar (t,x),hj _⟩
    · rw [eq]
      rintro ⟨⟨t,x⟩,h⟩
      obtain ⟨rfl,_,he⟩ := (P.charts.fibers false t x true 0 p).mp h
      simp at he
  obtain ⟨i,ei,ii⟩ := disk_center_iso m
  suffices ∀ (y : S.P), f (center m) = y → ∀ l : diskPair (m+1) ⟶ localPair S.P y,
      (∀ t : Ball m, l.map t = f t) → IsIso ((H (m+1)).map l) from
    this _ eq j (fun _ => rfl)
  rintro _ rfl l el
  let u : localPair (Ball m) (center m) ⟶ localPair S.P (f (center m)) :=
    ⟨TopCat.ofHom ⟨f,c⟩,fun _ h e => h (inj e)⟩
  have iu := embedding_local_iso _ f emb hi u (fun _ => rfl) (m+1)
  have hl : l = i ≫ u := PairMap.ext _ _ (ConcreteCategory.hom_ext _ _ fun t =>
    (el t).trans (congrArg f (ei t).symm))
  rw [hl,Functor.map_comp]
  infer_instance

def roundSphere (S : Sphere (m+1)) : S.P ≃ₜ ↥(Metric.sphere (0 : E (m+2)) 1) := by
  refine S.smooth.2.1.toHomeomorph.trans (Homeomorph.symm
    (Homeomorph.subtype (p := fun x => x ∈ Metric.sphere 0 1)
      (q := fun x => x ∈ range S.e) (cartesian (m+2)).toHomeomorph ?_))
  intro x
  rw [S.image,Metric.mem_sphere,dist_zero_right]
  change ‖x‖ = 1 ↔ ∑ i, x.ofLp i * x.ofLp i = 1
  simp_rw [← pow_two]
  rw [← EuclideanSpace.real_norm_sq_eq]
  constructor <;> intro h <;> nlinarith [norm_nonneg x]

/-- Compare both restrictions in a single stereographic chart. -/
lemma generator_on_sphere (p : sphere m) (z : (H (m+1)).obj (whole S.P))
    (hz : DiskDegree.Gen ((H (m+1)).map (atPole P p) z)) (q : S.P) :
    DiskDegree.Gen ((H (m+1)).map (pointMap (mem_univ q)) z) := by
  let a := P.charts.point (false,0,p)
  let b := P.charts.point (true,1,p)
  have ha : northPole P p ≠ a := by
    intro h
    have e := ((P.charts.fibers true 0 p false 0 p).mp h).2.2
    simp at e
  have hb : northPole P p ≠ b := fun h =>
    zero_ne_one ((P.charts.fibers true 0 p true 1 p).mp h).1
  have hab : a ≠ b := fun h =>
    zero_ne_one ((P.charts.fibers false 0 p true 1 p).mp h).1
  obtain ⟨r,hr,hs⟩ : ∃ r : S.P, northPole P p ≠ r ∧ q ≠ r := by
    by_cases h : q = a
    · exact ⟨b,hb,h.symm ▸ hab⟩
    exact ⟨a,ha,h⟩
  let F := roundSphere S
  have hn : ‖(F r).val‖ = 1 := mem_sphere_zero_iff_norm.mp (F r).property
  let e := (stereographic hn).symm.transHomeomorph F.symm
  have src : e.source = univ := stereographic_target hn
  have mem (y : S.P) (h : y ≠ r) : y ∈ e.target := by
    change F.symm.symm y ∈ (stereographic hn).source
    rw [stereographic_source]
    exact fun he => h (F.injective he)
  exact generator_in_chart e src z (mem _ hr) (mem _ hs) hz

theorem source_generator (p : sphere m)
    (j : diskPair (m+1) ⟶ localPair S.P (northPole P p))
    (hj : ∀ t : Rays m, j.map (polar t) = P.charts.point (true,t))
    {b : EulerOb.diskH (m+1)} (hb : DiskDegree.Gen b)
    {z : (H (m+1)).obj (whole S.P)}
    (hz : (H (m+1)).map (atPole P p) z = (H (m+1)).map j b) (q : S.P) :
    DiskDegree.Gen ((H (m+1)).map (pointMap (mem_univ q)) z) := by
  apply generator_on_sphere P p z _ q
  rw [hz]
  have hi := north_iso P p j hj
  have h := (asIso ((H (m+1)).map j)).toLinearEquiv.bijective.comp hb
  simp only [Function.comp_def,map_zsmul] at h
  exact h
end Obstruction

theorem localize : Spec.localize := by
  intro m hk he Z A R S n a pos i P p L
  obtain ⟨b,z,hb,⟨j,hj,hz⟩,h⟩ := common_class P p
  obtain ⟨η,hη,hs⟩ := Transport.uniform_source L z b hb.1
    (source_generator P p j hj hb.1 hz (L.e 0))
  refine ⟨b,η,hb,hη,?_⟩
  intro s _ D B
  obtain ⟨w,x,y,v,u,hx,hy,hne,hv,hu,hP,hB⟩ :=
    Transport.decompose D P B (by omega) he (pos.1 i).1 hb.1 (hs _ D) (signIndex := s) rfl
  exact ⟨w,x,y,v,u,hx,hy,hne,hv,hu,(h _ P).symm.trans hP,(h _ B).symm.trans hB⟩

end IndexGeometry.TOP08.EvenKinkDegree
